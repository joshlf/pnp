/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0AndVNC1KPTWitnessing

/-!
# `NC¹` KPT Compilation, Operational `AC⁰`/`TC⁰`/`NC¹` Students, & Pich Truth-Table Naturalization

This module builds on `PNP.VTC0AndVNC1KPTWitnessing` to establish:

1. **`NC¹` Multi-Round KPT Compiler (`Section 1`):**
   Compiles every `VNC¹` KPT proof (`SecondOrderKPTProof .vnc1 L Γ Δ`) into `O(log n)`-depth,
   polynomial-size `NC1Formula` round-candidate and fallback circuits matching `kptEval`
   (`compileKPT_NC1`, `compileKPT_NC1_spec`).
2. **Operational `K`-Round `AC⁰` / `TC⁰` / `NC¹` KPT Student–Teacher Witnessing (`Section 2`):**
   Packages compiled round circuits with exact prefix input widths `xLen n + r * uLen n` into
   concrete adaptive Student–Teacher protocols (`AC0KPTStudent`, `TC0KPTStudent`, `NC1KPTStudent`),
   proves the `V⁰`, `VTC⁰`, and `VNC¹` KPT Student Witnessing Theorems
   (`v0_kpt_student_witnessing`, `vtc0_kpt_student_witnessing`, `vnc1_kpt_student_witnessing`),
   and specializes to `circuitLBForm` (`v0_circuitLB_extracts_ac0_kpt_student`,
   `vtc0_circuitLB_extracts_tc0_kpt_student`, `vnc1_circuitLB_extracts_nc1_kpt_student`).
3. **Pich (2015, §3) Truth-Table Naturalization Bridge (`Section 3`):**
   Formalizes the `Σ^B_2` truth-table lower-bound succedent `circuitLBTTBodyS2`, proves exact
   usefulness (`soKPTProof_tt_lb_useful`) against `OracleCircuit.Circuit` bit-size `S n`, and
   derives natural properties that are simultaneously `TC⁰`/`NC¹`-computable and `P`-constructive
   (`v0_prem_naturalizes_tt_lb`, `vtc0_prem_naturalizes_tt_lb`, `vnc1_prem_naturalizes_tt_lb`,
   `vtc0_tt_lb_induces_tc0_natural_property`, `vnc1_tt_lb_induces_nc1_natural_property`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.VTC0AndVNC1KPTWitnessing

open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ThresholdAndNaturalProofsFrontier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.NaturalProofsBarrier hiding Word

/-! ## Section 1: `NC¹` Multi-Round KPT Compiler (`compileKPT_NC1`) -/

private theorem list_zipWith_length_eq_nc1 {α β γ : Type} (f : α → β → γ)
    {xs : List α} {ys : List β} (h : xs.length = ys.length) :
    (List.zipWith f xs ys).length = xs.length := by
  rw [List.length_zipWith, h, Nat.min_self]

private theorem list_mem_zipWith_nc1 {α β γ : Type} {f : α → β → γ}
    {xs : List α} {ys : List β} {z : γ} (hz : z ∈ List.zipWith f xs ys) :
    ∃ x ∈ xs, ∃ y ∈ ys, z = f x y := by
  induction xs generalizing ys with
  | nil => simp at hz
  | cons a as ih =>
      cases ys with
      | nil => simp at hz
      | cons b bs =>
          simp only [List.zipWith_cons_cons, List.mem_cons] at hz
          rcases hz with rfl | hrest
          · exact ⟨a, List.mem_cons_self, b, List.mem_cons_self, rfl⟩
          · obtain ⟨x, hx, y, hy, rfl⟩ := ih hrest
            exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, rfl⟩

private theorem list_map_zipWith_mux_nc1 {α : Type} (eval : α → Bool) (mux : α → α → α)
    (b : Bool) (hmux : ∀ u v, eval (mux u v) = if b then eval u else eval v)
    {xs ys : List α} (hlen : xs.length = ys.length) :
    (List.zipWith mux xs ys).map eval = if b then xs.map eval else ys.map eval := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => cases b <;> rfl
      | cons _ _ => simp at hlen
  | cons a as ih =>
      cases ys with
      | nil => simp at hlen
      | cons c cs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.zipWith_cons_cons, List.map_cons, hmux, ih hlen]
          cases b <;> rfl

private theorem nc1_pow_mono {n a b : Nat} (hab : a ≤ b) : (n + 2) ^ a ≤ (n + 2) ^ b :=
  Nat.pow_le_pow_right (by omega) hab

private theorem nc1_eight_le_pow3 (n : Nat) : 8 ≤ (n + 2) ^ 3 :=
  Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_left (by omega) 3)

private theorem kptSwapSlot_involutive_nc1 (m i : Nat) :
    kptSwapSlot m (kptSwapSlot m i) = i := by
  dsimp only [kptSwapSlot]; split_ifs <;> omega

private theorem getElem?_exch_nc1 {α : Type} (Δ₁ Δ₂ : List α) (F₁ F₂ : α) (i : Nat) :
    GetElem?.getElem? (Δ₁ ++ F₁ :: F₂ :: Δ₂) (kptSwapSlot Δ₁.length i) =
      GetElem?.getElem? (Δ₁ ++ F₂ :: F₁ :: Δ₂) i := by
  dsimp only [kptSwapSlot]
  by_cases h1 : i = Δ₁.length
  · subst h1
    simp only [↓reduceIte]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (le_refl _)]
    have hsub : Δ₁.length + 1 - Δ₁.length = 1 := by omega
    rw [hsub, Nat.sub_self]; rfl
  · by_cases h2 : i = Δ₁.length + 1
    · subst h2
      simp only [show Δ₁.length + 1 ≠ Δ₁.length by omega, ↓reduceIte]
      rw [List.getElem?_append_right (le_refl _), List.getElem?_append_right (by omega)]
      have hsub : Δ₁.length + 1 - Δ₁.length = 1 := by omega
      rw [Nat.sub_self, hsub]; rfl
    · simp only [h1, h2, ↓reduceIte]
      by_cases hlt : i < Δ₁.length
      · rw [List.getElem?_append_left hlt, List.getElem?_append_left hlt]
      · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        obtain ⟨k, hk⟩ : ∃ k, i - Δ₁.length = k + 2 := ⟨i - Δ₁.length - 2, by omega⟩
        rw [hk]; rfl

private theorem nc1_mux_bound {n eB D S c1 d1 c2 d2 k1 k2 : Nat} (he : 1 ≤ eB) (_hS : 1 ≤ S)
    {c u v : NC1Formula}
    (hc : c.WellFormed n ∧ c.depth ≤ D + c1 * eB * (Nat.log 2 (n + 2) + 1) + d1 ∧
      c.size ≤ (n + 2) ^ (eB * k1) * S)
    (hu : u.WellFormed n ∧ u.depth ≤ D + c2 * eB * (Nat.log 2 (n + 2) + 1) + d2 ∧
      u.size ≤ (n + 2) ^ (eB * k2) * S)
    (hv : v.WellFormed n ∧ v.depth ≤ D + c2 * eB * (Nat.log 2 (n + 2) + 1) + d2 ∧
      v.size ≤ (n + 2) ^ (eB * k2) * S) :
    let m := nc1Mux c u v
    m.WellFormed n ∧
    m.depth ≤ D + max c1 c2 * eB * (Nat.log 2 (n + 2) + 1) + (max d1 d2 + 2) ∧
    m.size ≤ (n + 2) ^ (eB * (max k1 k2 + 3)) * S := by
  refine ⟨nc1Mux_wellFormed hc.1 hu.1 hv.1, ?_, ?_⟩
  · have hd := nc1Mux_depth_le c u v
    have h1 : c1 * eB * (Nat.log 2 (n + 2) + 1) ≤ max c1 c2 * eB * (Nat.log 2 (n + 2) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
    have h2 : c2 * eB * (Nat.log 2 (n + 2) + 1) ≤ max c1 c2 * eB * (Nat.log 2 (n + 2) + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
    omega
  · rw [nc1Mux_size]
    have h1 : (n + 2) ^ (eB * k1) * S ≤ (n + 2) ^ (eB * max k1 k2) * S :=
      Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _)))
    have h2 : (n + 2) ^ (eB * k2) * S ≤ (n + 2) ^ (eB * max k1 k2) * S :=
      Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _)))
    have hpos : 1 ≤ (n + 2) ^ (eB * max k1 k2) * S :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    have hsum : 2 * c.size + u.size + v.size + 4 ≤ 8 * ((n + 2) ^ (eB * max k1 k2) * S) := by omega
    have h3 : 3 ≤ eB * 3 := by omega
    calc 2 * c.size + u.size + v.size + 4
        ≤ 8 * ((n + 2) ^ (eB * max k1 k2) * S) := hsum
      _ ≤ (n + 2) ^ 3 * ((n + 2) ^ (eB * max k1 k2) * S) :=
          Nat.mul_le_mul_right _ (nc1_eight_le_pow3 n)
      _ ≤ (n + 2) ^ (eB * 3) * ((n + 2) ^ (eB * max k1 k2) * S) :=
          Nat.mul_le_mul_right _ (nc1_pow_mono h3)
      _ = (n + 2) ^ (eB * (max k1 k2 + 3)) * S := by
          rw [Nat.mul_add, Nat.pow_add]; ac_rfl

/-- Compiles a `VNC¹` KPT proof `π : SecondOrderKPTProof .vnc1 L Γ Δ` into `O(log n)`-depth,
polynomial-size `NC1Formula` round-candidate and final-witness circuits. -/
def compileKPT_NC1 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SOKPTForm} :
    (π : SecondOrderKPTProof .vnc1 L Γ Δ) → (Nat → Nat) → (Nat → List NC1Formula) →
    (Fin π.kptRounds → List NC1Formula) → KPTCircuitOut NC1Formula π.kptRounds
  | .ofSO (Δ := Δ₀) π₀, ρ, fenv, _ =>
      let W := (extractSOWitness π₀).1
      { cands := Fin.elim0
        finals := fun j => multiNC1CompileSOWit ρ fenv (soWitListGetSlot Δ₀ W j) }
  | .weakLen _ p, ρ, fenv, zEnv => compileKPT_NC1 p ρ fenv zEnv
  | .weakL _ p, ρ, fenv, zEnv => compileKPT_NC1 p ρ fenv zEnv
  | .weakR F p, ρ, fenv, zEnv =>
      let res := compileKPT_NC1 p ρ fenv zEnv
      { cands := res.cands
        finals := fun j =>
          if j = 0 then
            match F with
            | .s1 (.bExStr _ t _) =>
                List.replicate (t.evalLen ρ fun U => (fenv U).length) (.const false)
            | _ => []
          else res.finals (j - 1) }
  | .contrL _ p, ρ, fenv, zEnv => compileKPT_NC1 p ρ fenv zEnv
  | .contrR F p, ρ, fenv, zEnv =>
      let res := compileKPT_NC1 p ρ fenv zEnv
      { cands := res.cands
        finals := fun j =>
          if j = 0 then
            match F with
            | .s1 (.bExStr Y _ φ) =>
                let cond := multiNC1CompileForm ρ (updateEnv fenv Y (res.finals 0)) φ
                List.zipWith (nc1Mux cond) (res.finals 0) (res.finals 1)
            | _ => []
          else res.finals (j + 1) }
  | .exchL _ _ p, ρ, fenv, zEnv => compileKPT_NC1 p ρ fenv zEnv
  | .exchR (Δ₁ := Δ₁) _ _ p, ρ, fenv, zEnv =>
      let res := compileKPT_NC1 p ρ fenv zEnv
      { cands := res.cands
        finals := fun j => res.finals (kptSwapSlot Δ₁.length j) }
  | .cutSigmaB0 φ p₁ p₂, ρ, fenv, zEnv =>
      let cond := multiNC1CompileForm ρ fenv φ
      let res₁ := compileKPT_NC1 p₁ ρ fenv
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)
      let res₂ := compileKPT_NC1 p₂ ρ fenv
        (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      { cands := fun r =>
          if h : r.val < p₁.kptRounds then res₁.cands ⟨r.val, h⟩
          else res₂.cands ⟨r.val - p₁.kptRounds,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j => List.zipWith (nc1Mux cond) (res₂.finals j) (res₁.finals (j + 1)) }
  | .cutSigmaB1 Y Z _ φ _ _ _ _ _ p₁ p₂, ρ, fenv, zEnv =>
      let res₁ := compileKPT_NC1 p₁ ρ fenv
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)
      let w := res₁.finals 0
      let cond := multiNC1CompileForm ρ (updateEnv fenv Y w) φ
      let res₂ := compileKPT_NC1 p₂ ρ (updateEnv fenv Z w)
        (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      { cands := fun r =>
          if h : r.val < p₁.kptRounds then res₁.cands ⟨r.val, h⟩
          else res₂.cands ⟨r.val - p₁.kptRounds,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j => List.zipWith (nc1Mux cond) (res₂.finals j) (res₁.finals (j + 1)) }
  | .allStrR Z _ _ _ _ _ _ p₁, ρ, fenv, zEnv =>
      let z0 := zEnv ⟨0, by simp [SecondOrderKPTProof.kptRounds]⟩
      let res₁ := compileKPT_NC1 p₁ ρ (updateEnv fenv Z z0)
        (fun r => zEnv ⟨r.val + 1, by simp [SecondOrderKPTProof.kptRounds]; omega⟩)
      { cands := fun r =>
          if h : r.val = 0 then []
          else res₁.cands ⟨r.val - 1,
            by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
        finals := fun j => if j = 0 then [] else res₁.finals j }
  | .exAllStrR _ _ _ _ _ F _ _ _ _ p₁, ρ, fenv, zEnv =>
      let res₁ := compileKPT_NC1 p₁ ρ fenv zEnv
      let y0 := multiNC1CompileSOWit ρ fenv (.strDef F)
      { cands := fun r => if p₁.kptSlot r = 0 then y0 else res₁.cands r
        finals := res₁.finals }
  | .exAllStrRename _ W _ t _ _ _ _ _ _ p₁, ρ, fenv, zEnv =>
      let res₁ := compileKPT_NC1 p₁ ρ fenv zEnv
      let y0 := multiNC1CompileSOWit ρ fenv (.strVarClamp W t)
      { cands := fun r => if p₁.kptSlot r = 0 then y0 else res₁.cands r
        finals := res₁.finals }

private theorem multiNC1_soWitListGetSlot_uniform :
    ∀ (Δ₀ : List SigmaB1Form) (W : SOWitList .vnc1 Δ₀),
      ∃ (cW dW lW kW : Nat), ∀ (j : Nat) (n eB D S : Nat) (_he : 1 ≤ eB) (_hS : 1 ≤ S)
        (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word),
        (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
        NC1MultiEnvOk n D S fenv σFn →
        let w := soWitListGetSlot Δ₀ W j
        let outs := multiNC1CompileSOWit ρ fenv w
        outs.length = w.lenTerm.evalLen ρ (fun U => (fenv U).length) ∧
        outs.length ≤ (n + 2) ^ (eB * lW) ∧
        (∀ f ∈ outs, f.WellFormed n ∧
          f.depth ≤ D + cW * eB * (Nat.log 2 (n + 2) + 1) + dW ∧
          f.size ≤ (n + 2) ^ (eB * kW) * S) ∧
        ∀ x : Word, x.length = n → outs.map (·.eval x) = w.eval ρ (σFn x)
  | [], _ => by
      obtain ⟨c0, d0, l0, k0, h0⟩ := multiNC1CompileSOWit_spec (.constFalse .zero)
      exact ⟨c0, d0, l0, k0, fun _ => h0⟩
  | .s0 _ :: Δ₀, W => by
      obtain ⟨c0, d0, l0, k0, h0⟩ := multiNC1CompileSOWit_spec (.constFalse .zero)
      obtain ⟨cr, dr, lr, kr, hr⟩ := multiNC1_soWitListGetSlot_uniform Δ₀ W
      refine ⟨max c0 cr, max d0 dr, max l0 lr, max k0 kr,
        fun j n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      cases j with
      | zero =>
          obtain ⟨a1, a2, a3, a4⟩ := h0 n eB D S he hS ρ fenv σFn hρ hL hEnv
          refine ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))),
            fun f hf => ⟨(a3 f hf).1, ?_,
              le_trans (a3 f hf).2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))))⟩,
            a4⟩
          have hcm : c0 * eB * (Nat.log 2 (n + 2) + 1) ≤ max c0 cr * eB * (Nat.log 2 (n + 2) + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
          have := (a3 f hf).2.1; omega
      | succ j' =>
          obtain ⟨a1, a2, a3, a4⟩ := hr j' n eB D S he hS ρ fenv σFn hρ hL hEnv
          refine ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))),
            fun f hf => ⟨(a3 f hf).1, ?_,
              le_trans (a3 f hf).2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))))⟩,
            a4⟩
          have hcm : cr * eB * (Nat.log 2 (n + 2) + 1) ≤ max c0 cr * eB * (Nat.log 2 (n + 2) + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
          have := (a3 f hf).2.1; omega
  | .bExStr _ _ _ :: Δ₀, (w, W) => by
      obtain ⟨c0, d0, l0, k0, h0⟩ := multiNC1CompileSOWit_spec w.1
      obtain ⟨cr, dr, lr, kr, hr⟩ := multiNC1_soWitListGetSlot_uniform Δ₀ W
      refine ⟨max c0 cr, max d0 dr, max l0 lr, max k0 kr,
        fun j n eB D S he hS ρ fenv σFn hρ hL hEnv => ?_⟩
      cases j with
      | zero =>
          obtain ⟨a1, a2, a3, a4⟩ := h0 n eB D S he hS ρ fenv σFn hρ hL hEnv
          refine ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))),
            fun f hf => ⟨(a3 f hf).1, ?_,
              le_trans (a3 f hf).2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))))⟩,
            a4⟩
          have hcm : c0 * eB * (Nat.log 2 (n + 2) + 1) ≤ max c0 cr * eB * (Nat.log 2 (n + 2) + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
          have := (a3 f hf).2.1; omega
      | succ j' =>
          obtain ⟨a1, a2, a3, a4⟩ := hr j' n eB D S he hS ρ fenv σFn hρ hL hEnv
          refine ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))),
            fun f hf => ⟨(a3 f hf).1, ?_,
              le_trans (a3 f hf).2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))))⟩,
            a4⟩
          have hcm : cr * eB * (Nat.log 2 (n + 2) + 1) ≤ max c0 cr * eB * (Nat.log 2 (n + 2) + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
          have := (a3 f hf).2.1; omega

private theorem nc1MultiEnvOk_update {n D S : Nat} {fenv : Nat → List NC1Formula}
    {σFn : Word → Nat → Word} (hEnv : NC1MultiEnvOk n D S fenv σFn)
    (Z : Nat) (outs : List NC1Formula) (wFn : Word → Word)
    (hBnd : ∀ f ∈ outs, f.WellFormed n ∧ f.depth ≤ D ∧ f.size ≤ S)
    (hEval : ∀ x, x.length = n → outs.map (·.eval x) = wFn x) :
    NC1MultiEnvOk n D S (updateEnv fenv Z outs) (fun x => updateEnv (σFn x) Z (wFn x)) := by
  refine ⟨fun U f hf => ?_, fun x hx U => ?_⟩
  · by_cases hU : U = Z
    · subst hU; rw [updateEnv_same] at hf; exact hBnd f hf
    · rw [updateEnv_ne _ _ hU] at hf; exact hEnv.1 U f hf
  · by_cases hU : U = Z
    · subst hU; dsimp only; rw [updateEnv_same, updateEnv_same]; exact hEval x hx
    · dsimp only; rw [updateEnv_ne _ _ hU, updateEnv_ne _ _ hU]; exact hEnv.2 x hx U

private theorem nc1MultiEnvOk_mono {n D D' S S' : Nat} {fenv : Nat → List NC1Formula}
    {σFn : Word → Nat → Word} (hEnv : NC1MultiEnvOk n D S fenv σFn)
    (hD : D ≤ D') (hS : S ≤ S') : NC1MultiEnvOk n D' S' fenv σFn :=
  ⟨fun U f hf => ⟨(hEnv.1 U f hf).1, le_trans (hEnv.1 U f hf).2.1 hD,
    le_trans (hEnv.1 U f hf).2.2 hS⟩, hEnv.2⟩

/-- Exact specification of `compileKPT_NC1`: every `VNC¹` KPT proof compiles to `O(log n)`-depth,
polynomial-size `NC1Formula` round-candidate and fallback circuits matching `kptEval`. -/
theorem compileKPT_NC1_spec {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SOKPTForm}
    (π : SecondOrderKPTProof .vnc1 L Γ Δ) :
    ∃ (cP dP lP kP : Nat), ∀ (n eB D S : Nat) (_he : 1 ≤ eB) (_hS : 1 ≤ S)
      (ρ : Nat → Nat) (fenv : Nat → List NC1Formula) (σFn : Word → Nat → Word)
      (zEnv : Fin π.kptRounds → List NC1Formula) (zFn : Word → List Word),
      (∀ y, ρ y ≤ (n + 2) ^ eB) → (∀ U, (fenv U).length ≤ (n + 2) ^ eB) →
      (∀ r, (zEnv r).length ≤ (n + 2) ^ eB) →
      NC1MultiEnvOk n D S fenv σFn →
      (∀ r, ∀ f ∈ zEnv r, f.WellFormed n ∧ f.depth ≤ D ∧ f.size ≤ S) →
      (∀ x : Word, x.length = n → ∀ r : Fin π.kptRounds,
        (zEnv r).map (·.eval x) = (zFn x).getD r.val []) →
      let out := compileKPT_NC1 π ρ fenv zEnv
      (∀ r Y t Z u φ, Δ[π.kptSlot r]? = some (.s2 Y t Z u φ) →
        (out.cands r).length = t.evalLen ρ (fun U => (fenv U).length) ∧
        (out.cands r).length ≤ (n + 2) ^ (eB * lP) ∧
        (∀ f ∈ out.cands r, f.WellFormed n ∧
          f.depth ≤ D + cP * eB * (Nat.log 2 (n + 2) + 1) + dP ∧
          f.size ≤ (n + 2) ^ (eB * kP) * S) ∧
        ∀ x, x.length = n →
          (out.cands r).map (·.eval x) = (kptEval π ρ (σFn x) (zFn x)).cands r) ∧
      (∀ j Y t φ, Δ[j]? = some (.s1 (.bExStr Y t φ)) →
        (out.finals j).length = t.evalLen ρ (fun U => (fenv U).length) ∧
        (out.finals j).length ≤ (n + 2) ^ (eB * lP) ∧
        (∀ f ∈ out.finals j, f.WellFormed n ∧
          f.depth ≤ D + cP * eB * (Nat.log 2 (n + 2) + 1) + dP ∧
          f.size ≤ (n + 2) ^ (eB * kP) * S) ∧
        ∀ x, x.length = n →
          (out.finals j).map (·.eval x) = (kptEval π ρ (σFn x) (zFn x)).finals j) := by
  induction π with
  | @ofSO _ _ Δ₀ π₀ =>
      obtain ⟨cW, dW, lW, kW, hW⟩ := multiNC1_soWitListGetSlot_uniform Δ₀ (extractSOWitness π₀).1
      refine ⟨cW, dW, lW, kW, fun n eB D S he hS ρ fenv σFn _ _ hρ hL _ hEnv _ _ => ?_⟩
      refine ⟨fun r => Fin.elim0 r, fun j Y t φ h => ?_⟩
      rw [List.getElem?_map] at h
      cases h0 : Δ₀[j]? with
      | none => rw [h0] at h; cases h
      | some δ =>
          rw [h0] at h
          simp only [Option.map_some, Option.some.injEq, SOKPTForm.s1.injEq] at h
          subst h
          have hlt := soWitListGetSlot_lenTerm Δ₀ (extractSOWitness π₀).1 j Y t φ h0
          obtain ⟨a1, a2, a3, a4⟩ := hW j n eB D S he hS ρ fenv σFn hρ hL hEnv
          rw [hlt] at a1
          exact ⟨a1, a2, a3, a4⟩
  | weakLen _ _ ih => exact ih
  | weakL _ _ ih => exact ih
  | contrL _ _ ih => exact ih
  | exchL _ _ _ ih => exact ih
  | weakR F p ih =>
      obtain ⟨c1, d1, l1, k1, h1⟩ := ih
      let lF := match F with | .s1 (.bExStr _ t _) => t.polyExp | _ => 0
      refine ⟨c1, d1, max l1 lF, k1,
        fun n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc, hf⟩ := h1 n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      refine ⟨fun r Y t Z u φ h => ?_, fun j Y t φ h => ?_⟩
      · obtain ⟨a1, a2, a3, a4⟩ := hc r Y t Z u φ h
        exact ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))), a3, a4⟩
      · cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            have hB2 : 2 ≤ (n + 2) ^ eB :=
              Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
            dsimp only [compileKPT_NC1, kptEval]
            simp only [↓reduceIte]
            refine ⟨List.length_replicate,
              by rw [List.length_replicate]
                 have hb := numTerm_evalLen_le_pow_bound t ((n + 2) ^ eB) hB2 ρ _ hρ hL
                 rw [← Nat.pow_mul] at hb
                 exact le_trans hb (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))),
              fun f hf' => by
                obtain ⟨_, rfl⟩ := List.mem_replicate.mp hf'
                exact ⟨rfl, Nat.zero_le _, by
                  simp [NC1Formula.size]; exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)⟩,
              fun x hx => by
                rw [List.map_replicate]
                have hlen_eq : (fun U => (fenv U).length) = (fun U => (σFn x U).length) := by
                  funext U; rw [← hEnv.2 x hx U, List.length_map]
                dsimp only [NumTerm.eval]; rw [← hlen_eq]; rfl⟩
        | succ j' =>
            obtain ⟨a1, a2, a3, a4⟩ := hf j' Y t φ h
            exact ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))), a3, a4⟩
  | contrR F p₁ ih =>
      obtain ⟨c1, d1, l1, k1, h1⟩ := ih
      cases F with
      | s1 δ =>
          cases δ with
          | s0 φ =>
              refine ⟨c1, d1, l1, k1,
                fun n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
              obtain ⟨hc, hf⟩ := h1 n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
              refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
              · dsimp only [SecondOrderKPTProof.kptSlot] at h
                split_ifs at h with h0
                · simp at h
                · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
                  rw [hk] at h; exact hc r Y t Z u ψ (by rw [hk]; exact h)
              · cases j with
                | zero => simp at h
                | succ j' => exact hf (j' + 2) Y t ψ h
          | bExStr Yf tf φf =>
              obtain ⟨cφ, dφ, kφ, hφ⟩ := multiNC1CompileForm_spec φf
              let m1 := max 1 l1
              refine ⟨c1 + cφ * m1, d1 + dφ + 2, l1, m1 * kφ + k1 + 3,
                fun n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
              obtain ⟨hc, hf⟩ := h1 n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
              have hc1le : c1 * eB * (Nat.log 2 (n + 2) + 1) ≤
                  (c1 + cφ * m1) * eB * (Nat.log 2 (n + 2) + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
              have hk1le : eB * k1 ≤ eB * (m1 * kφ + k1 + 3) :=
                Nat.mul_le_mul_left eB (by omega)
              refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
              · dsimp only [SecondOrderKPTProof.kptSlot] at h
                split_ifs at h with h0
                · simp at h
                · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
                  rw [hk] at h
                  obtain ⟨a1, a2, a3, a4⟩ := hc r Y t Z u ψ (by rw [hk]; exact h)
                  exact ⟨a1, a2, fun f hf' => ⟨(a3 f hf').1, by have := (a3 f hf').2.1; omega,
                    le_trans (a3 f hf').2.2 (Nat.mul_le_mul_right S (nc1_pow_mono hk1le))⟩, a4⟩
              · cases j with
                | zero =>
                    simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s1.injEq,
                      SigmaB1Form.bExStr.injEq] at h
                    rcases h with ⟨rfl, rfl, rfl⟩
                    obtain ⟨u1, u2, u3, u4⟩ := hf 0 Yf tf φf rfl
                    obtain ⟨v1, v2, v3, v4⟩ := hf 1 Yf tf φf rfl
                    let eB' := eB * m1
                    have he' : 1 ≤ eB' := Nat.mul_pos he (by dsimp only [m1]; omega)
                    let D' := D + c1 * eB * (Nat.log 2 (n + 2) + 1) + d1
                    let S' := (n + 2) ^ (eB * k1) * S
                    have hS' : 1 ≤ S' := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
                    let fenv' := updateEnv fenv Yf ((compileKPT_NC1 p₁ ρ fenv zEnv).finals 0)
                    have hEnv' : NC1MultiEnvOk n D' S' fenv'
                        (fun x => updateEnv (σFn x) Yf ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) :=
                      nc1MultiEnvOk_update (nc1MultiEnvOk_mono hEnv (by dsimp only [D']; omega)
                        (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))) _ _ _ u3 u4
                    have he_le : eB ≤ eB' := Nat.le_mul_of_pos_right eB (by dsimp only [m1]; omega)
                    have hL' : ∀ U, (fenv' U).length ≤ (n + 2) ^ eB' := fun U => by
                      by_cases hU : U = Yf
                      · subst hU; dsimp only [fenv']; rw [updateEnv_same]
                        exact le_trans u2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right 1 l1)))
                      · dsimp only [fenv']; rw [updateEnv_ne _ _ hU]
                        exact le_trans (hL U) (nc1_pow_mono he_le)
                    obtain ⟨b1, b2, b3, b4⟩ := hφ n eB' D' S' he' hS' ρ fenv' _
                      (fun y => le_trans (hρ y) (nc1_pow_mono he_le)) hL' hEnv'
                    have hb2' : (multiNC1CompileForm ρ fenv' φf).depth ≤
                        D + (c1 + cφ * m1) * eB * (Nat.log 2 (n + 2) + 1) + (d1 + dφ) := by
                      have hmul : cφ * eB' * (Nat.log 2 (n + 2) + 1) =
                          cφ * m1 * eB * (Nat.log 2 (n + 2) + 1) := by
                        dsimp only [eB']; rw [Nat.mul_comm eB m1, ← Nat.mul_assoc cφ m1 eB]
                      have hadd : (c1 + cφ * m1) * eB * (Nat.log 2 (n + 2) + 1) =
                          c1 * eB * (Nat.log 2 (n + 2) + 1) + cφ * m1 * eB * (Nat.log 2 (n + 2) + 1) := by
                        rw [Nat.add_mul, Nat.add_mul]
                      dsimp only [D'] at b2; omega
                    have hb3' : (multiNC1CompileForm ρ fenv' φf).size ≤
                        (n + 2) ^ (eB * (m1 * kφ + k1)) * S := by
                      calc (multiNC1CompileForm ρ fenv' φf).size
                          ≤ (n + 2) ^ (eB' * kφ) * S' := b3
                        _ = (n + 2) ^ (eB * (m1 * kφ + k1)) * S := by
                            dsimp only [eB', S']
                            rw [Nat.mul_assoc eB m1 kφ, Nat.mul_add, Nat.pow_add]; ac_rfl
                    dsimp only [compileKPT_NC1, kptEval]
                    simp only [↓reduceIte]
                    have hlenEq : ((compileKPT_NC1 p₁ ρ fenv zEnv).finals 0).length =
                        ((compileKPT_NC1 p₁ ρ fenv zEnv).finals 1).length := u1.trans v1.symm
                    refine ⟨by rw [list_zipWith_length_eq_nc1 _ hlenEq]; exact u1,
                      by rw [list_zipWith_length_eq_nc1 _ hlenEq]; exact u2,
                      fun f hf' => ?_, fun x hx => ?_⟩
                    · obtain ⟨a, ha, b, hb, rfl⟩ := list_mem_zipWith_nc1 hf'
                      have hmb := nc1_mux_bound (D := D) (S := S) (c1 := c1 + cφ * m1) (d1 := d1 + dφ)
                        (c2 := c1) (d2 := d1) (k1 := m1 * kφ + k1) (k2 := k1) he hS
                        ⟨b1, hb2', hb3'⟩ (u3 a ha) (v3 b hb)
                      dsimp only [fenv'] at hmb
                      have hmc : max (c1 + cφ * m1) c1 = c1 + cφ * m1 := Nat.max_eq_left (Nat.le_add_right _ _)
                      have hmd : max (d1 + dφ) d1 = d1 + dφ := Nat.max_eq_left (Nat.le_add_right _ _)
                      have hmk : max (m1 * kφ + k1) k1 = m1 * kφ + k1 := Nat.max_eq_left (Nat.le_add_left _ _)
                      rw [hmc, hmd, hmk] at hmb
                      exact hmb
                    · rw [list_map_zipWith_mux_nc1 (fun g => g.eval x) _
                        (satSigmaB0 ρ (updateEnv (σFn x) Yf ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) φf)
                        (fun a b => by rw [nc1Mux_eval, b4 x hx]) hlenEq, u4 x hx, v4 x hx]
                | succ j' =>
                    obtain ⟨a1, a2, a3, a4⟩ := hf (j' + 2) Y t ψ h
                    exact ⟨a1, a2, fun f hf' => ⟨(a3 f hf').1, by have := (a3 f hf').2.1; omega,
                      le_trans (a3 f hf').2.2 (Nat.mul_le_mul_right S (nc1_pow_mono hk1le))⟩, a4⟩
      | bAllStr _ _ _ =>
          refine ⟨c1, d1, l1, k1,
            fun n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
          obtain ⟨hc, hf⟩ := h1 n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
          refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
          · dsimp only [SecondOrderKPTProof.kptSlot] at h
            split_ifs at h with h0
            · simp at h
            · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
              rw [hk] at h; exact hc r Y t Z u ψ (by rw [hk]; exact h)
          · cases j with
            | zero => simp at h
            | succ j' => exact hf (j' + 2) Y t ψ h
      | s2 Yf tf Zf uf φf =>
          refine ⟨c1, d1, l1, k1,
            fun n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
          obtain ⟨hc, hf⟩ := h1 n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
          refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
          · dsimp only [SecondOrderKPTProof.kptSlot] at h
            split_ifs at h with h0
            · simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s2.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              exact hc r Yf tf Zf uf φf (by rw [h0]; rfl)
            · obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
              rw [hk] at h; exact hc r Y t Z u ψ (by rw [hk]; exact h)
          · cases j with
            | zero => simp at h
            | succ j' => exact hf (j' + 2) Y t ψ h
  | @exchR _ _ Δ₁ Δ₂ F₁ F₂ p₁ ih =>
      obtain ⟨c1, d1, l1, k1, h1⟩ := ih
      refine ⟨c1, d1, l1, k1,
        fun n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc, hf⟩ := h1 n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        rw [← getElem?_exch_nc1 Δ₁ Δ₂ F₁ F₂ (kptSwapSlot Δ₁.length (p₁.kptSlot r)),
          kptSwapSlot_involutive_nc1] at h
        exact hc r Y t Z u ψ h
      · rw [← getElem?_exch_nc1 Δ₁ Δ₂ F₁ F₂ j] at h
        exact hf (kptSwapSlot Δ₁.length j) Y t ψ h
  | cutSigmaB0 φ p₁ p₂ ih₁ ih₂ =>
      obtain ⟨c1, d1, l1, k1, h1⟩ := ih₁
      obtain ⟨c2, d2, l2, k2, h2⟩ := ih₂
      obtain ⟨cφ, dφ, kφ, hφ⟩ := multiNC1CompileForm_spec φ
      refine ⟨max cφ (max c1 c2), max dφ (max d1 d2) + 2, max l1 l2, max kφ (max k1 k2) + 3,
        fun n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n eB D S he hS ρ fenv σFn
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩) zFn
        hρ hL (fun r => hzL _) hEnv (fun r => hzB _) (fun x hx r => hzE x hx _)
      obtain ⟨hc2, hf2⟩ := h2 n eB D S he hS ρ fenv σFn
        (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
        (fun x => (zFn x).drop p₁.kptRounds)
        hρ hL (fun r => hzL _) hEnv (fun r => hzB _)
        (fun x hx r => by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using
            hzE x hx ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      obtain ⟨b1, b2, b3, b4⟩ := hφ n eB D S he hS ρ fenv σFn hρ hL hEnv
      have hc1m : c1 * eB * (Nat.log 2 (n + 2) + 1) ≤
          max cφ (max c1 c2) * eB * (Nat.log 2 (n + 2) + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have hc2m : c2 * eB * (Nat.log 2 (n + 2) + 1) ≤
          max cφ (max c1 c2) * eB * (Nat.log 2 (n + 2) + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [compileKPT_NC1, kptEval]
        split_ifs with hlt
        · simp only [hlt, ↓reduceDIte] at h
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery ⟨r.val, hlt⟩
          have hne : p₁.kptSlot ⟨r.val, hlt⟩ ≠ 0 := by
            intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot ⟨r.val, hlt⟩ = k + 1 :=
            ⟨p₁.kptSlot ⟨r.val, hlt⟩ - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 ⟨r.val, hlt⟩ Y t Z u ψ (by rw [hk]; exact h)
          exact ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))),
            fun f hf' => ⟨(a3 f hf').1, by have := (a3 f hf').2.1; omega,
              le_trans (a3 f hf').2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (by omega))))⟩, a4⟩
        · simp only [hlt, ↓reduceDIte] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc2 _ Y t Z u ψ h
          exact ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))),
            fun f hf' => ⟨(a3 f hf').1, by have := (a3 f hf').2.1; omega,
              le_trans (a3 f hf').2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (by omega))))⟩, a4⟩
      · obtain ⟨u1, u2, u3, u4⟩ := hf2 j Y t ψ h
        obtain ⟨v1, v2, v3, v4⟩ := hf1 (j + 1) Y t ψ h
        have hlenEq := u1.trans v1.symm
        dsimp only [compileKPT_NC1, kptEval]
        refine ⟨by rw [list_zipWith_length_eq_nc1 _ hlenEq]; exact u1,
          by rw [list_zipWith_length_eq_nc1 _ hlenEq]
             exact le_trans u2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))),
          fun f hf' => ?_, fun x hx => ?_⟩
        · obtain ⟨a, ha, b, hb, rfl⟩ := list_mem_zipWith_nc1 hf'
          have hcm1 : c1 * eB * (Nat.log 2 (n + 2) + 1) ≤ max c1 c2 * eB * (Nat.log 2 (n + 2) + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
          have hcm2 : c2 * eB * (Nat.log 2 (n + 2) + 1) ≤ max c1 c2 * eB * (Nat.log 2 (n + 2) + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
          exact nc1_mux_bound (D := D) (S := S) (c1 := cφ) (d1 := dφ)
            (c2 := max c1 c2) (d2 := max d1 d2) (k1 := kφ) (k2 := max k1 k2) he hS
            ⟨b1, b2, b3⟩
            ⟨(u3 a ha).1, by have := (u3 a ha).2.1; omega,
              le_trans (u3 a ha).2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))))⟩
            ⟨(v3 b hb).1, by have := (v3 b hb).2.1; omega,
              le_trans (v3 b hb).2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))))⟩
        · rw [list_map_zipWith_mux_nc1 (fun g => g.eval x) _ (satSigmaB0 ρ (σFn x) φ)
            (fun a b => by rw [nc1Mux_eval, b4 x hx]) hlenEq, u4 x hx, v4 x hx]
  | @cutSigmaB1 _ _ Δc Yc Zc tc φc _ _ _ hZ_Δ _ p₁ p₂ ih₁ ih₂ =>
      obtain ⟨c1, d1, l1, k1, h1⟩ := ih₁
      obtain ⟨c2, d2, l2, k2, h2⟩ := ih₂
      obtain ⟨cφ, dφ, kφ, hφ⟩ := multiNC1CompileForm_spec φc
      let m1 := max 1 l1
      refine ⟨c1 + max cφ c2 * m1, d1 + max dφ d2 + 2, max l1 (m1 * l2), m1 * max kφ k2 + k1 + 3,
        fun n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n eB D S he hS ρ fenv σFn
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩) zFn
        hρ hL (fun r => hzL _) hEnv (fun r => hzB _) (fun x hx r => hzE x hx _)
      obtain ⟨w1, w2, w3, w4⟩ := hf1 0 Yc tc φc rfl
      let w := (compileKPT_NC1 p₁ ρ fenv
        (fun r => zEnv ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right _ _)⟩)).finals 0
      let eB' := eB * m1
      have he' : 1 ≤ eB' := Nat.mul_pos he (by dsimp only [m1]; omega)
      let D' := D + c1 * eB * (Nat.log 2 (n + 2) + 1) + d1
      let S' := (n + 2) ^ (eB * k1) * S
      have hS' : 1 ≤ S' := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have he_le : eB ≤ eB' := Nat.le_mul_of_pos_right eB (by dsimp only [m1]; omega)
      have hEnvY : NC1MultiEnvOk n D' S' (updateEnv fenv Yc w)
          (fun x => updateEnv (σFn x) Yc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) :=
        nc1MultiEnvOk_update (nc1MultiEnvOk_mono hEnv (by dsimp only [D']; omega)
          (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))) _ _ _ w3 w4
      have hEnvZ : NC1MultiEnvOk n D' S' (updateEnv fenv Zc w)
          (fun x => updateEnv (σFn x) Zc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) :=
        nc1MultiEnvOk_update (nc1MultiEnvOk_mono hEnv (by dsimp only [D']; omega)
          (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))) _ _ _ w3 w4
      have hLY : ∀ U, (updateEnv fenv Yc w U).length ≤ (n + 2) ^ eB' := fun U => by
        by_cases hU : U = Yc
        · subst hU; rw [updateEnv_same]
          exact le_trans w2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right 1 l1)))
        · rw [updateEnv_ne _ _ hU]; exact le_trans (hL U) (nc1_pow_mono he_le)
      have hLZ : ∀ U, (updateEnv fenv Zc w U).length ≤ (n + 2) ^ eB' := fun U => by
        by_cases hU : U = Zc
        · subst hU; rw [updateEnv_same]
          exact le_trans w2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right 1 l1)))
        · rw [updateEnv_ne _ _ hU]; exact le_trans (hL U) (nc1_pow_mono he_le)
      obtain ⟨b1, b2, b3, b4⟩ := hφ n eB' D' S' he' hS' ρ (updateEnv fenv Yc w) _
        (fun y => le_trans (hρ y) (nc1_pow_mono he_le)) hLY hEnvY
      obtain ⟨hc2, hf2⟩ := h2 n eB' D' S' he' hS' ρ (updateEnv fenv Zc w)
        (fun x => updateEnv (σFn x) Zc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0))
        (fun r => zEnv ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
        (fun x => (zFn x).drop p₁.kptRounds)
        (fun y => le_trans (hρ y) (nc1_pow_mono he_le)) hLZ
        (fun r => le_trans (hzL _) (nc1_pow_mono he_le)) hEnvZ
        (fun r f hf' => ⟨(hzB _ f hf').1, le_trans (hzB _ f hf').2.1 (by dsimp only [D']; omega),
          le_trans (hzB _ f hf').2.2 (Nat.le_mul_of_pos_left S (Nat.pow_pos (by omega)))⟩)
        (fun x hx r => by
          simpa [List.getD_eq_getElem?_getD, List.getElem?_drop] using
            hzE x hx ⟨p₁.kptRounds + r.val, Nat.add_lt_add_left r.isLt _⟩)
      have hS'mul : ∀ e, (n + 2) ^ (eB' * e) * S' = (n + 2) ^ (eB * (m1 * e + k1)) * S := fun e => by
        dsimp only [eB', S']; rw [Nat.mul_assoc eB m1 e, Nat.mul_add, Nat.pow_add]; ac_rfl
      have hD'add : ∀ c d, D' + c * eB' * (Nat.log 2 (n + 2) + 1) + d =
          D + (c1 + c * m1) * eB * (Nat.log 2 (n + 2) + 1) + (d1 + d) := fun c d => by
        dsimp only [D', eB']
        have hmul : c * (eB * m1) * (Nat.log 2 (n + 2) + 1) = c * m1 * eB * (Nat.log 2 (n + 2) + 1) := by
          rw [Nat.mul_comm eB m1, ← Nat.mul_assoc c m1 eB]
        have hadd : (c1 + c * m1) * eB * (Nat.log 2 (n + 2) + 1) =
            c1 * eB * (Nat.log 2 (n + 2) + 1) + c * m1 * eB * (Nat.log 2 (n + 2) + 1) := by
          rw [Nat.add_mul, Nat.add_mul]
        omega
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [compileKPT_NC1, kptEval]
        split_ifs with hlt
        · simp only [hlt, ↓reduceDIte] at h
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery ⟨r.val, hlt⟩
          have hne : p₁.kptSlot ⟨r.val, hlt⟩ ≠ 0 := by
            intro h0; rw [h0] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot ⟨r.val, hlt⟩ = k + 1 :=
            ⟨p₁.kptSlot ⟨r.val, hlt⟩ - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 ⟨r.val, hlt⟩ Y t Z u ψ (by rw [hk]; exact h)
          have hcm : c1 * eB * (Nat.log 2 (n + 2) + 1) ≤
              (c1 + max cφ c2 * m1) * eB * (Nat.log 2 (n + 2) + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
          exact ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))),
            fun f hf' => ⟨(a3 f hf').1, by have := (a3 f hf').2.1; omega,
              le_trans (a3 f hf').2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (by omega))))⟩, a4⟩
        · simp only [hlt, ↓reduceDIte] at h
          have hmem : SOKPTForm.s2 Y t Z u ψ ∈ Δc := List.mem_of_getElem? h
          have htZ : t.hasStrVar Zc = false := by
            have hz := hZ_Δ _ hmem
            simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1.1.1.2
          obtain ⟨a1, a2, a3, a4⟩ := hc2 _ Y t Z u ψ h
          have hfun : (fun U => (updateEnv fenv Zc w U).length) =
              updateEnv (fun U => (fenv U).length) Zc w.length := by
            funext U; by_cases hU : U = Zc <;> simp [updateEnv, hU]
          rw [hfun, evalLen_updateStr_unused Zc w.length ρ _ t htZ] at a1
          have hcm : (c1 + c2 * m1) * eB * (Nat.log 2 (n + 2) + 1) ≤
              (c1 + max cφ c2 * m1) * eB * (Nat.log 2 (n + 2) + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.add_le_add_left (Nat.mul_le_mul_right m1 (le_max_right _ _)) _))
          refine ⟨a1, le_trans a2 (by
              dsimp only [eB']; rw [Nat.mul_assoc]
              exact nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))),
            fun f hf' => ⟨(a3 f hf').1,
              by have hd := (a3 f hf').2.1; rw [hD'add] at hd; omega,
              le_trans (a3 f hf').2.2 (by
                rw [hS'mul]; exact Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (by
                  have := Nat.mul_le_mul_left m1 (le_max_right kφ k2); omega))))⟩, a4⟩
      · have hmem : SOKPTForm.s1 (.bExStr Y t ψ) ∈ Δc := List.mem_of_getElem? h
        have htZ : t.hasStrVar Zc = false := by
          have hz := hZ_Δ _ hmem
          simp only [SOKPTForm.hasStrVar, SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at hz
          exact hz.1.2
        obtain ⟨u1, u2, u3, u4⟩ := hf2 j Y t ψ h
        have hfun : (fun U => (updateEnv fenv Zc w U).length) =
            updateEnv (fun U => (fenv U).length) Zc w.length := by
          funext U; by_cases hU : U = Zc <;> simp [updateEnv, hU]
        rw [hfun, evalLen_updateStr_unused Zc w.length ρ _ t htZ] at u1
        obtain ⟨v1, v2, v3, v4⟩ := hf1 (j + 1) Y t ψ h
        have hlenEq := u1.trans v1.symm
        dsimp only [compileKPT_NC1, kptEval]
        refine ⟨by rw [list_zipWith_length_eq_nc1 _ hlenEq]; exact u1,
          by rw [list_zipWith_length_eq_nc1 _ hlenEq]
             exact le_trans u2 (by
               dsimp only [eB']; rw [Nat.mul_assoc]
               exact nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))),
          fun f hf' => ?_, fun x hx => ?_⟩
        · obtain ⟨a, ha, b, hb, rfl⟩ := list_mem_zipWith_nc1 hf'
          have hcm1 : c1 * eB * (Nat.log 2 (n + 2) + 1) ≤
              (c1 + c2 * m1) * eB * (Nat.log 2 (n + 2) + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
          have hmb := nc1_mux_bound (D := D) (S := S)
            (c1 := c1 + cφ * m1) (d1 := d1 + dφ)
            (c2 := c1 + c2 * m1) (d2 := d1 + d2)
            (k1 := m1 * kφ + k1) (k2 := m1 * k2 + k1) he hS
            ⟨b1, by rw [hD'add] at b2; exact b2, by rw [← hS'mul]; exact b3⟩
            ⟨(u3 a ha).1, by have hd := (u3 a ha).2.1; rw [hD'add] at hd; exact hd,
              by rw [← hS'mul]; exact (u3 a ha).2.2⟩
            ⟨(v3 b hb).1, by have := (v3 b hb).2.1; omega,
              le_trans (v3 b hb).2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (Nat.le_add_left _ _))))⟩
          dsimp only [w] at hmb
          have hcm_tot : max (c1 + cφ * m1) (c1 + c2 * m1) * eB * (Nat.log 2 (n + 2) + 1) ≤
              (c1 + max cφ c2 * m1) * eB * (Nat.log 2 (n + 2) + 1) := by
            refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
            have h1' : cφ * m1 ≤ max cφ c2 * m1 := Nat.mul_le_mul_right m1 (le_max_left _ _)
            have h2' : c2 * m1 ≤ max cφ c2 * m1 := Nat.mul_le_mul_right m1 (le_max_right _ _)
            omega
          refine ⟨hmb.1, by have := hmb.2.1; omega, le_trans hmb.2.2 ?_⟩
          exact Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (by
            have h1' : m1 * kφ ≤ m1 * max kφ k2 := Nat.mul_le_mul_left m1 (le_max_left _ _)
            have h2' : m1 * k2 ≤ m1 * max kφ k2 := Nat.mul_le_mul_left m1 (le_max_right _ _)
            omega)))
        · rw [list_map_zipWith_mux_nc1 (fun g => g.eval x) _
            (satSigmaB0 ρ (updateEnv (σFn x) Yc ((kptEval p₁ ρ (σFn x) (zFn x)).finals 0)) φc)
            (fun a b => by rw [nc1Mux_eval, b4 x hx]) hlenEq, u4 x hx, v4 x hx]
  | @allStrR _ _ Δc Za ua φa _ _ _ hZ_Δ p₁ ih =>
      obtain ⟨c1, d1, l1, k1, h1⟩ := ih
      refine ⟨c1, d1, l1, k1,
        fun n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      let z0 := zEnv ⟨0, by simp [SecondOrderKPTProof.kptRounds]⟩
      have hEnv' : NC1MultiEnvOk n D S (updateEnv fenv Za z0)
          (fun x => updateEnv (σFn x) Za ((zFn x).getD 0 [])) :=
        nc1MultiEnvOk_update hEnv Za z0 (fun x => (zFn x).getD 0 []) (hzB _) (fun x hx => hzE x hx _)
      have hL' : ∀ U, (updateEnv fenv Za z0 U).length ≤ (n + 2) ^ eB := fun U => by
        by_cases hU : U = Za
        · subst hU; rw [updateEnv_same]; exact hzL _
        · rw [updateEnv_ne _ _ hU]; exact hL U
      obtain ⟨hc1, hf1⟩ := h1 n eB D S he hS ρ (updateEnv fenv Za z0)
        (fun x => updateEnv (σFn x) Za ((zFn x).getD 0 []))
        (fun r => zEnv ⟨r.val + 1, by simp [SecondOrderKPTProof.kptRounds]; omega⟩)
        (fun x => (zFn x).drop 1)
        hρ hL' (fun r => hzL _) hEnv' (fun r => hzB _)
        (fun x hx r => by
          have h := hzE x hx ⟨r.val + 1, by simp [SecondOrderKPTProof.kptRounds]; omega⟩
          simpa [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm] using h)
      have hfun : (fun U => (updateEnv fenv Za z0 U).length) =
          updateEnv (fun U => (fenv U).length) Za z0.length := by
        funext U; by_cases hU : U = Za <;> simp [updateEnv, hU]
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [SecondOrderKPTProof.kptSlot] at h
        dsimp only [compileKPT_NC1, kptEval]
        split_ifs with h0
        · simp only [h0, ↓reduceDIte] at h; simp at h
        · simp only [h0, ↓reduceDIte] at h
          let r₁ : Fin p₁.kptRounds :=
            ⟨r.val - 1, by have := r.isLt; simp [SecondOrderKPTProof.kptRounds] at this; omega⟩
          obtain ⟨G, hG, hq⟩ := p₁.kptSlot_isQuery r₁
          have hne : p₁.kptSlot r₁ ≠ 0 := by
            intro hz; rw [hz] at hG; simp at hG; subst hG; cases hq
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r₁ = k + 1 := ⟨p₁.kptSlot r₁ - 1, by omega⟩
          have h' : GetElem?.getElem? (.bAllStr Za ua φa :: Δc) (p₁.kptSlot r₁) =
              some (.s2 Y t Z u ψ) := h
          rw [hk] at h'
          have hmem : SOKPTForm.s2 Y t Z u ψ ∈ Δc := List.mem_of_getElem? h'
          have htZ : t.hasStrVar Za = false := by
            have hz := hZ_Δ _ hmem
            simp only [SOKPTForm.hasStrVar, Bool.or_eq_false_iff] at hz; exact hz.1.1.1.2
          obtain ⟨a1, a2, a3, a4⟩ := hc1 r₁ Y t Z u ψ (by rw [hk]; exact h')
          rw [hfun, evalLen_updateStr_unused Za z0.length ρ _ t htZ] at a1
          exact ⟨a1, a2, a3, a4⟩
      · cases j with
        | zero => simp at h
        | succ j' =>
            dsimp only [compileKPT_NC1, kptEval]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            have hmem : SOKPTForm.s1 (.bExStr Y t ψ) ∈ Δc := List.mem_of_getElem? h
            have htZ : t.hasStrVar Za = false := by
              have hz := hZ_Δ _ hmem
              simp only [SOKPTForm.hasStrVar, SigmaB1Form.hasStrVar, Bool.or_eq_false_iff] at hz
              exact hz.1.2
            obtain ⟨a1, a2, a3, a4⟩ := hf1 (j' + 1) Y t ψ h
            rw [hfun, evalLen_updateStr_unused Za z0.length ρ _ t htZ] at a1
            exact ⟨a1, a2, a3, a4⟩
  | exAllStrR Ye Ze te ue φe F hlen _ _ _ p₁ ih =>
      obtain ⟨c1, d1, l1, k1, h1⟩ := ih
      obtain ⟨cF, dF, lF, kF, hF⟩ := multiNC1CompileSOWit_spec (.strDef F)
      refine ⟨max c1 cF, max d1 dF, max l1 lF, max k1 kF,
        fun n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      obtain ⟨f1, f2, f3, f4⟩ := hF n eB D S he hS ρ fenv σFn hρ hL hEnv
      have hc1m : c1 * eB * (Nat.log 2 (n + 2) + 1) ≤ max c1 cF * eB * (Nat.log 2 (n + 2) + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
      have hcFm : cF * eB * (Nat.log 2 (n + 2) + 1) ≤ max c1 cF * eB * (Nat.log 2 (n + 2) + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [compileKPT_NC1, kptEval]
        split_ifs with h0
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          rw [h0] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s2.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          dsimp only [SOWit.lenTerm] at f1; rw [hlen] at f1
          exact ⟨f1, le_trans f2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))),
            fun g hg => ⟨(f3 g hg).1, by have := (f3 g hg).2.1; omega,
              le_trans (f3 g hg).2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))))⟩,
            f4⟩
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 r Y t Z u ψ (by rw [hk]; exact h)
          exact ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))),
            fun g hg => ⟨(a3 g hg).1, by have := (a3 g hg).2.1; omega,
              le_trans (a3 g hg).2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))))⟩,
            a4⟩
      · cases j with
        | zero => simp at h
        | succ j' =>
            obtain ⟨a1, a2, a3, a4⟩ := hf1 (j' + 1) Y t ψ h
            exact ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))),
              fun g hg => ⟨(a3 g hg).1, by have := (a3 g hg).2.1; omega,
                le_trans (a3 g hg).2.2
                  (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))))⟩,
              a4⟩
  | exAllStrRename Ye We Ze te ue φe _ _ _ _ p₁ ih =>
      obtain ⟨c1, d1, l1, k1, h1⟩ := ih
      obtain ⟨cF, dF, lF, kF, hF⟩ := multiNC1CompileSOWit_spec (.strVarClamp We te)
      refine ⟨max c1 cF, max d1 dF, max l1 lF, max k1 kF,
        fun n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE => ?_⟩
      obtain ⟨hc1, hf1⟩ := h1 n eB D S he hS ρ fenv σFn zEnv zFn hρ hL hzL hEnv hzB hzE
      obtain ⟨f1, f2, f3, f4⟩ := hF n eB D S he hS ρ fenv σFn hρ hL hEnv
      have hc1m : c1 * eB * (Nat.log 2 (n + 2) + 1) ≤ max c1 cF * eB * (Nat.log 2 (n + 2) + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
      have hcFm : cF * eB * (Nat.log 2 (n + 2) + 1) ≤ max c1 cF * eB * (Nat.log 2 (n + 2) + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))
      refine ⟨fun r Y t Z u ψ h => ?_, fun j Y t ψ h => ?_⟩
      · dsimp only [compileKPT_NC1, kptEval]
        split_ifs with h0
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          rw [h0] at h
          simp only [List.getElem?_cons_zero, Option.some.injEq, SOKPTForm.s2.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨f1, le_trans f2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))),
            fun g hg => ⟨(f3 g hg).1, by have := (f3 g hg).2.1; omega,
              le_trans (f3 g hg).2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_right _ _))))⟩,
            f4⟩
        · dsimp only [SecondOrderKPTProof.kptSlot] at h
          obtain ⟨k, hk⟩ : ∃ k, p₁.kptSlot r = k + 1 := ⟨p₁.kptSlot r - 1, by omega⟩
          rw [hk] at h
          obtain ⟨a1, a2, a3, a4⟩ := hc1 r Y t Z u ψ (by rw [hk]; exact h)
          exact ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))),
            fun g hg => ⟨(a3 g hg).1, by have := (a3 g hg).2.1; omega,
              le_trans (a3 g hg).2.2
                (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))))⟩,
            a4⟩
      · cases j with
        | zero => simp at h
        | succ j' =>
            obtain ⟨a1, a2, a3, a4⟩ := hf1 (j' + 1) Y t ψ h
            exact ⟨a1, le_trans a2 (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))),
              fun g hg => ⟨(a3 g hg).1, by have := (a3 g hg).2.1; omega,
                le_trans (a3 g hg).2.2
                  (Nat.mul_le_mul_right S (nc1_pow_mono (Nat.mul_le_mul_left eB (le_max_left _ _))))⟩,
              a4⟩

/-! ## Section 2: Operational `K`-Round `AC⁰`/`TC⁰`/`NC¹` Students & `circuitLBForm` Extraction -/

/-- Concatenates base input word `x` with prior Teacher counterexample history `hist` into a
single flat bit-string passed to a round-`r` KPT circuit family. -/
def kptHistWord (x : Word) (hist : List Word) : Word :=
  x ++ hist.flatten

private theorem flatten_const_len_length (u : Nat) :
    ∀ (hs : List Word), (∀ z ∈ hs, z.length = u) → hs.flatten.length = hs.length * u
  | [], _ => by simp
  | z :: hs, h => by
      simp only [List.flatten_cons, List.length_append, List.length_cons,
        h z List.mem_cons_self, flatten_const_len_length u hs (fun w hw => h w (List.mem_cons_of_mem _ hw))]
      rw [Nat.succ_mul, Nat.add_comm]

private theorem flatten_const_len_slice (u : Nat) :
    ∀ (hs : List Word) (k : Nat), (∀ z ∈ hs, z.length = u) → k < hs.length →
      (hs.flatten.drop (k * u)).take u = hs.getD k []
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | z :: hs, 0, h, _ => by
      simp only [Nat.zero_mul, List.drop_zero, List.flatten_cons, List.getD_eq_getElem?_getD,
        List.getElem?_cons_zero, Option.getD_some]
      rw [List.take_append_of_le_length (le_of_eq (h z List.mem_cons_self).symm),
        ← h z List.mem_cons_self, List.take_length]
  | z :: hs, k + 1, h, hk => by
      simp only [List.flatten_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
        List.drop_append_of_le_length (le_of_eq (h z List.mem_cons_self).symm)]
      have hdrop : z.drop u = [] := List.drop_eq_nil_of_le (le_of_eq (h z List.mem_cons_self))
      rw [hdrop, List.nil_append]
      exact flatten_const_len_slice u hs k (fun w hw => h w (List.mem_cons_of_mem _ hw))
        (Nat.lt_of_succ_lt_succ hk)

/-- Exact bit length of `kptHistWord x hist` when `|x| = xLen`, `hist.length = r`, and every
Teacher word in `hist` has length `uLen`. -/
theorem kptHistWord_length {xLen uLen : Nat} {x : Word} {hist : List Word}
    (hx : x.length = xLen) (hu : ∀ z ∈ hist, z.length = uLen) :
    (kptHistWord x hist).length = xLen + hist.length * uLen := by
  dsimp only [kptHistWord]
  rw [List.length_append, hx, flatten_const_len_length uLen hist hu]

/-- Extracting the prefix of length `xLen` from `kptHistWord x hist` recovers `x`. -/
theorem kptHistWord_head {xLen : Nat} {x : Word} {hist : List Word} (hx : x.length = xLen) :
    ((kptHistWord x hist).drop 0).take xLen = x := by
  dsimp only [kptHistWord]
  rw [List.drop_zero, List.take_append_of_le_length (le_of_eq hx.symm), ← hx, List.take_length]

/-- Extracting slice `k < hist.length` of width `uLen` from `kptHistWord x hist` recovers
`hist.getD k []`. -/
theorem kptHistWord_slice {xLen uLen : Nat} {x : Word} {hist : List Word}
    (hx : x.length = xLen) (hu : ∀ z ∈ hist, z.length = uLen) {k : Nat} (hk : k < hist.length) :
    ((kptHistWord x hist).drop (xLen + k * uLen)).take uLen = hist.getD k [] := by
  dsimp only [kptHistWord]
  rw [← List.drop_drop, List.drop_append_of_le_length (le_of_eq hx.symm)]
  rw [List.drop_eq_nil_of_le (le_of_eq hx), List.nil_append]
  exact flatten_const_len_slice uLen hist k hu hk

/-- Single-variable string environment mapping `v ↦ x` and all other string variables to `[]`. -/
def singleStrVar (v : Nat) (x : Word) : Nat → Word :=
  fun U => if U = v then x else []

/-- Single-variable string-length environment mapping `v ↦ m` and all other string variables to `0`. -/
def singleLenVar (v m : Nat) : Nat → Nat :=
  fun U => if U = v then m else 0

/-- Operational `K`-round XOR-free `AC⁰` KPT Student family over input width `xLen n`, candidate
width `yLen n`, and Teacher-answer width `uLen n`. -/
structure AC0KPTStudent (K : Nat) (xLen yLen uLen : Nat → Nat) where
  -- Uniform constant depth bound across all input sizes and rounds.
  depthBound : Nat
  -- Uniform polynomial exponent for formula symbol size `(n + 2) ^ sizeExp`.
  sizeExp : Nat
  -- Per-slice, per-round XOR-free `AC⁰` bit-formula vector over `xLen n + r * uLen n` wires.
  circuits : (n : Nat) → (r : Fin K) → List (AC02Formula (xLen n + r.val * uLen n))
  -- Output vector length matches `yLen n`.
  len_eq : ∀ n r, (circuits n r).length = yLen n
  -- Every bit-formula is strictly XOR-free (`AC⁰`).
  noXor : ∀ n r, ∀ f ∈ circuits n r, f.hasNoXor = true
  -- Every bit-formula has depth `≤ depthBound`.
  depth_le : ∀ n r, ∀ f ∈ circuits n r, f.depth ≤ depthBound
  -- Every bit-formula has size `≤ (n + 2) ^ sizeExp`.
  size_le : ∀ n r, ∀ f ∈ circuits n r, f.size ≤ (n + 2) ^ sizeExp

/-- Evaluates round `r` of an `AC0KPTStudent` on base input `x` and prior Teacher history `hist`. -/
def AC0KPTStudent.evalRound {K : Nat} {xLen yLen uLen : Nat → Nat}
    (S : AC0KPTStudent K xLen yLen uLen) (n : Nat) (x : Word) (r : Fin K) (hist : List Word) :
    Word :=
  (S.circuits n r).map (·.eval (wordAssignment (kptHistWord x hist)))

/-- Operational `K`-round unit-weight `TC⁰` KPT Student family over input width `xLen n`, candidate
width `yLen n`, and Teacher-answer width `uLen n`. -/
structure TC0KPTStudent (K : Nat) (xLen yLen uLen : Nat → Nat) where
  -- Uniform constant depth bound across all input sizes and rounds.
  depthBound : Nat
  -- Uniform polynomial exponent for gate count `(n + 2) ^ sizeExp`.
  sizeExp : Nat
  -- Per-slice, per-round unit-weight `TC⁰` bit-circuit vector over `xLen n + r * uLen n` wires.
  circuits : (n : Nat) → (r : Fin K) → List TC0Circuit
  -- Output vector length matches `yLen n`.
  len_eq : ∀ n r, (circuits n r).length = yLen n
  -- Every bit-circuit is well-formed with exact `varCount = xLen n + r * uLen n`.
  wellFormed : ∀ n r, ∀ C ∈ circuits n r, C.WellFormed ∧ C.varCount = xLen n + r.val * uLen n
  -- Every bit-circuit has depth `≤ depthBound`.
  depth_le : ∀ n r, ∀ C ∈ circuits n r, C.depth ≤ depthBound
  -- Every bit-circuit has gate count `≤ (n + 2) ^ sizeExp`.
  size_le : ∀ n r, ∀ C ∈ circuits n r, C.gates.length ≤ (n + 2) ^ sizeExp
  -- Every bit-circuit has unit threshold weights (`maxAbsWeight ≤ 1`).
  weight_le : ∀ n r, ∀ C ∈ circuits n r, C.maxAbsWeight ≤ 1

/-- Evaluates round `r` of a `TC0KPTStudent` on base input `x` and prior Teacher history `hist`. -/
def TC0KPTStudent.evalRound {K : Nat} {xLen yLen uLen : Nat → Nat}
    (S : TC0KPTStudent K xLen yLen uLen) (n : Nat) (x : Word) (r : Fin K) (hist : List Word) :
    Word :=
  (S.circuits n r).map (·.eval (kptHistWord x hist))

/-- Operational `K`-round `NC¹` KPT Student family over input width `xLen n`, candidate width
`yLen n`, and Teacher-answer width `uLen n`. -/
structure NC1KPTStudent (K : Nat) (xLen yLen uLen : Nat → Nat) where
  -- Linear logarithmic depth slope `depthCoeff`.
  depthCoeff : Nat
  -- Additive constant depth term `depthConst`.
  depthConst : Nat
  -- Uniform polynomial exponent for formula size `(n + 2) ^ sizeExp`.
  sizeExp : Nat
  -- Per-slice, per-round `NC1Formula` bit-formula vector over `xLen n + r * uLen n` wires.
  circuits : (n : Nat) → (r : Fin K) → List NC1Formula
  -- Output vector length matches `yLen n`.
  len_eq : ∀ n r, (circuits n r).length = yLen n
  -- Every bit-formula is well-formed over `xLen n + r * uLen n` wires.
  wellFormed : ∀ n r, ∀ f ∈ circuits n r, f.WellFormed (xLen n + r.val * uLen n)
  -- Every bit-formula has `O(log n)` depth `≤ depthCoeff * (Nat.log 2 (n + 2) + 1) + depthConst`.
  depth_le : ∀ n r, ∀ f ∈ circuits n r,
    f.depth ≤ depthCoeff * (Nat.log 2 (n + 2) + 1) + depthConst
  -- Every bit-formula has size `≤ (n + 2) ^ sizeExp`.
  size_le : ∀ n r, ∀ f ∈ circuits n r, f.size ≤ (n + 2) ^ sizeExp

/-- Evaluates round `r` of an `NC1KPTStudent` on base input `x` and prior Teacher history `hist`. -/
def NC1KPTStudent.evalRound {K : Nat} {xLen yLen uLen : Nat → Nat}
    (S : NC1KPTStudent K xLen yLen uLen) (n : Nat) (x : Word) (r : Fin K) (hist : List Word) :
    Word :=
  (S.circuits n r).map (·.eval (kptHistWord x hist))

private theorem runAdaptiveKPT_go_congr (K uLen : Nat)
    (fn₁ fn₂ : Fin K → List Word → Word) (τ : Word → Option Word)
    (hτ_len : ∀ y z, τ y = some z → z.length = uLen)
    (heq : ∀ (r : Fin K) (hist : List Word),
      hist.length = r.val → (∀ z ∈ hist, z.length = uLen) → fn₁ r hist = fn₂ r hist) :
    ∀ (rem r : Nat) (_ : r + rem = K) (hist : List Word),
      hist.length = r → (∀ z ∈ hist, z.length = uLen) →
      runAdaptiveKPT.go K fn₁ τ r hist = runAdaptiveKPT.go K fn₂ τ r hist
  | 0, r, hsum, hist, _, _ => by
      have hr : ¬ (r < K) := by omega
      unfold runAdaptiveKPT.go; simp [hr]
  | rem + 1, r, hsum, hist, hlen, hu => by
      have hlt : r < K := by omega
      conv_lhs => unfold runAdaptiveKPT.go
      conv_rhs => unfold runAdaptiveKPT.go
      simp only [hlt, ↓reduceDIte]
      rw [heq ⟨r, hlt⟩ hist hlen hu]
      cases hτ : τ (fn₂ ⟨r, hlt⟩ hist) with
      | none => rfl
      | some z =>
          exact runAdaptiveKPT_go_congr K uLen fn₁ fn₂ τ hτ_len heq rem (r + 1) (by omega)
            (hist ++ [z]) (by simp [hlen]) (fun w hw => by
              simp only [List.mem_append, List.mem_singleton] at hw
              rcases hw with hw' | rfl
              · exact hu w hw'
              · exact hτ_len _ _ hτ)

private theorem runAdaptiveKPT_congr_len {K uLen : Nat}
    {fn₁ fn₂ : Fin K → List Word → Word} {τ : Word → Option Word}
    (hτ_len : ∀ y z, τ y = some z → z.length = uLen)
    (heq : ∀ (r : Fin K) (hist : List Word),
      hist.length = r.val → (∀ z ∈ hist, z.length = uLen) → fn₁ r hist = fn₂ r hist) :
    runAdaptiveKPT K fn₁ τ = runAdaptiveKPT K fn₂ τ :=
  runAdaptiveKPT_go_congr K uLen fn₁ fn₂ τ hτ_len heq K 0 (Nat.zero_add K) [] rfl (by simp)

private theorem pow_le_pow_add_const (n K e : Nat) :
    (n + 2) ^ e + K * (n + 2) ^ e + 2 ≤ (n + 2) ^ (e + K + 2) := by
  have h1 : 1 ≤ (n + 2) ^ e := Nat.pow_pos (by omega)
  have h2 : K + 3 ≤ 2 ^ (K + 2) := by
    induction K with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  have h3 : 2 ^ (K + 2) ≤ (n + 2) ^ (K + 2) := Nat.pow_le_pow_left (by omega) (K + 2)
  have h4 : (n + 2) ^ e + K * (n + 2) ^ e + 2 ≤ (K + 3) * (n + 2) ^ e := by
    have : (K + 3) * (n + 2) ^ e = (n + 2) ^ e + K * (n + 2) ^ e + 2 * (n + 2) ^ e := by
      rw [Nat.add_mul]; omega
    omega
  calc (n + 2) ^ e + K * (n + 2) ^ e + 2
      ≤ (K + 3) * (n + 2) ^ e := h4
    _ ≤ (n + 2) ^ (K + 2) * (n + 2) ^ e := Nat.mul_le_mul_right _ (le_trans h2 h3)
    _ = (n + 2) ^ (e + K + 2) := by rw [← Nat.pow_add, Nat.add_comm (K + 2) e, Nat.add_assoc]

private theorem nat_log2_le_mul_of_le_pow (M n e : Nat) (h : M ≤ (n + 2) ^ e) :
    Nat.log 2 M ≤ e * (Nat.log 2 (n + 2) + 1) := by
  have hlt : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 2)
  have hpow : (n + 2) ^ e ≤ 2 ^ (e * (Nat.log 2 (n + 2) + 1)) := by
    calc (n + 2) ^ e
        ≤ (2 ^ (Nat.log 2 (n + 2) + 1)) ^ e := Nat.pow_le_pow_left (Nat.le_of_lt hlt) e
      _ = 2 ^ (e * (Nat.log 2 (n + 2) + 1)) := by rw [← Nat.pow_mul, Nat.mul_comm]
  calc Nat.log 2 M
      ≤ Nat.log 2 (2 ^ (e * (Nat.log 2 (n + 2) + 1))) := Nat.log_mono_right (le_trans h hpow)
    _ = e * (Nat.log 2 (n + 2) + 1) := Nat.log_pow (by decide) _

private theorem kptSlot_singleton_zero {T : BoundArithTheory} {L : List (Nat × NumTerm)}
    {Γ : List SigmaB0Form} {F : SOKPTForm} (π : SecondOrderKPTProof T L Γ [F])
    (r : Fin π.kptRounds) : π.kptSlot r = 0 := by
  obtain ⟨G, hG, _⟩ := π.kptSlot_isQuery r
  cases hs : π.kptSlot r with
  | zero => rfl
  | succ _ => rw [hs] at hG; simp at hG

private theorem singleStrVar_length_eq (xVar : Nat) (x : Word) :
    (fun U => (singleStrVar xVar x U).length) = singleLenVar xVar x.length := by
  funext U; dsimp only [singleStrVar, singleLenVar]; split_ifs <;> rfl

/-- **`V⁰` KPT Student Witnessing Theorem (`v0_kpt_student_witnessing`):**
every `V⁰` KPT proof of a singleton `Σ^B_2` sentence extracts an operational `π.kptRounds`-round
XOR-free `AC⁰` KPT Student winning against every honest Teacher. -/
theorem v0_kpt_student_witnessing {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form}
    {xVar Y Z : Nat} {t u : NumTerm} {φ : SigmaB0Form}
    (π : SecondOrderKPTProof .v0 L Γ [.s2 Y t Z u φ])
    (ρ : Nat → Nat → Nat) (xLen : Nat → Nat)
    (hYu : u.hasStrVar Y = false)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ xLen n ≤ (n + 2) ^ e0)
    (hL_eval : ∀ n, ∀ p ∈ L,
      singleLenVar xVar (xLen n) p.1 = p.2.evalLen (ρ n) (singleLenVar xVar (xLen n))) :
    let yLen := fun n => t.evalLen (ρ n) (singleLenVar xVar (xLen n))
    let uLen := fun n => u.evalLen (ρ n) (singleLenVar xVar (xLen n))
    ∃ S : AC0KPTStudent π.kptRounds xLen yLen uLen,
      ∀ (n : Nat) (x : Word) (τ : Word → Option Word),
        x.length = xLen n →
        (∀ γ ∈ Γ, satSigmaB0 (ρ n) (singleStrVar xVar x) γ = true) →
        IsHonestSOTeacher (ρ n) (singleStrVar xVar x) Y Z u φ τ →
        ∃ y : Word,
          runAdaptiveKPT π.kptRounds (S.evalRound n x) τ = some y ∧
          y.length = yLen n ∧
          ∀ z : Word, z.length = uLen n →
            satSigmaB0 (ρ n) (updateEnv (updateEnv (singleStrVar xVar x) Y y) Z z) φ = true := by
  intro yLen uLen
  obtain ⟨e0raw, he0raw⟩ := hPoly
  let e0 := max 1 e0raw
  have he0 : ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ xLen n ≤ (n + 2) ^ e0 := fun n =>
    ⟨fun v => le_trans ((he0raw n).1 v) (nc1_pow_mono (le_max_right 1 e0raw)),
     le_trans (he0raw n).2 (nc1_pow_mono (le_max_right 1 e0raw))⟩
  obtain ⟨dP, lP, kP, hP⟩ := compileKPT_AC0_spec π
  let eB := max e0 (e0 * u.polyExp)
  have heB_pos : 1 ≤ eB := le_trans (le_max_left 1 e0raw) (le_max_left _ _)
  have huBound : ∀ n, uLen n ≤ (n + 2) ^ eB := fun n => by
    have hB2 : 2 ≤ (n + 2) ^ e0 :=
      Nat.le_trans (by omega) (Nat.le_self_pow (by dsimp only [e0]; omega) (n + 2))
    have hb := numTerm_evalLen_le_pow_bound u ((n + 2) ^ e0) hB2 (ρ n)
      (singleLenVar xVar (xLen n)) (he0 n).1 (fun U => by
        dsimp only [singleLenVar]; split_ifs; exact (he0 n).2; exact Nat.zero_le _)
    rw [← Nat.pow_mul] at hb
    exact le_trans hb (nc1_pow_mono (le_max_right _ _))
  let mkSenv (n : Nat) (r : Fin π.kptRounds) :
      Nat → List (AC02Formula (xLen n + r.val * uLen n)) :=
    fun U => if U = xVar then ac0InputSlice _ 0 (xLen n) (by omega) else []
  let mkZEnv (n : Nat) (r : Fin π.kptRounds) :
      Fin π.kptRounds → List (AC02Formula (xLen n + r.val * uLen n)) :=
    fun k =>
      if hk : k.val < r.val then
        ac0InputSlice _ (xLen n + k.val * uLen n) (uLen n) (by
          have hmul : (k.val + 1) * uLen n ≤ r.val * uLen n := Nat.mul_le_mul_right _ hk
          rw [Nat.succ_mul] at hmul; omega)
      else []
  let mkσFn (n : Nat) (w : Word) : Nat → Word :=
    singleStrVar xVar ((w.drop 0).take (xLen n))
  let mkZFn (n : Nat) (r : Fin π.kptRounds) (w : Word) : List Word :=
    (List.range r.val).map fun k => (w.drop (xLen n + k * uLen n)).take (uLen n)
  have hSpec : ∀ (n : Nat) (r : Fin π.kptRounds),
      let outs := (compileKPT_AC0 π (ρ n) (mkSenv n r) (mkZEnv n r)).cands r
      outs.length = yLen n ∧
      (∀ f ∈ outs, f.hasNoXor = true ∧ f.depth ≤ dP ∧ f.size ≤ (n + 2) ^ (eB * kP)) ∧
      ∀ w : Word, w.length = xLen n + r.val * uLen n →
        outs.map (·.eval (wordAssignment w)) = (kptEval π (ρ n) (mkσFn n w) (mkZFn n r w)).cands r := by
    intro n r
    let M := xLen n + r.val * uLen n
    have hB2 : 2 ≤ (n + 2) ^ eB :=
      Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
    have hSenvLen : (fun U => (mkSenv n r U).length) = singleLenVar xVar (xLen n) := by
      funext U; dsimp only [mkSenv, singleLenVar]; split_ifs
      · exact (ac0InputSlice_spec M 0 (xLen n) (by omega)).1
      · rfl
    have hEnvOk : AC0EnvOk M 0 1 (mkSenv n r) (mkσFn n) := by
      refine ⟨fun U f hf => ?_, fun w hw U => ?_⟩
      · dsimp only [mkSenv] at hf; split_ifs at hf
        · exact (ac0InputSlice_spec M 0 (xLen n) (by omega)).2.1 f hf
        · cases hf
      · dsimp only [mkSenv, mkσFn, singleStrVar]; split_ifs
        · exact (ac0InputSlice_spec M 0 (xLen n) (by omega)).2.2 w hw
        · rfl
    have hzLen : ∀ k, (mkZEnv n r k).length ≤ (n + 2) ^ eB := fun k => by
      dsimp only [mkZEnv]; split_ifs with hk
      · rw [(ac0InputSlice_spec M _ _ _).1]; exact huBound n
      · exact Nat.zero_le _
    have hzBnd : ∀ k, ∀ f ∈ mkZEnv n r k, f.hasNoXor = true ∧ f.depth ≤ 0 ∧ f.size ≤ 1 := fun k f hf => by
      dsimp only [mkZEnv] at hf; split_ifs at hf
      · exact (ac0InputSlice_spec M _ _ _).2.1 f hf
      · cases hf
    have hzEval : ∀ w : Word, w.length = M → ∀ k : Fin π.kptRounds,
        (mkZEnv n r k).map (·.eval (wordAssignment w)) = (mkZFn n r w).getD k.val [] := fun w hw k => by
      dsimp only [mkZEnv, mkZFn]; split_ifs with hk
      · rw [(ac0InputSlice_spec M _ _ _).2.2 w hw]
        simp [List.getD_eq_getElem?_getD, hk]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    obtain ⟨hc, _⟩ := hP M ((n + 2) ^ eB) 0 1 hB2 le_rfl (ρ n) (mkSenv n r) (mkσFn n)
      (mkZEnv n r) (mkZFn n r)
      (fun v => le_trans ((he0 n).1 v) (nc1_pow_mono (le_max_left _ _)))
      (fun U => by
        rw [show (mkSenv n r U).length = singleLenVar xVar (xLen n) U from congrFun hSenvLen U]
        dsimp only [singleLenVar]; split_ifs
        · exact le_trans (he0 n).2 (nc1_pow_mono (le_max_left _ _))
        · exact Nat.zero_le _)
      hzLen hEnvOk hzBnd hzEval
    obtain ⟨a1, _, a3, a4⟩ := hc r Y t Z u φ (by rw [kptSlot_singleton_zero π r]; rfl)
    rw [hSenvLen] at a1
    refine ⟨a1, fun f hf => ⟨(a3 f hf).1, by have := (a3 f hf).2.1; omega, ?_⟩, a4⟩
    have hsz := (a3 f hf).2.2
    rw [Nat.mul_one, ← Nat.pow_mul] at hsz
    exact hsz
  refine ⟨{
    depthBound := dP
    sizeExp := eB * kP
    circuits := fun n r => (compileKPT_AC0 π (ρ n) (mkSenv n r) (mkZEnv n r)).cands r
    len_eq := fun n r => (hSpec n r).1
    noXor := fun n r f hf => ((hSpec n r).2.1 f hf).1
    depth_le := fun n r f hf => ((hSpec n r).2.1 f hf).2.1
    size_le := fun n r f hf => ((hSpec n r).2.1 f hf).2.2
  }, fun n x τ hx hΓ hτ => ?_⟩
  have hu_eval : ∀ y : Word, u.eval (ρ n) (updateEnv (singleStrVar xVar x) Y y) = uLen n := fun y => by
    dsimp only [NumTerm.eval, uLen]
    have h1 : (fun U => (updateEnv (singleStrVar xVar x) Y y U).length) =
        updateEnv (singleLenVar xVar (xLen n)) Y y.length := by
      funext U; by_cases hU : U = Y
      · subst hU; simp [updateEnv]
      · simp only [updateEnv, hU, ↓reduceIte, singleStrVar, singleLenVar]; split_ifs <;> simp [hx]
    rw [h1, evalLen_updateStr_unused Y y.length (ρ n) _ u hYu]
  have hτ_len : ∀ y z, τ y = some z → z.length = uLen n := fun y z h => by
    have hh := hτ y; rw [h] at hh; exact hh.1.trans (hu_eval y)
  have hEq : runAdaptiveKPT π.kptRounds
      (fun r hist => ((compileKPT_AC0 π (ρ n) (mkSenv n r) (mkZEnv n r)).cands r).map
        (·.eval (wordAssignment (kptHistWord x hist)))) τ =
      runAdaptiveKPT π.kptRounds (fun r hist => (kptEval π (ρ n) (singleStrVar xVar x) hist).cands r) τ := by
    refine runAdaptiveKPT_congr_len hτ_len fun r hist hlen hu => ?_
    have hwl : (kptHistWord x hist).length = xLen n + r.val * uLen n := by
      rw [kptHistWord_length hx hu, hlen]
    rw [(hSpec n r).2.2 (kptHistWord x hist) hwl]
    have hσ_eq : mkσFn n (kptHistWord x hist) = singleStrVar xVar x := by
      dsimp only [mkσFn]; rw [kptHistWord_head hx]
    have hz_eq : mkZFn n r (kptHistWord x hist) = hist := by
      apply List.ext_getElem (by simp [mkZFn, hlen])
      intro k hk1 hk2
      have hkr : k < r.val := by simp [mkZFn] at hk1; exact hk1
      simp only [mkZFn, List.getElem_map, List.getElem_range]
      rw [kptHistWord_slice hx hu (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk2, Option.getD_some]
    rw [hσ_eq, hz_eq]
  have hLen : ∀ p ∈ L, (singleStrVar xVar x p.1).length = p.2.eval (ρ n) (singleStrVar xVar x) := by
    intro p hp
    dsimp only [NumTerm.eval]
    rw [singleStrVar_length_eq, hx]
    have h1 := hL_eval n p hp
    have h2 : (singleStrVar xVar x p.1).length = singleLenVar xVar (xLen n) p.1 := by
      rw [← hx]; exact congrFun (singleStrVar_length_eq xVar x) p.1
    exact h2.trans h1
  obtain ⟨y, hrun, hylen, hwin⟩ := so_kpt_witnessing_s2_singleton π (ρ n) (singleStrVar xVar x) τ hLen hΓ hτ
  refine ⟨y, hEq.trans hrun, ?_, fun z hz => hwin z (hz.trans (hu_eval y).symm)⟩
  dsimp only [NumTerm.eval] at hylen
  rw [singleStrVar_length_eq, hx] at hylen
  exact hylen

/-- **`VTC⁰` KPT Student Witnessing Theorem (`vtc0_kpt_student_witnessing`):**
every `VTC⁰` KPT proof of a singleton `Σ^B_2` sentence extracts an operational `π.kptRounds`-round
unit-weight `TC⁰` KPT Student winning against every honest Teacher. -/
theorem vtc0_kpt_student_witnessing {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form}
    {xVar Y Z : Nat} {t u : NumTerm} {φ : SigmaB0Form}
    (π : SecondOrderKPTProof .vtc0 L Γ [.s2 Y t Z u φ])
    (ρ : Nat → Nat → Nat) (xLen : Nat → Nat)
    (hYu : u.hasStrVar Y = false)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ xLen n ≤ (n + 2) ^ e0)
    (hL_eval : ∀ n, ∀ p ∈ L,
      singleLenVar xVar (xLen n) p.1 = p.2.evalLen (ρ n) (singleLenVar xVar (xLen n))) :
    let yLen := fun n => t.evalLen (ρ n) (singleLenVar xVar (xLen n))
    let uLen := fun n => u.evalLen (ρ n) (singleLenVar xVar (xLen n))
    ∃ S : TC0KPTStudent π.kptRounds xLen yLen uLen,
      ∀ (n : Nat) (x : Word) (τ : Word → Option Word),
        x.length = xLen n →
        (∀ γ ∈ Γ, satSigmaB0 (ρ n) (singleStrVar xVar x) γ = true) →
        IsHonestSOTeacher (ρ n) (singleStrVar xVar x) Y Z u φ τ →
        ∃ y : Word,
          runAdaptiveKPT π.kptRounds (S.evalRound n x) τ = some y ∧
          y.length = yLen n ∧
          ∀ z : Word, z.length = uLen n →
            satSigmaB0 (ρ n) (updateEnv (updateEnv (singleStrVar xVar x) Y y) Z z) φ = true := by
  intro yLen uLen
  obtain ⟨e0raw, he0raw⟩ := hPoly
  let e0 := max 1 e0raw
  have he0 : ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ xLen n ≤ (n + 2) ^ e0 := fun n =>
    ⟨fun v => le_trans ((he0raw n).1 v) (nc1_pow_mono (le_max_right 1 e0raw)),
     le_trans (he0raw n).2 (nc1_pow_mono (le_max_right 1 e0raw))⟩
  obtain ⟨dP, lP, kP, hP⟩ := compileKPT_TC0_spec π
  let eB := max e0 (e0 * u.polyExp)
  have heB_pos : 1 ≤ eB := le_trans (le_max_left 1 e0raw) (le_max_left _ _)
  have huBound : ∀ n, uLen n ≤ (n + 2) ^ eB := fun n => by
    have hB2 : 2 ≤ (n + 2) ^ e0 :=
      Nat.le_trans (by omega) (Nat.le_self_pow (by dsimp only [e0]; omega) (n + 2))
    have hb := numTerm_evalLen_le_pow_bound u ((n + 2) ^ e0) hB2 (ρ n)
      (singleLenVar xVar (xLen n)) (he0 n).1 (fun U => by
        dsimp only [singleLenVar]; split_ifs; exact (he0 n).2; exact Nat.zero_le _)
    rw [← Nat.pow_mul] at hb
    exact le_trans hb (nc1_pow_mono (le_max_right _ _))
  let mkSenv (n : Nat) (r : Fin π.kptRounds) : Nat → List TC0Circuit :=
    fun U => if U = xVar then tc0InputSlice (xLen n + r.val * uLen n) 0 (xLen n) else []
  let mkZEnv (n : Nat) (r : Fin π.kptRounds) : Fin π.kptRounds → List TC0Circuit :=
    fun k =>
      if k.val < r.val then
        tc0InputSlice (xLen n + r.val * uLen n) (xLen n + k.val * uLen n) (uLen n)
      else []
  let mkσFn (n : Nat) (w : Word) : Nat → Word :=
    singleStrVar xVar ((w.drop 0).take (xLen n))
  let mkZFn (n : Nat) (r : Fin π.kptRounds) (w : Word) : List Word :=
    (List.range r.val).map fun k => (w.drop (xLen n + k * uLen n)).take (uLen n)
  have hSpec : ∀ (n : Nat) (r : Fin π.kptRounds),
      let M := xLen n + r.val * uLen n
      let outs := (compileKPT_TC0 M π (ρ n) (mkSenv n r) (mkZEnv n r)).cands r
      outs.length = yLen n ∧
      (∀ C ∈ outs, C.WellFormed ∧ C.varCount = M ∧ C.depth ≤ dP ∧
        C.gates.length ≤ (n + 2) ^ (eB * kP) ∧ C.maxAbsWeight ≤ 1) ∧
      ∀ w : Word, w.length = M →
        outs.map (·.eval w) = (kptEval π (ρ n) (mkσFn n w) (mkZFn n r w)).cands r := by
    intro n r
    let M := xLen n + r.val * uLen n
    have hB2 : 2 ≤ (n + 2) ^ eB :=
      Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
    have hSenvLen : (fun U => (mkSenv n r U).length) = singleLenVar xVar (xLen n) := by
      funext U; dsimp only [mkSenv, singleLenVar]; split_ifs
      · exact (tc0InputSlice_spec M 0 (xLen n) (by omega)).1
      · rfl
    have hEnvOk : TC0MultiEnvOk M 0 1 (mkSenv n r) (mkσFn n) := by
      refine ⟨fun U C hC => ?_, fun w hw U => ?_⟩
      · dsimp only [mkSenv] at hC; split_ifs at hC
        · exact (tc0InputSlice_spec M 0 (xLen n) (by omega)).2.1 C hC
        · cases hC
      · dsimp only [mkSenv, mkσFn, singleStrVar]; split_ifs
        · exact (tc0InputSlice_spec M 0 (xLen n) (by omega)).2.2 w hw
        · rfl
    have hzLen : ∀ k, (mkZEnv n r k).length ≤ (n + 2) ^ eB := fun k => by
      dsimp only [mkZEnv]; split_ifs with hk
      · have hmul : (k.val + 1) * uLen n ≤ r.val * uLen n := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at hmul
        rw [(tc0InputSlice_spec M _ _ (by omega)).1]; exact huBound n
      · exact Nat.zero_le _
    have hzBnd : ∀ k, ∀ C ∈ mkZEnv n r k, C.WellFormed ∧ C.varCount = M ∧ C.depth ≤ 0 ∧
        C.gates.length ≤ 1 ∧ C.maxAbsWeight ≤ 1 := fun k C hC => by
      dsimp only [mkZEnv] at hC; split_ifs at hC with hk
      · have hmul : (k.val + 1) * uLen n ≤ r.val * uLen n := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at hmul
        exact (tc0InputSlice_spec M _ _ (by omega)).2.1 C hC
      · cases hC
    have hzEval : ∀ w : Word, w.length = M → ∀ k : Fin π.kptRounds,
        (mkZEnv n r k).map (·.eval w) = (mkZFn n r w).getD k.val [] := fun w hw k => by
      dsimp only [mkZEnv, mkZFn]; split_ifs with hk
      · have hmul : (k.val + 1) * uLen n ≤ r.val * uLen n := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at hmul
        rw [(tc0InputSlice_spec M _ _ (by omega)).2.2 w hw]
        simp [List.getD_eq_getElem?_getD, hk]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    obtain ⟨hc, _⟩ := hP M ((n + 2) ^ eB) 0 1 hB2 le_rfl (ρ n) (mkSenv n r) (mkσFn n)
      (mkZEnv n r) (mkZFn n r)
      (fun v => le_trans ((he0 n).1 v) (nc1_pow_mono (le_max_left _ _)))
      (fun U => by
        rw [show (mkSenv n r U).length = singleLenVar xVar (xLen n) U from congrFun hSenvLen U]
        dsimp only [singleLenVar]; split_ifs
        · exact le_trans (he0 n).2 (nc1_pow_mono (le_max_left _ _))
        · exact Nat.zero_le _)
      hzLen hEnvOk hzBnd hzEval
    obtain ⟨a1, _, a3, a4⟩ := hc r Y t Z u φ (by rw [kptSlot_singleton_zero π r]; rfl)
    rw [hSenvLen] at a1
    refine ⟨a1, fun C hC => ⟨(a3 C hC).1, (a3 C hC).2.1, by have := (a3 C hC).2.2.1; omega, ?_,
      (a3 C hC).2.2.2.2⟩, a4⟩
    have hsz := (a3 C hC).2.2.2.1
    rw [Nat.mul_one, ← Nat.pow_mul] at hsz
    exact hsz
  refine ⟨{
    depthBound := dP
    sizeExp := eB * kP
    circuits := fun n r => (compileKPT_TC0 (xLen n + r.val * uLen n) π (ρ n) (mkSenv n r) (mkZEnv n r)).cands r
    len_eq := fun n r => (hSpec n r).1
    wellFormed := fun n r C hC => ⟨((hSpec n r).2.1 C hC).1, ((hSpec n r).2.1 C hC).2.1⟩
    depth_le := fun n r C hC => ((hSpec n r).2.1 C hC).2.2.1
    size_le := fun n r C hC => ((hSpec n r).2.1 C hC).2.2.2.1
    weight_le := fun n r C hC => ((hSpec n r).2.1 C hC).2.2.2.2
  }, fun n x τ hx hΓ hτ => ?_⟩
  have hu_eval : ∀ y : Word, u.eval (ρ n) (updateEnv (singleStrVar xVar x) Y y) = uLen n := fun y => by
    dsimp only [NumTerm.eval, uLen]
    have h1 : (fun U => (updateEnv (singleStrVar xVar x) Y y U).length) =
        updateEnv (singleLenVar xVar (xLen n)) Y y.length := by
      funext U; by_cases hU : U = Y
      · subst hU; simp [updateEnv]
      · simp only [updateEnv, hU, ↓reduceIte, singleStrVar, singleLenVar]; split_ifs <;> simp [hx]
    rw [h1, evalLen_updateStr_unused Y y.length (ρ n) _ u hYu]
  have hτ_len : ∀ y z, τ y = some z → z.length = uLen n := fun y z h => by
    have hh := hτ y; rw [h] at hh; exact hh.1.trans (hu_eval y)
  have hEq : runAdaptiveKPT π.kptRounds
      (fun r hist => ((compileKPT_TC0 (xLen n + r.val * uLen n) π (ρ n) (mkSenv n r) (mkZEnv n r)).cands r).map
        (·.eval (kptHistWord x hist))) τ =
      runAdaptiveKPT π.kptRounds (fun r hist => (kptEval π (ρ n) (singleStrVar xVar x) hist).cands r) τ := by
    refine runAdaptiveKPT_congr_len hτ_len fun r hist hlen hu => ?_
    have hwl : (kptHistWord x hist).length = xLen n + r.val * uLen n := by
      rw [kptHistWord_length hx hu, hlen]
    rw [(hSpec n r).2.2 (kptHistWord x hist) hwl]
    have hσ_eq : mkσFn n (kptHistWord x hist) = singleStrVar xVar x := by
      dsimp only [mkσFn]; rw [kptHistWord_head hx]
    have hz_eq : mkZFn n r (kptHistWord x hist) = hist := by
      apply List.ext_getElem (by simp [mkZFn, hlen])
      intro k hk1 hk2
      have hkr : k < r.val := by simp [mkZFn] at hk1; exact hk1
      simp only [mkZFn, List.getElem_map, List.getElem_range]
      rw [kptHistWord_slice hx hu (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk2, Option.getD_some]
    rw [hσ_eq, hz_eq]
  have hLen : ∀ p ∈ L, (singleStrVar xVar x p.1).length = p.2.eval (ρ n) (singleStrVar xVar x) := by
    intro p hp
    dsimp only [NumTerm.eval]
    rw [singleStrVar_length_eq, hx]
    have h1 := hL_eval n p hp
    have h2 : (singleStrVar xVar x p.1).length = singleLenVar xVar (xLen n) p.1 := by
      rw [← hx]; exact congrFun (singleStrVar_length_eq xVar x) p.1
    exact h2.trans h1
  obtain ⟨y, hrun, hylen, hwin⟩ := so_kpt_witnessing_s2_singleton π (ρ n) (singleStrVar xVar x) τ hLen hΓ hτ
  refine ⟨y, hEq.trans hrun, ?_, fun z hz => hwin z (hz.trans (hu_eval y).symm)⟩
  dsimp only [NumTerm.eval] at hylen
  rw [singleStrVar_length_eq, hx] at hylen
  exact hylen

/-- **`VNC¹` KPT Student Witnessing Theorem (`vnc1_kpt_student_witnessing`):**
every `VNC¹` KPT proof of a singleton `Σ^B_2` sentence extracts an operational `π.kptRounds`-round
`O(log n)`-depth `NC¹` KPT Student winning against every honest Teacher. -/
theorem vnc1_kpt_student_witnessing {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form}
    {xVar Y Z : Nat} {t u : NumTerm} {φ : SigmaB0Form}
    (π : SecondOrderKPTProof .vnc1 L Γ [.s2 Y t Z u φ])
    (ρ : Nat → Nat → Nat) (xLen : Nat → Nat)
    (hYu : u.hasStrVar Y = false)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ xLen n ≤ (n + 2) ^ e0)
    (hL_eval : ∀ n, ∀ p ∈ L,
      singleLenVar xVar (xLen n) p.1 = p.2.evalLen (ρ n) (singleLenVar xVar (xLen n))) :
    let yLen := fun n => t.evalLen (ρ n) (singleLenVar xVar (xLen n))
    let uLen := fun n => u.evalLen (ρ n) (singleLenVar xVar (xLen n))
    ∃ S : NC1KPTStudent π.kptRounds xLen yLen uLen,
      ∀ (n : Nat) (x : Word) (τ : Word → Option Word),
        x.length = xLen n →
        (∀ γ ∈ Γ, satSigmaB0 (ρ n) (singleStrVar xVar x) γ = true) →
        IsHonestSOTeacher (ρ n) (singleStrVar xVar x) Y Z u φ τ →
        ∃ y : Word,
          runAdaptiveKPT π.kptRounds (S.evalRound n x) τ = some y ∧
          y.length = yLen n ∧
          ∀ z : Word, z.length = uLen n →
            satSigmaB0 (ρ n) (updateEnv (updateEnv (singleStrVar xVar x) Y y) Z z) φ = true := by
  intro yLen uLen
  obtain ⟨e0raw, he0raw⟩ := hPoly
  let e0 := max 1 e0raw
  have he0 : ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ xLen n ≤ (n + 2) ^ e0 := fun n =>
    ⟨fun v => le_trans ((he0raw n).1 v) (nc1_pow_mono (le_max_right 1 e0raw)),
     le_trans (he0raw n).2 (nc1_pow_mono (le_max_right 1 e0raw))⟩
  obtain ⟨cP, dP, lP, kP, hP⟩ := compileKPT_NC1_spec π
  let eB := max e0 (e0 * u.polyExp)
  have heB_pos : 1 ≤ eB := le_trans (le_max_left 1 e0raw) (le_max_left _ _)
  have huBound : ∀ n, uLen n ≤ (n + 2) ^ eB := fun n => by
    have hB2 : 2 ≤ (n + 2) ^ e0 :=
      Nat.le_trans (by omega) (Nat.le_self_pow (by dsimp only [e0]; omega) (n + 2))
    have hb := numTerm_evalLen_le_pow_bound u ((n + 2) ^ e0) hB2 (ρ n)
      (singleLenVar xVar (xLen n)) (he0 n).1 (fun U => by
        dsimp only [singleLenVar]; split_ifs; exact (he0 n).2; exact Nat.zero_le _)
    rw [← Nat.pow_mul] at hb
    exact le_trans hb (nc1_pow_mono (le_max_right _ _))
  -- For `compileKPT_NC1_spec`, input length is `M = xLen n + r * uLen n`, and we need `M + 2`
  -- to dominate `n + 2` only for `ρ`/`senv`/`zEnv`. Since `M + 2` may be `< n + 2`, note that
  -- `(n + 2) ^ eB ≤ (M + 2) ^ eB` holds whenever `n ≤ M`; to avoid assuming `n ≤ M`,
  -- we pad the NC1 formula domain to `max M n` and restrict back (identity on `< M`).
  let eM := eB + π.kptRounds + 2
  let mkFenv (n : Nat) : Nat → List NC1Formula :=
    fun U => if U = xVar then nc1InputSlice 0 (xLen n) else []
  let mkZEnv (n : Nat) (r : Fin π.kptRounds) : Fin π.kptRounds → List NC1Formula :=
    fun k =>
      if k.val < r.val then nc1InputSlice (xLen n + k.val * uLen n) (uLen n) else []
  let mkσFn (n : Nat) (w : Word) : Nat → Word :=
    singleStrVar xVar ((w.drop 0).take (xLen n))
  let mkZFn (n : Nat) (r : Fin π.kptRounds) (w : Word) : List Word :=
    (List.range r.val).map fun k => (w.drop (xLen n + k * uLen n)).take (uLen n)
  have hSpec : ∀ (n : Nat) (r : Fin π.kptRounds),
      let M := xLen n + r.val * uLen n
      let outs := (compileKPT_NC1 π (ρ n) (mkFenv n) (mkZEnv n r)).cands r
      outs.length = yLen n ∧
      (∀ f ∈ outs, f.WellFormed M ∧
        f.depth ≤ cP * eB * (eM + 1) * (Nat.log 2 (n + 2) + 1) + dP ∧
        f.size ≤ (n + 2) ^ (eM * (eB * kP))) ∧
      ∀ w : Word, w.length = M →
        outs.map (·.eval w) = (kptEval π (ρ n) (mkσFn n w) (mkZFn n r w)).cands r := by
    intro n r
    let M := xLen n + r.val * uLen n
    let M' := max M n
    have hMle : M + 2 ≤ (n + 2) ^ eM := by
      have h1 : xLen n ≤ (n + 2) ^ eB := le_trans (he0 n).2 (nc1_pow_mono (le_max_left _ _))
      have h2 : r.val * uLen n ≤ π.kptRounds * (n + 2) ^ eB :=
        Nat.mul_le_mul (Nat.le_of_lt r.isLt) (huBound n)
      exact le_trans (by dsimp only [M]; omega) (pow_le_pow_add_const n π.kptRounds eB)
    have hM'le : M' + 2 ≤ (n + 2) ^ eM := by
      dsimp only [M']
      rcases le_total M n with hle | hge
      · rw [Nat.max_eq_right hle]
        exact Nat.le_self_pow (by dsimp only [eM]; omega) (n + 2)
      · rw [Nat.max_eq_left hge]; exact hMle
    have hNleM' : n + 2 ≤ M' + 2 := by dsimp only [M']; omega
    have hFenvLen : (fun U => (mkFenv n U).length) = singleLenVar xVar (xLen n) := by
      funext U; dsimp only [mkFenv, singleLenVar]; split_ifs
      · exact (nc1InputSlice_spec M 0 (xLen n) (by omega)).1
      · rfl
    have hEnvOkM : NC1MultiEnvOk M 0 1 (mkFenv n) (mkσFn n) := by
      refine ⟨fun U f hf => ?_, fun w hw U => ?_⟩
      · dsimp only [mkFenv] at hf; split_ifs at hf
        · exact (nc1InputSlice_spec M 0 (xLen n) (by omega)).2.1 f hf
        · cases hf
      · dsimp only [mkFenv, mkσFn, singleStrVar]; split_ifs
        · exact (nc1InputSlice_spec M 0 (xLen n) (by omega)).2.2 w hw
        · rfl
    have hEnvOkM' : NC1MultiEnvOk M' 0 1 (mkFenv n) (mkσFn n) := by
      refine ⟨fun U f hf => ?_, fun w hw U => ?_⟩
      · dsimp only [mkFenv] at hf; split_ifs at hf
        · exact (nc1InputSlice_spec M' 0 (xLen n) (by dsimp only [M', M]; omega)).2.1 f hf
        · cases hf
      · dsimp only [mkFenv, mkσFn, singleStrVar]; split_ifs
        · exact (nc1InputSlice_spec M' 0 (xLen n) (by dsimp only [M', M]; omega)).2.2 w hw
        · rfl
    have hPowNleM : ∀ m, (n + 2) ^ eB ≤ (m + 2) ^ (eB * (n + 2)) := fun m => by
      have hlin : n + 2 ≤ 2 ^ (n + 2) := Nat.le_of_lt (Nat.lt_two_pow_self)
      have h2m : 2 ^ (n + 2) ≤ (m + 2) ^ (n + 2) := Nat.pow_le_pow_left (by omega) (n + 2)
      calc (n + 2) ^ eB
          ≤ ((m + 2) ^ (n + 2)) ^ eB := Nat.pow_le_pow_left (le_trans hlin h2m) eB
        _ = (m + 2) ^ (eB * (n + 2)) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have hzLenN : ∀ k, (mkZEnv n r k).length ≤ (n + 2) ^ eB := fun k => by
      dsimp only [mkZEnv]; split_ifs with hk
      · have hmul : (k.val + 1) * uLen n ≤ r.val * uLen n := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at hmul
        rw [(nc1InputSlice_spec M _ _ (by omega)).1]; exact huBound n
      · exact Nat.zero_le _
    have hzBndM : ∀ k, ∀ f ∈ mkZEnv n r k, f.WellFormed M ∧ f.depth ≤ 0 ∧ f.size ≤ 1 := fun k f hf => by
      dsimp only [mkZEnv] at hf; split_ifs at hf with hk
      · have hmul : (k.val + 1) * uLen n ≤ r.val * uLen n := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at hmul
        exact (nc1InputSlice_spec M _ _ (by omega)).2.1 f hf
      · cases hf
    have hzBndM' : ∀ k, ∀ f ∈ mkZEnv n r k, f.WellFormed M' ∧ f.depth ≤ 0 ∧ f.size ≤ 1 := fun k f hf => by
      dsimp only [mkZEnv] at hf; split_ifs at hf with hk
      · have hmul : (k.val + 1) * uLen n ≤ r.val * uLen n := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at hmul
        exact (nc1InputSlice_spec M' _ _ (by dsimp only [M', M]; omega)).2.1 f hf
      · cases hf
    have hzEval : ∀ (m : Nat) (_hm : M ≤ m) (w : Word), w.length = m → ∀ k : Fin π.kptRounds,
        (mkZEnv n r k).map (·.eval w) = (mkZFn n r w).getD k.val [] := fun m hm w hw k => by
      dsimp only [mkZEnv, mkZFn]; split_ifs with hk
      · have hmul : (k.val + 1) * uLen n ≤ r.val * uLen n := Nat.mul_le_mul_right _ hk
        rw [Nat.succ_mul] at hmul
        rw [(nc1InputSlice_spec m _ _ (by dsimp only [M] at hm; omega)).2.2 w hw]
        simp [List.getD_eq_getElem?_getD, hk]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
    -- Call 1 at `M` with `eB_loc := eB * (n + 2)` gives `WellFormed M` and exact `eval` on `M`.
    obtain ⟨hcM, _⟩ := hP M (eB * (n + 2)) 0 1 (Nat.mul_pos heB_pos (by omega)) le_rfl
      (ρ n) (mkFenv n) (mkσFn n) (mkZEnv n r) (mkZFn n r)
      (fun v => le_trans (le_trans ((he0 n).1 v) (nc1_pow_mono (le_max_left _ _))) (hPowNleM M))
      (fun U => by
        rw [show (mkFenv n U).length = singleLenVar xVar (xLen n) U from congrFun hFenvLen U]
        dsimp only [singleLenVar]; split_ifs
        · exact le_trans (le_trans (he0 n).2 (nc1_pow_mono (le_max_left _ _))) (hPowNleM M)
        · exact Nat.zero_le _)
      (fun k => le_trans (hzLenN k) (hPowNleM M)) hEnvOkM hzBndM (hzEval M le_rfl)
    -- Call 2 at `M'` with `eB` gives tight `O(log n)` depth and `(n + 2) ^ (eM * (eB * kP))` size.
    obtain ⟨hcM', _⟩ := hP M' eB 0 1 heB_pos le_rfl
      (ρ n) (mkFenv n) (mkσFn n) (mkZEnv n r) (mkZFn n r)
      (fun v => le_trans (le_trans ((he0 n).1 v) (nc1_pow_mono (le_max_left _ _)))
        (Nat.pow_le_pow_left hNleM' eB))
      (fun U => by
        rw [show (mkFenv n U).length = singleLenVar xVar (xLen n) U from congrFun hFenvLen U]
        dsimp only [singleLenVar]; split_ifs
        · exact le_trans (le_trans (he0 n).2 (nc1_pow_mono (le_max_left _ _)))
            (Nat.pow_le_pow_left hNleM' eB)
        · exact Nat.zero_le _)
      (fun k => le_trans (hzLenN k) (Nat.pow_le_pow_left hNleM' eB)) hEnvOkM' hzBndM'
      (hzEval M' (le_max_left M n))
    obtain ⟨a1, _, a3M, a4M⟩ := hcM r Y t Z u φ (by rw [kptSlot_singleton_zero π r]; rfl)
    obtain ⟨_, _, a3M', _⟩ := hcM' r Y t Z u φ (by rw [kptSlot_singleton_zero π r]; rfl)
    rw [hFenvLen] at a1
    refine ⟨a1, fun f hf => ⟨(a3M f hf).1, ?_, ?_⟩, a4M⟩
    · have hd := (a3M' f hf).2.1
      have hlog := nat_log2_le_mul_of_le_pow (M' + 2) n eM hM'le
      have hlog1 : Nat.log 2 (M' + 2) + 1 ≤ (eM + 1) * (Nat.log 2 (n + 2) + 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hmul : cP * eB * (Nat.log 2 (M' + 2) + 1) ≤
          cP * eB * (eM + 1) * (Nat.log 2 (n + 2) + 1) := by
        rw [Nat.mul_assoc (cP * eB)]; exact Nat.mul_le_mul_left _ hlog1
      omega
    · have hs := (a3M' f hf).2.2
      rw [Nat.mul_one] at hs
      calc f.size
          ≤ (M' + 2) ^ (eB * kP) := hs
        _ ≤ ((n + 2) ^ eM) ^ (eB * kP) := Nat.pow_le_pow_left hM'le _
        _ = (n + 2) ^ (eM * (eB * kP)) := by rw [← Nat.pow_mul]
  refine ⟨{
    depthCoeff := cP * eB * (eM + 1)
    depthConst := dP
    sizeExp := eM * (eB * kP)
    circuits := fun n r => (compileKPT_NC1 π (ρ n) (mkFenv n) (mkZEnv n r)).cands r
    len_eq := fun n r => (hSpec n r).1
    wellFormed := fun n r f hf => ((hSpec n r).2.1 f hf).1
    depth_le := fun n r f hf => ((hSpec n r).2.1 f hf).2.1
    size_le := fun n r f hf => ((hSpec n r).2.1 f hf).2.2
  }, fun n x τ hx hΓ hτ => ?_⟩
  have hu_eval : ∀ y : Word, u.eval (ρ n) (updateEnv (singleStrVar xVar x) Y y) = uLen n := fun y => by
    dsimp only [NumTerm.eval, uLen]
    have h1 : (fun U => (updateEnv (singleStrVar xVar x) Y y U).length) =
        updateEnv (singleLenVar xVar (xLen n)) Y y.length := by
      funext U; by_cases hU : U = Y
      · subst hU; simp [updateEnv]
      · simp only [updateEnv, hU, ↓reduceIte, singleStrVar, singleLenVar]; split_ifs <;> simp [hx]
    rw [h1, evalLen_updateStr_unused Y y.length (ρ n) _ u hYu]
  have hτ_len : ∀ y z, τ y = some z → z.length = uLen n := fun y z h => by
    have hh := hτ y; rw [h] at hh; exact hh.1.trans (hu_eval y)
  have hEq : runAdaptiveKPT π.kptRounds
      (fun r hist => ((compileKPT_NC1 π (ρ n) (mkFenv n) (mkZEnv n r)).cands r).map
        (·.eval (kptHistWord x hist))) τ =
      runAdaptiveKPT π.kptRounds (fun r hist => (kptEval π (ρ n) (singleStrVar xVar x) hist).cands r) τ := by
    refine runAdaptiveKPT_congr_len hτ_len fun r hist hlen hu => ?_
    have hwl : (kptHistWord x hist).length = xLen n + r.val * uLen n := by
      rw [kptHistWord_length hx hu, hlen]
    rw [(hSpec n r).2.2 (kptHistWord x hist) hwl]
    have hσ_eq : mkσFn n (kptHistWord x hist) = singleStrVar xVar x := by
      dsimp only [mkσFn]; rw [kptHistWord_head hx]
    have hz_eq : mkZFn n r (kptHistWord x hist) = hist := by
      apply List.ext_getElem (by simp [mkZFn, hlen])
      intro k hk1 hk2
      have hkr : k < r.val := by simp [mkZFn] at hk1; exact hk1
      simp only [mkZFn, List.getElem_map, List.getElem_range]
      rw [kptHistWord_slice hx hu (by omega), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hk2, Option.getD_some]
    rw [hσ_eq, hz_eq]
  have hLen : ∀ p ∈ L, (singleStrVar xVar x p.1).length = p.2.eval (ρ n) (singleStrVar xVar x) := by
    intro p hp
    dsimp only [NumTerm.eval]
    rw [singleStrVar_length_eq, hx]
    have h1 := hL_eval n p hp
    have h2 : (singleStrVar xVar x p.1).length = singleLenVar xVar (xLen n) p.1 := by
      rw [← hx]; exact congrFun (singleStrVar_length_eq xVar x) p.1
    exact h2.trans h1
  obtain ⟨y, hrun, hylen, hwin⟩ := so_kpt_witnessing_s2_singleton π (ρ n) (singleStrVar xVar x) τ hLen hΓ hτ
  refine ⟨y, hEq.trans hrun, ?_, fun z hz => hwin z (hz.trans (hu_eval y).symm)⟩
  dsimp only [NumTerm.eval] at hylen
  rw [singleStrVar_length_eq, hx] at hylen
  exact hylen

/-- Prenex `Σ^B_2` succedent formula `circuitLBBodyS2` matching the inner body of `circuitLBForm`:
`∃ X (|X| = nTerm), ∀ W (|W| = sTerm), validEvalTraceForm(C, X, W) → outputBit(W) ≠ fBit(X)`. -/
def circuitLBBodyS2 (cVar xVar wVar : Nat) (nTerm sTerm : NumTerm) (fBit : SigmaB0Form) :
    SOKPTForm :=
  let vBase := max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1
  .s2 xVar nTerm wVar sTerm
    (.imp (validEvalTraceForm cVar xVar wVar nTerm sTerm vBase)
      (.neg (.iff (outputBitForm wVar sTerm vBase) fBit)))

/-- Honest evaluation-trace Teacher for circuit `C` against target function `f`: returns `some
(C.evalTrace x)` whenever `C.eval x = f x` (refuting candidate `x`), and `none` whenever
`C.eval x ≠ f x` (conceding that `x` witnesses `C ≠ f`). -/
def circuitEvalTeacher (C : BoolCircuitDAG) (f : Word → Bool) (x : Word) : Option Word :=
  if C.eval x = f x then some (C.evalTrace x) else none

private theorem circuitEvalTeacher_honest {cVar xVar wVar : Nat}
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm} (hcn : nTerm.hasStrVar cVar = false) (hcs : sTerm.hasStrVar cVar = false)
    (hxn : nTerm.hasStrVar xVar = false) (hxs : sTerm.hasStrVar xVar = false)
    (hwn : nTerm.hasStrVar wVar = false) (hws : sTerm.hasStrVar wVar = false)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat) (C : BoolCircuitDAG) (hCwf : C.WellFormed)
    (hCn : C.varCount = nTerm.eval ρ (fun _ => []))
    (hCs : C.gates.length = sTerm.eval ρ (fun _ => [])) (hsPos : 1 ≤ C.gates.length)
    (hf_eval : ∀ x : Word, satSigmaB0 ρ (updateEnv (fun _ => []) xVar x) fBit = f x) :
    let vBase := max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1
    let σC := singleStrVar cVar (encodeBoolCircuit C)
    IsHonestSOTeacher ρ σC xVar wVar sTerm
      (.imp (validEvalTraceForm cVar xVar wVar nTerm sTerm vBase)
        (.neg (.iff (outputBitForm wVar sTerm vBase) fBit)))
      (circuitEvalTeacher C f) := by
  intro vBase σC y
  have hnB : nTerm.maxVar < vBase := by dsimp only [vBase]; omega
  have hsB : sTerm.maxVar < vBase := by dsimp only [vBase]; omega
  have hσC_eq : σC = updateEnv (fun _ => []) cVar (encodeBoolCircuit C) := by
    funext U; rfl
  have hEvalN : ∀ w, nTerm.eval ρ (updateEnv (updateEnv σC xVar y) wVar w) = C.varCount := fun w => by
    rw [hCn, hσC_eq]; dsimp only [NumTerm.eval]
    have h1 : (fun U => (updateEnv (updateEnv (updateEnv (fun _ => []) cVar (encodeBoolCircuit C))
        xVar y) wVar w U).length) =
        updateEnv (updateEnv (updateEnv (fun _ => 0) cVar (encodeBoolCircuit C).length)
          xVar y.length) wVar w.length := by
      funext U; simp only [updateEnv]; split_ifs <;> rfl
    rw [h1, evalLen_updateStr_unused wVar _ ρ _ nTerm hwn,
      evalLen_updateStr_unused xVar _ ρ _ nTerm hxn,
      evalLen_updateStr_unused cVar _ ρ _ nTerm hcn]; rfl
  have hEvalS_y : sTerm.eval ρ (updateEnv σC xVar y) = C.gates.length := by
    rw [hCs, hσC_eq]; dsimp only [NumTerm.eval]
    have h1 : (fun U => (updateEnv (updateEnv (fun _ => []) cVar (encodeBoolCircuit C)) xVar y U).length) =
        updateEnv (updateEnv (fun _ => 0) cVar (encodeBoolCircuit C).length) xVar y.length := by
      funext U; simp only [updateEnv]; split_ifs <;> rfl
    rw [h1, evalLen_updateStr_unused xVar _ ρ _ sTerm hxs,
      evalLen_updateStr_unused cVar _ ρ _ sTerm hcs]; rfl
  have hEvalS : ∀ w, sTerm.eval ρ (updateEnv (updateEnv σC xVar y) wVar w) = C.gates.length := fun w => by
    rw [← hEvalS_y]; dsimp only [NumTerm.eval]
    have h1 : (fun U => (updateEnv (updateEnv σC xVar y) wVar w U).length) =
        updateEnv (fun U => (updateEnv σC xVar y U).length) wVar w.length := by
      funext U; simp only [updateEnv]; split_ifs <;> rfl
    rw [h1, evalLen_updateStr_unused wVar _ ρ _ sTerm hws]
  have hf_at : ∀ w, satSigmaB0 ρ (updateEnv (updateEnv σC xVar y) wVar w) fBit = f y := fun w => by
    rw [satSigmaB0_updateStr_unused wVar w _ fBit ρ hfw, hσC_eq]
    have hcomm : updateEnv (updateEnv (fun _ => []) cVar (encodeBoolCircuit C)) xVar y =
        updateEnv (updateEnv (fun _ => []) xVar y) cVar (encodeBoolCircuit C) := by
      funext U; by_cases h1 : U = xVar
      · subst h1; simp [updateEnv, hcx.symm]
      · by_cases h2 : U = cVar
        · subst h2; simp [updateEnv, h1]
        · simp [updateEnv, h1, h2]
    rw [hcomm, satSigmaB0_updateStr_unused cVar _ _ fBit ρ hfc, hf_eval y]
  have hvalid : ∀ w, satSigmaB0 ρ (updateEnv (updateEnv σC xVar y) wVar w)
      (validEvalTraceForm cVar xVar wVar nTerm sTerm vBase) = true ↔ w = C.evalTrace y := fun w => by
    have hst := sat_validEvalTraceForm_iff (cVar := cVar) (xVar := xVar) (wVar := wVar)
      (vBase := vBase) hnB hsB ρ (updateEnv (updateEnv σC xVar y) wVar w) C hCwf
      (hEvalN w).symm (hEvalS w).symm (by
        rw [updateEnv_ne _ _ hcw, updateEnv_ne _ _ hcx, hσC_eq, updateEnv_same])
    rw [updateEnv_same, updateEnv_ne _ _ hxw, updateEnv_same] at hst
    exact hst
  have hout : ∀ w, satSigmaB0 ρ (updateEnv (updateEnv σC xVar y) wVar w)
      (outputBitForm wVar sTerm vBase) = OracleCircuit.lookup w (C.gates.length - 1) := fun w => by
    rw [sat_outputBitForm_iff hsB ρ _ (by rw [hEvalS w]; exact hsPos), hEvalS w, updateEnv_same]
  dsimp only [circuitEvalTeacher]
  split_ifs with heq
  · refine ⟨by rw [BoolCircuitDAG.evalTrace_length, hEvalS_y], ?_⟩
    rw [satSigmaB0_imp, (hvalid (C.evalTrace y)).mpr rfl]
    change (!true || !satSigmaB0 ρ _ ((outputBitForm wVar sTerm vBase).iff fBit)) = false
    rw [satSigmaB0_iff, hout, hf_at]
    have hce : OracleCircuit.lookup (C.evalTrace y) (C.gates.length - 1) = C.eval y := rfl
    rw [hce, heq]; simp
  · intro w _
    rw [satSigmaB0_imp]
    cases hv : satSigmaB0 ρ (updateEnv (updateEnv σC xVar y) wVar w)
        (validEvalTraceForm cVar xVar wVar nTerm sTerm vBase) with
    | false => rfl
    | true =>
        have hweq : w = C.evalTrace y := (hvalid w).mp hv
        subst hweq
        change (!true || !satSigmaB0 ρ _ ((outputBitForm wVar sTerm vBase).iff fBit)) = true
        rw [satSigmaB0_iff, hout, hf_at]
        have hce : OracleCircuit.lookup (C.evalTrace y) (C.gates.length - 1) = C.eval y := rfl
        rw [hce]
        simp [heq]

private theorem circuitLB_win_diff {cVar xVar wVar : Nat}
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm} (hcn : nTerm.hasStrVar cVar = false) (hcs : sTerm.hasStrVar cVar = false)
    (hxn : nTerm.hasStrVar xVar = false) (hxs : sTerm.hasStrVar xVar = false)
    (hwn : nTerm.hasStrVar wVar = false) (hws : sTerm.hasStrVar wVar = false)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat) (C : BoolCircuitDAG) (hCwf : C.WellFormed)
    (hCn : C.varCount = nTerm.eval ρ (fun _ => []))
    (hCs : C.gates.length = sTerm.eval ρ (fun _ => [])) (hsPos : 1 ≤ C.gates.length)
    (hf_eval : ∀ x : Word, satSigmaB0 ρ (updateEnv (fun _ => []) xVar x) fBit = f x)
    (y : Word)
    (hwin : ∀ w : Word, w.length = C.gates.length →
      satSigmaB0 ρ (updateEnv (updateEnv (singleStrVar cVar (encodeBoolCircuit C)) xVar y) wVar w)
        (.imp (validEvalTraceForm cVar xVar wVar nTerm sTerm
            (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1))
          (.neg (.iff (outputBitForm wVar sTerm
            (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)) fBit))) = true) :
    C.eval y ≠ f y := by
  intro heq
  have hh := circuitEvalTeacher_honest hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ C
    hCwf hCn hCs hsPos hf_eval y
  dsimp only [circuitEvalTeacher] at hh
  simp only [heq, ↓reduceIte] at hh
  have htrue := hwin (C.evalTrace y) (BoolCircuitDAG.evalTrace_length C y)
  have hfalse := hh.2
  rw [htrue] at hfalse
  cases hfalse

private theorem circuitLB_setup_lemmas {cVar : Nat}
    {nTerm sTerm : NumTerm} (hcn : nTerm.hasStrVar cVar = false) (hcs : sTerm.hasStrVar cVar = false)
    (ρ : Nat → Nat) (n s : Nat)
    (hn : nTerm.eval ρ (fun _ => []) = n) (hs : sTerm.eval ρ (fun _ => []) = s) :
    let xLen := circuitGateStride n s * s
    (circuitEncLenTerm nTerm sTerm).evalLen ρ (singleLenVar cVar xLen) = xLen ∧
    nTerm.evalLen ρ (singleLenVar cVar xLen) = n ∧
    sTerm.evalLen ρ (singleLenVar cVar xLen) = s := by
  intro xLen
  have h1 : singleLenVar cVar xLen = updateEnv (fun _ => 0) cVar xLen := by
    funext U; rfl
  have hn' : nTerm.evalLen ρ (singleLenVar cVar xLen) = n := by
    rw [h1, evalLen_updateStr_unused cVar xLen ρ _ nTerm hcn]; exact hn
  have hs' : sTerm.evalLen ρ (singleLenVar cVar xLen) = s := by
    rw [h1, evalLen_updateStr_unused cVar xLen ρ _ sTerm hcs]; exact hs
  refine ⟨?_, hn', hs'⟩
  have hce := circuitEncLenTerm_eval ρ (singleStrVar cVar (List.replicate xLen false)) nTerm sTerm
  dsimp only [NumTerm.eval] at hce
  rw [singleStrVar_length_eq, List.length_replicate, hn', hs'] at hce
  rw [hce]; dsimp only [circuitEncLen, xLen]; exact Nat.mul_comm s (circuitGateStride n s)

private theorem circuitEncLen_poly {e0 : Nat} {n s : Nat}
    (hn : n ≤ (n + 2) ^ e0) (hs : s ≤ (n + 2) ^ e0) (he0 : 1 ≤ e0) :
    circuitGateStride n s * s ≤ (n + 2) ^ (2 * e0 + 3) := by
  have h2le : 2 ≤ (n + 2) ^ e0 :=
    Nat.le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
  have h8 : 8 ≤ (n + 2) ^ 3 := nc1_eight_le_pow3 n
  have hstr : circuitGateStride n s ≤ 8 * (n + 2) ^ e0 := by
    dsimp only [circuitGateStride]; omega
  calc circuitGateStride n s * s
      ≤ (8 * (n + 2) ^ e0) * (n + 2) ^ e0 := Nat.mul_le_mul hstr hs
    _ ≤ ((n + 2) ^ 3 * (n + 2) ^ e0) * (n + 2) ^ e0 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h8)
    _ = (n + 2) ^ (2 * e0 + 3) := by
        rw [Nat.two_mul, Nat.pow_add, Nat.pow_add]; ac_rfl

/-- **`V⁰` Circuit-LB KPT Student Extraction (`v0_circuitLB_extracts_ac0_kpt_student`):**
any `V⁰` KPT proof of `circuitLBBodyS2` for a `Σ^B_0`-defined language `f` against size `s(n)`
extracts an operational `π.kptRounds`-round XOR-free `AC⁰` KPT Student refuter winning against the
circuit-evaluation Teacher on every well-formed `BoolCircuitDAG` of `varCount = n` and size `≤ s(n)`. -/
theorem v0_circuitLB_extracts_ac0_kpt_student {cVar xVar wVar : Nat}
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm}
    (hcn : nTerm.hasStrVar cVar = false) (hcs : sTerm.hasStrVar cVar = false)
    (hxn : nTerm.hasStrVar xVar = false) (hxs : sTerm.hasStrVar xVar = false)
    (hwn : nTerm.hasStrVar wVar = false) (hws : sTerm.hasStrVar wVar = false)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat → Nat) (s : Nat → Nat)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
    (hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
    (hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hf_eval : ∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x)
    (π : SecondOrderKPTProof .v0
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) :
    ∃ S : AC0KPTStudent π.kptRounds (fun n => circuitGateStride n (s n) * s n) id s,
      ∀ (n : Nat) (C : BoolCircuitDAG),
        C.WellFormed → C.varCount = n → C.gates.length ≤ s n →
        let C' := C.padToSize (s n)
        ∃ x : Word,
          runAdaptiveKPT π.kptRounds (S.evalRound n (encodeBoolCircuit C'))
            (circuitEvalTeacher C' f) = some x ∧
          x.length = n ∧ C.eval x ≠ f x := by
  obtain ⟨e0raw, he0raw⟩ := hPoly
  let e0 := max 1 e0raw
  have hP : ∃ e : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e) ∧
      circuitGateStride n (s n) * s n ≤ (n + 2) ^ e := by
    refine ⟨2 * e0 + 3, fun n => ⟨fun v =>
      le_trans ((he0raw n).1 v) (nc1_pow_mono (by dsimp only [e0]; omega)), ?_⟩⟩
    exact circuitEncLen_poly
      (le_trans (by omega) (Nat.le_self_pow (by dsimp only [e0]; omega) (n + 2)))
      (le_trans (he0raw n).2 (nc1_pow_mono (le_max_right 1 e0raw))) (le_max_left 1 e0raw)
  have hL : ∀ n, ∀ p ∈ [(cVar, circuitEncLenTerm nTerm sTerm)],
      singleLenVar cVar (circuitGateStride n (s n) * s n) p.1 =
        p.2.evalLen (ρ n) (singleLenVar cVar (circuitGateStride n (s n) * s n)) := by
    intro n p hp
    simp only [List.mem_singleton] at hp; subst hp
    dsimp only [singleLenVar]; simp only [↓reduceIte]
    exact (circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)).1.symm
  have hyEq : (fun n => nTerm.evalLen (ρ n) (singleLenVar cVar (circuitGateStride n (s n) * s n))) = id := by
    funext n; exact (circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)).2.1
  have huEq : (fun n => sTerm.evalLen (ρ n) (singleLenVar cVar (circuitGateStride n (s n) * s n))) = s := by
    funext n; exact (circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)).2.2
  have hWit := v0_kpt_student_witnessing (xVar := cVar) π ρ
    (fun n => circuitGateStride n (s n) * s n) hxs hP hL
  dsimp only at hWit
  rw [hyEq, huEq] at hWit
  obtain ⟨Sraw, hSraw⟩ := hWit
  refine ⟨Sraw, fun n C hCwf hCvc hCsz => ?_⟩
  let C' := C.padToSize (s n)
  have hC'wf : C'.WellFormed := C.padToSize_wellFormed hCwf (s n)
  have hC'vc : C'.varCount = n := hCvc
  have hC'sz : C'.gates.length = s n := C.padToSize_length hCsz
  have hEncLen : (encodeBoolCircuit C').length = circuitGateStride n (s n) * s n := by
    rw [encodeBoolCircuit_length, hC'vc, hC'sz]; dsimp only [circuitEncLen]; exact Nat.mul_comm _ _
  have hΓ : ∀ γ ∈ [circuitWellFormedForm cVar nTerm sTerm
      (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)],
      satSigmaB0 (ρ n) (singleStrVar cVar (encodeBoolCircuit C')) γ = true := by
    intro γ hγ; simp only [List.mem_singleton] at hγ; subst hγ
    have hsetup := circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)
    refine sat_circuitWellFormedForm_of_encode (by omega) (by omega) (ρ n) _ C' hC'wf ?_ ?_
      (by simp [singleStrVar])
    · dsimp only [NumTerm.eval]; rw [singleStrVar_length_eq, hEncLen, hsetup.2.1]; exact hC'vc
    · dsimp only [NumTerm.eval]; rw [singleStrVar_length_eq, hEncLen, hsetup.2.2]; exact hC'sz
  have hHon := circuitEvalTeacher_honest hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw (ρ n)
    C' hC'wf (hC'vc.trans (hn_eval n).symm) (hC'sz.trans (hs_eval n).symm) (by rw [hC'sz]; exact hs_pos n)
    (hf_eval n)
  obtain ⟨x, hrun, hxlen, hwin⟩ := hSraw n (encodeBoolCircuit C') (circuitEvalTeacher C' f) hEncLen hΓ hHon
  have hsetup := circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)
  rw [hsetup.2.1] at hxlen
  rw [hsetup.2.2] at hwin
  have hdiff' : C'.eval x ≠ f x :=
    circuitLB_win_diff hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw (ρ n) C' hC'wf
      (hC'vc.trans (hn_eval n).symm) (hC'sz.trans (hs_eval n).symm) (by rw [hC'sz]; exact hs_pos n)
      (hf_eval n) x (fun w hw => hwin w (hw.trans hC'sz))
  refine ⟨x, hrun, hxlen, ?_⟩
  rw [← C.padToSize_eval hCwf (s n) x]
  exact hdiff'

/-- **`VTC⁰` Circuit-LB KPT Student Extraction (`vtc0_circuitLB_extracts_tc0_kpt_student`):**
any `VTC⁰` KPT proof of `circuitLBBodyS2` for a `Σ^B_0`-defined language `f` against size `s(n)`
extracts an operational `π.kptRounds`-round unit-weight `TC⁰` KPT Student refuter winning against
the circuit-evaluation Teacher on every well-formed `BoolCircuitDAG` of `varCount = n` and size `≤ s(n)`. -/
theorem vtc0_circuitLB_extracts_tc0_kpt_student {cVar xVar wVar : Nat}
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm}
    (hcn : nTerm.hasStrVar cVar = false) (hcs : sTerm.hasStrVar cVar = false)
    (hxn : nTerm.hasStrVar xVar = false) (hxs : sTerm.hasStrVar xVar = false)
    (hwn : nTerm.hasStrVar wVar = false) (hws : sTerm.hasStrVar wVar = false)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat → Nat) (s : Nat → Nat)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
    (hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
    (hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hf_eval : ∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x)
    (π : SecondOrderKPTProof .vtc0
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) :
    ∃ S : TC0KPTStudent π.kptRounds (fun n => circuitGateStride n (s n) * s n) id s,
      ∀ (n : Nat) (C : BoolCircuitDAG),
        C.WellFormed → C.varCount = n → C.gates.length ≤ s n →
        let C' := C.padToSize (s n)
        ∃ x : Word,
          runAdaptiveKPT π.kptRounds (S.evalRound n (encodeBoolCircuit C'))
            (circuitEvalTeacher C' f) = some x ∧
          x.length = n ∧ C.eval x ≠ f x := by
  obtain ⟨e0raw, he0raw⟩ := hPoly
  let e0 := max 1 e0raw
  have hP : ∃ e : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e) ∧
      circuitGateStride n (s n) * s n ≤ (n + 2) ^ e := by
    refine ⟨2 * e0 + 3, fun n => ⟨fun v =>
      le_trans ((he0raw n).1 v) (nc1_pow_mono (by dsimp only [e0]; omega)), ?_⟩⟩
    exact circuitEncLen_poly
      (le_trans (by omega) (Nat.le_self_pow (by dsimp only [e0]; omega) (n + 2)))
      (le_trans (he0raw n).2 (nc1_pow_mono (le_max_right 1 e0raw))) (le_max_left 1 e0raw)
  have hL : ∀ n, ∀ p ∈ [(cVar, circuitEncLenTerm nTerm sTerm)],
      singleLenVar cVar (circuitGateStride n (s n) * s n) p.1 =
        p.2.evalLen (ρ n) (singleLenVar cVar (circuitGateStride n (s n) * s n)) := by
    intro n p hp
    simp only [List.mem_singleton] at hp; subst hp
    dsimp only [singleLenVar]; simp only [↓reduceIte]
    exact (circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)).1.symm
  have hyEq : (fun n => nTerm.evalLen (ρ n) (singleLenVar cVar (circuitGateStride n (s n) * s n))) = id := by
    funext n; exact (circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)).2.1
  have huEq : (fun n => sTerm.evalLen (ρ n) (singleLenVar cVar (circuitGateStride n (s n) * s n))) = s := by
    funext n; exact (circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)).2.2
  have hWit := vtc0_kpt_student_witnessing (xVar := cVar) π ρ
    (fun n => circuitGateStride n (s n) * s n) hxs hP hL
  dsimp only at hWit
  rw [hyEq, huEq] at hWit
  obtain ⟨Sraw, hSraw⟩ := hWit
  refine ⟨Sraw, fun n C hCwf hCvc hCsz => ?_⟩
  let C' := C.padToSize (s n)
  have hC'wf : C'.WellFormed := C.padToSize_wellFormed hCwf (s n)
  have hC'vc : C'.varCount = n := hCvc
  have hC'sz : C'.gates.length = s n := C.padToSize_length hCsz
  have hEncLen : (encodeBoolCircuit C').length = circuitGateStride n (s n) * s n := by
    rw [encodeBoolCircuit_length, hC'vc, hC'sz]; dsimp only [circuitEncLen]; exact Nat.mul_comm _ _
  have hΓ : ∀ γ ∈ [circuitWellFormedForm cVar nTerm sTerm
      (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)],
      satSigmaB0 (ρ n) (singleStrVar cVar (encodeBoolCircuit C')) γ = true := by
    intro γ hγ; simp only [List.mem_singleton] at hγ; subst hγ
    have hsetup := circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)
    refine sat_circuitWellFormedForm_of_encode (by omega) (by omega) (ρ n) _ C' hC'wf ?_ ?_
      (by simp [singleStrVar])
    · dsimp only [NumTerm.eval]; rw [singleStrVar_length_eq, hEncLen, hsetup.2.1]; exact hC'vc
    · dsimp only [NumTerm.eval]; rw [singleStrVar_length_eq, hEncLen, hsetup.2.2]; exact hC'sz
  have hHon := circuitEvalTeacher_honest hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw (ρ n)
    C' hC'wf (hC'vc.trans (hn_eval n).symm) (hC'sz.trans (hs_eval n).symm) (by rw [hC'sz]; exact hs_pos n)
    (hf_eval n)
  obtain ⟨x, hrun, hxlen, hwin⟩ := hSraw n (encodeBoolCircuit C') (circuitEvalTeacher C' f) hEncLen hΓ hHon
  have hsetup := circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)
  rw [hsetup.2.1] at hxlen
  rw [hsetup.2.2] at hwin
  have hdiff' : C'.eval x ≠ f x :=
    circuitLB_win_diff hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw (ρ n) C' hC'wf
      (hC'vc.trans (hn_eval n).symm) (hC'sz.trans (hs_eval n).symm) (by rw [hC'sz]; exact hs_pos n)
      (hf_eval n) x (fun w hw => hwin w (hw.trans hC'sz))
  refine ⟨x, hrun, hxlen, ?_⟩
  rw [← C.padToSize_eval hCwf (s n) x]
  exact hdiff'

/-- **`VNC¹` Circuit-LB KPT Student Extraction (`vnc1_circuitLB_extracts_nc1_kpt_student`):**
any `VNC¹` KPT proof of `circuitLBBodyS2` for a `Σ^B_0`-defined language `f` against size `s(n)`
extracts an operational `π.kptRounds`-round `O(log n)`-depth `NC¹` KPT Student refuter winning
against the circuit-evaluation Teacher on every well-formed `BoolCircuitDAG` of `varCount = n`
and size `≤ s(n)`. -/
theorem vnc1_circuitLB_extracts_nc1_kpt_student {cVar xVar wVar : Nat}
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm sTerm : NumTerm}
    (hcn : nTerm.hasStrVar cVar = false) (hcs : sTerm.hasStrVar cVar = false)
    (hxn : nTerm.hasStrVar xVar = false) (hxs : sTerm.hasStrVar xVar = false)
    (hwn : nTerm.hasStrVar wVar = false) (hws : sTerm.hasStrVar wVar = false)
    (f : Word → Bool) (fBit : SigmaB0Form)
    (hfc : fBit.hasStrVar cVar = false) (hfw : fBit.hasStrVar wVar = false)
    (ρ : Nat → Nat → Nat) (s : Nat → Nat)
    (hPoly : ∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0)
    (hn_eval : ∀ n, nTerm.eval (ρ n) (fun _ => []) = n)
    (hs_eval : ∀ n, sTerm.eval (ρ n) (fun _ => []) = s n)
    (hs_pos : ∀ n, 1 ≤ s n)
    (hf_eval : ∀ n (x : Word), satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x)
    (π : SecondOrderKPTProof .vnc1
      [(cVar, circuitEncLenTerm nTerm sTerm)]
      [circuitWellFormedForm cVar nTerm sTerm (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
      [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit]) :
    ∃ S : NC1KPTStudent π.kptRounds (fun n => circuitGateStride n (s n) * s n) id s,
      ∀ (n : Nat) (C : BoolCircuitDAG),
        C.WellFormed → C.varCount = n → C.gates.length ≤ s n →
        let C' := C.padToSize (s n)
        ∃ x : Word,
          runAdaptiveKPT π.kptRounds (S.evalRound n (encodeBoolCircuit C'))
            (circuitEvalTeacher C' f) = some x ∧
          x.length = n ∧ C.eval x ≠ f x := by
  obtain ⟨e0raw, he0raw⟩ := hPoly
  let e0 := max 1 e0raw
  have hP : ∃ e : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e) ∧
      circuitGateStride n (s n) * s n ≤ (n + 2) ^ e := by
    refine ⟨2 * e0 + 3, fun n => ⟨fun v =>
      le_trans ((he0raw n).1 v) (nc1_pow_mono (by dsimp only [e0]; omega)), ?_⟩⟩
    exact circuitEncLen_poly
      (le_trans (by omega) (Nat.le_self_pow (by dsimp only [e0]; omega) (n + 2)))
      (le_trans (he0raw n).2 (nc1_pow_mono (le_max_right 1 e0raw))) (le_max_left 1 e0raw)
  have hL : ∀ n, ∀ p ∈ [(cVar, circuitEncLenTerm nTerm sTerm)],
      singleLenVar cVar (circuitGateStride n (s n) * s n) p.1 =
        p.2.evalLen (ρ n) (singleLenVar cVar (circuitGateStride n (s n) * s n)) := by
    intro n p hp
    simp only [List.mem_singleton] at hp; subst hp
    dsimp only [singleLenVar]; simp only [↓reduceIte]
    exact (circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)).1.symm
  have hyEq : (fun n => nTerm.evalLen (ρ n) (singleLenVar cVar (circuitGateStride n (s n) * s n))) = id := by
    funext n; exact (circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)).2.1
  have huEq : (fun n => sTerm.evalLen (ρ n) (singleLenVar cVar (circuitGateStride n (s n) * s n))) = s := by
    funext n; exact (circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)).2.2
  have hWit := vnc1_kpt_student_witnessing (xVar := cVar) π ρ
    (fun n => circuitGateStride n (s n) * s n) hxs hP hL
  dsimp only at hWit
  rw [hyEq, huEq] at hWit
  obtain ⟨Sraw, hSraw⟩ := hWit
  refine ⟨Sraw, fun n C hCwf hCvc hCsz => ?_⟩
  let C' := C.padToSize (s n)
  have hC'wf : C'.WellFormed := C.padToSize_wellFormed hCwf (s n)
  have hC'vc : C'.varCount = n := hCvc
  have hC'sz : C'.gates.length = s n := C.padToSize_length hCsz
  have hEncLen : (encodeBoolCircuit C').length = circuitGateStride n (s n) * s n := by
    rw [encodeBoolCircuit_length, hC'vc, hC'sz]; dsimp only [circuitEncLen]; exact Nat.mul_comm _ _
  have hΓ : ∀ γ ∈ [circuitWellFormedForm cVar nTerm sTerm
      (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)],
      satSigmaB0 (ρ n) (singleStrVar cVar (encodeBoolCircuit C')) γ = true := by
    intro γ hγ; simp only [List.mem_singleton] at hγ; subst hγ
    have hsetup := circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)
    refine sat_circuitWellFormedForm_of_encode (by omega) (by omega) (ρ n) _ C' hC'wf ?_ ?_
      (by simp [singleStrVar])
    · dsimp only [NumTerm.eval]; rw [singleStrVar_length_eq, hEncLen, hsetup.2.1]; exact hC'vc
    · dsimp only [NumTerm.eval]; rw [singleStrVar_length_eq, hEncLen, hsetup.2.2]; exact hC'sz
  have hHon := circuitEvalTeacher_honest hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw (ρ n)
    C' hC'wf (hC'vc.trans (hn_eval n).symm) (hC'sz.trans (hs_eval n).symm) (by rw [hC'sz]; exact hs_pos n)
    (hf_eval n)
  obtain ⟨x, hrun, hxlen, hwin⟩ := hSraw n (encodeBoolCircuit C') (circuitEvalTeacher C' f) hEncLen hΓ hHon
  have hsetup := circuitLB_setup_lemmas hcn hcs (ρ n) n (s n) (hn_eval n) (hs_eval n)
  rw [hsetup.2.1] at hxlen
  rw [hsetup.2.2] at hwin
  have hdiff' : C'.eval x ≠ f x :=
    circuitLB_win_diff hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw (ρ n) C' hC'wf
      (hC'vc.trans (hn_eval n).symm) (hC'sz.trans (hs_eval n).symm) (by rw [hC'sz]; exact hs_pos n)
      (hf_eval n) x (fun w hw => hwin w (hw.trans hC'sz))
  refine ⟨x, hrun, hxlen, ?_⟩
  rw [← C.padToSize_eval hCwf (s n) x]
  exact hdiff'

/-! ## Section 3: Pich (2015, §3) Truth-Table Naturalization Bridge -/

/-- Every `InBM_P` (`BMDecidableInP`) language directly yields a `ConstructiveProperty` on truth
tables (`T.length = 2 ^ n`). -/
theorem inBM_P_to_constructiveProperty {L : Word → Bool} (hL : InBM_P L) :
    ConstructiveProperty (fun _ T => L T) := by
  obtain ⟨w⟩ := hL
  exact ⟨w.prog, w.coeff, w.deg, fun _ T _ => w.spec T⟩

/-- Every `InUniformAC0` language yields a `ConstructiveProperty` on truth tables. -/
theorem inUniformAC0_to_constructiveProperty {L : Word → Bool} (hL : InUniformAC0 L) :
    ConstructiveProperty (fun _ T => L T) :=
  inBM_P_to_constructiveProperty (inUniformAC0_to_inBM_P hL)

/-- Every `InUniformTC0` language yields a `ConstructiveProperty` on truth tables. -/
theorem inUniformTC0_to_constructiveProperty {L : Word → Bool} (hL : InUniformTC0 L) :
    ConstructiveProperty (fun _ T => L T) :=
  inBM_P_to_constructiveProperty (inUniformTC0_to_inBM_P hL)

/-- Every `InUniformNC1` language yields a `ConstructiveProperty` on truth tables. -/
theorem inUniformNC1_to_constructiveProperty {L : Word → Bool} (hL : InUniformNC1 L) :
    ConstructiveProperty (fun _ T => L T) :=
  inBM_P_to_constructiveProperty (inUniformNC1_to_inBM_P hL)

/-- `Σ^B_0` truth-table bit lookup `ttBitAtWord`: returns `T[idx(x)]` for string `xVar` of length
`nTerm`, truth table `tVar` of length `pow2Term = 2^n`, and powers-of-two table `mVar`. -/
def ttBitAtWord (tVar mVar xVar : Nat) (nTerm pow2Term : NumTerm) (vBase : Nat) : SigmaB0Form :=
  let idxVar := vBase
  let iVar := vBase + 1
  .bEx idxVar pow2Term
    (.and
      (.bAll iVar nTerm
        ((SigmaB0Form.mem (.var iVar) xVar).iff
          (idxBitForm mVar nTerm pow2Term (.var idxVar) (.var iVar) (vBase + 2))))
      (SigmaB0Form.mem (.var idxVar) tVar))

/-- Exact semantic adequacy of `ttBitAtWord`: on `σ mVar = pow2Table n`, `|x| = n`, and
`|T| = 2 ^ n`, `ttBitAtWord` equals `evalTable n T x`. -/
theorem sat_ttBitAtWord_iff {tVar mVar xVar vBase : Nat} {nTerm pow2Term : NumTerm}
    (hn : nTerm.maxVar < vBase) (hp : pow2Term.maxVar < vBase)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hm : σ mVar = pow2Table (nTerm.eval ρ σ))
    (hp2 : pow2Term.eval ρ σ = 2 ^ nTerm.eval ρ σ)
    (hxLen : (σ xVar).length = nTerm.eval ρ σ)
    (hTLen : (σ tVar).length = 2 ^ nTerm.eval ρ σ) :
    satSigmaB0 ρ σ (ttBitAtWord tVar mVar xVar nTerm pow2Term vBase) =
      evalTable (nTerm.eval ρ σ) (σ tVar) (σ xVar) := by
  let n := nTerm.eval ρ σ
  let ws := wordsOfLen n
  have hmem : σ xVar ∈ ws := (mem_wordsOfLen_iff n (σ xVar)).mpr hxLen
  have hgetIdx : ∃ idx : Nat, ∃ hidx : idx < 2 ^ n,
      ws[idx]'(by dsimp only [ws]; rw [wordsOfLen_length]; exact hidx) = σ xVar := by
    obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
    exact ⟨idx, by dsimp only [ws] at hidx; rwa [wordsOfLen_length] at hidx, heq⟩
  obtain ⟨idx₀, hidx₀, hword₀⟩ := hgetIdx
  have hmatch_iff : ∀ idx (hidx : idx < 2 ^ n),
      (∀ i < n, OracleCircuit.lookup (σ xVar) i =
        OracleCircuit.lookup (ws[idx]'(by dsimp only [ws]; rw [wordsOfLen_length]; exact hidx)) i) ↔
      idx = idx₀ := by
    intro idx hidx
    constructor
    · intro hall
      have hwEq : ws[idx]'(by dsimp only [ws]; rw [wordsOfLen_length]; exact hidx) =
          ws[idx₀]'(by dsimp only [ws]; rw [wordsOfLen_length]; exact hidx₀) := by
        rw [hword₀]
        have hlen1 : (ws[idx]'(by dsimp only [ws]; rw [wordsOfLen_length]; exact hidx)).length = n :=
          (mem_wordsOfLen_iff n _).mp (List.getElem_mem _)
        apply List.ext_getElem (by rw [hlen1, hxLen])
        intro i hi1 hi2
        have hli := hall i (by omega)
        simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
          Option.getD_some] at hli
        exact hli.symm
      exact (List.Nodup.getElem_inj_iff (wordsOfLen_nodup n)).mp hwEq
    · rintro rfl i _
      rw [hword₀]
  have hinner : ∀ idx < 2 ^ n,
      satSigmaB0 (updateEnv ρ vBase idx) σ
        (.bAll (vBase + 1) nTerm
          ((SigmaB0Form.mem (.var (vBase + 1)) xVar).iff
            (idxBitForm mVar nTerm pow2Term (.var vBase) (.var (vBase + 1)) (vBase + 2)))) =
        decide (idx = idx₀) := by
    intro idx hidx
    have hn1 : nTerm.eval (updateEnv ρ vBase idx) σ = n := evalLen_update_above nTerm ρ _ vBase idx hn
    have hp1 : pow2Term.eval (updateEnv ρ vBase idx) σ = 2 ^ n :=
      (evalLen_update_above pow2Term ρ _ vBase idx hp).trans hp2
    cases hdec : decide (idx = idx₀) with
    | true =>
        rw [decide_eq_true_eq] at hdec
        dsimp only [satSigmaB0]
        rw [List.all_eq_true]
        intro i hi
        rw [List.mem_range, hn1] at hi
        rw [satSigmaB0_iff]
        have hn2 : nTerm.eval (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ = n :=
          (evalLen_update_above nTerm _ _ (vBase + 1) i (by omega)).trans hn1
        have hp2' : pow2Term.eval (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ = 2 ^ n :=
          (evalLen_update_above pow2Term _ _ (vBase + 1) i (by omega)).trans hp1
        have hidxEval : (NumTerm.var vBase).eval (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ = idx := by
          simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
        have hiEval : (NumTerm.var (vBase + 1)).eval (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ = i := by
          simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
        have hbit := sat_idxBitForm_iff (mVar := mVar) (vBase := vBase + 2)
          (nTerm := nTerm) (pow2Term := pow2Term) (xIdxTerm := .var vBase) (iTerm := .var (vBase + 1))
          (by omega) (by omega) (by dsimp only [NumTerm.maxVar]; omega) (by dsimp only [NumTerm.maxVar]; omega)
          (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ
          (by rw [hn2]; exact hm) (by rw [hp2', hn2])
          (by rw [hidxEval, hn2]; exact hidx) (by rw [hiEval, hn2]; exact hi)
        rw [hbit]
        simp only [hidxEval, hiEval, hn2]
        have hmem_l : satSigmaB0 (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ
            (.mem (.var (vBase + 1)) xVar) = OracleCircuit.lookup (σ xVar) i := by
          simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv]
        have hmEq := (hmatch_iff idx hidx).mpr hdec i hi
        dsimp only [ws] at hmEq
        rw [hmem_l, hmEq]; simp
    | false =>
        rw [decide_eq_false_iff_not] at hdec
        dsimp only [satSigmaB0]
        cases hall : (List.range (nTerm.eval (updateEnv ρ vBase idx) σ)).all _ with
        | false => rfl
        | true =>
            exfalso; apply hdec; apply (hmatch_iff idx hidx).mp
            intro i hi
            rw [List.all_eq_true] at hall
            have hbi := hall i (List.mem_range.mpr (by rw [hn1]; exact hi))
            rw [satSigmaB0_iff, beq_iff_eq] at hbi
            have hn2 : nTerm.eval (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ = n :=
              (evalLen_update_above nTerm _ _ (vBase + 1) i (by omega)).trans hn1
            have hp2' : pow2Term.eval (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ = 2 ^ n :=
              (evalLen_update_above pow2Term _ _ (vBase + 1) i (by omega)).trans hp1
            have hidxEval : (NumTerm.var vBase).eval (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ = idx := by
              simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
            have hiEval : (NumTerm.var (vBase + 1)).eval (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ = i := by
              simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
            have hbit := sat_idxBitForm_iff (mVar := mVar) (vBase := vBase + 2)
              (nTerm := nTerm) (pow2Term := pow2Term) (xIdxTerm := .var vBase) (iTerm := .var (vBase + 1))
              (by omega) (by omega) (by dsimp only [NumTerm.maxVar]; omega) (by dsimp only [NumTerm.maxVar]; omega)
              (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ
              (by rw [hn2]; exact hm) (by rw [hp2', hn2])
              (by rw [hidxEval, hn2]; exact hidx) (by rw [hiEval, hn2]; exact hi)
            rw [hbit] at hbi
            simp only [hidxEval, hiEval, hn2] at hbi
            have hmem_l : satSigmaB0 (updateEnv (updateEnv ρ vBase idx) (vBase + 1) i) σ
                (.mem (.var (vBase + 1)) xVar) = OracleCircuit.lookup (σ xVar) i := by
              simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv]
            rw [hmem_l] at hbi
            exact hbi
  have hevalTab : evalTable n (σ tVar) (σ xVar) = OracleCircuit.lookup (σ tVar) idx₀ := by
    have hmap : (wordsOfLen n).map (evalTable n (σ tVar)) = σ tVar :=
      map_evalTable_eq_of_length hTLen
    have hget : GetElem?.getElem? ((wordsOfLen n).map (evalTable n (σ tVar))) idx₀ =
        GetElem?.getElem? (σ tVar) idx₀ :=
      congrArg (fun l => GetElem?.getElem? l idx₀) hmap
    rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [wordsOfLen_length]; exact hidx₀)] at hget
    change Option.map (evalTable n (σ tVar))
        (some (ws[idx₀]'(by dsimp only [ws]; rw [wordsOfLen_length]; exact hidx₀))) =
      GetElem?.getElem? (σ tVar) idx₀ at hget
    rw [hword₀, Option.map_some] at hget
    dsimp only [OracleCircuit.lookup]
    rw [← hget]; rfl
  rw [hevalTab]
  dsimp only [ttBitAtWord, satSigmaB0]
  rw [hp2]
  cases hlk : OracleCircuit.lookup (σ tVar) idx₀ with
  | true =>
      rw [List.any_eq_true]
      refine ⟨idx₀, List.mem_range.mpr hidx₀, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · have h0 := hinner idx₀ hidx₀; simp only [decide_true] at h0; exact h0
      · simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, hlk]
  | false =>
      cases hany : (List.range (2 ^ n)).any _ with
      | false => rfl
      | true =>
          exfalso
          rw [List.any_eq_true] at hany
          obtain ⟨idx, hidx_mem, hpair⟩ := hany
          have hidx := List.mem_range.mp hidx_mem
          rw [Bool.and_eq_true] at hpair
          have h0 := hinner idx hidx
          have heq_idx : idx = idx₀ := by
            have h1 : satSigmaB0 (updateEnv ρ vBase idx) σ
                (.bAll (vBase + 1) nTerm
                  ((SigmaB0Form.mem (.var (vBase + 1)) xVar).iff
                    (idxBitForm mVar nTerm pow2Term (.var vBase) (.var (vBase + 1)) (vBase + 2)))) =
                true := hpair.1
            rw [h0, decide_eq_true_eq] at h1; exact h1
          subst heq_idx
          have h2 := hpair.2
          simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, hlk] at h2

/-- Prenex `Σ^B_2` truth-table circuit lower-bound succedent `circuitLBTTBodyS2`:
`∃ x (|x| = nTerm), ∀ w (|w| = sTerm), validEvalTraceForm(C, x, w) → outputBit(w) ≠ ttBitAtWord(T, M, x)`. -/
def circuitLBTTBodyS2 (tVar mVar cVar xVar wVar : Nat) (nTerm pow2Term sTerm : NumTerm) :
    SOKPTForm :=
  let vBase := max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1
  circuitLBBodyS2 cVar xVar wVar nTerm sTerm (ttBitAtWord tVar mVar xVar nTerm pow2Term vBase)

/-- **Zero-`CodeSimulation` Truth-Table Usefulness (`soKPTProof_tt_lb_useful`):**
any `SecondOrderKPTProof T` (for any `T ∈ {V⁰, VTC⁰, VNC¹, V¹}`) proving `circuitLBTTBodyS2`
under premise `premForm` and circuit-size term `sTerm ≥ S n + 1` makes any property `P` that
implies `premForm` **useful** (`UsefulAgainstBitSize P S`) against all `OracleCircuit.Circuit`s
of encoded bit-size `≤ S n`. -/
theorem soKPTProof_tt_lb_useful {T : BoundArithTheory}
    {tVar mVar cVar xVar wVar : Nat}
    (htm : tVar ≠ mVar) (htc : tVar ≠ cVar) (htx : tVar ≠ xVar) (htw : tVar ≠ wVar)
    (hmc : mVar ≠ cVar) (hmx : mVar ≠ xVar) (hmw : mVar ≠ wVar)
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm pow2Term sTerm : NumTerm}
    (ht_n : nTerm.hasStrVar tVar = false) (ht_p : pow2Term.hasStrVar tVar = false)
    (ht_s : sTerm.hasStrVar tVar = false)
    (hm_n : nTerm.hasStrVar mVar = false) (hm_p : pow2Term.hasStrVar mVar = false)
    (hm_s : sTerm.hasStrVar mVar = false)
    (hc_n : nTerm.hasStrVar cVar = false) (hc_p : pow2Term.hasStrVar cVar = false)
    (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_p : pow2Term.hasStrVar xVar = false)
    (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_p : pow2Term.hasStrVar wVar = false)
    (hw_s : sTerm.hasStrVar wVar = false)
    (premForm : SigmaB0Form)
    (hprem_c : premForm.hasStrVar cVar = false)
    (ρ : Nat → Nat → Nat) (S : Nat → Nat) (n₀ : Nat)
    (hn_eval : ∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n)
    (hp2_eval : ∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n)
    (hs_ge : ∀ n ≥ n₀, S n + 1 ≤ sTerm.eval (ρ n) (fun _ => []))
    (P : TruthTableProperty)
    (hP_prem : ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P n T = true →
      satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n)) premForm = true)
    (π : SecondOrderKPTProof T
      [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
      [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
       premForm,
       circuitWellFormedForm cVar nTerm sTerm
         (max (max nTerm.maxVar sTerm.maxVar)
           (ttBitAtWord tVar mVar xVar nTerm pow2Term
             (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
      [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]) :
    UsefulAgainstBitSize P S := by
  refine ⟨n₀, fun n hn C hCwf hCvc hCenc => ?_⟩
  cases hPT : P n (circuitTable n C) with
  | false => rfl
  | true =>
      exfalso
      let Tab := circuitTable n C
      have hTabLen : Tab.length = 2 ^ n := circuitTable_length n C
      let s := sTerm.eval (ρ n) (fun _ => [])
      have hsPos : 1 ≤ s := by have := hs_ge n hn; omega
      let D := oracleCircuitToBoolDAG C
      have hDwf : D.WellFormed := oracleCircuitToBoolDAG_wellFormed C hCwf
      have hDvc : D.varCount = n := hCvc
      have hDsz : D.gates.length ≤ s := by
        rw [oracleCircuitToBoolDAG_size]
        exact le_trans (Nat.add_le_add_right (oracleCircuit_gates_length_le_encode C) 1)
          (le_trans (Nat.add_le_add_right hCenc 1) (hs_ge n hn))
      let D' := D.padToSize s
      have hD'wf : D'.WellFormed := D.padToSize_wellFormed hDwf s
      have hD'vc : D'.varCount = n := hDvc
      have hD'sz : D'.gates.length = s := D.padToSize_length hDsz
      let σ₀ := updateEnv (updateEnv (fun _ => []) tVar Tab) mVar (pow2Table n)
      let σ := updateEnv σ₀ cVar (encodeBoolCircuit D')
      have hEvalTerm : ∀ (t : NumTerm), t.hasStrVar tVar = false → t.hasStrVar mVar = false →
          t.hasStrVar cVar = false → t.eval (ρ n) σ = t.eval (ρ n) (fun _ => []) := by
        intro t htt hmm hcc
        dsimp only [NumTerm.eval, σ, σ₀]
        have h1 : (fun U => (updateEnv (updateEnv (updateEnv (fun _ => []) tVar Tab) mVar (pow2Table n))
            cVar (encodeBoolCircuit D') U).length) =
            updateEnv (updateEnv (updateEnv (fun _ => 0) tVar Tab.length) mVar (pow2Table n).length)
              cVar (encodeBoolCircuit D').length := by
          funext U; simp only [updateEnv]; split_ifs <;> rfl
        rw [h1, evalLen_updateStr_unused cVar _ (ρ n) _ t hcc,
          evalLen_updateStr_unused mVar _ (ρ n) _ t hmm,
          evalLen_updateStr_unused tVar _ (ρ n) _ t htt]; rfl
      have hnσ : nTerm.eval (ρ n) σ = n := (hEvalTerm nTerm ht_n hm_n hc_n).trans (hn_eval n hn)
      have hp2σ : pow2Term.eval (ρ n) σ = 2 ^ n := (hEvalTerm pow2Term ht_p hm_p hc_p).trans (hp2_eval n hn)
      have hsσ : sTerm.eval (ρ n) σ = s := hEvalTerm sTerm ht_s hm_s hc_s
      have hLen : ∀ p ∈ [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
          (cVar, circuitEncLenTerm nTerm sTerm)],
          (σ p.1).length = p.2.eval (ρ n) σ := by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · dsimp only [σ, σ₀]
          rw [updateEnv_ne _ _ htc, updateEnv_ne _ _ htm, updateEnv_same, hp2σ]; exact hTabLen
        · dsimp only [σ, σ₀, NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_ne _ _ hmc, updateEnv_same, pow2Table_length]
          change n * 2 ^ n = nTerm.eval (ρ n) σ * pow2Term.eval (ρ n) σ
          rw [hnσ, hp2σ]
        · dsimp only [σ]
          rw [updateEnv_same, encodeBoolCircuit_length, hD'vc, hD'sz, circuitEncLenTerm_eval, hnσ, hsσ]
      have hΓ : ∀ γ ∈ [isPow2TableForm mVar nTerm pow2Term
            (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
          premForm,
          circuitWellFormedForm cVar nTerm sTerm
            (max (max nTerm.maxVar sTerm.maxVar)
              (ttBitAtWord tVar mVar xVar nTerm pow2Term
                (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)],
          satSigmaB0 (ρ n) σ γ = true := by
        intro γ hγ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with hγ | hγ | hγ
        · rw [hγ]
          refine (sat_isPow2TableForm_iff (by omega) (by omega) (ρ n) σ (by rw [hp2σ, hnσ])).mpr ?_
          dsimp only [σ, σ₀]; rw [updateEnv_ne _ _ hmc, updateEnv_same, hnσ]
        · rw [hγ]; dsimp only [σ]
          rw [satSigmaB0_updateStr_unused cVar _ σ₀ premForm (ρ n) hprem_c]
          exact hP_prem n hn Tab hTabLen hPT
        · rw [hγ]
          exact sat_circuitWellFormedForm_of_encode (by omega) (by omega) (ρ n) σ D' hD'wf
            (hD'vc.trans hnσ.symm) (hD'sz.trans hsσ.symm) (updateEnv_same _ _ _)
      obtain ⟨F, hF, hsat⟩ := secondOrderKPTProof_sound π (ρ n) σ hLen hΓ
      simp only [List.mem_singleton] at hF; subst hF
      obtain ⟨x, hxlen, hwx⟩ := hsat
      rw [hnσ] at hxlen
      let w := D'.evalTrace x
      let vTT := max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1
      let fTT := ttBitAtWord tVar mVar xVar nTerm pow2Term vTT
      let vBase := max (max nTerm.maxVar sTerm.maxVar) fTT.maxVar + 1
      have hwlen : w.length = sTerm.eval (ρ n) (updateEnv σ xVar x) := by
        rw [BoolCircuitDAG.evalTrace_length, hD'sz, ← hsσ]
        dsimp only [NumTerm.eval]
        have h1 : (fun U => (updateEnv σ xVar x U).length) = updateEnv (fun U => (σ U).length) xVar x.length := by
          funext U; by_cases hU : U = xVar <;> simp [updateEnv, hU]
        rw [h1, evalLen_updateStr_unused xVar x.length (ρ n) _ sTerm hx_s]
      have hsat_w := hwx w hwlen
      let σ' := updateEnv (updateEnv σ xVar x) wVar w
      have hσ'Len : (fun U => (σ' U).length) =
          updateEnv (updateEnv (fun U => (σ U).length) xVar x.length) wVar w.length := by
        funext U; dsimp only [σ']; simp only [updateEnv]; split_ifs <;> rfl
      have hnσ' : nTerm.eval (ρ n) σ' = n := by
        calc nTerm.eval (ρ n) σ'
            = nTerm.eval (ρ n) σ := by
                dsimp only [NumTerm.eval]
                rw [hσ'Len, evalLen_updateStr_unused wVar _ (ρ n) _ nTerm hw_n,
                  evalLen_updateStr_unused xVar _ (ρ n) _ nTerm hx_n]
          _ = n := hnσ
      have hsσ' : sTerm.eval (ρ n) σ' = s := by
        calc sTerm.eval (ρ n) σ'
            = sTerm.eval (ρ n) σ := by
                dsimp only [NumTerm.eval]
                rw [hσ'Len, evalLen_updateStr_unused wVar _ (ρ n) _ sTerm hw_s,
                  evalLen_updateStr_unused xVar _ (ρ n) _ sTerm hx_s]
          _ = s := hsσ
      have hval : satSigmaB0 (ρ n) σ' (validEvalTraceForm cVar xVar wVar nTerm sTerm vBase) = true := by
        refine (sat_validEvalTraceForm_iff (by omega) (by omega) (ρ n) σ' D' hD'wf
          (hD'vc.trans hnσ'.symm) (hD'sz.trans hsσ'.symm) ?_).mpr ?_
        · dsimp only [σ', σ]; rw [updateEnv_ne _ _ hcw, updateEnv_ne _ _ hcx, updateEnv_same]
        · dsimp only [σ']; rw [updateEnv_same, updateEnv_ne _ _ hxw, updateEnv_same]
      have hout : satSigmaB0 (ρ n) σ' (outputBitForm wVar sTerm vBase) = D'.eval x := by
        rw [sat_outputBitForm_iff (by omega) (ρ n) σ' (by rw [hsσ']; exact hsPos), hsσ']
        dsimp only [σ', w, BoolCircuitDAG.eval]; rw [updateEnv_same, hD'sz]
      have hp2σ' : pow2Term.eval (ρ n) σ' = 2 ^ n := by
        calc pow2Term.eval (ρ n) σ'
            = pow2Term.eval (ρ n) σ := by
                dsimp only [NumTerm.eval]
                rw [hσ'Len, evalLen_updateStr_unused wVar _ (ρ n) _ pow2Term hw_p,
                  evalLen_updateStr_unused xVar _ (ρ n) _ pow2Term hx_p]
          _ = 2 ^ n := hp2σ
      have hftt : satSigmaB0 (ρ n) σ' fTT = evalTable n Tab x := by
        have hm' : σ' mVar = pow2Table (nTerm.eval (ρ n) σ') := by
          rw [hnσ']; dsimp only [σ', σ, σ₀]
          rw [updateEnv_ne _ _ hmw, updateEnv_ne _ _ hmx, updateEnv_ne _ _ hmc, updateEnv_same]
        have hx' : (σ' xVar).length = nTerm.eval (ρ n) σ' := by
          rw [hnσ']; dsimp only [σ']; rw [updateEnv_ne _ _ hxw, updateEnv_same]; exact hxlen
        have ht' : (σ' tVar).length = 2 ^ nTerm.eval (ρ n) σ' := by
          rw [hnσ']; dsimp only [σ', σ, σ₀]
          rw [updateEnv_ne _ _ htw, updateEnv_ne _ _ htx, updateEnv_ne _ _ htc,
            updateEnv_ne _ _ htm, updateEnv_same]; exact hTabLen
        have hsat_tt := sat_ttBitAtWord_iff (tVar := tVar) (mVar := mVar) (xVar := xVar)
          (nTerm := nTerm) (pow2Term := pow2Term) (vBase := vTT)
          (by dsimp only [vTT]; omega) (by dsimp only [vTT]; omega)
          (ρ n) σ' hm' (by rw [hp2σ', hnσ']) hx' ht'
        rw [hnσ'] at hsat_tt
        have hσ't : σ' tVar = Tab := by
          dsimp only [σ', σ, σ₀]
          rw [updateEnv_ne _ _ htw, updateEnv_ne _ _ htx, updateEnv_ne _ _ htc,
            updateEnv_ne _ _ htm, updateEnv_same]
        have hσ'x : σ' xVar = x := by
          dsimp only [σ']; rw [updateEnv_ne _ _ hxw, updateEnv_same]
        rw [hσ't, hσ'x] at hsat_tt
        exact hsat_tt
      have htab_eval : evalTable n Tab x = D'.eval x := by
        have hxmem : x ∈ wordsOfLen n := (mem_wordsOfLen_iff n x).mpr hxlen
        obtain ⟨idx, hidx, hword⟩ := List.getElem_of_mem hxmem
        have hidx' : idx < 2 ^ n := by rwa [wordsOfLen_length] at hidx
        have hmap := map_evalTable_eq_of_length hTabLen
        let ms := (wordsOfLen n).map (evalTable n Tab)
        have hget1 : ms[idx]'(by dsimp only [ms]; simp [hidx']) =
            Tab[idx]'(by rw [hTabLen]; exact hidx') := by
          dsimp only [ms]; simp [hmap]
        dsimp only [ms] at hget1
        rw [List.getElem_map, hword] at hget1
        rw [hget1]
        have hget2 : Tab[idx]'(by rw [hTabLen]; exact hidx') = evalPure C x := by
          let cs := (wordsOfLen n).map (evalPure C)
          have hget2' : cs[idx]'(by dsimp only [cs]; simp [hidx']) = evalPure C x := by
            dsimp only [cs]; rw [List.getElem_map, hword]
          exact hget2'
        rw [hget2, D.padToSize_eval hDwf s x, oracleCircuitToBoolDAG_eval_any C hCwf x]
      change satSigmaB0 (ρ n) σ' (.imp (validEvalTraceForm cVar xVar wVar nTerm sTerm vBase)
        (.neg (.iff (outputBitForm wVar sTerm vBase) fTT))) = true at hsat_w
      rw [satSigmaB0_imp, hval] at hsat_w
      change (!true || !satSigmaB0 (ρ n) σ' ((outputBitForm wVar sTerm vBase).iff fTT)) = true at hsat_w
      rw [satSigmaB0_iff, hout, hftt, htab_eval] at hsat_w
      simp at hsat_w

/-- **Pich (2015, §3) `V⁰` Truth-Table Naturalization Bridge (`v0_prem_naturalizes_tt_lb`):**
if `P : Word → Bool` is `InUniformAC0` (`AC⁰` + `V⁰`-certified) and `V⁰` proves `circuitLBTTBodyS2`
under `premForm` for `sTerm ≥ S n + 1`, then `(fun _ T => P T)` is simultaneously `AC⁰`-computable,
`P`-constructive (`ConstructiveProperty`), and useful against `S` (`UsefulAgainstBitSize`). -/
theorem v0_prem_naturalizes_tt_lb {tVar mVar cVar xVar wVar : Nat}
    (htm : tVar ≠ mVar) (htc : tVar ≠ cVar) (htx : tVar ≠ xVar) (htw : tVar ≠ wVar)
    (hmc : mVar ≠ cVar) (hmx : mVar ≠ xVar) (hmw : mVar ≠ wVar)
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm pow2Term sTerm : NumTerm}
    (ht_n : nTerm.hasStrVar tVar = false) (ht_p : pow2Term.hasStrVar tVar = false)
    (ht_s : sTerm.hasStrVar tVar = false)
    (hm_n : nTerm.hasStrVar mVar = false) (hm_p : pow2Term.hasStrVar mVar = false)
    (hm_s : sTerm.hasStrVar mVar = false)
    (hc_n : nTerm.hasStrVar cVar = false) (hc_p : pow2Term.hasStrVar cVar = false)
    (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_p : pow2Term.hasStrVar xVar = false)
    (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_p : pow2Term.hasStrVar wVar = false)
    (hw_s : sTerm.hasStrVar wVar = false)
    (premForm : SigmaB0Form) (hprem_c : premForm.hasStrVar cVar = false)
    (ρ : Nat → Nat → Nat) (S : Nat → Nat) (n₀ : Nat)
    (hn_eval : ∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n)
    (hp2_eval : ∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n)
    (hs_ge : ∀ n ≥ n₀, S n + 1 ≤ sTerm.eval (ρ n) (fun _ => []))
    (P : Word → Bool) (hP_ac0 : InUniformAC0 P)
    (hP_prem : ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
      satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n)) premForm = true)
    (π : SecondOrderKPTProof .v0
      [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
      [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
       premForm,
       circuitWellFormedForm cVar nTerm sTerm
         (max (max nTerm.maxVar sTerm.maxVar)
           (ttBitAtWord tVar mVar xVar nTerm pow2Term
             (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
      [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]) :
    InAC0NoXor P ∧ ConstructiveProperty (fun _ T => P T) ∧
      UsefulAgainstBitSize (fun _ T => P T) S :=
  ⟨hP_ac0.1, inUniformAC0_to_constructiveProperty hP_ac0,
    soKPTProof_tt_lb_useful htm htc htx htw hmc hmx hmw hcx hcw hxw
      ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
      premForm hprem_c ρ S n₀ hn_eval hp2_eval hs_ge (fun _ T => P T) hP_prem π⟩

/-- **Pich (2015, §3) `VTC⁰` Truth-Table Naturalization Bridge (`vtc0_prem_naturalizes_tt_lb`):**
if `P : Word → Bool` is `InUniformTC0` (`TC⁰` + `VTC⁰`-certified) and `VTC⁰` proves
`circuitLBTTBodyS2` under `premForm` for `sTerm ≥ S n + 1`, then `(fun _ T => P T)` is
simultaneously `TC⁰`-computable, `P`-constructive (`ConstructiveProperty`), and useful against `S`. -/
theorem vtc0_prem_naturalizes_tt_lb {tVar mVar cVar xVar wVar : Nat}
    (htm : tVar ≠ mVar) (htc : tVar ≠ cVar) (htx : tVar ≠ xVar) (htw : tVar ≠ wVar)
    (hmc : mVar ≠ cVar) (hmx : mVar ≠ xVar) (hmw : mVar ≠ wVar)
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm pow2Term sTerm : NumTerm}
    (ht_n : nTerm.hasStrVar tVar = false) (ht_p : pow2Term.hasStrVar tVar = false)
    (ht_s : sTerm.hasStrVar tVar = false)
    (hm_n : nTerm.hasStrVar mVar = false) (hm_p : pow2Term.hasStrVar mVar = false)
    (hm_s : sTerm.hasStrVar mVar = false)
    (hc_n : nTerm.hasStrVar cVar = false) (hc_p : pow2Term.hasStrVar cVar = false)
    (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_p : pow2Term.hasStrVar xVar = false)
    (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_p : pow2Term.hasStrVar wVar = false)
    (hw_s : sTerm.hasStrVar wVar = false)
    (premForm : SigmaB0Form) (hprem_c : premForm.hasStrVar cVar = false)
    (ρ : Nat → Nat → Nat) (S : Nat → Nat) (n₀ : Nat)
    (hn_eval : ∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n)
    (hp2_eval : ∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n)
    (hs_ge : ∀ n ≥ n₀, S n + 1 ≤ sTerm.eval (ρ n) (fun _ => []))
    (P : Word → Bool) (hP_tc0 : InUniformTC0 P)
    (hP_prem : ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
      satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n)) premForm = true)
    (π : SecondOrderKPTProof .vtc0
      [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
      [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
       premForm,
       circuitWellFormedForm cVar nTerm sTerm
         (max (max nTerm.maxVar sTerm.maxVar)
           (ttBitAtWord tVar mVar xVar nTerm pow2Term
             (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
      [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]) :
    InTC0 P ∧ ConstructiveProperty (fun _ T => P T) ∧
      UsefulAgainstBitSize (fun _ T => P T) S :=
  ⟨hP_tc0.1, inUniformTC0_to_constructiveProperty hP_tc0,
    soKPTProof_tt_lb_useful htm htc htx htw hmc hmx hmw hcx hcw hxw
      ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
      premForm hprem_c ρ S n₀ hn_eval hp2_eval hs_ge (fun _ T => P T) hP_prem π⟩

/-- **Pich (2015, §3) `VNC¹` Truth-Table Naturalization Bridge (`vnc1_prem_naturalizes_tt_lb`):**
if `P : Word → Bool` is `InUniformNC1` (`NC¹` + `VNC¹`-certified) and `VNC¹` proves
`circuitLBTTBodyS2` under `premForm` for `sTerm ≥ S n + 1`, then `(fun _ T => P T)` is
simultaneously `NC¹`-computable, `P`-constructive (`ConstructiveProperty`), and useful against `S`. -/
theorem vnc1_prem_naturalizes_tt_lb {tVar mVar cVar xVar wVar : Nat}
    (htm : tVar ≠ mVar) (htc : tVar ≠ cVar) (htx : tVar ≠ xVar) (htw : tVar ≠ wVar)
    (hmc : mVar ≠ cVar) (hmx : mVar ≠ xVar) (hmw : mVar ≠ wVar)
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm pow2Term sTerm : NumTerm}
    (ht_n : nTerm.hasStrVar tVar = false) (ht_p : pow2Term.hasStrVar tVar = false)
    (ht_s : sTerm.hasStrVar tVar = false)
    (hm_n : nTerm.hasStrVar mVar = false) (hm_p : pow2Term.hasStrVar mVar = false)
    (hm_s : sTerm.hasStrVar mVar = false)
    (hc_n : nTerm.hasStrVar cVar = false) (hc_p : pow2Term.hasStrVar cVar = false)
    (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_p : pow2Term.hasStrVar xVar = false)
    (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_p : pow2Term.hasStrVar wVar = false)
    (hw_s : sTerm.hasStrVar wVar = false)
    (premForm : SigmaB0Form) (hprem_c : premForm.hasStrVar cVar = false)
    (ρ : Nat → Nat → Nat) (S : Nat → Nat) (n₀ : Nat)
    (hn_eval : ∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n)
    (hp2_eval : ∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n)
    (hs_ge : ∀ n ≥ n₀, S n + 1 ≤ sTerm.eval (ρ n) (fun _ => []))
    (P : Word → Bool) (hP_nc1 : InUniformNC1 P)
    (hP_prem : ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
      satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n)) premForm = true)
    (π : SecondOrderKPTProof .vnc1
      [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
      [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
       premForm,
       circuitWellFormedForm cVar nTerm sTerm
         (max (max nTerm.maxVar sTerm.maxVar)
           (ttBitAtWord tVar mVar xVar nTerm pow2Term
             (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
      [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]) :
    InNC1 P ∧ ConstructiveProperty (fun _ T => P T) ∧
      UsefulAgainstBitSize (fun _ T => P T) S :=
  ⟨hP_nc1.1, inUniformNC1_to_constructiveProperty hP_nc1,
    soKPTProof_tt_lb_useful htm htc htx htw hmc hmx hmw hcx hcw hxw
      ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
      premForm hprem_c ρ S n₀ hn_eval hp2_eval hs_ge (fun _ T => P T) hP_prem π⟩

/-- **`VTC⁰` Truth-Table Natural Property Induction (`vtc0_tt_lb_induces_tc0_natural_property`):**
combining `vtc0_prem_naturalizes_tt_lb` with largeness (`LargeDensity`) yields a full
`TC⁰`-computable, `P`-constructive, large, useful natural property against circuit size `S`. -/
theorem vtc0_tt_lb_induces_tc0_natural_property {tVar mVar cVar xVar wVar : Nat}
    (htm : tVar ≠ mVar) (htc : tVar ≠ cVar) (htx : tVar ≠ xVar) (htw : tVar ≠ wVar)
    (hmc : mVar ≠ cVar) (hmx : mVar ≠ xVar) (hmw : mVar ≠ wVar)
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm pow2Term sTerm : NumTerm}
    (ht_n : nTerm.hasStrVar tVar = false) (ht_p : pow2Term.hasStrVar tVar = false)
    (ht_s : sTerm.hasStrVar tVar = false)
    (hm_n : nTerm.hasStrVar mVar = false) (hm_p : pow2Term.hasStrVar mVar = false)
    (hm_s : sTerm.hasStrVar mVar = false)
    (hc_n : nTerm.hasStrVar cVar = false) (hc_p : pow2Term.hasStrVar cVar = false)
    (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_p : pow2Term.hasStrVar xVar = false)
    (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_p : pow2Term.hasStrVar wVar = false)
    (hw_s : sTerm.hasStrVar wVar = false)
    (premForm : SigmaB0Form) (hprem_c : premForm.hasStrVar cVar = false)
    (ρ : Nat → Nat → Nat) (S invDenom : Nat → Nat) (n₀ : Nat)
    (hn_eval : ∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n)
    (hp2_eval : ∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n)
    (hs_ge : ∀ n ≥ n₀, S n + 1 ≤ sTerm.eval (ρ n) (fun _ => []))
    (P : Word → Bool) (hP_tc0 : InUniformTC0 P)
    (hLarge : LargeDensity (fun _ T => P T) invDenom)
    (hP_prem : ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
      satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n)) premForm = true)
    (π : SecondOrderKPTProof .vtc0
      [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
      [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
       premForm,
       circuitWellFormedForm cVar nTerm sTerm
         (max (max nTerm.maxVar sTerm.maxVar)
           (ttBitAtWord tVar mVar xVar nTerm pow2Term
             (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
      [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]) :
    InTC0 P ∧ ConstructiveProperty (fun _ T => P T) ∧
      LargeDensity (fun _ T => P T) invDenom ∧ UsefulAgainstBitSize (fun _ T => P T) S := by
  obtain ⟨h1, h2, h3⟩ := vtc0_prem_naturalizes_tt_lb htm htc htx htw hmc hmx hmw hcx hcw hxw
    ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
    premForm hprem_c ρ S n₀ hn_eval hp2_eval hs_ge P hP_tc0 hP_prem π
  exact ⟨h1, h2, hLarge, h3⟩

/-- **`VNC¹` Truth-Table Natural Property Induction (`vnc1_tt_lb_induces_nc1_natural_property`):**
combining `vnc1_prem_naturalizes_tt_lb` with largeness (`LargeDensity`) yields a full
`NC¹`-computable, `P`-constructive, large, useful natural property against circuit size `S`. -/
theorem vnc1_tt_lb_induces_nc1_natural_property {tVar mVar cVar xVar wVar : Nat}
    (htm : tVar ≠ mVar) (htc : tVar ≠ cVar) (htx : tVar ≠ xVar) (htw : tVar ≠ wVar)
    (hmc : mVar ≠ cVar) (hmx : mVar ≠ xVar) (hmw : mVar ≠ wVar)
    (hcx : cVar ≠ xVar) (hcw : cVar ≠ wVar) (hxw : xVar ≠ wVar)
    {nTerm pow2Term sTerm : NumTerm}
    (ht_n : nTerm.hasStrVar tVar = false) (ht_p : pow2Term.hasStrVar tVar = false)
    (ht_s : sTerm.hasStrVar tVar = false)
    (hm_n : nTerm.hasStrVar mVar = false) (hm_p : pow2Term.hasStrVar mVar = false)
    (hm_s : sTerm.hasStrVar mVar = false)
    (hc_n : nTerm.hasStrVar cVar = false) (hc_p : pow2Term.hasStrVar cVar = false)
    (hc_s : sTerm.hasStrVar cVar = false)
    (hx_n : nTerm.hasStrVar xVar = false) (hx_p : pow2Term.hasStrVar xVar = false)
    (hx_s : sTerm.hasStrVar xVar = false)
    (hw_n : nTerm.hasStrVar wVar = false) (hw_p : pow2Term.hasStrVar wVar = false)
    (hw_s : sTerm.hasStrVar wVar = false)
    (premForm : SigmaB0Form) (hprem_c : premForm.hasStrVar cVar = false)
    (ρ : Nat → Nat → Nat) (S invDenom : Nat → Nat) (n₀ : Nat)
    (hn_eval : ∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n)
    (hp2_eval : ∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n)
    (hs_ge : ∀ n ≥ n₀, S n + 1 ≤ sTerm.eval (ρ n) (fun _ => []))
    (P : Word → Bool) (hP_nc1 : InUniformNC1 P)
    (hLarge : LargeDensity (fun _ T => P T) invDenom)
    (hP_prem : ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
      satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n)) premForm = true)
    (π : SecondOrderKPTProof .vnc1
      [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
      [isPow2TableForm mVar nTerm pow2Term (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
       premForm,
       circuitWellFormedForm cVar nTerm sTerm
         (max (max nTerm.maxVar sTerm.maxVar)
           (ttBitAtWord tVar mVar xVar nTerm pow2Term
             (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
      [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm]) :
    InNC1 P ∧ ConstructiveProperty (fun _ T => P T) ∧
      LargeDensity (fun _ T => P T) invDenom ∧ UsefulAgainstBitSize (fun _ T => P T) S := by
  obtain ⟨h1, h2, h3⟩ := vnc1_prem_naturalizes_tt_lb htm htc htx htw hmc hmx hmw hcx hcw hxw
    ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
    premForm hprem_c ρ S n₀ hn_eval hp2_eval hs_ge P hP_nc1 hP_prem π
  exact ⟨h1, h2, hLarge, h3⟩

end PNP.VTC0AndVNC1KPTWitnessing
