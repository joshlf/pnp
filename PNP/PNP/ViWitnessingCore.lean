/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderPHDefinability
import PNP.BoundedArithHierarchyConservativity
import PNP.Vi0AC0FormulaRel

/-!
# Arbitrary-Level `V^i` Witnessing (`FP^{Σᵖ_{i-1}}` & KPT `Σ^B_{i+1}`)

Constructively establishes the arbitrary-level (`i ≥ 1`) witnessing theorems for the second-order
bounded arithmetic hierarchy `V¹, V², ..., V^i` (`ViProof i`) over clocked `BinaryMachine`
transducers and polynomial-hierarchy classes `InBM_SigmaP` / `InBM_PiP` (building on `V⁰` `AC⁰`
witnessing in `PNP.Vi0AC0Witnessing`):

1. **Section 1 — Arbitrary-Level Oracle Word Transducers (`InBM_FP_SigmaP`) & Functional Certificates:**
   - Defines `InBM_FP_SigmaP lvl f` (`FP^{Σᵖ_{lvl}}`) as the closure of clocked `BinaryMachine`
     `CorePolyTimeFn` functions and `InBM_SigmaP lvl` oracle queries under composition, pairing,
     branching, and polynomially length-bounded iteration.
   - Proves `inBM_FP_SigmaP_zero_iff` (`InBM_FP_SigmaP 0 f ↔ InBM_FP f`), monotonicity
     `inBM_FP_SigmaP_mono`, evaluation of every `IsSigmaOrPiB lvl` `SOFormula` inside
     `InBM_FP_SigmaP lvl` (`inBM_FP_SigmaP_of_sigmaOrPi_eval`), and functional-graph certificate
     compilation `inBM_FP_SigmaP_decider_in_deltaP` (`FP^{Σᵖ_{lvl}} ⊆ Σᵖ_{lvl+1} ∩ Πᵖ_{lvl+1}`).
2. **Section 2 — Arbitrary-Level `V^i` (`i ≥ 1`) `Σ^B_i` Witnessing (`vi_sigmaB_i_witnessing`):**
   - Uniformly witnesses every `ViProof i` (`i ≥ 1`) derivation of a `Σ^B_i` formula in
     `InBM_FP_SigmaP (i - 1)` (`FP^{Σᵖ_{i-1}}`), matching Cook–Nguyen Ch. IX §4 / Buss 1986.
3. **Section 3 — KPT `Σ^B_{i+1}` Student–Teacher Witnessing (`vi_sigmaB_succ_witnessing`):**
   - Extracts constant-round (`O(1)`) `FP^{Σᵖ_{i-1}}` Student vs. `Π^B_i` counterexample Teacher
     protocols (`KPTProtoWord`) from every `ViProof i` proof of a `Σ^B_{i+1}` `∃∀` / `∀∃` formula.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Clocked Oracle Word Transducers (`InBM_FP_SigmaP`) & `Δᵖ_{lvl+1}` Certificates -/

/-- Self-delimiting bounded length predicate for clocked oracle transducers. -/
def PolyWordBound (bound : Word → Nat) : Prop :=
  ∃ c k : Nat, ∀ x : Word, bound x ≤ c * (x.length + 1) ^ k

/-- Polynomial-length preservation for a single-step transition function over state words. -/
def StepLenBounded (bound : Word → Nat) (step : Word → Nat → Word → Word) (x : Word)
    (stateBound : Nat) : Prop :=
  ∀ t (s : Word), t < bound x → s.length ≤ stateBound → (step x t s).length ≤ stateBound

/-- Inductive characterization of `FP^A` (`OraclePolyFn A f`): clocked `BinaryMachine` word
functions augmented with queries to an oracle predicate `A : Word → Bool`, closed under
composition, pairing, conditional branching, and polynomially bounded loops whose intermediate
states remain polynomially bounded in `|x|`. -/
inductive OraclePolyFn (A : Word → Bool) : (Word → Word) → Prop where
  | base {f : Word → Word} (hf : CorePolyTimeFn f) : OraclePolyFn A f
  | query : OraclePolyFn A (fun x => [A x])
  | comp {g f : Word → Word} (hg : OraclePolyFn A g) (hf : OraclePolyFn A f) :
      OraclePolyFn A (fun x => g (f x))
  | pair {f g : Word → Word} (hf : OraclePolyFn A f) (hg : OraclePolyFn A g) :
      OraclePolyFn A (fun x => pairWord (f x) (g x))
  | ite {c : Word → Bool} {f g : Word → Word}
      (hc : OraclePolyFn A (fun x => [c x]))
      (hf : OraclePolyFn A f) (hg : OraclePolyFn A g) :
      OraclePolyFn A (fun x => if c x then f x else g x)
  | loop {bound : Word → Nat} {init : Word → Word} {step : Word → Nat → Word → Word}
      (cb kb cs ks : Nat)
      (hb : CorePolyTimeFn (fun x => List.replicate (bound x) true))
      (hbl : ∀ x, bound x ≤ cb * (x.length + 1) ^ kb)
      (hinit : OraclePolyFn A init)
      (hinitLen : ∀ x, (init x).length ≤ cs * (x.length + 1) ^ ks)
      (hstep : OraclePolyFn A (fun p =>
        step (fstWord (fstWord p)) (sndWord (fstWord p)).length (sndWord p)))
      (hstepLen : ∀ x t s, t < bound x → s.length ≤ cs * (x.length + 1) ^ ks →
        (step x t s).length ≤ cs * (x.length + 1) ^ ks) :
      OraclePolyFn A (fun x =>
        (List.range (bound x)).foldl (fun s t => step x t s) (init x))

/-- Extensionality for `OraclePolyFn A`. -/
theorem OraclePolyFn.of_eq {A : Word → Bool} {f g : Word → Word}
    (hf : OraclePolyFn A f) (heq : ∀ x, f x = g x) : OraclePolyFn A g := by
  have hfn : f = g := funext heq
  rwa [← hfn]

/-- Every `OraclePolyFn A f` admits an explicit polynomial output-length bound `c * (|x| + 1) ^ k`. -/
theorem oraclePolyFn_poly_len {A : Word → Bool} {f : Word → Word} (hf : OraclePolyFn A f) :
    ∃ c k : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ k := by
  induction hf with
  | base h =>
      rcases h with ⟨w⟩
      exact ⟨w.coeff, w.deg, w.len_le⟩
  | query =>
      refine ⟨1, 0, fun x => ?_⟩
      simp
  | @comp g f _ _ ihg ihf =>
      rcases ihg with ⟨cg, kg, hlg⟩
      rcases ihf with ⟨cf, kf, hlf⟩
      refine ⟨cg * (cf + 1) ^ kg, kf * kg, fun x => ?_⟩
      have h1 : (g (f x)).length ≤ cg * ((f x).length + 1) ^ kg := hlg (f x)
      have h2 : (f x).length + 1 ≤ (cf + 1) * (x.length + 1) ^ kf := by
        have hp : 1 ≤ (x.length + 1) ^ kf := Nat.pow_pos (Nat.succ_pos _)
        have := hlf x
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have h3 : ((f x).length + 1) ^ kg ≤ ((cf + 1) * (x.length + 1) ^ kf) ^ kg :=
        Nat.pow_le_pow_left h2 kg
      rw [Nat.mul_pow, ← Nat.pow_mul] at h3
      exact Nat.le_trans h1 (by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left cg h3)
  | @pair f g _ _ ihf ihg =>
      rcases ihf with ⟨cf, kf, hlf⟩
      rcases ihg with ⟨cg, kg, hlg⟩
      refine ⟨2 * cf + cg + 1, max kf kg, fun x => ?_⟩
      have hp1 : (x.length + 1) ^ kf ≤ (x.length + 1) ^ max kf kg :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
      have hp2 : (x.length + 1) ^ kg ≤ (x.length + 1) ^ max kf kg :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
      have hp0 : 1 ≤ (x.length + 1) ^ max kf kg := Nat.pow_pos (Nat.succ_pos _)
      have h1 := Nat.le_trans (hlf x) (Nat.mul_le_mul_left cf hp1)
      have h2 := Nat.le_trans (hlg x) (Nat.mul_le_mul_left cg hp2)
      rw [pairWord_length]
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
  | @ite c f g _ _ _ _ ihf ihg =>
      rcases ihf with ⟨cf, kf, hlf⟩
      rcases ihg with ⟨cg, kg, hlg⟩
      refine ⟨cf + cg, max kf kg, fun x => ?_⟩
      have hp1 : (x.length + 1) ^ kf ≤ (x.length + 1) ^ max kf kg :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
      have hp2 : (x.length + 1) ^ kg ≤ (x.length + 1) ^ max kf kg :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
      have h1 := Nat.le_trans (hlf x) (Nat.mul_le_mul_left cf hp1)
      have h2 := Nat.le_trans (hlg x) (Nat.mul_le_mul_left cg hp2)
      rw [Nat.add_mul]
      by_cases hcx : c x <;> simp [hcx] <;> omega
  | @loop bound init step cb kb cs ks _ _ _ hinitLen _ hstepLen _ _ =>
      refine ⟨cs, ks, fun x => ?_⟩
      have haux : ∀ m : Nat, m ≤ bound x →
          ((List.range m).foldl (fun s t => step x t s) (init x)).length ≤
            cs * (x.length + 1) ^ ks := by
        intro m hm
        induction m with
        | zero => exact hinitLen x
        | succ m' ihm =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact hstepLen x m' _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self m') hm)
              (ihm (Nat.le_of_succ_le hm))
      exact haux (bound x) (Nat.le_refl _)

/-- Arbitrary-level polynomial-time oracle word transducer class `FP^{Σᵖ_{lvl}}`.
At `lvl = 0` (`FP^{Σᵖ_0} = FP`), coincides with `InBM_FP` (`CorePolyTimeFn`); at `lvl ≥ 1`,
models clocked `BinaryMachine` polynomial-time computation with oracle queries to some
`A ∈ InBM_SigmaP lvl`. -/
def InBM_FP_SigmaP : Nat → (Word → Word) → Prop
  | 0, f => InBM_FP f
  | lvl + 1, f => ∃ A : Word → Bool, InBM_SigmaP (lvl + 1) A ∧ OraclePolyFn A f

/-- At level `0`, `InBM_FP_SigmaP 0 f` is definitionally `InBM_FP f` (`FP`). -/
theorem inBM_FP_SigmaP_zero_iff (f : Word → Word) :
    InBM_FP_SigmaP 0 f ↔ InBM_FP f := Iff.rfl

/-- Extensionality for `InBM_FP_SigmaP lvl`. -/
theorem InBM_FP_SigmaP.of_eq {lvl : Nat} {f g : Word → Word}
    (hf : InBM_FP_SigmaP lvl f) (heq : ∀ x, f x = g x) : InBM_FP_SigmaP lvl g := by
  have hfn : f = g := funext heq
  rwa [← hfn]

/-- Every pure `CorePolyTimeFn` word function lies in `InBM_FP_SigmaP lvl` for every `lvl`. -/
theorem corePolyTimeFn_to_inBM_FP_SigmaP {lvl : Nat} {f : Word → Word} (hf : CorePolyTimeFn f) :
    InBM_FP_SigmaP lvl f := by
  cases lvl with
  | zero => exact (corePolyTimeFn_iff_bmPolyTimeFn f).mp hf
  | succ k =>
      refine ⟨fun _ => false, inBM_P_to_alt true (k + 1) ((inBM_P_iff_corePolyTimeFn _).mpr (core_const [false])),
        .base hf⟩

/-- Every `InBM_FP` function lies in `InBM_FP_SigmaP lvl` for every `lvl`. -/
theorem inBM_FP_to_inBM_FP_SigmaP {lvl : Nat} {f : Word → Word} (hf : InBM_FP f) :
    InBM_FP_SigmaP lvl f :=
  corePolyTimeFn_to_inBM_FP_SigmaP ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf)

/-- Every `OraclePolyFn A f` over a `P`-decidable oracle `A` collapses to `CorePolyTimeFn f`. -/
theorem oraclePolyFn_inBM_P_to_core {A : Word → Bool} (hA : InBM_P A) :
    ∀ {f : Word → Word}, OraclePolyFn A f → CorePolyTimeFn f
  | _, .base hf => hf
  | _, .query => (inBM_P_iff_corePolyTimeFn A).mp hA
  | _, .comp hg hf =>
      core_comp (oraclePolyFn_inBM_P_to_core hA hg) (oraclePolyFn_inBM_P_to_core hA hf)
  | _, .pair hf hg =>
      core_pair (oraclePolyFn_inBM_P_to_core hA hf) (oraclePolyFn_inBM_P_to_core hA hg)
  | _, .ite hc hf hg =>
      core_iteBool (oraclePolyFn_inBM_P_to_core hA hc)
        (oraclePolyFn_inBM_P_to_core hA hf) (oraclePolyFn_inBM_P_to_core hA hg)
  | _, @OraclePolyFn.loop _ bound init step cb kb cs ks hb hbl hinit hinitLen hstep hstepLen => by
      have hinitC := oraclePolyFn_inBM_P_to_core hA hinit
      have hstepC := oraclePolyFn_inBM_P_to_core hA hstep
      let stepWrap : Bool → Word → Word → Word := fun _ acc u =>
        let rem := fstWord (fstWord acc)
        let idx := sndWord (fstWord acc)
        let st := sndWord acc
        if rem.isEmpty then acc
        else pairWord (pairWord rem.tail (true :: idx)) (step u idx.length st)
      have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
      have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
      have hrem := core_fst_of (core_fst_of hacc)
      have hidx := core_snd_of (core_fst_of hacc)
      have hst := core_snd_of hacc
      have hcall : CorePolyTimeFn (fun p =>
          step (sndWord (sndWord p)) (sndWord (fstWord (fstWord (sndWord p)))).length
            (sndWord (fstWord (sndWord p)))) :=
        (core_comp hstepC (core_pair (core_pair hu hidx) hst)).of_eq fun p => by
          simp only [fstWord_pairWord, sndWord_pairWord]
      have hsw : CorePolyTimeFn (fun p =>
          stepWrap ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
        (core_ite (core_isNil_of hrem) hacc
          (core_pair (core_pair (core_tailW_of hrem) (core_consBit_of hidx true)) hcall)).of_eq
          fun p => by
            dsimp only [stepWrap]
            cases fstWord (fstWord (fstWord (sndWord p))) <;> rfl
      have hloop := core_loopBits_bounded hb
        (core_pair (core_pair hb (core_const [])) hinitC) hsw
        (fun u acc => ∃ rem idx st, acc = pairWord (pairWord rem idx) st ∧
          rem.length + idx.length = bound u ∧ st.length ≤ cs * (u.length + 1) ^ ks)
        (4 * cb + cs + 6) (max kb ks)
        (fun u => ⟨List.replicate (bound u) true, [], _, rfl, by simp, hinitLen u⟩)
        (fun u _ acc ⟨rem, idx, st, heq, hsum, hslen⟩ => by
          subst heq
          have hp1 : (u.length + 1) ^ kb ≤ (u.length + 1) ^ max kb ks :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
          have hp2 : (u.length + 1) ^ ks ≤ (u.length + 1) ^ max kb ks :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
          have hp0 : 1 ≤ (u.length + 1) ^ max kb ks := Nat.pow_pos (Nat.succ_pos _)
          have hbu : bound u ≤ cb * (u.length + 1) ^ max kb ks :=
            Nat.le_trans (hbl u) (Nat.mul_le_mul_left cb hp1)
          have hst' : st.length ≤ cs * (u.length + 1) ^ max kb ks :=
            Nat.le_trans hslen (Nat.mul_le_mul_left cs hp2)
          refine ⟨?_, ?_⟩
          · have h2 : 4 * rem.length + 2 * idx.length ≤ 4 * (cb * (u.length + 1) ^ max kb ks) := by omega
            rw [pairWord_length, pairWord_length]
            have hdist : (4 * cb + cs + 6) * (u.length + 1) ^ max kb ks =
                4 * (cb * (u.length + 1) ^ max kb ks) + cs * (u.length + 1) ^ max kb ks +
                  6 * (u.length + 1) ^ max kb ks := by
              simp only [Nat.add_mul, Nat.mul_assoc]
            rw [hdist]
            omega
          · cases rem with
            | nil => exact ⟨[], idx, st, by simp [stepWrap], hsum, hslen⟩
            | cons _ rs =>
                refine ⟨rs, true :: idx, step u idx.length st, by simp [stepWrap],
                  by simp only [List.length_cons] at hsum ⊢; omega,
                  hstepLen u idx.length st (by simp only [List.length_cons] at hsum; omega) hslen⟩)
      have hfold : ∀ (ks rem idx st u : Word), rem.length = ks.length →
          sndWord (ks.foldl (fun a b => stepWrap b a u) (pairWord (pairWord rem idx) st)) =
            (List.range ks.length).foldl (fun s t => step u (idx.length + t) s) st := by
        intro ks
        induction ks with
        | nil => intros; simp
        | cons b₀ ks ih =>
            intro rem idx st u hlen
            cases rem with
            | nil => simp at hlen
            | cons c rs =>
                rw [List.foldl_cons]
                have hst1 : stepWrap b₀ (pairWord (pairWord (c :: rs) idx) st) u =
                    pairWord (pairWord rs (true :: idx)) (step u idx.length st) := by
                  simp [stepWrap]
                rw [hst1, ih rs (true :: idx) (step u idx.length st) u (Nat.succ.inj hlen)]
                simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.foldl_cons,
                  Nat.add_zero, List.foldl_map]
                congr 1; funext s t
                rw [show idx.length + 1 + t = idx.length + (t + 1) by omega]
      exact (core_snd_of hloop).of_eq fun u => by
        have hf := hfold (List.replicate (bound u) true) (List.replicate (bound u) true) [] (init u) u rfl
        simpa using hf

/-- Lifting `OraclePolyFn` under a tagged oracle disjunction: if `A₀, A₁` are simulated by
`A (false :: w) = A₀ w` and `A (true :: w) = A₁ w`, both `OraclePolyFn A₀` and `OraclePolyFn A₁`
embed into `OraclePolyFn A`. -/
theorem oraclePolyFn_precomp_oracle {A B : Word → Bool} (tag : Word → Word)
    (htag : CorePolyTimeFn tag) (hAB : ∀ w, B w = A (tag w)) :
    ∀ {f : Word → Word}, OraclePolyFn B f → OraclePolyFn A f
  | _, .base hf => .base hf
  | _, .query =>
      (OraclePolyFn.comp OraclePolyFn.query (OraclePolyFn.base htag)).of_eq fun x => by
        simp [hAB]
  | _, .comp hg hf => .comp (oraclePolyFn_precomp_oracle tag htag hAB hg)
      (oraclePolyFn_precomp_oracle tag htag hAB hf)
  | _, .pair hf hg => .pair (oraclePolyFn_precomp_oracle tag htag hAB hf)
      (oraclePolyFn_precomp_oracle tag htag hAB hg)
  | _, .ite hc hf hg => .ite (oraclePolyFn_precomp_oracle tag htag hAB hc)
      (oraclePolyFn_precomp_oracle tag htag hAB hf)
      (oraclePolyFn_precomp_oracle tag htag hAB hg)
  | _, .loop cb kb cs ks hb hbl hinit hinitLen hstep hstepLen =>
      .loop cb kb cs ks hb hbl
        (oraclePolyFn_precomp_oracle tag htag hAB hinit) hinitLen
        (oraclePolyFn_precomp_oracle tag htag hAB hstep) hstepLen

/-- Combine two `InBM_SigmaP lvl` predicates into a single tagged oracle in `InBM_SigmaP lvl`. -/
theorem inBM_SigmaP_tagged_pair {lvl : Nat} {A₀ A₁ : Word → Bool}
    (h₀ : InBM_SigmaP lvl A₀) (h₁ : InBM_SigmaP lvl A₁) :
    InBM_SigmaP lvl (fun z => match z with | [] => false | false :: u => A₀ u | true :: u => A₁ u) := by
  let L₀ : Word → Bool := fun z => !z.isEmpty && !(z.headD false) && A₀ z.tail
  let L₁ : Word → Bool := fun z => !z.isEmpty && z.headD false && A₁ z.tail
  have hL₀ : InBM_SigmaP lvl L₀ := by
    have hp0 : InBM_P (fun z : Word => !z.isEmpty && !(z.headD false)) :=
      inBM_P_and (inBM_P_not ((inBM_P_iff_corePolyTimeFn _).mpr core_isNil))
        (inBM_P_not ((inBM_P_iff_corePolyTimeFn _).mpr (core_headBool core_id)))
    exact inBM_Alt_and (inBM_P_to_alt true lvl hp0)
      (inBM_Alt_precomp h₀ ((corePolyTimeFn_iff_bmPolyTimeFn _).mp core_tailW))
  have hL₁ : InBM_SigmaP lvl L₁ := by
    have hp1 : InBM_P (fun z : Word => !z.isEmpty && z.headD false) :=
      inBM_P_and (inBM_P_not ((inBM_P_iff_corePolyTimeFn _).mpr core_isNil))
        ((inBM_P_iff_corePolyTimeFn _).mpr (core_headBool core_id))
    exact inBM_Alt_and (inBM_P_to_alt true lvl hp1)
      (inBM_Alt_precomp h₁ ((corePolyTimeFn_iff_bmPolyTimeFn _).mp core_tailW))
  have heq : (fun z => match z with | [] => false | false :: u => A₀ u | true :: u => A₁ u) =
      (fun z => L₀ z || L₁ z) := by
    funext z
    cases z with
    | nil => rfl
    | cons b u => cases b <;> simp [L₀, L₁]
  exact heq.symm ▸ inBM_Alt_or hL₀ hL₁

/-- Monotonicity of `InBM_FP_SigmaP` across levels `i ≤ j`. -/
theorem inBM_FP_SigmaP_mono {i j : Nat} (hij : i ≤ j) {f : Word → Word}
    (hf : InBM_FP_SigmaP i f) : InBM_FP_SigmaP j f := by
  cases i with
  | zero => exact inBM_FP_to_inBM_FP_SigmaP hf
  | succ k =>
      cases j with
      | zero => omega
      | succ m =>
          rcases hf with ⟨A, hA, hprog⟩
          exact ⟨A, inBM_SigmaP_mono hij hA, hprog⟩

/-- `InBM_FP_SigmaP lvl` contains every `CorePolyTimeFn` and every `InBM_SigmaP lvl` /
`InBM_PiP lvl` predicate indicator, and is closed under composition, pairing, branching, and
polynomially bounded loops. -/
theorem inBM_FP_SigmaP_query_sigma {lvl : Nat} {A : Word → Bool} (hA : InBM_SigmaP lvl A) :
    InBM_FP_SigmaP lvl (fun x => [A x]) := by
  cases lvl with
  | zero =>
      exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
        ((inBM_P_iff_corePolyTimeFn A).mp ((inBM_SigmaP_zero_iff_inBM_P A).mp hA))
  | succ k => exact ⟨A, hA, .query⟩

/-- Every `InBM_PiP lvl` predicate is decidable inside `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_query_pi {lvl : Nat} {A : Word → Bool} (hA : InBM_PiP lvl A) :
    InBM_FP_SigmaP lvl (fun x => [A x]) := by
  cases lvl with
  | zero =>
      exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
        ((inBM_P_iff_corePolyTimeFn A).mp ((inBM_PiP_zero_iff_inBM_P A).mp hA))
  | succ k =>
      have hneg : InBM_SigmaP (k + 1) (fun x => !A x) :=
        (inBM_SigmaP_compl_iff_inBM_PiP (k + 1) A).mpr hA
      refine ⟨fun x => !A x, hneg, ?_⟩
      exact (OraclePolyFn.comp (OraclePolyFn.base (core_notBool (core_headBool core_id)))
        OraclePolyFn.query).of_eq fun x => by
        simp [Bool.not_not]

/-- Composition closure for `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_comp {lvl : Nat} {g f : Word → Word}
    (hg : InBM_FP_SigmaP lvl g) (hf : InBM_FP_SigmaP lvl f) :
    InBM_FP_SigmaP lvl (fun x => g (f x)) := by
  cases lvl with
  | zero =>
      exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
        (core_comp ((corePolyTimeFn_iff_bmPolyTimeFn g).mpr hg)
          ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf))
  | succ k =>
      rcases hg with ⟨A₁, hA₁, pg⟩
      rcases hf with ⟨A₀, hA₀, pf⟩
      let A : Word → Bool := fun z => match z with | [] => false | false :: u => A₀ u | true :: u => A₁ u
      have hA : InBM_SigmaP (k + 1) A := inBM_SigmaP_tagged_pair hA₀ hA₁
      have pf' : OraclePolyFn A f :=
        oraclePolyFn_precomp_oracle (A := A) (B := A₀) (fun u => false :: u)
          (core_consBit false) (fun _ => rfl) pf
      have pg' : OraclePolyFn A g :=
        oraclePolyFn_precomp_oracle (A := A) (B := A₁) (fun u => true :: u)
          (core_consBit true) (fun _ => rfl) pg
      exact ⟨A, hA, .comp pg' pf'⟩

/-- Pairing closure for `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_pair {lvl : Nat} {f g : Word → Word}
    (hf : InBM_FP_SigmaP lvl f) (hg : InBM_FP_SigmaP lvl g) :
    InBM_FP_SigmaP lvl (fun x => pairWord (f x) (g x)) := by
  cases lvl with
  | zero =>
      exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
        (core_pair ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf)
          ((corePolyTimeFn_iff_bmPolyTimeFn g).mpr hg))
  | succ k =>
      rcases hf with ⟨A₀, hA₀, pf⟩
      rcases hg with ⟨A₁, hA₁, pg⟩
      let A : Word → Bool := fun z => match z with | [] => false | false :: u => A₀ u | true :: u => A₁ u
      exact ⟨A, inBM_SigmaP_tagged_pair hA₀ hA₁,
        .pair (oraclePolyFn_precomp_oracle (A := A) (B := A₀) (fun u => false :: u)
            (core_consBit false) (fun _ => rfl) pf)
          (oraclePolyFn_precomp_oracle (A := A) (B := A₁) (fun u => true :: u)
            (core_consBit true) (fun _ => rfl) pg)⟩

/-- Conditional branching closure for `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_ite {lvl : Nat} {c : Word → Bool} {f g : Word → Word}
    (hc : InBM_FP_SigmaP lvl (fun x => [c x]))
    (hf : InBM_FP_SigmaP lvl f) (hg : InBM_FP_SigmaP lvl g) :
    InBM_FP_SigmaP lvl (fun x => if c x then f x else g x) := by
  cases lvl with
  | zero =>
      exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
        (core_iteBool ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hc)
          ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf)
          ((corePolyTimeFn_iff_bmPolyTimeFn g).mpr hg))
  | succ k =>
      rcases hc with ⟨Ac, hAc, pc⟩
      rcases hf with ⟨Af, hAf, pf⟩
      rcases hg with ⟨Ag, hAg, pg⟩
      let A₁ : Word → Bool := fun z => match z with | [] => false | false :: u => Af u | true :: u => Ag u
      have hA₁ : InBM_SigmaP (k + 1) A₁ := inBM_SigmaP_tagged_pair hAf hAg
      let A : Word → Bool := fun z => match z with | [] => false | false :: u => Ac u | true :: u => A₁ u
      have hA : InBM_SigmaP (k + 1) A := inBM_SigmaP_tagged_pair hAc hA₁
      have pc' : OraclePolyFn A (fun x => [c x]) :=
        oraclePolyFn_precomp_oracle (A := A) (B := Ac) (fun u => false :: u)
          (core_consBit false) (fun _ => rfl) pc
      have pf' : OraclePolyFn A f :=
        oraclePolyFn_precomp_oracle (A := A) (B := Af) (fun u => true :: false :: u)
          (core_comp (core_consBit true) (core_consBit false)) (fun _ => rfl) pf
      have pg' : OraclePolyFn A g :=
        oraclePolyFn_precomp_oracle (A := A) (B := Ag) (fun u => true :: true :: u)
          (core_comp (core_consBit true) (core_consBit true)) (fun _ => rfl) pg
      exact ⟨A, hA, .ite pc' pf' pg'⟩

/-- Polynomially bounded loop closure for `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_loop {lvl : Nat} {bound : Word → Nat} {init : Word → Word}
    {step : Word → Nat → Word → Word} (cb kb cs ks : Nat)
    (hb : CorePolyTimeFn (fun x => List.replicate (bound x) true))
    (hbl : ∀ x, bound x ≤ cb * (x.length + 1) ^ kb)
    (hinit : InBM_FP_SigmaP lvl init)
    (hinitLen : ∀ x, (init x).length ≤ cs * (x.length + 1) ^ ks)
    (hstep : InBM_FP_SigmaP lvl (fun p =>
      step (fstWord (fstWord p)) (sndWord (fstWord p)).length (sndWord p)))
    (hstepLen : ∀ x t s, t < bound x → s.length ≤ cs * (x.length + 1) ^ ks →
      (step x t s).length ≤ cs * (x.length + 1) ^ ks) :
    InBM_FP_SigmaP lvl (fun x =>
      (List.range (bound x)).foldl (fun s t => step x t s) (init x)) := by
  cases lvl with
  | zero =>
      exact (corePolyTimeFn_iff_bmPolyTimeFn _).mp
        (oraclePolyFn_inBM_P_to_core ((inBM_P_iff_corePolyTimeFn _).mpr (core_const [false]))
          (.loop cb kb cs ks hb hbl
            (.base ((corePolyTimeFn_iff_bmPolyTimeFn init).mpr hinit)) hinitLen
            (.base ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hstep)) hstepLen))
  | succ k =>
      rcases hinit with ⟨A₀, hA₀, pinit⟩
      rcases hstep with ⟨A₁, hA₁, pstep⟩
      let A : Word → Bool := fun z => match z with | [] => false | false :: u => A₀ u | true :: u => A₁ u
      refine ⟨A, inBM_SigmaP_tagged_pair hA₀ hA₁,
        .loop cb kb cs ks hb hbl
          (oraclePolyFn_precomp_oracle (A := A) (B := A₀) (fun u => false :: u)
            (core_consBit false) (fun _ => rfl) pinit)
          hinitLen
          (oraclePolyFn_precomp_oracle (A := A) (B := A₁) (fun u => true :: u)
            (core_consBit true) (fun _ => rfl) pstep)
          hstepLen⟩

/-- Polynomial output-length bound for every `InBM_FP_SigmaP lvl f`. -/
theorem inBM_FP_SigmaP_poly_len {lvl : Nat} {f : Word → Word} (hf : InBM_FP_SigmaP lvl f) :
    ∃ c k : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ k := by
  cases lvl with
  | zero =>
      rcases ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf) with ⟨w⟩
      exact ⟨w.coeff, w.deg, w.len_le⟩
  | succ k =>
      rcases hf with ⟨_, _, p⟩
      exact oraclePolyFn_poly_len p

/-- Every `IsSigmaOrPiB lvl φ = true` `SOFormula` evaluates inside `InBM_FP_SigmaP lvl` given
`CorePolyTimeFn` environments. -/
theorem inBM_FP_SigmaP_of_sigmaOrPi_eval {lvl : Nat} (φ : SOFormula)
    (hφ : IsSigmaOrPiB lvl φ = true)
    {ρFn : Word → Nat → Nat} {σFn : Word → Nat → Word}
    (hρ : ∀ y, CorePolyTimeFn (fun u => List.replicate (ρFn u y) true))
    (hσ : ∀ U, CorePolyTimeFn (fun u => σFn u U)) :
    InBM_FP_SigmaP lvl (fun u => [evalSOBool (ρFn u) (σFn u) φ]) := by
  simp only [IsSigmaOrPiB, Bool.or_eq_true] at hφ
  rcases hφ with hs | hp
  · exact inBM_FP_SigmaP_query_sigma ((soFormula_eval_inBM_Alt lvl φ hρ hσ).1 hs)
  · exact inBM_FP_SigmaP_query_pi ((soFormula_eval_inBM_Alt lvl φ hρ hσ).2 hp)

private theorem headD_drop_eq_lookup : ∀ (w : Word) (j : Nat),
    (w.drop j).headD false = OracleCircuit.lookup w j
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _b :: _, 0 => rfl
  | _ :: tl, j + 1 => headD_drop_eq_lookup tl j

/-- Exact equality `f u = g u` in `CorePolyTimeFn`, via length equality and bounded bitwise
equality check. -/
theorem core_wordEq {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide (f u = g u)]) := by
  let P : Word → Nat → Bool := fun u m =>
    ((f u).drop m).headD false == ((g u).drop m).headD false
  have hP : CorePolyTimeFn (fun p => [P (fstWord p) (sndWord p).length]) := by
    have hfBit : CorePolyTimeFn (fun p => [((f (fstWord p)).drop (sndWord p).length).headD false]) :=
      core_headBool (core_drop (core_comp hf core_fst) core_snd)
    have hgBit : CorePolyTimeFn (fun p => [((g (fstWord p)).drop (sndWord p).length).headD false]) :=
      core_headBool (core_drop (core_comp hg core_fst) core_snd)
    exact (core_orBool (core_andBool hfBit hgBit)
      (core_andBool (core_notBool hfBit) (core_notBool hgBit))).of_eq fun p => by
      dsimp only [P]
      cases ((f (fstWord p)).drop (sndWord p).length).headD false <;>
        cases ((g (fstWord p)).drop (sndWord p).length).headD false <;> rfl
  refine (core_andBool (core_lenEq hf hg) (core_boundedAll hf hP)).of_eq fun u => ?_
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, P, beq_iff_eq]
  constructor
  · rintro ⟨hlen, hall⟩
    refine List.ext_getElem hlen fun j hj1 hj2 => ?_
    have hbit := hall j hj1
    rw [headD_drop_eq_lookup, headD_drop_eq_lookup] at hbit
    dsimp only [OracleCircuit.lookup] at hbit
    rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
      Option.getD_some, Option.getD_some] at hbit
    exact hbit
  · intro heq
    rw [heq]
    exact ⟨rfl, fun _ _ => rfl⟩

private theorem core_powOnePlusUnary {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∀ m : Nat, CorePolyTimeFn (fun u => List.replicate (((f u).length + 1) ^ m) true)
  | 0 => (core_const [true]).of_eq fun _ => by simp
  | m + 1 => (core_unaryLenMul (core_powOnePlusUnary hf m) (core_consBit_of hf true)).of_eq fun u => by
      simp only [List.length_replicate, List.length_cons, Nat.pow_succ]

/-- Every polynomial bound `c * (|f u| + 1) ^ d` in unary lies in `CorePolyTimeFn`. -/
theorem core_polyUnary {f : Word → Word} (hf : CorePolyTimeFn f) (c d : Nat) :
    CorePolyTimeFn (fun u => List.replicate (c * ((f u).length + 1) ^ d) true) :=
  (core_unaryLenMul (core_const (List.replicate c true)) (core_powOnePlusUnary hf d)).of_eq fun u => by
    simp only [List.length_replicate]

/-- Polynomial length inequality `(g u).length ≤ c * ((f u).length + 1) ^ d` in `CorePolyTimeFn`. -/
theorem core_lenLePoly {g f : Word → Word} (hg : CorePolyTimeFn g) (hf : CorePolyTimeFn f)
    (c d : Nat) : CorePolyTimeFn (fun u => [decide ((g u).length ≤ c * ((f u).length + 1) ^ d)]) :=
  (core_lenLe hg (core_polyUnary hf c d)).of_eq fun u => by simp only [List.length_replicate]

/-- Functional-graph certificate in `Πᵖ_{lvl}` characterizing an `FP^{Σᵖ_{lvl}}` computation:
there exists a polynomial-length witness `w` verified by `check ∈ Πᵖ_{lvl}`, and every valid
witness yields `outFn (pairWord x w) = f x`. -/
structure FuncCert (lvl : Nat) (f : Word → Word) : Type where
  coeff : Nat
  deg : Nat
  outFn : Word → Word
  hout : CorePolyTimeFn outFn
  check : Word → Bool
  hcheck : InBM_PiP lvl check
  exists_wit : ∀ x : Word, ∃ w : Word,
    w.length ≤ coeff * (x.length + 1) ^ deg ∧ check (pairWord x w) = true
  unique_out : ∀ x w : Word,
    w.length ≤ coeff * (x.length + 1) ^ deg → check (pairWord x w) = true →
      outFn (pairWord x w) = f x

private def padSlot (slot : Word) (L : Nat) : Word :=
  let p := pairWord slot []
  p ++ List.replicate (L - p.length) false

private theorem padSlot_length (slot : Word) (L : Nat) (hL : 1 ≤ L) (h : slot.length ≤ (L - 1) / 2) :
    (padSlot slot L).length = L := by
  dsimp only [padSlot]
  rw [List.length_append, List.length_replicate, pairWord_length]
  simp only [List.length_nil]
  omega

private def packSlots (L : Nat) (xs : List Word) : Word :=
  xs.flatMap (fun slot => padSlot slot L)

private theorem packSlots_length (L : Nat) (hL : 1 ≤ L) : ∀ xs : List Word,
    (∀ u ∈ xs, u.length ≤ (L - 1) / 2) → (packSlots L xs).length = xs.length * L
  | [], _ => by simp [packSlots]
  | x :: xs, hx => by
      dsimp only [packSlots]
      rw [List.flatMap_cons, List.length_append, padSlot_length x L hL (hx x List.mem_cons_self)]
      change L + (packSlots L xs).length = (xs.length + 1) * L
      rw [packSlots_length L hL xs (fun u hu => hx u (List.mem_cons_of_mem x hu)), Nat.succ_mul, Nat.add_comm]

private theorem pairWord_nil_append (x rest : Word) :
    pairWord x [] ++ rest = pairWord x rest := by
  simp [pairWord]

private theorem fstWord_drop_packSlots (L : Nat) (hL : 1 ≤ L) :
    ∀ (xs : List Word) (t : Nat) (ht : t < xs.length),
      (∀ u ∈ xs, u.length ≤ (L - 1) / 2) →
      fstWord ((packSlots L xs).drop (t * L)) = xs[t]'ht
  | [], _, ht, _ => by simp at ht
  | x :: xs, 0, _, _ => by
      dsimp only [packSlots]
      rw [List.flatMap_cons]
      dsimp only [padSlot]
      simp only [Nat.zero_mul, List.drop_zero, List.append_assoc, List.getElem_cons_zero]
      rw [pairWord_nil_append]
      exact fstWord_pairWord x _
  | x :: xs, t + 1, ht, hx => by
      have hpad : (padSlot x L).length = L := padSlot_length x L hL (hx x List.mem_cons_self)
      have hdrop : (packSlots L (x :: xs)).drop ((t + 1) * L) =
          (packSlots L xs).drop (t * L) := by
        dsimp only [packSlots]
        rw [List.flatMap_cons]
        rw [show (t + 1) * L = L + t * L by rw [Nat.succ_mul, Nat.add_comm], List.drop_append]
        have hle : (padSlot x L).length ≤ L + t * L := by
          rw [hpad]; exact Nat.le_add_right L (t * L)
        rw [hpad, Nat.add_sub_cancel_left, List.drop_of_length_le hle, List.nil_append]
      rw [hdrop]
      exact fstWord_drop_packSlots L hL xs t (Nat.lt_of_succ_lt_succ ht)
        (fun u hu => hx u (List.mem_cons_of_mem x hu))

/-- Compile any `OraclePolyFn A f` (with `A ∈ InBM_SigmaP (k + 1)`) into a `FuncCert (k + 1) f`. -/
private theorem oraclePolyFn_to_funcCert {k : Nat} {A : Word → Bool} (hA : InBM_SigmaP (k + 1) A) :
    ∀ {f : Word → Word}, OraclePolyFn A f → Nonempty (FuncCert (k + 1) f)
  | f, .base hf =>
      ⟨⟨0, 0, fun z => f (fstWord z), core_comp hf core_fst, fun _ => true,
        inBM_P_to_alt false (k + 1) ((inBM_P_iff_corePolyTimeFn _).mpr (core_const [true])),
        fun x => ⟨[], Nat.zero_le _, rfl⟩, fun x w _ _ => by simp⟩⟩
  | _, .query => by
      have hnegA : InBM_PiP (k + 1) (fun x => !A x) :=
        (inBM_PiP_compl_iff_inBM_SigmaP (k + 1) A).mpr hA
      rcases hA with ⟨degs, R, hR, hspec⟩
      let d0 := degs 0
      let inner : Word → Bool := fun z =>
        altQuantSatBool false k (fun j => degs j.succ) R z
      have hinner : InBM_PiP k inner :=
        ⟨fun j => degs j.succ, R, hR, fun z => by
          dsimp only [inner]
          exact altQuantSatBool_iff false k (fun j => degs j.succ) R z⟩
      have hinner' : InBM_PiP (k + 1) inner := inBM_PiP_succ hinner
      let check : Word → Bool := fun z =>
        let x := fstWord z
        let w := sndWord z
        let b := w.headD false
        let u := w.tail
        if b then u.length ≤ (x.length + 2) ^ d0 && inner (pairWord x u)
        else !A x
      have hcheck : InBM_PiP (k + 1) check := by
        have hcondB : InBM_P (fun z : Word => (sndWord z).headD false) :=
          (inBM_P_iff_corePolyTimeFn _).mpr (core_headBool core_snd)
        have hlenOK : InBM_P (fun z : Word =>
            decide ((sndWord z).tail.length ≤ ((fstWord z).length + 2) ^ d0)) :=
          (inBM_P_iff_corePolyTimeFn _).mpr
            ((core_lenLe (core_tailW_of core_snd) (core_polyPlusTwoUnary core_fst d0)).of_eq fun z => by
              simp only [List.length_replicate])
        have hinnerZ : InBM_PiP (k + 1) (fun z => inner (pairWord (fstWord z) (sndWord z).tail)) :=
          inBM_Alt_precomp hinner' ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
            (core_pair core_fst (core_tailW_of core_snd)))
        have hnegZ : InBM_PiP (k + 1) (fun z => !A (fstWord z)) :=
          inBM_Alt_precomp hnegA ((corePolyTimeFn_iff_bmPolyTimeFn _).mp core_fst)
        have hT : InBM_PiP (k + 1) (fun z =>
            (sndWord z).headD false &&
              (decide ((sndWord z).tail.length ≤ ((fstWord z).length + 2) ^ d0) &&
                inner (pairWord (fstWord z) (sndWord z).tail))) :=
          inBM_Alt_and (inBM_P_to_alt false (k + 1) hcondB)
            (inBM_Alt_and (inBM_P_to_alt false (k + 1) hlenOK) hinnerZ)
        have hF : InBM_PiP (k + 1) (fun z => !(sndWord z).headD false && !A (fstWord z)) :=
          inBM_Alt_and (inBM_P_to_alt false (k + 1) (inBM_P_not hcondB)) hnegZ
        have heq : (fun z =>
            ((sndWord z).headD false &&
              (decide ((sndWord z).tail.length ≤ ((fstWord z).length + 2) ^ d0) &&
                inner (pairWord (fstWord z) (sndWord z).tail))) ||
            (!(sndWord z).headD false && !A (fstWord z))) = check := by
          funext z
          dsimp only [check]
          cases (sndWord z).headD false <;> simp
        rw [← heq]
        exact inBM_Alt_or hT hF
      refine ⟨⟨2 ^ (d0 + 1) + 1, d0, fun z => [(sndWord z).headD false],
        core_headBool core_snd, check, hcheck, fun x => ?_, fun x w _ hok => ?_⟩⟩
      · cases hAx : A x with
        | true =>
            have hsat := (hspec x).mp hAx
            dsimp only [altQuantSat] at hsat
            obtain ⟨u, hulen, hu⟩ := hsat
            refine ⟨true :: u, ?_, ?_⟩
            · have hp1 : (x.length + 2) ^ d0 ≤ 2 ^ d0 * (x.length + 1) ^ d0 := by
                have hle : x.length + 2 ≤ 2 * (x.length + 1) := by omega
                have hp := Nat.pow_le_pow_left hle d0
                rwa [Nat.mul_pow] at hp
              have hp0 : 1 ≤ (x.length + 1) ^ d0 := Nat.pow_pos (Nat.succ_pos _)
              rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2 ^ d0) 2,
                Nat.mul_assoc]
              dsimp only [d0] at hp1 hp0 ⊢
              omega
            · dsimp only [check]
              rw [fstWord_pairWord, sndWord_pairWord]
              simp only [List.headD_cons, List.tail_cons, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq]
              refine ⟨decide_eq_true hulen, ?_⟩
              dsimp only [inner]
              exact (altQuantSatBool_iff _ _ _ _ _).mpr hu
        | false =>
            refine ⟨[false], ?_, ?_⟩
            · have hp0 : 1 ≤ (x.length + 1) ^ d0 := Nat.pow_pos (Nat.succ_pos _)
              have hp2 : 1 ≤ 2 ^ (d0 + 1) := Nat.pow_pos (by omega)
              simp only [List.length_singleton]
              nlinarith
            · dsimp only [check]
              rw [fstWord_pairWord, sndWord_pairWord]
              simp [hAx]
      · dsimp only [check] at hok
        rw [fstWord_pairWord, sndWord_pairWord] at hok
        rw [sndWord_pairWord]
        cases hb : w.headD false with
        | true =>
            simp only [hb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
            have hin := (altQuantSatBool_iff _ _ _ _ _).mp hok.2
            have hAx : A x = true := (hspec x).mpr ⟨w.tail, hok.1, hin⟩
            rw [hAx]
        | false =>
            simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hok
            rw [hok]
  | _, @OraclePolyFn.comp _ g f hg hf => by
      obtain ⟨cf⟩ := oraclePolyFn_to_funcCert hA hf
      obtain ⟨cg⟩ := oraclePolyFn_to_funcCert hA hg
      obtain ⟨cf_l, kf_l, hfl⟩ := oraclePolyFn_poly_len hf
      let C := 2 * cf.coeff + cg.coeff * (cf_l + 1) ^ cg.deg + 2
      let K := max cf.deg (kf_l * cg.deg)
      let yFn : Word → Word := fun z => cf.outFn (pairWord (fstWord z) (fstWord (sndWord z)))
      have hyFn : CorePolyTimeFn yFn :=
        core_comp cf.hout (core_pair core_fst (core_fst_of core_snd))
      let outFn : Word → Word := fun z => cg.outFn (pairWord (yFn z) (sndWord (sndWord z)))
      have houtFn : CorePolyTimeFn outFn :=
        core_comp cg.hout (core_pair hyFn (core_snd_of core_snd))
      let check : Word → Bool := fun z =>
        let x := fstWord z
        let w := sndWord z
        let wf := fstWord w
        let wg := sndWord w
        let y := cf.outFn (pairWord x wf)
        decide (wf.length ≤ cf.coeff * (x.length + 1) ^ cf.deg) &&
          decide (wg.length ≤ cg.coeff * (y.length + 1) ^ cg.deg) &&
          cf.check (pairWord x wf) && cg.check (pairWord y wg)
      have hcheck : InBM_PiP (k + 1) check := by
        have hlenF : InBM_P (fun z : Word =>
            decide ((fstWord (sndWord z)).length ≤ cf.coeff * ((fstWord z).length + 1) ^ cf.deg)) :=
          (inBM_P_iff_corePolyTimeFn _).mpr
            (core_lenLePoly (core_fst_of core_snd) core_fst cf.coeff cf.deg)
        have hlenG : InBM_P (fun z : Word =>
            decide ((sndWord (sndWord z)).length ≤ cg.coeff * ((yFn z).length + 1) ^ cg.deg)) :=
          (inBM_P_iff_corePolyTimeFn _).mpr
            (core_lenLePoly (core_snd_of core_snd) hyFn cg.coeff cg.deg)
        have hcF : InBM_PiP (k + 1) (fun z => cf.check (pairWord (fstWord z) (fstWord (sndWord z)))) :=
          inBM_Alt_precomp cf.hcheck ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
            (core_pair core_fst (core_fst_of core_snd)))
        have hcG : InBM_PiP (k + 1) (fun z => cg.check (pairWord (yFn z) (sndWord (sndWord z)))) :=
          inBM_Alt_precomp cg.hcheck ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
            (core_pair hyFn (core_snd_of core_snd)))
        exact inBM_Alt_and (inBM_Alt_and (inBM_Alt_and
          (inBM_P_to_alt false (k + 1) hlenF) (inBM_P_to_alt false (k + 1) hlenG)) hcF) hcG
      refine ⟨⟨C, K, outFn, houtFn, check, hcheck, fun x => ?_, fun x w _ hok => ?_⟩⟩
      · obtain ⟨wf, hwfLen, hwfOk⟩ := cf.exists_wit x
        have hyEq : cf.outFn (pairWord x wf) = f x := cf.unique_out x wf hwfLen hwfOk
        obtain ⟨wg, hwgLen, hwgOk⟩ := cg.exists_wit (f x)
        refine ⟨pairWord wf wg, ?_, ?_⟩
        · have hp1 : (x.length + 1) ^ cf.deg ≤ (x.length + 1) ^ K :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
          have hp0 : 1 ≤ (x.length + 1) ^ K := Nat.pow_pos (Nat.succ_pos _)
          have hfx1 : (f x).length + 1 ≤ (cf_l + 1) * (x.length + 1) ^ kf_l := by
            have := hfl x
            have hpk : 1 ≤ (x.length + 1) ^ kf_l := Nat.pow_pos (Nat.succ_pos _)
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hfxpow : ((f x).length + 1) ^ cg.deg ≤ (cf_l + 1) ^ cg.deg * (x.length + 1) ^ K := by
            calc ((f x).length + 1) ^ cg.deg
                ≤ ((cf_l + 1) * (x.length + 1) ^ kf_l) ^ cg.deg :=
                  Nat.pow_le_pow_left hfx1 cg.deg
              _ = (cf_l + 1) ^ cg.deg * (x.length + 1) ^ (kf_l * cg.deg) := by
                  rw [Nat.mul_pow, Nat.pow_mul]
              _ ≤ (cf_l + 1) ^ cg.deg * (x.length + 1) ^ K :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _))
          have hwf' : wf.length ≤ cf.coeff * (x.length + 1) ^ K :=
            Nat.le_trans hwfLen (Nat.mul_le_mul_left _ hp1)
          have hwg' : wg.length ≤ cg.coeff * (cf_l + 1) ^ cg.deg * (x.length + 1) ^ K :=
            Nat.le_trans hwgLen (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hfxpow)
          rw [pairWord_length]
          have hdist : C * (x.length + 1) ^ K =
              2 * (cf.coeff * (x.length + 1) ^ K) +
                cg.coeff * (cf_l + 1) ^ cg.deg * (x.length + 1) ^ K + 2 * (x.length + 1) ^ K := by
            dsimp only [C]; simp only [Nat.add_mul, Nat.mul_assoc]
          rw [hdist]
          omega
        · dsimp only [check]
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord, hyEq]
          simp [hwfLen, hwgLen, hwfOk, hwgOk]
      · dsimp only [check] at hok
        rw [fstWord_pairWord, sndWord_pairWord] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨⟨hwfLen, hwgLen⟩, hwfOk⟩, hwgOk⟩
        have hyEq : cf.outFn (pairWord x (fstWord w)) = f x := cf.unique_out x (fstWord w) hwfLen hwfOk
        dsimp only [outFn, yFn]
        rw [fstWord_pairWord, sndWord_pairWord, hyEq]
        rw [hyEq] at hwgLen hwgOk
        exact cg.unique_out (f x) (sndWord w) hwgLen hwgOk
  | _, @OraclePolyFn.pair _ f g hf hg => by
      obtain ⟨cf⟩ := oraclePolyFn_to_funcCert hA hf
      obtain ⟨cg⟩ := oraclePolyFn_to_funcCert hA hg
      let C := 2 * cf.coeff + cg.coeff + 2
      let K := max cf.deg cg.deg
      let outFn : Word → Word := fun z =>
        pairWord (cf.outFn (pairWord (fstWord z) (fstWord (sndWord z))))
          (cg.outFn (pairWord (fstWord z) (sndWord (sndWord z))))
      have houtFn : CorePolyTimeFn outFn :=
        core_pair (core_comp cf.hout (core_pair core_fst (core_fst_of core_snd)))
          (core_comp cg.hout (core_pair core_fst (core_snd_of core_snd)))
      let check : Word → Bool := fun z =>
        let x := fstWord z
        let w := sndWord z
        let wf := fstWord w
        let wg := sndWord w
        decide (wf.length ≤ cf.coeff * (x.length + 1) ^ cf.deg) &&
          decide (wg.length ≤ cg.coeff * (x.length + 1) ^ cg.deg) &&
          cf.check (pairWord x wf) && cg.check (pairWord x wg)
      have hcheck : InBM_PiP (k + 1) check := by
        have hlenF := (inBM_P_iff_corePolyTimeFn _).mpr
          (core_lenLePoly (core_fst_of core_snd) core_fst cf.coeff cf.deg)
        have hlenG := (inBM_P_iff_corePolyTimeFn _).mpr
          (core_lenLePoly (core_snd_of core_snd) core_fst cg.coeff cg.deg)
        have hcF := inBM_Alt_precomp cf.hcheck ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
          (core_pair core_fst (core_fst_of core_snd)))
        have hcG := inBM_Alt_precomp cg.hcheck ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
          (core_pair core_fst (core_snd_of core_snd)))
        exact inBM_Alt_and (inBM_Alt_and (inBM_Alt_and
          (inBM_P_to_alt false (k + 1) hlenF) (inBM_P_to_alt false (k + 1) hlenG)) hcF) hcG
      refine ⟨⟨C, K, outFn, houtFn, check, hcheck, fun x => ?_, fun x w _ hok => ?_⟩⟩
      · obtain ⟨wf, hwfLen, hwfOk⟩ := cf.exists_wit x
        obtain ⟨wg, hwgLen, hwgOk⟩ := cg.exists_wit x
        refine ⟨pairWord wf wg, ?_, ?_⟩
        · have hp1 : (x.length + 1) ^ cf.deg ≤ (x.length + 1) ^ K :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
          have hp2 : (x.length + 1) ^ cg.deg ≤ (x.length + 1) ^ K :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)
          have hp0 : 1 ≤ (x.length + 1) ^ K := Nat.pow_pos (Nat.succ_pos _)
          have h1 := Nat.le_trans hwfLen (Nat.mul_le_mul_left _ hp1)
          have h2 := Nat.le_trans hwgLen (Nat.mul_le_mul_left _ hp2)
          rw [pairWord_length]; dsimp only [C]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
        · dsimp only [check]
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
          simp [hwfLen, hwgLen, hwfOk, hwgOk]
      · dsimp only [check] at hok
        rw [fstWord_pairWord, sndWord_pairWord] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨⟨hwfLen, hwgLen⟩, hwfOk⟩, hwgOk⟩
        dsimp only [outFn]
        rw [fstWord_pairWord, sndWord_pairWord,
          cf.unique_out x (fstWord w) hwfLen hwfOk, cg.unique_out x (sndWord w) hwgLen hwgOk]
  | _, @OraclePolyFn.ite _ c f g hc hf hg => by
      obtain ⟨cc⟩ := oraclePolyFn_to_funcCert hA hc
      obtain ⟨cf⟩ := oraclePolyFn_to_funcCert hA hf
      obtain ⟨cg⟩ := oraclePolyFn_to_funcCert hA hg
      let C := 2 * cc.coeff + 2 * cf.coeff + cg.coeff + 4
      let K := max cc.deg (max cf.deg cg.deg)
      let outFn : Word → Word := fun z =>
        let x := fstWord z
        let w := sndWord z
        let wc := fstWord w
        let wf := fstWord (sndWord w)
        let wg := sndWord (sndWord w)
        if (cc.outFn (pairWord x wc)).headD false then cf.outFn (pairWord x wf)
        else cg.outFn (pairWord x wg)
      have houtFn : CorePolyTimeFn outFn :=
        core_iteBool
          (core_headBool (core_comp cc.hout (core_pair core_fst (core_fst_of core_snd))))
          (core_comp cf.hout (core_pair core_fst (core_fst_of (core_snd_of core_snd))))
          (core_comp cg.hout (core_pair core_fst (core_snd_of (core_snd_of core_snd))))
      let check : Word → Bool := fun z =>
        let x := fstWord z
        let w := sndWord z
        let wc := fstWord w
        let wf := fstWord (sndWord w)
        let wg := sndWord (sndWord w)
        decide (wc.length ≤ cc.coeff * (x.length + 1) ^ cc.deg) &&
          decide (wf.length ≤ cf.coeff * (x.length + 1) ^ cf.deg) &&
          decide (wg.length ≤ cg.coeff * (x.length + 1) ^ cg.deg) &&
          cc.check (pairWord x wc) && cf.check (pairWord x wf) && cg.check (pairWord x wg)
      have hcheck : InBM_PiP (k + 1) check := by
        have hlenC := (inBM_P_iff_corePolyTimeFn _).mpr
          (core_lenLePoly (core_fst_of core_snd) core_fst cc.coeff cc.deg)
        have hlenF := (inBM_P_iff_corePolyTimeFn _).mpr
          (core_lenLePoly (core_fst_of (core_snd_of core_snd)) core_fst cf.coeff cf.deg)
        have hlenG := (inBM_P_iff_corePolyTimeFn _).mpr
          (core_lenLePoly (core_snd_of (core_snd_of core_snd)) core_fst cg.coeff cg.deg)
        have hcC := inBM_Alt_precomp cc.hcheck ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
          (core_pair core_fst (core_fst_of core_snd)))
        have hcF := inBM_Alt_precomp cf.hcheck ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
          (core_pair core_fst (core_fst_of (core_snd_of core_snd))))
        have hcG := inBM_Alt_precomp cg.hcheck ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
          (core_pair core_fst (core_snd_of (core_snd_of core_snd))))
        exact inBM_Alt_and (inBM_Alt_and (inBM_Alt_and (inBM_Alt_and (inBM_Alt_and
          (inBM_P_to_alt false (k + 1) hlenC) (inBM_P_to_alt false (k + 1) hlenF))
          (inBM_P_to_alt false (k + 1) hlenG)) hcC) hcF) hcG
      refine ⟨⟨C, K, outFn, houtFn, check, hcheck, fun x => ?_, fun x w _ hok => ?_⟩⟩
      · obtain ⟨wc, hwcLen, hwcOk⟩ := cc.exists_wit x
        obtain ⟨wf, hwfLen, hwfOk⟩ := cf.exists_wit x
        obtain ⟨wg, hwgLen, hwgOk⟩ := cg.exists_wit x
        refine ⟨pairWord wc (pairWord wf wg), ?_, ?_⟩
        · have hp1 : (x.length + 1) ^ cc.deg ≤ (x.length + 1) ^ K :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
          have hp2 : (x.length + 1) ^ cf.deg ≤ (x.length + 1) ^ K :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          have hp3 : (x.length + 1) ^ cg.deg ≤ (x.length + 1) ^ K :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          have hp0 : 1 ≤ (x.length + 1) ^ K := Nat.pow_pos (Nat.succ_pos _)
          have h1 := Nat.le_trans hwcLen (Nat.mul_le_mul_left _ hp1)
          have h2 := Nat.le_trans hwfLen (Nat.mul_le_mul_left _ hp2)
          have h3 := Nat.le_trans hwgLen (Nat.mul_le_mul_left _ hp3)
          rw [pairWord_length, pairWord_length]
          dsimp only [C]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
        · dsimp only [check]
          simp only [fstWord_pairWord, sndWord_pairWord, hwcLen, hwfLen, hwgLen, hwcOk, hwfOk, hwgOk,
            decide_true, Bool.and_self]
      · dsimp only [check] at hok
        simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨⟨⟨⟨hwcLen, hwfLen⟩, hwgLen⟩, hwcOk⟩, hwfOk⟩, hwgOk⟩
        have hcEq : cc.outFn (pairWord x (fstWord w)) = [c x] :=
          cc.unique_out x (fstWord w) hwcLen hwcOk
        dsimp only [outFn]
        rw [fstWord_pairWord, sndWord_pairWord, hcEq]
        by_cases hcx : c x
        · simp only [hcx, List.headD_cons, ↓reduceIte]
          exact cf.unique_out x _ hwfLen hwfOk
        · simp only [hcx, List.headD_cons, Bool.false_eq_true, ↓reduceIte]
          exact cg.unique_out x _ hwgLen hwgOk
  | _, @OraclePolyFn.loop _ bound init step cb kb cs ks hb hbl hinit hinitLen hstep hstepLen => by
      obtain ⟨ci⟩ := oraclePolyFn_to_funcCert hA hinit
      obtain ⟨cstep⟩ := oraclePolyFn_to_funcCert hA hstep
      let Dc := 4 + 2 * cb + cs + 1
      let Dk := max 1 (max kb ks)
      let cw := cstep.coeff * (Dc + 1) ^ cstep.deg
      let kw := Dk * cstep.deg
      let strideS : Word → Word := fun x =>
        List.replicate (2 * (cs * (x.length + 1) ^ ks) + 1) true
      let strideW : Word → Word := fun x =>
        List.replicate (2 * (cw * (x.length + 1) ^ kw) + 1) true
      have hStrideS : CorePolyTimeFn strideS :=
        (core_consBit_of (core_unaryLenMul (core_const [true, true]) (core_polyUnary core_id cs ks)) true).of_eq
          fun x => by simp [strideS, List.replicate_succ]
      have hStrideW : CorePolyTimeFn strideW :=
        (core_consBit_of (core_unaryLenMul (core_const [true, true]) (core_polyUnary core_id cw kw)) true).of_eq
          fun x => by simp [strideW, List.replicate_succ]
      let slotAt : Word → Word → Nat → Word := fun arr strW t =>
        fstWord (arr.drop (t * strW.length))
      have hslotAt : ∀ (arrF strF : Word → Word) (tF : Word → Word),
          CorePolyTimeFn arrF → CorePolyTimeFn strF → CorePolyTimeFn tF →
          CorePolyTimeFn (fun u => slotAt (arrF u) (strF u) (tF u).length) := by
        intro arrF strF tF ha hs ht
        exact (core_comp core_fst (core_drop ha (core_unaryLenMul ht hs))).of_eq fun u => by
          simp only [List.length_replicate]; rfl
      let statesArrOf : Word → Word := fun z => fstWord (sndWord z)
      let witsArrOf : Word → Word := fun z => fstWord (sndWord (sndWord z))
      let winitOf : Word → Word := fun z => sndWord (sndWord (sndWord z))
      let outFn : Word → Word := fun z =>
        slotAt (statesArrOf z) (strideS (fstWord z)) (bound (fstWord z))
      have houtFn : CorePolyTimeFn outFn :=
        (hslotAt statesArrOf (fun z => strideS (fstWord z))
          (fun z => List.replicate (bound (fstWord z)) true)
          (core_fst_of core_snd) (core_comp hStrideS core_fst) (core_comp hb core_fst)).of_eq
          fun z => by simp [slotAt, outFn, List.length_replicate]
      let stepArg : Word → Word := fun p =>
        let z := fstWord p
        let t := (sndWord p).length
        let x := fstWord z
        let st := slotAt (statesArrOf z) (strideS x) t
        pairWord (pairWord x (List.replicate t true)) st
      have hstepArg : CorePolyTimeFn stepArg :=
        (core_pair (core_pair (core_comp core_fst core_fst) (core_toUnary core_snd))
          (hslotAt (fun p => statesArrOf (fstWord p)) (fun p => strideS (fstWord (fstWord p)))
            sndWord (core_comp (core_fst_of core_snd) core_fst)
            (core_comp hStrideS (core_comp core_fst core_fst)) core_snd)).of_eq fun p => by
          simp [stepArg, List.length_replicate]
      let stepWitAt : Word → Word := fun p =>
        slotAt (witsArrOf (fstWord p)) (strideW (fstWord (fstWord p))) (sndWord p).length
      have hstepWitAt : CorePolyTimeFn stepWitAt :=
        hslotAt (fun p => witsArrOf (fstWord p)) (fun p => strideW (fstWord (fstWord p))) sndWord
          (core_comp (core_fst_of (core_snd_of core_snd)) core_fst)
          (core_comp hStrideW (core_comp core_fst core_fst)) core_snd
      let nextStAt : Word → Word := fun p =>
        slotAt (statesArrOf (fstWord p)) (strideS (fstWord (fstWord p))) ((sndWord p).length + 1)
      have hnextStAt : CorePolyTimeFn nextStAt :=
        (hslotAt (fun p => statesArrOf (fstWord p)) (fun p => strideS (fstWord (fstWord p)))
          (fun p => true :: sndWord p)
          (core_comp (core_fst_of core_snd) core_fst)
          (core_comp hStrideS (core_comp core_fst core_fst)) (core_consBit_of core_snd true)).of_eq
          fun p => by dsimp only [nextStAt]; simp [slotAt]
      let stepPred : Word → Bool := fun p =>
        let z := fstWord p
        let t := (sndWord p).length
        let x := fstWord z
        let st := slotAt (statesArrOf z) (strideS x) t
        let wt := stepWitAt p
        let st' := nextStAt p
        decide (st.length ≤ cs * (x.length + 1) ^ ks) &&
          decide (wt.length ≤ cstep.coeff * ((stepArg p).length + 1) ^ cstep.deg) &&
          cstep.check (pairWord (stepArg p) wt) &&
          decide (cstep.outFn (pairWord (stepArg p) wt) = st')
      have hstepPred : InBM_PiP (k + 1) stepPred := by
        have hstLen : InBM_P (fun p : Word =>
            decide ((slotAt (statesArrOf (fstWord p)) (strideS (fstWord (fstWord p)))
              (sndWord p).length).length ≤ cs * ((fstWord (fstWord p)).length + 1) ^ ks)) :=
          (inBM_P_iff_corePolyTimeFn _).mpr
            (core_lenLePoly
              (hslotAt (fun p => statesArrOf (fstWord p)) (fun p => strideS (fstWord (fstWord p)))
                sndWord (core_comp (core_fst_of core_snd) core_fst)
                (core_comp hStrideS (core_comp core_fst core_fst)) core_snd)
              (core_comp core_fst core_fst) cs ks)
        have hwtLen : InBM_P (fun p : Word =>
            decide ((stepWitAt p).length ≤ cstep.coeff * ((stepArg p).length + 1) ^ cstep.deg)) :=
          (inBM_P_iff_corePolyTimeFn _).mpr
            (core_lenLePoly hstepWitAt hstepArg cstep.coeff cstep.deg)
        have hchk : InBM_PiP (k + 1) (fun p => cstep.check (pairWord (stepArg p) (stepWitAt p))) :=
          inBM_Alt_precomp cstep.hcheck ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
            (core_pair hstepArg hstepWitAt))
        have heqSt : InBM_P (fun p : Word =>
            decide (cstep.outFn (pairWord (stepArg p) (stepWitAt p)) = nextStAt p)) :=
          (inBM_P_iff_corePolyTimeFn _).mpr
            (core_wordEq (core_comp cstep.hout (core_pair hstepArg hstepWitAt)) hnextStAt)
        exact inBM_Alt_and (inBM_Alt_and (inBM_Alt_and
          (inBM_P_to_alt false (k + 1) hstLen) (inBM_P_to_alt false (k + 1) hwtLen)) hchk)
          (inBM_P_to_alt false (k + 1) heqSt)
      let check : Word → Bool := fun z =>
        let x := fstWord z
        let wi := winitOf z
        let s0 := slotAt (statesArrOf z) (strideS x) 0
        decide (wi.length ≤ ci.coeff * (x.length + 1) ^ ci.deg) &&
          ci.check (pairWord x wi) &&
          decide (ci.outFn (pairWord x wi) = s0) &&
          ((List.range (bound x)).all fun t => stepPred (pairWord z (List.replicate t true)))
      have hcheck : InBM_PiP (k + 1) check := by
        have hwiLen : InBM_P (fun z : Word =>
            decide ((winitOf z).length ≤ ci.coeff * ((fstWord z).length + 1) ^ ci.deg)) :=
          (inBM_P_iff_corePolyTimeFn _).mpr
            (core_lenLePoly (core_snd_of (core_snd_of core_snd)) core_fst ci.coeff ci.deg)
        have hwiChk : InBM_PiP (k + 1) (fun z => ci.check (pairWord (fstWord z) (winitOf z))) :=
          inBM_Alt_precomp ci.hcheck ((corePolyTimeFn_iff_bmPolyTimeFn _).mp
            (core_pair core_fst (core_snd_of (core_snd_of core_snd))))
        have hs0Eq : InBM_P (fun z : Word =>
            decide (ci.outFn (pairWord (fstWord z) (winitOf z)) =
              slotAt (statesArrOf z) (strideS (fstWord z)) 0)) :=
          (inBM_P_iff_corePolyTimeFn _).mpr
            (core_wordEq (core_comp ci.hout (core_pair core_fst (core_snd_of (core_snd_of core_snd))))
              ((hslotAt statesArrOf (fun z => strideS (fstWord z)) (fun _ => [])
                (core_fst_of core_snd) (core_comp hStrideS core_fst) (core_const [])).of_eq
                fun z => by simp [slotAt]))
        have hallStep : InBM_PiP (k + 1) (fun z =>
            (List.range (bound (fstWord z))).all fun t => stepPred (pairWord z (List.replicate t true))) := by
          have hb1 := inBM_Alt_bAll (core_comp hb core_fst) hstepPred
          simp only [List.length_replicate] at hb1
          exact hb1
        exact inBM_Alt_and (inBM_Alt_and (inBM_Alt_and
          (inBM_P_to_alt false (k + 1) hwiLen) hwiChk) (inBM_P_to_alt false (k + 1) hs0Eq)) hallStep
      let C := 2 * ((cb + 1) * (2 * cs + 2)) + 2 * (cb * (2 * cw + 2)) + ci.coeff + 16
      let K := max (kb + ks) (max (kb + kw) ci.deg)
      refine ⟨⟨C, K, outFn, houtFn, check, hcheck, fun x => ?_, fun x w _ hok => ?_⟩⟩
      · obtain ⟨wi, hwiLen, hwiOk⟩ := ci.exists_wit x
        have hwiEq : ci.outFn (pairWord x wi) = init x := ci.unique_out x wi hwiLen hwiOk
        let traj := fun m => (List.range m).foldl (fun s t => step x t s) (init x)
        have htrajLen : ∀ m ≤ bound x, (traj m).length ≤ cs * (x.length + 1) ^ ks := by
          intro m hm
          induction m with
          | zero => exact hinitLen x
          | succ m' ihm =>
              dsimp only [traj]
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              exact hstepLen x m' _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self m') hm)
                (ihm (Nat.le_of_succ_le hm))
        have hargBound : ∀ t < bound x,
            ((pairWord (pairWord x (List.replicate t true)) (traj t)).length + 1) ≤
              Dc * (x.length + 1) ^ Dk := by
          intro t ht
          have htB : t ≤ cb * (x.length + 1) ^ kb := Nat.le_trans (Nat.le_of_lt ht) (hbl x)
          have hstB := htrajLen t (Nat.le_of_lt ht)
          have hp1 : x.length + 1 ≤ (x.length + 1) ^ Dk :=
            Nat.le_self_pow (by dsimp only [Dk]; omega) (x.length + 1)
          have hpkb : (x.length + 1) ^ kb ≤ (x.length + 1) ^ Dk :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          have hpks : (x.length + 1) ^ ks ≤ (x.length + 1) ^ Dk :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          have hp0 : 1 ≤ (x.length + 1) ^ Dk := Nat.pow_pos (Nat.succ_pos _)
          rw [pairWord_length, pairWord_length, List.length_replicate]
          dsimp only [Dc]
          have ht1 : t ≤ cb * (x.length + 1) ^ Dk := Nat.le_trans htB (Nat.mul_le_mul_left _ hpkb)
          have hs1 : (traj t).length ≤ cs * (x.length + 1) ^ Dk :=
            Nat.le_trans hstB (Nat.mul_le_mul_left _ hpks)
          have hdist : (4 + 2 * cb + cs + 1) * (x.length + 1) ^ Dk =
              4 * (x.length + 1) ^ Dk + 2 * (cb * (x.length + 1) ^ Dk) +
                cs * (x.length + 1) ^ Dk + (x.length + 1) ^ Dk := by
            simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          rw [hdist]
          omega
        let pickW : Nat → Word := fun t =>
          if ht : t < bound x then
            Classical.choose (cstep.exists_wit (pairWord (pairWord x (List.replicate t true)) (traj t)))
          else []
        have hpickSpec : ∀ t (ht : t < bound x),
            (pickW t).length ≤
              cstep.coeff * ((pairWord (pairWord x (List.replicate t true)) (traj t)).length + 1) ^ cstep.deg ∧
            cstep.check
              (pairWord (pairWord (pairWord x (List.replicate t true)) (traj t)) (pickW t)) = true ∧
            cstep.outFn
              (pairWord (pairWord (pairWord x (List.replicate t true)) (traj t)) (pickW t)) = traj (t + 1) := by
          intro t ht
          dsimp only [pickW]
          simp only [ht, ↓reduceDIte]
          have hs := Classical.choose_spec
            (cstep.exists_wit (pairWord (pairWord x (List.replicate t true)) (traj t)))
          have heq := cstep.unique_out _ _ hs.1 hs.2
          have hstepEq : step x t (traj t) = traj (t + 1) := by
            dsimp only [traj]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hstepArgEq : step x t (traj t) =
              step (fstWord (fstWord (pairWord (pairWord x (List.replicate t true)) (traj t))))
                (sndWord (fstWord (pairWord (pairWord x (List.replicate t true)) (traj t)))).length
                (sndWord (pairWord (pairWord x (List.replicate t true)) (traj t))) := by
            simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
          exact ⟨hs.1, hs.2, by rw [heq, ← hstepArgEq, hstepEq]⟩
        have hpickBound : ∀ t (ht : t < bound x), (pickW t).length ≤ cw * (x.length + 1) ^ kw := by
          intro t ht
          have h1 := (hpickSpec t ht).1
          have hpow : ((pairWord (pairWord x (List.replicate t true)) (traj t)).length + 1) ^ cstep.deg ≤
              (Dc + 1) ^ cstep.deg * (x.length + 1) ^ kw := by
            have hle := hargBound t ht
            calc _ ≤ (Dc * (x.length + 1) ^ Dk) ^ cstep.deg := Nat.pow_le_pow_left hle _
              _ ≤ ((Dc + 1) * (x.length + 1) ^ Dk) ^ cstep.deg :=
                Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
              _ = (Dc + 1) ^ cstep.deg * (x.length + 1) ^ kw := by
                rw [Nat.mul_pow, Nat.pow_mul]
          exact Nat.le_trans h1 (by dsimp only [cw]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpow)
        let stList := (List.range (bound x + 1)).map traj
        let wtList := (List.range (bound x)).map pickW
        let stArr := packSlots (strideS x).length stList
        let wtArr := packSlots (strideW x).length wtList
        have hstListOk : ∀ u ∈ stList, u.length ≤ ((strideS x).length - 1) / 2 := by
          intro u hu
          rcases List.mem_map.mp hu with ⟨m, hm, rfl⟩
          rw [List.mem_range] at hm
          dsimp only [strideS]; rw [List.length_replicate, Nat.add_sub_cancel, Nat.mul_div_right _ (by omega)]
          exact htrajLen m (by omega)
        have hwtListOk : ∀ u ∈ wtList, u.length ≤ ((strideW x).length - 1) / 2 := by
          intro u hu
          rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩
          rw [List.mem_range] at ht
          dsimp only [strideW]; rw [List.length_replicate, Nat.add_sub_cancel, Nat.mul_div_right _ (by omega)]
          exact hpickBound t ht
        have hstSlot : ∀ m (hm : m ≤ bound x),
            slotAt stArr (strideS x) m = traj m := by
          intro m hm
          dsimp only [slotAt, stArr]
          have hlt : m < stList.length := by simp [stList]; omega
          have hL1 : 1 ≤ (strideS x).length := by simp [strideS]
          rw [fstWord_drop_packSlots _ hL1 stList m hlt hstListOk]
          simp [stList]
        have hwtSlot : ∀ t (ht : t < bound x),
            slotAt wtArr (strideW x) t = pickW t := by
          intro t ht
          dsimp only [slotAt, wtArr]
          have hlt : t < wtList.length := by simp [wtList]; omega
          have hL1 : 1 ≤ (strideW x).length := by simp [strideW]
          rw [fstWord_drop_packSlots _ hL1 wtList t hlt hwtListOk]
          simp [wtList]
        refine ⟨pairWord stArr (pairWord wtArr wi), ?_, ?_⟩
        · have hpS : stArr.length ≤ (cb * (x.length + 1) ^ kb + 1) * (2 * (cs * (x.length + 1) ^ ks) + 1) := by
            dsimp only [stArr]
            have hL1 : 1 ≤ (strideS x).length := by simp [strideS]
            rw [packSlots_length _ hL1 stList hstListOk]
            dsimp only [stList]; rw [List.length_map, List.length_range]
            dsimp only [strideS]; rw [List.length_replicate]
            exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (hbl x))
          have hpW : wtArr.length ≤ (cb * (x.length + 1) ^ kb) * (2 * (cw * (x.length + 1) ^ kw) + 1) := by
            dsimp only [wtArr]
            have hL1 : 1 ≤ (strideW x).length := by simp [strideW]
            rw [packSlots_length _ hL1 wtList hwtListOk]
            dsimp only [wtList]; rw [List.length_map, List.length_range]
            dsimp only [strideW]; rw [List.length_replicate]
            exact Nat.mul_le_mul_right _ (hbl x)
          have hP : 1 ≤ (x.length + 1) ^ K := Nat.pow_pos (Nat.succ_pos _)
          have h1 : (x.length + 1) ^ kb * (x.length + 1) ^ ks ≤ (x.length + 1) ^ K := by
            rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
          have h2 : (x.length + 1) ^ kb * (x.length + 1) ^ kw ≤ (x.length + 1) ^ K := by
            rw [← Nat.pow_add]
            exact Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          have h3 : (x.length + 1) ^ ci.deg ≤ (x.length + 1) ^ K :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
          have hpkb : (x.length + 1) ^ kb ≤ (x.length + 1) ^ K :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_trans (Nat.le_add_right kb ks) (Nat.le_max_left _ _))
          have hpks : (x.length + 1) ^ ks ≤ (x.length + 1) ^ K :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_trans (Nat.le_add_left ks kb) (Nat.le_max_left _ _))
          have hstB : stArr.length ≤ (cb + 1) * (2 * cs + 2) * (x.length + 1) ^ K := by
            calc stArr.length
                ≤ (cb * (x.length + 1) ^ kb + 1) * (2 * (cs * (x.length + 1) ^ ks) + 1) := hpS
              _ ≤ ((cb + 1) * (x.length + 1) ^ kb) * ((2 * cs + 2) * (x.length + 1) ^ ks) := by
                  have hk1 : 1 ≤ (x.length + 1) ^ kb := Nat.pow_pos (Nat.succ_pos _)
                  have hk2 : 1 ≤ (x.length + 1) ^ ks := Nat.pow_pos (Nat.succ_pos _)
                  refine Nat.mul_le_mul ?_ ?_
                  · rw [Nat.add_mul, Nat.one_mul]; omega
                  · rw [Nat.add_mul, Nat.mul_assoc 2 cs _]; omega
              _ = (cb + 1) * (2 * cs + 2) * ((x.length + 1) ^ kb * (x.length + 1) ^ ks) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm]
              _ ≤ (cb + 1) * (2 * cs + 2) * (x.length + 1) ^ K := Nat.mul_le_mul_left _ h1
          have hwtB : wtArr.length ≤ cb * (2 * cw + 2) * (x.length + 1) ^ K := by
            calc wtArr.length
                ≤ (cb * (x.length + 1) ^ kb) * (2 * (cw * (x.length + 1) ^ kw) + 1) := hpW
              _ ≤ (cb * (x.length + 1) ^ kb) * ((2 * cw + 2) * (x.length + 1) ^ kw) := by
                  have hk2 : 1 ≤ (x.length + 1) ^ kw := Nat.pow_pos (Nat.succ_pos _)
                  refine Nat.mul_le_mul_left _ ?_
                  rw [Nat.add_mul, Nat.mul_assoc 2 cw _]; omega
              _ = cb * (2 * cw + 2) * ((x.length + 1) ^ kb * (x.length + 1) ^ kw) := by
                  simp only [Nat.mul_assoc, Nat.mul_left_comm]
              _ ≤ cb * (2 * cw + 2) * (x.length + 1) ^ K := Nat.mul_le_mul_left _ h2
          have hwiB : wi.length ≤ ci.coeff * (x.length + 1) ^ K :=
            Nat.le_trans hwiLen (Nat.mul_le_mul_left _ h3)
          rw [pairWord_length, pairWord_length]
          dsimp only [C]
          have hdist : (2 * ((cb + 1) * (2 * cs + 2)) + 2 * (cb * (2 * cw + 2)) + ci.coeff + 16) *
              (x.length + 1) ^ K =
              2 * ((cb + 1) * (2 * cs + 2) * (x.length + 1) ^ K) +
                2 * (cb * (2 * cw + 2) * (x.length + 1) ^ K) + ci.coeff * (x.length + 1) ^ K +
                16 * (x.length + 1) ^ K := by
            simp only [Nat.add_mul, Nat.mul_assoc]
          rw [hdist]
          omega
        · dsimp only [check, winitOf, statesArrOf, witsArrOf]
          simp only [fstWord_pairWord, sndWord_pairWord, hwiLen, hwiOk, hwiEq,
            hstSlot 0 (Nat.zero_le _), show traj 0 = init x from rfl, decide_true, Bool.and_self,
            Bool.true_and, List.all_eq_true, List.mem_range]
          intro t ht
          dsimp only [stepPred, stepArg, stepWitAt, nextStAt, statesArrOf, witsArrOf]
          simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate,
            hstSlot t (Nat.le_of_lt ht), hstSlot (t + 1) ht, hwtSlot t ht,
            htrajLen t (Nat.le_of_lt ht), (hpickSpec t ht).1, (hpickSpec t ht).2.1,
            (hpickSpec t ht).2.2, decide_true, Bool.and_self]
      · dsimp only [check, winitOf, statesArrOf, witsArrOf] at hok
        rw [fstWord_pairWord, sndWord_pairWord] at hok
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
        rcases hok with ⟨⟨⟨hwiLen, hwiOk⟩, hs0⟩, hsteps⟩
        have hs0' : slotAt (fstWord w) (strideS x) 0 = init x := by
          rw [← hs0, ci.unique_out x _ hwiLen hwiOk]
        have hstepRec : ∀ m ≤ bound x,
            slotAt (fstWord w) (strideS x) m = (List.range m).foldl (fun s t => step x t s) (init x) := by
          intro m hm
          induction m with
          | zero => exact hs0'
          | succ m' ihm =>
              have hlt : m' < bound x := hm
              have hsm := hsteps m' hlt
              dsimp only [stepPred, stepArg, stepWitAt, nextStAt, statesArrOf, witsArrOf] at hsm
              simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate,
                Bool.and_eq_true, decide_eq_true_eq] at hsm
              rcases hsm with ⟨⟨⟨_, hwtLen⟩, hwtOk⟩, hwtOut⟩
              have heq := cstep.unique_out _ _ hwtLen hwtOk
              rw [← hwtOut, heq, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
              rw [ihm (Nat.le_of_succ_le hm)]
        dsimp only [outFn, statesArrOf]
        rw [fstWord_pairWord, sndWord_pairWord]
        exact hstepRec (bound x) (Nat.le_refl _)

/-- **Computational Bridge (`FP^{Σᵖ_{lvl}} ⊆ Σᵖ_{lvl+1} ∩ Πᵖ_{lvl+1}`):**
For every `f ∈ InBM_FP_SigmaP lvl` and every polynomial-time Boolean test `dec ∈ InBM_P`,
the composed language `x ↦ dec (f x)` lies in both `InBM_SigmaP (lvl + 1)` and `InBM_PiP (lvl + 1)`. -/
theorem inBM_FP_SigmaP_decider_in_deltaP {lvl : Nat} {f : Word → Word} {dec : Word → Bool}
    (hf : InBM_FP_SigmaP lvl f) (hdec : InBM_P dec) :
    InBM_SigmaP (lvl + 1) (fun x => dec (f x)) ∧ InBM_PiP (lvl + 1) (fun x => dec (f x)) := by
  cases lvl with
  | zero =>
      have hP : InBM_P (fun x => dec (f x)) := inBM_P_precomp hdec hf
      exact ⟨inBM_P_to_alt true 1 hP, inBM_P_to_alt false 1 hP⟩
  | succ k =>
      rcases hf with ⟨A, hA, p⟩
      obtain ⟨cf⟩ := oraclePolyFn_to_funcCert hA p
      have hSigma : ∀ {g : Word → Bool}, InBM_P g →
          InBM_SigmaP (k + 2) (fun x => g (f x)) := by
        intro g hg
        let R : Word → Bool := fun z =>
          let x := fstWord z
          let w := sndWord z
          decide (w.length ≤ cf.coeff * (x.length + 1) ^ cf.deg) &&
            cf.check z && g (cf.outFn z)
        have hR : InBM_PiP (k + 1) R := by
          have hlen : InBM_P (fun z : Word =>
              decide ((sndWord z).length ≤ cf.coeff * ((fstWord z).length + 1) ^ cf.deg)) :=
            (inBM_P_iff_corePolyTimeFn _).mpr
              ((core_lenLe core_snd (core_polyUnary core_fst cf.coeff cf.deg)).of_eq fun z => by
                simp only [List.length_replicate])
          have hgOut : InBM_P (fun z => g (cf.outFn z)) :=
            inBM_P_precomp hg ((corePolyTimeFn_iff_bmPolyTimeFn _).mp cf.hout)
          exact inBM_Alt_and (inBM_Alt_and (inBM_P_to_alt false (k + 1) hlen) cf.hcheck)
            (inBM_P_to_alt false (k + 1) hgOut)
        rcases hR with ⟨degs, B, hB, hspec⟩
        refine ⟨Fin.cons (cf.coeff + cf.deg) degs,
          fun z => B z, hB, fun x => ?_⟩
        dsimp only [altQuantSat]
        simp only [Fin.cons_zero, Fin.cons_succ]
        constructor
        · intro hgx
          obtain ⟨w, hwLen, hwOk⟩ := cf.exists_wit x
          have hwPow : w.length ≤ (x.length + 2) ^ (cf.coeff + cf.deg) :=
            Nat.le_trans hwLen (coeff_poly_le_pow_plus_two cf.coeff cf.deg x.length)
          refine ⟨w, hwPow, (hspec (pairWord x w)).mp ?_⟩
          dsimp only [R]
          rw [fstWord_pairWord, sndWord_pairWord, cf.unique_out x w hwLen hwOk, hgx]
          simp [hwLen, hwOk]
        · rintro ⟨w, _, hw⟩
          have hRw := (hspec (pairWord x w)).mpr hw
          dsimp only [R] at hRw
          rw [fstWord_pairWord, sndWord_pairWord] at hRw
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hRw
          rcases hRw with ⟨⟨hwLen, hwOk⟩, hgw⟩
          rwa [cf.unique_out x w hwLen hwOk] at hgw
      exact ⟨hSigma hdec, (inBM_SigmaP_compl_iff_inBM_PiP (k + 2) _).mp (hSigma (inBM_P_not hdec))⟩


/-! ## Section 2: Arbitrary-Level `V^i` (`i ≥ 1`) `Σ^B_i` Witnessing (`FP^{Σᵖ_{i-1}}`) -/

/-- Constant word function lies in `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_const {lvl : Nat} (w : Word) : InBM_FP_SigmaP lvl (fun _ => w) :=
  corePolyTimeFn_to_inBM_FP_SigmaP (core_const w)

/-- Identity word function lies in `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_id {lvl : Nat} : InBM_FP_SigmaP lvl (fun x => x) :=
  corePolyTimeFn_to_inBM_FP_SigmaP core_id

/-- First projection `fstWord` lies in `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_fst {lvl : Nat} {f : Word → Word} (hf : InBM_FP_SigmaP lvl f) :
    InBM_FP_SigmaP lvl (fun x => fstWord (f x)) :=
  inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP core_fst) hf

/-- Second projection `sndWord` lies in `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_snd {lvl : Nat} {f : Word → Word} (hf : InBM_FP_SigmaP lvl f) :
    InBM_FP_SigmaP lvl (fun x => sndWord (f x)) :=
  inBM_FP_SigmaP_comp (corePolyTimeFn_to_inBM_FP_SigmaP core_snd) hf

/-- Boolean negation closure for `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_notBool {lvl : Nat} {p : Word → Bool}
    (hp : InBM_FP_SigmaP lvl (fun x => [p x])) :
    InBM_FP_SigmaP lvl (fun x => [!(p x)]) :=
  inBM_FP_SigmaP_ite hp (inBM_FP_SigmaP_const [false]) (inBM_FP_SigmaP_const [true]) |>.of_eq fun x => by
    cases p x <;> rfl

/-- Boolean conjunction closure for `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_andBool {lvl : Nat} {p q : Word → Bool}
    (hp : InBM_FP_SigmaP lvl (fun x => [p x]))
    (hq : InBM_FP_SigmaP lvl (fun x => [q x])) :
    InBM_FP_SigmaP lvl (fun x => [p x && q x]) :=
  (inBM_FP_SigmaP_ite hp hq (inBM_FP_SigmaP_const [false])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean disjunction closure for `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_orBool {lvl : Nat} {p q : Word → Bool}
    (hp : InBM_FP_SigmaP lvl (fun x => [p x]))
    (hq : InBM_FP_SigmaP lvl (fun x => [q x])) :
    InBM_FP_SigmaP lvl (fun x => [p x || q x]) :=
  (inBM_FP_SigmaP_ite hp (inBM_FP_SigmaP_const [true]) hq).of_eq fun x => by
    cases p x <;> rfl

/-- Exact equality `f u = g u` in `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_wordEq {lvl : Nat} {f g : Word → Word}
    (hf : InBM_FP_SigmaP lvl f) (hg : InBM_FP_SigmaP lvl g) :
    InBM_FP_SigmaP lvl (fun u => [decide (f u = g u)]) :=
  (inBM_FP_SigmaP_comp
    (corePolyTimeFn_to_inBM_FP_SigmaP (core_wordEq core_fst core_snd))
    (inBM_FP_SigmaP_pair hf hg)).of_eq fun u => by simp

/-- Length inequality `≤` in `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_lenLe {lvl : Nat} {f g : Word → Word}
    (hf : InBM_FP_SigmaP lvl f) (hg : InBM_FP_SigmaP lvl g) :
    InBM_FP_SigmaP lvl (fun u => [decide ((f u).length ≤ (g u).length)]) :=
  (inBM_FP_SigmaP_comp
    (corePolyTimeFn_to_inBM_FP_SigmaP (core_lenLe core_fst core_snd))
    (inBM_FP_SigmaP_pair hf hg)).of_eq fun u => by simp

/-- Length equality in `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_lenEq {lvl : Nat} {f g : Word → Word}
    (hf : InBM_FP_SigmaP lvl f) (hg : InBM_FP_SigmaP lvl g) :
    InBM_FP_SigmaP lvl (fun u => [decide ((f u).length = (g u).length)]) :=
  (inBM_FP_SigmaP_comp
    (corePolyTimeFn_to_inBM_FP_SigmaP (core_lenEq core_fst core_snd))
    (inBM_FP_SigmaP_pair hf hg)).of_eq fun u => by simp

/-- Length strict inequality `<` in `InBM_FP_SigmaP lvl`. -/
theorem inBM_FP_SigmaP_lenLt {lvl : Nat} {f g : Word → Word}
    (hf : InBM_FP_SigmaP lvl f) (hg : InBM_FP_SigmaP lvl g) :
    InBM_FP_SigmaP lvl (fun u => [decide ((f u).length < (g u).length)]) :=
  (inBM_FP_SigmaP_comp
    (corePolyTimeFn_to_inBM_FP_SigmaP (core_lenLt core_fst core_snd))
    (inBM_FP_SigmaP_pair hf hg)).of_eq fun u => by simp

/-- Self-delimiting list packing via iterated `pairWord`. -/
def packWords : List Word → Word
  | [] => []
  | w :: ws => pairWord w (packWords ws)

/-- Read the `k`-th `pairWord`-packed slot (`[]` past end). -/
def getSlot : Nat → Word → Word
  | 0, z => fstWord z
  | k + 1, z => getSlot k (sndWord z)

/-- Write `v` into the `k`-th `pairWord`-packed slot, preserving earlier slots. -/
def setSlot : Nat → Word → Word → Word
  | 0, v, z => pairWord v (sndWord z)
  | k + 1, v, z => pairWord (fstWord z) (setSlot k v (sndWord z))

/-- `getSlot` reads the `k`-th entry of `packWords xs`. -/
@[simp] theorem getSlot_packWords : ∀ (k : Nat) (xs : List Word),
    getSlot k (packWords xs) = xs.getD k []
  | 0, [] => by simp [getSlot, packWords, fstWord, unpairWord, SATCertificate.parseUnary]
  | k + 1, [] => by
      have hs : sndWord [] = [] := by
        simp [sndWord, unpairWord, SATCertificate.parseUnary]
      dsimp only [packWords, getSlot]
      rw [hs]
      exact (getSlot_packWords k [])
  | 0, x :: _ => by simp [getSlot, packWords]
  | k + 1, x :: xs => by
      dsimp only [packWords, getSlot]
      rw [sndWord_pairWord]
      exact getSlot_packWords k xs

/-- Reading back the same slot after `setSlot` yields `v`. -/
@[simp] theorem getSlot_setSlot_eq : ∀ (k : Nat) (v z : Word),
    getSlot k (setSlot k v z) = v
  | 0, v, z => by simp [getSlot, setSlot]
  | k + 1, v, z => by
      dsimp only [getSlot, setSlot]
      rw [sndWord_pairWord]
      exact getSlot_setSlot_eq k v (sndWord z)

/-- Reading a distinct slot after `setSlot` is unchanged. -/
theorem getSlot_setSlot_ne : ∀ {k j : Nat}, j ≠ k → ∀ (v z : Word),
    getSlot j (setSlot k v z) = getSlot j z
  | 0, 0, hne, _, _ => absurd rfl hne
  | 0, j + 1, _, v, z => by simp [getSlot, setSlot]
  | k + 1, 0, _, v, z => by simp [getSlot, setSlot]
  | k + 1, j + 1, hne, v, z => by
      dsimp only [getSlot, setSlot]
      rw [sndWord_pairWord]
      exact getSlot_setSlot_ne (fun h => hne (congrArg Nat.succ h)) v (sndWord z)

/-- `getSlot k` never increases length. -/
theorem getSlot_length_le : ∀ (k : Nat) (z : Word), (getSlot k z).length ≤ z.length
  | 0, z => fstWord_length_le z
  | k + 1, z => Nat.le_trans (getSlot_length_le k (sndWord z)) (sndWord_length_le z)

/-- Linearly scaled word-length bound for `setSlot k v z`. -/
theorem setSlot_length_le : ∀ (k : Nat) (v z : Word),
    (setSlot k v z).length ≤ (2 * k + 2) * z.length + 2 * v.length + 2 * k + 1
  | 0, v, z => by
      dsimp only [setSlot]
      rw [pairWord_length]
      have hs := sndWord_length_le z
      omega
  | k + 1, v, z => by
      dsimp only [setSlot]
      rw [pairWord_length]
      have hf := fstWord_length_le z
      have hs := sndWord_length_le z
      have ih := setSlot_length_le k v (sndWord z)
      have hmul : (2 * k + 2) * (sndWord z).length ≤ (2 * k + 2) * z.length :=
        Nat.mul_le_mul_left _ hs
      have hadd : (2 * (k + 1) + 2) * z.length = 2 * z.length + (2 * k + 2) * z.length := by
        ring
      omega

/-- `getSlot k` is in `CorePolyTimeFn` for any constant `k`. -/
theorem core_getSlot : ∀ (k : Nat) {f : Word → Word}, CorePolyTimeFn f →
    CorePolyTimeFn (fun x => getSlot k (f x))
  | 0, _, hf => core_fst_of hf
  | k + 1, _, hf => core_getSlot k (core_snd_of hf)

/-- `setSlot k` is in `CorePolyTimeFn` for any constant `k`. -/
theorem core_setSlot : ∀ (k : Nat) {vFn zFn : Word → Word},
    CorePolyTimeFn vFn → CorePolyTimeFn zFn →
    CorePolyTimeFn (fun x => setSlot k (vFn x) (zFn x))
  | 0, _, _, hv, hz => core_pair hv (core_snd_of hz)
  | k + 1, _, _, hv, hz =>
      core_pair (core_fst_of hz) (core_setSlot k hv (core_snd_of hz))

/-- First-order numeric environment extracted from an encoded environment word `u`. -/
def numEnvOf (u : Word) (y : Nat) : Nat :=
  (getSlot y (fstWord u)).length

/-- Second-order string environment extracted from an encoded environment word `u`. -/
def strEnvOf (u : Word) (Y : Nat) : Word :=
  getSlot Y (sndWord u)

/-- Update numeric variable `y` with unary length `v.length` in environment word `u`. -/
def updNumEnv (y : Nat) (v u : Word) : Word :=
  pairWord (setSlot y (List.replicate v.length true) (fstWord u)) (sndWord u)

/-- Update string variable `Y` with word `S` in environment word `u`. -/
def updStrEnv (Y : Nat) (S u : Word) : Word :=
  pairWord (fstWord u) (setSlot Y S (sndWord u))

/-- `numEnvOf` of `updNumEnv y v u` equals `updateEnv (numEnvOf u) y v.length`. -/
@[simp] theorem numEnvOf_updNumEnv (y : Nat) (v u : Word) :
    numEnvOf (updNumEnv y v u) = updateEnv (numEnvOf u) y v.length := by
  funext q
  dsimp only [numEnvOf, updNumEnv, updateEnv]
  rw [fstWord_pairWord]
  split_ifs with hq
  · subst hq; rw [getSlot_setSlot_eq, List.length_replicate]
  · rw [getSlot_setSlot_ne hq]

/-- `strEnvOf` of `updNumEnv y v u` equals `strEnvOf u`. -/
@[simp] theorem strEnvOf_updNumEnv (y : Nat) (v u : Word) :
    strEnvOf (updNumEnv y v u) = strEnvOf u := by
  funext Q; dsimp only [strEnvOf, updNumEnv]; rw [sndWord_pairWord]

/-- `numEnvOf` of `updStrEnv Y S u` equals `numEnvOf u`. -/
@[simp] theorem numEnvOf_updStrEnv (Y : Nat) (S u : Word) :
    numEnvOf (updStrEnv Y S u) = numEnvOf u := by
  funext q; dsimp only [numEnvOf, updStrEnv]; rw [fstWord_pairWord]

/-- `strEnvOf` of `updStrEnv Y S u` equals `updateEnv (strEnvOf u) Y S`. -/
@[simp] theorem strEnvOf_updStrEnv (Y : Nat) (S u : Word) :
    strEnvOf (updStrEnv Y S u) = updateEnv (strEnvOf u) Y S := by
  funext Q
  dsimp only [strEnvOf, updStrEnv, updateEnv]
  rw [sndWord_pairWord]
  split_ifs with hQ
  · subst hQ; rw [getSlot_setSlot_eq]
  · exact getSlot_setSlot_ne hQ _ _

/-- Variable extraction `numEnvOf u y` is unary `CorePolyTimeFn` for every `y`. -/
theorem core_numEnvOf (y : Nat) :
    CorePolyTimeFn (fun u => List.replicate (numEnvOf u y) true) :=
  (core_toUnary (core_getSlot y core_fst)).of_eq fun _ => rfl

/-- Variable extraction `strEnvOf u Y` is `CorePolyTimeFn` for every `Y`. -/
theorem core_strEnvOf (Y : Nat) : CorePolyTimeFn (fun u => strEnvOf u Y) :=
  core_getSlot Y core_snd

/-- `updNumEnv y` is `CorePolyTimeFn`. -/
theorem core_updNumEnv (y : Nat) {vFn uFn : Word → Word}
    (hv : CorePolyTimeFn vFn) (hu : CorePolyTimeFn uFn) :
    CorePolyTimeFn (fun x => updNumEnv y (vFn x) (uFn x)) :=
  core_pair (core_setSlot y (core_toUnary hv) (core_fst_of hu)) (core_snd_of hu)

/-- `updStrEnv Y` is `CorePolyTimeFn`. -/
theorem core_updStrEnv (Y : Nat) {sFn uFn : Word → Word}
    (hs : CorePolyTimeFn sFn) (hu : CorePolyTimeFn uFn) :
    CorePolyTimeFn (fun x => updStrEnv Y (sFn x) (uFn x)) :=
  core_pair (core_fst_of hu) (core_setSlot Y hs (core_snd_of hu))

/-- `numEnvOf u y` is bounded by `u.length`. -/
theorem numEnvOf_le (u : Word) (y : Nat) : numEnvOf u y ≤ u.length :=
  Nat.le_trans (getSlot_length_le y (fstWord u)) (fstWord_length_le u)

/-- `(strEnvOf u Y).length` is bounded by `u.length`. -/
theorem strEnvOf_len_le (u : Word) (Y : Nat) : (strEnvOf u Y).length ≤ u.length :=
  Nat.le_trans (getSlot_length_le Y (sndWord u)) (sndWord_length_le u)

/-- Encode finite prefixes of `(ρ, σ)` up to `N, S` into a canonical environment word `u`. -/
def encodeEnv (N S : Nat) (ρ : Nat → Nat) (σ : Nat → Word) : Word :=
  pairWord
    (packWords ((List.range (N + 1)).map (fun y => List.replicate (ρ y) true)))
    (packWords ((List.range (S + 1)).map σ))

/-- Decoding `numEnvOf (encodeEnv N S ρ σ) y` recovers `ρ y` for `y ≤ N`. -/
theorem numEnvOf_encodeEnv {N S : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    {y : Nat} (hy : y ≤ N) :
    numEnvOf (encodeEnv N S ρ σ) y = ρ y := by
  dsimp only [numEnvOf, encodeEnv]
  rw [fstWord_pairWord, getSlot_packWords]
  have hlt : y < N + 1 := Nat.lt_succ_of_le hy
  simp [hlt]

/-- Decoding `strEnvOf (encodeEnv N S ρ σ) Y` recovers `σ Y` for `Y ≤ S`. -/
theorem strEnvOf_encodeEnv {N S : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    {Y : Nat} (hY : Y ≤ S) :
    strEnvOf (encodeEnv N S ρ σ) Y = σ Y := by
  dsimp only [strEnvOf, encodeEnv]
  rw [sndWord_pairWord, getSlot_packWords]
  have hlt : Y < S + 1 := Nat.lt_succ_of_le hY
  simp [hlt]

/-- Read the `k`-th word of a `pairWord`-packed witness vector at runtime index `k`. -/
def nthSlot : Word → Nat → Word
  | z, 0 => fstWord z
  | z, k + 1 => nthSlot (sndWord z) k

/-- `nthSlot` reduces to `getSlot`. -/
theorem nthSlot_eq_getSlot : ∀ (k : Nat) (z : Word), nthSlot z k = getSlot k z
  | 0, _ => rfl
  | k + 1, z => nthSlot_eq_getSlot k (sndWord z)

/-- `nthSlot z k` equals `foldl (fun s _ => sndWord s) z (List.range k)` followed by `fstWord`. -/
theorem nthSlot_eq_foldl : ∀ (k : Nat) (z : Word),
    nthSlot z k = fstWord ((List.range k).foldl (fun s _ => sndWord s) z)
  | 0, _ => rfl
  | k + 1, z => by
      dsimp only [nthSlot]
      rw [nthSlot_eq_foldl k (sndWord z)]
      have hfold : ∀ (m : Nat) (a : Word),
          (List.range (m + 1)).foldl (fun s _ => sndWord s) a =
          (List.range m).foldl (fun s _ => sndWord s) (sndWord a) := by
        intro m
        induction m with
        | zero => intro a; simp
        | succ m ih =>
            intro a
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih a]
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold k z]

/-- Dynamic `nthSlot` lies in `CorePolyTimeFn`. -/
theorem core_nthSlot {zFn : Word → Word} {kFn : Word → Nat}
    (hz : CorePolyTimeFn zFn)
    (hk : CorePolyTimeFn (fun x => List.replicate (kFn x) true)) :
    CorePolyTimeFn (fun x => nthSlot (zFn x) (kFn x)) := by
  obtain ⟨cb, kb, hkb⟩ := inBM_FP_SigmaP_poly_len (lvl := 0) (corePolyTimeFn_to_inBM_FP_SigmaP hk)
  simp only [List.length_replicate] at hkb
  obtain ⟨cz, kz, hzb⟩ := inBM_FP_SigmaP_poly_len (lvl := 0) (corePolyTimeFn_to_inBM_FP_SigmaP hz)
  let loopFn : Word → Word := fun x =>
    (List.range (kFn x)).foldl (fun s _ => sndWord s) (zFn x)
  have hloop : InBM_FP_SigmaP 0 loopFn :=
    inBM_FP_SigmaP_loop cb kb cz kz hk hkb
      (corePolyTimeFn_to_inBM_FP_SigmaP hz) hzb
      (inBM_FP_SigmaP_snd (inBM_FP_SigmaP_snd inBM_FP_SigmaP_id))
      fun x _ s _ hs => Nat.le_trans (sndWord_length_le s) hs
  have hfst := inBM_FP_SigmaP_fst hloop
  exact ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr hfst).of_eq fun x =>
    (nthSlot_eq_foldl (kFn x) (zFn x)).symm

/-- Strict `Σ^B_{lvl+1}`: in `Σ^B_{lvl+1}` and not already in `Σ^B_{lvl} ∪ Π^B_{lvl}`. -/
def isStrictSigma (lvl : Nat) (φ : SOFormula) : Bool :=
  IsSigmaB (lvl + 1) φ && !(IsSigmaOrPiB lvl φ)

/-- Strict `Π^B_{lvl+1}`: in `Π^B_{lvl+1}` and not already in `Σ^B_{lvl} ∪ Π^B_{lvl}`. -/
def isStrictPi (lvl : Nat) (φ : SOFormula) : Bool :=
  IsPiB (lvl + 1) φ && !(IsSigmaOrPiB lvl φ)

/-- Input slot extraction for LHS sequent formulas at level `lvl`. -/
def inLeftSlotLvl (lvl : Nat) (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictSigma lvl φ then some (true, φ) else none

/-- Input slot extraction for RHS sequent formulas at level `lvl`. -/
def inRightSlotLvl (lvl : Nat) (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictPi lvl φ then some (false, φ) else none

/-- Output slot extraction for LHS sequent formulas at level `lvl`. -/
def outLeftSlotLvl (lvl : Nat) (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictSigma lvl φ then none else some (false, φ)

/-- Output slot extraction for RHS sequent formulas at level `lvl`. -/
def outRightSlotLvl (lvl : Nat) (φ : SOFormula) : Option (Bool × SOFormula) :=
  if isStrictPi lvl φ then none else some (true, φ)

/-- Full input witness slots `(inSlotsLvl lvl Γ Δ)` for `Γ ⊢ Δ`. -/
def inSlotsLvl (lvl : Nat) (Γ Δ : List SOFormula) : List (Bool × SOFormula) :=
  Γ.filterMap (inLeftSlotLvl lvl) ++ Δ.filterMap (inRightSlotLvl lvl)

/-- Full output witness slots `(outSlotsLvl lvl Γ Δ)` for `Γ ⊢ Δ`. -/
def outSlotsLvl (lvl : Nat) (Γ Δ : List SOFormula) : List (Bool × SOFormula) :=
  Δ.filterMap (outRightSlotLvl lvl) ++ Γ.filterMap (outLeftSlotLvl lvl)

/-- No existential string formula is strict `Π^B_{lvl+1}`. -/
theorem isStrictPi_exStr_false (lvl Y : Nat) (t : NumTerm) (φ : SOFormula) :
    isStrictPi lvl (.exStr Y t φ) = false := by
  by_cases h : IsPiB (lvl + 1) (.exStr Y t φ) = true
  · have hs : IsSigmaB lvl (.exStr Y t φ) = true := by
      simpa [isPiB_succ_exStr] using h
    simp [isStrictPi, IsSigmaOrPiB, hs]
  · simp [isStrictPi, h]

/-- No universal string formula is strict `Σ^B_{lvl+1}`. -/
theorem isStrictSigma_allStr_false (lvl Y : Nat) (t : NumTerm) (φ : SOFormula) :
    isStrictSigma lvl (.allStr Y t φ) = false := by
  by_cases h : IsSigmaB (lvl + 1) (.allStr Y t φ) = true
  · have hp : IsPiB lvl (.allStr Y t φ) = true := by
      simpa [isSigmaB_succ_allStr] using h
    simp [isStrictSigma, IsSigmaOrPiB, hp]
  · simp [isStrictSigma, h]

/-- Negation swaps `isStrictSigma lvl` and `isStrictPi lvl`. -/
theorem isStrictSigma_neg (lvl : Nat) (φ : SOFormula) :
    isStrictSigma lvl (.neg φ) = isStrictPi lvl φ := by
  simp only [isStrictSigma, isStrictPi, isSigmaB_neg, IsSigmaOrPiB, isPiB_neg, Bool.or_comm]

/-- Negation swaps `isStrictPi lvl` and `isStrictSigma lvl`. -/
theorem isStrictPi_neg (lvl : Nat) (φ : SOFormula) :
    isStrictPi lvl (.neg φ) = isStrictSigma lvl φ := by
  simp only [isStrictPi, isStrictSigma, isPiB_neg, IsSigmaOrPiB, isSigmaB_neg, Bool.or_comm]

mutual
  /-- Canonical semantic witness checker `checkWit lvl pol ρ σ φ w` for formulas at rank `≤ lvl + 1`. -/
  def checkWit (lvl : Nat) (pol : Bool) (ρ : Nat → Nat) (σ : Nat → Word)
      (φ : SOFormula) (w : Word) : Bool :=
    if IsSigmaOrPiB lvl φ then
      decide (w = []) && (if pol then evalSOBool ρ σ φ else !(evalSOBool ρ σ φ))
    else
      match φ with
      | .s0 _ => false
      | .neg ψ => checkWit lvl (!pol) ρ σ ψ w
      | .and a b =>
          if pol then
            decide (w = pairWord (fstWord w) (sndWord w)) &&
            checkWit lvl true ρ σ a (fstWord w) &&
            checkWit lvl true ρ σ b (sndWord w)
          else
            (decide (w = pairWord [false] (sndWord w)) && checkWit lvl false ρ σ a (sndWord w)) ||
            (decide (w = pairWord [true] (sndWord w)) && checkWit lvl false ρ σ b (sndWord w))
      | .or a b =>
          if pol then
            (decide (w = pairWord [false] (sndWord w)) && checkWit lvl true ρ σ a (sndWord w)) ||
            (decide (w = pairWord [true] (sndWord w)) && checkWit lvl true ρ σ b (sndWord w))
          else
            decide (w = pairWord (fstWord w) (sndWord w)) &&
            checkWit lvl false ρ σ a (fstWord w) &&
            checkWit lvl false ρ σ b (sndWord w)
      | .imp a b =>
          if pol then
            (decide (w = pairWord [false] (sndWord w)) && checkWit lvl false ρ σ a (sndWord w)) ||
            (decide (w = pairWord [true] (sndWord w)) && checkWit lvl true ρ σ b (sndWord w))
          else
            decide (w = pairWord (fstWord w) (sndWord w)) &&
            checkWit lvl true ρ σ a (fstWord w) &&
            checkWit lvl false ρ σ b (sndWord w)
      | .bAll x b ψ =>
          if pol then
            checkWitVec lvl true ψ x ρ σ 0 (b.eval ρ σ) w
          else
            let m := (fstWord w).length
            decide (w = pairWord (fstWord w) (sndWord w)) &&
            decide (fstWord w = List.replicate m true) &&
            decide (m < b.eval ρ σ) &&
            checkWit lvl false (updateEnv ρ x m) σ ψ (sndWord w)
      | .bEx x b ψ =>
          if pol then
            let m := (fstWord w).length
            decide (w = pairWord (fstWord w) (sndWord w)) &&
            decide (fstWord w = List.replicate m true) &&
            decide (m < b.eval ρ σ) &&
            checkWit lvl true (updateEnv ρ x m) σ ψ (sndWord w)
          else
            checkWitVec lvl false ψ x ρ σ 0 (b.eval ρ σ) w
      | .exStr Y t ψ =>
          if pol then
            decide (w = pairWord (fstWord w) (sndWord w)) &&
            decide ((fstWord w).length = t.eval ρ σ) &&
            checkWit lvl true ρ (updateEnv σ Y (fstWord w)) ψ (sndWord w)
          else false
      | .allStr Y t ψ =>
          if pol then false
          else
            decide (w = pairWord (fstWord w) (sndWord w)) &&
            decide ((fstWord w).length = t.eval ρ σ) &&
            checkWit lvl false ρ (updateEnv σ Y (fstWord w)) ψ (sndWord w)
  termination_by (sizeOf φ, 0)

  /-- Canonical vector witness checker for bounded universal branches. -/
  def checkWitVec (lvl : Nat) (pol : Bool) (φ : SOFormula) (x : Nat)
      (ρ : Nat → Nat) (σ : Nat → Word) : Nat → Nat → Word → Bool
    | _, 0, w => decide (w = [])
    | idx, rem + 1, w =>
        decide (w = pairWord (fstWord w) (sndWord w)) &&
        checkWit lvl pol (updateEnv ρ x idx) σ φ (fstWord w) &&
        checkWitVec lvl pol φ x ρ σ (idx + 1) rem (sndWord w)
  termination_by _ rem _ => (sizeOf φ, rem + 1)
end

/-- Helper extracting elementwise witness check from `checkWitVec`. -/
theorem checkWitVec_sound {lvl : Nat} {pol : Bool} {φ : SOFormula} {x : Nat}
    (ih : ∀ ρ' σ' w', checkWit lvl pol ρ' σ' φ w' = true →
      if pol then satSO ρ' σ' φ else ¬ satSO ρ' σ' φ) :
    ∀ (idx rem : Nat) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word),
      checkWitVec lvl pol φ x ρ σ idx rem w = true →
      ∀ m, idx ≤ m → m < idx + rem →
        if pol then satSO (updateEnv ρ x m) σ φ else ¬ satSO (updateEnv ρ x m) σ φ
  | _, 0, _, _, _, _, m, hle, hlt => by omega
  | idx, rem + 1, ρ, σ, w, hc, m, hle, hlt => by
      rw [checkWitVec] at hc
      simp only [Bool.and_eq_true] at hc
      rcases Nat.eq_or_lt_of_le hle with rfl | hgt
      · exact ih _ _ _ hc.1.2
      · exact checkWitVec_sound ih (idx + 1) rem ρ σ (sndWord w) hc.2 m hgt (by omega)

/-- Soundness of `checkWit`: any accepted canonical witness validates the formula at polarity `pol`. -/
theorem checkWit_sound (lvl : Nat) :
    ∀ (φ : SOFormula) (pol : Bool) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word),
      (if pol then IsSigmaB (lvl + 1) φ else IsPiB (lvl + 1) φ) = true →
      checkWit lvl pol ρ σ φ w = true →
      if pol then satSO ρ σ φ else ¬ satSO ρ σ φ
  | φ, pol, ρ, σ, w, hrank, hc => by
      rw [checkWit.eq_def] at hc
      by_cases hlow : IsSigmaOrPiB lvl φ = true
      · simp only [hlow, ↓reduceIte, Bool.and_eq_true] at hc
        cases pol
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
          intro hsat
          have hev := (evalSOBool_iff_satSO φ ρ σ).mpr hsat
          rw [hev] at hc; cases hc.2
        · simp only [↓reduceIte] at hc ⊢
          exact (evalSOBool_iff_satSO φ ρ σ).mp hc.2
      · have hlowf : IsSigmaOrPiB lvl φ = false := Bool.eq_false_iff.mpr hlow
        cases φ with
        | s0 _ => simp [IsSigmaOrPiB] at hlow
        | neg ψ =>
            simp only [hlowf, Bool.false_eq_true, ↓reduceIte] at hc
            have hr' : (if !pol then IsSigmaB (lvl + 1) ψ else IsPiB (lvl + 1) ψ) = true := by
              cases pol <;> simpa using hrank
            have ih := checkWit_sound lvl ψ (!pol) ρ σ w hr' hc
            cases pol <;> simpa [satSO] using ih
        | and a b =>
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
                Bool.and_eq_true] at hc
              simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_and, Bool.and_eq_true] at hrank
              rcases hc with ⟨_, ha⟩ | ⟨_, hb⟩
              · have ih := checkWit_sound lvl a false ρ σ (sndWord w) hrank.1 ha
                intro ⟨hs1, _⟩; exact ih hs1
              · have ih := checkWit_sound lvl b false ρ σ (sndWord w) hrank.2 hb
                intro ⟨_, hs2⟩; exact ih hs2
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
              simp only [↓reduceIte, isSigmaB_succ_and, Bool.and_eq_true] at hrank
              exact ⟨checkWit_sound lvl a true ρ σ (fstWord w) hrank.1 hc.1.2,
                checkWit_sound lvl b true ρ σ (sndWord w) hrank.2 hc.2⟩
        | or a b =>
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
              simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_or, Bool.and_eq_true] at hrank
              have ha := checkWit_sound lvl a false ρ σ (fstWord w) hrank.1 hc.1.2
              have hb := checkWit_sound lvl b false ρ σ (sndWord w) hrank.2 hc.2
              intro hsat; rcases hsat with h1 | h2 <;> [exact ha h1; exact hb h2]
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
                Bool.and_eq_true] at hc
              simp only [↓reduceIte, isSigmaB_succ_or, Bool.and_eq_true] at hrank
              rcases hc with ⟨_, ha⟩ | ⟨_, hb⟩
              · exact Or.inl (checkWit_sound lvl a true ρ σ (sndWord w) hrank.1 ha)
              · exact Or.inr (checkWit_sound lvl b true ρ σ (sndWord w) hrank.2 hb)
        | imp a b =>
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
              simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_imp, Bool.and_eq_true] at hrank
              have ha := checkWit_sound lvl a true ρ σ (fstWord w) hrank.1 hc.1.2
              have hb := checkWit_sound lvl b false ρ σ (sndWord w) hrank.2 hc.2
              intro himp; exact hb (himp ha)
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
                Bool.and_eq_true] at hc
              simp only [↓reduceIte, isSigmaB_succ_imp, Bool.and_eq_true] at hrank
              rcases hc with ⟨_, ha⟩ | ⟨_, hb⟩
              · exact fun hs => absurd hs (checkWit_sound lvl a false ρ σ (sndWord w) hrank.1 ha)
              · exact fun _ => checkWit_sound lvl b true ρ σ (sndWord w) hrank.2 hb
        | bAll x b ψ =>
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hc
              simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_bAll] at hrank
              have ih := checkWit_sound lvl ψ false (updateEnv ρ x (fstWord w).length) σ
                (sndWord w) hrank hc.2
              intro hsat; exact ih (hsat _ hc.1.2)
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte] at hc
              simp only [↓reduceIte, isSigmaB_succ_bAll] at hrank
              intro m hm
              exact checkWitVec_sound (fun ρ' σ' w' => checkWit_sound lvl ψ true ρ' σ' w' hrank)
                0 (b.eval ρ σ) ρ σ w hc m (Nat.zero_le _) (by omega)
        | bEx x b ψ =>
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte] at hc
              simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_bEx] at hrank
              intro ⟨m, hm, hsat⟩
              exact checkWitVec_sound (fun ρ' σ' w' => checkWit_sound lvl ψ false ρ' σ' w' hrank)
                0 (b.eval ρ σ) ρ σ w hc m (Nat.zero_le _) (by omega) hsat
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hc
              simp only [↓reduceIte, isSigmaB_succ_bEx] at hrank
              exact ⟨(fstWord w).length, hc.1.2,
                checkWit_sound lvl ψ true (updateEnv ρ x (fstWord w).length) σ (sndWord w) hrank hc.2⟩
        | exStr Y t ψ =>
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte] at hrank
              have hs := isStrictPi_exStr_false lvl Y t ψ
              simp only [isStrictPi, hrank, hlowf, Bool.not_false, Bool.and_self] at hs
              cases hs
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hc
              simp only [↓reduceIte, isSigmaB_succ_exStr] at hrank
              exact ⟨fstWord w, hc.1.2,
                checkWit_sound lvl ψ true ρ (updateEnv σ Y (fstWord w)) (sndWord w) hrank hc.2⟩
        | allStr Y t ψ =>
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hc
              simp only [Bool.false_eq_true, ↓reduceIte, isPiB_succ_allStr] at hrank
              intro hsat
              exact checkWit_sound lvl ψ false ρ (updateEnv σ Y (fstWord w)) (sndWord w) hrank
                hc.2 (hsat _ hc.1.2)
            · simp only [↓reduceIte] at hrank
              have hs := isStrictSigma_allStr_false lvl Y t ψ
              simp only [isStrictSigma, hrank, hlowf, Bool.not_false, Bool.and_self] at hs
              cases hs
termination_by φ => sizeOf φ

/-- `FormulaRel`-equivalent formulas have identical `IsSigmaB i` and `IsPiB i` ranks for all `i`. -/
theorem formulaRel_isRank :
    ∀ (i : Nat) {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} {φ₁ φ₂ : SOFormula},
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ →
      IsSigmaB i φ₁ = IsSigmaB i φ₂ ∧ IsPiB i φ₁ = IsPiB i φ₂ := by
  intro i
  induction i with
  | zero =>
      intro ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ hr
      have hn := formulaRel_hasNoStrQuant hr
      exact ⟨hn, hn⟩
  | succ k ih =>
      intro ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ hr
      induction φ₁ generalizing ρ₁ ρ₂ σ₁ σ₂ φ₂ with
      | s0 _ => cases φ₂ with | s0 _ => simp | _ => exact absurd hr id
      | neg a₁ ih₁ =>
          cases φ₂ with
          | neg a₂ =>
              have h := ih₁ hr
              simp only [isSigmaB_neg, isPiB_neg]
              exact ⟨h.2, h.1⟩
          | _ => exact absurd hr id
      | and a₁ b₁ iha ihb =>
          cases φ₂ with
          | and a₂ b₂ =>
              have ha := iha hr.1
              have hb := ihb hr.2
              simp [ha.1, hb.1, ha.2, hb.2]
          | _ => exact absurd hr id
      | or a₁ b₁ iha ihb =>
          cases φ₂ with
          | or a₂ b₂ =>
              have ha := iha hr.1
              have hb := ihb hr.2
              simp [ha.1, hb.1, ha.2, hb.2]
          | _ => exact absurd hr id
      | imp a₁ b₁ iha ihb =>
          cases φ₂ with
          | imp a₂ b₂ =>
              have ha := iha hr.1
              have hb := ihb hr.2
              simp [ha.1, hb.1, ha.2, hb.2]
          | _ => exact absurd hr id
      | bAll x₁ t₁ a₁ iha =>
          cases φ₂ with
          | bAll x₂ t₂ a₂ =>
              have ha := iha (hr.2 0)
              simp [ha.1, ha.2]
          | _ => exact absurd hr id
      | bEx x₁ t₁ a₁ iha =>
          cases φ₂ with
          | bEx x₂ t₂ a₂ =>
              have ha := iha (hr.2 0)
              simp [ha.1, ha.2]
          | _ => exact absurd hr id
      | exStr X₁ t₁ a₁ iha =>
          cases φ₂ with
          | exStr X₂ t₂ a₂ =>
              have ha := iha (hr.2 [])
              have h0 := ih hr
              simp [isSigmaB_succ_exStr, isPiB_succ_exStr, ha.1, h0.1]
          | _ => exact absurd hr id
      | allStr X₁ t₁ a₁ iha =>
          cases φ₂ with
          | allStr X₂ t₂ a₂ =>
              have ha := iha (hr.2 [])
              have h0 := ih hr
              simp [isSigmaB_succ_allStr, isPiB_succ_allStr, ha.2, h0.2]
          | _ => exact absurd hr id

/-- Congruence of `checkWitVec` under `FormulaRel`. -/
theorem checkWitVec_formulaRel {lvl : Nat} {pol : Bool} {φ₁ φ₂ : SOFormula} {x₁ x₂ : Nat}
    (ih : ∀ {ρ₁' ρ₂' σ₁' σ₂' w'}, FormulaRel ρ₁' ρ₂' σ₁' σ₂' φ₁ φ₂ →
      checkWit lvl pol ρ₁' σ₁' φ₁ w' = checkWit lvl pol ρ₂' σ₂' φ₂ w') :
    ∀ (idx rem : Nat) {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} (w : Word),
      (∀ m, idx ≤ m → m < idx + rem →
        FormulaRel (updateEnv ρ₁ x₁ m) (updateEnv ρ₂ x₂ m) σ₁ σ₂ φ₁ φ₂) →
      checkWitVec lvl pol φ₁ x₁ ρ₁ σ₁ idx rem w = checkWitVec lvl pol φ₂ x₂ ρ₂ σ₂ idx rem w
  | _, 0, _, _, _, _, _, _ => by rw [checkWitVec.eq_def, checkWitVec.eq_def]
  | idx, rem + 1, ρ₁, ρ₂, σ₁, σ₂, w, hrel => by
      rw [checkWitVec.eq_def, checkWitVec.eq_def]
      dsimp only
      have hhd := ih (w' := fstWord w) (hrel idx (Nat.le_refl _) (by omega))
      have htl := checkWitVec_formulaRel ih (idx + 1) rem (sndWord w) fun m h1 h2 =>
        hrel m (Nat.le_of_succ_le h1) (by omega)
      rw [hhd, htl]

/-- `FormulaRel`-equivalent formulas accept the exact same canonical witnesses `w` under `checkWit`. -/
theorem checkWit_formulaRel {lvl : Nat} :
    ∀ {φ₁ φ₂ : SOFormula} {pol : Bool} {ρ₁ ρ₂ : Nat → Nat} {σ₁ σ₂ : Nat → Word} {w : Word},
      FormulaRel ρ₁ ρ₂ σ₁ σ₂ φ₁ φ₂ →
      checkWit lvl pol ρ₁ σ₁ φ₁ w = checkWit lvl pol ρ₂ σ₂ φ₂ w
  | φ₁, φ₂, pol, ρ₁, ρ₂, σ₁, σ₂, w, hrel => by
      rw [checkWit.eq_def, checkWit.eq_def]
      have hrL := formulaRel_isRank lvl hrel
      have hiso : IsSigmaOrPiB lvl φ₁ = IsSigmaOrPiB lvl φ₂ := by
        simp only [IsSigmaOrPiB, hrL.1, hrL.2]
      rw [hiso]
      by_cases hlow : IsSigmaOrPiB lvl φ₂ = true
      · simp only [hlow, ↓reduceIte, formulaRel_evalSOBool hrel]
      · have hlowf : IsSigmaOrPiB lvl φ₂ = false := Bool.eq_false_iff.mpr hlow
        simp only [hlowf, Bool.false_eq_true, ↓reduceIte]
        cases φ₁ with
        | s0 _ => cases φ₂ with | s0 _ => rfl | _ => exact absurd hrel id
        | neg a₁ =>
            cases φ₂ with
            | neg a₂ => exact checkWit_formulaRel hrel
            | _ => exact absurd hrel id
        | and a₁ b₁ =>
            cases φ₂ with
            | and a₂ b₂ =>
                have haT := checkWit_formulaRel (lvl := lvl) (pol := true) (w := fstWord w) hrel.1
                have hbT := checkWit_formulaRel (lvl := lvl) (pol := true) (w := sndWord w) hrel.2
                have haF := checkWit_formulaRel (lvl := lvl) (pol := false) (w := sndWord w) hrel.1
                have hbF := checkWit_formulaRel (lvl := lvl) (pol := false) (w := sndWord w) hrel.2
                cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, haT, hbT, haF, hbF]
            | _ => exact absurd hrel id
        | or a₁ b₁ =>
            cases φ₂ with
            | or a₂ b₂ =>
                have haT := checkWit_formulaRel (lvl := lvl) (pol := true) (w := sndWord w) hrel.1
                have hbT := checkWit_formulaRel (lvl := lvl) (pol := true) (w := sndWord w) hrel.2
                have haF := checkWit_formulaRel (lvl := lvl) (pol := false) (w := fstWord w) hrel.1
                have hbF := checkWit_formulaRel (lvl := lvl) (pol := false) (w := sndWord w) hrel.2
                cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, haT, hbT, haF, hbF]
            | _ => exact absurd hrel id
        | imp a₁ b₁ =>
            cases φ₂ with
            | imp a₂ b₂ =>
                have haF := checkWit_formulaRel (lvl := lvl) (pol := false) (w := sndWord w) hrel.1
                have hbT := checkWit_formulaRel (lvl := lvl) (pol := true) (w := sndWord w) hrel.2
                have haT := checkWit_formulaRel (lvl := lvl) (pol := true) (w := fstWord w) hrel.1
                have hbF := checkWit_formulaRel (lvl := lvl) (pol := false) (w := sndWord w) hrel.2
                cases pol <;> simp only [Bool.false_eq_true, ↓reduceIte, haF, hbT, haT, hbF]
            | _ => exact absurd hrel id
        | bAll x₁ b₁ a₁ =>
            cases φ₂ with
            | bAll x₂ b₂ a₂ =>
                rcases hrel with ⟨hb, ha⟩
                cases pol
                · simp only [Bool.false_eq_true, ↓reduceIte, hb]
                  congr 1; exact checkWit_formulaRel (ha _)
                · simp only [↓reduceIte, hb]
                  exact checkWitVec_formulaRel (fun h => checkWit_formulaRel h) 0 _ w fun m _ _ => ha m
            | _ => exact absurd hrel id
        | bEx x₁ b₁ a₁ =>
            cases φ₂ with
            | bEx x₂ b₂ a₂ =>
                rcases hrel with ⟨hb, ha⟩
                cases pol
                · simp only [Bool.false_eq_true, ↓reduceIte, hb]
                  exact checkWitVec_formulaRel (fun h => checkWit_formulaRel h) 0 _ w fun m _ _ => ha m
                · simp only [↓reduceIte, hb]
                  congr 1; exact checkWit_formulaRel (ha _)
            | _ => exact absurd hrel id
        | exStr X₁ t₁ a₁ =>
            cases φ₂ with
            | exStr X₂ t₂ a₂ =>
                rcases hrel with ⟨ht, ha⟩
                cases pol
                · rfl
                · simp only [↓reduceIte, ht]
                  congr 1; exact checkWit_formulaRel (ha _)
            | _ => exact absurd hrel id
        | allStr X₁ t₁ a₁ =>
            cases φ₂ with
            | allStr X₂ t₂ a₂ =>
                rcases hrel with ⟨ht, ha⟩
                cases pol
                · simp only [Bool.false_eq_true, ↓reduceIte, ht]
                  congr 1; exact checkWit_formulaRel (ha _)
                · rfl
            | _ => exact absurd hrel id
termination_by φ₁ => sizeOf φ₁

/-- Witness stability under updating an unused numeric variable. -/
theorem checkWit_updateNum_unused {lvl : Nat} (pol : Bool) (u val : Nat)
    {φ : SOFormula} (hφ : soHasFreeNumVar u φ = false) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWit lvl pol (updateEnv ρ u val) σ φ w = checkWit lvl pol ρ σ φ w :=
  checkWit_formulaRel (formulaRel_updateNum_unused_left u val hφ (formulaRel_refl ρ σ φ))

/-- Witness stability under updating an unused string variable. -/
theorem checkWit_updateStr_unused {lvl : Nat} (pol : Bool) (W : Nat) (s : Word)
    {φ : SOFormula} (hφ : φ.hasFreeStrVar W = false) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWit lvl pol ρ (updateEnv σ W s) φ w = checkWit lvl pol ρ σ φ w :=
  checkWit_formulaRel (formulaRel_updateStr_unused_left W s hφ (formulaRel_refl ρ σ φ))

/-- Witness invariance under numeric substitution `φ.substNum x s`. -/
theorem checkWit_substNum {lvl : Nat} (pol : Bool) (x : Nat) (s : NumTerm) (φ : SOFormula)
    (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWit lvl pol ρ σ (φ.substNum x s) w =
      checkWit lvl pol (updateEnv ρ x (s.eval ρ σ)) σ φ w :=
  checkWit_formulaRel (formulaRel_substNum_left x s φ ρ σ)

/-- Witness invariance under string variable renaming `φ.renameStr Y Z`. -/
theorem checkWit_renameStr {lvl : Nat} (pol : Bool) (Y Z : Nat) (φ : SOFormula)
    (hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWit lvl pol ρ σ (φ.renameStr Y Z) w =
      checkWit lvl pol ρ (updateEnv σ Y (σ Z)) φ w :=
  checkWit_formulaRel (formulaRel_renameStr_left Y Z φ ρ σ hZφ)

/-- Witness invariance under comprehension string substitution `φ.substStr Y F`. -/
theorem checkWit_substStr {lvl : Nat} (pol : Bool) (Y : Nat) (F : SigmaB0StrDef) (φ : SOFormula)
    (ρ : Nat → Nat) (σ : Nat → Word) (w : Word) :
    checkWit lvl pol ρ σ (φ.substStr Y F) w =
      checkWit lvl pol ρ (updateEnv σ Y (F.eval ρ σ)) φ w :=
  checkWit_formulaRel (formulaRel_substStr_left Y F φ ρ σ)

/-- Syntactic upper bound on canonical witness word length depending only on `(ρ, fun X => (σ X).length)`. -/
def witBound (ρ L : Nat → Nat) : SOFormula → Nat
  | .s0 _ => 0
  | .neg ψ => witBound ρ L ψ
  | .and a b | .or a b | .imp a b =>
      2 * witBound ρ L a + 2 * witBound ρ L b + 4
  | .exStr Y t ψ | .allStr Y t ψ =>
      2 * t.evalLen ρ L + witBound ρ (updateEnv L Y (t.evalLen ρ L)) ψ + 1
  | .bAll x b ψ | .bEx x b ψ =>
      (b.evalLen ρ L + 1) * (2 * witBound (updateEnv ρ x (b.evalLen ρ L)) L ψ + 2) + 2

/-- Monotonicity of `NumTerm.evalLen` in both numeric and string-length environments. -/
theorem numTerm_evalLen_mono {ρ₁ ρ₂ L₁ L₂ : Nat → Nat} : ∀ (t : NumTerm),
    (∀ y, ρ₁ y ≤ ρ₂ y) → (∀ Y, L₁ Y ≤ L₂ Y) → t.evalLen ρ₁ L₁ ≤ t.evalLen ρ₂ L₂
  | .zero, _, _ => le_rfl
  | .one, _, _ => le_rfl
  | .var y, hρ, _ => hρ y
  | .len Y, _, hL => hL Y
  | .add a b, hρ, hL =>
      Nat.add_le_add (numTerm_evalLen_mono a hρ hL) (numTerm_evalLen_mono b hρ hL)
  | .mul a b, hρ, hL =>
      Nat.mul_le_mul (numTerm_evalLen_mono a hρ hL) (numTerm_evalLen_mono b hρ hL)

/-- Monotonicity of `witBound` in both numeric and string-length environments. -/
theorem witBound_mono {ρ₁ ρ₂ L₁ L₂ : Nat → Nat} : ∀ (φ : SOFormula),
    (∀ y, ρ₁ y ≤ ρ₂ y) → (∀ Y, L₁ Y ≤ L₂ Y) → witBound ρ₁ L₁ φ ≤ witBound ρ₂ L₂ φ
  | .s0 _, _, _ => le_rfl
  | .neg ψ, hρ, hL => witBound_mono ψ hρ hL
  | .and a b, hρ, hL | .or a b, hρ, hL | .imp a b, hρ, hL => by
      dsimp only [witBound]
      have ha := witBound_mono a hρ hL
      have hb := witBound_mono b hρ hL
      omega
  | .exStr Y t ψ, hρ, hL | .allStr Y t ψ, hρ, hL => by
      dsimp only [witBound]
      have ht := numTerm_evalLen_mono t hρ hL
      have hψ : witBound ρ₁ (updateEnv L₁ Y (t.evalLen ρ₁ L₁)) ψ ≤
          witBound ρ₂ (updateEnv L₂ Y (t.evalLen ρ₂ L₂)) ψ :=
        witBound_mono ψ hρ fun Z => by
          simp only [updateEnv]; split_ifs <;> [exact ht; exact hL Z]
      omega
  | .bAll x b ψ, hρ, hL | .bEx x b ψ, hρ, hL => by
      dsimp only [witBound]
      have hb := numTerm_evalLen_mono b hρ hL
      have hψ : witBound (updateEnv ρ₁ x (b.evalLen ρ₁ L₁)) L₁ ψ ≤
          witBound (updateEnv ρ₂ x (b.evalLen ρ₂ L₂)) L₂ ψ :=
        witBound_mono ψ (fun y => by
          simp only [updateEnv]; split_ifs <;> [exact hb; exact hρ y]) hL
      have hmul : (b.evalLen ρ₁ L₁ + 1) * (2 * witBound (updateEnv ρ₁ x (b.evalLen ρ₁ L₁)) L₁ ψ + 2) ≤
          (b.evalLen ρ₂ L₂ + 1) * (2 * witBound (updateEnv ρ₂ x (b.evalLen ρ₂ L₂)) L₂ ψ + 2) :=
        Nat.mul_le_mul (Nat.add_le_add_right hb 1) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hψ) 2)
      exact Nat.add_le_add_right hmul 2

/-- Exact canonical witness length bound for `checkWitVec`. -/
theorem checkWitVec_len_le {lvl : Nat} {pol : Bool} {φ : SOFormula} {x : Nat} {M : Nat}
    {ρ : Nat → Nat} {σ : Nat → Word} :
    ∀ (idx rem : Nat) (w : Word),
      (∀ m w', idx ≤ m → m < idx + rem →
        checkWit lvl pol (updateEnv ρ x m) σ φ w' = true → w'.length ≤ M) →
      checkWitVec lvl pol φ x ρ σ idx rem w = true → w.length ≤ rem * (2 * M + 1)
  | _, 0, w, _, hc => by
      rw [checkWitVec.eq_def] at hc
      simp only [decide_eq_true_eq] at hc
      subst hc; simp
  | idx, rem + 1, w, hM, hc => by
      rw [checkWitVec.eq_def] at hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hfst : (fstWord w).length ≤ M := hM idx (fstWord w) (Nat.le_refl _) (by omega) hc.1.2
      have hsnd : (sndWord w).length ≤ rem * (2 * M + 1) :=
        checkWitVec_len_le (idx + 1) rem (sndWord w)
          (fun m w' hm1 hm2 => hM m w' (Nat.le_of_succ_le hm1) (by omega)) hc.2
      have hw : w.length = 2 * (fstWord w).length + (sndWord w).length + 1 := by
        conv_lhs => rw [hc.1.1]
        exact pairWord_length _ _
      rw [hw, Nat.add_mul, Nat.one_mul]
      omega

/-- Every witness accepted by `checkWit` obeys the environment-only syntactic bound `witBound`. -/
theorem checkWit_len_le (lvl : Nat) :
    ∀ (φ : SOFormula) (pol : Bool) (ρ : Nat → Nat) (σ : Nat → Word) (w : Word),
      checkWit lvl pol ρ σ φ w = true →
      w.length ≤ witBound ρ (fun Y => (σ Y).length) φ
  | φ, pol, ρ, σ, w, hc => by
      rw [checkWit.eq_def] at hc
      by_cases hlow : IsSigmaOrPiB lvl φ = true
      · simp only [hlow, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
        rw [hc.1]; exact Nat.zero_le _
      · have hlowf : IsSigmaOrPiB lvl φ = false := Bool.eq_false_iff.mpr hlow
        cases φ with
        | s0 _ => simp only [hlowf, Bool.false_eq_true, ↓reduceIte] at hc
        | neg ψ =>
            simp only [hlowf, Bool.false_eq_true, ↓reduceIte] at hc
            exact checkWit_len_le lvl ψ (!pol) ρ σ w hc
        | and a b =>
            dsimp only [witBound]
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
                Bool.and_eq_true, decide_eq_true_eq] at hc
              rcases hc with ⟨hw, ha⟩ | ⟨hw, hb⟩
              · have hla := checkWit_len_le lvl a false ρ σ (sndWord w) ha
                conv_lhs => rw [hw]
                rw [pairWord_length]; simp; omega
              · have hlb := checkWit_len_le lvl b false ρ σ (sndWord w) hb
                conv_lhs => rw [hw]
                rw [pairWord_length]; simp; omega
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hc
              have hla := checkWit_len_le lvl a true ρ σ (fstWord w) hc.1.2
              have hlb := checkWit_len_le lvl b true ρ σ (sndWord w) hc.2
              conv_lhs => rw [hc.1.1]
              rw [pairWord_length]; omega
        | or a b =>
            dsimp only [witBound]
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hc
              have hla := checkWit_len_le lvl a false ρ σ (fstWord w) hc.1.2
              have hlb := checkWit_len_le lvl b false ρ σ (sndWord w) hc.2
              conv_lhs => rw [hc.1.1]
              rw [pairWord_length]; omega
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
                Bool.and_eq_true, decide_eq_true_eq] at hc
              rcases hc with ⟨hw, ha⟩ | ⟨hw, hb⟩
              · have hla := checkWit_len_le lvl a true ρ σ (sndWord w) ha
                conv_lhs => rw [hw]
                rw [pairWord_length]; simp; omega
              · have hlb := checkWit_len_le lvl b true ρ σ (sndWord w) hb
                conv_lhs => rw [hw]
                rw [pairWord_length]; simp; omega
        | imp a b =>
            dsimp only [witBound]
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hc
              have hla := checkWit_len_le lvl a true ρ σ (fstWord w) hc.1.2
              have hlb := checkWit_len_le lvl b false ρ σ (sndWord w) hc.2
              conv_lhs => rw [hc.1.1]
              rw [pairWord_length]; omega
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true,
                Bool.and_eq_true, decide_eq_true_eq] at hc
              rcases hc with ⟨hw, ha⟩ | ⟨hw, hb⟩
              · have hla := checkWit_len_le lvl a false ρ σ (sndWord w) ha
                conv_lhs => rw [hw]
                rw [pairWord_length]; simp; omega
              · have hlb := checkWit_len_le lvl b true ρ σ (sndWord w) hb
                conv_lhs => rw [hw]
                rw [pairWord_length]; simp; omega
        | bAll x b ψ =>
            dsimp only [witBound]
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hc
              have hlt : (fstWord w).length < b.eval ρ σ := hc.1.2
              have hsub := checkWit_len_le lvl ψ false (updateEnv ρ x (fstWord w).length) σ
                (sndWord w) hc.2
              have hmono : witBound (updateEnv ρ x (fstWord w).length) (fun Y => (σ Y).length) ψ ≤
                  witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                    (fun Y => (σ Y).length) ψ :=
                witBound_mono ψ (fun y => by
                  dsimp only [updateEnv]; split_ifs <;> [exact Nat.le_of_lt hlt; exact le_rfl])
                  (fun _ => le_rfl)
              have hle1 : (sndWord w).length ≤
                  witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                    (fun Y => (σ Y).length) ψ := Nat.le_trans hsub hmono
              have hw : w.length = 2 * (fstWord w).length + (sndWord w).length + 1 := by
                conv_lhs => rw [hc.1.1.1]
                exact pairWord_length _ _
              dsimp only [NumTerm.eval] at hlt
              have hb1 : (b.evalLen ρ (fun Y => (σ Y).length) + 1) *
                  (2 * witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                    (fun Y => (σ Y).length) ψ + 2) ≥
                  2 * b.evalLen ρ (fun Y => (σ Y).length) +
                    witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                      (fun Y => (σ Y).length) ψ := by nlinarith
              omega
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte] at hc
              let M := witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                (fun Y => (σ Y).length) ψ
              have hle_b := checkWitVec_len_le (M := M) (ρ := ρ) (σ := σ) 0 (b.eval ρ σ) w
                (fun m w' _ hm hcw => by
                  dsimp only [M]
                  refine Nat.le_trans (checkWit_len_le lvl ψ true (updateEnv ρ x m) σ w' hcw) ?_
                  exact witBound_mono ψ (fun y => by
                    dsimp only [updateEnv]; split_ifs
                    · exact Nat.le_of_lt (by simpa [NumTerm.eval] using hm)
                    · exact le_rfl) (fun _ => le_rfl))
                hc
              refine Nat.le_trans hle_b ?_
              have hmul : b.eval ρ σ * (2 * M + 1) ≤
                  (b.evalLen ρ (fun Y => (σ Y).length) + 1) * (2 * M + 2) + 2 := by
                dsimp only [NumTerm.eval]
                exact Nat.le_trans (Nat.mul_le_mul (Nat.le_succ _) (by omega)) (Nat.le_add_right _ 2)
              exact hmul
        | bEx x b ψ =>
            dsimp only [witBound]
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte] at hc
              let M := witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                (fun Y => (σ Y).length) ψ
              have hle_b := checkWitVec_len_le (M := M) (ρ := ρ) (σ := σ) 0 (b.eval ρ σ) w
                (fun m w' _ hm hcw => by
                  dsimp only [M]
                  refine Nat.le_trans (checkWit_len_le lvl ψ false (updateEnv ρ x m) σ w' hcw) ?_
                  exact witBound_mono ψ (fun y => by
                    dsimp only [updateEnv]; split_ifs
                    · exact Nat.le_of_lt (by simpa [NumTerm.eval] using hm)
                    · exact le_rfl) (fun _ => le_rfl))
                hc
              refine Nat.le_trans hle_b ?_
              dsimp only [NumTerm.eval]
              exact Nat.le_trans (Nat.mul_le_mul (Nat.le_succ _) (by omega)) (Nat.le_add_right _ 2)
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hc
              have hlt : (fstWord w).length < b.eval ρ σ := hc.1.2
              have hsub := checkWit_len_le lvl ψ true (updateEnv ρ x (fstWord w).length) σ
                (sndWord w) hc.2
              have hmono : witBound (updateEnv ρ x (fstWord w).length) (fun Y => (σ Y).length) ψ ≤
                  witBound (updateEnv ρ x (b.evalLen ρ (fun Y => (σ Y).length)))
                    (fun Y => (σ Y).length) ψ :=
                witBound_mono ψ (fun y => by
                  simp only [updateEnv]; split_ifs <;> [exact Nat.le_of_lt hlt; exact le_rfl])
                  (fun _ => le_rfl)
              have hw : w.length = 2 * (fstWord w).length + (sndWord w).length + 1 := by
                conv_lhs => rw [hc.1.1.1]
                exact pairWord_length _ _
              dsimp only [NumTerm.eval] at hlt
              have hle1 := Nat.le_trans hsub hmono
              nlinarith
        | exStr Y t ψ =>
            cases pol
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte] at hc
            · dsimp only [witBound]
              simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hc
              have hsub := checkWit_len_le lvl ψ true ρ (updateEnv σ Y (fstWord w)) (sndWord w) hc.2
              have ht := hc.1.2
              dsimp only [NumTerm.eval] at ht
              have heqL : (fun Z => (updateEnv σ Y (fstWord w) Z).length) =
                  updateEnv (fun Z => (σ Z).length) Y (t.evalLen ρ (fun Z => (σ Z).length)) := by
                funext Z; dsimp only [updateEnv]; split_ifs with hZ
                · rw [← ht]
                · rfl
              rw [heqL] at hsub
              have hw : w.length = 2 * (fstWord w).length + (sndWord w).length + 1 := by
                conv_lhs => rw [hc.1.1]
                exact pairWord_length _ _
              omega
        | allStr Y t ψ =>
            cases pol
            · dsimp only [witBound]
              simp only [hlowf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
                decide_eq_true_eq] at hc
              have hsub := checkWit_len_le lvl ψ false ρ (updateEnv σ Y (fstWord w)) (sndWord w) hc.2
              have ht := hc.1.2
              dsimp only [NumTerm.eval] at ht
              have heqL : (fun Z => (updateEnv σ Y (fstWord w) Z).length) =
                  updateEnv (fun Z => (σ Z).length) Y (t.evalLen ρ (fun Z => (σ Z).length)) := by
                funext Z; dsimp only [updateEnv]; split_ifs with hZ
                · rw [← ht]
                · rfl
              rw [heqL] at hsub
              have hw : w.length = 2 * (fstWord w).length + (sndWord w).length + 1 := by
                conv_lhs => rw [hc.1.1]
                exact pairWord_length _ _
              omega
            · simp only [hlowf, Bool.false_eq_true, ↓reduceIte] at hc
termination_by φ => sizeOf φ

/-- Polynomial upper bound on `NumTerm.evalLen` in terms of `t.polyExp`. -/
theorem numTerm_evalLen_le_pow :
    ∀ (t : NumTerm) (B : Nat), 2 ≤ B → ∀ (ρ L : Nat → Nat),
      (∀ y, ρ y ≤ B) → (∀ Y, L Y ≤ B) →
      t.evalLen ρ L ≤ B ^ t.polyExp
  | .zero, B, _, _, _, _, _ => by simp [NumTerm.evalLen]
  | .one, B, hB, _, _, _, _ => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      simpa using Nat.le_trans (by omega) hB
  | .var y, B, _, ρ, _, hρ, _ => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      simpa using hρ y
  | .len Y, B, _, _, L, _, hL => by
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      simpa using hL Y
  | .add a b, B, hB, ρ, L, hρ, hL => by
      have ha := numTerm_evalLen_le_pow a B hB ρ L hρ hL
      have hb := numTerm_evalLen_le_pow b B hB ρ L hρ hL
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      have h1 : B ^ a.polyExp ≤ B ^ max a.polyExp b.polyExp :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have h2 : B ^ b.polyExp ≤ B ^ max a.polyExp b.polyExp :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      calc a.evalLen ρ L + b.evalLen ρ L
          ≤ B ^ max a.polyExp b.polyExp + B ^ max a.polyExp b.polyExp :=
            Nat.add_le_add (Nat.le_trans ha h1) (Nat.le_trans hb h2)
        _ = 2 * B ^ max a.polyExp b.polyExp := by omega
        _ ≤ B * B ^ max a.polyExp b.polyExp := Nat.mul_le_mul_right _ hB
        _ = B ^ (max a.polyExp b.polyExp + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  | .mul a b, B, hB, ρ, L, hρ, hL => by
      have ha := numTerm_evalLen_le_pow a B hB ρ L hρ hL
      have hb := numTerm_evalLen_le_pow b B hB ρ L hρ hL
      dsimp only [NumTerm.evalLen, NumTerm.polyExp]
      calc a.evalLen ρ L * b.evalLen ρ L
          ≤ B ^ a.polyExp * B ^ b.polyExp := Nat.mul_le_mul ha hb
        _ = B ^ (a.polyExp + b.polyExp) := by rw [← Nat.pow_add]

/-- Every `SOFormula` admits a fixed polynomial bound on `witBound (fun _ => B) (fun _ => B) φ`. -/
theorem witBound_poly_len : ∀ (φ : SOFormula),
    ∃ c k : Nat, ∀ B : Nat, 2 ≤ B → witBound (fun _ => B) (fun _ => B) φ ≤ c * B ^ k
  | .s0 _ => ⟨0, 0, fun _ _ => Nat.zero_le _⟩
  | .neg ψ => witBound_poly_len ψ
  | .and a b | .or a b | .imp a b => by
      obtain ⟨c₁, k₁, h₁⟩ := witBound_poly_len a
      obtain ⟨c₂, k₂, h₂⟩ := witBound_poly_len b
      refine ⟨2 * c₁ + 2 * c₂ + 4, max k₁ k₂, fun B hB => ?_⟩
      dsimp only [witBound]
      have hBpos : 0 < B := by omega
      have ha := Nat.le_trans (h₁ B hB)
        (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hBpos (Nat.le_max_left k₁ k₂)))
      have hb := Nat.le_trans (h₂ B hB)
        (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hBpos (Nat.le_max_right k₁ k₂)))
      have hp : 1 ≤ B ^ max k₁ k₂ := Nat.one_le_pow _ _ hBpos
      nlinarith
  | .exStr Y t ψ | .allStr Y t ψ => by
      obtain ⟨c, k, hψ⟩ := witBound_poly_len ψ
      let e := max 1 t.polyExp
      refine ⟨c + 3, e + e * k, fun B hB => ?_⟩
      dsimp only [witBound]
      have hBpos : 0 < B := by omega
      have ht : t.evalLen (fun _ => B) (fun _ => B) ≤ B ^ e :=
        Nat.le_trans (numTerm_evalLen_le_pow t B hB _ _ (fun _ => le_rfl) (fun _ => le_rfl))
          (Nat.pow_le_pow_right hBpos (Nat.le_max_right _ _))
      have hBe1 : B ≤ B ^ e := by
        calc B = B ^ 1 := (Nat.pow_one B).symm
          _ ≤ B ^ e := Nat.pow_le_pow_right hBpos (Nat.le_max_left _ _)
      have hBe2 : 2 ≤ B ^ e := Nat.le_trans hB hBe1
      have hmono : witBound (fun _ => B) (updateEnv (fun _ => B) Y
          (t.evalLen (fun _ => B) (fun _ => B))) ψ ≤ witBound (fun _ => B ^ e) (fun _ => B ^ e) ψ :=
        witBound_mono ψ (fun _ => hBe1) fun Z => by
          by_cases hZ : Z = Y <;> simp [updateEnv, hZ, ht, hBe1]
      have hsub := Nat.le_trans hmono (hψ (B ^ e) hBe2)
      rw [← Nat.pow_mul] at hsub
      have hp1 : B ^ e ≤ B ^ (e + e * k) := Nat.pow_le_pow_right hBpos (Nat.le_add_right _ _)
      have hp2 : B ^ (e * k) ≤ B ^ (e + e * k) := Nat.pow_le_pow_right hBpos (Nat.le_add_left _ _)
      have hp0 : 1 ≤ B ^ (e + e * k) := Nat.one_le_pow _ _ hBpos
      have ht' : t.evalLen (fun _ => B) (fun _ => B) ≤ B ^ (e + e * k) := Nat.le_trans ht hp1
      have hsub' : witBound (fun _ => B) (updateEnv (fun _ => B) Y
          (t.evalLen (fun _ => B) (fun _ => B))) ψ ≤ c * B ^ (e + e * k) :=
        Nat.le_trans hsub (Nat.mul_le_mul_left c hp2)
      calc 2 * t.evalLen (fun _ => B) (fun _ => B) +
            witBound (fun _ => B) (updateEnv (fun _ => B) Y (t.evalLen (fun _ => B) (fun _ => B))) ψ + 1
          ≤ 2 * B ^ (e + e * k) + c * B ^ (e + e * k) + B ^ (e + e * k) := by omega
        _ = (c + 3) * B ^ (e + e * k) := by ring
  | .bAll x b ψ | .bEx x b ψ => by
      obtain ⟨c, k, hψ⟩ := witBound_poly_len ψ
      let e := max 1 b.polyExp
      refine ⟨4 * c + 8, e + e * k, fun B hB => ?_⟩
      dsimp only [witBound]
      have hBpos : 0 < B := by omega
      have hb : b.evalLen (fun _ => B) (fun _ => B) ≤ B ^ e :=
        Nat.le_trans (numTerm_evalLen_le_pow b B hB _ _ (fun _ => le_rfl) (fun _ => le_rfl))
          (Nat.pow_le_pow_right hBpos (Nat.le_max_right _ _))
      have hBe1 : B ≤ B ^ e := by
        calc B = B ^ 1 := (Nat.pow_one B).symm
          _ ≤ B ^ e := Nat.pow_le_pow_right hBpos (Nat.le_max_left _ _)
      have hBe2 : 2 ≤ B ^ e := Nat.le_trans hB hBe1
      have hmono : witBound (updateEnv (fun _ => B) x (b.evalLen (fun _ => B) (fun _ => B)))
          (fun _ => B) ψ ≤ witBound (fun _ => B ^ e) (fun _ => B ^ e) ψ :=
        witBound_mono ψ (fun y => by
          by_cases hy : y = x <;> simp [updateEnv, hy, hb, hBe1]) (fun _ => hBe1)
      have hsub := Nat.le_trans hmono (hψ (B ^ e) hBe2)
      rw [← Nat.pow_mul] at hsub
      have hb1 : b.evalLen (fun _ => B) (fun _ => B) + 1 ≤ 2 * B ^ e := by
        have h1 : 1 ≤ B ^ e := Nat.one_le_pow _ _ hBpos
        omega
      have hp1 : 1 ≤ B ^ (e + e * k) := Nat.one_le_pow _ _ hBpos
      have hmul_p : B ^ e * B ^ (e * k) = B ^ (e + e * k) := (Nat.pow_add B e (e * k)).symm
      have hBe_le : B ^ e ≤ B ^ (e + e * k) := Nat.pow_le_pow_right hBpos (Nat.le_add_right _ _)
      have hsub2 : 2 * witBound (updateEnv (fun _ => B) x (b.evalLen (fun _ => B) (fun _ => B)))
          (fun _ => B) ψ + 2 ≤ 2 * (c * B ^ (e * k)) + 2 := by omega
      have hmul_bnd := Nat.mul_le_mul hb1 hsub2
      calc (b.evalLen (fun _ => B) (fun _ => B) + 1) *
            (2 * witBound (updateEnv (fun _ => B) x (b.evalLen (fun _ => B) (fun _ => B))) (fun _ => B) ψ + 2) + 2
          ≤ (2 * B ^ e) * (2 * (c * B ^ (e * k)) + 2) + 2 := Nat.add_le_add_right hmul_bnd 2
        _ = 4 * c * (B ^ e * B ^ (e * k)) + 4 * B ^ e + 2 := by ring
        _ ≤ 4 * c * B ^ (e + e * k) + 4 * B ^ (e + e * k) + 2 * B ^ (e + e * k) := by
            rw [hmul_p]; omega
        _ = (4 * c + 6) * B ^ (e + e * k) := by ring
        _ ≤ (4 * c + 8) * B ^ (e + e * k) := Nat.mul_le_mul_right _ (by omega)

/-- Every witness accepted by `checkWit` for environment word `u` has word length bounded by a
fixed polynomial in `u.length + 1`. -/
theorem checkWit_poly_len (lvl : Nat) (φ : SOFormula) :
    ∃ c k : Nat, ∀ (u : Word) (pol : Bool) (w : Word),
      checkWit lvl pol (numEnvOf u) (strEnvOf u) φ w = true →
      w.length ≤ c * (u.length + 1) ^ k := by
  obtain ⟨c₀, k, hpoly⟩ := witBound_poly_len φ
  refine ⟨c₀ * 2 ^ k, k, fun u pol w hc => ?_⟩
  let B := u.length + 2
  have hlen := checkWit_len_le lvl φ pol (numEnvOf u) (strEnvOf u) w hc
  have hmono : witBound (numEnvOf u) (fun Y => (strEnvOf u Y).length) φ ≤
      witBound (fun _ => B) (fun _ => B) φ :=
    witBound_mono φ
      (fun y => Nat.le_trans (numEnvOf_le u y) (by omega))
      (fun Y => Nat.le_trans (strEnvOf_len_le u Y) (by omega))
  have hB := Nat.le_trans (Nat.le_trans hlen hmono) (hpoly B (by omega))
  have hB2 : B ^ k ≤ 2 ^ k * (u.length + 1) ^ k := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) k
  calc w.length ≤ c₀ * B ^ k := hB
    _ ≤ c₀ * (2 ^ k * (u.length + 1) ^ k) := Nat.mul_le_mul_left c₀ hB2
    _ = c₀ * 2 ^ k * (u.length + 1) ^ k := by ring

/-- Iterative loop step for computing `checkWitVec` on encoded `(u, w)` inputs. -/
private def checkWitVecStep (lvl : Nat) (pol : Bool) (φ : SOFormula) (x : Nat)
    (p : Word) (t : Nat) (s : Word) : Word :=
  let u := fstWord p
  let ok := (fstWord s).headD false
  let curW := sndWord s
  let u' := updNumEnv x (List.replicate t true) u
  let ok' := ok && decide (curW = pairWord (fstWord curW) (sndWord curW)) &&
    checkWit lvl pol (numEnvOf u') (strEnvOf u') φ (fstWord curW)
  let out := pairWord [ok'] (sndWord curW)
  if out.length ≤ (sndWord p).length + 3 then out else s

private theorem checkWitVecStep_eq (lvl : Nat) (pol : Bool) (φ : SOFormula) (x : Nat)
    (p : Word) (idx rem : Nat) :
    ∀ (ok : Bool) (curW : Word), curW.length ≤ (sndWord p).length →
      let res := (List.range rem).foldl (fun s k =>
        checkWitVecStep lvl pol φ x p (idx + k) s) (pairWord [ok] curW)
      ((fstWord res).headD false && decide (sndWord res = [])) =
        (ok && checkWitVec lvl pol φ x (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) idx rem curW) := by
  induction rem generalizing idx with
  | zero =>
      intro ok curW _
      simp only [List.range_zero, List.foldl_nil, fstWord_pairWord, sndWord_pairWord,
        List.headD_cons]
      rw [checkWitVec.eq_def]
  | succ rem ih =>
      intro ok curW hle
      have hrange : ∀ n, List.range (n + 1) = [0] ++ (List.range n).map (· + 1) := by
        intro n
        induction n with
        | zero => rfl
        | succ m ihm =>
            calc List.range (m + 2) = List.range (m + 1) ++ [m + 1] := List.range_succ
              _ = ([0] ++ (List.range m).map (· + 1)) ++ [m + 1] := by rw [ihm]
              _ = [0] ++ ((List.range m).map (· + 1) ++ [m + 1]) := by rw [List.append_assoc]
              _ = [0] ++ ((List.range m ++ [m]).map (· + 1)) := by simp [List.map_append]
              _ = [0] ++ (List.range (m + 1)).map (· + 1) := by rw [← List.range_succ]
      rw [hrange rem, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
      have hstep0 :
          checkWitVecStep lvl pol φ x p (idx + 0) (pairWord [ok] curW) =
          pairWord [ok && decide (curW = pairWord (fstWord curW) (sndWord curW)) &&
            checkWit lvl pol (updateEnv (numEnvOf (fstWord p)) x idx)
              (strEnvOf (fstWord p)) φ (fstWord curW)] (sndWord curW) := by
        dsimp only [checkWitVecStep]
        rw [fstWord_pairWord, sndWord_pairWord, List.headD_cons, Nat.add_zero]
        simp only [numEnvOf_updNumEnv, strEnvOf_updNumEnv, List.length_replicate]
        exact ite_eq_left_iff.mpr fun hnot => absurd (by
          rw [pairWord_length]
          have hs := sndWord_length_le curW
          simp only [List.length_singleton]
          omega) hnot
      rw [hstep0]
      have hcongr (initW : Word) : (List.range rem).foldl (fun s k =>
          checkWitVecStep lvl pol φ x p (idx + (k + 1)) s) initW =
          (List.range rem).foldl (fun s k =>
            checkWitVecStep lvl pol φ x p ((idx + 1) + k) s) initW := by
        congr 1; funext s k; rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hcongr _]
      have ih_res := ih (idx + 1)
        (ok && decide (curW = pairWord (fstWord curW) (sndWord curW)) &&
          checkWit lvl pol (updateEnv (numEnvOf (fstWord p)) x idx)
            (strEnvOf (fstWord p)) φ (fstWord curW))
        (sndWord curW) (Nat.le_trans (sndWord_length_le curW) hle)
      dsimp only at ih_res ⊢
      rw [ih_res]
      conv_rhs => rw [checkWitVec.eq_def]
      simp only [Bool.and_assoc]

/-- Shared `CorePolyTimeFn` computing unary `numEnvOf (fstWord p) y`. -/
private theorem core_fstNumEnv (y : Nat) :
    CorePolyTimeFn (fun p => List.replicate (numEnvOf (fstWord p) y) true) :=
  core_comp (g := fun u => List.replicate (numEnvOf u y) true) (f := fstWord)
    (core_numEnvOf y) core_fst

/-- Shared `CorePolyTimeFn` computing `strEnvOf (fstWord p) Y`. -/
private theorem core_fstStrEnv (Y : Nat) :
    CorePolyTimeFn (fun p => strEnvOf (fstWord p) Y) :=
  core_comp (g := fun u => strEnvOf u Y) (f := fstWord)
    (core_strEnvOf Y) core_fst

/-- Shared `InBM_FP_SigmaP` combinator extracting `headD false` of a computable word. -/
private theorem inBM_FP_SigmaP_headBool {lvl : Nat} {f : Word → Word}
    (hf : InBM_FP_SigmaP lvl f) :
    InBM_FP_SigmaP lvl (fun x => [(f x).headD false]) :=
  (inBM_FP_SigmaP_comp (g := fun w => [w.headD false]) (f := f)
    (corePolyTimeFn_to_inBM_FP_SigmaP (core_headBool core_id)) hf).of_eq fun _ => rfl

/-- Shared `InBM_FP_SigmaP` transducer for `checkWitVec` on encoded `(u, w)` inputs. -/
private theorem checkWitVec_inBM_FP_SigmaP {lvl : Nat} {pol : Bool} {ψ : SOFormula} (x : Nat)
    (b : NumTerm)
    (ih : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pol (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) ψ (sndWord p)])) :
    InBM_FP_SigmaP lvl (fun p =>
      [checkWitVec lvl pol ψ x (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) 0
        (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) (sndWord p)]) := by
  have hbCore : CorePolyTimeFn (fun p =>
      List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval b core_fstNumEnv core_fstStrEnv
  obtain ⟨cb, kb, hkb⟩ := inBM_FP_SigmaP_poly_len (lvl := 0) (corePolyTimeFn_to_inBM_FP_SigmaP hbCore)
  simp only [List.length_replicate] at hkb
  let init : Word → Word := fun p => pairWord [true] (sndWord p)
  have hinit : InBM_FP_SigmaP lvl init :=
    inBM_FP_SigmaP_pair (inBM_FP_SigmaP_const [true]) (inBM_FP_SigmaP_snd inBM_FP_SigmaP_id)
  have hinitLen : ∀ p : Word, (init p).length ≤ 3 * (p.length + 1) ^ 1 := fun p => by
    dsimp only [init]; rw [pairWord_length]
    have hs := sndWord_length_le p
    simp only [List.length_singleton, Nat.pow_one]
    omega
  have hstep : InBM_FP_SigmaP lvl (fun q =>
      checkWitVecStep lvl pol ψ x (fstWord (fstWord q)) (sndWord (fstWord q)).length (sndWord q)) := by
    have hsFn : InBM_FP_SigmaP lvl sndWord :=
      inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl))
    have hu' : InBM_FP_SigmaP lvl (fun q =>
        updNumEnv x (List.replicate (sndWord (fstWord q)).length true) (fstWord (fstWord (fstWord q)))) :=
      corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_updNumEnv x
        (core_toUnary (core_snd_of core_fst)) (core_fst_of (core_fst_of core_fst)))
    have hcurW : InBM_FP_SigmaP lvl (fun q => sndWord (sndWord q)) :=
      inBM_FP_SigmaP_snd (lvl := lvl) hsFn
    have hok : InBM_FP_SigmaP lvl (fun q => [(fstWord (sndWord q)).headD false]) :=
      inBM_FP_SigmaP_headBool (inBM_FP_SigmaP_fst (lvl := lvl) hsFn)
    have hpairW : InBM_FP_SigmaP lvl (fun q =>
        [decide (sndWord (sndWord q) = pairWord (fstWord (sndWord (sndWord q)))
          (sndWord (sndWord (sndWord q))))]) :=
      inBM_FP_SigmaP_wordEq hcurW
        (inBM_FP_SigmaP_pair (inBM_FP_SigmaP_fst hcurW) (inBM_FP_SigmaP_snd hcurW))
    have hsub : InBM_FP_SigmaP lvl (fun q =>
        [checkWit lvl pol
          (numEnvOf (updNumEnv x (List.replicate (sndWord (fstWord q)).length true)
            (fstWord (fstWord (fstWord q)))))
          (strEnvOf (updNumEnv x (List.replicate (sndWord (fstWord q)).length true)
            (fstWord (fstWord (fstWord q)))))
          ψ (fstWord (sndWord (sndWord q)))]) :=
      (inBM_FP_SigmaP_comp ih
        (inBM_FP_SigmaP_pair hu' (inBM_FP_SigmaP_fst hcurW))).of_eq fun q => by simp
    have hok' := inBM_FP_SigmaP_andBool (inBM_FP_SigmaP_andBool hok hpairW) hsub
    have hout := inBM_FP_SigmaP_pair hok' (inBM_FP_SigmaP_snd hcurW)
    have hcond : InBM_FP_SigmaP lvl (fun q =>
        [decide ((pairWord [((fstWord (sndWord q)).headD false &&
            decide (sndWord (sndWord q) = pairWord (fstWord (sndWord (sndWord q)))
              (sndWord (sndWord (sndWord q)))) &&
            checkWit lvl pol
              (numEnvOf (updNumEnv x (List.replicate (sndWord (fstWord q)).length true)
                (fstWord (fstWord (fstWord q)))))
              (strEnvOf (updNumEnv x (List.replicate (sndWord (fstWord q)).length true)
                (fstWord (fstWord (fstWord q)))))
              ψ (fstWord (sndWord (sndWord q))))]
            (sndWord (sndWord (sndWord q)))).length ≤
          (sndWord (fstWord (fstWord q))).length + 3)]) :=
      (inBM_FP_SigmaP_lenLe hout
        (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl)
          (core_append (core_snd_of (core_fst_of core_fst))
            (core_const [false, false, false])))).of_eq fun q => by
        simp [List.length_append]
    exact (inBM_FP_SigmaP_ite hcond hout hsFn).of_eq fun q => by
      dsimp only [checkWitVecStep]
      simp only [decide_eq_true_eq]
  have hloop := inBM_FP_SigmaP_loop cb kb 3 1 hbCore hkb hinit hinitLen hstep
    (fun p t s _ hs => by
      dsimp only [checkWitVecStep]
      split_ifs with hlen
      · have hsn := sndWord_length_le p
        simp only [Nat.pow_one] at hs ⊢
        omega
      · exact hs)
  have hres := inBM_FP_SigmaP_andBool
    (inBM_FP_SigmaP_headBool (inBM_FP_SigmaP_fst hloop))
    (inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd hloop) (inBM_FP_SigmaP_const []))
  exact hres.of_eq fun p => by
    have hchk := checkWitVecStep_eq lvl pol ψ x p 0
      (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true (sndWord p) le_rfl
    simp only [Nat.zero_add, Bool.true_and] at hchk
    exact congrArg (fun z => [z]) hchk

/-- Shared `InBM_FP_SigmaP` transducer for single bounded numeric existential witness checking. -/
private theorem checkWitNumChoice_inBM_FP_SigmaP {lvl : Nat} {pol : Bool} {ψ : SOFormula} (x : Nat)
    (b : NumTerm)
    (ih : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pol (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) ψ (sndWord p)])) :
    InBM_FP_SigmaP lvl (fun p =>
      [let m := (fstWord (sndWord p)).length
       decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p))) &&
       decide (fstWord (sndWord p) = List.replicate m true) &&
       decide (m < b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) &&
       checkWit lvl pol (updateEnv (numEnvOf (fstWord p)) x m) (strEnvOf (fstWord p)) ψ
         (sndWord (sndWord p))]) := by
  have hbCore : CorePolyTimeFn (fun p =>
      List.replicate (b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval b core_fstNumEnv core_fstStrEnv
  have hpa : InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p)))]) :=
    inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair (core_fst_of core_snd) (core_snd_of core_snd)))
  have hun : InBM_FP_SigmaP lvl (fun p =>
      [decide (fstWord (sndWord p) = List.replicate (fstWord (sndWord p)).length true)]) :=
    inBM_FP_SigmaP_wordEq
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_fst_of core_snd))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_toUnary (core_fst_of core_snd)))
  have hlt : InBM_FP_SigmaP lvl (fun p =>
      [decide ((fstWord (sndWord p)).length < b.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))]) :=
    (inBM_FP_SigmaP_lenLt
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_fst_of core_snd))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) hbCore)).of_eq fun p => by simp
  have hsub : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pol (updateEnv (numEnvOf (fstWord p)) x (fstWord (sndWord p)).length)
        (strEnvOf (fstWord p)) ψ (sndWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp ih
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl)
        (core_pair (core_updNumEnv x (core_fst_of core_snd) core_fst)
          (core_snd_of core_snd)))).of_eq fun p => by
      simp
  exact (inBM_FP_SigmaP_andBool (inBM_FP_SigmaP_andBool (inBM_FP_SigmaP_andBool hpa hun) hlt) hsub).of_eq
    fun p => rfl

/-- Shared `InBM_FP_SigmaP` transducer for bounded string existential/universal witness checking. -/
private theorem checkWitStr_inBM_FP_SigmaP {lvl : Nat} {pol : Bool} {ψ : SOFormula} (Y : Nat)
    (t : NumTerm)
    (ih : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pol (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) ψ (sndWord p)])) :
    InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p))) &&
       decide ((fstWord (sndWord p)).length = t.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) &&
       checkWit lvl pol (numEnvOf (fstWord p))
         (updateEnv (strEnvOf (fstWord p)) Y (fstWord (sndWord p))) ψ (sndWord (sndWord p))]) := by
  have htCore : CorePolyTimeFn (fun p =>
      List.replicate (t.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p))) true) :=
    core_numTerm_eval t core_fstNumEnv core_fstStrEnv
  have hpa : InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p)))]) :=
    inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair (core_fst_of core_snd) (core_snd_of core_snd)))
  have hlen : InBM_FP_SigmaP lvl (fun p =>
      [decide ((fstWord (sndWord p)).length = t.eval (numEnvOf (fstWord p)) (strEnvOf (fstWord p)))]) :=
    (inBM_FP_SigmaP_lenEq
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_fst_of core_snd))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) htCore)).of_eq fun p => by simp
  have hsub : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pol (numEnvOf (fstWord p))
        (updateEnv (strEnvOf (fstWord p)) Y (fstWord (sndWord p))) ψ (sndWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp ih
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl)
        (core_pair (core_updStrEnv Y (core_fst_of core_snd) core_fst)
          (core_snd_of core_snd)))).of_eq fun p => by
      simp
  exact (inBM_FP_SigmaP_andBool (inBM_FP_SigmaP_andBool hpa hlen) hsub).of_eq fun p => rfl

/-- Shared `InBM_FP_SigmaP` transducer for base `IsSigmaOrPiB lvl φ = true` formulas in `checkWit`. -/
private theorem checkWitLow_inBM_FP_SigmaP {lvl : Nat} {φ : SOFormula}
    (hlow : IsSigmaOrPiB lvl φ = true) (pol : Bool) :
    InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = []) &&
       (if pol then evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ
        else !(evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ))]) := by
  have hev : InBM_FP_SigmaP lvl (fun p =>
      [evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ]) :=
    inBM_FP_SigmaP_of_sigmaOrPi_eval φ hlow core_fstNumEnv core_fstStrEnv
  have hpol : InBM_FP_SigmaP lvl (fun p =>
      [if pol then evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ
       else !(evalSOBool (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ)]) := by
    cases pol
    · exact inBM_FP_SigmaP_notBool hev
    · exact hev
  exact inBM_FP_SigmaP_andBool
    (inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd inBM_FP_SigmaP_id) (inBM_FP_SigmaP_const []))
    hpol

/-- Shared `InBM_FP_SigmaP` transducer for conjunctive two-subformula witness checking in `checkWit`. -/
private theorem checkWitConj_inBM_FP_SigmaP {lvl : Nat} {pa pb : Bool} {a b : SOFormula}
    (iha : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (sndWord p)]))
    (ihb : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord p)])) :
    InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p))) &&
       checkWit lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (fstWord (sndWord p)) &&
       checkWit lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord (sndWord p))]) := by
  have hpa : InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord (fstWord (sndWord p)) (sndWord (sndWord p)))]) :=
    inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair (core_fst_of core_snd) (core_snd_of core_snd)))
  have ha : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (fstWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp iha
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair core_fst (core_fst_of core_snd)))).of_eq
      fun p => by simp
  have hb : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp ihb
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair core_fst (core_snd_of core_snd)))).of_eq
      fun p => by simp
  exact (inBM_FP_SigmaP_andBool (inBM_FP_SigmaP_andBool hpa ha) hb).of_eq fun p => rfl

/-- Shared `InBM_FP_SigmaP` transducer for tagged disjunctive witness checking in `checkWit`. -/
private theorem checkWitDisj_inBM_FP_SigmaP {lvl : Nat} {pa pb : Bool} {a b : SOFormula}
    (iha : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (sndWord p)]))
    (ihb : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord p)])) :
    InBM_FP_SigmaP lvl (fun p =>
      [(decide (sndWord p = pairWord [false] (sndWord (sndWord p))) &&
          checkWit lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (sndWord (sndWord p))) ||
       (decide (sndWord p = pairWord [true] (sndWord (sndWord p))) &&
          checkWit lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord (sndWord p)))]) := by
  have ht0 : InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord [false] (sndWord (sndWord p)))]) :=
    inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair (core_const [false]) (core_snd_of core_snd)))
  have ht1 : InBM_FP_SigmaP lvl (fun p =>
      [decide (sndWord p = pairWord [true] (sndWord (sndWord p)))]) :=
    inBM_FP_SigmaP_wordEq (inBM_FP_SigmaP_snd (lvl := lvl) (inBM_FP_SigmaP_id (lvl := lvl)))
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair (core_const [true]) (core_snd_of core_snd)))
  have ha : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pa (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) a (sndWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp iha
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair core_fst (core_snd_of core_snd)))).of_eq
      fun p => by simp
  have hb : InBM_FP_SigmaP lvl (fun p =>
      [checkWit lvl pb (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) b (sndWord (sndWord p))]) :=
    (inBM_FP_SigmaP_comp ihb
      (corePolyTimeFn_to_inBM_FP_SigmaP (lvl := lvl) (core_pair core_fst (core_snd_of core_snd)))).of_eq
      fun p => by simp
  exact (inBM_FP_SigmaP_orBool (inBM_FP_SigmaP_andBool ht0 ha)
    (inBM_FP_SigmaP_andBool ht1 hb)).of_eq fun p => rfl

/-- Evaluating `checkWit lvl pol` on an encoded `(u, w)` pair lies in `InBM_FP_SigmaP lvl`. -/
theorem checkWit_inBM_FP_SigmaP (lvl : Nat) (φ : SOFormula) :
    ∀ (pol : Bool),
      InBM_FP_SigmaP lvl (fun p => [checkWit lvl pol (numEnvOf (fstWord p)) (strEnvOf (fstWord p)) φ
        (sndWord p)]) := by
  induction φ with
  | s0 φ₀ =>
      intro pol
      exact (checkWitLow_inBM_FP_SigmaP (by simp [IsSigmaOrPiB] : IsSigmaOrPiB lvl (.s0 φ₀) = true)
        pol).of_eq fun p => by conv_rhs => rw [checkWit.eq_def]; simp [IsSigmaOrPiB]
  | neg ψ ih =>
      intro pol
      by_cases hlow : IsSigmaOrPiB lvl (.neg ψ) = true
      · exact (checkWitLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWit.eq_def]; simp [hlow]
      · exact (ih (!pol)).of_eq fun p => by conv_rhs => rw [checkWit.eq_def]; simp [hlow]
  | and a b iha ihb =>
      intro pol
      by_cases hlow : IsSigmaOrPiB lvl (.and a b) = true
      · exact (checkWitLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWit.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitDisj_inBM_FP_SigmaP (iha false) (ihb false)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
        · exact (checkWitConj_inBM_FP_SigmaP (iha true) (ihb true)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
  | or a b iha ihb =>
      intro pol
      by_cases hlow : IsSigmaOrPiB lvl (.or a b) = true
      · exact (checkWitLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWit.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitConj_inBM_FP_SigmaP (iha false) (ihb false)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
        · exact (checkWitDisj_inBM_FP_SigmaP (iha true) (ihb true)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
  | imp a b iha ihb =>
      intro pol
      by_cases hlow : IsSigmaOrPiB lvl (.imp a b) = true
      · exact (checkWitLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWit.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitConj_inBM_FP_SigmaP (iha true) (ihb false)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
        · exact (checkWitDisj_inBM_FP_SigmaP (iha false) (ihb true)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
  | bAll x b ψ ih =>
      intro pol
      by_cases hlow : IsSigmaOrPiB lvl (.bAll x b ψ) = true
      · exact (checkWitLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWit.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitNumChoice_inBM_FP_SigmaP x b (ih false)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
        · exact (checkWitVec_inBM_FP_SigmaP x b (ih true)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
  | bEx x b ψ ih =>
      intro pol
      by_cases hlow : IsSigmaOrPiB lvl (.bEx x b ψ) = true
      · exact (checkWitLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWit.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitVec_inBM_FP_SigmaP x b (ih false)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
        · exact (checkWitNumChoice_inBM_FP_SigmaP x b (ih true)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
  | exStr Y t ψ ih =>
      intro pol
      by_cases hlow : IsSigmaOrPiB lvl (.exStr Y t ψ) = true
      · exact (checkWitLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWit.eq_def]; simp [hlow]
      · cases pol
        · exact (inBM_FP_SigmaP_const [false]).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
        · exact (checkWitStr_inBM_FP_SigmaP Y t (ih true)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
  | allStr Y t ψ ih =>
      intro pol
      by_cases hlow : IsSigmaOrPiB lvl (.allStr Y t ψ) = true
      · exact (checkWitLow_inBM_FP_SigmaP hlow pol).of_eq fun p => by
          conv_rhs => rw [checkWit.eq_def]; simp [hlow]
      · cases pol
        · exact (checkWitStr_inBM_FP_SigmaP Y t (ih false)).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]
        · exact (inBM_FP_SigmaP_const [false]).of_eq fun p => by
            conv_rhs => rw [checkWit.eq_def]; simp [hlow]