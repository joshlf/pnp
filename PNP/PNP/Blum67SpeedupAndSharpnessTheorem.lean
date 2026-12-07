/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Blum67CompressionTheoremCore

/-!
# Blum (`1967`) Speed-Up Theorem & Sharpness Counterexamples

Formalization of Manuel Blum's **Speed-Up Theorem** (Theorem 5 of Manuel Blum,
*"A Machine-Independent Theory of the Complexity of Recursive Functions"*, *Journal of the ACM*
14(2):322–336, April 1967, `doi:10.1145/321386.321395`), together with sharpness counterexamples
and kernel-checked concrete witnesses over `evalnStepMeasure`.

## Main Contents

1. **Finite-Table Patching & Overhead Absorption (`patchEval`, `patchCode`, `patchOverhead`):**
   - Given any program `e` and finite prefix table `tbl : List ℕ`, `patchCode` produces a program
     that outputs `tbl[x]` for `x < tbl.length` and delegates to `phi e x` for `x ≥ tbl.length`.
   - `patchOverhead M ePatch hePatch x y` is a single total computable function (monotone in `y`)
     bounding `M.step (patchCode ePatch e tbl) x` in terms of `(x, M.step e x)` for all
     `x ≥ Nat.pair e (encode tbl)`.
2. **Kleene Fixed-Point Pseudo-Speedup Construction (`maxStepMatching`, `speedupFind`,
   `speedupRun`, `speedupBody`):**
   - Via Kleene's Second Recursion Theorem (`kleene_rec_theorem`), constructs a single fixed
     program `p` whose curried slices `σ(p, c)` (for `c = ⟨m, ⟨x₀, encode C₀⟩⟩`) terminate on
     every input (proved by strong downward induction on `m` from `x` down to `0`).
   - For every program `i` computing `f`, choosing `m = i + 1`, the stabilization stage `x₀` after
     which no index `≤ i` is cancelled, and `C₀` the cancelled list at `x₀` produces a slice
     `σ(p, c_*)` agreeing with `f` on all `x ≥ x₀` and running faster than `i` by the inflated
     factor `R'(x, ·)` for all sufficiently large `x`.
3. **Flagship Theorem 2 (`blum67_speedup_theorem`):**
   - For every Blum complexity measure `M` and every total computable speedup function
     `r : ℕ × ℕ → ℕ`, there exists a total computable `0/1`-valued function `f : ℕ → ℕ` such that
     for EVERY program `i` computing `f`, there exists a program `j` computing the exact same
     function `f` satisfying `r (x, Φ_j(x)) < Φ_i(x)` for all sufficiently large `x`.
   - Immediate corollary (`blum67_no_optimal_algorithm`): `f` admits no optimal algorithm in `M`.
4. **Flagship Theorem 3 (Sharpness Counterexamples & Kernel-Checked Witnesses):**
   - **Optimality of constant functions:** `Nat.Partrec.Code.zero` (and `Code.succ`) achieves the
     global minimum step count `x + 1` in `evalnStepMeasure` on every input `x`, so Speed-Up
     genuinely fails for constant/trivial functions (`evalnStep_zero_no_speedup`).
   - **Irreducibility of the almost-everywhere quantifier (`ae_quantifier_necessary`):** in EVERY
     Blum measure `M` and for EVERY computable function `f`, there exists a program `i` computing
     `f` whose step count at any chosen input `x₀` cannot be strictly improved by any program `j`
     computing `f`; hence `∃ N, ∀ x ≥ N` cannot be strengthened to `∀ x`.
   - **Concrete `rfl`/`decide` witnesses:** exact `evalnStepCheck` step counts on `Code.zero`,
     `Code.succ`, `Code.comp Code.succ Code.succ`, and `Code.pair Code.zero Code.succ` at
     `x = 0, 1, 2, 3`, plus kernel-checked finite prefixes (`x = 0, 1, 2, 3`) of Blum's real
     cancellation sequence `diagChosen` / `diagCancelList` over `evalnStepMeasure`.
-/

namespace PNP.Blum67

open Encodable Denumerable

/-! ## Section 1: Generic Partial Conditional & Finite-Table Patching -/

/-- General partial-computable conditional for any `Primcodable` codomain `σ`, evaluating only
the selected branch. -/
theorem partrec_ite_gen {α σ : Type*} [Primcodable α] [Primcodable σ]
    {b : α → Bool} {f g : α →. σ}
    (hb : Computable b) (hf : Partrec f) (hg : Partrec g) :
    Partrec (fun a => if b a then f a else g a) := by
  have hf' : Partrec (fun a => (f a).map encode) := Partrec.map_encode_iff.mpr hf
  have hg' : Partrec (fun a => (g a).map encode) := Partrec.map_encode_iff.mpr hg
  have hite : Partrec (fun a => if b a then (f a).map encode else (g a).map encode) :=
    partrec_ite hb hf' hg'
  refine Partrec.map_encode_iff.mp (hite.of_eq fun a => ?_)
  cases b a <;> rfl

/-- Universal evaluator for finite-table patching: given `arg = Nat.pair (Nat.pair e encTbl) x`,
returns `tbl[x]` when `x < tbl.length` (where `tbl = (decode (List ℕ) encTbl).getD []`), and
delegates to `phi e x` otherwise. -/
def patchEval (arg : ℕ) : Part ℕ :=
  let pairCode := arg.unpair.1
  let x := arg.unpair.2
  let e := pairCode.unpair.1
  let tbl := (decode (α := List ℕ) pairCode.unpair.2).getD []
  if (tbl[x]?).isSome then
    Part.some (tbl[x]?.getD 0)
  else
    phi e x

/-- `patchEval` is partial computable (`Partrec`). -/
theorem patchEval_partrec : Partrec patchEval := by
  have hpair : Computable (fun arg : ℕ => arg.unpair.1) :=
    (Primrec.fst.comp Primrec.unpair).to_comp
  have hx : Computable (fun arg : ℕ => arg.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).to_comp
  have he : Computable (fun arg : ℕ => arg.unpair.1.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
  have henc : Computable (fun arg : ℕ => arg.unpair.1.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).to_comp
  have htbl : Computable (fun arg : ℕ => (decode (α := List ℕ) arg.unpair.1.unpair.2).getD []) :=
    Computable.option_getD (Computable.decode.comp henc) (Computable.const ([] : List ℕ))
  have hget : Computable (fun arg : ℕ =>
      ((decode (α := List ℕ) arg.unpair.1.unpair.2).getD [])[arg.unpair.2]?) :=
    (Primrec.list_getElem?.to_comp.comp htbl hx).of_eq fun _ => rfl
  have hcond : Computable (fun arg : ℕ =>
      (((decode (α := List ℕ) arg.unpair.1.unpair.2).getD [])[arg.unpair.2]?).isSome) :=
    (Primrec.option_isSome.to_comp.comp hget).of_eq fun _ => rfl
  have hval : Computable (fun arg : ℕ =>
      (((decode (α := List ℕ) arg.unpair.1.unpair.2).getD [])[arg.unpair.2]?).getD 0) :=
    Computable.option_getD hget (Computable.const 0)
  have hphi : Partrec (fun arg : ℕ => phi arg.unpair.1.unpair.1 arg.unpair.2) :=
    phi_partrec₂.comp he hx
  exact (partrec_ite hcond hval.partrec hphi).of_eq fun _ => rfl

/-- Program index obtained by patching `e` with finite prefix table `tbl`. -/
def patchCode (ePatch e : ℕ) (tbl : List ℕ) : ℕ :=
  smnCode ePatch (Nat.pair e (encode tbl))

/-- On inputs `x < tbl.length`, `patchCode` outputs `tbl[x]`. -/
theorem phi_patchCode_lt {ePatch : ℕ} (hePatch : phi ePatch = patchEval)
    (e : ℕ) (tbl : List ℕ) {x : ℕ} (hx : x < tbl.length) :
    phi (patchCode ePatch e tbl) x = Part.some tbl[x] := by
  rw [patchCode, phi_smnCode, hePatch]
  simp [patchEval, List.getElem?_eq_getElem hx]

/-- On inputs `x ≥ tbl.length`, `patchCode` agrees identically with `phi e x`. -/
theorem phi_patchCode_ge {ePatch : ℕ} (hePatch : phi ePatch = patchEval)
    (e : ℕ) (tbl : List ℕ) {x : ℕ} (hx : tbl.length ≤ x) :
    phi (patchCode ePatch e tbl) x = phi e x := by
  rw [patchCode, phi_smnCode, hePatch]
  simp [patchEval, List.getElem?_eq_none hx]

section PatchOverhead

variable (M : BlumMeasure) (ePatch : ℕ)

/-- Whenever `M.stepLeBool pairCode.unpair.1 x y = true`, the patched program
`smnCode ePatch pairCode` terminates on `x`. -/
theorem patch_dom_of_stepLeBool (hePatch : phi ePatch = patchEval) {pairCode x y : ℕ}
    (h : M.stepLeBool pairCode.unpair.1 x y = true) :
    (M.step (smnCode ePatch pairCode) x).Dom := by
  apply (M.dom_iff (smnCode ePatch pairCode) x).mp
  rw [phi_smnCode, hePatch]
  unfold patchEval
  simp only [Nat.unpair_pair]
  split_ifs
  · exact Part.some_dom _
  · exact M.phi_dom_of_stepLeBool h

/-- Step count of the patched program `smnCode ePatch pairCode` on input `x` when
`M.stepLeBool pairCode.unpair.1 x y = true`, and `0` otherwise. -/
noncomputable def patchStepFor (hePatch : phi ePatch = patchEval) (pairCode x y : ℕ) : ℕ :=
  if h : M.stepLeBool pairCode.unpair.1 x y = true then
    (M.step (smnCode ePatch pairCode) x).get (patch_dom_of_stepLeBool M ePatch hePatch h)
  else
    0

/-- `patchStepFor` is computable. -/
theorem patchStepFor_computable (hePatch : phi ePatch = patchEval) :
    Computable (fun p : (ℕ × ℕ) × ℕ => patchStepFor M ePatch hePatch p.1.1 p.1.2 p.2) := by
  have he : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.1.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hx : Computable (fun p : (ℕ × ℕ) × ℕ => p.1.2) :=
    (Primrec.snd.comp Primrec.fst).to_comp
  have hy : Computable (fun p : (ℕ × ℕ) × ℕ => p.2) :=
    Primrec.snd.to_comp
  have hcond : Computable (fun p : (ℕ × ℕ) × ℕ => M.stepLeBool p.1.1.unpair.1 p.1.2 p.2) :=
    M.stepLeBool_computable_comp he hx hy
  have hstep : Partrec (fun p : (ℕ × ℕ) × ℕ => M.step (smnCode ePatch p.1.1) p.1.2) :=
    M.step_partrec₂.comp
      (smnCode_primrec₂.to_comp.comp (Computable.const ePatch) (Primrec.fst.comp Primrec.fst).to_comp)
      hx
  have hpart : Partrec (fun p : (ℕ × ℕ) × ℕ =>
      if M.stepLeBool p.1.1.unpair.1 p.1.2 p.2 then
        M.step (smnCode ePatch p.1.1) p.1.2
      else
        Part.some 0) :=
    partrec_ite hcond hstep (Computable.const 0).partrec
  refine hpart.of_eq_tot fun ⟨⟨pairCode, x⟩, y⟩ => ?_
  dsimp only [patchStepFor]
  split_ifs with h
  · simp [Part.get_mem]
  · simp

/-- `patchStepFor` is monotone in `y`. -/
theorem patchStepFor_mono_y (hePatch : phi ePatch = patchEval) {pairCode x y₁ y₂ : ℕ}
    (hy : y₁ ≤ y₂) :
    patchStepFor M ePatch hePatch pairCode x y₁ ≤ patchStepFor M ePatch hePatch pairCode x y₂ := by
  unfold patchStepFor
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (M.stepLeBool_mono hy h1) h2
  · exact Nat.zero_le _
  · exact le_rfl

/-- Total computable patching overhead `H(x, y)` bounding the step count of `patchCode ePatch e tbl`
in terms of `(x, Φ_e(x))` for all `x ≥ Nat.pair e (encode tbl)`. -/
noncomputable def patchOverhead (hePatch : phi ePatch = patchEval) (x y : ℕ) : ℕ :=
  max y (maxBelow (fun (q : ℕ × ℕ) pairCode =>
    patchStepFor M ePatch hePatch pairCode q.1 q.2) (x, y) (x + 1))

/-- `patchOverhead` is computable (`Computable₂`). -/
theorem patchOverhead_computable (hePatch : phi ePatch = patchEval) :
    Computable₂ (patchOverhead M ePatch hePatch) := by
  have hp : Computable (fun r : (ℕ × ℕ) × ℕ => r.2) := Primrec.snd.to_comp
  have hx : Computable (fun r : (ℕ × ℕ) × ℕ => r.1.1) := (Primrec.fst.comp Primrec.fst).to_comp
  have hy : Computable (fun r : (ℕ × ℕ) × ℕ => r.1.2) := (Primrec.snd.comp Primrec.fst).to_comp
  have hinner : Computable₂ (fun (q : ℕ × ℕ) (pairCode : ℕ) =>
      patchStepFor M ePatch hePatch pairCode q.1 q.2) :=
    ((patchStepFor_computable M ePatch hePatch).comp ((hp.pair hx).pair hy)).of_eq fun _ => rfl
  have hn : Computable (fun q : ℕ × ℕ => q.1 + 1) :=
    Primrec.succ.to_comp.comp Primrec.fst.to_comp
  show Computable (fun q : ℕ × ℕ => patchOverhead M ePatch hePatch q.1 q.2)
  exact (computable₂_max.comp Primrec.snd.to_comp (computable_maxBelow hinner hn)).of_eq
    fun ⟨x, y⟩ => rfl

/-- `patchOverhead` is monotone in its second argument `y`. -/
theorem patchOverhead_mono_y (hePatch : phi ePatch = patchEval) {x y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) :
    patchOverhead M ePatch hePatch x y₁ ≤ patchOverhead M ePatch hePatch x y₂ := by
  unfold patchOverhead
  exact max_le_max hy (maxBelow_mono le_rfl fun _ _ => patchStepFor_mono_y M ePatch hePatch hy)

/-- For every `e`, `tbl`, and `x ≥ Nat.pair e (encode tbl)`, if `M.step e x = some t` then
`M.step (patchCode ePatch e tbl) x` converges to some `t' ≤ patchOverhead x t`. -/
theorem patchCode_step_le (hePatch : phi ePatch = patchEval) {e x t : ℕ} {tbl : List ℕ}
    (hx : Nat.pair e (encode tbl) ≤ x) (ht : M.step e x = Part.some t) :
    ∃ t', M.step (patchCode ePatch e tbl) x = Part.some t' ∧
      t' ≤ patchOverhead M ePatch hePatch x t := by
  let pairCode := Nat.pair e (encode tbl)
  have hle : M.stepLeBool pairCode.unpair.1 x t = true := by
    simp only [pairCode, Nat.unpair_pair]
    exact (M.stepLeBool_iff e x t).mpr ⟨t, le_rfl, ht⟩
  have hdom : (M.step (patchCode ePatch e tbl) x).Dom :=
    patch_dom_of_stepLeBool M ePatch hePatch hle
  rcases Part.dom_iff_mem.mp hdom with ⟨t', ht'⟩
  have hstep' : M.step (patchCode ePatch e tbl) x = Part.some t' := Part.eq_some_iff.mpr ht'
  refine ⟨t', hstep', ?_⟩
  have hsf : patchStepFor M ePatch hePatch pairCode x t = t' := by
    simp only [patchStepFor, hle, ↓reduceDIte]
    have hs : M.step (smnCode ePatch pairCode) x = Part.some t' := hstep'
    simp [hs]
  calc
    t' = patchStepFor M ePatch hePatch pairCode x t := hsf.symm
    _ ≤ maxBelow (fun (q : ℕ × ℕ) pc => patchStepFor M ePatch hePatch pc q.1 q.2) (x, t) (x + 1) :=
        le_maxBelow (fun (q : ℕ × ℕ) pc => patchStepFor M ePatch hePatch pc q.1 q.2) (x, t)
          (Nat.lt_succ_of_le hx)
    _ ≤ patchOverhead M ePatch hePatch x t := le_max_right _ _

end PatchOverhead

/-! ## Section 2: Kleene Fixed-Point Pseudo-Speedup Construction -/

section PseudoSpeedup

variable (M : BlumMeasure) (R : ℕ → ℕ → ℕ)

/-- Maximum of `M.step (smnCode p c') z` over all `c' < n` with `c'.unpair.1 = i + 1`. -/
def maxStepMatching (p i z : ℕ) : ℕ →. ℕ
  | 0 => Part.some 0
  | n + 1 =>
    (maxStepMatching p i z n).bind fun acc =>
      if n.unpair.1 = i + 1 then
        (M.step (smnCode p n) z).map (fun t => max acc t)
      else
        Part.some acc

/-- `maxStepMatching` is partial computable (`Partrec`). -/
theorem maxStepMatching_partrec :
    Partrec (fun q : ((ℕ × ℕ) × ℕ) × ℕ => maxStepMatching M q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  -- Parameter `a = (((p, i), z), n_max)`, recursion step takes `(a, (c', acc))`.
  have hp : Computable (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hi : Computable (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hz : Computable (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => r.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hc' : Computable (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => r.2.1) :=
    (Primrec.fst.comp Primrec.snd).to_comp
  have hacc : Computable (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => r.2.2) :=
    (Primrec.snd.comp Primrec.snd).to_comp
  have hcond : Computable (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
      decide (r.2.1.unpair.1 = r.1.1.1.2 + 1)) :=
    ((Primrec.eq (α := ℕ)).computablePred.decide.comp
      (((Primrec.fst.comp Primrec.unpair).to_comp.comp hc').pair
        (Primrec.succ.to_comp.comp hi))).of_eq fun _ => rfl
  have hsmn : Computable (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) => smnCode r.1.1.1.1 r.2.1) :=
    (smnCode_primrec₂.to_comp.comp hp hc').of_eq fun _ => rfl
  have hstep_m : Partrec (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
      M.step (smnCode r.1.1.1.1 r.2.1) r.1.1.2) :=
    M.step_partrec₂.comp hsmn hz
  have hmax : Computable₂ (fun (r : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ)) (t : ℕ) => max r.2.2 t) :=
    (computable₂_max.comp (hacc.comp Primrec.fst.to_comp) Primrec.snd.to_comp).of_eq fun _ => rfl
  have hbranch : Partrec (fun r : (((ℕ × ℕ) × ℕ) × ℕ) × (ℕ × ℕ) =>
      if decide (r.2.1.unpair.1 = r.1.1.1.2 + 1) then
        (M.step (smnCode r.1.1.1.1 r.2.1) r.1.1.2).map (fun t => max r.2.2 t)
      else
        Part.some r.2.2) :=
    partrec_ite hcond (hstep_m.map hmax) hacc.partrec
  refine (Partrec.nat_rec Primrec.snd.to_comp (Computable.const 0).partrec hbranch.to₂).of_eq
    fun ⟨⟨⟨p, i⟩, z⟩, n⟩ => ?_
  dsimp only
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [PFun.coe_val] at ih ⊢
    change (Nat.rec (motive := fun _ => Part ℕ) (Part.some 0) (fun y IH => IH.bind fun acc =>
        if decide (y.unpair.1 = i + 1) then (M.step (smnCode p y) z).map (fun t => max acc t)
        else Part.some acc) k).bind
      (fun acc =>
        if decide (k.unpair.1 = i + 1) then (M.step (smnCode p k) z).map (fun t => max acc t)
        else Part.some acc) =
      maxStepMatching M p i z (k + 1)
    rw [ih]
    simp only [maxStepMatching]
    congr 1
    funext acc
    by_cases h : k.unpair.1 = i + 1 <;> simp [h]

/-- Exact domain characterization for `maxStepMatching`. -/
theorem maxStepMatching_dom {p i z : ℕ} :
    ∀ {n : ℕ}, (∀ c' < n, c'.unpair.1 = i + 1 → (M.step (smnCode p c') z).Dom) →
      (maxStepMatching M p i z n).Dom
  | 0, _ => Part.some_dom 0
  | n + 1, h => by
    simp only [maxStepMatching]
    have hrec : (maxStepMatching M p i z n).Dom :=
      maxStepMatching_dom fun c' hc' heq => h c' (Nat.lt_succ_of_lt hc') heq
    refine Part.bind_dom.mpr ⟨hrec, ?_⟩
    split_ifs with heq
    · exact h n (Nat.lt_succ_self n) heq
    · exact Part.some_dom _

/-- Every matching index `c' < n` with `c'.unpair.1 = i + 1` has its step count bounded above by
the output of `maxStepMatching M p i z n`. -/
theorem le_of_mem_maxStepMatching {p i z : ℕ} :
    ∀ {n b c' t : ℕ}, b ∈ maxStepMatching M p i z n → c' < n → c'.unpair.1 = i + 1 →
      M.step (smnCode p c') z = Part.some t → t ≤ b
  | 0, _, _, _, _, hc', _, _ => absurd hc' (Nat.not_lt_zero _)
  | n + 1, b, c', t, hb, hc', heq, hstep => by
    simp only [maxStepMatching] at hb
    rcases Part.mem_bind_iff.mp hb with ⟨acc, hacc, hrest⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc' with hlt | rfl
    · have ih := le_of_mem_maxStepMatching hacc hlt heq hstep
      split_ifs at hrest with hn
      · rcases (Part.mem_map_iff _).mp hrest with ⟨tn, _, rfl⟩
        exact le_trans ih (le_max_left _ _)
      · have heq' : b = acc := Part.mem_some_iff.mp hrest
        omega
    · simp only [heq, ↓reduceIte] at hrest
      rcases (Part.mem_map_iff _).mp hrest with ⟨tn, htn, rfl⟩
      rw [hstep] at htn
      have hteq : tn = t := Part.mem_some_iff.mp htn
      subst hteq
      exact le_max_right _ _

/-- Search `k = 0, ..., n - 1` (representing `i = m + k`) for the least `i ∉ C` whose step count
at `z` is at most `R z (maxStepMatching M p i z (z + 1))`, returning `some (i, b)` where `b` is
that matched maximum step count. -/
def speedupFind (p m z : ℕ) (C : List ℕ) : ℕ →. Option (ℕ × ℕ)
  | 0 => Part.some none
  | k + 1 =>
    (speedupFind p m z C k).bind fun res =>
      match res with
      | some pair => Part.some (some pair)
      | none =>
        let i := m + k
        if C.elem i then
          Part.some none
        else
          (maxStepMatching M p i z (z + 1)).map fun b =>
            if M.stepLeBool i z (R z b) then some (i, b) else none

/-- `speedupFind` is partial computable (`Partrec`) when `R` is computable. -/
theorem speedupFind_partrec (hR : Computable₂ R) :
    Partrec (fun q : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ =>
      speedupFind M R q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  let A := (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ
  -- Step function takes `r : A × (ℕ × Option (ℕ × ℕ))`.
  have hp : Computable (fun r : A × (ℕ × Option (ℕ × ℕ)) => r.1.1.1.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to_comp
  have hm : Computable (fun r : A × (ℕ × Option (ℕ × ℕ)) => r.1.1.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to_comp
  have hz : Computable (fun r : A × (ℕ × Option (ℕ × ℕ)) => r.1.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hC : Computable (fun r : A × (ℕ × Option (ℕ × ℕ)) => r.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).to_comp
  have hk : Computable (fun r : A × (ℕ × Option (ℕ × ℕ)) => r.2.1) :=
    (Primrec.fst.comp Primrec.snd).to_comp
  have hres : Computable (fun r : A × (ℕ × Option (ℕ × ℕ)) => r.2.2) :=
    (Primrec.snd.comp Primrec.snd).to_comp
  have hi : Computable (fun r : A × (ℕ × Option (ℕ × ℕ)) => r.1.1.1.1.2 + r.2.1) :=
    (Primrec.nat_add.to_comp.comp hm hk).of_eq fun _ => rfl
  have hisSome : Computable (fun r : A × (ℕ × Option (ℕ × ℕ)) => r.2.2.isSome) :=
    (Primrec.option_isSome.to_comp.comp hres).of_eq fun _ => rfl
  have helem : Computable (fun r : A × (ℕ × Option (ℕ × ℕ)) => r.1.1.2.elem (r.1.1.1.1.2 + r.2.1)) :=
    (primrec₂_list_elem.to_comp.comp hC hi).of_eq fun _ => rfl
  have hmsm : Partrec (fun r : A × (ℕ × Option (ℕ × ℕ)) =>
      maxStepMatching M r.1.1.1.1.1 (r.1.1.1.1.2 + r.2.1) r.1.1.1.2 (r.1.1.1.2 + 1)) :=
    ((maxStepMatching_partrec M).comp
      (((hp.pair hi).pair hz).pair (Primrec.succ.to_comp.comp hz))).of_eq fun _ => rfl
  have hmap : Computable₂ (fun (r : A × (ℕ × Option (ℕ × ℕ))) (b : ℕ) =>
      if M.stepLeBool (r.1.1.1.1.2 + r.2.1) r.1.1.1.2 (R r.1.1.1.2 b) then
        some (r.1.1.1.1.2 + r.2.1, b)
      else
        none) := by
    have hr_i : Computable (fun s : (A × (ℕ × Option (ℕ × ℕ))) × ℕ => s.1.1.1.1.1.2 + s.1.2.1) :=
      hi.comp Primrec.fst.to_comp
    have hr_z : Computable (fun s : (A × (ℕ × Option (ℕ × ℕ))) × ℕ => s.1.1.1.1.2) :=
      hz.comp Primrec.fst.to_comp
    have hr_b : Computable (fun s : (A × (ℕ × Option (ℕ × ℕ))) × ℕ => s.2) :=
      Primrec.snd.to_comp
    have hr_R : Computable (fun s : (A × (ℕ × Option (ℕ × ℕ))) × ℕ => R s.1.1.1.1.2 s.2) :=
      (hR.comp hr_z hr_b).of_eq fun _ => rfl
    have hle : Computable (fun s : (A × (ℕ × Option (ℕ × ℕ))) × ℕ =>
        M.stepLeBool (s.1.1.1.1.1.2 + s.1.2.1) s.1.1.1.1.2 (R s.1.1.1.1.2 s.2)) :=
      M.stepLeBool_computable_comp hr_i hr_z hr_R
    have hsome : Computable (fun s : (A × (ℕ × Option (ℕ × ℕ))) × ℕ =>
        (some (s.1.1.1.1.1.2 + s.1.2.1, s.2) : Option (ℕ × ℕ))) :=
      Computable.option_some.comp (hr_i.pair hr_b)
    refine (Computable.cond hle hsome (Computable.const (none : Option (ℕ × ℕ)))).of_eq fun s => ?_
    dsimp only
    cases M.stepLeBool (s.1.1.1.1.1.2 + s.1.2.1) s.1.1.1.1.2 (R s.1.1.1.1.2 s.2) <;> rfl
  have hinner : Partrec (fun r : A × (ℕ × Option (ℕ × ℕ)) =>
      if r.1.1.2.elem (r.1.1.1.1.2 + r.2.1) then
        Part.some (none : Option (ℕ × ℕ))
      else
        (maxStepMatching M r.1.1.1.1.1 (r.1.1.1.1.2 + r.2.1) r.1.1.1.2 (r.1.1.1.2 + 1)).map
          (fun b => if M.stepLeBool (r.1.1.1.1.2 + r.2.1) r.1.1.1.2 (R r.1.1.1.2 b) then
            some (r.1.1.1.1.2 + r.2.1, b) else none)) :=
    partrec_ite_gen helem (Computable.const (none : Option (ℕ × ℕ))).partrec (hmsm.map hmap)
  have hstep : Partrec (fun r : A × (ℕ × Option (ℕ × ℕ)) =>
      if r.2.2.isSome then Part.some r.2.2 else
        if r.1.1.2.elem (r.1.1.1.1.2 + r.2.1) then
          Part.some (none : Option (ℕ × ℕ))
        else
          (maxStepMatching M r.1.1.1.1.1 (r.1.1.1.1.2 + r.2.1) r.1.1.1.2 (r.1.1.1.2 + 1)).map
            (fun b => if M.stepLeBool (r.1.1.1.1.2 + r.2.1) r.1.1.1.2 (R r.1.1.1.2 b) then
              some (r.1.1.1.1.2 + r.2.1, b) else none)) :=
    partrec_ite_gen hisSome hres.partrec hinner
  refine (Partrec.nat_rec Primrec.snd.to_comp
      (Computable.const (none : Option (ℕ × ℕ))).partrec hstep.to₂).of_eq fun ⟨⟨⟨⟨p, m⟩, z⟩, C⟩, n⟩ => ?_
  dsimp only
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [PFun.coe_val] at ih ⊢
    change (Nat.rec (motive := fun _ => Part (Option (ℕ × ℕ))) (Part.some none) (fun y IH => IH.bind fun res =>
        if res.isSome then Part.some res else
          if C.elem (m + y) then Part.some none
          else (maxStepMatching M p (m + y) z (z + 1)).map
            (fun b => if M.stepLeBool (m + y) z (R z b) then some (m + y, b) else none)) k).bind
      (fun res =>
        if res.isSome then Part.some res else
          if C.elem (m + k) then Part.some none
          else (maxStepMatching M p (m + k) z (z + 1)).map
            (fun b => if M.stepLeBool (m + k) z (R z b) then some (m + k, b) else none)) =
      speedupFind M R p m z C (k + 1)
    rw [ih]
    simp only [speedupFind]
    congr 1
    funext res
    cases res <;> simp

/-- Domain sufficiency for `speedupFind`. -/
theorem speedupFind_dom {p m z : ℕ} {C : List ℕ} :
    ∀ {n : ℕ}, (∀ i, m ≤ i → i < m + n → (maxStepMatching M p i z (z + 1)).Dom) →
      (speedupFind M R p m z C n).Dom
  | 0, _ => Part.some_dom none
  | n + 1, h => by
    simp only [speedupFind]
    have hrec : (speedupFind M R p m z C n).Dom :=
      speedupFind_dom fun i h1 h2 => h i h1 (Nat.lt_succ_of_lt h2)
    refine Part.bind_dom.mpr ⟨hrec, ?_⟩
    cases (speedupFind M R p m z C n).get hrec with
    | some pair => exact Part.some_dom _
    | none =>
      dsimp only
      split_ifs
      · exact Part.some_dom _
      · exact h (m + n) (Nat.le_add_right _ _) (Nat.lt_succ_self _)

/-- Soundness when `speedupFind` returns `some (i, b)`. -/
theorem speedupFind_some_spec {p m z : ℕ} {C : List ℕ} :
    ∀ {n i b : ℕ}, some (i, b) ∈ speedupFind M R p m z C n →
      m ≤ i ∧ i < m + n ∧ i ∉ C ∧
      b ∈ maxStepMatching M p i z (z + 1) ∧
      M.stepLeBool i z (R z b) = true
  | 0, _, _, h => by simp [speedupFind] at h
  | n + 1, i, b, h => by
    simp only [speedupFind] at h
    rcases Part.mem_bind_iff.mp h with ⟨res, hres, hrest⟩
    cases res with
    | some pair =>
      dsimp only at hrest
      have heq : some (i, b) = some pair := Part.mem_some_iff.mp hrest
      have hp : pair = (i, b) := (Option.some.inj heq).symm
      subst hp
      rcases speedupFind_some_spec hres with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, Nat.lt_succ_of_lt h2, h3, h4, h5⟩
    | none =>
      dsimp only at hrest
      split_ifs at hrest with helem
      · simp at hrest
      · rcases (Part.mem_map_iff _).mp hrest with ⟨b₀, hb₀, hval⟩
        split_ifs at hval with hle
        have heq := Option.some.inj hval
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hnotmem : m + n ∉ C := fun hmem => by
          have ht : C.elem (m + n) = true := List.elem_eq_true_of_mem hmem
          rw [ht] at helem
          exact helem rfl
        exact ⟨Nat.le_add_right _ _, Nat.lt_succ_self _, hnotmem, hb₀, hle⟩

/-- When `speedupFind` returns `none`, no index `j` in `[m, m + n)` is eligible. -/
theorem speedupFind_none_spec {p m z : ℕ} {C : List ℕ} :
    ∀ {n : ℕ}, none ∈ speedupFind M R p m z C n →
      ∀ j, m ≤ j → j < m + n → j ∉ C →
        ∀ b, b ∈ maxStepMatching M p j z (z + 1) → M.stepLeBool j z (R z b) = false
  | 0, _, j, h1, h2, _, _, _ => by omega
  | n + 1, h, j, h1, h2, hnotC, b, hb => by
    simp only [speedupFind] at h
    rcases Part.mem_bind_iff.mp h with ⟨res, hres, hrest⟩
    cases res with
    | some pair => simp at hrest
    | none =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with hlt | rfl
      · exact speedupFind_none_spec hres j h1 hlt hnotC b hb
      · dsimp only at hrest
        have helem : C.elem (m + n) = false := by
          by_contra hne
          exact hnotC (List.mem_of_elem_eq_true (Bool.eq_true_of_not_eq_false hne))
        simp only [helem, Bool.false_eq_true, ↓reduceIte] at hrest
        rcases (Part.mem_map_iff _).mp hrest with ⟨b₀, hb₀, hval⟩
        have hbeq : b = b₀ := Part.mem_unique hb hb₀
        subst hbeq
        by_contra hne
        have htrue : M.stepLeBool (m + n) z (R z b) = true := Bool.eq_true_of_not_eq_false hne
        simp [htrue] at hval

/-- Minimality of `speedupFind`: if `some (i, b) ∈ speedupFind`, no strictly smaller `j ∈ [m, i)`
is eligible. -/
theorem speedupFind_some_min {p m z : ℕ} {C : List ℕ} :
    ∀ {n i b : ℕ}, some (i, b) ∈ speedupFind M R p m z C n →
      ∀ j, m ≤ j → j < i → j ∉ C →
        ∀ bj, bj ∈ maxStepMatching M p j z (z + 1) → M.stepLeBool j z (R z bj) = false
  | 0, _, _, h => by simp [speedupFind] at h
  | n + 1, i, b, h => by
    simp only [speedupFind] at h
    rcases Part.mem_bind_iff.mp h with ⟨res, hres, hrest⟩
    cases res with
    | some pair =>
      dsimp only at hrest
      have hp : pair = (i, b) := (Option.some.inj (Part.mem_some_iff.mp hrest)).symm
      subst hp
      exact speedupFind_some_min hres
    | none =>
      dsimp only at hrest
      split_ifs at hrest with helem
      · simp at hrest
      · rcases (Part.mem_map_iff _).mp hrest with ⟨b₀, hb₀, hval⟩
        split_ifs at hval with hle
        rcases Prod.mk.inj (Option.some.inj hval) with ⟨rfl, rfl⟩
        intro j h1 h2 hnotC bj hbj
        exact speedupFind_none_spec M R hres j h1 h2 hnotC bj hbj

/-- Prefix-shift invariance: if `speedupFind M R p 0 z C m = Part.some none`, then searching
`[0, m + k)` agrees identically with searching `[m, m + k)`. -/
theorem speedupFind_shift {p m z : ℕ} {C : List ℕ}
    (hnone : speedupFind M R p 0 z C m = Part.some none) :
    ∀ k : ℕ, speedupFind M R p 0 z C (m + k) = speedupFind M R p m z C k
  | 0 => by
    simp only [Nat.add_zero, speedupFind]
    exact hnone
  | k + 1 => by
    have ih := speedupFind_shift hnone k
    have hadd : m + (k + 1) = (m + k) + 1 := (Nat.add_assoc m k 1).symm
    rw [hadd, speedupFind, ih, speedupFind]
    simp only [Nat.zero_add]

/-- Run `n` stages of Blum's speedup cancellation starting at stage `x₀` with initial cancelled
list `C₀`, scanning only indices `i ≥ m`. Returns `(lastVal, updatedCancelList)`. -/
noncomputable def speedupRun (p m x₀ : ℕ) (C₀ : List ℕ) : ℕ →. (ℕ × List ℕ)
  | 0 => Part.some (0, C₀)
  | n + 1 =>
    (speedupRun p m x₀ C₀ n).bind fun st =>
      let z := x₀ + n
      (speedupFind M R p m z st.2 (z - m)).map fun res =>
        match res with
        | none => (0, st.2)
        | some (i, b) =>
          let v := if M.evalIfStepLe i z (R z b) = 0 then 1 else 0
          (v, i :: st.2)

/-- `speedupRun` is partial computable (`Partrec`) when `R` is computable. -/
theorem speedupRun_partrec (hR : Computable₂ R) :
    Partrec (fun q : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) =>
      speedupRun M R q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2) := by
  let A := (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ
  have hp : Computable (fun r : A × (ℕ × (ℕ × List ℕ)) => r.1.1.1.1.1) :=
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to_comp
  have hm : Computable (fun r : A × (ℕ × (ℕ × List ℕ)) => r.1.1.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))).to_comp
  have hx0 : Computable (fun r : A × (ℕ × (ℕ × List ℕ)) => r.1.1.1.2) :=
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hn : Computable (fun r : A × (ℕ × (ℕ × List ℕ)) => r.2.1) :=
    (Primrec.fst.comp Primrec.snd).to_comp
  have hC : Computable (fun r : A × (ℕ × (ℕ × List ℕ)) => r.2.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).to_comp
  have hz : Computable (fun r : A × (ℕ × (ℕ × List ℕ)) => r.1.1.1.2 + r.2.1) :=
    (Primrec.nat_add.to_comp.comp hx0 hn).of_eq fun _ => rfl
  have hsub : Computable (fun r : A × (ℕ × (ℕ × List ℕ)) =>
      (r.1.1.1.2 + r.2.1) - r.1.1.1.1.2) :=
    (Primrec.nat_sub.to_comp.comp hz hm).of_eq fun _ => rfl
  have hfind : Partrec (fun r : A × (ℕ × (ℕ × List ℕ)) =>
      speedupFind M R r.1.1.1.1.1 r.1.1.1.1.2 (r.1.1.1.2 + r.2.1) r.2.2.2
        ((r.1.1.1.2 + r.2.1) - r.1.1.1.1.2)) :=
    ((speedupFind_partrec M R hR).comp
      ((((hp.pair hm).pair hz).pair hC).pair hsub)).of_eq fun _ => rfl
  have hmap : Computable₂ (fun (r : A × (ℕ × (ℕ × List ℕ))) (res : Option (ℕ × ℕ)) =>
      Option.casesOn (motive := fun _ => ℕ × List ℕ) res (0, r.2.2.2) fun pair =>
        (if M.evalIfStepLe pair.1 (r.1.1.1.2 + r.2.1) (R (r.1.1.1.2 + r.2.1) pair.2) = 0 then
          1 else 0, pair.1 :: r.2.2.2)) := by
    let B := (A × (ℕ × (ℕ × List ℕ))) × Option (ℕ × ℕ)
    have hnone : Computable (fun s : B => (0, s.1.2.2.2)) :=
      (Computable.const 0).pair (hC.comp Primrec.fst.to_comp)
    have hsome : Computable (fun t : B × (ℕ × ℕ) =>
        (if M.evalIfStepLe t.2.1 (t.1.1.1.1.1.2 + t.1.1.2.1)
            (R (t.1.1.1.1.1.2 + t.1.1.2.1) t.2.2) = 0 then 1 else 0,
         t.2.1 :: t.1.1.2.2.2)) := by
      have ti : Computable (fun t : B × (ℕ × ℕ) => t.2.1) := (Primrec.fst.comp Primrec.snd).to_comp
      have tb : Computable (fun t : B × (ℕ × ℕ) => t.2.2) := (Primrec.snd.comp Primrec.snd).to_comp
      have tz : Computable (fun t : B × (ℕ × ℕ) => t.1.1.1.1.1.2 + t.1.1.2.1) :=
        hz.comp (Primrec.fst.comp Primrec.fst).to_comp
      have tC : Computable (fun t : B × (ℕ × ℕ) => t.1.1.2.2.2) :=
        hC.comp (Primrec.fst.comp Primrec.fst).to_comp
      have tR : Computable (fun t : B × (ℕ × ℕ) => R (t.1.1.1.1.1.2 + t.1.1.2.1) t.2.2) :=
        (hR.comp tz tb).of_eq fun _ => rfl
      have tev : Computable (fun t : B × (ℕ × ℕ) =>
          M.evalIfStepLe t.2.1 (t.1.1.1.1.1.2 + t.1.1.2.1)
            (R (t.1.1.1.1.1.2 + t.1.1.2.1) t.2.2)) :=
        (M.evalIfStepLe_computable.comp ((ti.pair tz).pair tR)).of_eq fun _ => rfl
      have tzero : Computable (fun t : B × (ℕ × ℕ) =>
          decide (M.evalIfStepLe t.2.1 (t.1.1.1.1.1.2 + t.1.1.2.1)
            (R (t.1.1.1.1.1.2 + t.1.1.2.1) t.2.2) = 0)) :=
        ((Primrec.eq (α := ℕ)).computablePred.decide.comp (tev.pair (Computable.const 0))).of_eq
          fun _ => rfl
      have tbit : Computable (fun t : B × (ℕ × ℕ) =>
          if M.evalIfStepLe t.2.1 (t.1.1.1.1.1.2 + t.1.1.2.1)
            (R (t.1.1.1.1.1.2 + t.1.1.2.1) t.2.2) = 0 then 1 else 0) := by
        refine (Computable.cond tzero (Computable.const 1) (Computable.const 0)).of_eq fun t => ?_
        by_cases h : M.evalIfStepLe t.2.1 (t.1.1.1.1.1.2 + t.1.1.2.1)
            (R (t.1.1.1.1.1.2 + t.1.1.2.1) t.2.2) = 0 <;> simp [h]
      have tcons : Computable (fun t : B × (ℕ × ℕ) => t.2.1 :: t.1.1.2.2.2) :=
        Primrec.list_cons.to_comp.comp ti tC
      exact tbit.pair tcons
    exact (Computable.option_casesOn Primrec.snd.to_comp hnone hsome.to₂).of_eq fun _ => rfl
  have hinit : Computable (fun a : A => (0, a.1.2)) :=
    (Computable.const 0).pair (Primrec.snd.comp Primrec.fst).to_comp
  refine (Partrec.nat_rec Primrec.snd.to_comp hinit.partrec (hfind.map hmap).to₂).of_eq
    fun ⟨⟨⟨⟨p, m⟩, x₀⟩, C₀⟩, n⟩ => ?_
  dsimp only
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [PFun.coe_val] at ih ⊢
    change (Nat.rec (motive := fun _ => Part (ℕ × List ℕ)) (Part.some (0, C₀)) (fun y IH => IH.bind fun st =>
        (speedupFind M R p m (x₀ + y) st.2 ((x₀ + y) - m)).map fun res =>
          Option.casesOn (motive := fun _ => ℕ × List ℕ) res (0, st.2) fun pair =>
            (if M.evalIfStepLe pair.1 (x₀ + y) (R (x₀ + y) pair.2) = 0 then 1 else 0,
              pair.1 :: st.2)) k).bind
      (fun st =>
        (speedupFind M R p m (x₀ + k) st.2 ((x₀ + k) - m)).map fun res =>
          Option.casesOn (motive := fun _ => ℕ × List ℕ) res (0, st.2) fun pair =>
            (if M.evalIfStepLe pair.1 (x₀ + k) (R (x₀ + k) pair.2) = 0 then 1 else 0,
              pair.1 :: st.2)) =
      speedupRun M R p m x₀ C₀ (k + 1)
    rw [ih]
    simp only [speedupRun]
    congr 1
    funext st
    congr 1
    funext res
    cases res <;> rfl

/-- Master Kleene fixed-point body `speedupBody M R p (Nat.pair c x)`:
decodes `c = Nat.pair m (Nat.pair x₀ encC₀)`, returns `0` immediately when `x < x₀` or `x ≤ m`,
and otherwise runs `speedupRun M R p m x₀ C₀ (x - x₀ + 1)` and returns the final `0/1` bit. -/
noncomputable def speedupBody (p arg : ℕ) : Part ℕ :=
  let c := arg.unpair.1
  let x := arg.unpair.2
  let m := c.unpair.1
  let x₀ := c.unpair.2.unpair.1
  let C₀ := (decode (α := List ℕ) c.unpair.2.unpair.2).getD []
  if decide (x < x₀) || decide (x ≤ m) then
    Part.some 0
  else
    (speedupRun M R p m x₀ C₀ (x - x₀ + 1)).map Prod.fst

/-- `speedupBody` is partial computable (`Partrec₂`) when `R` is computable. -/
theorem speedupBody_partrec₂ (hR : Computable₂ R) : Partrec₂ (speedupBody M R) := by
  have hp : Computable (fun q : ℕ × ℕ => q.1) := Primrec.fst.to_comp
  have hc : Computable (fun q : ℕ × ℕ => q.2.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)).to_comp
  have hx : Computable (fun q : ℕ × ℕ => q.2.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)).to_comp
  have hm : Computable (fun q : ℕ × ℕ => q.2.unpair.1.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))).to_comp
  have hx0 : Computable (fun q : ℕ × ℕ => q.2.unpair.1.unpair.2.unpair.1) :=
    (Primrec.fst.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))))).to_comp
  have hencC : Computable (fun q : ℕ × ℕ => q.2.unpair.1.unpair.2.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))))).to_comp
  have hC0 : Computable (fun q : ℕ × ℕ =>
      (decode (α := List ℕ) q.2.unpair.1.unpair.2.unpair.2).getD []) :=
    Computable.option_getD (Computable.decode.comp hencC) (Computable.const ([] : List ℕ))
  have hcond : Computable (fun q : ℕ × ℕ =>
      decide (q.2.unpair.2 < q.2.unpair.1.unpair.2.unpair.1) ||
      decide (q.2.unpair.2 ≤ q.2.unpair.1.unpair.1)) :=
    (Primrec.or.to_comp.comp
      (Primrec.nat_lt.computablePred.decide.comp (hx.pair hx0))
      (Primrec.nat_le.computablePred.decide.comp (hx.pair hm))).of_eq fun _ => rfl
  have hsteps : Computable (fun q : ℕ × ℕ =>
      q.2.unpair.2 - q.2.unpair.1.unpair.2.unpair.1 + 1) :=
    Primrec.succ.to_comp.comp (Primrec.nat_sub.to_comp.comp hx hx0)
  have hrun : Partrec (fun q : ℕ × ℕ =>
      speedupRun M R q.1 q.2.unpair.1.unpair.1 q.2.unpair.1.unpair.2.unpair.1
        ((decode (α := List ℕ) q.2.unpair.1.unpair.2.unpair.2).getD [])
        (q.2.unpair.2 - q.2.unpair.1.unpair.2.unpair.1 + 1)) :=
    ((speedupRun_partrec M R hR).comp ((((hp.pair hm).pair hx0).pair hC0).pair hsteps)).of_eq
      fun _ => rfl
  have hrun_fst : Partrec (fun q : ℕ × ℕ =>
      (speedupRun M R q.1 q.2.unpair.1.unpair.1 q.2.unpair.1.unpair.2.unpair.1
        ((decode (α := List ℕ) q.2.unpair.1.unpair.2.unpair.2).getD [])
        (q.2.unpair.2 - q.2.unpair.1.unpair.2.unpair.1 + 1)).map Prod.fst) :=
    hrun.map (Primrec.fst.comp Primrec.snd).to_comp.to₂
  show Partrec (fun q : ℕ × ℕ => speedupBody M R q.1 q.2)
  exact (partrec_ite hcond (Computable.const 0).partrec hrun_fst).of_eq fun ⟨p, arg⟩ => rfl

/-- Domain preservation for `Part.map` without triggering reduction of the underlying `Part`. -/
theorem part_map_dom {α β : Type*} {f : α → β} {o : Part α} (h : o.Dom) : (o.map f).Dom := h

/-- Domain sufficiency for `speedupRun`: if every matching slice `c'` queried during stages
`z ∈ [x₀, x₀ + n)` halts in `M.step`, then `speedupRun` terminates. -/
theorem speedupRun_dom {p m x₀ : ℕ} {C₀ : List ℕ} :
    ∀ {n : ℕ},
      (∀ z, x₀ ≤ z → z < x₀ + n → ∀ i, m ≤ i → i < z →
        ∀ c' < z + 1, c'.unpair.1 = i + 1 → (M.step (smnCode p c') z).Dom) →
      (speedupRun M R p m x₀ C₀ n).Dom
  | 0, _ => Part.some_dom _
  | k + 1, h => by
    rw [speedupRun]
    have hprev : (speedupRun M R p m x₀ C₀ k).Dom :=
      speedupRun_dom fun z hz1 hz2 => h z hz1 (Nat.lt_succ_of_lt hz2)
    refine Part.bind_dom.mpr ⟨hprev, part_map_dom ?_⟩
    apply speedupFind_dom
    intro i hmi hilt
    apply maxStepMatching_dom
    intro c' hc' hc'_eq
    exact h (x₀ + k) (Nat.le_add_right _ _) (Nat.lt_succ_self _) i hmi (by omega) c' hc' hc'_eq

/-- Strong downward induction proving that for a Kleene fixed point `p` of `speedupBody M R`,
EVERY slice `c` terminates on EVERY input `x`! -/
theorem speedupBody_total_of_fixed_point {p : ℕ} (hp : phi p = speedupBody M R p) :
    ∀ c x : ℕ, (speedupBody M R p (Nat.pair c x)).Dom := by
  intro c x
  have hstrong : ∀ X : ℕ, ∀ d : ℕ, ∀ c' z : ℕ, z ≤ X → X - c'.unpair.1 = d →
      (speedupBody M R p (Nat.pair c' z)).Dom := by
    intro X d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro c' z hz hd
      unfold speedupBody
      simp only [Nat.unpair_pair]
      split_ifs with hguard
      · exact Part.some_dom 0
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hguard
        rcases hguard with ⟨hx0_le, hm_lt⟩
        apply part_map_dom
        apply speedupRun_dom
        intro z' hz'1 hz'2 i hmi _ c'' _ hc''_eq
        have hz'X : z' ≤ X := by omega
        have hmX : c'.unpair.1 < X := lt_of_lt_of_le hm_lt hz
        have hd' : X - c''.unpair.1 < d := by
          rw [hc''_eq, ← hd]
          exact Nat.sub_lt_sub_left hmX (Nat.lt_succ_of_le hmi)
        apply (M.dom_iff (smnCode p c'') z').mp
        rw [phi_smnCode, hp]
        exact ih (X - c''.unpair.1) hd' c'' z' hz'X rfl
  exact hstrong x (x - c.unpair.1) c x le_rfl rfl

/-- Canonical initial slice code `c0 = Nat.pair 0 (Nat.pair 0 (encode []))`. -/
def canonicalSliceCode : ℕ :=
  Nat.pair 0 (Nat.pair 0 (encode ([] : List ℕ)))

/-- For a Kleene fixed point `p`, `speedupRun` from `c0` terminates at every step `n`. -/
theorem canonicalRun_dom {p : ℕ} (hp : phi p = speedupBody M R p) :
    ∀ n : ℕ, (speedupRun M R p 0 0 [] n).Dom
  | 0 => Part.some_dom _
  | n + 1 => by
    simp only [speedupRun]
    have hprev := canonicalRun_dom hp n
    refine Part.bind_dom.mpr ⟨hprev, ?_⟩
    apply speedupFind_dom
    intro i _ _
    apply maxStepMatching_dom
    intro c' _ _
    apply (M.dom_iff (smnCode p c') (0 + n)).mp
    rw [phi_smnCode, hp]
    exact speedupBody_total_of_fixed_point M R hp c' (0 + n)

/-- Canonical cancelled list strictly before stage `x`. -/
noncomputable def canonicalCancelList {p : ℕ} (hp : phi p = speedupBody M R p) (x : ℕ) : List ℕ :=
  ((speedupRun M R p 0 0 [] x).get (canonicalRun_dom M R hp x)).2

/-- Canonical `0/1` output bit `f(x)` at stage `x`. -/
noncomputable def canonicalFn {p : ℕ} (hp : phi p = speedupBody M R p) (x : ℕ) : ℕ :=
  ((speedupRun M R p 0 0 [] (x + 1)).get (canonicalRun_dom M R hp (x + 1))).1

/-- Canonical choice `(i, b)` cancelled at stage `x`, if any. -/
noncomputable def canonicalChoice {p : ℕ} (hp : phi p = speedupBody M R p) (x : ℕ) :
    Option (ℕ × ℕ) :=
  (speedupFind M R p 0 x (canonicalCancelList M R hp x) x).get <| by
    apply speedupFind_dom
    intro i _ _
    apply maxStepMatching_dom
    intro c' _ _
    apply (M.dom_iff (smnCode p c') x).mp
    rw [phi_smnCode, hp]
    exact speedupBody_total_of_fixed_point M R hp c' x

/-- Membership witness for `canonicalChoice`. -/
theorem canonicalChoice_mem {p : ℕ} (hp : phi p = speedupBody M R p) (x : ℕ) :
    canonicalChoice M R hp x ∈ speedupFind M R p 0 x (canonicalCancelList M R hp x) x :=
  Part.get_mem _

/-- Exact transition equation for `speedupRun` at `c0` from stage `x` to `x + 1`. -/
theorem canonicalRun_succ_eq {p : ℕ} (hp : phi p = speedupBody M R p) (x : ℕ) :
    (speedupRun M R p 0 0 [] (x + 1)).get (canonicalRun_dom M R hp (x + 1)) =
      match canonicalChoice M R hp x with
      | none => (0, canonicalCancelList M R hp x)
      | some (i, b) =>
        (if M.evalIfStepLe i x (R x b) = 0 then 1 else 0, i :: canonicalCancelList M R hp x) := by
  have hmem : (speedupRun M R p 0 0 [] (x + 1)).get (canonicalRun_dom M R hp (x + 1)) ∈
      speedupRun M R p 0 0 [] (x + 1) := Part.get_mem _
  have hprev : (speedupRun M R p 0 0 [] x).get (canonicalRun_dom M R hp x) ∈
      speedupRun M R p 0 0 [] x := Part.get_mem _
  have hch : canonicalChoice M R hp x ∈
      speedupFind M R p 0 x (canonicalCancelList M R hp x) x := Part.get_mem _
  have hrhs : (match canonicalChoice M R hp x with
      | none => (0, canonicalCancelList M R hp x)
      | some (i, b) =>
        (if M.evalIfStepLe i x (R x b) = 0 then 1 else 0, i :: canonicalCancelList M R hp x)) ∈
      speedupRun M R p 0 0 [] (x + 1) := by
    simp only [speedupRun, Nat.zero_add, Nat.sub_zero]
    refine Part.mem_bind_iff.mpr ⟨(speedupRun M R p 0 0 [] x).get (canonicalRun_dom M R hp x),
      hprev, ?_⟩
    refine (Part.mem_map_iff _).mpr ⟨canonicalChoice M R hp x, hch, rfl⟩
  exact Part.mem_unique hmem hrhs

/-- `canonicalFn` is `0/1`-valued. -/
theorem canonicalFn_le_one {p : ℕ} (hp : phi p = speedupBody M R p) (x : ℕ) :
    canonicalFn M R hp x ≤ 1 := by
  unfold canonicalFn
  rw [canonicalRun_succ_eq M R hp]
  cases canonicalChoice M R hp x with
  | none => simp
  | some pair => dsimp; split_ifs <;> simp

/-- The program `smnCode p canonicalSliceCode` computes `canonicalFn` on every input `x`. -/
theorem phi_canonicalSliceCode {p : ℕ} (hp : phi p = speedupBody M R p) (x : ℕ) :
    phi (smnCode p canonicalSliceCode) x = Part.some (canonicalFn M R hp x) := by
  rw [phi_smnCode, hp]
  unfold speedupBody
  simp only [canonicalSliceCode, Nat.unpair_pair, encodek, Option.getD_some,
    Nat.not_lt_zero, decide_false, Bool.false_or, Nat.sub_zero]
  cases x with
  | zero =>
    simp only [le_refl, decide_true, ↓reduceIte]
    have h0 : canonicalFn M R hp 0 = 0 := by
      unfold canonicalFn
      rw [canonicalRun_succ_eq M R hp]
      have hch : canonicalChoice M R hp 0 = none := by
        have hmem := canonicalChoice_mem M R hp 0
        simpa [speedupFind] using hmem
      simp [hch]
    rw [h0]
  | succ k =>
    have hnot : decide (k + 1 ≤ 0) = false := by simp
    rw [hnot]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmem : (speedupRun M R p 0 0 [] (k + 1 + 1)).get (canonicalRun_dom M R hp (k + 1 + 1)) ∈
        speedupRun M R p 0 0 [] (k + 1 + 1) := Part.get_mem _
    exact Part.eq_some_iff.mpr ((Part.mem_map_iff _).mpr ⟨_, hmem, rfl⟩)

/-- `canonicalCancelList` is monotone in `x`. -/
theorem canonicalCancelList_mono {p : ℕ} (hp : phi p = speedupBody M R p) {x y e : ℕ}
    (hxy : x ≤ y) (he : e ∈ canonicalCancelList M R hp x) :
    e ∈ canonicalCancelList M R hp y := by
  induction y with
  | zero =>
    have hx : x = 0 := Nat.eq_zero_of_le_zero hxy
    subst hx; exact he
  | succ k ih =>
    rcases Nat.le_succ_iff.mp hxy with hle | rfl
    · have hk := ih hle
      unfold canonicalCancelList
      rw [canonicalRun_succ_eq M R hp]
      cases canonicalChoice M R hp k with
      | none => exact hk
      | some pair => exact List.mem_cons_of_mem pair.1 hk
    · exact he

/-- If `i` is chosen at stage `x`, then `i` is never chosen again at any `y > x`. -/
theorem canonicalChoice_unique {p : ℕ} (hp : phi p = speedupBody M R p) {x y i b₁ b₂ : ℕ}
    (hx : canonicalChoice M R hp x = some (i, b₁)) (hxy : x < y) :
    canonicalChoice M R hp y ≠ some (i, b₂) := by
  intro hy
  have h1 : i ∈ canonicalCancelList M R hp (x + 1) := by
    unfold canonicalCancelList
    rw [canonicalRun_succ_eq M R hp, hx]
    exact List.mem_cons_self
  have hmem : i ∈ canonicalCancelList M R hp y := canonicalCancelList_mono M R hp hxy h1
  have hspec := speedupFind_some_spec M R (hy ▸ canonicalChoice_mem M R hp y)
  exact hspec.2.2.1 hmem

/-- Every index in `canonicalCancelList M R hp x` was cancelled at some earlier stage `z < x`. -/
theorem mem_canonicalCancelList_imp {p : ℕ} (hp : phi p = speedupBody M R p) :
    ∀ {x e : ℕ}, e ∈ canonicalCancelList M R hp x →
      ∃ z < x, ∃ b, canonicalChoice M R hp z = some (e, b)
  | 0, _, h => by
    have h0 : canonicalCancelList M R hp 0 = [] := by
      have hm : (speedupRun M R p 0 0 [] 0).get (canonicalRun_dom M R hp 0) ∈
          speedupRun M R p 0 0 [] 0 := Part.get_mem _
      have heq : (speedupRun M R p 0 0 [] 0).get (canonicalRun_dom M R hp 0) = (0, []) :=
        Part.mem_some_iff.mp hm
      simp [canonicalCancelList, heq]
    rw [h0] at h
    cases h
  | x + 1, e, h => by
    unfold canonicalCancelList at h
    rw [canonicalRun_succ_eq M R hp] at h
    cases hch : canonicalChoice M R hp x with
    | none =>
      rw [hch] at h
      rcases mem_canonicalCancelList_imp hp h with ⟨z, hz, b, hcz⟩
      exact ⟨z, Nat.lt_succ_of_lt hz, b, hcz⟩
    | some pair =>
      rw [hch] at h
      rcases List.mem_cons.mp h with rfl | htail
      · exact ⟨x, Nat.lt_succ_self x, pair.2, hch⟩
      · rcases mem_canonicalCancelList_imp hp htail with ⟨z, hz, b, hcz⟩
        exact ⟨z, Nat.lt_succ_of_lt hz, b, hcz⟩

/-- Every finite prefix `{0, ..., k - 1}` of indices eventually ceases to be cancelled. -/
theorem canonicalChoice_eventually_ne_lt {p : ℕ} (hp : phi p = speedupBody M R p) :
    ∀ k : ℕ, ∃ x₀ ≥ k, ∀ x ≥ x₀, ∀ i < k, ∀ b, canonicalChoice M R hp x ≠ some (i, b)
  | 0 => ⟨0, le_rfl, fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1 => by
    rcases canonicalChoice_eventually_ne_lt hp k with ⟨x₁, hx₁k, hx₁⟩
    by_cases hk : ∃ z₀ b₀, canonicalChoice M R hp z₀ = some (k, b₀)
    · rcases hk with ⟨z₀, b₀, hz₀⟩
      refine ⟨max (max x₁ (z₀ + 1)) (k + 1), le_max_right _ _, fun x hx i hi b => ?_⟩
      have hx1 : x ≥ x₁ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
      have hxz : z₀ < x :=
        Nat.lt_of_succ_le (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hx₁ x hx1 i hlt b
      · exact canonicalChoice_unique M R hp hz₀ hxz
    · push Not at hk
      refine ⟨max x₁ (k + 1), le_max_right _ _, fun x hx i hi b => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hx₁ x (le_trans (le_max_left _ _) hx) i hlt b
      · exact hk x b

/-- Slice-consistency theorem: if no index `< m` is cancelled at any stage `x ≥ x₀` (with
`m + 1 ≤ x₀`), then the slice `c_* = Nat.pair m (Nat.pair x₀ (encode (canonicalCancelList x₀)))`
agrees identically with `canonicalFn` on every `x ≥ x₀`. -/
theorem phi_stabilized_slice {p : ℕ} (hp : phi p = speedupBody M R p) {m x₀ : ℕ}
    (hmx : m + 1 ≤ x₀)
    (hstab : ∀ x ≥ x₀, ∀ i < m, ∀ b, canonicalChoice M R hp x ≠ some (i, b)) :
    let cStar := Nat.pair m (Nat.pair x₀ (encode (canonicalCancelList M R hp x₀)))
    ∀ x ≥ x₀, phi (smnCode p cStar) x = Part.some (canonicalFn M R hp x) := by
  intro cStar x hx
  let C₀ := canonicalCancelList M R hp x₀
  -- First prove by induction on `d` that `speedupRun` from `(m, x₀, C₀)` matches canonical run!
  have hrun_eq : ∀ d : ℕ,
      speedupRun M R p m x₀ C₀ (d + 1) = speedupRun M R p 0 0 [] (x₀ + d + 1) := by
    intro d
    induction d with
    | zero =>
      simp only [speedupRun, Nat.add_zero, Nat.zero_add, Nat.sub_zero]
      have hprev_eq : speedupRun M R p 0 0 [] x₀ =
          Part.some ((speedupRun M R p 0 0 [] x₀).get (canonicalRun_dom M R hp x₀)) :=
        Part.eq_some_iff.mpr (Part.get_mem _)
      rw [hprev_eq]
      simp only [Part.bind_some]
      -- Show `speedupFind M R p 0 x₀ C₀ m = Part.some none`!
      have hdom_m : (speedupFind M R p 0 x₀ C₀ m).Dom := by
        apply speedupFind_dom
        intro i _ _
        apply maxStepMatching_dom
        intro c' _ _
        apply (M.dom_iff (smnCode p c') x₀).mp
        rw [phi_smnCode, hp]
        exact speedupBody_total_of_fixed_point M R hp c' x₀
      have hnone_m : speedupFind M R p 0 x₀ C₀ m = Part.some none := by
        cases hres : (speedupFind M R p 0 x₀ C₀ m).get hdom_m with
        | none => exact Part.eq_some_iff.mpr (hres ▸ Part.get_mem _)
        | some pair =>
          exfalso
          have hmem_m : some pair ∈ speedupFind M R p 0 x₀ C₀ m := hres ▸ Part.get_mem _
          have hspec := speedupFind_some_spec M R hmem_m
          -- Since `m ≤ x₀`, `some pair` is also returned by `speedupFind M R p 0 x₀ C₀ x₀`!
          have hpersist : ∀ t : ℕ, some pair ∈ speedupFind M R p 0 x₀ C₀ (m + t) := by
            intro t
            induction t with
            | zero => simpa using hmem_m
            | succ t' iht =>
              have hadd : m + (t' + 1) = (m + t') + 1 := (Nat.add_assoc m t' 1).symm
              rw [hadd, speedupFind]
              exact Part.mem_bind_iff.mpr ⟨some pair, iht, Part.mem_some _⟩
          have hmem_x0 : some pair ∈ speedupFind M R p 0 x₀ C₀ x₀ := by
            have := hpersist (x₀ - m)
            rwa [Nat.add_sub_cancel' (by omega)] at this
          have hch_eq : canonicalChoice M R hp x₀ = some pair :=
            Part.mem_unique (Part.get_mem _) hmem_x0
          exact hstab x₀ le_rfl pair.1 (by omega) pair.2 hch_eq
      have hshift := speedupFind_shift M R hnone_m (x₀ - m)
      rw [Nat.add_sub_cancel' (by omega)] at hshift
      change Part.map _ (speedupFind M R p m x₀ C₀ (x₀ - m)) =
        Part.map _ (speedupFind M R p 0 x₀ C₀ x₀)
      rw [hshift]
      rfl
    | succ k ih =>
      have hl : speedupRun M R p m x₀ C₀ (k + 1 + 1) =
          (speedupRun M R p m x₀ C₀ (k + 1)).bind fun st =>
            let z := x₀ + (k + 1)
            (speedupFind M R p m z st.2 (z - m)).map fun res =>
              match res with
              | none => (0, st.2)
              | some (i, b) => (if M.evalIfStepLe i z (R z b) = 0 then 1 else 0, i :: st.2) := rfl
      have hr : speedupRun M R p 0 0 [] (x₀ + (k + 1) + 1) =
          (speedupRun M R p 0 0 [] (x₀ + k + 1)).bind fun st =>
            let z := 0 + (x₀ + k + 1)
            (speedupFind M R p 0 z st.2 (z - 0)).map fun res =>
              match res with
              | none => (0, st.2)
              | some (i, b) => (if M.evalIfStepLe i z (R z b) = 0 then 1 else 0, i :: st.2) := by
        have hidx : x₀ + (k + 1) = x₀ + k + 1 := by omega
        rw [hidx]; rfl
      rw [hl, hr, ih]
      have hst_eq : speedupRun M R p 0 0 [] (x₀ + k + 1) =
          Part.some ((speedupRun M R p 0 0 [] (x₀ + k + 1)).get
            (canonicalRun_dom M R hp (x₀ + k + 1))) :=
        Part.eq_some_iff.mpr (Part.get_mem _)
      rw [hst_eq]
      simp only [Part.bind_some]
      let z := x₀ + k + 1
      have hz_l : x₀ + (k + 1) = z := by omega
      have hz_r : 0 + (x₀ + k + 1) = z := by omega
      have hCz : ((speedupRun M R p 0 0 [] (x₀ + k + 1)).get
          (canonicalRun_dom M R hp (x₀ + k + 1))).2 = canonicalCancelList M R hp z := rfl
      have hdom_m : (speedupFind M R p 0 z (canonicalCancelList M R hp z) m).Dom := by
        apply speedupFind_dom
        intro i _ _
        apply maxStepMatching_dom
        intro c' _ _
        apply (M.dom_iff (smnCode p c') z).mp
        rw [phi_smnCode, hp]
        exact speedupBody_total_of_fixed_point M R hp c' z
      have hnone_m : speedupFind M R p 0 z (canonicalCancelList M R hp z) m = Part.some none := by
        cases hres : (speedupFind M R p 0 z (canonicalCancelList M R hp z) m).get hdom_m with
        | none => exact Part.eq_some_iff.mpr (hres ▸ Part.get_mem _)
        | some pair =>
          exfalso
          have hmem_m : some pair ∈ speedupFind M R p 0 z (canonicalCancelList M R hp z) m :=
            hres ▸ Part.get_mem _
          have hspec := speedupFind_some_spec M R hmem_m
          have hpersist : ∀ t : ℕ,
              some pair ∈ speedupFind M R p 0 z (canonicalCancelList M R hp z) (m + t) := by
            intro t
            induction t with
            | zero => simpa using hmem_m
            | succ t' iht =>
              have hadd : m + (t' + 1) = (m + t') + 1 := (Nat.add_assoc m t' 1).symm
              rw [hadd, speedupFind]
              exact Part.mem_bind_iff.mpr ⟨some pair, iht, Part.mem_some _⟩
          have hmem_z : some pair ∈ speedupFind M R p 0 z (canonicalCancelList M R hp z) z := by
            have := hpersist (z - m)
            rwa [Nat.add_sub_cancel' (by omega)] at this
          have hch_eq : canonicalChoice M R hp z = some pair :=
            Part.mem_unique (Part.get_mem _) hmem_z
          exact hstab z (by omega) pair.1 (by omega) pair.2 hch_eq
      have hshift := speedupFind_shift M R hnone_m (z - m)
      rw [Nat.add_sub_cancel' (by omega)] at hshift
      simp only [hz_l, hz_r, Nat.sub_zero, hCz]
      change Part.map _ (speedupFind M R p m z (canonicalCancelList M R hp z) (z - m)) =
        Part.map _ (speedupFind M R p 0 z (canonicalCancelList M R hp z) z)
      rw [hshift]
  rw [phi_smnCode, hp]
  unfold speedupBody
  simp only [cStar, Nat.unpair_pair, encodek, Option.getD_some]
  have hnot : (decide (x < x₀) || decide (x ≤ m)) = false := by
    simp [Nat.not_lt.mpr hx, Nat.not_le.mpr (by omega : m < x)]
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]
  have hd_eq : x₀ + (x - x₀) + 1 = x + 1 := by omega
  rw [hrun_eq (x - x₀), hd_eq]
  have hmem : (speedupRun M R p 0 0 [] (x + 1)).get (canonicalRun_dom M R hp (x + 1)) ∈
      speedupRun M R p 0 0 [] (x + 1) := Part.get_mem _
  exact Part.eq_some_iff.mpr ((Part.mem_map_iff _).mpr ⟨_, hmem, rfl⟩)

end PseudoSpeedup

/-! ## Section 3: Flagship Theorem 2 — Blum's Speed-Up Theorem (Blum 1967, Theorem 5) -/

/-- Monotone envelope `R_mono x y = max_{y' ≤ y} max (y' + 1) (r (x, y'))`. -/
def monoSpeedupEnv (r : ℕ × ℕ → ℕ) (x y : ℕ) : ℕ :=
  maxBelow (fun x' y' => max (y' + 1) (r (x', y'))) x (y + 1)

/-- `monoSpeedupEnv` is computable when `r` is computable. -/
theorem monoSpeedupEnv_computable {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    Computable₂ (monoSpeedupEnv r) := by
  have hinner : Computable₂ (fun x' y' : ℕ => max (y' + 1) (r (x', y'))) :=
    (computable₂_max.comp (Primrec.succ.to_comp.comp Primrec.snd.to_comp) hr).of_eq fun _ => rfl
  have hinner' : Computable₂ (fun (p : ℕ × ℕ) (y' : ℕ) => max (y' + 1) (r (p.1, y'))) :=
    (hinner.comp (Primrec.fst.comp Primrec.fst).to_comp Primrec.snd.to_comp).of_eq fun _ => rfl
  have hn : Computable (fun p : ℕ × ℕ => p.2 + 1) :=
    Primrec.succ.to_comp.comp Primrec.snd.to_comp
  show Computable (fun p : ℕ × ℕ => monoSpeedupEnv r p.1 p.2)
  refine (computable_maxBelow hinner' hn).of_eq fun ⟨x, y⟩ => ?_
  change maxBelow (fun (p : ℕ × ℕ) y' => max (y' + 1) (r (p.1, y'))) (x, y) (y + 1) =
    maxBelow (fun x' y' => max (y' + 1) (r (x', y'))) x (y + 1)
  induction (y + 1) with
  | zero => rfl
  | succ k ih => simp [maxBelow, ih]

/-- `monoSpeedupEnv` dominates `r`: `r (x, y) ≤ monoSpeedupEnv r x y`. -/
theorem le_monoSpeedupEnv (r : ℕ × ℕ → ℕ) (x y : ℕ) : r (x, y) ≤ monoSpeedupEnv r x y :=
  le_trans (le_max_right _ _)
    (le_maxBelow (fun x' y' => max (y' + 1) (r (x', y'))) x (Nat.lt_succ_self y))

/-- `monoSpeedupEnv` is monotone in its second argument `y`. -/
theorem monoSpeedupEnv_mono_y (r : ℕ × ℕ → ℕ) {x y₁ y₂ : ℕ} (hy : y₁ ≤ y₂) :
    monoSpeedupEnv r x y₁ ≤ monoSpeedupEnv r x y₂ :=
  maxBelow_mono (Nat.succ_le_succ hy) fun _ _ => le_rfl

/-- **Flagship Theorem 2 (`blum67_speedup_theorem`, Blum 1967, Theorem 5):**
For every Blum complexity measure `M` and every total computable speedup function `r : ℕ × ℕ → ℕ`,
there exists a total computable `0/1`-valued function `f : ℕ → ℕ` such that for EVERY program `i`
computing `f`, there exists another program `j` computing the exact same function `f` whose step
count satisfies `r (x, Φ_j(x)) < Φ_i(x)` for all sufficiently large `x`. -/
theorem blum67_speedup_theorem (M : BlumMeasure) {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    ∃ f : ℕ → ℕ, Computable f ∧ (∀ x, f x ≤ 1) ∧
      ∀ i : ℕ, (∀ x, phi i x = Part.some (f x)) →
        ∃ j : ℕ, (∀ x, phi j x = Part.some (f x)) ∧
          ∃ N : ℕ, ∀ x ≥ N, ∃ ti tj,
            M.step i x = Part.some ti ∧ M.step j x = Part.some tj ∧ r (x, tj) < ti := by
  rcases phi_exists_code patchEval_partrec with ⟨ePatch, hePatch⟩
  let R' : ℕ → ℕ → ℕ := fun x y => monoSpeedupEnv r x (patchOverhead M ePatch hePatch x y)
  have hR'_comp : Computable₂ R' :=
    ((monoSpeedupEnv_computable hr).comp Primrec.fst.to_comp
      (patchOverhead_computable M ePatch hePatch)).of_eq fun _ => rfl
  have hR'_mono : ∀ {x y₁ y₂}, y₁ ≤ y₂ → R' x y₁ ≤ R' x y₂ := fun hy =>
    monoSpeedupEnv_mono_y r (patchOverhead_mono_y M ePatch hePatch hy)
  rcases kleene_rec_theorem (speedupBody_partrec₂ M R' hR'_comp) with ⟨p, hp⟩
  let f : ℕ → ℕ := canonicalFn M R' hp
  have hf_comp : Computable f :=
    (phi_partrec₂.comp (Computable.const (smnCode p canonicalSliceCode)) Computable.id).of_eq_tot
      fun x => by simp [phi_canonicalSliceCode M R' hp x, f]
  have hf_zero_one : ∀ x, f x ≤ 1 := canonicalFn_le_one M R' hp
  refine ⟨f, hf_comp, hf_zero_one, fun i hi => ?_⟩
  -- Step 1: `i` is never cancelled by the canonical run!
  have hi_never : ∀ x b, canonicalChoice M R' hp x ≠ some (i, b) := by
    intro x b hch
    have hspec := speedupFind_some_spec M R' (hch ▸ canonicalChoice_mem M R' hp x)
    have heval : M.evalIfStepLe i x (R' x b) = f x :=
      M.evalIfStepLe_eq_of_stepLe hspec.2.2.2.2 (hi x)
    have hdef : f x = if M.evalIfStepLe i x (R' x b) = 0 then 1 else 0 := by
      unfold f canonicalFn
      rw [canonicalRun_succ_eq M R' hp, hch]
    rw [heval] at hdef
    split_ifs at hdef with h0 <;> omega
  -- Step 2: Obtain stabilization stage `x₀ ≥ i + 2` after which no `k < i + 1` is cancelled.
  rcases canonicalChoice_eventually_ne_lt M R' hp (i + 1) with ⟨x₀_raw, _, hstab_raw⟩
  let x₀ := max x₀_raw (i + 2)
  have hx0_ge : (i + 1) + 1 ≤ x₀ := le_max_right _ _
  have hstab : ∀ x ≥ x₀, ∀ k < i + 1, ∀ b, canonicalChoice M R' hp x ≠ some (k, b) :=
    fun x hx => hstab_raw x (le_trans (le_max_left _ _) hx)
  let C₀ := canonicalCancelList M R' hp x₀
  let cStar := Nat.pair (i + 1) (Nat.pair x₀ (encode C₀))
  have hslice_ge : ∀ x ≥ x₀, phi (smnCode p cStar) x = Part.some (f x) :=
    phi_stabilized_slice M R' hp hx0_ge hstab
  -- Step 3: Patch `smnCode p cStar` on inputs `< x₀` to get `j` computing `f` EVERYWHERE!
  let tbl : List ℕ := (List.range x₀).map f
  let j : ℕ := patchCode ePatch (smnCode p cStar) tbl
  have hj_phi : ∀ x, phi j x = Part.some (f x) := by
    intro x
    by_cases hlt : x < x₀
    · have hlen : x < tbl.length := by simp [tbl, hlt]
      rw [phi_patchCode_lt hePatch (smnCode p cStar) tbl hlen]
      simp [tbl]
    · have hge : tbl.length ≤ x := by simp [tbl]; omega
      rw [phi_patchCode_ge hePatch (smnCode p cStar) tbl hge]
      exact hslice_ge x (Nat.le_of_not_lt hlt)
  -- Step 4: Verify `r (x, Φ_j(x)) < Φ_i(x)` for all `x ≥ max x₀ (max cStar (Nat.pair (smnCode p cStar) (encode tbl)))`.
  let N := max x₀ (max cStar (Nat.pair (smnCode p cStar) (encode tbl)))
  refine ⟨j, hj_phi, N, fun x hx => ?_⟩
  have hxx0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hxc : cStar ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxpair : Nat.pair (smnCode p cStar) (encode tbl) ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hdom_i : (M.step i x).Dom := (M.dom_iff i x).mp (by rw [hi x]; exact Part.some_dom _)
  rcases Part.dom_iff_mem.mp hdom_i with ⟨ti, hti⟩
  have hstep_i : M.step i x = Part.some ti := Part.eq_some_iff.mpr hti
  have hdom_s : (M.step (smnCode p cStar) x).Dom :=
    (M.dom_iff (smnCode p cStar) x).mp (by rw [hslice_ge x hxx0]; exact Part.some_dom _)
  rcases Part.dom_iff_mem.mp hdom_s with ⟨ts, hts⟩
  have hstep_s : M.step (smnCode p cStar) x = Part.some ts := Part.eq_some_iff.mpr hts
  rcases patchCode_step_le M ePatch hePatch hxpair hstep_s with ⟨tj, hstep_j, htj_le⟩
  refine ⟨ti, tj, hstep_i, hstep_j, ?_⟩
  -- Show `R' x ts < ti` using the fact that `i` was NOT cancelled at `x`!
  have hmsm_dom : (maxStepMatching M p i x (x + 1)).Dom := by
    apply maxStepMatching_dom
    intro c' _ _
    apply (M.dom_iff (smnCode p c') x).mp
    rw [phi_smnCode, hp]
    exact speedupBody_total_of_fixed_point M R' hp c' x
  rcases Part.dom_iff_mem.mp hmsm_dom with ⟨bx, hbx⟩
  have hts_le_bx : ts ≤ bx :=
    le_of_mem_maxStepMatching M hbx (Nat.lt_succ_of_le hxc) (by simp [cStar]) hstep_s
  have hi_notC : i ∉ canonicalCancelList M R' hp x := by
    intro hmem
    rcases mem_canonicalCancelList_imp M R' hp hmem with ⟨z, _, b, hcz⟩
    exact hi_never z b hcz
  have hi_lt_x : i < x := by omega
  have hnot_le : M.stepLeBool i x (R' x bx) = false := by
    cases hch : canonicalChoice M R' hp x with
    | none =>
      exact speedupFind_none_spec M R' (hch ▸ canonicalChoice_mem M R' hp x) i (Nat.zero_le i)
        (by simpa using hi_lt_x) hi_notC bx hbx
    | some pair =>
      have hge_i1 : i + 1 ≤ pair.1 := by
        by_contra hlt
        exact hstab x hxx0 pair.1 (Nat.lt_of_not_ge hlt) pair.2 hch
      exact speedupFind_some_min M R' (hch ▸ canonicalChoice_mem M R' hp x) i (Nat.zero_le i)
        (by omega) hi_notC bx hbx
  have hR'_lt_ti : R' x bx < ti := by
    by_contra hle
    have htrue : M.stepLeBool i x (R' x bx) = true :=
      (M.stepLeBool_iff i x (R' x bx)).mpr ⟨ti, Nat.le_of_not_lt hle, hstep_i⟩
    rw [hnot_le] at htrue
    exact absurd htrue (by decide)
  calc
    r (x, tj) ≤ monoSpeedupEnv r x tj := le_monoSpeedupEnv r x tj
    _ ≤ monoSpeedupEnv r x (patchOverhead M ePatch hePatch x ts) :=
        monoSpeedupEnv_mono_y r htj_le
    _ = R' x ts := rfl
    _ ≤ R' x bx := hR'_mono hts_le_bx
    _ < ti := hR'_lt_ti

/-- **Immediate Corollary (`blum67_no_optimal_algorithm`):**
For every Blum complexity measure `M` and every total computable speedup `r : ℕ × ℕ → ℕ`, there
exists a total computable `0/1`-valued function `f` that admits NO `r`-optimal algorithm in `M`. -/
theorem blum67_no_optimal_algorithm (M : BlumMeasure) {r : ℕ × ℕ → ℕ} (hr : Computable r) :
    ∃ f : ℕ → ℕ, Computable f ∧ (∀ x, f x ≤ 1) ∧
      ¬ ∃ i : ℕ, (∀ x, phi i x = Part.some (f x)) ∧
        ∀ j : ℕ, (∀ x, phi j x = Part.some (f x)) →
          ∀ N : ℕ, ∃ x ≥ N, ∀ ti tj,
            M.step i x = Part.some ti → M.step j x = Part.some tj → ti ≤ r (x, tj) := by
  rcases blum67_speedup_theorem M hr with ⟨f, hf, h01, hsp⟩
  refine ⟨f, hf, h01, ?_⟩
  rintro ⟨i, hi, hopt⟩
  rcases hsp i hi with ⟨j, hj, N, hN⟩
  rcases hopt j hj N with ⟨x, hx, hle⟩
  rcases hN x hx with ⟨ti, tj, hti, htj, hlt⟩
  have := hle ti tj hti htj
  omega

/-! ## Section 4: Flagship Theorem 3 — Sharpness Counterexamples & Kernel-Checked Witnesses -/

/-- Exact `evalnStepMeasure` step count for `Nat.Partrec.Code.zero`: `x + 1` on every input `x`. -/
theorem evalnStep_zero_exact (x : ℕ) :
    evalnStepMeasure.step (encode Nat.Partrec.Code.zero) x = Part.some (x + 1) := by
  apply (evalnStepCheck_iff (encode Nat.Partrec.Code.zero) x (x + 1)).mp
  simp only [evalnStepCheck, ofNat_encode]
  have h1 : (Nat.Partrec.Code.evaln (x + 1) Nat.Partrec.Code.zero x).isSome = true := by
    simp [Nat.Partrec.Code.evaln]
  have h0 : (Nat.Partrec.Code.evaln x Nat.Partrec.Code.zero x).isSome = false := by
    by_contra hne
    rcases Option.isSome_iff_exists.mp (Bool.eq_true_of_not_eq_false hne) with ⟨v, hv⟩
    exact Nat.lt_irrefl x (Nat.Partrec.Code.evaln_bound hv)
  simp [h1, h0]

/-- Exact `evalnStepMeasure` step count for `Nat.Partrec.Code.succ`: `x + 1` on every input `x`. -/
theorem evalnStep_succ_exact (x : ℕ) :
    evalnStepMeasure.step (encode Nat.Partrec.Code.succ) x = Part.some (x + 1) := by
  apply (evalnStepCheck_iff (encode Nat.Partrec.Code.succ) x (x + 1)).mp
  simp only [evalnStepCheck, ofNat_encode]
  have h1 : (Nat.Partrec.Code.evaln (x + 1) Nat.Partrec.Code.succ x).isSome = true := by
    simp [Nat.Partrec.Code.evaln]
  have h0 : (Nat.Partrec.Code.evaln x Nat.Partrec.Code.succ x).isSome = false := by
    by_contra hne
    rcases Option.isSome_iff_exists.mp (Bool.eq_true_of_not_eq_false hne) with ⟨v, hv⟩
    exact Nat.lt_irrefl x (Nat.Partrec.Code.evaln_bound hv)
  simp [h1, h0]

/-- **Sharpness 1a (Constant Function Has Exact Optimal Program):**
In `evalnStepMeasure`, `Code.zero` computes the constant `0` function `fun _ => 0` in the exact
global minimum step count `x + 1` on EVERY input `x`. Consequently, Blum's Speed-Up fails for
`fun _ => 0` whenever `∀ x y, y ≤ r (x, y)` (demonstrating that Speed-Up genuinely requires
diagonal construction and fails on trivial functions). -/
theorem evalnStep_zero_no_speedup {r : ℕ × ℕ → ℕ} (hr : ∀ x y, y ≤ r (x, y)) :
    (∀ x, phi (encode Nat.Partrec.Code.zero) x = Part.some 0) ∧
    (∀ j x t, evalnStepMeasure.step j x = Part.some t →
      evalnStepMeasure.step (encode Nat.Partrec.Code.zero) x = Part.some (x + 1) ∧ x + 1 ≤ t) ∧
    ¬ (∀ i : ℕ, (∀ x, phi i x = Part.some 0) →
        ∃ j : ℕ, (∀ x, phi j x = Part.some 0) ∧
          ∃ N : ℕ, ∀ x ≥ N, ∃ ti tj,
            evalnStepMeasure.step i x = Part.some ti ∧
            evalnStepMeasure.step j x = Part.some tj ∧ r (x, tj) < ti) := by
  refine ⟨fun x => by simp [phi, Nat.Partrec.Code.eval]; rfl,
    fun j x t ht => ⟨evalnStep_zero_exact x, evalnStep_ge_succ j x t ht⟩, ?_⟩
  intro hsp
  rcases hsp (encode Nat.Partrec.Code.zero) (fun x => by simp [phi, Nat.Partrec.Code.eval]; rfl) with
    ⟨j, _, N, hN⟩
  rcases hN N le_rfl with ⟨ti, tj, hti, htj, hlt⟩
  rw [evalnStep_zero_exact N] at hti
  have hti_eq : N + 1 = ti := by simpa [Part.some_inj] using hti
  have htj_ge : N + 1 ≤ tj := evalnStep_ge_succ j N tj htj
  have hr_ge : tj ≤ r (N, tj) := hr N tj
  omega

/-- **Sharpness 1b (General Pointwise-Optimal Program Obstruction):**
In ANY Blum complexity measure `M`, if a program `eStar` computing `f` attains the pointwise
minimum step count among programs for `f`, then `f` cannot satisfy Blum's Speed-Up property for
any `r` with `∀ x y, y ≤ r (x, y)`. -/
theorem pointwise_optimal_no_speedup (M : BlumMeasure) (f : ℕ → ℕ) (eStar : ℕ)
    (heStar : ∀ x, phi eStar x = Part.some (f x))
    (hmin : ∀ j x tStar tj, (∀ y, phi j y = Part.some (f y)) →
      M.step eStar x = Part.some tStar → M.step j x = Part.some tj → tStar ≤ tj)
    {r : ℕ × ℕ → ℕ} (hr : ∀ x y, y ≤ r (x, y)) :
    ¬ (∀ i : ℕ, (∀ x, phi i x = Part.some (f x)) →
        ∃ j : ℕ, (∀ x, phi j x = Part.some (f x)) ∧
          ∃ N : ℕ, ∀ x ≥ N, ∃ ti tj,
            M.step i x = Part.some ti ∧ M.step j x = Part.some tj ∧ r (x, tj) < ti) := by
  intro hsp
  rcases hsp eStar heStar with ⟨j, hj, N, hN⟩
  rcases hN N le_rfl with ⟨ti, tj, hti, htj, hlt⟩
  have hle := hmin j N ti tj hj hti htj
  have hr_ge := hr N tj
  omega

/-- **Sharpness 2 (Irreducibility of the Almost-Everywhere Quantifier `∃ N, ∀ x ≥ N`):**
In EVERY Blum complexity measure `M`, for EVERY computable function `f : ℕ → ℕ` (including the
speed-up functions of `blum67_speedup_theorem`), EVERY `r` with `∀ x y, y ≤ r (x, y)`, and EVERY
chosen input `x₀ : ℕ`, there exists a program `i₀` computing `f` such that NO program `j`
computing `f` can satisfy `r (x, Φ_j(x)) < Φ_{i₀}(x)` on ALL inputs `x` simultaneously (specifically
failing at `x₀`). Thus the almost-everywhere quantifier in Blum's Speed-Up Theorem is sharp. -/
theorem ae_quantifier_necessary (M : BlumMeasure) {f : ℕ → ℕ} (hf : Computable f)
    {r : ℕ × ℕ → ℕ} (hr : ∀ x y, y ≤ r (x, y)) (x₀ : ℕ) :
    ∃ i₀ : ℕ, (∀ x, phi i₀ x = Part.some (f x)) ∧
      ∀ j : ℕ, (∀ x, phi j x = Part.some (f x)) →
        ¬ (∀ x, ∃ ti tj, M.step i₀ x = Part.some ti ∧ M.step j x = Part.some tj ∧ r (x, tj) < ti) := by
  classical
  rcases phi_exists_code hf.partrec with ⟨e₀, he₀⟩
  have hdom0 : (M.step e₀ x₀).Dom :=
    (M.dom_iff e₀ x₀).mp (by rw [he₀]; exact Part.some_dom _)
  rcases Part.dom_iff_mem.mp hdom0 with ⟨t₀, ht₀⟩
  have hex : ∃ t : ℕ, ∃ i : ℕ, (∀ x, phi i x = Part.some (f x)) ∧ M.step i x₀ = Part.some t :=
    ⟨t₀, e₀, fun x => by rw [he₀]; rfl, Part.eq_some_iff.mpr ht₀⟩
  let tMin := Nat.find hex
  rcases Nat.find_spec hex with ⟨i₀, hi₀, hstep_i₀⟩
  refine ⟨i₀, hi₀, fun j hj hall => ?_⟩
  rcases hall x₀ with ⟨ti, tj, hti, htj, hlt⟩
  rw [hstep_i₀] at hti
  have hti_eq : tMin = ti := by simpa [Part.some_inj] using hti
  have hmin_le : tMin ≤ tj := Nat.find_min' hex ⟨j, hj, htj⟩
  have hr_ge : tj ≤ r (x₀, tj) := hr x₀ tj
  omega

/-- Direct `Nat.Partrec.Code`-level step decider for kernel-executable evaluation without
well-founded `ofNatCode` decoding overhead. -/
def evalnCodeStepCheck (c : Nat.Partrec.Code) (x t : ℕ) : Bool :=
  match t with
  | 0 => false
  | t' + 1 =>
    (Nat.Partrec.Code.evaln (t' + 1) c x).isSome &&
      !(Nat.Partrec.Code.evaln t' c x).isSome

/-- `evalnStepCheck (encode c) x t` equals `evalnCodeStepCheck c x t`. -/
theorem evalnStepCheck_encode (c : Nat.Partrec.Code) (x t : ℕ) :
    evalnStepCheck (encode c) x t = evalnCodeStepCheck c x t := by
  cases t <;> simp [evalnStepCheck, evalnCodeStepCheck]

/-- Exact `evalnStepCheck` reductions on base codes `0, 1, 2, 3`. -/
theorem evalnStepCheck_base_eq (x t : ℕ) :
    evalnStepCheck 0 x t = evalnCodeStepCheck .zero x t ∧
    evalnStepCheck 1 x t = evalnCodeStepCheck .succ x t ∧
    evalnStepCheck 2 x t = evalnCodeStepCheck .left x t ∧
    evalnStepCheck 3 x t = evalnCodeStepCheck .right x t := by
  have h0 : ofNat Nat.Partrec.Code 0 = .zero := by
    rw [Nat.Partrec.Code.ofNatCode_eq]; simp [Nat.Partrec.Code.ofNatCode]
  have h1 : ofNat Nat.Partrec.Code 1 = .succ := by
    rw [Nat.Partrec.Code.ofNatCode_eq]; simp [Nat.Partrec.Code.ofNatCode]
  have h2 : ofNat Nat.Partrec.Code 2 = .left := by
    rw [Nat.Partrec.Code.ofNatCode_eq]; simp [Nat.Partrec.Code.ofNatCode]
  have h3 : ofNat Nat.Partrec.Code 3 = .right := by
    rw [Nat.Partrec.Code.ofNatCode_eq]; simp [Nat.Partrec.Code.ofNatCode]
  cases t <;> simp [evalnStepCheck, evalnCodeStepCheck, h0, h1, h2, h3]

/-- Closed-form step count of `evalnCodeStepCheck` on the four base codes `zero`, `succ`, `left`,
and `right`: each halts at exact fuel `x + 1`. -/
theorem evalnCodeStepCheck_base (c : Nat.Partrec.Code)
    (hc : c = .zero ∨ c = .succ ∨ c = .left ∨ c = .right) (x t : ℕ) :
    evalnCodeStepCheck c x t = decide (t = x + 1) := by
  have hevaln : ∀ k, (Nat.Partrec.Code.evaln k c x).isSome = decide (x < k) := by
    intro k
    cases k with
    | zero => simp [Nat.Partrec.Code.evaln]
    | succ k' =>
      rcases hc with rfl | rfl | rfl | rfl <;>
        (by_cases h : x ≤ k' <;> simp [Nat.Partrec.Code.evaln, h, Nat.lt_succ_iff])
  cases t with
  | zero => simp [evalnCodeStepCheck]
  | succ t' =>
    simp only [evalnCodeStepCheck, hevaln]
    by_cases h1 : x < t' + 1 <;> by_cases h2 : x < t' <;> simp [h1, h2] <;> omega

/-- Concrete kernel-checked `evalnCodeStepCheck` witnesses on `Code.zero`, `Code.succ`,
`Code.comp Code.succ Code.succ`, and `Code.pair Code.zero Code.succ` at `x = 0, 1, 2, 3`. -/
theorem concrete_evalnCodeStepCheck_decide :
    (evalnCodeStepCheck Nat.Partrec.Code.zero 0 1 = true ∧
      evalnCodeStepCheck Nat.Partrec.Code.zero 1 2 = true ∧
      evalnCodeStepCheck Nat.Partrec.Code.zero 2 3 = true ∧
      evalnCodeStepCheck Nat.Partrec.Code.zero 3 4 = true) ∧
    (evalnCodeStepCheck Nat.Partrec.Code.succ 0 1 = true ∧
      evalnCodeStepCheck Nat.Partrec.Code.succ 1 2 = true ∧
      evalnCodeStepCheck Nat.Partrec.Code.succ 2 3 = true ∧
      evalnCodeStepCheck Nat.Partrec.Code.succ 3 4 = true) ∧
    (evalnCodeStepCheck (Nat.Partrec.Code.comp Nat.Partrec.Code.succ Nat.Partrec.Code.succ) 0 2 = true ∧
      evalnCodeStepCheck (Nat.Partrec.Code.comp Nat.Partrec.Code.succ Nat.Partrec.Code.succ) 1 3 = true ∧
      evalnCodeStepCheck (Nat.Partrec.Code.comp Nat.Partrec.Code.succ Nat.Partrec.Code.succ) 2 4 = true ∧
      evalnCodeStepCheck (Nat.Partrec.Code.comp Nat.Partrec.Code.succ Nat.Partrec.Code.succ) 3 5 = true) ∧
    (evalnCodeStepCheck (Nat.Partrec.Code.pair Nat.Partrec.Code.zero Nat.Partrec.Code.succ) 0 1 = true ∧
      evalnCodeStepCheck (Nat.Partrec.Code.pair Nat.Partrec.Code.zero Nat.Partrec.Code.succ) 1 2 = true ∧
      evalnCodeStepCheck (Nat.Partrec.Code.pair Nat.Partrec.Code.zero Nat.Partrec.Code.succ) 2 3 = true ∧
      evalnCodeStepCheck (Nat.Partrec.Code.pair Nat.Partrec.Code.zero Nat.Partrec.Code.succ) 3 4 = true) := by
  simp [evalnCodeStepCheck, Nat.Partrec.Code.evaln]

/-- Lifted `evalnStepCheck` witnesses on encoded `Nat.Partrec.Code` programs at `x = 0, 1, 2, 3`. -/
theorem concrete_evalnStepCheck_witnesses :
    (evalnStepCheck (encode Nat.Partrec.Code.zero) 0 1 = true ∧
      evalnStepCheck (encode Nat.Partrec.Code.zero) 1 2 = true ∧
      evalnStepCheck (encode Nat.Partrec.Code.zero) 2 3 = true ∧
      evalnStepCheck (encode Nat.Partrec.Code.zero) 3 4 = true) ∧
    (evalnStepCheck (encode Nat.Partrec.Code.succ) 0 1 = true ∧
      evalnStepCheck (encode Nat.Partrec.Code.succ) 1 2 = true ∧
      evalnStepCheck (encode Nat.Partrec.Code.succ) 2 3 = true ∧
      evalnStepCheck (encode Nat.Partrec.Code.succ) 3 4 = true) ∧
    (evalnStepCheck (encode (Nat.Partrec.Code.comp Nat.Partrec.Code.succ Nat.Partrec.Code.succ)) 0 2 = true ∧
      evalnStepCheck (encode (Nat.Partrec.Code.comp Nat.Partrec.Code.succ Nat.Partrec.Code.succ)) 1 3 = true ∧
      evalnStepCheck (encode (Nat.Partrec.Code.comp Nat.Partrec.Code.succ Nat.Partrec.Code.succ)) 2 4 = true ∧
      evalnStepCheck (encode (Nat.Partrec.Code.comp Nat.Partrec.Code.succ Nat.Partrec.Code.succ)) 3 5 = true) ∧
    (evalnStepCheck (encode (Nat.Partrec.Code.pair Nat.Partrec.Code.zero Nat.Partrec.Code.succ)) 0 1 = true ∧
      evalnStepCheck (encode (Nat.Partrec.Code.pair Nat.Partrec.Code.zero Nat.Partrec.Code.succ)) 1 2 = true ∧
      evalnStepCheck (encode (Nat.Partrec.Code.pair Nat.Partrec.Code.zero Nat.Partrec.Code.succ)) 2 3 = true ∧
      evalnStepCheck (encode (Nat.Partrec.Code.pair Nat.Partrec.Code.zero Nat.Partrec.Code.succ)) 3 4 = true) := by
  simpa only [evalnStepCheck_encode] using concrete_evalnCodeStepCheck_decide

/-- Kernel-executable finite-prefix simulator of Blum's cancellation step using the verified exact
step-check function `fun _ x t => decide (t = x + 1)` of base codes `0..3` (`zero`, `succ`,
`left`, `right`). -/
def cancelStep (g : ℕ → ℕ) (x : ℕ) (C : List ℕ) : Option ℕ × List ℕ :=
  let cand := findBelow (fun (p : ℕ × List ℕ) e =>
    !p.2.elem e && anyBelow (fun q : ℕ × ℕ => fun t => decide (t = q.2 + 1))
      (e, p.1) (g p.1 + 1)) (x, C) (x + 1)
  match cand with
  | some e => (some e, e :: C)
  | none => (none, C)

/-- Pure `rfl`/`decide` witness simulating finite prefixes `x = 0, 1, 2, 3` of Blum's
diagonalization and cancellation list with budget `g(x) = x + 1`. -/
theorem concrete_cancelStep_prefix_decide :
    let s0 := cancelStep (fun x => x + 1) 0 []
    let s1 := cancelStep (fun x => x + 1) 1 s0.2
    let s2 := cancelStep (fun x => x + 1) 2 s1.2
    let s3 := cancelStep (fun x => x + 1) 3 s2.2
    s0 = (some 0, [0]) ∧
    s1 = (some 1, [1, 0]) ∧
    s2 = (some 2, [2, 1, 0]) ∧
    s3 = (some 3, [3, 2, 1, 0]) := by
  decide

/-- Exact correspondence: `diagChosen` and `diagCancelList` on the live `evalnStepMeasure` with
budget `g(x) = x + 1` cancel codes `0, 1, 2, 3` on stages `x = 0, 1, 2, 3`. -/
theorem concrete_blum_cancellation_prefix_witnesses :
    diagChosen evalnStepMeasure (fun x => x + 1) 0 = some 0 ∧
    diagChosen evalnStepMeasure (fun x => x + 1) 1 = some 1 ∧
    diagChosen evalnStepMeasure (fun x => x + 1) 2 = some 2 ∧
    diagChosen evalnStepMeasure (fun x => x + 1) 3 = some 3 ∧
    diagCancelList evalnStepMeasure (fun x => x + 1) 4 = [3, 2, 1, 0] := by
  have hstep_eq : ∀ e ≤ 3, ∀ x b,
      evalnStepMeasure.stepLeBool e x b =
        anyBelow (fun q : ℕ × ℕ => fun t => decide (t = q.2 + 1)) (e, x) (b + 1) := by
    intro e he x b
    change anyBelow (fun p : ℕ × ℕ => evalnStepCheck p.1 p.2) (e, x) (b + 1) =
      anyBelow (fun q : ℕ × ℕ => fun t => decide (t = q.2 + 1)) (e, x) (b + 1)
    induction (b + 1) with
    | zero => rfl
    | succ k ih =>
      simp only [anyBelow, ih]
      have hb := evalnStepCheck_base_eq x k
      match e, he with
      | 0, _ => rw [hb.1, evalnCodeStepCheck_base .zero (Or.inl rfl)]
      | 1, _ => rw [hb.2.1, evalnCodeStepCheck_base .succ (Or.inr (Or.inl rfl))]
      | 2, _ => rw [hb.2.2.1, evalnCodeStepCheck_base .left (Or.inr (Or.inr (Or.inl rfl)))]
      | 3, _ => rw [hb.2.2.2, evalnCodeStepCheck_base .right (Or.inr (Or.inr (Or.inr rfl)))]
  have hcand_eq : ∀ x ≤ 3, ∀ C,
      diagCand evalnStepMeasure (fun n => n + 1) x C = (cancelStep (fun n => n + 1) x C).1 := by
    intro x hx C
    unfold diagCand cancelStep
    have hfb : ∀ n ≤ 4,
        findBelow (fun (p : ℕ × List ℕ) e => !p.2.elem e && evalnStepMeasure.stepLeBool e p.1 (p.1 + 1))
          (x, C) n =
        findBelow (fun (p : ℕ × List ℕ) e => !p.2.elem e &&
          anyBelow (fun q : ℕ × ℕ => fun t => decide (t = q.2 + 1)) (e, p.1) (p.1 + 1 + 1))
          (x, C) n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [findBelow, ih (Nat.le_of_succ_le hn), hstep_eq k (by omega) x (x + 1)]
    have h1 := hfb (x + 1) (by omega)
    dsimp only at h1 ⊢
    rw [h1]
    cases findBelow (fun (p : ℕ × List ℕ) e => !p.2.elem e &&
        anyBelow (fun q : ℕ × ℕ => fun t => decide (t = q.2 + 1)) (e, p.1) (p.1 + 1 + 1))
        (x, C) (x + 1) <;> rfl
  rcases concrete_cancelStep_prefix_decide with ⟨hs0, hs1, hs2, hs3⟩
  have h0 : diagChosen evalnStepMeasure (fun x => x + 1) 0 = some 0 := by
    rw [diagChosen, diagCancelList, hcand_eq 0 (by omega) [], hs0]
  have hl1 : diagCancelList evalnStepMeasure (fun x => x + 1) 1 = [0] := by
    change (match diagChosen evalnStepMeasure (fun x => x + 1) 0 with
      | some e => e :: diagCancelList evalnStepMeasure (fun x => x + 1) 0
      | none => diagCancelList evalnStepMeasure (fun x => x + 1) 0) = [0]
    rw [h0]; rfl
  have hs1' : cancelStep (fun x => x + 1) 1 [0] = (some 1, [1, 0]) := by
    simpa [hs0] using hs1
  have h1 : diagChosen evalnStepMeasure (fun x => x + 1) 1 = some 1 := by
    rw [diagChosen, hl1, hcand_eq 1 (by omega) [0], hs1']
  have hl2 : diagCancelList evalnStepMeasure (fun x => x + 1) 2 = [1, 0] := by
    change (match diagChosen evalnStepMeasure (fun x => x + 1) 1 with
      | some e => e :: diagCancelList evalnStepMeasure (fun x => x + 1) 1
      | none => diagCancelList evalnStepMeasure (fun x => x + 1) 1) = [1, 0]
    rw [h1, hl1]
  have hs2' : cancelStep (fun x => x + 1) 2 [1, 0] = (some 2, [2, 1, 0]) := by
    simpa [hs0, hs1'] using hs2
  have h2 : diagChosen evalnStepMeasure (fun x => x + 1) 2 = some 2 := by
    rw [diagChosen, hl2, hcand_eq 2 (by omega) [1, 0], hs2']
  have hl3 : diagCancelList evalnStepMeasure (fun x => x + 1) 3 = [2, 1, 0] := by
    change (match diagChosen evalnStepMeasure (fun x => x + 1) 2 with
      | some e => e :: diagCancelList evalnStepMeasure (fun x => x + 1) 2
      | none => diagCancelList evalnStepMeasure (fun x => x + 1) 2) = [2, 1, 0]
    rw [h2, hl2]
  have hs3' : cancelStep (fun x => x + 1) 3 [2, 1, 0] = (some 3, [3, 2, 1, 0]) := by
    simpa [hs0, hs1', hs2'] using hs3
  have h3 : diagChosen evalnStepMeasure (fun x => x + 1) 3 = some 3 := by
    rw [diagChosen, hl3, hcand_eq 3 (by omega) [2, 1, 0], hs3']
  have hl4 : diagCancelList evalnStepMeasure (fun x => x + 1) 4 = [3, 2, 1, 0] := by
    change (match diagChosen evalnStepMeasure (fun x => x + 1) 3 with
      | some e => e :: diagCancelList evalnStepMeasure (fun x => x + 1) 3
      | none => diagCancelList evalnStepMeasure (fun x => x + 1) 3) = [3, 2, 1, 0]
    rw [h3, hl3]
  exact ⟨h0, h1, h2, h3, hl4⟩

end PNP.Blum67
