/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Borodin72GapOperatorCore
import PNP.Borodin72GapConstructionCore

/-!
# Borodin (1972) Gap vs. Hierarchy Sharpness: Honesty, Paradox Resolution & Concrete Witnesses

This module proves the exact theoretical resolution between Borodin's Gap Theorem (arbitrarily
huge empty complexity intervals `C_Φ(t) = C_Φ(r ∘ t)`) and the Time/Space Hierarchy Theorems
(strict separation `C_Φ(t) ⊊ C_Φ(D ∘ t)` for time-constructible / honest bounds), together with
sharpness counterexamples and kernel-checked `rfl`/`decide` witnesses:

1. **Flagship Theorem 3 — Honesty Breaks Borodin Gaps (`honest_strict_hierarchy`,
   `gapBound_not_honest`, `borodin72_gap_vs_honesty_paradox_resolution`):**
   - Defines `g`-honest / self-clocked bounds (`IsHonest M g t`: `∃ e, ComputesTotal e t ∧
     ∀^∞ x, Φ_e(x) ≤ g (x, t x)`) and the time-constructibility specialization
     `IsSelfClocked M t := IsHonest M (fun p => p.2) t`.
   - Constructs the direct diagonalizer `diagFun M t` via `Nat.unpair x`, proving unconditionally
     `diagFun M t ∉ ComplexityClass M t` without any padding hypothesis.
   - Compiles ONE fixed universal diagonalizer code `uDiagCode M : Nat.Partrec.Code` with
     `diagIdx M e := (Code.curry (uDiagCode M) e).encodeCode` and constructs the universal
     computable diagonalization overhead `honestDiagBound M g : ℕ × ℕ → ℕ` (independent of `t`!).
   - Proves **`honest_strict_hierarchy`**: EVERY `g`-honest bound `t` obeys strict separation
     `ComplexityClass M t ⊂ ComplexityClass M (fun x => honestDiagBound M g (x, t x))`.
   - Deduces **`gapBound_not_honest`** and **`gapBound_infinitely_often_slow`**: whenever `r`
     dominates `honestDiagBound M g`, Borodin's `gapBound M r f` is provably NOT `g`-honest
     (every program computing `gapBound M r f` exceeds `g (x, gapBound M r f x)` infinitely often).
   - Resolves the apparent paradox cleanly: Borodin gaps exist ONLY for wildly non-constructible
     bounds whose computation cost dwarfs `r (x, t x)`, whereas every honest / time-constructible
     bound obeys strict diagonal hierarchy separation.

2. **Flagship Theorem 4 — Sharpness Counterexamples & Kernel-Checked `rfl`/`decide` Witnesses:**
   - **(a) Concrete Finite-Prefix Gap Computation (`rfl`/`decide`):** Evaluates `findGapLevel`
     and `findGapIndex` concretely on finite runtime tables (`sampleExpTable` with `r (x, y) = 2^y`
     on `x = 0, 1, 2, 3`, plus `worstCaseLinearTable` with `r (x, y) = 2 * y + 1` saturating the
     exact worst-case `x + 2` iterations) and verifies collision avoidance by kernel `rfl`/`decide`.
   - **(b) Floor Necessity & Pigeonhole Tightness (`zero_bound_fails_hasGap`,
     `gapBound_above_exp_and_sq_floors`, `pigeonhole_x_plus_two_sharp`):**
     * Constructs the concrete Blum measure `zeroAtZeroMeasure` with `0 ∈ cost 0 0` and proves
       constant `t = 0` fails `HasGap`, whereas `gapBound` succeeds above arbitrary floors `2^x`
       and `x^2`.
     * Proves `x + 2` in `exists_gap_level` is strictly sharp for every `x : ℕ`: an explicit
       adversarial table makes all `x + 1` iterates `m = 0, ..., x` collide.
-/

namespace PNP.Borodin72GapVsHierarchySharpnessTheorem

open Nat.Partrec (Code)
open PNP.Borodin72GapOperatorCore
open PNP.Borodin72GapConstructionCore

/-- Composition helper with pointwise equality, avoiding `whnf` unfolding during unification. -/
private theorem computable_comp_eq {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : β → γ} {g : α → β} {h : α → γ}
    (hf : Computable f) (hg : Computable g) (heq : ∀ a, f (g a) = h a) : Computable h :=
  (hf.comp hg).of_eq heq

/-! ## Section 1: `g`-Honest / Self-Clocked Bounds and Direct Diagonalizer -/

/-- A resource bound `t : ℕ → ℕ` is `g`-honest (self-clocked up to `g`) in Blum measure `M` iff
there exists a program index `e` computing `t` whose cost satisfies `Φ_e(x) ≤ g (x, t x)` for all
sufficiently large `x`. -/
def IsHonest (M : BlumMeasure) (g : ℕ × ℕ → ℕ) (t : ℕ → ℕ) : Prop :=
  ∃ e : ℕ, ComputesTotal e t ∧ ∃ N : ℕ, ∀ x ≥ N, costLe M e x (g (x, t x))

/-- Time-constructible / `id`-honest specialization (`g (x, y) = y`): `t` is computed by some
program `e` with `Φ_e(x) ≤ t(x)` for all sufficiently large `x`. -/
def IsSelfClocked (M : BlumMeasure) (t : ℕ → ℕ) : Prop :=
  IsHonest M (fun p => p.2) t

/-- Stepwise option probe for the direct diagonalizer at `(x, y)` with fuel `k`:
if program `e = (Nat.unpair x).1` does NOT halt on `x` within cost `y`, immediately emits `some 0`;
otherwise simulates `ofNatCode e` on `x` for fuel `k` and adds `1` to the output. -/
def diagProbe (M : BlumMeasure) (p : ℕ × ℕ) (k : ℕ) : Option ℕ :=
  let e := (Nat.unpair p.1).1
  if leCheckOf M.check e p.1 p.2 then
    (Code.evaln k (Code.ofNatCode e) p.1).map (· + 1)
  else
    some 0

/-- Partial diagonalization step `diagPart M p := Nat.rfindOpt (diagProbe M p)`. -/
def diagPart (M : BlumMeasure) (p : ℕ × ℕ) : Part ℕ :=
  Nat.rfindOpt (diagProbe M p)

/-- Totality of `diagPart M p`: always converges by Blum Axiom 1 (`M.dom_iff`). -/
theorem diagPart_dom (M : BlumMeasure) (p : ℕ × ℕ) : (diagPart M p).Dom := by
  rw [diagPart, Nat.rfindOpt_dom]
  by_cases hchk : leCheckOf M.check (Nat.unpair p.1).1 p.1 p.2 = true
  · have hle : costLe M (Nat.unpair p.1).1 p.1 p.2 :=
      (leCheckOf_eq_true_iff M _ _ _).mp hchk
    obtain ⟨s, hs, _⟩ := hle
    have hdom_cost : (M.cost (Nat.unpair p.1).1 p.1).Dom := Part.dom_iff_mem.mpr ⟨s, hs⟩
    have hdom_phi : (phi (Nat.unpair p.1).1 p.1).Dom := (M.dom_iff _ _).mp hdom_cost
    obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hdom_phi
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hv
    refine ⟨k, v + 1, ?_⟩
    simp only [diagProbe, hchk, ↓reduceIte]
    change (Code.evaln k (Code.ofNatCode (Nat.unpair p.1).1) p.1).map (· + 1) = some (v + 1)
    rw [show Code.evaln k (Code.ofNatCode (Nat.unpair p.1).1) p.1 = some v from hk]
    rfl
  · refine ⟨0, 0, ?_⟩
    simp [diagProbe, hchk]

/-- Total diagonalization step function `diagStep M x y : ℕ`. -/
def diagStep (M : BlumMeasure) (x y : ℕ) : ℕ :=
  (diagPart M (x, y)).get (diagPart_dom M (x, y))

/-- Exact value of `diagStep` when program `e = (Nat.unpair x).1` halts with cost `≤ y` and
output `v`: `diagStep M x y = v + 1`. -/
theorem diagStep_eq_succ_of_costLe (M : BlumMeasure) {x y v : ℕ}
    (hle : costLe M (Nat.unpair x).1 x y)
    (hphi : phi (Nat.unpair x).1 x = Part.some v) :
    diagStep M x y = v + 1 := by
  have hmem : diagStep M x y ∈ diagPart M (x, y) := Part.get_mem (diagPart_dom M (x, y))
  rw [diagPart] at hmem
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hmem
  have hchk : leCheckOf M.check (Nat.unpair x).1 x y = true :=
    (leCheckOf_eq_true_iff M _ _ _).mpr hle
  simp only [diagProbe, hchk, ↓reduceIte] at hk
  cases hev : Code.evaln k (Code.ofNatCode (Nat.unpair x).1) x with
  | none =>
    change Option.map (· + 1) (Code.evaln k (Code.ofNatCode (Nat.unpair x).1) x) = some _ at hk
    rw [hev] at hk
    cases hk
  | some w =>
    change Option.map (· + 1) (Code.evaln k (Code.ofNatCode (Nat.unpair x).1) x) = some _ at hk
    rw [hev] at hk
    simp only [Option.map_some, Option.some.injEq] at hk
    have hwsound : w ∈ phi (Nat.unpair x).1 x := Code.evaln_sound hev
    rw [hphi, Part.mem_some_iff] at hwsound
    omega

/-- `diagProbe M` is binary computable. -/
theorem computable₂_diagProbe (M : BlumMeasure) : Computable₂ (diagProbe M) := by
  have he : Computable (fun q : (ℕ × ℕ) × ℕ => (Nat.unpair q.1.1).1) :=
    (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))).to_comp
  have hx : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.1) :=
    Computable.fst.comp Computable.fst
  have hy : Computable (fun q : (ℕ × ℕ) × ℕ => q.1.2) :=
    Computable.snd.comp Computable.fst
  have hk : Computable (fun q : (ℕ × ℕ) × ℕ => q.2) := Computable.snd
  have hcond : Computable (fun q : (ℕ × ℕ) × ℕ =>
      leCheckOf M.check (Nat.unpair q.1.1).1 q.1.1 q.1.2) :=
    computable_comp_eq (computable_leCheckOf M) ((he.pair hx).pair hy) (fun _ => rfl)
  have hcode : Computable (fun q : (ℕ × ℕ) × ℕ => Code.ofNatCode (Nat.unpair q.1.1).1) := by
    have h1 : Primrec (fun i : ℕ => Code.ofNatCode i) :=
      (Primrec.ofNat Code).of_eq fun _ => Code.ofNatCode_eq ▸ rfl
    exact computable_comp_eq h1.to_comp he (fun _ => rfl)
  have hevaln : Computable (fun q : (ℕ × ℕ) × ℕ =>
      Code.evaln q.2 (Code.ofNatCode (Nat.unpair q.1.1).1) q.1.1) :=
    computable_comp_eq Code.primrec_evaln.to_comp ((hk.pair hcode).pair hx) (fun _ => rfl)
  have hopt : Primrec (fun o : Option ℕ => o.map (· + 1)) := by
    have hs : Primrec₂ (fun (_ : Option ℕ) (v : ℕ) => some (v + 1)) :=
      (Primrec.option_some.comp (Primrec.succ.comp Primrec.snd)).to₂
    exact (Primrec.option_casesOn Primrec.id (Primrec.const (none : Option ℕ)) hs).of_eq fun o => by
      cases o <;> rfl
  have htrue : Computable (fun q : (ℕ × ℕ) × ℕ =>
      (Code.evaln q.2 (Code.ofNatCode (Nat.unpair q.1.1).1) q.1.1).map (· + 1)) :=
    computable_comp_eq hopt.to_comp hevaln (fun _ => rfl)
  refine (Computable.cond hcond htrue (Computable.const (some 0))).of_eq fun q => ?_
  by_cases hc : leCheckOf M.check (Nat.unpair q.1.1).1 q.1.1 q.1.2 = true
  · simp [diagProbe, hc]
  · simp [diagProbe, hc]

/-- `diagStep M` is computable as a function of `(x, y)`. -/
theorem computable_diagStep (M : BlumMeasure) :
    Computable (fun p : ℕ × ℕ => diagStep M p.1 p.2) := by
  have hpart : Partrec (diagPart M) := Partrec.rfindOpt (computable₂_diagProbe M)
  exact Partrec.of_eq_tot hpart fun p => Part.get_mem (diagPart_dom M p)

/-- Direct diagonalization function against `ComplexityClass M t`:
`diagFun M t x := diagStep M x (t x)`. -/
def diagFun (M : BlumMeasure) (t : ℕ → ℕ) (x : ℕ) : ℕ :=
  diagStep M x (t x)

/-- **Unconditional Diagonal Separation (`diagFun_not_mem_complexityClass`):**
In ANY Blum measure `M` and for ANY resource bound `t : ℕ → ℕ`, the direct diagonalizer
`diagFun M t` does NOT belong to `ComplexityClass M t`. Evaluated at `x := Nat.pair e N`,
we have `(Nat.unpair x).1 = e` and `N ≤ x`, yielding `diagFun M t x = diagFun M t x + 1`. -/
theorem diagFun_not_mem_complexityClass (M : BlumMeasure) (t : ℕ → ℕ) :
    diagFun M t ∉ ComplexityClass M t := by
  rintro ⟨e, hcomp, N, hN⟩
  let x := Nat.pair e N
  have hunp : (Nat.unpair x).1 = e := by simp [x]
  have hxN : N ≤ x := Nat.right_le_pair e N
  have hle : costLe M (Nat.unpair x).1 x (t x) := by
    rw [hunp]
    exact hN x hxN
  have hphi : phi (Nat.unpair x).1 x = Part.some (diagFun M t x) := by
    rw [hunp]
    exact hcomp x
  have hsucc : diagFun M t x = diagFun M t x + 1 :=
    diagStep_eq_succ_of_costLe M hle hphi
  omega

/-! ## Section 2: Uniform Universal Diagonalizer & Universal Honesty Overhead `honestDiagBound` -/

/-- Universal partial recursive diagonalizer taking `p = Nat.pair e x`:
evaluates `phi e x` to obtain `y`, then returns `diagStep M x y`. -/
def uDiag (M : BlumMeasure) : ℕ →. ℕ := fun p =>
  (phi (Nat.unpair p).1 (Nat.unpair p).2).map (fun y => diagStep M (Nat.unpair p).2 y)

/-- `uDiag M` is partial recursive (`Nat.Partrec (uDiag M)`). -/
theorem uDiag_partrec (M : BlumMeasure) : Nat.Partrec (uDiag M) := by
  refine Partrec.nat_iff.mp ?_
  have h1 : Computable (fun p : ℕ => Code.ofNatCode (Nat.unpair p).1) := by
    have hof : Primrec (fun i : ℕ => Code.ofNatCode i) :=
      (Primrec.ofNat Code).of_eq fun _ => Code.ofNatCode_eq ▸ rfl
    exact (hof.comp (Primrec.fst.comp Primrec.unpair)).to_comp
  have h2 : Computable (fun p : ℕ => (Nat.unpair p).2) :=
    (Primrec.snd.comp Primrec.unpair).to_comp
  have hphi : Partrec (fun p : ℕ => phi (Nat.unpair p).1 (Nat.unpair p).2) :=
    Code.eval_part.comp h1 h2
  have hmap : Computable₂ (fun (p y : ℕ) => diagStep M (Nat.unpair p).2 y) :=
    (computable_comp_eq (computable_diagStep M)
      ((h2.comp Computable.fst).pair Computable.snd) (fun _ => rfl)).to₂
  exact Partrec.map hphi hmap

/-- Fixed `Nat.Partrec.Code` implementing `uDiag M` via `Code.exists_code`. -/
noncomputable def uDiagCode (M : BlumMeasure) : Code :=
  Classical.choose (Code.exists_code.mp (uDiag_partrec M))

/-- Specification of `uDiagCode M`: `(uDiagCode M).eval = uDiag M`. -/
theorem uDiagCode_eval (M : BlumMeasure) : (uDiagCode M).eval = uDiag M :=
  Classical.choose_spec (Code.exists_code.mp (uDiag_partrec M))

/-- Specialized diagonalizer program index `diagIdx M e` for any bound-computing program `e`:
`Code.encodeCode (Code.curry (uDiagCode M) e)`. -/
noncomputable def diagIdx (M : BlumMeasure) (e : ℕ) : ℕ :=
  (Code.curry (uDiagCode M) e).encodeCode

/-- `diagIdx M` is primitive recursive (independent of `e` via `Code.primrec₂_curry`). -/
theorem primrec_diagIdx (M : BlumMeasure) : Primrec (diagIdx M) := by
  have henc : Primrec (fun c : Code => c.encodeCode) :=
    (Primrec.encode (α := Code)).of_eq fun _ => Code.encodeCode_eq ▸ rfl
  exact henc.comp (Code.primrec₂_curry.comp (Primrec.const (uDiagCode M)) Primrec.id)

/-- Exact semantics of `diagIdx M e`: evaluates `phi e x`, then applies `diagStep M x`. -/
theorem phi_diagIdx (M : BlumMeasure) (e x : ℕ) :
    phi (diagIdx M e) x = (phi e x).map (fun y => diagStep M x y) := by
  have hdec : Code.ofNatCode (diagIdx M e) = Code.curry (uDiagCode M) e := by
    dsimp only [diagIdx]
    rw [← Code.ofNatCode_eq, ← Code.encodeCode_eq]
    exact Denumerable.ofNat_encode _
  rw [phi, hdec, Code.eval_curry, uDiagCode_eval, uDiag]
  simp [Nat.unpair_pair]

/-- If index `e` computes total bound `t`, then `diagIdx M e` computes `diagFun M t`. -/
theorem computesTotal_diagIdx (M : BlumMeasure) {e : ℕ} {t : ℕ → ℕ} (hcomp : ComputesTotal e t) :
    ComputesTotal (diagIdx M e) (diagFun M t) := by
  intro x
  rw [phi_diagIdx, hcomp x]
  rfl

/-- If `costLe M e x b` holds, then `diagIdx M e` halts on `x` with finite cost in `M`. -/
theorem diagIdx_cost_dom_of_costLe (M : BlumMeasure) {e x b : ℕ} (hle : costLe M e x b) :
    (M.cost (diagIdx M e) x).Dom := by
  obtain ⟨s, hs, _⟩ := hle
  have hdom_e : (phi e x).Dom := (M.dom_iff e x).mp (Part.dom_iff_mem.mpr ⟨s, hs⟩)
  rw [M.dom_iff, phi_diagIdx]
  exact Part.dom_iff_mem.mpr ⟨diagStep M x ((phi e x).get hdom_e),
    Part.mem_map _ (Part.get_mem hdom_e)⟩

/-- Single-index cost contribution predicate for `honestDiagBound`:
if `Φ_e(x) ≤ g (x, y)`, searches for `s` witnessing `Φ_{diagIdx M e}(x) = s`; otherwise accepts `0`. -/
noncomputable def diagCostStepBool (M : BlumMeasure) (g : ℕ × ℕ → ℕ)
    (q : (ℕ × ℕ) × ℕ) (s : ℕ) : Bool :=
  let e := q.1.1
  let x := q.1.2
  let y := q.2
  if leCheckOf M.check e x (g (x, y)) then
    M.check (diagIdx M e) x s
  else
    decide (s = 0)

/-- Partial search for the single-index contribution to `honestDiagBound`. -/
noncomputable def diagCostContribPart (M : BlumMeasure) (g : ℕ × ℕ → ℕ)
    (q : (ℕ × ℕ) × ℕ) : Part ℕ :=
  Nat.rfind (fun s => Part.some (diagCostStepBool M g q s))

/-- Totality of `diagCostContribPart`: always halts because `leCheckOf = true` implies
`(M.cost (diagIdx M e) x).Dom`. -/
theorem diagCostContribPart_dom (M : BlumMeasure) (g : ℕ × ℕ → ℕ) (q : (ℕ × ℕ) × ℕ) :
    (diagCostContribPart M g q).Dom := by
  have hdom := @Nat.rfind_dom (fun s => Part.some (diagCostStepBool M g q s))
  rw [diagCostContribPart, hdom]
  by_cases hchk : leCheckOf M.check q.1.1 q.1.2 (g (q.1.2, q.2)) = true
  · have hle : costLe M q.1.1 q.1.2 (g (q.1.2, q.2)) :=
      (leCheckOf_eq_true_iff M _ _ _).mp hchk
    have hd := diagIdx_cost_dom_of_costLe M hle
    obtain ⟨s, hs⟩ := Part.dom_iff_mem.mp hd
    refine ⟨s, ?_, fun _ => Part.some_dom _⟩
    simp only [Part.mem_some_iff, diagCostStepBool, hchk, ↓reduceIte]
    exact ((M.check_eq_iff (diagIdx M q.1.1) q.1.2 s).mpr hs).symm
  · refine ⟨0, ?_, fun _ => Part.some_dom _⟩
    simp [diagCostStepBool, hchk]

/-- Total single-index diagonalization cost contribution `diagCostContrib M g e x y`. -/
noncomputable def diagCostContrib (M : BlumMeasure) (g : ℕ × ℕ → ℕ) (e x y : ℕ) : ℕ :=
  (diagCostContribPart M g ((e, x), y)).get (diagCostContribPart_dom M g ((e, x), y))

/-- Whenever `Φ_e(x) ≤ g (x, y)`, `diagCostContrib M g e x y` is the exact cost
`Φ_{diagIdx M e}(x)` (i.e., `diagCostContrib M g e x y ∈ M.cost (diagIdx M e) x`). -/
theorem diagCostContrib_mem_of_costLe (M : BlumMeasure) (g : ℕ × ℕ → ℕ) {e x y : ℕ}
    (hle : costLe M e x (g (x, y))) :
    diagCostContrib M g e x y ∈ M.cost (diagIdx M e) x := by
  have hmem := Part.get_mem (diagCostContribPart_dom M g ((e, x), y))
  have hspec := @Nat.rfind_spec (fun s => Part.some (diagCostStepBool M g ((e, x), y) s)) _ hmem
  have hchk : leCheckOf M.check e x (g (x, y)) = true :=
    (leCheckOf_eq_true_iff M _ _ _).mpr hle
  simp only [Part.mem_some_iff, diagCostStepBool, hchk, ↓reduceIte] at hspec
  exact (M.check_eq_iff (diagIdx M e) x _).mp hspec.symm

/-- `diagCostContrib M g` is computable whenever `g` is computable. -/
theorem computable_diagCostContrib (M : BlumMeasure) {g : ℕ × ℕ → ℕ} (hg : Computable g) :
    Computable (fun q : (ℕ × ℕ) × ℕ => diagCostContrib M g q.1.1 q.1.2 q.2) := by
  have hbool : Computable₂ (diagCostStepBool M g) := by
    have he : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hx : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.1.2) :=
      Computable.snd.comp (Computable.fst.comp Computable.fst)
    have hy : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.2) :=
      Computable.snd.comp Computable.fst
    have hs : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.2) := Computable.snd
    have hgb : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => g (r.1.1.2, r.1.2)) :=
      computable_comp_eq hg (hx.pair hy) (fun _ => rfl)
    have hcond : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
        leCheckOf M.check r.1.1.1 r.1.1.2 (g (r.1.1.2, r.1.2))) :=
      computable_comp_eq (computable_leCheckOf M) ((he.pair hx).pair hgb) (fun _ => rfl)
    have hdidx : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => diagIdx M r.1.1.1) :=
      computable_comp_eq (primrec_diagIdx M).to_comp he (fun _ => rfl)
    have hchk : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => M.check (diagIdx M r.1.1.1) r.1.1.2 r.2) :=
      computable_comp_eq M.check_computable ((hdidx.pair hx).pair hs) (fun _ => rfl)
    have hz : Computable (fun r : ((ℕ × ℕ) × ℕ) × ℕ => decide (r.2 = 0)) :=
      ((Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide).to_comp
    refine (Computable.cond hcond hchk hz).of_eq fun r => ?_
    by_cases hc : leCheckOf M.check r.1.1.1 r.1.1.2 (g (r.1.1.2, r.1.2)) = true
    · simp [diagCostStepBool, hc]
    · simp [diagCostStepBool, hc]
  have hpart : Partrec (diagCostContribPart M g) :=
    Partrec.rfind hbool.partrec.to₂
  exact Partrec.of_eq_tot hpart fun q => Part.get_mem (diagCostContribPart_dom M g q)

/-- **Universal Computable Honesty Diagonalization Overhead (`honestDiagBound M g`):**
For any Blum measure `M` and honesty overhead `g`, `honestDiagBound M g (x, y)` maximizes `y`
and `Φ_{diagIdx M e}(x)` over all `e ≤ x` with `Φ_e(x) ≤ g (x, y)`. Independent of `t`! -/
noncomputable def honestDiagBound (M : BlumMeasure) (g : ℕ × ℕ → ℕ) (p : ℕ × ℕ) : ℕ :=
  max p.2 (maxOnRange (fun e => diagCostContrib M g e p.1 p.2) 0 (p.1 + 1))

/-- `honestDiagBound M g` is inflationary: `y ≤ honestDiagBound M g (x, y)`. -/
theorem honestDiagBound_ge_self (M : BlumMeasure) (g : ℕ × ℕ → ℕ) (x y : ℕ) :
    y ≤ honestDiagBound M g (x, y) :=
  le_max_left _ _

/-- `honestDiagBound M g` is total computable whenever `g` is computable. -/
theorem honestDiagBound_computable (M : BlumMeasure) {g : ℕ × ℕ → ℕ} (hg : Computable g) :
    Computable (honestDiagBound M g) := by
  have hg2 : Computable₂ (fun (p : ℕ × ℕ) (e : ℕ) => diagCostContrib M g e p.1 p.2) := by
    have harg : Computable (fun q : (ℕ × ℕ) × ℕ => ((q.2, q.1.1), q.1.2)) :=
      (Computable.snd.pair (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.comp Computable.fst)
    exact (computable_comp_eq (computable_diagCostContrib M hg) harg (fun _ => rfl)).to₂
  have hmax : Computable (fun p : ℕ × ℕ =>
      maxOnRange (fun e => diagCostContrib M g e p.1 p.2) 0 (p.1 + 1)) :=
    computable_maxOnRange hg2 (Computable.const 0) (Primrec.succ.to_comp.comp Computable.fst)
  exact primrec_nat_max.to_comp.comp Computable.snd hmax

/-! ## Section 3: Flagship Theorem 3 — Honesty Breaks Borodin Gaps (Exact Paradox Resolution) -/

/-- **Honest Strict Hierarchy Theorem (`honest_strict_hierarchy`):**
For EVERY `g`-honest bound `t` (`IsHonest M g t`), the direct diagonalizer `diagFun M t` lies
in `ComplexityClass M (fun x => honestDiagBound M g (x, t x)) \ ComplexityClass M t`, establishing
the strict inclusion `C_Φ(t) ⊊ C_Φ(honestDiagBound M g ∘ t)`. -/
theorem honest_strict_hierarchy (M : BlumMeasure) (g : ℕ × ℕ → ℕ) {t : ℕ → ℕ}
    (hhon : IsHonest M g t) :
    diagFun M t ∈ ComplexityClass M (fun x => honestDiagBound M g (x, t x)) ∧
    diagFun M t ∉ ComplexityClass M t ∧
    ComplexityClass M t ⊂ ComplexityClass M (fun x => honestDiagBound M g (x, t x)) := by
  obtain ⟨e, hcomp, N, hN⟩ := hhon
  have hmem : diagFun M t ∈ ComplexityClass M (fun x => honestDiagBound M g (x, t x)) := by
    refine ⟨diagIdx M e, computesTotal_diagIdx M hcomp, max N e, fun x hx => ?_⟩
    have hxN : N ≤ x := le_trans (le_max_left _ _) hx
    have hxe : e ≤ x := le_trans (le_max_right _ _) hx
    have hcost_mem : diagCostContrib M g e x (t x) ∈ M.cost (diagIdx M e) x :=
      diagCostContrib_mem_of_costLe M g (hN x hxN)
    have hle_max : diagCostContrib M g e x (t x) ≤ honestDiagBound M g (x, t x) := by
      have h1 : diagCostContrib M g (0 + e) x (t x) ≤
          maxOnRange (fun i => diagCostContrib M g i x (t x)) 0 (x + 1) :=
        le_maxOnRange (fun i => diagCostContrib M g i x (t x)) 0 (Nat.lt_succ_of_le hxe)
      simpa [honestDiagBound] using le_trans h1 (le_max_right (t x) _)
    exact ⟨diagCostContrib M g e x (t x), hcost_mem, hle_max⟩
  have hnotmem : diagFun M t ∉ ComplexityClass M t := diagFun_not_mem_complexityClass M t
  have hsub : ComplexityClass M t ⊆ ComplexityClass M (fun x => honestDiagBound M g (x, t x)) :=
    complexityClass_mono (fun x => honestDiagBound_ge_self M g x (t x))
  have hssub : ComplexityClass M t ⊂ ComplexityClass M (fun x => honestDiagBound M g (x, t x)) :=
    Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnotmem (heq ▸ hmem)⟩
  exact ⟨hmem, hnotmem, hssub⟩

/-- No `g`-honest bound `t` can have a collapsed `r`-gap whenever `r` eventually dominates
`honestDiagBound M g`. -/
theorem honest_no_empty_gap (M : BlumMeasure) (g : ℕ × ℕ → ℕ) {t : ℕ → ℕ} {r : ℕ × ℕ → ℕ}
    (hhon : IsHonest M g t)
    (hdom : ∃ N₀ : ℕ, ∀ x ≥ N₀, ∀ y, honestDiagBound M g (x, y) ≤ r (x, y)) :
    ComplexityClass M t ⊂ ComplexityClass M (fun x => r (x, t x)) := by
  obtain ⟨hmem, hnotmem, _⟩ := honest_strict_hierarchy M g hhon
  obtain ⟨N₀, hN₀⟩ := hdom
  have hsub1 : ComplexityClass M (fun x => honestDiagBound M g (x, t x)) ⊆
      ComplexityClass M (fun x => r (x, t x)) :=
    complexityClass_mono_ae ⟨N₀, fun x hx => hN₀ x hx (t x)⟩
  have hsub0 : ComplexityClass M t ⊆ ComplexityClass M (fun x => r (x, t x)) :=
    Set.Subset.trans (complexityClass_mono fun x => honestDiagBound_ge_self M g x (t x)) hsub1
  exact Set.ssubset_iff_subset_ne.mpr ⟨hsub0, fun heq => hnotmem (heq ▸ hsub1 hmem)⟩

/-- **Exact Non-Honesty of Large Gap Bounds (`gapBound_not_honest`):**
If `r` dominates `honestDiagBound M g` (and is inflationary), then Borodin's `gapBound M r f`
is NOT `g`-honest! -/
theorem gapBound_not_honest (M : BlumMeasure) (g : ℕ × ℕ → ℕ) {r : ℕ × ℕ → ℕ} (f : ℕ → ℕ)
    (hr_ge : ∀ x y, y ≤ r (x, y))
    (hdom : ∃ N₀ : ℕ, ∀ x ≥ N₀, ∀ y, honestDiagBound M g (x, y) ≤ r (x, y)) :
    ¬ IsHonest M g (gapBound M r f) := by
  intro hhon
  have hssub := honest_no_empty_gap M g hhon hdom
  have heq := complexityClass_eq_of_hasGap hr_ge (gapBound_hasGap M r f hr_ge)
  exact hssub.2 (heq.symm.subset)

/-- Quantitative infinitely-often slowness consequence of `gapBound_not_honest`:
EVERY program `e` computing `gapBound M r f` must violate `Φ_e(x) ≤ g (x, gapBound M r f x)`
for infinitely many inputs `x`. -/
theorem gapBound_infinitely_often_slow (M : BlumMeasure) (g : ℕ × ℕ → ℕ) {r : ℕ × ℕ → ℕ}
    (f : ℕ → ℕ) (hr_ge : ∀ x y, y ≤ r (x, y))
    (hdom : ∃ N₀ : ℕ, ∀ x ≥ N₀, ∀ y, honestDiagBound M g (x, y) ≤ r (x, y)) :
    ∀ e : ℕ, ComputesTotal e (gapBound M r f) →
      ∀ N : ℕ, ∃ x ≥ N, ¬ costLe M e x (g (x, gapBound M r f x)) := by
  intro e hcomp N
  by_contra hall
  push Not at hall
  exact gapBound_not_honest M g f hr_ge hdom ⟨e, hcomp, N, hall⟩

/-- **Flagship Theorem 3 (Exact Resolution of the Borodin Gap vs. Hierarchy Paradox):**
For any Blum complexity measure `M` and any computable honesty overhead `g`:
1. There exists ONE fixed computable inflationary bound `D := honestDiagBound M g` such that
   EVERY `g`-honest bound `t` obeys strict diagonal separation `C_Φ(t) ⊊ C_Φ(D ∘ t)`.
2. Conversely, for ANY computable floor `f`, applying Borodin's Gap Theorem to `D` produces a
   total computable bound `t := gapBound M D f ≥ f` with collapsed classes `C_Φ(t) = C_Φ(D ∘ t)`,
   and `t` is provably NOT `g`-honest (its runtime exceeds `g (x, t x)` infinitely often). -/
theorem borodin72_gap_vs_honesty_paradox_resolution (M : BlumMeasure)
    {g : ℕ × ℕ → ℕ} (hg : Computable g) {f : ℕ → ℕ} (hf : Computable f) :
    let D := honestDiagBound M g
    let t := gapBound M D f
    Computable D ∧
    (∀ u : ℕ → ℕ, IsHonest M g u →
      ComplexityClass M u ⊂ ComplexityClass M (fun x => D (x, u x))) ∧
    (Computable t ∧ (∀ x, f x ≤ t x) ∧
      ComplexityClass M t = ComplexityClass M (fun x => D (x, t x)) ∧
      ¬ IsHonest M g t) := by
  intro D t
  have hD_comp : Computable D := honestDiagBound_computable M hg
  have hD_ge : ∀ x y, y ≤ D (x, y) := honestDiagBound_ge_self M g
  obtain ⟨ht_comp, ht_fl, _, ht_eq⟩ := borodin72_gap_theorem M hD_comp hD_ge hf
  have ht_nonhon : ¬ IsHonest M g t :=
    gapBound_not_honest M g f hD_ge ⟨0, fun _ _ _ => le_rfl⟩
  exact ⟨hD_comp, fun u hu => (honest_strict_hierarchy M g hu).2.2,
    ⟨ht_comp, ht_fl, ht_eq, ht_nonhon⟩⟩

/-- Concrete self-clocked (`IsSelfClocked`, `g (x, y) = y`) paradox resolution on `evalnMeasure`:
every time-constructible bound `u` obeys strict separation `C(u) ⊊ C(D ∘ u)`, while Borodin's
gap bound `t ≥ id` collapses `C(t) = C(D ∘ t)` and cannot be self-clocked. -/
theorem borodin72_self_clocked_resolution_evaln :
    let D := honestDiagBound evalnMeasure (fun p => p.2)
    let t := gapBound evalnMeasure D id
    Computable D ∧
    (∀ u : ℕ → ℕ, IsSelfClocked evalnMeasure u →
      ComplexityClass evalnMeasure u ⊂ ComplexityClass evalnMeasure (fun x => D (x, u x))) ∧
    (Computable t ∧ (∀ x, x ≤ t x) ∧
      ComplexityClass evalnMeasure t = ComplexityClass evalnMeasure (fun x => D (x, t x)) ∧
      ¬ IsSelfClocked evalnMeasure t) :=
  borodin72_gap_vs_honesty_paradox_resolution evalnMeasure Computable.snd Computable.id

/-! ## Section 4: Flagship Theorem 4 — Concrete `rfl`/`decide` Witnesses & Sharpness -/

/-- Sample finite runtime table on inputs `x ∈ {0, 1, 2, 3}` and programs `i ∈ {0, 1, 2, 3}`
engineered to trigger genuine exponential `[y, 2^y]` collisions before finding clean gaps. -/
def sampleExpTable (i x s : ℕ) : Bool :=
  match x, i with
  | 0, 0 => decide (s = 1)
  | 1, 0 => decide (s = 1)
  | 1, 1 => decide (s = 3)
  | 2, 0 => decide (s = 0)
  | 2, 1 => decide (s = 4)
  | 2, 2 => decide (s = 40)
  | 3, 0 => decide (s = 1)
  | 3, 1 => decide (s = 4)
  | 3, 2 => decide (s = 40)
  | 3, 3 => decide (s = 50)
  | _, _ => false

/-- Exponential blowup operator `r_exp (x, y) = 2 ^ y`. -/
def expGapOp (p : ℕ × ℕ) : ℕ := 2 ^ p.2

/-- **Kernel-Checked `rfl`/`decide` Witness 4(a) — Concrete Exponential Gap Execution:**
Executes `findGapIndex` and `findGapLevel` concretely on `sampleExpTable` for `x = 0, 1, 2, 3`
with `r (x, y) = 2 ^ y`, verifying:
- Every returned iteration count is `≤ x + 1` (at most `x + 2` candidates checked),
- Earlier iterates genuinely collided (`gapFreeBool = false`), and
- Returned values `2, 5, 5, 5` satisfy `gapFreeBool = true` (empty `[t(x), 2^{t(x)}]` gap!). -/
theorem concrete_exp_gap_witnesses_rfl :
    findGapIndex sampleExpTable expGapOp 0 0 = 1 ∧
    findGapLevel sampleExpTable expGapOp 0 0 = 2 ∧
    gapFreeBool sampleExpTable expGapOp 0 0 = false ∧
    gapFreeBool sampleExpTable expGapOp 0 2 = true ∧
    findGapIndex sampleExpTable expGapOp 1 0 = 2 ∧
    findGapLevel sampleExpTable expGapOp 1 0 = 5 ∧
    gapFreeBool sampleExpTable expGapOp 1 0 = false ∧
    gapFreeBool sampleExpTable expGapOp 1 2 = false ∧
    gapFreeBool sampleExpTable expGapOp 1 5 = true ∧
    findGapIndex sampleExpTable expGapOp 2 0 = 2 ∧
    findGapLevel sampleExpTable expGapOp 2 0 = 5 ∧
    gapFreeBool sampleExpTable expGapOp 2 5 = true ∧
    findGapIndex sampleExpTable expGapOp 3 0 = 2 ∧
    findGapLevel sampleExpTable expGapOp 3 0 = 5 ∧
    gapFreeBool sampleExpTable expGapOp 3 0 = false ∧
    gapFreeBool sampleExpTable expGapOp 3 2 = false ∧
    gapFreeBool sampleExpTable expGapOp 3 5 = true := by
  decide

/-- Linear-doubling operator `r_lin (x, y) = 2 * y + 1` for worst-case pigeonhole testing. -/
def linGapOp (p : ℕ × ℕ) : ℕ := 2 * p.2 + 1

/-- Worst-case table saturating all `x + 1` collisions for `x ∈ {0, 1, 2, 3}` under `linGapOp`,
forcing `findGapIndex = x + 1` (all `x + 2` iterations required!). -/
def worstCaseLinearTable (i x s : ℕ) : Bool :=
  decide (i ≤ x ∧ s = gapIter linGapOp x 0 i)

/-- **Kernel-Checked `rfl`/`decide` Witness — Worst-Case `x + 2` Saturation on `x = 0, 1, 2, 3`:**
Verifies by `decide` that every `x ∈ {0, 1, 2, 3}` attains the exact maximum index `x + 1`
(requiring all `x + 2` candidates `m = 0, ..., x + 1`) and returns a verified gap-free level. -/
theorem concrete_worst_case_pigeonhole_rfl :
    findGapIndex worstCaseLinearTable linGapOp 0 0 = 1 ∧
    findGapLevel worstCaseLinearTable linGapOp 0 0 = 2 ∧
    gapFreeBool worstCaseLinearTable linGapOp 0 2 = true ∧
    findGapIndex worstCaseLinearTable linGapOp 1 0 = 2 ∧
    findGapLevel worstCaseLinearTable linGapOp 1 0 = 6 ∧
    gapFreeBool worstCaseLinearTable linGapOp 1 6 = true ∧
    findGapIndex worstCaseLinearTable linGapOp 2 0 = 3 ∧
    findGapLevel worstCaseLinearTable linGapOp 2 0 = 14 ∧
    gapFreeBool worstCaseLinearTable linGapOp 2 14 = true ∧
    findGapIndex worstCaseLinearTable linGapOp 3 0 = 4 ∧
    findGapLevel worstCaseLinearTable linGapOp 3 0 = 30 ∧
    gapFreeBool worstCaseLinearTable linGapOp 3 30 = true := by
  decide

/-- General adversarial step table placing program `i`'s runtime exactly at `gapIter r x floor i`
for every `i ≤ x`. -/
def adversarialTable (r : ℕ × ℕ → ℕ) (floor : ℕ) (i x s : ℕ) : Bool :=
  decide (i ≤ x ∧ s = gapIter r x floor i)

/-- **Sharpness Theorem 4(b-i) (`pigeonhole_x_plus_two_sharp`):**
For EVERY `x : ℕ`, EVERY floor, and EVERY inflationary `r`, the first `x + 1` iterates
`m = 0, 1, ..., x` ALL collide under `adversarialTable r floor` (`gapFreeBool = false`), while
iteration `m = x + 1` succeeds (`gapFreeBool = true`). Thus `x + 2` in `exists_gap_level` is
strictly sharp for every `x`. -/
theorem pigeonhole_x_plus_two_sharp (r : ℕ × ℕ → ℕ) (x floor : ℕ) (hr : ∀ y, y ≤ r (x, y)) :
    (∀ m ≤ x, gapFreeBool (adversarialTable r floor) r x (gapIter r x floor m) = false) ∧
    gapFreeBool (adversarialTable r floor) r x (gapIter r x floor (x + 1)) = true := by
  constructor
  · intro m hm
    cases hval : gapFreeBool (adversarialTable r floor) r x (gapIter r x floor m) with
    | false => rfl
    | true =>
      exfalso
      rw [gapFreeBool, forallBelow_eq_true_iff] at hval
      have hm_lt : m < x + 1 := Nat.lt_succ_of_le hm
      have hnot := hval m hm_lt
      simp only [Bool.not_eq_true'] at hnot
      have hle : gapIter r x floor m ≤ r (x, gapIter r x floor m) := hr _
      have hin : inRangeCheckOf (adversarialTable r floor) m x
          (gapIter r x floor m) (r (x, gapIter r x floor m)) = true := by
        simp only [inRangeCheckOf, hle, ↓reduceIte, existsBelow_eq_true_iff]
        refine ⟨0, by omega, ?_⟩
        simp [adversarialTable, hm]
      rw [hin] at hnot
      cases hnot
  · rw [gapFreeBool, forallBelow_eq_true_iff]
    intro i hi
    simp only [Bool.not_eq_true']
    have hi_le : i ≤ x := Nat.lt_succ_iff.mp hi
    have hle : gapIter r x floor (x + 1) ≤ r (x, gapIter r x floor (x + 1)) := hr _
    simp only [inRangeCheckOf, hle, ↓reduceIte]
    cases hex : existsBelow
        (fun p d => adversarialTable r floor p.1.1 p.1.2 (p.2 + d))
        ((i, x), gapIter r x floor (x + 1))
        (r (x, gapIter r x floor (x + 1)) + 1 - gapIter r x floor (x + 1)) with
    | false => rfl
    | true =>
      exfalso
      rw [existsBelow_eq_true_iff] at hex
      obtain ⟨d, hd, htab⟩ := hex
      simp only [adversarialTable, decide_eq_true_eq] at htab
      have hsep : r (x, gapIter r x floor i) < gapIter r x floor (x + 1) :=
        gapIter_strict_sep floor hr (by omega)
      have hinf : gapIter r x floor i ≤ r (x, gapIter r x floor i) := hr _
      omega

/-- Concrete shifted cost function agreeing with `evalnCost` everywhere except setting
`cost 0 0 = Part.some 0` (valid because `Code.ofNatCode 0 = Code.zero` halts on `0`). -/
def zeroAtZeroCost (i x : ℕ) : Part ℕ :=
  if i = 0 ∧ x = 0 then Part.some 0 else evalnCost i x

/-- Step predicate for `zeroAtZeroCost`. -/
def zeroAtZeroCheck (i x s : ℕ) : Bool :=
  if i = 0 ∧ x = 0 then decide (s = 0) else evalnCheck i x s

/-- Concrete verified `BlumMeasure` in which program `0` halts on input `0` at cost `0`. -/
def zeroAtZeroMeasure : BlumMeasure where
  cost := zeroAtZeroCost
  dom_iff := fun i x => by
    by_cases h : i = 0 ∧ x = 0
    · rcases h with ⟨rfl, rfl⟩
      simp only [zeroAtZeroCost, true_and, ↓reduceIte, Part.some_dom, true_iff]
      change ((Code.ofNatCode 0).eval 0).Dom
      simp only [Code.ofNatCode, Code.eval]
      exact Part.some_dom 0
    · simp only [zeroAtZeroCost, h, ↓reduceIte]
      exact evalnCost_dom_iff i x
  check := zeroAtZeroCheck
  check_eq_iff := fun i x s => by
    by_cases h : i = 0 ∧ x = 0
    · simp [zeroAtZeroCheck, zeroAtZeroCost, h]
    · simp only [zeroAtZeroCheck, zeroAtZeroCost, h, ↓reduceIte]
      exact evalnCheck_eq_true_iff i x s
  check_computable := by
    have hcond : Computable (fun p : (ℕ × ℕ) × ℕ => decide (p.1.1 = 0 ∧ p.1.2 = 0)) :=
      (((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0)).and
        (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0))).decide).to_comp
    have hz : Computable (fun p : (ℕ × ℕ) × ℕ => decide (p.2 = 0)) :=
      ((Primrec.eq.comp Primrec.snd (Primrec.const 0)).decide).to_comp
    refine (Computable.cond hcond hz evalnCheck_primrec.to_comp).of_eq fun p => ?_
    by_cases h : p.1.1 = 0 ∧ p.1.2 = 0
    · simp [zeroAtZeroCheck, h]
    · simp [zeroAtZeroCheck, h]

/-- **Sharpness Theorem 4(b-ii) (`zero_bound_fails_hasGap`):**
Without a gap search or floor, the trivial constant bound `t(x) = 0` fails `HasGap` whenever
some index `i ≤ x` has runtime `0` — exhibited concretely by `zeroAtZeroMeasure` for EVERY `r`! -/
theorem zero_bound_fails_hasGap (r : ℕ × ℕ → ℕ) :
    ¬ HasGap zeroAtZeroMeasure (fun _ => 0) r := by
  intro hgap
  have hmem : (0 : ℕ) ∈ zeroAtZeroMeasure.cost 0 0 := by
    simp [zeroAtZeroMeasure, zeroAtZeroCost]
  rcases hgap 0 0 le_rfl 0 hmem with hlt | hgt
  · dsimp only at hlt; omega
  · dsimp only at hgt; omega

/-- **Floor Robustness Theorem 4(b-iii) (`gapBound_above_exp_and_sq_floors`):**
With arbitrary computable floors `f_exp (x) = 2 ^ x` or `f_sq (x) = x ^ 2`, Borodin's `gapBound`
produces a total computable empty `r`-gap strictly above the floor, collapsing `C_M(t) = C_M(r ∘ t)`
in every Blum measure `M` (including `zeroAtZeroMeasure` and `evalnMeasure`). -/
theorem gapBound_above_exp_and_sq_floors (M : BlumMeasure) {r : ℕ × ℕ → ℕ}
    (hr_comp : Computable r) (hr_ge : ∀ x y, y ≤ r (x, y)) :
    (Computable (gapBound M r (fun x => 2 ^ x)) ∧
      (∀ x, 2 ^ x ≤ gapBound M r (fun x => 2 ^ x) x) ∧
      HasGap M (gapBound M r (fun x => 2 ^ x)) r ∧
      ComplexityClass M (gapBound M r (fun x => 2 ^ x)) =
        ComplexityClass M (fun x => r (x, gapBound M r (fun x => 2 ^ x) x))) ∧
    (Computable (gapBound M r (fun x => x ^ 2)) ∧
      (∀ x, x ^ 2 ≤ gapBound M r (fun x => x ^ 2) x) ∧
      HasGap M (gapBound M r (fun x => x ^ 2)) r ∧
      ComplexityClass M (gapBound M r (fun x => x ^ 2)) =
        ComplexityClass M (fun x => r (x, gapBound M r (fun x => x ^ 2) x))) := by
  have hsq : Computable (fun x : ℕ => x ^ 2) :=
    (Primrec.nat_mul.comp Primrec.id Primrec.id).to_comp.of_eq fun x => by
      simp [pow_two]
  exact ⟨borodin72_gap_theorem M hr_comp hr_ge primrec_two_pow.to_comp,
         borodin72_gap_theorem M hr_comp hr_ge hsq⟩

end PNP.Borodin72GapVsHierarchySharpnessTheorem
