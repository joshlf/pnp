import PNP.SanthanamMA1LowerBound

/-!
# The Ultimate Karp–Lipton Collapse to `OM` & Input-Oblivious 2nd-Level PH Lattice (`J12`)

Phase-3 Possibility Tree Node `J12` (Chokepoint 2A bleeding edge — Hirsch & Volkovich `ECCC TR26-328`,
*"The Ultimate Karp–Lipton Collapse"*, and Hirsch, Volkovich, & Williams `ECCC TR26-250`,
*"Input-oblivious complexity classes in the second level of the Polynomial Hierarchy"*), built directly
on top of `ObliviousSymmetricKannan` (`F9`) and `SanthanamMA1LowerBound` (`F10`):

1. **Section 1 — Pure `OracleCircuit` DAG Compiler, Table MUX, Universal Evaluator & Adleman Circuits (`[propext, Quot.sound]`):**
   Constructs `WExpr` / `emitWExpr`, `HasPolyCircuits₁`/`₂`/`₃`, `evalTableMuxCircuit` (`evalTable m T (x.take m)`
   in linear `O(2^m)` gates), `universalEvalCircuit` (`evalPure (witnessToCircuit n S w) x` in `O(S^3)`
   gates), and `adlemanMajCircuit` (`MA` majority amplification).
2. **Section 2 — Pure Choice-Free `SAT` Self-Reduction Circuit Compiler (`[propext, Quot.sound]`):**
   Builds CYK prefix-formula validation/evaluation + streaming `restrictWord` step-shift circuits
   computing `satSelfReduceO2PRel` inside `HasPolyCircuits₂`, proving `SAT ∈ P/poly → SAT ∈ ONP` choice-free.
3. **Section 3 (`J12a`) — Input-Oblivious 2nd-Level PH Hierarchy & `om_inclusion_lattice`:**
   Formalizes `InPolyONP`, `InPolyOMA` (`BP · prONP`), `InPolyOMIN` (`= OL_2^P`), `InPolyOM`
   (Hirsch–Volkovich three-stage Generator–Tester–Decoder `OGTD`), `InPolyOM_OGTD` (oracle-generator `OGTD`),
   `InPolyP_prOMA`, `InPolyZPP_ONP`, and `InPolyONP_prONP`, proving `om_inclusion_lattice` including
   `O_2^p ↔ ONP^{prONP}`.
4. **Section 4 (`J12b`) — Ultimate Karp–Lipton Collapse to `OM` & Lower Bounds:**
   Proves `ultimate_karp_lipton_collapse_to_OM` (`InPPoly satWord` collapses `satWord`, `kannanHardLang c k`,
   and self-reducible `InPolySigma2` / `InPolyPi2` languages into `InPolyOM`), `om_vs_np_circuit_dichotomy`,
   100% zero-`LEM` `constructive_om_finite_window_dichotomy`, and conditional `OMIN`/`OM` fixed-poly lower bounds.
5. **Section 5 (`J12c = BARRIER`) — Exact Input-Oblivious `P/poly` Ceiling & `OM ↔ MA/1 ↔ NP/1 ↔ NP` Escape Hatches:**
   Proves unconditionally (`100%` `[propext, Quot.sound]`) `inPolyOM_subseteq_inPPoly` and
   `om_ppoly_ceiling_blocks_unconditional_superpoly` across `ONP`, `OMA`, `OM`, `OMIN`, `InCircuitO2P`,
   isolating the exact two escape hatches beyond `J12` and bundling `j12_ultimate_karp_lipton_om_synthesis`.

Scope discipline (`PNP/AGENTS.md`): Zero custom axioms, zero `sorry`, zero unconditional overclaims
(`OM ⊄ P/poly`, `NP ⊄ P/poly`, or `P ≠ NP`).
-/

namespace PNP.UltimateKarpLiptonOM

open PNP.OracleCircuit
open PNP.FiniteSearch
open PNP.ConstructiveKarpLipton
open PNP.KannanTheorem
open PNP.SymmetricAlternationKannan
open PNP.ObliviousSymmetricKannan
open PNP.SanthanamMA1LowerBound

abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Choice-Free Pure `OracleCircuit` Compiler & Combinators -/

section PureCircuitCompiler

/-- Pure gate-list well-formedness relative to `n` input wires (no `.oracle` gates). -/
def PureGatesWF (n : Nat) (gs : List OracleCircuit.Gate) : Prop :=
  ∀ i : Fin gs.length,
    gs[i.val].valid n i.val = true ∧ ∀ us, gs[i.val] ≠ OracleCircuit.Gate.oracle us

private theorem pureGatesWF_append_one {n : Nat} {gs : List OracleCircuit.Gate}
    (hwf : PureGatesWF n gs) {g : OracleCircuit.Gate}
    (hg : g.valid n gs.length = true) (hno : ∀ us, g ≠ OracleCircuit.Gate.oracle us) :
    PureGatesWF n (gs ++ [g]) := by
  intro ⟨i, hi⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]
    exact hwf ⟨i, hlt⟩
  · have hi0 : i = gs.length := by omega
    subst hi0
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact ⟨hg, hno⟩

private theorem pureGatesWF_wellFormed {n out : Nat} {gs : List OracleCircuit.Gate}
    (hwf : PureGatesWF n gs) (hout : out < gs.length) :
    (⟨n, gs, out⟩ : OracleCircuit.Circuit).WellFormed :=
  ⟨hout, fun i => (hwf i).1⟩

private theorem evalGates_pure_length (z : Word) :
    ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      (OracleCircuit.evalGates emptyOracle z gs acc).length = acc.length + gs.length
  | [], acc => by simp only [OracleCircuit.evalGates, List.length_nil, Nat.add_zero]
  | g :: tl, acc => by
      simp only [OracleCircuit.evalGates, evalGates_pure_length z tl, List.length_append,
        List.length_cons, List.length_nil]
      omega

private theorem evalGates_pure_prefix (z : Word) {gs₁ gs₂ : List OracleCircuit.Gate}
    {acc : Word} {i : Nat} (hi : i < acc.length + gs₁.length) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (gs₁ ++ gs₂) acc) i =
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs₁ acc) i := by
  rw [OracleCircuit.evalGates_append]
  suffices h : ∀ (gs₂ : List OracleCircuit.Gate) (mid : Word),
      i < mid.length →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs₂ mid) i =
        OracleCircuit.lookup mid i from
    h gs₂ _ (by rw [evalGates_pure_length]; exact hi)
  intro gs₂
  induction gs₂ with
  | nil => intro mid _; rfl
  | cons g tl ih =>
      intro mid hmid
      simp only [OracleCircuit.evalGates]
      have h1 := ih (mid ++ [g.eval emptyOracle z mid]) (by
        simp only [List.length_append, List.length_singleton]; omega)
      have h2 : OracleCircuit.lookup (mid ++ [g.eval emptyOracle z mid]) i =
          OracleCircuit.lookup mid i := by
        simp only [OracleCircuit.lookup, List.getElem?_append_left hmid]
      exact h1.trans h2

/-- Combinational Boolean expression DSL compiling directly to pure `OracleCircuit.Gate` lists. -/
inductive WExpr where
  | const (b : Bool)
  | input (i : Nat)
  | wire (k : Nat)
  | neg (e : WExpr)
  | and (e₁ e₂ : WExpr)
  | or (e₁ e₂ : WExpr)
  deriving Repr

def WExpr.wf (n W : Nat) : WExpr → Prop
  | .const _ => True
  | .input i => i < n
  | .wire k => k < W
  | .neg e => e.wf n W
  | .and e₁ e₂ => e₁.wf n W ∧ e₂.wf n W
  | .or e₁ e₂ => e₁.wf n W ∧ e₂.wf n W

def WExpr.cost : WExpr → Nat
  | .const _ | .input _ => 1
  | .wire _ => 0
  | .neg e => e.cost + 1
  | .and e₁ e₂ => e₁.cost + e₂.cost + 1
  | .or e₁ e₂ => e₁.cost + e₂.cost + 4

def WExpr.eval (z vals : Word) : WExpr → Bool
  | .const b => b
  | .input i => OracleCircuit.lookup z i
  | .wire k => OracleCircuit.lookup vals k
  | .neg e => !e.eval z vals
  | .and e₁ e₂ => e₁.eval z vals && e₂.eval z vals
  | .or e₁ e₂ => e₁.eval z vals || e₂.eval z vals

private theorem wExpr_wf_mono {n W₁ W₂ : Nat} (hle : W₁ ≤ W₂) {e : WExpr} :
    e.wf n W₁ → e.wf n W₂ := by
  induction e with
  | const _ | input _ => exact id
  | wire _ => exact fun h => Nat.lt_of_lt_of_le h hle
  | neg _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact fun ⟨h1, h2⟩ => ⟨ih₁ h1, ih₂ h2⟩
  | or _ _ ih₁ ih₂ => exact fun ⟨h1, h2⟩ => ⟨ih₁ h1, ih₂ h2⟩

private theorem wExpr_eval_zero_wires {n : Nat} (e : WExpr) (hwf : e.wf n 0)
    (z vals : Word) : e.eval z vals = e.eval z [] := by
  induction e with
  | const _ | input _ => rfl
  | wire _ => exact absurd hwf (Nat.not_lt_zero _)
  | neg _ ih => exact congrArg Bool.not (ih hwf)
  | and _ _ ih₁ ih₂ => exact congrArg₂ (· && ·) (ih₁ hwf.1) (ih₂ hwf.2)
  | or _ _ ih₁ ih₂ => exact congrArg₂ (· || ·) (ih₁ hwf.1) (ih₂ hwf.2)

private theorem wExpr_eval_agree {n W : Nat} {e : WExpr} (hwf : e.wf n W)
    {z vals₁ vals₂ : Word}
    (hag : ∀ k < W, OracleCircuit.lookup vals₁ k = OracleCircuit.lookup vals₂ k) :
    e.eval z vals₁ = e.eval z vals₂ := by
  induction e with
  | const _ | input _ => rfl
  | wire k => exact hag k hwf
  | neg _ ih => exact congrArg Bool.not (ih hwf)
  | and _ _ ih₁ ih₂ => exact congrArg₂ (· && ·) (ih₁ hwf.1) (ih₂ hwf.2)
  | or _ _ ih₁ ih₂ => exact congrArg₂ (· || ·) (ih₁ hwf.1) (ih₂ hwf.2)

def emitWExpr (gs : List OracleCircuit.Gate) : WExpr → List OracleCircuit.Gate × Nat
  | .const false => (gs ++ [.falsum], gs.length)
  | .const true => (gs ++ [.verum], gs.length)
  | .input i => (gs ++ [.input i], gs.length)
  | .wire k => (gs, k)
  | .neg e =>
      let r := emitWExpr gs e
      (r.1 ++ [.neg r.2], r.1.length)
  | .and e₁ e₂ =>
      let r₁ := emitWExpr gs e₁
      let r₂ := emitWExpr r₁.1 e₂
      (r₂.1 ++ [.conj r₁.2 r₂.2], r₂.1.length)
  | .or e₁ e₂ =>
      let r₁ := emitWExpr gs e₁
      let r₂ := emitWExpr r₁.1 e₂
      let m := r₂.1.length
      (r₂.1 ++ [.neg r₁.2, .neg r₂.2, .conj m (m + 1), .neg (m + 2)], m + 3)

private theorem lookup_append_singleton {vals : Word} {b : Bool} {k : Nat} (hk : vals.length = k) :
    OracleCircuit.lookup (vals ++ [b]) k = b := by
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_append_right (Nat.le_of_eq hk), hk, Nat.sub_self]
  rfl

private theorem evalGates_pure_length0 (z : Word) (gs : List OracleCircuit.Gate) :
    (OracleCircuit.evalGates emptyOracle z gs []).length = gs.length := by
  simpa only [List.length_nil, Nat.zero_add] using evalGates_pure_length z gs []

private theorem lookup_append_at {vals suf : Word} {k : Nat} (hk : k < suf.length) :
    OracleCircuit.lookup (vals ++ suf) (vals.length + k) = suf[k] := by
  simp only [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_add_right vals.length k),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk, Option.getD_some]

private theorem emitWExpr_spec (n : Nat) :
    ∀ (e : WExpr) (gs : List OracleCircuit.Gate),
      PureGatesWF n gs → e.wf n gs.length →
      let r := emitWExpr gs e
      PureGatesWF n r.1 ∧
      (∃ suf : List OracleCircuit.Gate, r.1 = gs ++ suf) ∧
      r.1.length ≤ gs.length + e.cost ∧
      r.2 < r.1.length ∧
      ∀ z : Word,
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r.1 []) r.2 =
          e.eval z (OracleCircuit.evalGates emptyOracle z gs [])
  | .const false, gs, hwf, _ => by
      dsimp only [emitWExpr, WExpr.cost, WExpr.eval]
      exact ⟨pureGatesWF_append_one hwf rfl (fun _ h => by cases h),
        ⟨[.falsum], rfl⟩, by rw [List.length_append, List.length_singleton],
        by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, fun z => by
          rw [OracleCircuit.evalGates_append]; exact lookup_append_singleton (evalGates_pure_length0 z gs)⟩
  | .const true, gs, hwf, _ => by
      dsimp only [emitWExpr, WExpr.cost, WExpr.eval]
      exact ⟨pureGatesWF_append_one hwf rfl (fun _ h => by cases h),
        ⟨[.verum], rfl⟩, by rw [List.length_append, List.length_singleton],
        by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, fun z => by
          rw [OracleCircuit.evalGates_append]; exact lookup_append_singleton (evalGates_pure_length0 z gs)⟩
  | .input i, gs, hwf, hi => by
      dsimp only [emitWExpr, WExpr.cost, WExpr.eval]
      exact ⟨pureGatesWF_append_one hwf (decide_eq_true hi) (fun _ h => by cases h),
        ⟨[.input i], rfl⟩, by rw [List.length_append, List.length_singleton],
        by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, fun z => by
          rw [OracleCircuit.evalGates_append]; exact lookup_append_singleton (evalGates_pure_length0 z gs)⟩
  | .wire k, gs, hwf, hk =>
      ⟨hwf, ⟨[], (List.append_nil gs).symm⟩, Nat.le_refl _, hk, fun _ => rfl⟩
  | .neg e, gs, hwf, he => by
      let r := emitWExpr gs e
      have hsp : PureGatesWF n r.1 ∧ (∃ suf : List OracleCircuit.Gate, r.1 = gs ++ suf) ∧
          r.1.length ≤ gs.length + e.cost ∧ r.2 < r.1.length ∧
          ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r.1 []) r.2 =
            e.eval z (OracleCircuit.evalGates emptyOracle z gs []) :=
        emitWExpr_spec n e gs hwf he
      obtain ⟨hwf1, ⟨s1, hs1⟩, hcost1, hout1, hev1⟩ := hsp
      dsimp only [emitWExpr, WExpr.cost, WExpr.eval]
      change PureGatesWF n (r.1 ++ [OracleCircuit.Gate.neg r.2]) ∧
        (∃ suf, r.1 ++ [OracleCircuit.Gate.neg r.2] = gs ++ suf) ∧
        (r.1 ++ [OracleCircuit.Gate.neg r.2]).length ≤ gs.length + (e.cost + 1) ∧
        r.1.length < (r.1 ++ [OracleCircuit.Gate.neg r.2]).length ∧
        ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (r.1 ++ [OracleCircuit.Gate.neg r.2]) []) r.1.length =
          !e.eval z (OracleCircuit.evalGates emptyOracle z gs [])
      refine ⟨pureGatesWF_append_one hwf1 (decide_eq_true hout1) (fun _ h => by cases h),
        ⟨s1 ++ [.neg r.2], by rw [hs1, List.append_assoc]⟩,
        by rw [List.length_append, List.length_singleton]; omega,
        by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, fun z => ?_⟩
      rw [OracleCircuit.evalGates_append]
      exact (lookup_append_singleton (evalGates_pure_length0 z r.1)).trans (congrArg Bool.not (hev1 z))
  | .and e₁ e₂, gs, hwf, ⟨he₁, he₂⟩ => by
      let r₁ := emitWExpr gs e₁
      have hsp1 : PureGatesWF n r₁.1 ∧ (∃ suf : List OracleCircuit.Gate, r₁.1 = gs ++ suf) ∧
          r₁.1.length ≤ gs.length + e₁.cost ∧ r₁.2 < r₁.1.length ∧
          ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r₁.1 []) r₁.2 =
            e₁.eval z (OracleCircuit.evalGates emptyOracle z gs []) :=
        emitWExpr_spec n e₁ gs hwf he₁
      obtain ⟨hwf1, ⟨s1, hs1⟩, hcost1, hout1, hev1⟩ := hsp1
      have hle1 : gs.length ≤ r₁.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
      let r₂ := emitWExpr r₁.1 e₂
      have hsp2 : PureGatesWF n r₂.1 ∧ (∃ suf : List OracleCircuit.Gate, r₂.1 = r₁.1 ++ suf) ∧
          r₂.1.length ≤ r₁.1.length + e₂.cost ∧ r₂.2 < r₂.1.length ∧
          ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r₂.1 []) r₂.2 =
            e₂.eval z (OracleCircuit.evalGates emptyOracle z r₁.1 []) :=
        emitWExpr_spec n e₂ r₁.1 hwf1 (wExpr_wf_mono hle1 he₂)
      obtain ⟨hwf2, ⟨s2, hs2⟩, hcost2, hout2, hev2⟩ := hsp2
      have hle2 : r₁.1.length ≤ r₂.1.length := by rw [hs2, List.length_append]; exact Nat.le_add_right _ _
      have hout1' : r₁.2 < r₂.1.length := Nat.lt_of_lt_of_le hout1 hle2
      dsimp only [emitWExpr, WExpr.cost, WExpr.eval]
      change PureGatesWF n (r₂.1 ++ [OracleCircuit.Gate.conj r₁.2 r₂.2]) ∧
        (∃ suf, r₂.1 ++ [OracleCircuit.Gate.conj r₁.2 r₂.2] = gs ++ suf) ∧
        (r₂.1 ++ [OracleCircuit.Gate.conj r₁.2 r₂.2]).length ≤ gs.length + (e₁.cost + e₂.cost + 1) ∧
        r₂.1.length < (r₂.1 ++ [OracleCircuit.Gate.conj r₁.2 r₂.2]).length ∧
        ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (r₂.1 ++ [OracleCircuit.Gate.conj r₁.2 r₂.2]) []) r₂.1.length =
          (e₁.eval z (OracleCircuit.evalGates emptyOracle z gs []) && e₂.eval z (OracleCircuit.evalGates emptyOracle z gs []))
      refine ⟨pureGatesWF_append_one hwf2 (by simp only [OracleCircuit.Gate.valid, decide_eq_true_eq]; exact ⟨hout1', hout2⟩) (fun _ h => by cases h),
        ⟨s1 ++ s2 ++ [.conj r₁.2 r₂.2], by rw [hs2, hs1]; simp only [List.append_assoc]⟩,
        by rw [List.length_append, List.length_singleton]; omega,
        by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, fun z => ?_⟩
      rw [OracleCircuit.evalGates_append]
      have hpre1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r₂.1 []) r₁.2 =
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r₁.1 []) r₁.2 := by
        rw [hs2]; exact evalGates_pure_prefix z (acc := []) (by simpa only [List.length_nil, Nat.zero_add] using hout1)
      have hw₂ : e₂.eval z (OracleCircuit.evalGates emptyOracle z gs []) =
          e₂.eval z (OracleCircuit.evalGates emptyOracle z r₁.1 []) :=
        wExpr_eval_agree he₂ fun k hk => Eq.symm <| by
          rw [hs1]; exact evalGates_pure_prefix z (acc := []) (by simpa only [List.length_nil, Nat.zero_add] using hk)
      refine (lookup_append_singleton (evalGates_pure_length0 z r₂.1)).trans ?_
      dsimp only [OracleCircuit.Gate.eval]
      rw [hpre1, hev1 z, hev2 z, hw₂]
  | .or e₁ e₂, gs, hwf, ⟨he₁, he₂⟩ => by
      let r₁ := emitWExpr gs e₁
      have hsp1 : PureGatesWF n r₁.1 ∧ (∃ suf : List OracleCircuit.Gate, r₁.1 = gs ++ suf) ∧
          r₁.1.length ≤ gs.length + e₁.cost ∧ r₁.2 < r₁.1.length ∧
          ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r₁.1 []) r₁.2 =
            e₁.eval z (OracleCircuit.evalGates emptyOracle z gs []) :=
        emitWExpr_spec n e₁ gs hwf he₁
      obtain ⟨hwf1, ⟨s1, hs1⟩, hcost1, hout1, hev1⟩ := hsp1
      have hle1 : gs.length ≤ r₁.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
      let r₂ := emitWExpr r₁.1 e₂
      have hsp2 : PureGatesWF n r₂.1 ∧ (∃ suf : List OracleCircuit.Gate, r₂.1 = r₁.1 ++ suf) ∧
          r₂.1.length ≤ r₁.1.length + e₂.cost ∧ r₂.2 < r₂.1.length ∧
          ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r₂.1 []) r₂.2 =
            e₂.eval z (OracleCircuit.evalGates emptyOracle z r₁.1 []) :=
        emitWExpr_spec n e₂ r₁.1 hwf1 (wExpr_wf_mono hle1 he₂)
      obtain ⟨hwf2, ⟨s2, hs2⟩, hcost2, hout2, hev2⟩ := hsp2
      have hle2 : r₁.1.length ≤ r₂.1.length := by rw [hs2, List.length_append]; exact Nat.le_add_right _ _
      have hout1' : r₁.2 < r₂.1.length := Nat.lt_of_lt_of_le hout1 hle2
      let m := r₂.1.length
      have hwf3 : PureGatesWF n (r₂.1 ++ [.neg r₁.2]) :=
        pureGatesWF_append_one hwf2 (decide_eq_true hout1') (fun _ h => by cases h)
      have hwf4 : PureGatesWF n ((r₂.1 ++ [.neg r₁.2]) ++ [.neg r₂.2]) :=
        pureGatesWF_append_one hwf3 (decide_eq_true (by rw [List.length_append, List.length_singleton]; omega)) (fun _ h => by cases h)
      have hwf5 : PureGatesWF n (((r₂.1 ++ [.neg r₁.2]) ++ [.neg r₂.2]) ++ [.conj m (m + 1)]) :=
        pureGatesWF_append_one hwf4 (by simp only [OracleCircuit.Gate.valid, decide_eq_true_eq, List.length_append, List.length_singleton]; omega) (fun _ h => by cases h)
      have hwf6 : PureGatesWF n ((((r₂.1 ++ [.neg r₁.2]) ++ [.neg r₂.2]) ++ [.conj m (m + 1)]) ++ [.neg (m + 2)]) :=
        pureGatesWF_append_one hwf5 (decide_eq_true (by simp only [List.length_append, List.length_singleton]; omega)) (fun _ h => by cases h)
      have hgs_eq : r₂.1 ++ [OracleCircuit.Gate.neg r₁.2, .neg r₂.2, .conj m (m + 1), .neg (m + 2)] =
          (((r₂.1 ++ [.neg r₁.2]) ++ [.neg r₂.2]) ++ [.conj m (m + 1)]) ++ [.neg (m + 2)] := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      dsimp only [emitWExpr, WExpr.cost, WExpr.eval]
      change PureGatesWF n (r₂.1 ++ [OracleCircuit.Gate.neg r₁.2, .neg r₂.2, .conj m (m + 1), .neg (m + 2)]) ∧
        (∃ suf, r₂.1 ++ [OracleCircuit.Gate.neg r₁.2, .neg r₂.2, .conj m (m + 1), .neg (m + 2)] = gs ++ suf) ∧
        (r₂.1 ++ [OracleCircuit.Gate.neg r₁.2, .neg r₂.2, .conj m (m + 1), .neg (m + 2)]).length ≤ gs.length + (e₁.cost + e₂.cost + 4) ∧
        m + 3 < (r₂.1 ++ [OracleCircuit.Gate.neg r₁.2, .neg r₂.2, .conj m (m + 1), .neg (m + 2)]).length ∧
        ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z
            (r₂.1 ++ [OracleCircuit.Gate.neg r₁.2, .neg r₂.2, .conj m (m + 1), .neg (m + 2)]) []) (m + 3) =
          (e₁.eval z (OracleCircuit.evalGates emptyOracle z gs []) || e₂.eval z (OracleCircuit.evalGates emptyOracle z gs []))
      refine ⟨hgs_eq ▸ hwf6,
        ⟨s1 ++ s2 ++ [.neg r₁.2, .neg r₂.2, .conj m (m + 1), .neg (m + 2)], by rw [hs2, hs1]; simp only [List.append_assoc]⟩,
        by rw [List.length_append]; dsimp only [List.length_cons, List.length_nil]; omega,
        by rw [List.length_append]; dsimp only [List.length_cons, List.length_nil]; omega, fun z => ?_⟩
      have hpre1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r₂.1 []) r₁.2 =
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r₁.1 []) r₁.2 := by
        rw [hs2]; exact evalGates_pure_prefix z (acc := []) (by simpa only [List.length_nil, Nat.zero_add] using hout1)
      have hw₂ : e₂.eval z (OracleCircuit.evalGates emptyOracle z gs []) =
          e₂.eval z (OracleCircuit.evalGates emptyOracle z r₁.1 []) :=
        wExpr_eval_agree he₂ fun k hk => Eq.symm <| by
          rw [hs1]; exact evalGates_pure_prefix z (acc := []) (by simpa only [List.length_nil, Nat.zero_add] using hk)
      set vals := OracleCircuit.evalGates emptyOracle z r₂.1 []
      have hvl : vals.length = m := evalGates_pure_length0 z r₂.1
      have hv1 : OracleCircuit.lookup vals r₁.2 = e₁.eval z (OracleCircuit.evalGates emptyOracle z gs []) := hpre1.trans (hev1 z)
      have hv2 : OracleCircuit.lookup vals r₂.2 = e₂.eval z (OracleCircuit.evalGates emptyOracle z gs []) := (hev2 z).trans hw₂.symm
      rw [OracleCircuit.evalGates_append]
      let b1 := !OracleCircuit.lookup vals r₁.2
      have hb2_lkp : OracleCircuit.lookup (vals ++ [b1]) r₂.2 = OracleCircuit.lookup vals r₂.2 := by
        simp only [OracleCircuit.lookup, List.getElem?_append_left (by rw [hvl]; exact hout2)]
      let b2 := !OracleCircuit.lookup vals r₂.2
      have hm0 : OracleCircuit.lookup ((vals ++ [b1]) ++ [b2]) m = b1 := by
        rw [List.append_assoc, ← hvl, show vals.length = vals.length + 0 from rfl]; exact lookup_append_at (by decide : 0 < 2)
      have hm1 : OracleCircuit.lookup ((vals ++ [b1]) ++ [b2]) (m + 1) = b2 := by
        rw [List.append_assoc, ← hvl]; exact lookup_append_at (by decide : 1 < 2)
      let b3 := b1 && b2
      have hm2 : OracleCircuit.lookup (((vals ++ [b1]) ++ [b2]) ++ [b3]) (m + 2) = b3 := by
        rw [List.append_assoc, List.append_assoc, ← hvl]; exact lookup_append_at (by decide : 2 < 3)
      have hfin : OracleCircuit.evalGates emptyOracle z
          [OracleCircuit.Gate.neg r₁.2, .neg r₂.2, .conj m (m + 1), .neg (m + 2)] vals =
          vals ++ [b1, b2, b3, !b3] := by
        dsimp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval]
        rw [hb2_lkp, hm0, hm1, hm2]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
      rw [hfin, ← hvl, lookup_append_at (by decide : 3 < 4)]
      dsimp only [List.getElem_cons_zero, List.getElem_cons_succ, b3, b1, b2]
      rw [hv1, hv2]
      cases e₁.eval z (OracleCircuit.evalGates emptyOracle z gs []) <;>
        cases e₂.eval z (OracleCircuit.evalGates emptyOracle z gs []) <;> rfl

attribute [local irreducible] emitWExpr

/-- Compile a `WExpr` from scratch at variable count `n` into a pure `OracleCircuit.Circuit`. -/
def compileWExprPure (n : Nat) (e : WExpr) : OracleCircuit.Circuit :=
  let r := emitWExpr [] e
  ⟨n, r.1, r.2⟩

theorem compileWExprPure_wellFormed {n : Nat} {e : WExpr} (hwf : e.wf n 0) :
    (compileWExprPure n e).WellFormed := by
  have h := emitWExpr_spec n e [] (fun i => absurd i.isLt (Nat.not_lt_zero _)) hwf
  exact pureGatesWF_wellFormed h.1 h.2.2.2.1

theorem compileWExprPure_pure {n : Nat} {e : WExpr} (hwf : e.wf n 0) :
    ∀ g ∈ (compileWExprPure n e).gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
  have h := emitWExpr_spec n e [] (fun i => absurd i.isLt (Nat.not_lt_zero _)) hwf
  intro g hg us
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
  exact (h.1 ⟨i, hi⟩).2 us

theorem compileWExprPure_gates_length_le {n : Nat} {e : WExpr} (hwf : e.wf n 0) :
    (compileWExprPure n e).gates.length ≤ e.cost := by
  have h := emitWExpr_spec n e [] (fun i => absurd i.isLt (Nat.not_lt_zero _)) hwf
  simpa only [compileWExprPure, List.length_nil, Nat.zero_add] using h.2.2.1

theorem compileWExprPure_evalPure {n : Nat} {e : WExpr} (hwf : e.wf n 0) (z : Word) :
    evalPure (compileWExprPure n e) z = e.eval z [] := by
  have h := emitWExpr_spec n e [] (fun i => absurd i.isLt (Nat.not_lt_zero _)) hwf
  simpa only [evalPure, OracleCircuit.evaluate, compileWExprPure, OracleCircuit.evalGates] using h.2.2.2.2 z

theorem encode_pure_circuit_length_le {n : Nat} (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) :
    (OracleCircuit.encode C).length ≤ 8 * (n + C.gates.length + 1) ^ 2 := by
  let N := n + C.gates.length
  have hgate_bound : ∀ g ∈ C.gates, (OracleCircuit.encodeGate g).length ≤ 5 * (N + 1) := by
    intro g hg_mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg_mem
    have hval := hwf.2 ⟨i, hi⟩
    cases hg : C.gates[i] with
    | falsum | verum =>
        exact Nat.le_trans (by decide : 3 ≤ 5) (Nat.le_mul_of_pos_right 5 (Nat.succ_pos N))
    | input u =>
        rw [hg, hvc] at hval
        simp only [Gate.valid, decide_eq_true_eq] at hval
        simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
          List.length_nil, OracleCircuit.unary_length]; omega
    | neg u | conj u _ =>
        rw [hg] at hval
        simp only [Gate.valid, decide_eq_true_eq] at hval
        simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
          List.length_nil, OracleCircuit.unary_length]; omega
    | oracle us => exact absurd hg (hpure C.gates[i] hg_mem us)
  have henc_gs : ∀ gs : List OracleCircuit.Gate,
      (∀ g ∈ gs, (OracleCircuit.encodeGate g).length ≤ 5 * (N + 1)) →
      (OracleCircuit.encodeGates gs).length ≤ gs.length * (5 * (N + 1)) := by
    intro gs; induction gs with
    | nil => exact fun _ => Nat.zero_le _
    | cons g tl ih =>
        intro h
        rw [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append, List.length_cons,
          Nat.succ_mul, Nat.add_comm (tl.length * _) _]
        exact Nat.add_le_add (h g List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  have hgs_len := henc_gs C.gates hgate_bound
  have hgs_sq : C.gates.length * (5 * (N + 1)) ≤ 5 * (N + 1) ^ 2 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.le_add_left _ n) (Nat.le_succ N)))
      (by rw [Nat.pow_two, Nat.mul_left_comm])
  have h1_sq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (Nat.succ_ne_zero 1) (N + 1)
  have hout' : C.output + 1 ≤ N + 1 := Nat.le_trans hwf.1 (Nat.le_trans (Nat.le_add_left _ n) (Nat.le_succ N))
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length, hvc]
  calc n + 1 + (C.gates.length + 1) + (C.output + 1) + (OracleCircuit.encodeGates C.gates).length
      ≤ (N + 1) + (N + 1) + (N + 1) + 5 * (N + 1) ^ 2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ (Nat.le_add_right _ _))
          (Nat.succ_le_succ (Nat.le_add_left _ n))) hout') (Nat.le_trans hgs_len hgs_sq)
    _ ≤ (N + 1) ^ 2 + (N + 1) ^ 2 + (N + 1) ^ 2 + 5 * (N + 1) ^ 2 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1_sq h1_sq) h1_sq) _
    _ = 8 * (n + C.gates.length + 1) ^ 2 := by
        rw [show (8 : Nat) = 1 + 1 + 1 + 5 from rfl, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]

/-- Emit a list of `WExpr` into a shared gate list, returning the list of output wire indices. -/
def emitWExprList (gs : List OracleCircuit.Gate) : List WExpr → List OracleCircuit.Gate × List Nat
  | [] => (gs, [])
  | e :: es =>
      let r := emitWExpr gs e
      let rest := emitWExprList r.1 es
      (rest.1, r.2 :: rest.2)

private theorem emitWExprList_spec (n : Nat) :
    ∀ (es : List WExpr) (gs : List OracleCircuit.Gate) (Cmax : Nat),
      PureGatesWF n gs → (∀ e ∈ es, e.wf n gs.length) → (∀ e ∈ es, e.cost ≤ Cmax) →
      let r := emitWExprList gs es
      PureGatesWF n r.1 ∧
      (∃ suf : List OracleCircuit.Gate, r.1 = gs ++ suf) ∧
      r.2.length = es.length ∧
      (∀ w ∈ r.2, w < r.1.length) ∧
      r.1.length ≤ gs.length + es.length * Cmax ∧
      ∀ (z : Word) (i : Nat) (hi : i < es.length),
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r.1 []) ((r.2[i]?).getD 0) =
          es[i].eval z (OracleCircuit.evalGates emptyOracle z gs [])
  | [], gs, _, hwf, _, _ =>
      ⟨hwf, ⟨[], by simp [emitWExprList]⟩, rfl, fun _ h => False.elim (List.not_mem_nil h),
        by simp [emitWExprList], fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | e :: es, gs, Cmax, hwf, hewf, hec => by
      let r1 := emitWExpr gs e
      have hsp1 : PureGatesWF n r1.1 ∧ (∃ suf : List OracleCircuit.Gate, r1.1 = gs ++ suf) ∧
          r1.1.length ≤ gs.length + e.cost ∧ r1.2 < r1.1.length ∧
          ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) r1.2 =
            e.eval z (OracleCircuit.evalGates emptyOracle z gs []) :=
        emitWExpr_spec n e gs hwf (hewf e List.mem_cons_self)
      obtain ⟨hwf1, ⟨s1, hs1⟩, hcost1, hout1, hev1⟩ := hsp1
      have hle1 : gs.length ≤ r1.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
      let r2 := emitWExprList r1.1 es
      have hsp2 : PureGatesWF n r2.1 ∧ (∃ suf : List OracleCircuit.Gate, r2.1 = r1.1 ++ suf) ∧
          r2.2.length = es.length ∧ (∀ w ∈ r2.2, w < r2.1.length) ∧
          r2.1.length ≤ r1.1.length + es.length * Cmax ∧
          ∀ (z : Word) (i : Nat) (hi : i < es.length),
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r2.1 []) ((r2.2[i]?).getD 0) =
              es[i].eval z (OracleCircuit.evalGates emptyOracle z r1.1 []) :=
        emitWExprList_spec n es r1.1 Cmax hwf1
          (fun f hf => wExpr_wf_mono hle1 (hewf f (List.mem_cons_of_mem _ hf)))
          (fun f hf => hec f (List.mem_cons_of_mem _ hf))
      obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hmem2, hcost2, hev2⟩ := hsp2
      have hle2 : r1.1.length ≤ r2.1.length := by rw [hs2, List.length_append]; exact Nat.le_add_right _ _
      have he_c : e.cost ≤ Cmax := hec e List.mem_cons_self
      dsimp only [emitWExprList]
      refine ⟨hwf2, ⟨s1 ++ s2, by change r2.1 = gs ++ (s1 ++ s2); rw [hs2, hs1]; simp only [List.append_assoc]⟩,
        by change (r1.2 :: r2.2).length = (e :: es).length; rw [List.length_cons, List.length_cons, hlen2], ?_, ?_, ?_⟩
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · exact Nat.lt_of_lt_of_le hout1 hle2
        · exact hmem2 w hmem
      · change r2.1.length ≤ gs.length + (e :: es).length * Cmax
        rw [List.length_cons, Nat.succ_mul]
        omega
      · intro z i hi
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.getD_some, List.getElem_cons_zero]
            have hpre : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r2.1 []) r1.2 =
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) r1.2 := by
              rw [hs2]
              exact evalGates_pure_prefix z (acc := [])
                (by simp only [List.length_nil, Nat.zero_add]; exact hout1)
            exact hpre.trans (hev1 z)
        | succ j =>
            simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
            have hj : j < es.length := Nat.lt_of_succ_lt_succ hi
            have h2 := hev2 z j hj
            have hw : es[j].wf n gs.length := hewf es[j] (List.mem_cons_of_mem _ (List.getElem_mem hj))
            have hagree : ∀ k < gs.length,
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) k =
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) k := by
              intro k hk
              rw [hs1]
              exact evalGates_pure_prefix z (acc := [])
                (by simp only [List.length_nil, Nat.zero_add]; exact hk)
            have hrec : ∀ (f : WExpr), f.wf n gs.length →
                f.eval z (OracleCircuit.evalGates emptyOracle z r1.1 []) =
                f.eval z (OracleCircuit.evalGates emptyOracle z gs []) := by
              intro f hf
              induction f with
              | const _ | input _ => rfl
              | wire k => exact hagree k hf
              | neg _ ih => exact congrArg Bool.not (ih hf)
              | and _ _ ih₁ ih₂ => exact congrArg₂ (· && ·) (ih₁ hf.1) (ih₂ hf.2)
              | or _ _ ih₁ ih₂ => exact congrArg₂ (· || ·) (ih₁ hf.1) (ih₂ hf.2)
            exact h2.trans (hrec es[j] hw)

attribute [local irreducible] emitWExprList

def wAndList : List WExpr → WExpr
  | [] => .const true
  | [e] => e
  | e :: es => .and e (wAndList es)

def wOrList : List WExpr → WExpr
  | [] => .const false
  | [e] => e
  | e :: es => .or e (wOrList es)

private theorem wAndList_spec (es : List WExpr) (n W Cmax : Nat)
    (hwf : ∀ e ∈ es, e.wf n W) (hc : ∀ e ∈ es, e.cost ≤ Cmax) :
    (wAndList es).wf n W ∧ (wAndList es).cost ≤ es.length * (Cmax + 1) + 1 ∧
      ∀ z vals, (wAndList es).eval z vals = es.all (·.eval z vals) := by
  induction es with
  | nil => exact ⟨trivial, by simp [wAndList, WExpr.cost], fun _ _ => rfl⟩
  | cons a tl ih =>
      cases tl with
      | nil =>
          exact ⟨hwf a List.mem_cons_self,
            by simp [wAndList]; exact Nat.le_trans (hc a List.mem_cons_self) (by omega),
            fun z vals => by simp [wAndList]⟩
      | cons b tl' =>
          have ih' := ih (fun e he => hwf e (List.mem_cons_of_mem _ he))
            (fun e he => hc e (List.mem_cons_of_mem _ he))
          have ha := hwf a List.mem_cons_self
          have hac := hc a List.mem_cons_self
          refine ⟨⟨ha, ih'.1⟩, ?_, fun z vals => ?_⟩
          · simp only [wAndList, WExpr.cost, List.length_cons, Nat.succ_mul] at ih' ⊢
            omega
          · simp only [wAndList, WExpr.eval, ih'.2.2 z vals, List.all_cons]

private theorem wOrList_spec (es : List WExpr) (n W Cmax : Nat)
    (hwf : ∀ e ∈ es, e.wf n W) (hc : ∀ e ∈ es, e.cost ≤ Cmax) :
    (wOrList es).wf n W ∧ (wOrList es).cost ≤ es.length * (Cmax + 4) + 1 ∧
      ∀ z vals, (wOrList es).eval z vals = es.any (·.eval z vals) := by
  induction es with
  | nil => exact ⟨trivial, by simp [wOrList, WExpr.cost], fun _ _ => rfl⟩
  | cons a tl ih =>
      cases tl with
      | nil =>
          exact ⟨hwf a List.mem_cons_self,
            by simp [wOrList]; exact Nat.le_trans (hc a List.mem_cons_self) (by omega),
            fun z vals => by simp [wOrList]⟩
      | cons b tl' =>
          have ih' := ih (fun e he => hwf e (List.mem_cons_of_mem _ he))
            (fun e he => hc e (List.mem_cons_of_mem _ he))
          have ha := hwf a List.mem_cons_self
          have hac := hc a List.mem_cons_self
          refine ⟨⟨ha, ih'.1⟩, ?_, fun z vals => ?_⟩
          · simp only [wOrList, WExpr.cost, List.length_cons, Nat.succ_mul] at ih' ⊢
            omega
          · simp only [wOrList, WExpr.eval, ih'.2.2 z vals, List.any_cons]

/-- Polynomial-size pure `OracleCircuit` realizability for 2-argument functions `f x y`
when `|y| ≤ by_c * (|x| + 1)^by_k`. -/
def HasPolyCircuits₂ (f : Word → Word → Bool) (by_c by_k cf kf : Nat) : Prop :=
  ∀ n m : Nat, m ≤ by_c * (n + 1) ^ by_k →
    ∃ C : OracleCircuit.Circuit,
      (OracleCircuit.encode C).length ≤ cf * (n + 1) ^ kf ∧
      C.WellFormed ∧ C.varCount = n + m ∧
      ∀ x y : Word, x.length = n → y.length = m → evalPure C (x ++ y) = f x y

/-- Polynomial-size pure `OracleCircuit` realizability for 3-argument functions `f x y z`
when `|y| ≤ by_c * (|x| + 1)^by_k` and `|z| ≤ bz_c * (|x| + 1)^bz_k`. -/
def HasPolyCircuits₃ (f : Word → Word → Word → Bool)
    (by_c by_k bz_c bz_k cf kf : Nat) : Prop :=
  ∀ n m₁ m₂ : Nat, m₁ ≤ by_c * (n + 1) ^ by_k → m₂ ≤ bz_c * (n + 1) ^ bz_k →
    ∃ C : OracleCircuit.Circuit,
      (OracleCircuit.encode C).length ≤ cf * (n + 1) ^ kf ∧
      C.WellFormed ∧ C.varCount = n + m₁ + m₂ ∧
      ∀ x y z : Word, x.length = n → y.length = m₁ → z.length = m₂ →
        evalPure C (x ++ y ++ z) = f x y z

private theorem poly_bound_up {u n c₀ k₀ c₁ k₁ : Nat}
    (hu : u ≤ c₀ * (n + 1) ^ k₀) (hc : c₀ ≤ c₁) (hk : k₀ ≤ k₁) :
    u ≤ c₁ * (n + 1) ^ k₁ :=
  Nat.le_trans hu (Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos n) hk))

private theorem hasPolyCircuits₂_lift_bound {f : Word → Word → Bool} {c₀ k₀ cf kf c₁ k₁ : Nat}
    (hC : HasPolyCircuits₂ f c₀ k₀ cf kf) (hc : c₁ ≤ c₀) (hk : k₁ ≤ k₀) :
    HasPolyCircuits₂ f c₁ k₁ cf kf := fun n m hm =>
  hC n m (poly_bound_up hm hc hk)

private theorem hasPolyCircuits₂_to_₃_ignore3 {f : Word → Word → Bool}
    {by_c by_k cf kf : Nat} (bz_c bz_k : Nat)
    (hC : HasPolyCircuits₂ f by_c by_k cf kf) :
    HasPolyCircuits₃ (fun x y _ => f x y) by_c by_k bz_c bz_k
      (cf + 1 + by_c + bz_c) (max kf (max by_k (max bz_k 1))) := by
  intro n m₁ m₂ hm₁ hm₂
  obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hC n m₁ hm₁
  let K := max kf (max by_k (max bz_k 1))
  let D := liftVarCount (n + m₁ + m₂) C
  have hN1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hlenD : (OracleCircuit.encode D).length ≤ (cf + 1 + by_c + bz_c) * (n + 1) ^ K := by
    have h1 : (OracleCircuit.encode D).length ≤ (OracleCircuit.encode C).length + (n + m₁ + m₂) :=
      encode_liftVarCount_length_le (n + m₁ + m₂) C
    have hc1 : (OracleCircuit.encode C).length ≤ cf * (n + 1) ^ K :=
      Nat.le_trans hClen (Nat.mul_le_mul_left cf (Nat.pow_le_pow_right hN1 (Nat.le_max_left _ _)))
    have hn1 : n ≤ 1 * (n + 1) ^ K := by
      rw [Nat.one_mul]
      exact Nat.le_trans (Nat.le_succ n) (by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1
          (le_trans (le_trans (Nat.le_max_right bz_k 1) (Nat.le_max_right by_k _)) (Nat.le_max_right kf _)))
    have hm₁' : m₁ ≤ by_c * (n + 1) ^ K :=
      poly_bound_up hm₁ (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_right kf _))
    have hm₂' : m₂ ≤ bz_c * (n + 1) ^ K :=
      poly_bound_up hm₂ (Nat.le_refl _)
        (le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right by_k _)) (Nat.le_max_right kf _))
    have hexp : (cf + 1 + by_c + bz_c) * (n + 1) ^ K =
        cf * (n + 1) ^ K + 1 * (n + 1) ^ K + by_c * (n + 1) ^ K + bz_c * (n + 1) ^ K := by
      simp only [Nat.add_mul]
    rw [hexp]
    omega
  refine ⟨D, hlenD, liftVarCount_wellFormed hCwf (hCvc ▸ Nat.le_add_right _ _), rfl, ?_⟩
  intro x y z hx hy _
  rw [evalPure_liftVarCount hCwf hCvc (x ++ y ++ z)]
  have htk : (x ++ y ++ z).take (n + m₁) = x ++ y := by
    rw [List.take_left' (by simp only [List.length_append, hx, hy])]
  rw [htk]
  exact hCev x y hx hy

private theorem hardwire_circuits₂_slice {L : Word → Bool} {D : Word → Word → Bool}
    {cg kg cD kD : Nat} (hCirc : HasPolyCircuits₂ D cg kg cD kD)
    (hSlice : ∀ n : Nat, ∃ g : Word, g.length ≤ cg * (n + 1) ^ kg ∧
      ∀ x : Word, x.length = n → D x g = L x) :
    InPPoly L := by
  refine ⟨cD, kD, fun n => ?_⟩
  obtain ⟨g, hg_len, hg_dec⟩ := hSlice n
  obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hCirc n g.length hg_len
  let C' := hardwireTail n g C
  refine ⟨C', Nat.le_trans (encode_hardwireTail_length_le g (hCvc ▸ Nat.le_add_right n g.length)) hClen,
    hardwireTail_wellFormed hCwf, rfl, fun x hx => ?_⟩
  rw [evalPure_hardwireTail g C hx, hCev x g hx rfl]
  exact hg_dec x hx

/-! ### `evalTableMuxCircuit`: Linear-Size Pure MUX Circuit for `evalTable m (g.take (2^m)) (x.take m)` -/

private def tableMuxExpr (n ng : Nat) : Nat → Nat → Nat → WExpr
  | 0, _, tOff => if tOff < ng then .input (n + tOff) else .const false
  | k + 1, xOff, tOff =>
      let lo := tableMuxExpr n ng k (xOff + 1) tOff
      let hi := tableMuxExpr n ng k (xOff + 1) (tOff + 2 ^ k)
      .or (.and (.neg (.input xOff)) lo) (.and (.input xOff) hi)

private theorem tableMuxExpr_wf (n ng : Nat) :
    ∀ k xOff tOff : Nat, xOff + k ≤ n → (tableMuxExpr n ng k xOff tOff).wf (n + ng) 0
  | 0, _, tOff, _ => by
      dsimp only [tableMuxExpr]
      split_ifs with ht
      · change n + tOff < n + ng; omega
      · trivial
  | k + 1, xOff, tOff, hle => by
      have hx : xOff < n + ng := by omega
      have h1 := tableMuxExpr_wf n ng k (xOff + 1) tOff (by omega)
      have h2 := tableMuxExpr_wf n ng k (xOff + 1) (tOff + 2 ^ k) (by omega)
      exact ⟨⟨hx, h1⟩, ⟨hx, h2⟩⟩

private theorem tableMuxExpr_cost_le (n ng : Nat) :
    ∀ k xOff tOff : Nat, (tableMuxExpr n ng k xOff tOff).cost + 9 ≤ 10 * 2 ^ k
  | 0, _, _ => by
      dsimp only [tableMuxExpr]
      split_ifs <;> (change 1 + 9 ≤ 10 * 2 ^ 0; decide)
  | k + 1, xOff, tOff => by
      have c1 := tableMuxExpr_cost_le n ng k (xOff + 1) tOff
      have c2 := tableMuxExpr_cost_le n ng k (xOff + 1) (tOff + 2 ^ k)
      dsimp only [tableMuxExpr, WExpr.cost]
      rw [Nat.pow_succ 2 k, Nat.mul_comm (2 ^ k) 2]
      omega

private theorem wordPos_append_right_word {z : Word} {xs ys : List Word} (hnot : z ∉ xs) :
    wordPos (xs ++ ys) z = xs.length + wordPos ys z := by
  induction xs with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | cons a tl ih =>
      have hne : z ≠ a := fun heq => hnot (heq ▸ List.mem_cons_self ..)
      have hnt : z ∉ tl := fun hm => hnot (List.mem_cons_of_mem _ hm)
      simp only [List.cons_append, wordPos, hne, ↓reduceIte, ih hnt, List.length_cons]
      omega

private theorem wordPos_append_left_word {z : Word} {xs ys : List Word} (hmem : z ∈ xs) :
    wordPos (xs ++ ys) z = wordPos xs z := by
  induction xs with
  | nil => cases hmem
  | cons a tl ih =>
      simp only [List.cons_append, wordPos]
      by_cases hza : z = a
      · simp only [hza, ↓reduceIte]
      · simp only [hza, ↓reduceIte]
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact absurd rfl hza
        · exact congrArg (· + 1) (ih htl)

private theorem wordPos_map_cons (b : Bool) (w : Word) (ws : List Word) :
    wordPos (ws.map (b :: ·)) (b :: w) = wordPos ws w := by
  induction ws with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.map_cons, wordPos]
      by_cases hw : w = a
      · subst hw; simp only [↓reduceIte]
      · have hne : b :: w ≠ b :: a := fun h => hw (List.cons.inj h).2
        simp only [hne, hw, ↓reduceIte, ih]

private theorem wordIndex_cons (b : Bool) {k : Nat} {w : Word} (hw : w.length = k) :
    wordIndex (k + 1) (b :: w) = (if b then 2 ^ k else 0) + wordIndex k w := by
  dsimp only [wordIndex, wordsOfLen]
  have hmem : w ∈ wordsOfLen k := (ConstructiveKarpLipton.mem_wordsOfLen_iff k w).mpr hw
  cases b
  · have hmemL : false :: w ∈ (wordsOfLen k).map (false :: ·) :=
      List.mem_map.mpr ⟨w, hmem, rfl⟩
    rw [wordPos_append_left_word hmemL, wordPos_map_cons]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · have hnotL : true :: w ∉ (wordsOfLen k).map (false :: ·) := by
      intro hm
      obtain ⟨_, _, hcons⟩ := List.mem_map.mp hm
      cases hcons
    rw [wordPos_append_right_word hnotL, List.length_map,
      ConstructiveKarpLipton.wordsOfLen_length, wordPos_map_cons]
    simp only [↓reduceIte]

private theorem wordIndex_lt : ∀ {m : Nat} {z : Word}, z.length = m → wordIndex m z < 2 ^ m
  | 0, [], _ => by
      simp only [wordIndex, wordsOfLen, wordPos, ↓reduceIte, Nat.pow_zero]; exact Nat.zero_lt_one
  | k + 1, b :: tl, hz => by
      have htl : tl.length = k := Nat.succ.inj hz
      have ih := wordIndex_lt htl
      rw [wordIndex_cons b htl, Nat.pow_succ 2 k, Nat.mul_two]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact Nat.lt_of_lt_of_le ih (Nat.le_add_right _ _)
      · simp only [↓reduceIte]
        exact Nat.add_lt_add_left ih (2 ^ k)

private theorem tableMuxExpr_eval (x g : Word) :
    ∀ k xOff tOff : Nat, xOff + k ≤ x.length →
      (tableMuxExpr x.length g.length k xOff tOff).eval (x ++ g) [] =
        OracleCircuit.lookup g (tOff + wordIndex k ((x.drop xOff).take k))
  | 0, xOff, tOff, _ => by
      have h0 : ((x.drop xOff).take 0).length = 0 := by simp
      have hidx : wordIndex 0 ((x.drop xOff).take 0) = 0 := by
        simp only [List.take_zero, wordIndex, wordsOfLen, wordPos, ↓reduceIte]
      rw [hidx, Nat.add_zero]
      dsimp only [tableMuxExpr]
      split_ifs with ht
      · simp only [WExpr.eval, OracleCircuit.lookup, List.getElem?_append_right (Nat.le_add_right _ _),
          Nat.add_sub_cancel_left]
      · simp only [WExpr.eval, OracleCircuit.lookup, List.getElem?_eq_none (Nat.not_lt.mp ht), Option.getD_none]
  | k + 1, xOff, tOff, hle => by
      have hlt_x : xOff < x.length := by omega
      have hdrop : (x.drop xOff).take (k + 1) = x[xOff] :: ((x.drop (xOff + 1)).take k) := by
        rw [List.drop_eq_getElem_cons hlt_x, List.take_succ_cons]
      have htake_len : ((x.drop (xOff + 1)).take k).length = k := by
        simp only [List.length_take, List.length_drop]; omega
      have hxbit : OracleCircuit.lookup (x ++ g) xOff = x[xOff] := by
        simp only [OracleCircuit.lookup, List.getElem?_append_left hlt_x,
          List.getElem?_eq_getElem hlt_x, Option.getD_some]
      have ih1 := tableMuxExpr_eval x g k (xOff + 1) tOff (by omega)
      have ih2 := tableMuxExpr_eval x g k (xOff + 1) (tOff + 2 ^ k) (by omega)
      dsimp only [tableMuxExpr, WExpr.eval]
      rw [hxbit, ih1, ih2, hdrop, wordIndex_cons x[xOff] htake_len]
      cases x[xOff]
      · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false,
          Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or, ↓reduceIte,
          Nat.add_assoc]

/-- Pure choice-free polynomial-size circuit computing `evalTable m (g.take (2^m)) (x.take m)`
on inputs `x ++ g` (`|x| = n`, `|g| = ng`). -/
def evalTableMuxCircuit (n ng m : Nat) : OracleCircuit.Circuit :=
  if m ≤ n then compileWExprPure (n + ng) (tableMuxExpr n ng m 0 0)
  else ⟨n + ng, [.falsum], 0⟩

theorem evalTableMuxCircuit_spec (n ng m : Nat) :
    let C := evalTableMuxCircuit n ng m
    (OracleCircuit.encode C).length ≤ 8 * (n + ng + 10 * 2 ^ m + 1) ^ 2 ∧
    C.WellFormed ∧ C.varCount = n + ng ∧
    ∀ x g : Word, x.length = n → g.length = ng →
      evalPure C (x ++ g) = evalTable m (g.take (2 ^ m)) (x.take m) := by
  dsimp only [evalTableMuxCircuit]
  split_ifs with hm
  · have hwf := tableMuxExpr_wf n ng m 0 0 (by omega)
    have hcost := tableMuxExpr_cost_le n ng m 0 0
    have hwfC := compileWExprPure_wellFormed hwf
    have hpure := compileWExprPure_pure hwf
    have hglen := compileWExprPure_gates_length_le hwf
    have henc := encode_pure_circuit_length_le (compileWExprPure (n + ng) (tableMuxExpr n ng m 0 0))
      hwfC rfl hpure
    have hNle : n + ng + (compileWExprPure (n + ng) (tableMuxExpr n ng m 0 0)).gates.length + 1 ≤
        n + ng + 10 * 2 ^ m + 1 := by omega
    refine ⟨Nat.le_trans henc (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hNle 2)),
      hwfC, rfl, fun x g hx hg => ?_⟩
    rw [compileWExprPure_evalPure hwf (x ++ g), ← hx, ← hg, tableMuxExpr_eval x g m 0 0 (by omega)]
    have htk : (x.take m).length = m := by simp only [List.length_take, hx]; exact Nat.min_eq_left hm
    have hidx : wordIndex m (x.take m) < 2 ^ m := wordIndex_lt htk
    have hlk : OracleCircuit.lookup (g.take (2 ^ m)) (wordIndex m (x.take m)) =
        OracleCircuit.lookup g (wordIndex m (x.take m)) := by
      simp only [OracleCircuit.lookup, List.getElem?_take_of_lt hidx]
    simp only [evalTable, htk, ↓reduceIte, hlk, List.drop_zero, Nat.zero_add]
  · have hwfC : (⟨n + ng, [.falsum], 0⟩ : OracleCircuit.Circuit).WellFormed :=
      ⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => by
        simp only [List.length_singleton] at hi
        obtain rfl : i = 0 := by omega
        rfl⟩
    have hpure : ∀ g ∈ ([.falsum] : List OracleCircuit.Gate), ∀ us, g ≠ OracleCircuit.Gate.oracle us :=
      fun g hg us => by
        simp only [List.mem_singleton] at hg; subst hg; intro h; cases h
    have henc := encode_pure_circuit_length_le ⟨n + ng, [.falsum], 0⟩ hwfC rfl hpure
    have hpos : 1 ≤ 10 * 2 ^ m := Nat.le_trans (by decide : 1 ≤ 10) (Nat.le_mul_of_pos_right 10 Nat.one_le_two_pow)
    have hNle : n + ng + 1 + 1 ≤ n + ng + 10 * 2 ^ m + 1 := by omega
    refine ⟨Nat.le_trans henc (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hNle 2)),
      hwfC, rfl, fun x g hx _ => ?_⟩
    have htk : (x.take m).length ≠ m := by simp only [List.length_take, hx]; omega
    simp only [evalTable, htk, ↓reduceIte]
    rfl

/-! ### `universalEvalCircuit`: Polynomial-Size Pure Universal Evaluator for `witnessToCircuit` -/

attribute [local irreducible] tableMuxExpr evalTableMuxCircuit

private def pickBitAt (n W off j : Nat) : WExpr :=
  if off + j < W then .input (n + off + j) else .const false

private def pickIdxExprs (n W off K : Nat) : List WExpr :=
  (List.range K).map fun r =>
    if r = 0 then
      .or (pickBitAt n W off 0) (wAndList ((List.range K).map fun i => .neg (pickBitAt n W off i)))
    else
      wAndList (pickBitAt n W off r :: (List.range r).map fun i => .neg (pickBitAt n W off i))

private theorem pickIdxExprs_spec (n W off K : Nat) (_hK : 0 < K) :
    let es := pickIdxExprs n W off K
    es.length = K ∧
    (∀ e ∈ es, e.wf (n + W) 0) ∧
    (∀ e ∈ es, e.cost ≤ 3 * K + 10) ∧
    ∀ (x w : Word) (r : Nat), x.length = n → w.length = W → r < K →
      ((es[r]?).getD (.const false)).eval (x ++ w) [] = decide (pickIdx K w off = r) := by
  intro es
  have hlen : es.length = K := by simp [es, pickIdxExprs]
  have hbit_wf : ∀ j, (pickBitAt n W off j).wf (n + W) 0 := fun j => by
    dsimp only [pickBitAt]; split_ifs with hj
    · change n + off + j < n + W; omega
    · trivial
  have hbit_cost : ∀ j, (pickBitAt n W off j).cost ≤ 1 := fun j => by
    dsimp only [pickBitAt]; split_ifs <;> exact Nat.le_refl 1
  have hbit_ev : ∀ (x w : Word) (j : Nat), x.length = n → w.length = W →
      (pickBitAt n W off j).eval (x ++ w) [] = OracleCircuit.lookup w (off + j) := by
    intro x w j hx hw
    dsimp only [pickBitAt]; split_ifs with hj
    · simp only [WExpr.eval, OracleCircuit.lookup,
        List.getElem?_append_right (by omega : x.length ≤ n + off + j), hx,
        show n + off + j - n = off + j from by omega]
    · have hge : w.length ≤ off + j := by omega
      simp only [WExpr.eval, OracleCircuit.lookup, List.getElem?_eq_none hge]
      rfl
  refine ⟨hlen, ?_, ?_, ?_⟩
  · intro e he
    simp only [es, pickIdxExprs, List.mem_map, List.mem_range] at he
    obtain ⟨r, _, rfl⟩ := he
    refine if hr0 : r = 0 then ?_ else ?_
    · simp only [hr0, ↓reduceIte]
      refine ⟨hbit_wf 0, (wAndList_spec _ (n + W) 0 2 (fun d hd => by
        simp only [List.mem_map, List.mem_range] at hd
        obtain ⟨i, _, rfl⟩ := hd; exact hbit_wf i) (fun d hd => by
        simp only [List.mem_map, List.mem_range] at hd
        obtain ⟨i, _, rfl⟩ := hd; exact Nat.succ_le_succ (hbit_cost i))).1⟩
    · simp only [hr0, ↓reduceIte]
      exact (wAndList_spec _ (n + W) 0 2 (fun d hd => by
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
        rcases hd with rfl | ⟨i, _, rfl⟩ <;> exact hbit_wf _) (fun d hd => by
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
        rcases hd with rfl | ⟨i, _, rfl⟩
        · exact Nat.le_trans (hbit_cost r) (by decide)
        · exact Nat.succ_le_succ (hbit_cost i))).1
  · intro e he
    simp only [es, pickIdxExprs, List.mem_map, List.mem_range] at he
    obtain ⟨r, hr, rfl⟩ := he
    refine if hr0 : r = 0 then ?_ else ?_
    · simp only [hr0, ↓reduceIte]
      have hc := (wAndList_spec ((List.range K).map fun i => WExpr.neg (pickBitAt n W off i)) (n + W) 0 2
        (fun d hd => by
          simp only [List.mem_map, List.mem_range] at hd; obtain ⟨i, _, rfl⟩ := hd; exact hbit_wf i)
        (fun d hd => by
          simp only [List.mem_map, List.mem_range] at hd; obtain ⟨i, _, rfl⟩ := hd
          exact Nat.succ_le_succ (hbit_cost i))).2.1
      simp only [List.length_map, List.length_range] at hc
      have hbc := hbit_cost 0
      change (pickBitAt n W off 0).cost +
        (wAndList ((List.range K).map fun i => WExpr.neg (pickBitAt n W off i))).cost + 4 ≤ 3 * K + 10
      omega
    · simp only [hr0, ↓reduceIte]
      have hc := (wAndList_spec (pickBitAt n W off r :: (List.range r).map fun i => WExpr.neg (pickBitAt n W off i))
        (n + W) 0 2
        (fun d hd => by
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
          rcases hd with rfl | ⟨i, _, rfl⟩ <;> exact hbit_wf _)
        (fun d hd => by
          simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
          rcases hd with rfl | ⟨i, _, rfl⟩
          · exact Nat.le_trans (hbit_cost r) (by decide)
          · exact Nat.succ_le_succ (hbit_cost i))).2.1
      simp only [List.length_cons, List.length_map, List.length_range] at hc
      omega
  · intro x w r hx hw hr
    have hr_es : r < es.length := hlen ▸ hr
    rw [List.getElem?_eq_getElem hr_es, Option.getD_some]
    simp only [es, pickIdxExprs, List.getElem_map, List.getElem_range]
    cases hfind : (List.range K).find? fun i => OracleCircuit.lookup w (off + i) with
    | none =>
        have hnone : ∀ i < K, OracleCircuit.lookup w (off + i) = false := fun i hi =>
          Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind i (List.mem_range.mpr hi))
        have hp : pickIdx K w off = 0 := by simp [pickIdx, hfind]
        rw [hp]
        refine if hr0 : r = 0 then ?_ else ?_
        · subst hr0
          simp only [↓reduceIte, WExpr.eval, decide_true]
          rw [(wAndList_spec _ (n + W) 0 2 (fun d hd => by
            simp only [List.mem_map, List.mem_range] at hd; obtain ⟨i, _, rfl⟩ := hd; exact hbit_wf i)
            (fun d hd => by
              simp only [List.mem_map, List.mem_range] at hd; obtain ⟨i, _, rfl⟩ := hd
              exact Nat.succ_le_succ (hbit_cost i))).2.2 (x ++ w) []]
          have hall : (((List.range K).map fun i => WExpr.neg (pickBitAt n W off i)).all
              (·.eval (x ++ w) [])) = true := by
            rw [List.all_map, List.all_eq_true]
            intro i hi
            simp only [Function.comp_def, WExpr.eval, hbit_ev x w i hx hw,
              hnone i (List.mem_range.mp hi), Bool.not_false]
          rw [hall, Bool.or_true]
        · simp only [hr0, ↓reduceIte, decide_eq_false (Ne.symm hr0)]
          rw [(wAndList_spec _ (n + W) 0 2 (fun d hd => by
            simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
            rcases hd with rfl | ⟨i, _, rfl⟩ <;> exact hbit_wf _)
            (fun d hd => by
              simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
              rcases hd with rfl | ⟨i, _, rfl⟩
              · exact Nat.le_trans (hbit_cost r) (by decide)
              · exact Nat.succ_le_succ (hbit_cost i))).2.2 (x ++ w) []]
          simp only [List.all_cons, hbit_ev x w r hx hw, hnone r hr, Bool.false_and]
    | some idx =>
        obtain ⟨_, i, hi_r, hget, hbefore⟩ := List.find?_eq_some_iff_getElem.mp hfind
        simp only [List.getElem_range] at hget
        cases hget
        have hiK : idx < K := by simp only [List.length_range] at hi_r; exact hi_r
        have htrue : OracleCircuit.lookup w (off + idx) = true :=
          List.find?_some (p := fun i => OracleCircuit.lookup w (off + i)) hfind
        have hfalse : ∀ j < idx, OracleCircuit.lookup w (off + j) = false := fun j hj => by
          have hb := hbefore j hj
          simp only [List.getElem_range, Bool.not_eq_true'] at hb; exact hb
        have hp : pickIdx K w off = idx := by simp [pickIdx, hfind]
        rw [hp]
        refine if hr0 : r = 0 then ?_ else ?_
        · subst hr0
          simp only [↓reduceIte, WExpr.eval, hbit_ev x w 0 hx hw, Nat.add_zero]
          rw [(wAndList_spec _ (n + W) 0 2 (fun d hd => by
            simp only [List.mem_map, List.mem_range] at hd; obtain ⟨j, _, rfl⟩ := hd; exact hbit_wf j)
            (fun d hd => by
              simp only [List.mem_map, List.mem_range] at hd; obtain ⟨j, _, rfl⟩ := hd
              exact Nat.succ_le_succ (hbit_cost j))).2.2 (x ++ w) []]
          have hall_f : (((List.range K).map fun i => WExpr.neg (pickBitAt n W off i)).all
              (·.eval (x ++ w) [])) = false := by
            rw [List.all_map, Bool.eq_false_iff]
            intro ht
            have hidx_t := List.all_eq_true.mp ht idx (List.mem_range.mpr hiK)
            simp only [Function.comp_def, WExpr.eval, hbit_ev x w idx hx hw, htrue] at hidx_t
            exact Bool.noConfusion hidx_t
          rw [hall_f, Bool.or_false]
          refine if hidx0 : idx = 0 then ?_ else ?_
          · subst hidx0; simp only [Nat.add_zero] at htrue; simp only [htrue, decide_true]
          · have hf0 := hfalse 0 (Nat.pos_of_ne_zero hidx0)
            simp only [Nat.add_zero] at hf0
            simp only [hf0, decide_eq_false hidx0]
        · simp only [hr0, ↓reduceIte]
          rw [(wAndList_spec _ (n + W) 0 2 (fun d hd => by
            simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
            rcases hd with rfl | ⟨j, _, rfl⟩ <;> exact hbit_wf _)
            (fun d hd => by
              simp only [List.mem_cons, List.mem_map, List.mem_range] at hd
              rcases hd with rfl | ⟨j, _, rfl⟩
              · exact Nat.le_trans (hbit_cost r) (by decide)
              · exact Nat.succ_le_succ (hbit_cost j))).2.2 (x ++ w) []]
          simp only [List.all_cons, hbit_ev x w r hx hw]
          refine if heq : idx = r then ?_ else ?_
          · subst heq
            simp only [htrue, Bool.true_and, decide_true]
            rw [List.all_map, List.all_eq_true]
            intro j hj
            have hjr := List.mem_range.mp hj
            simp only [Function.comp_def, WExpr.eval, hbit_ev x w j hx hw, hfalse j hjr, Bool.not_false]
          · simp only [decide_eq_false heq]
            refine if hlt : r < idx then ?_ else ?_
            · simp only [hfalse r hlt, Bool.false_and]
            · have hij : idx < r := by omega
              rw [Bool.and_eq_false_iff]; right
              rw [List.all_map, Bool.eq_false_iff]
              intro ht
              have hidx_t := List.all_eq_true.mp ht idx (List.mem_range.mpr hij)
              simp only [Function.comp_def, WExpr.eval, hbit_ev x w idx hx hw, htrue] at hidx_t
              exact Bool.noConfusion hidx_t

attribute [local irreducible] pickBitAt pickIdxExprs

private def wireOneHot (K : Nat) (vals : Word) (sel : List Nat) (idx : Nat) : Prop :=
  sel.length = K ∧ ∀ r < K, OracleCircuit.lookup vals ((sel[r]?).getD 0) = decide (idx = r)

private theorem wireOneHot_mono {K idx : Nat} {gs₁ gs₂ : List OracleCircuit.Gate}
    {sel : List Nat} (hsuf : ∃ suf, gs₂ = gs₁ ++ suf) (hmem : ∀ u ∈ sel, u < gs₁.length)
    (z : Word) (hone : wireOneHot K (OracleCircuit.evalGates emptyOracle z gs₁ []) sel idx) :
    wireOneHot K (OracleCircuit.evalGates emptyOracle z gs₂ []) sel idx := by
  obtain ⟨suf, rfl⟩ := hsuf
  refine ⟨hone.1, fun r hr => ?_⟩
  have hrs : r < sel.length := hone.1 ▸ hr
  have hu : (sel[r]?).getD 0 < gs₁.length := by
    rw [List.getElem?_eq_getElem hrs, Option.getD_some]
    exact hmem _ (List.getElem_mem hrs)
  exact (evalGates_pure_prefix z (acc := [])
    (by simp only [List.length_nil, Nat.zero_add]; exact hu)).trans (hone.2 r hr)

private def wireSelect (sel : List Nat) (f : Nat → WExpr) : WExpr :=
  wOrList ((List.range sel.length).map fun r => .and (.wire ((sel[r]?).getD 0)) (f r))

private theorem wireSelect_spec {n B C K idx : Nat} {sel : List Nat} {f : Nat → WExpr}
    (hlen : sel.length = K) (hidx : idx < K) (hsel : ∀ u ∈ sel, u < B)
    (hwf : ∀ r < K, (f r).wf n B) (hc : ∀ r < K, (f r).cost ≤ C) :
    (wireSelect sel f).wf n B ∧ (wireSelect sel f).cost ≤ K * (C + 5) + 1 ∧
    ∀ z vals, wireOneHot K vals sel idx → (wireSelect sel f).eval z vals = (f idx).eval z vals := by
  let items := (List.range sel.length).map fun r => WExpr.and (.wire ((sel[r]?).getD 0)) (f r)
  have hi_wf : ∀ e ∈ items, e.wf n B := fun e he => by
    simp only [items, List.mem_map, List.mem_range] at he
    obtain ⟨r, hr, rfl⟩ := he
    rw [List.getElem?_eq_getElem hr, Option.getD_some]
    exact ⟨hsel sel[r] (List.getElem_mem hr), hwf r (hlen ▸ hr)⟩
  have hi_c : ∀ e ∈ items, e.cost ≤ C + 1 := fun e he => by
    simp only [items, List.mem_map, List.mem_range] at he
    obtain ⟨r, hr, rfl⟩ := he
    have := hc r (hlen ▸ hr)
    dsimp only [WExpr.cost]; omega
  obtain ⟨hw, hc_all, hev⟩ := wOrList_spec items n B (C + 1) hi_wf hi_c
  have hil : items.length = K := by simp [items, hlen]
  rw [hil] at hc_all
  refine ⟨hw, by change (wOrList items).cost ≤ _; omega, fun z vals hone => ?_⟩
  change (wOrList items).eval z vals = _
  rw [hev z vals, List.any_map]
  cases hfv : (f idx).eval z vals with
  | true =>
      rw [List.any_eq_true]
      exact ⟨idx, List.mem_range.mpr (hlen ▸ hidx), by
        simp only [Function.comp_def, WExpr.eval, hone.2 idx hidx, decide_true, hfv, Bool.and_self]⟩
  | false =>
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨r, hr_mem, hr_t⟩ := List.any_eq_true.mp hany
      have hr : r < K := hlen ▸ List.mem_range.mp hr_mem
      simp only [Function.comp_def, WExpr.eval, hone.2 r hr, Bool.and_eq_true, decide_eq_true_eq] at hr_t
      rcases hr_t with ⟨rfl, hft⟩
      rw [hfv] at hft; exact Bool.noConfusion hft

private def prevWireOrFalse (valWires : List Nat) (j u : Nat) : WExpr :=
  if u < j then .wire ((valWires[u]?).getD 0) else .const false

private def uSlotBranch (n j : Nat) (uSel vSel valWires : List Nat) (op : Nat) : WExpr :=
  match op with
  | 0 => .const false
  | 1 => .const true
  | 2 => wireSelect uSel fun u => if u < n then .input u else .const false
  | 3 => .neg (wireSelect uSel (prevWireOrFalse valWires j))
  | _ => .and (wireSelect uSel (prevWireOrFalse valWires j))
              (wireSelect vSel (prevWireOrFalse valWires j))

private def uSlotEvalExpr (n j : Nat) (opSel uSel vSel : List Nat) (valWires : List Nat) : WExpr :=
  wireSelect opSel (uSlotBranch n j uSel vSel valWires)

private theorem uSlotEvalExpr_wf_cost {n S j B : Nat} (hS : 0 < S)
    {opSel uSel vSel valWires : List Nat}
    (hop_len : opSel.length = 5) (hu_len : uSel.length = S) (hv_len : vSel.length = S)
    (hop_mem : ∀ u ∈ opSel, u < B) (hu_mem : ∀ u ∈ uSel, u < B) (hv_mem : ∀ u ∈ vSel, u < B)
    (hprev_wf : ∀ u < S, (prevWireOrFalse valWires j u).wf (n + synthWitnessLen S) B)
    (hprev_c : ∀ u < S, (prevWireOrFalse valWires j u).cost ≤ 1) :
    let W := synthWitnessLen S
    (uSlotEvalExpr n j opSel uSel vSel valWires).wf (n + W) B ∧
    (uSlotEvalExpr n j opSel uSel vSel valWires).cost ≤ 5 * (12 * S + 3 + 5) + 1 := by
  intro W
  have hu_inp := wireSelect_spec (n := n + W) (B := B) (C := 1) (K := S) (idx := 0)
    (f := fun u => if u < n then .input u else .const false)
    (hlen := hu_len) hS hu_mem
    (fun u _ => by split_ifs with hu <;> [exact Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _); trivial])
    (fun u _ => by split_ifs <;> [exact Nat.le_refl 1; exact Nat.le_refl 1])
  have hu_pr := wireSelect_spec (n := n + W) (B := B) (C := 1) (K := S) (idx := 0)
    (f := prevWireOrFalse valWires j) (hlen := hu_len) hS hu_mem hprev_wf hprev_c
  have hv_pr := wireSelect_spec (n := n + W) (B := B) (C := 1) (K := S) (idx := 0)
    (f := prevWireOrFalse valWires j) (hlen := hv_len) hS hv_mem hprev_wf hprev_c
  have hbr_wf : ∀ op < 5, (uSlotBranch n j uSel vSel valWires op).wf (n + W) B := fun op _ => by
    rcases op with _ | _ | _ | _ | _ <;>
      first | trivial | exact hu_inp.1 | exact hu_pr.1 | exact ⟨hu_pr.1, hv_pr.1⟩
  have hbr_c : ∀ op < 5, (uSlotBranch n j uSel vSel valWires op).cost ≤ 12 * S + 3 := fun op _ => by
    have c1 := hu_inp.2.1; have c2 := hu_pr.2.1; have c3 := hv_pr.2.1
    rcases op with _ | _ | _ | _ | _
    · change 1 ≤ 12 * S + 3; omega
    · change 1 ≤ 12 * S + 3; omega
    · exact Nat.le_trans c1 (by omega)
    · change (wireSelect _ _).cost + 1 ≤ 12 * S + 3; omega
    · change (wireSelect _ _).cost + (wireSelect _ _).cost + 1 ≤ 12 * S + 3; omega
  have hus_spec := wireSelect_spec (n := n + W) (B := B) (C := 12 * S + 3) (K := 5) (idx := 0)
    (f := uSlotBranch n j uSel vSel valWires) (hlen := hop_len) (by decide) hop_mem hbr_wf hbr_c
  exact ⟨hus_spec.1, hus_spec.2.1⟩

private theorem uSlotEvalExpr_eval {n S j B : Nat} (hS : 0 < S) {x w : Word}
    (hx : x.length = n)
    {opSel uSel vSel valWires : List Nat}
    (hop_len : opSel.length = 5) (hu_len : uSel.length = S) (hv_len : vSel.length = S)
    (hop_mem : ∀ u ∈ opSel, u < B) (hu_mem : ∀ u ∈ uSel, u < B) (hv_mem : ∀ u ∈ vSel, u < B)
    (hprev_wf : ∀ u < S, (prevWireOrFalse valWires j u).wf (n + synthWitnessLen S) B)
    (hprev_c : ∀ u < S, (prevWireOrFalse valWires j u).cost ≤ 1)
    {vals prev : Word}
    (hop_V : wireOneHot 5 vals opSel (pickIdx 5 w (gateSlotOff S j)))
    (hu_V : wireOneHot S vals uSel (pickIdx S w (gateSlotOff S j + 5)))
    (hv_V : wireOneHot S vals vSel (pickIdx S w (gateSlotOff S j + 5 + S)))
    (hprev_V : ∀ u, (prevWireOrFalse valWires j u).eval (x ++ w) vals = OracleCircuit.lookup prev u) :
    (uSlotEvalExpr n j opSel uSel vSel valWires).eval (x ++ w) vals =
      (decodeGateSlot S w j).eval emptyOracle x prev := by
  let W := synthWitnessLen S
  have hu_inp := wireSelect_spec (n := n + W) (B := B) (C := 1) (K := S) (idx := 0)
    (f := fun u => if u < n then .input u else .const false)
    (hlen := hu_len) hS hu_mem
    (fun u _ => by split_ifs with hu <;> [exact Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _); trivial])
    (fun u _ => by split_ifs <;> [exact Nat.le_refl 1; exact Nat.le_refl 1])
  have hu_pr := wireSelect_spec (n := n + W) (B := B) (C := 1) (K := S) (idx := 0)
    (f := prevWireOrFalse valWires j) (hlen := hu_len) hS hu_mem hprev_wf hprev_c
  have hv_pr := wireSelect_spec (n := n + W) (B := B) (C := 1) (K := S) (idx := 0)
    (f := prevWireOrFalse valWires j) (hlen := hv_len) hS hv_mem hprev_wf hprev_c
  have hbr_wf : ∀ op < 5, (uSlotBranch n j uSel vSel valWires op).wf (n + W) B := fun op _ => by
    rcases op with _ | _ | _ | _ | _ <;>
      first | trivial | exact hu_inp.1 | exact hu_pr.1 | exact ⟨hu_pr.1, hv_pr.1⟩
  have hbr_c : ∀ op < 5, (uSlotBranch n j uSel vSel valWires op).cost ≤ 12 * S + 3 := fun op _ => by
    have c1 := hu_inp.2.1; have c2 := hu_pr.2.1; have c3 := hv_pr.2.1
    rcases op with _ | _ | _ | _ | _
    · change 1 ≤ 12 * S + 3; omega
    · change 1 ≤ 12 * S + 3; omega
    · exact Nat.le_trans c1 (by omega)
    · change (wireSelect _ _).cost + 1 ≤ 12 * S + 3; omega
    · change (wireSelect _ _).cost + (wireSelect _ _).cost + 1 ≤ 12 * S + 3; omega
  have hop_lt : pickIdx 5 w (gateSlotOff S j) < 5 := pickIdx_lt (by decide) w _
  have hu_lt : pickIdx S w (gateSlotOff S j + 5) < S := pickIdx_lt hS w _
  have hv_lt : pickIdx S w (gateSlotOff S j + 5 + S) < S := pickIdx_lt hS w _
  have hx_bit : ∀ u, (if u < n then WExpr.input u else .const false).eval (x ++ w) vals =
      OracleCircuit.lookup x u := fun u => by
    split_ifs with hu
    · simp only [WExpr.eval, OracleCircuit.lookup, List.getElem?_append_left (hx ▸ hu)]
    · simp only [WExpr.eval, OracleCircuit.lookup, List.getElem?_eq_none (hx ▸ Nat.not_lt.mp hu), Option.getD_none]
  dsimp only [uSlotEvalExpr]
  rw [(wireSelect_spec (n := n + W) (B := B) (C := 12 * S + 3) (K := 5)
    (f := uSlotBranch n j uSel vSel valWires) (hlen := hop_len)
    hop_lt hop_mem hbr_wf hbr_c).2.2 (x ++ w) _ hop_V]
  rcases hop : pickIdx 5 w (gateSlotOff S j) with _ | _ | _ | _ | _ | r
  · unfold uSlotBranch decodeGateSlot; dsimp only; rw [hop]; rfl
  · change (uSlotBranch n j uSel vSel valWires 1).eval (x ++ w) vals =
      (decodeGateSlot S w j).eval emptyOracle x prev
    unfold uSlotBranch decodeGateSlot; dsimp only; rw [hop]; rfl
  · change (uSlotBranch n j uSel vSel valWires 2).eval (x ++ w) vals =
      (decodeGateSlot S w j).eval emptyOracle x prev
    unfold uSlotBranch decodeGateSlot; dsimp only; rw [hop]
    change (wireSelect uSel fun u => if u < n then .input u else .const false).eval (x ++ w) vals =
      (OracleCircuit.Gate.input (pickIdx S w (gateSlotOff S j + 5))).eval emptyOracle x prev
    rw [(wireSelect_spec (n := n + W) (B := B) (C := 1) (K := S)
      (f := fun u => if u < n then .input u else .const false) (hlen := hu_len)
      hu_lt hu_mem
      (fun u _ => by split_ifs with hu <;> [exact Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _); trivial])
      (fun u _ => by split_ifs <;> [exact Nat.le_refl 1; exact Nat.le_refl 1])).2.2 (x ++ w) _ hu_V]
    exact hx_bit _
  · change (uSlotBranch n j uSel vSel valWires 3).eval (x ++ w) vals =
      (decodeGateSlot S w j).eval emptyOracle x prev
    unfold uSlotBranch decodeGateSlot; dsimp only; rw [hop]
    change (!(wireSelect uSel (prevWireOrFalse valWires j)).eval (x ++ w) vals) =
      (OracleCircuit.Gate.neg (pickIdx S w (gateSlotOff S j + 5))).eval emptyOracle x prev
    rw [(wireSelect_spec (n := n + W) (B := B) (C := 1) (K := S) (f := prevWireOrFalse valWires j)
      (hlen := hu_len) hu_lt hu_mem hprev_wf hprev_c).2.2 (x ++ w) _ hu_V, hprev_V]
    rfl
  · change (uSlotBranch n j uSel vSel valWires 4).eval (x ++ w) vals =
      (decodeGateSlot S w j).eval emptyOracle x prev
    unfold uSlotBranch decodeGateSlot; dsimp only; rw [hop]
    change ((wireSelect uSel (prevWireOrFalse valWires j)).eval (x ++ w) vals &&
        (wireSelect vSel (prevWireOrFalse valWires j)).eval (x ++ w) vals) =
      (OracleCircuit.Gate.conj (pickIdx S w (gateSlotOff S j + 5))
        (pickIdx S w (gateSlotOff S j + 5 + S))).eval emptyOracle x prev
    rw [(wireSelect_spec (n := n + W) (B := B) (C := 1) (K := S) (f := prevWireOrFalse valWires j)
      (hlen := hu_len) hu_lt hu_mem hprev_wf hprev_c).2.2 (x ++ w) _ hu_V,
      (wireSelect_spec (n := n + W) (B := B) (C := 1) (K := S) (f := prevWireOrFalse valWires j)
      (hlen := hv_len) hv_lt hv_mem hprev_wf hprev_c).2.2 (x ++ w) _ hv_V, hprev_V, hprev_V]
    rfl
  · rw [hop] at hop_lt; omega

attribute [local irreducible] uSlotBranch uSlotEvalExpr

private def emitUnivStep (n S j : Nat) (gs : List OracleCircuit.Gate) (valWires : List Nat) :
    List OracleCircuit.Gate × List Nat :=
  let off := gateSlotOff S j
  let W := synthWitnessLen S
  let rOp := emitWExprList gs (pickIdxExprs n W off 5)
  let rU := emitWExprList rOp.1 (pickIdxExprs n W (off + 5) S)
  let rV := emitWExprList rU.1 (pickIdxExprs n W (off + 5 + S) S)
  let rVal := emitWExpr rV.1 (uSlotEvalExpr n j rOp.2 rU.2 rV.2 valWires)
  (rVal.1, valWires ++ [rVal.2])

private def emitUnivLoop (n S : Nat) (gs₀ : List OracleCircuit.Gate) :
    Nat → List OracleCircuit.Gate × List Nat
  | 0 => (gs₀, [])
  | j + 1 =>
      let prev := emitUnivLoop n S gs₀ j
      emitUnivStep n S j prev.1 prev.2

private def UnivInv (n S k : Nat) (gs₀ st_gs : List OracleCircuit.Gate) (valWires : List Nat) : Prop :=
  PureGatesWF (n + synthWitnessLen S) st_gs ∧
  (∃ suf, st_gs = gs₀ ++ suf) ∧
  valWires.length = k ∧
  (∀ u ∈ valWires, u < st_gs.length) ∧
  st_gs.length ≤ gs₀.length + k * (40 * S ^ 2 + 120 * S + 170) ∧
  ∀ (x w : Word), x.length = n → w.length = synthWitnessLen S →
    let vals := OracleCircuit.evalGates emptyOracle (x ++ w) st_gs []
    let prev := OracleCircuit.evalGates emptyOracle x ((List.range k).map (decodeGateSlot S w)) []
    ∀ i < k, OracleCircuit.lookup vals ((valWires[i]?).getD 0) = OracleCircuit.lookup prev i

private theorem emitUnivStep_spec {n S j : Nat} {gs₀ gs : List OracleCircuit.Gate}
    {valWires : List Nat} (hS : 0 < S) (inv : UnivInv n S j gs₀ gs valWires) :
    let r := emitUnivStep n S j gs valWires
    UnivInv n S (j + 1) gs₀ r.1 r.2 := by
  obtain ⟨hwf, ⟨s0, hs0⟩, hvlen, hvmem, hlen_le, hev⟩ := inv
  dsimp only [emitUnivStep]
  let W := synthWitnessLen S
  let off := gateSlotOff S j
  generalize hesOp : pickIdxExprs n W off 5 = esOp
  generalize hesU : pickIdxExprs n W (off + 5) S = esU
  generalize hesV : pickIdxExprs n W (off + 5 + S) S = esV
  have hop_sp := pickIdxExprs_spec n W off 5 (by decide)
  rw [hesOp] at hop_sp
  obtain ⟨hop_len, hop_wf, hop_c, hop_ev⟩ := hop_sp
  have hu_sp := pickIdxExprs_spec n W (off + 5) S hS
  rw [hesU] at hu_sp
  obtain ⟨hu_len, hu_wf, hu_c, hu_ev⟩ := hu_sp
  have hv_sp := pickIdxExprs_spec n W (off + 5 + S) S hS
  rw [hesV] at hv_sp
  obtain ⟨hv_len, hv_wf, hv_c, hv_ev⟩ := hv_sp
  generalize hrOp : emitWExprList gs esOp = rOp
  have hsp1 := emitWExprList_spec (n + W) esOp gs 25 hwf
    (fun e he => wExpr_wf_mono (Nat.zero_le _) (hop_wf e he))
    (fun e he => Nat.le_trans (hop_c e he) (by decide))
  rw [hrOp] at hsp1
  obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, hmem1, hcnt1, hev1⟩ := hsp1
  generalize hrU : emitWExprList rOp.1 esU = rU
  have hsp2 := emitWExprList_spec (n + W) esU rOp.1 (3 * S + 10) hwf1
    (fun e he => wExpr_wf_mono (Nat.zero_le _) (hu_wf e he)) hu_c
  rw [hrU] at hsp2
  obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hmem2, hcnt2, hev2⟩ := hsp2
  generalize hrV : emitWExprList rU.1 esV = rV
  have hsp3 := emitWExprList_spec (n + W) esV rU.1 (3 * S + 10) hwf2
    (fun e he => wExpr_wf_mono (Nat.zero_le _) (hv_wf e he)) hv_c
  rw [hrV] at hsp3
  obtain ⟨hwf3, ⟨s3, hs3⟩, hlen3, hmem3, hcnt3, hev3⟩ := hsp3
  have hle1 : gs.length ≤ rOp.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
  have hle2 : rOp.1.length ≤ rU.1.length := by rw [hs2, List.length_append]; exact Nat.le_add_right _ _
  have hle3 : rU.1.length ≤ rV.1.length := by rw [hs3, List.length_append]; exact Nat.le_add_right _ _
  have hle23 : rOp.1.length ≤ rV.1.length := Nat.le_trans hle2 hle3
  have hle123 : gs.length ≤ rV.1.length := Nat.le_trans hle1 hle23
  have hop_mem3 : ∀ u ∈ rOp.2, u < rV.1.length := fun u hu => Nat.lt_of_lt_of_le (hmem1 u hu) hle23
  have hu_mem3 : ∀ u ∈ rU.2, u < rV.1.length := fun u hu => Nat.lt_of_lt_of_le (hmem2 u hu) hle3
  have hv_mem3 : ∀ u ∈ rV.2, u < rV.1.length := hmem3
  have hv_mem_V : ∀ u ∈ valWires, u < rV.1.length := fun u hu => Nat.lt_of_lt_of_le (hvmem u hu) hle123
  have hprev_wf : ∀ u < S, (prevWireOrFalse valWires j u).wf (n + W) rV.1.length := fun u _ => by
    dsimp only [prevWireOrFalse]; split_ifs with huj
    · have hu_v : u < valWires.length := hvlen ▸ huj
      rw [List.getElem?_eq_getElem hu_v, Option.getD_some]
      exact hv_mem_V _ (List.getElem_mem hu_v)
    · trivial
  have hprev_c : ∀ u < S, (prevWireOrFalse valWires j u).cost ≤ 1 := fun u _ => by
    dsimp only [prevWireOrFalse]; split_ifs
    · exact Nat.zero_le 1
    · exact Nat.le_refl 1
  obtain ⟨hus_wf, hus_cost⟩ := uSlotEvalExpr_wf_cost (n := n) (S := S) (j := j) (B := rV.1.length) hS
    (hlen1.trans hop_len) (hlen2.trans hu_len) (hlen3.trans hv_len) hop_mem3 hu_mem3 hv_mem3
    hprev_wf hprev_c
  generalize hrVal : emitWExpr rV.1 (uSlotEvalExpr n j rOp.2 rU.2 rV.2 valWires) = rVal
  have hsp4 := emitWExpr_spec (n + W) (uSlotEvalExpr n j rOp.2 rU.2 rV.2 valWires) rV.1 hwf3 hus_wf
  rw [hrVal] at hsp4
  obtain ⟨hwf4, ⟨s4, hs4⟩, hcnt4, hout4, hev4⟩ := hsp4
  refine ⟨hwf4, ⟨s0 ++ s1 ++ s2 ++ s3 ++ s4, by
    rw [hs4, hs3, hs2, hs1, hs0]; simp only [List.append_assoc]⟩,
    by rw [List.length_append, List.length_singleton, hvlen], ?_, ?_, ?_⟩
  · intro u hu
    rw [List.mem_append, List.mem_singleton] at hu
    rcases hu with hprev | rfl
    · have h1 := hvmem u hprev
      have hle4 : rV.1.length ≤ rVal.1.length := by rw [hs4, List.length_append]; exact Nat.le_add_right _ _
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans hle123 hle4)
    · exact hout4
  · rw [Nat.succ_mul]
    have h40 : 5 * 25 + S * (3 * S + 10) + S * (3 * S + 10) + (5 * (12 * S + 3 + 5) + 1) ≤
        40 * S ^ 2 + 120 * S + 170 := by
      have hS2 : S * S = S ^ 2 := (Nat.pow_two S).symm
      rw [Nat.mul_add, Nat.mul_left_comm S 3 S, hS2, Nat.mul_comm S 10]; omega
    rw [hop_len] at hcnt1; rw [hu_len] at hcnt2; rw [hv_len] at hcnt3
    omega
  · intro x w hx hw
    have eval1 : wireOneHot 5 (OracleCircuit.evalGates emptyOracle (x ++ w) rOp.1 []) rOp.2
        (pickIdx 5 w off) := ⟨hlen1.trans hop_len, fun r hr => by
      have hi_e : r < esOp.length := by rw [hop_len]; exact hr
      have h1 := hev1 (x ++ w) r hi_e
      have hzw := wExpr_eval_zero_wires esOp[r] (hop_wf _ (List.getElem_mem hi_e)) (x ++ w)
        (OracleCircuit.evalGates emptyOracle (x ++ w) gs [])
      have h2 := hop_ev x w r hx hw hr
      rw [List.getElem?_eq_getElem hi_e, Option.getD_some] at h2
      exact (h1.trans hzw).trans h2⟩
    have eval2 : wireOneHot S (OracleCircuit.evalGates emptyOracle (x ++ w) rU.1 []) rU.2
        (pickIdx S w (off + 5)) := ⟨hlen2.trans hu_len, fun r hr => by
      have hi_e : r < esU.length := by rw [hu_len]; exact hr
      have h1 := hev2 (x ++ w) r hi_e
      have hzw := wExpr_eval_zero_wires esU[r] (hu_wf _ (List.getElem_mem hi_e)) (x ++ w)
        (OracleCircuit.evalGates emptyOracle (x ++ w) rOp.1 [])
      have h2 := hu_ev x w r hx hw hr
      rw [List.getElem?_eq_getElem hi_e, Option.getD_some] at h2
      exact (h1.trans hzw).trans h2⟩
    have eval3 : wireOneHot S (OracleCircuit.evalGates emptyOracle (x ++ w) rV.1 []) rV.2
        (pickIdx S w (off + 5 + S)) := ⟨hlen3.trans hv_len, fun r hr => by
      have hi_e : r < esV.length := by rw [hv_len]; exact hr
      have h1 := hev3 (x ++ w) r hi_e
      have hzw := wExpr_eval_zero_wires esV[r] (hv_wf _ (List.getElem_mem hi_e)) (x ++ w)
        (OracleCircuit.evalGates emptyOracle (x ++ w) rU.1 [])
      have h2 := hv_ev x w r hx hw hr
      rw [List.getElem?_eq_getElem hi_e, Option.getD_some] at h2
      exact (h1.trans hzw).trans h2⟩
    have hop_V := wireOneHot_mono (gs₂ := rV.1) ⟨s2 ++ s3, by rw [hs3, hs2, List.append_assoc]⟩
      hmem1 (x ++ w) eval1
    have hu_V := wireOneHot_mono (gs₂ := rV.1) ⟨s3, hs3⟩ hmem2 (x ++ w) eval2
    have hv_V := eval3
    let prev := OracleCircuit.evalGates emptyOracle x ((List.range j).map (decodeGateSlot S w)) []
    have hprev_len : prev.length = j := by
      simpa only [List.length_nil, Nat.zero_add, List.length_map, List.length_range] using
        evalGates_pure_length x ((List.range j).map (decodeGateSlot S w)) []
    have hprev_V : ∀ u, (prevWireOrFalse valWires j u).eval (x ++ w)
          (OracleCircuit.evalGates emptyOracle (x ++ w) rV.1 []) = OracleCircuit.lookup prev u := fun u => by
      dsimp only [prevWireOrFalse]
      split_ifs with huj
      · have huv : u < valWires.length := hvlen ▸ huj
        have hu_lt : (valWires[u]?).getD 0 < gs.length := by
          rw [List.getElem?_eq_getElem huv, Option.getD_some]; exact hvmem _ (List.getElem_mem huv)
        have hpre := evalGates_pure_prefix (x ++ w) (gs₁ := gs) (gs₂ := s1 ++ s2 ++ s3) (acc := [])
          (by simp only [List.length_nil, Nat.zero_add]; exact hu_lt)
        have h3eq : gs ++ (s1 ++ s2 ++ s3) = rV.1 := by
          rw [hs3, hs2, hs1]; simp only [List.append_assoc]
        rw [h3eq] at hpre
        exact hpre.trans (hev x w hx hw u huj)
      · have hge : prev.length ≤ u := hprev_len ▸ Nat.not_lt.mp huj
        simp only [WExpr.eval, OracleCircuit.lookup, List.getElem?_eq_none hge, Option.getD_none]
    have hev_step := uSlotEvalExpr_eval hS hx (hlen1.trans hop_len) (hlen2.trans hu_len) (hlen3.trans hv_len)
      hop_mem3 hu_mem3 hv_mem3 hprev_wf hprev_c hop_V hu_V hv_V hprev_V
    have hprev_succ : OracleCircuit.evalGates emptyOracle x
        ((List.range (j + 1)).map (decodeGateSlot S w)) [] =
        prev ++ [(decodeGateSlot S w j).eval emptyOracle x prev] := by
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        OracleCircuit.evalGates_append, OracleCircuit.evalGates]; rfl
    dsimp only
    intro i hi
    rw [hprev_succ]
    refine if hij : i < j then ?_ else ?_
    · have hiv : i < valWires.length := hvlen ▸ hij
      rw [List.getElem?_append_left hiv]
      have hu_lt_g : (valWires[i]?).getD 0 < gs.length := by
        rw [List.getElem?_eq_getElem hiv, Option.getD_some]; exact hvmem _ (List.getElem_mem hiv)
      have hpre := evalGates_pure_prefix (x ++ w) (gs₁ := gs) (gs₂ := s1 ++ s2 ++ s3 ++ s4) (acc := [])
        (by simp only [List.length_nil, Nat.zero_add]; exact hu_lt_g)
      have h4eq : gs ++ (s1 ++ s2 ++ s3 ++ s4) = rVal.1 := by
        rw [hs4, hs3, hs2, hs1]; simp only [List.append_assoc]
      rw [h4eq] at hpre
      have h_prev_lk : OracleCircuit.lookup (prev ++ [(decodeGateSlot S w j).eval emptyOracle x prev]) i =
          OracleCircuit.lookup prev i := by
        simp only [OracleCircuit.lookup, List.getElem?_append_left (hprev_len ▸ hij)]
      exact hpre.trans ((hev x w hx hw i hij).trans h_prev_lk.symm)
    · obtain rfl : i = j := by omega
      have hge : valWires.length ≤ i := hvlen ▸ Nat.le_refl _
      simp only [List.getElem?_append_right hge, hvlen, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      exact (hev4 (x ++ w)).trans (hev_step.trans (lookup_append_singleton hprev_len).symm)

private theorem emitUnivLoop_spec (n S : Nat) (hS : 0 < S) (gs₀ : List OracleCircuit.Gate)
    (hwf₀ : PureGatesWF (n + synthWitnessLen S) gs₀) :
    ∀ k : Nat, UnivInv n S k gs₀ (emitUnivLoop n S gs₀ k).1 (emitUnivLoop n S gs₀ k).2
  | 0 => ⟨hwf₀, ⟨[], (List.append_nil gs₀).symm⟩, rfl, fun _ h => False.elim (List.not_mem_nil h),
      by simp [emitUnivLoop], fun _ _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | k + 1 => emitUnivStep_spec hS (emitUnivLoop_spec n S hS gs₀ hwf₀ k)

attribute [local irreducible] emitUnivStep emitUnivLoop

private def outLtGExpr (rG rOut : List Nat) (S : Nat) : WExpr :=
  wOrList ((List.range S).map fun g =>
    .and (.wire ((rG[g]?).getD 0))
         (wOrList ((List.range (g + 1)).map fun o => .wire ((rOut[o]?).getD 0))))

private theorem outLtGExpr_spec {n B S G₀ outIdx : Nat} {rG rOut : List Nat}
    (hlenG : rG.length = S) (hlenOut : rOut.length = S)
    (hmemG : ∀ u ∈ rG, u < B) (hmemOut : ∀ u ∈ rOut, u < B) :
    (outLtGExpr rG rOut S).wf n B ∧
    (outLtGExpr rG rOut S).cost ≤ 4 * S ^ 2 + 6 * S + 1 ∧
    (∀ z vals, G₀ < S → outIdx < S →
      wireOneHot S vals rG G₀ → wireOneHot S vals rOut outIdx →
      (outLtGExpr rG rOut S).eval z vals = decide (outIdx < G₀ + 1)) := by
  let inner : Nat → WExpr := fun g =>
    wOrList ((List.range (g + 1)).map fun o => .wire ((rOut[o]?).getD 0))
  have hin_wf : ∀ g < S, (inner g).wf n B := fun g hg =>
    (wOrList_spec _ n B 0
      (fun e he => by
        simp only [List.mem_map, List.mem_range] at he
        obtain ⟨o, ho, rfl⟩ := he
        have hoS : o < rOut.length := hlenOut ▸ Nat.lt_of_lt_of_le ho hg
        rw [List.getElem?_eq_getElem hoS, Option.getD_some]
        exact hmemOut _ (List.getElem_mem hoS))
      (fun e he => by
        simp only [List.mem_map, List.mem_range] at he
        obtain ⟨o, _, rfl⟩ := he
        exact Nat.le_refl 0)).1
  have hin_cost : ∀ g < S, (inner g).cost ≤ 4 * S + 1 := fun g hg => by
    have hc := (wOrList_spec ((List.range (g + 1)).map fun o => WExpr.wire ((rOut[o]?).getD 0)) n B 0
      (fun e he => by
        simp only [List.mem_map, List.mem_range] at he
        obtain ⟨o, ho, rfl⟩ := he
        have hoS : o < rOut.length := hlenOut ▸ Nat.lt_of_lt_of_le ho hg
        rw [List.getElem?_eq_getElem hoS, Option.getD_some]
        exact hmemOut _ (List.getElem_mem hoS))
      (fun e he => by
        simp only [List.mem_map, List.mem_range] at he
        obtain ⟨o, _, rfl⟩ := he
        exact Nat.le_refl 0)).2.1
    simp only [List.length_map, List.length_range] at hc
    dsimp only [inner]
    omega
  let outerItems := (List.range S).map fun g => WExpr.and (.wire ((rG[g]?).getD 0)) (inner g)
  have hout_wf : ∀ e ∈ outerItems, e.wf n B := fun e he => by
    simp only [outerItems, List.mem_map, List.mem_range] at he
    obtain ⟨g, hg, rfl⟩ := he
    have hgS : g < rG.length := hlenG ▸ hg
    rw [List.getElem?_eq_getElem hgS, Option.getD_some]
    exact ⟨hmemG _ (List.getElem_mem hgS), hin_wf g hg⟩
  have hout_cost : ∀ e ∈ outerItems, e.cost ≤ 4 * S + 2 := fun e he => by
    simp only [outerItems, List.mem_map, List.mem_range] at he
    obtain ⟨g, hg, rfl⟩ := he
    have := hin_cost g hg
    dsimp only [WExpr.cost]
    omega
  obtain ⟨hwf, hc, hev⟩ := wOrList_spec outerItems n B (4 * S + 2) hout_wf hout_cost
  have hS2 : S * S = S ^ 2 := (Nat.pow_two S).symm
  have hlen_items : outerItems.length = S := by simp [outerItems]
  rw [hlen_items] at hc
  refine ⟨hwf, ?_, fun z vals hG hout honeG honeOut => ?_⟩
  · have hmul : S * (4 * S + 2 + 4) = 4 * S ^ 2 + 6 * S := by
      have h6 : S * (4 * S + 2 + 4) = S * (4 * S + 6) := rfl
      rw [h6, Nat.mul_add, Nat.mul_left_comm S 4 S, hS2, Nat.mul_comm S 6]
    change (wOrList outerItems).cost ≤ 4 * S ^ 2 + 6 * S + 1
    omega
  · change (wOrList outerItems).eval z vals = decide (outIdx < G₀ + 1)
    rw [hev z vals, List.any_map]
    have hin_ev : ∀ g < S, (inner g).eval z vals = decide (outIdx < g + 1) := fun g hg => by
      have hsp := (wOrList_spec ((List.range (g + 1)).map fun o => WExpr.wire ((rOut[o]?).getD 0)) n B 0
        (fun e he => by
          simp only [List.mem_map, List.mem_range] at he
          obtain ⟨o, ho, rfl⟩ := he
          have hoS : o < rOut.length := hlenOut ▸ Nat.lt_of_lt_of_le ho hg
          rw [List.getElem?_eq_getElem hoS, Option.getD_some]
          exact hmemOut _ (List.getElem_mem hoS))
        (fun e he => by
          simp only [List.mem_map, List.mem_range] at he
          obtain ⟨o, _, rfl⟩ := he
          exact Nat.le_refl 0)).2.2 z vals
      change (inner g).eval z vals = _ at hsp
      rw [hsp, List.any_map]
      by_cases hlt : outIdx < g + 1
      · simp only [hlt, decide_true]
        rw [List.any_eq_true]
        exact ⟨outIdx, List.mem_range.mpr hlt, by
          simp only [Function.comp_def, WExpr.eval, honeOut.2 outIdx hout, decide_true]⟩
      · simp only [hlt, decide_false, Bool.eq_false_iff]
        intro hany
        obtain ⟨o, ho_mem, ho_t⟩ := List.any_eq_true.mp hany
        have ho_lt : o < g + 1 := List.mem_range.mp ho_mem
        have hoS : o < S := Nat.lt_of_lt_of_le ho_lt hg
        simp only [Function.comp_def, WExpr.eval, honeOut.2 o hoS, decide_eq_true_eq] at ho_t
        omega
    by_cases hlt : outIdx < G₀ + 1
    · simp only [hlt, decide_true]
      rw [List.any_eq_true]
      refine ⟨G₀, List.mem_range.mpr hG, ?_⟩
      simp only [Function.comp_def, WExpr.eval, honeG.2 G₀ hG, decide_true, Bool.true_and,
        hin_ev G₀ hG, hlt, decide_true]
    · simp only [hlt, decide_false, Bool.eq_false_iff]
      intro hany
      obtain ⟨g, hg_mem, hg_t⟩ := List.any_eq_true.mp hany
      have hg : g < S := List.mem_range.mp hg_mem
      simp only [Function.comp_def, WExpr.eval, honeG.2 g hg, Bool.and_eq_true, decide_eq_true_eq] at hg_t
      rcases hg_t with ⟨rfl, hin_t⟩
      rw [hin_ev G₀ hG, decide_eq_true_eq] at hin_t
      exact hlt hin_t

attribute [local irreducible] outLtGExpr

/-- Pure choice-free universal evaluation circuit computing
`evalPure (witnessToCircuit n S (w.take (synthWitnessLen S))) x` on inputs `x ++ w`. -/
def universalEvalCircuit (n S : Nat) : OracleCircuit.Circuit :=
  if _hS : 0 < S then
    let W := synthWitnessLen S
    let rLoop := emitUnivLoop n S [] S
    let rG := emitWExprList rLoop.1 (pickIdxExprs n W 0 S)
    let rOut := emitWExprList rG.1 (pickIdxExprs n W S S)
    let guardExpr := outLtGExpr rG.2 rOut.2 S
    let rawExpr := wireSelect rOut.2 fun outIdx =>
      .wire ((rLoop.2[outIdx]?).getD 0)
    let finExpr := .and guardExpr rawExpr
    let rFin := emitWExpr rOut.1 finExpr
    ⟨n + W, rFin.1, rFin.2⟩
  else ⟨n + synthWitnessLen S, [OracleCircuit.Gate.falsum], 0⟩

theorem universalEvalCircuit_spec (n S : Nat) (hS : 0 < S) :
    let W := synthWitnessLen S
    let C := universalEvalCircuit n S
    (OracleCircuit.encode C).length ≤ 8 * (n + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 ∧
    C.WellFormed ∧ C.varCount = n + W ∧
    ∀ x w : Word, x.length = n → w.length = W →
      evalPure C (x ++ w) = evalPure (witnessToCircuit n S w) x := by
  intro W C
  let esG := pickIdxExprs n W 0 S
  let esO := pickIdxExprs n W S S
  let rLoop := emitUnivLoop n S [] S
  let rG := emitWExprList rLoop.1 esG
  let rOut := emitWExprList rG.1 esO
  let guardExpr := outLtGExpr rG.2 rOut.2 S
  let rawExpr := wireSelect rOut.2 fun outIdx => .wire ((rLoop.2[outIdx]?).getD 0)
  let finExpr := WExpr.and guardExpr rawExpr
  let rFin := emitWExpr rOut.1 finExpr
  have hdef : C = ⟨n + W, rFin.1, rFin.2⟩ := by
    dsimp only [C, universalEvalCircuit, rFin, finExpr, rawExpr, guardExpr, rOut, rG, rLoop, esO, esG, W]
    split_ifs
    rfl
  obtain ⟨hwfL, _, hvlenL, hvmemL, hcntL, hevL⟩ :=
    emitUnivLoop_spec n S hS [] (fun i => absurd i.isLt (Nat.not_lt_zero _)) S
  obtain ⟨hpG_len, hpG_wf, hpG_c, hpG_ev⟩ := pickIdxExprs_spec n W 0 S hS
  have hspG : PureGatesWF (n + W) rG.1 ∧ (∃ suf, rG.1 = rLoop.1 ++ suf) ∧
      rG.2.length = esG.length ∧ (∀ w ∈ rG.2, w < rG.1.length) ∧
      rG.1.length ≤ rLoop.1.length + esG.length * (3 * S + 10) ∧
      ∀ (z : Word) (i : Nat) (hi : i < esG.length),
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rG.1 []) ((rG.2[i]?).getD 0) =
          esG[i].eval z (OracleCircuit.evalGates emptyOracle z rLoop.1 []) :=
    emitWExprList_spec (n + W) esG rLoop.1 (3 * S + 10) hwfL
      (fun e he => wExpr_wf_mono (Nat.zero_le _) (hpG_wf e he)) hpG_c
  obtain ⟨hwfG, ⟨sG, hsG⟩, hlenG, hmemG, hcntG, hevG⟩ := hspG
  obtain ⟨hpo_len, hpo_wf, hpo_c, hpo_ev⟩ := pickIdxExprs_spec n W S S hS
  have hspO : PureGatesWF (n + W) rOut.1 ∧ (∃ suf, rOut.1 = rG.1 ++ suf) ∧
      rOut.2.length = esO.length ∧ (∀ w ∈ rOut.2, w < rOut.1.length) ∧
      rOut.1.length ≤ rG.1.length + esO.length * (3 * S + 10) ∧
      ∀ (z : Word) (i : Nat) (hi : i < esO.length),
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rOut.1 []) ((rOut.2[i]?).getD 0) =
          esO[i].eval z (OracleCircuit.evalGates emptyOracle z rG.1 []) :=
    emitWExprList_spec (n + W) esO rG.1 (3 * S + 10) hwfG
      (fun e he => wExpr_wf_mono (Nat.zero_le _) (hpo_wf e he)) hpo_c
  obtain ⟨hwfO, ⟨sO, hsO⟩, hlenO, hmemO, hcntO, hevO⟩ := hspO
  have hleGO : rG.1.length ≤ rOut.1.length := by rw [hsO, List.length_append]; exact Nat.le_add_right _ _
  have hleLO : rLoop.1.length ≤ rOut.1.length :=
    Nat.le_trans (by rw [hsG, List.length_append]; exact Nat.le_add_right _ _) hleGO
  have hmemG_O : ∀ u ∈ rG.2, u < rOut.1.length := fun u hu => Nat.lt_of_lt_of_le (hmemG u hu) hleGO
  have hfwf : ∀ r < S, (WExpr.wire ((rLoop.2[r]?).getD 0)).wf (n + W) rOut.1.length := fun r hr => by
    have hrl : r < rLoop.2.length := hvlenL ▸ hr
    rw [List.getElem?_eq_getElem hrl, Option.getD_some]
    exact Nat.lt_of_lt_of_le (hvmemL _ (List.getElem_mem hrl)) hleLO
  have hfc : ∀ r < S, (WExpr.wire ((rLoop.2[r]?).getD 0)).cost ≤ 0 := fun _ _ => Nat.le_refl 0
  have hws := wireSelect_spec (n := n + W) (B := rOut.1.length) (C := 0) (K := S) (idx := 0)
    (f := fun outIdx => .wire ((rLoop.2[outIdx]?).getD 0))
    (hlen := hlenO.trans hpo_len) hS hmemO hfwf hfc
  have hltG_sp := outLtGExpr_spec (n := n + W) (B := rOut.1.length) (S := S) (G₀ := 0) (outIdx := 0)
    (hlenG.trans hpG_len) (hlenO.trans hpo_len) hmemG_O hmemO
  have hfin_wf : finExpr.wf (n + W) rOut.1.length := ⟨hltG_sp.1, hws.1⟩
  have hspF : PureGatesWF (n + W) rFin.1 ∧ (∃ suf, rFin.1 = rOut.1 ++ suf) ∧
      rFin.1.length ≤ rOut.1.length + finExpr.cost ∧ rFin.2 < rFin.1.length ∧
      ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rFin.1 []) rFin.2 =
        finExpr.eval z (OracleCircuit.evalGates emptyOracle z rOut.1 []) :=
    emitWExpr_spec (n + W) finExpr rOut.1 hwfO hfin_wf
  obtain ⟨hwfF, ⟨sF, hsF⟩, hcntF, houtF, hevF⟩ := hspF
  have hwfC : (⟨n + W, rFin.1, rFin.2⟩ : OracleCircuit.Circuit).WellFormed :=
    pureGatesWF_wellFormed hwfF houtF
  have hpureC : ∀ g ∈ rFin.1, ∀ us, g ≠ OracleCircuit.Gate.oracle us := fun g hg us => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    exact (hwfF ⟨i, hi⟩).2 us
  have henc := encode_pure_circuit_length_le ⟨n + W, rFin.1, rFin.2⟩ hwfC rfl hpureC
  have hbound : rFin.1.length ≤ 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 9 := by
    have hcL : rLoop.1.length ≤ S * (40 * S ^ 2 + 120 * S + 170) := by
      simpa only [List.length_nil, Nat.zero_add] using hcntL
    have hcG : rG.1.length ≤ rLoop.1.length + S * (3 * S + 10) := by
      rw [hpG_len] at hcntG; exact hcntG
    have hcO : rOut.1.length ≤ rG.1.length + S * (3 * S + 10) := by
      rw [hpo_len] at hcntO; exact hcntO
    have hcFin : finExpr.cost ≤ 4 * S ^ 2 + 11 * S + 3 := by
      have c1 : guardExpr.cost ≤ 4 * S ^ 2 + 6 * S + 1 := hltG_sp.2.1
      have c2 : rawExpr.cost ≤ S * (0 + 5) + 1 := hws.2.1
      rw [Nat.zero_add, Nat.mul_comm S 5] at c2
      change guardExpr.cost + rawExpr.cost + 1 ≤ 4 * S ^ 2 + 11 * S + 3
      omega
    have hS3 : S * (40 * S ^ 2 + 120 * S + 170) = 40 * S ^ 3 + 120 * S ^ 2 + 170 * S := by
      have hp3 : S * S ^ 2 = S ^ 3 := by rw [Nat.pow_succ S 2, Nat.mul_comm]
      have hp2 : S * S = S ^ 2 := (Nat.pow_two S).symm
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm S 40 (S ^ 2), Nat.mul_left_comm S 120 S,
        hp3, hp2, Nat.mul_comm S 170]
    have hS2 : S * (3 * S + 10) = 3 * S ^ 2 + 10 * S := by
      have hp2 : S * S = S ^ 2 := (Nat.pow_two S).symm
      rw [Nat.mul_add, Nat.mul_left_comm S 3 S, hp2, Nat.mul_comm S 10]
    rw [hS3] at hcL
    rw [hS2] at hcG hcO
    omega
  rw [hdef]
  refine ⟨Nat.le_trans henc (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by
      change n + W + rFin.1.length + 1 ≤ _; omega) 2)),
    hwfC, rfl, fun x w hx hw => ?_⟩
  have hG_lt : pickIdx S w 0 < S := pickIdx_lt hS w 0
  have hout_lt : pickIdx S w S < S := pickIdx_lt hS w S
  have honeG0 : wireOneHot S (OracleCircuit.evalGates emptyOracle (x ++ w) rG.1 []) rG.2
      (pickIdx S w 0) := ⟨hlenG.trans hpG_len, fun r hr => by
    have hr_e : r < esG.length := by rw [hpG_len]; exact hr
    have hzw := wExpr_eval_zero_wires esG[r] (hpG_wf _ (List.getElem_mem hr_e)) (x ++ w)
      (OracleCircuit.evalGates emptyOracle (x ++ w) rLoop.1 [])
    have h2 := hpG_ev x w r hx hw hr
    rw [List.getElem?_eq_getElem hr_e, Option.getD_some] at h2
    exact ((hevG (x ++ w) r hr_e).trans hzw).trans h2⟩
  have honeG : wireOneHot S (OracleCircuit.evalGates emptyOracle (x ++ w) rOut.1 []) rG.2
      (pickIdx S w 0) := wireOneHot_mono ⟨sO, hsO⟩ hmemG (x ++ w) honeG0
  have honeOut : wireOneHot S (OracleCircuit.evalGates emptyOracle (x ++ w) rOut.1 []) rOut.2
      (pickIdx S w S) := ⟨hlenO.trans hpo_len, fun r hr => by
    have hr_e : r < esO.length := by rw [hpo_len]; exact hr
    have hzw := wExpr_eval_zero_wires esO[r] (hpo_wf _ (List.getElem_mem hr_e)) (x ++ w)
      (OracleCircuit.evalGates emptyOracle (x ++ w) rG.1 [])
    have h2 := hpo_ev x w r hx hw hr
    rw [List.getElem?_eq_getElem hr_e, Option.getD_some] at h2
    exact ((hevO (x ++ w) r hr_e).trans hzw).trans h2⟩
  have hguard : guardExpr.eval (x ++ w) (OracleCircuit.evalGates emptyOracle (x ++ w) rOut.1 []) =
      decide (pickIdx S w S < pickIdx S w 0 + 1) :=
    (outLtGExpr_spec (n := n + W) (B := rOut.1.length) (S := S) (G₀ := pickIdx S w 0)
      (outIdx := pickIdx S w S) (hlenG.trans hpG_len) (hlenO.trans hpo_len) hmemG_O hmemO).2.2
      (x ++ w) _ hG_lt hout_lt honeG honeOut
  have hraw : rawExpr.eval (x ++ w) (OracleCircuit.evalGates emptyOracle (x ++ w) rOut.1 []) =
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w) rOut.1 [])
        ((rLoop.2[pickIdx S w S]?).getD 0) :=
    (wireSelect_spec (n := n + W) (B := rOut.1.length) (C := 0) (K := S)
      (f := fun outIdx => .wire ((rLoop.2[outIdx]?).getD 0)) (hlen := hlenO.trans hpo_len)
      hout_lt hmemO hfwf hfc).2.2 (x ++ w) _ honeOut
  have hev_fin : evalPure (⟨n + W, rFin.1, rFin.2⟩ : OracleCircuit.Circuit) (x ++ w) =
      (decide (pickIdx S w S < pickIdx S w 0 + 1) &&
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w) rOut.1 [])
          ((rLoop.2[pickIdx S w S]?).getD 0)) := by
    change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w) rFin.1 []) rFin.2 = _
    rw [hevF (x ++ w)]
    change (guardExpr.eval _ _ && rawExpr.eval _ _) = _
    rw [hguard, hraw]
  rw [hev_fin]
  by_cases hltG : pickIdx S w S < pickIdx S w 0 + 1
  · simp only [hltG, decide_true, Bool.true_and]
    have hpre : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w) rOut.1 [])
          ((rLoop.2[pickIdx S w S]?).getD 0) =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w) rLoop.1 [])
          ((rLoop.2[pickIdx S w S]?).getD 0) := by
      have hl : (rLoop.2[pickIdx S w S]?).getD 0 < rLoop.1.length := by
        have hrl : pickIdx S w S < rLoop.2.length := hvlenL ▸ hout_lt
        rw [List.getElem?_eq_getElem hrl, Option.getD_some]
        exact hvmemL _ (List.getElem_mem hrl)
      rw [hsO, hsG, List.append_assoc]
      exact evalGates_pure_prefix (x ++ w) (acc := [])
        (by simp only [List.length_nil, Nat.zero_add]; exact hl)
    have hev_g : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w) rLoop.1 [])
          ((rLoop.2[pickIdx S w S]?).getD 0) =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x
          ((List.range S).map (decodeGateSlot S w)) []) (pickIdx S w S) :=
      hevL x w hx hw (pickIdx S w S) hout_lt
    have hsplit : List.range S =
        List.range (pickIdx S w 0 + 1) ++
        (List.range (S - (pickIdx S w 0 + 1))).map (pickIdx S w 0 + 1 + ·) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
      simp only [List.getElem_range]
      by_cases hij : i < pickIdx S w 0 + 1
      · rw [List.getElem_append_left (by rw [List.length_range]; exact hij)]; simp
      · rw [List.getElem_append_right (by rw [List.length_range]; omega)]; simp; omega
    have hg_eq : (witnessToCircuit n S w).gates =
        (List.range (pickIdx S w 0 + 1)).map (decodeGateSlot S w) := by
      unfold witnessToCircuit; rfl
    have ho_eq : (witnessToCircuit n S w).output = pickIdx S w S := by
      unfold witnessToCircuit; rfl
    have hwit_eval : evalPure (witnessToCircuit n S w) x =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x
          ((List.range S).map (decodeGateSlot S w)) []) (pickIdx S w S) := by
      dsimp only [evalPure, OracleCircuit.evaluate]
      rw [hg_eq, ho_eq, hsplit, List.map_append]
      exact (evalGates_pure_prefix x (acc := []) (by
        rw [List.length_nil, Nat.zero_add, List.length_map, List.length_range]; exact hltG)).symm
    exact hpre.trans (hev_g.trans hwit_eval.symm)
  · simp only [hltG, decide_false, Bool.false_and]
    have hg_eq : (witnessToCircuit n S w).gates =
        (List.range (pickIdx S w 0 + 1)).map (decodeGateSlot S w) := by
      unfold witnessToCircuit; rfl
    have ho_eq : (witnessToCircuit n S w).output = pickIdx S w S := by
      unfold witnessToCircuit; rfl
    dsimp only [evalPure, OracleCircuit.evaluate]
    rw [hg_eq, ho_eq]
    have hge : (OracleCircuit.evalGates emptyOracle x
        ((List.range (pickIdx S w 0 + 1)).map (decodeGateSlot S w)) []).length ≤ pickIdx S w S := by
      rw [evalGates_pure_length, List.length_nil, Nat.zero_add, List.length_map, List.length_range]; omega
    rw [OracleCircuit.lookup, List.getElem?_eq_none hge]
    rfl

private theorem lookup_append_replicate_false (w : Word) (d i : Nat) :
    OracleCircuit.lookup (w ++ List.replicate d false) i = OracleCircuit.lookup w i := by
  dsimp only [OracleCircuit.lookup]
  by_cases hi : i < w.length
  · rw [List.getElem?_append_left hi]
  · have hge : w.length ≤ i := Nat.not_lt.mp hi
    rw [List.getElem?_append_right hge, List.getElem?_eq_none hge, Option.getD_none]
    by_cases hd : i - w.length < d
    · rw [List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hd),
        List.getElem_replicate]; rfl
    · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl

private theorem pickIdx_append_replicate_false (K : Nat) (w : Word) (d off : Nat) :
    pickIdx K (w ++ List.replicate d false) off = pickIdx K w off := by
  have hfn : (fun i => OracleCircuit.lookup (w ++ List.replicate d false) (off + i)) =
      (fun i => OracleCircuit.lookup w (off + i)) := by
    funext i; exact lookup_append_replicate_false w d (off + i)
  simp only [pickIdx, hfn]

theorem witnessToCircuit_pad_false (n S : Nat) (w : Word) (d : Nat) :
    witnessToCircuit n S (w ++ List.replicate d false) = witnessToCircuit n S w := by
  unfold witnessToCircuit
  dsimp only
  have hg : pickIdx S (w ++ List.replicate d false) 0 = pickIdx S w 0 :=
    pickIdx_append_replicate_false S w d 0
  have ho : pickIdx S (w ++ List.replicate d false) S = pickIdx S w S :=
    pickIdx_append_replicate_false S w d S
  have hslot : ∀ j, decodeGateSlot S (w ++ List.replicate d false) j = decodeGateSlot S w j := by
    intro j
    unfold decodeGateSlot
    dsimp only
    rw [pickIdx_append_replicate_false, pickIdx_append_replicate_false, pickIdx_append_replicate_false]
  rw [hg, ho]
  congr 1
  exact List.map_congr_left fun j _ => hslot j

/-- Variable-width slice wrapper around `universalEvalCircuit n S`:
for any input length `n`, witness slice length `m`, and positive gate budget `S > 0`,
computes `evalPure (witnessToCircuit n S (w.take (synthWitnessLen S))) x` on `x ++ w`. -/
def universalEvalSliceCircuit (n m S : Nat) : OracleCircuit.Circuit :=
  if m ≤ synthWitnessLen S then
    hardwireTail (n + m) (List.replicate (synthWitnessLen S - m) false) (universalEvalCircuit n S)
  else
    liftVarCount (n + m) (universalEvalCircuit n S)

theorem universalEvalSliceCircuit_spec (n m S : Nat) (hS : 0 < S) :
    let W := synthWitnessLen S
    let C := universalEvalSliceCircuit n m S
    (OracleCircuit.encode C).length ≤
      8 * (n + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 + (n + m) ∧
    C.WellFormed ∧ C.varCount = n + m ∧
    ∀ x w : Word, x.length = n → w.length = m →
      evalPure C (x ++ w) = evalPure (witnessToCircuit n S (w.take W)) x := by
  intro W C
  obtain ⟨hUlen, hUwf, hUvc, hUev⟩ := universalEvalCircuit_spec n S hS
  dsimp only [C, universalEvalSliceCircuit]
  split_ifs with hm
  · have hlen := Nat.le_trans (encode_hardwireTail_length_le (n := n + m)
      (List.replicate (W - m) false) (by rw [hUvc]; exact Nat.add_le_add_left hm n)) hUlen
    refine ⟨Nat.le_trans hlen (Nat.le_add_right _ _), hardwireTail_wellFormed hUwf, rfl,
      fun x w hx hw => ?_⟩
    have hxw : (x ++ w).length = n + m := by rw [List.length_append, hx, hw]
    rw [evalPure_hardwireTail (List.replicate (W - m) false) (universalEvalCircuit n S) hxw,
      List.append_assoc, hUev x (w ++ List.replicate (W - m) false) hx
        (by rw [List.length_append, hw, List.length_replicate]; omega),
      witnessToCircuit_pad_false, List.take_of_length_le (hw ▸ hm)]
  · have hWlt : W ≤ m := Nat.le_of_lt (Nat.not_le.mp hm)
    have hlen := Nat.le_trans (encode_liftVarCount_length_le (n + m) (universalEvalCircuit n S))
      (Nat.add_le_add_right hUlen (n + m))
    refine ⟨hlen, liftVarCount_wellFormed hUwf (by rw [hUvc]; exact Nat.add_le_add_left hWlt n),
      rfl, fun x w hx hw => ?_⟩
    rw [evalPure_liftVarCount hUwf hUvc (x ++ w)]
    have htk : (x ++ w).take (n + W) = x ++ w.take W := by
      rw [List.take_append, List.take_of_length_le (by rw [hx]; exact Nat.le_add_right _ _),
        hx, Nat.add_sub_cancel_left]
    rw [htk]
    exact hUev x (w.take W) hx (by rw [List.length_take, hw]; exact Nat.min_eq_left hWlt)

/-! ### `adlemanMajCircuit`: Quadratic-Size Pure Majority Counter & Circuit Hardwiring -/

attribute [local irreducible] universalEvalCircuit universalEvalSliceCircuit

private def emitCountRow (wBit : Nat) :
    Nat → List Nat → List OracleCircuit.Gate → List OracleCircuit.Gate × List Nat
  | _, [], gs => (gs, [])
  | prevC, curC :: tl, gs =>
      let r := emitWExpr gs (.or (.wire curC) (.and (.wire wBit) (.wire prevC)))
      let rest := emitCountRow wBit curC tl r.1
      (rest.1, r.2 :: rest.2)

private theorem emitCountRow_spec (n : Nat) (wBit : Nat) :
    ∀ (tl : List Nat) (prevC c0 : Nat) (gs : List OracleCircuit.Gate),
      PureGatesWF n gs → wBit < gs.length → prevC < gs.length → (∀ u ∈ tl, u < gs.length) →
      let r := emitCountRow wBit prevC tl gs
      PureGatesWF n r.1 ∧ (∃ suf, r.1 = gs ++ suf) ∧
      r.2.length = tl.length ∧ (∀ u ∈ r.2, u < r.1.length) ∧
      r.1.length ≤ gs.length + tl.length * 6 ∧
      ∀ (z : Word) (cnt : Nat),
        let vals0 := OracleCircuit.evalGates emptyOracle z gs []
        OracleCircuit.lookup vals0 prevC = decide (c0 ≤ cnt) →
        (∀ k < tl.length, OracleCircuit.lookup vals0 ((tl[k]?).getD 0) = decide (c0 + k + 1 ≤ cnt)) →
        let vals1 := OracleCircuit.evalGates emptyOracle z r.1 []
        ∀ k < tl.length,
          OracleCircuit.lookup vals1 ((r.2[k]?).getD 0) =
            decide (c0 + k + 1 ≤ cnt + (OracleCircuit.lookup vals0 wBit).toNat)
  | [], _, _, gs, hwf, _, _, _ =>
      ⟨hwf, ⟨[], (List.append_nil gs).symm⟩, rfl, fun _ h => False.elim (List.not_mem_nil h),
        by simp [emitCountRow], fun _ _ _ _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | curC :: tl, prevC, c0, gs, hwf, hwBit, hprev, hmem => by
      let expr := WExpr.or (.wire curC) (.and (.wire wBit) (.wire prevC))
      have hcur : curC < gs.length := hmem curC List.mem_cons_self
      have hexp_wf : expr.wf n gs.length := ⟨hcur, hwBit, hprev⟩
      have hexp_c : expr.cost ≤ 6 := by change 5 ≤ 6; exact Nat.le_succ 5
      let r1 := emitWExpr gs expr
      have hsp1 : PureGatesWF n r1.1 ∧ (∃ suf, r1.1 = gs ++ suf) ∧
          r1.1.length ≤ gs.length + expr.cost ∧ r1.2 < r1.1.length ∧
          ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) r1.2 =
            expr.eval z (OracleCircuit.evalGates emptyOracle z gs []) :=
        emitWExpr_spec n expr gs hwf hexp_wf
      obtain ⟨hwf1, ⟨s1, hs1⟩, hcost1, hout1, hev1⟩ := hsp1
      have hle1 : gs.length ≤ r1.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
      let r2 := emitCountRow wBit curC tl r1.1
      have hsp2 := emitCountRow_spec n wBit tl curC (c0 + 1) r1.1 hwf1
        (Nat.lt_of_lt_of_le hwBit hle1) (Nat.lt_of_lt_of_le hcur hle1)
        (fun u hu => Nat.lt_of_lt_of_le (hmem u (List.mem_cons_of_mem _ hu)) hle1)
      change PureGatesWF n r2.1 ∧ (∃ suf, r2.1 = r1.1 ++ suf) ∧
        r2.2.length = tl.length ∧ (∀ u ∈ r2.2, u < r2.1.length) ∧
        r2.1.length ≤ r1.1.length + tl.length * 6 ∧ _ at hsp2
      obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hmem2, hcost2, hev2⟩ := hsp2
      have hle2 : r1.1.length ≤ r2.1.length := by rw [hs2, List.length_append]; exact Nat.le_add_right _ _
      dsimp only [emitCountRow]
      refine ⟨hwf2, ⟨s1 ++ s2, by change r2.1 = gs ++ (s1 ++ s2); rw [hs2, hs1]; simp only [List.append_assoc]⟩,
        by change (r1.2 :: r2.2).length = (curC :: tl).length; rw [List.length_cons, List.length_cons, hlen2],
        ?_, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | htl
        · exact Nat.lt_of_lt_of_le hout1 hle2
        · exact hmem2 u htl
      · change r2.1.length ≤ gs.length + (curC :: tl).length * 6
        rw [List.length_cons, Nat.succ_mul]; omega
      · intro z cnt hprev_eq hcur_eq k hk
        cases k with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
            have hpre : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r2.1 []) r1.2 =
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) r1.2 := by
              rw [hs2]
              exact evalGates_pure_prefix z (acc := []) (by simpa [List.length_nil] using hout1)
            rw [hpre, hev1 z]
            have hc0 := hcur_eq 0 (Nat.zero_lt_succ _)
            simp only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero] at hc0
            change (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) curC ||
              (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) wBit &&
               OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) prevC)) = _
            rw [hc0, hprev_eq]
            cases OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) wBit <;>
              (apply Bool.eq_iff_iff.mpr; simp only [Bool.toNat_false, Bool.toNat_true, Bool.false_and, Bool.true_and,
                Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]; clear * -; omega)
        | succ j =>
            simp only [List.getElem?_cons_succ]
            have hj : j < tl.length := Nat.lt_of_succ_lt_succ hk
            have hagree : ∀ u, u < gs.length →
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) u =
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) u := fun u hu => by
              rw [hs1]
              exact evalGates_pure_prefix z (acc := []) (by simpa [List.length_nil] using hu)
            have hcur1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) curC =
                decide (c0 + 1 ≤ cnt) := by
              rw [hagree curC hcur]
              simpa only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero] using
                hcur_eq 0 (Nat.zero_lt_succ _)
            have htl1 : ∀ q < tl.length,
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) ((tl[q]?).getD 0) =
                  decide (c0 + 1 + q + 1 ≤ cnt) := fun q hq => by
              have hqmem : tl[q] ∈ curC :: tl := List.mem_cons_of_mem _ (List.getElem_mem hq)
              rw [List.getElem?_eq_getElem hq, Option.getD_some, hagree _ (hmem _ hqmem)]
              have hq' := hcur_eq (q + 1) (Nat.succ_lt_succ hq)
              simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hq, Option.getD_some] at hq'
              rw [hq', show c0 + 1 + q + 1 = c0 + (q + 1) + 1 from by omega]
            have h2 := hev2 z cnt hcur1 htl1 j hj
            rw [hagree wBit hwBit] at h2
            rw [h2, show c0 + 1 + j + 1 = c0 + (j + 1) + 1 from by omega]

attribute [local irreducible] emitCountRow

private def emitCountLoop (wT : Nat) :
    List Nat → List Nat → List OracleCircuit.Gate → List OracleCircuit.Gate × List Nat
  | [], dp, gs => (gs, dp)
  | w :: ws, dp, gs =>
      let r := emitCountRow w wT dp gs
      emitCountLoop wT ws r.2 r.1

private theorem emitCountLoop_eval (n t wT : Nat) :
    ∀ (ws : List Nat) (prefixBits : Word → List Bool) (dp : List Nat) (gs : List OracleCircuit.Gate),
      PureGatesWF n gs → wT < gs.length → (∀ w ∈ ws, w < gs.length) →
      dp.length = t → (∀ u ∈ dp, u < gs.length) →
      (∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) wT = true ∧
        ∀ k < t, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((dp[k]?).getD 0) =
          decide (k + 1 ≤ (prefixBits z).count true)) →
      let r := emitCountLoop wT ws dp gs
      PureGatesWF n r.1 ∧ (∃ suf, r.1 = gs ++ suf) ∧
      r.2.length = t ∧ (∀ u ∈ r.2, u < r.1.length) ∧
      r.1.length ≤ gs.length + ws.length * (t * 6) ∧
      ∀ z : Word, ∀ k < t,
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r.1 []) ((r.2[k]?).getD 0) =
          decide (k + 1 ≤ (prefixBits z ++ ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []))).count true)
  | [], prefixBits, dp, gs, hwf, _, _, hdp_len, hdp_mem, hinv =>
      ⟨hwf, ⟨[], (List.append_nil gs).symm⟩, hdp_len, hdp_mem, by simp [emitCountLoop],
        fun z k hk => by simp only [emitCountLoop, List.map_nil, List.append_nil]; exact (hinv z).2 k hk⟩
  | w :: ws, prefixBits, dp, gs, hwf, hwT, hws, hdp_len, hdp_mem, hinv => by
      have hw : w < gs.length := hws w List.mem_cons_self
      let r1 := emitCountRow w wT dp gs
      have hsp1 := emitCountRow_spec n w dp wT 0 gs hwf hw hwT hdp_mem
      change PureGatesWF n r1.1 ∧ (∃ suf, r1.1 = gs ++ suf) ∧
        r1.2.length = dp.length ∧ (∀ u ∈ r1.2, u < r1.1.length) ∧
        r1.1.length ≤ gs.length + dp.length * 6 ∧ _ at hsp1
      obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, hmem1, hcost1, hev1⟩ := hsp1
      have hle1 : gs.length ≤ r1.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
      have hwT1 : wT < r1.1.length := Nat.lt_of_lt_of_le hwT hle1
      have hpre_gs : ∀ z u, u < gs.length →
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) u =
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) u := fun z u hu => by
        rw [hs1]; exact evalGates_pure_prefix z (acc := []) (by simpa [List.length_nil] using hu)
      have hws1 : ∀ u ∈ ws, u < r1.1.length := fun u hu =>
        Nat.lt_of_lt_of_le (hws u (List.mem_cons_of_mem _ hu)) hle1
      let prefixBits' : Word → List Bool := fun z =>
        prefixBits z ++ [OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) w]
      have hinv' : ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) wT = true ∧
          ∀ k < t, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) ((r1.2[k]?).getD 0) =
            decide (k + 1 ≤ (prefixBits' z).count true) := fun z => by
        refine ⟨(hpre_gs z wT hwT).trans (hinv z).1, fun k hk => ?_⟩
        have hev := hev1 z ((prefixBits z).count true) (hinv z).1
          (fun q hq => by
            have hq' := (hinv z).2 q (by rw [← hdp_len]; exact hq)
            rw [Nat.zero_add]
            exact hq')
          k (by rw [hdp_len]; exact hk)
        rw [Nat.zero_add] at hev
        have hcnt : (prefixBits' z).count true = (prefixBits z).count true +
            (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) w).toNat := by
          dsimp only [prefixBits']
          rw [List.count_append]
          cases OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) w <;> simp
        rw [hev, hcnt]
      let r2 := emitCountLoop wT ws r1.2 r1.1
      have hrec : PureGatesWF n r2.1 ∧ (∃ suf, r2.1 = r1.1 ++ suf) ∧
          r2.2.length = t ∧ (∀ u ∈ r2.2, u < r2.1.length) ∧
          r2.1.length ≤ r1.1.length + ws.length * (t * 6) ∧
          ∀ z : Word, ∀ k < t,
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r2.1 []) ((r2.2[k]?).getD 0) =
              decide (k + 1 ≤ (prefixBits' z ++ ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []))).count true) :=
        emitCountLoop_eval n t wT ws prefixBits' r1.2 r1.1 hwf1 hwT1 hws1
          (hlen1.trans hdp_len) hmem1 hinv'
      obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hmem2, hcost2, hev2⟩ := hrec
      dsimp only [emitCountLoop]
      refine ⟨hwf2, ⟨s1 ++ s2, by change r2.1 = _; rw [hs2, hs1]; simp only [List.append_assoc]⟩,
        hlen2, hmem2, ?_, ?_⟩
      · change r2.1.length ≤ gs.length + (w :: ws).length * (t * 6)
        rw [List.length_cons, Nat.succ_mul]
        rw [hdp_len] at hcost1
        omega
      · intro z k hk
        have h2 := hev2 z k hk
        have hmap : ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 [])) =
            ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) :=
          List.map_congr_left fun u hu => hpre_gs z u (hws u (List.mem_cons_of_mem _ hu))
        have happ : prefixBits' z ++ ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 [])) =
            prefixBits z ++ (w :: ws).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) := by
          dsimp only [prefixBits']
          rw [hmap, List.map_cons, List.append_assoc, List.singleton_append]
        rw [happ] at h2
        exact h2

attribute [local irreducible] emitCountLoop

def emitCountThreshold (gs : List OracleCircuit.Gate) (ws : List Nat) (th : Nat) :
    List OracleCircuit.Gate × Nat :=
  if th = 0 then emitWExpr gs (.const true)
  else if th ≤ ws.length then
    let rT := emitWExpr gs (.const true)
    let rF := emitWExpr rT.1 (.const false)
    let rL := emitCountLoop rT.2 ws (List.replicate ws.length rF.2) rF.1
    (rL.1, (rL.2[th - 1]?).getD 0)
  else emitWExpr gs (.const false)

private theorem emitCountThreshold_spec (n : Nat) (gs : List OracleCircuit.Gate) (ws : List Nat) (th : Nat)
    (hwf : PureGatesWF n gs) (hws : ∀ w ∈ ws, w < gs.length) :
    let r := emitCountThreshold gs ws th
    PureGatesWF n r.1 ∧ (∃ suf, r.1 = gs ++ suf) ∧
    r.2 < r.1.length ∧ r.1.length ≤ gs.length + ws.length ^ 2 * 6 + 2 ∧
    ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r.1 []) r.2 =
      decide (th ≤ (ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []))).count true) := by
  by_cases h0 : th = 0
  · subst h0
    simp only [emitCountThreshold, ↓reduceIte]
    obtain ⟨hwf1, hsuf1, hcost1, hout1, hev1⟩ := emitWExpr_spec n (.const true) gs hwf trivial
    refine ⟨hwf1, hsuf1, hout1, by simp [WExpr.cost] at hcost1; omega, fun z => ?_⟩
    rw [hev1 z]; rfl
  · by_cases hle : th ≤ ws.length
    · simp only [emitCountThreshold, h0, hle, ↓reduceIte]
      let rT := emitWExpr gs (.const true)
      have hspT : PureGatesWF n rT.1 ∧ (∃ suf, rT.1 = gs ++ suf) ∧
          rT.1.length ≤ gs.length + 1 ∧ rT.2 < rT.1.length ∧
          ∀ z, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rT.1 []) rT.2 = true :=
        emitWExpr_spec n (.const true) gs hwf trivial
      obtain ⟨hwfT, ⟨sT, hsT⟩, hcostT, houtT, hevT⟩ := hspT
      let rF := emitWExpr rT.1 (.const false)
      have hspF : PureGatesWF n rF.1 ∧ (∃ suf, rF.1 = rT.1 ++ suf) ∧
          rF.1.length ≤ rT.1.length + 1 ∧ rF.2 < rF.1.length ∧
          ∀ z, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rF.1 []) rF.2 = false :=
        emitWExpr_spec n (.const false) rT.1 hwfT trivial
      obtain ⟨hwfF, ⟨sF, hsF⟩, hcostF, houtF, hevF⟩ := hspF
      have hleT : gs.length ≤ rT.1.length := by rw [hsT, List.length_append]; exact Nat.le_add_right _ _
      have hleF : rT.1.length ≤ rF.1.length := by rw [hsF, List.length_append]; exact Nat.le_add_right _ _
      have hleGF : gs.length ≤ rF.1.length := Nat.le_trans hleT hleF
      have hwTF : rT.2 < rF.1.length := Nat.lt_of_lt_of_le houtT hleF
      have hpreT : ∀ z, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rF.1 []) rT.2 = true := fun z => by
        rw [hsF, evalGates_pure_prefix z (acc := []) (by simpa [List.length_nil] using houtT), hevT z]
      have hwsF : ∀ w ∈ ws, w < rF.1.length := fun w hw => Nat.lt_of_lt_of_le (hws w hw) hleGF
      let rep := List.replicate ws.length rF.2
      have hrep_len : rep.length = ws.length := List.length_replicate
      have hrep_mem : ∀ u ∈ rep, u < rF.1.length := fun u hu => by
        dsimp only [rep] at hu
        rw [List.mem_replicate] at hu; rw [hu.2]; exact houtF
      have hinv0 : ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rF.1 []) rT.2 = true ∧
          ∀ k < ws.length, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rF.1 [])
            ((rep[k]?).getD 0) = decide (k + 1 ≤ ([] : List Bool).count true) := fun z => by
        refine ⟨hpreT z, fun k hk => ?_⟩
        rw [List.getElem?_eq_getElem (hrep_len ▸ hk), Option.getD_some]
        dsimp only [rep]
        rw [List.getElem_replicate, hevF z]
        rfl
      let rL := emitCountLoop rT.2 ws rep rF.1
      have hL : PureGatesWF n rL.1 ∧ (∃ suf, rL.1 = rF.1 ++ suf) ∧
          rL.2.length = ws.length ∧ (∀ u ∈ rL.2, u < rL.1.length) ∧
          rL.1.length ≤ rF.1.length + ws.length * (ws.length * 6) ∧
          ∀ z : Word, ∀ k < ws.length,
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rL.1 []) ((rL.2[k]?).getD 0) =
              decide (k + 1 ≤ ([] ++ ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rF.1 []))).count true) :=
        emitCountLoop_eval n ws.length rT.2 ws (fun _ => []) rep rF.1
          hwfF hwTF hwsF hrep_len hrep_mem hinv0
      obtain ⟨hwfL, ⟨sL, hsL⟩, hlenL, hmemL, hcostL, hevL⟩ := hL
      have hidx : th - 1 < rL.2.length := by rw [hlenL]; omega
      have houtL : (rL.2[th - 1]?).getD 0 < rL.1.length := by
        rw [List.getElem?_eq_getElem hidx, Option.getD_some]; exact hmemL _ (List.getElem_mem hidx)
      have hsq : ws.length * (ws.length * 6) = ws.length ^ 2 * 6 := by
        rw [← Nat.mul_assoc, Nat.pow_two]
      change PureGatesWF n rL.1 ∧ (∃ suf, rL.1 = gs ++ suf) ∧
        (rL.2[th - 1]?).getD 0 < rL.1.length ∧ rL.1.length ≤ gs.length + ws.length ^ 2 * 6 + 2 ∧ _
      refine ⟨hwfL, ⟨sT ++ sF ++ sL, by rw [hsL, hsF, hsT]; simp only [List.append_assoc]⟩,
        houtL, by omega, fun z => ?_⟩
      have hev := hevL z (th - 1) (by omega)
      rw [List.nil_append, show th - 1 + 1 = th from by omega] at hev
      have hmap : ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rF.1 [])) =
          ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) :=
        List.map_congr_left fun w hw => by
          rw [hsF, hsT, List.append_assoc]
          exact evalGates_pure_prefix z (acc := []) (by simpa [List.length_nil] using hws w hw)
      have hcnt : (ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rF.1 []))).count true =
          (ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []))).count true :=
        congrArg (List.count true) hmap
      rw [hev, hcnt]
    · simp only [emitCountThreshold, h0, hle, ↓reduceIte]
      obtain ⟨hwf1, hsuf1, hcost1, hout1, hev1⟩ := emitWExpr_spec n (.const false) gs hwf trivial
      refine ⟨hwf1, hsuf1, hout1, by simp [WExpr.cost] at hcost1; omega, fun z => ?_⟩
      rw [hev1 z]
      have hcnt_le0 : (ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []))).count true ≤
          (ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []))).length :=
        List.count_le_length
      have hcnt_le : (ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []))).count true ≤ ws.length := by
        rw [List.length_map] at hcnt_le0; exact hcnt_le0
      exact (decide_eq_false (by omega)).symm

attribute [local irreducible] emitCountThreshold

private def shiftHardwireGate (n offset : Nat) (tail : Word) : OracleCircuit.Gate → OracleCircuit.Gate
  | .falsum => .falsum
  | .verum => .verum
  | .input i =>
      if i < n then .input i
      else if OracleCircuit.lookup tail (i - n) then .verum else .falsum
  | .neg u => .neg (u + offset)
  | .conj u v => .conj (u + offset) (v + offset)
  | .oracle _ => .falsum

private theorem evalGates_shiftHardwire (n m offset : Nat) (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n + m)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us)
    (x tail : Word) (hx : x.length = n) (htail : tail.length = m) :
    ∀ (k : Nat), k ≤ C.gates.length → ∀ (base : Word), base.length = offset →
      OracleCircuit.evalGates emptyOracle x ((C.gates.take k).map (shiftHardwireGate n offset tail)) base =
        base ++ OracleCircuit.evalGates emptyOracle (x ++ tail) (C.gates.take k) []
  | 0, _, base, _ => by simp only [List.take_zero, List.map_nil, OracleCircuit.evalGates, List.append_nil]
  | k + 1, hk, base, hbase => by
      have hk_lt : k < C.gates.length := hk
      have ih := evalGates_shiftHardwire n m offset C hwf hvc hpure x tail hx htail k (Nat.le_of_lt hk_lt) base hbase
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some, List.map_append,
        List.map_singleton, OracleCircuit.evalGates_append, OracleCircuit.evalGates_append, ih]
      dsimp only [OracleCircuit.evalGates]
      rw [List.append_assoc]
      let eval1 := OracleCircuit.evalGates emptyOracle (x ++ tail) (C.gates.take k) []
      refine congrArg (fun b => base ++ (eval1 ++ [b])) ?_
      have hval := hwf.2 ⟨k, hk_lt⟩
      have hno := hpure C.gates[k] (List.getElem_mem hk_lt)
      cases hg : C.gates[k] with
      | falsum => rfl
      | verum => rfl
      | input i =>
          dsimp only [shiftHardwireGate, OracleCircuit.Gate.eval]
          split_ifs with hi hb
          · simp only [OracleCircuit.lookup, List.getElem?_append_left (hx ▸ hi)]
          · have hget : OracleCircuit.lookup (x ++ tail) i = OracleCircuit.lookup tail (i - n) := by
              simp only [OracleCircuit.lookup, List.getElem?_append_right (hx ▸ Nat.not_lt.mp hi), hx]
            rw [hget, hb]
          · have hget : OracleCircuit.lookup (x ++ tail) i = OracleCircuit.lookup tail (i - n) := by
              simp only [OracleCircuit.lookup, List.getElem?_append_right (hx ▸ Nat.not_lt.mp hi), hx]
            have hbf : OracleCircuit.lookup tail (i - n) = false := Bool.eq_false_iff.mpr hb
            rw [hget, hbf]
      | neg u =>
          dsimp only [shiftHardwireGate, OracleCircuit.Gate.eval]
          have hge : base.length ≤ u + offset := by omega
          have hlk : OracleCircuit.lookup (base ++ eval1) (u + offset) = OracleCircuit.lookup eval1 u := by
            rw [OracleCircuit.lookup, OracleCircuit.lookup, List.getElem?_append_right hge, hbase, Nat.add_sub_cancel]
          exact congrArg Bool.not hlk
      | conj u v =>
          dsimp only [shiftHardwireGate, OracleCircuit.Gate.eval]
          have hgeu : base.length ≤ u + offset := by omega
          have hgev : base.length ≤ v + offset := by omega
          have hlku : OracleCircuit.lookup (base ++ eval1) (u + offset) = OracleCircuit.lookup eval1 u := by
            rw [OracleCircuit.lookup, OracleCircuit.lookup, List.getElem?_append_right hgeu, hbase, Nat.add_sub_cancel]
          have hlkv : OracleCircuit.lookup (base ++ eval1) (v + offset) = OracleCircuit.lookup eval1 v := by
            rw [OracleCircuit.lookup, OracleCircuit.lookup, List.getElem?_append_right hgev, hbase, Nat.add_sub_cancel]
          exact congrArg₂ (· && ·) hlku hlkv
      | oracle us => exact absurd hg (hno us)

private theorem pureGatesWF_shiftHardwire (n _m : Nat) (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (_hvc : C.varCount = n + _m)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us)
    (gs : List OracleCircuit.Gate) (hwf0 : PureGatesWF n gs) (tail : Word) :
    PureGatesWF n (gs ++ C.gates.map (shiftHardwireGate n gs.length tail)) := by
  intro ⟨i, hi⟩
  dsimp only
  rw [List.length_append, List.length_map] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hwf0 ⟨i, hlt⟩
  · have hge : gs.length ≤ i := Nat.not_lt.mp hlt
    have hk : i - gs.length < C.gates.length := by omega
    rw [List.getElem_append_right hge, List.getElem_map]
    have hval := hwf.2 ⟨i - gs.length, hk⟩
    have hno := hpure C.gates[i - gs.length] (List.getElem_mem hk)
    cases hg : C.gates[i - gs.length] with
    | falsum => exact ⟨rfl, fun _ h => by cases h⟩
    | verum => exact ⟨rfl, fun _ h => by cases h⟩
    | input j =>
        dsimp only [shiftHardwireGate]
        split_ifs with hj hb
        · exact ⟨decide_eq_true hj, fun _ h => by cases h⟩
        · exact ⟨rfl, fun _ h => by cases h⟩
        · exact ⟨rfl, fun _ h => by cases h⟩
    | neg u =>
        have hu : u < i - gs.length := by
          have hv := hval; rw [hg] at hv; simpa [OracleCircuit.Gate.valid] using hv
        dsimp only [shiftHardwireGate]
        exact ⟨decide_eq_true (by omega), fun _ h => by cases h⟩
    | conj u v =>
        have huv : u < i - gs.length ∧ v < i - gs.length := by
          have hv := hval; rw [hg] at hv
          simpa only [OracleCircuit.Gate.valid, Bool.and_eq_true, decide_eq_true_eq] using hv
        dsimp only [shiftHardwireGate]
        exact ⟨by simp only [OracleCircuit.Gate.valid, decide_eq_true_eq]; omega,
          fun _ h => by cases h⟩
    | oracle us => exact absurd hg (hno us)

private def composeHardwireLoop (n : Nat) (C : OracleCircuit.Circuit) :
    List Word → List OracleCircuit.Gate → List OracleCircuit.Gate × List Nat
  | [], gs => (gs, [])
  | r :: Rs, gs =>
      let gs' := gs ++ C.gates.map (shiftHardwireGate n gs.length r)
      let rest := composeHardwireLoop n C Rs gs'
      (rest.1, (gs.length + C.output) :: rest.2)

private theorem composeHardwireLoop_spec (n m : Nat) (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n + m)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) :
    ∀ (Rs : List Word) (gs : List OracleCircuit.Gate),
      PureGatesWF n gs → (∀ r ∈ Rs, r.length = m) →
      let res := composeHardwireLoop n C Rs gs
      PureGatesWF n res.1 ∧ (∃ suf, res.1 = gs ++ suf) ∧
      res.2.length = Rs.length ∧ (∀ u ∈ res.2, u < res.1.length) ∧
      res.1.length ≤ gs.length + Rs.length * C.gates.length ∧
      ∀ x : Word, x.length = n →
        (res.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x res.1 []))) =
          Rs.map fun r => evalPure C (x ++ r)
  | [], gs, hwf0, _ =>
      ⟨hwf0, ⟨[], (List.append_nil gs).symm⟩, rfl, fun _ h => False.elim (List.not_mem_nil h),
        by simp [composeHardwireLoop], fun _ _ => rfl⟩
  | r :: Rs, gs, hwf0, hRs => by
      let gs' := gs ++ C.gates.map (shiftHardwireGate n gs.length r)
      have hwf' : PureGatesWF n gs' := pureGatesWF_shiftHardwire n m C hwf hvc hpure gs hwf0 r
      let rest := composeHardwireLoop n C Rs gs'
      have hih : PureGatesWF n rest.1 ∧ (∃ suf, rest.1 = gs' ++ suf) ∧
          rest.2.length = Rs.length ∧ (∀ u ∈ rest.2, u < rest.1.length) ∧
          rest.1.length ≤ gs'.length + Rs.length * C.gates.length ∧
          ∀ x : Word, x.length = n →
            (rest.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x rest.1 []))) =
              Rs.map fun r => evalPure C (x ++ r) :=
        composeHardwireLoop_spec n m C hwf hvc hpure Rs gs' hwf'
          (fun u hu => hRs u (List.mem_cons_of_mem _ hu))
      obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, hmem1, hcost1, hev1⟩ := hih
      have hgs'_len : gs'.length = gs.length + C.gates.length := by
        dsimp only [gs']; rw [List.length_append, List.length_map]
      have hle' : gs'.length ≤ rest.1.length := by
        rw [hgs'_len, hs1, List.length_append, hgs'_len]; exact Nat.le_add_right _ _
      have hout' : gs.length + C.output < gs'.length := by
        dsimp only [gs']; rw [List.length_append, List.length_map]
        exact Nat.add_lt_add_left hwf.1 gs.length
      dsimp only [composeHardwireLoop]
      refine ⟨hwf1, ⟨C.gates.map (shiftHardwireGate n gs.length r) ++ s1, by
        change rest.1 = _; rw [hs1]; dsimp only [gs']; simp only [List.append_assoc]⟩,
        by change ((gs.length + C.output) :: rest.2).length = (r :: Rs).length;
           rw [List.length_cons, List.length_cons, hlen1], ?_, ?_, ?_⟩
      · intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | htl
        · exact Nat.lt_of_lt_of_le hout' hle'
        · exact hmem1 u htl
      · change rest.1.length ≤ gs.length + (r :: Rs).length * C.gates.length
        rw [List.length_cons, Nat.succ_mul]
        omega
      · intro x hx
        simp only [List.map_cons]
        congr 1
        · rw [hs1]
          have hpre := evalGates_pure_prefix x (gs₁ := gs') (gs₂ := s1) (acc := [])
            (by simpa [List.length_nil] using hout')
          rw [hpre]
          dsimp only [gs']
          rw [OracleCircuit.evalGates_append]
          have hacc_len : (OracleCircuit.evalGates emptyOracle x gs []).length = gs.length := by
            simpa only [List.length_nil, Nat.zero_add] using evalGates_pure_length x gs []
          have hev_C := evalGates_shiftHardwire n m gs.length C hwf hvc hpure x r hx
            (hRs r List.mem_cons_self) C.gates.length (Nat.le_refl _)
            (OracleCircuit.evalGates emptyOracle x gs []) hacc_len
          rw [List.take_length] at hev_C
          rw [hev_C]
          dsimp only [evalPure, OracleCircuit.evaluate, OracleCircuit.lookup]
          rw [List.getElem?_append_right (by rw [hacc_len]; exact Nat.le_add_right _ _),
            hacc_len, Nat.add_sub_cancel_left]
        · exact hev1 x hx

attribute [local irreducible] composeHardwireLoop

/-- Compose `|Rs|` hardwired copies of a pure circuit `C` (`varCount = n + m`) and
check whether at least `th` copies output `true`. Choice-free `O(|Rs| * |C| + |Rs|^2)` gates. -/
def composeHardwireCircuit (n _m : Nat) (C : OracleCircuit.Circuit) (Rs : List Word) (th : Nat) :
    OracleCircuit.Circuit :=
  let r := composeHardwireLoop n C Rs []
  let res := emitCountThreshold r.1 r.2 th
  ⟨n, res.1, res.2⟩

theorem composeHardwireCircuit_spec (n m : Nat) (C : OracleCircuit.Circuit) (Rs : List Word) (th : Nat)
    (hwf : C.WellFormed) (hvc : C.varCount = n + m)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us)
    (hRs : ∀ r ∈ Rs, r.length = m) :
    let D := composeHardwireCircuit n m C Rs th
    (OracleCircuit.encode D).length ≤
      8 * (n + Rs.length * C.gates.length + Rs.length ^ 2 * 6 + 3) ^ 2 ∧
    D.WellFormed ∧ D.varCount = n ∧
    ∀ x : Word, x.length = n →
      evalPure D x = decide (th ≤ (Rs.map fun r => evalPure C (x ++ r)).count true) := by
  intro D
  let r := composeHardwireLoop n C Rs []
  let res := emitCountThreshold r.1 r.2 th
  have hdef : D = ⟨n, res.1, res.2⟩ := rfl
  have hsp1 : PureGatesWF n r.1 ∧ (∃ suf, r.1 = [] ++ suf) ∧
      r.2.length = Rs.length ∧ (∀ u ∈ r.2, u < r.1.length) ∧
      r.1.length ≤ ([] : List OracleCircuit.Gate).length + Rs.length * C.gates.length ∧
      ∀ x : Word, x.length = n →
        (r.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x r.1 []))) =
          Rs.map fun r => evalPure C (x ++ r) :=
    composeHardwireLoop_spec n m C hwf hvc hpure Rs [] (fun i => absurd i.isLt (Nat.not_lt_zero _)) hRs
  obtain ⟨hwf1, _, hlen1, hmem1, hcost1, hev1⟩ := hsp1
  have hsp2 : PureGatesWF n res.1 ∧ (∃ suf, res.1 = r.1 ++ suf) ∧
      res.2 < res.1.length ∧ res.1.length ≤ r.1.length + r.2.length ^ 2 * 6 + 2 ∧
      ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z res.1 []) res.2 =
        decide (th ≤ (r.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r.1 []))).count true) :=
    emitCountThreshold_spec n r.1 r.2 th hwf1 hmem1
  obtain ⟨hwf2, _, hout2, hcost2, hev2⟩ := hsp2
  have hwfD : (⟨n, res.1, res.2⟩ : OracleCircuit.Circuit).WellFormed := pureGatesWF_wellFormed hwf2 hout2
  have hpureD : ∀ g ∈ res.1, ∀ us, g ≠ OracleCircuit.Gate.oracle us := fun g hg us => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    exact (hwf2 ⟨i, hi⟩).2 us
  have henc := encode_pure_circuit_length_le ⟨n, res.1, res.2⟩ hwfD rfl hpureD
  rw [hdef]
  have hlen_le : res.1.length ≤ Rs.length * C.gates.length + Rs.length ^ 2 * 6 + 2 := by
    rw [List.length_nil, Nat.zero_add] at hcost1
    rw [hlen1] at hcost2
    omega
  refine ⟨Nat.le_trans henc (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by
      change n + res.1.length + 1 ≤ _; omega) 2)), hwfD, rfl, fun x hx => ?_⟩
  change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x res.1 []) res.2 = _
  rw [hev2 x, hev1 x hx]

end PureCircuitCompiler

/-! ## Section 2: Choice-Free Pure `SAT` Self-Reduction Circuit Compiler -/

section SATSelfReduction
attribute [local irreducible] emitWExpr emitWExprList tableMuxExpr evalTableMuxCircuit pickBitAt pickIdxExprs uSlotBranch uSlotEvalExpr emitUnivStep emitUnivLoop outLtGExpr universalEvalCircuit universalEvalSliceCircuit emitCountRow emitCountLoop emitCountThreshold composeHardwireLoop composeHardwireCircuit

private def wordSlice (x : Word) (l r : Nat) : Word :=
  (x.drop l).take (r - l)

private theorem wordSlice_length {x : Word} {l r : Nat} (hle : l ≤ r) (hr : r ≤ x.length) :
    (wordSlice x l r).length = r - l := by
  dsimp only [wordSlice]
  rw [List.length_take, List.length_drop]
  omega

private theorem wordSlice_getElem {x ws : Word} {l r i : Nat} (hws : ws = wordSlice x l r)
    (hi : i < ws.length) (hlr : l + i < x.length) :
    ws[i]'hi = x[l + i]'hlr := by
  subst hws
  have hi' : i < r - l := by
    dsimp only [wordSlice] at hi
    rw [List.length_take] at hi
    omega
  have h1 : (let s := wordSlice x l r; s[i]?) = some (x[l + i]'hlr) := by
    dsimp only [wordSlice]
    rw [List.getElem?_take_of_lt hi', List.getElem?_drop, List.getElem?_eq_getElem hlr]
  dsimp only at h1
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at h1
  exact h1

private theorem wordSlice_append_split {x : Word} {l k r : Nat} (hlk : l ≤ k) (hkr : k ≤ r) :
    wordSlice x l k ++ wordSlice x k r = wordSlice x l r := by
  dsimp only [wordSlice]
  have h1 : (x.drop l).drop (k - l) = x.drop k := by
    rw [List.drop_drop, Nat.add_sub_cancel' hlk]
  have htake : (x.drop l).take (r - l) =
      (x.drop l).take (k - l) ++ ((x.drop l).drop (k - l)).take (r - k) := by
    by_cases hlen : k - l ≤ (x.drop l).length
    · conv_lhs => rw [← List.take_append_drop (k - l) (x.drop l)]
      rw [List.take_append, List.length_take, Nat.min_eq_left hlen,
        List.take_of_length_le (by rw [List.length_take, Nat.min_eq_left hlen]; omega),
        show r - l - (k - l) = r - k from by omega]
    · have hgt : (x.drop l).length < k - l := Nat.lt_of_not_ge hlen
      rw [List.take_of_length_le (Nat.le_trans (Nat.le_of_lt hgt) (by omega)),
        List.take_of_length_le (Nat.le_of_lt hgt),
        List.drop_of_length_le (Nat.le_of_lt hgt), List.take_nil, List.append_nil]
  rw [h1] at htake
  exact htake.symm

private theorem wordSlice_cons {x : Word} {l r : Nat} (hl : l < r) (hr : r ≤ x.length) :
    wordSlice x l r = x[l] :: wordSlice x (l + 1) r := by
  have h1 : wordSlice x l (l + 1) = [x[l]] := by
    dsimp only [wordSlice]
    rw [show l + 1 - l = 1 from by omega]
    have hl_lt : l < x.length := by omega
    rw [List.drop_eq_getElem_cons hl_lt, List.take_succ_cons, List.take_zero]
  rw [← wordSlice_append_split (Nat.le_succ l) hl, h1, List.singleton_append]

private theorem wordSlice_two {x : Word} {l r : Nat} (h2 : r - l = 2) (hr : r ≤ x.length) :
    wordSlice x l r = [x[l], x[l + 1]] := by
  have hl : l < r := by omega
  have hl1 : l + 1 < r := by omega
  rw [wordSlice_cons hl hr, wordSlice_cons hl1 hr]
  have hnil : wordSlice x (l + 2) r = [] := by
    dsimp only [wordSlice]; rw [show r - (l + 2) = 0 from by omega, List.take_zero]
  rw [show l + 1 + 1 = l + 2 from by omega, hnil]

private def sliceFormulaBool (m : Nat) (x a : Word) (l r : Nat) : Bool × Bool :=
  match SATCertificate.decodeBody m (r - l) (wordSlice x l r) with
  | some (f, []) => (true, f.eval (wordAssignment a))
  | _ => (false, false)

private theorem sliceFormulaBool_eq_true_iff {m : Nat} {x a : Word} {l r : Nat}
    (hle : l ≤ r) (hr : r ≤ x.length) :
    (sliceFormulaBool m x a l r).1 = true ↔
      ∃ f : FiniteSearch.Formula m,
        wordSlice x l r = SATCertificate.encodeBody f := by
  dsimp only [sliceFormulaBool]
  constructor
  · intro h
    cases hd : SATCertificate.decodeBody m (r - l) (wordSlice x l r) with
    | none => rw [hd] at h; exact Bool.noConfusion h
    | some fr =>
        rcases fr with ⟨f, rest⟩
        cases rest with
        | nil =>
            have hs := SATCertificate.decodeBody_sound hd
            rw [List.append_nil] at hs
            exact ⟨f, hs⟩
        | cons _ _ => rw [hd] at h; exact Bool.noConfusion h
  · rintro ⟨f, hf⟩
    have hlen : (SATCertificate.encodeBody f).length ≤ r - l := by
      rw [← hf, wordSlice_length hle hr]
    have hd := SATCertificate.decodeBody_encodeBody f [] hlen
    rw [List.append_nil, ← hf] at hd
    rw [hd]

private theorem sliceFormulaBool_spec {m : Nat} {x a : Word} {l r : Nat}
    (_hle : l ≤ r) (_hr : r ≤ x.length) :
    (sliceFormulaBool m x a l r).1 = true →
      ∃ f : FiniteSearch.Formula m,
        wordSlice x l r = SATCertificate.encodeBody f ∧
        (sliceFormulaBool m x a l r).2 = f.eval (wordAssignment a) := by
  dsimp only [sliceFormulaBool]
  intro h
  cases hd : SATCertificate.decodeBody m (r - l) (wordSlice x l r) with
  | none => rw [hd] at h; exact Bool.noConfusion h
  | some fr =>
      rcases fr with ⟨f, rest⟩
      cases rest with
      | nil =>
          have hs := SATCertificate.decodeBody_sound hd
          rw [List.append_nil] at hs
          exact ⟨f, hs, rfl⟩
      | cons _ _ => rw [hd] at h; exact Bool.noConfusion h

private theorem sliceFormulaBool_lt_two {m : Nat} {x a : Word} {l r : Nat}
    (hle : l ≤ r) (hr : r ≤ x.length) (hlt : r - l < 2) :
    sliceFormulaBool m x a l r = (false, false) := by
  cases h : (sliceFormulaBool m x a l r).1 with
  | true =>
      obtain ⟨f, hf⟩ := (sliceFormulaBool_eq_true_iff hle hr).mp h
      have h2 := SATCertificate.encodeBody_length_ge_two f
      rw [← hf, wordSlice_length hle hr] at h2
      omega
  | false =>
      dsimp only [sliceFormulaBool] at h ⊢
      cases hd : SATCertificate.decodeBody m (r - l) (wordSlice x l r) with
      | none => rfl
      | some fr =>
          rcases fr with ⟨f, rest⟩
          cases rest with
          | nil => rw [hd] at h; exact Bool.noConfusion h
          | cons _ _ => rfl

private theorem sliceFormulaBool_two {m : Nat} {x a : Word} {l r : Nat}
    (hr : r ≤ x.length) (h2 : r - l = 2) :
    sliceFormulaBool m x a l r = (!x[l] && !x[l + 1], false) := by
  have hl : l ≤ r := by omega
  have hw := wordSlice_two h2 hr
  dsimp only [sliceFormulaBool]
  rw [h2, hw]
  cases h0 : x[l] <;> cases h1 : x[l + 1] <;> rfl

private theorem sliceFormulaBool_ge_three_neg {m : Nat} {x a : Word} {l r : Nat}
    (hr : r ≤ x.length) (h3 : 3 ≤ r - l)
    (hx0 : x[l] = false) (hx1 : x[l + 1] = true) :
    sliceFormulaBool m x a l r =
      ((sliceFormulaBool m x a (l + 2) r).1,
       (sliceFormulaBool m x a (l + 2) r).1 && !(sliceFormulaBool m x a (l + 2) r).2) := by
  have hl : l < r := by omega
  have hl1 : l + 1 < r := by omega
  have hcons : wordSlice x l r = false :: true :: wordSlice x (l + 2) r := by
    rw [wordSlice_cons hl hr, wordSlice_cons hl1 hr, hx0, hx1]
  have hrl : r - l = (r - (l + 2)) + 2 := by omega
  have hd_eq : SATCertificate.decodeBody m (r - l) (wordSlice x l r) =
      (SATCertificate.decodeBody m (r - (l + 2)) (wordSlice x (l + 2) r)).map
        fun p => (.neg p.1, p.2) := by
    rw [hcons, hrl]
    dsimp only [SATCertificate.decodeBody]
    cases hc1 : SATCertificate.decodeBody m (r - (l + 2) + 1) (wordSlice x (l + 2) r) with
    | none =>
        cases hc2 : SATCertificate.decodeBody m (r - (l + 2)) (wordSlice x (l + 2) r) with
        | none => rfl
        | some pr =>
            have hs := SATCertificate.decodeBody_sound hc2
            have hle : (SATCertificate.encodeBody pr.1).length ≤ r - (l + 2) := by
              have hl' := congrArg List.length hs
              rw [wordSlice_length (by omega) hr, List.length_append] at hl'
              omega
            have hde := SATCertificate.decodeBody_encodeBody pr.1 pr.2 (Nat.le_trans hle (Nat.le_succ _))
            rw [← hs] at hde
            rw [hc1] at hde; cases hde
    | some pr =>
        have hs := SATCertificate.decodeBody_sound hc1
        have hle : (SATCertificate.encodeBody pr.1).length ≤ r - (l + 2) := by
          have hl' := congrArg List.length hs
          rw [wordSlice_length (by omega) hr, List.length_append] at hl'
          omega
        have hde := SATCertificate.decodeBody_encodeBody pr.1 pr.2 hle
        rw [← hs] at hde
        rw [hde]
  dsimp only [sliceFormulaBool]
  rw [hd_eq]
  cases hc : SATCertificate.decodeBody m (r - (l + 2)) (wordSlice x (l + 2) r) with
  | none => rfl
  | some pr =>
      rcases pr with ⟨g, rest⟩
      cases rest with
      | nil => simp [FiniteSearch.Formula.eval]
      | cons _ _ => rfl

private theorem unary_getElem?_lt {m j : Nat} (hj : j < m) :
    let u := SATCertificate.unary m
    u[j]? = some true := by
  intro u
  dsimp only [u, SATCertificate.unary]
  rw [List.getElem?_append_left (by rw [List.length_replicate]; exact hj),
    List.getElem?_eq_getElem (by rw [List.length_replicate]; exact hj), List.getElem_replicate]

private theorem unary_getElem?_eq (m : Nat) :
    let u := SATCertificate.unary m
    u[m]? = some false := by
  intro u
  dsimp only [u, SATCertificate.unary]
  rw [List.getElem?_append_right (by rw [List.length_replicate]),
    List.length_replicate, Nat.sub_self, List.getElem?_cons_zero]

private theorem sliceFormulaBool_ge_three_var {m : Nat} {x a : Word} {l r : Nat}
    (hr : r ≤ x.length) (h3 : 3 ≤ r - l)
    (hx0 : x[l] = true) (hx1 : x[l + 1] = true) :
    sliceFormulaBool m x a l r =
      let ok := decide (4 ≤ r - l ∧ r - l - 4 < m) && x[l + 2]'(by omega) &&
        ((List.range (r - l - 4)).all fun t => x.getD (l + 3 + t) false) &&
        !(x[r - 1]'(by omega))
      (ok, ok && a.getD (r - l - 4) false) := by
  dsimp only
  set ok := decide (4 ≤ r - l ∧ r - l - 4 < m) && x[l + 2]'(by omega) &&
    ((List.range (r - l - 4)).all fun t => x.getD (l + 3 + t) false) &&
    !(x[r - 1]'(by omega))
  have hle : l ≤ r := by omega
  by_cases h4 : 4 ≤ r - l ∧ r - l - 4 < m
  · have hok_iff : ok = true ↔
        x[l + 2]'(by omega) = true ∧
        (∀ t (ht : t < r - l - 4), x[l + 3 + t]'(by omega) = true) ∧
        x[r - 1]'(by omega) = false := by
      simp only [ok, decide_eq_true h4, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
        List.mem_range, Bool.not_eq_true']
      constructor
      · rintro ⟨⟨h2, hall⟩, hlast⟩
        refine ⟨h2, fun t ht => ?_, hlast⟩
        have hg := hall t ht
        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hg
      · rintro ⟨h2, hall, hlast⟩
        refine ⟨⟨h2, fun t ht => ?_⟩, hlast⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hall t ht
    cases hb : ok with
    | true =>
        obtain ⟨hx2, hall, hlast⟩ := hok_iff.mp hb
        have hws : wordSlice x l r = [true, true, true] ++ SATCertificate.unary (r - l - 4) := by
          refine List.ext_getElem (by
            rw [wordSlice_length hle hr, List.length_append, List.length_cons,
              List.length_cons, List.length_cons, List.length_nil, SATCertificate.unary_length]; omega)
            fun j hj1 hj2 => ?_
          have hj_lt : j < r - l := by rw [wordSlice_length hle hr] at hj1; exact hj1
          have hx_len : l + j < x.length := by omega
          let ws := wordSlice x l r
          have hj1' : j < ws.length := hj1
          have hget : ws[j]'hj1' = x[l + j]'hx_len := wordSlice_getElem rfl hj1' hx_len
          change ws[j]'hj1' = _
          rw [hget]
          rcases j with _ | _ | _ | j'
          · exact hx0
          · exact hx1
          · exact hx2
          · by_cases hlt : j' < r - l - 4
            · let full := [true, true, true] ++ SATCertificate.unary (r - l - 4)
              have hp1 : j' + 1 + 1 + 1 < full.length := hj2
              have hsub : j' + 1 + 1 + 1 - [true, true, true].length = j' := by simp
              have hq1 : full[j' + 1 + 1 + 1]? = some true := by
                dsimp only [full]
                rw [List.getElem?_append_right (by simp), hsub]
                exact unary_getElem?_lt hlt
              have hlhs : x[l + (j' + 1 + 1 + 1)]? = some true := by
                rw [show l + (j' + 1 + 1 + 1) = l + 3 + j' from by omega,
                  List.getElem?_eq_getElem (by omega), hall j' hlt]
              exact Option.some.inj ((List.getElem?_eq_getElem hx_len).symm.trans
                (hlhs.trans (hq1.symm.trans (List.getElem?_eq_getElem hp1))))
            · have hj_last : j' = r - l - 4 := by
                rw [List.length_append, List.length_cons, List.length_cons, List.length_cons,
                  List.length_nil, SATCertificate.unary_length] at hj2
                omega
              subst hj_last
              let full := [true, true, true] ++ SATCertificate.unary (r - l - 4)
              have hp1 : r - l - 4 + 1 + 1 + 1 < full.length := hj2
              have hsub : r - l - 4 + 1 + 1 + 1 - [true, true, true].length = r - l - 4 := by simp
              have hq1 : full[r - l - 4 + 1 + 1 + 1]? = some false := by
                dsimp only [full]
                rw [List.getElem?_append_right (by simp), hsub]
                exact unary_getElem?_eq (r - l - 4)
              have hx_last : l + (r - l - 4 + 1 + 1 + 1) = r - 1 := by omega
              have hlhs : x[l + (r - l - 4 + 1 + 1 + 1)]? = some false := by
                rw [hx_last, List.getElem?_eq_getElem (by omega : r - 1 < x.length), hlast]
              exact Option.some.inj ((List.getElem?_eq_getElem hx_len).symm.trans
                (hlhs.trans (hq1.symm.trans (List.getElem?_eq_getElem hp1))))
        have hf : SATCertificate.encodeBody (.var ⟨r - l - 4, h4.2⟩ : FiniteSearch.Formula m) =
            [true, true, true] ++ SATCertificate.unary (r - l - 4) := rfl
        have hd := SATCertificate.decodeBody_encodeBody (.var ⟨r - l - 4, h4.2⟩ : FiniteSearch.Formula m)
          [] (fuel := r - l) (by rw [hf, ← hws, wordSlice_length hle hr])
        rw [List.append_nil] at hd
        change SATCertificate.decodeBody m (r - l) ([true, true, true] ++ SATCertificate.unary (r - l - 4)) = _ at hd
        rw [← hws] at hd
        dsimp only [sliceFormulaBool]
        rw [hd]
        simp only [FiniteSearch.Formula.eval, wordAssignment, OracleCircuit.lookup, Bool.true_and,
          List.getD_eq_getElem?_getD]
    | false =>
        dsimp only [sliceFormulaBool]
        cases hd : SATCertificate.decodeBody m (r - l) (wordSlice x l r) with
        | none => rfl
        | some pr =>
            rcases pr with ⟨g, rest⟩
            cases rest with
            | nil =>
                exfalso
                have hs := SATCertificate.decodeBody_sound hd
                rw [List.append_nil] at hs
                let ws := wordSlice x l r
                have hws_len : ws.length = r - l := wordSlice_length hle hr
                have hc0 : x[l] = ws[0]'(by rw [hws_len]; omega) :=
                  (wordSlice_getElem (x := x) (ws := ws) (r := r) (i := 0) rfl (by rw [hws_len]; omega) (by omega)).symm
                have hc1 : x[l + 1] = ws[1]'(by rw [hws_len]; omega) :=
                  (wordSlice_getElem (x := x) (ws := ws) (r := r) (i := 1) rfl (by rw [hws_len]; omega) (by omega)).symm
                cases g with
                | falsum =>
                    have he : (SATCertificate.encodeBody (.falsum : FiniteSearch.Formula m)).length = 2 := rfl
                    have hl' := congrArg List.length hs
                    rw [wordSlice_length hle hr, he] at hl'; omega
                | neg _ =>
                    have hl0 : ws[0]'(by rw [hws_len]; omega) = false :=
                      Option.some.inj ((List.getElem?_eq_getElem (by rw [hws_len]; omega)).symm.trans
                        (by dsimp only [ws]; rw [hs]; rfl))
                    rw [← hc0, hx0] at hl0; exact Bool.noConfusion hl0
                | conj _ _ =>
                    have hl1 : ws[1]'(by rw [hws_len]; omega) = false :=
                      Option.some.inj ((List.getElem?_eq_getElem (by rw [hws_len]; omega)).symm.trans
                        (by dsimp only [ws]; rw [hs]; rfl))
                    rw [← hc1, hx1] at hl1; exact Bool.noConfusion hl1
                | var i =>
                    have hlen : r - l = 4 + i.val := by
                      have hl' := congrArg List.length hs
                      simp only [wordSlice_length hle hr, SATCertificate.encodeBody, List.length_append,
                        List.length_cons, List.length_nil, SATCertificate.unary_length] at hl'
                      omega
                    have hi_eq : i.val = r - l - 4 := by omega
                    have hx2 : x[l + 2]'(by omega) = true := by
                      let ws := wordSlice x l r
                      have hget : ws[2]? = some (x[l + 2]'(by omega)) := by
                        dsimp only [ws]
                        rw [List.getElem?_eq_getElem (by rw [wordSlice_length hle hr]; omega),
                          wordSlice_getElem (x := x) (ws := wordSlice x l r) (r := r) (i := 2) rfl
                            (by rw [wordSlice_length hle hr]; omega) (by omega)]
                      dsimp only [ws] at hget
                      rw [hs, SATCertificate.encodeBody] at hget
                      let full := true :: true :: true :: SATCertificate.unary i.val
                      have hidx : full[2]? = some true := rfl
                      change full[2]? = _ at hget
                      rw [hidx, Option.some.injEq] at hget
                      exact hget.symm
                    have hall_t : ∀ t (ht : t < r - l - 4), x[l + 3 + t]'(by omega) = true := by
                      intro t ht
                      let ws := wordSlice x l r
                      have hget : ws[3 + t]? = some (x[l + (3 + t)]'(by omega)) := by
                        dsimp only [ws]
                        rw [List.getElem?_eq_getElem (by rw [wordSlice_length hle hr]; omega),
                          wordSlice_getElem (x := x) (ws := wordSlice x l r) (r := r) (i := 3 + t) rfl
                            (by rw [wordSlice_length hle hr]; omega) (by omega)]
                      dsimp only [ws] at hget
                      rw [hs, SATCertificate.encodeBody] at hget
                      let ui := SATCertificate.unary i.val
                      let full := true :: true :: true :: ui
                      have hidx : full[3 + t]? = ui[t]? := by
                        rw [show 3 + t = t + 1 + 1 + 1 from by omega]; rfl
                      change full[3 + t]? = _ at hget
                      rw [hidx] at hget
                      let u := List.replicate i.val true ++ [false]
                      change u[t]? = some (x[l + (3 + t)]'(by omega)) at hget
                      dsimp only [u] at hget
                      rw [List.getElem?_append_left (by rw [List.length_replicate]; omega),
                        List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
                        List.getElem_replicate, Option.some.injEq] at hget
                      simpa only [Nat.add_assoc] using hget.symm
                    have hlast : x[r - 1]'(by omega) = false := by
                      let ws := wordSlice x l r
                      have hget : ws[3 + i.val]? = some (x[l + (3 + i.val)]'(by omega)) := by
                        dsimp only [ws]
                        rw [List.getElem?_eq_getElem (by rw [wordSlice_length hle hr]; omega),
                          wordSlice_getElem (x := x) (ws := wordSlice x l r) (r := r) (i := 3 + i.val) rfl
                            (by rw [wordSlice_length hle hr]; omega) (by omega)]
                      dsimp only [ws] at hget
                      rw [hs, SATCertificate.encodeBody] at hget
                      let ui := SATCertificate.unary i.val
                      let full := true :: true :: true :: ui
                      have hidx : full[3 + i.val]? = ui[i.val]? := by
                        rw [show 3 + i.val = i.val + 1 + 1 + 1 from by omega]; rfl
                      change full[3 + i.val]? = _ at hget
                      rw [hidx] at hget
                      let u := List.replicate i.val true ++ [false]
                      change u[i.val]? = some (x[l + (3 + i.val)]'(by omega)) at hget
                      dsimp only [u] at hget
                      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
                        List.getElem?_cons_zero, Option.some.injEq] at hget
                      simpa only [show l + (3 + i.val) = r - 1 from by omega] using hget.symm
                    have hok_true : ok = true := hok_iff.mpr ⟨hx2, hall_t, hlast⟩
                    rw [hok_true] at hb; exact Bool.noConfusion hb
            | cons _ _ => rfl
  · have hok_f : ok = false := by
      simp only [ok, decide_eq_false h4, Bool.false_and]
    rw [hok_f, Bool.false_and]
    dsimp only [sliceFormulaBool]
    cases hd : SATCertificate.decodeBody m (r - l) (wordSlice x l r) with
    | none => rfl
    | some pr =>
        rcases pr with ⟨g, rest⟩
        cases rest with
        | nil =>
            exfalso
            have hs := SATCertificate.decodeBody_sound hd
            rw [List.append_nil] at hs
            let ws := wordSlice x l r
            have hws_len : ws.length = r - l := wordSlice_length hle hr
            have hc0 : x[l] = ws[0]'(by rw [hws_len]; omega) :=
              (wordSlice_getElem (x := x) (ws := ws) (r := r) (i := 0) rfl (by rw [hws_len]; omega) (by omega)).symm
            have hc1 : x[l + 1] = ws[1]'(by rw [hws_len]; omega) :=
              (wordSlice_getElem (x := x) (ws := ws) (r := r) (i := 1) rfl (by rw [hws_len]; omega) (by omega)).symm
            cases g with
            | falsum =>
                have hl' := congrArg List.length hs
                have he : (SATCertificate.encodeBody (.falsum : FiniteSearch.Formula m)).length = 2 := rfl
                rw [wordSlice_length hle hr, he] at hl'; omega
            | neg _ =>
                have hl0 : ws[0]'(by rw [hws_len]; omega) = false :=
                  Option.some.inj ((List.getElem?_eq_getElem (by rw [hws_len]; omega)).symm.trans
                    (by dsimp only [ws]; rw [hs]; rfl))
                rw [← hc0, hx0] at hl0; exact Bool.noConfusion hl0
            | conj _ _ =>
                have hl1 : ws[1]'(by rw [hws_len]; omega) = false :=
                  Option.some.inj ((List.getElem?_eq_getElem (by rw [hws_len]; omega)).symm.trans
                    (by dsimp only [ws]; rw [hs]; rfl))
                rw [← hc1, hx1] at hl1; exact Bool.noConfusion hl1
            | var i =>
                have hlen : r - l = 4 + i.val := by
                  have hl' := congrArg List.length hs
                  simp only [wordSlice_length hle hr, SATCertificate.encodeBody, List.length_append,
                    List.length_cons, List.length_nil, SATCertificate.unary_length] at hl'
                  omega
                exact h4 ⟨by omega, by have := i.isLt; omega⟩
        | cons _ _ => rfl

private theorem sliceFormulaBool_ge_three_false_false {m : Nat} {x a : Word} {l r : Nat}
    (hr : r ≤ x.length) (h3 : 3 ≤ r - l)
    (hx0 : x[l] = false) (hx1 : x[l + 1] = false) :
    sliceFormulaBool m x a l r = (false, false) := by
  have hle : l ≤ r := by omega
  have hw : wordSlice x l r = false :: false :: wordSlice x (l + 2) r := by
    rw [wordSlice_cons (by omega) hr, wordSlice_cons (by omega) hr, hx0, hx1]
  have hne : wordSlice x (l + 2) r ≠ [] := by
    intro hn
    have hl := congrArg List.length hn
    rw [wordSlice_length (by omega) hr, List.length_nil] at hl
    omega
  dsimp only [sliceFormulaBool]
  rw [hw, show r - l = (r - l - 1) + 1 from by omega, SATCertificate.decodeBody]
  cases hrest : wordSlice x (l + 2) r with
  | nil => exact absurd hrest hne
  | cons _ _ => rfl

private theorem list_append_eq_left {α : Type*} {a b c d : List α}
    (h : a ++ b = c ++ d) (hlen : a.length = c.length) : a = c := by
  induction a generalizing c with
  | nil =>
      cases c with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases c with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at h
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          exact congrArg₂ List.cons h.1 (ih h.2 hlen)

private theorem encodeBody_inj {m : Nat} {f₁ f₂ : FiniteSearch.Formula m}
    (h : SATCertificate.encodeBody f₁ = SATCertificate.encodeBody f₂) : f₁ = f₂ := by
  let F := max (SATCertificate.encodeBody f₁).length (SATCertificate.encodeBody f₂).length
  have h1 := SATCertificate.decodeBody_encodeBody (fuel := F) f₁ ([] : Word) (Nat.le_max_left _ _)
  have h2 := SATCertificate.decodeBody_encodeBody (fuel := F) f₂ ([] : Word) (Nat.le_max_right _ _)
  rw [List.append_nil] at h1 h2
  have hc : SATCertificate.decodeBody m F (SATCertificate.encodeBody f₁) =
      SATCertificate.decodeBody m F (SATCertificate.encodeBody f₂) :=
    congrArg (SATCertificate.decodeBody m F) h
  rw [h1, h2, Option.some.injEq, Prod.mk.injEq] at hc
  exact hc.1

private theorem encodeBody_append_eq_length {m : Nat} {f₁ f₂ : FiniteSearch.Formula m} {t₁ t₂ : Word}
    (h : SATCertificate.encodeBody f₁ ++ t₁ = SATCertificate.encodeBody f₂ ++ t₂) :
    (SATCertificate.encodeBody f₁).length = (SATCertificate.encodeBody f₂).length := by
  let F := max (SATCertificate.encodeBody f₁).length (SATCertificate.encodeBody f₂).length
  have h1 := SATCertificate.decodeBody_encodeBody (fuel := F) f₁ t₁ (Nat.le_max_left _ _)
  have h2 := SATCertificate.decodeBody_encodeBody (fuel := F) f₂ t₂ (Nat.le_max_right _ _)
  have hc : SATCertificate.decodeBody m F (SATCertificate.encodeBody f₁ ++ t₁) =
      SATCertificate.decodeBody m F (SATCertificate.encodeBody f₂ ++ t₂) :=
    congrArg (SATCertificate.decodeBody m F) h
  rw [h1, h2, Option.some.injEq, Prod.mk.injEq] at hc
  exact congrArg (fun f => (SATCertificate.encodeBody f).length) hc.1

private theorem sliceFormulaBool_ge_three_conj {m : Nat} {x a : Word} {l r : Nat}
    (hr : r ≤ x.length) (h3 : 3 ≤ r - l)
    (hx0 : x[l] = true) (hx1 : x[l + 1] = false) :
    sliceFormulaBool m x a l r =
      let ok := decide (6 ≤ r - l) &&
        (List.range (r - l - 5)).any fun t =>
          (sliceFormulaBool m x a (l + 2) (l + 4 + t)).1 &&
          (sliceFormulaBool m x a (l + 4 + t) r).1
      let v := decide (6 ≤ r - l) &&
        (List.range (r - l - 5)).any fun t =>
          (sliceFormulaBool m x a (l + 2) (l + 4 + t)).1 &&
          (sliceFormulaBool m x a (l + 2) (l + 4 + t)).2 &&
          (sliceFormulaBool m x a (l + 4 + t) r).1 &&
          (sliceFormulaBool m x a (l + 4 + t) r).2
      (ok, v) := by
  dsimp only
  set ok := decide (6 ≤ r - l) &&
    (List.range (r - l - 5)).any fun t =>
      (sliceFormulaBool m x a (l + 2) (l + 4 + t)).1 &&
      (sliceFormulaBool m x a (l + 4 + t) r).1
  set v := decide (6 ≤ r - l) &&
    (List.range (r - l - 5)).any fun t =>
      (sliceFormulaBool m x a (l + 2) (l + 4 + t)).1 &&
      (sliceFormulaBool m x a (l + 2) (l + 4 + t)).2 &&
      (sliceFormulaBool m x a (l + 4 + t) r).1 &&
      (sliceFormulaBool m x a (l + 4 + t) r).2
  have hle : l ≤ r := by omega
  by_cases h6 : 6 ≤ r - l
  · cases hsf : (sliceFormulaBool m x a l r).1 with
    | true =>
        obtain ⟨f, hfb, hv⟩ := sliceFormulaBool_spec hle hr hsf
        let ws := wordSlice x l r
        have hws_len : ws.length = r - l := wordSlice_length hle hr
        have hc0 : ws[0]'(by rw [hws_len]; omega) = true :=
          (wordSlice_getElem (x := x) (ws := ws) rfl (by rw [hws_len]; omega) (by omega)).trans hx0
        have hc1 : ws[1]'(by rw [hws_len]; omega) = false :=
          (wordSlice_getElem (x := x) (ws := ws) rfl (by rw [hws_len]; omega) (by omega)).trans hx1
        cases f with
        | falsum =>
            have hl := congrArg List.length hfb
            have he : (SATCertificate.encodeBody (.falsum : FiniteSearch.Formula m)).length = 2 := rfl
            rw [wordSlice_length hle hr, he] at hl; omega
        | neg _ =>
            have hf0 : ws[0]'(by rw [hws_len]; omega) = false :=
              Option.some.inj ((List.getElem?_eq_getElem (by rw [hws_len]; omega)).symm.trans
                (by dsimp only [ws]; rw [hfb]; rfl))
            rw [hc0] at hf0; exact Bool.noConfusion hf0
        | var _ =>
            have hf1 : ws[1]'(by rw [hws_len]; omega) = true :=
              Option.some.inj ((List.getElem?_eq_getElem (by rw [hws_len]; omega)).symm.trans
                (by dsimp only [ws]; rw [hfb]; rfl))
            rw [hc1] at hf1; exact Bool.noConfusion hf1
        | conj g₁ g₂ =>
            have hg1_ge := SATCertificate.encodeBody_length_ge_two g₁
            have hg2_ge := SATCertificate.encodeBody_length_ge_two g₂
            have hlen_sum : r - l = 2 + (SATCertificate.encodeBody g₁).length + (SATCertificate.encodeBody g₂).length := by
              have hl := congrArg List.length hfb
              simp only [wordSlice_length hle hr, SATCertificate.encodeBody, List.length_append,
                List.length_cons, List.length_nil] at hl
              omega
            let t₀ := (SATCertificate.encodeBody g₁).length - 2
            have ht0_lt : t₀ < r - l - 5 := by omega
            have hk_eq : l + 4 + t₀ = l + 2 + (SATCertificate.encodeBody g₁).length := by omega
            have hsub : wordSlice x (l + 2) r = SATCertificate.encodeBody g₁ ++ SATCertificate.encodeBody g₂ := by
              have hcons := wordSlice_cons (by omega : l < r) hr
              have hcons2 := wordSlice_cons (by omega : l + 1 < r) hr
              rw [hcons, hcons2, hx0, hx1] at hfb
              simpa [SATCertificate.encodeBody, List.append_assoc] using hfb
            have hs1 : wordSlice x (l + 2) (l + 4 + t₀) = SATCertificate.encodeBody g₁ := by
              have hlen1 := wordSlice_length (by omega : l + 2 ≤ l + 4 + t₀) (by omega : l + 4 + t₀ ≤ x.length)
              have hap := wordSlice_append_split (x := x) (by omega : l + 2 ≤ l + 4 + t₀) (by omega : l + 4 + t₀ ≤ r)
              rw [hsub] at hap
              have hlen_prefix : (wordSlice x (l + 2) (l + 4 + t₀)).length = (SATCertificate.encodeBody g₁).length := by
                rw [hlen1]; omega
              exact list_append_eq_left hap hlen_prefix
            have hs2 : wordSlice x (l + 4 + t₀) r = SATCertificate.encodeBody g₂ := by
              have hap := wordSlice_append_split (x := x) (by omega : l + 2 ≤ l + 4 + t₀) (by omega : l + 4 + t₀ ≤ r)
              rw [hsub, hs1] at hap
              exact List.append_cancel_left hap
            have hspec1 := sliceFormulaBool_spec (a := a) (by omega : l + 2 ≤ l + 4 + t₀) (by omega)
              ((sliceFormulaBool_eq_true_iff (a := a) (by omega) (by omega)).mpr ⟨g₁, hs1⟩)
            have hspec2 := sliceFormulaBool_spec (a := a) (by omega : l + 4 + t₀ ≤ r) hr
              ((sliceFormulaBool_eq_true_iff (a := a) (by omega) hr).mpr ⟨g₂, hs2⟩)
            have huniq : ∀ t < r - l - 5,
                (sliceFormulaBool m x a (l + 2) (l + 4 + t)).1 = true →
                (sliceFormulaBool m x a (l + 4 + t) r).1 = true → t = t₀ := by
              intro t ht h1t _
              obtain ⟨g₁', hs1'⟩ := (sliceFormulaBool_eq_true_iff (by omega) (by omega)).mp h1t
              have hap := wordSlice_append_split (x := x) (by omega : l + 2 ≤ l + 4 + t) (by omega : l + 4 + t ≤ r)
              rw [hsub, hs1'] at hap
              have hlen_eq : (SATCertificate.encodeBody g₁').length = (SATCertificate.encodeBody g₁).length :=
                encodeBody_append_eq_length hap
              have hl' := wordSlice_length (by omega : l + 2 ≤ l + 4 + t) (by omega : l + 4 + t ≤ x.length)
              rw [hs1', hlen_eq] at hl'
              omega
            obtain ⟨g₁0, heq10, hv10⟩ := hspec1
            obtain ⟨g₂0, heq20, hv20⟩ := hspec2
            have hg1_inj : g₁0 = g₁ := encodeBody_inj (heq10.symm.trans hs1)
            have hg2_inj : g₂0 = g₂ := encodeBody_inj (heq20.symm.trans hs2)
            rw [hg1_inj] at hv10
            rw [hg2_inj] at hv20
            have hok_true : ok = true := by
              simp only [ok, h6, decide_true, Bool.true_and, List.any_eq_true, List.mem_range,
                Bool.and_eq_true]
              exact ⟨t₀, ht0_lt,
                (sliceFormulaBool_eq_true_iff (by omega) (by omega)).mpr ⟨g₁, hs1⟩,
                (sliceFormulaBool_eq_true_iff (by omega) hr).mpr ⟨g₂, hs2⟩⟩
            have hv_eq : v = (g₁.eval (wordAssignment a) && g₂.eval (wordAssignment a)) := by
              dsimp only [v]
              simp only [h6, decide_true, Bool.true_and]
              apply Bool.eq_iff_iff.mpr
              simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
              constructor
              · rintro ⟨t, ht, ⟨⟨h1t, h2t⟩, h3t⟩, h4t⟩
                obtain rfl := huniq t ht h1t h3t
                rw [hv10] at h2t; rw [hv20] at h4t; exact ⟨h2t, h4t⟩
              · rintro ⟨h1b, h2b⟩
                exact ⟨t₀, ht0_lt,
                  ⟨⟨(sliceFormulaBool_eq_true_iff (by omega) (by omega)).mpr ⟨g₁, hs1⟩,
                    hv10 ▸ h1b⟩,
                   (sliceFormulaBool_eq_true_iff (by omega) hr).mpr ⟨g₂, hs2⟩⟩,
                  hv20 ▸ h2b⟩
            have hsf2 : (sliceFormulaBool m x a l r).2 =
                (g₁.eval (wordAssignment a) && g₂.eval (wordAssignment a)) := by
              rw [hv]; rfl
            rw [Prod.ext_iff]
            exact ⟨hsf.trans hok_true.symm, hsf2.trans hv_eq.symm⟩
    | false =>
        have hok_f : ok = false := by
          cases hok : ok with
          | false => rfl
          | true =>
              exfalso
              simp only [ok, h6, decide_true, Bool.true_and, List.any_eq_true, List.mem_range,
                Bool.and_eq_true] at hok
              obtain ⟨t, ht, h1t, h2t⟩ := hok
              obtain ⟨g₁, hs1⟩ := (sliceFormulaBool_eq_true_iff (by omega) (by omega)).mp h1t
              obtain ⟨g₂, hs2⟩ := (sliceFormulaBool_eq_true_iff (by omega) hr).mp h2t
              have hfull : wordSlice x l r = SATCertificate.encodeBody (.conj g₁ g₂) := by
                rw [wordSlice_cons (by omega : l < r) hr, wordSlice_cons (by omega : l + 1 < r) hr,
                  hx0, hx1, ← wordSlice_append_split (by omega : l + 2 ≤ l + 4 + t) (by omega),
                  hs1, hs2]
                simp [SATCertificate.encodeBody]
              have ht_sf := (sliceFormulaBool_eq_true_iff (a := a) hle hr).mpr ⟨.conj g₁ g₂, hfull⟩
              rw [ht_sf] at hsf; exact Bool.noConfusion hsf
        have hv_f : v = false := by
          cases hv' : v with
          | false => rfl
          | true =>
              exfalso
              simp only [v, h6, decide_true, Bool.true_and, List.any_eq_true, List.mem_range,
                Bool.and_eq_true] at hv'
              obtain ⟨t, ht, ⟨⟨h1t, _⟩, h3t⟩, _⟩ := hv'
              have hok' : ok = true := by
                simp only [ok, h6, decide_true, Bool.true_and, List.any_eq_true, List.mem_range,
                  Bool.and_eq_true]
                exact ⟨t, ht, h1t, h3t⟩
              rw [hok'] at hok_f; exact Bool.noConfusion hok_f
        have hsf2 : (sliceFormulaBool m x a l r).2 = false := by
          dsimp only [sliceFormulaBool] at hsf ⊢
          cases hd : SATCertificate.decodeBody m (r - l) (wordSlice x l r) with
          | none => rfl
          | some pr =>
              rcases pr with ⟨g, rest⟩
              cases rest with
              | nil => rw [hd] at hsf; exact Bool.noConfusion hsf
              | cons _ _ => rfl
        rw [Prod.ext_iff]
        exact ⟨hsf.trans hok_f.symm, hsf2.trans hv_f.symm⟩
  · have hok_f : ok = false := by simp only [ok, decide_eq_false h6, Bool.false_and]
    have hv_f : v = false := by simp only [v, decide_eq_false h6, Bool.false_and]
    rw [hok_f, hv_f]
    cases hsf : (sliceFormulaBool m x a l r).1 with
    | true =>
        exfalso
        obtain ⟨f, hfb⟩ := (sliceFormulaBool_eq_true_iff hle hr).mp hsf
        let ws := wordSlice x l r
        have hws_len : ws.length = r - l := wordSlice_length hle hr
        have hc0 : ws[0]'(by rw [hws_len]; omega) = true :=
          (wordSlice_getElem (x := x) (ws := ws) rfl (by rw [hws_len]; omega) (by omega)).trans hx0
        have hc1 : ws[1]'(by rw [hws_len]; omega) = false :=
          (wordSlice_getElem (x := x) (ws := ws) rfl (by rw [hws_len]; omega) (by omega)).trans hx1
        cases f with
        | falsum =>
            have hl := congrArg List.length hfb
            have he : (SATCertificate.encodeBody (.falsum : FiniteSearch.Formula m)).length = 2 := rfl
            rw [wordSlice_length hle hr, he] at hl; omega
        | neg _ =>
            have hf0 : ws[0]'(by rw [hws_len]; omega) = false :=
              Option.some.inj ((List.getElem?_eq_getElem (by rw [hws_len]; omega)).symm.trans
                (by dsimp only [ws]; rw [hfb]; rfl))
            rw [hc0] at hf0; exact Bool.noConfusion hf0
        | var _ =>
            have hf1 : ws[1]'(by rw [hws_len]; omega) = true :=
              Option.some.inj ((List.getElem?_eq_getElem (by rw [hws_len]; omega)).symm.trans
                (by dsimp only [ws]; rw [hfb]; rfl))
            rw [hc1] at hf1; exact Bool.noConfusion hf1
        | conj g₁ g₂ =>
            have h1 := SATCertificate.encodeBody_length_ge_two g₁
            have h2 := SATCertificate.encodeBody_length_ge_two g₂
            have hl := congrArg List.length hfb
            simp only [wordSlice_length hle hr, SATCertificate.encodeBody, List.length_append,
              List.length_cons, List.length_nil] at hl
            omega
    | false =>
        have hsf2 : (sliceFormulaBool m x a l r).2 = false := by
          dsimp only [sliceFormulaBool] at hsf ⊢
          cases hd : SATCertificate.decodeBody m (r - l) (wordSlice x l r) with
          | none => rfl
          | some pr =>
              rcases pr with ⟨g, rest⟩
              cases rest with
              | nil => rw [hd] at hsf; exact Bool.noConfusion hsf
              | cons _ _ => rfl
        rw [Prod.ext_iff]; exact ⟨hsf, hsf2⟩

private theorem list_drop_append_length {α : Type*} (as bs : List α) :
    (as ++ bs).drop as.length = bs := by
  induction as with
  | nil => simp
  | cons _ _ ih => simp [ih]

private theorem parseUnary_eq_some_iff {x : Word} {m : Nat} {tail : Word} :
    SATCertificate.parseUnary x = some (m, tail) ↔ x = SATCertificate.unary m ++ tail :=
  ⟨SATCertificate.parseUnary_sound, fun h => h ▸ SATCertificate.parseUnary_append m tail⟩

private theorem header_eq_unary {x : Word} {n m : Nat} (hx : x.length = n) (hm : m < n) :
    ((List.range m).all (fun i => x.getD i false) && !(x.getD m true)) = true ↔
      ∃ tail : Word, SATCertificate.parseUnary x = some (m, tail) ∧ tail = x.drop (m + 1) := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨hall, hmF⟩
    refine ⟨x.drop (m + 1), ?_, rfl⟩
    have hx_eq : x = SATCertificate.unary m ++ x.drop (m + 1) := by
      refine List.ext_getElem (by
        rw [List.length_append, SATCertificate.unary_length, List.length_drop]; omega)
        fun j hj1 hj2 => ?_
      by_cases hjm : j < m
      · have hg := hall j hjm
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hg
        rw [List.getElem_append_left (by rw [SATCertificate.unary_length]; omega)]
        let um := SATCertificate.unary m
        have hget : um[j]? = some true := by dsimp only [um]; exact unary_getElem?_lt hjm
        have hrep : um[j]'(by dsimp only [um]; rw [SATCertificate.unary_length]; omega) = true :=
          Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hget)
        exact hg.trans hrep.symm
      · by_cases hjeq : j = m
        · subst hjeq
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hmF
          rw [List.getElem_append_left (by rw [SATCertificate.unary_length]; omega)]
          let um := SATCertificate.unary j
          have hget : um[j]? = some false := by dsimp only [um]; exact unary_getElem?_eq j
          have hrep : um[j]'(by dsimp only [um]; rw [SATCertificate.unary_length]; omega) = false :=
            Option.some.inj ((List.getElem?_eq_getElem _).symm.trans hget)
          exact hmF.trans hrep.symm
        · have hgt : m + 1 ≤ j := by omega
          let full := SATCertificate.unary m ++ x.drop (m + 1)
          let dx := x.drop (m + 1)
          have hget : full[j]? = dx[j - (m + 1)]? := by
            dsimp only [full, dx]
            rw [List.getElem?_append_right (by rw [SATCertificate.unary_length]; exact hgt),
              SATCertificate.unary_length]
          dsimp only [full, dx] at hget
          rw [List.getElem?_drop, Nat.add_sub_cancel' hgt] at hget
          have hres : full[j]? = some (x[j]'hj1) := by
            dsimp only [full]
            rw [hget, List.getElem?_eq_getElem hj1]
          exact (Option.some.inj ((List.getElem?_eq_getElem hj2).symm.trans hres)).symm
    exact parseUnary_eq_some_iff.mpr hx_eq
  · rintro ⟨tail, hp, rfl⟩
    have hx_eq := SATCertificate.parseUnary_sound hp
    refine ⟨fun i hi => ?_, ?_⟩
    · let full := SATCertificate.unary m ++ x.drop (m + 1)
      have hget : full[i]? = some true := by
        dsimp only [full]
        rw [List.getElem?_append_left (by rw [SATCertificate.unary_length]; omega)]
        exact unary_getElem?_lt hi
      dsimp only [full] at hget
      rw [← hx_eq] at hget
      rw [List.getD_eq_getElem?_getD, hget]; rfl
    · let full := SATCertificate.unary m ++ x.drop (m + 1)
      have hget : full[m]? = some false := by
        dsimp only [full]
        rw [List.getElem?_append_left (by rw [SATCertificate.unary_length]; exact Nat.lt_succ_self m)]
        exact unary_getElem?_eq m
      dsimp only [full] at hget
      rw [← hx_eq] at hget
      rw [List.getD_eq_getElem?_getD, hget]; rfl

private def satVerifSliceSpec (n : Nat) (x a : Word) : Bool :=
  (List.range n).any fun m =>
    (List.range m).all (fun i => x.getD i false) && !(x.getD m true) &&
      (sliceFormulaBool m x a (m + 1) n).1 && (sliceFormulaBool m x a (m + 1) n).2

private theorem satWordVerifier_eq_satVerifSliceSpec (n : Nat) (x a : Word)
    (hx : x.length = n) :
    satWordVerifier x a = satVerifSliceSpec n x a := by
  apply Bool.eq_iff_iff.mpr
  dsimp only [satWordVerifier, satVerifSliceSpec]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · intro h
    cases hd : SATCertificate.decodeFormula x with
    | none => rw [hd] at h; exact Bool.noConfusion h
    | some nf =>
        rcases nf with ⟨m, f⟩
        rw [hd] at h
        dsimp only at h
        have hx_eq := SATCertificate.decodeFormula_sound hd
        have hf2 := SATCertificate.encodeBody_length_ge_two f
        have hm_lt : m < n := by
          have hl := congrArg List.length hx_eq
          rw [hx, SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length] at hl
          omega
        have hdrop : wordSlice x (m + 1) n = SATCertificate.encodeBody f := by
          dsimp only [wordSlice]
          rw [List.take_of_length_le (by rw [List.length_drop, hx]), hx_eq,
            SATCertificate.encodeFormula, ← SATCertificate.unary_length m,
            list_drop_append_length (SATCertificate.unary m) (SATCertificate.encodeBody f)]
        have hsf := (sliceFormulaBool_eq_true_iff (a := a) (by omega) (by rw [hx])).mpr ⟨f, hdrop⟩
        obtain ⟨f', hf', hval⟩ := sliceFormulaBool_spec (a := a) (by omega) (by rw [hx]) hsf
        have hfin : f' = f := encodeBody_inj (hf'.symm.trans hdrop)
        have hwa : (fun i : Fin m => a.getD i.val false) = wordAssignment a := by
          funext i
          dsimp only [wordAssignment, OracleCircuit.lookup]
          rw [List.getD_eq_getElem?_getD]
        have h12 : ((List.range m).all (fun i => x.getD i false) && !(x.getD m true)) = true := by
          have hhd := (header_eq_unary hx hm_lt).mpr ⟨SATCertificate.encodeBody f,
            parseUnary_eq_some_iff.mpr hx_eq, by
              rw [hx_eq, SATCertificate.encodeFormula, ← SATCertificate.unary_length m,
                list_drop_append_length (SATCertificate.unary m) (SATCertificate.encodeBody f)]⟩
          exact hhd
        refine ⟨m, hm_lt, ⟨⟨Eq.mp (Bool.and_eq_true _ _) h12, hsf⟩, ?_⟩⟩
        rw [hval, hfin, ← hwa]; exact h
  · rintro ⟨m, hm_lt, ⟨⟨hhdr, hsf1⟩, hsf2⟩⟩
    have hhdr' : ((List.range m).all (fun i => x.getD i false) && !(x.getD m true)) = true := by
      rw [Bool.and_eq_true]; exact hhdr
    obtain ⟨tail, hp, htail⟩ := (header_eq_unary hx hm_lt).mp hhdr'
    have hws : wordSlice x (m + 1) n = x.drop (m + 1) := by
      dsimp only [wordSlice]; exact List.take_of_length_le (by rw [List.length_drop, hx])
    obtain ⟨f, hfb, hval⟩ := sliceFormulaBool_spec (a := a) (by omega) (by rw [hx]) hsf1
    have hx_eq : x = SATCertificate.encodeFormula f := by
      have h1 := SATCertificate.parseUnary_sound hp
      rw [htail, ← hws, hfb] at h1
      exact h1
    have hd : SATCertificate.decodeFormula x = some ⟨m, f⟩ := by
      rw [hx_eq, SATCertificate.decodeFormula_encodeFormula]
    rw [hd]
    dsimp only
    have hwa : (fun i : Fin m => a.getD i.val false) = wordAssignment a := by
      funext i; dsimp only [wordAssignment, OracleCircuit.lookup]; rw [List.getD_eq_getElem?_getD]
    rw [hwa, ← hval]; exact hsf2

private def satBodyCellExprs (n ma m l len : Nat) (tbl : Nat → Nat → Nat × Nat) : WExpr × WExpr :=
  if len < 2 then (.const false, .const false)
  else if len = 2 then
    if l + 2 ≤ n then (.and (.neg (.input l)) (.neg (.input (l + 1))), .const false)
    else (.const false, .const false)
  else if l + len ≤ n then
    let r := l + len
    let eNegValid := WExpr.and (.and (.neg (.input l)) (.input (l + 1))) (.wire (tbl (l + 2) r).1)
    let eNegVal := WExpr.and eNegValid (.neg (.wire (tbl (l + 2) r).2))
    let varPrefix := wAndList (.input l :: .input (l + 1) :: .input (l + 2) ::
      ((List.range (len - 4)).map (fun t => .input (l + 3 + t)) ++ [.neg (.input (r - 1))]))
    let eVarValid := if 4 ≤ len ∧ len - 4 < m then varPrefix else .const false
    let eVarVal :=
      if 4 ≤ len ∧ len - 4 < m ∧ len - 4 < ma then WExpr.and varPrefix (.input (n + (len - 4)))
      else .const false
    let eConjTag := WExpr.and (.input l) (.neg (.input (l + 1)))
    let eConjValid :=
      if 6 ≤ len then
        WExpr.and eConjTag (wOrList ((List.range (len - 5)).map fun t =>
          .and (.wire (tbl (l + 2) (l + 4 + t)).1) (.wire (tbl (l + 4 + t) r).1)))
      else .const false
    let eConjVal :=
      if 6 ≤ len then
        WExpr.and eConjTag (wOrList ((List.range (len - 5)).map fun t =>
          wAndList [.wire (tbl (l + 2) (l + 4 + t)).1, .wire (tbl (l + 2) (l + 4 + t)).2,
            .wire (tbl (l + 4 + t) r).1, .wire (tbl (l + 4 + t) r).2]))
      else .const false
    (.or eNegValid (.or eVarValid eConjValid), .or eNegVal (.or eVarVal eConjVal))
  else (.const false, .const false)

private theorem satBodyCellExprs_spec (n ma m l len : Nat) (tbl : Nat → Nat → Nat × Nat)
    (W : Nat) (_hm : m < n) (htbl_lt : ∀ l' r', (tbl l' r').1 < W ∧ (tbl l' r').2 < W) :
    let p := satBodyCellExprs n ma m l len tbl
    p.1.wf (n + ma) W ∧ p.2.wf (n + ma) W ∧
    p.1.cost ≤ 12 * (n + 1) + 25 ∧ p.2.cost ≤ 16 * (n + 1) + 35 ∧
    (l + len ≤ n → ∀ (x a vals : Word), x.length = n → a.length = ma →
      (∀ l' r', r' - l' < len → l' ≤ r' → r' ≤ n →
        (OracleCircuit.lookup vals (tbl l' r').1, OracleCircuit.lookup vals (tbl l' r').2) =
          sliceFormulaBool m x a l' r') →
      (p.1.eval (x ++ a) vals, p.2.eval (x ++ a) vals) = sliceFormulaBool m x a l (l + len)) := by
  intro p
  by_cases h2lt : len < 2
  · have hp : p = (.const false, .const false) := by simp only [p, satBodyCellExprs, h2lt, ↓reduceIte]
    rw [hp]
    refine ⟨trivial, trivial, by simp [WExpr.cost], by simp [WExpr.cost], fun hln x a vals hx _ _ => ?_⟩
    exact (sliceFormulaBool_lt_two (Nat.le_add_right l len) (hx ▸ hln) (by omega)).symm
  · by_cases h2 : len = 2
    · subst h2
      by_cases hln : l + 2 ≤ n
      · have hp : p = (.and (.neg (.input l)) (.neg (.input (l + 1))), .const false) := by
          simp only [p, satBodyCellExprs, h2lt, hln, ↓reduceIte]
        rw [hp]
        refine ⟨by dsimp only [WExpr.wf]; exact ⟨by omega, by omega⟩, trivial,
          by simp [WExpr.cost], by simp [WExpr.cost], fun _ x a vals hx _ _ => ?_⟩
        rw [sliceFormulaBool_two (hx ▸ hln) (by omega)]
        simp only [WExpr.eval, OracleCircuit.lookup, List.getElem?_append_left (by omega : l < x.length),
          List.getElem?_append_left (by omega : l + 1 < x.length), List.getElem?_eq_getElem (by omega : l < x.length),
          List.getElem?_eq_getElem (by omega : l + 1 < x.length), Option.getD_some]
      · have hp : p = (.const false, .const false) := by
          simp only [p, satBodyCellExprs, h2lt, hln, ↓reduceIte]
        rw [hp]
        exact ⟨trivial, trivial, by simp [WExpr.cost], by simp [WExpr.cost], fun h => absurd h hln⟩
    · have h3 : 3 ≤ len := by omega
      by_cases hln : l + len ≤ n
      · let r := l + len
        let eNegValid := WExpr.and (.and (.neg (.input l)) (.input (l + 1))) (.wire (tbl (l + 2) r).1)
        let eNegVal := WExpr.and eNegValid (.neg (.wire (tbl (l + 2) r).2))
        have hNeg_wf : eNegValid.wf (n + ma) W ∧ eNegVal.wf (n + ma) W := by
          dsimp only [eNegValid, eNegVal, WExpr.wf]
          exact ⟨⟨⟨by omega, by omega⟩, (htbl_lt _ _).1⟩, ⟨⟨⟨by omega, by omega⟩, (htbl_lt _ _).1⟩, (htbl_lt _ _).2⟩⟩
        have hNeg_cost : eNegValid.cost ≤ 5 ∧ eNegVal.cost ≤ 7 := by
          dsimp only [eNegValid, eNegVal, WExpr.cost]; omega
        let varEs : List WExpr := .input l :: .input (l + 1) :: .input (l + 2) ::
          ((List.range (len - 4)).map (fun t => .input (l + 3 + t)) ++ [.neg (.input (r - 1))])
        have hVar_spec := wAndList_spec varEs (n + ma) W 2
          (fun e he => by
            simp only [varEs, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | ⟨t, ht, rfl⟩ | rfl <;> change _ < n + ma <;> omega)
          (fun e he => by
            simp only [varEs, List.mem_cons, List.mem_append, List.mem_map, List.mem_range, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | ⟨_, _, rfl⟩ | rfl <;> (dsimp only [WExpr.cost]; decide))
        have hVar_wf1 : (if 4 ≤ len ∧ len - 4 < m then wAndList varEs else .const false).wf (n + ma) W := by
          split_ifs; exact hVar_spec.1; trivial
        have hVar_wf2 : (if 4 ≤ len ∧ len - 4 < m ∧ len - 4 < ma then WExpr.and (wAndList varEs) (.input (n + (len - 4))) else .const false).wf (n + ma) W := by
          split_ifs with hva; exact ⟨hVar_spec.1, by change _ < n + ma; omega⟩; trivial
        have hVar_cost1 : (if 4 ≤ len ∧ len - 4 < m then wAndList varEs else .const false).cost ≤ 3 * (n + 1) + 1 := by
          split_ifs with hv
          · have hVar_len : varEs.length = len := by simp only [varEs, List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range]; omega
            have hc := hVar_spec.2.1; rw [hVar_len] at hc; omega
          · simp only [WExpr.cost]; omega
        have hVar_cost2 : (if 4 ≤ len ∧ len - 4 < m ∧ len - 4 < ma then WExpr.and (wAndList varEs) (.input (n + (len - 4))) else .const false).cost ≤ 3 * (n + 1) + 3 := by
          split_ifs with hva
          · have hVar_len : varEs.length = len := by simp only [varEs, List.length_cons, List.length_nil, List.length_append, List.length_map, List.length_range]; omega
            have hc := hVar_spec.2.1; rw [hVar_len] at hc; dsimp only [WExpr.cost]; omega
          · simp only [WExpr.cost]; omega
        let conjEs1 : List WExpr := (List.range (len - 5)).map fun t =>
          .and (.wire (tbl (l + 2) (l + 4 + t)).1) (.wire (tbl (l + 4 + t) r).1)
        have hC1_spec := wOrList_spec conjEs1 (n + ma) W 1
          (fun e he => by
            simp only [conjEs1, List.mem_map, List.mem_range] at he
            obtain ⟨t, _, rfl⟩ := he; exact ⟨(htbl_lt _ _).1, (htbl_lt _ _).1⟩)
          (fun e he => by
            simp only [conjEs1, List.mem_map, List.mem_range] at he
            obtain ⟨_, _, rfl⟩ := he; dsimp only [WExpr.cost]; decide)
        let conjEs2 : List WExpr := (List.range (len - 5)).map fun t =>
          wAndList [.wire (tbl (l + 2) (l + 4 + t)).1, .wire (tbl (l + 2) (l + 4 + t)).2,
            .wire (tbl (l + 4 + t) r).1, .wire (tbl (l + 4 + t) r).2]
        have hC2_spec := wOrList_spec conjEs2 (n + ma) W 3
          (fun e he => by
            simp only [conjEs2, List.mem_map, List.mem_range] at he
            obtain ⟨t, _, rfl⟩ := he
            exact ⟨(htbl_lt _ _).1, ⟨(htbl_lt _ _).2, ⟨(htbl_lt _ _).1, (htbl_lt _ _).2⟩⟩⟩)
          (fun e he => by
            simp only [conjEs2, List.mem_map, List.mem_range] at he
            obtain ⟨_, _, rfl⟩ := he; dsimp only [wAndList, WExpr.cost]; decide)
        have hC_wf : (if 6 ≤ len then WExpr.and (.and (.input l) (.neg (.input (l + 1)))) (wOrList conjEs1) else .const false).wf (n + ma) W ∧
            (if 6 ≤ len then WExpr.and (.and (.input l) (.neg (.input (l + 1)))) (wOrList conjEs2) else .const false).wf (n + ma) W := by
          split_ifs with hc
          · dsimp only [WExpr.wf]; exact ⟨⟨⟨by omega, by omega⟩, hC1_spec.1⟩, ⟨⟨by omega, by omega⟩, hC2_spec.1⟩⟩
          · exact ⟨trivial, trivial⟩
        have hC_cost : (if 6 ≤ len then WExpr.and (.and (.input l) (.neg (.input (l + 1)))) (wOrList conjEs1) else .const false).cost ≤ 5 * (n + 1) + 6 ∧
            (if 6 ≤ len then WExpr.and (.and (.input l) (.neg (.input (l + 1)))) (wOrList conjEs2) else .const false).cost ≤ 7 * (n + 1) + 6 := by
          split_ifs with hc
          · simp only [WExpr.cost]
            have hc1 := hC1_spec.2.1; have hc2 := hC2_spec.2.1
            have hl1 : conjEs1.length ≤ n + 1 := by simp only [conjEs1, List.length_map, List.length_range]; omega
            have hl2 : conjEs2.length ≤ n + 1 := by simp only [conjEs2, List.length_map, List.length_range]; omega
            clear * - hc1 hc2 hl1 hl2; exact ⟨by omega, by omega⟩
          · simp only [WExpr.cost]; exact ⟨by omega, by omega⟩
        have hp_eq : p = (.or eNegValid (.or (if 4 ≤ len ∧ len - 4 < m then wAndList varEs else .const false)
              (if 6 ≤ len then WExpr.and (.and (.input l) (.neg (.input (l + 1)))) (wOrList conjEs1) else .const false)),
            .or eNegVal (.or (if 4 ≤ len ∧ len - 4 < m ∧ len - 4 < ma then WExpr.and (wAndList varEs) (.input (n + (len - 4))) else .const false)
              (if 6 ≤ len then WExpr.and (.and (.input l) (.neg (.input (l + 1)))) (wOrList conjEs2) else .const false))) := by
          dsimp only [p, satBodyCellExprs, eNegValid, eNegVal, varEs, conjEs1, conjEs2, r]
          simp only [h2lt, h2, hln, ↓reduceIte]
        rw [hp_eq]
        obtain ⟨hnc1, hnc2⟩ := hNeg_cost
        obtain ⟨hcc1, hcc2⟩ := hC_cost
        refine ⟨⟨hNeg_wf.1, ⟨hVar_wf1, hC_wf.1⟩⟩, ⟨hNeg_wf.2, ⟨hVar_wf2, hC_wf.2⟩⟩,
          by simp only [WExpr.cost]; omega, by simp only [WExpr.cost]; omega,
          fun _ x a vals hx hma hprev => ?_⟩
        have hlx : l < x.length := by omega
        have hl1x : l + 1 < x.length := by omega
        have hrx : r ≤ x.length := by omega
        have hlkp0 : OracleCircuit.lookup (x ++ a) l = x[l] := by
          simp only [OracleCircuit.lookup, List.getElem?_append_left hlx, List.getElem?_eq_getElem hlx, Option.getD_some]
        have hlkp1 : OracleCircuit.lookup (x ++ a) (l + 1) = x[l + 1] := by
          simp only [OracleCircuit.lookup, List.getElem?_append_left hl1x, List.getElem?_eq_getElem hl1x, Option.getD_some]
        have hneg_ev : (eNegValid.eval (x ++ a) vals, eNegVal.eval (x ++ a) vals) =
            if !x[l] && x[l + 1] then
              ((sliceFormulaBool m x a (l + 2) r).1, (sliceFormulaBool m x a (l + 2) r).1 && !(sliceFormulaBool m x a (l + 2) r).2)
            else (false, false) := by
          have hp := hprev (l + 2) r (by omega) (by omega) hln
          simp only [eNegValid, eNegVal, WExpr.eval, hlkp0, hlkp1]
          rw [Prod.ext_iff] at hp
          dsimp only at hp
          rw [hp.1, hp.2]
          cases x[l] <;> cases x[l + 1] <;> simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have h1_all : (wAndList varEs).eval (x ++ a) vals =
            (x[l] && x[l + 1] && x[l + 2]'(by omega) &&
              ((List.range (len - 4)).all fun t => x.getD (l + 3 + t) false) && !(x[r - 1]'(by omega))) := by
          rw [hVar_spec.2.2 (x ++ a) vals]
          simp only [varEs, List.all_cons, List.all_append, List.all_map, List.all_nil, Bool.and_true,
            WExpr.eval, hlkp0, hlkp1, Function.comp_def]
          have h2' : OracleCircuit.lookup (x ++ a) (l + 2) = x[l + 2]'(by omega) := by
            simp only [OracleCircuit.lookup, List.getElem?_append_left (by omega : l + 2 < x.length),
              List.getElem?_eq_getElem (by omega : l + 2 < x.length), Option.getD_some]
          have hlast : OracleCircuit.lookup (x ++ a) (r - 1) = x[r - 1]'(by omega) := by
            simp only [OracleCircuit.lookup, List.getElem?_append_left (by omega : r - 1 < x.length),
              List.getElem?_eq_getElem (by omega : r - 1 < x.length), Option.getD_some]
          have hmid : (List.range (len - 4)).all (fun t => OracleCircuit.lookup (x ++ a) (l + 3 + t)) =
              (List.range (len - 4)).all (fun t => x.getD (l + 3 + t) false) := by
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, List.mem_range]
            constructor <;> intro ha_t t ht
            · have ht_lt : l + 3 + t < x.length := by omega
              have := ha_t t ht
              simpa only [OracleCircuit.lookup, List.getElem?_append_left ht_lt,
                List.getD_eq_getElem?_getD] using this
            · have ht_lt : l + 3 + t < x.length := by omega
              have := ha_t t ht
              simpa only [OracleCircuit.lookup, List.getElem?_append_left ht_lt,
                List.getD_eq_getElem?_getD] using this
          rw [h2', hlast, hmid]
          cases x[l] <;> cases x[l + 1] <;> cases x[l + 2]'(by omega) <;> simp only [Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false]
        have hvar1_ev : (if 4 ≤ len ∧ len - 4 < m then wAndList varEs else .const false).eval (x ++ a) vals =
            if x[l] && x[l + 1] then
              decide (4 ≤ len ∧ len - 4 < m) && x[l + 2]'(by omega) &&
                ((List.range (len - 4)).all fun t => x.getD (l + 3 + t) false) && !(x[r - 1]'(by omega))
            else false := by
          by_cases hv : 4 ≤ len ∧ len - 4 < m
          · rw [ite_eq_left_iff.mpr (fun h => absurd hv h), h1_all, decide_eq_true hv]
            cases x[l] <;> cases x[l + 1] <;> simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hv)]; dsimp only [WExpr.eval]; rw [decide_eq_false hv]
            cases x[l] <;> cases x[l + 1] <;> simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have ha_lkp : OracleCircuit.lookup (x ++ a) (n + (len - 4)) = a.getD (len - 4) false := by
          simp only [OracleCircuit.lookup, List.getElem?_append_right (by omega : x.length ≤ n + (len - 4)),
            hx, Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD]
        have hvar2_ev : (if 4 ≤ len ∧ len - 4 < m ∧ len - 4 < ma then WExpr.and (wAndList varEs) (.input (n + (len - 4))) else .const false).eval (x ++ a) vals =
            if x[l] && x[l + 1] then
              (decide (4 ≤ len ∧ len - 4 < m) && x[l + 2]'(by omega) &&
                ((List.range (len - 4)).all fun t => x.getD (l + 3 + t) false) && !(x[r - 1]'(by omega))) &&
                a.getD (len - 4) false
            else false := by
          by_cases hva : 4 ≤ len ∧ len - 4 < m ∧ len - 4 < ma
          · rw [ite_eq_left_iff.mpr (fun h => absurd hva h)]; dsimp only [WExpr.eval]; rw [h1_all, ha_lkp, decide_eq_true ⟨hva.1, hva.2.1⟩]
            cases x[l] <;> cases x[l + 1] <;> simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hva)]; dsimp only [WExpr.eval]
            by_cases hv : 4 ≤ len ∧ len - 4 < m
            · have ha_f : a.getD (len - 4) false = false := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
              rw [ha_f]
              cases x[l] <;> cases x[l + 1] <;> simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            · rw [decide_eq_false hv]
              cases x[l] <;> cases x[l + 1] <;> simp only [Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        have hvar_ev : ((if 4 ≤ len ∧ len - 4 < m then wAndList varEs else .const false).eval (x ++ a) vals,
            (if 4 ≤ len ∧ len - 4 < m ∧ len - 4 < ma then WExpr.and (wAndList varEs) (.input (n + (len - 4))) else .const false).eval (x ++ a) vals) =
            if x[l] && x[l + 1] then
              let ok := decide (4 ≤ len ∧ len - 4 < m) && x[l + 2]'(by omega) &&
                ((List.range (len - 4)).all fun t => x.getD (l + 3 + t) false) && !(x[r - 1]'(by omega))
              (ok, ok && a.getD (len - 4) false)
            else (false, false) := by
          cases h01 : x[l] && x[l + 1] <;> simp only [h01, ↓reduceIte, Bool.false_eq_true] at hvar1_ev hvar2_ev ⊢ <;>
            exact Prod.ext hvar1_ev hvar2_ev
        have hconj_ev : ((if 6 ≤ len then WExpr.and (.and (.input l) (.neg (.input (l + 1)))) (wOrList conjEs1) else .const false).eval (x ++ a) vals,
            (if 6 ≤ len then WExpr.and (.and (.input l) (.neg (.input (l + 1)))) (wOrList conjEs2) else .const false).eval (x ++ a) vals) =
            if x[l] && !x[l + 1] then
              (decide (6 ≤ len) && (List.range (len - 5)).any fun t =>
                  (sliceFormulaBool m x a (l + 2) (l + 4 + t)).1 && (sliceFormulaBool m x a (l + 4 + t) r).1,
               decide (6 ≤ len) && (List.range (len - 5)).any fun t =>
                  (sliceFormulaBool m x a (l + 2) (l + 4 + t)).1 && (sliceFormulaBool m x a (l + 2) (l + 4 + t)).2 &&
                  (sliceFormulaBool m x a (l + 4 + t) r).1 && (sliceFormulaBool m x a (l + 4 + t) r).2)
            else (false, false) := by
          by_cases hc : 6 ≤ len
          · simp only [hc, ↓reduceIte, WExpr.eval, hlkp0, hlkp1, decide_true, Bool.true_and]
            rw [hC1_spec.2.2 (x ++ a) vals, hC2_spec.2.2 (x ++ a) vals]
            have ha1 : conjEs1.any (·.eval (x ++ a) vals) =
                (List.range (len - 5)).any fun t =>
                  (sliceFormulaBool m x a (l + 2) (l + 4 + t)).1 && (sliceFormulaBool m x a (l + 4 + t) r).1 := by
              apply Bool.eq_iff_iff.mpr
              simp only [conjEs1, List.any_map, List.any_eq_true, List.mem_range, Function.comp_def,
                WExpr.eval, Bool.and_eq_true]
              constructor <;> rintro ⟨t, ht, h1, h2⟩ <;>
                have hp1 := Prod.ext_iff.mp (hprev (l + 2) (l + 4 + t) (by omega) (by omega) (by omega)) <;>
                have hp2 := Prod.ext_iff.mp (hprev (l + 4 + t) r (by omega) (by omega) hln) <;>
                dsimp only at hp1 hp2
              · exact ⟨t, ht, hp1.1 ▸ h1, hp2.1 ▸ h2⟩
              · exact ⟨t, ht, hp1.1.symm ▸ h1, hp2.1.symm ▸ h2⟩
            have ha2 : conjEs2.any (·.eval (x ++ a) vals) =
                (List.range (len - 5)).any fun t =>
                  (sliceFormulaBool m x a (l + 2) (l + 4 + t)).1 && (sliceFormulaBool m x a (l + 2) (l + 4 + t)).2 &&
                  (sliceFormulaBool m x a (l + 4 + t) r).1 && (sliceFormulaBool m x a (l + 4 + t) r).2 := by
              apply Bool.eq_iff_iff.mpr
              simp only [conjEs2, List.any_map, List.any_eq_true, List.mem_range, Function.comp_def,
                wAndList, WExpr.eval, Bool.and_eq_true]
              constructor <;> rintro ⟨t, ht, h⟩ <;>
                have hp1 := Prod.ext_iff.mp (hprev (l + 2) (l + 4 + t) (by omega) (by omega) (by omega)) <;>
                have hp2 := Prod.ext_iff.mp (hprev (l + 4 + t) r (by omega) (by omega) hln) <;>
                dsimp only at hp1 hp2
              · refine ⟨t, ht, ⟨⟨⟨hp1.1 ▸ h.1, hp1.2 ▸ h.2.1⟩, hp2.1 ▸ h.2.2.1⟩, hp2.2 ▸ h.2.2.2⟩⟩
              · refine ⟨t, ht, ⟨hp1.1.symm ▸ h.1.1.1, hp1.2.symm ▸ h.1.1.2, hp2.1.symm ▸ h.1.2, hp2.2.symm ▸ h.2⟩⟩
            rw [ha1, ha2]
            cases x[l] <;> cases x[l + 1] <;> simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          · simp only [hc, ↓reduceIte, WExpr.eval, decide_false, Bool.false_and]
            cases x[l] <;> cases x[l + 1] <;> simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        dsimp only [WExpr.eval]
        have hlen_sub : l + len - l = len := Nat.add_sub_cancel_left l len
        have hr_sub : r - l = len := by dsimp only [r]; omega
        have hn1 := congrArg Prod.fst hneg_ev; have hn2 := congrArg Prod.snd hneg_ev
        have hv1 := congrArg Prod.fst hvar_ev; have hv2 := congrArg Prod.snd hvar_ev
        have hc1 := congrArg Prod.fst hconj_ev; have hc2 := congrArg Prod.snd hconj_ev
        dsimp only at hn1 hn2 hv1 hv2 hc1 hc2
        rw [hn1, hn2, hv1, hv2, hc1, hc2]
        cases hx0 : x[l] with
        | false =>
            cases hx1 : x[l + 1] with
            | false =>
                rw [sliceFormulaBool_ge_three_false_false hrx (by rw [hlen_sub]; exact h3) hx0 hx1]
                simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
            | true =>
                rw [sliceFormulaBool_ge_three_neg hrx (by rw [hlen_sub]; exact h3) hx0 hx1]
                simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        | true =>
            cases hx1 : x[l + 1] with
            | false =>
                rw [sliceFormulaBool_ge_three_conj hrx (by rw [hlen_sub]; exact h3) hx0 hx1]
                simp only [hr_sub, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
            | true =>
                rw [sliceFormulaBool_ge_three_var hrx (by rw [hlen_sub]; exact h3) hx0 hx1]
                simp only [hr_sub, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
      · have hp : p = (.const false, .const false) := by
          simp only [p, satBodyCellExprs, h2lt, h2, hln, ↓reduceIte]
        rw [hp]
        exact ⟨trivial, trivial, by simp [WExpr.cost], by simp [WExpr.cost], fun h => absurd h hln⟩

private def TableInv (n _ma m : Nat) (x a : Word) (maxLen : Nat)
    (gs : List OracleCircuit.Gate) (tbl : Nat → Nat → Nat × Nat) : Prop :=
  ∀ l' r', l' ≤ r' → r' ≤ n → r' - l' < maxLen →
    (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) gs []) (tbl l' r').1,
     OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) gs []) (tbl l' r').2) =
      sliceFormulaBool m x a l' r'

attribute [local irreducible] satBodyCellExprs

private def satEmitCell (n ma m l len : Nat)
    (st : List OracleCircuit.Gate × (Nat → Nat → Nat × Nat)) :
    List OracleCircuit.Gate × (Nat → Nat → Nat × Nat) :=
  let p := satBodyCellExprs n ma m l len st.2
  let r1 := emitWExpr st.1 p.1
  let r2 := emitWExpr r1.1 p.2
  let tbl' := fun l' r' => if l' = l ∧ r' = l + len then (r1.2, r2.2) else st.2 l' r'
  (r2.1, tbl')

private theorem satEmitCell_spec (n ma m l len : Nat) (hm : m < n)
    (st : List OracleCircuit.Gate × (Nat → Nat → Nat × Nat))
    (hwf : PureGatesWF (n + ma) st.1)
    (htbl : ∀ l' r', (st.2 l' r').1 < st.1.length ∧ (st.2 l' r').2 < st.1.length) :
    let st' := satEmitCell n ma m l len st
    PureGatesWF (n + ma) st'.1 ∧
    (∃ suf, st'.1 = st.1 ++ suf) ∧
    st'.1.length ≤ st.1.length + (28 * (n + 1) + 60) ∧
    (∀ l' r', (st'.2 l' r').1 < st'.1.length ∧ (st'.2 l' r').2 < st'.1.length) ∧
    (∀ (x a : Word), x.length = n → a.length = ma →
      (∀ l' r', (l' = l ∧ r' = l + len → False) →
        (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st'.1 []) (st'.2 l' r').1,
         OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st'.1 []) (st'.2 l' r').2) =
          (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st.1 []) (st.2 l' r').1,
           OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st.1 []) (st.2 l' r').2)) ∧
      (l + len ≤ n → TableInv n ma m x a len st.1 st.2 →
        (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st'.1 []) (st'.2 l (l + len)).1,
         OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st'.1 []) (st'.2 l (l + len)).2) =
          sliceFormulaBool m x a l (l + len))) := by
  intro st'
  let p := satBodyCellExprs n ma m l len st.2
  obtain ⟨hp1_wf, hp2_wf, hp1_c, hp2_c, hp_ev⟩ := satBodyCellExprs_spec n ma m l len st.2 st.1.length hm htbl
  have hr1 := emitWExpr_spec (n + ma) p.1 st.1 hwf hp1_wf
  obtain ⟨hwf1, ⟨suf1, hsuf1⟩, hlen1, hout1, hev1⟩ := hr1
  have hle1 : st.1.length ≤ (emitWExpr st.1 p.1).1.length := by
    rw [hsuf1, List.length_append]; exact Nat.le_add_right _ _
  have hp2_wf' : p.2.wf (n + ma) (emitWExpr st.1 p.1).1.length := wExpr_wf_mono hle1 hp2_wf
  have hr2 := emitWExpr_spec (n + ma) p.2 (emitWExpr st.1 p.1).1 hwf1 hp2_wf'
  obtain ⟨hwf2, ⟨suf2, hsuf2⟩, hlen2, hout2, hev2⟩ := hr2
  have hst_eq : st'.1 = (emitWExpr (emitWExpr st.1 p.1).1 p.2).1 := rfl
  have hsuf_full : st'.1 = st.1 ++ (suf1 ++ suf2) := by
    rw [hst_eq, hsuf2, hsuf1, List.append_assoc]
  have hout1' : (emitWExpr st.1 p.1).2 < st'.1.length := by
    rw [hst_eq, hsuf2, List.length_append]; exact Nat.lt_of_lt_of_le hout1 (Nat.le_add_right _ _)
  refine ⟨hwf2, ⟨suf1 ++ suf2, hsuf_full⟩, ?_, ?_, fun x a hx hma => ⟨?_, ?_⟩⟩
  · change (emitWExpr (emitWExpr st.1 p.1).1 p.2).1.length ≤ st.1.length + (28 * (n + 1) + 60)
    have hstep1 : (emitWExpr st.1 p.1).1.length ≤ st.1.length + (12 * (n + 1) + 25) :=
      Nat.le_trans hlen1 (Nat.add_le_add_left hp1_c _)
    have hstep2 : (emitWExpr (emitWExpr st.1 p.1).1 p.2).1.length ≤
        (emitWExpr st.1 p.1).1.length + (16 * (n + 1) + 35) :=
      Nat.le_trans hlen2 (Nat.add_le_add_left hp2_c _)
    omega
  · intro l' r'
    dsimp only [st', satEmitCell]
    split_ifs
    · exact ⟨hout1', hout2⟩
    · have hlt := htbl l' r'
      change (st.2 l' r').1 < st'.1.length ∧ (st.2 l' r').2 < st'.1.length
      rw [hsuf_full, List.length_append]
      exact ⟨Nat.lt_of_lt_of_le hlt.1 (Nat.le_add_right _ _),
        Nat.lt_of_lt_of_le hlt.2 (Nat.le_add_right _ _)⟩
  · intro l' r' hne
    have hif : st'.2 l' r' = st.2 l' r' := by
      dsimp only [st', satEmitCell]
      split_ifs with h
      · exact absurd h hne
      · rfl
    rw [hif, hsuf_full]
    have hlt := htbl l' r'
    have hg1 := evalGates_pure_prefix (x ++ a) (gs₁ := st.1) (gs₂ := suf1 ++ suf2) (acc := [])
      (by rw [List.length_nil, Nat.zero_add]; exact hlt.1)
    have hg2 := evalGates_pure_prefix (x ++ a) (gs₁ := st.1) (gs₂ := suf1 ++ suf2) (acc := [])
      (by rw [List.length_nil, Nat.zero_add]; exact hlt.2)
    rw [hg1, hg2]
  · intro hln hinv
    have hif : st'.2 l (l + len) = ((emitWExpr st.1 p.1).2, (emitWExpr (emitWExpr st.1 p.1).1 p.2).2) := by
      dsimp only [st', satEmitCell, p]
      split_ifs with h
      · rfl
      · exact absurd ⟨rfl, rfl⟩ h
    rw [hif]
    dsimp only
    have hg1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st'.1 []) (emitWExpr st.1 p.1).2 =
        p.1.eval (x ++ a) (OracleCircuit.evalGates emptyOracle (x ++ a) st.1 []) := by
      rw [hst_eq, hsuf2, evalGates_pure_prefix (x ++ a) (gs₁ := (emitWExpr st.1 p.1).1) (gs₂ := suf2) (acc := [])
        (by rw [List.length_nil, Nat.zero_add]; exact hout1), hev1 (x ++ a)]
    have hag : ∀ k < st.1.length,
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) (emitWExpr st.1 p.1).1 []) k =
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st.1 []) k := fun k hk => by
      rw [hsuf1]
      exact evalGates_pure_prefix (x ++ a) (gs₁ := st.1) (gs₂ := suf1) (acc := [])
        (by rw [List.length_nil, Nat.zero_add]; exact hk)
    have hg2 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st'.1 [])
          (emitWExpr (emitWExpr st.1 p.1).1 p.2).2 =
        p.2.eval (x ++ a) (OracleCircuit.evalGates emptyOracle (x ++ a) st.1 []) := by
      rw [hst_eq, hev2 (x ++ a)]
      exact wExpr_eval_agree hp2_wf hag
    rw [hg1, hg2]
    exact hp_ev hln x a (OracleCircuit.evalGates emptyOracle (x ++ a) st.1 []) hx hma
      (fun l' r' hlen' hle' hr' => hinv l' r' hle' hr' hlen')

attribute [local irreducible] satEmitCell

private def satRowLoop (n ma m len : Nat) : Nat →
    List OracleCircuit.Gate × (Nat → Nat → Nat × Nat) →
    List OracleCircuit.Gate × (Nat → Nat → Nat × Nat)
  | 0, st => satEmitCell n ma m 0 len st
  | k + 1, st => satEmitCell n ma m (k + 1) len (satRowLoop n ma m len k st)

private theorem satRowLoop_spec (n ma m len : Nat) (hm : m < n) :
    ∀ k st, PureGatesWF (n + ma) st.1 →
      (∀ l' r', (st.2 l' r').1 < st.1.length ∧ (st.2 l' r').2 < st.1.length) →
      let st' := satRowLoop n ma m len k st
      PureGatesWF (n + ma) st'.1 ∧
      (∃ suf, st'.1 = st.1 ++ suf) ∧
      st'.1.length ≤ st.1.length + (k + 1) * (28 * (n + 1) + 60) ∧
      (∀ l' r', (st'.2 l' r').1 < st'.1.length ∧ (st'.2 l' r').2 < st'.1.length) ∧
      (∀ (x a : Word), x.length = n → a.length = ma →
        (TableInv n ma m x a len st.1 st.2 → TableInv n ma m x a len st'.1 st'.2) ∧
        (TableInv n ma m x a len st.1 st.2 → ∀ l, l ≤ k → l + len ≤ n →
          (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st'.1 []) (st'.2 l (l + len)).1,
           OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st'.1 []) (st'.2 l (l + len)).2) =
            sliceFormulaBool m x a l (l + len)))
  | 0, st, hwf, htbl => by
      obtain ⟨hwf', hsuf', hlen', htbl', hev'⟩ := satEmitCell_spec n ma m 0 len hm st hwf htbl
      refine ⟨hwf', hsuf', by dsimp only [satRowLoop]; rw [Nat.one_mul]; exact hlen', htbl', fun x a hx hma => ?_⟩
      obtain ⟨hkeep, hcur⟩ := hev' x a hx hma
      refine ⟨fun hinv l' r' hle hr hdiff => ?_, fun hinv l hl hln => ?_⟩
      · have hne : (l' = 0 ∧ r' = 0 + len → False) := fun h => by omega
        exact (hkeep l' r' hne).trans (hinv l' r' hle hr hdiff)
      · obtain rfl : l = 0 := by omega
        exact hcur hln hinv
  | k + 1, st, hwf, htbl => by
      have ih := satRowLoop_spec n ma m len hm k st hwf htbl
      obtain ⟨hwf1, ⟨suf1, hsuf1⟩, hlen1, htbl1, hev1⟩ := ih
      obtain ⟨hwf2, ⟨suf2, hsuf2⟩, hlen2, htbl2, hev2⟩ :=
        satEmitCell_spec n ma m (k + 1) len hm (satRowLoop n ma m len k st) hwf1 htbl1
      refine ⟨hwf2, ⟨suf1 ++ suf2, by change (satEmitCell _ _ _ _ _ _).1 = _; rw [hsuf2, hsuf1, List.append_assoc]⟩,
        ?_, htbl2, fun x a hx hma => ?_⟩
      · change (satEmitCell n ma m (k + 1) len (satRowLoop n ma m len k st)).1.length ≤ _
        rw [Nat.succ_mul]
        exact Nat.le_trans (Nat.le_trans hlen2 (Nat.add_le_add_right hlen1 _)) (by omega)
      · obtain ⟨hinv1, hrow1⟩ := hev1 x a hx hma
        obtain ⟨hkeep2, hcur2⟩ := hev2 x a hx hma
        refine ⟨fun hinv l' r' hle hr hdiff => ?_, fun hinv l hl hln => ?_⟩
        · have hne : (l' = k + 1 ∧ r' = k + 1 + len → False) := fun h => by omega
          exact (hkeep2 l' r' hne).trans ((hinv1 hinv) l' r' hle hr hdiff)
        · by_cases hlk : l = k + 1
          · subst hlk
            exact hcur2 hln (hinv1 hinv)
          · have hne : (l = k + 1 ∧ l + len = k + 1 + len → False) := fun h => hlk h.1
            exact (hkeep2 l (l + len) hne).trans (hrow1 hinv l (by omega) hln)

attribute [local irreducible] satRowLoop

private def satDPLoop (n ma m : Nat) : Nat →
    List OracleCircuit.Gate × (Nat → Nat → Nat × Nat) →
    List OracleCircuit.Gate × (Nat → Nat → Nat × Nat)
  | 0, st => satRowLoop n ma m 0 n st
  | len + 1, st => satRowLoop n ma m (len + 1) n (satDPLoop n ma m len st)

private theorem satDPLoop_spec (n ma m : Nat) (hm : m < n) :
    ∀ len st, PureGatesWF (n + ma) st.1 →
      (∀ l' r', (st.2 l' r').1 < st.1.length ∧ (st.2 l' r').2 < st.1.length) →
      let st' := satDPLoop n ma m len st
      PureGatesWF (n + ma) st'.1 ∧
      (∃ suf, st'.1 = st.1 ++ suf) ∧
      st'.1.length ≤ st.1.length + (len + 1) * ((n + 1) * (28 * (n + 1) + 60)) ∧
      (∀ l' r', (st'.2 l' r').1 < st'.1.length ∧ (st'.2 l' r').2 < st'.1.length) ∧
      ∀ (x a : Word), x.length = n → a.length = ma → TableInv n ma m x a (len + 1) st'.1 st'.2
  | 0, st, hwf, htbl => by
      obtain ⟨hwf1, hsuf1, hlen1, htbl1, hev1⟩ := satRowLoop_spec n ma m 0 hm n st hwf htbl
      refine ⟨hwf1, hsuf1, by dsimp only [satDPLoop]; rw [Nat.one_mul]; exact hlen1, htbl1, fun x a hx hma l' r' hle hr hdiff => ?_⟩
      have h0 : TableInv n ma m x a 0 st.1 st.2 := fun _ _ _ _ hd => absurd hd (Nat.not_lt_zero _)
      have heq : r' = l' + 0 := by omega
      rw [heq]
      exact (hev1 x a hx hma).2 h0 l' (by omega) (by omega)
  | len + 1, st, hwf, htbl => by
      have ih := satDPLoop_spec n ma m hm len st hwf htbl
      obtain ⟨hwf1, ⟨suf1, hsuf1⟩, hlen1, htbl1, hinv1⟩ := ih
      obtain ⟨hwf2, ⟨suf2, hsuf2⟩, hlen2, htbl2, hev2⟩ :=
        satRowLoop_spec n ma m (len + 1) hm n (satDPLoop n ma m len st) hwf1 htbl1
      refine ⟨hwf2, ⟨suf1 ++ suf2, by change (satRowLoop _ _ _ _ _ _).1 = _; rw [hsuf2, hsuf1, List.append_assoc]⟩,
        ?_, htbl2, fun x a hx hma l' r' hle hr hdiff => ?_⟩
      · change (satRowLoop n ma m (len + 1) n (satDPLoop n ma m len st)).1.length ≤ _
        rw [Nat.succ_mul]
        exact Nat.le_trans (Nat.le_trans hlen2 (Nat.add_le_add_right hlen1 _)) (by omega)
      · by_cases hlt : r' - l' < len + 1
        · exact (hev2 x a hx hma).1 (hinv1 x a hx hma) l' r' hle hr hlt
        · have heq : r' = l' + (len + 1) := by omega
          rw [heq]
          exact (hev2 x a hx hma).2 (hinv1 x a hx hma) l' (by omega) (by omega)

attribute [local irreducible] satDPLoop

private def satAllMLoop (n ma : Nat) : Nat → List OracleCircuit.Gate × List Nat →
    List OracleCircuit.Gate × List Nat
  | 0, st => st
  | k + 1, st =>
      let st0 := satAllMLoop n ma k st
      let dp := satDPLoop n ma k n (st0.1, fun _ _ => (0, 0))
      let hdrEs : List WExpr := (List.range k).map .input ++
        [.neg (.input k), .wire (dp.2 (k + 1) n).1, .wire (dp.2 (k + 1) n).2]
      let rOut := emitWExpr dp.1 (wAndList hdrEs)
      (rOut.1, st0.2 ++ [rOut.2])

private theorem satAllMLoop_spec (n ma : Nat) (gs0 : List OracleCircuit.Gate)
    (hwf0 : PureGatesWF (n + ma) gs0) (hpos0 : 0 < gs0.length) :
    ∀ k, k ≤ n →
      let st := satAllMLoop n ma k (gs0, [])
      PureGatesWF (n + ma) st.1 ∧
      (∃ suf, st.1 = gs0 ++ suf) ∧
      st.1.length ≤ gs0.length + k * ((n + 1) * ((n + 1) * (28 * (n + 1) + 60)) + (3 * (n + 1) + 10)) ∧
      st.2.length = k ∧
      (∀ w ∈ st.2, w < st.1.length) ∧
      ∀ (x a : Word), x.length = n → a.length = ma →
        st.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st.1 [])) =
          (List.range k).map fun m =>
            (List.range m).all (fun i => x.getD i false) && !(x.getD m true) &&
              (sliceFormulaBool m x a (m + 1) n).1 && (sliceFormulaBool m x a (m + 1) n).2
  | 0, _ => by
      dsimp only [satAllMLoop]
      exact ⟨hwf0, ⟨[], by simp⟩, by simp, rfl, fun _ h => by simp at h, fun _ _ _ _ => rfl⟩
  | k + 1, hkn => by
      have ih := satAllMLoop_spec n ma gs0 hwf0 hpos0 k (Nat.le_of_lt hkn)
      obtain ⟨hwf1, ⟨suf1, hsuf1⟩, hlen1, houts_len, houts_lt, hev1⟩ := ih
      have hpos1 : 0 < (satAllMLoop n ma k (gs0, [])).1.length := by
        rw [hsuf1, List.length_append]; omega
      have hdp := satDPLoop_spec n ma k (by omega : k < n) n ((satAllMLoop n ma k (gs0, [])).1, fun _ _ => (0, 0))
        hwf1 (fun _ _ => ⟨hpos1, hpos1⟩)
      obtain ⟨hwf2, ⟨suf2, hsuf2⟩, hlen2, htbl2, hinv2⟩ := hdp
      let dp := satDPLoop n ma k n ((satAllMLoop n ma k (gs0, [])).1, fun _ _ => (0, 0))
      let hdrEs : List WExpr := (List.range k).map .input ++
        [.neg (.input k), .wire (dp.2 (k + 1) n).1, .wire (dp.2 (k + 1) n).2]
      have hAnd := wAndList_spec hdrEs (n + ma) dp.1.length 2
        (fun e he => by
          simp only [hdrEs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false] at he
          rcases he with ⟨i, hi, rfl⟩ | rfl | rfl | rfl
          · change i < n + ma; omega
          · change k < n + ma; omega
          · exact (htbl2 (k + 1) n).1
          · exact (htbl2 (k + 1) n).2)
        (fun e he => by
          simp only [hdrEs, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
            List.not_mem_nil, or_false] at he
          rcases he with ⟨i, _, rfl⟩ | rfl | rfl | rfl <;> simp [WExpr.cost])
      have hrOut := emitWExpr_spec (n + ma) (wAndList hdrEs) dp.1 hwf2 hAnd.1
      obtain ⟨hwf3, ⟨suf3, hsuf3⟩, hlen3, hout3, hev3⟩ := hrOut
      have hAnd_len : hdrEs.length ≤ n + 3 := by
        simp only [hdrEs, List.length_append, List.length_map, List.length_range, List.length_cons,
          List.length_nil]; omega
      refine ⟨hwf3, ⟨(suf1 ++ suf2) ++ suf3, ?_⟩, ?_, ?_, ?_, fun x a hx hma => ?_⟩
      · dsimp only [satAllMLoop]
        change (emitWExpr dp.1 (wAndList hdrEs)).1 = _
        dsimp only [dp]
        rw [hsuf3, hsuf2, hsuf1]
        simp only [List.append_assoc]
      · change (emitWExpr dp.1 (wAndList hdrEs)).1.length ≤ _
        have hc := hAnd.2.1
        have hc' : (wAndList hdrEs).cost ≤ 3 * (n + 1) + 10 := by omega
        dsimp only [dp] at hlen2 hlen3
        have h21 := Nat.le_trans hlen2 (Nat.add_le_add_right hlen1 _)
        have h31 := Nat.le_trans hlen3 (Nat.add_le_add h21 hc')
        rw [Nat.succ_mul]
        exact Nat.le_trans h31 (by omega)
      · simp [satAllMLoop, houts_len]
      · intro w hw
        simp only [satAllMLoop, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact Nat.lt_of_lt_of_le (houts_lt w hw) (by
            change (satAllMLoop n ma k (gs0, [])).1.length ≤ (emitWExpr dp.1 (wAndList hdrEs)).1.length
            dsimp only [dp]
            rw [hsuf3, hsuf2, List.length_append, List.length_append]
            exact Nat.le_add_right_of_le (Nat.le_add_right _ _))
        · exact hout3
      · change ((satAllMLoop n ma k (gs0, [])).2 ++ [(emitWExpr dp.1 (wAndList hdrEs)).2]).map
            (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) (emitWExpr dp.1 (wAndList hdrEs)).1 [])) =
          (List.range (k + 1)).map _
        rw [List.map_append, List.map_singleton, List.range_succ, List.map_append, List.map_singleton]
        refine congrArg₂ (· ++ [·]) ?_ ?_
        · rw [← hev1 x a hx hma]
          refine List.map_congr_left fun w hw => ?_
          rw [hsuf3, hsuf2, List.append_assoc]
          exact evalGates_pure_prefix (x ++ a) (gs₁ := (satAllMLoop n ma k (gs0, [])).1)
            (gs₂ := suf2 ++ suf3) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact houts_lt w hw)
        · rw [hev3 (x ++ a), hAnd.2.2 (x ++ a) (OracleCircuit.evalGates emptyOracle (x ++ a) dp.1 [])]
          simp only [hdrEs, List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true,
            Function.comp_def, WExpr.eval]
          have hpre : (List.range k).all (fun i => OracleCircuit.lookup (x ++ a) i) =
              (List.range k).all (fun i => x.getD i false) := by
            apply Bool.eq_iff_iff.mpr
            simp only [List.all_eq_true, List.mem_range]
            constructor <;> intro ha i hi
            · have hix : i < x.length := by omega
              have := ha i hi
              simpa only [OracleCircuit.lookup, List.getElem?_append_left hix, List.getD_eq_getElem?_getD] using this
            · have hix : i < x.length := by omega
              have := ha i hi
              simpa only [OracleCircuit.lookup, List.getElem?_append_left hix, List.getD_eq_getElem?_getD] using this
          have hkx : k < x.length := by omega
          have hkbit : OracleCircuit.lookup (x ++ a) k = x.getD k true := by
            simp only [OracleCircuit.lookup, List.getElem?_append_left hkx, List.getElem?_eq_getElem hkx,
              List.getD_eq_getElem?_getD, Option.getD_some]
          have hcell := hinv2 x a hx hma (k + 1) n (by omega) (Nat.le_refl n) (by omega)
          rw [Prod.ext_iff] at hcell
          dsimp only at hcell
          rw [hpre, hkbit, hcell.1, hcell.2]
          simp only [Bool.and_assoc]

attribute [local irreducible] satAllMLoop

/-- Pure choice-free polynomial-size verifier circuit for `satWordVerifier x a` on `x ++ a`
(`|x| = n`, `|a| = ma`), with `O(n^4)` gates and `O(n^8)` encoded bit size. -/
def satWordVerifierCircuit (n ma : Nat) : OracleCircuit.Circuit :=
  let st := satAllMLoop n ma n ([.falsum], [])
  let r := emitWExpr st.1 (wOrList (st.2.map .wire))
  ⟨n + ma, r.1, r.2⟩

theorem satWordVerifierCircuit_spec (n ma : Nat) :
    let C := satWordVerifierCircuit n ma
    (OracleCircuit.encode C).length ≤
      8 * (n + ma + n * ((n + 1) * ((n + 1) * (28 * (n + 1) + 60)) + (3 * (n + 1) + 10)) + (4 * n + 3)) ^ 2 ∧
    C.WellFormed ∧ C.varCount = n + ma ∧
    (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
    ∀ x a : Word, x.length = n → a.length = ma →
      evalPure C (x ++ a) = satWordVerifier x a := by
  intro C
  have hwf0 : PureGatesWF (n + ma) [.falsum] := by
    intro ⟨i, hi⟩
    have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
    subst hi0
    exact ⟨rfl, fun _ h => OracleCircuit.Gate.noConfusion h⟩
  obtain ⟨hwf1, _, hlen1, houts_len, houts_lt, hev1⟩ :=
    satAllMLoop_spec n ma [.falsum] hwf0 (by simp) n (Nat.le_refl n)
  let st := satAllMLoop n ma n ([.falsum], [])
  have hOr := wOrList_spec (st.2.map .wire) (n + ma) st.1.length 0
    (fun e he => by
      simp only [List.mem_map] at he
      obtain ⟨w, hw, rfl⟩ := he
      exact houts_lt w hw)
    (fun e he => by
      simp only [List.mem_map] at he
      obtain ⟨_, _, rfl⟩ := he
      rfl)
  obtain ⟨hwf2, _, hlen2, hout2, hev2⟩ := emitWExpr_spec (n + ma) (wOrList (st.2.map .wire)) st.1 hwf1 hOr.1
  have hwfC : C.WellFormed := pureGatesWF_wellFormed hwf2 hout2
  have hpureC : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
    intro g hg us
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    exact (hwf2 ⟨i, hi⟩).2 us
  have hlenC_gates : C.gates.length ≤
      n * ((n + 1) * ((n + 1) * (28 * (n + 1) + 60)) + (3 * (n + 1) + 10)) + (4 * n + 2) := by
    change (emitWExpr st.1 (wOrList (st.2.map .wire))).1.length ≤ _
    have hc := hOr.2.1
    rw [List.length_map] at hc
    dsimp only [st] at hc hlen2
    rw [houts_len] at hc
    simp only [List.length_singleton] at hlen1
    exact Nat.le_trans (Nat.le_trans hlen2 (Nat.add_le_add hlen1 hc)) (by omega)
  have henc := encode_pure_circuit_length_le C hwfC rfl hpureC
  refine ⟨Nat.le_trans henc ?_, hwfC, rfl, hpureC, fun x a hx hma => ?_⟩
  · exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by change n + ma + C.gates.length + 1 ≤ _; omega) 2)
  · change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a)
        (emitWExpr st.1 (wOrList (st.2.map .wire))).1 [])
        (emitWExpr st.1 (wOrList (st.2.map .wire))).2 = satWordVerifier x a
    have hlhs : (st.2.map WExpr.wire).any (fun e => e.eval (x ++ a) (OracleCircuit.evalGates emptyOracle (x ++ a) st.1 [])) =
        (st.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ a) st.1 []))).any id := by
      rw [List.any_map, List.any_map]; rfl
    rw [hev2 (x ++ a), hOr.2.2 (x ++ a) _, hlhs, hev1 x a hx hma, List.any_map,
      satWordVerifier_eq_satVerifSliceSpec n x a hx]
    rfl

attribute [local irreducible] satWordVerifierCircuit

private theorem satWordVerifierCircuit_encode_le (n ma : Nat) (hma : ma ≤ n + 1) :
    (OracleCircuit.encode (satWordVerifierCircuit n ma)).length ≤ 96800 * (n + 1) ^ 8 := by
  have hl := (satWordVerifierCircuit_spec n ma).1
  let B := n + 1
  have hB2 : B * B = B ^ 2 := (Nat.pow_two B).symm
  have hB3 : B ^ 3 = B ^ 2 * B := Nat.pow_succ B 2
  have hB4 : B ^ 4 = B ^ 3 * B := Nat.pow_succ B 3
  have hB_le_B3 : B ≤ B ^ 3 := by
    rw [hB3]; exact Nat.le_mul_of_pos_left B (Nat.one_le_pow 2 B (Nat.succ_pos n))
  have hB_le_B4 : B ≤ B ^ 4 := by
    rw [hB4]; exact Nat.le_mul_of_pos_left B (Nat.one_le_pow 3 B (Nat.succ_pos n))
  have h2 : B * (B * (28 * B + 60)) + (3 * B + 10) ≤ B * (B * (88 * B)) + 13 * B :=
    Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) (by omega)
  have h3a : B * (B * (88 * B)) = 88 * B ^ 3 := by rw [hB3, ← hB2]; ac_rfl
  have h13 : 13 * B ≤ 13 * B ^ 3 := Nat.mul_le_mul_left 13 hB_le_B3
  have h3 : B * (B * (28 * B + 60)) + (3 * B + 10) ≤ 101 * B ^ 3 := by rw [h3a] at h2; omega
  have h4 : n * (B * (B * (28 * B + 60)) + (3 * B + 10)) ≤ 101 * B ^ 4 := by
    have hb : B * (101 * B ^ 3) = 101 * B ^ 4 := by rw [hB4]; ac_rfl
    exact hb ▸ Nat.mul_le_mul (Nat.le_succ n) h3
  have h5 : n + ma + (4 * n + 3) ≤ 6 * B ^ 4 :=
    Nat.le_trans (by change n + ma + (4 * n + 3) ≤ 6 * (n + 1); omega) (Nat.mul_le_mul_left 6 hB_le_B4)
  have hbase : n + ma + n * (B * (B * (28 * B + 60)) + (3 * B + 10)) + (4 * n + 3) ≤ 110 * B ^ 4 := by omega
  have h8 : 8 * (110 * B ^ 4) ^ 2 = 96800 * B ^ 8 := by
    rw [Nat.mul_pow, ← Nat.pow_mul B 4 2, show 4 * 2 = 8 from rfl]; omega
  exact Nat.le_trans hl (Nat.le_trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 2)) (Nat.le_of_eq h8))

theorem satWordVerifier_hasPolyCircuits2 :
    HasPolyCircuits₂ satWordVerifier 1 1 96800 8 := fun n ma hma =>
  let ⟨_, hwf, hvc, _, hev⟩ := satWordVerifierCircuit_spec n ma
  ⟨satWordVerifierCircuit n ma, satWordVerifierCircuit_encode_le n ma (by simpa only [Nat.one_mul, Nat.pow_one] using hma),
    hwf, hvc, hev⟩

theorem gates_length_le_encode (C : OracleCircuit.Circuit) :
    C.gates.length ≤ (OracleCircuit.encode C).length := by
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length]
  omega

def mapWiresGate (offset : Nat) (inWires : List Nat) : OracleCircuit.Gate → OracleCircuit.Gate
  | .falsum => .falsum
  | .verum => .verum
  | .input i =>
      let w := inWires.getD i 0
      .conj w w
  | .neg u => .neg (u + offset)
  | .conj u v => .conj (u + offset) (v + offset)
  | .oracle _ => .falsum

private theorem evalGates_mapWiresGate (offset : Nat) (inWires : List Nat) (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = inWires.length)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us)
    (hin : ∀ w ∈ inWires, w < offset) (z : Word) :
    ∀ (k : Nat), k ≤ C.gates.length → ∀ (base : Word), base.length = offset →
      OracleCircuit.evalGates emptyOracle z ((C.gates.take k).map (mapWiresGate offset inWires)) base =
        base ++ OracleCircuit.evalGates emptyOracle (inWires.map (OracleCircuit.lookup base)) (C.gates.take k) []
  | 0, _, base, _ => by simp only [List.take_zero, List.map_nil, OracleCircuit.evalGates, List.append_nil]
  | k + 1, hk, base, hbase => by
      have hk_lt : k < C.gates.length := hk
      have ih := evalGates_mapWiresGate offset inWires C hwf hvc hpure hin z k (Nat.le_of_lt hk_lt) base hbase
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some, List.map_append,
        List.map_singleton, OracleCircuit.evalGates_append, OracleCircuit.evalGates_append, ih]
      dsimp only [OracleCircuit.evalGates]
      rw [List.append_assoc]
      let eval1 := OracleCircuit.evalGates emptyOracle (inWires.map (OracleCircuit.lookup base)) (C.gates.take k) []
      refine congrArg (fun b => base ++ (eval1 ++ [b])) ?_
      have hval := hwf.2 ⟨k, hk_lt⟩
      have hno := hpure C.gates[k] (List.getElem_mem hk_lt)
      cases hg : C.gates[k] with
      | falsum => rfl
      | verum => rfl
      | input i =>
          rw [hg] at hval
          simp only [Gate.valid, decide_eq_true_eq, hvc] at hval
          dsimp only [mapWiresGate, OracleCircuit.Gate.eval]
          have hmem : inWires[i] ∈ inWires := List.getElem_mem hval
          have hw_eq : inWires.getD i 0 = inWires[i] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hval, Option.getD_some]
          have hw_lt : inWires[i] < base.length := by rw [hbase]; exact hin _ hmem
          have hlk : OracleCircuit.lookup (base ++ eval1) (inWires.getD i 0) =
              OracleCircuit.lookup (inWires.map (OracleCircuit.lookup base)) i := by
            rw [hw_eq, OracleCircuit.lookup, OracleCircuit.lookup,
              List.getElem?_append_left hw_lt, List.getElem?_map,
              List.getElem?_eq_getElem hval, Option.map_some, Option.getD_some]
            rfl
          rw [hlk, Bool.and_self]
      | neg u =>
          dsimp only [mapWiresGate, OracleCircuit.Gate.eval]
          have hge : base.length ≤ u + offset := by omega
          have hlk : OracleCircuit.lookup (base ++ eval1) (u + offset) = OracleCircuit.lookup eval1 u := by
            rw [OracleCircuit.lookup, OracleCircuit.lookup, List.getElem?_append_right hge, hbase, Nat.add_sub_cancel]
          exact congrArg Bool.not hlk
      | conj u v =>
          dsimp only [mapWiresGate, OracleCircuit.Gate.eval]
          have hgeu : base.length ≤ u + offset := by omega
          have hgev : base.length ≤ v + offset := by omega
          have hlku : OracleCircuit.lookup (base ++ eval1) (u + offset) = OracleCircuit.lookup eval1 u := by
            rw [OracleCircuit.lookup, OracleCircuit.lookup, List.getElem?_append_right hgeu, hbase, Nat.add_sub_cancel]
          have hlkv : OracleCircuit.lookup (base ++ eval1) (v + offset) = OracleCircuit.lookup eval1 v := by
            rw [OracleCircuit.lookup, OracleCircuit.lookup, List.getElem?_append_right hgev, hbase, Nat.add_sub_cancel]
          exact congrArg₂ (· && ·) hlku hlkv
      | oracle us => exact absurd hg (hno us)

private theorem pureGatesWF_mapWiresGate (n : Nat) (inWires : List Nat) (C : OracleCircuit.Circuit)
    (hwfC : C.WellFormed) (hvc : C.varCount = inWires.length)
    (hpureC : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us)
    (gs : List OracleCircuit.Gate) (hwf0 : PureGatesWF n gs)
    (hin : ∀ w ∈ inWires, w < gs.length) :
    PureGatesWF n (gs ++ C.gates.map (mapWiresGate gs.length inWires)) := by
  intro ⟨i, hi⟩
  dsimp only
  rw [List.length_append, List.length_map] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hwf0 ⟨i, hlt⟩
  · have hge : gs.length ≤ i := Nat.not_lt.mp hlt
    let k := i - gs.length
    have hk : k < C.gates.length := by omega
    rw [List.getElem_append_right hge, List.getElem_map]
    have hval := hwfC.2 ⟨k, hk⟩
    have hno := hpureC C.gates[k] (List.getElem_mem hk)
    cases hg : C.gates[k] with
    | falsum => exact ⟨rfl, fun _ h => OracleCircuit.Gate.noConfusion h⟩
    | verum => exact ⟨rfl, fun _ h => OracleCircuit.Gate.noConfusion h⟩
    | input u =>
        rw [hg] at hval
        simp only [Gate.valid, decide_eq_true_eq, hvc] at hval
        have hw_lt : inWires.getD u 0 < gs.length := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hval, Option.getD_some]
          exact hin _ (List.getElem_mem hval)
        dsimp only [mapWiresGate, Gate.valid]
        simp only [decide_eq_true_eq]
        exact ⟨⟨by omega, by omega⟩, fun _ h => OracleCircuit.Gate.noConfusion h⟩
    | neg u =>
        rw [hg] at hval
        simp only [Gate.valid, decide_eq_true_eq] at hval
        dsimp only [mapWiresGate, Gate.valid]
        simp only [decide_eq_true_eq]
        exact ⟨by omega, fun _ h => OracleCircuit.Gate.noConfusion h⟩
    | conj u v =>
        rw [hg] at hval
        simp only [Gate.valid, decide_eq_true_eq] at hval
        dsimp only [mapWiresGate, Gate.valid]
        simp only [decide_eq_true_eq]
        exact ⟨⟨by omega, by omega⟩, fun _ h => OracleCircuit.Gate.noConfusion h⟩
    | oracle us => exact absurd hg (hno us)

def emitSubCircuit (gs : List OracleCircuit.Gate) (inWires : List Nat) (C : OracleCircuit.Circuit) :
    List OracleCircuit.Gate × Nat :=
  (gs ++ C.gates.map (mapWiresGate gs.length inWires), gs.length + C.output)

theorem emitSubCircuit_spec (n : Nat) (gs : List OracleCircuit.Gate) (inWires : List Nat)
    (C : OracleCircuit.Circuit) (hwf0 : PureGatesWF n gs) (hwfC : C.WellFormed)
    (hvc : C.varCount = inWires.length)
    (hpureC : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us)
    (hin : ∀ w ∈ inWires, w < gs.length) :
    let r := emitSubCircuit gs inWires C
    PureGatesWF n r.1 ∧
    (∃ suf, r.1 = gs ++ suf) ∧
    r.1.length = gs.length + C.gates.length ∧
    r.2 < r.1.length ∧
    ∀ z : Word,
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r.1 []) r.2 =
        evalPure C (inWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []))) := by
  refine ⟨pureGatesWF_mapWiresGate n inWires C hwfC hvc hpureC gs hwf0 hin,
    ⟨C.gates.map (mapWiresGate gs.length inWires), rfl⟩,
    by simp [emitSubCircuit],
    by simp only [emitSubCircuit, List.length_append, List.length_map]; exact Nat.add_lt_add_left hwfC.1 _,
    fun z => ?_⟩
  dsimp only [emitSubCircuit]
  rw [OracleCircuit.evalGates_append]
  let base := OracleCircuit.evalGates emptyOracle z gs []
  have hbase : base.length = gs.length := by simpa [List.length_nil] using evalGates_pure_length z gs []
  have hev := evalGates_mapWiresGate gs.length inWires C hwfC hvc hpureC hin z C.gates.length (Nat.le_refl _) base hbase
  rw [List.take_length] at hev
  rw [hev]
  dsimp only [evalPure, OracleCircuit.evaluate]
  rw [OracleCircuit.lookup, OracleCircuit.lookup,
    List.getElem?_append_right (by rw [hbase]; exact Nat.le_add_right _ _), hbase, Nat.add_sub_cancel_left]

attribute [local irreducible] emitSubCircuit

/-- Single-bit state transition for pure choice-free SAT formula variable restriction `f.restrict b`.
States: `0..5` process formula body tokens, `6..7` strip one `true` from the unary header. -/
def restrictStep (b : Bool) (s : Nat) (bit : Bool) : Nat × Word :=
  match s with
  | 6 => if bit then (7, []) else (0, [false])
  | 7 => if bit then (7, [true]) else (0, [false])
  | 0 => if bit then (2, []) else (1, [false])
  | 1 => (0, [bit])
  | 2 => if bit then (3, []) else (0, [true, false])
  | 3 => (4, [])
  | 4 => if bit then (5, [true, true, true]) else (0, if b then [false, true, false, false] else [false, false])
  | _ => if bit then (5, [true]) else (0, [false])

def restrictRun (b : Bool) : Nat → Word → Nat × Word
  | s, [] => (s, [])
  | s, bit :: xs =>
      let step := restrictStep b s bit
      let rest := restrictRun b step.1 xs
      (rest.1, step.2 ++ rest.2)

def restrictWord (b : Bool) (xs : Word) : Word :=
  (restrictRun b 6 xs).2

private def restrictStatePot : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | _ => 0

private theorem restrictStep_inv (b bit : Bool) {s : Nat} (hs : s < 8) :
    (restrictStep b s bit).1 < 8 ∧
      (restrictStep b s bit).2.length + restrictStatePot (restrictStep b s bit).1 ≤
        restrictStatePot s + 1 := by
  rcases s with _ | _ | _ | _ | _ | _ | _ | _ | s'
  · cases bit <;> simp [restrictStep, restrictStatePot]
  · cases bit <;> simp [restrictStep, restrictStatePot]
  · cases bit <;> simp [restrictStep, restrictStatePot]
  · cases bit <;> simp [restrictStep, restrictStatePot]
  · cases bit <;> cases b <;> simp [restrictStep, restrictStatePot]
  · cases bit <;> simp [restrictStep, restrictStatePot]
  · cases bit <;> simp [restrictStep, restrictStatePot]
  · cases bit <;> simp [restrictStep, restrictStatePot]
  · omega

theorem restrictRun_append (b : Bool) (s : Nat) (xs ys : Word) :
    restrictRun b s (xs ++ ys) =
      let r1 := restrictRun b s xs
      let r2 := restrictRun b r1.1 ys
      (r2.1, r1.2 ++ r2.2) := by
  induction xs generalizing s with
  | nil => simp [restrictRun]
  | cons bit tl ih =>
      simp only [List.cons_append, restrictRun, ih (restrictStep b s bit).1, List.append_assoc]

theorem restrictRun_length_le (b : Bool) :
    ∀ {s : Nat}, s < 8 → ∀ xs : Word,
      (restrictRun b s xs).1 < 8 ∧
      (restrictRun b s xs).2.length + restrictStatePot (restrictRun b s xs).1 ≤
        restrictStatePot s + xs.length
  | s, hs, [] => ⟨hs, by simp [restrictRun]⟩
  | s, hs, bit :: xs => by
      have hst := restrictStep_inv b bit hs
      have ih := restrictRun_length_le b hst.1 xs
      dsimp only [restrictRun]
      rw [List.length_append, List.length_cons]
      exact ⟨ih.1, by omega⟩

theorem restrictWord_length_le (b : Bool) (xs : Word) :
    (restrictWord b xs).length ≤ xs.length := by
  have h := restrictRun_length_le b (s := 6) (by decide) xs
  have hpot : restrictStatePot 6 = 0 := rfl
  dsimp only [restrictWord]
  omega

private theorem restrictRun_seven_replicate_true (b : Bool) :
    ∀ m : Nat, restrictRun b 7 (List.replicate m true) = (7, List.replicate m true)
  | 0 => rfl
  | m + 1 => by
      simp only [List.replicate_succ, restrictRun, restrictStep, ↓reduceIte,
        restrictRun_seven_replicate_true b m, List.singleton_append]

private theorem restrictRun_five_replicate_true (b : Bool) :
    ∀ m : Nat, restrictRun b 5 (List.replicate m true) = (5, List.replicate m true)
  | 0 => rfl
  | m + 1 => by
      simp only [List.replicate_succ, restrictRun, restrictStep, ↓reduceIte,
        restrictRun_five_replicate_true b m, List.singleton_append]

theorem restrictHeader_unary (b : Bool) (m : Nat) :
    restrictRun b 6 (SATCertificate.unary (m + 1)) = (0, SATCertificate.unary m) := by
  simp only [SATCertificate.unary, List.replicate_succ, List.cons_append, restrictRun, restrictStep,
    ↓reduceIte, List.nil_append, restrictRun_append, restrictRun_seven_replicate_true]
  rfl

theorem restrictBody_encodeBody (b : Bool) :
    ∀ {m : Nat} (f : FiniteSearch.Formula (m + 1)),
      restrictRun b 0 (SATCertificate.encodeBody f) = (0, SATCertificate.encodeBody (f.restrict b))
  | _, .falsum => by rfl
  | _, .neg g => by
      simp only [SATCertificate.encodeBody, List.cons_append, List.nil_append, restrictRun, restrictStep,
        Bool.false_eq_true, ↓reduceIte, restrictBody_encodeBody b g,
        FiniteSearch.Formula.restrict]
  | _, .conj g₁ g₂ => by
      have h1 : restrictRun b 0 (true :: false :: SATCertificate.encodeBody g₁) =
          (0, true :: false :: SATCertificate.encodeBody (g₁.restrict b)) := by
        simp only [restrictRun, restrictStep, Bool.false_eq_true, ↓reduceIte, List.nil_append,
          List.cons_append, restrictBody_encodeBody b g₁]
      have hstep : restrictRun b 0 (SATCertificate.encodeBody (.conj g₁ g₂)) =
          let r1 := restrictRun b 0 (true :: false :: SATCertificate.encodeBody g₁)
          let r2 := restrictRun b r1.1 (SATCertificate.encodeBody g₂)
          (r2.1, r1.2 ++ r2.2) := by
        simpa only [SATCertificate.encodeBody, List.cons_append, List.nil_append, List.append_assoc] using
          restrictRun_append b 0 (true :: false :: SATCertificate.encodeBody g₁) (SATCertificate.encodeBody g₂)
      rw [hstep, h1]
      dsimp only
      rw [restrictBody_encodeBody b g₂]
      simp only [SATCertificate.encodeBody, FiniteSearch.Formula.restrict, List.cons_append, List.nil_append]
  | _, .var i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · cases b <;> rfl
      · simp only [SATCertificate.encodeBody, SATCertificate.unary, List.cons_append,
          List.nil_append, FiniteSearch.Formula.restrict, Fin.cases_succ]
        rw [Fin.val_succ, List.replicate_succ]
        have hp : restrictRun b 0 [true, true, true, true] = (5, [true, true, true]) := rfl
        have htl : restrictRun b 5 (List.replicate j.val true ++ [false]) =
            (0, List.replicate j.val true ++ [false]) := by
          rw [restrictRun_append, restrictRun_five_replicate_true]
          rfl
        change restrictRun b 0 ([true, true, true, true] ++ (List.replicate j.val true ++ [false])) = _
        rw [restrictRun_append, hp]
        dsimp only
        rw [htl]
        rfl

theorem restrictWord_encodeFormula (b : Bool) {m : Nat} (f : FiniteSearch.Formula (m + 1)) :
    restrictWord b (SATCertificate.encodeFormula f) =
      SATCertificate.encodeFormula (f.restrict b) := by
  dsimp only [restrictWord, SATCertificate.encodeFormula]
  rw [restrictRun_append, restrictHeader_unary]
  dsimp only
  rw [restrictBody_encodeBody]

private def wAt (ws : List Nat) (k : Nat) : WExpr :=
  .wire ((ws[k]?).getD 0)

private theorem wAt_wf {n W : Nat} {ws : List Nat} {k : Nat}
    (hmem : ∀ w ∈ ws, w < W) (hk : k < ws.length) : (wAt ws k).wf n W := by
  dsimp only [wAt, WExpr.wf]
  rw [List.getElem?_eq_getElem hk, Option.getD_some]
  exact hmem _ (List.getElem_mem hk)

private def restrictNextStateExprs (stWires : List Nat) (inBit : Nat) : List WExpr :=
  let s := wAt stWires
  let x := WExpr.wire inBit
  let nx := WExpr.neg x
  [ wOrList [.and (s 6) nx, .and (s 7) nx, s 1, .and (s 2) nx, .and (s 4) nx, .and (s 5) nx],
    .and (s 0) nx,
    .and (s 0) x,
    .and (s 2) x,
    s 3,
    .or (.and (s 4) x) (.and (s 5) x),
    .const false,
    .or (.and (s 6) x) (.and (s 7) x) ]

private def restrictCtrlExprs (b : Bool) (stWires : List Nat) (inBit : Nat) : List WExpr :=
  let s := wAt stWires
  let x := WExpr.wire inBit
  let nx := WExpr.neg x
  [ .or (.and (wOrList [s 7, s 5, s 1]) x) (.or (.and (s 2) nx) (.and (s 4) x)),
    (if b then s 4 else .and (s 4) x),
    .and (s 4) x,
    .const false,
    .or (.and (wOrList [s 6, s 0, s 2]) x) (s 3),
    wOrList [s 7, s 5, s 1, .and (.or (s 6) (s 0)) nx],
    (if b then .and (s 2) nx else .and (.or (s 2) (s 4)) nx),
    .and (s 4) x,
    (if b then .and (s 4) nx else .const false),
    wOrList [s 7, s 5, s 1, .and (.or (s 6) (s 0)) nx, .and (s 2) nx, s 4],
    .or (.and (s 2) nx) (s 4),
    (if b then s 4 else .and (s 4) x),
    (if b then .and (s 4) nx else .const false) ]

private def pureNextStateEval (s' : Nat) (f : Nat → Bool) (bit : Bool) : Bool :=
  match s' with
  | 0 => (f 6 && !bit) || (f 7 && !bit) || f 1 || (f 2 && !bit) || (f 4 && !bit) || (f 5 && !bit)
  | 1 => f 0 && !bit
  | 2 => f 0 && bit
  | 3 => f 2 && bit
  | 4 => f 3
  | 5 => (f 4 && bit) || (f 5 && bit)
  | 6 => false
  | 7 => (f 6 && bit) || (f 7 && bit)
  | _ => false

private def pureCtrlEval (b : Bool) (idx : Nat) (f : Nat → Bool) (bit : Bool) : Bool :=
  match idx with
  | 0 => ((f 7 || f 5 || f 1) && bit) || ((f 2 && !bit) || (f 4 && bit))
  | 1 => if b then f 4 else f 4 && bit
  | 2 => f 4 && bit
  | 3 => false
  | 4 => ((f 6 || f 0 || f 2) && bit) || f 3
  | 5 => f 7 || f 5 || f 1 || ((f 6 || f 0) && !bit)
  | 6 => if b then f 2 && !bit else (f 2 || f 4) && !bit
  | 7 => f 4 && bit
  | 8 => if b then f 4 && !bit else false
  | 9 => f 7 || f 5 || f 1 || ((f 6 || f 0) && !bit) || (f 2 && !bit) || f 4
  | 10 => (f 2 && !bit) || f 4
  | 11 => if b then f 4 else f 4 && bit
  | 12 => if b then f 4 && !bit else false
  | _ => false

private theorem pureRestrictStep_indep :
    ∀ (b : Bool) (s : Fin 8) (bit : Bool),
      (restrictStep b s.val bit).1 = (restrictStep false s.val bit).1 := by
  decide

private theorem pureNextStateEval_eq :
    ∀ (s s' : Fin 8) (bit : Bool),
      pureNextStateEval s'.val (fun t => decide (s.val = t)) bit =
        decide ((restrictStep false s.val bit).1 = s'.val) := by
  decide

private theorem pureCtrlEval_lt4_eq :
    ∀ (b bit : Bool) (s : Fin 8) (i : Fin 4),
      pureCtrlEval b i.val (fun t => decide (s.val = t)) bit =
        (restrictStep b s.val bit).2.getD i.val false := by
  decide

private theorem pureCtrlEval_eq_len_eq :
    ∀ (b bit : Bool) (s : Fin 8) (r : Fin 5),
      pureCtrlEval b (4 + r.val) (fun t => decide (s.val = t)) bit =
        decide ((restrictStep b s.val bit).2.length = r.val) := by
  decide

private theorem pureCtrlEval_ge_len_eq :
    ∀ (b bit : Bool) (s : Fin 8) (r : Fin 4),
      pureCtrlEval b (9 + r.val) (fun t => decide (s.val = t)) bit =
        decide (r.val + 1 ≤ (restrictStep b s.val bit).2.length) := by
  decide

private def restrictBufNextExpr (bufWires lenWires ctrlWires : List Nat) (j : Nat) : WExpr :=
  let c := wAt ctrlWires
  let l := wAt lenWires
  let t0 := .and (l j) (.and (c 9) (c 0))
  let t1 := if 1 ≤ j then .and (l (j - 1)) (.and (c 10) (c 1)) else .const false
  let t2 := if 2 ≤ j then .and (l (j - 2)) (.and (c 11) (c 2)) else .const false
  let t3 := if 3 ≤ j then .and (l (j - 3)) (.and (c 12) (c 3)) else .const false
  wOrList [wAt bufWires j, t0, t1, t2, t3]

private def restrictLenNextExpr (lenWires ctrlWires : List Nat) (k : Nat) : WExpr :=
  let c := wAt ctrlWires
  let l := wAt lenWires
  let t0 := .and (l k) (c 4)
  let t1 := if 1 ≤ k then .and (l (k - 1)) (c 5) else .const false
  let t2 := if 2 ≤ k then .and (l (k - 2)) (c 6) else .const false
  let t3 := if 3 ≤ k then .and (l (k - 3)) (c 7) else .const false
  let t4 := if 4 ≤ k then .and (l (k - 4)) (c 8) else .const false
  wOrList [t0, t1, t2, t3, t4]

private theorem if_decide_ne_false (r j L len : Nat) (bit : Bool)
    (hne : r ≤ j → L ≠ j - r) :
    (if r ≤ j then decide (L = j - r) && decide (r + 1 ≤ len) && bit else false) = false := by
  split_ifs with h
  · simp [decide_eq_false (hne h)]
  · rfl

private theorem list_getD_append_step (out emit : Word) (n L j : Nat)
    (hlen : out.length = L) (_hle : L + emit.length ≤ n) (_hj : j < n) (_he4 : emit.length ≤ 4) :
    (out ++ emit).getD j false =
      (out.getD j false ||
       (decide (L = j) && decide (1 ≤ emit.length) && emit.getD 0 false) ||
       ((if 1 ≤ j then decide (L = j - 1) && decide (2 ≤ emit.length) && emit.getD 1 false else false)) ||
       ((if 2 ≤ j then decide (L = j - 2) && decide (3 ≤ emit.length) && emit.getD 2 false else false)) ||
       ((if 3 ≤ j then decide (L = j - 3) && decide (4 ≤ emit.length) && emit.getD 3 false else false))) := by
  by_cases hjL : j < L
  · have h1 : (out ++ emit).getD j false = out.getD j false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
    rw [h1, decide_eq_false (by omega : L ≠ j),
      if_decide_ne_false 1 j L emit.length _ (fun _ => by omega),
      if_decide_ne_false 2 j L emit.length _ (fun _ => by omega),
      if_decide_ne_false 3 j L emit.length _ (fun _ => by omega)]
    simp
  · have hge : L ≤ j := Nat.not_lt.mp hjL
    have hout_f : out.getD j false = false := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
    have hget : (out ++ emit).getD j false = emit.getD (j - L) false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlen]
    rw [hout_f, hget]
    rcases show j - L = 0 ∨ j - L = 1 ∨ j - L = 2 ∨ j - L = 3 ∨ 4 ≤ j - L by omega with
      h0 | h1 | h2 | h3 | h4
    · have hLj : L = j := by omega
      rw [h0, if_decide_ne_false 1 j L emit.length _ (fun _ => by omega),
        if_decide_ne_false 2 j L emit.length _ (fun _ => by omega),
        if_decide_ne_false 3 j L emit.length _ (fun _ => by omega)]
      simp only [hLj, decide_true, Bool.true_and, Bool.false_or, Bool.or_false]
      by_cases he : 1 ≤ emit.length
      · simp [he]
      · simp [he, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : emit.length ≤ 0)]
    · have h1j : 1 ≤ j := by omega
      have hLj : L = j - 1 := by omega
      rw [h1, decide_eq_false (by omega : L ≠ j),
        if_decide_ne_false 2 j L emit.length _ (fun _ => by omega),
        if_decide_ne_false 3 j L emit.length _ (fun _ => by omega)]
      simp only [h1j, ↓reduceIte, hLj, decide_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false]
      by_cases he : 2 ≤ emit.length
      · simp [he]
      · simp [he, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : emit.length ≤ 1)]
    · have h2j : 2 ≤ j := by omega
      have hLj : L = j - 2 := by omega
      rw [h2, decide_eq_false (by omega : L ≠ j),
        if_decide_ne_false 1 j L emit.length _ (fun _ => by omega),
        if_decide_ne_false 3 j L emit.length _ (fun _ => by omega)]
      simp only [h2j, ↓reduceIte, hLj, decide_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false]
      by_cases he : 3 ≤ emit.length
      · simp [he]
      · simp [he, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : emit.length ≤ 2)]
    · have h3j : 3 ≤ j := by omega
      have hLj : L = j - 3 := by omega
      rw [h3, decide_eq_false (by omega : L ≠ j),
        if_decide_ne_false 1 j L emit.length _ (fun _ => by omega),
        if_decide_ne_false 2 j L emit.length _ (fun _ => by omega)]
      simp only [h3j, ↓reduceIte, hLj, decide_true, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false]
      by_cases he : 4 ≤ emit.length
      · simp [he]
      · simp [he, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : emit.length ≤ 3)]
    · have hf : emit.getD (j - L) false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [hf, decide_eq_false (by omega : L ≠ j),
        if_decide_ne_false 1 j L emit.length _ (fun _ => by omega),
        if_decide_ne_false 2 j L emit.length _ (fun _ => by omega),
        if_decide_ne_false 3 j L emit.length _ (fun _ => by omega)]
      simp

private theorem decide_add_eq_step (L e k : Nat) (he4 : e ≤ 4) :
    decide (L + e = k) =
      ((decide (L = k) && decide (e = 0)) ||
       (if 1 ≤ k then decide (L = k - 1) && decide (e = 1) else false) ||
       (if 2 ≤ k then decide (L = k - 2) && decide (e = 2) else false) ||
       (if 3 ≤ k then decide (L = k - 3) && decide (e = 3) else false) ||
       (if 4 ≤ k then decide (L = k - 4) && decide (e = 4) else false)) := by
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl | rfl | rfl
  · simp only [Nat.add_zero, decide_true, show decide (0 = 1) = false from rfl,
      show decide (0 = 2) = false from rfl, show decide (0 = 3) = false from rfl, show decide (0 = 4) = false from rfl,
      Bool.and_true, Bool.and_false, ite_self, Bool.or_false]
  · simp only [show decide (1 = 0) = false from rfl, decide_true,
      show decide (1 = 2) = false from rfl, show decide (1 = 3) = false from rfl, show decide (1 = 4) = false from rfl,
      Bool.and_true, Bool.and_false, ite_self, Bool.or_false, Bool.false_or]
    split_ifs
    · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro <;> omega
    · exact decide_eq_false (by omega)
  · simp only [show decide (2 = 0) = false from rfl, show decide (2 = 1) = false from rfl,
      decide_true, show decide (2 = 3) = false from rfl, show decide (2 = 4) = false from rfl,
      Bool.and_true, Bool.and_false, ite_self, Bool.or_false, Bool.false_or]
    split_ifs
    · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro <;> omega
    · exact decide_eq_false (by omega)
  · simp only [show decide (3 = 0) = false from rfl, show decide (3 = 1) = false from rfl,
      show decide (3 = 2) = false from rfl, decide_true, show decide (3 = 4) = false from rfl,
      Bool.and_true, Bool.and_false, ite_self, Bool.or_false, Bool.false_or]
    split_ifs
    · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro <;> omega
    · exact decide_eq_false (by omega)
  · simp only [show decide (4 = 0) = false from rfl, show decide (4 = 1) = false from rfl,
      show decide (4 = 2) = false from rfl, show decide (4 = 3) = false from rfl, decide_true,
      Bool.and_true, Bool.and_false, ite_self, Bool.or_false, Bool.false_or]
    split_ifs
    · apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro <;> omega
    · exact decide_eq_false (by omega)

private theorem restrictNextStateExprs_eval (stWires : List Nat) (inBit : Nat) (z vals : Word)
    (s' : Nat) (hs' : s' < 8) :
    let es := restrictNextStateExprs stWires inBit
    (es[s']'(by dsimp only [es, restrictNextStateExprs]; simpa using hs')).eval z vals =
      pureNextStateEval s' (fun t => OracleCircuit.lookup vals ((stWires[t]?).getD 0))
        (OracleCircuit.lookup vals inBit) := by
  match s' with
  | 0 => simp only [restrictNextStateExprs, List.getElem_cons_zero, wOrList, WExpr.eval, wAt, pureNextStateEval, Bool.or_assoc]
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => exact absurd hs' (by omega)

private theorem restrictCtrlExprs_eval (b : Bool) (stWires : List Nat) (inBit : Nat) (z vals : Word)
    (idx : Nat) (hidx : idx < 13) :
    let es := restrictCtrlExprs b stWires inBit
    (es[idx]'(by dsimp only [es, restrictCtrlExprs]; simpa using hidx)).eval z vals =
      pureCtrlEval b idx (fun t => OracleCircuit.lookup vals ((stWires[t]?).getD 0))
        (OracleCircuit.lookup vals inBit) := by
  match idx with
  | 0 | 4 | 5 | 9 =>
      simp only [restrictCtrlExprs, List.getElem_cons_zero, List.getElem_cons_succ, wOrList, WExpr.eval, wAt, pureCtrlEval, Bool.or_assoc]
  | 1 | 6 | 8 | 11 | 12 => cases b <;> rfl
  | 2 | 3 | 7 | 10 => rfl
  | n + 13 => exact absurd hidx (by omega)

private theorem restrictNsStage_spec (N : Nat) (inBit : Nat) (stWires : List Nat)
    (gs : List OracleCircuit.Gate) (hwf0 : PureGatesWF N gs) (hin_lt : inBit < gs.length)
    (hst_len : stWires.length = 8) (hst_mem : ∀ w ∈ stWires, w < gs.length) :
    let rSt := emitWExprList gs (restrictNextStateExprs stWires inBit)
    PureGatesWF N rSt.1 ∧
    (∃ suf, rSt.1 = gs ++ suf) ∧
    rSt.1.length ≤ gs.length + 400 ∧
    rSt.2.length = 8 ∧ (∀ w ∈ rSt.2, w < rSt.1.length) ∧
    ∀ (z : Word) (s : Nat), s < 8 →
      wireOneHot 8 (OracleCircuit.evalGates emptyOracle z gs []) stWires s →
      let bit := OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit
      wireOneHot 8 (OracleCircuit.evalGates emptyOracle z rSt.1 []) rSt.2 (restrictStep false s bit).1 := by
  let nsEs := restrictNextStateExprs stWires inBit
  have hsw : ∀ k, k < 8 → (wAt stWires k).wf N gs.length := fun k hk => wAt_wf hst_mem (hst_len ▸ hk)
  have hxw : (WExpr.wire inBit).wf N gs.length := hin_lt
  have hns_wf : ∀ e ∈ nsEs, e.wf N gs.length := fun e he => by
    simp only [nsEs, restrictNextStateExprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (wOrList_spec _ N gs.length 4
        (fun d hd => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨hsw 6 (by decide), hxw⟩
          · exact ⟨hsw 7 (by decide), hxw⟩
          · exact hsw 1 (by decide)
          · exact ⟨hsw 2 (by decide), hxw⟩
          · exact ⟨hsw 4 (by decide), hxw⟩
          · exact ⟨hsw 5 (by decide), hxw⟩)
        (fun d hd => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wAt, WExpr.cost])).1
    · exact ⟨hsw 0 (by decide), hxw⟩
    · exact ⟨hsw 0 (by decide), hxw⟩
    · exact ⟨hsw 2 (by decide), hxw⟩
    · exact hsw 3 (by decide)
    · exact ⟨⟨hsw 4 (by decide), hxw⟩, ⟨hsw 5 (by decide), hxw⟩⟩
    · trivial
    · exact ⟨⟨hsw 6 (by decide), hxw⟩, ⟨hsw 7 (by decide), hxw⟩⟩
  have hns_cost : ∀ e ∈ nsEs, e.cost ≤ 50 := fun e he => by
    simp only [nsEs, restrictNextStateExprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [wOrList, wAt, WExpr.cost]
  obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, hmem1, hcost1, hev1⟩ := emitWExprList_spec N nsEs gs 50 hwf0 hns_wf hns_cost
  have hns_len : nsEs.length = 8 := rfl
  refine ⟨hwf1, ⟨s1, hs1⟩, by rw [hns_len] at hcost1; omega, hlen1.trans hns_len, hmem1, fun z s hs honeSt => ?_⟩
  refine ⟨hlen1.trans hns_len, fun s' hs' => ?_⟩
  change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitWExprList gs nsEs).1 [])
      (((emitWExprList gs nsEs).2[s']?).getD 0) = _
  rw [hev1 z s' (by rw [hns_len]; exact hs'), restrictNextStateExprs_eval stWires inBit z _ s' hs']
  have hpeq := pureNextStateEval_eq ⟨s, hs⟩ ⟨s', hs'⟩
    (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit)
  dsimp only at hpeq
  have hagree : pureNextStateEval s'
        (fun t => OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((stWires[t]?).getD 0))
        (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit) =
      pureNextStateEval s' (fun t => decide (s = t))
        (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit) := by
    rcases s' with _ | _ | _ | _ | _ | _ | _ | _ | _
    all_goals try exact absurd hs' (by omega)
    all_goals simp only [pureNextStateEval, honeSt.2 0 (by decide), honeSt.2 1 (by decide),
      honeSt.2 2 (by decide), honeSt.2 3 (by decide), honeSt.2 4 (by decide),
      honeSt.2 5 (by decide), honeSt.2 6 (by decide), honeSt.2 7 (by decide)]
  rw [hagree, hpeq]

private theorem restrictCtrlStage_spec (b : Bool) (N : Nat) (inBit : Nat) (stWires : List Nat)
    (gs : List OracleCircuit.Gate) (hwf0 : PureGatesWF N gs) (hin_lt : inBit < gs.length)
    (hst_len : stWires.length = 8) (hst_mem : ∀ w ∈ stWires, w < gs.length) :
    let rCtrl := emitWExprList gs (restrictCtrlExprs b stWires inBit)
    PureGatesWF N rCtrl.1 ∧
    (∃ suf, rCtrl.1 = gs ++ suf) ∧
    rCtrl.1.length ≤ gs.length + 845 ∧
    rCtrl.2.length = 13 ∧ (∀ w ∈ rCtrl.2, w < rCtrl.1.length) ∧
    ∀ (z : Word) (s : Nat), s < 8 →
      wireOneHot 8 (OracleCircuit.evalGates emptyOracle z gs []) stWires s →
      let bit := OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit
      let step := restrictStep b s bit
      let vals := OracleCircuit.evalGates emptyOracle z rCtrl.1 []
      (∀ i : Fin 4, OracleCircuit.lookup vals ((rCtrl.2[i.val]?).getD 0) = step.2.getD i.val false) ∧
      (∀ r : Fin 5, OracleCircuit.lookup vals ((rCtrl.2[4 + r.val]?).getD 0) = decide (step.2.length = r.val)) ∧
      (∀ r : Fin 4, OracleCircuit.lookup vals ((rCtrl.2[9 + r.val]?).getD 0) = decide (r.val + 1 ≤ step.2.length)) := by
  let ctEs := restrictCtrlExprs b stWires inBit
  have hsw : ∀ k, k < 8 → (wAt stWires k).wf N gs.length := fun k hk => wAt_wf hst_mem (hst_len ▸ hk)
  have hxw : (WExpr.wire inBit).wf N gs.length := hin_lt
  have hct_wf : ∀ e ∈ ctEs, e.wf N gs.length := fun e he => by
    simp only [ctEs, restrictCtrlExprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨⟨⟨hsw 7 (by decide), ⟨hsw 5 (by decide), hsw 1 (by decide)⟩⟩, hxw⟩,
        ⟨⟨hsw 2 (by decide), hxw⟩, ⟨hsw 4 (by decide), hxw⟩⟩⟩
    · cases b <;> [exact ⟨hsw 4 (by decide), hxw⟩; exact hsw 4 (by decide)]
    · exact ⟨hsw 4 (by decide), hxw⟩
    · trivial
    · refine ⟨⟨⟨hsw 6 (by decide), ⟨hsw 0 (by decide), hsw 2 (by decide)⟩⟩, hxw⟩, hsw 3 (by decide)⟩
    · exact (wOrList_spec _ N gs.length 6
        (fun d hd => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl
          · exact hsw 7 (by decide)
          · exact hsw 5 (by decide)
          · exact hsw 1 (by decide)
          · exact ⟨⟨hsw 6 (by decide), hsw 0 (by decide)⟩, hxw⟩)
        (fun d hd => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> simp [wAt, WExpr.cost])).1
    · cases b <;> [exact ⟨⟨hsw 2 (by decide), hsw 4 (by decide)⟩, hxw⟩; exact ⟨hsw 2 (by decide), hxw⟩]
    · exact ⟨hsw 4 (by decide), hxw⟩
    · cases b <;> [trivial; exact ⟨hsw 4 (by decide), hxw⟩]
    · exact (wOrList_spec _ N gs.length 6
        (fun d hd => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hsw 7 (by decide)
          · exact hsw 5 (by decide)
          · exact hsw 1 (by decide)
          · exact ⟨⟨hsw 6 (by decide), hsw 0 (by decide)⟩, hxw⟩
          · exact ⟨hsw 2 (by decide), hxw⟩
          · exact hsw 4 (by decide))
        (fun d hd => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wAt, WExpr.cost])).1
    · exact ⟨⟨hsw 2 (by decide), hxw⟩, hsw 4 (by decide)⟩
    · cases b <;> [exact ⟨hsw 4 (by decide), hxw⟩; exact hsw 4 (by decide)]
    · cases b <;> [trivial; exact ⟨hsw 4 (by decide), hxw⟩]
  have hct_cost : ∀ e ∈ ctEs, e.cost ≤ 65 := fun e he => by
    simp only [ctEs, restrictCtrlExprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (cases b <;> ((try simp only [Bool.false_eq_true, ↓reduceIte]); dsimp only [wOrList, wAt, WExpr.cost]; decide))
  obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hmem2, hcost2, hev2⟩ := emitWExprList_spec N ctEs gs 65 hwf0 hct_wf hct_cost
  have hct_len : ctEs.length = 13 := rfl
  refine ⟨hwf2, ⟨s2, hs2⟩, by rw [hct_len] at hcost2; omega, hlen2.trans hct_len, hmem2, fun z s hs honeSt => ?_⟩
  let bit := OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit
  have hev_all : ∀ idx < 13,
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitWExprList gs ctEs).1 [])
        (((emitWExprList gs ctEs).2[idx]?).getD 0) =
        pureCtrlEval b idx (fun t => decide (s = t)) bit := fun idx hidx => by
    rw [hev2 z idx (by rw [hct_len]; exact hidx), restrictCtrlExprs_eval b stWires inBit z _ idx hidx]
    rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    all_goals try exact absurd hidx (by omega)
    all_goals simp only [pureCtrlEval, honeSt.2 0 (by decide), honeSt.2 1 (by decide),
      honeSt.2 2 (by decide), honeSt.2 3 (by decide), honeSt.2 4 (by decide),
      honeSt.2 5 (by decide), honeSt.2 6 (by decide), honeSt.2 7 (by decide), bit]
  refine ⟨fun i => ?_, fun r => ?_, fun r => ?_⟩
  · exact (hev_all i.val (by omega)).trans (pureCtrlEval_lt4_eq b bit ⟨s, hs⟩ i)
  · exact (hev_all (4 + r.val) (by omega)).trans (pureCtrlEval_eq_len_eq b bit ⟨s, hs⟩ r)
  · exact (hev_all (9 + r.val) (by omega)).trans (pureCtrlEval_ge_len_eq b bit ⟨s, hs⟩ r)

private theorem restrictBufStage_spec (N n : Nat) (bufWires lenWires ctrlWires : List Nat)
    (gs : List OracleCircuit.Gate) (hwf0 : PureGatesWF N gs)
    (hbuf_len : bufWires.length = n) (hbuf_mem : ∀ w ∈ bufWires, w < gs.length)
    (hlen_len : lenWires.length = n + 1) (hlen_mem : ∀ w ∈ lenWires, w < gs.length)
    (hctrl_len : ctrlWires.length = 13) (hctrl_mem : ∀ w ∈ ctrlWires, w < gs.length) :
    let bufEs := (List.range n).map (restrictBufNextExpr bufWires lenWires ctrlWires)
    let rBuf := emitWExprList gs bufEs
    PureGatesWF N rBuf.1 ∧
    (∃ suf, rBuf.1 = gs ++ suf) ∧
    rBuf.1.length ≤ gs.length + 31 * n ∧
    rBuf.2.length = n ∧ (∀ w ∈ rBuf.2, w < rBuf.1.length) ∧
    ∀ (z : Word) (out emit : Word) (L : Nat), out.length = L → L + emit.length ≤ n →
      emit.length ≤ 4 →
      (∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((bufWires[j]?).getD 0) = out.getD j false) →
      wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z gs []) lenWires L →
      (∀ i : Fin 4, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[i.val]?).getD 0) = emit.getD i.val false) →
      (∀ r : Fin 4, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[9 + r.val]?).getD 0) = decide (r.val + 1 ≤ emit.length)) →
      ∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rBuf.1 []) ((rBuf.2[j]?).getD 0) =
        (out ++ emit).getD j false := by
  let bufEs := (List.range n).map (restrictBufNextExpr bufWires lenWires ctrlWires)
  have hbuf_all : ∀ e ∈ bufEs, e.wf N gs.length ∧ e.cost ≤ 31 := fun e he => by
    simp only [bufEs, List.mem_map, List.mem_range] at he
    obtain ⟨j, hj, rfl⟩ := he
    have hw := wOrList_spec (restrictBufNextExpr bufWires lenWires ctrlWires j |> fun _ =>
      [wAt bufWires j, .and (wAt lenWires j) (.and (wAt ctrlWires 9) (wAt ctrlWires 0)),
       if 1 ≤ j then .and (wAt lenWires (j - 1)) (.and (wAt ctrlWires 10) (wAt ctrlWires 1)) else .const false,
       if 2 ≤ j then .and (wAt lenWires (j - 2)) (.and (wAt ctrlWires 11) (wAt ctrlWires 2)) else .const false,
       if 3 ≤ j then .and (wAt lenWires (j - 3)) (.and (wAt ctrlWires 12) (wAt ctrlWires 3)) else .const false]) N gs.length 2
      (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact wAt_wf hbuf_mem (hbuf_len ▸ hj)
        · exact ⟨wAt_wf hlen_mem (hlen_len ▸ Nat.lt_succ_of_lt hj), ⟨wAt_wf hctrl_mem (hctrl_len ▸ (by decide)), wAt_wf hctrl_mem (hctrl_len ▸ (by decide))⟩⟩
        · split_ifs; exact ⟨wAt_wf hlen_mem (hlen_len ▸ (by omega)), ⟨wAt_wf hctrl_mem (hctrl_len ▸ (by decide)), wAt_wf hctrl_mem (hctrl_len ▸ (by decide))⟩⟩; trivial
        · split_ifs; exact ⟨wAt_wf hlen_mem (hlen_len ▸ (by omega)), ⟨wAt_wf hctrl_mem (hctrl_len ▸ (by decide)), wAt_wf hctrl_mem (hctrl_len ▸ (by decide))⟩⟩; trivial
        · split_ifs; exact ⟨wAt_wf hlen_mem (hlen_len ▸ (by omega)), ⟨wAt_wf hctrl_mem (hctrl_len ▸ (by decide)), wAt_wf hctrl_mem (hctrl_len ▸ (by decide))⟩⟩; trivial)
      (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> (try split_ifs) <;> (dsimp only [wAt, WExpr.cost]; decide))
    exact ⟨hw.1, hw.2.1⟩
  have hbuf_wf : ∀ e ∈ bufEs, e.wf N gs.length := fun e he => (hbuf_all e he).1
  have hbuf_cost : ∀ e ∈ bufEs, e.cost ≤ 31 := fun e he => (hbuf_all e he).2
  obtain ⟨hwf3, ⟨s3, hs3⟩, hlen3, hmem3, hcost3, hev3⟩ := emitWExprList_spec N bufEs gs 31 hwf0 hbuf_wf hbuf_cost
  have hbuf_len' : bufEs.length = n := by simp [bufEs]
  refine ⟨hwf3, ⟨s3, hs3⟩, by rw [hbuf_len', Nat.mul_comm] at hcost3; exact hcost3,
    hlen3.trans hbuf_len', hmem3, fun z out emit L hL hLn he4 hbufEv honeLen hct_lt4 hct_ge j hj => ?_⟩
  change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitWExprList gs bufEs).1 [])
      (((emitWExprList gs bufEs).2[j]?).getD 0) = _
  rw [hev3 z j (by rw [hbuf_len']; exact hj)]
  simp only [bufEs, List.getElem_map, List.getElem_range, restrictBufNextExpr, wOrList, WExpr.eval]
  have h1_ev : (if 1 ≤ j then WExpr.and (wAt lenWires (j - 1)) (.and (wAt ctrlWires 10) (wAt ctrlWires 1)) else .const false).eval
      z (OracleCircuit.evalGates emptyOracle z gs []) =
      if 1 ≤ j then decide (L = j - 1) && decide (2 ≤ emit.length) && emit.getD 1 false else false := by
    split_ifs with h1
    · have h10 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[10]?).getD 0) =
          decide (2 ≤ emit.length) := hct_ge 1
      have h1_c : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[1]?).getD 0) =
          emit.getD 1 false := hct_lt4 1
      simp only [WExpr.eval, wAt, honeLen.2 (j - 1) (by omega), h10, h1_c]; exact (Bool.and_assoc _ _ _).symm
    · rfl
  have h2_ev : (if 2 ≤ j then WExpr.and (wAt lenWires (j - 2)) (.and (wAt ctrlWires 11) (wAt ctrlWires 2)) else .const false).eval
      z (OracleCircuit.evalGates emptyOracle z gs []) =
      if 2 ≤ j then decide (L = j - 2) && decide (3 ≤ emit.length) && emit.getD 2 false else false := by
    split_ifs with h2
    · have h11 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[11]?).getD 0) =
          decide (3 ≤ emit.length) := hct_ge 2
      have h2_c : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[2]?).getD 0) =
          emit.getD 2 false := hct_lt4 2
      simp only [WExpr.eval, wAt, honeLen.2 (j - 2) (by omega), h11, h2_c]; exact (Bool.and_assoc _ _ _).symm
    · rfl
  have h3_ev : (if 3 ≤ j then WExpr.and (wAt lenWires (j - 3)) (.and (wAt ctrlWires 12) (wAt ctrlWires 3)) else .const false).eval
      z (OracleCircuit.evalGates emptyOracle z gs []) =
      if 3 ≤ j then decide (L = j - 3) && decide (4 ≤ emit.length) && emit.getD 3 false else false := by
    split_ifs with h3
    · have h12 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[12]?).getD 0) =
          decide (4 ≤ emit.length) := hct_ge 3
      have h3_c : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[3]?).getD 0) =
          emit.getD 3 false := hct_lt4 3
      simp only [WExpr.eval, wAt, honeLen.2 (j - 3) (by omega), h12, h3_c]; exact (Bool.and_assoc _ _ _).symm
    · rfl
  rw [h1_ev, h2_ev, h3_ev]
  simp only [wAt, WExpr.eval]
  have hct_ge0 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[9]?).getD 0) =
      decide (1 ≤ emit.length) := hct_ge 0
  have hct_lt0 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[0]?).getD 0) =
      emit.getD 0 false := hct_lt4 0
  rw [hbufEv j hj, honeLen.2 j (Nat.lt_succ_of_lt hj), hct_ge0, hct_lt0,
    list_getD_append_step out emit n L j hL hLn hj he4]
  simp only [Bool.or_assoc, Bool.and_assoc]

private theorem restrictLenStage_spec (N n : Nat) (lenWires ctrlWires : List Nat)
    (gs : List OracleCircuit.Gate) (hwf0 : PureGatesWF N gs)
    (hlen_len : lenWires.length = n + 1) (hlen_mem : ∀ w ∈ lenWires, w < gs.length)
    (hctrl_len : ctrlWires.length = 13) (hctrl_mem : ∀ w ∈ ctrlWires, w < gs.length) :
    let lenEs := (List.range (n + 1)).map (restrictLenNextExpr lenWires ctrlWires)
    let rLen := emitWExprList gs lenEs
    PureGatesWF N rLen.1 ∧
    (∃ suf, rLen.1 = gs ++ suf) ∧
    rLen.1.length ≤ gs.length + 26 * (n + 1) ∧
    rLen.2.length = n + 1 ∧ (∀ w ∈ rLen.2, w < rLen.1.length) ∧
    ∀ (z : Word) (eLen L : Nat), eLen ≤ 4 →
      wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z gs []) lenWires L →
      (∀ r : Fin 5, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[4 + r.val]?).getD 0) = decide (eLen = r.val)) →
      wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z rLen.1 []) rLen.2 (L + eLen) := by
  let lenEs := (List.range (n + 1)).map (restrictLenNextExpr lenWires ctrlWires)
  have hlenEs_all : ∀ e ∈ lenEs, e.wf N gs.length ∧ e.cost ≤ 26 := fun e he => by
    simp only [lenEs, List.mem_map, List.mem_range] at he
    obtain ⟨k, hk, rfl⟩ := he
    have hw := wOrList_spec
      [.and (wAt lenWires k) (wAt ctrlWires 4),
       if 1 ≤ k then .and (wAt lenWires (k - 1)) (wAt ctrlWires 5) else .const false,
       if 2 ≤ k then .and (wAt lenWires (k - 2)) (wAt ctrlWires 6) else .const false,
       if 3 ≤ k then .and (wAt lenWires (k - 3)) (wAt ctrlWires 7) else .const false,
       if 4 ≤ k then .and (wAt lenWires (k - 4)) (wAt ctrlWires 8) else .const false] N gs.length 1
      (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl
        · exact ⟨wAt_wf hlen_mem (hlen_len ▸ hk), wAt_wf hctrl_mem (hctrl_len ▸ (by decide))⟩
        · split_ifs; exact ⟨wAt_wf hlen_mem (hlen_len ▸ (by omega)), wAt_wf hctrl_mem (hctrl_len ▸ (by decide))⟩; trivial
        · split_ifs; exact ⟨wAt_wf hlen_mem (hlen_len ▸ (by omega)), wAt_wf hctrl_mem (hctrl_len ▸ (by decide))⟩; trivial
        · split_ifs; exact ⟨wAt_wf hlen_mem (hlen_len ▸ (by omega)), wAt_wf hctrl_mem (hctrl_len ▸ (by decide))⟩; trivial
        · split_ifs; exact ⟨wAt_wf hlen_mem (hlen_len ▸ (by omega)), wAt_wf hctrl_mem (hctrl_len ▸ (by decide))⟩; trivial)
      (fun d hd => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl <;> (try split_ifs) <;> (dsimp only [wAt, WExpr.cost]; decide))
    exact ⟨hw.1, hw.2.1⟩
  have hlenEs_wf : ∀ e ∈ lenEs, e.wf N gs.length := fun e he => (hlenEs_all e he).1
  have hlenEs_cost : ∀ e ∈ lenEs, e.cost ≤ 26 := fun e he => (hlenEs_all e he).2
  obtain ⟨hwf4, ⟨s4, hs4⟩, hlen4, hmem4, hcost4, hev4⟩ := emitWExprList_spec N lenEs gs 26 hwf0 hlenEs_wf hlenEs_cost
  have hlen_lenEs : lenEs.length = n + 1 := by simp [lenEs]
  refine ⟨hwf4, ⟨s4, hs4⟩, by rw [hlen_lenEs, Nat.mul_comm] at hcost4; exact hcost4,
    hlen4.trans hlen_lenEs, hmem4, fun z eLen L he4 honeLen hct_eq => ⟨hlen4.trans hlen_lenEs, fun k hk => ?_⟩⟩
  change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitWExprList gs lenEs).1 [])
      (((emitWExprList gs lenEs).2[k]?).getD 0) = _
  rw [hev4 z k (by rw [hlen_lenEs]; exact hk)]
  simp only [lenEs, List.getElem_map, List.getElem_range, restrictLenNextExpr, wOrList, WExpr.eval]
  have h1_ev : (if 1 ≤ k then WExpr.and (wAt lenWires (k - 1)) (wAt ctrlWires 5) else .const false).eval
      z (OracleCircuit.evalGates emptyOracle z gs []) =
      if 1 ≤ k then decide (L = k - 1) && decide (eLen = 1) else false := by
    split_ifs with h1
    · have hc5 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[5]?).getD 0) =
          decide (eLen = 1) := hct_eq 1
      simp only [WExpr.eval, wAt, honeLen.2 (k - 1) (by omega), hc5]
    · rfl
  have h2_ev : (if 2 ≤ k then WExpr.and (wAt lenWires (k - 2)) (wAt ctrlWires 6) else .const false).eval
      z (OracleCircuit.evalGates emptyOracle z gs []) =
      if 2 ≤ k then decide (L = k - 2) && decide (eLen = 2) else false := by
    split_ifs with h2
    · have hc6 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[6]?).getD 0) =
          decide (eLen = 2) := hct_eq 2
      simp only [WExpr.eval, wAt, honeLen.2 (k - 2) (by omega), hc6]
    · rfl
  have h3_ev : (if 3 ≤ k then WExpr.and (wAt lenWires (k - 3)) (wAt ctrlWires 7) else .const false).eval
      z (OracleCircuit.evalGates emptyOracle z gs []) =
      if 3 ≤ k then decide (L = k - 3) && decide (eLen = 3) else false := by
    split_ifs with h3
    · have hc7 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[7]?).getD 0) =
          decide (eLen = 3) := hct_eq 3
      simp only [WExpr.eval, wAt, honeLen.2 (k - 3) (by omega), hc7]
    · rfl
  have h4_ev : (if 4 ≤ k then WExpr.and (wAt lenWires (k - 4)) (wAt ctrlWires 8) else .const false).eval
      z (OracleCircuit.evalGates emptyOracle z gs []) =
      if 4 ≤ k then decide (L = k - 4) && decide (eLen = 4) else false := by
    split_ifs with h4
    · have hc8 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[8]?).getD 0) =
          decide (eLen = 4) := hct_eq 4
      simp only [WExpr.eval, wAt, honeLen.2 (k - 4) (by omega), hc8]
    · rfl
  rw [h1_ev, h2_ev, h3_ev, h4_ev]
  simp only [wAt, WExpr.eval]
  have hct_eq0 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((ctrlWires[4]?).getD 0) =
      decide (eLen = 0) := hct_eq 0
  rw [honeLen.2 k hk, hct_eq0, decide_add_eq_step L eLen k he4]
  simp only [Bool.or_assoc]

attribute [local irreducible] restrictNextStateExprs restrictCtrlExprs restrictBufNextExpr restrictLenNextExpr

private def restrictStepCirc (b : Bool) (n : Nat) (inBit : Nat)
    (stWires bufWires lenWires : List Nat) (gs : List OracleCircuit.Gate) :
    List OracleCircuit.Gate × List Nat × List Nat × List Nat :=
  let rSt := emitWExprList gs (restrictNextStateExprs stWires inBit)
  let rCtrl := emitWExprList rSt.1 (restrictCtrlExprs b stWires inBit)
  let rBuf := emitWExprList rCtrl.1 ((List.range n).map (restrictBufNextExpr bufWires lenWires rCtrl.2))
  let rLen := emitWExprList rBuf.1 ((List.range (n + 1)).map (restrictLenNextExpr lenWires rCtrl.2))
  (rLen.1, rSt.2, rBuf.2, rLen.2)

private theorem restrictStepCirc_spec (b : Bool) (N n : Nat) (inBit : Nat)
    (stWires bufWires lenWires : List Nat) (gs : List OracleCircuit.Gate)
    (hwf0 : PureGatesWF N gs) (hin_lt : inBit < gs.length)
    (hst_len : stWires.length = 8) (hst_mem : ∀ w ∈ stWires, w < gs.length)
    (hbuf_len : bufWires.length = n) (hbuf_mem : ∀ w ∈ bufWires, w < gs.length)
    (hlen_len : lenWires.length = n + 1) (hlen_mem : ∀ w ∈ lenWires, w < gs.length) :
    let res := restrictStepCirc b n inBit stWires bufWires lenWires gs
    PureGatesWF N res.1 ∧
    (∃ suf, res.1 = gs ++ suf) ∧
    res.1.length ≤ gs.length + 1300 * (n + 1) ∧
    res.2.1.length = 8 ∧ (∀ w ∈ res.2.1, w < res.1.length) ∧
    res.2.2.1.length = n ∧ (∀ w ∈ res.2.2.1, w < res.1.length) ∧
    res.2.2.2.length = n + 1 ∧ (∀ w ∈ res.2.2.2, w < res.1.length) ∧
    ∀ (z : Word) (s : Nat) (out : Word) (L : Nat),
      s < 8 → out.length = L → L ≤ n →
      wireOneHot 8 (OracleCircuit.evalGates emptyOracle z gs []) stWires s →
      (∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((bufWires[j]?).getD 0) = out.getD j false) →
      wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z gs []) lenWires L →
      let bit := OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit
      let step := restrictStep b s bit
      let vals' := OracleCircuit.evalGates emptyOracle z res.1 []
      (L + step.2.length ≤ n →
        wireOneHot 8 vals' res.2.1 step.1 ∧
        (∀ j < n, OracleCircuit.lookup vals' ((res.2.2.1[j]?).getD 0) = (out ++ step.2).getD j false) ∧
        wireOneHot (n + 1) vals' res.2.2.2 (L + step.2.length)) := by
  dsimp only [restrictStepCirc]
  obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, hst1_len, hst1_mem, hev1⟩ :=
    restrictNsStage_spec N inBit stWires gs hwf0 hin_lt hst_len hst_mem
  set rSt := emitWExprList gs (restrictNextStateExprs stWires inBit)
  have hle1 : gs.length ≤ rSt.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
  have hin1 : inBit < rSt.1.length := Nat.lt_of_lt_of_le hin_lt hle1
  have hst_mem1 : ∀ w ∈ stWires, w < rSt.1.length := fun w hw => Nat.lt_of_lt_of_le (hst_mem w hw) hle1
  obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hct_len, hct_mem, hev2⟩ :=
    restrictCtrlStage_spec b N inBit stWires rSt.1 hwf1 hin1 hst_len hst_mem1
  set rCtrl := emitWExprList rSt.1 (restrictCtrlExprs b stWires inBit)
  have hle2 : rSt.1.length ≤ rCtrl.1.length := by rw [hs2, List.length_append]; exact Nat.le_add_right _ _
  have hle02 : gs.length ≤ rCtrl.1.length := Nat.le_trans hle1 hle2
  have hbuf_mem2 : ∀ w ∈ bufWires, w < rCtrl.1.length := fun w hw => Nat.lt_of_lt_of_le (hbuf_mem w hw) hle02
  have hlen_mem2 : ∀ w ∈ lenWires, w < rCtrl.1.length := fun w hw => Nat.lt_of_lt_of_le (hlen_mem w hw) hle02
  obtain ⟨hwf3, ⟨s3, hs3⟩, hlen3, hbuf3_len, hbuf3_mem, hev3⟩ :=
    restrictBufStage_spec N n bufWires lenWires rCtrl.2 rCtrl.1 hwf2 hbuf_len hbuf_mem2 hlen_len hlen_mem2 hct_len hct_mem
  set rBuf := emitWExprList rCtrl.1 ((List.range n).map (restrictBufNextExpr bufWires lenWires rCtrl.2))
  have hle3 : rCtrl.1.length ≤ rBuf.1.length := by rw [hs3, List.length_append]; exact Nat.le_add_right _ _
  have hle03 : gs.length ≤ rBuf.1.length := Nat.le_trans hle02 hle3
  have hlen_mem3 : ∀ w ∈ lenWires, w < rBuf.1.length := fun w hw => Nat.lt_of_lt_of_le (hlen_mem w hw) hle03
  have hct_mem3 : ∀ w ∈ rCtrl.2, w < rBuf.1.length := fun w hw => Nat.lt_of_lt_of_le (hct_mem w hw) hle3
  obtain ⟨hwf4, ⟨s4, hs4⟩, hlen4, hlen4_len, hlen4_mem, hev4⟩ :=
    restrictLenStage_spec N n lenWires rCtrl.2 rBuf.1 hwf3 hlen_len hlen_mem3 hct_len hct_mem3
  set rLen := emitWExprList rBuf.1 ((List.range (n + 1)).map (restrictLenNextExpr lenWires rCtrl.2))
  have hle4 : rBuf.1.length ≤ rLen.1.length := by rw [hs4, List.length_append]; exact Nat.le_add_right _ _
  have hle24 : rCtrl.1.length ≤ rLen.1.length := Nat.le_trans hle3 hle4
  have hle14 : rSt.1.length ≤ rLen.1.length := Nat.le_trans hle2 hle24
  have hsuf_full : rLen.1 = gs ++ (s1 ++ s2 ++ s3 ++ s4) := by
    rw [hs4, hs3, hs2, hs1]; simp only [List.append_assoc]
  refine ⟨hwf4, ⟨s1 ++ s2 ++ s3 ++ s4, hsuf_full⟩, by omega,
    hst1_len, fun w hw => Nat.lt_of_lt_of_le (hst1_mem w hw) hle14,
    hbuf3_len, fun w hw => Nat.lt_of_lt_of_le (hbuf3_mem w hw) hle4,
    hlen4_len, hlen4_mem, fun z s out L hs hL _hLn honeSt hbufEv honeLen hLstep => ?_⟩
  have hstep_inv := restrictStep_inv b (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit) hs
  have he_le4 : (restrictStep b s (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit)).2.length ≤ 4 := by
    have hp := hstep_inv.2
    have hpot : restrictStatePot s ≤ 3 := by
      rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _
      all_goals try exact absurd hs (by omega)
      all_goals simp [restrictStatePot]
    omega
  have hone1 := hev1 z s hs honeSt
  have hind := pureRestrictStep_indep b ⟨s, hs⟩ (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit)
  dsimp only at hind
  have hone1' : wireOneHot 8 (OracleCircuit.evalGates emptyOracle z rSt.1 []) rSt.2
      (restrictStep b s (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit)).1 := by
    rw [hind]; exact hone1
  have honeSt1 : wireOneHot 8 (OracleCircuit.evalGates emptyOracle z rSt.1 []) stWires s :=
    wireOneHot_mono ⟨s1, hs1⟩ hst_mem z honeSt
  have hbit1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rSt.1 []) inBit =
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit := by
    rw [hs1]; exact evalGates_pure_prefix z (gs₁ := gs) (gs₂ := s1) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hin_lt)
  obtain ⟨hct_lt4, hct_eq, hct_ge⟩ := hev2 z s hs honeSt1
  rw [hbit1] at hct_lt4 hct_eq hct_ge
  have hbuf2 : ∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rCtrl.1 []) ((bufWires[j]?).getD 0) = out.getD j false := fun j hj => by
    rw [hs2, hs1, List.append_assoc, evalGates_pure_prefix z (gs₁ := gs) (gs₂ := s1 ++ s2) (acc := [])
      (by rw [List.length_nil, Nat.zero_add, List.getElem?_eq_getElem (hbuf_len ▸ hj), Option.getD_some]; exact hbuf_mem _ (List.getElem_mem _))]
    exact hbufEv j hj
  have honeLen2 : wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z rCtrl.1 []) lenWires L :=
    wireOneHot_mono ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩ hlen_mem z honeLen
  have hbuf3 := hev3 z out _ L hL hLstep he_le4 hbuf2 honeLen2 hct_lt4 hct_ge
  have honeLen3 : wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z rBuf.1 []) lenWires L :=
    wireOneHot_mono ⟨s3, hs3⟩ hlen_mem2 z honeLen2
  have hct_eq3 : ∀ r : Fin 5, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rBuf.1 []) ((rCtrl.2[4 + r.val]?).getD 0) =
      decide ((restrictStep b s (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit)).2.length = r.val) := fun r => by
    have hr_mem : (rCtrl.2[4 + r.val]?).getD 0 ∈ rCtrl.2 := by
      rw [List.getElem?_eq_getElem (hct_len ▸ (by omega)), Option.getD_some]; exact List.getElem_mem _
    rw [hs3, evalGates_pure_prefix z (gs₁ := rCtrl.1) (gs₂ := s3) (acc := [])
      (by rw [List.length_nil, Nat.zero_add]; exact hct_mem _ hr_mem)]
    exact hct_eq r
  have hlen4' := hev4 z _ L he_le4 honeLen3 hct_eq3
  refine ⟨wireOneHot_mono ⟨s2 ++ s3 ++ s4, by rw [hs4, hs3, hs2]; simp only [List.append_assoc]⟩ hst1_mem z hone1',
    fun j hj => ?_, hlen4'⟩
  have hj_mem : (rBuf.2[j]?).getD 0 ∈ rBuf.2 := by
    rw [List.getElem?_eq_getElem (hbuf3_len ▸ hj), Option.getD_some]; exact List.getElem_mem _
  rw [hs4, evalGates_pure_prefix z (gs₁ := rBuf.1) (gs₂ := s4) (acc := [])
    (by rw [List.length_nil, Nat.zero_add]; exact hbuf3_mem _ hj_mem)]
  exact hbuf3 j hj

private def restrictLoopCirc (b : Bool) (n : Nat) (xWires : List Nat) (fW tW : Nat)
    (gs : List OracleCircuit.Gate) :
    Nat → List OracleCircuit.Gate × List Nat × List Nat × List Nat
  | 0 => (gs, [fW, fW, fW, fW, fW, fW, tW, fW], List.replicate n fW, tW :: List.replicate n fW)
  | k + 1 =>
      let prev := restrictLoopCirc b n xWires fW tW gs k
      restrictStepCirc b n ((xWires[k]?).getD 0) prev.2.1 prev.2.2.1 prev.2.2.2 prev.1

private theorem restrictLoopCirc_spec (b : Bool) (N n : Nat) (xWires : List Nat) (fW tW : Nat)
    (gs : List OracleCircuit.Gate) (hwf0 : PureGatesWF N gs)
    (hx_len : xWires.length = n) (hx_mem : ∀ w ∈ xWires, w < gs.length)
    (hfW : fW < gs.length) (htW : tW < gs.length)
    (hfW_ev : ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) fW = false)
    (htW_ev : ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) tW = true) :
    ∀ k ≤ n,
      let res := restrictLoopCirc b n xWires fW tW gs k
      PureGatesWF N res.1 ∧
      (∃ suf, res.1 = gs ++ suf) ∧
      res.1.length ≤ gs.length + k * (1300 * (n + 1)) ∧
      res.2.1.length = 8 ∧ (∀ w ∈ res.2.1, w < res.1.length) ∧
      res.2.2.1.length = n ∧ (∀ w ∈ res.2.2.1, w < res.1.length) ∧
      res.2.2.2.length = n + 1 ∧ (∀ w ∈ res.2.2.2, w < res.1.length) ∧
      ∀ (z : Word) (x : Word), x.length = n →
        (∀ i < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((xWires[i]?).getD 0) = x.getD i false) →
        let run := restrictRun b 6 (x.take k)
        let vals := OracleCircuit.evalGates emptyOracle z res.1 []
        wireOneHot 8 vals res.2.1 run.1 ∧
        (∀ j < n, OracleCircuit.lookup vals ((res.2.2.1[j]?).getD 0) = run.2.getD j false) ∧
        wireOneHot (n + 1) vals res.2.2.2 run.2.length
  | 0, _ => by
      dsimp only [restrictLoopCirc]
      refine ⟨hwf0, ⟨[], by simp⟩, by simp, rfl, fun w hw => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption,
        by simp, fun w hw => by rw [List.mem_replicate] at hw; exact hw.2 ▸ hfW,
        by simp, fun w hw => by
          simp only [List.mem_cons, List.mem_replicate] at hw
          rcases hw with rfl | ⟨_, rfl⟩ <;> assumption,
        fun z x _ _ => ?_⟩
      dsimp only [List.take_zero, restrictRun]
      refine ⟨⟨rfl, fun r hr => ?_⟩, fun j hj => ?_, ⟨by simp, fun k hk => ?_⟩⟩
      · rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _
        all_goals try exact absurd hr (by omega)
        all_goals simp [hfW_ev z, htW_ev z]
      · rw [List.getElem?_eq_getElem (by simp; exact hj), Option.getD_some, List.getElem_replicate]
        exact hfW_ev z
      · rcases k with _ | k'
        · simp [htW_ev z]
        · have hk' : k' < n := by omega
          rw [List.getElem?_cons_succ, List.getElem?_eq_getElem (by simp; exact hk'), Option.getD_some,
            List.getElem_replicate]
          simp [hfW_ev z]
  | k + 1, hkn => by
      have ih := restrictLoopCirc_spec b N n xWires fW tW gs hwf0 hx_len hx_mem hfW htW hfW_ev htW_ev k (Nat.le_of_lt hkn)
      obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, hst1_len, hst1_mem, hbuf1_len, hbuf1_mem, hlen1_len, hlen1_mem, hev1⟩ := ih
      have hstep_eq : restrictLoopCirc b n xWires fW tW gs (k + 1) =
          restrictStepCirc b n ((xWires[k]?).getD 0)
            (restrictLoopCirc b n xWires fW tW gs k).2.1
            (restrictLoopCirc b n xWires fW tW gs k).2.2.1
            (restrictLoopCirc b n xWires fW tW gs k).2.2.2
            (restrictLoopCirc b n xWires fW tW gs k).1 := rfl
      rw [hstep_eq]
      set prev := restrictLoopCirc b n xWires fW tW gs k
      have hle1 : gs.length ≤ prev.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
      have hin_mem : (xWires[k]?).getD 0 ∈ xWires := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _
      have hin1 : (xWires[k]?).getD 0 < prev.1.length := Nat.lt_of_lt_of_le (hx_mem _ hin_mem) hle1
      have hsp := restrictStepCirc_spec b N n ((xWires[k]?).getD 0) prev.2.1 prev.2.2.1 prev.2.2.2 prev.1
        hwf1 hin1 hst1_len hst1_mem hbuf1_len hbuf1_mem hlen1_len hlen1_mem
      obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hst2_len, hst2_mem, hbuf2_len, hbuf2_mem, hlen2_len, hlen2_mem, hev2⟩ := hsp
      have hmul : (k + 1) * (1300 * (n + 1)) = k * (1300 * (n + 1)) + 1300 * (n + 1) := Nat.succ_mul k _
      have hlen_bound : prev.1.length + 1300 * (n + 1) ≤ gs.length + (k + 1) * (1300 * (n + 1)) := by
        rw [hmul]; omega
      refine ⟨hwf2, ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩,
        Nat.le_trans hlen2 hlen_bound,
        hst2_len, hst2_mem, hbuf2_len, hbuf2_mem, hlen2_len, hlen2_mem, fun z x hx hxin => ?_⟩
      obtain ⟨honeSt1, hbuf1_ev, honeLen1⟩ := hev1 z x hx hxin
      have hrun_bnd := restrictRun_length_le b (s := 6) (by decide) (x.take k)
      have hrun_bnd1 := restrictRun_length_le b (s := 6) (by decide) (x.take (k + 1))
      have hpot6 : restrictStatePot 6 = 0 := rfl
      have htake_len : (x.take k).length ≤ n := by rw [List.length_take, hx]; exact Nat.min_le_right _ _
      have htake1_len : (x.take (k + 1)).length ≤ n := by rw [List.length_take, hx]; exact Nat.min_le_right _ _
      have hL_le : (restrictRun b 6 (x.take k)).2.length ≤ n := by omega
      have hL1_le : (restrictRun b 6 (x.take (k + 1))).2.length ≤ n := by omega
      have htake_split : x.take (k + 1) = x.take k ++ [x[k]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
      have hbit_prev : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 []) ((xWires[k]?).getD 0) =
          x[k]'(by omega) := by
        rw [hs1, evalGates_pure_prefix z (gs₁ := gs) (gs₂ := s1) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hx_mem _ hin_mem),
          hxin k (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      have hrun_eq : restrictRun b 6 (x.take (k + 1)) =
          let run := restrictRun b 6 (x.take k)
          let step := restrictStep b run.1 (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 []) ((xWires[k]?).getD 0))
          (step.1, run.2 ++ step.2) := by
        rw [htake_split, restrictRun_append, hbit_prev]
        dsimp only [restrictRun]; simp only [List.append_nil]
      have hLstep_le : (restrictRun b 6 (x.take k)).2.length +
          (restrictStep b (restrictRun b 6 (x.take k)).1
            (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 []) ((xWires[k]?).getD 0))).2.length ≤ n := by
        have hlen_eq : (restrictRun b 6 (x.take (k + 1))).2.length = _ := congrArg (fun p => p.2.length) hrun_eq
        rw [List.length_append] at hlen_eq
        omega
      have hev_step := hev2 z (restrictRun b 6 (x.take k)).1 (restrictRun b 6 (x.take k)).2
        (restrictRun b 6 (x.take k)).2.length hrun_bnd.1 rfl hL_le honeSt1 hbuf1_ev honeLen1 hLstep_le
      rw [hrun_eq]
      dsimp only
      rw [List.length_append]
      exact hev_step

def restrictWordCirc (b : Bool) (n : Nat) (xWires : List Nat) (gs : List OracleCircuit.Gate) :
    List OracleCircuit.Gate × List Nat × List Nat :=
  let rF := emitWExpr gs (.const false)
  let rT := emitWExpr rF.1 (.const true)
  let res := restrictLoopCirc b n xWires rF.2 rT.2 rT.1 n
  (res.1, res.2.2.1, res.2.2.2)

theorem restrictWordCirc_spec (b : Bool) (N n : Nat) (xWires : List Nat)
    (gs : List OracleCircuit.Gate) (hwf0 : PureGatesWF N gs)
    (hx_len : xWires.length = n) (hx_mem : ∀ w ∈ xWires, w < gs.length) :
    let res := restrictWordCirc b n xWires gs
    PureGatesWF N res.1 ∧
    (∃ suf, res.1 = gs ++ suf) ∧
    res.1.length ≤ gs.length + 2 + n * (1300 * (n + 1)) ∧
    res.2.1.length = n ∧ (∀ w ∈ res.2.1, w < res.1.length) ∧
    res.2.2.length = n + 1 ∧ (∀ w ∈ res.2.2, w < res.1.length) ∧
    ∀ (z : Word) (x : Word), x.length = n →
      (∀ i < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((xWires[i]?).getD 0) = x.getD i false) →
      let rw := restrictWord b x
      let vals := OracleCircuit.evalGates emptyOracle z res.1 []
      (∀ j < n, OracleCircuit.lookup vals ((res.2.1[j]?).getD 0) = rw.getD j false) ∧
      wireOneHot (n + 1) vals res.2.2 rw.length := by
  dsimp only [restrictWordCirc]
  obtain ⟨hwfF, ⟨sF, hsF⟩, hlenF, hfW, hevF⟩ := emitWExpr_spec N (.const false) gs hwf0 trivial
  set rF := emitWExpr gs (.const false)
  obtain ⟨hwfT, ⟨sT, hsT⟩, hlenT, htW, hevT⟩ := emitWExpr_spec N (.const true) rF.1 hwfF trivial
  set rT := emitWExpr rF.1 (.const true)
  have hleF : gs.length ≤ rF.1.length := by rw [hsF, List.length_append]; exact Nat.le_add_right _ _
  have hleT : rF.1.length ≤ rT.1.length := by rw [hsT, List.length_append]; exact Nat.le_add_right _ _
  have hle0T : gs.length ≤ rT.1.length := Nat.le_trans hleF hleT
  have hlenT' : rT.1.length ≤ gs.length + 2 := by
    have c1 : (WExpr.const false).cost = 1 := rfl
    have c2 : (WExpr.const true).cost = 1 := rfl
    omega
  have hloop := restrictLoopCirc_spec b N n xWires rF.2 rT.2 rT.1 hwfT hx_len
    (fun w hw => Nat.lt_of_lt_of_le (hx_mem w hw) hle0T)
    (Nat.lt_of_lt_of_le hfW hleT) htW
    (fun z => by
      rw [hsT, evalGates_pure_prefix z (gs₁ := rF.1) (gs₂ := sT) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hfW)]
      exact hevF z)
    (fun z => hevT z) n (Nat.le_refl n)
  obtain ⟨hwfL, ⟨sL, hsL⟩, hlenL, _, _, hbufL_len, hbufL_mem, hlenL_len, hlenL_mem, hevL⟩ := hloop
  refine ⟨hwfL, ⟨(sF ++ sT) ++ sL, by rw [hsL, hsT, hsF]; simp only [List.append_assoc]⟩,
    by omega, hbufL_len, hbufL_mem, hlenL_len, hlenL_mem, fun z x hx hxin => ?_⟩
  have hxin' : ∀ i < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rT.1 []) ((xWires[i]?).getD 0) = x.getD i false := fun i hi => by
    have hi_mem : (xWires[i]?).getD 0 ∈ xWires := by
      rw [List.getElem?_eq_getElem (hx_len ▸ hi), Option.getD_some]; exact List.getElem_mem _
    rw [hsT, hsF, List.append_assoc,
      evalGates_pure_prefix z (gs₁ := gs) (gs₂ := sF ++ sT) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hx_mem _ hi_mem)]
    exact hxin i hi
  obtain ⟨_, hbuf_ev, honeLen⟩ := hevL z x hx hxin'
  have htake : x.take n = x := List.take_of_length_le (Nat.le_of_eq hx)
  dsimp only [restrictWord]
  rw [← htake]
  exact ⟨hbuf_ev, honeLen⟩

/-! ### Section 2.4: Pure Self-Reducing `ONP` SAT Verifier (`satSelfReduceONPRel`) -/

theorem stripOracleCircuit_pure (C : OracleCircuit.Circuit) :
    ∀ g ∈ (KannanTheorem.stripOracleCircuit C).gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
  intro g hg us
  simp only [KannanTheorem.stripOracleCircuit, List.mem_map] at hg
  obtain ⟨g₀, _, rfl⟩ := hg
  cases g₀ <;> simp [KannanTheorem.stripOracleGate]

theorem stripOracleCircuit_wellFormed {C : OracleCircuit.Circuit} (hwf : C.WellFormed) :
    (KannanTheorem.stripOracleCircuit C).WellFormed := by
  refine ⟨by simp only [KannanTheorem.stripOracleCircuit, List.length_map]; exact hwf.1, fun ⟨i, hi⟩ => ?_⟩
  simp only [KannanTheorem.stripOracleCircuit, List.length_map] at hi
  have hv := hwf.2 ⟨i, hi⟩
  simp only [KannanTheorem.stripOracleCircuit, List.getElem_map]
  cases hg : C.gates[i] <;> simp only [KannanTheorem.stripOracleGate, Gate.valid]
  all_goals simpa only [hg, Gate.valid] using hv

theorem evalPure_stripOracleCircuit (C : OracleCircuit.Circuit) (z : Word) :
    evalPure (KannanTheorem.stripOracleCircuit C) z = evalPure C z := by
  have hg : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      OracleCircuit.evalGates emptyOracle z (gs.map KannanTheorem.stripOracleGate) acc =
        OracleCircuit.evalGates emptyOracle z gs acc := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g tl ih =>
        intro acc
        have hev : (KannanTheorem.stripOracleGate g).eval emptyOracle z acc = g.eval emptyOracle z acc := by
          cases g <;> rfl
        simp only [List.map_cons, OracleCircuit.evalGates, hev, ih]
  simp only [evalPure, OracleCircuit.evaluate, KannanTheorem.stripOracleCircuit, hg]

theorem encode_stripOracleCircuit_length_le (C : OracleCircuit.Circuit) :
    (OracleCircuit.encode (KannanTheorem.stripOracleCircuit C)).length ≤ (OracleCircuit.encode C).length := by
  have hgs : ∀ gs : List OracleCircuit.Gate,
      (OracleCircuit.encodeGates (gs.map KannanTheorem.stripOracleGate)).length ≤
        (OracleCircuit.encodeGates gs).length := by
    intro gs
    induction gs with
    | nil => exact Nat.le_refl 0
    | cons g tl ih =>
        have h1 : (OracleCircuit.encodeGate (KannanTheorem.stripOracleGate g)).length ≤
            (OracleCircuit.encodeGate g).length := by
          cases g <;> simp only [KannanTheorem.stripOracleGate, OracleCircuit.encodeGate, List.length_append,
            List.length_cons, List.length_nil, OracleCircuit.unary_length] <;> omega
        simp only [List.map_cons, OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
        exact Nat.add_le_add h1 ih
  have h := hgs C.gates
  simp only [OracleCircuit.encode, KannanTheorem.stripOracleCircuit, List.length_append,
    OracleCircuit.unary_length, List.length_map]
  omega

theorem synthWitnessLen_le (S : Nat) :
    KannanTheorem.synthWitnessLen S ≤ 9 * (S + 1) ^ 2 := by
  dsimp only [KannanTheorem.synthWitnessLen]
  have h1 : S * (5 + 2 * S) ≤ (S + 1) * (7 * (S + 1)) := Nat.mul_le_mul (Nat.le_succ S) (by omega)
  have h2 : 2 * S ≤ 2 * (S + 1) ^ 2 := Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_succ S) (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos S)))
  have h3 : (S + 1) * (7 * (S + 1)) = 7 * (S + 1) ^ 2 := by rw [Nat.pow_two]; ac_rfl
  omega

private def muxWExpr (act u v : Nat) : WExpr :=
  .or (.and (.wire act) (.wire u)) (.and (.neg (.wire act)) (.wire v))

private def emitMuxList (act : Nat) (newWires oldWires : List Nat) (gs : List OracleCircuit.Gate) :
    List OracleCircuit.Gate × List Nat :=
  emitWExprList gs ((List.range newWires.length).map fun i =>
    muxWExpr act (newWires.getD i 0) (oldWires.getD i 0))

private theorem emitMuxList_spec (N : Nat) (act : Nat) (newWires oldWires : List Nat)
    (gs : List OracleCircuit.Gate) (hwf0 : PureGatesWF N gs) (hact : act < gs.length)
    (hlen_eq : newWires.length = oldWires.length)
    (hnew : ∀ w ∈ newWires, w < gs.length) (hold : ∀ w ∈ oldWires, w < gs.length) :
    let r := emitMuxList act newWires oldWires gs
    PureGatesWF N r.1 ∧
    (∃ suf, r.1 = gs ++ suf) ∧
    r.1.length ≤ gs.length + 7 * newWires.length ∧
    r.2.length = newWires.length ∧ (∀ w ∈ r.2, w < r.1.length) ∧
    ∀ (z : Word) (i : Nat), i < newWires.length →
      let vals0 := OracleCircuit.evalGates emptyOracle z gs []
      let vals1 := OracleCircuit.evalGates emptyOracle z r.1 []
      OracleCircuit.lookup vals1 ((r.2[i]?).getD 0) =
        if OracleCircuit.lookup vals0 act then
          OracleCircuit.lookup vals0 ((newWires[i]?).getD 0)
        else
          OracleCircuit.lookup vals0 ((oldWires[i]?).getD 0) := by
  let es := (List.range newWires.length).map fun i =>
    muxWExpr act (newWires.getD i 0) (oldWires.getD i 0)
  have he_wf : ∀ e ∈ es, e.wf N gs.length := fun e he => by
    simp only [es, List.mem_map, List.mem_range] at he
    obtain ⟨i, hi, rfl⟩ := he
    have hn : newWires.getD i 0 < gs.length := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact hnew _ (List.getElem_mem hi)
    have ho : oldWires.getD i 0 < gs.length := by
      have hi' : i < oldWires.length := hlen_eq ▸ hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact hold _ (List.getElem_mem hi')
    exact ⟨⟨hact, hn⟩, ⟨hact, ho⟩⟩
  have he_cost : ∀ e ∈ es, e.cost ≤ 7 := fun e he => by
    simp only [es, List.mem_map, List.mem_range] at he
    obtain ⟨_, _, rfl⟩ := he
    simp [muxWExpr, WExpr.cost]
  obtain ⟨hwf1, ⟨suf, hsuf⟩, hlen1, hmem1, hcost1, hev1⟩ := emitWExprList_spec N es gs 7 hwf0 he_wf he_cost
  have hlen_es : es.length = newWires.length := by simp [es]
  refine ⟨hwf1, ⟨suf, hsuf⟩, by rw [hlen_es, Nat.mul_comm] at hcost1; exact hcost1,
    hlen1.trans hlen_es, hmem1, fun z i hi => ?_⟩
  change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitWExprList gs es).1 [])
      (((emitWExprList gs es).2[i]?).getD 0) = _
  rw [hev1 z i (by rw [hlen_es]; exact hi)]
  simp only [es, List.getElem_map, List.getElem_range, muxWExpr, WExpr.eval, List.getD_eq_getElem?_getD]
  cases OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) act <;> simp

attribute [local irreducible] restrictStepCirc restrictLoopCirc muxWExpr emitMuxList

private def restrictActWiresCirc (n : Nat) (lenWires : List Nat) (gs : List OracleCircuit.Gate) :
    List OracleCircuit.Gate × List Nat :=
  emitWExprList gs ((List.range n).map fun k =>
    wOrList ((List.range (n - k)).map fun i => wAt lenWires (k + 1 + i)))

private theorem restrictActWiresCirc_spec (N n : Nat) (lenWires : List Nat) (gs : List OracleCircuit.Gate)
    (hwf0 : PureGatesWF N gs) (hlen_len : lenWires.length = n + 1)
    (hlen_mem : ∀ w ∈ lenWires, w < gs.length) :
    let r := restrictActWiresCirc n lenWires gs
    PureGatesWF N r.1 ∧
    (∃ suf, r.1 = gs ++ suf) ∧
    r.1.length ≤ gs.length + 5 * n * (n + 1) ∧
    r.2.length = n ∧ (∀ w ∈ r.2, w < r.1.length) ∧
    ∀ (z : Word) (L : Nat), L ≤ n →
      wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z gs []) lenWires L →
      ∀ k < n,
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r.1 []) ((r.2[k]?).getD 0) =
          decide (k < L) := by
  let es := (List.range n).map fun k =>
    wOrList ((List.range (n - k)).map fun i => wAt lenWires (k + 1 + i))
  have hOrSpec : ∀ k < n,
      let ls := (List.range (n - k)).map fun i => wAt lenWires (k + 1 + i)
      (wOrList ls).wf N gs.length ∧ (wOrList ls).cost ≤ ls.length * (0 + 4) + 1 ∧
        ∀ z vals, (wOrList ls).eval z vals = ls.any (·.eval z vals) := fun k hk =>
    wOrList_spec _ N gs.length 0
      (fun d hd => by
        simp only [List.mem_map, List.mem_range] at hd
        obtain ⟨i, hi, rfl⟩ := hd
        exact wAt_wf hlen_mem (hlen_len ▸ (by omega)))
      (fun d hd => by
        simp only [List.mem_map, List.mem_range] at hd
        obtain ⟨_, _, rfl⟩ := hd
        rfl)
  have he_wf : ∀ e ∈ es, e.wf N gs.length := fun e he => by
    simp only [es, List.mem_map, List.mem_range] at he
    obtain ⟨k, hk, rfl⟩ := he
    exact (hOrSpec k hk).1
  have he_cost : ∀ e ∈ es, e.cost ≤ 5 * (n + 1) := fun e he => by
    simp only [es, List.mem_map, List.mem_range] at he
    obtain ⟨k, hk, rfl⟩ := he
    have hs := (hOrSpec k hk).2.1
    rw [List.length_map, List.length_range] at hs
    exact Nat.le_trans hs (by omega)
  obtain ⟨hwf1, ⟨suf, hsuf⟩, hlen1, hmem1, hcost1, hev1⟩ := emitWExprList_spec N es gs (5 * (n + 1)) hwf0 he_wf he_cost
  have hlen_es : es.length = n := by simp [es]
  refine ⟨hwf1, ⟨suf, hsuf⟩, ?_, hlen1.trans hlen_es, hmem1, fun z L hLn honeLen k hk => ?_⟩
  · rw [hlen_es] at hcost1
    have hm : n * (5 * (n + 1)) = 5 * n * (n + 1) := by ac_rfl
    rw [hm] at hcost1
    exact hcost1
  · change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitWExprList gs es).1 [])
        (((emitWExprList gs es).2[k]?).getD 0) = _
    rw [hev1 z k (by rw [hlen_es]; exact hk)]
    simp only [es, List.getElem_map, List.getElem_range]
    rw [(hOrSpec k hk).2.2 z (OracleCircuit.evalGates emptyOracle z gs []), List.any_map]
    simp only [Function.comp_def, WExpr.eval, wAt]
    by_cases hlt : k < L
    · have hL_lt : L < n + 1 := Nat.lt_succ_of_le hLn
      have hdec : decide (k < L) = true := decide_eq_true hlt
      rw [hdec, List.any_eq_true]
      refine ⟨L - (k + 1), List.mem_range.mpr (by omega), ?_⟩
      have hidx : k + 1 + (L - (k + 1)) = L := by omega
      rw [hidx, honeLen.2 L hL_lt]
      simp
    · have hdec : decide (k < L) = false := decide_eq_false hlt
      rw [hdec, Bool.eq_false_iff]
      intro hany
      rw [List.any_eq_true] at hany
      obtain ⟨i, hi, heq⟩ := hany
      rw [List.mem_range] at hi
      rw [honeLen.2 (k + 1 + i) (by omega), decide_eq_true_eq] at heq
      omega

private def restrictGatedStepCirc (b : Bool) (n : Nat) (actBit inBit : Nat)
    (stWires bufWires lenWires : List Nat) (gs : List OracleCircuit.Gate) :
    List OracleCircuit.Gate × List Nat × List Nat × List Nat :=
  let rStep := restrictStepCirc b n inBit stWires bufWires lenWires gs
  let rSt := emitMuxList actBit rStep.2.1 stWires rStep.1
  let rBuf := emitMuxList actBit rStep.2.2.1 bufWires rSt.1
  let rLen := emitMuxList actBit rStep.2.2.2 lenWires rBuf.1
  (rLen.1, rSt.2, rBuf.2, rLen.2)

private theorem restrictGatedStepCirc_spec (b : Bool) (N n : Nat) (actBit inBit : Nat)
    (stWires bufWires lenWires : List Nat) (gs : List OracleCircuit.Gate)
    (hwf0 : PureGatesWF N gs) (hact_lt : actBit < gs.length) (hin_lt : inBit < gs.length)
    (hst_len : stWires.length = 8) (hst_mem : ∀ w ∈ stWires, w < gs.length)
    (hbuf_len : bufWires.length = n) (hbuf_mem : ∀ w ∈ bufWires, w < gs.length)
    (hlen_len : lenWires.length = n + 1) (hlen_mem : ∀ w ∈ lenWires, w < gs.length) :
    let res := restrictGatedStepCirc b n actBit inBit stWires bufWires lenWires gs
    PureGatesWF N res.1 ∧
    (∃ suf, res.1 = gs ++ suf) ∧
    res.1.length ≤ gs.length + 1370 * (n + 1) ∧
    res.2.1.length = 8 ∧ (∀ w ∈ res.2.1, w < res.1.length) ∧
    res.2.2.1.length = n ∧ (∀ w ∈ res.2.2.1, w < res.1.length) ∧
    res.2.2.2.length = n + 1 ∧ (∀ w ∈ res.2.2.2, w < res.1.length) ∧
    ∀ (z : Word) (s : Nat) (out : Word) (L : Nat),
      s < 8 → out.length = L → L ≤ n →
      wireOneHot 8 (OracleCircuit.evalGates emptyOracle z gs []) stWires s →
      (∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((bufWires[j]?).getD 0) = out.getD j false) →
      wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z gs []) lenWires L →
      let act := OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) actBit
      let bit := OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) inBit
      let vals' := OracleCircuit.evalGates emptyOracle z res.1 []
      if act then
        let step := restrictStep b s bit
        L + step.2.length ≤ n →
        wireOneHot 8 vals' res.2.1 step.1 ∧
        (∀ j < n, OracleCircuit.lookup vals' ((res.2.2.1[j]?).getD 0) = (out ++ step.2).getD j false) ∧
        wireOneHot (n + 1) vals' res.2.2.2 (L + step.2.length)
      else
        wireOneHot 8 vals' res.2.1 s ∧
        (∀ j < n, OracleCircuit.lookup vals' ((res.2.2.1[j]?).getD 0) = out.getD j false) ∧
        wireOneHot (n + 1) vals' res.2.2.2 L := by
  dsimp only [restrictGatedStepCirc]
  obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, hst1_len, hst1_mem, hbuf1_len, hbuf1_mem, hlen1_len, hlen1_mem, hev1⟩ :=
    restrictStepCirc_spec b N n inBit stWires bufWires lenWires gs hwf0 hin_lt hst_len hst_mem hbuf_len hbuf_mem hlen_len hlen_mem
  set rStep := restrictStepCirc b n inBit stWires bufWires lenWires gs
  have hle1 : gs.length ≤ rStep.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
  have hact1 : actBit < rStep.1.length := Nat.lt_of_lt_of_le hact_lt hle1
  have hst_mem1 : ∀ w ∈ stWires, w < rStep.1.length := fun w hw => Nat.lt_of_lt_of_le (hst_mem w hw) hle1
  obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hst2_len, hst2_mem, hev2⟩ :=
    emitMuxList_spec N actBit rStep.2.1 stWires rStep.1 hwf1 hact1 (hst1_len.trans hst_len.symm) hst1_mem hst_mem1
  set rSt := emitMuxList actBit rStep.2.1 stWires rStep.1
  have hle2 : rStep.1.length ≤ rSt.1.length := by rw [hs2, List.length_append]; exact Nat.le_add_right _ _
  have hact2 : actBit < rSt.1.length := Nat.lt_of_lt_of_le hact1 hle2
  have hbuf1_mem2 : ∀ w ∈ rStep.2.2.1, w < rSt.1.length := fun w hw => Nat.lt_of_lt_of_le (hbuf1_mem w hw) hle2
  have hbuf_mem2 : ∀ w ∈ bufWires, w < rSt.1.length := fun w hw => Nat.lt_of_lt_of_le (hbuf_mem w hw) (Nat.le_trans hle1 hle2)
  obtain ⟨hwf3, ⟨s3, hs3⟩, hlen3, hbuf3_len, hbuf3_mem, hev3⟩ :=
    emitMuxList_spec N actBit rStep.2.2.1 bufWires rSt.1 hwf2 hact2 (hbuf1_len.trans hbuf_len.symm) hbuf1_mem2 hbuf_mem2
  set rBuf := emitMuxList actBit rStep.2.2.1 bufWires rSt.1
  have hle3 : rSt.1.length ≤ rBuf.1.length := by rw [hs3, List.length_append]; exact Nat.le_add_right _ _
  have hact3 : actBit < rBuf.1.length := Nat.lt_of_lt_of_le hact2 hle3
  have hlen1_mem3 : ∀ w ∈ rStep.2.2.2, w < rBuf.1.length := fun w hw => Nat.lt_of_lt_of_le (hlen1_mem w hw) (Nat.le_trans hle2 hle3)
  have hlen_mem3 : ∀ w ∈ lenWires, w < rBuf.1.length := fun w hw => Nat.lt_of_lt_of_le (hlen_mem w hw) (Nat.le_trans hle1 (Nat.le_trans hle2 hle3))
  obtain ⟨hwf4, ⟨s4, hs4⟩, hlen4, hlen4_len, hlen4_mem, hev4⟩ :=
    emitMuxList_spec N actBit rStep.2.2.2 lenWires rBuf.1 hwf3 hact3 (hlen1_len.trans hlen_len.symm) hlen1_mem3 hlen_mem3
  set rLen := emitMuxList actBit rStep.2.2.2 lenWires rBuf.1
  have hle4 : rBuf.1.length ≤ rLen.1.length := by rw [hs4, List.length_append]; exact Nat.le_add_right _ _
  have hst2_mem4 : ∀ w ∈ rSt.2, w < rLen.1.length := fun w hw => Nat.lt_of_lt_of_le (hst2_mem w hw) (Nat.le_trans hle3 hle4)
  have hbuf3_mem4 : ∀ w ∈ rBuf.2, w < rLen.1.length := fun w hw => Nat.lt_of_lt_of_le (hbuf3_mem w hw) hle4
  refine ⟨hwf4, ⟨s1 ++ s2 ++ s3 ++ s4, by rw [hs4, hs3, hs2, hs1]; simp only [List.append_assoc]⟩,
    ?_, hst2_len.trans hst1_len, hst2_mem4, hbuf3_len.trans hbuf1_len, hbuf3_mem4, hlen4_len.trans hlen1_len, hlen4_mem,
    fun z s out L hs hout hLn honeSt hbufEv honeLen => ?_⟩
  · rw [hst1_len] at hlen2
    rw [hbuf1_len] at hlen3
    rw [hlen1_len] at hlen4
    omega
  · have hact_eq1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rStep.1 []) actBit =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) actBit := by
      rw [hs1]; exact evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hact_lt)
    have hact_eq2 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rSt.1 []) actBit =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) actBit := by
      rw [hs2, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hact1), hact_eq1]
    have hact_eq3 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rBuf.1 []) actBit =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) actBit := by
      rw [hs3, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hact2), hact_eq2]
    have hst_stay : ∀ k < 8, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rLen.1 []) ((rSt.2[k]?).getD 0) =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rSt.1 []) ((rSt.2[k]?).getD 0) := fun k hk => by
      have hmem : (rSt.2[k]?).getD 0 ∈ rSt.2 := by
        rw [List.getElem?_eq_getElem (by rw [hst2_len, hst1_len]; exact hk), Option.getD_some]; exact List.getElem_mem _
      rw [hs4, hs3, List.append_assoc]
      exact evalGates_pure_prefix z (gs₁ := rSt.1) (gs₂ := s3 ++ s4) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hst2_mem _ hmem)
    have hbuf_stay : ∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rLen.1 []) ((rBuf.2[j]?).getD 0) =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rBuf.1 []) ((rBuf.2[j]?).getD 0) := fun j hj => by
      have hmem : (rBuf.2[j]?).getD 0 ∈ rBuf.2 := by
        rw [List.getElem?_eq_getElem (by rw [hbuf3_len, hbuf1_len]; exact hj), Option.getD_some]; exact List.getElem_mem _
      rw [hs4]
      exact evalGates_pure_prefix z (gs₁ := rBuf.1) (gs₂ := s4) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hbuf3_mem _ hmem)
    have hst0_eq2 : ∀ k < 8, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rStep.1 []) ((stWires[k]?).getD 0) =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((stWires[k]?).getD 0) := fun k hk => by
      have hmem : (stWires[k]?).getD 0 ∈ stWires := by
        rw [List.getElem?_eq_getElem (hst_len ▸ hk), Option.getD_some]; exact List.getElem_mem _
      rw [hs1]; exact evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hst_mem _ hmem)
    have hbuf0_eq2 : ∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rSt.1 []) ((bufWires[j]?).getD 0) =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((bufWires[j]?).getD 0) := fun j hj => by
      have hmem : (bufWires[j]?).getD 0 ∈ bufWires := by
        rw [List.getElem?_eq_getElem (hbuf_len ▸ hj), Option.getD_some]; exact List.getElem_mem _
      rw [hs2, hs1, List.append_assoc]
      exact evalGates_pure_prefix z (gs₁ := gs) (gs₂ := s1 ++ s2) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hbuf_mem _ hmem)
    have hbuf1_eq2 : ∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rSt.1 []) ((rStep.2.2.1[j]?).getD 0) =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rStep.1 []) ((rStep.2.2.1[j]?).getD 0) := fun j hj => by
      have hmem : (rStep.2.2.1[j]?).getD 0 ∈ rStep.2.2.1 := by
        rw [List.getElem?_eq_getElem (hbuf1_len ▸ hj), Option.getD_some]; exact List.getElem_mem _
      rw [hs2]; exact evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hbuf1_mem _ hmem)
    have hlen0_eq3 : ∀ k < n + 1, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rBuf.1 []) ((lenWires[k]?).getD 0) =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((lenWires[k]?).getD 0) := fun k hk => by
      have hmem : (lenWires[k]?).getD 0 ∈ lenWires := by
        rw [List.getElem?_eq_getElem (hlen_len ▸ hk), Option.getD_some]; exact List.getElem_mem _
      rw [hs3, hs2, hs1, List.append_assoc, List.append_assoc]
      exact evalGates_pure_prefix z (gs₁ := gs) (gs₂ := s1 ++ (s2 ++ s3)) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hlen_mem _ hmem)
    have hlen1_eq3 : ∀ k < n + 1, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rBuf.1 []) ((rStep.2.2.2[k]?).getD 0) =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rStep.1 []) ((rStep.2.2.2[k]?).getD 0) := fun k hk => by
      have hmem : (rStep.2.2.2[k]?).getD 0 ∈ rStep.2.2.2 := by
        rw [List.getElem?_eq_getElem (hlen1_len ▸ hk), Option.getD_some]; exact List.getElem_mem _
      rw [hs3, hs2, List.append_assoc]
      exact evalGates_pure_prefix z (gs₁ := rStep.1) (gs₂ := s2 ++ s3) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hlen1_mem _ hmem)
    split_ifs with hact
    · intro hLstep
      have hsp := hev1 z s out L hs hout hLn honeSt hbufEv honeLen hLstep
      refine ⟨⟨hst2_len.trans hst1_len, fun k hk => ?_⟩, fun j hj => ?_, ⟨hlen4_len.trans hlen1_len, fun k hk => ?_⟩⟩
      · rw [hst_stay k hk, hev2 z k (by rw [hst1_len]; exact hk), hact_eq1, hact]
        exact hsp.1.2 k hk
      · rw [hbuf_stay j hj, hev3 z j (by rw [hbuf1_len]; exact hj), hact_eq2, hact, hbuf1_eq2 j hj]
        exact hsp.2.1 j hj
      · rw [hev4 z k (by rw [hlen1_len]; exact hk), hact_eq3, hact, hlen1_eq3 k hk]
        exact hsp.2.2.2 k hk
    · have hact_f : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) actBit = false :=
        Bool.eq_false_iff.mpr hact
      refine ⟨⟨hst2_len.trans hst1_len, fun k hk => ?_⟩, fun j hj => ?_, ⟨hlen4_len.trans hlen1_len, fun k hk => ?_⟩⟩
      · rw [hst_stay k hk, hev2 z k (by rw [hst1_len]; exact hk), hact_eq1, hact_f, hst0_eq2 k hk]
        exact honeSt.2 k hk
      · rw [hbuf_stay j hj, hev3 z j (by rw [hbuf1_len]; exact hj), hact_eq2, hact_f, hbuf0_eq2 j hj]
        exact hbufEv j hj
      · rw [hev4 z k (by rw [hlen1_len]; exact hk), hact_eq3, hact_f, hlen0_eq3 k hk]
        exact honeLen.2 k hk

private def restrictGatedLoopCirc (b : Bool) (n : Nat) (actWires xWires : List Nat) (fW tW : Nat)
    (gs : List OracleCircuit.Gate) :
    Nat → List OracleCircuit.Gate × List Nat × List Nat × List Nat
  | 0 => (gs, [fW, fW, fW, fW, fW, fW, tW, fW], List.replicate n fW, tW :: List.replicate n fW)
  | k + 1 =>
      let prev := restrictGatedLoopCirc b n actWires xWires fW tW gs k
      restrictGatedStepCirc b n ((actWires[k]?).getD 0) ((xWires[k]?).getD 0) prev.2.1 prev.2.2.1 prev.2.2.2 prev.1

private theorem restrictGatedLoopCirc_spec (b : Bool) (N n : Nat) (actWires xWires : List Nat) (fW tW : Nat)
    (gs : List OracleCircuit.Gate) (hwf0 : PureGatesWF N gs)
    (hact_len : actWires.length = n) (hact_mem : ∀ w ∈ actWires, w < gs.length)
    (hx_len : xWires.length = n) (hx_mem : ∀ w ∈ xWires, w < gs.length)
    (hfW : fW < gs.length) (htW : tW < gs.length)
    (hfW_ev : ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) fW = false)
    (htW_ev : ∀ z : Word, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) tW = true) :
    ∀ k : Nat, k ≤ n →
      let res := restrictGatedLoopCirc b n actWires xWires fW tW gs k
      PureGatesWF N res.1 ∧
      (∃ suf, res.1 = gs ++ suf) ∧
      res.1.length ≤ gs.length + k * (1370 * (n + 1)) ∧
      res.2.1.length = 8 ∧ (∀ w ∈ res.2.1, w < res.1.length) ∧
      res.2.2.1.length = n ∧ (∀ w ∈ res.2.2.1, w < res.1.length) ∧
      res.2.2.2.length = n + 1 ∧ (∀ w ∈ res.2.2.2, w < res.1.length) ∧
      ∀ (z : Word) (x : Word) (L_in : Nat), x.length = n → L_in ≤ n →
        (∀ i < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((actWires[i]?).getD 0) = decide (i < L_in)) →
        (∀ i < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((xWires[i]?).getD 0) = x.getD i false) →
        let run := restrictRun b 6 (x.take (min k L_in))
        let vals := OracleCircuit.evalGates emptyOracle z res.1 []
        wireOneHot 8 vals res.2.1 run.1 ∧
        (∀ j < n, OracleCircuit.lookup vals ((res.2.2.1[j]?).getD 0) = run.2.getD j false) ∧
        wireOneHot (n + 1) vals res.2.2.2 run.2.length
  | 0, _ => by
      refine ⟨hwf0, ⟨[], by simp [restrictGatedLoopCirc]⟩, by simp [restrictGatedLoopCirc],
        by simp [restrictGatedLoopCirc], fun w hw => ?_,
        by simp [restrictGatedLoopCirc], fun w hw => ?_,
        by simp [restrictGatedLoopCirc], fun w hw => ?_,
        fun z x L_in _ _ _ _ => ?_⟩
      · simp only [restrictGatedLoopCirc, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      · simp only [restrictGatedLoopCirc, List.mem_replicate] at hw
        obtain ⟨_, rfl⟩ := hw; exact hfW
      · simp only [restrictGatedLoopCirc, List.mem_cons, List.mem_replicate] at hw
        rcases hw with rfl | ⟨_, rfl⟩ <;> assumption
      · simp only [Nat.zero_min, List.take_zero, restrictRun, restrictGatedLoopCirc]
        refine ⟨⟨rfl, fun j hj => ?_⟩, fun j hj => ?_, ⟨by simp, fun k hk => ?_⟩⟩
        · rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _
          all_goals try exact absurd hj (by omega)
          all_goals simp [hfW_ev z, htW_ev z]
        · rw [List.getElem?_eq_getElem (by simp; exact hj), Option.getD_some, List.getElem_replicate]
          exact hfW_ev z
        · rcases k with _ | k'
          · simp [htW_ev z]
          · have hk' : k' < n := by omega
            rw [List.getElem?_cons_succ, List.getElem?_eq_getElem (by simp; exact hk'), Option.getD_some,
              List.getElem_replicate]
            simp [hfW_ev z]
  | k + 1, hkn => by
      have ih := restrictGatedLoopCirc_spec b N n actWires xWires fW tW gs hwf0 hact_len hact_mem hx_len hx_mem hfW htW hfW_ev htW_ev k (Nat.le_of_lt hkn)
      obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, hst1_len, hst1_mem, hbuf1_len, hbuf1_mem, hlen1_len, hlen1_mem, hev1⟩ := ih
      have hstep_eq : restrictGatedLoopCirc b n actWires xWires fW tW gs (k + 1) =
          restrictGatedStepCirc b n ((actWires[k]?).getD 0) ((xWires[k]?).getD 0)
            (restrictGatedLoopCirc b n actWires xWires fW tW gs k).2.1
            (restrictGatedLoopCirc b n actWires xWires fW tW gs k).2.2.1
            (restrictGatedLoopCirc b n actWires xWires fW tW gs k).2.2.2
            (restrictGatedLoopCirc b n actWires xWires fW tW gs k).1 := rfl
      rw [hstep_eq]
      set prev := restrictGatedLoopCirc b n actWires xWires fW tW gs k
      have hle1 : gs.length ≤ prev.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
      have hact_memk : (actWires[k]?).getD 0 ∈ actWires := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _
      have hin_memk : (xWires[k]?).getD 0 ∈ xWires := by
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]; exact List.getElem_mem _
      have hact1 : (actWires[k]?).getD 0 < prev.1.length := Nat.lt_of_lt_of_le (hact_mem _ hact_memk) hle1
      have hin1 : (xWires[k]?).getD 0 < prev.1.length := Nat.lt_of_lt_of_le (hx_mem _ hin_memk) hle1
      have hsp := restrictGatedStepCirc_spec b N n ((actWires[k]?).getD 0) ((xWires[k]?).getD 0)
        prev.2.1 prev.2.2.1 prev.2.2.2 prev.1
        hwf1 hact1 hin1 hst1_len hst1_mem hbuf1_len hbuf1_mem hlen1_len hlen1_mem
      obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hst2_len, hst2_mem, hbuf2_len, hbuf2_mem, hlen2_len, hlen2_mem, hev2⟩ := hsp
      have hmul : (k + 1) * (1370 * (n + 1)) = k * (1370 * (n + 1)) + 1370 * (n + 1) := Nat.succ_mul k _
      have hlen_bound : prev.1.length + 1370 * (n + 1) ≤ gs.length + (k + 1) * (1370 * (n + 1)) := by
        rw [hmul]; omega
      refine ⟨hwf2, ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩,
        Nat.le_trans hlen2 hlen_bound,
        hst2_len, hst2_mem, hbuf2_len, hbuf2_mem, hlen2_len, hlen2_mem, fun z x L_in hx hLn hact_in hxin => ?_⟩
      obtain ⟨honeSt1, hbuf1_ev, honeLen1⟩ := hev1 z x L_in hx hLn hact_in hxin
      have hact_prev : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 []) ((actWires[k]?).getD 0) =
          decide (k < L_in) := by
        rw [hs1, evalGates_pure_prefix z (gs₁ := gs) (gs₂ := s1) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hact_mem _ hact_memk),
          hact_in k (by omega)]
      have hbit_prev : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 []) ((xWires[k]?).getD 0) =
          x.getD k false := by
        rw [hs1, evalGates_pure_prefix z (gs₁ := gs) (gs₂ := s1) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hx_mem _ hin_memk),
          hxin k (by omega)]
      have hrun_bnd := restrictRun_length_le b (s := 6) (by decide) (x.take (min k L_in))
      have hpot6 : restrictStatePot 6 = 0 := rfl
      have htake_len : (x.take (min k L_in)).length ≤ n := by
        rw [List.length_take, hx]; exact Nat.min_le_right _ _
      have hL_le : (restrictRun b 6 (x.take (min k L_in))).2.length ≤ n := by omega
      have hev_inst := hev2 z (restrictRun b 6 (x.take (min k L_in))).1 (restrictRun b 6 (x.take (min k L_in))).2
        (restrictRun b 6 (x.take (min k L_in))).2.length hrun_bnd.1 rfl hL_le honeSt1 hbuf1_ev honeLen1
      dsimp only at hev_inst
      rw [hact_prev] at hev_inst
      by_cases hkL : k < L_in
      · have hmin0 : min k L_in = k := Nat.min_eq_left (Nat.le_of_lt hkL)
        have hmin1 : min (k + 1) L_in = k + 1 := Nat.min_eq_left hkL
        simp only [decide_eq_true hkL, ↓reduceIte] at hev_inst
        rw [hmin1]
        have htake_split : x.take (k + 1) = x.take k ++ [x.getD k false] := by
          have hk_lt : k < x.length := by omega
          rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
        have hrun_eq : restrictRun b 6 (x.take (k + 1)) =
            let run := restrictRun b 6 (x.take k)
            let step := restrictStep b run.1 (x.getD k false)
            (step.1, run.2 ++ step.2) := by
          rw [htake_split, restrictRun_append]
          dsimp only [restrictRun]; simp only [List.append_nil]
        have hrun_bnd1 := restrictRun_length_le b (s := 6) (by decide) (x.take (k + 1))
        have htake1_len : (x.take (k + 1)).length ≤ n := by rw [List.length_take, hx]; exact Nat.min_le_right _ _
        have hlen_step_le : (restrictRun b 6 (x.take (min k L_in))).2.length +
            (restrictStep b (restrictRun b 6 (x.take (min k L_in))).1
              (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 []) ((xWires[k]?).getD 0))).2.length ≤ n := by
          rw [hbit_prev, hmin0]
          have hlen_eq : (restrictRun b 6 (x.take (k + 1))).2.length =
              (restrictRun b 6 (x.take k)).2.length + (restrictStep b (restrictRun b 6 (x.take k)).1 (x.getD k false)).2.length := by
            have hc := congrArg (fun p => p.2.length) hrun_eq
            simpa only [List.length_append] using hc
          omega
        have hfin := hev_inst hlen_step_le
        rw [hmin0, hbit_prev] at hfin
        rw [hrun_eq]
        dsimp only
        rw [List.length_append]
        exact hfin
      · have hmin0 : min k L_in = L_in := Nat.min_eq_right (by omega)
        have hmin1 : min (k + 1) L_in = L_in := Nat.min_eq_right (by omega)
        simp only [decide_eq_false hkL, Bool.false_eq_true, ↓reduceIte] at hev_inst
        rw [hmin1]
        rw [hmin0] at hev_inst
        exact hev_inst

attribute [local irreducible] restrictActWiresCirc restrictGatedLoopCirc

def restrictWordSliceCirc (b : Bool) (n : Nat) (xWires lenWires : List Nat) (gs : List OracleCircuit.Gate) :
    List OracleCircuit.Gate × List Nat × List Nat :=
  let rF := emitWExpr gs (.const false)
  let rT := emitWExpr rF.1 (.const true)
  let rAct := restrictActWiresCirc n lenWires rT.1
  let res := restrictGatedLoopCirc b n rAct.2 xWires rF.2 rT.2 rAct.1 n
  (res.1, res.2.2.1, res.2.2.2)

theorem restrictWordSliceCirc_spec (b : Bool) (N n : Nat) (xWires lenWires : List Nat)
    (gs : List OracleCircuit.Gate) (hwf0 : PureGatesWF N gs)
    (hx_len : xWires.length = n) (hx_mem : ∀ w ∈ xWires, w < gs.length)
    (hlen_len : lenWires.length = n + 1) (hlen_mem : ∀ w ∈ lenWires, w < gs.length) :
    let res := restrictWordSliceCirc b n xWires lenWires gs
    PureGatesWF N res.1 ∧
    (∃ suf, res.1 = gs ++ suf) ∧
    res.1.length ≤ gs.length + 1377 * (n + 1) ^ 2 ∧
    res.2.1.length = n ∧ (∀ w ∈ res.2.1, w < res.1.length) ∧
    res.2.2.length = n + 1 ∧ (∀ w ∈ res.2.2, w < res.1.length) ∧
    ∀ (z : Word) (x : Word) (L_in : Nat), x.length = n → L_in ≤ n →
      (∀ i < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((xWires[i]?).getD 0) = x.getD i false) →
      wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z gs []) lenWires L_in →
      let rw := restrictWord b (x.take L_in)
      let vals := OracleCircuit.evalGates emptyOracle z res.1 []
      (∀ j < n, OracleCircuit.lookup vals ((res.2.1[j]?).getD 0) = rw.getD j false) ∧
      wireOneHot (n + 1) vals res.2.2 rw.length := by
  dsimp only [restrictWordSliceCirc]
  obtain ⟨hwfF, ⟨sF, hsF⟩, hlenF, hfW, hevF⟩ := emitWExpr_spec N (.const false) gs hwf0 trivial
  set rF := emitWExpr gs (.const false)
  obtain ⟨hwfT, ⟨sT, hsT⟩, hlenT, htW, hevT⟩ := emitWExpr_spec N (.const true) rF.1 hwfF trivial
  set rT := emitWExpr rF.1 (.const true)
  have hleF : gs.length ≤ rF.1.length := by rw [hsF, List.length_append]; exact Nat.le_add_right _ _
  have hleT : rF.1.length ≤ rT.1.length := by rw [hsT, List.length_append]; exact Nat.le_add_right _ _
  have hle0T : gs.length ≤ rT.1.length := Nat.le_trans hleF hleT
  have hlenT' : rT.1.length ≤ gs.length + 2 := by
    have c1 : (WExpr.const false).cost = 1 := rfl
    have c2 : (WExpr.const true).cost = 1 := rfl
    omega
  obtain ⟨hwfA, ⟨sA, hsA⟩, hlenA, hact_len, hact_mem, hevA⟩ :=
    restrictActWiresCirc_spec N n lenWires rT.1 hwfT hlen_len (fun w hw => Nat.lt_of_lt_of_le (hlen_mem w hw) hle0T)
  set rAct := restrictActWiresCirc n lenWires rT.1
  have hleTA : rT.1.length ≤ rAct.1.length := by rw [hsA, List.length_append]; exact Nat.le_add_right _ _
  have hle0A : gs.length ≤ rAct.1.length := Nat.le_trans hle0T hleTA
  have hloop := restrictGatedLoopCirc_spec b N n rAct.2 xWires rF.2 rT.2 rAct.1 hwfA
    hact_len hact_mem hx_len (fun w hw => Nat.lt_of_lt_of_le (hx_mem w hw) hle0A)
    (Nat.lt_of_lt_of_le hfW (Nat.le_trans hleT hleTA)) (Nat.lt_of_lt_of_le htW hleTA)
    (fun z => by
      rw [hsA, hsT, List.append_assoc,
        evalGates_pure_prefix z (gs₁ := rF.1) (gs₂ := sT ++ sA) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hfW)]
      exact hevF z)
    (fun z => by
      rw [hsA, evalGates_pure_prefix z (gs₁ := rT.1) (gs₂ := sA) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact htW)]
      exact hevT z) n (Nat.le_refl n)
  obtain ⟨hwfL, ⟨sL, hsL⟩, hlenL, _, _, hbufL_len, hbufL_mem, hlenL_len, hlenL_mem, hevL⟩ := hloop
  refine ⟨hwfL, ⟨((sF ++ sT) ++ sA) ++ sL, by rw [hsL, hsA, hsT, hsF]; simp only [List.append_assoc]⟩,
    ?_, hbufL_len, hbufL_mem, hlenL_len, hlenL_mem, fun z x L_in hx hLn hxin honeLen => ?_⟩
  · have hmul1 : n * (1370 * (n + 1)) ≤ 1370 * (n + 1) ^ 2 := by
      rw [Nat.pow_two, ← Nat.mul_assoc, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right (n + 1) (by rw [Nat.mul_comm n 1370]; exact Nat.mul_le_mul_left 1370 (Nat.le_succ n))
    have hmul2 : 5 * n * (n + 1) ≤ 5 * (n + 1) ^ 2 := by
      rw [Nat.pow_two, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 (Nat.le_succ n))
    have hsq2 : 2 ≤ 2 * (n + 1) ^ 2 := Nat.mul_le_mul_left 2 (Nat.one_le_pow 2 _ (Nat.succ_pos n))
    clear * - hlenT' hlenA hlenL hmul1 hmul2 hsq2; omega
  · have hxin' : ∀ i < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rAct.1 []) ((xWires[i]?).getD 0) = x.getD i false := fun i hi => by
      have hi_mem : (xWires[i]?).getD 0 ∈ xWires := by
        rw [List.getElem?_eq_getElem (hx_len ▸ hi), Option.getD_some]; exact List.getElem_mem _
      rw [hsA, hsT, hsF, List.append_assoc, List.append_assoc,
        evalGates_pure_prefix z (gs₁ := gs) (gs₂ := sF ++ (sT ++ sA)) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hx_mem _ hi_mem)]
      exact hxin i hi
    have honeLenT : wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z rT.1 []) lenWires L_in := by
      refine ⟨honeLen.1, fun k hk => ?_⟩
      have hk_mem : (lenWires[k]?).getD 0 ∈ lenWires := by
        rw [List.getElem?_eq_getElem (hlen_len ▸ hk), Option.getD_some]; exact List.getElem_mem _
      rw [hsT, hsF, List.append_assoc,
        evalGates_pure_prefix z (gs₁ := gs) (gs₂ := sF ++ sT) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hlen_mem _ hk_mem)]
      exact honeLen.2 k hk
    have hact_in : ∀ i < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rAct.1 []) ((rAct.2[i]?).getD 0) = decide (i < L_in) :=
      hevA z L_in hLn honeLenT
    obtain ⟨_, hbuf_ev, hone_ev⟩ := hevL z x L_in hx hLn hact_in hxin'
    have hmin : min n L_in = L_in := Nat.min_eq_right hLn
    dsimp only [restrictWord]
    rw [← hmin]
    exact ⟨hbuf_ev, hone_ev⟩

attribute [local irreducible] restrictWordSliceCirc

def sliceEval (S l : Nat) (w cur : Word) : Bool :=
  let W := KannanTheorem.synthWitnessLen S
  evalPure (KannanTheorem.witnessToCircuit l S ((w.drop (l * W)).take W)) (cur.take l)

def satSelfReduceStep (S : Nat) (w cur : Word) : Word × Bool :=
  let cur0 := restrictWord false cur
  let cur1 := restrictWord true cur
  let b0 := sliceEval S cur0.length w cur0
  (if b0 then cur0 else cur1, !b0)

def satSelfReduceLoop (S : Nat) (w : Word) : Nat → Word → Word × Word
  | 0, cur => (cur, [])
  | t + 1, cur =>
      let r1 := satSelfReduceLoop S w t cur
      let st := satSelfReduceStep S w r1.1
      (st.1, r1.2 ++ [st.2])

def satSelfReduceONPRel (S_fn : Nat → Nat) (x w : Word) : Bool :=
  satWordVerifier x (satSelfReduceLoop (S_fn x.length) w x.length x).2

theorem satSelfReduceLoop_length_le (S : Nat) (w : Word) (t : Nat) (cur : Word) :
    (satSelfReduceLoop S w t cur).1.length ≤ cur.length ∧
    (satSelfReduceLoop S w t cur).2.length = t := by
  induction t with
  | zero => simp [satSelfReduceLoop]
  | succ t ih =>
      dsimp only [satSelfReduceLoop, satSelfReduceStep]
      rw [List.length_append, List.length_singleton, ih.2]
      refine ⟨?_, rfl⟩
      split_ifs
      · exact Nat.le_trans (restrictWord_length_le false _) ih.1
      · exact Nat.le_trans (restrictWord_length_le true _) ih.1

theorem satSelfReduceLoop_append (S : Nat) (w : Word) (k₁ k₂ : Nat) (cur : Word) :
    satSelfReduceLoop S w (k₁ + k₂) cur =
      let r1 := satSelfReduceLoop S w k₁ cur
      let r2 := satSelfReduceLoop S w k₂ r1.1
      (r2.1, r1.2 ++ r2.2) := by
  induction k₂ with
  | zero => simp [satSelfReduceLoop]
  | succ k₂ ih =>
      rw [← Nat.add_assoc]
      dsimp only [satSelfReduceLoop]
      rw [ih]
      simp only [List.append_assoc]

theorem satWordVerifier_sound (x a : Word) (h : satWordVerifier x a = true) :
    SATCertificate.satWord x = true := by
  dsimp only [satWordVerifier, SATCertificate.satWord] at h ⊢
  cases hd : SATCertificate.decodeFormula x with
  | none => simp [hd] at h
  | some p =>
      rcases p with ⟨_, f⟩
      simp only [hd] at h ⊢
      exact (FiniteSearch.sat_iff_satisfiable f).mpr ⟨_, h⟩

theorem satSelfReduceONPRel_sound (S_fn : Nat → Nat) (x w : Word)
    (h : satSelfReduceONPRel S_fn x w = true) :
    SATCertificate.satWord x = true :=
  satWordVerifier_sound x _ h

private theorem exists_sliceWitness_aux (n S : Nat)
    (hC : ∀ l ≤ n, ∃ C : OracleCircuit.Circuit,
      C.WellFormed ∧ C.varCount = l ∧ (OracleCircuit.encode C).length ≤ S ∧
      ∀ y : Word, y.length = l → evalPure C y = SATCertificate.satWord y) :
    ∀ k : Nat, k ≤ n + 1 →
      ∃ w : Word, w.length = k * KannanTheorem.synthWitnessLen S ∧
        ∀ l : Nat, l < k → ∀ y : Word, y.length = l → sliceEval S l w y = SATCertificate.satWord y
  | 0, _ => ⟨[], by simp, fun l hl => absurd hl (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
      obtain ⟨w₁, hw₁_len, hw₁⟩ := exists_sliceWitness_aux n S hC k (Nat.le_of_lt hk)
      obtain ⟨C, hwf, hvc, hlen, hev⟩ := hC k (by omega)
      let W := KannanTheorem.synthWitnessLen S
      let C' := KannanTheorem.stripOracleCircuit C
      have hwf' := stripOracleCircuit_wellFormed hwf
      have hvc' : C'.varCount = k := hvc
      have hlen' : (OracleCircuit.encode C').length ≤ S := Nat.le_trans (encode_stripOracleCircuit_length_le C) hlen
      have hpure' := stripOracleCircuit_pure C
      let sl := KannanTheorem.circuitToWitness S C'
      have hsl_len : sl.length = W := KannanTheorem.circuitToWitness_length S C'
      refine ⟨w₁ ++ sl, by rw [List.length_append, hw₁_len, hsl_len, Nat.succ_mul], fun l hl y hy => ?_⟩
      by_cases hlk : l < k
      · have hfit : l * W + W ≤ w₁.length := by
          rw [hw₁_len, ← Nat.succ_mul]
          exact Nat.mul_le_mul_right W hlk
        have hdrop : (w₁ ++ sl).drop (l * W) = w₁.drop (l * W) ++ sl :=
          List.drop_append_of_le_length (by omega)
        have htake : ((w₁ ++ sl).drop (l * W)).take W = (w₁.drop (l * W)).take W := by
          rw [hdrop, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
        dsimp only [sliceEval]
        change evalPure (KannanTheorem.witnessToCircuit l S (((w₁ ++ sl).drop (l * W)).take W)) (y.take l) = _
        rw [htake]
        exact hw₁ l hlk y hy
      · have hleq : l = k := by omega
        subst hleq
        have hdrop : (w₁ ++ sl).drop (l * W) = sl := by
          rw [← hw₁_len, List.drop_left]
        dsimp only [sliceEval]
        change evalPure (KannanTheorem.witnessToCircuit l S (((w₁ ++ sl).drop (l * W)).take W)) (y.take l) = _
        rw [hdrop, List.take_of_length_le (Nat.le_of_eq hsl_len),
          KannanTheorem.witnessToCircuit_circuitToWitness hwf' hvc' hlen' hpure',
          List.take_of_length_le (Nat.le_of_eq hy), evalPure_stripOracleCircuit]
        exact hev y hy

theorem exists_satSelfReduceONPWitness (n S : Nat)
    (hC : ∀ l ≤ n, ∃ C : OracleCircuit.Circuit,
      C.WellFormed ∧ C.varCount = l ∧ (OracleCircuit.encode C).length ≤ S ∧
      ∀ y : Word, y.length = l → evalPure C y = SATCertificate.satWord y) :
    ∃ w : Word, w.length = (n + 1) * KannanTheorem.synthWitnessLen S ∧
      ∀ l ≤ n, ∀ y : Word, y.length = l → sliceEval S l w y = SATCertificate.satWord y := by
  obtain ⟨w, hwlen, h⟩ := exists_sliceWitness_aux n S hC (n + 1) (Nat.le_refl _)
  exact ⟨w, hwlen, fun l hl => h l (Nat.lt_succ_of_le hl)⟩

private def castFormula {a b : Nat} (h : a = b) (g : FiniteSearch.Formula a) : FiniteSearch.Formula b :=
  h ▸ g

private theorem encodeFormula_castFormula {a b : Nat} (h : a = b) (g : FiniteSearch.Formula a) :
    SATCertificate.encodeFormula (castFormula h g) = SATCertificate.encodeFormula g := by
  subst h; rfl

private theorem satisfiable_castFormula {a b : Nat} (h : a = b) (g : FiniteSearch.Formula a) :
    FiniteSearch.Satisfiable (castFormula h g) ↔ FiniteSearch.Satisfiable g := by
  subst h; rfl

private theorem eval_castFormula {a b : Nat} (h : a = b) (g : FiniteSearch.Formula a)
    (σ : FiniteSearch.Assignment b) :
    (castFormula h g).eval σ = g.eval (fun i => σ ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

private theorem satSelfReduceLoop_preserves (n S : Nat) (w : Word)
    (hOr : ∀ l ≤ n, ∀ y : Word, y.length = l → sliceEval S l w y = SATCertificate.satWord y) :
    ∀ (k d : Nat) (g : FiniteSearch.Formula (k + d)),
      (SATCertificate.encodeFormula g).length ≤ n → FiniteSearch.Satisfiable g →
      let r := satSelfReduceLoop S w k (SATCertificate.encodeFormula g)
      ∃ g' : FiniteSearch.Formula d,
        r.1 = SATCertificate.encodeFormula g' ∧
        FiniteSearch.Satisfiable g' ∧
        r.2.length = k ∧
        ∀ (σ' : FiniteSearch.Assignment d) (tail : Word),
          g'.eval σ' = g.eval (fun i : Fin (k + d) =>
            if _ : i.val < k then (r.2 ++ tail).getD i.val false else σ' ⟨i.val - k, by omega⟩)
  | 0, d, g, _, hsat => by
      refine ⟨castFormula (Nat.zero_add d) g, encodeFormula_castFormula (Nat.zero_add d) g |>.symm,
        (satisfiable_castFormula (Nat.zero_add d) g).mpr hsat, rfl, fun σ' _ => ?_⟩
      rw [eval_castFormula]
      apply congrArg g.eval
      funext ⟨i, hi⟩
      simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  | k + 1, d, g, hlen, hsat => by
      have hkd : k + 1 + d = k + (d + 1) := by omega
      let g₀ := castFormula hkd g
      have hlen₀ : (SATCertificate.encodeFormula g₀).length ≤ n := by
        rw [encodeFormula_castFormula]; exact hlen
      have hsat₀ : FiniteSearch.Satisfiable g₀ := (satisfiable_castFormula hkd g).mpr hsat
      have ih := satSelfReduceLoop_preserves n S w hOr k (d + 1) g₀ hlen₀ hsat₀
      obtain ⟨g₁, hg₁, hsat₁, hasg₁_len, hev₁⟩ := ih
      rw [encodeFormula_castFormula] at hg₁ hasg₁_len hev₁
      have hlen₁ : (SATCertificate.encodeFormula g₁).length ≤ n := by
        rw [← hg₁]
        exact Nat.le_trans (satSelfReduceLoop_length_le S w k (SATCertificate.encodeFormula g)).1 hlen
      have hr0 : restrictWord false (SATCertificate.encodeFormula g₁) = SATCertificate.encodeFormula (g₁.restrict false) :=
        restrictWord_encodeFormula false g₁
      have hr1 : restrictWord true (SATCertificate.encodeFormula g₁) = SATCertificate.encodeFormula (g₁.restrict true) :=
        restrictWord_encodeFormula true g₁
      have hlen0 : (SATCertificate.encodeFormula (g₁.restrict false)).length ≤ n := by
        rw [← hr0]; exact Nat.le_trans (restrictWord_length_le false _) hlen₁
      have hb0_eq : sliceEval S (restrictWord false (SATCertificate.encodeFormula g₁)).length w
            (restrictWord false (SATCertificate.encodeFormula g₁)) =
          FiniteSearch.sat (g₁.restrict false) := by
        rw [hr0, hOr _ hlen0 _ rfl, SATCertificate.satWord_encodeFormula]
      have hsat_disj := (FiniteSearch.satisfiable_restrict_iff g₁).mp hsat₁
      dsimp only [satSelfReduceLoop, satSelfReduceStep]
      rw [hg₁, hb0_eq]
      by_cases hb0 : FiniteSearch.sat (g₁.restrict false) = true
      · have hsat0 : FiniteSearch.Satisfiable (g₁.restrict false) :=
          (FiniteSearch.sat_iff_satisfiable (g₁.restrict false)).mp hb0
        rw [hb0]
        simp only [↓reduceIte, hr0]
        refine ⟨g₁.restrict false, rfl, hsat0, by rw [List.length_append, List.length_singleton, hasg₁_len],
          fun σ' tail => ?_⟩
        rw [FiniteSearch.Formula.eval_restrict, hev₁ (FiniteSearch.extend false σ') ([!true] ++ tail),
          eval_castFormula]
        apply congrArg g.eval
        funext ⟨i, hi⟩
        by_cases hik : i < k
        · have hik1 : i < k + 1 := by omega
          simp only [hik, hik1, ↓reduceDIte, List.append_assoc]
        · by_cases heq : i = k
          · have hlt1 : i < k + 1 := by omega
            have hsub0 : i - k = 0 := by omega
            simp only [hik, hlt1, ↓reduceDIte]
            have hidx : (⟨i - k, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp [hsub0])
            rw [hidx, FiniteSearch.extend]
            rw [List.getD_eq_getElem?_getD, List.append_assoc, heq,
              List.getElem?_append_right (Nat.le_of_eq hasg₁_len), hasg₁_len, Nat.sub_self]
            rfl
          · have hik1 : ¬ (i < k + 1) := by omega
            simp only [hik, hik1, ↓reduceDIte]
            have hidx : (⟨i - k, by omega⟩ : Fin (d + 1)) = Fin.succ ⟨i - (k + 1), by omega⟩ := by
              ext; simp only [Fin.val_succ]; omega
            rw [hidx, FiniteSearch.extend]
            rfl
      · have hbf : FiniteSearch.sat (g₁.restrict false) = false := Bool.eq_false_iff.mpr hb0
        have hnsat0 : ¬ FiniteSearch.Satisfiable (g₁.restrict false) := fun h =>
          hb0 ((FiniteSearch.sat_iff_satisfiable (g₁.restrict false)).mpr h)
        have hsat_true : FiniteSearch.Satisfiable (g₁.restrict true) := by
          rcases hsat_disj with h0 | h1
          · exact absurd h0 hnsat0
          · exact h1
        rw [hbf]
        simp only [Bool.false_eq_true, ↓reduceIte, hr1]
        refine ⟨g₁.restrict true, rfl, hsat_true, by rw [List.length_append, List.length_singleton, hasg₁_len],
          fun σ' tail => ?_⟩
        rw [FiniteSearch.Formula.eval_restrict, hev₁ (FiniteSearch.extend true σ') ([!false] ++ tail),
          eval_castFormula]
        apply congrArg g.eval
        funext ⟨i, hi⟩
        by_cases hik : i < k
        · have hik1 : i < k + 1 := by omega
          simp only [hik, hik1, ↓reduceDIte, List.append_assoc]
        · by_cases heq : i = k
          · have hlt1 : i < k + 1 := by omega
            have hsub0 : i - k = 0 := by omega
            simp only [hik, hlt1, ↓reduceDIte]
            have hidx : (⟨i - k, by omega⟩ : Fin (d + 1)) = 0 := Fin.ext (by simp [hsub0])
            rw [hidx, FiniteSearch.extend]
            rw [List.getD_eq_getElem?_getD, List.append_assoc, heq,
              List.getElem?_append_right (Nat.le_of_eq hasg₁_len), hasg₁_len, Nat.sub_self]
            rfl
          · have hik1 : ¬ (i < k + 1) := by omega
            simp only [hik, hik1, ↓reduceDIte]
            have hidx : (⟨i - k, by omega⟩ : Fin (d + 1)) = Fin.succ ⟨i - (k + 1), by omega⟩ := by
              ext; simp only [Fin.val_succ]; omega
            rw [hidx, FiniteSearch.extend]
            rfl

theorem satSelfReduceONPRel_complete (S_fn : Nat → Nat) (n : Nat) (w : Word)
    (hOr : ∀ l ≤ n, ∀ y : Word, y.length = l → sliceEval (S_fn n) l w y = SATCertificate.satWord y) :
    ∀ x : Word, x.length = n → satSelfReduceONPRel S_fn x w = SATCertificate.satWord x := by
  intro x hx
  cases hs : SATCertificate.satWord x
  · by_contra hne
    have ht : satSelfReduceONPRel S_fn x w = true := Bool.eq_true_of_not_eq_false hne
    rw [satSelfReduceONPRel_sound S_fn x w ht] at hs
    exact Bool.noConfusion hs
  · dsimp only [SATCertificate.satWord] at hs
    rcases hdec : SATCertificate.decodeFormula x with _ | ⟨m, f⟩
    · rw [hdec] at hs; exact Bool.noConfusion hs
    · have hxsat : FiniteSearch.sat f = true := by simpa [hdec] using hs
      have hsat : FiniteSearch.Satisfiable f := (FiniteSearch.sat_iff_satisfiable f).mp hxsat
      have hxenc : SATCertificate.encodeFormula f = x := by
        simpa using (SATCertificate.decodeFormula_sound hdec).symm
      have hm_le : m ≤ n := by
        have henclen := congrArg List.length hxenc
        simp only [SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length] at henclen
        have hbody := SATCertificate.encodeBody_length_ge_two f
        omega
      have hpres := satSelfReduceLoop_preserves n (S_fn n) w hOr m 0 f
        (by rw [hxenc]; exact Nat.le_of_eq hx) hsat
      obtain ⟨g', _, hsat', hasg_len, hev'⟩ := hpres
      obtain ⟨σ₀, hσ₀⟩ := hsat'
      have hσ_eq : σ₀ = Fin.elim0 := funext fun i => i.elim0
      have hg'_true : g'.eval Fin.elim0 = true := hσ_eq ▸ hσ₀
      have hsplit := satSelfReduceLoop_append (S_fn n) w m (n - m) x
      rw [Nat.add_sub_cancel' hm_le] at hsplit
      have hasg_eq : (satSelfReduceLoop (S_fn n) w n x).2 =
          (satSelfReduceLoop (S_fn n) w m x).2 ++
            (satSelfReduceLoop (S_fn n) w (n - m) (satSelfReduceLoop (S_fn n) w m x).1).2 := by
        simpa using congrArg Prod.snd hsplit
      have htail := hev' Fin.elim0
        (satSelfReduceLoop (S_fn n) w (n - m) (satSelfReduceLoop (S_fn n) w m x).1).2
      rw [hg'_true, hxenc] at htail
      have hfev : f.eval (fun i : Fin m => (satSelfReduceLoop (S_fn n) w n x).2.getD i.val false) = true := by
        rw [htail]
        apply congrArg f.eval
        funext i
        simp only [i.isLt, ↓reduceDIte, ← hasg_eq]
      dsimp only [satSelfReduceONPRel, satWordVerifier]
      rw [hx, hdec]
      exact hfev

private theorem witnessToCircuit_drop_pad (l S D : Nat) (w : Word) :
    KannanTheorem.witnessToCircuit l S (((w ++ List.replicate D false).drop (l * KannanTheorem.synthWitnessLen S)).take (KannanTheorem.synthWitnessLen S)) =
      KannanTheorem.witnessToCircuit l S ((w.drop (l * KannanTheorem.synthWitnessLen S)).take (KannanTheorem.synthWitnessLen S)) := by
  let W := KannanTheorem.synthWitnessLen S
  by_cases hlw : l * W ≤ w.length
  · rw [List.drop_append_of_le_length hlw, List.take_append]
    by_cases htw : (w.drop (l * W)).length ≤ W
    · rw [List.take_replicate]
      exact witnessToCircuit_pad_false l S ((w.drop (l * W)).take W) _
    · have hge : W ≤ (w.drop (l * W)).length := Nat.le_of_not_ge htw
      rw [show W - (w.drop (l * W)).length = 0 from by omega, List.take_zero, List.append_nil]
  · have hlt : w.length < l * W := Nat.lt_of_not_ge hlw
    rw [List.drop_of_length_le (Nat.le_of_lt hlt), List.take_nil,
      List.drop_append, List.drop_of_length_le (Nat.le_of_lt hlt), List.nil_append,
      List.drop_replicate, List.take_replicate]
    simpa only [List.nil_append] using witnessToCircuit_pad_false l S [] (min W (D - (l * W - w.length)))

def evalWidthCircuit (S l : Nat) : OracleCircuit.Circuit :=
  KannanTheorem.stripOracleCircuit (universalEvalSliceCircuit l (KannanTheorem.synthWitnessLen S) S)

private def evalWidthGateBound (n S : Nat) : Nat :=
  8 * (n + KannanTheorem.synthWitnessLen S + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 +
    (n + KannanTheorem.synthWitnessLen S)

theorem evalWidthCircuit_spec (n S l : Nat) (hS : 0 < S) (hl : l ≤ n) :
    let W := KannanTheorem.synthWitnessLen S
    let C := evalWidthCircuit S l
    C.gates.length ≤ evalWidthGateBound n S ∧
    C.WellFormed ∧ C.varCount = l + W ∧
    (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
    ∀ cur sl : Word, cur.length ≤ n → l ≤ cur.length → sl.length = W →
      evalPure C (cur.take l ++ sl) = evalPure (KannanTheorem.witnessToCircuit l S sl) (cur.take l) := by
  intro W C
  obtain ⟨hUlen, hUwf, hUvc, hUev⟩ := universalEvalSliceCircuit_spec l W S hS
  have henc := Nat.le_trans (gates_length_le_encode C) (Nat.le_trans (encode_stripOracleCircuit_length_le _) hUlen)
  have hlin : l + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10 ≤
      n + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10 := by omega
  have hbound : 8 * (l + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 + (l + W) ≤
      evalWidthGateBound n S := by
    dsimp only [evalWidthGateBound, W]
    have hsq := Nat.pow_le_pow_left hlin 2
    dsimp only [W] at hsq
    omega
  refine ⟨Nat.le_trans henc hbound, stripOracleCircuit_wellFormed hUwf, hUvc, stripOracleCircuit_pure _,
    fun cur sl _ hlc hsl => ?_⟩
  dsimp only [C, evalWidthCircuit]
  rw [evalPure_stripOracleCircuit, hUev (cur.take l) sl (List.length_take_of_le hlc) hsl,
    List.take_of_length_le (Nat.le_of_eq hsl)]

private def evalWidthLoopCirc (n S : Nat) (bufWires : List Nat) (wSlices : List (List Nat))
    (gs : List OracleCircuit.Gate) : Nat → List OracleCircuit.Gate × List Nat
  | 0 => (gs, [])
  | k + 1 =>
      let prev := evalWidthLoopCirc n S bufWires wSlices gs k
      let sub := emitSubCircuit prev.1 (bufWires.take k ++ wSlices.getD k []) (evalWidthCircuit S k)
      (sub.1, prev.2 ++ [sub.2])

private theorem evalWidthLoopCirc_spec (N n S : Nat) (hS : 0 < S) (bufWires : List Nat)
    (wSlices : List (List Nat)) (gs : List OracleCircuit.Gate)
    (hwf0 : PureGatesWF N gs) (hbuf_len : bufWires.length = n) (hbuf_mem : ∀ w ∈ bufWires, w < gs.length)
    (hw_len : wSlices.length = n + 1)
    (hw_slice_len : ∀ l ≤ n, (wSlices.getD l []).length = KannanTheorem.synthWitnessLen S)
    (hw_mem : ∀ l ≤ n, ∀ w ∈ wSlices.getD l [], w < gs.length) :
    ∀ k : Nat, k ≤ n + 1 →
      let r := evalWidthLoopCirc n S bufWires wSlices gs k
      PureGatesWF N r.1 ∧
      (∃ suf, r.1 = gs ++ suf) ∧
      r.1.length ≤ gs.length + k * evalWidthGateBound n S ∧
      r.2.length = k ∧ (∀ w ∈ r.2, w < r.1.length) ∧
      ∀ (z : Word) (cur : Word), cur.length ≤ n →
        (∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((bufWires[j]?).getD 0) = cur.getD j false) →
        ∀ l : Nat, l < k → l ≤ cur.length →
          let sl_vals := (wSlices.getD l []).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []))
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r.1 []) ((r.2[l]?).getD 0) =
            evalPure (KannanTheorem.witnessToCircuit l S sl_vals) (cur.take l)
  | 0, _ => by
      refine ⟨hwf0, ⟨[], by simp [evalWidthLoopCirc]⟩, by simp [evalWidthLoopCirc],
        by simp [evalWidthLoopCirc], fun w hw => by simp [evalWidthLoopCirc] at hw,
        fun _ _ _ _ l hl => absurd hl (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
      have ih := evalWidthLoopCirc_spec N n S hS bufWires wSlices gs hwf0 hbuf_len hbuf_mem
        hw_len hw_slice_len hw_mem k (Nat.le_of_lt hk)
      obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, hout1_len, hout1_mem, hev1⟩ := ih
      have hstep_eq : evalWidthLoopCirc n S bufWires wSlices gs (k + 1) =
          let prev := evalWidthLoopCirc n S bufWires wSlices gs k
          let sub := emitSubCircuit prev.1 (bufWires.take k ++ wSlices.getD k []) (evalWidthCircuit S k)
          (sub.1, prev.2 ++ [sub.2]) := rfl
      rw [hstep_eq]
      set prev := evalWidthLoopCirc n S bufWires wSlices gs k
      have hk_le : k ≤ n := by omega
      have hle1 : gs.length ≤ prev.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
      obtain ⟨hCgates, hCwf, hCvc, hCpure, hCev⟩ := evalWidthCircuit_spec n S k hS hk_le
      let inW := bufWires.take k ++ wSlices.getD k []
      have hinW_len : inW.length = k + KannanTheorem.synthWitnessLen S := by
        simp only [inW, List.length_append, List.length_take_of_le (hbuf_len ▸ hk_le), hw_slice_len k hk_le]
      have hinW_mem : ∀ w ∈ inW, w < prev.1.length := fun w hw => by
        simp only [inW, List.mem_append] at hw
        rcases hw with h1 | h2
        · exact Nat.lt_of_lt_of_le (hbuf_mem w (List.mem_of_mem_take h1)) hle1
        · exact Nat.lt_of_lt_of_le (hw_mem k hk_le w h2) hle1
      obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hout2, hev2⟩ :=
        emitSubCircuit_spec N prev.1 inW (evalWidthCircuit S k) hwf1 hCwf (hCvc.trans hinW_len.symm) hCpure hinW_mem
      set sub := emitSubCircuit prev.1 inW (evalWidthCircuit S k)
      have hle2 : prev.1.length ≤ sub.1.length := by rw [hs2, List.length_append]; exact Nat.le_add_right _ _
      have hmul : (k + 1) * evalWidthGateBound n S = k * evalWidthGateBound n S + evalWidthGateBound n S :=
        Nat.succ_mul k _
      have hlen_bound : sub.1.length ≤ gs.length + (k + 1) * evalWidthGateBound n S := by
        rw [hmul]; omega
      refine ⟨hwf2, ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩, hlen_bound,
        by simp [hout1_len], fun w hw => ?_, fun z cur hcur hbuf_ev l hl hlc => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw1 | rfl
        · exact Nat.lt_of_lt_of_le (hout1_mem w hw1) hle2
        · exact hout2
      · by_cases hlk : l < k
        · have hl_mem : (prev.2[l]?).getD 0 ∈ prev.2 := by
            rw [List.getElem?_eq_getElem (hout1_len ▸ hlk), Option.getD_some]; exact List.getElem_mem _
          have hpre : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z sub.1 []) ((prev.2[l]?).getD 0) =
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 []) ((prev.2[l]?).getD 0) := by
            rw [hs2]; exact evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hout1_mem _ hl_mem)
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (hout1_len ▸ hlk), ← List.getD_eq_getElem?_getD,
            hpre, hev1 z cur hcur hbuf_ev l hlk hlc]
        · have hleq : l = k := by omega
          subst hleq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hout1_len), hout1_len,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitSubCircuit prev.1 inW (evalWidthCircuit S l)).1 [])
              (emitSubCircuit prev.1 inW (evalWidthCircuit S l)).2 = _
          rw [hev2 z]
          have hmap_in : inW.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 [])) =
              (bufWires.take l).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 [])) ++
              (wSlices.getD l []).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) := by
            simp only [inW, List.map_append]
            congr 1
            refine List.map_congr_left fun w hw => ?_
            rw [hs1]; exact evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hw_mem l hk_le w hw)
          rw [hmap_in]
          have hbuf_eq : (bufWires.take l).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 [])) =
              cur.take l := by
            refine List.ext_getElem (by rw [List.length_map, List.length_take_of_le (hbuf_len ▸ hk_le), List.length_take_of_le hlc])
              fun j hj1 hj2 => ?_
            have hj_lt : j < l := by simpa [List.length_take_of_le hlc] using hj2
            have hj_n : j < n := by omega
            have hmem : bufWires[j] ∈ bufWires := List.getElem_mem _
            simp only [List.getElem_map, List.getElem_take]
            have hpre : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 []) bufWires[j] =
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) bufWires[j] := by
              rw [hs1]; exact evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hbuf_mem _ hmem)
            have hbv := hbuf_ev j hj_n
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hbuf_len ▸ hj_n), Option.getD_some] at hbv
            rw [hpre, hbv, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hbuf_eq]
          exact hCev cur _ hcur hlc (by rw [List.length_map]; exact hw_slice_len l hk_le)

private def evalWidthSelectCirc (n S : Nat) (bufWires lenWires : List Nat) (wSlices : List (List Nat))
    (gs : List OracleCircuit.Gate) : List OracleCircuit.Gate × Nat :=
  let rLoop := evalWidthLoopCirc n S bufWires wSlices gs (n + 1)
  emitWExpr rLoop.1 (wOrList ((List.range (n + 1)).map fun l => .and (wAt lenWires l) (wAt rLoop.2 l)))

private theorem evalWidthSelectCirc_spec (N n S : Nat) (hS : 0 < S) (bufWires lenWires : List Nat)
    (wSlices : List (List Nat)) (gs : List OracleCircuit.Gate)
    (hwf0 : PureGatesWF N gs) (hbuf_len : bufWires.length = n) (hbuf_mem : ∀ w ∈ bufWires, w < gs.length)
    (hlen_len : lenWires.length = n + 1) (hlen_mem : ∀ w ∈ lenWires, w < gs.length)
    (hw_len : wSlices.length = n + 1)
    (hw_slice_len : ∀ l ≤ n, (wSlices.getD l []).length = KannanTheorem.synthWitnessLen S)
    (hw_mem : ∀ l ≤ n, ∀ w ∈ wSlices.getD l [], w < gs.length) :
    let res := evalWidthSelectCirc n S bufWires lenWires wSlices gs
    PureGatesWF N res.1 ∧
    (∃ suf, res.1 = gs ++ suf) ∧
    res.1.length ≤ gs.length + (n + 1) * evalWidthGateBound n S + 6 * (n + 1) ∧
    res.2 < res.1.length ∧
    ∀ (z : Word) (cur : Word), cur.length ≤ n →
      (∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((bufWires[j]?).getD 0) = cur.getD j false) →
      wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z gs []) lenWires cur.length →
      let sl_vals := (wSlices.getD cur.length []).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []))
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z res.1 []) res.2 =
        evalPure (KannanTheorem.witnessToCircuit cur.length S sl_vals) cur := by
  dsimp only [evalWidthSelectCirc]
  obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, hout1_len, hout1_mem, hev1⟩ :=
    evalWidthLoopCirc_spec N n S hS bufWires wSlices gs hwf0 hbuf_len hbuf_mem
      hw_len hw_slice_len hw_mem (n + 1) (Nat.le_refl _)
  set rLoop := evalWidthLoopCirc n S bufWires wSlices gs (n + 1)
  have hle1 : gs.length ≤ rLoop.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
  let es := (List.range (n + 1)).map fun l => WExpr.and (wAt lenWires l) (wAt rLoop.2 l)
  have hOr := wOrList_spec es N rLoop.1.length 1
    (fun d hd => by
      simp only [es, List.mem_map, List.mem_range] at hd
      obtain ⟨l, hl, rfl⟩ := hd
      exact ⟨wAt_wf (fun w hw => Nat.lt_of_lt_of_le (hlen_mem w hw) hle1) (hlen_len ▸ hl),
        wAt_wf hout1_mem (hout1_len ▸ hl)⟩)
    (fun d hd => by
      simp only [es, List.mem_map, List.mem_range] at hd
      obtain ⟨_, _, rfl⟩ := hd
      simp [wAt, WExpr.cost])
  obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hout2, hev2⟩ := emitWExpr_spec N (wOrList es) rLoop.1 hwf1 hOr.1
  have hcost : (wOrList es).cost ≤ 6 * (n + 1) := by
    have h1 := hOr.2.1
    rw [show es.length = n + 1 by simp [es]] at h1
    omega
  refine ⟨hwf2, ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩,
    by change (emitWExpr rLoop.1 (wOrList es)).1.length ≤ _; omega,
    hout2, fun z cur hcur hbuf_ev honeLen => ?_⟩
  change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitWExpr rLoop.1 (wOrList es)).1 [])
      (emitWExpr rLoop.1 (wOrList es)).2 = _
  rw [hev2 z, hOr.2.2 z _, List.any_map]
  simp only [Function.comp_def, WExpr.eval, wAt]
  have hlen1_pre : ∀ l < n + 1, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rLoop.1 []) ((lenWires[l]?).getD 0) =
      decide (cur.length = l) := fun l hl => by
    have hl_mem : (lenWires[l]?).getD 0 ∈ lenWires := by
      rw [List.getElem?_eq_getElem (hlen_len ▸ hl), Option.getD_some]; exact List.getElem_mem _
    rw [hs1, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hlen_mem _ hl_mem)]
    exact honeLen.2 l hl
  have hcur_lt : cur.length < n + 1 := Nat.lt_succ_of_le hcur
  have htake : cur.take cur.length = cur := List.take_of_length_le (Nat.le_refl _)
  by_cases hres : evalPure (KannanTheorem.witnessToCircuit cur.length S
      ((wSlices.getD cur.length []).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])))) cur = true
  · rw [hres, List.any_eq_true]
    refine ⟨cur.length, List.mem_range.mpr hcur_lt, ?_⟩
    rw [hlen1_pre cur.length hcur_lt, decide_eq_true rfl, Bool.true_and,
      hev1 z cur hcur hbuf_ev cur.length hcur_lt (Nat.le_refl _), htake]
    exact hres
  · have hf : evalPure (KannanTheorem.witnessToCircuit cur.length S
        ((wSlices.getD cur.length []).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])))) cur = false :=
      Bool.eq_false_iff.mpr hres
    rw [hf, Bool.eq_false_iff]
    intro hany
    rw [List.any_eq_true] at hany
    obtain ⟨l, hl, heq⟩ := hany
    rw [List.mem_range] at hl
    rw [hlen1_pre l hl, Bool.and_eq_true, decide_eq_true_eq] at heq
    obtain ⟨rfl, hr⟩ := heq
    rw [hev1 z cur hcur hbuf_ev cur.length hl (Nat.le_refl _), htake, hf] at hr
    exact Bool.noConfusion hr

private def stepGateBound (n S : Nat) : Nat :=
  2800 * (n + 1) ^ 2 + (n + 1) * evalWidthGateBound n S

attribute [local irreducible] evalWidthLoopCirc

private def satSelfReduceBranchCirc (n S : Nat) (wSlices : List (List Nat))
    (curBuf curLen : List Nat) (gs : List OracleCircuit.Gate) :
    List OracleCircuit.Gate × List Nat × List Nat × List Nat × List Nat × Nat :=
  let r0 := restrictWordSliceCirc false n curBuf curLen gs
  let r1 := restrictWordSliceCirc true n curBuf curLen r0.1
  let rSel := evalWidthSelectCirc n S r0.2.1 r0.2.2 wSlices r1.1
  (rSel.1, r0.2.1, r0.2.2, r1.2.1, r1.2.2, rSel.2)

private def satSelfReduceStepCirc (n S : Nat) (wSlices : List (List Nat))
    (curBuf curLen : List Nat) (gs : List OracleCircuit.Gate) :
    List OracleCircuit.Gate × List Nat × List Nat × Nat :=
  let br := satSelfReduceBranchCirc n S wSlices curBuf curLen gs
  let rA := emitWExpr br.1 (.neg (.wire br.2.2.2.2.2))
  let rBuf := emitMuxList br.2.2.2.2.2 br.2.1 br.2.2.2.1 rA.1
  let rLen := emitMuxList br.2.2.2.2.2 br.2.2.1 br.2.2.2.2.1 rBuf.1
  (rLen.1, rBuf.2, rLen.2, rA.2)

private theorem satSelfReduceBranchCirc_spec (N n S : Nat) (hS : 0 < S)
    (wSlices : List (List Nat)) (curBuf curLen : List Nat) (gs : List OracleCircuit.Gate)
    (hwf0 : PureGatesWF N gs)
    (hbuf_len : curBuf.length = n) (hbuf_mem : ∀ w ∈ curBuf, w < gs.length)
    (hlen_len : curLen.length = n + 1) (hlen_mem : ∀ w ∈ curLen, w < gs.length)
    (hw_len : wSlices.length = n + 1)
    (hw_slice_len : ∀ l ≤ n, (wSlices.getD l []).length = KannanTheorem.synthWitnessLen S)
    (hw_mem : ∀ l ≤ n, ∀ w ∈ wSlices.getD l [], w < gs.length) :
    let br := satSelfReduceBranchCirc n S wSlices curBuf curLen gs
    PureGatesWF N br.1 ∧
    (∃ suf, br.1 = gs ++ suf) ∧
    br.1.length ≤ gs.length + 2754 * (n + 1) ^ 2 + (n + 1) * evalWidthGateBound n S + 6 * (n + 1) ∧
    br.2.1.length = n ∧ (∀ w ∈ br.2.1, w < br.1.length) ∧
    br.2.2.1.length = n + 1 ∧ (∀ w ∈ br.2.2.1, w < br.1.length) ∧
    br.2.2.2.1.length = n ∧ (∀ w ∈ br.2.2.2.1, w < br.1.length) ∧
    br.2.2.2.2.1.length = n + 1 ∧ (∀ w ∈ br.2.2.2.2.1, w < br.1.length) ∧
    br.2.2.2.2.2 < br.1.length ∧
    ∀ (z w : Word) (cur : Word), cur.length ≤ n →
      (∀ l ≤ n, (wSlices.getD l []).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) =
        ((w ++ List.replicate ((n + 1) * KannanTheorem.synthWitnessLen S) false).drop
          (l * KannanTheorem.synthWitnessLen S)).take (KannanTheorem.synthWitnessLen S)) →
      (∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((curBuf[j]?).getD 0) = cur.getD j false) →
      wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z gs []) curLen cur.length →
      let vals := OracleCircuit.evalGates emptyOracle z br.1 []
      (∀ j < n, OracleCircuit.lookup vals ((br.2.1[j]?).getD 0) = (restrictWord false cur).getD j false) ∧
      wireOneHot (n + 1) vals br.2.2.1 (restrictWord false cur).length ∧
      (∀ j < n, OracleCircuit.lookup vals ((br.2.2.2.1[j]?).getD 0) = (restrictWord true cur).getD j false) ∧
      wireOneHot (n + 1) vals br.2.2.2.2.1 (restrictWord true cur).length ∧
      OracleCircuit.lookup vals br.2.2.2.2.2 = sliceEval S (restrictWord false cur).length w (restrictWord false cur) := by
  dsimp only [satSelfReduceBranchCirc]
  obtain ⟨hwf0', ⟨s0, hs0⟩, hlen0, h0buf_len, h0buf_mem, h0len_len, h0len_mem, hev0⟩ :=
    restrictWordSliceCirc_spec false N n curBuf curLen gs hwf0 hbuf_len hbuf_mem hlen_len hlen_mem
  set r0 := restrictWordSliceCirc false n curBuf curLen gs
  have hle0 : gs.length ≤ r0.1.length := by rw [hs0, List.length_append]; exact Nat.le_add_right _ _
  obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, h1buf_len, h1buf_mem, h1len_len, h1len_mem, hev1⟩ :=
    restrictWordSliceCirc_spec true N n curBuf curLen r0.1 hwf0' hbuf_len
      (fun w hw => Nat.lt_of_lt_of_le (hbuf_mem w hw) hle0) hlen_len (fun w hw => Nat.lt_of_lt_of_le (hlen_mem w hw) hle0)
  set r1 := restrictWordSliceCirc true n curBuf curLen r0.1
  have hle1 : r0.1.length ≤ r1.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
  have hle01 : gs.length ≤ r1.1.length := Nat.le_trans hle0 hle1
  obtain ⟨hwfS, ⟨sS, hsS⟩, hlenS, hSel_lt, hevS⟩ :=
    evalWidthSelectCirc_spec N n S hS r0.2.1 r0.2.2 wSlices r1.1 hwf1
      h0buf_len (fun w hw => Nat.lt_of_lt_of_le (h0buf_mem w hw) hle1)
      h0len_len (fun w hw => Nat.lt_of_lt_of_le (h0len_mem w hw) hle1)
      hw_len hw_slice_len (fun l hl w hw => Nat.lt_of_lt_of_le (hw_mem l hl w hw) hle01)
  set rSel := evalWidthSelectCirc n S r0.2.1 r0.2.2 wSlices r1.1
  have hleS : r1.1.length ≤ rSel.1.length := by rw [hsS, List.length_append]; exact Nat.le_add_right _ _
  have hle0S : r0.1.length ≤ rSel.1.length := Nat.le_trans hle1 hleS
  have hs_suf : rSel.1 = gs ++ ((s0 ++ s1) ++ sS) := by
    rw [hsS, hs1, hs0]; simp only [List.append_assoc]
  have hbr_len : rSel.1.length ≤ gs.length + 2754 * (n + 1) ^ 2 + (n + 1) * evalWidthGateBound n S + 6 * (n + 1) := by
    omega
  refine ⟨hwfS, ⟨(s0 ++ s1) ++ sS, hs_suf⟩, hbr_len,
    h0buf_len, fun w hw => Nat.lt_of_lt_of_le (h0buf_mem w hw) hle0S,
    h0len_len, fun w hw => Nat.lt_of_lt_of_le (h0len_mem w hw) hle0S,
    h1buf_len, fun w hw => Nat.lt_of_lt_of_le (h1buf_mem w hw) hleS,
    h1len_len, fun w hw => Nat.lt_of_lt_of_le (h1len_mem w hw) hleS,
    hSel_lt, fun z w cur hcur hw_ev hbuf_ev honeLen => ?_⟩
  have hcur_pad : (cur ++ List.replicate (n - cur.length) false).length = n := by
    rw [List.length_append, List.length_replicate]; omega
  have hcur_take : (cur ++ List.replicate (n - cur.length) false).take cur.length = cur := by
    rw [List.take_append, List.take_of_length_le (Nat.le_refl _), Nat.sub_self, List.take_zero, List.append_nil]
  have hbuf_pad : ∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((curBuf[j]?).getD 0) =
      (cur ++ List.replicate (n - cur.length) false).getD j false := fun j hj => by
    rw [hbuf_ev j hj, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    by_cases hjc : j < cur.length
    · rw [List.getElem?_append_left hjc]
    · have hge : cur.length ≤ j := Nat.not_lt.mp hjc
      rw [List.getElem?_eq_none hge, List.getElem?_append_right hge, List.getElem?_eq_getElem (by rw [List.length_replicate]; omega),
        List.getElem_replicate]; rfl
  have hr0_ev := hev0 z (cur ++ List.replicate (n - cur.length) false) cur.length hcur_pad hcur hbuf_pad honeLen
  rw [hcur_take] at hr0_ev
  have hbuf_ev0 : ∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r0.1 []) ((curBuf[j]?).getD 0) =
      (cur ++ List.replicate (n - cur.length) false).getD j false := fun j hj => by
    have hmem : (curBuf[j]?).getD 0 ∈ curBuf := by
      rw [List.getElem?_eq_getElem (hbuf_len ▸ hj), Option.getD_some]; exact List.getElem_mem _
    rw [hs0, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hbuf_mem _ hmem)]
    exact hbuf_pad j hj
  have honeLen0 : wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z r0.1 []) curLen cur.length := by
    refine ⟨honeLen.1, fun k hk => ?_⟩
    have hmem : (curLen[k]?).getD 0 ∈ curLen := by
      rw [List.getElem?_eq_getElem (hlen_len ▸ hk), Option.getD_some]; exact List.getElem_mem _
    rw [hs0, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hlen_mem _ hmem)]
    exact honeLen.2 k hk
  have hr1_ev := hev1 z (cur ++ List.replicate (n - cur.length) false) cur.length hcur_pad hcur hbuf_ev0 honeLen0
  rw [hcur_take] at hr1_ev
  have h0len_le : (restrictWord false cur).length ≤ n := Nat.le_trans (restrictWord_length_le false cur) hcur
  have h0buf_r1 : ∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 []) ((r0.2.1[j]?).getD 0) =
      (restrictWord false cur).getD j false := fun j hj => by
    have hmem : (r0.2.1[j]?).getD 0 ∈ r0.2.1 := by
      rw [List.getElem?_eq_getElem (h0buf_len ▸ hj), Option.getD_some]; exact List.getElem_mem _
    rw [hs1, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact h0buf_mem _ hmem)]
    exact hr0_ev.1 j hj
  have h0len_r1 : wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z r1.1 []) r0.2.2 (restrictWord false cur).length := by
    refine ⟨hr0_ev.2.1, fun k hk => ?_⟩
    have hmem : (r0.2.2[k]?).getD 0 ∈ r0.2.2 := by
      rw [List.getElem?_eq_getElem (h0len_len ▸ hk), Option.getD_some]; exact List.getElem_mem _
    rw [hs1, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact h0len_mem _ hmem)]
    exact hr0_ev.2.2 k hk
  have hb0_ev := hevS z (restrictWord false cur) h0len_le h0buf_r1 h0len_r1
  have hw_slice_r1 : (wSlices.getD (restrictWord false cur).length []).map
        (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 [])) =
      ((w ++ List.replicate ((n + 1) * KannanTheorem.synthWitnessLen S) false).drop
        ((restrictWord false cur).length * KannanTheorem.synthWitnessLen S)).take (KannanTheorem.synthWitnessLen S) := by
    rw [← hw_ev (restrictWord false cur).length h0len_le]
    refine List.map_congr_left fun u hu => ?_
    rw [hs1, hs0, List.append_assoc]
    exact evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hw_mem _ h0len_le u hu)
  have hb0_slice : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rSel.1 []) rSel.2 =
      sliceEval S (restrictWord false cur).length w (restrictWord false cur) := by
    rw [hb0_ev, hw_slice_r1]
    dsimp only [sliceEval]
    rw [witnessToCircuit_drop_pad, List.take_of_length_le (Nat.le_refl _)]
  refine ⟨fun j hj => ?_, ⟨h0len_len, fun k hk => ?_⟩, fun j hj => ?_, ⟨h1len_len, fun k hk => ?_⟩, hb0_slice⟩
  · have hm : (r0.2.1[j]?).getD 0 ∈ r0.2.1 := by
      rw [List.getElem?_eq_getElem (h0buf_len ▸ hj), Option.getD_some]; exact List.getElem_mem _
    rw [hsS, hs1, List.append_assoc,
      evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact h0buf_mem _ hm)]
    exact hr0_ev.1 j hj
  · have hm : (r0.2.2[k]?).getD 0 ∈ r0.2.2 := by
      rw [List.getElem?_eq_getElem (h0len_len ▸ hk), Option.getD_some]; exact List.getElem_mem _
    rw [hsS, hs1, List.append_assoc,
      evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact h0len_mem _ hm)]
    exact hr0_ev.2.2 k hk
  · have hm : (r1.2.1[j]?).getD 0 ∈ r1.2.1 := by
      rw [List.getElem?_eq_getElem (h1buf_len ▸ hj), Option.getD_some]; exact List.getElem_mem _
    rw [hsS, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact h1buf_mem _ hm)]
    exact hr1_ev.1 j hj
  · have hm : (r1.2.2[k]?).getD 0 ∈ r1.2.2 := by
      rw [List.getElem?_eq_getElem (h1len_len ▸ hk), Option.getD_some]; exact List.getElem_mem _
    rw [hsS, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact h1len_mem _ hm)]
    exact hr1_ev.2.2 k hk

attribute [local irreducible] satSelfReduceBranchCirc

private theorem satSelfReduceStepCirc_spec (N n S : Nat) (hS : 0 < S)
    (wSlices : List (List Nat)) (curBuf curLen : List Nat) (gs : List OracleCircuit.Gate)
    (hwf0 : PureGatesWF N gs)
    (hbuf_len : curBuf.length = n) (hbuf_mem : ∀ w ∈ curBuf, w < gs.length)
    (hlen_len : curLen.length = n + 1) (hlen_mem : ∀ w ∈ curLen, w < gs.length)
    (hw_len : wSlices.length = n + 1)
    (hw_slice_len : ∀ l ≤ n, (wSlices.getD l []).length = KannanTheorem.synthWitnessLen S)
    (hw_mem : ∀ l ≤ n, ∀ w ∈ wSlices.getD l [], w < gs.length) :
    let res := satSelfReduceStepCirc n S wSlices curBuf curLen gs
    PureGatesWF N res.1 ∧
    (∃ suf, res.1 = gs ++ suf) ∧
    res.1.length ≤ gs.length + stepGateBound n S ∧
    res.2.1.length = n ∧ (∀ w ∈ res.2.1, w < res.1.length) ∧
    res.2.2.1.length = n + 1 ∧ (∀ w ∈ res.2.2.1, w < res.1.length) ∧
    res.2.2.2 < res.1.length ∧
    ∀ (z w : Word) (cur : Word), cur.length ≤ n →
      (∀ l ≤ n, (wSlices.getD l []).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) =
        ((w ++ List.replicate ((n + 1) * KannanTheorem.synthWitnessLen S) false).drop
          (l * KannanTheorem.synthWitnessLen S)).take (KannanTheorem.synthWitnessLen S)) →
      (∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((curBuf[j]?).getD 0) = cur.getD j false) →
      wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z gs []) curLen cur.length →
      let st := satSelfReduceStep S w cur
      let vals := OracleCircuit.evalGates emptyOracle z res.1 []
      (∀ j < n, OracleCircuit.lookup vals ((res.2.1[j]?).getD 0) = st.1.getD j false) ∧
      wireOneHot (n + 1) vals res.2.2.1 st.1.length ∧
      OracleCircuit.lookup vals res.2.2.2 = st.2 := by
  dsimp only [satSelfReduceStepCirc]
  obtain ⟨hwfB, ⟨sB, hsB⟩, hlenB, h0b_len, h0b_mem, h0l_len, h0l_mem, h1b_len, h1b_mem, h1l_len, h1l_mem, hSel_lt, hevB⟩ :=
    satSelfReduceBranchCirc_spec N n S hS wSlices curBuf curLen gs hwf0
      hbuf_len hbuf_mem hlen_len hlen_mem hw_len hw_slice_len hw_mem
  set br := satSelfReduceBranchCirc n S wSlices curBuf curLen gs
  obtain ⟨hwfA, ⟨sA, hsA⟩, hlenA, hA_lt, hevA⟩ :=
    emitWExpr_spec N (.neg (.wire br.2.2.2.2.2)) br.1 hwfB hSel_lt
  set rA := emitWExpr br.1 (.neg (.wire br.2.2.2.2.2))
  have hleA : br.1.length ≤ rA.1.length := by rw [hsA, List.length_append]; exact Nat.le_add_right _ _
  obtain ⟨hwfBM, ⟨sBM, hsBM⟩, hlenBM, hBM_len, hBM_mem, hevBM⟩ :=
    emitMuxList_spec N br.2.2.2.2.2 br.2.1 br.2.2.2.1 rA.1 hwfA (Nat.lt_of_lt_of_le hSel_lt hleA)
      (h0b_len.trans h1b_len.symm)
      (fun w hw => Nat.lt_of_lt_of_le (h0b_mem w hw) hleA)
      (fun w hw => Nat.lt_of_lt_of_le (h1b_mem w hw) hleA)
  set rBuf := emitMuxList br.2.2.2.2.2 br.2.1 br.2.2.2.1 rA.1
  have hleBM : rA.1.length ≤ rBuf.1.length := by rw [hsBM, List.length_append]; exact Nat.le_add_right _ _
  have hleABM : br.1.length ≤ rBuf.1.length := Nat.le_trans hleA hleBM
  obtain ⟨hwfLM, ⟨sLM, hsLM⟩, hlenLM, hLM_len, hLM_mem, hevLM⟩ :=
    emitMuxList_spec N br.2.2.2.2.2 br.2.2.1 br.2.2.2.2.1 rBuf.1 hwfBM (Nat.lt_of_lt_of_le hSel_lt hleABM)
      (h0l_len.trans h1l_len.symm)
      (fun w hw => Nat.lt_of_lt_of_le (h0l_mem w hw) hleABM)
      (fun w hw => Nat.lt_of_lt_of_le (h1l_mem w hw) hleABM)
  set rLen := emitMuxList br.2.2.2.2.2 br.2.2.1 br.2.2.2.2.1 rBuf.1
  have hleLM : rBuf.1.length ≤ rLen.1.length := by rw [hsLM, List.length_append]; exact Nat.le_add_right _ _
  have hs_suf : rLen.1 = gs ++ (((sB ++ sA) ++ sBM) ++ sLM) := by
    rw [hsLM, hsBM, hsA, hsB]; simp only [List.append_assoc]
  have hst_bound : rLen.1.length ≤ gs.length + stepGateBound n S := by
    have hc : (WExpr.neg (.wire br.2.2.2.2.2)).cost = 1 := rfl
    rw [h0b_len] at hlenBM
    rw [h0l_len] at hlenLM
    dsimp only [stepGateBound]
    have h1 : 2 ≤ 2 * (n + 1) ^ 2 := Nat.mul_le_mul_left 2 (Nat.one_le_pow 2 _ (Nat.succ_pos n))
    have h2 : 20 * (n + 1) ≤ 44 * (n + 1) ^ 2 :=
      Nat.mul_le_mul (by decide) (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
    clear * - hlenB hlenA hc hlenBM hlenLM h1 h2; omega
  refine ⟨hwfLM, ⟨((sB ++ sA) ++ sBM) ++ sLM, hs_suf⟩, hst_bound,
    hBM_len.trans h0b_len, fun w hw => Nat.lt_of_lt_of_le (hBM_mem w hw) hleLM,
    hLM_len.trans h0l_len, hLM_mem, Nat.lt_of_lt_of_le hA_lt (Nat.le_trans hleBM hleLM),
    fun z w cur hcur hw_ev hbuf_ev honeLen => ?_⟩
  obtain ⟨h0b, h0l, h1b, h1l, hSel⟩ := hevB z w cur hcur hw_ev hbuf_ev honeLen
  have hSel_rA : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rA.1 []) br.2.2.2.2.2 =
      sliceEval S (restrictWord false cur).length w (restrictWord false cur) := by
    rw [hsA, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hSel_lt), hSel]
  have hSel_rBM : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rBuf.1 []) br.2.2.2.2.2 =
      sliceEval S (restrictWord false cur).length w (restrictWord false cur) := by
    rw [hsBM, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact Nat.lt_of_lt_of_le hSel_lt hleA), hSel_rA]
  have hA_val : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rLen.1 []) rA.2 =
      !sliceEval S (restrictWord false cur).length w (restrictWord false cur) := by
    rw [hsLM, hsBM, List.append_assoc,
      evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hA_lt),
      hevA z]
    simp only [WExpr.eval, hSel]
  dsimp only [satSelfReduceStep]
  refine ⟨fun j hj => ?_, ⟨hLM_len.trans h0l_len, fun k hk => ?_⟩, hA_val⟩
  · have hj_mem : (rBuf.2[j]?).getD 0 ∈ rBuf.2 := by
      rw [List.getElem?_eq_getElem (by rw [hBM_len, h0b_len]; exact hj), Option.getD_some]; exact List.getElem_mem _
    rw [hsLM, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hBM_mem _ hj_mem),
      hevBM z j (by rw [h0b_len]; exact hj), hSel_rA]
    have h0_at_rA : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rA.1 []) ((br.2.1[j]?).getD 0) =
        (restrictWord false cur).getD j false := by
      have hm : (br.2.1[j]?).getD 0 ∈ br.2.1 := by
        rw [List.getElem?_eq_getElem (h0b_len ▸ hj), Option.getD_some]; exact List.getElem_mem _
      rw [hsA, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact h0b_mem _ hm)]
      exact h0b j hj
    have h1_at_rA : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rA.1 []) ((br.2.2.2.1[j]?).getD 0) =
        (restrictWord true cur).getD j false := by
      have hm : (br.2.2.2.1[j]?).getD 0 ∈ br.2.2.2.1 := by
        rw [List.getElem?_eq_getElem (h1b_len ▸ hj), Option.getD_some]; exact List.getElem_mem _
      rw [hsA, evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact h1b_mem _ hm)]
      exact h1b j hj
    rw [h0_at_rA, h1_at_rA]
    split_ifs <;> rfl
  · rw [hevLM z k (by rw [h0l_len]; exact hk), hSel_rBM]
    have h0_at_rB : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rBuf.1 []) ((br.2.2.1[k]?).getD 0) =
        decide ((restrictWord false cur).length = k) := by
      have hm : (br.2.2.1[k]?).getD 0 ∈ br.2.2.1 := by
        rw [List.getElem?_eq_getElem (h0l_len ▸ hk), Option.getD_some]; exact List.getElem_mem _
      rw [hsBM, hsA, List.append_assoc,
        evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact h0l_mem _ hm)]
      exact h0l.2 k hk
    have h1_at_rB : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rBuf.1 []) ((br.2.2.2.2.1[k]?).getD 0) =
        decide ((restrictWord true cur).length = k) := by
      have hm : (br.2.2.2.2.1[k]?).getD 0 ∈ br.2.2.2.2.1 := by
        rw [List.getElem?_eq_getElem (h1l_len ▸ hk), Option.getD_some]; exact List.getElem_mem _
      rw [hsBM, hsA, List.append_assoc,
        evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact h1l_mem _ hm)]
      exact h1l.2 k hk
    rw [h0_at_rB, h1_at_rB]
    split_ifs <;> rfl

attribute [local irreducible] satSelfReduceStepCirc

private def satSelfReduceLoopCirc (n S : Nat) (wSlices : List (List Nat))
    (xWires initLenWires : List Nat) (gs : List OracleCircuit.Gate) :
    Nat → List OracleCircuit.Gate × List Nat × List Nat × List Nat
  | 0 => (gs, xWires, initLenWires, [])
  | t + 1 =>
      let prev := satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t
      let st := satSelfReduceStepCirc n S wSlices prev.2.1 prev.2.2.1 prev.1
      (st.1, st.2.1, st.2.2.1, prev.2.2.2 ++ [st.2.2.2])

private theorem satSelfReduceLoopCirc_spec (N n S : Nat) (hS : 0 < S)
    (wSlices : List (List Nat)) (xWires initLenWires : List Nat) (gs : List OracleCircuit.Gate)
    (hwf0 : PureGatesWF N gs)
    (hx_len : xWires.length = n) (hx_mem : ∀ w ∈ xWires, w < gs.length)
    (hlen_len : initLenWires.length = n + 1) (hlen_mem : ∀ w ∈ initLenWires, w < gs.length)
    (hw_len : wSlices.length = n + 1)
    (hw_slice_len : ∀ l ≤ n, (wSlices.getD l []).length = KannanTheorem.synthWitnessLen S)
    (hw_mem : ∀ l ≤ n, ∀ w ∈ wSlices.getD l [], w < gs.length) :
    ∀ t : Nat,
      let res := satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t
      PureGatesWF N res.1 ∧
      (∃ suf, res.1 = gs ++ suf) ∧
      res.1.length ≤ gs.length + t * stepGateBound n S ∧
      res.2.1.length = n ∧ (∀ w ∈ res.2.1, w < res.1.length) ∧
      res.2.2.1.length = n + 1 ∧ (∀ w ∈ res.2.2.1, w < res.1.length) ∧
      res.2.2.2.length = t ∧ (∀ w ∈ res.2.2.2, w < res.1.length) ∧
      ∀ z x w : Word, x.length = n →
        (∀ l ≤ n, (wSlices.getD l []).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) =
          ((w ++ List.replicate ((n + 1) * KannanTheorem.synthWitnessLen S) false).drop
            (l * KannanTheorem.synthWitnessLen S)).take (KannanTheorem.synthWitnessLen S)) →
        (∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) ((xWires[j]?).getD 0) = x.getD j false) →
        wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle z gs []) initLenWires n →
        let loop := satSelfReduceLoop S w t x
        let vals := OracleCircuit.evalGates emptyOracle z res.1 []
        (∀ j < n, OracleCircuit.lookup vals ((res.2.1[j]?).getD 0) = loop.1.getD j false) ∧
        wireOneHot (n + 1) vals res.2.2.1 loop.1.length ∧
        (∀ k < t, OracleCircuit.lookup vals ((res.2.2.2[k]?).getD 0) = loop.2.getD k false)
  | 0 => ⟨hwf0, ⟨[], by simp [satSelfReduceLoopCirc]⟩, by simp [satSelfReduceLoopCirc],
      hx_len, hx_mem, hlen_len, hlen_mem, rfl, fun w hw => by simp [satSelfReduceLoopCirc] at hw,
      fun z x w hx _ hxin hone => ⟨hxin, hx ▸ hone, fun k hk => absurd hk (Nat.not_lt_zero _)⟩⟩
  | t + 1 => by
      have ih := satSelfReduceLoopCirc_spec N n S hS wSlices xWires initLenWires gs hwf0
        hx_len hx_mem hlen_len hlen_mem hw_len hw_slice_len hw_mem t
      obtain ⟨hwf1, ⟨s1, hs1⟩, hlen1, hbuf1_len, hbuf1_mem, hlen1_len, hlen1_mem, ha1_len, ha1_mem, hev1⟩ := ih
      have hstep_eq : satSelfReduceLoopCirc n S wSlices xWires initLenWires gs (t + 1) =
          ( (satSelfReduceStepCirc n S wSlices
              (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).2.1
              (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).2.2.1
              (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).1).1,
            (satSelfReduceStepCirc n S wSlices
              (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).2.1
              (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).2.2.1
              (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).1).2.1,
            (satSelfReduceStepCirc n S wSlices
              (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).2.1
              (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).2.2.1
              (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).1).2.2.1,
            (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).2.2.2 ++
              [(satSelfReduceStepCirc n S wSlices
                (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).2.1
                (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).2.2.1
                (satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t).1).2.2.2] ) := rfl
      rw [hstep_eq]
      set prev := satSelfReduceLoopCirc n S wSlices xWires initLenWires gs t
      have hle1 : gs.length ≤ prev.1.length := by rw [hs1, List.length_append]; exact Nat.le_add_right _ _
      obtain ⟨hwf2, ⟨s2, hs2⟩, hlen2, hbuf2_len, hbuf2_mem, hlen2_len, hlen2_mem, ha2_lt, hev2⟩ :=
        satSelfReduceStepCirc_spec N n S hS wSlices prev.2.1 prev.2.2.1 prev.1
          hwf1 hbuf1_len hbuf1_mem hlen1_len hlen1_mem hw_len hw_slice_len
          (fun l hl w hw => Nat.lt_of_lt_of_le (hw_mem l hl w hw) hle1)
      set st := satSelfReduceStepCirc n S wSlices prev.2.1 prev.2.2.1 prev.1
      have hle2 : prev.1.length ≤ st.1.length := by rw [hs2, List.length_append]; exact Nat.le_add_right _ _
      have hmul : (t + 1) * stepGateBound n S = t * stepGateBound n S + stepGateBound n S := Nat.succ_mul t _
      have hlen_bound : st.1.length ≤ gs.length + (t + 1) * stepGateBound n S := by
        rw [hmul]; omega
      refine ⟨hwf2, ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩, hlen_bound,
        hbuf2_len, hbuf2_mem, hlen2_len, hlen2_mem, by simp [ha1_len], fun w hw => ?_,
        fun z x w hx hw_ev hxin hone => ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw1 | rfl
        · exact Nat.lt_of_lt_of_le (ha1_mem w hw1) hle2
        · exact ha2_lt
      · obtain ⟨hprev_buf, hprev_len, hprev_a⟩ := hev1 z x w hx hw_ev hxin hone
        have hcur_le : (satSelfReduceLoop S w t x).1.length ≤ n :=
          hx ▸ (satSelfReduceLoop_length_le S w t x).1
        have hw_prev : ∀ l ≤ n, (wSlices.getD l []).map
              (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 [])) =
            ((w ++ List.replicate ((n + 1) * KannanTheorem.synthWitnessLen S) false).drop
              (l * KannanTheorem.synthWitnessLen S)).take (KannanTheorem.synthWitnessLen S) := fun l hl => by
          rw [← hw_ev l hl]
          refine List.map_congr_left fun u hu => ?_
          rw [hs1]; exact evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hw_mem l hl u hu)
        have hstep_ev := hev2 z w (satSelfReduceLoop S w t x).1 hcur_le hw_prev hprev_buf hprev_len
        refine ⟨hstep_ev.1, hstep_ev.2.1, fun k hk => ?_⟩
        by_cases hkt : k < t
        · have hk_mem : (prev.2.2.2[k]?).getD 0 ∈ prev.2.2.2 := by
            rw [List.getElem?_eq_getElem (ha1_len ▸ hkt), Option.getD_some]; exact List.getElem_mem _
          have hpre : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z st.1 []) ((prev.2.2.2[k]?).getD 0) =
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z prev.1 []) ((prev.2.2.2[k]?).getD 0) := by
            rw [hs2]; exact evalGates_pure_prefix z (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact ha1_mem _ hk_mem)
          have hlen_l : (satSelfReduceLoop S w t x).2.length = t := (satSelfReduceLoop_length_le S w t x).2
          have hk_len : k < (satSelfReduceLoop S w t x).2.length := by rw [hlen_l]; exact hkt
          dsimp only
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (ha1_len ▸ hkt),
            hpre, hprev_a k hkt]
          dsimp only [satSelfReduceLoop]
          rw [List.getElem?_append_left hk_len, List.getD_eq_getElem?_getD]
        · have hkeq : k = t := by omega
          have hlen_l : (satSelfReduceLoop S w t x).2.length = t := (satSelfReduceLoop_length_le S w t x).2
          dsimp only
          rw [List.getD_eq_getElem?_getD, hkeq,
            List.getElem?_append_right (Nat.le_of_eq ha1_len), ha1_len,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          dsimp only [satSelfReduceLoop]
          rw [List.getElem?_append_right (Nat.le_of_eq hlen_l), hlen_l,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hstep_ev.2.2

attribute [local irreducible] satSelfReduceLoopCirc

def satSelfReduceONPCircuit (n m S : Nat) : OracleCircuit.Circuit :=
  let W := KannanTheorem.synthWitnessLen S
  let rF := emitWExpr [] (.const false)
  let rT := emitWExpr rF.1 (.const true)
  let rX := emitWExprList rT.1 ((List.range n).map .input)
  let rW := emitWExprList rX.1 ((List.range ((n + 1) * W)).map fun idx =>
    if idx < m then .input (n + idx) else .const false)
  let wSlices := (List.range (n + 1)).map fun l => (rW.2.drop (l * W)).take W
  let initLen := List.replicate n rF.2 ++ [rT.2]
  let loop := satSelfReduceLoopCirc n S wSlices rX.2 initLen rW.1 n
  let fin := emitSubCircuit loop.1 (rX.2 ++ loop.2.2.2) (satWordVerifierCircuit n n)
  ⟨n + m, fin.1, fin.2⟩

theorem satSelfReduceONPCircuit_spec (n m S : Nat) (hS : 0 < S) :
    let W := KannanTheorem.synthWitnessLen S
    let C := satSelfReduceONPCircuit n m S
    C.gates.length ≤ 2 + n + (n + 1) * W + n * stepGateBound n S + (satWordVerifierCircuit n n).gates.length ∧
    C.WellFormed ∧ C.varCount = n + m ∧
    (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
    ∀ x w : Word, x.length = n → w.length = m →
      evalPure C (x ++ w) = satWordVerifier x (satSelfReduceLoop S w n x).2 := by
  intro W C
  have hwf0 : PureGatesWF (n + m) [] := fun ⟨_, hi⟩ => absurd hi (Nat.not_lt_zero _)
  obtain ⟨hwfF, ⟨sF, hsF⟩, hlenF, hfW, hevF⟩ := emitWExpr_spec (n + m) (.const false) [] hwf0 trivial
  set rF := emitWExpr [] (.const false)
  obtain ⟨hwfT, ⟨sT, hsT⟩, hlenT, htW, hevT⟩ := emitWExpr_spec (n + m) (.const true) rF.1 hwfF trivial
  set rT := emitWExpr rF.1 (.const true)
  have hleF : ([] : List OracleCircuit.Gate).length ≤ rF.1.length := Nat.zero_le _
  have hleT : rF.1.length ≤ rT.1.length := by rw [hsT, List.length_append]; exact Nat.le_add_right _ _
  let xEs := (List.range n).map WExpr.input
  obtain ⟨hwfX, ⟨sX, hsX⟩, hlenX, hx_mem, hcostX, hevX⟩ :=
    emitWExprList_spec (n + m) xEs rT.1 1 hwfT
      (fun e he => by
        simp only [xEs, List.mem_map, List.mem_range] at he
        obtain ⟨i, hi, rfl⟩ := he
        exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))
      (fun e he => by simp only [xEs, List.mem_map, List.mem_range] at he; obtain ⟨_, _, rfl⟩ := he; exact Nat.le_refl 1)
  set rX := emitWExprList rT.1 xEs
  have hleX : rT.1.length ≤ rX.1.length := by rw [hsX, List.length_append]; exact Nat.le_add_right _ _
  let wEs := (List.range ((n + 1) * W)).map fun idx =>
    if idx < m then WExpr.input (n + idx) else WExpr.const false
  obtain ⟨hwfW, ⟨sW, hsW⟩, hlenW, hw_mem, hcostW, hevW⟩ :=
    emitWExprList_spec (n + m) wEs rX.1 1 hwfX
      (fun e he => by
        simp only [wEs, List.mem_map, List.mem_range] at he
        obtain ⟨idx, _, rfl⟩ := he
        split_ifs with hidx
        · exact Nat.add_lt_add_left hidx n
        · trivial)
      (fun e he => by
        simp only [wEs, List.mem_map, List.mem_range] at he
        obtain ⟨_, _, rfl⟩ := he
        split_ifs <;> simp [WExpr.cost])
  set rW := emitWExprList rX.1 wEs
  have hleW : rX.1.length ≤ rW.1.length := by rw [hsW, List.length_append]; exact Nat.le_add_right _ _
  have hleTW : rT.1.length ≤ rW.1.length := Nat.le_trans hleX hleW
  have hx_len : rX.2.length = n := by simp [rX, hlenX, xEs]
  have hwAll_len : rW.2.length = (n + 1) * W := by simp [rW, hlenW, wEs]
  let wSlices := (List.range (n + 1)).map fun l => (rW.2.drop (l * W)).take W
  let initLen := List.replicate n rF.2 ++ [rT.2]
  have hx_memW : ∀ w ∈ rX.2, w < rW.1.length := fun w hw => Nat.lt_of_lt_of_le (hx_mem w hw) hleW
  have hlen_len : initLen.length = n + 1 := by simp [initLen]
  have hlen_memW : ∀ w ∈ initLen, w < rW.1.length := fun w hw => by
    simp only [initLen, List.mem_append, List.mem_replicate, List.mem_singleton] at hw
    rcases hw with ⟨_, rfl⟩ | rfl
    · exact Nat.lt_of_lt_of_le hfW (Nat.le_trans hleT hleTW)
    · exact Nat.lt_of_lt_of_le htW hleTW
  have hw_len : wSlices.length = n + 1 := by simp [wSlices]
  have hw_slice_len : ∀ l ≤ n, (wSlices.getD l []).length = W := fun l hl => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hw_len]; exact Nat.lt_succ_of_le hl), Option.getD_some]
    simp only [wSlices, List.getElem_map, List.getElem_range, List.length_take, List.length_drop, hwAll_len]
    have hm : l * W + W ≤ (n + 1) * W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right W (Nat.succ_le_succ hl)
    omega
  have hw_memW : ∀ l ≤ n, ∀ w ∈ wSlices.getD l [], w < rW.1.length := fun l hl w hw => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hw_len]; exact Nat.lt_succ_of_le hl), Option.getD_some] at hw
    simp only [wSlices, List.getElem_map, List.getElem_range] at hw
    exact hw_mem w (List.mem_of_mem_drop (List.mem_of_mem_take hw))
  obtain ⟨hwfL, ⟨sL, hsL⟩, hlenL, hbufL_len, hbufL_mem, hlenL_len, hlenL_mem, haL_len, haL_mem, hevL⟩ :=
    satSelfReduceLoopCirc_spec (n + m) n S hS wSlices rX.2 initLen rW.1 hwfW
      hx_len hx_memW hlen_len hlen_memW hw_len hw_slice_len hw_memW n
  set loop := satSelfReduceLoopCirc n S wSlices rX.2 initLen rW.1 n
  have hleL : rW.1.length ≤ loop.1.length := by rw [hsL, List.length_append]; exact Nat.le_add_right _ _
  obtain ⟨_, hVwf, hVvc, hVpure, hVev⟩ := satWordVerifierCircuit_spec n n
  let finIn := rX.2 ++ loop.2.2.2
  have hfin_len : finIn.length = n + n := by simp [finIn, hx_len, haL_len]
  have hfin_mem : ∀ w ∈ finIn, w < loop.1.length := fun w hw => by
    simp only [finIn, List.mem_append] at hw
    rcases hw with h1 | h2
    · exact Nat.lt_of_lt_of_le (hx_memW w h1) hleL
    · exact haL_mem w h2
  obtain ⟨hwfF', _, hlenF', houtF', hevF'⟩ :=
    emitSubCircuit_spec (n + m) loop.1 finIn (satWordVerifierCircuit n n) hwfL hVwf (hVvc.trans hfin_len.symm) hVpure hfin_mem
  have hpureF : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := fun g hg us => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    exact (hwfF' ⟨i, hi⟩).2 us
  have hrW_len : rW.1.length ≤ 2 + n + (n + 1) * W := by
    have cF : (WExpr.const false).cost = 1 := rfl
    have cT : (WExpr.const true).cost = 1 := rfl
    have hxlen' : xEs.length = n := by simp [xEs]
    have hwlen' : wEs.length = (n + 1) * W := by simp [wEs]
    rw [hxlen', Nat.mul_one] at hcostX
    rw [hwlen', Nat.mul_one] at hcostW
    simp only [List.length_nil] at hlenF
    omega
  refine ⟨by change (emitSubCircuit loop.1 finIn (satWordVerifierCircuit n n)).1.length ≤ _; omega,
    pureGatesWF_wellFormed hwfF' houtF', rfl, hpureF, fun x w hx hw => ?_⟩
  change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w)
      (emitSubCircuit loop.1 finIn (satWordVerifierCircuit n n)).1 [])
      (emitSubCircuit loop.1 finIn (satWordVerifierCircuit n n)).2 = _
  rw [hevF' (x ++ w)]
  have hw_ev : ∀ l ≤ n, (wSlices.getD l []).map
        (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w) rW.1 [])) =
      ((w ++ List.replicate ((n + 1) * W) false).drop (l * W)).take W := fun l hl => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hw_len]; exact Nat.lt_succ_of_le hl), Option.getD_some]
    dsimp only [wSlices]
    rw [List.getElem_map, List.getElem_range]
    refine List.ext_getElem (by
      rw [List.length_map, List.length_take, List.length_drop, hwAll_len,
        List.length_take, List.length_drop, List.length_append, List.length_replicate, hw]
      have hm : l * W + W ≤ (n + 1) * W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right W (Nat.succ_le_succ hl)
      omega) fun j hj1 hj2 => ?_
    rw [List.length_map, List.length_take, List.length_drop, hwAll_len] at hj1
    have hidx : l * W + j < (n + 1) * W := by
      have hm : l * W + W ≤ (n + 1) * W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right W (Nat.succ_le_succ hl)
      omega
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    have hlk := hevW (x ++ w) (l * W + j) (by rw [show wEs.length = (n + 1) * W by simp [wEs]]; exact hidx)
    rw [List.getElem?_eq_getElem (by rw [hwAll_len]; exact hidx), Option.getD_some] at hlk
    rw [hlk]
    simp only [wEs, List.getElem_map, List.getElem_range]
    split_ifs with hjm
    · simp only [WExpr.eval, OracleCircuit.lookup]
      rw [List.getElem?_append_right (by rw [hx]; omega), hx, Nat.add_sub_cancel_left,
        List.getElem?_eq_getElem (hw ▸ hjm), Option.getD_some,
        List.getElem_append_left (hw ▸ hjm)]
    · simp only [WExpr.eval]
      have hge : w.length ≤ l * W + j := by rw [hw]; exact Nat.not_lt.mp hjm
      rw [List.getElem_append_right hge, List.getElem_replicate]
  have hx_ev : ∀ j < n, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w) rW.1 []) ((rX.2[j]?).getD 0) =
      x.getD j false := fun j hj => by
    have hmem : (rX.2[j]?).getD 0 ∈ rX.2 := by
      rw [List.getElem?_eq_getElem (hx_len ▸ hj), Option.getD_some]; exact List.getElem_mem _
    rw [hsW, evalGates_pure_prefix (x ++ w) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hx_mem _ hmem),
      hevX (x ++ w) j (by rw [show xEs.length = n by simp [xEs]]; exact hj)]
    simp only [xEs, List.getElem_map, List.getElem_range, WExpr.eval, OracleCircuit.lookup,
      List.getElem?_append_left (hx ▸ hj), List.getD_eq_getElem?_getD]
  have hone_ev : wireOneHot (n + 1) (OracleCircuit.evalGates emptyOracle (x ++ w) rW.1 []) initLen n := by
    refine ⟨hlen_len, fun k hk => ?_⟩
    by_cases hkn : k < n
    · have hlk : initLen[k] = rF.2 := by
        dsimp only [initLen]
        rw [List.getElem_append_left (by simp [hkn]), List.getElem_replicate]
      rw [List.getElem?_eq_getElem (hlen_len ▸ hk), Option.getD_some, hlk,
        hsW, hsX, hsT, List.append_assoc, List.append_assoc,
        evalGates_pure_prefix (x ++ w) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hfW),
        hevF (x ++ w)]
      exact (decide_eq_false (by omega)).symm
    · have hkeq : k = n := by omega
      have hlk : initLen[k] = rT.2 := by
        dsimp only [initLen]
        have hk_ge : (List.replicate n rF.2).length ≤ k := by rw [List.length_replicate, hkeq]
        rw [List.getElem_append_right hk_ge]
        simp only [List.length_replicate, hkeq, Nat.sub_self, List.getElem_singleton]
      rw [List.getElem?_eq_getElem (hlen_len ▸ hk), Option.getD_some, hlk,
        hsW, hsX, List.append_assoc,
        evalGates_pure_prefix (x ++ w) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact htW),
        hevT (x ++ w)]
      exact (decide_eq_true hkeq.symm).symm
  obtain ⟨_, _, ha_ev⟩ := hevL (x ++ w) x w hx hw_ev hx_ev hone_ev
  have hfin_map : finIn.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w) loop.1 [])) =
      x ++ (satSelfReduceLoop S w n x).2 := by
    simp only [finIn, List.map_append]
    congr 1
    · refine List.ext_getElem (by rw [List.length_map, hx_len, hx]) fun j hj1 hj2 => ?_
      have hj_n : j < n := hx ▸ hj2
      have hj_rx : j < rX.2.length := hx_len ▸ hj_n
      have hmem : rX.2[j]'hj_rx ∈ rX.2 := List.getElem_mem hj_rx
      have hpre_loop : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w) loop.1 []) (rX.2[j]'hj_rx) =
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ w) rW.1 []) (rX.2[j]'hj_rx) := by
        rw [hsL]; exact evalGates_pure_prefix (x ++ w) (acc := []) (by rw [List.length_nil, Nat.zero_add]; exact hx_memW _ hmem)
      have hxv := hx_ev j hj_n
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_rx, Option.getD_some] at hxv
      rw [List.getElem_map, hpre_loop, hxv, List.getElem?_eq_getElem hj2, Option.getD_some]
    · have hlen_s : (satSelfReduceLoop S w n x).2.length = n := (satSelfReduceLoop_length_le S w n x).2
      refine List.ext_getElem (by rw [List.length_map, haL_len, hlen_s]) fun j hj1 hj2 => ?_
      have hj_n : j < n := hlen_s ▸ hj2
      have hav := ha_ev j hj_n
      rw [List.getElem?_eq_getElem (haL_len ▸ hj_n), Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some] at hav
      rw [List.getElem_map]
      exact hav
  rw [hfin_map]
  exact hVev x (satSelfReduceLoop S w n x).2 hx (satSelfReduceLoop_length_le S w n x).2

attribute [local irreducible] satSelfReduceONPCircuit

private theorem satWordVerifierCircuit_gates_le (n : Nat) :
    (satWordVerifierCircuit n n).gates.length ≤ 96800 * (n + 1) ^ 8 :=
  Nat.le_trans (gates_length_le_encode _) (satWordVerifierCircuit_encode_le n n (Nat.le_succ n))

theorem satSelfReduceONPRel_hasPolyCircuits2 (S_fn : Nat → Nat) (S_c S_k : Nat)
    (hS_pos : ∀ n, 0 < S_fn n) (hS_le : ∀ n, S_fn n ≤ S_c * (n + 1) ^ S_k)
    (by_c by_k : Nat) :
    ∃ cf kf : Nat, HasPolyCircuits₂ (satSelfReduceONPRel S_fn) by_c by_k cf kf := by
  let M := max S_c 1
  let K := max S_k 1
  let E := max (6 * K + 3) (max by_k 8)
  let cf := 8 * (by_c + 1579901 * M ^ 6) ^ 2
  let kf := 2 * E
  refine ⟨cf, kf, fun n m hm => ?_⟩
  let B := n + 1
  let S := S_fn n
  let W := KannanTheorem.synthWitnessLen S
  have hS : 0 < S := hS_pos n
  have hB_pos : 0 < B := Nat.succ_pos n
  have hM1 : 1 ≤ M := Nat.le_max_right _ _
  have hK1 : 1 ≤ K := Nat.le_max_right _ _
  have hB_K : B ≤ B ^ K := by
    calc B = 1 * B := (Nat.one_mul B).symm
      _ ≤ B ^ (K - 1) * B := Nat.mul_le_mul_right B (Nat.one_le_pow _ _ hB_pos)
      _ = B ^ K := by rw [← Nat.pow_succ B (K - 1), Nat.succ_eq_add_one, Nat.sub_add_cancel hK1]
  have hS_ub : S ≤ M * B ^ K := by
    calc S ≤ S_c * B ^ S_k := hS_le n
      _ ≤ M * B ^ K := Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.pow_le_pow_right hB_pos (Nat.le_max_left _ _))
  let A3 := M ^ 3 * B ^ (3 * K)
  let A6 := M ^ 6 * B ^ (6 * K)
  let AE := M ^ 6 * B ^ E
  have h1_A3 : 1 ≤ A3 := Nat.mul_pos (Nat.pow_pos hM1) (Nat.pow_pos hB_pos)
  have hM_le3 : M * B ^ K ≤ A3 := by
    have hM3 : M ≤ M ^ 3 := by
      calc M = 1 * M := (Nat.one_mul M).symm
        _ ≤ M ^ 2 * M := Nat.mul_le_mul_right M (Nat.one_le_pow 2 M hM1)
        _ = M ^ 3 := (Nat.pow_succ M 2).symm
    have hBK3 : B ^ K ≤ B ^ (3 * K) := Nat.pow_le_pow_right hB_pos (by omega)
    exact Nat.mul_le_mul hM3 hBK3
  have hS1_ub : S + 1 ≤ 2 * M * B ^ K := by
    have h1_MBK : 1 ≤ M * B ^ K := Nat.le_trans hS hS_ub
    rw [Nat.mul_assoc 2 M (B ^ K)]
    omega
  have hW_ub : W ≤ 36 * M ^ 2 * B ^ (2 * K) := by
    have hW1 := synthWitnessLen_le S
    have hsq := Nat.pow_le_pow_left hS1_ub 2
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul B K 2, show K * 2 = 2 * K from by omega,
      show 2 ^ 2 = 4 from rfl] at hsq
    have hsq2 : 9 * (S + 1) ^ 2 ≤ 9 * (4 * M ^ 2 * B ^ (2 * K)) :=
      Nat.mul_le_mul_left 9 (by simpa [Nat.mul_assoc] using hsq)
    have h9 : 9 * (4 * M ^ 2 * B ^ (2 * K)) = 36 * M ^ 2 * B ^ (2 * K) := by
      rw [Nat.mul_assoc 4 (M ^ 2) (B ^ (2 * K)), ← Nat.mul_assoc 9 4, show 9 * 4 = 36 from rfl,
        ← Nat.mul_assoc 36 (M ^ 2)]
    exact Nat.le_trans hW1 (h9 ▸ hsq2)
  have hM2_le3 : M ^ 2 * B ^ (2 * K) ≤ A3 := by
    have hM3 : M ^ 2 ≤ M ^ 3 := by
      calc M ^ 2 = M ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ M ^ 2 * M := Nat.mul_le_mul_left _ hM1
        _ = M ^ 3 := (Nat.pow_succ M 2).symm
    have hBK3 : B ^ (2 * K) ≤ B ^ (3 * K) := Nat.pow_le_pow_right hB_pos (by omega)
    exact Nat.mul_le_mul hM3 hBK3
  have hW_3 : W ≤ 36 * A3 := by
    have h1 : W ≤ 36 * (M ^ 2 * B ^ (2 * K)) := by simpa [Nat.mul_assoc] using hW_ub
    exact Nat.le_trans h1 (Nat.mul_le_mul_left 36 hM2_le3)
  have hS3_ub : S ^ 3 ≤ A3 := by
    have h3 := Nat.pow_le_pow_left hS_ub 3
    rw [Nat.mul_pow, ← Nat.pow_mul B K 3, show K * 3 = 3 * K from by omega] at h3
    exact h3
  have hS2_ub : S ^ 2 ≤ A3 := by
    have h2 := Nat.pow_le_pow_left hS_ub 2
    rw [Nat.mul_pow, ← Nat.pow_mul B K 2, show K * 2 = 2 * K from by omega] at h2
    exact Nat.le_trans h2 hM2_le3
  have hS_3 : S ≤ A3 := Nat.le_trans hS_ub hM_le3
  have hn_ub : n ≤ A3 := by
    have hB_MB : B ^ K ≤ M * B ^ K := by
      calc B ^ K = 1 * B ^ K := (Nat.one_mul _).symm
        _ ≤ M * B ^ K := Nat.mul_le_mul_right _ hM1
    exact Nat.le_trans (by omega : n ≤ B) (Nat.le_trans hB_K (Nat.le_trans hB_MB hM_le3))
  have hu_ub : n + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10 ≤ 430 * A3 := by
    have ha := Nat.mul_le_mul_left 45 hS3_ub
    have hb := Nat.mul_le_mul_left 130 hS2_ub
    have hc := Nat.mul_le_mul_left 205 hS_3
    have hd : 10 ≤ 10 * A3 := by omega
    omega
  have hev_ub : evalWidthGateBound n S ≤ 1480000 * A6 := by
    dsimp only [evalWidthGateBound]
    have hsq := Nat.pow_le_pow_left hu_ub 2
    rw [Nat.mul_pow] at hsq
    have hA3sq : A3 ^ 2 = A6 := by
      change (M ^ 3 * B ^ (3 * K)) ^ 2 = M ^ 6 * B ^ (6 * K)
      rw [Nat.mul_pow, ← Nat.pow_mul M 3 2, ← Nat.pow_mul B (3 * K) 2,
        show 3 * 2 = 6 from rfl, show 3 * K * 2 = 6 * K from by omega]
    rw [hA3sq, show 430 ^ 2 = 184900 from rfl] at hsq
    have hA3_6 : A3 ≤ A6 := by
      have hm6 : M ^ 3 ≤ M ^ 6 := Nat.pow_le_pow_right hM1 (by omega)
      have hb6 : B ^ (3 * K) ≤ B ^ (6 * K) := Nat.pow_le_pow_right hB_pos (by omega)
      exact Nat.mul_le_mul hm6 hb6
    have hn_6 : n ≤ A6 := Nat.le_trans hn_ub hA3_6
    have hW_6 : W ≤ 36 * A6 := Nat.le_trans hW_3 (Nat.mul_le_mul_left 36 hA3_6)
    have h1 : 8 * (n + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 ≤ 1479200 * A6 := by
      have hmul := Nat.mul_le_mul_left 8 hsq
      have h8eq : 8 * (184900 * A6) = 1479200 * A6 := by omega
      exact h8eq ▸ hmul
    change 8 * (n + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 + (n + W) ≤ 1480000 * A6
    omega
  have hstep_ub : stepGateBound n S ≤ 1483000 * M ^ 6 * B ^ (6 * K + 1) := by
    dsimp only [stepGateBound]
    change 2800 * B ^ 2 + B * evalWidthGateBound n S ≤ 1483000 * M ^ 6 * B ^ (6 * K + 1)
    have hB1 := Nat.mul_le_mul_left B hev_ub
    have h1_6 : 1 ≤ M ^ 6 := Nat.one_le_pow 6 M hM1
    have hB2_6K1 : B ^ 2 ≤ M ^ 6 * B ^ (6 * K + 1) := by
      have hb := Nat.pow_le_pow_right hB_pos (by omega : 2 ≤ 6 * K + 1)
      calc B ^ 2 ≤ B ^ (6 * K + 1) := hb
        _ = 1 * B ^ (6 * K + 1) := (Nat.one_mul _).symm
        _ ≤ M ^ 6 * B ^ (6 * K + 1) := Nat.mul_le_mul_right _ h1_6
    have hmul : B * (1480000 * A6) = 1480000 * M ^ 6 * B ^ (6 * K + 1) := by
      dsimp only [A6]
      rw [Nat.mul_left_comm B 1480000 (M ^ 6 * B ^ (6 * K)), Nat.mul_left_comm B (M ^ 6) (B ^ (6 * K)),
        Nat.mul_comm B (B ^ (6 * K)), ← Nat.pow_succ B (6 * K)]
      simp only [Nat.mul_assoc]
    rw [hmul] at hB1
    have h28 : 2800 * B ^ 2 ≤ 2800 * (M ^ 6 * B ^ (6 * K + 1)) := Nat.mul_le_mul_left 2800 hB2_6K1
    have hgoal_assoc : 2800 * (M ^ 6 * B ^ (6 * K + 1)) + 1480000 * M ^ 6 * B ^ (6 * K + 1) ≤
        1483000 * M ^ 6 * B ^ (6 * K + 1) := by
      rw [Nat.mul_assoc 1480000 (M ^ 6) (B ^ (6 * K + 1)),
        ← Nat.add_mul 2800 1480000 (M ^ 6 * B ^ (6 * K + 1))]
      calc (2800 + 1480000) * (M ^ 6 * B ^ (6 * K + 1))
          ≤ 1483000 * (M ^ 6 * B ^ (6 * K + 1)) := Nat.mul_le_mul_right _ (by omega)
        _ = 1483000 * M ^ 6 * B ^ (6 * K + 1) := (Nat.mul_assoc _ _ _).symm
    omega
  have hloop_ub : n * stepGateBound n S ≤ 1483000 * M ^ 6 * B ^ (6 * K + 2) := by
    have hn_le : n ≤ B := Nat.le_succ n
    have hb := Nat.mul_le_mul hn_le hstep_ub
    have hmul : B * (1483000 * M ^ 6 * B ^ (6 * K + 1)) = 1483000 * M ^ 6 * B ^ (6 * K + 2) := by
      calc B * (1483000 * M ^ 6 * B ^ (6 * K + 1))
          = 1483000 * M ^ 6 * (B ^ (6 * K + 1) * B) := by simp only [Nat.mul_assoc, Nat.mul_comm]
        _ = 1483000 * M ^ 6 * B ^ (6 * K + 2) := by rw [← Nat.pow_succ B (6 * K + 1)]
    exact hmul ▸ hb
  have hV_gates : (satWordVerifierCircuit n n).gates.length ≤ 96800 * B ^ 8 :=
    satWordVerifierCircuit_gates_le n
  have hE_ge1 : 1 ≤ E := by omega
  have hE_ge8 : 8 ≤ E := by omega
  have hE_ge_by : by_k ≤ E := by omega
  have hE_ge_loop : 6 * K + 2 ≤ E := by omega
  have hE_ge_W : 2 * K + 1 ≤ E := by omega
  have h1_M6 : 1 ≤ M ^ 6 := Nat.one_le_pow 6 M hM1
  have hW_E : (n + 1) * W ≤ 36 * AE := by
    have hm1 : B * W ≤ B * (36 * M ^ 2 * B ^ (2 * K)) := Nat.mul_le_mul_left B hW_ub
    have hmul : B * (36 * M ^ 2 * B ^ (2 * K)) = 36 * (M ^ 2 * B ^ (2 * K + 1)) := by
      calc B * (36 * M ^ 2 * B ^ (2 * K))
          = 36 * (M ^ 2 * (B ^ (2 * K) * B)) := by simp only [Nat.mul_assoc, Nat.mul_comm]
        _ = 36 * (M ^ 2 * B ^ (2 * K + 1)) := by rw [← Nat.pow_succ B (2 * K)]
    rw [hmul] at hm1
    have hM2_6 : M ^ 2 ≤ M ^ 6 := Nat.pow_le_pow_right hM1 (by omega)
    have hB_E : B ^ (2 * K + 1) ≤ B ^ E := Nat.pow_le_pow_right hB_pos hE_ge_W
    have hm2 : 36 * (M ^ 2 * B ^ (2 * K + 1)) ≤ 36 * AE :=
      Nat.mul_le_mul_left 36 (Nat.mul_le_mul hM2_6 hB_E)
    exact Nat.le_trans hm1 hm2
  have hloop_E : n * stepGateBound n S ≤ 1483000 * AE := by
    have h1 : n * stepGateBound n S ≤ 1483000 * (M ^ 6 * B ^ (6 * K + 2)) := by
      simpa only [Nat.mul_assoc] using hloop_ub
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_pos hE_ge_loop)))
  have hV_E : (satWordVerifierCircuit n n).gates.length ≤ 96800 * AE := by
    have h1 : B ^ 8 ≤ AE := by
      calc B ^ 8 = 1 * B ^ 8 := (Nat.one_mul _).symm
        _ ≤ M ^ 6 * B ^ E := Nat.mul_le_mul h1_M6 (Nat.pow_le_pow_right hB_pos hE_ge8)
    exact Nat.le_trans hV_gates (Nat.mul_le_mul_left 96800 h1)
  have hBE_1 : 1 ≤ B ^ E := Nat.one_le_pow E B hB_pos
  have hn_E : n + m + (2 + n) + 1 ≤ (by_c + 4) * B ^ E := by
    have hB_E : B ≤ B ^ E := by
      calc B = 1 * B := (Nat.one_mul B).symm
        _ ≤ B ^ (E - 1) * B := Nat.mul_le_mul_right B (Nat.one_le_pow _ B hB_pos)
        _ = B ^ E := by rw [← Nat.pow_succ B (E - 1), Nat.succ_eq_add_one, Nat.sub_add_cancel hE_ge1]
    have hm_E : m ≤ by_c * B ^ E := Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB_pos hE_ge_by))
    have h2n3 : n + (2 + n) + 1 ≤ 4 * B := by omega
    have h4B : 4 * B ≤ 4 * B ^ E := Nat.mul_le_mul_left 4 hB_E
    have hsum : n + m + (2 + n) + 1 ≤ by_c * B ^ E + 4 * B ^ E := by omega
    rwa [← Nat.add_mul by_c 4 (B ^ E)] at hsum
  have h4 : (by_c + 4) * B ^ E ≤ by_c * B ^ E + 4 * AE := by
    rw [Nat.add_mul by_c 4 (B ^ E)]
    have h4B : 4 * B ^ E ≤ 4 * AE := by
      have h1 : B ^ E = 1 * B ^ E := (Nat.one_mul _).symm
      calc 4 * B ^ E = 4 * (1 * B ^ E) := by rw [← h1]
        _ ≤ 4 * (M ^ 6 * B ^ E) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ h1_M6)
    omega
  obtain ⟨hCg, hCwf, hCvc, hCpure, hCev⟩ := satSelfReduceONPCircuit_spec n m S hS
  have hsum1 : n + m + (satSelfReduceONPCircuit n m S).gates.length + 1 ≤
      (n + m + (2 + n) + 1) + (n + 1) * W + n * stepGateBound n S + (satWordVerifierCircuit n n).gates.length := by
    have h1 := Nat.add_le_add_left hCg (n + m)
    have h2 := Nat.add_le_add_right h1 1
    calc n + m + (satSelfReduceONPCircuit n m S).gates.length + 1
        ≤ n + m + (2 + n + (n + 1) * W + n * stepGateBound n S + (satWordVerifierCircuit n n).gates.length) + 1 := h2
      _ = (n + m + (2 + n) + 1) + (n + 1) * W + n * stepGateBound n S + (satWordVerifierCircuit n n).gates.length := by
          omega
  have htot : n + m + (satSelfReduceONPCircuit n m S).gates.length + 1 ≤
      (by_c + 1579901 * M ^ 6) * B ^ E := by
    have hA_eq : (by_c + 1579901 * M ^ 6) * B ^ E = by_c * B ^ E + 1579901 * AE := by
      dsimp only [AE]; rw [Nat.add_mul]; simp only [Nat.mul_assoc]
    rw [hA_eq]
    exact Nat.le_trans hsum1 (by omega)
  have henc := encode_pure_circuit_length_le (satSelfReduceONPCircuit n m S) hCwf hCvc hCpure
  have hsq := Nat.pow_le_pow_left htot 2
  rw [Nat.mul_pow, ← Nat.pow_mul B E 2, Nat.mul_comm E 2] at hsq
  have hbound_cf : 8 * (by_c + 1579901 * M ^ 6) ^ 2 * B ^ (2 * E) = cf * (n + 1) ^ kf := rfl
  have hlen_cf : (OracleCircuit.encode (satSelfReduceONPCircuit n m S)).length ≤ cf * (n + 1) ^ kf := by
    rw [← hbound_cf]
    exact Nat.le_trans henc (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 8 hsq)
  refine ⟨satSelfReduceONPCircuit n m S, hlen_cf, hCwf, hCvc, fun x w hx hw => ?_⟩
  dsimp only [satSelfReduceONPRel]
  rw [hCev x w hx hw, hx]

end SATSelfReduction

/-! ## Section 3 (`J12a`): Input-Oblivious 2nd-Level PH Hierarchy & `om_inclusion_lattice` -/

section ObliviousSecondLevelLattice
attribute [local irreducible] emitWExpr emitWExprList tableMuxExpr evalTableMuxCircuit pickBitAt pickIdxExprs emitUnivStep emitUnivLoop outLtGExpr universalEvalCircuit universalEvalSliceCircuit emitCountRow emitCountLoop emitCountThreshold composeHardwireLoop composeHardwireCircuit satBodyCellExprs satEmitCell satRowLoop satDPLoop satAllMLoop satWordVerifierCircuit emitSubCircuit restrictNextStateExprs restrictCtrlExprs restrictBufNextExpr restrictLenNextExpr restrictStepCirc restrictLoopCirc muxWExpr emitMuxList restrictActWiresCirc restrictGatedLoopCirc restrictWordSliceCirc evalWidthLoopCirc satSelfReduceBranchCirc satSelfReduceStepCirc satSelfReduceLoopCirc satSelfReduceONPCircuit

/-- Input-oblivious nondeterministic polynomial time (`ONP`): a single polynomial-length
witness `w_n` per input length `n` works uniformly for all `x ∈ L ∩ {0,1}^n`, while no
bounded witness makes the pure circuit verifier accept any `x ∉ L`. -/
def InPolyONP (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word → Bool) (cw kw cf kf : Nat),
    HasPolyCircuits₂ V cw kw cf kf ∧
    ∀ n : Nat, ∃ w : Word, w.length = cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n →
        (L x = true → V x w = true) ∧
        (L x = false → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → V x w' = false)

/-- Promise `prONP` (`(O_yes, O_no)`): for each input length `n`, a single oblivious witness `w_n`
witnesses all YES instances, and no bounded witness makes the pure circuit verifier accept
any NO instance. -/
def InPoly_prONP (O_yes O_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
  ∃ (V : Word → Word → Bool) (cw kw cf kf : Nat),
    HasPolyCircuits₂ V cw kw cf kf ∧
    ∀ n : Nat, ∃ w : Word, w.length = cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n →
        (O_yes x = true → V x w = true) ∧
        (O_no x = true → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → V x w' = false)

/-- Promise `prOMA` (`BP · prONP`, oblivious Merlin–Arthur): for each length `n`, Merlin sends
a single oblivious witness `w_n` of length `cw*(n+1)^kw`, Arthur flips `mr = cr*(n+1)^kr`
uniform coins and evaluates a pure poly-size circuit verifier `V x w r` with completeness
`≥ 2/3` on `O_yes` and soundness `≤ 1/3` against every bounded Merlin witness on `O_no`. -/
def InPoly_prOMA (O_yes O_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
  ∃ (V : Word → Word → Word → Bool) (cw kw cr kr cf kf : Nat),
    HasPolyCircuits₃ V cw kw cr kr cf kf ∧
    ∀ n : Nat,
      let mr := cr * (n + 1) ^ kr
      ∃ w : Word, w.length = cw * (n + 1) ^ kw ∧
        ∀ x : Word, x.length = n →
          (O_yes x = true →
            2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter fun r => V x w r).length) ∧
          (O_no x = true → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
            3 * ((wordsOfLen mr).filter fun r => V x w' r).length ≤ 2 ^ mr)

/-- Total input-oblivious Merlin–Arthur (`OMA = BP · prONP`). -/
def InPolyOMA (L : Word → Bool) : Prop :=
  InPoly_prOMA L (fun x => !L x)

/-- Oblivious local-minimum / single-generator second-level class (`OMIN = OL_2^P`):
a single oblivious generator `g_n` decides `L` on `{0,1}^n` via a pure poly-size decoder `D x g_n`,
passes every bounded refuter (`L x = true → ∀ v', Cert x g_n v' = true`), and whenever `L x = false`
admits a refuter `v` rejecting all bounded generators (`∀ g', Cert x g' v = false`). -/
def InPolyOMIN (L : Word → Bool) : Prop :=
  ∃ (D : Word → Word → Bool) (Cert : Word → Word → Word → Bool)
    (cg kg cv kv cd kd ct kt : Nat),
    HasPolyCircuits₂ D cg kg cd kd ∧
    HasPolyCircuits₃ Cert cg kg cv kv ct kt ∧
    ∀ n : Nat, ∃ g : Word, g.length = cg * (n + 1) ^ kg ∧
      ∀ x : Word, x.length = n →
        D x g = L x ∧
        (L x = true → ∀ v' : Word, v'.length ≤ cv * (n + 1) ^ kv → Cert x g v' = true) ∧
        (L x = false → ∃ v : Word, v.length ≤ cv * (n + 1) ^ kv ∧
          ∀ g' : Word, g'.length ≤ cg * (n + 1) ^ kg → Cert x g' v = false)

/-- Hirsch–Volkovich symmetric **Generator–Tester–Decoder** oblivious class (`OM`):
both the decoder generator `g_n` and refutation witness `v_n` depend only on `n = |x|`,
`D x g_n = L x` everywhere on `{0,1}^n`, and `Test x g v` acts as a sound oblivious
refutation game separating YES from NO instances. -/
def InPolyOM (L : Word → Bool) : Prop :=
  ∃ (D : Word → Word → Bool) (Test : Word → Word → Word → Bool)
    (cg kg cv kv cd kd ct kt : Nat),
    HasPolyCircuits₂ D cg kg cd kd ∧
    HasPolyCircuits₃ Test cg kg cv kv ct kt ∧
    ∀ n : Nat, ∃ g v : Word,
      g.length = cg * (n + 1) ^ kg ∧ v.length = cv * (n + 1) ^ kv ∧
      ∀ x : Word, x.length = n →
        D x g = L x ∧
        (L x = true → ∀ v' : Word, v'.length ≤ cv * (n + 1) ^ kv → Test x g v' = true) ∧
        (L x = false → ∀ g' : Word, g'.length ≤ cg * (n + 1) ^ kg → Test x g' v = false)

/-- Three-stage randomized **Generator–Tester–Decoder** (`OM_OGTD`, Hirsch–Volkovich `TR26-328`):
for each `n`, a poly-size randomized generator circuit list `Gs` produces a good `g` (`∀ v', T₁ 0^n g v' = true`
and `∀ x, |x| = n → D x g = L x`) on `≥ 2/3` of coin strings `r`, while an `x`-independent Stage-1
tester `T₁(0^n, g, v)` has an oblivious refuter `v_n` rejecting every erroneous generator `g'`. -/
def InPolyOM_OGTD (L : Word → Bool) : Prop :=
  ∃ (D : Word → Word → Bool) (T₁ : Word → Word → Word → Bool)
    (G : Nat → Word → Word) (isGoodR : Nat → Word → Bool)
    (cg kg cv kv cr kr cd kd ct kt cG kG : Nat),
    HasPolyCircuits₂ D cg kg cd kd ∧
    HasPolyCircuits₃ T₁ cg kg cv kv ct kt ∧
    (∀ n : Nat, ∃ Gs : List OracleCircuit.Circuit,
      Gs.length = cg * (n + 1) ^ kg ∧
      (∀ C ∈ Gs, (OracleCircuit.encode C).length ≤ cG * (n + 1) ^ kG ∧
        C.WellFormed ∧ C.varCount = cr * (n + 1) ^ kr) ∧
      ∀ r : Word, r.length = cr * (n + 1) ^ kr →
        Gs.map (fun C => evalPure C r) = G n r) ∧
    (∀ n : Nat,
      let mr := cr * (n + 1) ^ kr
      let mg := cg * (n + 1) ^ kg
      let mv := cv * (n + 1) ^ kv
      ∃ v : Word, v.length = mv ∧
        (∀ r : Word, r.length = mr → isGoodR n r = true →
          (G n r).length = mg ∧
          (∀ v' : Word, v'.length ≤ mv → T₁ (List.replicate n false) (G n r) v' = true) ∧
          (∀ x : Word, x.length = n → D x (G n r) = L x)) ∧
        (∀ g' : Word, g'.length ≤ mg →
          (∃ x : Word, x.length = n ∧ D x g' ≠ L x) →
          T₁ (List.replicate n false) g' v = false) ∧
        2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter (isGoodR n)).length)

/-- Oracle-extension validity for promise problem `(O_yes, O_no)`. -/
def PromiseValid (O_yes O_no O : Word → Bool) : Prop :=
  ∀ q : Word, (O_yes q = true → O q = true) ∧ (O_no q = true → O q = false)

/-- Deterministic polynomial-size oracle circuits with a `prOMA` promise oracle (`P^{prOMA}`). -/
def InPolyP_prOMA (L : Word → Bool) : Prop :=
  ∃ (O_yes O_no : Word → Bool) (c k : Nat),
    InPoly_prOMA O_yes O_no ∧
    ∀ n : Nat, ∃ C : OracleCircuit.Circuit,
      (OracleCircuit.encode C).length ≤ c * (n + 1) ^ k ∧
      C.WellFormed ∧ C.varCount = n ∧
      ∀ (O : Word → Bool), PromiseValid O_yes O_no O →
        ∀ x : Word, x.length = n → OracleCircuit.evaluate O C x = L x

/-- Zero-error randomized polynomial-size oracle circuits with an `ONP` oracle (`ZPP^{ONP}`). -/
def InPolyZPP_ONP (L : Word → Bool) : Prop :=
  ∃ (O : Word → Bool) (cr kr cok kok cans kans : Nat),
    InPolyONP O ∧
    ∀ n : Nat,
      let mr := cr * (n + 1) ^ kr
      ∃ C_ok C_ans : OracleCircuit.Circuit,
        (OracleCircuit.encode C_ok).length ≤ cok * (n + 1) ^ kok ∧
        (OracleCircuit.encode C_ans).length ≤ cans * (n + 1) ^ kans ∧
        C_ok.WellFormed ∧ C_ok.varCount = n + mr ∧
        C_ans.WellFormed ∧ C_ans.varCount = n + mr ∧
        ∀ x : Word, x.length = n →
          (∀ r : Word, r.length = mr →
            OracleCircuit.evaluate O C_ok (x ++ r) = true →
            OracleCircuit.evaluate O C_ans (x ++ r) = L x) ∧
          2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter fun r => OracleCircuit.evaluate O C_ok (x ++ r)).length

/-- Pure circuit-bounded `O_2^P` (`InCircuitO2P`, strengthening `ObliviousSymmetricKannan.InPolyO2P`
with explicit polynomial-size pure `OracleCircuit` realization at every length `n`). -/
def InCircuitO2P (L : Word → Bool) : Prop :=
  ∃ (cg kg cv kv cf kf : Nat),
    ∀ n : Nat,
      let mg := cg * (n + 1) ^ kg
      let mv := cv * (n + 1) ^ kv
      ∃ (C : OracleCircuit.Circuit) (g v : Word),
        (OracleCircuit.encode C).length ≤ cf * (n + 1) ^ kf ∧
        C.WellFormed ∧ C.varCount = n + mg + mv ∧
        (∀ gt ∈ C.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us) ∧
        g.length = mg ∧ v.length = mv ∧
        ∀ x : Word, x.length = n →
          (L x = true → ∀ v' : Word, v'.length = mv → evalPure C (x ++ g ++ v') = true) ∧
          (L x = false → ∀ g' : Word, g'.length = mg → evalPure C (x ++ g' ++ v) = false)

/-- Circuit-bounded oblivious `NP` with a `prONP` promise oracle (`InCircuitONP_prONP`,
matching `InCircuitO2P` via Hirsch–Volkovich–Williams `TR26-250`). -/
def InCircuitONP_prONP (L : Word → Bool) : Prop :=
  ∃ (O_yes O_no : Word → Bool) (cu ku cC kC : Nat),
    InPoly_prONP O_yes O_no ∧
    ∀ n : Nat,
      let mu := cu * (n + 1) ^ ku
      ∃ (C : OracleCircuit.Circuit) (u : Word),
        (OracleCircuit.encode C).length ≤ cC * (n + 1) ^ kC ∧
        C.WellFormed ∧ C.varCount = n + mu ∧ u.length = mu ∧
        ∀ (O : Word → Bool), PromiseValid O_yes O_no O →
          ∀ x : Word, x.length = n →
            (L x = true → OracleCircuit.evaluate O C (x ++ u) = true) ∧
            (L x = false → ∀ u' : Word, u'.length = mu → OracleCircuit.evaluate O C (x ++ u') = false)

/-- Relational `ONP^{prONP}` matching `ObliviousSymmetricKannan.InPolyO2P` (where verifiers
are uniform-length polynomial-witness relations, and `R_M` only queries `O` up to a polynomial
length bound `qc * (|x| + 1)^qk`; `TR26-250` proves `InPolyO2P ↔ InPolyONP_prONP`). -/
def InPolyONP_prONP (L : Word → Bool) : Prop :=
  ∃ (O_yes O_no : Word → Bool) (R_O : Word → Word → Bool) (cw kw : Nat)
    (R_M : (Word → Bool) → Word → Word → Bool) (cu ku qc qk : Nat),
    (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
    (∀ (O₁ O₂ : Word → Bool) (x u : Word),
      (∀ q : Word, q.length ≤ qc * (x.length + 1) ^ qk → O₁ q = O₂ q) →
      R_M O₁ x u = R_M O₂ x u) ∧
    (∀ m : Nat, ∃ w : Word, w.length ≤ cw * (m + 1) ^ kw ∧
      ∀ q : Word, q.length = m →
        (O_yes q = true → R_O q w = true) ∧
        (O_no q = true → ∀ w' : Word, w'.length ≤ cw * (m + 1) ^ kw → R_O q w' = false)) ∧
    (∀ n : Nat, ∃ u : Word, u.length ≤ cu * (n + 1) ^ ku ∧
      ∀ (O : Word → Bool), PromiseValid O_yes O_no O →
        ∀ x : Word, x.length = n →
          (L x = true → R_M O x u = true) ∧
          (L x = false → ∀ u' : Word, u'.length ≤ cu * (n + 1) ^ ku → R_M O x u' = false))

/-! ### Pure / Oracle Circuit Primitives & Adleman Derandomization (`OMA ⊆ P/poly`) -/

private theorem fields_length_le (M : Nat) (ls : List Nat) (hls : ∀ u ∈ ls, u < M) :
    (OracleCircuit.fields ls).length ≤ ls.length * (M + 1) := by
  induction ls with
  | nil => simp only [OracleCircuit.fields, List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
    | cons u tl ih =>
        have hu : u < M := hls u List.mem_cons_self
        have htl : (OracleCircuit.fields tl).length ≤ tl.length * (M + 1) :=
          ih fun w hw => hls w (List.mem_cons_of_mem _ hw)
        simp only [OracleCircuit.fields] at htl ⊢
        simp only [List.flatMap_cons, List.length_append,
          OracleCircuit.unary_length, List.length_cons, Nat.succ_mul]
        omega

private theorem encodeGate_oracle_length_le (M : Nat) (ls : List Nat) (hls : ∀ u ∈ ls, u < M) :
    (OracleCircuit.encodeGate (.oracle ls)).length ≤ 3 + (ls.length + 1) + ls.length * (M + 1) := by
  simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
    OracleCircuit.unary_length]
  have hf := fields_length_le M ls hls
  omega

/-- Single-query oracle circuit at width `n`: reads all `n` inputs via `Gate.input` gates
and issues one `.oracle (List.range n)` query returning `O x` for `|x| = n`. -/
def singleOracleQueryCircuit (n : Nat) : OracleCircuit.Circuit :=
  ⟨n, ((List.range n).map OracleCircuit.Gate.input) ++ [.oracle (List.range n)], n⟩

private theorem singleOracleQueryCircuit_spec (n : Nat) :
    (OracleCircuit.encode (singleOracleQueryCircuit n)).length ≤ 8 * (n + 1) ^ 2 ∧
    (singleOracleQueryCircuit n).WellFormed ∧
    (singleOracleQueryCircuit n).varCount = n ∧
    ∀ (O : Word → Bool) (x : Word), x.length = n →
      OracleCircuit.evaluate O (singleOracleQueryCircuit n) x = O x := by
  have hwf : (singleOracleQueryCircuit n).WellFormed := by
    refine ⟨by simp [singleOracleQueryCircuit], fun i => ?_⟩
    have hi := i.isLt
    simp only [singleOracleQueryCircuit, List.length_append, List.length_map, List.length_range,
      List.length_cons, List.length_nil] at hi
    by_cases hlt : i.val < n
    · simp [singleOracleQueryCircuit, hlt, OracleCircuit.Gate.valid]
    · have heq : i.val = n := by omega
      simp only [singleOracleQueryCircuit]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, heq, Nat.sub_self, List.getElem_singleton,
        OracleCircuit.Gate.valid, List.all_eq_true]
      intro j hj
      exact decide_eq_true (List.mem_range.mp hj)
  have hlen : (OracleCircuit.encode (singleOracleQueryCircuit n)).length ≤ 8 * (n + 1) ^ 2 := by
    have hIA := OracleCircuit.input_and_argument_length n
    have hflat : (OracleCircuit.encodeGates (((List.range n).map OracleCircuit.Gate.input) ++
        [.oracle (List.range n)])).length =
        (OracleCircuit.encodeGates ((List.range n).map OracleCircuit.Gate.input)).length +
          (OracleCircuit.encodeGate (.oracle (List.range n))).length := by
      simp only [OracleCircuit.encodeGates, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append]
    have hog : (OracleCircuit.encodeGate (.oracle (List.range n))).length =
        3 + (n + 1) + (OracleCircuit.fields (List.range n)).length := by
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length, List.length_range]
    have henc : (OracleCircuit.encode (singleOracleQueryCircuit n)).length =
        (n + 1) + ((n + 1) + 1) + (n + 1) +
        ((OracleCircuit.encodeGates ((List.range n).map OracleCircuit.Gate.input)).length +
          (OracleCircuit.encodeGate (.oracle (List.range n))).length) := by
      simp only [OracleCircuit.encode, singleOracleQueryCircuit, List.length_append,
        OracleCircuit.unary_length, List.length_map, List.length_range, List.length_cons,
        List.length_nil, hflat]
    have hd : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    rw [henc, hog]
    rw [Nat.pow_two] at hIA ⊢
    omega
  refine ⟨hlen, hwf, rfl, fun O x hx => ?_⟩
  have hi : (List.range n).map (OracleCircuit.lookup x) = x := by
    simpa only [hx] using OracleCircuit.lookup_range x
  simp only [OracleCircuit.evaluate, singleOracleQueryCircuit, OracleCircuit.evalGates_append,
    OracleCircuit.evalGates_inputs, hi, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
  simp [OracleCircuit.lookup, hx]

/-- Constant-`b` pure circuit of width `n` and encoding size `≤ 8 * (n + 1)^2`. -/
def constBoolCircuit (n : Nat) (b : Bool) : OracleCircuit.Circuit :=
  ⟨n, [if b then .verum else .falsum], 0⟩

private theorem constBoolCircuit_spec (n : Nat) (b : Bool) :
    (OracleCircuit.encode (constBoolCircuit n b)).length ≤ 8 * (n + 1) ^ 2 ∧
    (constBoolCircuit n b).WellFormed ∧
    (constBoolCircuit n b).varCount = n ∧
    (∀ gt ∈ (constBoolCircuit n b).gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us) ∧
    (∀ x : Word, x.length = n → evalPure (constBoolCircuit n b) x = b) ∧
    (∀ (O : Word → Bool) (x : Word), x.length = n →
      OracleCircuit.evaluate O (constBoolCircuit n b) x = b) := by
  have hlen : (OracleCircuit.encode (constBoolCircuit n b)).length ≤ 8 * (n + 1) ^ 2 := by
    cases b <;>
    · simp only [constBoolCircuit, ↓reduceIte, Bool.false_eq_true, OracleCircuit.encode,
        OracleCircuit.encodeGates, OracleCircuit.encodeGate, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]
      rw [Nat.pow_two]
      have hsq : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right (n + 1) (Nat.succ_pos n)
      omega
  refine ⟨hlen, ?_, rfl, ?_, ?_, ?_⟩
  · refine ⟨by simp [constBoolCircuit], fun i => ?_⟩
    have hi : i.val = 0 := by
      have h1 := i.isLt
      simp only [constBoolCircuit, List.length_cons, List.length_nil] at h1
      omega
    cases b <;> simp [constBoolCircuit, hi, OracleCircuit.Gate.valid]
  · intro gt hgt us heq
    cases b <;> simp only [constBoolCircuit, List.mem_singleton] at hgt <;> simp [hgt] at heq
  · intro x _
    cases b <;> rfl
  · intro O x _
    cases b <;> rfl

private theorem evaluate_eq_evalPure_of_pure {C : OracleCircuit.Circuit}
    (hpure : ∀ gt ∈ C.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us)
    (O : Word → Bool) (z : Word) :
    OracleCircuit.evaluate O C z = evalPure C z := by
  suffices h : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      (∀ gt ∈ gs, ∀ us, gt ≠ OracleCircuit.Gate.oracle us) →
      OracleCircuit.evalGates O z gs acc = OracleCircuit.evalGates emptyOracle z gs acc by
    change OracleCircuit.lookup (OracleCircuit.evalGates O z C.gates []) C.output =
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z C.gates []) C.output
    rw [h C.gates [] hpure]
  intro gs
  induction gs with
  | nil => intro acc _; rfl
  | cons gt tl ih =>
      intro acc hgs
      have hgt : ∀ us, gt ≠ OracleCircuit.Gate.oracle us := hgs gt List.mem_cons_self
      have htl : ∀ gt' ∈ tl, ∀ us, gt' ≠ OracleCircuit.Gate.oracle us :=
        fun gt' hm => hgs gt' (List.mem_cons_of_mem _ hm)
      have hev : gt.eval O z acc = gt.eval emptyOracle z acc := by
        cases gt with
        | falsum | verum | input _ | neg _ | conj _ _ => rfl
        | oracle us => exact False.elim (hgt us rfl)
      simp only [OracleCircuit.evalGates, hev]
      exact ih _ htl

private theorem oracle_gates_eval_agree {O₁ O₂ : Word → Bool} {C : OracleCircuit.Circuit}
    (hag : ∀ q : Word, (∃ gt ∈ C.gates, ∃ us, gt = OracleCircuit.Gate.oracle us ∧ q.length = us.length) →
      O₁ q = O₂ q) (z : Word) :
    OracleCircuit.evaluate O₁ C z = OracleCircuit.evaluate O₂ C z := by
  suffices h : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      (∀ q : Word, (∃ gt ∈ gs, ∃ us, gt = OracleCircuit.Gate.oracle us ∧ q.length = us.length) →
        O₁ q = O₂ q) →
      OracleCircuit.evalGates O₁ z gs acc = OracleCircuit.evalGates O₂ z gs acc by
    change OracleCircuit.lookup (OracleCircuit.evalGates O₁ z C.gates []) C.output =
      OracleCircuit.lookup (OracleCircuit.evalGates O₂ z C.gates []) C.output
    rw [h C.gates [] hag]
  intro gs
  induction gs with
  | nil => intro acc _; rfl
  | cons gt tl ih =>
      intro acc hgs
      have hev : gt.eval O₁ z acc = gt.eval O₂ z acc := by
        cases gt with
        | falsum | verum | input _ | neg _ | conj _ _ => rfl
        | oracle us =>
            simp only [OracleCircuit.Gate.eval]
            exact hgs (us.map (OracleCircuit.lookup acc)) ⟨.oracle us, List.mem_cons_self, us, rfl, by simp⟩
      simp only [OracleCircuit.evalGates, hev]
      exact ih _ fun q ⟨gt', hm, us, heq, hlen⟩ =>
        hgs q ⟨gt', List.mem_cons_of_mem _ hm, us, heq, hlen⟩

/-! #### Adleman Helpers & Constructive `OMA ⊆ P/poly` (`[propext, Quot.sound]`) -/

private def tupleList {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | t + 1, xs => xs.flatMap fun a => (tupleList t xs).map (a :: ·)

private def sumList {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  (xs.map f).sum

@[simp] private theorem sumList_nil {α : Type} (f : α → Nat) : sumList ([] : List α) f = 0 := rfl

@[simp] private theorem sumList_cons {α : Type} (a : α) (xs : List α) (f : α → Nat) :
    sumList (a :: xs) f = f a + sumList xs f := by
  simp [sumList]

private theorem sumList_append {α : Type} (xs ys : List α) (f : α → Nat) :
    sumList (xs ++ ys) f = sumList xs f + sumList ys f := by
  simp [sumList, List.sum_append]

private theorem sumList_map {α β : Type} (xs : List α) (g : α → β) (f : β → Nat) :
    sumList (xs.map g) f = sumList xs (fun a => f (g a)) := by
  simp [sumList, List.map_map, Function.comp_def]

private theorem sumList_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Nat) :
    sumList (xs.flatMap g) f = sumList xs (fun a => sumList (g a) f) := by
  induction xs with
  | nil => rfl
  | cons a tl ih => simp only [List.flatMap_cons, sumList_append, sumList_cons, ih]

private theorem sumList_add {α : Type} (xs : List α) (f g : α → Nat) :
    sumList xs f + sumList xs g = sumList xs (fun a => f a + g a) := by
  induction xs with
  | nil => simp
  | cons a tl ih => simp only [sumList_cons]; omega

private theorem sumList_const {α : Type} (xs : List α) (c : Nat) :
    sumList xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [sumList]
  | cons a tl ih => rw [sumList_cons, ih, List.length_cons, Nat.succ_mul]; omega

private theorem sumList_mul_left {α : Type} (c : Nat) (xs : List α) (f : α → Nat) :
    c * sumList xs f = sumList xs (fun a => c * f a) := by
  induction xs with
  | nil => simp [sumList]
  | cons a tl ih => simp only [sumList_cons, Nat.mul_add, ih]

private theorem sumList_mul_right {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    sumList xs f * c = sumList xs (fun a => f a * c) := by
  induction xs with
  | nil => simp [sumList]
  | cons a tl ih => simp only [sumList_cons, Nat.add_mul, ih]

private theorem sumList_le_sumList {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : sumList xs f ≤ sumList xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a tl ih =>
      have ha : f a ≤ g a := h a List.mem_cons_self
      have htl : sumList tl f ≤ sumList tl g := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      simp only [sumList_cons]; omega

private theorem sumList_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumList xs (fun a => sumList ys (fun b => f a b)) =
      sumList ys (fun b => sumList xs (fun a => f a b)) := by
  induction xs with
  | nil =>
      simp only [sumList_nil]
      exact (sumList_const ys 0).symm.trans (by simp)
  | cons a tl ih =>
      simp only [sumList_cons, ih]
      exact sumList_add ys (f a) (fun b => sumList tl (fun x => f x b))

private theorem sumList_tupleList_prod {α : Type} (t : Nat) (xs : List α) (f : α → Nat) :
    sumList (tupleList t xs) (fun rs => (rs.map f).prod) = (sumList xs f) ^ t := by
  induction t with
  | zero => simp [tupleList, sumList]
  | succ t ih =>
      simp only [tupleList, sumList_flatMap, sumList_map]
      have hstep : sumList xs (fun a => sumList (tupleList t xs) (fun rs => ((a :: rs).map f).prod)) =
          sumList xs (fun a => f a * (sumList xs f) ^ t) := by
        refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
        have hm : sumList (tupleList t xs) (fun rs => f a * (rs.map f).prod) =
            f a * (sumList xs f) ^ t := by
          rw [← sumList_mul_left, ih]
        simpa only [List.map_cons, List.prod_cons] using hm
      rw [hstep, ← sumList_mul_right, Nat.pow_succ, Nat.mul_comm]

private theorem list_length_flatMap_const {α β : Type} (xs : List α) (g : α → List β) (M : Nat)
    (h : ∀ a ∈ xs, (g a).length = M) : (xs.flatMap g).length = xs.length * M := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
        h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
      omega

private theorem tupleList_length {α : Type} (t : Nat) (xs : List α) :
    (tupleList t xs).length = xs.length ^ t := by
  induction t with
  | zero => simp [tupleList]
  | succ t ih =>
      simp only [tupleList]
      rw [list_length_flatMap_const xs _ (xs.length ^ t) fun a _ => by simp [ih],
        Nat.pow_succ, Nat.mul_comm]

private theorem mem_tupleList {α : Type} (t : Nat) (xs : List α) {rs : List α} :
    rs ∈ tupleList t xs → rs.length = t ∧ ∀ r ∈ rs, r ∈ xs := by
  induction t generalizing rs with
  | zero =>
      intro h
      simp only [tupleList, List.mem_singleton] at h
      subst h
      exact ⟨rfl, fun _ hm => False.elim (List.not_mem_nil hm)⟩
  | succ t ih =>
      intro h
      simp only [tupleList, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨a, ha, rs', hrs', rfl⟩
      have ih' := ih hrs'
      refine ⟨by simp [ih'.1], fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | htl
      · exact ha
      · exact ih'.2 r htl

private theorem filter_complement_length_add {α : Type} (ws : List α) (P : α → Bool) :
    (ws.filter P).length + (ws.filter fun a => !P a).length = ws.length := by
  induction ws with
  | nil => simp
  | cons a tl ih =>
      cases hPa : P a <;> simp only [List.filter_cons, hPa, Bool.not_true, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

private theorem sumList_indicator_filter {α : Type} (ws : List α) (P : α → Bool) (c : Nat) :
    sumList ws (fun a => if P a then c else 0) = (ws.filter P).length * c := by
  induction ws with
  | nil => simp
  | cons a tl ih =>
      cases hPa : P a <;>
        simp only [sumList_cons, List.filter_cons, hPa, ↓reduceIte, Bool.false_eq_true,
          List.length_cons, Nat.succ_mul, ih] <;> omega

private theorem sumList_stepW (ws : List Word) (bad : Word → Bool) :
    sumList ws (fun r => if bad r then 2 else 1) = ws.length + (ws.filter bad).length := by
  induction ws with
  | nil => simp
  | cons a tl ih =>
      cases hba : bad a <;>
        simp only [sumList_cons, List.filter_cons, hba, ↓reduceIte, Bool.false_eq_true,
          List.length_cons, ih] <;> omega

private theorem prod_stepW_ge (rs : List Word) (bad : Word → Bool) :
    2 ^ (rs.filter bad).length ≤ (rs.map fun r => if bad r then 2 else 1).prod := by
  induction rs with
  | nil => simp
  | cons a tl ih =>
      cases hba : bad a
      · simp only [List.filter_cons, hba, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.prod_cons, Nat.one_mul, ih]
      · simp only [List.filter_cons, hba, ↓reduceIte, List.length_cons, List.map_cons,
          List.prod_cons, Nat.pow_succ]
        omega

private theorem adleman_exp_lt (n : Nat) :
    2 ^ n * 16 ^ (6 * (n + 1)) < 18 ^ (6 * (n + 1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
      have hstep : 2 * 16 ^ 6 < 18 ^ 6 := by decide
      have he1 : 6 * (n + 1 + 1) = 6 * (n + 1) + 6 := by omega
      rw [he1, Nat.pow_add 16, Nat.pow_add 18, Nat.pow_succ 2 n]
      have hassoc : 2 ^ n * 2 * (16 ^ (6 * (n + 1)) * 16 ^ 6) =
          (2 ^ n * 16 ^ (6 * (n + 1))) * (2 * 16 ^ 6) := by
        rw [Nat.mul_assoc (2 ^ n) 2, Nat.mul_comm 2 (16 ^ (6 * (n + 1)) * 16 ^ 6),
          Nat.mul_assoc (16 ^ (6 * (n + 1))) (16 ^ 6) 2, Nat.mul_comm (16 ^ 6) 2,
          ← Nat.mul_assoc (2 ^ n) (16 ^ (6 * (n + 1))) (2 * 16 ^ 6)]
      rw [hassoc]
      exact Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2 * 16 ^ 6))
        (Nat.mul_le_mul_left _ (Nat.le_of_lt hstep))

private theorem list_map_count_true {α : Type} (ws : List α) (f : α → Bool) :
    (ws.map f).count true = (ws.filter f).length := by
  induction ws with
  | nil => simp
  | cons a tl ih =>
      cases hfa : f a
      · simp only [List.map_cons, List.filter_cons, hfa, List.count_cons,
          Bool.false_eq_true, ↓reduceIte, beq_iff_eq, ih]
        omega
      · simp only [List.map_cons, List.filter_cons, hfa, List.count_cons, beq_self_eq_true,
          ↓reduceIte, List.length_cons, ih]

attribute [local irreducible] tupleList sumList

private theorem inPoly_prOMA_adleman_slice {V : Word → Word → Word → Bool}
    {O_yes O_no : Word → Bool} {cw kw cr kr cf kf : Nat}
    (hDisj : ∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true))
    (hCirc : HasPolyCircuits₃ V cw kw cr kr cf kf)
    (n : Nat) (w : Word) (hw : w.length = cw * (n + 1) ^ kw)
    (hCorr : ∀ x : Word, x.length = n →
      (O_yes x = true →
        2 * 2 ^ (cr * (n + 1) ^ kr) ≤
          3 * ((wordsOfLen (cr * (n + 1) ^ kr)).filter fun r => V x w r).length) ∧
      (O_no x = true → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
        3 * ((wordsOfLen (cr * (n + 1) ^ kr)).filter fun r => V x w' r).length ≤
          2 ^ (cr * (n + 1) ^ kr))) :
    ∃ C : OracleCircuit.Circuit,
      (OracleCircuit.encode C).length ≤
        8 * (n + 12 * (n + 1) * (cf * (n + 1) ^ kf) + (12 * (n + 1)) ^ 2 * 6 + 3) ^ 2 ∧
      C.WellFormed ∧ C.varCount = n ∧
      ∀ x : Word, x.length = n →
        (O_yes x = true → evalPure C x = true) ∧
        (O_no x = true → evalPure C x = false) := by
  let mw := cw * (n + 1) ^ kw
  let mr := cr * (n + 1) ^ kr
  let t := 12 * (n + 1)
  let half := 6 * (n + 1)
  have htw : t = 2 * half := by omega
  let bad (x r : Word) : Bool :=
    if O_yes x then !(V x w r) else if O_no x then V x w r else false
  let failsX (x : Word) (Rs : List Word) : Bool :=
    decide (half ≤ (Rs.filter (bad x)).length)
  let anyFails (Rs : List Word) : Bool :=
    (wordsOfLen n).any (fun x => failsX x Rs)
  let allTuples := tupleList t (wordsOfLen mr)
  have hBadBound : ∀ x : Word, x.length = n →
      3 * ((wordsOfLen mr).filter (bad x)).length ≤ 2 ^ mr := by
    intro x hx
    rcases hCorr x hx with ⟨hyes, hno⟩
    by_cases hOy : O_yes x = true
    · have h1 : 2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter fun r => V x w r).length := hyes hOy
      have hc := filter_complement_length_add (wordsOfLen mr) (fun r => V x w r)
      rw [SanthanamMA1LowerBound.wordsOfLen_length] at hc
      have hbad : (wordsOfLen mr).filter (bad x) = (wordsOfLen mr).filter (fun r => !V x w r) := by
        refine List.filter_congr fun r _ => ?_
        simp only [bad, hOy, ↓reduceIte]
      have hbl := congrArg List.length hbad
      let cT := ((wordsOfLen mr).filter fun r => V x w r).length
      let cF : Nat := ((wordsOfLen mr).filter fun a => !V x w a).length
      have h1' : 2 * 2 ^ mr ≤ 3 * cT := h1
      have hc' : cT + cF = 2 ^ mr := hc
      have hbl' : ((wordsOfLen mr).filter (bad x)).length = cF := hbl
      omega
    · have hOyF : O_yes x = false := Bool.eq_false_iff.mpr hOy
      by_cases hOn : O_no x = true
      · have h1 := hno hOn w (by omega)
        have hbad : (wordsOfLen mr).filter (bad x) = (wordsOfLen mr).filter (fun r => V x w r) := by
          refine List.filter_congr fun r _ => ?_
          simp only [bad, hOyF, Bool.false_eq_true, ↓reduceIte, hOn]
        rw [hbad]
        exact h1
      · have hOnF : O_no x = false := Bool.eq_false_iff.mpr hOn
        have hbad : (wordsOfLen mr).filter (bad x) = [] := by
          refine List.filter_eq_nil_iff.mpr fun r _ => ?_
          simp only [bad, hOyF, Bool.false_eq_true, ↓reduceIte, hOnF, not_false_eq_true]
        rw [hbad, List.length_nil, Nat.mul_zero]
        exact Nat.zero_le _
  have hPerX : ∀ x : Word, x.length = n →
      3 ^ t * sumList allTuples (fun Rs => if failsX x Rs then 2 ^ half else 0) ≤
        16 ^ half * (2 ^ mr) ^ t := by
    intro x hx
    have hle1 : sumList allTuples (fun Rs => if failsX x Rs then 2 ^ half else 0) ≤
        sumList allTuples (fun Rs => (Rs.map fun r => if bad x r then 2 else 1).prod) := by
      refine sumList_le_sumList allTuples _ _ fun Rs _ => ?_
      by_cases hf : failsX x Rs = true
      · simp only [hf, ↓reduceIte]
        have hbc : half ≤ (Rs.filter (bad x)).length := of_decide_eq_true hf
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hbc) (prod_stepW_ge Rs (bad x))
      · simp only [Bool.eq_false_iff.mpr hf, Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
    have hprod := sumList_tupleList_prod t (wordsOfLen mr) (fun r => if bad x r then 2 else 1)
    have hsum : sumList (wordsOfLen mr) (fun r => if bad x r then 2 else 1) =
        2 ^ mr + ((wordsOfLen mr).filter (bad x)).length := by
      rw [sumList_stepW, SanthanamMA1LowerBound.wordsOfLen_length]
    have hmul3 : 3 * sumList (wordsOfLen mr) (fun r => if bad x r then 2 else 1) ≤ 4 * 2 ^ mr := by
      have hb := hBadBound x hx
      rw [hsum]
      omega
    have hpow : 3 ^ t * (sumList (wordsOfLen mr) (fun r => if bad x r then 2 else 1)) ^ t ≤
        (4 * 2 ^ mr) ^ t := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hmul3 t
    have h4eq : (4 * 2 ^ mr) ^ t = 16 ^ half * (2 ^ mr) ^ t := by
      rw [Nat.mul_pow, htw, Nat.pow_mul 4 2 half]
    have h3s : 3 ^ t * sumList allTuples (fun Rs => if failsX x Rs then 2 ^ half else 0) ≤
        3 ^ t * (sumList (wordsOfLen mr) (fun r => if bad x r then 2 else 1)) ^ t := by
      rw [← hprod]
      exact Nat.mul_le_mul_left (3 ^ t) hle1
    rw [h4eq] at hpow; exact Nat.le_trans h3s hpow
  have hAnyLe : sumList allTuples (fun Rs => if anyFails Rs then 2 ^ half else 0) ≤
      sumList (wordsOfLen n) (fun x => sumList allTuples (fun Rs => if failsX x Rs then 2 ^ half else 0)) := by
    rw [sumList_swap]
    refine sumList_le_sumList allTuples _ _ fun Rs _ => ?_
    by_cases ha : anyFails Rs = true
    · simp only [ha, ↓reduceIte]
      rcases List.any_eq_true.mp ha with ⟨x, hxm, hxf⟩
      have hle' : sumList (wordsOfLen n) (fun y => if failsX y Rs then 2 ^ half else 0) =
          ((wordsOfLen n).filter fun y => failsX y Rs).length * 2 ^ half :=
        sumList_indicator_filter (wordsOfLen n) (fun y => failsX y Rs) (2 ^ half)
      rw [hle']
      have hpos : 0 < ((wordsOfLen n).filter fun y => failsX y Rs).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hxm, hxf⟩)
      exact Nat.le_mul_of_pos_left _ hpos
    · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
  have hTotBound : 3 ^ t * 2 ^ half * (allTuples.filter anyFails).length <
      18 ^ half * (2 ^ mr) ^ t := by
    have hL : 3 ^ t * 2 ^ half * (allTuples.filter anyFails).length =
        3 ^ t * sumList allTuples (fun Rs => if anyFails Rs then 2 ^ half else 0) := by
      rw [sumList_indicator_filter, Nat.mul_assoc, Nat.mul_comm (allTuples.filter anyFails).length]
    have hM1 : 3 ^ t * sumList allTuples (fun Rs => if anyFails Rs then 2 ^ half else 0) ≤
        sumList (wordsOfLen n) (fun x =>
          3 ^ t * sumList allTuples (fun Rs => if failsX x Rs then 2 ^ half else 0)) := by
      rw [← sumList_mul_left]
      exact Nat.mul_le_mul_left (3 ^ t) hAnyLe
    have hM2 : sumList (wordsOfLen n) (fun x =>
          3 ^ t * sumList allTuples (fun Rs => if failsX x Rs then 2 ^ half else 0)) ≤
        sumList (wordsOfLen n) (fun _ => 16 ^ half * (2 ^ mr) ^ t) :=
      sumList_le_sumList (wordsOfLen n) _ _ fun x hx =>
        hPerX x ((SanthanamMA1LowerBound.mem_wordsOfLen_iff n x).mp hx)
    have hM3 : sumList (wordsOfLen n) (fun _ => 16 ^ half * (2 ^ mr) ^ t) =
        2 ^ n * 16 ^ half * (2 ^ mr) ^ t := by
      rw [sumList_const, SanthanamMA1LowerBound.wordsOfLen_length, Nat.mul_assoc]
    have hAlt := Nat.mul_lt_mul_of_pos_right (adleman_exp_lt n)
      (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2)) : 0 < (2 ^ mr) ^ t)
    rw [hL]; exact Nat.lt_of_le_of_lt (Nat.le_trans hM1 (Nat.le_trans hM2 (le_of_eq hM3))) hAlt
  have h18eq : 3 ^ t * 2 ^ half = 18 ^ half := by
    rw [htw, Nat.pow_mul 3 2 half, ← Nat.mul_pow]
  have hGoodNonEmpty : (allTuples.filter fun Rs => !anyFails Rs) ≠ [] := by
    intro hEmpty
    have h0 : (allTuples.filter fun Rs => !anyFails Rs).length = 0 := by rw [hEmpty, List.length_nil]
    have hfc := filter_complement_length_add allTuples anyFails
    have hatLen : allTuples.length = (2 ^ mr) ^ t := by
      rw [tupleList_length, SanthanamMA1LowerBound.wordsOfLen_length]
    rw [h0, Nat.add_zero, hatLen] at hfc
    rw [hfc, h18eq] at hTotBound
    exact Nat.lt_irrefl _ hTotBound
  obtain ⟨Rs, hRs_mem⟩ : ∃ Rs, Rs ∈ allTuples.filter fun Rs => !anyFails Rs := by
    cases hflt : allTuples.filter fun Rs => !anyFails Rs with
    | nil => exact False.elim (hGoodNonEmpty hflt)
    | cons a _ => exact ⟨a, List.mem_cons_self⟩
  have hRsPair := List.mem_filter.mp hRs_mem
  have hRsTup := mem_tupleList t (wordsOfLen mr) hRsPair.1
  have hRsLen : Rs.length = t := hRsTup.1
  have hRsElem : ∀ r ∈ Rs, r.length = mr := fun r hr =>
    (SanthanamMA1LowerBound.mem_wordsOfLen_iff mr r).mp (hRsTup.2 r hr)
  have hRsGood : ∀ x : Word, x.length = n → (Rs.filter (bad x)).length < half := by
    intro x hx
    have hnot : anyFails Rs = false := by
      have h1 := hRsPair.2
      cases ha : anyFails Rs <;> simp [ha] at h1 ⊢
    have hfx : failsX x Rs = false := by
      by_contra hcon
      have htrue : failsX x Rs = true := Bool.eq_true_of_not_eq_false hcon
      have hany : anyFails Rs = true :=
        List.any_eq_true.mpr ⟨x, (SanthanamMA1LowerBound.mem_wordsOfLen_iff n x).mpr hx, htrue⟩
      rw [hany] at hnot
      exact Bool.noConfusion hnot
    have hnotle : ¬ (half ≤ (Rs.filter (bad x)).length) := by
      intro hle
      have htr : failsX x Rs = true := decide_eq_true hle
      rw [htr] at hfx
      exact Bool.noConfusion hfx
    omega
  obtain ⟨CV, hCVlen, hCVwf, hCVvc, hCVev⟩ := hCirc n mw mr (Nat.le_refl _) (Nat.le_refl _)
  let CVp := KannanTheorem.stripOracleCircuit CV
  have hCVp_pure : ∀ gt ∈ CVp.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us :=
    stripOracleCircuit_pure CV
  have hCVp_wf : CVp.WellFormed := stripOracleCircuit_wellFormed hCVwf
  have hCVp_vc : CVp.varCount = n + (mw + mr) := by
    dsimp only [CVp, KannanTheorem.stripOracleCircuit]
    rw [hCVvc, Nat.add_assoc]
  have hCVp_len : (OracleCircuit.encode CVp).length ≤ cf * (n + 1) ^ kf :=
    Nat.le_trans (encode_stripOracleCircuit_length_le CV) hCVlen
  have hCVp_gates : CVp.gates.length ≤ cf * (n + 1) ^ kf :=
    Nat.le_trans (gates_length_le_encode CVp) hCVp_len
  let Rs' := Rs.map (fun r => w ++ r)
  have hRs'Len : Rs'.length = t := by simp [Rs', hRsLen]
  have hRs'Elem : ∀ wr ∈ Rs', wr.length = mw + mr := by
    intro wr hwr
    rcases List.mem_map.mp hwr with ⟨r, hr, rfl⟩
    simp [hw, hRsElem r hr, mw]
  have hComp := composeHardwireCircuit_spec n (mw + mr) CVp Rs' (half + 1)
    hCVp_wf hCVp_vc hCVp_pure hRs'Elem
  rcases hComp with ⟨hDlen, hDwf, hDvc, hDev⟩
  have hDlen' : (OracleCircuit.encode (composeHardwireCircuit n (mw + mr) CVp Rs' (half + 1))).length ≤
      8 * (n + 12 * (n + 1) * (cf * (n + 1) ^ kf) + (12 * (n + 1)) ^ 2 * 6 + 3) ^ 2 := by
    have hmul : Rs'.length * CVp.gates.length ≤ t * (cf * (n + 1) ^ kf) :=
      Nat.mul_le_mul (le_of_eq hRs'Len) hCVp_gates
    have hsq : Rs'.length ^ 2 * 6 ≤ t ^ 2 * 6 := by
      rw [hRs'Len]
    have hbase : n + Rs'.length * CVp.gates.length + Rs'.length ^ 2 * 6 + 3 ≤
        n + t * (cf * (n + 1) ^ kf) + t ^ 2 * 6 + 3 := by omega
    exact Nat.le_trans hDlen (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 2))
  refine ⟨composeHardwireCircuit n (mw + mr) CVp Rs' (half + 1), hDlen', hDwf, hDvc,
    fun x hx => ?_⟩
  have hcount : (Rs'.map fun wr => evalPure CVp (x ++ wr)).count true =
      (Rs.filter fun r => V x w r).length := by
    have hmap : Rs'.map (fun wr => evalPure CVp (x ++ wr)) = Rs.map (fun r => V x w r) := by
      simp only [Rs', List.map_map]
      refine List.map_congr_left fun r hr => ?_
      change evalPure (KannanTheorem.stripOracleCircuit CV) (x ++ (w ++ r)) = V x w r
      rw [evalPure_stripOracleCircuit, ← List.append_assoc]
      exact hCVev x w r hx hw (hRsElem r hr)
    rw [hmap, list_map_count_true]
  have heval := hDev x hx
  rw [hcount] at heval
  constructor
  · intro hOy
    have hbad : Rs.filter (bad x) = Rs.filter (fun r => !V x w r) :=
      List.filter_congr fun r _ => by simp only [bad, hOy, ↓reduceIte]
    have hc := filter_complement_length_add Rs (fun r => V x w r)
    rw [← hbad, hRsLen] at hc
    have hlt := hRsGood x hx
    rw [heval]
    exact decide_eq_true (by omega)
  · intro hOn
    have hOyF : O_yes x = false := by
      cases hy : O_yes x with
      | false => rfl
      | true => exact False.elim (hDisj x ⟨hy, hOn⟩)
    have hbad : Rs.filter (bad x) = Rs.filter (fun r => V x w r) :=
      List.filter_congr fun r _ => by simp only [bad, hOyF, Bool.false_eq_true, ↓reduceIte, hOn]
    have hlt := hRsGood x hx
    rw [hbad] at hlt
    rw [heval]
    exact decide_eq_false (by omega)

/-- Every `OMA` language admits polynomial-size circuits (`OMA ⊆ P/poly`, Adleman's theorem),
proved completely constructively (`[propext, Quot.sound]`, zero `Classical.choice`). -/
theorem inPolyOMA_implies_inPPoly {L : Word → Bool} (hOMA : InPolyOMA L) :
    InPPoly L := by
  rcases hOMA with ⟨hDisj, V, cw, kw, cr, kr, cf, kf, hCirc, hWitness⟩
  let Cbase := 1 + 12 * cf + 144 * 6 + 3
  let K := max kf 1 + 1
  refine ⟨8 * Cbase ^ 2, 2 * K, fun n => ?_⟩
  rcases hWitness n with ⟨w, hw, hCorr⟩
  obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ :=
    inPoly_prOMA_adleman_slice hDisj hCirc n w hw hCorr
  set B := n + 12 * (n + 1) * (cf * (n + 1) ^ kf) + (12 * (n + 1)) ^ 2 * 6 + 3
  have h1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hnK : n ≤ 1 * (n + 1) ^ K := by
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.le_succ n)
      (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ K))
  have hkfK : (n + 1) ^ (kf + 1) ≤ (n + 1) ^ K := Nat.pow_le_pow_right h1 (by omega)
  have h2K : (n + 1) ^ 2 ≤ (n + 1) ^ K := Nat.pow_le_pow_right h1 (by omega)
  have ht1 : 12 * (n + 1) * (cf * (n + 1) ^ kf) = 12 * cf * (n + 1) ^ (kf + 1) := by
    rw [Nat.pow_succ (n + 1) kf, Nat.mul_assoc 12 (n + 1),
      Nat.mul_comm (n + 1) (cf * (n + 1) ^ kf), Nat.mul_assoc cf, ← Nat.mul_assoc 12 cf]
  have ht2 : (12 * (n + 1)) ^ 2 * 6 = 144 * 6 * (n + 1) ^ 2 := by
    rw [Nat.mul_pow]; change 144 * (n + 1) ^ 2 * 6 = 144 * 6 * (n + 1) ^ 2
    rw [Nat.mul_assoc, Nat.mul_comm ((n + 1) ^ 2) 6, ← Nat.mul_assoc]
  have h3K : 3 ≤ 3 * (n + 1) ^ K := Nat.le_mul_of_pos_right 3 (Nat.pow_pos h1)
  have hbase : B ≤ Cbase * (n + 1) ^ K := by
    have hmul : 12 * cf * (n + 1) ^ (kf + 1) ≤ 12 * cf * (n + 1) ^ K :=
      Nat.mul_le_mul_left _ hkfK
    have hmul2 : 144 * 6 * (n + 1) ^ 2 ≤ 144 * 6 * (n + 1) ^ K :=
      Nat.mul_le_mul_left _ h2K
    have hexp : Cbase * (n + 1) ^ K =
        1 * (n + 1) ^ K + 12 * cf * (n + 1) ^ K + 144 * 6 * (n + 1) ^ K + 3 * (n + 1) ^ K := by
      simp only [Cbase, Nat.add_mul]
    dsimp only [B]
    rw [ht1, ht2, hexp]
    omega
  have hlen : (OracleCircuit.encode C).length ≤ 8 * Cbase ^ 2 * (n + 1) ^ (2 * K) := by
    have hsq := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 2)
    rw [Nat.mul_pow Cbase ((n + 1) ^ K) 2, ← Nat.pow_mul (n + 1) K 2, Nat.mul_comm K 2,
      ← Nat.mul_assoc 8 (Cbase ^ 2) ((n + 1) ^ (2 * K))] at hsq
    exact Nat.le_trans hClen hsq
  refine ⟨C, hlen, hCwf, hCvc, fun x hx => ?_⟩
  rcases hCev x hx with ⟨hy, hn⟩
  cases hLx : L x
  · exact hn (by simp [hLx])
  · exact hy hLx

/-! ### Pure Gate-Stream Helpers (`initPureGates`, `emitCircuitList`) -/

private theorem pureGatesWF_pure {n : Nat} {gs : List OracleCircuit.Gate} (hwf : PureGatesWF n gs) :
    ∀ gt ∈ gs, ∀ us, gt ≠ OracleCircuit.Gate.oracle us := by
  intro gt hgt us
  rcases List.mem_iff_getElem.mp hgt with ⟨i, hi, rfl⟩
  exact (hwf ⟨i, hi⟩).2 us

private theorem pureGatesWF_snoc {n : Nat} {gs : List OracleCircuit.Gate} {gt : OracleCircuit.Gate}
    (hwf : PureGatesWF n gs) (hg : gt.valid n gs.length = true)
    (hno : ∀ us, gt ≠ OracleCircuit.Gate.oracle us) :
    PureGatesWF n (gs ++ [gt]) := by
  intro ⟨i, hi⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]
    exact hwf ⟨i, hlt⟩
  · have heq : i = gs.length := by omega
    subst heq
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_singleton]
    exact ⟨hg, hno⟩

private def initPureGates (n : Nat) : List OracleCircuit.Gate :=
  [.falsum, .verum] ++ (List.range n).map OracleCircuit.Gate.input

private theorem initPureGates_wf (n : Nat) : PureGatesWF n (initPureGates n) := by
  intro ⟨i, hi⟩
  simp only [initPureGates, List.length_append, List.length_cons, List.length_nil,
    List.length_map, List.length_range] at hi
  by_cases h0 : i = 0
  · subst h0; simp [initPureGates, OracleCircuit.Gate.valid]
  · by_cases h1 : i = 1
    · subst h1; simp [initPureGates, OracleCircuit.Gate.valid]
    · have h2 : 2 ≤ i := by omega
      have hj : i - 2 < ((List.range n).map OracleCircuit.Gate.input).length := by
        simp only [List.length_map, List.length_range]; omega
      simp only [initPureGates]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil, List.getElem_map, List.getElem_range]
      exact ⟨decide_eq_true (by omega), fun us heq => by cases heq⟩

private theorem initPureGates_length (n : Nat) : (initPureGates n).length = 2 + n := by
  simp [initPureGates]
  omega

private theorem evalGates_init_aux (n : Nat) (z : Word) (hz : z.length = n) :
    ∀ k : Nat, k ≤ n →
      OracleCircuit.evalGates emptyOracle z
        (((List.range k).map OracleCircuit.Gate.input)) [false, true] =
        [false, true] ++ z.take k := by
  intro k hk
  induction k with
  | zero => simp [OracleCircuit.evalGates]
  | succ k ih =>
      have hk' : k ≤ n := by omega
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        OracleCircuit.evalGates_append, ih hk']
      simp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval, OracleCircuit.lookup]
      have hzk : z[k]? = some z[k] := List.getElem?_eq_getElem (by omega)
      rw [hzk]
      simp only [Option.getD_some, List.take_succ_eq_append_getElem (by omega : k < z.length),
        List.append_assoc]

private theorem evalGates_initPureGates (n : Nat) (z : Word) (hz : z.length = n) :
    OracleCircuit.evalGates emptyOracle z (initPureGates n) [] = [false, true] ++ z := by
  have hev : OracleCircuit.evalGates emptyOracle z [.falsum, .verum] [] = [false, true] := rfl
  simp only [initPureGates, OracleCircuit.evalGates_append, hev]
  have h := evalGates_init_aux n z hz n (Nat.le_refl n)
  simpa only [List.take_of_length_le (Nat.le_of_eq hz)] using h

private theorem evalGates_prefix_lookup (z : Word) {gs gs' : List OracleCircuit.Gate}
    (hsuf : ∃ suf, gs' = gs ++ suf) {w : Nat} (hw : w < gs.length) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs' []) w =
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) w := by
  rcases hsuf with ⟨suf, rfl⟩
  exact evalGates_pure_prefix z (by simp only [List.length_nil, Nat.zero_add]; exact hw)

private theorem evalGates_snoc (z : Word) (gs : List OracleCircuit.Gate) (gt : OracleCircuit.Gate) :
    OracleCircuit.evalGates emptyOracle z (gs ++ [gt]) [] =
      OracleCircuit.evalGates emptyOracle z gs [] ++
        [gt.eval emptyOracle z (OracleCircuit.evalGates emptyOracle z gs [])] := by
  rw [OracleCircuit.evalGates_append]
  rfl

private theorem evalGates_snoc_lookup (z : Word) (gs : List OracleCircuit.Gate)
    (gt : OracleCircuit.Gate) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (gs ++ [gt]) []) gs.length =
      gt.eval emptyOracle z (OracleCircuit.evalGates emptyOracle z gs []) := by
  rw [evalGates_snoc, OracleCircuit.lookup]
  have hlen : (OracleCircuit.evalGates emptyOracle z gs []).length = gs.length := by
    simpa only [List.length_nil, Nat.zero_add] using evalGates_pure_length z gs []
  rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]

private theorem map_lookup_init (prefixW slice suffixW : Word) (off : Nat)
    (hoff : off = prefixW.length) :
    ((List.range slice.length).map (fun i =>
      OracleCircuit.lookup (prefixW ++ slice ++ suffixW) (off + i))) = slice := by
  subst hoff
  refine List.ext_getElem (by simp) fun i hi1 _ => ?_
  simp only [List.length_map, List.length_range] at hi1
  simp only [List.getElem_map, List.getElem_range, OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by simp; omega)]
  simp only [Option.getD_some, List.append_assoc, List.getElem_append_right (Nat.le_add_right _ _)]
  have h1 : prefixW.length + i - prefixW.length = i := by omega
  simp only [h1, List.getElem_append_left hi1]

attribute [local irreducible] initPureGates

private def emitCircuitList (gs : List OracleCircuit.Gate) (inWires : List Nat) :
    List OracleCircuit.Circuit → List OracleCircuit.Gate × List Nat
  | [] => (gs, [])
  | C :: Cs =>
      let r1 := emitSubCircuit gs inWires C
      let r2 := emitCircuitList r1.1 inWires Cs
      (r2.1, r1.2 :: r2.2)

private theorem emitCircuitList_spec (n S : Nat) (gs : List OracleCircuit.Gate)
    (inWires : List Nat) (Cs : List OracleCircuit.Circuit)
    (hwf0 : PureGatesWF n gs)
    (hCs : ∀ C ∈ Cs, C.WellFormed ∧ C.varCount = inWires.length ∧
      (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
      (OracleCircuit.encode C).length ≤ S)
    (hin : ∀ w ∈ inWires, w < gs.length) :
    let r := emitCircuitList gs inWires Cs
    PureGatesWF n r.1 ∧
    (∃ suf, r.1 = gs ++ suf) ∧
    r.1.length ≤ gs.length + Cs.length * S ∧
    r.2.length = Cs.length ∧
    (∀ w ∈ r.2, w < r.1.length) ∧
    ∀ z : Word,
      r.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r.1 [])) =
        Cs.map (fun C => evalPure C (inWires.map
          (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])))) := by
  induction Cs generalizing gs with
  | nil =>
      refine ⟨hwf0, ⟨[], by simp [emitCircuitList]⟩, by simp [emitCircuitList], rfl,
        fun _ h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
  | cons C tl ih =>
      rcases hCs C List.mem_cons_self with ⟨hCwf, hCvc, hCpure, hClen⟩
      have hCgates : C.gates.length ≤ S := Nat.le_trans (gates_length_le_encode C) hClen
      have hr1 := emitSubCircuit_spec n gs inWires C hwf0 hCwf hCvc hCpure hin
      rcases hr1 with ⟨hwf1, hsuf1, hlen1, hout1, hev1⟩
      have hin1 : ∀ w ∈ inWires, w < (emitSubCircuit gs inWires C).1.length := fun w hw => by
        have := hin w hw; omega
      have htl : ∀ C' ∈ tl, C'.WellFormed ∧ C'.varCount = inWires.length ∧
          (∀ g ∈ C'.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
          (OracleCircuit.encode C').length ≤ S := fun C' hmem =>
        hCs C' (List.mem_cons_of_mem _ hmem)
      have ihr := ih (emitSubCircuit gs inWires C).1 hwf1 htl hin1
      rcases ihr with ⟨hwf2, hsuf2, hlen2, hlenO2, hinO2, hev2⟩
      have hsuf12 : ∃ suf, (emitCircuitList gs inWires (C :: tl)).1 = gs ++ suf := by
        rcases hsuf1 with ⟨s1, hs1⟩
        rcases hsuf2 with ⟨s2, hs2⟩
        refine ⟨s1 ++ s2, ?_⟩
        change (emitCircuitList (emitSubCircuit gs inWires C).1 inWires tl).1 = gs ++ (s1 ++ s2)
        rw [hs2, hs1, List.append_assoc]
      have hlen12 : (emitCircuitList gs inWires (C :: tl)).1.length ≤
          gs.length + (C :: tl).length * S := by
        change (emitCircuitList (emitSubCircuit gs inWires C).1 inWires tl).1.length ≤
          gs.length + (tl.length + 1) * S
        rw [Nat.succ_mul]
        omega
      have hout1_2 : (emitSubCircuit gs inWires C).2 <
          (emitCircuitList gs inWires (C :: tl)).1.length := by
        rcases hsuf2 with ⟨s2, hs2⟩
        change (emitSubCircuit gs inWires C).2 <
          (emitCircuitList (emitSubCircuit gs inWires C).1 inWires tl).1.length
        rw [hs2, List.length_append]
        omega
      refine ⟨hwf2, hsuf12, hlen12, by simp [emitCircuitList, hlenO2], ?_, ?_⟩
      · intro w hw
        simp only [emitCircuitList, List.mem_cons] at hw
        rcases hw with rfl | hwtl
        · exact hout1_2
        · exact hinO2 w hwtl
      · intro z
        simp only [emitCircuitList, List.map_cons]
        have hhead : OracleCircuit.lookup
            (OracleCircuit.evalGates emptyOracle z
              (emitCircuitList (emitSubCircuit gs inWires C).1 inWires tl).1 [])
            (emitSubCircuit gs inWires C).2 =
            evalPure C (inWires.map
              (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []))) := by
          rw [evalGates_prefix_lookup z hsuf2 hout1]
          exact hev1 z
        have htail : (emitCircuitList (emitSubCircuit gs inWires C).1 inWires tl).2.map
            (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z
              (emitCircuitList (emitSubCircuit gs inWires C).1 inWires tl).1 [])) =
            tl.map (fun C' => evalPure C' (inWires.map
              (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])))) := by
          rw [hev2 z]
          refine List.map_congr_left fun C' _ => ?_
          congr 1
          refine List.map_congr_left fun w hw => ?_
          exact evalGates_prefix_lookup z hsuf1 (hin w hw)
        rw [hhead, htail]

/-! ### `J12a` Core Inclusion Lattice (`[propext, Quot.sound]`) -/

/-- `InPolyONP` lifts immediately to `InPoly_prONP` with complement NO-promise `!L`. -/
theorem inPolyONP_implies_inPoly_prONP {L : Word → Bool} (hONP : InPolyONP L) :
    InPoly_prONP L (fun x => !L x) := by
  refine ⟨fun q ⟨hy, hn⟩ => by simp [hy] at hn, ?_⟩
  rcases hONP with ⟨V, cw, kw, cf, kf, hCirc, hWit⟩
  refine ⟨V, cw, kw, cf, kf, hCirc, fun n => ?_⟩
  rcases hWit n with ⟨w, hw, hCorr⟩
  refine ⟨w, hw, fun x hx => ⟨(hCorr x hx).1, fun hnx => (hCorr x hx).2 (by simp at hnx; exact hnx)⟩⟩

/-- `InPoly_prONP` embeds directly into `InPoly_prOMA` (`mr = 0` deterministic coins). -/
theorem inPoly_prONP_implies_inPoly_prOMA {O_yes O_no : Word → Bool}
    (h : InPoly_prONP O_yes O_no) :
    InPoly_prOMA O_yes O_no := by
  rcases h with ⟨hDisj, V, cw, kw, cf, kf, hCirc, hWit⟩
  refine ⟨hDisj, fun x w _ => V x w, cw, kw, 0, 0,
    cf + 1 + cw + 0, max kf (max kw (max 0 1)),
    hasPolyCircuits₂_to_₃_ignore3 0 0 hCirc, fun n => ?_⟩
  rcases hWit n with ⟨w, hw, hCorr⟩
  refine ⟨w, hw, fun x hx => ?_⟩
  simp only [Nat.zero_mul, Nat.pow_zero]
  constructor
  · intro hy
    have hV := (hCorr x hx).1 hy
    have hflt : (wordsOfLen 0).filter (fun _ => V x w) = wordsOfLen 0 := by
      refine List.filter_eq_self.mpr fun _ _ => hV
    rw [hflt, SanthanamMA1LowerBound.wordsOfLen_length]
    decide
  · intro hn w' hw'
    have hV := (hCorr x hx).2 hn w' hw'
    have hflt : (wordsOfLen 0).filter (fun _ => V x w') = [] := by
      refine List.filter_eq_nil_iff.mpr fun _ _ => by simp [hV]
    rw [hflt, List.length_nil]
    decide

/-- `ONP ⊆ OMA`. -/
theorem inPolyONP_implies_inPolyOMA {L : Word → Bool} (hONP : InPolyONP L) :
    InPolyOMA L :=
  inPoly_prONP_implies_inPoly_prOMA (inPolyONP_implies_inPoly_prONP hONP)

/-- `ONP ⊆ OM` (`Test x g _ := V x g`, trivial oblivious refuter `v_n = []`). -/
theorem inPolyONP_implies_inPolyOM {L : Word → Bool} (hONP : InPolyONP L) :
    InPolyOM L := by
  rcases hONP with ⟨V, cw, kw, cf, kf, hCirc, hWit⟩
  refine ⟨V, fun x g _ => V x g, cw, kw, 0, 0, cf, kf,
    cf + 1 + cw + 0, max kf (max kw (max 0 1)),
    hCirc, hasPolyCircuits₂_to_₃_ignore3 0 0 hCirc, fun n => ?_⟩
  rcases hWit n with ⟨w, hw, hCorr⟩
  refine ⟨w, [], hw, by simp, fun x hx => ?_⟩
  have hdec : V x w = L x := by
    cases hLx : L x
    · exact (hCorr x hx).2 hLx w (by omega)
    · exact (hCorr x hx).1 hLx
  refine ⟨hdec, fun hLy _ _ => (hCorr x hx).1 hLy,
    fun hLn g' hg' => (hCorr x hx).2 hLn g' hg'⟩

/-- `ONP ⊆ NP` (`ObliviousSymmetricKannan.InPolyNP`). -/
theorem inPolyONP_implies_inPolyNP {L : Word → Bool} (hONP : InPolyONP L) :
    InPolyNP L := by
  rcases hONP with ⟨V, cw, kw, _, _, _, hWit⟩
  refine ⟨V, cw, kw, fun x => ?_⟩
  rcases hWit x.length with ⟨w, hw, hCorr⟩
  constructor
  · intro hLx
    exact ⟨w, by omega, (hCorr x rfl).1 hLx⟩
  · rintro ⟨w', hw', hV⟩
    cases hLx : L x
    · exact False.elim (Bool.noConfusion ((hCorr x rfl).2 hLx w' hw' ▸ hV))
    · rfl

/-- `InPoly_prOMA` lifts directly via `singleOracleQueryCircuit` to `InPolyP_prOMA`?
Specifically `InPolyOMA L → InPolyP_prOMA L` via `(L, !L)` queries. -/
theorem inPolyOMA_implies_inPolyP_prOMA {L : Word → Bool} (hOMA : InPolyOMA L) :
    InPolyP_prOMA L := by
  refine ⟨L, fun x => !L x, 8, 2, hOMA, fun n => ?_⟩
  rcases singleOracleQueryCircuit_spec n with ⟨hlen, hwf, hvc, hev⟩
  refine ⟨singleOracleQueryCircuit n, hlen, hwf, hvc, fun O hPV x hx => ?_⟩
  rw [hev O x hx]
  cases hLx : L x
  · exact (hPV x).2 (by simp [hLx])
  · exact (hPV x).1 hLx

/-- `ONP ⊆ P^{prOMA}`. -/
theorem inPolyONP_implies_inPolyP_prOMA {L : Word → Bool} (hONP : InPolyONP L) :
    InPolyP_prOMA L :=
  inPolyOMA_implies_inPolyP_prOMA (inPolyONP_implies_inPolyOMA hONP)

/-- `ONP ⊆ ZPP^{ONP}` (direct single-query `O = L` simulation). -/
theorem inPolyONP_implies_inPolyZPP_ONP {L : Word → Bool} (hONP : InPolyONP L) :
    InPolyZPP_ONP L := by
  refine ⟨L, 0, 0, 8, 2, 8, 2, hONP, fun n => ?_⟩
  rcases constBoolCircuit_spec (n + 0) true with ⟨hlok, hwfok, hvcok, _, _, hevok⟩
  rcases singleOracleQueryCircuit_spec n with ⟨hlans, hwfans, hvcans, hevans⟩
  refine ⟨constBoolCircuit (n + 0) true, singleOracleQueryCircuit n,
    hlok, hlans, hwfok, hvcok, hwfans, hvcans, fun x hx => ?_⟩
  have hmr0 : 0 * (n + 1) ^ 0 = 0 := by simp
  constructor
  · intro r hr _
    have hrnil : r = [] := List.eq_nil_of_length_eq_zero (by simpa [hmr0] using hr)
    subst hrnil
    simpa only [List.append_nil] using hevans L x hx
  · have hflt : (wordsOfLen (0 * (n + 1) ^ 0)).filter
        (fun r => OracleCircuit.evaluate L (constBoolCircuit (n + 0) true) (x ++ r)) =
        wordsOfLen 0 := by
      rw [hmr0]
      refine List.filter_eq_self.mpr fun r hr => ?_
      have hrl := (SanthanamMA1LowerBound.mem_wordsOfLen_iff 0 r).mp hr
      exact hevok L (x ++ r) (by simp [hx, hrl])
    rw [hflt, SanthanamMA1LowerBound.wordsOfLen_length, hmr0]
    decide

/-- `OM ⊆ OMIN` (`OL_2^P`). -/
theorem inPolyOM_implies_inPolyOMIN {L : Word → Bool} (hOM : InPolyOM L) :
    InPolyOMIN L := by
  rcases hOM with ⟨D, Test, cg, kg, cv, kv, cd, kd, ct, kt, hD, hTest, hWit⟩
  refine ⟨D, Test, cg, kg, cv, kv, cd, kd, ct, kt, hD, hTest, fun n => ?_⟩
  rcases hWit n with ⟨g, v, hg, hv, hCorr⟩
  exact ⟨g, hg, fun x hx => ⟨(hCorr x hx).1, (hCorr x hx).2.1,
    fun hLn => ⟨v, Nat.le_of_eq hv, (hCorr x hx).2.2 hLn⟩⟩⟩

/-- `OM ⊆ Circuit-O_2^P`. -/
theorem inPolyOM_implies_inCircuitO2P {L : Word → Bool} (hOM : InPolyOM L) :
    InCircuitO2P L := by
  rcases hOM with ⟨D, Test, cg, kg, cv, kv, _, _, ct, kt, _, hTest, hWit⟩
  refine ⟨cg, kg, cv, kv, ct, kt, fun n => ?_⟩
  rcases hWit n with ⟨g, v, hg, hv, hCorr⟩
  obtain ⟨CT, hCTlen, hCTwf, hCTvc, hCTev⟩ :=
    hTest n (cg * (n + 1) ^ kg) (cv * (n + 1) ^ kv) (Nat.le_refl _) (Nat.le_refl _)
  let CTp := KannanTheorem.stripOracleCircuit CT
  have hCTp_vc : CTp.varCount = n + cg * (n + 1) ^ kg + cv * (n + 1) ^ kv := by
    dsimp only [CTp, KannanTheorem.stripOracleCircuit]
    exact hCTvc
  refine ⟨CTp, g, v, Nat.le_trans (encode_stripOracleCircuit_length_le CT) hCTlen,
    stripOracleCircuit_wellFormed hCTwf, hCTp_vc, stripOracleCircuit_pure CT, hg, hv,
    fun x hx => ⟨fun hLt v' hv' => ?_, fun hLf g' hg' => ?_⟩⟩
  · change evalPure (KannanTheorem.stripOracleCircuit CT) (x ++ g ++ v') = true
    rw [evalPure_stripOracleCircuit, hCTev x g v' hx hg hv']
    exact (hCorr x hx).2.1 hLt v' (Nat.le_of_eq hv')
  · change evalPure (KannanTheorem.stripOracleCircuit CT) (x ++ g' ++ v) = false
    rw [evalPure_stripOracleCircuit, hCTev x g' v hx hg' hv]
    exact (hCorr x hx).2.2 hLf g' (Nat.le_of_eq hg')

/-- `OM ⊆ O_2^P` (`ObliviousSymmetricKannan.InPolyO2P`, 100% `[propext, Quot.sound]`). -/
theorem inPolyOM_implies_inPolyO2P {L : Word → Bool} (hOM : InPolyOM L) :
    InPolyO2P L := by
  rcases hOM with ⟨_, Test, cg, kg, cv, kv, _, _, _, _, _, _, hWit⟩
  refine ⟨Test, cg, kg, cv, kv, fun n => ?_⟩
  rcases hWit n with ⟨g, v, hg, hv, hCorr⟩
  exact ⟨g, v, Nat.le_of_eq hg, Nat.le_of_eq hv,
    fun x hx => ⟨(hCorr x hx).2.1, (hCorr x hx).2.2⟩⟩

/-- `OM ⊆ S_2^P` (`SymmetricAlternationKannan.InPolyS2P`, 100% `[propext, Quot.sound]`). -/
theorem inPolyOM_implies_inPolyS2P {L : Word → Bool} (hOM : InPolyOM L) :
    InPolyS2P L :=
  inPolyO2P_implies_inPolyS2P (inPolyOM_implies_inPolyO2P hOM)

/-- `OMIN ⊆ S_2^P` (`SymmetricAlternationKannan.InPolyS2P`, 100% `[propext, Quot.sound]`). -/
theorem inPolyOMIN_implies_inPolyS2P {L : Word → Bool} (hOMIN : InPolyOMIN L) :
    InPolyS2P L := by
  rcases hOMIN with ⟨_, Cert, cg, kg, cv, kv, _, _, _, _, _, _, hWit⟩
  refine ⟨Cert, cg, kg, cv, kv, fun x => ?_⟩
  rcases hWit x.length with ⟨g, hg, hCorr⟩
  exact ⟨fun hLx => ⟨g, Nat.le_of_eq hg, (hCorr x rfl).2.1 hLx⟩,
    fun hLx => (hCorr x rfl).2.2 hLx⟩

/-- `OM ⊆ P/poly` (`InPPoly`, 100% `[propext, Quot.sound]`). -/
theorem inPolyOM_implies_inPPoly {L : Word → Bool} (hOM : InPolyOM L) :
    InPPoly L := by
  rcases hOM with ⟨D, _, cg, kg, _, _, cd, kd, _, _, hD, _, hWit⟩
  exact hardwire_circuits₂_slice hD fun n =>
    let ⟨g, _, hg, _, hCorr⟩ := hWit n
    ⟨g, Nat.le_of_eq hg, fun x hx => (hCorr x hx).1⟩

/-- Every `P/poly` language sits in `P^{prOMA}` (`InPolyP_prOMA`, 0-query pure circuits). -/
theorem inPPoly_implies_inPolyP_prOMA {L : Word → Bool} (hP : InPPoly L) :
    InPolyP_prOMA L := by
  rcases hP with ⟨c, k, hC⟩
  have hTriv : InPoly_prOMA (fun _ => false) (fun _ => false) := by
    refine ⟨fun _ h => by simp at h, fun _ _ _ => false, 0, 0, 0, 0, 8, 2, ?_, fun n => ?_⟩
    · intro n m₁ m₂ _ _
      obtain ⟨hl, hwf, hvc, _, hev, _⟩ := constBoolCircuit_spec (n + m₁ + m₂) false
      refine ⟨constBoolCircuit (n + m₁ + m₂) false, ?_, hwf, hvc, fun x y z hx hy hz => ?_⟩
      · have h1 : 1 ≤ n + 1 := Nat.succ_pos n
        have hlen : n + m₁ + m₂ ≤ n := by
          have : m₁ ≤ 0 := by assumption
          have : m₂ ≤ 0 := by assumption
          omega
        exact Nat.le_trans hl (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 2))
      · exact hev (x ++ y ++ z) (by simp [hx, hy, hz, Nat.add_assoc])
    · exact ⟨[], rfl, fun _ _ => ⟨fun h => by simp at h, fun h => by simp at h⟩⟩
  refine ⟨fun _ => false, fun _ => false, c, k, hTriv, fun n => ?_⟩
  obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hC n
  let Cp := KannanTheorem.stripOracleCircuit C
  have hCp_vc : Cp.varCount = n := by
    dsimp only [Cp, KannanTheorem.stripOracleCircuit]; exact hCvc
  refine ⟨Cp, Nat.le_trans (encode_stripOracleCircuit_length_le C) hClen,
    stripOracleCircuit_wellFormed hCwf, hCp_vc, fun O _ x hx => ?_⟩
  rw [evaluate_eq_evalPure_of_pure (stripOracleCircuit_pure C) O x]
  rw [evalPure_stripOracleCircuit]
  exact hCev x hx

/-- Every `P/poly` language sits in `ZPP^{ONP}` (`InPolyZPP_ONP`, 0-query pure circuits). -/
theorem inPPoly_implies_inPolyZPP_ONP {L : Word → Bool} (hP : InPPoly L) :
    InPolyZPP_ONP L := by
  rcases hP with ⟨c, k, hC⟩
  have hTriv : InPolyONP (fun _ => false) := by
    refine ⟨fun _ _ => false, 0, 0, 8, 2, ?_, fun _ => ⟨[], rfl, fun _ _ => ⟨fun h => by simp at h, fun _ _ _ => rfl⟩⟩⟩
    intro n m hm
    obtain ⟨hl, hwf, hvc, _, hev, _⟩ := constBoolCircuit_spec (n + m) false
    have hm0 : m = 0 := by simpa using hm
    refine ⟨constBoolCircuit (n + m) false, ?_, hwf, hvc, fun x y hx hy => ?_⟩
    · subst hm0; simpa using hl
    · exact hev (x ++ y) (by simp [hx, hy])
  refine ⟨fun _ => false, 0, 0, 8, 2, c, k, hTriv, fun n => ?_⟩
  have hmr0 : 0 * (n + 1) ^ 0 = 0 := by simp
  obtain ⟨hlok, hwfok, hvcok, _, _, hevok⟩ := constBoolCircuit_spec (n + 0) true
  obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hC n
  let Cp := KannanTheorem.stripOracleCircuit C
  have hCp_vc : Cp.varCount = n + 0 * (n + 1) ^ 0 := by
    dsimp only [Cp, KannanTheorem.stripOracleCircuit]
    simpa [hmr0] using hCvc
  have hCok_vc : (constBoolCircuit (n + 0) true).varCount = n + 0 * (n + 1) ^ 0 := by
    simpa [hmr0] using hvcok
  refine ⟨constBoolCircuit (n + 0) true, Cp, hlok,
    Nat.le_trans (encode_stripOracleCircuit_length_le C) hClen,
    hwfok, hCok_vc, stripOracleCircuit_wellFormed hCwf, hCp_vc, fun x hx => ?_⟩
  constructor
  · intro r hr _
    have hrnil : r = [] := List.eq_nil_of_length_eq_zero (by simpa [hmr0] using hr)
    subst hrnil
    rw [List.append_nil, evaluate_eq_evalPure_of_pure (stripOracleCircuit_pure C)]
    change evalPure (KannanTheorem.stripOracleCircuit C) x = L x
    rw [evalPure_stripOracleCircuit]
    exact hCev x hx
  · have hflt : (wordsOfLen (0 * (n + 1) ^ 0)).filter
        (fun r => OracleCircuit.evaluate (fun _ => false) (constBoolCircuit (n + 0) true) (x ++ r)) =
        wordsOfLen 0 := by
      rw [hmr0]
      refine List.filter_eq_self.mpr fun r hr => ?_
      have hrl := (SanthanamMA1LowerBound.mem_wordsOfLen_iff 0 r).mp hr
      exact hevok (fun _ => false) (x ++ r) (by simp [hx, hrl])
    rw [hflt, SanthanamMA1LowerBound.wordsOfLen_length, hmr0]
    decide

/-- `OM ⊆ P^{prOMA}` (via pure decoder circuits / Adleman-free direct realization). -/
theorem inPolyOM_implies_inPolyP_prOMA {L : Word → Bool} (hOM : InPolyOM L) :
    InPolyP_prOMA L :=
  inPPoly_implies_inPolyP_prOMA (inPolyOM_implies_inPPoly hOM)

/-- `OM ⊆ ZPP^{ONP}`. -/
theorem inPolyOM_implies_inPolyZPP_ONP {L : Word → Bool} (hOM : InPolyOM L) :
    InPolyZPP_ONP L :=
  inPPoly_implies_inPolyZPP_ONP (inPolyOM_implies_inPPoly hOM)

attribute [local irreducible] emitCircuitList

/-- `OM_OGTD ⊆ OM` (Hirsch–Volkovich `TR26-328`: a three-stage randomized Generator–Tester–Decoder
collapses to deterministic oblivious `OM` by fixing a good coin string `r₀` and setting
`Test x g v := T₁ 0^n g v && D x g`). -/
theorem inPolyOM_OGTD_implies_inPolyOM {L : Word → Bool} (h : InPolyOM_OGTD L) :
    InPolyOM L := by
  rcases h with ⟨D, T₁, G, isGoodR, cg, kg, cv, kv, cr, kr, cd, kd, ct, kt, cG, kG,
    hD, hT₁, _, hCorr⟩
  let Test (x g v : Word) : Bool := T₁ (List.replicate x.length false) g v && D x g
  let K := max (max kd kt) (max kg kv) + 1
  let Ctot := 10 + 2 * cg + 2 * cv + cd + ct
  refine ⟨D, Test, cg, kg, cv, kv, cd, kd, 8 * (Ctot + 1) ^ 2, 2 * K, hD, ?_, fun n => ?_⟩
  · intro n m₁ m₂ hm₁ hm₂
    obtain ⟨CD, hCDlen, hCDwf, hCDvc, hCDev⟩ := hD n m₁ hm₁
    obtain ⟨CT, hCTlen, hCTwf, hCTvc, hCTev⟩ := hT₁ n m₁ m₂ hm₁ hm₂
    let CDp := KannanTheorem.stripOracleCircuit CD
    let CTp := KannanTheorem.stripOracleCircuit CT
    let tot := n + m₁ + m₂
    let gs0 := initPureGates tot
    have hwf0 : PureGatesWF tot gs0 := initPureGates_wf tot
    have hlen0 : gs0.length = 2 + tot := initPureGates_length tot
    let xWires : List Nat := (List.range n).map (fun i => 2 + i)
    let gWires : List Nat := (List.range m₁).map (fun i => 2 + n + i)
    let vWires : List Nat := (List.range m₂).map (fun i => 2 + n + m₁ + i)
    let tIn : List Nat := List.replicate n 0 ++ gWires ++ vWires
    let dIn : List Nat := xWires ++ gWires
    have htIn_len : CTp.varCount = tIn.length := by
      dsimp only [CTp, KannanTheorem.stripOracleCircuit, tIn, gWires, vWires]
      rw [hCTvc]
      simp only [List.length_append, List.length_replicate, List.length_map, List.length_range]
    have htIn_in : ∀ w ∈ tIn, w < gs0.length := by
      intro w hw
      rw [hlen0]
      simp only [tIn, gWires, vWires, List.mem_append, List.mem_replicate, List.mem_map,
        List.mem_range] at hw
      rcases hw with (⟨_, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;> omega
    let rT := emitSubCircuit gs0 tIn CTp
    have hrT := emitSubCircuit_spec tot gs0 tIn CTp hwf0
      (stripOracleCircuit_wellFormed hCTwf) htIn_len (stripOracleCircuit_pure CT) htIn_in
    rcases hrT with ⟨hwf1, hsuf1, hlen1, hout1, hev1⟩
    have hdIn_len : CDp.varCount = dIn.length := by
      dsimp only [CDp, KannanTheorem.stripOracleCircuit, dIn, xWires, gWires]
      rw [hCDvc]
      simp [List.length_append, List.length_map, List.length_range]
    have hdIn_in : ∀ w ∈ dIn, w < rT.1.length := by
      intro w hw
      rw [hlen1, hlen0]
      simp only [dIn, xWires, gWires, List.mem_append, List.mem_map, List.mem_range] at hw
      rcases hw with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
    let rD := emitSubCircuit rT.1 dIn CDp
    have hrD := emitSubCircuit_spec tot rT.1 dIn CDp hwf1
      (stripOracleCircuit_wellFormed hCDwf) hdIn_len (stripOracleCircuit_pure CD) hdIn_in
    rcases hrD with ⟨hwf2, hsuf2, hlen2, hout2, hev2⟩
    have hout1_2 : rT.2 < rD.1.length := by
      rw [hlen2]; exact Nat.lt_of_lt_of_le hout1 (Nat.le_add_right _ _)
    let gs3 := rD.1 ++ [.conj rT.2 rD.2]
    have hwf3 : PureGatesWF tot gs3 :=
      pureGatesWF_snoc hwf2 (decide_eq_true ⟨hout1_2, hout2⟩) (fun us h => by cases h)
    let Cfin : OracleCircuit.Circuit := ⟨tot, gs3, rD.1.length⟩
    have hCfin_wf : Cfin.WellFormed := pureGatesWF_wellFormed hwf3 (by simp [gs3])
    have hCfin_pure : ∀ gt ∈ Cfin.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us :=
      pureGatesWF_pure hwf3
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hCDg : CDp.gates.length ≤ cd * (n + 1) ^ kd :=
      Nat.le_trans (gates_length_le_encode CDp) (Nat.le_trans (encode_stripOracleCircuit_length_le CD) hCDlen)
    have hCTg : CTp.gates.length ≤ ct * (n + 1) ^ kt :=
      Nat.le_trans (gates_length_le_encode CTp) (Nat.le_trans (encode_stripOracleCircuit_length_le CT) hCTlen)
    have hlenF : (OracleCircuit.encode Cfin).length ≤ 8 * (Ctot + 1) ^ 2 * (n + 1) ^ (2 * K) := by
      have henc := encode_pure_circuit_length_le Cfin hCfin_wf rfl hCfin_pure
      have htot_le : tot ≤ 1 * (n + 1) ^ K + cg * (n + 1) ^ K + cv * (n + 1) ^ K := by
        have hnK : n ≤ 1 * (n + 1) ^ K := by
          rw [Nat.one_mul]
          exact Nat.le_trans (Nat.le_succ n) (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ K))
        have hm1K : m₁ ≤ cg * (n + 1) ^ K := poly_bound_up hm₁ (Nat.le_refl _) (by omega)
        have hm2K : m₂ ≤ cv * (n + 1) ^ K := poly_bound_up hm₂ (Nat.le_refl _) (by omega)
        dsimp only [tot]; omega
      have hcdK : CDp.gates.length ≤ cd * (n + 1) ^ K := poly_bound_up hCDg (Nat.le_refl _) (by omega)
      have hctK : CTp.gates.length ≤ ct * (n + 1) ^ K := poly_bound_up hCTg (Nat.le_refl _) (by omega)
      have hbase : tot + Cfin.gates.length + 1 ≤ (Ctot + 1) * (n + 1) ^ K := by
        have hgs3 : Cfin.gates.length = 2 + tot + CTp.gates.length + CDp.gates.length + 1 := by
          change gs3.length = _; simp only [gs3, List.length_append, List.length_cons, List.length_nil]
          rw [hlen2, hlen1, hlen0]
        have h1K : 1 ≤ (n + 1) ^ K := Nat.pow_pos h1
        have h2cg : 2 * (cg * (n + 1) ^ K) = (2 * cg) * (n + 1) ^ K := by rw [Nat.mul_assoc]
        have h2cv : 2 * (cv * (n + 1) ^ K) = (2 * cv) * (n + 1) ^ K := by rw [Nat.mul_assoc]
        have hexp : (Ctot + 1) * (n + 1) ^ K =
            10 * (n + 1) ^ K + (2 * cg) * (n + 1) ^ K + (2 * cv) * (n + 1) ^ K +
              cd * (n + 1) ^ K + ct * (n + 1) ^ K + 1 * (n + 1) ^ K := by
          simp only [Ctot, Nat.add_mul]
        rw [hgs3, hexp, ← h2cg, ← h2cv]
        omega
      have hsq := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 2)
      rw [Nat.mul_pow (Ctot + 1) ((n + 1) ^ K) 2, ← Nat.pow_mul (n + 1) K 2, Nat.mul_comm K 2,
        ← Nat.mul_assoc 8 ((Ctot + 1) ^ 2) ((n + 1) ^ (2 * K))] at hsq
      exact Nat.le_trans henc hsq
    refine ⟨Cfin, hlenF, hCfin_wf, rfl, fun x g v hx hg hv => ?_⟩
    have hzl : (x ++ g ++ v).length = tot := by simp [tot, hx, hg, hv, Nat.add_assoc]
    have hev0 := evalGates_initPureGates tot (x ++ g ++ v) hzl
    have hgw_raw : (List.range m₁).map (fun i =>
        OracleCircuit.lookup ([false, true] ++ (x ++ g ++ v)) (2 + n + i)) = g := by
      simpa only [hg, List.append_assoc] using
        map_lookup_init ([false, true] ++ x) g v (2 + n) (by simp [hx]; omega)
    have hvw_raw : (List.range m₂).map (fun i =>
        OracleCircuit.lookup ([false, true] ++ (x ++ g ++ v)) (2 + n + m₁ + i)) = v := by
      simpa only [hv, List.append_assoc, List.append_nil] using
        map_lookup_init ([false, true] ++ (x ++ g)) v [] (2 + n + m₁) (by simp [hx, hg]; omega)
    have hxw_raw : (List.range n).map (fun i =>
        OracleCircuit.lookup ([false, true] ++ (x ++ g ++ v)) (2 + i)) = x := by
      simpa only [hx, List.append_assoc] using
        map_lookup_init [false, true] x (g ++ v) 2 (by simp)
    have hin_map : (tIn.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v) gs0 []))) =
        List.replicate n false ++ g ++ v := by
      rw [hev0]
      simp only [tIn, gWires, vWires, List.map_append, List.map_replicate, List.map_map]
      have h0 : OracleCircuit.lookup ([false, true] ++ (x ++ g ++ v)) 0 = false := rfl
      simpa only [Function.comp_def, h0] using by rw [hgw_raw, hvw_raw, List.append_assoc]
    have hd_map : (dIn.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v) rT.1 []))) =
        x ++ g := by
      have hpr : dIn.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v) rT.1 [])) =
          dIn.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v) gs0 [])) := by
        refine List.map_congr_left fun w hw => ?_
        apply evalGates_prefix_lookup _ hsuf1
        rw [hlen0]
        simp only [dIn, xWires, gWires, List.mem_append, List.mem_map, List.mem_range] at hw
        rcases hw with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> omega
      rw [hpr, hev0]
      simp only [dIn, xWires, gWires, List.map_append, List.map_map, Function.comp_def,
        hxw_raw, hgw_raw]
    have hTval : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v) rD.1 []) rT.2 =
        T₁ (List.replicate n false) g v := by
      rw [evalGates_prefix_lookup _ hsuf2 hout1, hev1, hin_map]
      change evalPure (KannanTheorem.stripOracleCircuit CT) (List.replicate n false ++ g ++ v) = _
      rw [evalPure_stripOracleCircuit]
      exact hCTev (List.replicate n false) g v (by simp) hg hv
    have hDval : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v) rD.1 []) rD.2 =
        D x g := by
      rw [hev2, hd_map]
      change evalPure (KannanTheorem.stripOracleCircuit CD) (x ++ g) = _
      rw [evalPure_stripOracleCircuit]
      exact hCDev x g hx hg
    change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v) gs3 []) rD.1.length =
      Test x g v
    simp only [gs3]
    rw [evalGates_snoc_lookup]
    dsimp only [OracleCircuit.Gate.eval]
    rw [hTval, hDval]
    simp [Test, hx]
  · rcases hCorr n with ⟨v, hv, hGoodR, hBadG, hMaj⟩
    have hne : (wordsOfLen (cr * (n + 1) ^ kr)).filter (isGoodR n) ≠ [] := by
      intro hEmp
      have h0 : ((wordsOfLen (cr * (n + 1) ^ kr)).filter (isGoodR n)).length = 0 := by
        rw [hEmp, List.length_nil]
      rw [h0, Nat.mul_zero] at hMaj
      have hpos : 0 < 2 * 2 ^ (cr * (n + 1) ^ kr) := by positivity
      omega
    obtain ⟨r0, hr0⟩ : ∃ r0, r0 ∈ (wordsOfLen (cr * (n + 1) ^ kr)).filter (isGoodR n) := by
      cases hflt : (wordsOfLen (cr * (n + 1) ^ kr)).filter (isGoodR n) with
      | nil => exact False.elim (hne hflt)
      | cons a _ => exact ⟨a, List.mem_cons_self⟩
    have hr0_len : r0.length = cr * (n + 1) ^ kr :=
      (SanthanamMA1LowerBound.mem_wordsOfLen_iff _ _).mp (List.mem_filter.mp hr0).1
    rcases hGoodR r0 hr0_len (List.mem_filter.mp hr0).2 with ⟨hgLen, hTg, hDg⟩
    refine ⟨G n r0, v, hgLen, hv, fun x hx => ?_⟩
    refine ⟨hDg x hx, fun hLt v' hv' => ?_, fun hLf g' hg' => ?_⟩
    · simp only [Test, hx, hTg v' hv', hDg x hx, hLt, Bool.true_and]
    · simp only [Test, hx]
      cases hDx : D x g'
      · simp
      · have hex : ∃ y : Word, y.length = n ∧ D y g' ≠ L y :=
          ⟨x, hx, by simp [hDx, hLf]⟩
        simp [hBadG g' hg' hex]

/-- `OM_OGTD ⊆ OMA` (Hirsch–Volkovich `TR26-328`: the Arthur–Merlin protocol has Merlin send
the oblivious refuter `v_n` and Arthur sample coins `r`, evaluate `g := G n r`, and output
`T₁ 0^n g v ∧ D x g`, with 100% genuine pure circuit compilation). -/
theorem inPolyOM_OGTD_implies_inPolyOMA {L : Word → Bool} (h : InPolyOM_OGTD L) :
    InPolyOMA L := by
  rcases h with ⟨D, T₁, G, isGoodR, cg, kg, cv, kv, cr, kr, cd, kd, ct, kt, cG, kG,
    hD, hT₁, hGs, hCorr⟩
  let V (x v r : Word) : Bool :=
    let n := x.length
    if r.length = cr * (n + 1) ^ kr then
      T₁ (List.replicate n false) (G n r)
        (v ++ List.replicate (cv * (n + 1) ^ kv - v.length) false) && D x (G n r)
    else false
  let K := max (max kd kt) (max (kg + kG) (max kv kr)) + 1
  let Ctot := 10 + 2 * cv + 2 * cr + cg * cG + ct + cd
  refine ⟨fun q ⟨h1, h2⟩ => by simp [h1] at h2, V, cv, kv, cr, kr,
    8 * (Ctot + 1) ^ 2, 2 * K, ?_, fun n => ?_⟩
  · intro n m₁ m₂ hm₁ hm₂
    let mr := cr * (n + 1) ^ kr
    let mg := cg * (n + 1) ^ kg
    let mv := cv * (n + 1) ^ kv
    let tot := n + m₁ + m₂
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    by_cases hm2 : m₂ = mr
    · obtain ⟨Gs, hGslen, hGsC, hGsev⟩ := hGs n
      obtain ⟨CD, hCDlen, hCDwf, hCDvc, hCDev⟩ := hD n mg (Nat.le_refl _)
      obtain ⟨CT, hCTlen, hCTwf, hCTvc, hCTev⟩ := hT₁ n mg mv (Nat.le_refl _) (Nat.le_refl _)
      let GsP := Gs.map KannanTheorem.stripOracleCircuit
      let CDp := KannanTheorem.stripOracleCircuit CD
      let CTp := KannanTheorem.stripOracleCircuit CT
      let gs0 := initPureGates tot
      have hwf0 : PureGatesWF tot gs0 := initPureGates_wf tot
      have hlen0 : gs0.length = 2 + tot := initPureGates_length tot
      let xWires : List Nat := (List.range n).map (fun i => 2 + i)
      let vWires : List Nat :=
        (List.range m₁).map (fun i => 2 + n + i) ++ List.replicate (mv - m₁) 0
      let rWires : List Nat := (List.range m₂).map (fun i => 2 + n + m₁ + i)
      have hrW_len : rWires.length = mr := by simp [rWires, hm2]
      have hrW_in : ∀ w ∈ rWires, w < gs0.length := by
        intro w hw
        rw [hlen0]
        simp only [rWires, List.mem_map, List.mem_range] at hw
        rcases hw with ⟨i, hi, rfl⟩
        omega
      have hGsP_spec : ∀ C' ∈ GsP, C'.WellFormed ∧ C'.varCount = rWires.length ∧
          (∀ gt ∈ C'.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us) ∧
          (OracleCircuit.encode C').length ≤ cG * (n + 1) ^ kG := by
        intro C' hmem
        rcases List.mem_map.mp hmem with ⟨C, hCm, rfl⟩
        rcases hGsC C hCm with ⟨hCl, hCw, hCv⟩
        have hvc' : (KannanTheorem.stripOracleCircuit C).varCount = rWires.length := by
          change C.varCount = rWires.length
          rw [hCv, hrW_len]
        exact ⟨stripOracleCircuit_wellFormed hCw, hvc', stripOracleCircuit_pure C,
          Nat.le_trans (encode_stripOracleCircuit_length_le C) hCl⟩
      let rG := emitCircuitList gs0 rWires GsP
      have hrG := emitCircuitList_spec tot (cG * (n + 1) ^ kG) gs0 rWires GsP hwf0 hGsP_spec hrW_in
      rcases hrG with ⟨hwf1, hsuf1, hlen1, hglen1, hgin1, hev1⟩
      have hGsP_len : GsP.length = mg := by simp [GsP, hGslen, mg]
      have hgW_len : rG.2.length = mg := hglen1.trans hGsP_len
      let tIn : List Nat := List.replicate n 0 ++ rG.2 ++ vWires
      have htIn_len : CTp.varCount = tIn.length := by
        change CT.varCount = _
        rw [hCTvc]
        simp only [tIn, vWires, List.length_append, List.length_replicate,
          List.length_map, List.length_range, hgW_len]
        have hm1_le : m₁ ≤ mv := hm₁
        omega
      have htIn_in : ∀ w ∈ tIn, w < rG.1.length := by
        intro w hw
        simp only [tIn, vWires, List.mem_append, List.mem_replicate, List.mem_map,
          List.mem_range] at hw
        rcases hsuf1 with ⟨s1, hs1⟩
        have hgs0_le : gs0.length ≤ rG.1.length := by rw [hs1, List.length_append]; omega
        rcases hw with (⟨_, rfl⟩ | hwg) | (⟨i, hi, rfl⟩ | ⟨_, rfl⟩)
        · rw [hlen0] at hgs0_le; omega
        · exact hgin1 w hwg
        · rw [hlen0] at hgs0_le; omega
        · rw [hlen0] at hgs0_le; omega
      let rT := emitSubCircuit rG.1 tIn CTp
      have hrT := emitSubCircuit_spec tot rG.1 tIn CTp hwf1
        (stripOracleCircuit_wellFormed hCTwf) htIn_len (stripOracleCircuit_pure CT) htIn_in
      rcases hrT with ⟨hwf2, hsuf2, hlen2, hout2, hev2⟩
      let dIn : List Nat := xWires ++ rG.2
      have hdIn_len : CDp.varCount = dIn.length := by
        change CD.varCount = _
        rw [hCDvc]
        simp [dIn, xWires, hgW_len]
      have hdIn_in : ∀ w ∈ dIn, w < rT.1.length := by
        intro w hw
        rcases hsuf1 with ⟨s1, hs1⟩
        have hgs0_le : gs0.length ≤ rG.1.length := by rw [hs1, List.length_append]; omega
        rw [hlen2]
        simp only [dIn, xWires, List.mem_append, List.mem_map, List.mem_range] at hw
        rcases hw with ⟨i, hi, rfl⟩ | hwg
        · rw [hlen0] at hgs0_le; omega
        · have hw1 := hgin1 w hwg
          change w < rG.1.length at hw1
          omega
      let rD := emitSubCircuit rT.1 dIn CDp
      have hrD := emitSubCircuit_spec tot rT.1 dIn CDp hwf2
        (stripOracleCircuit_wellFormed hCDwf) hdIn_len (stripOracleCircuit_pure CD) hdIn_in
      rcases hrD with ⟨hwf3, hsuf3, hlen3, hout3, hev3⟩
      have hout2_3 : rT.2 < rD.1.length := by
        rw [hlen3]; exact Nat.lt_of_lt_of_le hout2 (Nat.le_add_right _ _)
      let gsF := rD.1 ++ [.conj rT.2 rD.2]
      have hwfF : PureGatesWF tot gsF :=
        pureGatesWF_snoc hwf3 (decide_eq_true ⟨hout2_3, hout3⟩) (fun us h => by cases h)
      let Cfin : OracleCircuit.Circuit := ⟨tot, gsF, rD.1.length⟩
      have hCfin_wf : Cfin.WellFormed := pureGatesWF_wellFormed hwfF (by simp [gsF])
      have hCfin_pure : ∀ gt ∈ Cfin.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us :=
        pureGatesWF_pure hwfF
      have hCDg : CDp.gates.length ≤ cd * (n + 1) ^ kd :=
        Nat.le_trans (gates_length_le_encode CDp) (Nat.le_trans (encode_stripOracleCircuit_length_le CD) hCDlen)
      have hCTg : CTp.gates.length ≤ ct * (n + 1) ^ kt :=
        Nat.le_trans (gates_length_le_encode CTp) (Nat.le_trans (encode_stripOracleCircuit_length_le CT) hCTlen)
      have hlenF : (OracleCircuit.encode Cfin).length ≤ 8 * (Ctot + 1) ^ 2 * (n + 1) ^ (2 * K) := by
        have henc := encode_pure_circuit_length_le Cfin hCfin_wf rfl hCfin_pure
        have htot_le : tot ≤ 1 * (n + 1) ^ K + cv * (n + 1) ^ K + cr * (n + 1) ^ K := by
          have hnK : n ≤ 1 * (n + 1) ^ K := by
            rw [Nat.one_mul]
            exact Nat.le_trans (Nat.le_succ n) (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ K))
          have hm1K : m₁ ≤ cv * (n + 1) ^ K := poly_bound_up hm₁ (Nat.le_refl _) (by omega)
          have hm2K : m₂ ≤ cr * (n + 1) ^ K := poly_bound_up hm₂ (Nat.le_refl _) (by omega)
          dsimp only [tot]; omega
        have hmgG : GsP.length * (cG * (n + 1) ^ kG) ≤ cg * cG * (n + 1) ^ K := by
          rw [hGsP_len]
          have h1p : cg * (n + 1) ^ kg * (cG * (n + 1) ^ kG) =
              cg * cG * ((n + 1) ^ kg * (n + 1) ^ kG) := by
            rw [Nat.mul_assoc cg ((n + 1) ^ kg) (cG * (n + 1) ^ kG),
              Nat.mul_comm ((n + 1) ^ kg) (cG * (n + 1) ^ kG),
              Nat.mul_assoc cG ((n + 1) ^ kG) ((n + 1) ^ kg),
              Nat.mul_comm ((n + 1) ^ kG) ((n + 1) ^ kg),
              ← Nat.mul_assoc cg cG]
          rw [h1p, ← Nat.pow_add]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by omega))
        have hcdK : CDp.gates.length ≤ cd * (n + 1) ^ K := poly_bound_up hCDg (Nat.le_refl _) (by omega)
        have hctK : CTp.gates.length ≤ ct * (n + 1) ^ K := poly_bound_up hCTg (Nat.le_refl _) (by omega)
        have hgsF : Cfin.gates.length ≤ rG.1.length + CTp.gates.length + CDp.gates.length + 1 := by
          change gsF.length ≤ _
          simp only [gsF, List.length_append, List.length_cons, List.length_nil]
          rw [hlen3, hlen2]
        have hrG_le : rG.1.length ≤ 2 + tot + cg * cG * (n + 1) ^ K := by
          rw [← hlen0]
          exact Nat.le_trans hlen1 (Nat.add_le_add_left hmgG gs0.length)
        have hbase : tot + Cfin.gates.length + 1 ≤ (Ctot + 1) * (n + 1) ^ K := by
          have h1K : 1 ≤ (n + 1) ^ K := Nat.pow_pos h1
          have h2cv : 2 * (cv * (n + 1) ^ K) = (2 * cv) * (n + 1) ^ K := by rw [Nat.mul_assoc]
          have h2cr : 2 * (cr * (n + 1) ^ K) = (2 * cr) * (n + 1) ^ K := by rw [Nat.mul_assoc]
          have hexp : (Ctot + 1) * (n + 1) ^ K =
              10 * (n + 1) ^ K + (2 * cv) * (n + 1) ^ K + (2 * cr) * (n + 1) ^ K +
                cg * cG * (n + 1) ^ K + ct * (n + 1) ^ K + cd * (n + 1) ^ K + 1 * (n + 1) ^ K := by
            simp only [Ctot, Nat.add_mul]
          rw [hexp, ← h2cv, ← h2cr]
          omega
        have hsq := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 2)
        rw [Nat.mul_pow (Ctot + 1) ((n + 1) ^ K) 2, ← Nat.pow_mul (n + 1) K 2, Nat.mul_comm K 2,
          ← Nat.mul_assoc 8 ((Ctot + 1) ^ 2) ((n + 1) ^ (2 * K))] at hsq
        exact Nat.le_trans henc hsq
      refine ⟨Cfin, hlenF, hCfin_wf, rfl, fun x v r hx hv hr => ?_⟩
      have hzl : (x ++ v ++ r).length = tot := by simp [tot, hx, hv, hr, Nat.add_assoc]
      have hev0 := evalGates_initPureGates tot (x ++ v ++ r) hzl
      have h0 : OracleCircuit.lookup ([false, true] ++ (x ++ v ++ r)) 0 = false := rfl
      have hxw0 : ((List.range n).map (fun i =>
          OracleCircuit.lookup ([false, true] ++ (x ++ v ++ r)) (2 + i))) = x := by
        simpa only [hx, List.append_assoc] using
          map_lookup_init [false, true] x (v ++ r) 2 (by simp)
      have hvw0 : ((List.range m₁).map (fun i =>
          OracleCircuit.lookup ([false, true] ++ (x ++ v ++ r)) (2 + n + i))) = v := by
        simpa only [hv, List.append_assoc] using
          map_lookup_init ([false, true] ++ x) v r (2 + n) (by simp [hx]; omega)
      have hrw0 : ((List.range m₂).map (fun i =>
          OracleCircuit.lookup ([false, true] ++ (x ++ v ++ r)) (2 + n + m₁ + i))) = r := by
        simpa only [hr, List.append_assoc, List.append_nil] using
          map_lookup_init ([false, true] ++ (x ++ v)) r [] (2 + n + m₁) (by simp [hx, hv]; omega)
      have hGvals : rG.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rG.1 [])) =
          G n r := by
        rw [hev1 (x ++ v ++ r)]
        have hrin : rWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) gs0 [])) = r := by
          rw [hev0]
          simpa only [rWires, List.map_map, Function.comp_def] using hrw0
        rw [hrin, ← hGsev r (hr.trans hm2)]
        simp only [GsP, List.map_map]
        refine List.map_congr_left fun C _ => ?_
        exact evalPure_stripOracleCircuit C r
      have ht_map : tIn.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rG.1 [])) =
          List.replicate n false ++ G n r ++ (v ++ List.replicate (mv - m₁) false) := by
        simp only [tIn, vWires, List.map_append, List.map_replicate, List.map_map]
        have h0_1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rG.1 []) 0 = false := by
          rw [evalGates_prefix_lookup _ hsuf1 (by rw [hlen0]; omega), hev0]
          exact h0
        have hvw_1 : (List.range m₁).map (fun i =>
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rG.1 []) (2 + n + i)) = v := by
          have hs : (List.range m₁).map (fun i =>
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rG.1 []) (2 + n + i)) =
              (List.range m₁).map (fun i =>
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) gs0 []) (2 + n + i)) := by
            refine List.map_congr_left fun i hi => ?_
            have hi' : i < m₁ := List.mem_range.mp hi
            exact evalGates_prefix_lookup (x ++ v ++ r) hsuf1 (by rw [hlen0]; omega)
          rw [hs, hev0]
          exact hvw0
        simpa only [Function.comp_def, h0_1] using by rw [hGvals, hvw_1, List.append_assoc]
      have hd_map : dIn.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rT.1 [])) =
          x ++ G n r := by
        simp only [dIn, xWires, List.map_append, List.map_map]
        have hxw_2 : (List.range n).map (fun i =>
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rT.1 []) (2 + i)) = x := by
          have hs : (List.range n).map (fun i =>
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rT.1 []) (2 + i)) =
              (List.range n).map (fun i =>
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) gs0 []) (2 + i)) := by
            refine List.map_congr_left fun i hi => ?_
            have hi' : i < n := List.mem_range.mp hi
            have h1' : 2 + i < rG.1.length := by
              rcases hsuf1 with ⟨s1, hs1⟩; rw [hs1, List.length_append, hlen0]; omega
            rw [evalGates_prefix_lookup _ hsuf2 h1',
              evalGates_prefix_lookup _ hsuf1 (by rw [hlen0]; omega)]
          rw [hs, hev0]
          exact hxw0
        have hgw_2 : rG.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rT.1 [])) = G n r := by
          have hs : rG.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rT.1 [])) =
              rG.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rG.1 [])) :=
            List.map_congr_left fun w hw => evalGates_prefix_lookup _ hsuf2 (hgin1 w hw)
          rw [hs, hGvals]
        simpa only [Function.comp_def] using by rw [hxw_2, hgw_2]
      have hTval : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rD.1 []) rT.2 =
          T₁ (List.replicate n false) (G n r) (v ++ List.replicate (mv - m₁) false) := by
        rw [evalGates_prefix_lookup _ hsuf3 hout2, hev2, ht_map]
        change evalPure (KannanTheorem.stripOracleCircuit CT) _ = _
        rw [evalPure_stripOracleCircuit]
        exact hCTev (List.replicate n false) (G n r) (v ++ List.replicate (mv - m₁) false)
          (by simp) (by rw [← hGvals]; simp [hgW_len]) (by simp; omega)
      have hDval : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) rD.1 []) rD.2 =
          D x (G n r) := by
        rw [hev3, hd_map]
        change evalPure (KannanTheorem.stripOracleCircuit CD) _ = _
        rw [evalPure_stripOracleCircuit]
        exact hCDev x (G n r) hx (by rw [← hGvals]; simp [hgW_len])
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ v ++ r) gsF []) rD.1.length =
        V x v r
      simp only [gsF]
      rw [evalGates_snoc_lookup]
      dsimp only [OracleCircuit.Gate.eval]
      rw [hTval, hDval]
      simp [V, hx, hv, hr, hm2, mr, mv]
    · obtain ⟨hl, hwf, hvc, _, hev, _⟩ := constBoolCircuit_spec tot false
      have htot_le : tot ≤ 1 * (n + 1) ^ K + cv * (n + 1) ^ K + cr * (n + 1) ^ K := by
        have hnK : n ≤ 1 * (n + 1) ^ K := by
          rw [Nat.one_mul]
          exact Nat.le_trans (Nat.le_succ n) (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ K))
        have hm1K : m₁ ≤ cv * (n + 1) ^ K := poly_bound_up hm₁ (Nat.le_refl _) (by omega)
        have hm2K : m₂ ≤ cr * (n + 1) ^ K := poly_bound_up hm₂ (Nat.le_refl _) (by omega)
        dsimp only [tot]; omega
      have hbase : tot + 1 ≤ (Ctot + 1) * (n + 1) ^ K := by
        have h1K : 1 ≤ (n + 1) ^ K := Nat.pow_pos h1
        have h2cv : 2 * (cv * (n + 1) ^ K) = (2 * cv) * (n + 1) ^ K := by rw [Nat.mul_assoc]
        have h2cr : 2 * (cr * (n + 1) ^ K) = (2 * cr) * (n + 1) ^ K := by rw [Nat.mul_assoc]
        have hexp : (Ctot + 1) * (n + 1) ^ K =
            10 * (n + 1) ^ K + (2 * cv) * (n + 1) ^ K + (2 * cr) * (n + 1) ^ K +
              cg * cG * (n + 1) ^ K + ct * (n + 1) ^ K + cd * (n + 1) ^ K + 1 * (n + 1) ^ K := by
          simp only [Ctot, Nat.add_mul]
        rw [hexp, ← h2cv, ← h2cr]; omega
      have hlenF : (OracleCircuit.encode (constBoolCircuit tot false)).length ≤
          8 * (Ctot + 1) ^ 2 * (n + 1) ^ (2 * K) := by
        have hsq := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 2)
        rw [Nat.mul_pow (Ctot + 1) ((n + 1) ^ K) 2, ← Nat.pow_mul (n + 1) K 2, Nat.mul_comm K 2,
          ← Nat.mul_assoc 8 ((Ctot + 1) ^ 2) ((n + 1) ^ (2 * K))] at hsq
        exact Nat.le_trans hl hsq
      refine ⟨constBoolCircuit tot false, hlenF, hwf, hvc, fun x v r hx hv hr => ?_⟩
      rw [hev (x ++ v ++ r) (by simp [tot, hx, hv, hr, Nat.add_assoc])]
      have hne : m₂ ≠ cr * (n + 1) ^ kr := hm2
      simp only [V, hx, hr, hne, ↓reduceIte]
  · rcases hCorr n with ⟨v, hv, hGoodR, _, hMaj⟩
    refine ⟨v, hv, fun x hx => ?_⟩
    constructor
    · intro hLx
      have hsub : ((wordsOfLen (cr * (n + 1) ^ kr)).filter (isGoodR n)).length ≤
          ((wordsOfLen (cr * (n + 1) ^ kr)).filter fun r => V x v r).length := by
        refine List.Sublist.length_le ?_
        have h1 : (wordsOfLen (cr * (n + 1) ^ kr)).filter (isGoodR n) =
            ((wordsOfLen (cr * (n + 1) ^ kr)).filter fun r => V x v r).filter (isGoodR n) := by
          rw [List.filter_filter]
          refine List.filter_congr fun r hr => ?_
          have hrl := (SanthanamMA1LowerBound.mem_wordsOfLen_iff _ _).mp hr
          cases hg : isGoodR n r
          · simp
          · rcases hGoodR r hrl hg with ⟨_, hTg, hDg⟩
            have hv0 : cv * (n + 1) ^ kv - v.length = 0 := by omega
            have hpad : v ++ List.replicate (cv * (n + 1) ^ kv - v.length) false = v := by
              simp [hv0]
            simp [V, hx, hrl, hpad, hTg v (Nat.le_of_eq hv), hDg x hx, hLx]
        rw [h1]
        exact List.filter_sublist
      omega
    · intro hLf v' _
      have hLxF : L x = false := by simpa using hLf
      have hsub : ((wordsOfLen (cr * (n + 1) ^ kr)).filter fun r => V x v' r).length ≤
          ((wordsOfLen (cr * (n + 1) ^ kr)).filter fun r => !isGoodR n r).length := by
        refine List.Sublist.length_le ?_
        have h1 : (wordsOfLen (cr * (n + 1) ^ kr)).filter (fun r => V x v' r) =
            ((wordsOfLen (cr * (n + 1) ^ kr)).filter fun r => !isGoodR n r).filter
              (fun r => V x v' r) := by
          rw [List.filter_filter]
          refine List.filter_congr fun r hr => ?_
          have hrl := (SanthanamMA1LowerBound.mem_wordsOfLen_iff _ _).mp hr
          cases hg : isGoodR n r
          · simp
          · rcases hGoodR r hrl hg with ⟨_, _, hDg⟩
            simp [V, hx, hrl, hDg x hx, hLxF]
        rw [h1]
        exact List.filter_sublist
      have hc := filter_complement_length_add (wordsOfLen (cr * (n + 1) ^ kr)) (isGoodR n)
      rw [SanthanamMA1LowerBound.wordsOfLen_length] at hc
      let nGood := ((wordsOfLen (cr * (n + 1) ^ kr)).filter (isGoodR n)).length
      let nBad := ((wordsOfLen (cr * (n + 1) ^ kr)).filter fun a => !isGoodR n a).length
      have hsame : ((wordsOfLen (cr * (n + 1) ^ kr)).filter fun r => !isGoodR n r).length = nBad := rfl
      have hsub' : ((wordsOfLen (cr * (n + 1) ^ kr)).filter fun r => V x v' r).length ≤ nBad := by
        rw [← hsame]; exact hsub
      have hc' : nGood + nBad = 2 ^ (cr * (n + 1) ^ kr) := hc
      have hMaj' : 2 * 2 ^ (cr * (n + 1) ^ kr) ≤ 3 * nGood := hMaj
      omega

/-- `OM_OGTD ⊆ P^{prOMA}` (via `OM_OGTD ⊆ OMA ⊆ P^{prOMA}`). -/
theorem inPolyOM_OGTD_implies_inPolyP_prOMA {L : Word → Bool} (h : InPolyOM_OGTD L) :
    InPolyP_prOMA L :=
  inPolyOMA_implies_inPolyP_prOMA (inPolyOM_OGTD_implies_inPolyOMA h)

/-- `OM_OGTD ⊆ ZPP^{ONP}` (via `OM_OGTD ⊆ OM ⊆ ZPP^{ONP}`). -/
theorem inPolyOM_OGTD_implies_inPolyZPP_ONP {L : Word → Bool} (h : InPolyOM_OGTD L) :
    InPolyZPP_ONP L :=
  inPolyOM_implies_inPolyZPP_ONP (inPolyOM_OGTD_implies_inPolyOM h)

/-! ### `O_2^P = ONP^{prONP}` (`TR26-250`, Relational & Circuit-Bounded `[propext, Quot.sound]`) -/

private theorem exists_list_of_forall_lt {α : Type} {P : Nat → α → Prop} :
    ∀ B : Nat, (∀ m : Nat, m < B → ∃ w : α, P m w) →
      ∃ ws : List α, ws.length = B ∧ ∀ (m : Nat) (hm : m < ws.length), P m (ws[m]'hm)
  | 0, _ => ⟨[], rfl, fun _ hm => False.elim (Nat.not_lt_zero _ hm)⟩
  | B + 1, h => by
      rcases exists_list_of_forall_lt B (fun m hm => h m (Nat.lt_succ_of_lt hm)) with
        ⟨ws, hlen, hP⟩
      rcases h B (Nat.lt_succ_self B) with ⟨wB, hwB⟩
      refine ⟨ws ++ [wB], by simp [hlen], fun m hm => ?_⟩
      have hm' : m < B + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil, hlen] at hm
        exact hm
      by_cases hlt : m < B
      · have hml : m < ws.length := by omega
        rw [List.getElem_append_left hml]
        exact hP m hml
      · have hmB : m = B := by omega
        subst hmB
        rw [List.getElem_append_right (by omega)]
        simp only [hlen, Nat.sub_self, List.getElem_singleton]
        exact hwB

private def encPair (x y : Word) : Word :=
  OracleCircuit.unary x.length ++ x ++ y

private def decPair (q : Word) : Option (Word × Word) :=
  match OracleCircuit.parseUnary q with
  | none => none
  | some (nx, tail) =>
      if nx ≤ tail.length then some (tail.take nx, tail.drop nx) else none

private theorem encPair_length (x y : Word) :
    (encPair x y).length = x.length + 1 + x.length + y.length := by
  simp only [encPair, List.length_append, OracleCircuit.unary_length]

private theorem decPair_encPair (x y : Word) :
    decPair (encPair x y) = some (x, y) := by
  simp only [decPair, encPair, List.append_assoc, OracleCircuit.parseUnary_append]
  have hle : x.length ≤ (x ++ y).length := by simp
  simp only [hle, ↓reduceIte, List.take_left' rfl, List.drop_left' rfl]

private theorem decPair_sound {q x y : Word} (h : decPair q = some (x, y)) :
    q = encPair x y ∧ x.length + 1 + x.length + y.length = q.length := by
  unfold decPair at h
  cases hp : OracleCircuit.parseUnary q with
  | none => simp [hp] at h
  | some p =>
      rcases p with ⟨nx, tail⟩
      simp only [hp] at h
      split_ifs at h with hle
      have heq := Option.some.inj h
      rcases Prod.ext_iff.mp heq with ⟨hx, hy⟩
      have hx' : x = tail.take nx := hx.symm
      have hy' : y = tail.drop nx := hy.symm
      have hsound := OracleCircuit.parseUnary_sound q nx tail hp
      have hlenx : x.length = nx := by rw [hx', List.length_take_of_le hle]
      have hcat : x ++ y = tail := by rw [hx', hy', List.take_append_drop]
      have hq : q = encPair x y := by rw [hsound, ← hcat, ← hlenx, encPair, List.append_assoc]
      refine ⟨hq, ?_⟩
      rw [hq, encPair_length]

private def encSlot (slot : Nat) (w : Word) : Word :=
  let u := OracleCircuit.unary w.length ++ w
  u ++ List.replicate (slot - u.length) false

private def decSlot (chunk : Word) : Option Word :=
  match OracleCircuit.parseUnary chunk with
  | none => none
  | some (len, tail) => if len ≤ tail.length then some (tail.take len) else none

private theorem encSlot_length {slot : Nat} {w : Word} (h : 2 * w.length + 1 ≤ slot) :
    (encSlot slot w).length = slot := by
  simp only [encSlot, List.length_append, OracleCircuit.unary_length, List.length_replicate]
  omega

private theorem decSlot_encSlot (slot : Nat) (w : Word) :
    decSlot (encSlot slot w) = some w := by
  simp only [decSlot, encSlot, List.append_assoc, OracleCircuit.parseUnary_append]
  have hle : w.length ≤ (w ++ List.replicate (slot - (OracleCircuit.unary w.length ++ w).length) false).length := by
    simp
  simp only [hle, ↓reduceIte, List.take_left' rfl]

private def packSlots (slot : Nat) (ws : List Word) : Word :=
  ws.flatMap (encSlot slot)

private theorem packSlots_length (slot : Nat) (ws : List Word)
    (hw : ∀ w ∈ ws, 2 * w.length + 1 ≤ slot) :
    (packSlots slot ws).length = ws.length * slot := by
  induction ws with
  | nil => simp [packSlots]
  | cons a tl ih =>
      simp only [packSlots, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ha := encSlot_length (hw a List.mem_cons_self)
      have htl := ih fun w hmem => hw w (List.mem_cons_of_mem _ hmem)
      dsimp only [packSlots] at htl
      omega

private theorem take_encSlot_packSlots (slot : Nat) (ws : List Word)
    (hw : ∀ w ∈ ws, 2 * w.length + 1 ≤ slot) :
    ∀ (i : Nat) (hi : i < ws.length),
      ((packSlots slot ws).drop (i * slot)).take slot = encSlot slot (ws[i]'hi) := by
  induction ws with
  | nil => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
  | cons a tl ih =>
      intro i hi
      have ha : (encSlot slot a).length = slot := encSlot_length (hw a List.mem_cons_self)
      have htl : ∀ w ∈ tl, 2 * w.length + 1 ≤ slot := fun w hm => hw w (List.mem_cons_of_mem _ hm)
      cases i with
      | zero =>
          simp only [packSlots, List.flatMap_cons, Nat.zero_mul, List.drop_zero,
            List.getElem_cons_zero]
          exact List.take_left' ha
      | succ i =>
          have hi' : i < tl.length := by simp only [List.length_cons] at hi; omega
          simp only [packSlots, List.flatMap_cons, List.getElem_cons_succ, Nat.succ_mul]
          rw [Nat.add_comm (i * slot) slot, List.drop_append]
          have hnil : (encSlot slot a).drop (slot + i * slot) = [] :=
            List.drop_eq_nil_of_le (by omega)
          simp only [hnil, List.nil_append, ha, Nat.add_sub_cancel_left]
          exact ih htl i hi'

private def wordsUpToLen : Nat → List Word
  | 0 => [[]]
  | b + 1 => wordsUpToLen b ++ wordsOfLen (b + 1)

private theorem mem_wordsUpToLen_iff (b : Nat) (w : Word) :
    w ∈ wordsUpToLen b ↔ w.length ≤ b := by
  induction b with
  | zero =>
      simp only [wordsUpToLen, List.mem_singleton, List.length_eq_zero_iff, Nat.le_zero]
  | succ b ih =>
      simp only [wordsUpToLen, List.mem_append, ih, SanthanamMA1LowerBound.mem_wordsOfLen_iff]
      omega

private theorem wordsUpToLen_bound_list (b : Nat) :
    ∀ w ∈ wordsUpToLen b, w.length ≤ b := fun w hw => (mem_wordsUpToLen_iff b w).mp hw

/-- `TR26-250` Relational Equivalence (`O_2^P = ONP^{prONP}`, `100%` `[propext, Quot.sound]`):
every `O_2^P` language is decided by an `ONP` machine with a `prONP` promise oracle, and
conversely every query-length-bounded `ONP^{prONP}` machine collapses to `O_2^P` via symmetric
`O_OR` witness pairing. -/
theorem inPolyO2P_iff_inPolyONP_prONP (L : Word → Bool) :
    InPolyO2P L ↔ InPolyONP_prONP L := by
  constructor
  · rintro ⟨V, c₁, k₁, c₂, k₂, hO2P⟩
    let O_yes (q : Word) : Bool :=
      match decPair q with
      | none => false
      | some (x, g') => decide (L x = false ∧ g'.length ≤ c₁ * (x.length + 1) ^ k₁)
    let O_no (q : Word) : Bool :=
      match decPair q with
      | none => false
      | some (x, g') =>
          (wordsUpToLen (c₂ * (x.length + 1) ^ k₂)).all fun v' => V x g' v'
    let R_O (q w : Word) : Bool :=
      match decPair q with
      | none => false
      | some (x, g') =>
          let n := x.length
          let m := q.length
          let slot := 2 * (c₂ * (m + 1) ^ k₂) + 1
          match decSlot ((w.drop (n * slot)).take slot) with
          | none => false
          | some v' => decide (v'.length ≤ c₂ * (n + 1) ^ k₂ ∧ V x g' v' = false)
    let R_M (O : Word → Bool) (x u : Word) : Bool :=
      if u.length ≤ c₁ * (x.length + 1) ^ k₁ then !O (encPair x u) else false
    refine ⟨O_yes, O_no, R_O, 2 * c₂ + 1, k₂ + 1, R_M, c₁, k₁, 3 + c₁, max k₁ 1, ?_, ?_, ?_, ?_⟩
    · intro q ⟨hOy, hOn⟩
      simp only [O_yes] at hOy
      cases hd : decPair q with
      | none => simp [hd] at hOy
      | some p =>
          rcases p with ⟨x, g'⟩
          simp only [hd, decide_eq_true_eq] at hOy
          rcases hOy with ⟨hLxF, hg'⟩
          simp only [O_no, hd, List.all_eq_true] at hOn
          rcases hO2P x.length with ⟨_, v, _, hv, hCorr⟩
          have hno := (hCorr x rfl).2 hLxF g' hg'
          have hv_mem := (mem_wordsUpToLen_iff (c₂ * (x.length + 1) ^ k₂) v).mpr hv
          have hVt := hOn v hv_mem
          rw [hno] at hVt
          exact Bool.noConfusion hVt
    · intro O₁ O₂ x u hAgree
      simp only [R_M]
      split_ifs with hu
      · have hlen : (encPair x u).length ≤ (3 + c₁) * (x.length + 1) ^ max k₁ 1 := by
          rw [encPair_length]
          have h1 : 1 ≤ x.length + 1 := Nat.succ_pos x.length
          have hx1 : x.length ≤ 1 * (x.length + 1) ^ max k₁ 1 := by
            rw [Nat.one_mul]
            exact Nat.le_trans (Nat.le_succ _)
              (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right k₁ 1))
          have h1pow : 1 ≤ 1 * (x.length + 1) ^ max k₁ 1 := by rw [Nat.one_mul]; exact Nat.pow_pos h1
          have hu' : u.length ≤ c₁ * (x.length + 1) ^ max k₁ 1 :=
            poly_bound_up hu (Nat.le_refl _) (Nat.le_max_left k₁ 1)
          have hexp : (3 + c₁) * (x.length + 1) ^ max k₁ 1 =
              3 * (x.length + 1) ^ max k₁ 1 + c₁ * (x.length + 1) ^ max k₁ 1 :=
            Nat.add_mul 3 c₁ _
          rw [hexp]; omega
        rw [hAgree (encPair x u) hlen]
      · rfl
    · intro m
      rcases exists_list_of_forall_lt (P := fun n v => v.length ≤ c₂ * (n + 1) ^ k₂ ∧
          ∀ x : Word, x.length = n → L x = false → ∀ g' : Word, g'.length ≤ c₁ * (n + 1) ^ k₁ →
            V x g' v = false) (m + 1) (fun n _ => by
        rcases hO2P n with ⟨_, v, _, hv, hCorr⟩
        exact ⟨v, hv, fun x hx => (hCorr x hx).2⟩) with ⟨vs, hvs_len, hvs_P⟩
      let slot := 2 * (c₂ * (m + 1) ^ k₂) + 1
      have hvs_slot : ∀ w ∈ vs, 2 * w.length + 1 ≤ slot := by
        intro w hw
        rcases List.mem_iff_getElem.mp hw with ⟨n, hn, rfl⟩
        have hlt : n < m + 1 := hvs_len ▸ hn
        have hw_len := (hvs_P n hn).1
        have hpow : (n + 1) ^ k₂ ≤ (m + 1) ^ k₂ := Nat.pow_le_pow_left (by omega) k₂
        have hmul : c₂ * (n + 1) ^ k₂ ≤ c₂ * (m + 1) ^ k₂ := Nat.mul_le_mul_left c₂ hpow
        dsimp only [slot]; omega
      let wm := packSlots slot vs
      have hwm_len : wm.length ≤ (2 * c₂ + 1) * (m + 1) ^ (k₂ + 1) := by
        rw [packSlots_length slot vs hvs_slot, hvs_len]
        have h1 : 1 ≤ m + 1 := Nat.succ_pos m
        have h1pow : 1 ≤ (m + 1) ^ k₂ := Nat.pow_pos h1
        have hsl : slot ≤ (2 * c₂ + 1) * (m + 1) ^ k₂ := by
          have hexp : (2 * c₂ + 1) * (m + 1) ^ k₂ = 2 * (c₂ * (m + 1) ^ k₂) + 1 * (m + 1) ^ k₂ := by
            rw [Nat.add_mul, Nat.mul_assoc]
          dsimp only [slot]; rw [hexp]; omega
        calc (m + 1) * slot ≤ (m + 1) * ((2 * c₂ + 1) * (m + 1) ^ k₂) :=
              Nat.mul_le_mul_left _ hsl
          _ = (2 * c₂ + 1) * ((m + 1) ^ k₂ * (m + 1)) := by
              rw [Nat.mul_comm (m + 1), Nat.mul_assoc (2 * c₂ + 1)]
          _ = (2 * c₂ + 1) * (m + 1) ^ (k₂ + 1) := by rw [← Nat.pow_succ (m + 1) k₂]
      refine ⟨wm, hwm_len, fun q hq => ⟨fun hOy => ?_, fun hOn w' _ => ?_⟩⟩
      · simp only [O_yes] at hOy
        cases hd : decPair q with
        | none => simp [hd] at hOy
        | some p =>
            rcases p with ⟨x, g'⟩
            simp only [hd, decide_eq_true_eq] at hOy
            rcases hOy with ⟨hLxF, hg'⟩
            rcases decPair_sound hd with ⟨_, hqlen⟩
            have hxn : x.length < m + 1 := by omega
            have hxl : x.length < vs.length := by omega
            have hslot_v := hvs_slot (vs[x.length]'hxl) (List.getElem_mem _)
            have hget := take_encSlot_packSlots slot vs hvs_slot x.length hxl
            have hdec := decSlot_encSlot slot (vs[x.length]'hxl)
            simp only [R_O, hd, hq]
            change (match decSlot ((wm.drop (x.length * slot)).take slot) with
              | none => false
              | some v' => decide (v'.length ≤ c₂ * (x.length + 1) ^ k₂ ∧ V x g' v' = false)) = true
            rw [hget, hdec]
            exact decide_eq_true ⟨(hvs_P x.length hxl).1, (hvs_P x.length hxl).2 x rfl hLxF g' hg'⟩
      · simp only [O_no] at hOn
        cases hd : decPair q with
        | none => simp [R_O, hd]
        | some p =>
            rcases p with ⟨x, g'⟩
            simp only [hd, List.all_eq_true] at hOn
            simp only [R_O, hd]
            cases hds : decSlot ((w'.drop (x.length * (2 * (c₂ * (q.length + 1) ^ k₂) + 1))).take
                (2 * (c₂ * (q.length + 1) ^ k₂) + 1)) with
            | none => rfl
            | some v' =>
                simp only [decide_eq_false_iff_not, not_and]
                intro hv'
                have hVt := hOn v' ((mem_wordsUpToLen_iff (c₂ * (x.length + 1) ^ k₂) v').mpr hv')
                simp [hVt]
    · intro n
      rcases hO2P n with ⟨u, _, hu, _, hCorr⟩
      refine ⟨u, hu, fun O hPV x hx => ?_⟩
      constructor
      · intro hLt
        simp only [R_M, hx, hu, ↓reduceIte]
        have hNo : O_no (encPair x u) = true := by
          simp only [O_no, decPair_encPair, List.all_eq_true]
          intro v' hv'
          exact (hCorr x hx).1 hLt v' (hx ▸ (mem_wordsUpToLen_iff (c₂ * (x.length + 1) ^ k₂) v').mp hv')
        rw [(hPV (encPair x u)).2 hNo]
        rfl
      · intro hLf u' hu'
        simp only [R_M, hx]
        split_ifs
        have hYes : O_yes (encPair x u') = true := by
          simp only [O_yes, decPair_encPair, decide_eq_true_eq, hx]
          exact ⟨hLf, hu'⟩
        rw [(hPV (encPair x u')).1 hYes]
        rfl
  · rintro ⟨O_yes, O_no, R_O, cw, kw, R_M, cu, ku, qc, qk, hDisj, hAgree, hRO, hRM⟩
    let V_O2P (x g' v' : Word) : Bool :=
      let n := x.length
      let Q := qc * (n + 1) ^ qk
      let slot := 2 * (cw * (Q + 1) ^ kw) + 1
      match decPair g' with
      | none => false
      | some (u', WP) =>
          if u'.length ≤ cu * (n + 1) ^ ku then
            let O_OR (q : Word) : Bool :=
              if q.length ≤ Q then
                let m := q.length
                let evalSide (W : Word) : Bool :=
                  match decSlot ((W.drop (m * slot)).take slot) with
                  | none => false
                  | some w => if w.length ≤ cw * (m + 1) ^ kw then R_O q w else false
                evalSide WP || evalSide v'
              else false
            R_M O_OR x u'
          else false
    let C_W := (2 * cw + 1) * (qc + 1) ^ (kw + 1)
    let K_W := qk * (kw + 1)
    refine ⟨V_O2P, 2 * cu + 1 + C_W, max ku K_W, C_W, K_W, fun n => ?_⟩
    let Q := qc * (n + 1) ^ qk
    let slot := 2 * (cw * (Q + 1) ^ kw) + 1
    rcases exists_list_of_forall_lt (P := fun m w => w.length ≤ cw * (m + 1) ^ kw ∧
        ∀ q : Word, q.length = m → (O_yes q = true → R_O q w = true) ∧
          (O_no q = true → ∀ w' : Word, w'.length ≤ cw * (m + 1) ^ kw → R_O q w' = false))
        (Q + 1) (fun m _ => hRO m) with ⟨ws, hws_len, hws_P⟩
    have hws_slot : ∀ w ∈ ws, 2 * w.length + 1 ≤ slot := by
      intro w hw
      rcases List.mem_iff_getElem.mp hw with ⟨m, hm, rfl⟩
      have hmQ : m < Q + 1 := hws_len ▸ hm
      have hwlen := (hws_P m hm).1
      have hpow : (m + 1) ^ kw ≤ (Q + 1) ^ kw := Nat.pow_le_pow_left (by omega) kw
      have hmul : cw * (m + 1) ^ kw ≤ cw * (Q + 1) ^ kw := Nat.mul_le_mul_left cw hpow
      dsimp only [slot]; omega
    let W := packSlots slot ws
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hW_len : W.length ≤ C_W * (n + 1) ^ K_W := by
      rw [packSlots_length slot ws hws_slot, hws_len]
      have h1Q : Q + 1 ≤ (qc + 1) * (n + 1) ^ qk := by
        have hpow : 1 ≤ (n + 1) ^ qk := Nat.pow_pos h1
        dsimp only [Q]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hsl : slot ≤ (2 * cw + 1) * (Q + 1) ^ kw := by
        have h1pow : 1 ≤ (Q + 1) ^ kw := Nat.pow_pos (Nat.succ_pos Q)
        have hexp : (2 * cw + 1) * (Q + 1) ^ kw = 2 * (cw * (Q + 1) ^ kw) + 1 * (Q + 1) ^ kw := by
          rw [Nat.add_mul, Nat.mul_assoc]
        dsimp only [slot]; rw [hexp]; omega
      have hmul1 : (Q + 1) * slot ≤ (Q + 1) * ((2 * cw + 1) * (Q + 1) ^ kw) :=
        Nat.mul_le_mul_left _ hsl
      have hpow1 : (Q + 1) * ((2 * cw + 1) * (Q + 1) ^ kw) =
          (2 * cw + 1) * (Q + 1) ^ (kw + 1) := by
        rw [Nat.mul_comm (Q + 1), Nat.mul_assoc (2 * cw + 1), ← Nat.pow_succ (Q + 1) kw]
      have hpow2 : (Q + 1) ^ (kw + 1) ≤ (qc + 1) ^ (kw + 1) * (n + 1) ^ K_W := by
        have hle := Nat.pow_le_pow_left h1Q (kw + 1)
        rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) qk (kw + 1)] at hle
        exact hle
      have hmul2 := Nat.mul_le_mul_left (2 * cw + 1) hpow2
      rw [← Nat.mul_assoc (2 * cw + 1)] at hmul2
      exact Nat.le_trans hmul1 (hpow1 ▸ hmul2)
    rcases hRM n with ⟨u, hu, hMCorr⟩
    let g := encPair u W
    have hg_len : g.length ≤ (2 * cu + 1 + C_W) * (n + 1) ^ max ku K_W := by
      dsimp only [g]; rw [encPair_length]
      have huK : u.length ≤ cu * (n + 1) ^ max ku K_W :=
        poly_bound_up hu (Nat.le_refl _) (Nat.le_max_left ku K_W)
      have h1K : 1 ≤ 1 * (n + 1) ^ max ku K_W := by rw [Nat.one_mul]; exact Nat.pow_pos h1
      have hWK : W.length ≤ C_W * (n + 1) ^ max ku K_W :=
        poly_bound_up hW_len (Nat.le_refl _) (Nat.le_max_right ku K_W)
      have hexp : (2 * cu + 1 + C_W) * (n + 1) ^ max ku K_W =
          2 * (cu * (n + 1) ^ max ku K_W) + 1 * (n + 1) ^ max ku K_W + C_W * (n + 1) ^ max ku K_W := by
        simp only [Nat.add_mul, Nat.mul_assoc]
      rw [hexp]; omega
    have hHonest_eval (W_honest : Word) (hWeq : W_honest = W)
        (q : Word) (hq : q.length ≤ Q) :
        (O_yes q = true → (match decSlot ((W_honest.drop (q.length * slot)).take slot) with
          | none => false
          | some w => if w.length ≤ cw * (q.length + 1) ^ kw then R_O q w else false) = true) ∧
        (O_no q = true → ∀ W_any : Word,
          (match decSlot ((W_any.drop (q.length * slot)).take slot) with
          | none => false
          | some w => if w.length ≤ cw * (q.length + 1) ^ kw then R_O q w else false) = false) := by
      subst hWeq
      have hmQ : q.length < ws.length := by rw [hws_len]; omega
      have hP := hws_P q.length hmQ
      have hget := take_encSlot_packSlots slot ws hws_slot q.length hmQ
      have hdec := decSlot_encSlot slot (ws[q.length]'hmQ)
      constructor
      · intro hOy
        rw [hget, hdec]
        simp only [hP.1, ↓reduceIte]
        exact (hP.2 q rfl).1 hOy
      · intro hOn W_any
        cases hds : decSlot ((W_any.drop (q.length * slot)).take slot) with
        | none => rfl
        | some w =>
            dsimp only
            split_ifs with hwl
            · exact (hP.2 q rfl).2 hOn w hwl
            · rfl
    refine ⟨g, W, hg_len, hW_len, fun x hx => ?_⟩
    constructor
    · intro hLx v' _
      simp only [V_O2P, hx, g, decPair_encPair, hu, ↓reduceIte]
      let O_OR (q : Word) : Bool :=
        if q.length ≤ Q then
          (match decSlot ((W.drop (q.length * slot)).take slot) with
            | none => false
            | some w => if w.length ≤ cw * (q.length + 1) ^ kw then R_O q w else false) ||
          (match decSlot ((v'.drop (q.length * slot)).take slot) with
            | none => false
            | some w => if w.length ≤ cw * (q.length + 1) ^ kw then R_O q w else false)
        else false
      let O_ext (q : Word) : Bool := if q.length ≤ Q then O_OR q else !O_no q
      have hPV : PromiseValid O_yes O_no O_ext := by
        intro q
        by_cases hq : q.length ≤ Q
        · have hh := hHonest_eval W rfl q hq
          constructor
          · intro hOy
            simp only [O_ext, hq, ↓reduceIte, O_OR]
            rw [hh.1 hOy, Bool.true_or]
          · intro hOn
            simp only [O_ext, hq, ↓reduceIte, O_OR]
            rw [hh.2 hOn W, hh.2 hOn v', Bool.or_false]
        · constructor
          · intro hOy
            simp only [O_ext, hq, ↓reduceIte]
            cases hn : O_no q
            · rfl
            · exact False.elim (hDisj q ⟨hOy, hn⟩)
          · intro hOn
            simp only [O_ext, hq, ↓reduceIte, hOn, Bool.not_true]
      have hag : R_M O_OR x u = R_M O_ext x u :=
        hAgree O_OR O_ext x u fun q hql => by
          have hq : q.length ≤ Q := by simpa [Q, hx] using hql
          simp only [O_ext, hq, ↓reduceIte]
      change R_M O_OR x u = true
      rw [hag]
      exact (hMCorr O_ext hPV x hx).1 hLx
    · intro hLf g' _
      simp only [V_O2P, hx]
      cases hd : decPair g' with
      | none => rfl
      | some p =>
          rcases p with ⟨u', WP⟩
          dsimp only
          split_ifs with hu'
          · let O_OR (q : Word) : Bool :=
              if q.length ≤ Q then
                (match decSlot ((WP.drop (q.length * slot)).take slot) with
                  | none => false
                  | some w => if w.length ≤ cw * (q.length + 1) ^ kw then R_O q w else false) ||
                (match decSlot ((W.drop (q.length * slot)).take slot) with
                  | none => false
                  | some w => if w.length ≤ cw * (q.length + 1) ^ kw then R_O q w else false)
              else false
            let O_ext (q : Word) : Bool := if q.length ≤ Q then O_OR q else !O_no q
            have hPV : PromiseValid O_yes O_no O_ext := by
              intro q
              by_cases hq : q.length ≤ Q
              · have hh := hHonest_eval W rfl q hq
                constructor
                · intro hOy
                  simp only [O_ext, hq, ↓reduceIte, O_OR]
                  rw [hh.1 hOy, Bool.or_true]
                · intro hOn
                  simp only [O_ext, hq, ↓reduceIte, O_OR]
                  rw [hh.2 hOn WP, hh.2 hOn W, Bool.or_false]
              · constructor
                · intro hOy
                  simp only [O_ext, hq, ↓reduceIte]
                  cases hn : O_no q
                  · rfl
                  · exact False.elim (hDisj q ⟨hOy, hn⟩)
                · intro hOn
                  simp only [O_ext, hq, ↓reduceIte, hOn, Bool.not_true]
            have hag : R_M O_OR x u' = R_M O_ext x u' :=
              hAgree O_OR O_ext x u' fun q hql => by
                have hq : q.length ≤ Q := by simpa [Q, hx] using hql
                simp only [O_ext, hq, ↓reduceIte]
            change R_M O_OR x u' = false
            rw [hag]
            exact (hMCorr O_ext hPV x hx).2 hLf u' hu'
          · rfl

/-! #### Circuit-Bounded `TR26-250` Equivalence (`InCircuitO2P ↔ InCircuitONP_prONP`, `[propext, Quot.sound]`) -/

private theorem findSome?_mem {α β : Type} (xs : List α) (f : α → Option β) {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x tl ih =>
      simp only [List.findSome?] at h
      cases hx : f x with
      | none =>
          simp only [hx] at h
          rcases ih h with ⟨a, ha, hfa⟩
          exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩
      | some b' =>
          simp only [hx] at h
          exact ⟨x, List.mem_cons_self, (Option.some.inj h ▸ hx)⟩

private theorem mem_findSome?_isSome {α β : Type} (xs : List α) (f : α → Option β)
    (h : ∃ a ∈ xs, (f a).isSome) : ∃ b, xs.findSome? f = some b := by
  induction xs with
  | nil => rcases h with ⟨_, ha, _⟩; exact False.elim (List.not_mem_nil ha)
  | cons x tl ih =>
      cases hx : f x with
      | some b => exact ⟨b, by simp [List.findSome?, hx]⟩
      | none =>
          rcases h with ⟨a, ha, hfa⟩
          rcases List.mem_cons.mp ha with rfl | htl
          · simp [hx] at hfa
          · simp only [List.findSome?, hx]
            exact ih ⟨a, htl, hfa⟩

private def encQueryLen (cg kg n : Nat) : Nat :=
  1 + 2 * n + cg * (n + 1) ^ kg

private theorem encQueryLen_strictMono (cg kg : Nat) {a b : Nat} (hab : a < b) :
    encQueryLen cg kg a < encQueryLen cg kg b := by
  have hpow : (a + 1) ^ kg ≤ (b + 1) ^ kg := Nat.pow_le_pow_left (by omega) kg
  have hmul : cg * (a + 1) ^ kg ≤ cg * (b + 1) ^ kg := Nat.mul_le_mul_left cg hpow
  dsimp only [encQueryLen]
  omega

private def findQueryN (cg kg m : Nat) : Option Nat :=
  (List.range (m + 1)).find? fun n => decide (m = encQueryLen cg kg n)

private theorem findQueryN_eq_some {cg kg m n : Nat} (h : findQueryN cg kg m = some n) :
    m = encQueryLen cg kg n := by
  have hp : (fun k => decide (m = encQueryLen cg kg k)) n = true :=
    List.find?_some (p := fun k => decide (m = encQueryLen cg kg k)) (l := List.range (m + 1)) (a := n) h
  exact of_decide_eq_true hp

private theorem findQueryN_complete (cg kg n : Nat) :
    findQueryN cg kg (encQueryLen cg kg n) = some n := by
  let m := encQueryLen cg kg n
  have hn_lt : n < m + 1 := by dsimp only [m, encQueryLen]; omega
  have hne : findQueryN cg kg m ≠ none := by
    intro hnone
    have hall := List.find?_eq_none.mp hnone n (List.mem_range.mpr hn_lt)
    exact hall (decide_eq_true rfl)
  cases hf : findQueryN cg kg m with
  | none => exact False.elim (hne hf)
  | some n' =>
      have hm' := findQueryN_eq_some hf
      rcases Nat.lt_trichotomy n n' with hlt | rfl | hgt
      · exact False.elim (Nat.ne_of_lt (encQueryLen_strictMono cg kg hlt) hm')
      · rfl
      · exact False.elim (Nat.ne_of_gt (encQueryLen_strictMono cg kg hgt) hm')

private def pureGatesBool (gs : List OracleCircuit.Gate) : Bool :=
  gs.all fun gt => match gt with | .oracle _ => false | _ => true

private theorem pureGatesBool_iff (gs : List OracleCircuit.Gate) :
    pureGatesBool gs = true ↔ ∀ gt ∈ gs, ∀ us, gt ≠ OracleCircuit.Gate.oracle us := by
  simp only [pureGatesBool, List.all_eq_true]
  constructor
  · intro h gt hgt us heq
    have hg := h gt hgt
    rw [heq] at hg
    exact Bool.noConfusion hg
  · intro h gt hgt
    cases gt with
    | falsum | verum | input _ | neg _ | conj _ _ => rfl
    | oracle us => exact False.elim (h _ hgt us rfl)

private def isValidO2PCircuit (L : Word → Bool) (cg kg cv kv cf kf n : Nat)
    (C : OracleCircuit.Circuit) (g v : Word) : Bool :=
  let mg := cg * (n + 1) ^ kg
  let mv := cv * (n + 1) ^ kv
  decide ((OracleCircuit.encode C).length ≤ cf * (n + 1) ^ kf) &&
  decide C.WellFormed &&
  decide (C.varCount = n + mg + mv) &&
  pureGatesBool C.gates &&
  decide (g.length = mg) &&
  decide (v.length = mv) &&
  (wordsOfLen n).all fun x =>
    if L x then (wordsOfLen mv).all fun v' => evalPure C (x ++ g ++ v')
    else (wordsOfLen mg).all fun g' => !evalPure C (x ++ g' ++ v)

private def findFirstO2P (L : Word → Bool) (cg kg cv kv cf kf n : Nat) :
    Option (OracleCircuit.Circuit × Word × Word) :=
  let mg := cg * (n + 1) ^ kg
  let mv := cv * (n + 1) ^ kv
  (wordsUpToLen (cf * (n + 1) ^ kf)).findSome? fun encC =>
    match OracleCircuit.parse encC with
    | none => none
    | some C =>
        (wordsOfLen mg).findSome? fun g =>
          ((wordsOfLen mv).find? fun v =>
            isValidO2PCircuit L cg kg cv kv cf kf n C g v).map fun v => (C, g, v)

private def canonO2P (L : Word → Bool) (cg kg cv kv cf kf n : Nat) :
    OracleCircuit.Circuit × Word × Word :=
  (findFirstO2P L cg kg cv kv cf kf n).getD
    (constBoolCircuit (n + cg * (n + 1) ^ kg + cv * (n + 1) ^ kv) false, [], [])

private theorem isValidO2PCircuit_true_iff {L : Word → Bool} {cg kg cv kv cf kf n : Nat}
    {C : OracleCircuit.Circuit} {g v : Word} :
    isValidO2PCircuit L cg kg cv kv cf kf n C g v = true ↔
      (OracleCircuit.encode C).length ≤ cf * (n + 1) ^ kf ∧
      C.WellFormed ∧
      C.varCount = n + cg * (n + 1) ^ kg + cv * (n + 1) ^ kv ∧
      (∀ gt ∈ C.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us) ∧
      g.length = cg * (n + 1) ^ kg ∧
      v.length = cv * (n + 1) ^ kv ∧
      ∀ x : Word, x.length = n →
        (L x = true → ∀ v' : Word, v'.length = cv * (n + 1) ^ kv → evalPure C (x ++ g ++ v') = true) ∧
        (L x = false → ∀ g' : Word, g'.length = cg * (n + 1) ^ kg → evalPure C (x ++ g' ++ v) = false) := by
  simp only [isValidO2PCircuit, Bool.and_eq_true, decide_eq_true_eq, pureGatesBool_iff,
    List.all_eq_true, SanthanamMA1LowerBound.mem_wordsOfLen_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hlen, hwf⟩, hvc⟩, hpure⟩, hg⟩, hv⟩, hxall⟩
    refine ⟨hlen, hwf, hvc, hpure, hg, hv, fun x hx => ?_⟩
    have hx' := hxall x hx
    cases hLx : L x
    · simp only [hLx, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
        SanthanamMA1LowerBound.mem_wordsOfLen_iff, Bool.not_eq_true'] at hx'
      exact ⟨fun h => False.elim (Bool.noConfusion h), fun _ g' hg' => hx' g' hg'⟩
    · simp only [hLx, ↓reduceIte, List.all_eq_true,
        SanthanamMA1LowerBound.mem_wordsOfLen_iff] at hx'
      exact ⟨fun _ v' hv' => hx' v' hv', fun h => False.elim (Bool.noConfusion h)⟩
  · rintro ⟨hlen, hwf, hvc, hpure, hg, hv, hCorr⟩
    refine ⟨⟨⟨⟨⟨⟨hlen, hwf⟩, hvc⟩, hpure⟩, hg⟩, hv⟩, fun x hx => ?_⟩
    cases hLx : L x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
        SanthanamMA1LowerBound.mem_wordsOfLen_iff, Bool.not_eq_true']
      intro g' hg'
      exact (hCorr x hx).2 hLx g' hg'
    · simp only [↓reduceIte, List.all_eq_true,
        SanthanamMA1LowerBound.mem_wordsOfLen_iff]
      intro v' hv'
      exact (hCorr x hx).1 hLx v' hv'

private theorem canonO2P_spec {L : Word → Bool} {cg kg cv kv cf kf n : Nat}
    (hEx : ∃ (C : OracleCircuit.Circuit) (g v : Word),
      (OracleCircuit.encode C).length ≤ cf * (n + 1) ^ kf ∧
      C.WellFormed ∧
      C.varCount = n + cg * (n + 1) ^ kg + cv * (n + 1) ^ kv ∧
      (∀ gt ∈ C.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us) ∧
      g.length = cg * (n + 1) ^ kg ∧
      v.length = cv * (n + 1) ^ kv ∧
      ∀ x : Word, x.length = n →
        (L x = true → ∀ v' : Word, v'.length = cv * (n + 1) ^ kv → evalPure C (x ++ g ++ v') = true) ∧
        (L x = false → ∀ g' : Word, g'.length = cg * (n + 1) ^ kg → evalPure C (x ++ g' ++ v) = false)) :
    let t := canonO2P L cg kg cv kv cf kf n
    (OracleCircuit.encode t.1).length ≤ cf * (n + 1) ^ kf ∧
    t.1.WellFormed ∧
    t.1.varCount = n + cg * (n + 1) ^ kg + cv * (n + 1) ^ kv ∧
    (∀ gt ∈ t.1.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us) ∧
    t.2.1.length = cg * (n + 1) ^ kg ∧
    t.2.2.length = cv * (n + 1) ^ kv ∧
    ∀ x : Word, x.length = n →
      (L x = true → ∀ v' : Word, v'.length = cv * (n + 1) ^ kv → evalPure t.1 (x ++ t.2.1 ++ v') = true) ∧
      (L x = false → ∀ g' : Word, g'.length = cg * (n + 1) ^ kg → evalPure t.1 (x ++ g' ++ t.2.2) = false) := by
  have hSome : ∃ t, findFirstO2P L cg kg cv kv cf kf n = some t := by
    rcases hEx with ⟨C, g, v, hlen, hwf, hvc, hpure, hg, hv, hCorr⟩
    have hval : isValidO2PCircuit L cg kg cv kv cf kf n C g v = true :=
      isValidO2PCircuit_true_iff.mpr ⟨hlen, hwf, hvc, hpure, hg, hv, hCorr⟩
    have hv_some : ((wordsOfLen (cv * (n + 1) ^ kv)).find? fun v' =>
        isValidO2PCircuit L cg kg cv kv cf kf n C g v').isSome := by
      cases hf : (wordsOfLen (cv * (n + 1) ^ kv)).find? fun v' =>
          isValidO2PCircuit L cg kg cv kv cf kf n C g v' with
      | some _ => rfl
      | none =>
          have hno := List.find?_eq_none.mp hf v ((SanthanamMA1LowerBound.mem_wordsOfLen_iff _ _).mpr hv)
          exact False.elim (hno hval)
    have hg_some : ∃ g' ∈ wordsOfLen (cg * (n + 1) ^ kg),
        (((wordsOfLen (cv * (n + 1) ^ kv)).find? fun v' =>
          isValidO2PCircuit L cg kg cv kv cf kf n C g' v').map fun v' => (C, g', v')).isSome :=
      ⟨g, (SanthanamMA1LowerBound.mem_wordsOfLen_iff _ _).mpr hg, by
        cases hf : (wordsOfLen (cv * (n + 1) ^ kv)).find? _ with
        | none => simp [hf] at hv_some
        | some _ => simp⟩
    rcases mem_findSome?_isSome _ _ hg_some with ⟨tg, htg⟩
    refine mem_findSome?_isSome _ _ ⟨OracleCircuit.encode C,
      (mem_wordsUpToLen_iff _ _).mpr hlen, ?_⟩
    simp [OracleCircuit.parse_encode C hwf, htg]
  rcases hSome with ⟨t, ht⟩
  have heq : canonO2P L cg kg cv kv cf kf n = t := by simp [canonO2P, ht]
  rw [heq]
  rcases findSome?_mem _ _ ht with ⟨encC, _, henc⟩
  cases hp : OracleCircuit.parse encC with
  | none => simp [hp] at henc
  | some C =>
      simp only [hp] at henc
      rcases findSome?_mem _ _ henc with ⟨g, _, hg⟩
      cases hf : (wordsOfLen (cv * (n + 1) ^ kv)).find? fun v =>
          isValidO2PCircuit L cg kg cv kv cf kf n C g v with
      | none => simp [hf] at hg
      | some v =>
          simp only [hf, Option.map_some, Option.some.injEq] at hg
          subst hg
          exact isValidO2PCircuit_true_iff.mp (of_decide_eq_true (by simpa using List.find?_some hf))

private def unaryPrefixExpr (n : Nat) : WExpr :=
  wAndList (.neg (.input n) :: (List.range n).map .input)

private theorem unaryPrefixExpr_wf (tot n : Nat) (hn : n < tot) :
    (unaryPrefixExpr n).wf tot 0 := by
  refine (wAndList_spec (.neg (.input n) :: (List.range n).map .input) tot 0 2 ?_ ?_).1
  · intro e he
    rcases List.mem_cons.mp he with rfl | htl
    · exact hn
    · rcases List.mem_map.mp htl with ⟨i, hi, rfl⟩
      exact Nat.lt_trans (List.mem_range.mp hi) hn
  · intro e he
    rcases List.mem_cons.mp he with rfl | htl
    · exact Nat.le_refl 2
    · rcases List.mem_map.mp htl with ⟨_, _, rfl⟩
      exact Nat.le_succ 1

private theorem unaryPrefixExpr_cost_le (n : Nat) :
    (unaryPrefixExpr n).cost ≤ (n + 1) * 6 + 1 := by
  have hc := (wAndList_spec (.neg (.input n) :: (List.range n).map .input) (n + 1) 0 2
    (fun e he => by
      rcases List.mem_cons.mp he with rfl | htl
      · exact Nat.lt_succ_self n
      · rcases List.mem_map.mp htl with ⟨i, hi, rfl⟩
        exact Nat.lt_trans (List.mem_range.mp hi) (Nat.lt_succ_self n))
    (fun e he => by
      rcases List.mem_cons.mp he with rfl | htl
      · exact Nat.le_refl 2
      · rcases List.mem_map.mp htl with ⟨_, _, rfl⟩
        exact Nat.le_succ 1)).2.1
  simp only [List.length_cons, List.length_map, List.length_range] at hc
  exact Nat.le_trans hc (by omega)

private theorem unaryPrefixExpr_eval (q w : Word) (n : Nat) (hn : n + 1 ≤ q.length) :
    (unaryPrefixExpr n).eval (q ++ w) [] = decide (q.take (n + 1) = OracleCircuit.unary n) := by
  have hev := (wAndList_spec (.neg (.input n) :: (List.range n).map .input) (n + 1) 0 2
    (fun e he => by
      rcases List.mem_cons.mp he with rfl | htl
      · exact Nat.lt_succ_self n
      · rcases List.mem_map.mp htl with ⟨i, hi, rfl⟩
        exact Nat.lt_trans (List.mem_range.mp hi) (Nat.lt_succ_self n))
    (fun e he => by
      rcases List.mem_cons.mp he with rfl | htl
      · exact Nat.le_refl 2
      · rcases List.mem_map.mp htl with ⟨_, _, rfl⟩
        exact Nat.le_succ 1)).2.2 (q ++ w) []
  dsimp only [unaryPrefixExpr]
  rw [hev]
  simp only [List.all_cons, WExpr.eval, List.all_map]
  have hln : OracleCircuit.lookup (q ++ w) n = q[n]'(by omega) := by
    simp only [OracleCircuit.lookup]
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    rfl
  have hli : ∀ (i : Nat) (hi : i ∈ List.range n), OracleCircuit.lookup (q ++ w) i = q[i]'(by
      have := List.mem_range.mp hi; omega) := by
    intro i hi
    have hi' := List.mem_range.mp hi
    simp only [OracleCircuit.lookup]
    rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
    rfl
  rw [hln, Bool.eq_iff_iff, decide_eq_true_eq]
  constructor
  · intro hb
    rw [Bool.and_eq_true] at hb
    rcases hb with ⟨hnF, hall⟩
    have hqn : q[n]'(by omega) = false := by cases hq : q[n]'(by omega) <;> simp [hq] at hnF ⊢
    have hall' : ∀ (i : Nat) (hi : i < n), q[i]'(by omega) = true := by
      intro i hi
      have hmem := (List.all_eq_true.mp hall) i (List.mem_range.mpr hi)
      simpa only [Function.comp_def, WExpr.eval, hli i (List.mem_range.mpr hi)] using hmem
    dsimp only [OracleCircuit.unary]
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    have hi_lt : i < n + 1 := by simp [List.length_take] at hi1; omega
    rw [List.getElem_take]
    by_cases hil : i < n
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      exact hall' i hil
    · have hie : i = n := by omega
      subst hie
      rw [List.getElem_append_right (by simp)]
      simp [hqn]
  · intro heq
    have hqn : q[n]'(by omega) = false := by
      have hidx := congrArg (fun l : Word => l[n]?) heq
      rw [List.getElem?_take_of_lt (Nat.lt_succ_self n), List.getElem?_eq_getElem (by omega)] at hidx
      simp only [OracleCircuit.unary] at hidx
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self,
        List.getElem?_cons_zero] at hidx
      exact Option.some.inj hidx
    have hall : ((List.range n).all ((fun x => WExpr.eval (q ++ w) [] x) ∘ WExpr.input)) = true := by
      refine List.all_eq_true.mpr fun i hi => ?_
      have hi' := List.mem_range.mp hi
      have hidx := congrArg (fun l : Word => l[i]?) heq
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem (by omega)] at hidx
      simp only [OracleCircuit.unary] at hidx
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hidx
      simp only [hi', ↓reduceIte, Option.some.injEq] at hidx
      simpa only [Function.comp_def, WExpr.eval, hli i hi] using hidx
    simp [hqn, hall]

private theorem encodeGates_append (gs₁ gs₂ : List OracleCircuit.Gate) :
    OracleCircuit.encodeGates (gs₁ ++ gs₂) =
      OracleCircuit.encodeGates gs₁ ++ OracleCircuit.encodeGates gs₂ :=
  List.flatMap_append

private theorem encodeGates_pureGatesWF_le {n : Nat} {gs : List OracleCircuit.Gate}
    (hwf : PureGatesWF n gs) :
    (OracleCircuit.encodeGates gs).length ≤ gs.length * (5 * (n + gs.length + 1)) := by
  have h1 : ∀ gt ∈ gs, (OracleCircuit.encodeGate gt).length ≤ 5 * (n + gs.length + 1) := by
    intro gt hgt
    rcases List.mem_iff_getElem.mp hgt with ⟨i, hi, rfl⟩
    have hgi := (hwf ⟨i, hi⟩).1
    have hno := (hwf ⟨i, hi⟩).2
    cases hgt' : gs[i] with
    | falsum | verum => simp [OracleCircuit.encodeGate]; omega
    | input k =>
        simp only [hgt', OracleCircuit.Gate.valid, decide_eq_true_eq] at hgi
        simp [OracleCircuit.encodeGate]; omega
    | neg k =>
        simp only [hgt', OracleCircuit.Gate.valid, decide_eq_true_eq] at hgi
        simp [OracleCircuit.encodeGate]; omega
    | conj j k =>
        simp only [hgt', OracleCircuit.Gate.valid, decide_eq_true_eq] at hgi
        simp [OracleCircuit.encodeGate]; omega
    | oracle us => exact False.elim (hno us hgt')
  clear hwf
  have haux : ∀ (l : List OracleCircuit.Gate) (B : Nat),
      (∀ gt ∈ l, (OracleCircuit.encodeGate gt).length ≤ B) →
      (OracleCircuit.encodeGates l).length ≤ l.length * B := by
    intro l B hl
    induction l with
    | nil => simp [OracleCircuit.encodeGates]
    | cons a tl ih =>
        simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append, List.length_cons,
          Nat.succ_mul]
        have ha := hl a List.mem_cons_self
        have htl := ih (fun gt hgt => hl gt (List.mem_cons_of_mem _ hgt))
        dsimp only [OracleCircuit.encodeGates] at htl
        omega
  exact haux gs (5 * (n + gs.length + 1)) h1

/-- `TR26-250` Forward Circuit Simulation (`InCircuitO2P ⊆ InCircuitONP_prONP`, `100%` `[propext, Quot.sound]`). -/
theorem inCircuitO2P_implies_inCircuitONP_prONP {L : Word → Bool} (hO2P : InCircuitO2P L) :
    InCircuitONP_prONP L := by
  rcases hO2P with ⟨cg, kg, cv, kv, cf, kf, hWit⟩
  let O_yes (q : Word) : Bool :=
    match decPair q with
    | none => false
    | some (x, g') => decide (L x = false ∧ g'.length = cg * (x.length + 1) ^ kg)
  let O_no (q : Word) : Bool :=
    match decPair q with
    | none => false
    | some (x, g') =>
        decide (g'.length = cg * (x.length + 1) ^ kg) &&
        (wordsOfLen (cv * (x.length + 1) ^ kv)).all fun v' =>
          evalPure (canonO2P L cg kg cv kv cf kf x.length).1 (x ++ g' ++ v')
  let V_O (q w : Word) : Bool :=
    match findQueryN cg kg q.length with
    | none => false
    | some n =>
        let mv := cv * (n + 1) ^ kv
        if mv ≤ w.length then
          let x := (q.drop (n + 1)).take n
          let g' := q.drop (2 * n + 1)
          decide (q.take (n + 1) = OracleCircuit.unary n) &&
            !(evalPure (canonO2P L cg kg cv kv cf kf n).1 (x ++ g' ++ w.take mv))
        else false
  have hprONP : InPoly_prONP O_yes O_no := by
    constructor
    · intro q ⟨hOy, hOn⟩
      simp only [O_yes] at hOy
      cases hd : decPair q with
      | none => simp [hd] at hOy
      | some p =>
          rcases p with ⟨x, g'⟩
          simp only [hd, decide_eq_true_eq] at hOy
          rcases hOy with ⟨hLxF, hg'⟩
          simp only [O_no, hd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            SanthanamMA1LowerBound.mem_wordsOfLen_iff] at hOn
          have hcan := canonO2P_spec (hWit x.length)
          have hno := (hcan.2.2.2.2.2.2 x rfl).2 hLxF g' hg'
          have hVt := hOn.2 _ hcan.2.2.2.2.2.1
          rw [hno] at hVt
          exact Bool.noConfusion hVt
    · let K_O := max (max kf kv) 1 + 1
      let C_O := 14 + 2 * cv + cf
      refine ⟨V_O, cv, kv, 8 * (C_O + 1) ^ 2, 2 * K_O, ?_, fun m => ?_⟩
      · intro m mw hmw
        let tot := m + mw
        have h1 : 1 ≤ m + 1 := Nat.succ_pos m
        have htot_le : tot ≤ 1 * (m + 1) ^ K_O + cv * (m + 1) ^ K_O := by
          have hmK : m ≤ 1 * (m + 1) ^ K_O := by
            rw [Nat.one_mul]
            exact Nat.le_trans (Nat.le_succ m)
              (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ K_O))
          have hmwK : mw ≤ cv * (m + 1) ^ K_O := poly_bound_up hmw (Nat.le_refl _) (by omega)
          dsimp only [tot]; omega
        have hfalse_circ : ∃ C : OracleCircuit.Circuit,
            (OracleCircuit.encode C).length ≤ 8 * (C_O + 1) ^ 2 * (m + 1) ^ (2 * K_O) ∧
            C.WellFormed ∧ C.varCount = tot ∧
            ∀ z : Word, z.length = tot → evalPure C z = false := by
          obtain ⟨hl, hwf, hvc, _, hev, _⟩ := constBoolCircuit_spec tot false
          have hbase : tot + 1 ≤ (C_O + 1) * (m + 1) ^ K_O := by
            have h1K : 1 ≤ (m + 1) ^ K_O := Nat.pow_pos h1
            have h2cv : 2 * (cv * (m + 1) ^ K_O) = (2 * cv) * (m + 1) ^ K_O := by rw [Nat.mul_assoc]
            have hexp2 : (C_O + 1) * (m + 1) ^ K_O =
                14 * (m + 1) ^ K_O + (2 * cv) * (m + 1) ^ K_O + cf * (m + 1) ^ K_O + 1 * (m + 1) ^ K_O := by
              simp only [C_O, Nat.add_mul]
            rw [hexp2, ← h2cv]; omega
          have hsq := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 2)
          rw [Nat.mul_pow (C_O + 1) ((m + 1) ^ K_O) 2, ← Nat.pow_mul (m + 1) K_O 2,
            Nat.mul_comm K_O 2, ← Nat.mul_assoc 8 ((C_O + 1) ^ 2) ((m + 1) ^ (2 * K_O))] at hsq
          exact ⟨constBoolCircuit tot false, Nat.le_trans hl hsq, hwf, hvc, hev⟩
        cases hf : findQueryN cg kg m with
        | none =>
            obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hfalse_circ
            refine ⟨C, hClen, hCwf, hCvc, fun q w hq hw => ?_⟩
            rw [hCev (q ++ w) (by simp [tot, hq, hw])]
            simp [V_O, hq, hf]
        | some n =>
            let mv := cv * (n + 1) ^ kv
            have hm_eq : m = 1 + 2 * n + cg * (n + 1) ^ kg := findQueryN_eq_some hf
            have hn_le_m : n ≤ m := by omega
            have hn1_le_m : n + 1 ≤ m := by omega
            by_cases hmv : mv ≤ mw
            · have hcan := canonO2P_spec (hWit n)
              let Ccan := (canonO2P L cg kg cv kv cf kf n).1
              let gs0 := initPureGates tot
              have hwf0 : PureGatesWF tot gs0 := initPureGates_wf tot
              have hlen0 : gs0.length = 2 + tot := initPureGates_length tot
              let Cpref := compileWExprPure tot (unaryPrefixExpr n)
              have hpwf := unaryPrefixExpr_wf tot n (by omega)
              have hCpwf : Cpref.WellFormed := compileWExprPure_wellFormed hpwf
              have hCppure : ∀ gt ∈ Cpref.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us :=
                compileWExprPure_pure hpwf
              have hCpgates : Cpref.gates.length ≤ (n + 1) * 6 + 1 :=
                Nat.le_trans (compileWExprPure_gates_length_le hpwf) (unaryPrefixExpr_cost_le n)
              let allIn := (List.range tot).map (fun i => 2 + i)
              have ha_in : ∀ w ∈ allIn, w < gs0.length := by
                intro w hw
                rw [hlen0]
                rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
                have := List.mem_range.mp hi; omega
              let rP := emitSubCircuit gs0 allIn Cpref
              have hrP := emitSubCircuit_spec tot gs0 allIn Cpref hwf0 hCpwf
                (by simp [Cpref, compileWExprPure, allIn]) hCppure ha_in
              rcases hrP with ⟨hwf1, hsuf1, hlen1, hout1, hev1⟩
              let qTailW := (List.range (m - (n + 1))).map (fun i => 2 + (n + 1) + i)
              let wHeadW := (List.range mv).map (fun j => 2 + m + j)
              let cIn := qTailW ++ wHeadW
              have hcIn_len : Ccan.varCount = cIn.length := by
                rw [hcan.2.2.1]
                simp only [cIn, qTailW, wHeadW, List.length_append, List.length_map, List.length_range]
                omega
              have hcIn_in : ∀ w ∈ cIn, w < rP.1.length := by
                intro w hw
                rw [hlen1, hlen0]
                simp only [cIn, qTailW, wHeadW, List.mem_append, List.mem_map, List.mem_range] at hw
                rcases hw with ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ <;> omega
              let rC := emitSubCircuit rP.1 cIn Ccan
              have hrC := emitSubCircuit_spec tot rP.1 cIn Ccan hwf1 hcan.2.1 hcIn_len hcan.2.2.2.1 hcIn_in
              rcases hrC with ⟨hwf2, hsuf2, hlen2, hout2, hev2⟩
              let gs3 := rC.1 ++ [.neg rC.2]
              have hwf3 : PureGatesWF tot gs3 :=
                pureGatesWF_snoc hwf2 (by dsimp only [rC]; simp [OracleCircuit.Gate.valid, hout2])
                  (fun us h => by cases h)
              have hout1_3 : rP.2 < gs3.length := by
                rcases hsuf2 with ⟨suf2, hsuf2⟩
                have hl : rP.1.length ≤ gs3.length := by
                  dsimp only [gs3, rC]
                  rw [hsuf2]
                  simp only [List.length_append, List.length_cons, List.length_nil]
                  omega
                exact Nat.lt_of_lt_of_le hout1 hl
              have hnotC_lt : rC.1.length < gs3.length := by simp [gs3]
              let gs4 := gs3 ++ [.conj rP.2 rC.1.length]
              have hwf4 : PureGatesWF tot gs4 :=
                pureGatesWF_snoc hwf3 (decide_eq_true ⟨hout1_3, hnotC_lt⟩) (fun us h => by cases h)
              let Cfin : OracleCircuit.Circuit := ⟨tot, gs4, gs3.length⟩
              have hCfin_wf : Cfin.WellFormed := pureGatesWF_wellFormed hwf4 (by simp [gs4])
              have hCfin_pure : ∀ gt ∈ Cfin.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us :=
                pureGatesWF_pure hwf4
              have hlenF : (OracleCircuit.encode Cfin).length ≤ 8 * (C_O + 1) ^ 2 * (m + 1) ^ (2 * K_O) := by
                have henc := encode_pure_circuit_length_le Cfin hCfin_wf rfl hCfin_pure
                have hCcg : Ccan.gates.length ≤ cf * (m + 1) ^ K_O :=
                  Nat.le_trans (gates_length_le_encode Ccan)
                    (poly_bound_up
                      (Nat.le_trans hcan.1
                        (Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (by omega : n + 1 ≤ m + 1) kf)))
                      (Nat.le_refl _) (by dsimp only [K_O]; omega))
                have hnK : (n + 1) * 6 + 1 ≤ 7 * (m + 1) ^ K_O := by
                  have hm1K : m + 1 ≤ (m + 1) ^ K_O := by
                    simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ K_O)
                  omega
                have hgs4 : Cfin.gates.length ≤ 2 + tot + ((n + 1) * 6 + 1) + Ccan.gates.length + 2 := by
                  change gs4.length ≤ _
                  simp only [gs4, gs3, rC, rP, List.length_append, List.length_cons, List.length_nil,
                    hlen2, hlen1, hlen0]
                  omega
                have hbase : tot + Cfin.gates.length + 1 ≤ (C_O + 1) * (m + 1) ^ K_O := by
                  have h1K : 1 ≤ (m + 1) ^ K_O := Nat.pow_pos h1
                  have h2cv : 2 * (cv * (m + 1) ^ K_O) = (2 * cv) * (m + 1) ^ K_O := by rw [Nat.mul_assoc]
                  have hexp2 : (C_O + 1) * (m + 1) ^ K_O =
                      14 * (m + 1) ^ K_O + (2 * cv) * (m + 1) ^ K_O + cf * (m + 1) ^ K_O + 1 * (m + 1) ^ K_O := by
                    simp only [C_O, Nat.add_mul]
                  rw [hexp2, ← h2cv]; omega
                have hsq := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 2)
                rw [Nat.mul_pow (C_O + 1) ((m + 1) ^ K_O) 2, ← Nat.pow_mul (m + 1) K_O 2,
                  Nat.mul_comm K_O 2, ← Nat.mul_assoc 8 ((C_O + 1) ^ 2) ((m + 1) ^ (2 * K_O))] at hsq
                exact Nat.le_trans henc hsq
              refine ⟨Cfin, hlenF, hCfin_wf, rfl, fun q w hq hw => ?_⟩
              have hzl : (q ++ w).length = tot := by simp [tot, hq, hw]
              have hev0 := evalGates_initPureGates tot (q ++ w) hzl
              have hall_raw : allIn.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (q ++ w) gs0 [])) =
                  q ++ w := by
                rw [hev0]
                have hm := map_lookup_init [false, true] (q ++ w) [] 2 rfl
                rw [List.append_nil] at hm
                simpa only [allIn, List.map_map, Function.comp_def, hzl] using hm
              have hqTail_eq : qTailW.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (q ++ w) rP.1 [])) =
                  q.drop (n + 1) := by
                have hpr : qTailW.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (q ++ w) rP.1 [])) =
                    qTailW.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (q ++ w) gs0 [])) := by
                  refine List.map_congr_left fun wire hwire => ?_
                  apply evalGates_prefix_lookup _ hsuf1
                  rw [hlen0]
                  rcases List.mem_map.mp hwire with ⟨i, hi, rfl⟩
                  have := List.mem_range.mp hi; omega
                rw [hpr, hev0]
                have hqsplit : q = q.take (n + 1) ++ q.drop (n + 1) := (List.take_append_drop _ _).symm
                have hqt_len : (q.take (n + 1)).length = n + 1 := List.length_take_of_le (by omega)
                have hqd_len : (q.drop (n + 1)).length = m - (n + 1) := by simp [List.length_drop, hq]
                have hml := map_lookup_init ([false, true] ++ q.take (n + 1)) (q.drop (n + 1)) w
                  (2 + (n + 1)) (by rw [List.length_append, hqt_len]; rfl)
                simp only [List.append_assoc] at hml
                rw [← List.append_assoc (q.take (n + 1)) (q.drop (n + 1)) w, ← hqsplit, hqd_len] at hml
                simpa only [qTailW, List.map_map, Function.comp_def] using hml
              have hwHead_eq : wHeadW.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (q ++ w) rP.1 [])) =
                  w.take mv := by
                have hpr : wHeadW.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (q ++ w) rP.1 [])) =
                    wHeadW.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (q ++ w) gs0 [])) := by
                  refine List.map_congr_left fun wire hwire => ?_
                  apply evalGates_prefix_lookup _ hsuf1
                  rw [hlen0]
                  rcases List.mem_map.mp hwire with ⟨j, hj, rfl⟩
                  have := List.mem_range.mp hj; omega
                rw [hpr, hev0]
                have hwsplit : w = w.take mv ++ w.drop mv := (List.take_append_drop _ _).symm
                have hwt_len : (w.take mv).length = mv := List.length_take_of_le (by omega)
                have hml := map_lookup_init ([false, true] ++ q) (w.take mv) (w.drop mv)
                  (2 + m) (by rw [List.length_append, hq]; rfl)
                simp only [List.append_assoc] at hml
                rw [← hwsplit, hwt_len] at hml
                simpa only [wHeadW, List.map_map, Function.comp_def] using hml
              have hPrefVal : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (q ++ w) gs3 []) rP.2 =
                  decide (q.take (n + 1) = OracleCircuit.unary n) := by
                have hsufC3 : ∃ suf, gs3 = rP.1 ++ suf := by
                  rcases hsuf2 with ⟨s2, hs2⟩
                  exact ⟨s2 ++ [.neg rC.2], by dsimp only [gs3, rC]; rw [hs2, List.append_assoc]⟩
                rw [evalGates_prefix_lookup _ hsufC3 hout1, hev1, hall_raw,
                  compileWExprPure_evalPure hpwf]
                exact unaryPrefixExpr_eval q w n (by omega)
              have hCVal : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (q ++ w) gs3 []) rC.1.length =
                  !(evalPure Ccan ((q.drop (n + 1)).take n ++ q.drop (2 * n + 1) ++ w.take mv)) := by
                simp only [gs3]
                rw [evalGates_snoc_lookup]
                dsimp only [OracleCircuit.Gate.eval]
                rw [hev2]
                have hcin_eq : cIn.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (q ++ w) rP.1 [])) =
                    q.drop (n + 1) ++ w.take mv := by
                  simp only [cIn, List.map_append, hqTail_eq, hwHead_eq]
                have hdrop_eq : (q.drop (n + 1)).take n ++ q.drop (2 * n + 1) = q.drop (n + 1) := by
                  have hdrop2 : q.drop (2 * n + 1) = (q.drop (n + 1)).drop n := by
                    rw [List.drop_drop]; congr 1; omega
                  rw [hdrop2, List.take_append_drop]
                rw [hcin_eq, hdrop_eq]
              change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (q ++ w) gs4 []) gs3.length = V_O q w
              simp only [gs4]
              rw [evalGates_snoc_lookup]
              dsimp only [OracleCircuit.Gate.eval]
              rw [hPrefVal, hCVal]
              dsimp only [mv] at hmv
              simp only [V_O, hq, hf, hw, hmv, ↓reduceIte, List.append_assoc]
              dsimp only [Ccan, mv]
            · obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hfalse_circ
              refine ⟨C, hClen, hCwf, hCvc, fun q w hq hw => ?_⟩
              rw [hCev (q ++ w) (by simp [tot, hq, hw])]
              dsimp only [mv] at hmv
              simp [V_O, hq, hf, hw, hmv]
      · cases hf : findQueryN cg kg m with
        | none =>
            refine ⟨List.replicate (cv * (m + 1) ^ kv) false, by simp, fun q hq => ?_⟩
            constructor
            · intro hOy
              simp only [O_yes] at hOy
              cases hd : decPair q with
              | none => simp [hd] at hOy
              | some p =>
                  rcases p with ⟨x, g'⟩
                  simp only [hd, decide_eq_true_eq] at hOy
                  rcases decPair_sound hd with ⟨_, hqlen⟩
                  have hm_eq : m = encQueryLen cg kg x.length := by
                    dsimp only [encQueryLen]; omega
                  have hcon := findQueryN_complete cg kg x.length
                  rw [← hm_eq, hf] at hcon
                  cases hcon
            · intro _ w' _
              simp [V_O, hq, hf]
        | some n =>
            have hcan := canonO2P_spec (hWit n)
            have hm_eq : m = 1 + 2 * n + cg * (n + 1) ^ kg := findQueryN_eq_some hf
            have hn_le_m : n ≤ m := by omega
            let mv := cv * (n + 1) ^ kv
            have hmv_le : mv ≤ cv * (m + 1) ^ kv :=
              Nat.mul_le_mul_left cv (Nat.pow_le_pow_left (by omega) kv)
            let wm := (canonO2P L cg kg cv kv cf kf n).2.2 ++
              List.replicate (cv * (m + 1) ^ kv - mv) false
            have hwm_len : wm.length = cv * (m + 1) ^ kv := by
              simp only [wm, List.length_append, List.length_replicate, hcan.2.2.2.2.2.1]
              omega
            have hwm_take : wm.take mv = (canonO2P L cg kg cv kv cf kf n).2.2 := by
              simp only [wm]
              exact List.take_left' hcan.2.2.2.2.2.1
            refine ⟨wm, hwm_len, fun q hq => ⟨fun hOy => ?_, fun hOn w' _ => ?_⟩⟩
            · simp only [O_yes] at hOy
              cases hd : decPair q with
              | none => simp [hd] at hOy
              | some p =>
                  rcases p with ⟨x, g'⟩
                  simp only [hd, decide_eq_true_eq] at hOy
                  rcases decPair_sound hd with ⟨hqeq, hqlen⟩
                  have hxm : m = encQueryLen cg kg x.length := by
                    dsimp only [encQueryLen]; omega
                  have hxn : x.length = n := by
                    have hfc := findQueryN_complete cg kg x.length
                    rw [← hxm, hf] at hfc
                    exact (Option.some.inj hfc).symm
                  have hx_eq : (q.drop (n + 1)).take n = x := by
                    rw [hqeq, encPair, List.append_assoc, ← hxn]
                    have hlenU : (OracleCircuit.unary x.length).length = x.length + 1 :=
                      OracleCircuit.unary_length _
                    rw [List.drop_left' hlenU, List.take_left' rfl]
                  have hg_eq : q.drop (2 * n + 1) = g' := by
                    rw [hqeq, encPair, List.append_assoc, ← hxn]
                    have hlenUx : (OracleCircuit.unary x.length ++ x).length = 2 * x.length + 1 := by
                      simp [OracleCircuit.unary_length]; omega
                    rw [← List.append_assoc, List.drop_left' hlenUx]
                  have hpref_eq : q.take (n + 1) = OracleCircuit.unary n := by
                    rw [hqeq, encPair, List.append_assoc, ← hxn]
                    exact List.take_left' (OracleCircuit.unary_length _)
                  simp only [V_O, hq, hf, hwm_len]
                  split_ifs
                  · simp only [hpref_eq, decide_true, Bool.true_and, hx_eq, hg_eq]
                    dsimp only [mv] at hwm_take
                    have hno := (hcan.2.2.2.2.2.2 x hxn).2 hOy.1 g' (hxn ▸ hOy.2)
                    rw [hwm_take, hno]
                    rfl
                  · exact absurd hmv_le (by assumption)
            · simp only [O_no] at hOn
              cases hd : decPair q with
              | none => simp [hd] at hOn
              | some p =>
                  rcases p with ⟨x, g'⟩
                  simp only [hd, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                    SanthanamMA1LowerBound.mem_wordsOfLen_iff] at hOn
                  rcases decPair_sound hd with ⟨hqeq, hqlen⟩
                  have hxm : m = encQueryLen cg kg x.length := by
                    dsimp only [encQueryLen]; omega
                  have hxn : x.length = n := by
                    have hfc := findQueryN_complete cg kg x.length
                    rw [← hxm, hf] at hfc
                    exact (Option.some.inj hfc).symm
                  simp only [V_O, hq, hf]
                  split_ifs with hwl
                  · by_cases hpre : q.take (n + 1) = OracleCircuit.unary n
                    · have hx_eq : (q.drop (n + 1)).take n = x := by
                        rw [hqeq, encPair, List.append_assoc, ← hxn]
                        have hlenU : (OracleCircuit.unary x.length).length = x.length + 1 :=
                          OracleCircuit.unary_length _
                        rw [List.drop_left' hlenU, List.take_left' rfl]
                      have hg_eq : q.drop (2 * n + 1) = g' := by
                        rw [hqeq, encPair, List.append_assoc, ← hxn]
                        have hlenUx : (OracleCircuit.unary x.length ++ x).length = 2 * x.length + 1 := by
                          simp [OracleCircuit.unary_length]; omega
                        rw [← List.append_assoc, List.drop_left' hlenUx]
                      rw [hx_eq, hg_eq]
                      have hwt : (w'.take mv).length = cv * (x.length + 1) ^ kv := by
                        rw [hxn, List.length_take_of_le hwl]
                      have hVt := hOn.2 (w'.take mv) hwt
                      rw [hxn, List.append_assoc] at hVt
                      dsimp only [mv] at hVt
                      simp [hVt]
                    · simp [hpre]
                  · rfl
  let K_M := max kg 1
  let C_M := 100 * (2 + cg) ^ 2
  refine ⟨O_yes, O_no, cg, kg, C_M, 2 * K_M, hprONP, fun n => ?_⟩
  have hcan := canonO2P_spec (hWit n)
  let mg := cg * (n + 1) ^ kg
  let gs0 := initPureGates (n + mg)
  have hwf0 : PureGatesWF (n + mg) gs0 := initPureGates_wf (n + mg)
  have hlen0 : gs0.length = 2 + (n + mg) := initPureGates_length (n + mg)
  let qWires : List Nat := List.replicate n 1 ++ [0] ++ (List.range (n + mg)).map (fun i => 2 + i)
  have hqW_in : ∀ w ∈ qWires, w < gs0.length := by
    intro w hw
    rw [hlen0]
    simp only [qWires, List.mem_append, List.mem_replicate, List.mem_singleton, List.mem_map,
      List.mem_range] at hw
    rcases hw with (⟨_, rfl⟩ | rfl) | ⟨i, hi, rfl⟩ <;> omega
  let gs1 := gs0 ++ [.oracle qWires, .neg gs0.length]
  let CM : OracleCircuit.Circuit := ⟨n + mg, gs1, gs0.length + 1⟩
  have hCMwf : CM.WellFormed := by
    refine ⟨by simp [CM, gs1], fun ⟨i, hi⟩ => ?_⟩
    simp only [CM, gs1, List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hlt : i < gs0.length
    · rw [List.getElem_append_left hlt]
      exact (hwf0 ⟨i, hlt⟩).1
    · have hi' : i = gs0.length ∨ i = gs0.length + 1 := by omega
      rcases hi' with rfl | rfl
      · simp only [CM, gs1, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero, OracleCircuit.Gate.valid, List.all_eq_true]
        intro w hw
        exact decide_eq_true (hqW_in w hw)
      · simp only [CM, gs1]
        rw [List.getElem_append_right (by omega)]
        have hs : gs0.length + 1 - gs0.length = 1 := by omega
        simp only [hs, List.getElem_cons_succ, List.getElem_cons_zero, OracleCircuit.Gate.valid]
        exact decide_eq_true (Nat.lt_succ_self _)
  have hCMlen : (OracleCircuit.encode CM).length ≤ C_M * (n + 1) ^ (2 * K_M) := by
    have hge0 := encodeGates_pureGatesWF_le hwf0
    have hqo := encodeGate_oracle_length_le (2 + (n + mg)) qWires (fun w hw => hlen0 ▸ hqW_in w hw)
    have hqlen : qWires.length = 2 * n + 1 + mg := by
      simp [qWires]; omega
    have hen : (OracleCircuit.encodeGate (.neg gs0.length)).length = 3 + (gs0.length + 1) := by
      simp [OracleCircuit.encodeGate, OracleCircuit.unary_length]; omega
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hmgK : mg ≤ cg * (n + 1) ^ K_M := poly_bound_up (Nat.le_refl _) (Nat.le_refl _) (by omega)
    have hn1K : n + 1 ≤ (n + 1) ^ K_M := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ K_M)
    have hnK : n ≤ 1 * (n + 1) ^ K_M := by omega
    have h1K : 1 ≤ (n + 1) ^ K_M := Nat.pow_pos h1
    have hcM : (OracleCircuit.encode CM).length ≤
        (n + mg + 1) + (n + mg + 5) + (n + mg + 4) +
        (2 + (n + mg)) * (5 * ((n + mg) + (2 + (n + mg)) + 1)) +
        (3 + ((2 * n + 1 + mg) + 1) + (2 * n + 1 + mg) * (2 + (n + mg) + 1)) +
        (3 + ((2 + (n + mg)) + 1)) := by
      have hen2 : (OracleCircuit.encodeGates [.oracle qWires, .neg gs0.length]).length =
          (OracleCircuit.encodeGate (.oracle qWires)).length +
          (OracleCircuit.encodeGate (.neg gs0.length)).length := by
        simp [OracleCircuit.encodeGates]
      rw [hlen0] at hge0 hen hen2
      rw [hqlen] at hqo
      rw [OracleCircuit.encode]
      dsimp only [CM, gs1]
      simp only [List.length_append, OracleCircuit.unary_length, encodeGates_append, hlen0,
        List.length_cons, List.length_nil]
      rw [hen2]
      omega
    let X := (2 + cg) * (n + 1) ^ K_M
    have h2X : 2 * X = 4 * (n + 1) ^ K_M + 2 * (cg * (n + 1) ^ K_M) := by
      dsimp only [X]; rw [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc 2 2, ← Nat.mul_assoc 2 cg]
    have hX1 : n + mg + 3 ≤ 2 * X := by omega
    have hX2 : 5 * (2 * (n + mg) + 3) ≤ 10 * X := by omega
    have hX3 : 2 * n + 1 + mg ≤ 2 * X := by omega
    have hc1 : (2 + (n + mg)) * (5 * ((n + mg) + (2 + (n + mg)) + 1)) ≤ (2 * X) * (10 * X) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hd1 : (2 * n + 1 + mg) * (2 + (n + mg) + 1) ≤ (2 * X) * (2 * X) :=
      Nat.mul_le_mul hX3 (by omega)
    have hXX : X * X = (2 + cg) ^ 2 * (n + 1) ^ (2 * K_M) := by
      rw [← Nat.pow_two, Nat.mul_pow, ← Nat.pow_mul (n + 1) K_M 2, Nat.mul_comm K_M 2]
    have h2X10X : (2 * X) * (10 * X) = 20 * (X * X) := by
      rw [Nat.mul_assoc 2 X (10 * X), Nat.mul_comm X (10 * X), Nat.mul_assoc 10 X X,
        ← Nat.mul_assoc 2 10 (X * X)]
    have h2X2X : (2 * X) * (2 * X) = 4 * (X * X) := by
      rw [Nat.mul_assoc 2 X (2 * X), Nat.mul_comm X (2 * X), Nat.mul_assoc 2 X X,
        ← Nat.mul_assoc 2 2 (X * X)]
    have hXleXX : X ≤ X * X :=
      Nat.le_mul_of_pos_right X (Nat.mul_pos (by omega) h1K)
    have h1leXX : (n + 1) ^ K_M ≤ X * X := by
      have : (n + 1) ^ K_M ≤ X := by dsimp only [X]; rw [Nat.add_mul]; omega
      exact Nat.le_trans this hXleXX
    have hlin : (n + mg + 1) + (n + mg + 5) + (n + mg + 4) +
        (3 + ((2 * n + 1 + mg) + 1)) + (3 + ((2 + (n + mg)) + 1)) ≤ 30 * (X * X) := by
      omega
    have hsum : (OracleCircuit.encode CM).length ≤ 54 * (X * X) := by omega
    have hcM_eq : C_M * (n + 1) ^ (2 * K_M) = 100 * (X * X) := by
      dsimp only [C_M]; rw [hXX, Nat.mul_assoc]
    rw [hcM_eq]; omega
  refine ⟨CM, (canonO2P L cg kg cv kv cf kf n).2.1, hCMlen, hCMwf, rfl, hcan.2.2.2.2.1, fun O hPV x hx => ?_⟩
  have hevCM : ∀ u' : Word, u'.length = mg →
      OracleCircuit.evaluate O CM (x ++ u') = !O (encPair x u') := by
    intro u' hu'
    have hz : (x ++ u').length = n + mg := by simp [hx, hu']
    have hev0 : OracleCircuit.evalGates O (x ++ u') gs0 [] = [false, true] ++ (x ++ u') := by
      have heqg : OracleCircuit.evalGates O (x ++ u') gs0 [] =
          OracleCircuit.evalGates emptyOracle (x ++ u') gs0 [] := by
        suffices h : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
            (∀ gt ∈ gs, ∀ us, gt ≠ OracleCircuit.Gate.oracle us) →
            OracleCircuit.evalGates O (x ++ u') gs acc =
              OracleCircuit.evalGates emptyOracle (x ++ u') gs acc from
          h gs0 [] (pureGatesWF_pure hwf0)
        intro gs; induction gs with
        | nil => intro acc _; rfl
        | cons gt tl ih =>
            intro acc hgs
            have hev : gt.eval O (x ++ u') acc = gt.eval emptyOracle (x ++ u') acc := by
              cases gt with
              | falsum | verum | input _ | neg _ | conj _ _ => rfl
              | oracle us => exact False.elim (hgs _ List.mem_cons_self us rfl)
            simp only [OracleCircuit.evalGates, hev]
            exact ih _ fun g hm => hgs g (List.mem_cons_of_mem _ hm)
      rw [heqg]
      exact evalGates_initPureGates (n + mg) (x ++ u') hz
    have hq_map : qWires.map (OracleCircuit.lookup ([false, true] ++ (x ++ u'))) = encPair x u' := by
      have hxu : ((List.range (n + mg)).map (fun i =>
          OracleCircuit.lookup ([false, true] ++ (x ++ u')) (2 + i))) = x ++ u' := by
        simpa only [hz, List.append_assoc, List.append_nil] using
          map_lookup_init [false, true] (x ++ u') [] 2 (by simp)
      simp only [qWires, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
        List.map_map, Function.comp_def]
      have h1 : OracleCircuit.lookup ([false, true] ++ (x ++ u')) 1 = true := rfl
      have h0 : OracleCircuit.lookup ([false, true] ++ (x ++ u')) 0 = false := rfl
      rw [h1, h0, hxu, encPair, OracleCircuit.unary, List.append_assoc, hx]
      simp only [List.append_assoc]
    let mid := [false, true] ++ (x ++ u')
    have hq_map' : qWires.map (OracleCircuit.lookup mid) = encPair x u' := hq_map
    have hl0 : mid.length = gs0.length := by
      rw [hlen0]; dsimp only [mid]; simp [hz]; omega
    have step1 : OracleCircuit.evalGates O (x ++ u') gs1 [] =
        mid ++ [O (encPair x u'), !O (encPair x u')] := by
      simp only [gs1, OracleCircuit.evalGates_append, hev0]
      change OracleCircuit.evalGates O (x ++ u') [.oracle qWires, .neg gs0.length] mid = _
      simp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval, hq_map']
      have hget : OracleCircuit.lookup (mid ++ [O (encPair x u')]) gs0.length = O (encPair x u') := by
        simp only [OracleCircuit.lookup]
        rw [List.getElem?_append_right (Nat.le_of_eq hl0), hl0, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
      rw [hget, List.append_assoc]
      rfl
    change OracleCircuit.lookup (OracleCircuit.evalGates O (x ++ u') gs1 []) (gs0.length + 1) =
      !O (encPair x u')
    rw [step1]
    simp only [OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [hl0]; omega), hl0]
    simp
  constructor
  · intro hLt
    rw [hevCM _ hcan.2.2.2.2.1]
    have hNo : O_no (encPair x (canonO2P L cg kg cv kv cf kf n).2.1) = true := by
      simp only [O_no, decPair_encPair, hx, hcan.2.2.2.2.1, decide_true, Bool.true_and,
        List.all_eq_true, SanthanamMA1LowerBound.mem_wordsOfLen_iff]
      intro v' hv'
      exact (hcan.2.2.2.2.2.2 x hx).1 hLt v' (hx ▸ hv')
    rw [(hPV _).2 hNo]
    rfl
  · intro hLf u' hu'
    rw [hevCM u' hu']
    have hYes : O_yes (encPair x u') = true := by
      simp only [O_yes, decPair_encPair, decide_eq_true_eq, hx]
      exact ⟨hLf, hu'⟩
    rw [(hPV _).1 hYes]
    rfl

private theorem fields_length_ge (ls : List Nat) :
    ls.length ≤ (OracleCircuit.fields ls).length := by
  induction ls with
  | nil => exact Nat.le_refl 0
  | cons u tl ih =>
      simp only [OracleCircuit.fields, List.flatMap_cons, List.length_append,
        OracleCircuit.unary_length, List.length_cons] at ih ⊢
      omega

private theorem encodeGate_mem_le_encodeGates {gs : List OracleCircuit.Gate} {gt : OracleCircuit.Gate}
    (h : gt ∈ gs) :
    (OracleCircuit.encodeGate gt).length ≤ (OracleCircuit.encodeGates gs).length := by
  induction gs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a tl ih =>
      rcases List.mem_cons.mp h with rfl | htl
      · simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
        exact Nat.le_add_right _ _
      · simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
        exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)

private theorem oracleArity_le_encode (C : OracleCircuit.Circuit) (gt : OracleCircuit.Gate)
    (hgt : gt ∈ C.gates) (us : List Nat) (heq : gt = .oracle us) :
    us.length ≤ (OracleCircuit.encode C).length := by
  have h1 : us.length ≤ (OracleCircuit.encodeGate (.oracle us)).length := by
    simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
      List.length_nil, OracleCircuit.unary_length]
    have hf := fields_length_ge us
    omega
  have h2 : (OracleCircuit.encodeGate (.oracle us)).length ≤ (OracleCircuit.encodeGates C.gates).length :=
    heq ▸ encodeGate_mem_le_encodeGates hgt
  have h3 : (OracleCircuit.encodeGates C.gates).length ≤ (OracleCircuit.encode C).length := by
    simp only [OracleCircuit.encode, List.length_append]
    exact Nat.le_add_left _ _
  exact Nat.le_trans (Nat.le_trans h1 h2) h3

private def rawSlot (slot : Nat) (w : Word) : Word :=
  w ++ List.replicate (slot - w.length) false

private theorem rawSlot_length {slot : Nat} {w : Word} (h : w.length ≤ slot) :
    (rawSlot slot w).length = slot := by
  simp only [rawSlot, List.length_append, List.length_replicate]
  omega

private theorem take_rawSlot {slot k : Nat} {w : Word} (hk : w.length = k) :
    (rawSlot slot w).take k = w := by
  simp only [rawSlot]
  exact List.take_left' hk

private def packRawSlots (slot : Nat) (ws : List Word) : Word :=
  ws.flatMap (rawSlot slot)

private theorem packRawSlots_length (slot : Nat) (ws : List Word)
    (hw : ∀ w ∈ ws, w.length ≤ slot) :
    (packRawSlots slot ws).length = ws.length * slot := by
  induction ws with
  | nil => simp [packRawSlots]
  | cons a tl ih =>
      simp only [packRawSlots, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have ha := rawSlot_length (hw a List.mem_cons_self)
      have htl := ih fun w hm => hw w (List.mem_cons_of_mem _ hm)
      dsimp only [packRawSlots] at htl
      omega

private theorem take_packRawSlots (slot : Nat) (ws : List Word)
    (hw : ∀ w ∈ ws, w.length ≤ slot) :
    ∀ (i : Nat) (hi : i < ws.length),
      ((packRawSlots slot ws).drop (i * slot)).take (ws[i]'hi).length = ws[i]'hi := by
  induction ws with
  | nil => intro i hi; exact False.elim (Nat.not_lt_zero _ hi)
  | cons a tl ih =>
      intro i hi
      have ha : (rawSlot slot a).length = slot := rawSlot_length (hw a List.mem_cons_self)
      have htl : ∀ w ∈ tl, w.length ≤ slot := fun w hm => hw w (List.mem_cons_of_mem _ hm)
      cases i with
      | zero =>
          simp only [packRawSlots, List.flatMap_cons, Nat.zero_mul, List.drop_zero,
            List.getElem_cons_zero]
          rw [List.take_append_of_le_length (by rw [ha]; exact hw a List.mem_cons_self)]
          exact take_rawSlot rfl
      | succ i =>
          have hi' : i < tl.length := by simp only [List.length_cons] at hi; omega
          simp only [packRawSlots, List.flatMap_cons, List.getElem_cons_succ, Nat.succ_mul]
          rw [Nat.add_comm (i * slot) slot, List.drop_append]
          have hnil : (rawSlot slot a).drop (slot + i * slot) = [] :=
            List.drop_eq_nil_of_le (by omega)
          simp only [hnil, List.nil_append, ha, Nat.add_sub_cancel_left]
          exact ih htl i hi'

private def compileOneGate
    (n mu mg cw kw slot : Nat)
    (OCs : List OracleCircuit.Circuit)
    (gs : List OracleCircuit.Gate)
    (wMap : List Nat)
    (gt : OracleCircuit.Gate) : List OracleCircuit.Gate × List Nat :=
  let remap (i : Nat) : Nat := (wMap[i]?).getD 0
  match gt with
  | .falsum => (gs ++ [.falsum], wMap ++ [gs.length])
  | .verum => (gs ++ [.verum], wMap ++ [gs.length])
  | .input k => (gs ++ [.input k], wMap ++ [gs.length])
  | .neg s => (gs ++ [.neg (remap s)], wMap ++ [gs.length])
  | .conj s t => (gs ++ [.conj (remap s) (remap t)], wMap ++ [gs.length])
  | .oracle us =>
      let m := us.length
      let wLen := cw * (m + 1) ^ kw
      let VC := (OCs[m]?).getD (constBoolCircuit (m + wLen) false)
      let inQ := us.map remap
      let inG := (List.range wLen).map fun j => 2 + n + mu + m * slot + j
      let inV := (List.range wLen).map fun j => 2 + n + mg + m * slot + j
      let r1 := emitSubCircuit gs (inQ ++ inG) VC
      let r2 := emitSubCircuit r1.1 (inQ ++ inV) VC
      let rOr := emitWExpr r2.1 (.or (.wire r1.2) (.wire r2.2))
      (rOr.1, wMap ++ [rOr.2])

private def compileGateList
    (n mu mg cw kw slot : Nat)
    (OCs : List OracleCircuit.Circuit)
    (gs : List OracleCircuit.Gate)
    (wMap : List Nat) : List OracleCircuit.Gate → List OracleCircuit.Gate × List Nat
  | [] => (gs, wMap)
  | gt :: tl =>
      let r := compileOneGate n mu mg cw kw slot OCs gs wMap gt
      compileGateList n mu mg cw kw slot OCs r.1 r.2 tl

private theorem compileOneGate_wf
    {n mu mg mv cw kw slot Q S_V : Nat}
    (hmu_mg : mu + (Q + 1) * slot ≤ mg)
    (hq_mv : (Q + 1) * slot ≤ mv)
    (hslot : ∀ m : Nat, m ≤ Q → cw * (m + 1) ^ kw ≤ slot)
    {OCs : List OracleCircuit.Circuit}
    (hOC_len : OCs.length = Q + 1)
    (hOCs : ∀ (m : Nat) (hm : m < OCs.length),
      let C := OCs[m]'hm
      (OracleCircuit.encode C).length ≤ S_V ∧ C.WellFormed ∧
      C.varCount = m + cw * (m + 1) ^ kw ∧
      (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us))
    {gs : List OracleCircuit.Gate} {wMap : List Nat} {gt : OracleCircuit.Gate}
    (hwf : PureGatesWF (n + mg + mv) gs)
    (hgs_min : 2 + (n + mg + mv) ≤ gs.length)
    (hwIn : ∀ w ∈ wMap, w < gs.length)
    (hvalid : gt.valid (n + mu) wMap.length = true)
    (hQ : ∀ us, gt = .oracle us → us.length ≤ Q) :
    let r := compileOneGate n mu mg cw kw slot OCs gs wMap gt
    PureGatesWF (n + mg + mv) r.1 ∧
    (∃ suf, r.1 = gs ++ suf) ∧
    r.1.length ≤ gs.length + (2 * S_V + 4) ∧
    r.2.length = wMap.length + 1 ∧
    ∀ w ∈ r.2, w < r.1.length := by
  have hremap : ∀ i : Nat, i < wMap.length → (wMap[i]?).getD 0 < gs.length := by
    intro i hi
    rw [List.getElem?_eq_getElem hi, Option.getD_some]
    exact hwIn _ (List.getElem_mem hi)
  have hPure1 : ∀ (gt' : OracleCircuit.Gate),
      gt'.valid (n + mg + mv) gs.length = true →
      (∀ us, gt' ≠ .oracle us) →
      PureGatesWF (n + mg + mv) (gs ++ [gt']) ∧
      (∃ suf, gs ++ [gt'] = gs ++ suf) ∧
      (gs ++ [gt']).length ≤ gs.length + (2 * S_V + 4) ∧
      (wMap ++ [gs.length]).length = wMap.length + 1 ∧
      ∀ w ∈ wMap ++ [gs.length], w < (gs ++ [gt']).length := by
    intro gt' hgv hgn
    refine ⟨pureGatesWF_snoc hwf hgv hgn, ⟨[gt'], rfl⟩,
      by simp only [List.length_append, List.length_singleton]; omega,
      by simp only [List.length_append, List.length_singleton], fun w hw => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact Nat.lt_trans (hwIn w hw) (by simp)
    · simp
  cases gt with
  | falsum => exact hPure1 .falsum rfl (fun _ h => by cases h)
  | verum => exact hPure1 .verum rfl (fun _ h => by cases h)
  | input k =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
      exact hPure1 (.input k) (decide_eq_true (by omega)) (fun _ h => by cases h)
  | neg s =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
      exact hPure1 (.neg ((wMap[s]?).getD 0)) (decide_eq_true (hremap s hvalid)) (fun _ h => by cases h)
  | conj s t =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
      exact hPure1 (.conj ((wMap[s]?).getD 0) ((wMap[t]?).getD 0))
        (decide_eq_true ⟨hremap s hvalid.1, hremap t hvalid.2⟩) (fun _ h => by cases h)
  | oracle us =>
      have husQ : us.length ≤ Q := hQ us rfl
      have hm_lt : us.length < OCs.length := by omega
      have hVC_spec := hOCs us.length hm_lt
      let m := us.length
      let wLen := cw * (m + 1) ^ kw
      let VC := (OCs[m]?).getD (constBoolCircuit (m + wLen) false)
      have hVC_eq : VC = OCs[m]'hm_lt := by
        dsimp only [VC]
        rw [List.getElem?_eq_getElem hm_lt, Option.getD_some]
      rw [← hVC_eq] at hVC_spec
      rcases hVC_spec with ⟨hVClen, hVCwf, hVCvc, hVCpure⟩
      have hVCg : VC.gates.length ≤ S_V := Nat.le_trans (gates_length_le_encode VC) hVClen
      simp only [OracleCircuit.Gate.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
      let inQ := us.map (fun i => (wMap[i]?).getD 0)
      let inG := (List.range wLen).map fun j => 2 + n + mu + m * slot + j
      let inV := (List.range wLen).map fun j => 2 + n + mg + m * slot + j
      have hinQ_in : ∀ w ∈ inQ, w < gs.length := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
        exact hremap i (hvalid i hi)
      have hm_slot : wLen ≤ slot := hslot m husQ
      have hms_Q : (m + 1) * slot ≤ (Q + 1) * slot :=
        Nat.mul_le_mul_right slot (Nat.succ_le_succ husQ)
      have hms_succ : (m + 1) * slot = m * slot + slot := by rw [Nat.succ_mul]
      have hinG_in : ∀ w ∈ inG, w < gs.length := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
        have hj' := List.mem_range.mp hj
        omega
      have hinV_in : ∀ w ∈ inV, w < gs.length := by
        intro w hw
        rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
        have hj' := List.mem_range.mp hj
        omega
      have hQG_len : VC.varCount = (inQ ++ inG).length := by
        rw [hVCvc]
        simp [inQ, inG, m, wLen]
      have hQG_in : ∀ w ∈ inQ ++ inG, w < gs.length := fun w hw => by
        rcases List.mem_append.mp hw with h | h
        · exact hinQ_in w h
        · exact hinG_in w h
      let r1 := emitSubCircuit gs (inQ ++ inG) VC
      have hr1 := emitSubCircuit_spec (n + mg + mv) gs (inQ ++ inG) VC hwf hVCwf hQG_len hVCpure hQG_in
      rcases hr1 with ⟨hwf1, ⟨s1, hs1⟩, hlen1, hout1, _⟩
      have hgs_le1 : gs.length ≤ r1.1.length := by rw [hs1, List.length_append]; omega
      have hQV_len : VC.varCount = (inQ ++ inV).length := by
        rw [hVCvc]
        simp [inQ, inV, m, wLen]
      have hQV_in : ∀ w ∈ inQ ++ inV, w < r1.1.length := fun w hw =>
        Nat.lt_of_lt_of_le (by
          rcases List.mem_append.mp hw with h | h
          · exact hinQ_in w h
          · exact hinV_in w h) hgs_le1
      let r2 := emitSubCircuit r1.1 (inQ ++ inV) VC
      have hr2 := emitSubCircuit_spec (n + mg + mv) r1.1 (inQ ++ inV) VC hwf1 hVCwf hQV_len hVCpure hQV_in
      rcases hr2 with ⟨hwf2, ⟨s2, hs2⟩, hlen2, hout2, _⟩
      have h1_2 : r1.2 < r2.1.length := by
        rw [hs2, List.length_append]; exact Nat.lt_of_lt_of_le hout1 (Nat.le_add_right _ _)
      let rOr := emitWExpr r2.1 (.or (.wire r1.2) (.wire r2.2))
      have hOr_wf : (WExpr.or (.wire r1.2) (.wire r2.2)).wf (n + mg + mv) r2.1.length :=
        ⟨h1_2, hout2⟩
      have hrOr := emitWExpr_spec (n + mg + mv) (.or (.wire r1.2) (.wire r2.2)) r2.1 hwf2 hOr_wf
      rcases hrOr with ⟨hwf3, ⟨s3, hs3⟩, hlen3, hout3, _⟩
      have hOr_cost : (WExpr.or (.wire r1.2) (.wire r2.2)).cost = 4 := rfl
      have hlen_le2 : r1.1.length ≤ r2.1.length := by
        dsimp only [r2]; rw [hs2, List.length_append]; omega
      have hlen_le3 : r2.1.length ≤ rOr.1.length := by
        dsimp only [rOr]; rw [hs3, List.length_append]; omega
      have hgs_le3 : gs.length ≤ rOr.1.length := Nat.le_trans hgs_le1 (Nat.le_trans hlen_le2 hlen_le3)
      have h1l : r1.1.length ≤ gs.length + S_V :=
        Nat.le_trans (Nat.le_of_eq hlen1) (Nat.add_le_add_left hVCg _)
      have h2l : r2.1.length ≤ r1.1.length + S_V :=
        Nat.le_trans (Nat.le_of_eq hlen2) (Nat.add_le_add_left hVCg _)
      have h3l : rOr.1.length ≤ r2.1.length + 4 :=
        Nat.le_trans hlen3 (Nat.add_le_add_left (Nat.le_of_eq hOr_cost) _)
      have hlen_tot : rOr.1.length ≤ gs.length + (2 * S_V + 4) := by omega
      refine ⟨hwf3, ⟨s1 ++ s2 ++ s3, ?_⟩, hlen_tot, ?_, ?_⟩
      · change rOr.1 = gs ++ (s1 ++ s2 ++ s3)
        rw [hs3, hs2, hs1]; simp only [List.append_assoc]
      · simp [compileOneGate]
      · intro w hw
        change w ∈ wMap ++ [rOr.2] at hw
        simp only [List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact Nat.lt_of_lt_of_le (hwIn w hw) hgs_le3
        · exact hout3

private theorem compileGateList_wf
    {n mu mg mv cw kw slot Q S_V : Nat}
    (hmu_mg : mu + (Q + 1) * slot ≤ mg)
    (hq_mv : (Q + 1) * slot ≤ mv)
    (hslot : ∀ m : Nat, m ≤ Q → cw * (m + 1) ^ kw ≤ slot)
    {OCs : List OracleCircuit.Circuit}
    (hOC_len : OCs.length = Q + 1)
    (hOCs : ∀ (m : Nat) (hm : m < OCs.length),
      let C := OCs[m]'hm
      (OracleCircuit.encode C).length ≤ S_V ∧ C.WellFormed ∧
      C.varCount = m + cw * (m + 1) ^ kw ∧
      (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us)) :
    ∀ (todo : List OracleCircuit.Gate) (gs : List OracleCircuit.Gate) (wMap : List Nat),
      PureGatesWF (n + mg + mv) gs →
      2 + (n + mg + mv) ≤ gs.length →
      (∀ w ∈ wMap, w < gs.length) →
      (∀ k : Fin todo.length, (todo[k.val]).valid (n + mu) (wMap.length + k.val) = true) →
      (∀ gt ∈ todo, ∀ us, gt = .oracle us → us.length ≤ Q) →
      let r := compileGateList n mu mg cw kw slot OCs gs wMap todo
      PureGatesWF (n + mg + mv) r.1 ∧
      (∃ suf, r.1 = gs ++ suf) ∧
      r.1.length ≤ gs.length + todo.length * (2 * S_V + 4) ∧
      r.2.length = wMap.length + todo.length ∧
      ∀ w ∈ r.2, w < r.1.length
  | [], gs, wMap, hwf, _, hwIn, _, _ =>
      ⟨hwf, ⟨[], by simp [compileGateList]⟩, by simp [compileGateList], by simp [compileGateList], hwIn⟩
  | gt :: tl, gs, wMap, hwf, hgs_min, hwIn, hvalid, hQ => by
      have h0 : gt.valid (n + mu) wMap.length = true := by
        simpa using hvalid ⟨0, Nat.succ_pos _⟩
      have h1 := compileOneGate_wf hmu_mg hq_mv hslot hOC_len hOCs hwf hgs_min hwIn h0
        (hQ gt List.mem_cons_self)
      rcases h1 with ⟨hwf1, ⟨s1, hs1⟩, hlen1, hwlen1, hwin1⟩
      have hgs_min1 : 2 + (n + mg + mv) ≤ (compileOneGate n mu mg cw kw slot OCs gs wMap gt).1.length := by
        rw [hs1, List.length_append]; omega
      have hvalid_tl : ∀ k : Fin tl.length,
          (tl[k.val]).valid (n + mu) ((compileOneGate n mu mg cw kw slot OCs gs wMap gt).2.length + k.val) = true := by
        intro k
        rw [hwlen1]
        have hk' := hvalid ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k.val] using hk'
      have h2 := compileGateList_wf hmu_mg hq_mv hslot hOC_len hOCs tl
        (compileOneGate n mu mg cw kw slot OCs gs wMap gt).1
        (compileOneGate n mu mg cw kw slot OCs gs wMap gt).2
        hwf1 hgs_min1 hwin1 hvalid_tl (fun g hg => hQ g (List.mem_cons_of_mem _ hg))
      rcases h2 with ⟨hwf2, ⟨s2, hs2⟩, hlen2, hwlen2, hwin2⟩
      refine ⟨hwf2, ⟨s1 ++ s2, ?_⟩, ?_, ?_, hwin2⟩
      · change (compileGateList n mu mg cw kw slot OCs _ _ tl).1 = gs ++ (s1 ++ s2)
        rw [hs2, hs1, List.append_assoc]
      · change (compileGateList n mu mg cw kw slot OCs _ _ tl).1.length ≤
          gs.length + (tl.length + 1) * (2 * S_V + 4)
        rw [Nat.succ_mul]
        omega
      · change (compileGateList n mu mg cw kw slot OCs _ _ tl).2.length = wMap.length + (tl.length + 1)
        omega

private theorem compileOneGate_eval
    {V : Word → Word → Bool}
    {n mu mg mv cw kw slot Q S_V : Nat}
    (hmu_mg : mu + (Q + 1) * slot ≤ mg)
    (hq_mv : (Q + 1) * slot ≤ mv)
    (hslot : ∀ m : Nat, m ≤ Q → cw * (m + 1) ^ kw ≤ slot)
    {OCs : List OracleCircuit.Circuit}
    (hOC_len : OCs.length = Q + 1)
    (hOCs : ∀ (m : Nat) (hm : m < OCs.length),
      let C := OCs[m]'hm
      (OracleCircuit.encode C).length ≤ S_V ∧ C.WellFormed ∧
      C.varCount = m + cw * (m + 1) ^ kw ∧
      (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
      ∀ q w : Word, q.length = m → w.length = cw * (m + 1) ^ kw → evalPure C (q ++ w) = V q w)
    {x g v : Word} (hx : x.length = n) (hg : g.length = mg) (hv : v.length = mv)
    {gs : List OracleCircuit.Gate} {wMap : List Nat} {acc : Word} {gt : OracleCircuit.Gate}
    (hwf : PureGatesWF (n + mg + mv) gs)
    (hsuf0 : ∃ s0, gs = initPureGates (n + mg + mv) ++ s0)
    (hwLen : wMap.length = acc.length)
    (hwIn : ∀ w ∈ wMap, w < gs.length)
    (hvalid : gt.valid (n + mu) acc.length = true)
    (hQ : ∀ us, gt = .oracle us → us.length ≤ Q)
    (hAgree : ∀ i : Nat, i < acc.length →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v) gs [])
        ((wMap[i]?).getD 0) = OracleCircuit.lookup acc i) :
    let u := g.take mu
    let simO (q : Word) : Bool :=
      let m := q.length
      let wLen := cw * (m + 1) ^ kw
      V q ((g.drop (mu + m * slot)).take wLen) || V q ((v.drop (m * slot)).take wLen)
    let r := compileOneGate n mu mg cw kw slot OCs gs wMap gt
    ∀ i : Nat, i < acc.length + 1 →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v) r.1 [])
        ((r.2[i]?).getD 0) = OracleCircuit.lookup (acc ++ [gt.eval simO (x ++ u) acc]) i := by
  intro u simO r i hi
  let z := x ++ g ++ v
  have hz_len : z.length = n + mg + mv := by simp [z, hx, hg, hv, Nat.add_assoc]
  have hgs_min : 2 + (n + mg + mv) ≤ gs.length := by
    rcases hsuf0 with ⟨s0, hs0⟩
    rw [hs0, List.length_append, initPureGates_length]
    omega
  have hOC_sub : ∀ (m : Nat) (hm : m < OCs.length),
      let C := OCs[m]'hm
      (OracleCircuit.encode C).length ≤ S_V ∧ C.WellFormed ∧
      C.varCount = m + cw * (m + 1) ^ kw ∧
      (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) := fun m hm =>
    ⟨(hOCs m hm).1, (hOCs m hm).2.1, (hOCs m hm).2.2.1, (hOCs m hm).2.2.2.1⟩
  have hr_wf := compileOneGate_wf hmu_mg hq_mv hslot hOC_len hOC_sub hwf hgs_min hwIn
    (hwLen ▸ hvalid) hQ
  rcases hr_wf with ⟨_, ⟨suf, hsuf⟩, _, _, _⟩
  by_cases hilt : i < acc.length
  · have hiw : i < wMap.length := hwLen ▸ hilt
    have hw_lt : (wMap[i]?).getD 0 < gs.length := by
      rw [List.getElem?_eq_getElem hiw, Option.getD_some]
      exact hwIn _ (List.getElem_mem hiw)
    have hr_at_i : (r.2[i]?).getD 0 = (wMap[i]?).getD 0 := by
      have happ : ∃ tl_w, r.2 = wMap ++ tl_w := by
        cases gt <;> exact ⟨_, rfl⟩
      rcases happ with ⟨tl_w, htlw⟩
      rw [htlw, List.getElem?_append_left hiw]
    rw [hr_at_i, evalGates_prefix_lookup z ⟨suf, hsuf⟩ hw_lt, hAgree i hilt]
    simp only [OracleCircuit.lookup, List.getElem?_append_left hilt]
  · have hieq : i = acc.length := by omega
    subst hieq
    have hAppend_last : ∀ (outW : Nat), ((fun l : List Nat => l[acc.length]?) (wMap ++ [outW])).getD 0 = outW :=
      fun outW => by
        dsimp only
        rw [List.getElem?_append_right (Nat.le_of_eq hwLen), hwLen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some]
    have hacc_last : OracleCircuit.lookup (acc ++ [gt.eval simO (x ++ u) acc]) acc.length =
        gt.eval simO (x ++ u) acc := by
      simp only [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    rw [hacc_last]
    cases gt with
    | falsum =>
        dsimp only [r, compileOneGate]
        erw [hAppend_last, evalGates_snoc_lookup]
        rfl
    | verum =>
        dsimp only [r, compileOneGate]
        erw [hAppend_last, evalGates_snoc_lookup]
        rfl
    | input k =>
        simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
        dsimp only [r, compileOneGate]
        erw [hAppend_last]
        change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (gs ++ [.input k]) []) gs.length =
          OracleCircuit.lookup (x ++ u) k
        rw [evalGates_snoc_lookup]
        dsimp only [OracleCircuit.Gate.eval, OracleCircuit.lookup]
        have hmu_le : mu ≤ g.length := by omega
        have hu_len : u.length = mu := List.length_take_of_le hmu_le
        have hg_split : u ++ g.drop mu = g := List.take_append_drop mu g
        have hz_split : z = (x ++ u) ++ (g.drop mu ++ v) := by
          symm
          calc (x ++ u) ++ (g.drop mu ++ v)
              = x ++ ((u ++ g.drop mu) ++ v) := by simp only [List.append_assoc]
            _ = x ++ (g ++ v) := by rw [hg_split]
            _ = z := by simp only [z, List.append_assoc]
        have hk_lt : k < (x ++ u).length := by simp [hx, hu_len]; exact hvalid
        rw [hz_split, List.getElem?_append_left hk_lt]
    | neg s =>
        simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
        dsimp only [r, compileOneGate]
        erw [hAppend_last]
        change OracleCircuit.lookup
          (OracleCircuit.evalGates emptyOracle z (gs ++ [.neg ((wMap[s]?).getD 0)]) []) gs.length =
          !(OracleCircuit.lookup acc s)
        rw [evalGates_snoc_lookup]
        dsimp only [OracleCircuit.Gate.eval]
        rw [hAgree s hvalid]
    | conj s t =>
        simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hvalid
        dsimp only [r, compileOneGate]
        erw [hAppend_last]
        change OracleCircuit.lookup
          (OracleCircuit.evalGates emptyOracle z (gs ++ [.conj ((wMap[s]?).getD 0) ((wMap[t]?).getD 0)]) [])
          gs.length = (OracleCircuit.lookup acc s && OracleCircuit.lookup acc t)
        rw [evalGates_snoc_lookup]
        dsimp only [OracleCircuit.Gate.eval]
        rw [hAgree s hvalid.1, hAgree t hvalid.2]
    | oracle us =>
        have husQ : us.length ≤ Q := hQ us rfl
        have hm_lt : us.length < OCs.length := by omega
        have hVC_spec := hOCs us.length hm_lt
        let m := us.length
        let wLen := cw * (m + 1) ^ kw
        let VC := (OCs[m]?).getD (constBoolCircuit (m + wLen) false)
        have hVC_eq : VC = OCs[m]'hm_lt := by
          dsimp only [VC]; rw [List.getElem?_eq_getElem hm_lt, Option.getD_some]
        rw [← hVC_eq] at hVC_spec
        rcases hVC_spec with ⟨_, hVCwf, hVCvc, hVCpure, hVCev⟩
        simp only [OracleCircuit.Gate.valid, List.all_eq_true, decide_eq_true_eq] at hvalid
        let inQ := us.map (fun j => (wMap[j]?).getD 0)
        let inG := (List.range wLen).map fun j => 2 + n + mu + m * slot + j
        let inV := (List.range wLen).map fun j => 2 + n + mg + m * slot + j
        have hremap : ∀ j : Nat, j < wMap.length → (wMap[j]?).getD 0 < gs.length := by
          intro j hj
          rw [List.getElem?_eq_getElem hj, Option.getD_some]
          exact hwIn _ (List.getElem_mem hj)
        have hinQ_in : ∀ w ∈ inQ, w < gs.length := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
          exact hremap j (hwLen ▸ hvalid j hj)
        have hm_slot : wLen ≤ slot := hslot m husQ
        have hms_Q : (m + 1) * slot ≤ (Q + 1) * slot :=
          Nat.mul_le_mul_right slot (Nat.succ_le_succ husQ)
        have hms_succ : (m + 1) * slot = m * slot + slot := by rw [Nat.succ_mul]
        have hinG_in : ∀ w ∈ inG, w < gs.length := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
          have hj' := List.mem_range.mp hj; omega
        have hinV_in : ∀ w ∈ inV, w < gs.length := by
          intro w hw
          rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
          have hj' := List.mem_range.mp hj; omega
        have hQG_len : VC.varCount = (inQ ++ inG).length := by rw [hVCvc]; simp [inQ, inG, m, wLen]
        have hQG_in : ∀ w ∈ inQ ++ inG, w < gs.length := fun w hw => by
          rcases List.mem_append.mp hw with h | h
          · exact hinQ_in w h
          · exact hinG_in w h
        let r1 := emitSubCircuit gs (inQ ++ inG) VC
        have hr1 := emitSubCircuit_spec (n + mg + mv) gs (inQ ++ inG) VC hwf hVCwf hQG_len hVCpure hQG_in
        rcases hr1 with ⟨hwf1, ⟨s1, hs1⟩, _, hout1, hev1⟩
        have hgs_le1 : gs.length ≤ r1.1.length := by rw [hs1, List.length_append]; omega
        have hQV_len : VC.varCount = (inQ ++ inV).length := by rw [hVCvc]; simp [inQ, inV, m, wLen]
        have hQV_in : ∀ w ∈ inQ ++ inV, w < r1.1.length := fun w hw =>
          Nat.lt_of_lt_of_le (by
            rcases List.mem_append.mp hw with h | h
            · exact hinQ_in w h
            · exact hinV_in w h) hgs_le1
        let r2 := emitSubCircuit r1.1 (inQ ++ inV) VC
        have hr2 := emitSubCircuit_spec (n + mg + mv) r1.1 (inQ ++ inV) VC hwf1 hVCwf hQV_len hVCpure hQV_in
        rcases hr2 with ⟨hwf2, ⟨s2, hs2⟩, _, hout2, hev2⟩
        have h1_2 : r1.2 < r2.1.length := by
          rw [hs2, List.length_append]; exact Nat.lt_of_lt_of_le hout1 (Nat.le_add_right _ _)
        let rOr := emitWExpr r2.1 (.or (.wire r1.2) (.wire r2.2))
        have hOr_wf : (WExpr.or (.wire r1.2) (.wire r2.2)).wf (n + mg + mv) r2.1.length := ⟨h1_2, hout2⟩
        have hrOr := emitWExpr_spec (n + mg + mv) (.or (.wire r1.2) (.wire r2.2)) r2.1 hwf2 hOr_wf
        rcases hrOr with ⟨_, _, _, _, hev3⟩
        have hq_vals : inQ.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) =
            us.map (OracleCircuit.lookup acc) := by
          simp only [inQ, List.map_map, Function.comp_def]
          refine List.map_congr_left fun j hj => ?_
          exact hAgree j (hvalid j hj)
        rcases hsuf0 with ⟨s0, hs0⟩
        have hev_init := evalGates_initPureGates (n + mg + mv) z hz_len
        have hg_slice_len : ((g.drop (mu + m * slot)).take wLen).length = wLen := by
          rw [List.length_take, List.length_drop, hg]; omega
        have hg_vals : inG.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) =
            (g.drop (mu + m * slot)).take wLen := by
          have hpre : inG.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) =
              inG.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (initPureGates (n + mg + mv)) [])) := by
            refine List.map_congr_left fun w hw => ?_
            rw [hs0]
            exact evalGates_pure_prefix z (by
              rw [List.length_nil, initPureGates_length]
              rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
              have := List.mem_range.mp hj; omega)
          rw [hpre, hev_init]
          let a := g.take (mu + m * slot)
          let b := (g.drop (mu + m * slot)).take wLen
          let c := (g.drop (mu + m * slot)).drop wLen
          have ha_len : a.length = mu + m * slot := List.length_take_of_le (by omega)
          have hbc : b ++ c = g.drop (mu + m * slot) := List.take_append_drop _ _
          have habc : a ++ (b ++ c) = g := by rw [hbc]; exact List.take_append_drop _ _
          have hz_eq : [false, true] ++ z = ([false, true] ++ x ++ a) ++ b ++ (c ++ v) := by
            dsimp only [z]
            rw [← habc]
            simp only [List.append_assoc]
          have hml := map_lookup_init ([false, true] ++ x ++ a) b (c ++ v) (2 + n + mu + m * slot)
            (by simp [hx, ha_len]; omega)
          rw [← hz_eq, hg_slice_len] at hml
          simpa only [inG, List.map_map, Function.comp_def] using hml
        have hv_slice_len : ((v.drop (m * slot)).take wLen).length = wLen := by
          rw [List.length_take, List.length_drop, hv]; omega
        have hv_vals : inV.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) =
            (v.drop (m * slot)).take wLen := by
          have hpre : inV.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) =
              inV.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (initPureGates (n + mg + mv)) [])) := by
            refine List.map_congr_left fun w hw => ?_
            rw [hs0]
            exact evalGates_pure_prefix z (by
              rw [List.length_nil, initPureGates_length]
              rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
              have := List.mem_range.mp hj; omega)
          rw [hpre, hev_init]
          let a := v.take (m * slot)
          let b := (v.drop (m * slot)).take wLen
          let c := (v.drop (m * slot)).drop wLen
          have ha_len : a.length = m * slot := List.length_take_of_le (by omega)
          have hbc : b ++ c = v.drop (m * slot) := List.take_append_drop _ _
          have habc : a ++ (b ++ c) = v := by rw [hbc]; exact List.take_append_drop _ _
          have hz_eq : [false, true] ++ z = ([false, true] ++ x ++ g ++ a) ++ b ++ c := by
            dsimp only [z]
            rw [← habc]
            simp only [List.append_assoc]
          have hml := map_lookup_init ([false, true] ++ x ++ g ++ a) b c (2 + n + mg + m * slot)
            (by simp [hx, hg, ha_len]; omega)
          rw [← hz_eq, hv_slice_len] at hml
          simpa only [inV, List.map_map, Function.comp_def] using hml
        have hv_vals1 : (inQ ++ inV).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 [])) =
            us.map (OracleCircuit.lookup acc) ++ (v.drop (m * slot)).take wLen := by
          have hpr1 : (inQ ++ inV).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r1.1 [])) =
              (inQ ++ inV).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs [])) := by
            refine List.map_congr_left fun w hw => ?_
            rcases List.mem_append.mp hw with h | h
            · exact evalGates_prefix_lookup z ⟨s1, hs1⟩ (hinQ_in w h)
            · exact evalGates_prefix_lookup z ⟨s1, hs1⟩ (hinV_in w h)
          rw [hpr1, List.map_append, hq_vals, hv_vals]
        have hr1_val : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r2.1 []) r1.2 =
            V (us.map (OracleCircuit.lookup acc)) ((g.drop (mu + m * slot)).take wLen) := by
          rw [evalGates_prefix_lookup z ⟨s2, hs2⟩ hout1, hev1 z, List.map_append, hq_vals, hg_vals]
          exact hVCev _ _ (by simp) hg_slice_len
        have hr2_val : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z r2.1 []) r2.2 =
            V (us.map (OracleCircuit.lookup acc)) ((v.drop (m * slot)).take wLen) := by
          rw [hev2 z, hv_vals1]
          exact hVCev _ _ (by simp) hv_slice_len
        change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rOr.1 [])
            (((fun l : List Nat => l[acc.length]?) (wMap ++ [rOr.2])).getD 0) = _
        rw [hAppend_last, hev3 z]
        dsimp only [WExpr.eval]
        rw [hr1_val, hr2_val]
        simp only [OracleCircuit.Gate.eval, simO, List.length_map]
        rfl

private theorem compileGateList_eval
    {V : Word → Word → Bool}
    {n mu mg mv cw kw slot Q S_V : Nat}
    (hmu_mg : mu + (Q + 1) * slot ≤ mg)
    (hq_mv : (Q + 1) * slot ≤ mv)
    (hslot : ∀ m : Nat, m ≤ Q → cw * (m + 1) ^ kw ≤ slot)
    {OCs : List OracleCircuit.Circuit}
    (hOC_len : OCs.length = Q + 1)
    (hOCs : ∀ (m : Nat) (hm : m < OCs.length),
      let C := OCs[m]'hm
      (OracleCircuit.encode C).length ≤ S_V ∧ C.WellFormed ∧
      C.varCount = m + cw * (m + 1) ^ kw ∧
      (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
      ∀ q w : Word, q.length = m → w.length = cw * (m + 1) ^ kw → evalPure C (q ++ w) = V q w)
    {x g v : Word} (hx : x.length = n) (hg : g.length = mg) (hv : v.length = mv) :
    ∀ (todo : List OracleCircuit.Gate) (gs : List OracleCircuit.Gate) (wMap : List Nat) (acc : Word),
      PureGatesWF (n + mg + mv) gs →
      (∃ s0, gs = initPureGates (n + mg + mv) ++ s0) →
      wMap.length = acc.length →
      (∀ w ∈ wMap, w < gs.length) →
      (∀ k : Fin todo.length, (todo[k.val]).valid (n + mu) (acc.length + k.val) = true) →
      (∀ gt ∈ todo, ∀ us, gt = .oracle us → us.length ≤ Q) →
      (∀ i : Nat, i < acc.length →
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v) gs [])
          ((wMap[i]?).getD 0) = OracleCircuit.lookup acc i) →
      ∀ i : Nat, i < acc.length + todo.length →
        let u := g.take mu
        let simO (q : Word) : Bool :=
          let m := q.length
          let wLen := cw * (m + 1) ^ kw
          V q ((g.drop (mu + m * slot)).take wLen) || V q ((v.drop (m * slot)).take wLen)
        let r := compileGateList n mu mg cw kw slot OCs gs wMap todo
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v) r.1 [])
          ((r.2[i]?).getD 0) = OracleCircuit.lookup (OracleCircuit.evalGates simO (x ++ u) todo acc) i
  | [], _, _, _, _, _, _, _, _, _, hAgree => fun i hi => by
      simpa only [compileGateList, Nat.add_zero, OracleCircuit.evalGates] using hAgree i hi
  | gt :: tl, gs, wMap, acc, hwf, hsuf0, hwLen, hwIn, hvalid, hQ, hAgree => by
      have h0 : gt.valid (n + mu) acc.length = true := by
        simpa using hvalid ⟨0, Nat.succ_pos _⟩
      have hgs_min : 2 + (n + mg + mv) ≤ gs.length := by
        rcases hsuf0 with ⟨s0, hs0⟩
        rw [hs0, List.length_append, initPureGates_length]
        omega
      have hOC_sub : ∀ (m : Nat) (hm : m < OCs.length),
          let C := OCs[m]'hm
          (OracleCircuit.encode C).length ≤ S_V ∧ C.WellFormed ∧
          C.varCount = m + cw * (m + 1) ^ kw ∧
          (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) := fun m hm =>
        ⟨(hOCs m hm).1, (hOCs m hm).2.1, (hOCs m hm).2.2.1, (hOCs m hm).2.2.2.1⟩
      have hr1_wf := compileOneGate_wf hmu_mg hq_mv hslot hOC_len hOC_sub hwf hgs_min hwIn
        (hwLen ▸ h0) (hQ gt List.mem_cons_self)
      rcases hr1_wf with ⟨hwf1, ⟨s1, hs1⟩, _, hwlen1, hwin1⟩
      have hsuf1 : ∃ s', (compileOneGate n mu mg cw kw slot OCs gs wMap gt).1 =
          initPureGates (n + mg + mv) ++ s' := by
        rcases hsuf0 with ⟨s0, hs0⟩
        exact ⟨s0 ++ s1, by rw [hs1, hs0, List.append_assoc]⟩
      let u := g.take mu
      let simO (q : Word) : Bool :=
        let m := q.length
        let wLen := cw * (m + 1) ^ kw
        V q ((g.drop (mu + m * slot)).take wLen) || V q ((v.drop (m * slot)).take wLen)
      let acc' := acc ++ [gt.eval simO (x ++ u) acc]
      have hacc'_len : acc'.length = acc.length + 1 := by simp [acc']
      have hwlen' : (compileOneGate n mu mg cw kw slot OCs gs wMap gt).2.length = acc'.length := by
        rw [hwlen1, hwLen, hacc'_len]
      have hvalid_tl : ∀ k : Fin tl.length,
          (tl[k.val]).valid (n + mu) (acc'.length + k.val) = true := by
        intro k
        rw [hacc'_len]
        have hk' := hvalid ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k.val] using hk'
      have hAgree1 := compileOneGate_eval hmu_mg hq_mv hslot hOC_len hOCs hx hg hv hwf hsuf0
        hwLen hwIn h0 (hQ gt List.mem_cons_self) hAgree
      have hih := compileGateList_eval hmu_mg hq_mv hslot hOC_len hOCs hx hg hv tl
        (compileOneGate n mu mg cw kw slot OCs gs wMap gt).1
        (compileOneGate n mu mg cw kw slot OCs gs wMap gt).2
        acc' hwf1 hsuf1 hwlen' hwin1 hvalid_tl (fun g hg => hQ g (List.mem_cons_of_mem _ hg))
        (fun i hi => hAgree1 i (hacc'_len ▸ hi))
      intro i hi
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ g ++ v)
          (compileGateList n mu mg cw kw slot OCs
            (compileOneGate n mu mg cw kw slot OCs gs wMap gt).1
            (compileOneGate n mu mg cw kw slot OCs gs wMap gt).2 tl).1 [])
          (((compileGateList n mu mg cw kw slot OCs
            (compileOneGate n mu mg cw kw slot OCs gs wMap gt).1
            (compileOneGate n mu mg cw kw slot OCs gs wMap gt).2 tl).2[i]?).getD 0) =
        OracleCircuit.lookup (OracleCircuit.evalGates simO (x ++ u) tl acc') i
      exact hih i (by rw [hacc'_len]; simp only [List.length_cons] at hi; omega)

/-- `TR26-250` Converse Circuit Simulation (`InCircuitONP_prONP ⊆ InCircuitO2P`,
`100%` `[propext, Quot.sound]`): compiles the polynomial-bounded oracle circuit `C_n^{O}`
into a pure `O_2^P` circuit using the symmetric `V(q, gSlot) || V(q, vSlot)` witness gadget. -/
theorem inCircuitONP_prONP_implies_inCircuitO2P {L : Word → Bool} (hONP : InCircuitONP_prONP L) :
    InCircuitO2P L := by
  rcases hONP with ⟨O_yes, O_no, cu, ku, cC, kC, ⟨hDisj, V, cw, kw, cV, kV, hVCirc, hVWit⟩, hMWit⟩
  let Kp := max ku (kC * (kw + 1))
  let cv := cw * (cC + 1) ^ (kw + 1)
  let kv := Kp
  let cg := cu + cv
  let kg := Kp
  let KS := kC * kV
  let CS := cV * (cC + 1) ^ kV
  let K_tot := max Kp (kC + KS) + 1
  let C_tot := 10 + 2 * cg + 2 * cv + 2 * cC * CS + 4 * cC
  refine ⟨cg, kg, cv, kv, 8 * (C_tot + 1) ^ 2, 2 * K_tot, fun n => ?_⟩
  rcases hMWit n with ⟨Cn, u_n, hCn_len, hCn_wf, hCn_vc, hun_len, hCn_corr⟩
  let Q := cC * (n + 1) ^ kC
  let mu := cu * (n + 1) ^ ku
  let slot := cw * (Q + 1) ^ kw
  let mg := cg * (n + 1) ^ kg
  let mv := cv * (n + 1) ^ kv
  let S_V := cV * (Q + 1) ^ kV
  let tot := n + mg + mv
  have h1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hmu_le : mu ≤ cu * (n + 1) ^ Kp :=
    poly_bound_up (Nat.le_refl _) (Nat.le_refl _) (Nat.le_max_left _ _)
  have hQ1 : Q + 1 ≤ (cC + 1) * (n + 1) ^ kC := by
    have h1k : 1 ≤ (n + 1) ^ kC := Nat.pow_pos h1
    dsimp only [Q]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hslot_le : slot ≤ cw * (cC + 1) ^ kw * (n + 1) ^ (kC * kw) := by
    have hp := Nat.pow_le_pow_left hQ1 kw
    rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) kC kw] at hp
    have := Nat.mul_le_mul_left cw hp
    rw [← Nat.mul_assoc] at this
    exact this
  have hQslot_le : (Q + 1) * slot ≤ mv := by
    have hmul := Nat.mul_le_mul hQ1 hslot_le
    have hpow : (cC + 1) * (n + 1) ^ kC * (cw * (cC + 1) ^ kw * (n + 1) ^ (kC * kw)) =
        cw * (cC + 1) ^ (kw + 1) * (n + 1) ^ (kC * (kw + 1)) := by
      have hk_eq : kC * (kw + 1) = kC + kC * kw := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      have hcw_eq : (cC + 1) ^ (kw + 1) = (cC + 1) * (cC + 1) ^ kw := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hcw_eq, hk_eq, Nat.pow_add]
      have h1a : (cC + 1) * (n + 1) ^ kC * (cw * (cC + 1) ^ kw * (n + 1) ^ (kC * kw)) =
          cw * ((cC + 1) * (cC + 1) ^ kw) * ((n + 1) ^ kC * (n + 1) ^ (kC * kw)) := by
        ac_rfl
      rw [h1a]
    have hup : cw * (cC + 1) ^ (kw + 1) * (n + 1) ^ (kC * (kw + 1)) ≤ mv :=
      poly_bound_up (Nat.le_refl _) (Nat.le_refl _) (Nat.le_max_right _ _)
    exact Nat.le_trans (hmul.trans (Nat.le_of_eq hpow)) hup
  have hmg_eq : mg = cu * (n + 1) ^ Kp + mv := by
    dsimp only [mg, cg, kg, mv, kv]
    rw [Nat.add_mul]
  have hmu_mg : mu + (Q + 1) * slot ≤ mg := by rw [hmg_eq]; omega
  have hslot_m : ∀ m : Nat, m ≤ Q → cw * (m + 1) ^ kw ≤ slot := fun m hm =>
    Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (Nat.succ_le_succ hm) kw)
  have hW_all : ∀ m : Nat, m < Q + 1 →
      ∃ w : Word, w.length = cw * (m + 1) ^ kw ∧
        ∀ q : Word, q.length = m →
          (O_yes q = true → V q w = true) ∧
          (O_no q = true → ∀ w' : Word, w'.length ≤ cw * (m + 1) ^ kw → V q w' = false) :=
    fun m _ => hVWit m
  rcases exists_list_of_forall_lt (Q + 1) hW_all with ⟨wList, hwList_len, hwList_spec⟩
  have hOC_all : ∀ m : Nat, m < Q + 1 →
      ∃ C : OracleCircuit.Circuit,
        (OracleCircuit.encode C).length ≤ S_V ∧ C.WellFormed ∧
        C.varCount = m + cw * (m + 1) ^ kw ∧
        (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
        ∀ q w : Word, q.length = m → w.length = cw * (m + 1) ^ kw → evalPure C (q ++ w) = V q w := by
    intro m hm
    obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hVCirc m (cw * (m + 1) ^ kw) (Nat.le_refl _)
    let Cp := KannanTheorem.stripOracleCircuit C
    have hCp_len : (OracleCircuit.encode Cp).length ≤ S_V := by
      have h1_le := encode_stripOracleCircuit_length_le C
      have hmQ : m ≤ Q := Nat.lt_succ_iff.mp hm
      have hup := Nat.mul_le_mul_left cV (Nat.pow_le_pow_left (Nat.succ_le_succ hmQ) kV)
      exact Nat.le_trans h1_le (Nat.le_trans hClen hup)
    exact ⟨Cp, hCp_len, stripOracleCircuit_wellFormed hCwf, hCvc, stripOracleCircuit_pure C,
      fun q w hq hw => by
        change evalPure (KannanTheorem.stripOracleCircuit C) (q ++ w) = V q w
        rw [evalPure_stripOracleCircuit]
        exact hCev q w hq hw⟩
  rcases exists_list_of_forall_lt (Q + 1) hOC_all with ⟨OCs, hOC_len, hOCs_spec⟩
  let gs0 := initPureGates tot
  have hwf0 : PureGatesWF tot gs0 := initPureGates_wf tot
  have hlen0 : gs0.length = 2 + tot := initPureGates_length tot
  have hCn_Q : ∀ gt ∈ Cn.gates, ∀ us, gt = .oracle us → us.length ≤ Q := fun gt hgt us heq =>
    Nat.le_trans (oracleArity_le_encode Cn gt hgt us heq) hCn_len
  let rFin := compileGateList n mu mg cw kw slot OCs gs0 [] Cn.gates
  have hvalid0 : ∀ k : Fin Cn.gates.length,
      (Cn.gates[k.val]).valid (n + mu) (([] : List Nat).length + k.val) = true := by
    intro k
    have h := hCn_wf.2 k
    rw [hCn_vc] at h
    simpa only [List.length_nil, Nat.zero_add] using h
  have hrFin_wf := compileGateList_wf hmu_mg hQslot_le hslot_m hOC_len
    (fun m hm => ⟨(hOCs_spec m hm).1, (hOCs_spec m hm).2.1, (hOCs_spec m hm).2.2.1,
      (hOCs_spec m hm).2.2.2.1⟩)
    Cn.gates gs0 [] hwf0 (by rw [hlen0]) (fun _ h => False.elim (List.not_mem_nil h)) hvalid0 hCn_Q
  rcases hrFin_wf with ⟨hwfFin, _, hlenFin, hwLenFin, hwinFin⟩
  have hOut_lt_w : Cn.output < rFin.2.length := by
    rw [hwLenFin, List.length_nil, Nat.zero_add]; exact hCn_wf.1
  let outWire := (rFin.2[Cn.output]?).getD 0
  have hout_lt_fin : outWire < rFin.1.length := by
    dsimp only [outWire]
    rw [List.getElem?_eq_getElem hOut_lt_w, Option.getD_some]
    exact hwinFin _ (List.getElem_mem hOut_lt_w)
  let Cfin : OracleCircuit.Circuit := ⟨tot, rFin.1, outWire⟩
  have hCfin_wf : Cfin.WellFormed := pureGatesWF_wellFormed hwfFin hout_lt_fin
  have hCfin_pure : ∀ gt ∈ Cfin.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us :=
    pureGatesWF_pure hwfFin
  have hCfin_len : (OracleCircuit.encode Cfin).length ≤ 8 * (C_tot + 1) ^ 2 * (n + 1) ^ (2 * K_tot) := by
    have henc := encode_pure_circuit_length_le Cfin hCfin_wf rfl hCfin_pure
    have hSV_le : S_V ≤ CS * (n + 1) ^ KS := by
      have hp := Nat.pow_le_pow_left hQ1 kV
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) kC kV] at hp
      have := Nat.mul_le_mul_left cV hp
      rw [← Nat.mul_assoc] at this
      exact this
    have hCn_gQ : Cn.gates.length ≤ Q := Nat.le_trans (gates_length_le_encode Cn) hCn_len
    have hmul_QSV : Cn.gates.length * (2 * S_V + 4) ≤ 2 * Q * S_V + 4 * Q := by
      have h1m := Nat.mul_le_mul_right (2 * S_V + 4) hCn_gQ
      have h2m : Q * (2 * S_V + 4) = 2 * Q * S_V + 4 * Q := by
        rw [Nat.mul_add, ← Nat.mul_assoc Q 2 S_V, Nat.mul_comm Q 2, Nat.mul_assoc 2 Q S_V,
          ← Nat.mul_assoc 2 Q S_V, Nat.mul_comm Q 4]
      exact Nat.le_trans h1m (Nat.le_of_eq h2m)
    have hQSV_poly : 2 * Q * S_V ≤ (2 * cC * CS) * (n + 1) ^ K_tot := by
      have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.le_refl Q)) hSV_le
      have hpow : 2 * (cC * (n + 1) ^ kC) * (CS * (n + 1) ^ KS) =
          (2 * cC * CS) * (n + 1) ^ (kC + KS) := by
        rw [Nat.pow_add]
        ac_rfl
      have hup : (2 * cC * CS) * (n + 1) ^ (kC + KS) ≤ (2 * cC * CS) * (n + 1) ^ K_tot :=
        poly_bound_up (Nat.le_refl _) (Nat.le_refl _) (by omega : kC + KS ≤ K_tot)
      exact Nat.le_trans (hm.trans (Nat.le_of_eq hpow)) hup
    have h4Q_poly : 4 * Q ≤ (4 * cC) * (n + 1) ^ K_tot := by
      have hpow : 4 * (cC * (n + 1) ^ kC) = (4 * cC) * (n + 1) ^ kC := by rw [Nat.mul_assoc]
      rw [hpow]
      exact poly_bound_up (Nat.le_refl _) (Nat.le_refl _) (by omega : kC ≤ K_tot)
    have hn_poly : n ≤ 1 * (n + 1) ^ K_tot := by
      rw [Nat.one_mul]
      exact Nat.le_trans (Nat.le_succ n)
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ K_tot))
    have hmg_poly : mg ≤ cg * (n + 1) ^ K_tot :=
      poly_bound_up (Nat.le_refl _) (Nat.le_refl _) (by omega : kg ≤ K_tot)
    have hmv_poly : mv ≤ cv * (n + 1) ^ K_tot :=
      poly_bound_up (Nat.le_refl _) (Nat.le_refl _) (by omega : kv ≤ K_tot)
    have h1K : 1 ≤ (n + 1) ^ K_tot := Nat.pow_pos h1
    have hgsFin_le : Cfin.gates.length ≤ 2 + tot + (2 * cC * CS) * (n + 1) ^ K_tot + (4 * cC) * (n + 1) ^ K_tot := by
      dsimp only [Cfin, rFin] at hlenFin ⊢
      rw [hlen0] at hlenFin
      have hup := Nat.le_trans hlenFin
        (Nat.add_le_add_left (Nat.le_trans hmul_QSV (Nat.add_le_add hQSV_poly h4Q_poly)) _)
      omega
    have hbase : tot + Cfin.gates.length + 1 ≤ (C_tot + 1) * (n + 1) ^ K_tot := by
      have h2cg : 2 * (cg * (n + 1) ^ K_tot) = (2 * cg) * (n + 1) ^ K_tot := by
        rw [Nat.mul_assoc 2 cg ((n + 1) ^ K_tot)]
      have h2cv : 2 * (cv * (n + 1) ^ K_tot) = (2 * cv) * (n + 1) ^ K_tot := by
        rw [Nat.mul_assoc 2 cv ((n + 1) ^ K_tot)]
      have hexp : (C_tot + 1) * (n + 1) ^ K_tot =
          10 * (n + 1) ^ K_tot + (2 * cg) * (n + 1) ^ K_tot + (2 * cv) * (n + 1) ^ K_tot +
            (2 * cC * CS) * (n + 1) ^ K_tot + (4 * cC) * (n + 1) ^ K_tot + 1 * (n + 1) ^ K_tot := by
        simp only [C_tot, Nat.add_mul]
      rw [hexp, ← h2cg, ← h2cv]
      omega
    have hsq := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 2)
    rw [Nat.mul_pow (C_tot + 1) ((n + 1) ^ K_tot) 2, ← Nat.pow_mul (n + 1) K_tot 2,
      Nat.mul_comm K_tot 2, ← Nat.mul_assoc 8 ((C_tot + 1) ^ 2) ((n + 1) ^ (2 * K_tot))] at hsq
    exact Nat.le_trans henc hsq
  have hwList_slot : ∀ w ∈ wList, w.length ≤ slot := by
    intro w hw
    rcases List.mem_iff_getElem.mp hw with ⟨m, hm, rfl⟩
    have hmQ : m ≤ Q := by rw [hwList_len] at hm; exact Nat.lt_succ_iff.mp hm
    rw [(hwList_spec m hm).1]
    exact hslot_m m hmQ
  let packed := packRawSlots slot wList
  have hpacked_len : packed.length = (Q + 1) * slot := by
    dsimp only [packed]
    rw [packRawSlots_length slot wList hwList_slot, hwList_len]
  let g_hon : Word := u_n ++ packed ++ List.replicate (mg - (mu + (Q + 1) * slot)) false
  let v_hon : Word := packed ++ List.replicate (mv - (Q + 1) * slot) false
  have hg_hon_len : g_hon.length = mg := by
    simp only [g_hon, List.length_append, hun_len, hpacked_len, List.length_replicate]
    omega
  have hv_hon_len : v_hon.length = mv := by
    simp only [v_hon, List.length_append, hpacked_len, List.length_replicate]
    omega
  have hg_hon_u : g_hon.take mu = u_n := by
    simp only [g_hon, List.append_assoc]
    exact List.take_left' hun_len
  have hg_hon_slot : ∀ (m : Nat) (hmQ : m ≤ Q),
      (g_hon.drop (mu + m * slot)).take (cw * (m + 1) ^ kw) = wList[m]'(by rw [hwList_len]; omega) := by
    intro m hmQ
    have hm_lt : m < wList.length := by rw [hwList_len]; omega
    have hsplit : g_hon = u_n ++ (packed ++ List.replicate (mg - (mu + (Q + 1) * slot)) false) := by
      simp only [g_hon, List.append_assoc]
    have hdrop1 : g_hon.drop (mu + m * slot) =
        packed.drop (m * slot) ++ List.replicate (mg - (mu + (Q + 1) * slot)) false := by
      rw [hsplit, ← List.drop_drop, List.drop_left' hun_len, List.drop_append_of_le_length]
      rw [hpacked_len]
      have h2s : (m + 1) * slot ≤ (Q + 1) * slot := Nat.mul_le_mul_right slot (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h2s
      omega
    have hlen_rem : cw * (m + 1) ^ kw ≤ (packed.drop (m * slot)).length := by
      rw [List.length_drop, hpacked_len]
      have h1s := hslot_m m hmQ
      have h2s : (m + 1) * slot ≤ (Q + 1) * slot := Nat.mul_le_mul_right slot (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h2s
      omega
    rw [hdrop1, List.take_append_of_le_length hlen_rem]
    have htp := take_packRawSlots slot wList hwList_slot m hm_lt
    rwa [(hwList_spec m hm_lt).1] at htp
  have hv_hon_slot : ∀ (m : Nat) (hmQ : m ≤ Q),
      (v_hon.drop (m * slot)).take (cw * (m + 1) ^ kw) = wList[m]'(by rw [hwList_len]; omega) := by
    intro m hmQ
    have hm_lt : m < wList.length := by rw [hwList_len]; omega
    have hdrop1 : v_hon.drop (m * slot) =
        packed.drop (m * slot) ++ List.replicate (mv - (Q + 1) * slot) false := by
      dsimp only [v_hon]
      rw [List.drop_append_of_le_length]
      rw [hpacked_len]
      have h2s : (m + 1) * slot ≤ (Q + 1) * slot := Nat.mul_le_mul_right slot (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h2s
      omega
    have hlen_rem : cw * (m + 1) ^ kw ≤ (packed.drop (m * slot)).length := by
      rw [List.length_drop, hpacked_len]
      have h1s := hslot_m m hmQ
      have h2s : (m + 1) * slot ≤ (Q + 1) * slot := Nat.mul_le_mul_right slot (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h2s
      omega
    rw [hdrop1, List.take_append_of_le_length hlen_rem]
    have htp := take_packRawSlots slot wList hwList_slot m hm_lt
    rwa [(hwList_spec m hm_lt).1] at htp
  have hev_sim : ∀ (x g v : Word), x.length = n → g.length = mg → v.length = mv →
      let simO (q : Word) : Bool :=
        let m := q.length
        let wLen := cw * (m + 1) ^ kw
        V q ((g.drop (mu + m * slot)).take wLen) || V q ((v.drop (m * slot)).take wLen)
      evalPure Cfin (x ++ g ++ v) = OracleCircuit.evaluate simO Cn (x ++ g.take mu) := by
    intro x g v hx hg hv simO
    have hevL := compileGateList_eval hmu_mg hQslot_le hslot_m hOC_len hOCs_spec hx hg hv
      Cn.gates gs0 [] [] hwf0 ⟨[], by simp [gs0, tot]⟩ rfl
      (fun _ h => False.elim (List.not_mem_nil h))
      (by simpa only [List.length_nil, Nat.zero_add] using hvalid0) hCn_Q
      (fun _ hi => absurd hi (Nat.not_lt_zero _))
    exact hevL Cn.output (by simpa using hCn_wf.1)
  refine ⟨Cfin, g_hon, v_hon, hCfin_len, hCfin_wf, rfl, hCfin_pure, hg_hon_len, hv_hon_len,
    fun x hx => ⟨fun hLt v' hv' => ?_, fun hLf g' hg' => ?_⟩⟩
  · let simO (q : Word) : Bool :=
      let m := q.length
      let wLen := cw * (m + 1) ^ kw
      V q ((g_hon.drop (mu + m * slot)).take wLen) || V q ((v'.drop (m * slot)).take wLen)
    let O_ext (q : Word) : Bool := if q.length ≤ Q then simO q else O_yes q
    have hPV : PromiseValid O_yes O_no O_ext := by
      intro q
      dsimp only [O_ext]
      split_ifs with hmQ
      · constructor
        · intro hOy
          have hm_lt : q.length < wList.length := by rw [hwList_len]; omega
          have hVt := ((hwList_spec q.length hm_lt).2 q rfl).1 hOy
          dsimp only [simO]
          rw [hg_hon_slot q.length hmQ, hVt, Bool.true_or]
        · intro hOn
          have hm_lt : q.length < wList.length := by rw [hwList_len]; omega
          have hVg := ((hwList_spec q.length hm_lt).2 q rfl).2 hOn
            ((g_hon.drop (mu + q.length * slot)).take (cw * (q.length + 1) ^ kw))
            (List.length_take_le _ _)
          have hVv := ((hwList_spec q.length hm_lt).2 q rfl).2 hOn
            ((v'.drop (q.length * slot)).take (cw * (q.length + 1) ^ kw))
            (List.length_take_le _ _)
          dsimp only [simO]
          rw [hVg, hVv]
          rfl
      · constructor
        · intro hOy; exact hOy
        · intro hOn
          cases hOy : O_yes q with
          | false => rfl
          | true => exact False.elim (hDisj q ⟨hOy, hOn⟩)
    have hAgreeO : ∀ q : Word, q.length ≤ Q → O_ext q = simO q := fun q hq => by
      simp [O_ext, hq]
    have hEq_eval : OracleCircuit.evaluate simO Cn (x ++ g_hon.take mu) =
        OracleCircuit.evaluate O_ext Cn (x ++ g_hon.take mu) := by
      suffices h : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
          (∀ gt ∈ gs, ∀ us, gt = .oracle us → us.length ≤ Q) →
          OracleCircuit.evalGates simO (x ++ g_hon.take mu) gs acc =
            OracleCircuit.evalGates O_ext (x ++ g_hon.take mu) gs acc by
        simp only [OracleCircuit.evaluate, h Cn.gates [] hCn_Q]
      intro gs
      induction gs with
      | nil => intro acc _; rfl
      | cons gt tl ih =>
          intro acc hgs
          have hev_gt : gt.eval simO (x ++ g_hon.take mu) acc =
              gt.eval O_ext (x ++ g_hon.take mu) acc := by
            cases gt with
            | falsum | verum | input _ | neg _ | conj _ _ => rfl
            | oracle us =>
                have hmQ := hgs _ List.mem_cons_self us rfl
                exact (hAgreeO (us.map (OracleCircuit.lookup acc)) (by simp [hmQ])).symm
          simp only [OracleCircuit.evalGates, hev_gt]
          exact ih _ fun g hg => hgs g (List.mem_cons_of_mem _ hg)
    rw [hev_sim x g_hon v' hx hg_hon_len hv', hEq_eval, hg_hon_u]
    exact (hCn_corr O_ext hPV x hx).1 hLt
  · let simO (q : Word) : Bool :=
      let m := q.length
      let wLen := cw * (m + 1) ^ kw
      V q ((g'.drop (mu + m * slot)).take wLen) || V q ((v_hon.drop (m * slot)).take wLen)
    let O_ext (q : Word) : Bool := if q.length ≤ Q then simO q else O_yes q
    have hPV : PromiseValid O_yes O_no O_ext := by
      intro q
      dsimp only [O_ext]
      split_ifs with hmQ
      · constructor
        · intro hOy
          have hm_lt : q.length < wList.length := by rw [hwList_len]; omega
          have hVt := ((hwList_spec q.length hm_lt).2 q rfl).1 hOy
          dsimp only [simO]
          rw [hv_hon_slot q.length hmQ, hVt, Bool.or_true]
        · intro hOn
          have hm_lt : q.length < wList.length := by rw [hwList_len]; omega
          have hVg := ((hwList_spec q.length hm_lt).2 q rfl).2 hOn
            ((g'.drop (mu + q.length * slot)).take (cw * (q.length + 1) ^ kw))
            (List.length_take_le _ _)
          have hVv := ((hwList_spec q.length hm_lt).2 q rfl).2 hOn
            ((v_hon.drop (q.length * slot)).take (cw * (q.length + 1) ^ kw))
            (List.length_take_le _ _)
          dsimp only [simO]
          rw [hVg, hVv]
          rfl
      · constructor
        · intro hOy; exact hOy
        · intro hOn
          cases hOy : O_yes q with
          | false => rfl
          | true => exact False.elim (hDisj q ⟨hOy, hOn⟩)
    have hAgreeO : ∀ q : Word, q.length ≤ Q → O_ext q = simO q := fun q hq => by
      simp [O_ext, hq]
    have hEq_eval : OracleCircuit.evaluate simO Cn (x ++ g'.take mu) =
        OracleCircuit.evaluate O_ext Cn (x ++ g'.take mu) := by
      suffices h : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
          (∀ gt ∈ gs, ∀ us, gt = .oracle us → us.length ≤ Q) →
          OracleCircuit.evalGates simO (x ++ g'.take mu) gs acc =
            OracleCircuit.evalGates O_ext (x ++ g'.take mu) gs acc by
        simp only [OracleCircuit.evaluate, h Cn.gates [] hCn_Q]
      intro gs
      induction gs with
      | nil => intro acc _; rfl
      | cons gt tl ih =>
          intro acc hgs
          have hev_gt : gt.eval simO (x ++ g'.take mu) acc =
              gt.eval O_ext (x ++ g'.take mu) acc := by
            cases gt with
            | falsum | verum | input _ | neg _ | conj _ _ => rfl
            | oracle us =>
                have hmQ := hgs _ List.mem_cons_self us rfl
                exact (hAgreeO (us.map (OracleCircuit.lookup acc)) (by simp [hmQ])).symm
          simp only [OracleCircuit.evalGates, hev_gt]
          exact ih _ fun g hg => hgs g (List.mem_cons_of_mem _ hg)
    rw [hev_sim x g' v_hon hx hg' hv_hon_len, hEq_eval]
    have hu'_len : (g'.take mu).length = mu := List.length_take_of_le (by omega)
    exact (hCn_corr O_ext hPV x hx).2 hLf _ hu'_len

/-- `TR26-250` Circuit Equivalence (`InCircuitO2P ↔ InCircuitONP_prONP`, `100%` `[propext, Quot.sound]`). -/
theorem inCircuitO2P_iff_inCircuitONP_prONP (L : Word → Bool) :
    InCircuitO2P L ↔ InCircuitONP_prONP L :=
  ⟨inCircuitO2P_implies_inCircuitONP_prONP, inCircuitONP_prONP_implies_inCircuitO2P⟩

/-- **`J12a` Inclusion Lattice** (`TR26-250` + `TR26-328`, `100%` `[propext, Quot.sound]`):
establishes the full input-oblivious second-level PH lattice linking `ONP`, `OMA`, `OM`, `OM_OGTD`,
`OMIN`, `O_2^P`, `S_2^P`, `P^{prOMA}`, `ZPP^{ONP}`, and both relational and circuit-bounded `O_2^P ↔ ONP^{prONP}`. -/
theorem om_inclusion_lattice (L : Word → Bool) :
    (InPolyONP L → InPolyOM L) ∧
    (InPolyONP L → InPolyOMA L) ∧
    (InPolyONP L → InPolyNP L) ∧
    (InPolyOM_OGTD L → InPolyOM L) ∧
    (InPolyOM_OGTD L → InPolyOMA L) ∧
    (InPolyOM L → InPolyOMIN L) ∧
    (InPolyOM L → InPolyO2P L) ∧
    (InPolyOM L → InPolyS2P L) ∧
    (InPolyOM L → InPolyP_prOMA L) ∧
    (InPolyOM L → InPolyZPP_ONP L) ∧
    (InPolyOMIN L → InPolyS2P L) ∧
    (InPolyOMA L → InPolyP_prOMA L) ∧
    (InPolyO2P L → InPolyS2P L) ∧
    (InPolyO2P L ↔ InPolyONP_prONP L) ∧
    (InCircuitO2P L ↔ InCircuitONP_prONP L) :=
  ⟨inPolyONP_implies_inPolyOM,
   inPolyONP_implies_inPolyOMA,
   inPolyONP_implies_inPolyNP,
   inPolyOM_OGTD_implies_inPolyOM,
   inPolyOM_OGTD_implies_inPolyOMA,
   inPolyOM_implies_inPolyOMIN,
   inPolyOM_implies_inPolyO2P,
   inPolyOM_implies_inPolyS2P,
   inPolyOM_implies_inPolyP_prOMA,
   inPolyOM_implies_inPolyZPP_ONP,
   inPolyOMIN_implies_inPolyS2P,
   inPolyOMA_implies_inPolyP_prOMA,
   inPolyO2P_implies_inPolyS2P,
   inPolyO2P_iff_inPolyONP_prONP L,
   inCircuitO2P_iff_inCircuitONP_prONP L⟩

end ObliviousSecondLevelLattice

/-! ## Section 4 (`J12b`): Ultimate Karp–Lipton Collapse to `OM` & Circuit Lower Bounds

Mechanizes Hirsch–Volkovich (`ECCC TR26-328`) on top of `ObliviousSymmetricKannan` (`F9`) and
`SanthanamMA1LowerBound` (`F10`), strengthening the Karp–Lipton collapse all the way from `O_2^p`
down into `OM ⊆ OMIN ∩ P^{prOMA} ∩ ZPP^{ONP}` (`100%` `[propext, Quot.sound]` for the constructive
collapse and finite-window dichotomy). -/

section UltimateKarpLiptonSection4
attribute [local irreducible] emitWExpr compileWExprPure emitWExprList tableMuxExpr evalTableMuxCircuit pickBitAt pickIdxExprs emitUnivStep emitUnivLoop outLtGExpr universalEvalCircuit universalEvalSliceCircuit emitCountRow emitCountLoop emitCountThreshold composeHardwireLoop composeHardwireCircuit satBodyCellExprs satEmitCell satRowLoop satDPLoop satAllMLoop satWordVerifierCircuit emitSubCircuit restrictNextStateExprs restrictCtrlExprs restrictBufNextExpr restrictLenNextExpr restrictStepCirc restrictLoopCirc muxWExpr emitMuxList restrictActWiresCirc restrictGatedLoopCirc restrictWordSliceCirc evalWidthLoopCirc satSelfReduceBranchCirc satSelfReduceStepCirc satSelfReduceLoopCirc satSelfReduceONPCircuit initPureGates emitCircuitList compileOneGate compileGateList

private theorem sliceEval_append_pad (S l : Nat) (w pad y : Word)
    (hw : w.length = (l + 1) * KannanTheorem.synthWitnessLen S) :
    sliceEval S l (w ++ pad) y = sliceEval S l w y := by
  let W := KannanTheorem.synthWitnessLen S
  have hfit : l * W + W ≤ w.length := by rw [hw, ← Nat.succ_mul]
  have hdrop : (w ++ pad).drop (l * W) = w.drop (l * W) ++ pad :=
    List.drop_append_of_le_length (by omega)
  have htake : ((w ++ pad).drop (l * W)).take W = (w.drop (l * W)).take W := by
    rw [hdrop, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  dsimp only [sliceEval]
  change evalPure (KannanTheorem.witnessToCircuit l S (((w ++ pad).drop (l * W)).take W)) (y.take l) =
    evalPure (KannanTheorem.witnessToCircuit l S ((w.drop (l * W)).take W)) (y.take l)
  rw [htake]

private theorem sliceEval_append_pad_of_le {n l : Nat} (S : Nat) (w pad y : Word)
    (hl : l ≤ n) (hw : w.length = (n + 1) * KannanTheorem.synthWitnessLen S) :
    sliceEval S l (w ++ pad) y = sliceEval S l w y := by
  let W := KannanTheorem.synthWitnessLen S
  have hmul : (l + 1) * W ≤ (n + 1) * W := Nat.mul_le_mul_right W (Nat.succ_le_succ hl)
  have hfit : l * W + W ≤ w.length := by rw [hw]; rw [Nat.succ_mul] at hmul; exact hmul
  have hdrop : (w ++ pad).drop (l * W) = w.drop (l * W) ++ pad :=
    List.drop_append_of_le_length (by omega)
  have htake : ((w ++ pad).drop (l * W)).take W = (w.drop (l * W)).take W := by
    rw [hdrop, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  dsimp only [sliceEval]
  change evalPure (KannanTheorem.witnessToCircuit l S (((w ++ pad).drop (l * W)).take W)) (y.take l) =
    evalPure (KannanTheorem.witnessToCircuit l S ((w.drop (l * W)).take W)) (y.take l)
  rw [htake]

/-- `TR26-328` Base Collapse (`100%` `[propext, Quot.sound]`): under `InPPoly SATCertificate.satWord`,
`SAT` collapses all the way into oblivious `NP` (`InPolyONP`), hence into `InPolyOM`. -/
theorem satWord_inPolyONP_of_inPPoly (h_sat : InPPoly SATCertificate.satWord) :
    InPolyONP SATCertificate.satWord := by
  obtain ⟨c_s, k_s, hC⟩ := h_sat
  let S_fn : Nat → Nat := fun n => (c_s + 1) * (n + 1) ^ k_s
  let cw := 9 * (c_s + 2) ^ 2
  let kw := 2 * k_s + 1
  have hS_pos : ∀ n, 0 < S_fn n := fun n =>
    Nat.mul_pos (Nat.succ_pos c_s) (Nat.pow_pos (Nat.succ_pos n))
  have hS_le : ∀ n, S_fn n ≤ (c_s + 1) * (n + 1) ^ k_s := fun _ => Nat.le_refl _
  obtain ⟨cf, kf, hCirc⟩ := satSelfReduceONPRel_hasPolyCircuits2 S_fn (c_s + 1) k_s hS_pos hS_le cw kw
  refine ⟨satSelfReduceONPRel S_fn, cw, kw, cf, kf, hCirc, fun n => ?_⟩
  let S := S_fn n
  have h1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hCl : ∀ l ≤ n, ∃ C : OracleCircuit.Circuit,
      C.WellFormed ∧ C.varCount = l ∧ (OracleCircuit.encode C).length ≤ S ∧
      ∀ y : Word, y.length = l → evalPure C y = SATCertificate.satWord y := by
    intro l hl
    obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hC l
    have hup : c_s * (l + 1) ^ k_s ≤ S :=
      Nat.mul_le_mul (Nat.le_succ c_s) (Nat.pow_le_pow_left (Nat.succ_le_succ hl) k_s)
    exact ⟨C, hCwf, hCvc, Nat.le_trans hClen hup, hCev⟩
  obtain ⟨w₀, hw₀_len, hw₀_ok⟩ := exists_satSelfReduceONPWitness n S hCl
  have hw₀_ub : w₀.length ≤ cw * (n + 1) ^ kw := by
    have hS1 : S + 1 ≤ (c_s + 2) * (n + 1) ^ k_s := by
      have h1k : 1 ≤ (n + 1) ^ k_s := Nat.pow_pos h1
      calc S + 1 = (c_s + 1) * (n + 1) ^ k_s + 1 := rfl
        _ ≤ (c_s + 1) * (n + 1) ^ k_s + (n + 1) ^ k_s := Nat.add_le_add_left h1k _
        _ = (c_s + 2) * (n + 1) ^ k_s := by rw [← Nat.succ_mul]
    have hW_le : KannanTheorem.synthWitnessLen S ≤ 9 * (c_s + 2) ^ 2 * (n + 1) ^ (2 * k_s) := by
      have hp := Nat.pow_le_pow_left hS1 2
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) k_s 2, Nat.mul_comm k_s 2] at hp
      have hm := Nat.mul_le_mul_left 9 hp
      rw [← Nat.mul_assoc 9 ((c_s + 2) ^ 2) ((n + 1) ^ (2 * k_s))] at hm
      exact Nat.le_trans (synthWitnessLen_le S) hm
    have hmul := Nat.mul_le_mul_left (n + 1) hW_le
    have hexp : (n + 1) * (9 * (c_s + 2) ^ 2 * (n + 1) ^ (2 * k_s)) = cw * (n + 1) ^ kw := by
      have hpow : (n + 1) * (n + 1) ^ (2 * k_s) = (n + 1) ^ (2 * k_s + 1) := by
        rw [Nat.pow_succ]; exact Nat.mul_comm _ _
      calc (n + 1) * (9 * (c_s + 2) ^ 2 * (n + 1) ^ (2 * k_s))
          = 9 * (c_s + 2) ^ 2 * ((n + 1) * (n + 1) ^ (2 * k_s)) := by ac_rfl
        _ = cw * (n + 1) ^ kw := by rw [hpow]
    rw [hw₀_len]
    exact Nat.le_trans hmul (Nat.le_of_eq hexp)
  let w := w₀ ++ List.replicate (cw * (n + 1) ^ kw - w₀.length) false
  have hw_len : w.length = cw * (n + 1) ^ kw := by
    simp only [w, List.length_append, List.length_replicate]; omega
  refine ⟨w, hw_len, fun x hx => ⟨fun hSt => ?_, fun hSf w' _ => ?_⟩⟩
  · have hOr' : ∀ l ≤ n, ∀ y : Word, y.length = l → sliceEval S l w y = SATCertificate.satWord y := by
      intro l hl y hy
      dsimp only [w]
      rw [sliceEval_append_pad_of_le S w₀ _ y hl hw₀_len]
      exact hw₀_ok l hl y hy
    rw [satSelfReduceONPRel_complete S_fn n w hOr' x hx, hSt]
  · cases hev : satSelfReduceONPRel S_fn x w' with
    | false => rfl
    | true =>
        have hSt := satSelfReduceONPRel_sound S_fn x w' hev
        rw [hSt] at hSf
        exact Bool.noConfusion hSf

/-- Under `InPPoly SATCertificate.satWord`, `SATCertificate.satWord ∈ InPolyOM`
(`100%` `[propext, Quot.sound]`). -/
theorem satWord_inPolyOM_of_inPPoly (h_sat : InPPoly SATCertificate.satWord) :
    InPolyOM SATCertificate.satWord :=
  inPolyONP_implies_inPolyOM (satWord_inPolyONP_of_inPPoly h_sat)

/-! ### Pure `OracleCircuit` → `SATCertificate.BGate` DAG & Fixed-Layout Formula Compiler -/

private def mapGateToBGate (M : Nat) : OracleCircuit.Gate → SATCertificate.BGate
  | .falsum => (0, 0, 0)
  | .verum => (1, 0, 0)
  | .input k => (3, k, k)
  | .neg i => (2, M + i, 0)
  | .conj i j => (3, M + i, M + j)
  | .oracle _ => (0, 0, 0)

private def mapGatesToBGates (M : Nat) (gs : List OracleCircuit.Gate) :
    List SATCertificate.BGate :=
  (gs.map (mapGateToBGate M)).reverse

private theorem mapGatesToBGates_length (M : Nat) (gs : List OracleCircuit.Gate) :
    (mapGatesToBGates M gs).length = gs.length := by
  simp [mapGatesToBGates]

private theorem mapGatesToBGates_wf {M : Nat} :
    ∀ gs : List OracleCircuit.Gate, PureGatesWF M gs →
      SATCertificate.wfDAG M (mapGatesToBGates M gs) := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _; trivial
  | append_singleton init gt ih =>
      intro hwf
      have hwf_init : PureGatesWF M init := fun ⟨i, hi⟩ => by
        have hv := hwf ⟨i, by simp; omega⟩
        simpa only [List.getElem_append_left hi] using hv
      have hwf_gt := (hwf ⟨init.length, by simp⟩).1
      have hno_gt := (hwf ⟨init.length, by simp⟩).2
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton] at hwf_gt hno_gt
      have hcons : mapGatesToBGates M (init ++ [gt]) =
          mapGateToBGate M gt :: mapGatesToBGates M init := by
        simp [mapGatesToBGates]
      rw [hcons]
      refine ⟨ih hwf_init, ?_⟩
      rw [mapGatesToBGates_length]
      cases gt with
      | falsum | verum => trivial
      | input k =>
          simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hwf_gt
          simp only [SATCertificate.wfGate, mapGateToBGate]
          exact ⟨by omega, by omega⟩
      | neg i =>
          simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hwf_gt
          simp only [SATCertificate.wfGate, mapGateToBGate]
          omega
      | conj i j =>
          simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hwf_gt
          simp only [SATCertificate.wfGate, mapGateToBGate]
          exact ⟨by omega, by omega⟩
      | oracle us => exact False.elim (hno_gt us rfl)

private theorem wireVal_append_eq {a b : Word} {i : Nat} (_hi : i < b.length) :
    SATCertificate.wireVal (a ++ b) (a.length + i) = OracleCircuit.lookup b i := by
  simp only [SATCertificate.wireVal, OracleCircuit.lookup,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

private theorem evalDAG_mapGatesToBGates {M : Nat} (w : Word) (hw : w.length = M) :
    ∀ gs : List OracleCircuit.Gate, PureGatesWF M gs →
      SATCertificate.evalDAG w (mapGatesToBGates M gs) =
        w ++ OracleCircuit.evalGates emptyOracle w gs [] := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => intro _; simp [mapGatesToBGates, SATCertificate.evalDAG, OracleCircuit.evalGates]
  | append_singleton init gt ih =>
      intro hwf
      have hwf_init : PureGatesWF M init := fun ⟨i, hi⟩ => by
        have hv := hwf ⟨i, by simp; omega⟩
        simpa only [List.getElem_append_left hi] using hv
      have hwf_gt := (hwf ⟨init.length, by simp⟩).1
      have hno_gt := (hwf ⟨init.length, by simp⟩).2
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_singleton] at hwf_gt hno_gt
      have hcons : mapGatesToBGates M (init ++ [gt]) =
          mapGateToBGate M gt :: mapGatesToBGates M init := by
        simp [mapGatesToBGates]
      rw [hcons, SATCertificate.evalDAG, OracleCircuit.evalGates_append,
        ih hwf_init, List.append_assoc]
      dsimp only [OracleCircuit.evalGates]
      congr 1
      have hprev_len : (OracleCircuit.evalGates emptyOracle w init []).length = init.length := by
        simpa [List.length_nil] using evalGates_pure_length w init []
      cases gt with
      | falsum | verum => rfl
      | input k =>
          simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hwf_gt
          have hk : k < w.length := hw ▸ hwf_gt
          simp only [SATCertificate.evalGate, mapGateToBGate, OracleCircuit.Gate.eval,
            SATCertificate.wireVal, OracleCircuit.lookup, List.getElem?_append_left hk, Bool.and_self]
      | neg i =>
          simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hwf_gt
          have hi : i < (OracleCircuit.evalGates emptyOracle w init []).length := by omega
          simp only [SATCertificate.evalGate, mapGateToBGate, OracleCircuit.Gate.eval]
          rw [← hw, wireVal_append_eq hi]
      | conj i j =>
          simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hwf_gt
          have hi : i < (OracleCircuit.evalGates emptyOracle w init []).length := by omega
          have hj : j < (OracleCircuit.evalGates emptyOracle w init []).length := by omega
          simp only [SATCertificate.evalGate, mapGateToBGate, OracleCircuit.Gate.eval]
          rw [← hw, wireVal_append_eq hi, wireVal_append_eq hj]
      | oracle us => exact False.elim (hno_gt us rfl)

private def wConjFormula {K : Nat} : List (FiniteSearch.Formula K) → FiniteSearch.Formula K
  | [] => .neg .falsum
  | f :: fs => .conj f (wConjFormula fs)

private theorem eval_wConjFormula {K : Nat} (σ : FiniteSearch.Assignment K) :
    ∀ fs : List (FiniteSearch.Formula K),
      (wConjFormula fs).eval σ = true ↔ ∀ f ∈ fs, f.eval σ = true
  | [] => by simp [wConjFormula, FiniteSearch.Formula.eval]
  | f :: fs => by
      simp only [wConjFormula, FiniteSearch.Formula.eval, Bool.and_eq_true,
        eval_wConjFormula σ fs, List.mem_cons]
      constructor
      · rintro ⟨hf, htl⟩ g (rfl | hg)
        · exact hf
        · exact htl g hg
      · intro h
        exact ⟨h f (Or.inl rfl), fun g hg => h g (Or.inr hg)⟩

private def bitEqFormula {N : Nat} (v vTrue vFalse : FiniteSearch.Formula N) (b : Bool) :
    FiniteSearch.Formula N :=
  if b then .conj (SATCertificate.formulaIff v vTrue) (.neg (SATCertificate.formulaIff v vFalse))
  else .conj (SATCertificate.formulaIff v vFalse) (.neg (SATCertificate.formulaIff v vTrue))

private theorem eval_bitEqFormula {N : Nat} {v vTrue vFalse : FiniteSearch.Formula N}
    {σ : FiniteSearch.Assignment N} (ht : vTrue.eval σ = true) (hf : vFalse.eval σ = false)
    (b : Bool) :
    (bitEqFormula v vTrue vFalse b).eval σ = true ↔ v.eval σ = b := by
  cases b
  · simp only [bitEqFormula, Bool.false_eq_true, ↓reduceIte, FiniteSearch.Formula.eval,
      Bool.and_eq_true, SATCertificate.eval_formulaIff, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq, ht, hf]
    constructor
    · exact fun h => h.1
    · intro hv; exact ⟨hv, by simp [hv]⟩
  · simp only [bitEqFormula, ↓reduceIte, FiniteSearch.Formula.eval,
      Bool.and_eq_true, SATCertificate.eval_formulaIff, Bool.not_eq_true', beq_eq_false_iff_ne,
      beq_iff_eq, ht, hf]
    constructor
    · exact fun h => h.1
    · intro hv; exact ⟨hv, by simp [hv]⟩

private theorem encodeBody_bitEqFormula_length {N : Nat} (v vTrue vFalse : FiniteSearch.Formula N) :
    (SATCertificate.encodeBody (bitEqFormula v vTrue vFalse true)).length =
      (SATCertificate.encodeBody (bitEqFormula v vTrue vFalse false)).length := by
  simp only [bitEqFormula, ↓reduceIte, Bool.false_eq_true, SATCertificate.encodeBody,
    SATCertificate.formulaIff, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem encodeBody_wConjFormula_eq {K : Nat} :
    ∀ fs : List (FiniteSearch.Formula K),
      SATCertificate.encodeBody (wConjFormula fs) =
        (fs.flatMap fun f => [true, false] ++ SATCertificate.encodeBody f) ++
          [false, true, false, false]
  | [] => rfl
  | f :: fs => by
      simp only [wConjFormula, SATCertificate.encodeBody, List.flatMap_cons, List.append_assoc,
        encodeBody_wConjFormula_eq fs]

private def muxBitWireExpr (wireIdx : Nat) (bTrue bFalse : Bool) : WExpr :=
  if bTrue == bFalse then .const bTrue
  else if bTrue then .wire wireIdx
  else .neg (.wire wireIdx)

private theorem muxBitWireExpr_spec {n B : Nat} (wireIdx : Nat) (bTrue bFalse : Bool)
    (hw : wireIdx < B) :
    (muxBitWireExpr wireIdx bTrue bFalse).wf n B ∧
    (muxBitWireExpr wireIdx bTrue bFalse).cost ≤ 1 ∧
    ∀ z vals : Word,
      (muxBitWireExpr wireIdx bTrue bFalse).eval z vals =
        if OracleCircuit.lookup vals wireIdx then bTrue else bFalse := by
  cases bTrue <;> cases bFalse
  · simp [muxBitWireExpr, WExpr.wf, WExpr.cost, WExpr.eval]
  · refine ⟨by simp [muxBitWireExpr, WExpr.wf, hw], by simp [muxBitWireExpr, WExpr.cost], fun z vals => ?_⟩
    change WExpr.eval z vals (WExpr.neg (WExpr.wire wireIdx)) = _
    dsimp only [WExpr.eval]; cases OracleCircuit.lookup vals wireIdx <;> rfl
  · refine ⟨by simp [muxBitWireExpr, WExpr.wf, hw], by simp [muxBitWireExpr, WExpr.cost], fun z vals => ?_⟩
    change WExpr.eval z vals (WExpr.wire wireIdx) = _
    dsimp only [WExpr.eval]; cases OracleCircuit.lookup vals wireIdx <;> rfl
  · simp [muxBitWireExpr, WExpr.wf, WExpr.cost, WExpr.eval]

private def muxChunkExprs (wireIdx : Nat) (wTrue wFalse : Word) : List WExpr :=
  (List.range wTrue.length).map fun j =>
    muxBitWireExpr wireIdx (OracleCircuit.lookup wTrue j) (OracleCircuit.lookup wFalse j)

private theorem muxChunkExprs_spec {n B : Nat} (wireIdx : Nat) (wTrue wFalse : Word)
    (hw : wireIdx < B) (hlen : wTrue.length = wFalse.length) :
    (muxChunkExprs wireIdx wTrue wFalse).length = wTrue.length ∧
    (∀ e ∈ muxChunkExprs wireIdx wTrue wFalse, e.wf n B ∧ e.cost ≤ 1) ∧
    ∀ z vals : Word,
      (muxChunkExprs wireIdx wTrue wFalse).map (·.eval z vals) =
        if OracleCircuit.lookup vals wireIdx then wTrue else wFalse := by
  refine ⟨by simp [muxChunkExprs], fun e he => ?_, fun z vals => ?_⟩
  · simp only [muxChunkExprs, List.mem_map, List.mem_range] at he
    rcases he with ⟨j, _, rfl⟩
    exact ⟨(muxBitWireExpr_spec (n := n) (B := B) wireIdx _ _ hw).1,
      (muxBitWireExpr_spec (n := n) (B := B) wireIdx _ _ hw).2.1⟩
  · cases hb : OracleCircuit.lookup vals wireIdx
    · refine List.ext_getElem (by simp [muxChunkExprs, hlen]) fun j hj1 hj2 => ?_
      have hj_lt : j < wTrue.length := by simp [muxChunkExprs] at hj1; exact hj1
      simp only [muxChunkExprs, List.getElem_map, List.getElem_range]
      rw [(muxBitWireExpr_spec (n := n) (B := B) wireIdx _ _ hw).2.2 z vals, hb]
      simp [OracleCircuit.lookup, List.getElem?_eq_getElem (hlen ▸ hj_lt)]
    · refine List.ext_getElem (by simp [muxChunkExprs]) fun j hj1 hj2 => ?_
      have hj_lt : j < wTrue.length := by simp [muxChunkExprs] at hj1; exact hj1
      simp only [muxChunkExprs, List.getElem_map, List.getElem_range]
      rw [(muxBitWireExpr_spec (n := n) (B := B) wireIdx _ _ hw).2.2 z vals, hb]
      simp [OracleCircuit.lookup, List.getElem?_eq_getElem hj_lt]

private def muxFlatExprs (inWires : List Nat) (chunks : List (Word × Word)) : List WExpr :=
  (List.range chunks.length).flatMap fun r =>
    let p := chunks[r]!
    muxChunkExprs ((inWires[r]?).getD 0) p.1 p.2

private theorem muxFlatExprs_spec {n B : Nat} (inWires : List Nat) (chunks : List (Word × Word))
    (hin : ∀ w ∈ inWires, w < B)
    (hc_len : chunks.length ≤ inWires.length)
    (hp_len : ∀ p ∈ chunks, p.1.length = p.2.length) :
    (∀ e ∈ muxFlatExprs inWires chunks, e.wf n B ∧ e.cost ≤ 1) ∧
    (muxFlatExprs inWires chunks).length = (chunks.map (fun p => p.1.length)).sum ∧
    ∀ z vals : Word,
      (muxFlatExprs inWires chunks).map (·.eval z vals) =
        (List.range chunks.length).flatMap fun r =>
          let p := chunks[r]!
          if OracleCircuit.lookup vals ((inWires[r]?).getD 0) then p.1 else p.2 := by
  have hr_wf : ∀ r (hr : r < chunks.length),
      (inWires[r]?).getD 0 < B ∧ (chunks[r]!).1.length = (chunks[r]!).2.length := fun r hr => by
    have hri : r < inWires.length := Nat.lt_of_lt_of_le hr hc_len
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_eq_getElem hri, Option.getD_some]; exact hin _ (List.getElem_mem hri)
    · have hget : chunks[r]! = chunks[r] := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
      rw [hget]
      exact hp_len _ (List.getElem_mem hr)
  refine ⟨fun e he => ?_, ?_, fun z vals => ?_⟩
  · simp only [muxFlatExprs, List.mem_flatMap, List.mem_range] at he
    rcases he with ⟨r, hr, hec⟩
    exact (muxChunkExprs_spec (n := n) (B := B) _ _ _ (hr_wf r hr).1 (hr_wf r hr).2).2.1 e hec
  · dsimp only [muxFlatExprs]
    have hflat : ∀ k (hk : k ≤ chunks.length),
        ((List.range k).flatMap fun r =>
          muxChunkExprs ((inWires[r]?).getD 0) (chunks[r]!).1 (chunks[r]!).2).length =
          ((chunks.take k).map (fun p => p.1.length)).sum := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            ih (Nat.le_of_lt hk), List.take_add_one, List.getElem?_eq_getElem hk,
            Option.toList_some, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton]
          congr 1
          have hget : chunks[k]! = chunks[k] := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
          rw [(muxChunkExprs_spec (n := n) (B := B) _ _ _ (hr_wf k hk).1 (hr_wf k hk).2).1, hget]
    simpa only [List.take_length] using hflat chunks.length (Nat.le_refl _)
  · have hmap : ∀ k (hk : k ≤ chunks.length),
        ((List.range k).flatMap fun r =>
          muxChunkExprs ((inWires[r]?).getD 0) (chunks[r]!).1 (chunks[r]!).2).map (·.eval z vals) =
          (List.range k).flatMap fun r =>
            if OracleCircuit.lookup vals ((inWires[r]?).getD 0) then (chunks[r]!).1 else (chunks[r]!).2 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
          intro hk
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.map_append,
            ih (Nat.le_of_lt hk), List.flatMap_append, List.flatMap_singleton]
          congr 1
          exact (muxChunkExprs_spec (n := n) (B := B) _ _ _ (hr_wf k hk).1 (hr_wf k hk).2).2.2 z vals
    exact hmap chunks.length (Nat.le_refl _)

attribute [local irreducible] muxBitWireExpr muxChunkExprs muxFlatExprs

/-- **Circuit-NP Collapse (`100%` `[propext, Quot.sound]`):** Any `NP` language whose verifier has
pure polynomial-size `OracleCircuit` realization (`HasPolyCircuits₂`) collapses into `InPolyONP`
(and hence `InPolyOM`) whenever `SATCertificate.satWord ∈ P/poly`. -/
private def isValidCircuit2 (V : Word → Word → Bool) (cw kw cf kf n : Nat)
    (C : OracleCircuit.Circuit) : Bool :=
  let mw := cw * (n + 1) ^ kw
  decide ((OracleCircuit.encode C).length ≤ cf * (n + 1) ^ kf) &&
  decide C.WellFormed &&
  decide (C.varCount = n + mw) &&
  (wordsOfLen n).all fun x => (wordsOfLen mw).all fun w => evalPure C (x ++ w) == V x w

private def canonCircuit2 (V : Word → Word → Bool) (cw kw cf kf n : Nat) :
    OracleCircuit.Circuit :=
  ((wordsUpToLen (cf * (n + 1) ^ kf)).findSome? fun enc =>
    match OracleCircuit.parse enc with
    | none => none
    | some C => if isValidCircuit2 V cw kw cf kf n C then some C else none).getD
      (constBoolCircuit (n + cw * (n + 1) ^ kw) false)

private theorem canonCircuit2_spec {V : Word → Word → Bool} {cw kw cf kf n : Nat}
    (hV : HasPolyCircuits₂ V cw kw cf kf) :
    let Cp := KannanTheorem.stripOracleCircuit (canonCircuit2 V cw kw cf kf n)
    (OracleCircuit.encode Cp).length ≤ cf * (n + 1) ^ kf ∧
    Cp.WellFormed ∧ Cp.varCount = n + cw * (n + 1) ^ kw ∧
    (∀ gt ∈ Cp.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us) ∧
    ∀ x w : Word, x.length = n → w.length = cw * (n + 1) ^ kw → evalPure Cp (x ++ w) = V x w := by
  let mw := cw * (n + 1) ^ kw
  obtain ⟨C₀, hC₀_len, hC₀_wf, hC₀_vc, hC₀_ev⟩ := hV n mw (Nat.le_refl _)
  have hvalid0 : isValidCircuit2 V cw kw cf kf n C₀ = true := by
    simp only [isValidCircuit2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      SanthanamMA1LowerBound.mem_wordsOfLen_iff, beq_iff_eq]
    exact ⟨⟨⟨hC₀_len, hC₀_wf⟩, hC₀_vc⟩, fun x hx w hw => hC₀_ev x w hx hw⟩
  have hmem0 : OracleCircuit.encode C₀ ∈ wordsUpToLen (cf * (n + 1) ^ kf) :=
    (mem_wordsUpToLen_iff _ _).mpr hC₀_len
  let p : Word → Option OracleCircuit.Circuit := fun enc =>
    match OracleCircuit.parse enc with
    | none => none
    | some C => if isValidCircuit2 V cw kw cf kf n C then some C else none
  have hne : (wordsUpToLen (cf * (n + 1) ^ kf)).findSome? p ≠ none := by
    intro hnone
    have hnone_mem := (List.findSome?_eq_none_iff.mp hnone) _ hmem0
    simp only [p, OracleCircuit.parse_encode C₀ hC₀_wf, hvalid0, ↓reduceIte] at hnone_mem
    cases hnone_mem
  have hSome : ∃ C, (wordsUpToLen (cf * (n + 1) ^ kf)).findSome? p = some C := by
    cases hf : (wordsUpToLen (cf * (n + 1) ^ kf)).findSome? p with
    | none => exact False.elim (hne hf)
    | some C => exact ⟨C, rfl⟩
  rcases hSome with ⟨C, hfind⟩
  have hgetD : canonCircuit2 V cw kw cf kf n = C := by
    dsimp only [canonCircuit2]; change ((wordsUpToLen _).findSome? p).getD _ = C; rw [hfind]; rfl
  rcases List.findSome?_eq_some_iff.mp hfind with ⟨_, enc, _, _, hpend, _⟩
  have hvalid : isValidCircuit2 V cw kw cf kf n C = true := by
    dsimp only [p] at hpend
    cases hp : OracleCircuit.parse enc with
    | none => simp [hp] at hpend
    | some C' =>
        simp only [hp] at hpend
        split_ifs at hpend with hv
        cases hpend; exact hv
  simp only [isValidCircuit2, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    SanthanamMA1LowerBound.mem_wordsOfLen_iff, beq_iff_eq] at hvalid
  rcases hvalid with ⟨⟨⟨hlen, hwf⟩, hvc⟩, hev⟩
  rw [hgetD]
  exact ⟨Nat.le_trans (encode_stripOracleCircuit_length_le C) hlen,
    stripOracleCircuit_wellFormed hwf, hvc, stripOracleCircuit_pure C,
    fun x w hx hw => by
      rw [evalPure_stripOracleCircuit]
      exact hev x hx w hw⟩

attribute [local irreducible] canonCircuit2

private def extractDAGWitness (m : Nat) {K : Nat} (σ : FiniteSearch.Assignment K) : Word :=
  (List.range m).map fun j => if h : j < K then σ ⟨j, h⟩ else false

private theorem extractDAGWitness_length (m : Nat) {K : Nat} (σ : FiniteSearch.Assignment K) :
    (extractDAGWitness m σ).length = m := by
  simp [extractDAGWitness]

private theorem eval_wireVar_dag {N u : Nat} (hu : u < N + 1) (σ : FiniteSearch.Assignment (N + 1)) :
    (SATCertificate.wireVar N u).eval σ = σ ⟨u, hu⟩ := by
  have hm : min u N = u := Nat.min_eq_left (by omega)
  simp [SATCertificate.wireVar, FiniteSearch.Formula.eval, hm]

private theorem eval_gateRhs_dag {N : Nat} {vals : Word} {g : SATCertificate.BGate}
    (σ : FiniteSearch.Assignment (N + 1)) (hbound : vals.length ≤ N)
    (hg : SATCertificate.wfGate vals.length g)
    (hagree : ∀ (i : Nat) (hi : i < vals.length), σ ⟨i, by omega⟩ = SATCertificate.wireVal vals i) :
    (SATCertificate.gateRhs N g).eval σ = SATCertificate.evalGate vals g := by
  rcases g with ⟨op, u, v⟩
  match op with
  | 0 | 1 => simp [SATCertificate.gateRhs, SATCertificate.evalGate, FiniteSearch.Formula.eval]
  | 2 =>
      have hu : u < vals.length := hg
      simp [SATCertificate.gateRhs, SATCertificate.evalGate, FiniteSearch.Formula.eval,
        eval_wireVar_dag (by omega : u < N + 1), hagree u hu]
  | _ + 3 =>
      obtain ⟨hu, hv⟩ : u < vals.length ∧ v < vals.length := hg
      simp [SATCertificate.gateRhs, SATCertificate.evalGate, FiniteSearch.Formula.eval,
        eval_wireVar_dag (by omega : u < N + 1),
        eval_wireVar_dag (by omega : v < N + 1), hagree u hu, hagree v hv]

private theorem compileDAGConstraints_spec {N m : Nat} {gs : List SATCertificate.BGate}
    (σ : FiniteSearch.Assignment (N + 1)) (hwf : SATCertificate.wfDAG m gs)
    (hN : m + gs.length ≤ N) :
    (SATCertificate.compileDAGConstraints N m gs).eval σ = true ↔
      ∀ (i : Nat) (hi : i < m + gs.length),
        σ ⟨i, by omega⟩ = SATCertificate.wireVal (SATCertificate.evalDAG (extractDAGWitness m σ) gs) i := by
  let w := extractDAGWitness m σ
  have hw_len : w.length = m := extractDAGWitness_length m σ
  induction gs with
  | nil =>
      simp only [SATCertificate.compileDAGConstraints, FiniteSearch.Formula.eval, Bool.not_false,
        List.length_nil, Nat.add_zero, SATCertificate.evalDAG, true_iff]
      intro i hi
      rw [SATCertificate.wireVal]
      dsimp only [w, extractDAGWitness]
      rw [List.getElem?_eq_getElem (by simp; exact hi), List.getElem_map, List.getElem_range,
        Option.getD_some]
      split_ifs
      · rfl
      · omega
  | cons g gs ih =>
      have hwf' : SATCertificate.wfDAG m gs ∧ SATCertificate.wfGate (m + gs.length) g := hwf
      have hN' : m + gs.length + 1 ≤ N := by simp only [List.length_cons] at hN; exact hN
      have ih' := ih hwf'.1 (by omega)
      simp only [SATCertificate.compileDAGConstraints, FiniteSearch.Formula.eval, Bool.and_eq_true,
        ih', List.length_cons]
      have hlen : (SATCertificate.evalDAG w gs).length = m + gs.length := by
        rw [SATCertificate.evalDAG_length, hw_len]
      constructor
      · rintro ⟨hall, hg⟩ i hi
        by_cases hilt : i < m + gs.length
        · rw [SATCertificate.evalDAG, SATCertificate.wireVal,
            List.getElem?_append_left (by omega : i < (SATCertificate.evalDAG w gs).length)]
          exact hall i hilt
        · have hieq : i = m + gs.length := by omega
          subst hieq
          simp only [SATCertificate.gateConstraint, SATCertificate.eval_formulaIff, beq_iff_eq,
            eval_wireVar_dag (by omega : m + gs.length < N + 1)] at hg
          have hall_w : ∀ (i : Nat) (hi : i < (SATCertificate.evalDAG w gs).length),
              σ ⟨i, by omega⟩ = SATCertificate.wireVal (SATCertificate.evalDAG w gs) i := fun i hi =>
            hall i (hlen ▸ hi)
          have hrhs := eval_gateRhs_dag σ (vals := SATCertificate.evalDAG w gs)
            (by rw [hlen]; omega) (hlen ▸ hwf'.2) hall_w
          rw [SATCertificate.evalDAG, SATCertificate.wireVal,
            List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some, ← hrhs, ← hg]
      · intro hall
        have hall0 : ∀ (i : Nat) (hi : i < m + gs.length),
            σ ⟨i, by omega⟩ = SATCertificate.wireVal (SATCertificate.evalDAG w gs) i := fun i hi => by
          have h := hall i (Nat.lt_succ_of_lt hi)
          rw [SATCertificate.evalDAG, SATCertificate.wireVal,
            List.getElem?_append_left (by rw [hlen]; exact hi)] at h
          exact h
        refine ⟨hall0, ?_⟩
        have hlast := hall (m + gs.length) (Nat.lt_succ_self _)
        rw [SATCertificate.evalDAG, SATCertificate.wireVal,
          List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
          List.getElem?_cons_zero, Option.getD_some] at hlast
        have hall0_w : ∀ (i : Nat) (hi : i < (SATCertificate.evalDAG w gs).length),
            σ ⟨i, by omega⟩ = SATCertificate.wireVal (SATCertificate.evalDAG w gs) i := fun i hi =>
          hall0 i (hlen ▸ hi)
        have hrhs := eval_gateRhs_dag σ (vals := SATCertificate.evalDAG w gs)
          (by rw [hlen]; omega) (hlen ▸ hwf'.2) hall0_w
        simp only [SATCertificate.gateConstraint, SATCertificate.eval_formulaIff, beq_iff_eq,
          eval_wireVar_dag (by omega : m + gs.length < N + 1), hrhs, hlast]
        rfl

private def phiFromCircuit (n : Nat) (Cp : OracleCircuit.Circuit) (x : Word) :
    FiniteSearch.Formula (Cp.varCount + ((0, 0, 0) :: mapGatesToBGates Cp.varCount Cp.gates).length + 1) :=
  let gsTop : List SATCertificate.BGate := (0, 0, 0) :: mapGatesToBGates Cp.varCount Cp.gates
  let N := Cp.varCount + gsTop.length
  let F_V : FiniteSearch.Formula (N + 1) :=
    SATCertificate.compileDAG Cp.varCount gsTop (Cp.varCount + Cp.output)
  let vTrue := SATCertificate.wireVar N N
  let vFalse := SATCertificate.wireVar N (Cp.varCount + (mapGatesToBGates Cp.varCount Cp.gates).length)
  let F_x : FiniteSearch.Formula (N + 1) :=
    wConjFormula ((List.range n).map fun r =>
      bitEqFormula (SATCertificate.wireVar N r) vTrue vFalse (OracleCircuit.lookup x r))
  .conj F_V F_x

private theorem satisfiable_phiFromCircuit_iff {n mw : Nat} {Cp : OracleCircuit.Circuit}
    {x : Word} (hwf : Cp.WellFormed) (hvc : Cp.varCount = n + mw)
    (hpure : ∀ gt ∈ Cp.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us)
    (hx : x.length = n) :
    FiniteSearch.Satisfiable (phiFromCircuit n Cp x) ↔
      ∃ w : Word, w.length = mw ∧ evalPure Cp (x ++ w) = true := by
  let gsV := mapGatesToBGates Cp.varCount Cp.gates
  let gsTop : List SATCertificate.BGate := (0, 0, 0) :: gsV
  let N := Cp.varCount + gsTop.length
  have hgsV_len : gsV.length = Cp.gates.length := mapGatesToBGates_length _ _
  have hgsTop_len : gsTop.length = Cp.gates.length + 1 := by simp [gsTop, hgsV_len]
  have hpureWF : PureGatesWF Cp.varCount Cp.gates := fun ⟨i, hi⟩ =>
    ⟨hwf.2 ⟨i, hi⟩, hpure _ (List.getElem_mem hi)⟩
  have hwf_top : SATCertificate.wfDAG Cp.varCount gsTop := ⟨mapGatesToBGates_wf _ hpureWF, trivial⟩
  have hout_lt : Cp.varCount + Cp.output < N := by
    have := hwf.1; dsimp only [N]; omega
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [phiFromCircuit, FiniteSearch.Formula.eval, Bool.and_eq_true] at hσ
    rcases hσ with ⟨hFV, hFx⟩
    simp only [SATCertificate.compileDAG, FiniteSearch.Formula.eval, Bool.and_eq_true,
      SATCertificate.eval_formulaIff, beq_iff_eq] at hFV
    rw [eval_wireVar_dag (N := Cp.varCount + ((0, 0, 0) :: mapGatesToBGates Cp.varCount Cp.gates).length)
        (u := Cp.varCount + ((0, 0, 0) :: mapGatesToBGates Cp.varCount Cp.gates).length)
        (by dsimp only [N, gsTop, gsV] at *; omega),
      eval_wireVar_dag (N := Cp.varCount + ((0, 0, 0) :: mapGatesToBGates Cp.varCount Cp.gates).length)
        (u := Cp.varCount + Cp.output)
        (by dsimp only [N, gsTop, gsV] at *; omega)] at hFV
    rcases hFV with ⟨⟨hc, hout_eq⟩, htrue⟩
    have hall := (compileDAGConstraints_spec σ hwf_top (Nat.le_refl N)).mp hc
    let z := extractDAGWitness Cp.varCount σ
    have hz_len : z.length = Cp.varCount := extractDAGWitness_length Cp.varCount σ
    have hev_top : SATCertificate.evalDAG z gsTop =
        (z ++ OracleCircuit.evalGates emptyOracle z Cp.gates []) ++ [false] := by
      change SATCertificate.evalDAG z gsV ++ [false] = _
      rw [evalDAG_mapGatesToBGates z hz_len Cp.gates hpureWF]
    have hvf_eval : (SATCertificate.wireVar N (Cp.varCount + gsV.length)).eval σ = false := by
      rw [eval_wireVar_dag (by simp [N, gsTop])]
      have h0 := hall (Cp.varCount + gsV.length) (by simp [gsTop])
      rw [h0, hev_top]
      have hlen_in : (z ++ OracleCircuit.evalGates emptyOracle z Cp.gates []).length =
          Cp.varCount + gsV.length := by
        rw [List.length_append, hz_len, hgsV_len, evalGates_pure_length z Cp.gates [],
          List.length_nil, Nat.zero_add]
      simp only [SATCertificate.wireVal, List.getElem?_append_right (Nat.le_of_eq hlen_in),
        hlen_in, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have hvt_eval : (SATCertificate.wireVar N N).eval σ = true := by
      rw [eval_wireVar_dag (Nat.lt_succ_self N)]; exact htrue
    have hFx_all := (eval_wConjFormula σ _).mp hFx
    have hz_take : z.take n = x := by
      refine List.ext_getElem (by rw [List.length_take, hz_len, hvc, hx]; omega) fun r hr1 hr2 => ?_
      have hrn : r < n := hx ▸ hr2
      have hbit := hFx_all _ (List.mem_map.mpr ⟨r, List.mem_range.mpr hrn, rfl⟩)
      dsimp only [N, gsTop, gsV] at hvt_eval hvf_eval
      have hrb := (eval_bitEqFormula hvt_eval hvf_eval (OracleCircuit.lookup x r)).mp hbit
      rw [eval_wireVar_dag (N := Cp.varCount + ((0, 0, 0) :: mapGatesToBGates Cp.varCount Cp.gates).length)
        (u := r) (by omega)] at hrb
      have h0 := hall r (by simp [gsTop]; omega)
      rw [SATCertificate.evalDAG_prefix z gsTop (hz_len.symm ▸ (by omega : r < Cp.varCount))] at h0
      rw [SATCertificate.wireVal, List.getElem?_eq_getElem (hz_len ▸ (by omega : r < Cp.varCount)),
        Option.getD_some] at h0
      rw [OracleCircuit.lookup, List.getElem?_eq_getElem (hx ▸ hrn), Option.getD_some] at hrb
      rw [List.getElem_take]
      exact h0.symm.trans hrb
    refine ⟨z.drop n, by rw [List.length_drop, hz_len, hvc]; omega, ?_⟩
    rw [← hz_take, List.take_append_drop]
    have h_out := hall (Cp.varCount + Cp.output) hout_lt
    have hev_out_true : SATCertificate.wireVal (SATCertificate.evalDAG z gsTop) (Cp.varCount + Cp.output) = true := by
      rw [← h_out, ← hout_eq, htrue]
    rw [hev_top] at hev_out_true
    have hpre_len : Cp.varCount + Cp.output < (z ++ OracleCircuit.evalGates emptyOracle z Cp.gates []).length := by
      rw [List.length_append, hz_len]
      have hlen_g := evalGates_pure_length z Cp.gates []
      simp only [List.length_nil, Nat.zero_add] at hlen_g
      have := hwf.1
      omega
    simp only [SATCertificate.wireVal, List.getElem?_append_left hpre_len] at hev_out_true
    have hev_eq : OracleCircuit.lookup (z ++ OracleCircuit.evalGates emptyOracle z Cp.gates [])
        (Cp.varCount + Cp.output) = evalPure Cp z := by
      rw [← hz_len]
      have hlen_g := evalGates_pure_length z Cp.gates []
      simp only [List.length_nil, Nat.zero_add] at hlen_g
      exact wireVal_append_eq (a := z) (b := OracleCircuit.evalGates emptyOracle z Cp.gates [])
        (by rw [hlen_g]; exact hwf.1)
    exact hev_eq ▸ hev_out_true
  · rintro ⟨w, hw, hev⟩
    let z := x ++ w
    have hz_len : z.length = Cp.varCount := by simp [z, hx, hw, hvc]
    let σ : FiniteSearch.Assignment (N + 1) := fun i =>
      if i.val < N then SATCertificate.wireVal (SATCertificate.evalDAG z gsTop) i.val else true
    have hz_ext : extractDAGWitness Cp.varCount σ = z := by
      refine List.ext_getElem (by simp [extractDAGWitness, hz_len]) fun r hr1 hr2 => ?_
      have hrC : r < Cp.varCount := hz_len ▸ hr2
      have hrN : r < N := by simp [N, gsTop]; omega
      simp only [extractDAGWitness, σ, List.getElem_map, List.getElem_range,
        Nat.lt_succ_of_lt hrN, hrN, ↓reduceDIte, ↓reduceIte]
      rw [SATCertificate.evalDAG_prefix z gsTop (hz_len.symm ▸ hrC),
        SATCertificate.wireVal, List.getElem?_eq_getElem hr2, Option.getD_some]
    have hσ_N : σ ⟨N, Nat.lt_succ_self N⟩ = true := by simp [σ]
    have hc : (SATCertificate.compileDAGConstraints N Cp.varCount gsTop).eval σ = true :=
      (compileDAGConstraints_spec σ hwf_top (Nat.le_refl N)).mpr fun i hi => by
        rw [hz_ext]
        dsimp only [σ, N]
        simp only [hi, ↓reduceIte]
    have hev_top : SATCertificate.evalDAG z gsTop =
        (z ++ OracleCircuit.evalGates emptyOracle z Cp.gates []) ++ [false] := by
      change SATCertificate.evalDAG z gsV ++ [false] = _
      rw [evalDAG_mapGatesToBGates z hz_len Cp.gates hpureWF]
    have hσ_out : σ ⟨Cp.varCount + Cp.output, by omega⟩ = true := by
      simp only [σ, hout_lt, ↓reduceIte, hev_top]
      have hpre_len : Cp.varCount + Cp.output < (z ++ OracleCircuit.evalGates emptyOracle z Cp.gates []).length := by
        rw [List.length_append, hz_len]
        have hlen_g := evalGates_pure_length z Cp.gates []
        simp only [List.length_nil, Nat.zero_add] at hlen_g
        have := hwf.1; omega
      rw [SATCertificate.wireVal, List.getElem?_append_left hpre_len]
      change OracleCircuit.lookup (z ++ OracleCircuit.evalGates emptyOracle z Cp.gates []) (Cp.varCount + Cp.output) = true
      rw [← hz_len]
      have hlen_g := evalGates_pure_length z Cp.gates []
      simp only [List.length_nil, Nat.zero_add] at hlen_g
      have := wireVal_append_eq (a := z) (b := OracleCircuit.evalGates emptyOracle z Cp.gates [])
        (by rw [hlen_g]; exact hwf.1)
      exact this.trans hev
    have hFV : (SATCertificate.compileDAG Cp.varCount gsTop (Cp.varCount + Cp.output)).eval σ = true := by
      simp only [SATCertificate.compileDAG, FiniteSearch.Formula.eval, Bool.and_eq_true,
        SATCertificate.eval_formulaIff, beq_iff_eq]
      rw [eval_wireVar_dag (N := Cp.varCount + ((0, 0, 0) :: mapGatesToBGates Cp.varCount Cp.gates).length)
          (u := Cp.varCount + ((0, 0, 0) :: mapGatesToBGates Cp.varCount Cp.gates).length)
          (Nat.lt_succ_self _),
        eval_wireVar_dag (N := Cp.varCount + ((0, 0, 0) :: mapGatesToBGates Cp.varCount Cp.gates).length)
          (u := Cp.varCount + Cp.output)
          (by have := hwf.1; simp [mapGatesToBGates_length]; omega)]
      exact ⟨⟨hc, by rw [hσ_N, hσ_out]⟩, hσ_N⟩
    have hvt_eval : (SATCertificate.wireVar N N).eval σ = true := by
      rw [eval_wireVar_dag (Nat.lt_succ_self N)]; exact hσ_N
    have hvf_eval : (SATCertificate.wireVar N (Cp.varCount + gsV.length)).eval σ = false := by
      rw [eval_wireVar_dag (by simp [N, gsTop])]
      have hlt : Cp.varCount + gsV.length < N := by simp [N, gsTop]
      simp only [σ, hlt, ↓reduceIte, hev_top]
      have hlen_in : (z ++ OracleCircuit.evalGates emptyOracle z Cp.gates []).length =
          Cp.varCount + gsV.length := by
        rw [List.length_append, hz_len, hgsV_len, evalGates_pure_length z Cp.gates [],
          List.length_nil, Nat.zero_add]
      simp only [SATCertificate.wireVal, List.getElem?_append_right (Nat.le_of_eq hlen_in),
        hlen_in, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    have hFx : (wConjFormula ((List.range n).map fun r =>
        bitEqFormula (SATCertificate.wireVar N r) (SATCertificate.wireVar N N)
          (SATCertificate.wireVar N (Cp.varCount + gsV.length)) (OracleCircuit.lookup x r))).eval σ = true := by
      refine (eval_wConjFormula σ _).mpr fun f hf => ?_
      rcases List.mem_map.mp hf with ⟨r, hr, rfl⟩
      have hrn := List.mem_range.mp hr
      dsimp only [N, gsTop, gsV] at hvt_eval hvf_eval
      refine (eval_bitEqFormula hvt_eval hvf_eval (OracleCircuit.lookup x r)).mpr ?_
      rw [eval_wireVar_dag (N := Cp.varCount + ((0, 0, 0) :: mapGatesToBGates Cp.varCount Cp.gates).length)
        (u := r) (by omega)]
      have hrN : r < N := by simp [N, gsTop]; omega
      simp only [σ, hrN, ↓reduceIte]
      rw [SATCertificate.evalDAG_prefix z gsTop (hz_len.symm ▸ (by omega : r < Cp.varCount))]
      simp only [SATCertificate.wireVal, OracleCircuit.lookup, z,
        List.getElem?_append_left (hx ▸ hrn)]
    exact ⟨σ, by simp only [phiFromCircuit, FiniteSearch.Formula.eval, Bool.and_eq_true]; exact ⟨hFV, hFx⟩⟩

private def phiPref (_n : Nat) (Cp : OracleCircuit.Circuit) : Word :=
  let gsTop : List SATCertificate.BGate := (0, 0, 0) :: mapGatesToBGates Cp.varCount Cp.gates
  let N := Cp.varCount + gsTop.length
  let F_V := SATCertificate.compileDAG Cp.varCount gsTop (Cp.varCount + Cp.output)
  SATCertificate.unary (N + 1) ++ [true, false] ++ SATCertificate.encodeBody F_V

private def phiChunks (n : Nat) (Cp : OracleCircuit.Circuit) : List (Word × Word) :=
  let gsV := mapGatesToBGates Cp.varCount Cp.gates
  let gsTop : List SATCertificate.BGate := (0, 0, 0) :: gsV
  let N := Cp.varCount + gsTop.length
  let vTrue := SATCertificate.wireVar N N
  let vFalse := SATCertificate.wireVar N (Cp.varCount + gsV.length)
  (List.range n).map fun r =>
    ([true, false] ++ SATCertificate.encodeBody (bitEqFormula (SATCertificate.wireVar N r) vTrue vFalse true),
     [true, false] ++ SATCertificate.encodeBody (bitEqFormula (SATCertificate.wireVar N r) vTrue vFalse false))

private def phiSuf : Word := [false, true, false, false]

private def phiChunksFlat (n : Nat) (Cp : OracleCircuit.Circuit) (x : Word) : Word :=
  let chunks := phiChunks n Cp
  (List.range chunks.length).flatMap fun r =>
    if OracleCircuit.lookup x r then chunks[r]!.1 else chunks[r]!.2

private theorem encodeFormula_phiFromCircuit_eq (n : Nat) (Cp : OracleCircuit.Circuit) (x : Word) :
    SATCertificate.encodeFormula (phiFromCircuit n Cp x) =
      phiPref n Cp ++ phiChunksFlat n Cp x ++ phiSuf := by
  let gsV := mapGatesToBGates Cp.varCount Cp.gates
  let gsTop : List SATCertificate.BGate := (0, 0, 0) :: gsV
  let N := Cp.varCount + gsTop.length
  let vTrue := SATCertificate.wireVar N N
  let vFalse := SATCertificate.wireVar N (Cp.varCount + gsV.length)
  let chunks := phiChunks n Cp
  dsimp only [phiFromCircuit, SATCertificate.encodeFormula, SATCertificate.encodeBody]
  rw [encodeBody_wConjFormula_eq]
  simp only [phiPref, phiSuf, phiChunksFlat, List.append_assoc]
  congr 3
  have hclen : chunks.length = n := by simp [chunks, phiChunks]
  rw [hclen, List.flatMap_map]
  refine congrArg (· ++ [false, true, false, false]) ?_
  have hmap : ∀ k (hk : k ≤ n),
      ((List.range k).flatMap fun r =>
        [true, false] ++ SATCertificate.encodeBody
          (bitEqFormula (SATCertificate.wireVar N r) vTrue vFalse (OracleCircuit.lookup x r))) =
      (List.range k).flatMap fun r =>
        if OracleCircuit.lookup x r then chunks[r]!.1 else chunks[r]!.2 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (Nat.le_of_lt hk),
          List.flatMap_append, List.flatMap_singleton]
        congr 1
        have hget : chunks[k]! =
            ([true, false] ++ SATCertificate.encodeBody (bitEqFormula (SATCertificate.wireVar N k) vTrue vFalse true),
             [true, false] ++ SATCertificate.encodeBody (bitEqFormula (SATCertificate.wireVar N k) vTrue vFalse false)) := by
          have hk' : k < chunks.length := hclen ▸ hk
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
          simp only [chunks, phiChunks, List.getElem_map, List.getElem_range]
          rfl
        rw [hget]
        cases OracleCircuit.lookup x k <;> rfl
  exact hmap n (Nat.le_refl n)

private theorem phiChunks_length_eq (n : Nat) (Cp : OracleCircuit.Circuit) :
    ∀ p ∈ phiChunks n Cp, p.1.length = p.2.length := by
  intro p hp
  simp only [phiChunks, List.mem_map, List.mem_range] at hp
  rcases hp with ⟨r, _, rfl⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  rw [encodeBody_bitEqFormula_length]

private theorem phiChunksFlat_length (n : Nat) (Cp : OracleCircuit.Circuit) (x : Word) :
    (phiChunksFlat n Cp x).length = ((phiChunks n Cp).map (fun p => p.1.length)).sum := by
  let chunks := phiChunks n Cp
  have hk : ∀ k (hk : k ≤ chunks.length),
      ((List.range k).flatMap fun r =>
        if OracleCircuit.lookup x r then chunks[r]!.1 else chunks[r]!.2).length =
      ((chunks.take k).map (fun p => p.1.length)).sum := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
        intro hks
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
          ih (Nat.le_of_lt hks), List.take_add_one, List.getElem?_eq_getElem hks,
          Option.toList_some, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        congr 1
        have hget : chunks[k]! = chunks[k] := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hks, Option.getD_some]
        have hpeq := phiChunks_length_eq n Cp _ (List.getElem_mem hks)
        cases OracleCircuit.lookup x k <;> simp [hget, hpeq]
  simpa only [phiChunksFlat, chunks, List.take_length] using hk chunks.length (Nat.le_refl _)

private theorem encodeFormula_phiFromCircuit_length (n : Nat) (Cp : OracleCircuit.Circuit) (x : Word) :
    (SATCertificate.encodeFormula (phiFromCircuit n Cp x)).length =
      (phiPref n Cp).length + ((phiChunks n Cp).map (fun p => p.1.length)).sum + phiSuf.length := by
  rw [encodeFormula_phiFromCircuit_eq, List.length_append, List.length_append, phiChunksFlat_length]

private theorem encodeFormula_phiFromCircuit_length_le (n : Nat) (Cp : OracleCircuit.Circuit) (x : Word) :
    (SATCertificate.encodeFormula (phiFromCircuit n Cp x)).length ≤
      54 * (Cp.varCount + Cp.gates.length + 3) ^ 2 +
        n * (14 * (Cp.varCount + Cp.gates.length + 3) + 80) + 10 := by
  let gsV := mapGatesToBGates Cp.varCount Cp.gates
  let gsTop : List SATCertificate.BGate := (0, 0, 0) :: gsV
  let N := Cp.varCount + gsTop.length
  let M := Cp.varCount + Cp.gates.length + 3
  have hgsV_len : gsV.length = Cp.gates.length := mapGatesToBGates_length _ _
  have hN_le : N + 1 ≤ M := by simp [N, gsTop, hgsV_len, M]; omega
  have hFV_len : (SATCertificate.encodeFormula (SATCertificate.compileDAG Cp.varCount gsTop
      (Cp.varCount + Cp.output))).length ≤ 52 * M ^ 2 := by
    rw [← SATCertificate.encodeDAGWord_eq]
    exact Nat.le_trans (SATCertificate.encodeDAGWord_length_le _ _ _)
      (Nat.mul_le_mul_left 52 (Nat.pow_le_pow_left hN_le 2))
  have hpref_len : (phiPref n Cp).length ≤ 54 * M ^ 2 := by
    have h1M : 2 ≤ M := by omega
    have hsq : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right M (by omega)
    have h2 : (phiPref n Cp).length =
        (SATCertificate.encodeFormula (SATCertificate.compileDAG Cp.varCount gsTop
          (Cp.varCount + Cp.output))).length + 2 := by
      dsimp only [phiPref, SATCertificate.encodeFormula, gsTop, gsV]
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    rw [h2]
    omega
  have hbit_len : ∀ (u : Nat) (b : Bool),
      ([true, false] ++ SATCertificate.encodeBody (bitEqFormula (SATCertificate.wireVar N u)
        (SATCertificate.wireVar N N) (SATCertificate.wireVar N (Cp.varCount + gsV.length)) b)).length ≤
        14 * M + 80 := by
    intro u b
    have hwv : ∀ k, (SATCertificate.encodeBody (SATCertificate.wireVar N k)).length ≤ M + 4 := by
      intro k
      simp only [SATCertificate.wireVar, SATCertificate.encodeBody, List.length_append,
        List.length_cons, List.length_nil, SATCertificate.unary_length]
      omega
    have h1 := hwv u; have h2 := hwv N; have h3 := hwv (Cp.varCount + gsV.length)
    cases b <;>
      · simp only [bitEqFormula, Bool.false_eq_true, ↓reduceIte, SATCertificate.formulaIff,
          SATCertificate.encodeBody, List.length_append, List.length_cons, List.length_nil]
        omega
  have hsum : ((phiChunks n Cp).map (fun p => p.1.length)).sum ≤ n * (14 * M + 80) := by
    have hall : ∀ l ∈ (phiChunks n Cp).map (fun p => p.1.length), l ≤ 14 * M + 80 := by
      intro l hl
      simp only [List.mem_map, phiChunks, List.mem_range] at hl
      rcases hl with ⟨p, ⟨r, _, rfl⟩, rfl⟩
      exact hbit_len r true
    have hs : ∀ (ls : List Nat) (B : Nat), (∀ a ∈ ls, a ≤ B) → ls.sum ≤ ls.length * B := by
      intro ls B hls
      induction ls with
      | nil => simp
      | cons a tl ih =>
          simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
          have ha := hls a List.mem_cons_self
          have htl := ih fun x hx => hls x (List.mem_cons_of_mem _ hx)
          omega
    have hl := hs _ (14 * M + 80) hall
    have hml : ((phiChunks n Cp).map (fun p => p.1.length)).length = n := by simp [phiChunks]
    calc ((phiChunks n Cp).map (fun p => p.1.length)).sum
        ≤ ((phiChunks n Cp).map (fun p => p.1.length)).length * (14 * M + 80) := hl
      _ = n * (14 * M + 80) := by rw [hml]
  dsimp only [M] at hpref_len hsum
  rw [encodeFormula_phiFromCircuit_length]
  simp only [phiSuf, List.length_cons, List.length_nil]
  omega

private theorem emitWExprList_eval_map {n : Nat} (es : List WExpr) (gs0 : List OracleCircuit.Gate)
    (Cmax : Nat) (hwf0 : PureGatesWF n gs0)
    (hes_wf : ∀ e ∈ es, e.wf n gs0.length)
    (hes_cost : ∀ e ∈ es, e.cost ≤ Cmax) (z : Word) :
    (emitWExprList gs0 es).2.map
        (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitWExprList gs0 es).1 [])) =
      es.map (·.eval z (OracleCircuit.evalGates emptyOracle z gs0 [])) := by
  have hr := emitWExprList_spec n es gs0 Cmax hwf0 hes_wf hes_cost
  rcases hr with ⟨_, _, hlen, _, _, hev⟩
  refine List.ext_getElem (by simp [hlen]) fun k hk1 hk2 => ?_
  have hk1' : k < (emitWExprList gs0 es).2.length := by simpa only [List.length_map] using hk1
  simp only [List.getElem_map]
  have hget : ((emitWExprList gs0 es).2[k]?).getD 0 = (emitWExprList gs0 es).2[k]'hk1' := by
    rw [List.getElem?_eq_getElem hk1', Option.getD_some]
  rw [← hget]
  exact hev z k (by simpa only [List.length_map] using hk2)

attribute [local irreducible] phiFromCircuit

/-- **Circuit-NP Collapse (`100%` `[propext, Quot.sound]`):** Any `NP` language whose verifier has
pure polynomial-size `OracleCircuit` realization (`HasPolyCircuits₂`) collapses into `InPolyONP`
(and hence `InPolyOM`) whenever `SATCertificate.satWord ∈ P/poly`. -/
theorem inCircuitNP_implies_inPolyONP_of_inPPoly_satWord {L : Word → Bool}
    (V : Word → Word → Bool) (cw kw cf kf : Nat)
    (hVCirc : HasPolyCircuits₂ V cw kw cf kf)
    (hNPL : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length = cw * (x.length + 1) ^ kw ∧ V x w = true)
    (h_sat : InPPoly SATCertificate.satWord) :
    InPolyONP L := by
  rcases satWord_inPolyONP_of_inPPoly h_sat with
    ⟨Vsat, cws, kws, cfs, kfs, hVsat_circ, hVsat_wit⟩
  let K0 := max (max kf kw) 1
  let CL0 := 250 * (cf + cw + 4) ^ 2
  let KL0 := 2 * K0
  let cwL := cws * (CL0 + 1) ^ kws
  let kwL := KL0 * kws
  let KL1 := max KL0 kwL
  let K_fin := max (KL0 * kfs + KL0) KL1 + 1
  let CL1 := cfs * (CL0 + 1) ^ kfs
  let C_fin := 16 + 2 * cwL + 4 * CL0 + CL1
  let V_L (x u : Word) : Bool :=
    let n := x.length
    let Cp := KannanTheorem.stripOracleCircuit (canonCircuit2 V cw kw cf kf n)
    let L_n := (SATCertificate.encodeFormula (phiFromCircuit n Cp (List.replicate n false))).length
    Vsat (SATCertificate.encodeFormula (phiFromCircuit n Cp x)) (u.take (cws * (L_n + 1) ^ kws))
  have hLn_poly : ∀ (n : Nat) (Cp : OracleCircuit.Circuit),
      (OracleCircuit.encode Cp).length ≤ cf * (n + 1) ^ kf →
      Cp.varCount = n + cw * (n + 1) ^ kw →
      (SATCertificate.encodeFormula (phiFromCircuit n Cp (List.replicate n false))).length ≤
        CL0 * (n + 1) ^ KL0 := by
    intro n Cp hCp_len hCp_vc
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hbase := encodeFormula_phiFromCircuit_length_le n Cp (List.replicate n false)
    have hCp_g : Cp.gates.length ≤ cf * (n + 1) ^ K0 :=
      poly_bound_up (Nat.le_trans (gates_length_le_encode Cp) hCp_len) (Nat.le_refl _) (by omega)
    have hmw_K0 : cw * (n + 1) ^ kw ≤ cw * (n + 1) ^ K0 :=
      poly_bound_up (Nat.le_refl _) (Nat.le_refl _) (by omega)
    have hn_K0 : n ≤ 1 * (n + 1) ^ K0 := by
      rw [Nat.one_mul]
      exact Nat.le_trans (Nat.le_succ n)
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ K0))
    have h1K0 : 1 ≤ (n + 1) ^ K0 := Nat.pow_pos h1
    have hM : Cp.varCount + Cp.gates.length + 3 ≤ (cf + cw + 4) * (n + 1) ^ K0 := by
      rw [hCp_vc, Nat.add_mul, Nat.add_mul]; omega
    have hM2 : (Cp.varCount + Cp.gates.length + 3) ^ 2 ≤ (cf + cw + 4) ^ 2 * (n + 1) ^ KL0 := by
      have hp := Nat.pow_le_pow_left hM 2
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K0 2, Nat.mul_comm K0 2] at hp
      exact hp
    have h1KL : 1 ≤ (n + 1) ^ KL0 := Nat.pow_pos h1
    have hlin : n * (14 * (Cp.varCount + Cp.gates.length + 3) + 80) ≤
        100 * (cf + cw + 4) ^ 2 * (n + 1) ^ KL0 := by
      have h80 : 14 * (Cp.varCount + Cp.gates.length + 3) + 80 ≤ 94 * (cf + cw + 4) * (n + 1) ^ K0 := by
        rw [Nat.mul_assoc 94 (cf + cw + 4) _]
        have : 1 ≤ (cf + cw + 4) * (n + 1) ^ K0 := Nat.mul_pos (by omega) h1K0
        omega
      have hn1 : n ≤ (cf + cw + 4) * (n + 1) ^ K0 := by
        have : 1 * (n + 1) ^ K0 ≤ (cf + cw + 4) * (n + 1) ^ K0 := Nat.mul_le_mul_right _ (by omega)
        omega
      have hm := Nat.mul_le_mul hn1 h80
      have hpow : (cf + cw + 4) * (n + 1) ^ K0 * (94 * (cf + cw + 4) * (n + 1) ^ K0) =
          94 * (cf + cw + 4) ^ 2 * (n + 1) ^ KL0 := by
        have h1s : (n + 1) ^ K0 * (n + 1) ^ K0 = (n + 1) ^ KL0 := by
          rw [← Nat.pow_add]; congr 1; omega
        have h2s : (cf + cw + 4) * (cf + cw + 4) = (cf + cw + 4) ^ 2 := (Nat.pow_two _).symm
        calc (cf + cw + 4) * (n + 1) ^ K0 * (94 * (cf + cw + 4) * (n + 1) ^ K0)
            = 94 * ((cf + cw + 4) * (cf + cw + 4)) * ((n + 1) ^ K0 * (n + 1) ^ K0) := by ac_rfl
          _ = 94 * (cf + cw + 4) ^ 2 * (n + 1) ^ KL0 := by rw [h1s, h2s]
      have : 94 * (cf + cw + 4) ^ 2 * (n + 1) ^ KL0 ≤ 100 * (cf + cw + 4) ^ 2 * (n + 1) ^ KL0 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_trans hm (Nat.le_trans (Nat.le_of_eq hpow) this)
    have hC_eq : CL0 * (n + 1) ^ KL0 = 250 * ((cf + cw + 4) ^ 2 * (n + 1) ^ KL0) := by
      dsimp only [CL0]; rw [Nat.mul_assoc]
    rw [hC_eq]
    rw [Nat.mul_assoc 100 ((cf + cw + 4) ^ 2) _] at hlin
    have hsq16 : 16 ≤ (cf + cw + 4) ^ 2 := Nat.pow_le_pow_left (by omega : 4 ≤ cf + cw + 4) 2
    have h10 : 10 ≤ (cf + cw + 4) ^ 2 * (n + 1) ^ KL0 :=
      Nat.le_trans (by omega : 10 ≤ (cf + cw + 4) ^ 2) (Nat.le_mul_of_pos_right _ h1KL)
    omega
  refine ⟨V_L, cwL, kwL, 8 * (C_fin + 1) ^ 2, 2 * K_fin, ?_, fun n => ?_⟩
  · intro n m hm
    let Cp := KannanTheorem.stripOracleCircuit (canonCircuit2 V cw kw cf kf n)
    have hCp := canonCircuit2_spec (n := n) hVCirc
    rcases hCp with ⟨hCp_len, hCp_wf, hCp_vc, hCp_pure, hCp_ev⟩
    let L_n := (SATCertificate.encodeFormula (phiFromCircuit n Cp (List.replicate n false))).length
    have hLn_eq : ∀ x : Word, (SATCertificate.encodeFormula (phiFromCircuit n Cp x)).length = L_n := by
      intro x
      dsimp only [L_n]
      rw [encodeFormula_phiFromCircuit_length, encodeFormula_phiFromCircuit_length]
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hLn_le : L_n ≤ CL0 * (n + 1) ^ KL0 := hLn_poly n Cp hCp_len hCp_vc
    let mSat := cws * (L_n + 1) ^ kws
    have hmSat_le : mSat ≤ cwL * (n + 1) ^ kwL := by
      have hL1 : L_n + 1 ≤ (CL0 + 1) * (n + 1) ^ KL0 := by
        have := Nat.one_le_pow KL0 (n + 1) h1
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hp := Nat.pow_le_pow_left hL1 kws
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) KL0 kws] at hp
      have hm := Nat.mul_le_mul_left cws hp
      rwa [← Nat.mul_assoc] at hm
    let mSat' := min m mSat
    obtain ⟨Csat, hCs_len, hCs_wf, hCs_vc, hCs_ev⟩ :=
      hVsat_circ L_n mSat' (Nat.min_le_right m mSat)
    let Csat_p := KannanTheorem.stripOracleCircuit Csat
    have hCs_g : Csat_p.gates.length ≤ cfs * (L_n + 1) ^ kfs :=
      Nat.le_trans (gates_length_le_encode Csat_p)
        (Nat.le_trans (encode_stripOracleCircuit_length_le Csat) hCs_len)
    let tot := n + m
    let gs0 := initPureGates tot
    have hwf0 : PureGatesWF tot gs0 := initPureGates_wf tot
    have hlen0 : gs0.length = 2 + tot := initPureGates_length tot
    let xWires : List Nat := (List.range n).map fun i => 2 + i
    have hxW_in : ∀ w ∈ xWires, w < gs0.length := by
      intro w hw; rw [hlen0]; rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
      have := List.mem_range.mp hi; omega
    let phiExprs : List WExpr :=
      (phiPref n Cp).map WExpr.const ++
      muxFlatExprs xWires (phiChunks n Cp) ++
      phiSuf.map WExpr.const
    have hphi_len : phiExprs.length = L_n := by
      have hm_spec := muxFlatExprs_spec (n := tot) (B := gs0.length) xWires (phiChunks n Cp)
        hxW_in (by simp [phiChunks, xWires]) (phiChunks_length_eq n Cp)
      have hbase_len : L_n = (phiPref n Cp).length +
          ((phiChunks n Cp).map (fun p => p.1.length)).sum + phiSuf.length := by
        dsimp only [L_n]
        exact encodeFormula_phiFromCircuit_length n Cp (List.replicate n false)
      simp only [phiExprs, List.length_append, List.length_map, hm_spec.2.1, hbase_len]
    have hphi_wf : ∀ e ∈ phiExprs, e.wf tot gs0.length := by
      have hm_spec := muxFlatExprs_spec (n := tot) (B := gs0.length) xWires (phiChunks n Cp)
        hxW_in (by simp [phiChunks, xWires]) (phiChunks_length_eq n Cp)
      intro e he
      simp only [phiExprs, List.mem_append, List.mem_map] at he
      rcases he with (⟨_, _, rfl⟩ | hmem) | ⟨_, _, rfl⟩
      · trivial
      · exact (hm_spec.1 e hmem).1
      · trivial
    have hphi_cost : ∀ e ∈ phiExprs, e.cost ≤ 1 := by
      have hm_spec := muxFlatExprs_spec (n := tot) (B := gs0.length) xWires (phiChunks n Cp)
        hxW_in (by simp [phiChunks, xWires]) (phiChunks_length_eq n Cp)
      intro e he
      simp only [phiExprs, List.mem_append, List.mem_map] at he
      rcases he with (⟨_, _, rfl⟩ | hmem) | ⟨_, _, rfl⟩
      · exact Nat.le_refl 1
      · exact (hm_spec.1 e hmem).2
      · exact Nat.le_refl 1
    let rPhi := emitWExprList gs0 phiExprs
    have hrPhi := emitWExprList_spec tot phiExprs gs0 1 hwf0 hphi_wf hphi_cost
    rcases hrPhi with ⟨hwf1, hsuf1, hlen1, hmem1, hcost1, hev1⟩
    let uWires : List Nat := (List.range mSat').map fun i => 2 + n + i
    let cIn : List Nat := rPhi.2 ++ uWires
    have hcIn_len : Csat_p.varCount = cIn.length := by
      dsimp only [cIn, rPhi, uWires]
      change Csat.varCount = _
      rw [hCs_vc, List.length_append, hlen1, hphi_len, List.length_map, List.length_range]
    have hcIn_in : ∀ w ∈ cIn, w < rPhi.1.length := by
      intro w hw
      simp only [cIn, uWires, List.mem_append, List.mem_map, List.mem_range] at hw
      rcases hw with hw | ⟨i, hi, rfl⟩
      · exact hmem1 w hw
      · rcases hsuf1 with ⟨s1, hs1⟩
        have hm_le : gs0.length ≤ rPhi.1.length := by rw [hs1, List.length_append]; omega
        rw [hlen0] at hm_le
        omega
    let rSat := emitSubCircuit rPhi.1 cIn Csat_p
    have hrSat := emitSubCircuit_spec tot rPhi.1 cIn Csat_p hwf1
      (stripOracleCircuit_wellFormed hCs_wf) hcIn_len (stripOracleCircuit_pure Csat) hcIn_in
    rcases hrSat with ⟨hwf2, _, hlen2, hout2, hev2⟩
    let Cfin : OracleCircuit.Circuit := ⟨tot, rSat.1, rSat.2⟩
    have hCfin_wf : Cfin.WellFormed := pureGatesWF_wellFormed hwf2 hout2
    have hCfin_pure : ∀ gt ∈ Cfin.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us :=
      pureGatesWF_pure hwf2
    have hCfin_len : (OracleCircuit.encode Cfin).length ≤ 8 * (C_fin + 1) ^ 2 * (n + 1) ^ (2 * K_fin) := by
      have henc := encode_pure_circuit_length_le Cfin hCfin_wf rfl hCfin_pure
      have hLn_K : L_n ≤ CL0 * (n + 1) ^ K_fin := poly_bound_up hLn_le (Nat.le_refl _) (by omega)
      have hLn_K4 : L_n ≤ (4 * CL0) * (n + 1) ^ K_fin :=
        Nat.le_trans hLn_K (Nat.mul_le_mul_right _ (by omega : CL0 ≤ 4 * CL0))
      have hn_K : n ≤ (n + 1) ^ K_fin :=
        Nat.le_trans (Nat.le_succ n)
          (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ K_fin))
      have hm_K : m ≤ cwL * (n + 1) ^ K_fin := poly_bound_up hm (Nat.le_refl _) (by omega)
      have hm_K2 : 2 * m ≤ (2 * cwL) * (n + 1) ^ K_fin := by
        rw [Nat.mul_assoc 2 cwL _]; exact Nat.mul_le_mul_left 2 hm_K
      have hCs_K : Csat_p.gates.length ≤ CL1 * (n + 1) ^ K_fin := by
        have hL1 : L_n + 1 ≤ (CL0 + 1) * (n + 1) ^ KL0 := by
          have := Nat.one_le_pow KL0 (n + 1) h1
          rw [Nat.add_mul, Nat.one_mul]; omega
        have hp := Nat.pow_le_pow_left hL1 kfs
        rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) KL0 kfs] at hp
        have hm := Nat.mul_le_mul_left cfs hp
        rw [← Nat.mul_assoc] at hm
        exact poly_bound_up (Nat.le_trans hCs_g hm) (Nat.le_refl _) (by omega)
      have hgs_le : Cfin.gates.length ≤ 2 + tot + L_n + Csat_p.gates.length := by
        calc Cfin.gates.length = rSat.1.length := rfl
          _ = rPhi.1.length + Csat_p.gates.length := hlen2
          _ ≤ gs0.length + phiExprs.length * 1 + Csat_p.gates.length := Nat.add_le_add_right hcost1 _
          _ = 2 + tot + L_n + Csat_p.gates.length := by rw [hlen0, hphi_len, Nat.mul_one]
      have h1K : 1 ≤ (n + 1) ^ K_fin := Nat.pow_pos h1
      have hbase : tot + Cfin.gates.length + 1 ≤ (C_fin + 1) * (n + 1) ^ K_fin := by
        have htot_le : tot ≤ (n + 1) ^ K_fin + cwL * (n + 1) ^ K_fin := by
          dsimp only [tot]; omega
        have h2tot : 2 * tot ≤ 2 * (n + 1) ^ K_fin + (2 * cwL) * (n + 1) ^ K_fin := by
          dsimp only [tot]; omega
        have hexp : (C_fin + 1) * (n + 1) ^ K_fin =
            17 * (n + 1) ^ K_fin + (2 * cwL) * (n + 1) ^ K_fin + (4 * CL0) * (n + 1) ^ K_fin +
              CL1 * (n + 1) ^ K_fin := by
          dsimp only [C_fin]; simp only [Nat.add_mul]; omega
        calc tot + Cfin.gates.length + 1
            ≤ tot + (2 + tot + L_n + Csat_p.gates.length) + 1 := Nat.add_le_add_right (Nat.add_le_add_left hgs_le _) _
          _ = 2 * tot + L_n + Csat_p.gates.length + 3 := by omega
          _ ≤ (2 * (n + 1) ^ K_fin + (2 * cwL) * (n + 1) ^ K_fin) +
                (4 * CL0) * (n + 1) ^ K_fin + CL1 * (n + 1) ^ K_fin + 3 * (n + 1) ^ K_fin := by
              omega
          _ ≤ (C_fin + 1) * (n + 1) ^ K_fin := by rw [hexp]; omega
      have hsq := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hbase 2)
      rw [Nat.mul_pow (C_fin + 1) ((n + 1) ^ K_fin) 2, ← Nat.pow_mul (n + 1) K_fin 2,
        Nat.mul_comm K_fin 2, ← Nat.mul_assoc 8 ((C_fin + 1) ^ 2) ((n + 1) ^ (2 * K_fin))] at hsq
      exact Nat.le_trans henc hsq
    refine ⟨Cfin, hCfin_len, hCfin_wf, rfl, fun x u hx hu => ?_⟩
    have hzl : (x ++ u).length = tot := by simp [tot, hx, hu]
    have hev0 := evalGates_initPureGates tot (x ++ u) hzl
    have hxw0 : xWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ u) gs0 [])) = x := by
      rw [hev0]
      simpa only [xWires, hx, List.map_map, Function.comp_def, List.append_assoc] using
        map_lookup_init [false, true] x u 2 (by simp)
    have hphi_vals : rPhi.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ u) rPhi.1 [])) =
        SATCertificate.encodeFormula (phiFromCircuit n Cp x) := by
      have hm_spec := muxFlatExprs_spec (n := tot) (B := gs0.length) xWires (phiChunks n Cp)
        hxW_in (by simp [phiChunks, xWires]) (phiChunks_length_eq n Cp)
      rw [emitWExprList_eval_map phiExprs gs0 1 hwf0 hphi_wf hphi_cost (x ++ u)]
      simp only [phiExprs, List.map_append]
      have hce : ∀ l : Word, (l.map WExpr.const).map (·.eval (x ++ u)
          (OracleCircuit.evalGates emptyOracle (x ++ u) gs0 [])) = l := by
        intro l; induction l with
        | nil => rfl
        | cons b bs ih => simp [WExpr.eval, ih]
      have hp1 := hce (phiPref n Cp)
      have hp3 := hce phiSuf
      have hp2 : (muxFlatExprs xWires (phiChunks n Cp)).map
          (·.eval (x ++ u) (OracleCircuit.evalGates emptyOracle (x ++ u) gs0 [])) =
          phiChunksFlat n Cp x := by
        rw [hm_spec.2.2 (x ++ u) _]
        dsimp only [phiChunksFlat]
        have hcongr : ∀ (l : List Nat) (f g : Nat → Word), (∀ r ∈ l, f r = g r) →
            l.flatMap f = l.flatMap g := by
          intro l f g hfg
          induction l with
          | nil => rfl
          | cons a tl ih =>
              simp only [List.flatMap_cons]
              rw [hfg a List.mem_cons_self, ih fun r hr => hfg r (List.mem_cons_of_mem _ hr)]
        refine hcongr _ _ _ fun r hr => ?_
        have hrn : r < n := by simp [phiChunks, List.mem_range] at hr; exact hr
        have hxW_len : xWires.length = n := by simp [xWires]
        have hlk : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ u) gs0 [])
            ((xWires[r]?).getD 0) = OracleCircuit.lookup x r := by
          have hrW : r < xWires.length := hxW_len ▸ hrn
          rw [List.getElem?_eq_getElem hrW, Option.getD_some]
          have hget := congrArg (fun l : Word => l[r]?) hxw0
          rw [List.getElem?_map, List.getElem?_eq_getElem hrW, Option.map_some,
            List.getElem?_eq_getElem (hx ▸ hrn)] at hget
          have hlk' := Option.some.inj hget
          simp only [OracleCircuit.lookup, List.getElem?_eq_getElem (hx ▸ hrn), Option.getD_some]
          exact hlk'
        rw [hlk]
      rw [hp1, hp2, hp3, encodeFormula_phiFromCircuit_eq]
    have hu_vals : uWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ u) rPhi.1 [])) =
        u.take mSat' := by
      have hpr : uWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ u) rPhi.1 [])) =
          uWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ u) gs0 [])) := by
        refine List.map_congr_left fun w hw => ?_
        apply evalGates_prefix_lookup _ hsuf1
        rw [hlen0]
        rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
        have := List.mem_range.mp hi; omega
      rw [hpr, hev0]
      have hut : (u.take mSat').length = mSat' := List.length_take_of_le (hu.symm ▸ Nat.min_le_left m mSat)
      have hsp := map_lookup_init ([false, true] ++ x) (u.take mSat') (u.drop mSat') (2 + n) (by simp [hx]; omega)
      rw [List.append_assoc, List.take_append_drop, hut] at hsp
      simpa only [uWires, List.map_map, Function.comp_def, ← List.append_assoc] using hsp
    have hmSat_eq : u.take mSat = u.take mSat' := by
      dsimp only [mSat']
      by_cases hle : m ≤ mSat
      · rw [Nat.min_eq_left hle, List.take_of_length_le (hu ▸ hle), List.take_of_length_le (hu ▸ Nat.le_refl _)]
      · have hgt : mSat ≤ m := by omega
        rw [Nat.min_eq_right hgt]
    change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ u) rSat.1 []) rSat.2 = _
    rw [hev2 (x ++ u), List.map_append, hphi_vals, hu_vals, evalPure_stripOracleCircuit,
      hCs_ev (SATCertificate.encodeFormula (phiFromCircuit n Cp x)) (u.take mSat')
        (hx ▸ hLn_eq x) (List.length_take_of_le (hu.symm ▸ Nat.min_le_left m mSat))]
    dsimp only [V_L]
    rw [hx, ← hmSat_eq]
  · let Cp := KannanTheorem.stripOracleCircuit (canonCircuit2 V cw kw cf kf n)
    have hCp := canonCircuit2_spec (n := n) hVCirc
    rcases hCp with ⟨hCp_len, hCp_wf, hCp_vc, hCp_pure, hCp_ev⟩
    let L_n := (SATCertificate.encodeFormula (phiFromCircuit n Cp (List.replicate n false))).length
    obtain ⟨u_sat, hu_sat_len, hu_sat_corr⟩ := hVsat_wit L_n
    have hLn_eq : ∀ x : Word, x.length = n →
        (SATCertificate.encodeFormula (phiFromCircuit n Cp x)).length = L_n := by
      intro x _
      dsimp only [L_n]
      rw [encodeFormula_phiFromCircuit_length, encodeFormula_phiFromCircuit_length]
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hLn_le : L_n ≤ CL0 * (n + 1) ^ KL0 := hLn_poly n Cp hCp_len hCp_vc
    have hmSat_le : u_sat.length ≤ cwL * (n + 1) ^ kwL := by
      rw [hu_sat_len]
      have hL1 : L_n + 1 ≤ (CL0 + 1) * (n + 1) ^ KL0 := by
        have := Nat.one_le_pow KL0 (n + 1) h1
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hp := Nat.pow_le_pow_left hL1 kws
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) KL0 kws] at hp
      have hm := Nat.mul_le_mul_left cws hp
      rwa [← Nat.mul_assoc] at hm
    let u_pad := u_sat ++ List.replicate (cwL * (n + 1) ^ kwL - u_sat.length) false
    have hu_pad_len : u_pad.length = cwL * (n + 1) ^ kwL := by
      simp only [u_pad, List.length_append, List.length_replicate]; omega
    refine ⟨u_pad, hu_pad_len, fun x hx => ⟨fun hLt => ?_, fun hLf u' hu' => ?_⟩⟩
    · have hsat_phi : SATCertificate.satWord (SATCertificate.encodeFormula (phiFromCircuit n Cp x)) = true := by
        rcases (hNPL x).mp hLt with ⟨w, hw, hV⟩
        have hw' : w.length = cw * (n + 1) ^ kw := hx ▸ hw
        have hsat : FiniteSearch.Satisfiable (phiFromCircuit n Cp x) :=
          (satisfiable_phiFromCircuit_iff hCp_wf hCp_vc hCp_pure hx).mpr
            ⟨w, hw', (hCp_ev x w hx hw').trans hV⟩
        dsimp only [SATCertificate.satWord]
        rw [SATCertificate.decodeFormula_encodeFormula]
        exact (FiniteSearch.sat_iff_satisfiable _).mpr hsat
      have htake : u_pad.take (cws * (L_n + 1) ^ kws) = u_sat := by
        dsimp only [u_pad]; exact List.take_left' hu_sat_len
      dsimp only [V_L]
      rw [hx, htake]
      exact (hu_sat_corr _ (hLn_eq x hx)).1 hsat_phi
    · have hunsat_phi : SATCertificate.satWord (SATCertificate.encodeFormula (phiFromCircuit n Cp x)) = false := by
        cases hs : SATCertificate.satWord (SATCertificate.encodeFormula (phiFromCircuit n Cp x))
        · rfl
        · dsimp only [SATCertificate.satWord] at hs
          rw [SATCertificate.decodeFormula_encodeFormula] at hs
          have hsat := (FiniteSearch.sat_iff_satisfiable _).mp hs
          rcases (satisfiable_phiFromCircuit_iff hCp_wf hCp_vc hCp_pure hx).mp hsat with ⟨w, hw, hev⟩
          have hV : V x w = true := (hCp_ev x w hx hw).symm.trans hev
          have hLt : L x = true := (hNPL x).mpr ⟨w, hx ▸ hw, hV⟩
          rw [hLt] at hLf; exact Bool.noConfusion hLf
      dsimp only [V_L]
      rw [hx]
      exact (hu_sat_corr _ (hLn_eq x hx)).2 hunsat_phi _ (List.length_take_le _ _)

/-! ### Section 4B (`J12b`): Pure `coveredCheckCircuit`, `wordLexLtExpr`, & `OM` Karp–Lipton Collapse -/

private def wordLexLtExpr : List Nat → List Nat → WExpr
  | aw :: aws, bw :: bws =>
      let ltAt : WExpr := .and (.neg (.wire aw)) (.wire bw)
      let eqAt : WExpr := .or (.and (.wire aw) (.wire bw)) (.and (.neg (.wire aw)) (.neg (.wire bw)))
      .or ltAt (.and eqAt (wordLexLtExpr aws bws))
  | _, _ => .const false

private theorem wordLexLtExpr_spec {n B : Nat} :
    ∀ (aws bws : List Nat),
      (∀ w ∈ aws, w < B) → (∀ w ∈ bws, w < B) →
      (wordLexLtExpr aws bws).wf n B ∧
      (wordLexLtExpr aws bws).cost ≤ 15 * aws.length + 1 ∧
      ∀ z vals : Word, aws.length = bws.length →
        (wordLexLtExpr aws bws).eval z vals =
          KannanTheorem.wordLexLt (aws.map (OracleCircuit.lookup vals)) (bws.map (OracleCircuit.lookup vals))
  | [], [] => fun _ _ => ⟨trivial, by simp [wordLexLtExpr, WExpr.cost], fun _ _ _ => rfl⟩
  | [], _ :: _ => fun _ _ => ⟨trivial, by simp [wordLexLtExpr, WExpr.cost], fun _ _ h => by simp at h⟩
  | _ :: _, [] => fun _ _ => ⟨trivial, by simp [wordLexLtExpr, WExpr.cost], fun _ _ h => by simp at h⟩
  | aw :: aws, bw :: bws => fun haws hbws => by
      have haw : aw < B := haws aw List.mem_cons_self
      have hbw : bw < B := hbws bw List.mem_cons_self
      have ih := wordLexLtExpr_spec (n := n) (B := B) aws bws
        (fun w hw => haws w (List.mem_cons_of_mem _ hw))
        (fun w hw => hbws w (List.mem_cons_of_mem _ hw))
      refine ⟨⟨⟨haw, hbw⟩, ⟨⟨⟨haw, hbw⟩, ⟨haw, hbw⟩⟩, ih.1⟩⟩, ?_, fun z vals hlen => ?_⟩
      · simp only [wordLexLtExpr, WExpr.cost, List.length_cons] at ih ⊢
        omega
      · simp only [wordLexLtExpr, WExpr.eval, List.map_cons]
        have hlen' : aws.length = bws.length := by simp only [List.length_cons] at hlen; omega
        rw [ih.2.2 z vals hlen']
        cases OracleCircuit.lookup vals aw <;> cases OracleCircuit.lookup vals bw <;>
          simp [KannanTheorem.wordLexLt]

attribute [local irreducible] wordLexLtExpr

private def ltPrefixExpr (sel : List Nat) (bound : Nat) : WExpr :=
  wOrList ((List.range (min bound sel.length)).map fun i => .wire ((sel[i]?).getD 0))

private theorem ltPrefixExpr_spec {n B K idx bound : Nat} {sel : List Nat}
    (hlen : sel.length = K) (hmem : ∀ u ∈ sel, u < B) :
    (ltPrefixExpr sel bound).wf n B ∧
    (ltPrefixExpr sel bound).cost ≤ 5 * K + 1 ∧
    ∀ z vals : Word, idx < K → wireOneHot K vals sel idx →
      (ltPrefixExpr sel bound).eval z vals = decide (idx < bound) := by
  let es := (List.range (min bound sel.length)).map fun i => WExpr.wire ((sel[i]?).getD 0)
  have he_wf : ∀ e ∈ es, e.wf n B := fun e he => by
    simp only [es, List.mem_map, List.mem_range] at he
    rcases he with ⟨i, hi, rfl⟩
    have his : i < sel.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
    rw [List.getElem?_eq_getElem his, Option.getD_some]
    exact hmem _ (List.getElem_mem his)
  have he_cost : ∀ e ∈ es, e.cost ≤ 0 := fun e he => by
    simp only [es, List.mem_map] at he
    rcases he with ⟨i, _, rfl⟩
    exact Nat.le_refl 0
  obtain ⟨hwf, hc, hev⟩ := wOrList_spec es n B 0 he_wf he_cost
  have hlen_es : es.length ≤ K := by
    simp only [es, List.length_map, List.length_range, hlen]
    exact Nat.min_le_right _ _
  refine ⟨hwf, Nat.le_trans hc (by omega), fun z vals hidx hone => ?_⟩
  rw [show (ltPrefixExpr sel bound).eval z vals = (wOrList es).eval z vals from rfl, hev z vals]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq, es, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨e, ⟨i, hi, rfl⟩, he_eval⟩
    have his : i < sel.length := Nat.lt_of_lt_of_le hi (Nat.min_le_right _ _)
    have hik : i < K := hlen ▸ his
    have hlookup : OracleCircuit.lookup vals ((sel[i]?).getD 0) = true := he_eval
    rw [hone.2 i hik, decide_eq_true_eq] at hlookup
    subst hlookup
    exact Nat.lt_of_lt_of_le hi (Nat.min_le_left _ _)
  · intro hbd
    refine ⟨WExpr.wire ((sel[idx]?).getD 0), ⟨idx, Nat.lt_min.mpr ⟨hbd, hlen ▸ hidx⟩, rfl⟩, ?_⟩
    change OracleCircuit.lookup vals ((sel[idx]?).getD 0) = true
    rw [hone.2 idx hidx, decide_eq_true_eq]

attribute [local irreducible] ltPrefixExpr

private def UnaryRem (S k : Nat) (vals : Word) (ws : List Nat) : Prop :=
  ws.length = S ∧ ∀ r, r < S → OracleCircuit.lookup vals ((ws[r]?).getD 0) = decide (r < k)

private theorem unaryRem_mono {S k : Nat} {gs₁ gs₂ : List OracleCircuit.Gate}
    {ws : List Nat} (hsuf : ∃ suf, gs₂ = gs₁ ++ suf) (hmem : ∀ u ∈ ws, u < gs₁.length)
    (z : Word) (hrem : UnaryRem S k (OracleCircuit.evalGates emptyOracle z gs₁ []) ws) :
    UnaryRem S k (OracleCircuit.evalGates emptyOracle z gs₂ []) ws := by
  obtain ⟨suf, rfl⟩ := hsuf
  refine ⟨hrem.1, fun r hr => ?_⟩
  have hrs : r < ws.length := hrem.1 ▸ hr
  have hu : (ws[r]?).getD 0 < gs₁.length := by
    rw [List.getElem?_eq_getElem hrs, Option.getD_some]
    exact hmem _ (List.getElem_mem hrs)
  exact (evalGates_pure_prefix z (acc := [])
    (by simp only [List.length_nil, Nat.zero_add]; exact hu)).trans (hrem.2 r hr)

private theorem evalGates_pure_prefix_ex (z : Word) {gs₁ gs₂ : List OracleCircuit.Gate}
    (hsuf : ∃ suf, gs₂ = gs₁ ++ suf) {i : Nat} (hi : i < gs₁.length) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs₂ []) i =
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs₁ []) i := by
  rcases hsuf with ⟨suf, rfl⟩
  exact evalGates_pure_prefix z (acc := []) (by simp only [List.length_nil, Nat.zero_add]; exact hi)

private theorem lt_length_of_suffix {gs₁ gs₂ : List OracleCircuit.Gate} {u : Nat}
    (hsuf : ∃ suf, gs₂ = gs₁ ++ suf) (hu : u < gs₁.length) : u < gs₂.length := by
  rcases hsuf with ⟨suf, rfl⟩; simp only [List.length_append]; omega

private theorem suffix_trans {gs₁ gs₂ gs₃ : List OracleCircuit.Gate}
    (h12 : ∃ suf, gs₂ = gs₁ ++ suf) (h23 : ∃ suf, gs₃ = gs₂ ++ suf) :
    ∃ suf, gs₃ = gs₁ ++ suf := by
  rcases h12 with ⟨a, rfl⟩; rcases h23 with ⟨b, rfl⟩
  exact ⟨a ++ b, List.append_assoc _ _ _⟩

private def emitSubUnary (gs : List OracleCircuit.Gate) (rem sel : List Nat) (act S : Nat) :
    List OracleCircuit.Gate × Nat × List Nat :=
  let okExpr : WExpr := .or (.neg (.wire act))
    (wireSelect sel fun c =>
      if c == 0 then .const true
      else if c ≤ S then .wire ((rem[c - 1]?).getD 0)
      else .const false)
  let rOk := emitWExpr gs okExpr
  let nextExprs : List WExpr := (List.range S).map fun r =>
    .or (.and (.wire act) (wireSelect sel fun c =>
        if r + c < S then .wire ((rem[r + c]?).getD 0) else .const false))
      (.and (.neg (.wire act)) (.wire ((rem[r]?).getD 0)))
  let rNext := emitWExprList rOk.1 nextExprs
  (rNext.1, rOk.2, rNext.2)

private theorem emitSubUnary_spec {n S K : Nat}
    (gs : List OracleCircuit.Gate) (rem sel : List Nat) (act : Nat)
    (hwf : PureGatesWF n gs)
    (hrem_len : rem.length = S) (hsel_len : sel.length = K) (hK : 0 < K)
    (hrem_mem : ∀ u ∈ rem, u < gs.length)
    (hsel_mem : ∀ u ∈ sel, u < gs.length)
    (hact_mem : act < gs.length) :
    let res := emitSubUnary gs rem sel act S
    PureGatesWF n res.1 ∧
    (∃ suf, res.1 = gs ++ suf) ∧
    res.1.length ≤ gs.length + (S + 1) * (6 * K + 15) ∧
    res.2.1 < res.1.length ∧
    res.2.2.length = S ∧
    (∀ u ∈ res.2.2, u < res.1.length) ∧
    ∀ (z : Word) (k idx : Nat),
      let vals0 := OracleCircuit.evalGates emptyOracle z gs []
      let vals1 := OracleCircuit.evalGates emptyOracle z res.1 []
      idx < K → wireOneHot K vals0 sel idx →
      k ≤ S → UnaryRem S k vals0 rem →
      let active := OracleCircuit.lookup vals0 act
      OracleCircuit.lookup vals1 res.2.1 = (if active then decide (idx ≤ k) else true) ∧
      UnaryRem S (if active then k - idx else k) vals1 res.2.2 := by
  let fOk : Nat → WExpr := fun c =>
    if c == 0 then .const true else if c ≤ S then .wire ((rem[c - 1]?).getD 0) else .const false
  have hfOk_wf : ∀ c < K, (fOk c).wf n gs.length := fun c _ => by
    dsimp only [fOk]
    split_ifs with h0 hle
    · trivial
    · have hcm : c - 1 < rem.length := by
        rw [hrem_len]; have : c ≠ 0 := fun hc => by subst hc; exact h0 rfl
        omega
      rw [List.getElem?_eq_getElem hcm, Option.getD_some]
      exact hrem_mem _ (List.getElem_mem hcm)
    · trivial
  have hfOk_c : ∀ c < K, (fOk c).cost ≤ 1 := fun c _ => by
    dsimp only [fOk]; split_ifs <;> simp [WExpr.cost]
  obtain ⟨hws_wf, hws_c, _⟩ := wireSelect_spec (n := n) (B := gs.length) (C := 1) (idx := 0)
    hsel_len hK hsel_mem hfOk_wf hfOk_c
  let okExpr : WExpr := .or (.neg (.wire act)) (wireSelect sel fOk)
  have hok_wf : okExpr.wf n gs.length := ⟨hact_mem, hws_wf⟩
  have hok_c : okExpr.cost ≤ K * 6 + 6 := by
    dsimp only [okExpr, WExpr.cost]; omega
  let rOk := emitWExpr gs okExpr
  obtain ⟨hwf1, hsuf1, hcost1, hout1, hev1⟩ := emitWExpr_spec n okExpr gs hwf hok_wf
  have hmem_ext1 : ∀ u ∈ rem, u < rOk.1.length := fun u hu => by
    rcases hsuf1 with ⟨s1, hs1⟩; have := hrem_mem u hu; rw [hs1, List.length_append]; omega
  have hsel_ext1 : ∀ u ∈ sel, u < rOk.1.length := fun u hu => by
    rcases hsuf1 with ⟨s1, hs1⟩; have := hsel_mem u hu; rw [hs1, List.length_append]; omega
  have hact_ext1 : act < rOk.1.length := by
    rcases hsuf1 with ⟨s1, hs1⟩; rw [hs1, List.length_append]; omega
  let fSh (r : Nat) : Nat → WExpr := fun c =>
    if r + c < S then .wire ((rem[r + c]?).getD 0) else .const false
  have hfSh_wf : ∀ r < S, ∀ c < K, (fSh r c).wf n rOk.1.length := fun r _ c _ => by
    dsimp only [fSh]
    split_ifs with hlt
    · have hrs : r + c < rem.length := hrem_len ▸ hlt
      rw [List.getElem?_eq_getElem hrs, Option.getD_some]
      exact hmem_ext1 _ (List.getElem_mem hrs)
    · trivial
  have hfSh_c : ∀ r < S, ∀ c < K, (fSh r c).cost ≤ 1 := fun _ _ _ _ => by
    dsimp only [fSh]; split_ifs <;> simp [WExpr.cost]
  let nextExprs : List WExpr := (List.range S).map fun r =>
    .or (.and (.wire act) (wireSelect sel (fSh r))) (.and (.neg (.wire act)) (.wire ((rem[r]?).getD 0)))
  have hne_wf : ∀ e ∈ nextExprs, e.wf n rOk.1.length := fun e he => by
    simp only [nextExprs, List.mem_map, List.mem_range] at he
    rcases he with ⟨r, hr, rfl⟩
    have hrs : r < rem.length := hrem_len ▸ hr
    have hrm : (rem[r]?).getD 0 < rOk.1.length := by
      rw [List.getElem?_eq_getElem hrs, Option.getD_some]
      exact hmem_ext1 _ (List.getElem_mem hrs)
    exact ⟨⟨hact_ext1, (wireSelect_spec (idx := 0) hsel_len hK hsel_ext1 (hfSh_wf r hr) (hfSh_c r hr)).1⟩,
      ⟨hact_ext1, hrm⟩⟩
  have hne_c : ∀ e ∈ nextExprs, e.cost ≤ 6 * K + 15 := fun e he => by
    simp only [nextExprs, List.mem_map, List.mem_range] at he
    rcases he with ⟨r, hr, rfl⟩
    have hsc := (wireSelect_spec (idx := 0) hsel_len hK hsel_ext1 (hfSh_wf r hr) (hfSh_c r hr)).2.1
    dsimp only [WExpr.cost]
    omega
  let rNext := emitWExprList rOk.1 nextExprs
  obtain ⟨hwf2, hsuf2, hlen2, hmem2, hcost2, hev2⟩ :=
    emitWExprList_spec n nextExprs rOk.1 (6 * K + 15) hwf1 hne_wf hne_c
  have hsuf_tot : ∃ suf, rNext.1 = gs ++ suf := by
    rcases hsuf1 with ⟨s1, hs1⟩; rcases hsuf2 with ⟨s2, hs2⟩
    exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩
  have hlen_next : nextExprs.length = S := by simp [nextExprs]
  have hout_tot : rOk.2 < rNext.1.length := by
    dsimp only [rOk, rNext] at hsuf2 ⊢
    rcases hsuf2 with ⟨s2, hs2⟩; rw [hs2, List.length_append]; omega
  have hlen_tot : rNext.1.length ≤ gs.length + (S + 1) * (6 * K + 15) := by
    have h1 : rOk.1.length ≤ gs.length + (6 * K + 15) := by
      dsimp only [rOk]
      omega
    dsimp only [rOk, rNext] at hcost2 h1 ⊢
    rw [hlen_next] at hcost2
    calc (emitWExprList (emitWExpr gs okExpr).1 nextExprs).1.length
        ≤ (emitWExpr gs okExpr).1.length + S * (6 * K + 15) := hcost2
      _ ≤ (gs.length + (6 * K + 15)) + S * (6 * K + 15) := Nat.add_le_add_right h1 _
      _ = gs.length + (S + 1) * (6 * K + 15) := by rw [Nat.succ_mul S]; omega
  refine ⟨hwf2, hsuf_tot, hlen_tot, hout_tot, hlen2.trans hlen_next, hmem2, fun z k idx => ?_⟩
  dsimp only
  intro hidx hone hkS hrem
  let vals0 := OracleCircuit.evalGates emptyOracle z gs []
  let vals1 := OracleCircuit.evalGates emptyOracle z rOk.1 []
  let vals2 := OracleCircuit.evalGates emptyOracle z rNext.1 []
  have hws_ev := (wireSelect_spec (n := n) (B := gs.length) (C := 1) (idx := idx)
    hsel_len hidx hsel_mem hfOk_wf hfOk_c).2.2
  have hone1 : wireOneHot K vals1 sel idx := wireOneHot_mono hsuf1 hsel_mem z hone
  have hrem1 : UnaryRem S k vals1 rem := unaryRem_mono hsuf1 hrem_mem z hrem
  have hact1 : OracleCircuit.lookup vals1 act = OracleCircuit.lookup vals0 act :=
    evalGates_pure_prefix_ex z hsuf1 hact_mem
  have hok_eq : OracleCircuit.lookup vals2 rOk.2 = OracleCircuit.lookup vals1 rOk.2 :=
    evalGates_pure_prefix_ex z hsuf2 hout1
  have hok_val : OracleCircuit.lookup vals1 rOk.2 =
      (if OracleCircuit.lookup vals0 act then decide (idx ≤ k) else true) := by
    change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitWExpr gs okExpr).1 []) (emitWExpr gs okExpr).2 = _
    rw [hev1 z]
    have hpref_sel : wireOneHot K vals0 sel idx := hone
    dsimp only [okExpr, WExpr.eval]
    rw [hws_ev z vals0 hpref_sel]
    dsimp only [fOk]
    cases ha : OracleCircuit.lookup vals0 act
    · simp
    · simp only [Bool.not_true, Bool.false_or]
      by_cases h0 : idx = 0
      · subst h0; simp [WExpr.eval]
      · have h0b : (idx == 0) = false := beq_false_of_ne h0
        simp only [h0b, Bool.false_eq_true, ↓reduceIte]
        split_ifs with hle
        · have him : idx - 1 < S := by omega
          dsimp only [WExpr.eval]
          rw [hrem.2 (idx - 1) him]
          congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
        · dsimp only [WExpr.eval]; exact (decide_eq_false (by omega)).symm
  refine ⟨hok_eq.trans hok_val, hlen2.trans hlen_next, fun r hr => ?_⟩
  have hne_lt : r < nextExprs.length := hlen_next ▸ hr
  have hr2 : r < rNext.2.length := hlen2 ▸ hne_lt
  change OracleCircuit.lookup vals2 ((rNext.2[r]?).getD 0) = _
  rw [hev2 z r hne_lt]
  have hget_ne : nextExprs[r] =
      WExpr.or (.and (.wire act) (wireSelect sel (fSh r)))
        (.and (.neg (.wire act)) (.wire ((rem[r]?).getD 0))) := by
    simp only [nextExprs, List.getElem_map, List.getElem_range]
  rw [hget_ne]
  dsimp only [WExpr.eval]
  rw [hact1, (wireSelect_spec hsel_len hidx hsel_ext1 (hfSh_wf r hr) (hfSh_c r hr)).2.2 z vals1 hone1]
  dsimp only [fSh]
  cases ha : OracleCircuit.lookup vals0 act
  · simp only [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
    exact hrem1.2 r hr
  · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false]
    split_ifs with hlt
    · dsimp only [WExpr.eval]
      rw [hrem1.2 (r + idx) hlt]
      congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
    · dsimp only [WExpr.eval]; exact (decide_eq_false (by omega)).symm

private theorem emitPickOneHot_wireOneHot {W off K : Nat} (hK : 0 < K)
    (gs : List OracleCircuit.Gate) (hwf : PureGatesWF W gs) (w : Word) (hw : w.length = W) :
    let res := emitWExprList gs (pickIdxExprs 0 W off K)
    wireOneHot K (OracleCircuit.evalGates emptyOracle w res.1 []) res.2
      (KannanTheorem.pickIdx K w off) := by
  have hp := pickIdxExprs_spec 0 W off K hK
  have he_wf : ∀ e ∈ pickIdxExprs 0 W off K, e.wf W gs.length := fun e he =>
    wExpr_wf_mono (Nat.zero_le _) (by simpa only [Nat.zero_add] using hp.2.1 e he)
  obtain ⟨_, _, hlen, _, _, hev⟩ := emitWExprList_spec W _ gs (3 * K + 10) hwf he_wf hp.2.2.1
  refine ⟨hlen.trans hp.1, fun r hr => ?_⟩
  have hrs : r < (pickIdxExprs 0 W off K).length := by rw [hp.1]; exact hr
  rw [hev w r hrs, wExpr_eval_zero_wires _ (by simpa only [Nat.zero_add] using hp.2.1 _ (List.getElem_mem hrs)) w (OracleCircuit.evalGates emptyOracle w gs [])]
  have hpe := hp.2.2.2 [] w r rfl hw hr
  simp only [List.nil_append] at hpe
  rw [List.getElem?_eq_getElem hrs, Option.getD_some] at hpe
  rw [hpe]

attribute [local irreducible] emitSubUnary

private def gateValidExpr (rOp rU rV : List Nat) (m j : Nat) : WExpr :=
  .or (.wire ((rOp[0]?).getD 0))
    (.or (.wire ((rOp[1]?).getD 0))
      (.or (.and (.wire ((rOp[2]?).getD 0)) (ltPrefixExpr rU m))
        (.or (.and (.wire ((rOp[3]?).getD 0)) (ltPrefixExpr rU j))
          (.and (.wire ((rOp[4]?).getD 0)) (.and (ltPrefixExpr rU j) (ltPrefixExpr rV j))))))

private theorem gateValidExpr_spec {n B S op u v m j : Nat} {rOp rU rV : List Nat}
    (hop_len : rOp.length = 5) (hu_len : rU.length = S) (hv_len : rV.length = S)
    (hop_mem : ∀ w ∈ rOp, w < B) (hu_mem : ∀ w ∈ rU, w < B) (hv_mem : ∀ w ∈ rV, w < B) :
    (gateValidExpr rOp rU rV m j).wf n B ∧
    (gateValidExpr rOp rU rV m j).cost ≤ 20 * S + 30 ∧
    ∀ z vals : Word, op < 5 → u < S → v < S →
      wireOneHot 5 vals rOp op → wireOneHot S vals rU u → wireOneHot S vals rV v →
      (gateValidExpr rOp rU rV m j).eval z vals =
        (match op with
        | 0 => OracleCircuit.Gate.falsum
        | 1 => OracleCircuit.Gate.verum
        | 2 => OracleCircuit.Gate.input u
        | 3 => OracleCircuit.Gate.neg u
        | _ => OracleCircuit.Gate.conj u v).valid m j := by
  have hltm := ltPrefixExpr_spec (n := n) (B := B) (K := S) (idx := u) (bound := m) hu_len hu_mem
  have hltuj := ltPrefixExpr_spec (n := n) (B := B) (K := S) (idx := u) (bound := j) hu_len hu_mem
  have hltvj := ltPrefixExpr_spec (n := n) (B := B) (K := S) (idx := v) (bound := j) hv_len hv_mem
  have hopw : ∀ t < 5, (rOp[t]?).getD 0 < B := fun t ht => by
    have hts : t < rOp.length := hop_len ▸ ht
    rw [List.getElem?_eq_getElem hts, Option.getD_some]
    exact hop_mem _ (List.getElem_mem hts)
  refine ⟨⟨hopw 0 (by omega), ⟨hopw 1 (by omega), ⟨⟨hopw 2 (by omega), hltm.1⟩,
    ⟨⟨hopw 3 (by omega), hltuj.1⟩, ⟨hopw 4 (by omega), ⟨hltuj.1, hltvj.1⟩⟩⟩⟩⟩⟩, ?_, ?_⟩
  · dsimp only [gateValidExpr, WExpr.cost]; omega
  · intro z vals hop hu hv honeOp honeU honeV
    dsimp only [gateValidExpr, WExpr.eval]
    rw [honeOp.2 0 (by omega), honeOp.2 1 (by omega), honeOp.2 2 (by omega),
      honeOp.2 3 (by omega), honeOp.2 4 (by omega),
      hltm.2.2 z vals hu honeU, hltuj.2.2 z vals hu honeU, hltvj.2.2 z vals hv honeV]
    match op with
    | 0 | 1 | 2 | 3 | 4 => simp [OracleCircuit.Gate.valid]
    | _ + 5 => omega

attribute [local irreducible] gateValidExpr

private def gateOfTriple (op u v : Nat) : OracleCircuit.Gate :=
  match op with | 0 => .falsum | 1 => .verum | 2 => .input u | 3 => .neg u | _ => .conj u v

private def opCostOf (op : Nat) : Nat :=
  match op with | 0 | 1 => 3 | 2 | 3 => 4 | _ => 5

private theorem gateCostSub_arith (act : Bool) (op u v k : Nat) (hop : op < 5) :
    let opCost := opCostOf op
    let k1 := if act then k - opCost else k
    let k2 := if (act && decide (2 ≤ op)) = true then k1 - u else k1
    let k3 := if (act && decide (op = 4)) = true then k2 - v else k2
    let gt : OracleCircuit.Gate := gateOfTriple op u v
    (((if act then decide (opCost ≤ k) else true) &&
      ((if (act && decide (2 ≤ op)) = true then decide (u ≤ k1) else true) &&
        (if (act && decide (op = 4)) = true then decide (v ≤ k2) else true))) =
      (if act then decide ((OracleCircuit.encodeGate gt).length ≤ k) else true)) ∧
    (k3 = (if act then k - (OracleCircuit.encodeGate gt).length else k)) := by
  dsimp only [gateOfTriple, opCostOf]
  cases act
  · simp
  · rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4) with rfl | rfl | rfl | rfl | rfl
    · simp [OracleCircuit.encodeGate]
    · simp [OracleCircuit.encodeGate]
    · simp only [Bool.true_and, ↓reduceIte, OracleCircuit.encodeGate, List.length_append,
        List.length_cons, List.length_nil, OracleCircuit.unary_length]
      have h2 : decide (2 ≤ 2) = true := rfl
      have h4 : decide (2 = 4) = false := rfl
      simp only [h2, h4, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
      constructor
      · apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      · omega
    · simp only [Bool.true_and, ↓reduceIte, OracleCircuit.encodeGate, List.length_append,
        List.length_cons, List.length_nil, OracleCircuit.unary_length]
      have h2 : decide (2 ≤ 3) = true := rfl
      have h4 : decide (3 = 4) = false := rfl
      simp only [h2, h4, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
      constructor
      · apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      · omega
    · simp only [Bool.true_and, ↓reduceIte, OracleCircuit.encodeGate, List.length_append,
        List.length_cons, List.length_nil, OracleCircuit.unary_length]
      have h2 : decide (2 ≤ 4) = true := rfl
      simp only [h2, decide_true, ↓reduceIte]
      constructor
      · apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      · omega

private theorem decodeGateSlot_eq_match (S j : Nat) (w : Word) :
    let off := KannanTheorem.gateSlotOff S j
    let op := KannanTheorem.pickIdx 5 w off
    let u := KannanTheorem.pickIdx S w (off + 5)
    let v := KannanTheorem.pickIdx S w (off + 5 + S)
    KannanTheorem.decodeGateSlot S w j = gateOfTriple op u v := by
  dsimp only [gateOfTriple]
  unfold KannanTheorem.decodeGateSlot
  dsimp only
  have h5 : KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) < 5 :=
    KannanTheorem.pickIdx_lt (by omega) w _
  rcases (by omega : KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) = 0 ∨
    KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) = 1 ∨
    KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) = 2 ∨
    KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) = 3 ∨
    KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) = 4) with h | h | h | h | h <;> simp [h]

private def emitWitnessGateStep (m S j : Nat) (gs : List OracleCircuit.Gate)
    (rG : List Nat) (okWire : Nat) (rem : List Nat) :
    List OracleCircuit.Gate × Nat × List Nat :=
  let W := KannanTheorem.synthWitnessLen S
  let off := KannanTheorem.gateSlotOff S j
  let rOp := emitWExprList gs (pickIdxExprs 0 W off 5)
  let rU := emitWExprList rOp.1 (pickIdxExprs 0 W (off + 5) S)
  let rV := emitWExprList rU.1 (pickIdxExprs 0 W (off + 5 + S) S)
  let cOpExprs : List WExpr :=
    [.const false, .const false, .const false,
     .or (.wire ((rOp.2[0]?).getD 0)) (.wire ((rOp.2[1]?).getD 0)),
     .or (.wire ((rOp.2[2]?).getD 0)) (.wire ((rOp.2[3]?).getD 0)),
     .wire ((rOp.2[4]?).getD 0)]
  let rCOp := emitWExprList rV.1 cOpExprs
  let actJ : WExpr := .neg (ltPrefixExpr rG j)
  let gOk : WExpr := .or (.neg actJ) (gateValidExpr rOp.2 rU.2 rV.2 m j)
  let rGOk := emitWExpr rCOp.1 gOk
  let actU : WExpr := .and actJ (.or (.wire ((rOp.2[2]?).getD 0))
    (.or (.wire ((rOp.2[3]?).getD 0)) (.wire ((rOp.2[4]?).getD 0))))
  let rActU := emitWExpr rGOk.1 actU
  let actV : WExpr := .and actJ (.wire ((rOp.2[4]?).getD 0))
  let rActV := emitWExpr rActU.1 actV
  let rActJ := emitWExpr rActV.1 actJ
  let s1 := emitSubUnary rActJ.1 rem rCOp.2 rActJ.2 S
  let s2 := emitSubUnary s1.1 s1.2.2 rU.2 rActU.2 S
  let s3 := emitSubUnary s2.1 s2.2.2 rV.2 rActV.2 S
  let okAll : WExpr := .and (.wire okWire) (.and (.wire rGOk.2)
    (.and (.wire s1.2.1) (.and (.wire s2.2.1) (.wire s3.2.1))))
  let rOkAll := emitWExpr s3.1 okAll
  (rOkAll.1, rOkAll.2, s3.2.2)

private theorem emitWitnessGateStep_spec {m S j : Nat}
    (hm7 : m + 7 ≤ S)
    (gs : List OracleCircuit.Gate) (rG : List Nat) (okWire : Nat) (rem : List Nat)
    (hwf : PureGatesWF (KannanTheorem.synthWitnessLen S) gs)
    (hrG_len : rG.length = S) (hrG_mem : ∀ u ∈ rG, u < gs.length)
    (hok_mem : okWire < gs.length)
    (hrem_len : rem.length = S) (hrem_mem : ∀ u ∈ rem, u < gs.length) :
    let W := KannanTheorem.synthWitnessLen S
    let res := emitWitnessGateStep m S j gs rG okWire rem
    PureGatesWF W res.1 ∧
    (∃ suf, res.1 = gs ++ suf) ∧
    res.1.length ≤ gs.length + 50 * (S + 6) ^ 2 + 120 * (S + 6) ∧
    res.2.1 < res.1.length ∧
    res.2.2.length = S ∧
    (∀ u ∈ res.2.2, u < res.1.length) ∧
    (∀ w : Word, w.length = W →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w gs []) okWire = false →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w res.1 []) res.2.1 = false) ∧
    ∀ (w : Word) (G₀ k : Nat), w.length = W →
      let vals0 := OracleCircuit.evalGates emptyOracle w gs []
      let vals1 := OracleCircuit.evalGates emptyOracle w res.1 []
      G₀ < S → wireOneHot S vals0 rG G₀ → k ≤ S → UnaryRem S k vals0 rem →
      let gt := KannanTheorem.decodeGateSlot S w j
      let active := decide (j < G₀ + 1)
      let ok0 := OracleCircuit.lookup vals0 okWire
      let costJ := (OracleCircuit.encodeGate gt).length
      OracleCircuit.lookup vals1 res.2.1 =
        (ok0 && (if active then decide (gt.valid m j = true) && decide (costJ ≤ k) else true)) ∧
      (OracleCircuit.lookup vals1 res.2.1 = true →
        (if active then costJ ≤ k else True) ∧
        UnaryRem S (if active then k - costJ else k) vals1 res.2.2) := by
  unfold emitWitnessGateStep
  extract_lets W off rOp rU rV cOpExprs rCOp actJ gOk rGOk actU rActU actV rActV rActJ s1 s2 s3 okAll rOkAll
  dsimp only
  have hSpos : 0 < S := by omega
  have hpOp := pickIdxExprs_spec 0 W off 5 (by omega)
  have hpU := pickIdxExprs_spec 0 W (off + 5) S hSpos
  have hpV := pickIdxExprs_spec 0 W (off + 5 + S) S hSpos
  have hOp_wf : ∀ e ∈ pickIdxExprs 0 W off 5, e.wf W gs.length := fun e he =>
    wExpr_wf_mono (Nat.zero_le _) (by simpa only [Nat.zero_add] using hpOp.2.1 e he)
  obtain ⟨hwf1, hsuf1, hlen1, hmem1, hcost1, hev1⟩ :=
    emitWExprList_spec W _ gs (3 * 5 + 10) hwf hOp_wf hpOp.2.2.1
  have hU_wf : ∀ e ∈ pickIdxExprs 0 W (off + 5) S, e.wf W rOp.1.length := fun e he =>
    wExpr_wf_mono (Nat.zero_le _) (by simpa only [Nat.zero_add] using hpU.2.1 e he)
  obtain ⟨hwf2, hsuf2, hlen2, hmem2, hcost2, hev2⟩ :=
    emitWExprList_spec W _ rOp.1 (3 * S + 10) hwf1 hU_wf hpU.2.2.1
  have hV_wf : ∀ e ∈ pickIdxExprs 0 W (off + 5 + S) S, e.wf W rU.1.length := fun e he =>
    wExpr_wf_mono (Nat.zero_le _) (by simpa only [Nat.zero_add] using hpV.2.1 e he)
  obtain ⟨hwf3, hsuf3, hlen3, hmem3, hcost3, hev3⟩ :=
    emitWExprList_spec W _ rU.1 (3 * S + 10) hwf2 hV_wf hpV.2.2.1
  have hOp_ext3 : ∀ u ∈ rOp.2, u < rV.1.length := fun u hu =>
    lt_length_of_suffix (suffix_trans hsuf2 hsuf3) (hmem1 u hu)
  have hU_ext3 : ∀ u ∈ rU.2, u < rV.1.length := fun u hu =>
    lt_length_of_suffix hsuf3 (hmem2 u hu)
  have hOp_len3 : rOp.2.length = 5 := hlen1.trans hpOp.1
  have hcOp_wf : ∀ e ∈ cOpExprs, e.wf W rV.1.length := fun e he => by
    have hop_lt : ∀ t < 5, (rOp.2[t]?).getD 0 < rV.1.length := fun t ht => by
      have hts : t < rOp.2.length := hOp_len3 ▸ ht
      rw [List.getElem?_eq_getElem hts, Option.getD_some]
      exact hOp_ext3 _ (List.getElem_mem hts)
    simp only [cOpExprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · exact ⟨hop_lt 0 (by omega), hop_lt 1 (by omega)⟩
    · exact ⟨hop_lt 2 (by omega), hop_lt 3 (by omega)⟩
    · exact hop_lt 4 (by omega)
  have hcOp_c : ∀ e ∈ cOpExprs, e.cost ≤ 4 := fun e he => by
    simp only [cOpExprs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [WExpr.cost]
  obtain ⟨hwf4, hsuf4, hlen4, hmem4, hcost4, hev4⟩ :=
    emitWExprList_spec W cOpExprs rV.1 4 hwf3 hcOp_wf hcOp_c
  have hrG_ext4 : ∀ u ∈ rG, u < rCOp.1.length := fun u hu =>
    lt_length_of_suffix (suffix_trans hsuf1 (suffix_trans hsuf2 (suffix_trans hsuf3 hsuf4))) (hrG_mem u hu)
  have hOp_ext4 : ∀ u ∈ rOp.2, u < rCOp.1.length := fun u hu =>
    lt_length_of_suffix hsuf4 (hOp_ext3 u hu)
  have hU_ext4 : ∀ u ∈ rU.2, u < rCOp.1.length := fun u hu =>
    lt_length_of_suffix hsuf4 (hU_ext3 u hu)
  have hV_ext4 : ∀ u ∈ rV.2, u < rCOp.1.length := fun u hu =>
    lt_length_of_suffix hsuf4 (hmem3 u hu)
  have hltG := ltPrefixExpr_spec (n := W) (B := rCOp.1.length) (K := S) (idx := 0) (bound := j)
    hrG_len hrG_ext4
  have hgv := gateValidExpr_spec (n := W) (B := rCOp.1.length) (S := S) (op := 0) (u := 0) (v := 0)
    (m := m) (j := j) hOp_len3 (hlen2.trans hpU.1) (hlen3.trans hpV.1) hOp_ext4 hU_ext4 hV_ext4
  obtain ⟨hwf5, hsuf5, hcost5, hout5, hev5⟩ :=
    emitWExpr_spec W gOk rCOp.1 hwf4 ⟨hltG.1, hgv.1⟩
  have hOp_ext5 : ∀ u ∈ rOp.2, u < rGOk.1.length := fun u hu =>
    lt_length_of_suffix hsuf5 (hOp_ext4 u hu)
  have hrG_ext5 : ∀ u ∈ rG, u < rGOk.1.length := fun u hu =>
    lt_length_of_suffix hsuf5 (hrG_ext4 u hu)
  have hltG5 := ltPrefixExpr_spec (n := W) (B := rGOk.1.length) (K := S) (idx := 0) (bound := j)
    hrG_len hrG_ext5
  have hop_lt5 : ∀ t < 5, (rOp.2[t]?).getD 0 < rGOk.1.length := fun t ht => by
    have hts : t < rOp.2.length := hOp_len3 ▸ ht
    rw [List.getElem?_eq_getElem hts, Option.getD_some]
    exact hOp_ext5 _ (List.getElem_mem hts)
  obtain ⟨hwf6, hsuf6, hcost6, hout6, hev6⟩ := emitWExpr_spec W actU rGOk.1 hwf5
    ⟨hltG5.1, ⟨hop_lt5 2 (by omega), ⟨hop_lt5 3 (by omega), hop_lt5 4 (by omega)⟩⟩⟩
  have hOp_ext6 : ∀ u ∈ rOp.2, u < rActU.1.length := fun u hu =>
    lt_length_of_suffix hsuf6 (hOp_ext5 u hu)
  have hrG_ext6 : ∀ u ∈ rG, u < rActU.1.length := fun u hu =>
    lt_length_of_suffix hsuf6 (hrG_ext5 u hu)
  have hltG6 := ltPrefixExpr_spec (n := W) (B := rActU.1.length) (K := S) (idx := 0) (bound := j)
    hrG_len hrG_ext6
  have hop4_lt6 : (rOp.2[4]?).getD 0 < rActU.1.length := by
    have h4s : 4 < rOp.2.length := hOp_len3 ▸ (by omega)
    rw [List.getElem?_eq_getElem h4s, Option.getD_some]
    exact hOp_ext6 _ (List.getElem_mem h4s)
  obtain ⟨hwf7, hsuf7, hcost7, hout7, hev7⟩ := emitWExpr_spec W actV rActU.1 hwf6 ⟨hltG6.1, hop4_lt6⟩
  have hrG_ext7 : ∀ u ∈ rG, u < rActV.1.length := fun u hu =>
    lt_length_of_suffix hsuf7 (hrG_ext6 u hu)
  have hltG7 := ltPrefixExpr_spec (n := W) (B := rActV.1.length) (K := S) (idx := 0) (bound := j)
    hrG_len hrG_ext7
  obtain ⟨hwf8, hsuf8, hcost8, hout8, hev8⟩ := emitWExpr_spec W actJ rActV.1 hwf7 hltG7.1
  have h48_base : ∃ suf, rActJ.1 = rCOp.1 ++ suf :=
    suffix_trans hsuf5 (suffix_trans hsuf6 (suffix_trans hsuf7 hsuf8))
  have hrem_ext8 : ∀ u ∈ rem, u < rActJ.1.length := fun u hu =>
    lt_length_of_suffix (suffix_trans hsuf1 (suffix_trans hsuf2 (suffix_trans hsuf3 (suffix_trans hsuf4 h48_base)))) (hrem_mem u hu)
  have hcOp_ext8 : ∀ u ∈ rCOp.2, u < rActJ.1.length := fun u hu =>
    lt_length_of_suffix h48_base (hmem4 u hu)
  have hU_ext8 : ∀ u ∈ rU.2, u < rActJ.1.length := fun u hu =>
    lt_length_of_suffix h48_base (hU_ext4 u hu)
  have hV_ext8 : ∀ u ∈ rV.2, u < rActJ.1.length := fun u hu =>
    lt_length_of_suffix h48_base (hV_ext4 u hu)
  have hactU_ext8 : rActU.2 < rActJ.1.length :=
    lt_length_of_suffix (suffix_trans hsuf7 hsuf8) hout6
  have hactV_ext8 : rActV.2 < rActJ.1.length :=
    lt_length_of_suffix hsuf8 hout7
  have hs1 := emitSubUnary_spec (n := W) (S := S) (K := 6)
    rActJ.1 rem rCOp.2 rActJ.2 hwf8 hrem_len (hlen4.trans (by simp [cOpExprs])) (by omega)
    hrem_ext8 hcOp_ext8 hout8
  have hU_ext9 : ∀ u ∈ rU.2, u < s1.1.length := fun u hu =>
    lt_length_of_suffix hs1.2.1 (hU_ext8 u hu)
  have hV_ext9 : ∀ u ∈ rV.2, u < s1.1.length := fun u hu =>
    lt_length_of_suffix hs1.2.1 (hV_ext8 u hu)
  have hactU_ext9 : rActU.2 < s1.1.length :=
    lt_length_of_suffix hs1.2.1 hactU_ext8
  have hactV_ext9 : rActV.2 < s1.1.length :=
    lt_length_of_suffix hs1.2.1 hactV_ext8
  have hs2 := emitSubUnary_spec (n := W) (S := S) (K := S)
    s1.1 s1.2.2 rU.2 rActU.2 hs1.1 hs1.2.2.2.2.1 (hlen2.trans hpU.1) hSpos
    hs1.2.2.2.2.2.1 hU_ext9 hactU_ext9
  have hV_ext10 : ∀ u ∈ rV.2, u < s2.1.length := fun u hu =>
    lt_length_of_suffix hs2.2.1 (hV_ext9 u hu)
  have hactV_ext10 : rActV.2 < s2.1.length :=
    lt_length_of_suffix hs2.2.1 hactV_ext9
  have hs3 := emitSubUnary_spec (n := W) (S := S) (K := S)
    s2.1 s2.2.2 rV.2 rActV.2 hs2.1 hs2.2.2.2.2.1 (hlen3.trans hpV.1) hSpos
    hs2.2.2.2.2.2.1 hV_ext10 hactV_ext10
  have h8_s3 : ∃ suf, s3.1 = rActJ.1 ++ suf :=
    suffix_trans hs1.2.1 (suffix_trans hs2.2.1 hs3.2.1)
  have hok_ext : okWire < s3.1.length :=
    lt_length_of_suffix (suffix_trans hsuf1 (suffix_trans hsuf2 (suffix_trans hsuf3 (suffix_trans hsuf4 (suffix_trans h48_base h8_s3))))) hok_mem
  have hrGOk_ext : rGOk.2 < s3.1.length :=
    lt_length_of_suffix (suffix_trans hsuf6 (suffix_trans hsuf7 (suffix_trans hsuf8 h8_s3))) hout5
  have hs1ok_ext : s1.2.1 < s3.1.length :=
    lt_length_of_suffix (suffix_trans hs2.2.1 hs3.2.1) hs1.2.2.2.1
  have hs2ok_ext : s2.2.1 < s3.1.length :=
    lt_length_of_suffix hs3.2.1 hs2.2.2.2.1
  obtain ⟨hwfF, hsufF, hcostF, houtF, hevF⟩ := emitWExpr_spec W okAll s3.1 hs3.1
    ⟨hok_ext, ⟨hrGOk_ext, ⟨hs1ok_ext, ⟨hs2ok_ext, hs3.2.2.2.1⟩⟩⟩⟩
  have hsuf_tot : ∃ suf, rOkAll.1 = gs ++ suf :=
    suffix_trans hsuf1 (suffix_trans hsuf2 (suffix_trans hsuf3 (suffix_trans hsuf4 (suffix_trans h48_base (suffix_trans h8_s3 hsufF)))))
  have hrem_fin_mem : ∀ u ∈ s3.2.2, u < rOkAll.1.length := fun u hu =>
    lt_length_of_suffix hsufF (hs3.2.2.2.2.2.1 u hu)
  have hlen_tot : rOkAll.1.length ≤ gs.length + 50 * (S + 6) ^ 2 + 120 * (S + 6) := by
    rw [hpOp.1] at hcost1; rw [hpU.1] at hcost2; rw [hpV.1] at hcost3
    have hlen_c : cOpExprs.length = 6 := rfl
    rw [hlen_c] at hcost4
    have hc5 : gOk.cost ≤ 25 * S + 37 := by
      have h1 : (ltPrefixExpr rG j).cost ≤ 5 * S + 1 := hltG.2.1
      have h2 : (gateValidExpr rOp.2 rU.2 rV.2 m j).cost ≤ 20 * S + 30 := hgv.2.1
      dsimp only [gOk, actJ, WExpr.cost]; clear * - h1 h2; omega
    have hc6 : actU.cost ≤ 5 * S + 15 := by
      have h1 := hltG5.2.1; dsimp only [actU, actJ, WExpr.cost]; clear * - h1; omega
    have hc7 : actV.cost ≤ 5 * S + 5 := by
      have h1 := hltG6.2.1; dsimp only [actV, actJ, WExpr.cost]; clear * - h1; omega
    have hc8 : actJ.cost ≤ 5 * S + 2 := by
      have h1 := hltG7.2.1; dsimp only [actJ, WExpr.cost]; clear * - h1; omega
    have hs1c : s1.1.length ≤ rActJ.1.length + (S + 1) * (6 * 6 + 15) := hs1.2.2.1
    have hs2c : s2.1.length ≤ s1.1.length + (S + 1) * (6 * S + 15) := hs2.2.2.1
    have hs3c : s3.1.length ≤ s2.1.length + (S + 1) * (6 * S + 15) := hs3.2.2.1
    have hokc : okAll.cost ≤ 4 := by dsimp only [okAll, WExpr.cost]; clear * -; omega
    have h1l : rOp.1.length ≤ gs.length + 5 * (3 * 5 + 10) := hcost1
    have h2l : rU.1.length ≤ rOp.1.length + S * (3 * S + 10) := hcost2
    have h3l : rV.1.length ≤ rU.1.length + S * (3 * S + 10) := hcost3
    have h4l : rCOp.1.length ≤ rV.1.length + 6 * 4 := hcost4
    have h5l : rGOk.1.length ≤ rCOp.1.length + gOk.cost := hcost5
    have h6l : rActU.1.length ≤ rGOk.1.length + actU.cost := hcost6
    have h7l : rActV.1.length ≤ rActU.1.length + actV.cost := hcost7
    have h8l : rActJ.1.length ≤ rActV.1.length + actJ.cost := hcost8
    have hFl : rOkAll.1.length ≤ s3.1.length + okAll.cost := hcostF
    have hsq1 : (S + 1) * (6 * S + 15) ≤ 6 * (S + 6) ^ 2 := by
      have h : (S + 1) * (6 * S + 15) ≤ (S + 6) * (6 * (S + 6)) := Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.pow_two]; exact (show (S + 6) * (6 * (S + 6)) = 6 * ((S + 6) * (S + 6)) by ac_rfl) ▸ h
    have hsq2 : (S + 1) * (6 * 6 + 15) ≤ 51 * (S + 6) := by clear * -; omega
    have hsq3 : S * (3 * S + 10) ≤ 3 * (S + 6) ^ 2 + 10 * (S + 6) := by
      have h : S * (3 * S + 10) ≤ (S + 6) * (3 * (S + 6)) := Nat.mul_le_mul (by omega) (by omega)
      have he : (S + 6) * (3 * (S + 6)) = 3 * (S + 6) ^ 2 := by rw [Nat.pow_two]; ac_rfl
      exact Nat.le_trans (he ▸ h) (Nat.le_add_right _ _)
    clear * - h1l h2l h3l h4l h5l h6l h7l h8l hs1c hs2c hs3c hFl hc5 hc6 hc7 hc8 hokc hsq1 hsq2 hsq3
    omega
  refine ⟨hwfF, hsuf_tot, hlen_tot, houtF, hs3.2.2.2.2.1, hrem_fin_mem, ?_, fun w G₀ k hw => ?_⟩
  · intro w _ hok_f
    have hsub : ∃ suf, s3.1 = gs ++ suf :=
      suffix_trans hsuf1 (suffix_trans hsuf2 (suffix_trans hsuf3 (suffix_trans hsuf4 (suffix_trans h48_base h8_s3))))
    have hok0_eq : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w s3.1 []) okWire =
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w gs []) okWire :=
      evalGates_pure_prefix_ex w hsub hok_mem
    change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w (emitWExpr s3.1 okAll).1 []) (emitWExpr s3.1 okAll).2 = false
    rw [hevF w]
    dsimp only [okAll, WExpr.eval]
    rw [hok0_eq, hok_f]; rfl
  intro hG0 honeG hkS hrem
  let vals0 := OracleCircuit.evalGates emptyOracle w gs []
  let vals1 := OracleCircuit.evalGates emptyOracle w rOp.1 []
  let vals2 := OracleCircuit.evalGates emptyOracle w rU.1 []
  let vals3 := OracleCircuit.evalGates emptyOracle w rV.1 []
  let vals4 := OracleCircuit.evalGates emptyOracle w rCOp.1 []
  let vals5 := OracleCircuit.evalGates emptyOracle w rGOk.1 []
  let vals6 := OracleCircuit.evalGates emptyOracle w rActU.1 []
  let vals7 := OracleCircuit.evalGates emptyOracle w rActV.1 []
  let vals8 := OracleCircuit.evalGates emptyOracle w rActJ.1 []
  let valss1 := OracleCircuit.evalGates emptyOracle w s1.1 []
  let valss2 := OracleCircuit.evalGates emptyOracle w s2.1 []
  let valss3 := OracleCircuit.evalGates emptyOracle w s3.1 []
  let op := KannanTheorem.pickIdx 5 w off
  let u := KannanTheorem.pickIdx S w (off + 5)
  let v := KannanTheorem.pickIdx S w (off + 5 + S)
  have hop_lt5 : op < 5 := KannanTheorem.pickIdx_lt (by omega) w off
  have hu_ltS : u < S := KannanTheorem.pickIdx_lt hSpos w (off + 5)
  have hv_ltS : v < S := KannanTheorem.pickIdx_lt hSpos w (off + 5 + S)
  have honeOp1 : wireOneHot 5 vals1 rOp.2 op :=
    emitPickOneHot_wireOneHot (by omega) gs hwf w hw
  have honeU2 : wireOneHot S vals2 rU.2 u :=
    emitPickOneHot_wireOneHot hSpos rOp.1 hwf1 w hw
  have honeV3 : wireOneHot S vals3 rV.2 v :=
    emitPickOneHot_wireOneHot hSpos rU.1 hwf2 w hw
  have honeOp3 : wireOneHot 5 vals3 rOp.2 op :=
    wireOneHot_mono (suffix_trans hsuf2 hsuf3) hmem1 w honeOp1
  let opCost := opCostOf op
  have hopCost_lt : opCost < 6 := by
    dsimp only [opCost, opCostOf]; rcases (by clear * - hop_lt5; omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4) with h | h | h | h | h <;> rw [h] <;> decide
  have honeCOp4 : wireOneHot 6 vals4 rCOp.2 opCost := by
    refine ⟨hlen4, fun r hr => ?_⟩
    rw [show vals4 = OracleCircuit.evalGates emptyOracle w rCOp.1 [] from rfl]
    rw [hev4 w r hr]
    rcases (by clear * - hr; omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [cOpExprs, List.getElem_cons_zero, WExpr.eval]
      rcases (by clear * - hop_lt5; omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4) with h | h | h | h | h <;> (simp only [opCost, opCostOf, h]; rfl)
    · simp only [cOpExprs, List.getElem_cons_succ, List.getElem_cons_zero, WExpr.eval]
      rcases (by clear * - hop_lt5; omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4) with h | h | h | h | h <;> (simp only [opCost, opCostOf, h]; rfl)
    · simp only [cOpExprs, List.getElem_cons_succ, List.getElem_cons_zero, WExpr.eval]
      rcases (by clear * - hop_lt5; omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4) with h | h | h | h | h <;> (simp only [opCost, opCostOf, h]; rfl)
    · simp only [cOpExprs, List.getElem_cons_succ, List.getElem_cons_zero, WExpr.eval]
      rw [honeOp3.2 0 (by decide), honeOp3.2 1 (by decide)]
      rcases (by clear * - hop_lt5; omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4) with h | h | h | h | h <;> (simp only [opCost, opCostOf, h]; rfl)
    · simp only [cOpExprs, List.getElem_cons_succ, List.getElem_cons_zero, WExpr.eval]
      rw [honeOp3.2 2 (by decide), honeOp3.2 3 (by decide)]
      rcases (by clear * - hop_lt5; omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4) with h | h | h | h | h <;> (simp only [opCost, opCostOf, h]; rfl)
    · simp only [cOpExprs, List.getElem_cons_succ, List.getElem_cons_zero, WExpr.eval]
      rw [honeOp3.2 4 (by decide)]
      rcases (by clear * - hop_lt5; omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4) with h | h | h | h | h <;> (simp only [opCost, opCostOf, h]; try rfl)
  have h14 : ∃ suf, rCOp.1 = gs ++ suf :=
    suffix_trans hsuf1 (suffix_trans hsuf2 (suffix_trans hsuf3 hsuf4))
  have h24 : ∃ suf, rCOp.1 = rOp.1 ++ suf :=
    suffix_trans hsuf2 (suffix_trans hsuf3 hsuf4)
  have h34 : ∃ suf, rCOp.1 = rU.1 ++ suf :=
    suffix_trans hsuf3 hsuf4
  have honeG4 : wireOneHot S vals4 rG G₀ := wireOneHot_mono h14 hrG_mem w honeG
  have honeOp4 : wireOneHot 5 vals4 rOp.2 op := wireOneHot_mono h24 hmem1 w honeOp1
  have honeU4 : wireOneHot S vals4 rU.2 u := wireOneHot_mono h34 hmem2 w honeU2
  have honeV4 : wireOneHot S vals4 rV.2 v := wireOneHot_mono hsuf4 hmem3 w honeV3
  have hrem4 : UnaryRem S k vals4 rem := unaryRem_mono h14 hrem_mem w hrem
  have hok0_4 : OracleCircuit.lookup vals4 okWire = OracleCircuit.lookup vals0 okWire :=
    evalGates_pure_prefix_ex w h14 hok_mem
  let act := decide (j < G₀ + 1)
  have hact_eq : ∀ {gs'} (hmG : ∀ z ∈ rG, z < gs'.length)
      (hone' : wireOneHot S (OracleCircuit.evalGates emptyOracle w gs' []) rG G₀),
      actJ.eval w (OracleCircuit.evalGates emptyOracle w gs' []) = act := fun {gs'} hmG hone' => by
    dsimp only [actJ, WExpr.eval]
    rw [(ltPrefixExpr_spec (n := W) (B := gs'.length) (K := S) (idx := G₀) (bound := j) hrG_len hmG).2.2 w _ hG0 hone']
    dsimp only [act]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega
  have hrGOk_val : OracleCircuit.lookup vals5 rGOk.2 =
      (if act then decide ((KannanTheorem.decodeGateSlot S w j).valid m j = true) else true) := by
    change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w (emitWExpr rCOp.1 gOk).1 []) (emitWExpr rCOp.1 gOk).2 = _
    rw [hev5 w]
    dsimp only [gOk, WExpr.eval]
    have hgv_ev := (gateValidExpr_spec (n := W) (B := rCOp.1.length) (S := S) (op := op) (u := u) (v := v)
      (m := m) (j := j) hOp_len3 (hlen2.trans hpU.1) (hlen3.trans hpV.1) hOp_ext4 hU_ext4 hV_ext4).2.2
    rw [hact_eq hrG_ext4 honeG4, hgv_ev w vals4 hop_lt5 hu_ltS hv_ltS honeOp4 honeU4 honeV4]
    cases act
    · rfl
    · simp only [Bool.not_true, Bool.false_or, ↓reduceIte, Bool.decide_eq_true]
      unfold KannanTheorem.decodeGateSlot
      dsimp only [op, u, v, off]
      have hop_lt5' : KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) < 5 := hop_lt5
      rcases (by clear * - hop_lt5'; omega : KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) = 0 ∨
        KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) = 1 ∨
        KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) = 2 ∨
        KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) = 3 ∨
        KannanTheorem.pickIdx 5 w (KannanTheorem.gateSlotOff S j) = 4) with h | h | h | h | h <;> simp only [h]
  have honeG5 : wireOneHot S vals5 rG G₀ := wireOneHot_mono hsuf5 hrG_ext4 w honeG4
  have honeOp5 : wireOneHot 5 vals5 rOp.2 op := wireOneHot_mono hsuf5 hOp_ext4 w honeOp4
  have hrActU_val : OracleCircuit.lookup vals6 rActU.2 =
      (act && decide (2 ≤ op)) := by
    change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w (emitWExpr rGOk.1 actU).1 []) (emitWExpr rGOk.1 actU).2 = _
    rw [hev6 w]
    dsimp only [actU, WExpr.eval]
    rw [hact_eq hrG_ext5 honeG5, honeOp5.2 2 (by omega), honeOp5.2 3 (by omega), honeOp5.2 4 (by omega)]
    rcases (by clear * - hop_lt5; omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4) with h | h | h | h | h <;> (rw [h]; rfl)
  have honeG6 : wireOneHot S vals6 rG G₀ := wireOneHot_mono hsuf6 hrG_ext5 w honeG5
  have honeOp6 : wireOneHot 5 vals6 rOp.2 op := wireOneHot_mono hsuf6 hOp_ext5 w honeOp5
  have hrActV_val : OracleCircuit.lookup vals7 rActV.2 =
      (act && decide (op = 4)) := by
    change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w (emitWExpr rActU.1 actV).1 []) (emitWExpr rActU.1 actV).2 = _
    rw [hev7 w]
    dsimp only [actV, WExpr.eval]
    rw [hact_eq hrG_ext6 honeG6, honeOp6.2 4 (by omega)]
  have honeG7 : wireOneHot S vals7 rG G₀ := wireOneHot_mono hsuf7 hrG_ext6 w honeG6
  have hrActJ_val : OracleCircuit.lookup vals8 rActJ.2 = act := by
    change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w (emitWExpr rActV.1 actJ).1 []) (emitWExpr rActV.1 actJ).2 = _
    rw [hev8 w]; exact hact_eq hrG_ext7 honeG7
  have h58 : ∃ suf, rActJ.1 = rGOk.1 ++ suf :=
    suffix_trans hsuf6 (suffix_trans hsuf7 hsuf8)
  have h48 : ∃ suf, rActJ.1 = rCOp.1 ++ suf :=
    suffix_trans hsuf5 h58
  have hrem_ext4 : ∀ z ∈ rem, z < rCOp.1.length := fun z hz =>
    lt_length_of_suffix (suffix_trans hsuf1 (suffix_trans hsuf2 (suffix_trans hsuf3 hsuf4))) (hrem_mem z hz)
  have hrem8 : UnaryRem S k vals8 rem := unaryRem_mono h48 hrem_ext4 w hrem4
  have hcOp8 : wireOneHot 6 vals8 rCOp.2 opCost := wireOneHot_mono h48 hmem4 w honeCOp4
  have hs1res := hs1.2.2.2.2.2.2 w k opCost hopCost_lt hcOp8 hkS hrem8
  rw [hrActJ_val] at hs1res
  let k1 := if act then k - opCost else k
  have h8_s1 : ∃ suf, s1.1 = rActJ.1 ++ suf := hs1.2.1
  have h4_s1 : ∃ suf, s1.1 = rCOp.1 ++ suf := suffix_trans h48 h8_s1
  have honeU_s1 : wireOneHot S valss1 rU.2 u := wireOneHot_mono h4_s1 hU_ext4 w honeU4
  have h6_s1 : ∃ suf, s1.1 = rActU.1 ++ suf := suffix_trans hsuf7 (suffix_trans hsuf8 h8_s1)
  have hactU_s1 : OracleCircuit.lookup valss1 rActU.2 = (act && decide (2 ≤ op)) :=
    (evalGates_pure_prefix_ex w h6_s1 hout6).trans hrActU_val
  have hk1_le : k1 ≤ S := by dsimp only [k1]; split_ifs <;> omega
  have hs2res := hs2.2.2.2.2.2.2 w k1 u hu_ltS honeU_s1 hk1_le hs1res.2
  rw [hactU_s1] at hs2res
  let k2 := if (act && decide (2 ≤ op)) = true then k1 - u else k1
  have h4_s2 : ∃ suf, s2.1 = rCOp.1 ++ suf := suffix_trans h4_s1 hs2.2.1
  have honeV_s2 : wireOneHot S valss2 rV.2 v := wireOneHot_mono h4_s2 hV_ext4 w honeV4
  have h7_s2 : ∃ suf, s2.1 = rActV.1 ++ suf := suffix_trans hsuf8 (suffix_trans h8_s1 hs2.2.1)
  have hactV_s2 : OracleCircuit.lookup valss2 rActV.2 = (act && decide (op = 4)) :=
    (evalGates_pure_prefix_ex w h7_s2 hout7).trans hrActV_val
  have hk2_le : k2 ≤ S := by dsimp only [k2]; split_ifs <;> omega
  have hs3res := hs3.2.2.2.2.2.2 w k2 v hv_ltS honeV_s2 hk2_le hs2res.2
  rw [hactV_s2] at hs3res
  let k3 := if (act && decide (op = 4)) = true then k2 - v else k2
  have h_s3_s1 : ∃ suf, s3.1 = s1.1 ++ suf := suffix_trans hs2.2.1 hs3.2.1
  have h_s3_s2 : ∃ suf, s3.1 = s2.1 ++ suf := hs3.2.1
  have h4_s3 : ∃ suf, s3.1 = rCOp.1 ++ suf := suffix_trans h4_s2 h_s3_s2
  have h5_s3 : ∃ suf, s3.1 = rGOk.1 ++ suf :=
    suffix_trans hsuf6 (suffix_trans hsuf7 (suffix_trans hsuf8 (suffix_trans h8_s1 h_s3_s1)))
  have hok0_s3 : OracleCircuit.lookup valss3 okWire = OracleCircuit.lookup vals0 okWire :=
    (evalGates_pure_prefix_ex w h4_s3 (lt_length_of_suffix h14 hok_mem)).trans hok0_4
  have hrGOk_s3 : OracleCircuit.lookup valss3 rGOk.2 = OracleCircuit.lookup vals5 rGOk.2 :=
    evalGates_pure_prefix_ex w h5_s3 hout5
  have hs1ok_s3 : OracleCircuit.lookup valss3 s1.2.1 = OracleCircuit.lookup valss1 s1.2.1 :=
    evalGates_pure_prefix_ex w h_s3_s1 hs1.2.2.2.1
  have hs2ok_s3 : OracleCircuit.lookup valss3 s2.2.1 = OracleCircuit.lookup valss2 s2.2.1 :=
    evalGates_pure_prefix_ex w h_s3_s2 hs2.2.2.2.1
  have hrem_fin : UnaryRem S k3 (OracleCircuit.evalGates emptyOracle w rOkAll.1 []) s3.2.2 :=
    unaryRem_mono hsufF hs3.2.2.2.2.2.1 w hs3res.2
  have hok_all : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w rOkAll.1 []) rOkAll.2 =
      (OracleCircuit.lookup vals0 okWire &&
        (OracleCircuit.lookup vals5 rGOk.2 &&
          (OracleCircuit.lookup valss1 s1.2.1 &&
            (OracleCircuit.lookup valss2 s2.2.1 && OracleCircuit.lookup valss3 s3.2.1)))) := by
    change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w (emitWExpr s3.1 okAll).1 []) (emitWExpr s3.1 okAll).2 = _
    rw [hevF w]
    dsimp only [okAll, WExpr.eval]
    rw [hok0_s3, hrGOk_s3, hs1ok_s3, hs2ok_s3]
  have hgt_eq := decodeGateSlot_eq_match S j w
  dsimp only at hgt_eq
  have hpair := gateCostSub_arith act op u v k hop_lt5
  dsimp only at hpair
  rw [← hgt_eq] at hpair
  have hsub_eq : (OracleCircuit.lookup valss1 s1.2.1 &&
      (OracleCircuit.lookup valss2 s2.2.1 && OracleCircuit.lookup valss3 s3.2.1)) =
      (if act then decide ((OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w j)).length ≤ k) else true) := by
    rw [hs1res.1, hs2res.1, hs3res.1]; exact hpair.1
  have hfin_eq : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w rOkAll.1 []) rOkAll.2 =
      (OracleCircuit.lookup vals0 okWire &&
        (if act then decide ((KannanTheorem.decodeGateSlot S w j).valid m j = true) &&
          decide ((OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w j)).length ≤ k) else true)) := by
    rw [hok_all, hsub_eq, hrGOk_val]
    cases ha : act
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    · simp only [↓reduceIte]
  refine ⟨hfin_eq, fun htrue => ?_⟩
  have hk3_eq : k3 = (if act then k - (OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w j)).length else k) := hpair.2
  rw [hk3_eq] at hrem_fin
  rw [hfin_eq, Bool.and_eq_true] at htrue
  refine ⟨?_, hrem_fin⟩
  have h2 := htrue.2
  clear * - h2
  change if act = true then _ else _
  cases ha : act
  · simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [ha, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
    exact h2.2

attribute [local irreducible] emitWitnessGateStep

private def witnessValidityLoop (m S : Nat) (gs : List OracleCircuit.Gate) (rG : List Nat)
    (okWire : Nat) (rem : List Nat) : Nat → List OracleCircuit.Gate × Nat × List Nat
  | 0 => (gs, okWire, rem)
  | t + 1 =>
      let prev := witnessValidityLoop m S gs rG okWire rem t
      emitWitnessGateStep m S t prev.1 rG prev.2.1 prev.2.2

private theorem witnessValidityLoop_succ (m S : Nat) (gs : List OracleCircuit.Gate) (rG : List Nat)
    (okWire : Nat) (rem : List Nat) (t : Nat) :
    witnessValidityLoop m S gs rG okWire rem (t + 1) =
      emitWitnessGateStep m S t
        (witnessValidityLoop m S gs rG okWire rem t).1 rG
        (witnessValidityLoop m S gs rG okWire rem t).2.1
        (witnessValidityLoop m S gs rG okWire rem t).2.2 := rfl

private theorem witnessValidityLoop_spec {m S : Nat} (hm7 : m + 7 ≤ S)
    (gs : List OracleCircuit.Gate) (rG : List Nat) (okWire : Nat) (rem : List Nat)
    (hwf : PureGatesWF (KannanTheorem.synthWitnessLen S) gs)
    (hrG_len : rG.length = S) (hrG_mem : ∀ u ∈ rG, u < gs.length)
    (hok_mem : okWire < gs.length) (hrem_len : rem.length = S) (hrem_mem : ∀ u ∈ rem, u < gs.length) :
    ∀ t ≤ S,
      let res := witnessValidityLoop m S gs rG okWire rem t
      PureGatesWF (KannanTheorem.synthWitnessLen S) res.1 ∧
      (∃ suf, res.1 = gs ++ suf) ∧
      res.1.length ≤ gs.length + t * (50 * (S + 6) ^ 2 + 120 * (S + 6)) ∧
      res.2.1 < res.1.length ∧
      res.2.2.length = S ∧
      (∀ u ∈ res.2.2, u < res.1.length) ∧
      ∀ (w : Word) (G₀ k₀ : Nat), w.length = KannanTheorem.synthWitnessLen S →
        G₀ < S → wireOneHot S (OracleCircuit.evalGates emptyOracle w gs []) rG G₀ →
        k₀ ≤ S → UnaryRem S k₀ (OracleCircuit.evalGates emptyOracle w gs []) rem →
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w res.1 []) res.2.1 =
          (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w gs []) okWire &&
            decide ((∀ j < t, j < G₀ + 1 → (KannanTheorem.decodeGateSlot S w j).valid m j = true) ∧
              ((List.range (min t (G₀ + 1))).map fun j =>
                (OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w j)).length).sum ≤ k₀)) := by
  let W := KannanTheorem.synthWitnessLen S
  let stepCost := 50 * (S + 6) ^ 2 + 120 * (S + 6)
  have hinv : ∀ t ≤ S,
      let res := witnessValidityLoop m S gs rG okWire rem t
      PureGatesWF W res.1 ∧
      (∃ suf, res.1 = gs ++ suf) ∧
      res.1.length ≤ gs.length + t * stepCost ∧
      res.2.1 < res.1.length ∧
      res.2.2.length = S ∧
      (∀ u ∈ res.2.2, u < res.1.length) ∧
      ∀ (w : Word) (G₀ k₀ : Nat), w.length = W →
        G₀ < S → wireOneHot S (OracleCircuit.evalGates emptyOracle w gs []) rG G₀ →
        k₀ ≤ S → UnaryRem S k₀ (OracleCircuit.evalGates emptyOracle w gs []) rem →
        let used := ((List.range (min t (G₀ + 1))).map fun j =>
          (OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w j)).length).sum
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w res.1 []) res.2.1 =
          (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w gs []) okWire &&
            decide ((∀ j < t, j < G₀ + 1 → (KannanTheorem.decodeGateSlot S w j).valid m j = true) ∧
              used ≤ k₀)) ∧
        (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w res.1 []) res.2.1 = true →
          used ≤ k₀ ∧ UnaryRem S (k₀ - used) (OracleCircuit.evalGates emptyOracle w res.1 []) res.2.2) := by
    intro t
    induction t with
    | zero =>
        intro _
        refine ⟨hwf, ⟨[], (List.append_nil _).symm⟩, by simp [witnessValidityLoop], hok_mem, hrem_len, hrem_mem,
          fun w G₀ k₀ _ _ _ _ hrem => ?_⟩
        dsimp only
        simp only [witnessValidityLoop, Nat.zero_min, List.range_zero, List.map_nil, List.sum_nil,
          Nat.sub_zero]
        refine ⟨?_, fun _ => ⟨Nat.zero_le _, hrem⟩⟩
        rw [decide_eq_true ⟨fun j hj => by omega, Nat.zero_le _⟩, Bool.and_true]
    | succ t ih =>
        intro htS
        obtain ⟨hwfp, hsufp, hlenp, hokp, hrem_lp, hrem_mp, hwp⟩ := ih (Nat.le_of_lt htS)
        have hrG_extp : ∀ u ∈ rG, u < (witnessValidityLoop m S gs rG okWire rem t).1.length := fun u hu =>
          lt_length_of_suffix hsufp (hrG_mem u hu)
        have hstep := emitWitnessGateStep_spec (m := m) (S := S) (j := t) hm7
          (witnessValidityLoop m S gs rG okWire rem t).1 rG
          (witnessValidityLoop m S gs rG okWire rem t).2.1
          (witnessValidityLoop m S gs rG okWire rem t).2.2 hwfp hrG_len hrG_extp hokp hrem_lp hrem_mp
        refine ⟨hstep.1, suffix_trans hsufp hstep.2.1, ?_, hstep.2.2.2.1, hstep.2.2.2.2.1, hstep.2.2.2.2.2.1,
          fun w G₀ k₀ hw hG hone hk hrem => ?_⟩
        · rw [witnessValidityLoop_succ]
          exact Nat.le_trans hstep.2.2.1 (by
            have h1 := Nat.add_le_add_right hlenp stepCost
            rw [Nat.add_assoc, ← Nat.succ_mul t] at h1
            rw [Nat.add_assoc]
            exact h1)
        · dsimp only
          obtain ⟨hprev_eq, hprev_rem⟩ := hwp w G₀ k₀ hw hG hone hk hrem
          let usedPrev := ((List.range (min t (G₀ + 1))).map fun j =>
            (OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w j)).length).sum
          let usedNext := ((List.range (min (t + 1) (G₀ + 1))).map fun j =>
            (OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w j)).length).sum
          have honep : wireOneHot S (OracleCircuit.evalGates emptyOracle w (witnessValidityLoop m S gs rG okWire rem t).1 []) rG G₀ :=
            wireOneHot_mono hsufp hrG_mem w hone
          let act := decide (t < G₀ + 1)
          have hused_next : usedNext = usedPrev +
              if act then (OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w t)).length else 0 := by
            dsimp only [usedNext, usedPrev, act]
            by_cases hlt : t < G₀ + 1
            · have hmin1 : min t (G₀ + 1) = t := Nat.min_eq_left (Nat.le_of_lt hlt)
              have hmin2 : min (t + 1) (G₀ + 1) = t + 1 := Nat.min_eq_left hlt
              simp only [hlt, decide_true, ↓reduceIte, hmin1, hmin2, List.range_succ,
                List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
            · have hmin1 : min t (G₀ + 1) = G₀ + 1 := Nat.min_eq_right (by omega)
              have hmin2 : min (t + 1) (G₀ + 1) = G₀ + 1 := Nat.min_eq_right (by omega)
              simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, hmin1, hmin2, Nat.add_zero]
          cases hokp_val : OracleCircuit.lookup
              (OracleCircuit.evalGates emptyOracle w (witnessValidityLoop m S gs rG okWire rem t).1 [])
              (witnessValidityLoop m S gs rG okWire rem t).2.1 with
          | false =>
              have hfalse := hstep.2.2.2.2.2.2.1 w hw hokp_val
              have hnot : (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w gs []) okWire &&
                  decide ((∀ j < t + 1, j < G₀ + 1 → (KannanTheorem.decodeGateSlot S w j).valid m j = true) ∧
                    usedNext ≤ k₀)) = false := by
                cases h0 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w gs []) okWire
                · simp
                · rw [h0, Bool.true_and] at hprev_eq
                  rw [Bool.true_and]
                  rw [hokp_val] at hprev_eq
                  have hprev_f : decide ((∀ j < t, j < G₀ + 1 → (KannanTheorem.decodeGateSlot S w j).valid m j = true) ∧
                      usedPrev ≤ k₀) = false := hprev_eq.symm
                  simp only [decide_eq_false_iff_not, not_and, Nat.not_le] at hprev_f ⊢
                  intro hval_next
                  have hval_prev : ∀ j < t, j < G₀ + 1 → (KannanTheorem.decodeGateSlot S w j).valid m j = true :=
                    fun j hj hG => hval_next j (Nat.lt_succ_of_lt hj) hG
                  have hlt := hprev_f hval_prev
                  omega
              refine ⟨hfalse.trans hnot.symm, fun htr => by
                have htr' : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w
                  (emitWitnessGateStep m S t (witnessValidityLoop m S gs rG okWire rem t).1 rG
                    (witnessValidityLoop m S gs rG okWire rem t).2.1 (witnessValidityLoop m S gs rG okWire rem t).2.2).1 [])
                  (emitWitnessGateStep m S t (witnessValidityLoop m S gs rG okWire rem t).1 rG
                    (witnessValidityLoop m S gs rG okWire rem t).2.1 (witnessValidityLoop m S gs rG okWire rem t).2.2).2.1 = true := htr
                rw [hfalse] at htr'; exact Bool.noConfusion htr'⟩
          | true =>
              obtain ⟨hused_le, hrem_p⟩ := hprev_rem hokp_val
              have hkrem : k₀ - usedPrev ≤ S := by omega
              obtain ⟨hst_eq, hst_rem⟩ :=
                hstep.2.2.2.2.2.2.2 w G₀ (k₀ - usedPrev) hw hG honep hkrem hrem_p
              have h0_eq : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w gs []) okWire = true := by
                rw [hokp_val] at hprev_eq
                exact (Bool.and_eq_true _ _).mp hprev_eq.symm |>.1
              have hprev_prop : (∀ j < t, j < G₀ + 1 → (KannanTheorem.decodeGateSlot S w j).valid m j = true) := by
                rw [hokp_val, h0_eq, Bool.true_and] at hprev_eq
                have hpt : decide ((∀ j < t, j < G₀ + 1 → (KannanTheorem.decodeGateSlot S w j).valid m j = true) ∧
                    usedPrev ≤ k₀) = true := hprev_eq.symm
                exact (of_decide_eq_true hpt).1
              have hsuc_eq : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w
                  (witnessValidityLoop m S gs rG okWire rem (t + 1)).1 [])
                  (witnessValidityLoop m S gs rG okWire rem (t + 1)).2.1 =
                  (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w gs []) okWire &&
                    decide ((∀ j < t + 1, j < G₀ + 1 → (KannanTheorem.decodeGateSlot S w j).valid m j = true) ∧
                      usedNext ≤ k₀)) := by
                dsimp only [witnessValidityLoop]
                rw [hst_eq, hokp_val, h0_eq, Bool.true_and, Bool.true_and]
                apply Bool.eq_iff_iff.mpr
                simp only [decide_eq_true_eq]
                by_cases hact : t < G₀ + 1
                · have hact_d : decide (t < G₀ + 1) = true := decide_eq_true hact
                  simp only [hact, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
                  have hused' : usedNext = usedPrev +
                      (OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w t)).length := by
                    simpa [act, hact_d] using hused_next
                  constructor
                  · rintro ⟨hvt, hct⟩
                    refine ⟨fun j hj hjG => ?_, by omega⟩
                    by_cases hlt : j < t
                    · exact hprev_prop j hlt hjG
                    · have heq : j = t := by omega
                      subst heq; exact hvt
                  · rintro ⟨hvn, hcn⟩
                    exact ⟨hvn t (Nat.lt_succ_self t) hact, by omega⟩
                · have hact_d : decide (t < G₀ + 1) = false := decide_eq_false hact
                  simp only [hact, ↓reduceIte, true_iff]
                  have hused' : usedNext = usedPrev := by simpa [act, hact_d] using hused_next
                  refine ⟨fun j hj hjG => ?_, by omega⟩
                  by_cases hlt : j < t
                  · exact hprev_prop j hlt hjG
                  · have heq : j = t := by omega
                    subst heq; exact absurd hjG hact
              refine ⟨hsuc_eq, fun htr => ?_⟩
              have htr' := hst_rem htr
              have hcost_eq : k₀ - usedNext =
                  (if decide (t < G₀ + 1) = true then
                    (k₀ - usedPrev) - (OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w t)).length
                  else k₀ - usedPrev) := by
                rw [hused_next]; split_ifs <;> omega
              have hle_next : usedNext ≤ k₀ := by
                rw [hused_next]
                have h1 := htr'.1
                dsimp only [act] at h1 ⊢
                by_cases htG : t < G₀ + 1
                · simp only [htG, decide_true, ↓reduceIte] at h1 ⊢; omega
                · simp only [htG, decide_false, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; omega
              rw [hcost_eq]
              exact ⟨hle_next, htr'.2⟩
  intro t htS
  obtain ⟨a, b, c, d, e, f, h⟩ := hinv t htS
  exact ⟨a, b, c, d, e, f, fun w G₀ k₀ hw hG hone hk hrem => (h w G₀ k₀ hw hG hone hk hrem).1⟩

private theorem encodeGates_length (gs : List OracleCircuit.Gate) :
    (OracleCircuit.encodeGates gs).length = (gs.map fun g => (OracleCircuit.encodeGate g).length).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append,
        List.map_cons, List.sum_cons]
      exact congrArg _ ih

private theorem witness_encode_ge_add7 (m S : Nat) (w : Word) :
    m + 7 ≤ (OracleCircuit.encode (KannanTheorem.witnessToCircuit m S w)).length := by
  simp only [KannanTheorem.witnessToCircuit, OracleCircuit.encode, List.length_append,
    OracleCircuit.unary_length, List.length_map, List.length_range, encodeGates_length,
    List.map_map, Function.comp_def]
  have hgate0 : 3 ≤ ((List.range (KannanTheorem.pickIdx S w 0 + 1)).map fun j =>
      (OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w j)).length).sum := by
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons]
    have hg : 3 ≤ (OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w 0)).length := by
      cases KannanTheorem.decodeGateSlot S w 0 <;>
        simp [OracleCircuit.encodeGate, List.length_append, OracleCircuit.unary_length]
    omega
  omega

attribute [local irreducible] witnessValidityLoop

private def witnessValidityAndLenCircuit (m S : Nat) : OracleCircuit.Circuit :=
  let W := KannanTheorem.synthWitnessLen S
  if m + 7 ≤ S then
    let gs0 := initPureGates W
    let rG := emitWExprList gs0 (pickIdxExprs 0 W 0 S)
    let rOut := emitWExprList rG.1 (pickIdxExprs 0 W S S)
    let rOk0 := emitWExpr rOut.1 (outLtGExpr rG.2 rOut.2 S)
    let rem0 := emitWExprList rOk0.1 ((List.range S).map fun r => .const (decide (r < S - (m + 4))))
    let sG := emitSubUnary rem0.1 rem0.2 rG.2 1 S
    let sO := emitSubUnary sG.1 sG.2.2 rOut.2 1 S
    let rOkInit := emitWExpr sO.1 (.and (.wire rOk0.2) (.and (.wire sG.2.1) (.wire sO.2.1)))
    let loop := witnessValidityLoop m S rOkInit.1 rG.2 rOkInit.2 sO.2.2 S
    ⟨W, loop.1, loop.2.1⟩
  else
    ⟨W, [.falsum], 0⟩

private theorem witnessValidityAndLenCircuit_spec (m S : Nat) :
    let W := KannanTheorem.synthWitnessLen S
    let C := witnessValidityAndLenCircuit m S
    PureGatesWF W C.gates ∧ C.WellFormed ∧ C.varCount = W ∧
    C.gates.length ≤ 120 * (S + 6) ^ 3 + 50 ∧
    ∀ w : Word, w.length = W →
      (evalPure C w = true ↔
        (KannanTheorem.witnessToCircuit m S w).WellFormed ∧
        (OracleCircuit.encode (KannanTheorem.witnessToCircuit m S w)).length ≤ S) := by
  intro W C
  by_cases hm7 : m + 7 ≤ S
  · have hSpos : 0 < S := by omega
    let gs0 := initPureGates W
    have hwf0 : PureGatesWF W gs0 := initPureGates_wf W
    have hlen0 : gs0.length = 2 + W := initPureGates_length W
    have hpG := pickIdxExprs_spec 0 W 0 S hSpos
    have hG_wf : ∀ e ∈ pickIdxExprs 0 W 0 S, e.wf W gs0.length := fun e he =>
      wExpr_wf_mono (Nat.zero_le _) (by simpa only [Nat.zero_add] using hpG.2.1 e he)
    let rG := emitWExprList gs0 (pickIdxExprs 0 W 0 S)
    obtain ⟨hwf1, hsuf1, hlen1, hmem1, hcost1, hev1⟩ :=
      emitWExprList_spec W _ gs0 (3 * S + 10) hwf0 hG_wf hpG.2.2.1
    have hpO := pickIdxExprs_spec 0 W S S hSpos
    have hO_wf : ∀ e ∈ pickIdxExprs 0 W S S, e.wf W rG.1.length := fun e he =>
      wExpr_wf_mono (Nat.zero_le _) (by simpa only [Nat.zero_add] using hpO.2.1 e he)
    let rOut := emitWExprList rG.1 (pickIdxExprs 0 W S S)
    obtain ⟨hwf2, hsuf2, hlen2, hmem2, hcost2, hev2⟩ :=
      emitWExprList_spec W _ rG.1 (3 * S + 10) hwf1 hO_wf hpO.2.2.1
    have hrG_ext2 : ∀ u ∈ rG.2, u < rOut.1.length := fun u hu =>
      lt_length_of_suffix hsuf2 (hmem1 u hu)
    have houtLt := outLtGExpr_spec (n := W) (B := rOut.1.length) (S := S) (G₀ := 0) (outIdx := 0)
      (hlen1.trans hpG.1) (hlen2.trans hpO.1) hrG_ext2 hmem2
    let rOk0 := emitWExpr rOut.1 (outLtGExpr rG.2 rOut.2 S)
    obtain ⟨hwf3, hsuf3, hcost3, hout3, hev3⟩ :=
      emitWExpr_spec W _ rOut.1 hwf2 houtLt.1
    let rem0Exprs : List WExpr := (List.range S).map fun r => .const (decide (r < S - (m + 4)))
    have hrem0_wf : ∀ e ∈ rem0Exprs, e.wf W rOk0.1.length := fun e he => by
      simp only [rem0Exprs, List.mem_map] at he; rcases he with ⟨_, _, rfl⟩; trivial
    have hrem0_c : ∀ e ∈ rem0Exprs, e.cost ≤ 1 := fun e he => by
      simp only [rem0Exprs, List.mem_map] at he; rcases he with ⟨_, _, rfl⟩; exact Nat.le_refl 1
    let rem0 := emitWExprList rOk0.1 rem0Exprs
    obtain ⟨hwf4, hsuf4, hlen4, hmem4, hcost4, hev4⟩ :=
      emitWExprList_spec W rem0Exprs rOk0.1 1 hwf3 hrem0_wf hrem0_c
    have h1_ext4 : 1 < rem0.1.length :=
      lt_length_of_suffix (suffix_trans hsuf1 (suffix_trans hsuf2 (suffix_trans hsuf3 hsuf4))) (by rw [hlen0]; omega)
    have hrG_ext4 : ∀ u ∈ rG.2, u < rem0.1.length := fun u hu =>
      lt_length_of_suffix (suffix_trans hsuf2 (suffix_trans hsuf3 hsuf4)) (hmem1 u hu)
    have hrOut_ext4 : ∀ u ∈ rOut.2, u < rem0.1.length := fun u hu =>
      lt_length_of_suffix (suffix_trans hsuf3 hsuf4) (hmem2 u hu)
    let sG := emitSubUnary rem0.1 rem0.2 rG.2 1 S
    have hsG := emitSubUnary_spec (n := W) (S := S) (K := S)
      rem0.1 rem0.2 rG.2 1 hwf4 (hlen4.trans (by simp [rem0Exprs])) (hlen1.trans hpG.1) hSpos
      hmem4 hrG_ext4 h1_ext4
    have h1_extG : 1 < sG.1.length :=
      lt_length_of_suffix hsG.2.1 h1_ext4
    have hrOut_extG : ∀ u ∈ rOut.2, u < sG.1.length := fun u hu =>
      lt_length_of_suffix hsG.2.1 (hrOut_ext4 u hu)
    let sO := emitSubUnary sG.1 sG.2.2 rOut.2 1 S
    have hsO := emitSubUnary_spec (n := W) (S := S) (K := S)
      sG.1 sG.2.2 rOut.2 1 hsG.1 hsG.2.2.2.2.1 (hlen2.trans hpO.1) hSpos
      hsG.2.2.2.2.2.1 hrOut_extG h1_extG
    have hok0_extO : rOk0.2 < sO.1.length :=
      lt_length_of_suffix (suffix_trans hsuf4 (suffix_trans hsG.2.1 hsO.2.1)) hout3
    have hsG_extO : sG.2.1 < sO.1.length :=
      lt_length_of_suffix hsO.2.1 hsG.2.2.2.1
    let okInitExpr : WExpr := .and (.wire rOk0.2) (.and (.wire sG.2.1) (.wire sO.2.1))
    let rOkInit := emitWExpr sO.1 okInitExpr
    obtain ⟨hwfI, hsufI, hcostI, houtI, hevI⟩ := emitWExpr_spec W okInitExpr sO.1 hsO.1
      ⟨hok0_extO, ⟨hsG_extO, hsO.2.2.2.1⟩⟩
    have hrG_extI : ∀ u ∈ rG.2, u < rOkInit.1.length := fun u hu =>
      lt_length_of_suffix (suffix_trans hsG.2.1 (suffix_trans hsO.2.1 hsufI)) (hrG_ext4 u hu)
    have hrem_extI : ∀ u ∈ sO.2.2, u < rOkInit.1.length := fun u hu =>
      lt_length_of_suffix hsufI (hsO.2.2.2.2.2.1 u hu)
    have hloop := witnessValidityLoop_spec (m := m) (S := S) hm7
      rOkInit.1 rG.2 rOkInit.2 sO.2.2 hwfI (hlen1.trans hpG.1) hrG_extI houtI
      hsO.2.2.2.2.1 hrem_extI S (Nat.le_refl S)
    dsimp only [C, witnessValidityAndLenCircuit]
    simp only [hm7, ↓reduceIte]
    refine ⟨hloop.1, pureGatesWF_wellFormed hloop.1 hloop.2.2.2.1, rfl, ?_, ?_⟩
    · have hW_le := synthWitnessLen_le S
      rw [hpG.1] at hcost1; rw [hpO.1] at hcost2
      have hremL : rem0Exprs.length = S := by simp [rem0Exprs]
      rw [hremL] at hcost4
      have h1l : rG.1.length ≤ gs0.length + S * (3 * S + 10) := hcost1
      have h2l : rOut.1.length ≤ rG.1.length + S * (3 * S + 10) := hcost2
      have h3l : rOk0.1.length ≤ rOut.1.length + (outLtGExpr rG.2 rOut.2 S).cost := hcost3
      have h4l : rem0.1.length ≤ rOk0.1.length + S * 1 := hcost4
      have hsubG : sG.1.length ≤ rem0.1.length + (S + 1) * (6 * S + 15) := hsG.2.2.1
      have hsubO : sO.1.length ≤ sG.1.length + (S + 1) * (6 * S + 15) := hsO.2.2.1
      have hIl : rOkInit.1.length ≤ sO.1.length + okInitExpr.cost := hcostI
      have hloopl : (witnessValidityLoop m S rOkInit.1 rG.2 rOkInit.2 sO.2.2 S).1.length ≤
          rOkInit.1.length + S * (50 * (S + 6) ^ 2 + 120 * (S + 6)) := hloop.2.2.1
      have hsq : 6 * (S + 6) ^ 2 ≤ (S + 6) ^ 3 := by
        rw [Nat.pow_succ (S + 6) 2, Nat.mul_comm _ (S + 6)]; exact Nat.mul_le_mul_right _ (by omega)
      have hlin : 36 * (S + 6) ≤ (S + 6) ^ 3 := by
        have h : 6 * (S + 6) ≤ (S + 6) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (by omega)
        rw [show 36 * (S + 6) = 6 * (6 * (S + 6)) by omega]
        exact Nat.le_trans (Nat.mul_le_mul_left 6 h) hsq
      have hS_cub : 6 * S ^ 2 ≤ (S + 6) ^ 3 :=
        Nat.le_trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2)) hsq
      have hW_cub : 6 * (S + 1) ^ 2 ≤ (S + 6) ^ 3 :=
        Nat.le_trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2)) hsq
      have h12 : (S + 1) * (6 * S + 15) ≤ 6 * (S + 6) ^ 2 + 15 * (S + 6) := by
        have h : (S + 1) * (6 * S + 15) ≤ (S + 6) * (6 * (S + 6)) := Nat.mul_le_mul (by omega) (by omega)
        have he : (S + 6) * (6 * (S + 6)) = 6 * (S + 6) ^ 2 := by rw [Nat.pow_two]; ac_rfl
        exact Nat.le_trans (he ▸ h) (Nat.le_add_right _ _)
      have hst : S * (50 * (S + 6) ^ 2 + 120 * (S + 6)) ≤ 50 * (S + 6) ^ 3 + 120 * (S + 6) ^ 2 := by
        rw [Nat.mul_add]
        have ha : S * (50 * (S + 6) ^ 2) ≤ 50 * (S + 6) ^ 3 := by
          have := Nat.mul_le_mul_right (50 * (S + 6) ^ 2) (by omega : S ≤ S + 6)
          rwa [show (S + 6) * (50 * (S + 6) ^ 2) = 50 * (S + 6) ^ 3 by rw [Nat.pow_succ (S + 6) 2]; ac_rfl] at this
        have hb : S * (120 * (S + 6)) ≤ 120 * (S + 6) ^ 2 := by
          have := Nat.mul_le_mul_right (120 * (S + 6)) (by omega : S ≤ S + 6)
          rwa [show (S + 6) * (120 * (S + 6)) = 120 * (S + 6) ^ 2 by rw [Nat.pow_two]; ac_rfl] at this
        exact Nat.add_le_add ha hb
      have hsp : S * (3 * S + 10) ≤ 3 * (S + 6) ^ 2 + 10 * (S + 6) := by
        have h : S * (3 * S + 10) ≤ (S + 6) * (3 * (S + 6)) := Nat.mul_le_mul (by omega) (by omega)
        have he : (S + 6) * (3 * (S + 6)) = 3 * (S + 6) ^ 2 := by rw [Nat.pow_two]; ac_rfl
        exact Nat.le_trans (he ▸ h) (Nat.le_add_right _ _)
      have hc0 : (outLtGExpr rG.2 rOut.2 S).cost ≤ 4 * S ^ 2 + 6 * S + 1 := houtLt.2.1
      have hcI : okInitExpr.cost ≤ 2 := by dsimp only [okInitExpr, WExpr.cost]; decide
      change (witnessValidityLoop m S rOkInit.1 rG.2 rOkInit.2 sO.2.2 S).1.length ≤ _
      clear * - hW_le hlen0 h1l h2l h3l h4l hsubG hsubO hIl hloopl h12 hst hsp hc0 hcI hsq hlin hS_cub hW_cub
      omega
    · intro w hw
      let G₀ := KannanTheorem.pickIdx S w 0
      let outIdx := KannanTheorem.pickIdx S w S
      have hG₀ : G₀ < S := KannanTheorem.pickIdx_lt hSpos w 0
      have houtIdx : outIdx < S := KannanTheorem.pickIdx_lt hSpos w S
      let vals0 := OracleCircuit.evalGates emptyOracle w gs0 []
      let vals1 := OracleCircuit.evalGates emptyOracle w rG.1 []
      let vals2 := OracleCircuit.evalGates emptyOracle w rOut.1 []
      let vals3 := OracleCircuit.evalGates emptyOracle w rOk0.1 []
      let vals4 := OracleCircuit.evalGates emptyOracle w rem0.1 []
      let valssG := OracleCircuit.evalGates emptyOracle w sG.1 []
      let valssO := OracleCircuit.evalGates emptyOracle w sO.1 []
      let valsI := OracleCircuit.evalGates emptyOracle w rOkInit.1 []
      have honeG1 : wireOneHot S vals1 rG.2 G₀ := emitPickOneHot_wireOneHot hSpos gs0 hwf0 w hw
      have honeO2 : wireOneHot S vals2 rOut.2 outIdx := emitPickOneHot_wireOneHot hSpos rG.1 hwf1 w hw
      have honeG2 : wireOneHot S vals2 rG.2 G₀ := wireOneHot_mono hsuf2 hmem1 w honeG1
      have hok0_3 : OracleCircuit.lookup vals3 rOk0.2 = decide (outIdx < G₀ + 1) := by
        change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w (emitWExpr rOut.1 _).1 []) _ = _
        rw [hev3 w]
        exact (outLtGExpr_spec (n := W) (B := rOut.1.length) (S := S) (G₀ := G₀) (outIdx := outIdx)
          (hlen1.trans hpG.1) (hlen2.trans hpO.1) hrG_ext2 hmem2).2.2 w vals2 hG₀ houtIdx honeG2 honeO2
      have h34 : ∃ suf, rem0.1 = rOut.1 ++ suf := by
        rcases hsuf3 with ⟨a, ha⟩; rcases hsuf4 with ⟨b, hb⟩; exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩
      have honeG4 : wireOneHot S vals4 rG.2 G₀ := wireOneHot_mono h34 hrG_ext2 w honeG2
      have honeO4 : wireOneHot S vals4 rOut.2 outIdx := wireOneHot_mono h34 hmem2 w honeO2
      have h1_4 : OracleCircuit.lookup vals4 1 = true := by
        rcases hsuf1 with ⟨a1, ha1⟩; rcases hsuf2 with ⟨a2, ha2⟩
        rcases hsuf3 with ⟨a3, ha3⟩; rcases hsuf4 with ⟨a4, ha4⟩
        have h04 : ∃ suf, rem0.1 = gs0 ++ suf :=
          ⟨a1 ++ a2 ++ a3 ++ a4, by rw [ha4, ha3, ha2, ha1]; simp only [List.append_assoc]⟩
        rw [evalGates_pure_prefix_ex w h04 (by rw [hlen0]; omega)]
        rw [evalGates_initPureGates W w hw]; rfl
      have hrem_init : UnaryRem S (S - (m + 4)) vals4 rem0.2 := by
        refine ⟨hlen4.trans (by simp [rem0Exprs]), fun r hr => ?_⟩
        have hrl : r < rem0Exprs.length := by simp [rem0Exprs]; exact hr
        change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w rem0.1 []) _ = _
        rw [hev4 w r hrl]
        simp only [rem0Exprs, List.getElem_map, List.getElem_range, WExpr.eval]
      have hsG_ev := hsG.2.2.2.2.2.2 w (S - (m + 4)) G₀ hG₀ honeG4 (by omega) hrem_init
      dsimp only at hsG_ev
      have h1_4' : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w rem0.1 []) 1 = true := h1_4
      simp only [h1_4', ↓reduceIte] at hsG_ev
      have h1_G : OracleCircuit.lookup valssG 1 = true :=
        (evalGates_pure_prefix_ex w hsG.2.1 h1_ext4).trans h1_4
      have honeOG : wireOneHot S valssG rOut.2 outIdx :=
        wireOneHot_mono hsG.2.1 hrOut_ext4 w honeO4
      have hsO_ev := hsO.2.2.2.2.2.2 w (S - (m + 4) - G₀) outIdx houtIdx honeOG (by omega) hsG_ev.2
      dsimp only at hsO_ev
      have h1_G' : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w sG.1 []) 1 = true := h1_G
      simp only [h1_G', ↓reduceIte] at hsO_ev
      have h3_O : ∃ suf, sO.1 = rOk0.1 ++ suf :=
        suffix_trans hsuf4 (suffix_trans hsG.2.1 hsO.2.1)
      have hok0_O : OracleCircuit.lookup valssO rOk0.2 = decide (outIdx < G₀ + 1) :=
        (evalGates_pure_prefix_ex w h3_O hout3).trans hok0_3
      have hsG_okO : OracleCircuit.lookup valssO sG.2.1 = decide (G₀ ≤ S - (m + 4)) :=
        (evalGates_pure_prefix_ex w hsO.2.1 hsG.2.2.2.1).trans hsG_ev.1
      have hsO_okO : OracleCircuit.lookup valssO sO.2.1 = decide (outIdx ≤ S - (m + 4) - G₀) :=
        hsO_ev.1
      have hokI_val : OracleCircuit.lookup valsI rOkInit.2 =
          (decide (outIdx < G₀ + 1) && decide (G₀ + outIdx ≤ S - (m + 4))) := by
        change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w (emitWExpr sO.1 okInitExpr).1 []) (emitWExpr sO.1 okInitExpr).2 = _
        rw [hevI w]
        dsimp only [okInitExpr, WExpr.eval]
        rw [hok0_O, hsG_okO, hsO_okO]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
      have honeG_I : wireOneHot S valsI rG.2 G₀ :=
        wireOneHot_mono (suffix_trans hsG.2.1 (suffix_trans hsO.2.1 hsufI)) hrG_ext4 w honeG4
      have hrem_I : UnaryRem S (S - (m + 4) - G₀ - outIdx) valsI sO.2.2 := by
        have := unaryRem_mono hsufI hsO.2.2.2.2.2.1 w hsO_ev.2
        have heq : (S - (m + 4) - G₀) - outIdx = S - (m + 4) - G₀ - outIdx := rfl
        exact heq ▸ this
      have hfin := hloop.2.2.2.2.2.2 w G₀ (S - (m + 4) - G₀ - outIdx) hw hG₀ honeG_I (by omega) hrem_I
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w
          (witnessValidityLoop m S rOkInit.1 rG.2 rOkInit.2 sO.2.2 S).1 []) _ = true ↔ _
      rw [hfin, hokI_val]
      have henc_eq : (OracleCircuit.encode (KannanTheorem.witnessToCircuit m S w)).length =
          m + 4 + G₀ + outIdx + ((List.range (min S (G₀ + 1))).map fun j =>
            (OracleCircuit.encodeGate (KannanTheorem.decodeGateSlot S w j)).length).sum := by
        have hmin : min S (G₀ + 1) = G₀ + 1 := Nat.min_eq_right (by omega)
        rw [hmin]
        simp only [KannanTheorem.witnessToCircuit, OracleCircuit.encode, List.length_append,
          OracleCircuit.unary_length, List.length_map, List.length_range, encodeGates_length,
          List.map_map, Function.comp_def]
        have hG_eq : KannanTheorem.pickIdx S w 0 = G₀ := rfl
        have hO_eq : KannanTheorem.pickIdx S w S = outIdx := rfl
        rw [hG_eq, hO_eq]
        omega
      have hwf_iff : (KannanTheorem.witnessToCircuit m S w).WellFormed ↔
          outIdx < G₀ + 1 ∧ ∀ j < S, j < G₀ + 1 → (KannanTheorem.decodeGateSlot S w j).valid m j = true := by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨by simpa only [KannanTheorem.witnessToCircuit, List.length_map, List.length_range] using h1,
            fun j _ hj => ?_⟩
          have hj' : j < (KannanTheorem.witnessToCircuit m S w).gates.length := by
            simp only [KannanTheorem.witnessToCircuit, List.length_map, List.length_range]; exact hj
          simpa only [KannanTheorem.witnessToCircuit, List.getElem_map, List.getElem_range] using h2 ⟨j, hj'⟩
        · rintro ⟨h1, h2⟩
          refine ⟨by simpa only [KannanTheorem.witnessToCircuit, List.length_map, List.length_range] using h1,
            fun ⟨j, hj⟩ => ?_⟩
          have hj' : j < G₀ + 1 := by
            simpa only [KannanTheorem.witnessToCircuit, List.length_map, List.length_range] using hj
          simpa only [KannanTheorem.witnessToCircuit, List.getElem_map, List.getElem_range] using h2 j (by omega) hj'
      simp only [Bool.and_eq_true, decide_eq_true_eq, henc_eq, hwf_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩; exact ⟨⟨h1, h3⟩, by omega⟩
      · rintro ⟨⟨h1, h3⟩, hlen⟩; exact ⟨⟨h1, by omega⟩, ⟨h3, by omega⟩⟩
  · dsimp only [C, witnessValidityAndLenCircuit]
    simp only [hm7, ↓reduceIte]
    refine ⟨fun ⟨i, hi⟩ => by simp at hi; subst hi; exact ⟨rfl, fun _ h => by cases h⟩,
      ⟨by simp, fun ⟨i, hi⟩ => by simp at hi; subst hi; rfl⟩, rfl,
      by simp only [List.length_singleton]; omega, ?_⟩
    intro w hw
    constructor
    · intro h
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle w [.falsum] []) 0 = true at h
      simp [OracleCircuit.evalGates, OracleCircuit.Gate.eval, OracleCircuit.lookup] at h
    · rintro ⟨_, hlen⟩
      have := witness_encode_ge_add7 m S w
      omega

attribute [local irreducible] witnessValidityAndLenCircuit

private def coverEvalLoop (m S : Nat) (U : OracleCircuit.Circuit) (wWires : List Nat)
    (gs : List OracleCircuit.Gate) (okWire : Nat) : Nat → List OracleCircuit.Gate × Nat
  | 0 => (gs, okWire)
  | r + 1 =>
      let prev := coverEvalLoop m S U wWires gs okWire r
      let ws := wordsOfLen m
      let zr := (ws[r]!).take m
      let zWires := zr.map fun b => if b then 1 else 0
      let rU := emitSubCircuit prev.1 (zWires ++ wWires) U
      let eqR : WExpr := .or (.and (.wire rU.2) (.wire (2 + r)))
        (.and (.neg (.wire rU.2)) (.neg (.wire (2 + r))))
      let rOk := emitWExpr rU.1 (.and (.wire prev.2) eqR)
      (rOk.1, rOk.2)

private theorem coverEvalLoop_spec (m S : Nat) (_hS : 0 < S) (U : OracleCircuit.Circuit)
    (hU_wf : U.WellFormed) (hU_vc : U.varCount = m + KannanTheorem.synthWitnessLen S)
    (hU_pure : ∀ gt ∈ U.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us)
    (hU_ev : ∀ z w : Word, z.length = m → w.length = KannanTheorem.synthWitnessLen S →
      evalPure U (z ++ w) = evalPure (KannanTheorem.witnessToCircuit m S w) z)
    (wWires : List Nat) (hwW_len : wWires.length = KannanTheorem.synthWitnessLen S)
    (gs : List OracleCircuit.Gate) (okWire : Nat)
    (hwf : PureGatesWF (2 ^ m + KannanTheorem.synthWitnessLen S) gs)
    (hwW_mem : ∀ u ∈ wWires, u < gs.length)
    (h2_mem : ∀ r < 2 ^ m, 2 + r < gs.length)
    (h1_mem : 1 < gs.length) (hok_mem : okWire < gs.length) :
    ∀ t ≤ 2 ^ m,
      let res := coverEvalLoop m S U wWires gs okWire t
      PureGatesWF (2 ^ m + KannanTheorem.synthWitnessLen S) res.1 ∧
      (∃ suf, res.1 = gs ++ suf) ∧
      res.1.length ≤ gs.length + t * (U.gates.length + 12) ∧
      res.2 < res.1.length ∧
      ∀ T w : Word, T.length = 2 ^ m → w.length = KannanTheorem.synthWitnessLen S →
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) gs []) 0 = false →
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) gs []) 1 = true →
        wWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) gs [])) = w →
        (∀ r < t, OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) gs []) (2 + r) =
          OracleCircuit.lookup T r) →
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) res.1 []) res.2 =
          (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) gs []) okWire &&
            decide (∀ r < t, let ws := wordsOfLen m
              evalPure (KannanTheorem.witnessToCircuit m S w) (ws[r]!) =
              OracleCircuit.lookup T r)) := by
  let W := KannanTheorem.synthWitnessLen S
  let N_tot := 2 ^ m + W
  intro t
  induction t with
  | zero =>
      intro _
      refine ⟨hwf, ⟨[], (List.append_nil _).symm⟩, by simp [coverEvalLoop], hok_mem, fun T w _ _ _ _ _ _ => ?_⟩
      simp [coverEvalLoop]
  | succ t ih =>
      intro ht
      obtain ⟨hwfp, hsufp, hlenp, hokp, hwp⟩ := ih (Nat.le_of_lt ht)
      have hlen_ge : gs.length ≤ (coverEvalLoop m S U wWires gs okWire t).1.length := by
        rcases hsufp with ⟨s, hs⟩; rw [hs, List.length_append]; omega
      let prev := coverEvalLoop m S U wWires gs okWire t
      let ws := wordsOfLen m
      have htm : t < ws.length := by rw [ConstructiveKarpLipton.wordsOfLen_length]; exact ht
      have hzt_len : (ws[t]!).length = m := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem htm, Option.getD_some]
        exact (ConstructiveKarpLipton.mem_wordsOfLen_iff m _).mp (List.getElem_mem htm)
      let zr := (ws[t]!).take m
      have hzr_eq : zr = ws[t]! := List.take_of_length_le (Nat.le_of_eq hzt_len)
      have hzr_len : zr.length = m := by rw [hzr_eq, hzt_len]
      let zWires := zr.map fun b => if b then 1 else 0
      have hcIn_len : U.varCount = (zWires ++ wWires).length := by
        rw [hU_vc, List.length_append, List.length_map, hzr_len, hwW_len]
      have hcIn_mem : ∀ u ∈ zWires ++ wWires, u < prev.1.length := fun u hu => by
        simp only [zWires, List.mem_append, List.mem_map] at hu
        rcases hu with ⟨b, _, rfl⟩ | hu
        · cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.lt_of_lt_of_le (by omega) hlen_ge
          · simp only [↓reduceIte]; exact Nat.lt_of_lt_of_le h1_mem hlen_ge
        · exact Nat.lt_of_lt_of_le (hwW_mem u hu) hlen_ge
      let rU := emitSubCircuit prev.1 (zWires ++ wWires) U
      obtain ⟨hwfU, hsufU, hlenU, houtU, hevU⟩ :=
        emitSubCircuit_spec N_tot prev.1 (zWires ++ wWires) U hwfp hU_wf hcIn_len hU_pure hcIn_mem
      have hokp_ext : prev.2 < rU.1.length :=
        lt_length_of_suffix hsufU hokp
      have h2t_ext : 2 + t < rU.1.length :=
        lt_length_of_suffix (suffix_trans hsufp hsufU) (h2_mem t ht)
      let eqR : WExpr := .or (.and (.wire rU.2) (.wire (2 + t)))
        (.and (.neg (.wire rU.2)) (.neg (.wire (2 + t))))
      let rOk := emitWExpr rU.1 (.and (.wire prev.2) eqR)
      obtain ⟨hwfO, hsufO, hcostO, houtO, hevO⟩ := emitWExpr_spec N_tot (.and (.wire prev.2) eqR) rU.1 hwfU
        ⟨hokp_ext, ⟨⟨houtU, h2t_ext⟩, ⟨houtU, h2t_ext⟩⟩⟩
      have heqc : WExpr.cost (.and (.wire prev.2) eqR) ≤ 12 := by
        dsimp only [eqR, WExpr.cost]; omega
      refine ⟨hwfO, suffix_trans hsufp (suffix_trans hsufU hsufO), ?_, houtO, fun T w hT hw h0 h1 hwW hT2 => ?_⟩
      · have h1 : prev.1.length ≤ gs.length + t * (U.gates.length + 12) := hlenp
        have h2 : rU.1.length = prev.1.length + U.gates.length := hlenU
        have h3 : rOk.1.length ≤ rU.1.length + (WExpr.and (.wire prev.2) eqR).cost := hcostO
        have h4 : (WExpr.and (.wire prev.2) eqR).cost ≤ 12 := heqc
        change rOk.1.length ≤ gs.length + (t + 1) * (U.gates.length + 12)
        clear * - h1 h2 h3 h4
        rw [Nat.succ_mul t]; omega
      · have hprev_ih := hwp T w hT hw h0 h1 hwW fun r hr => hT2 r (Nat.lt_succ_of_lt hr)
        have hzW_val : zWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) prev.1 [])) = zr := by
          have h0p : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) prev.1 []) 0 = false :=
            (evalGates_pure_prefix_ex (T ++ w) hsufp (by omega)).trans h0
          have h1p : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) prev.1 []) 1 = true :=
            (evalGates_pure_prefix_ex (T ++ w) hsufp h1_mem).trans h1
          dsimp only [zWires]
          rw [List.map_map]
          have hid : ((OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) prev.1 [])) ∘
              fun b => if b then 1 else 0) = id := by
            funext b; cases b <;> simp [h0p, h1p]
          rw [hid, List.map_id]
        have hwW_val : wWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) prev.1 [])) = w := by
          have : wWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) prev.1 [])) =
              wWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) gs [])) := by
            refine List.map_congr_left fun u hu => ?_
            exact evalGates_pure_prefix_ex (T ++ w) hsufp (hwW_mem u hu)
          rw [this, hwW]
        have hrU_val : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) rU.1 []) rU.2 =
            evalPure (KannanTheorem.witnessToCircuit m S w) (ws[t]!) := by
          change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w)
            (emitSubCircuit prev.1 (zWires ++ wWires) U).1 []) _ = _
          rw [hevU (T ++ w), List.map_append, hzW_val, hwW_val, hU_ev zr w hzr_len hw, hzr_eq]
        have hprev_ext : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) rU.1 []) prev.2 =
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) prev.1 []) prev.2 :=
          evalGates_pure_prefix_ex (T ++ w) hsufU hokp
        have h2t_ext' : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) rU.1 []) (2 + t) =
            OracleCircuit.lookup T t := by
          have hsuf_0U : ∃ suf, rU.1 = gs ++ suf := by
            rcases hsufp with ⟨s1, hs1⟩; rcases hsufU with ⟨s2, hs2⟩; exact ⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc]⟩
          exact (evalGates_pure_prefix_ex (T ++ w) hsuf_0U (h2_mem t ht)).trans
            (hT2 t (Nat.lt_succ_self t))
        change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) rOk.1 []) rOk.2 = _
        rw [hevO (T ++ w)]
        dsimp only [eqR, WExpr.eval]
        rw [hprev_ext, hrU_val, h2t_ext', hprev_ih]
        have heq_bool : ∀ a b : Bool, ((a && b) || (!a && !b)) = decide (a = b) := by
          intro a b; cases a <;> cases b <;> rfl
        rw [heq_bool, Bool.and_assoc]
        congr 2
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hlt, ht_eq⟩ r hr
          by_cases hrt : r < t
          · exact hlt r hrt
          · have hreq : r = t := by omega
            subst hreq; exact ht_eq
        · intro h
          exact ⟨fun r hr => h r (Nat.lt_succ_of_lt hr), h t (Nat.lt_succ_self t)⟩

attribute [local irreducible] coverEvalLoop

private def coveredCheckCircuit (m S : Nat) : OracleCircuit.Circuit :=
  let W := KannanTheorem.synthWitnessLen S
  let N_tot := 2 ^ m + W
  if m + 7 ≤ S then
    let gs0 := initPureGates N_tot
    let wWires := (List.range W).map fun j => 2 + 2 ^ m + j
    let rVal := emitSubCircuit gs0 wWires (witnessValidityAndLenCircuit m S)
    let U := KannanTheorem.stripOracleCircuit (universalEvalCircuit m S)
    let loop := coverEvalLoop m S U wWires rVal.1 rVal.2 (2 ^ m)
    ⟨N_tot, loop.1, loop.2⟩
  else
    ⟨N_tot, [.falsum], 0⟩

private theorem coveredCheckCircuit_spec (m S : Nat) :
    let W := KannanTheorem.synthWitnessLen S
    let C := coveredCheckCircuit m S
    PureGatesWF (2 ^ m + W) C.gates ∧ C.WellFormed ∧ C.varCount = 2 ^ m + W ∧
    C.gates.length ≤ 120 * (S + 6) ^ 3 +
      2 ^ m * (8 * (m + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 + 13) + 9 * (S + 1) ^ 2 + 60 ∧
    ∀ T w : Word, T.length = 2 ^ m → w.length = W →
      (evalPure C (T ++ w) = true ↔
        m + 3 ≤ S ∧ KannanTheorem.witnessCircuitCheck m S T w = true) := by
  intro W C
  by_cases hm7 : m + 7 ≤ S
  · have hSpos : 0 < S := by omega
    let N_tot := 2 ^ m + W
    let gs0 := initPureGates N_tot
    have hwf0 : PureGatesWF N_tot gs0 := initPureGates_wf N_tot
    have hlen0 : gs0.length = 2 + N_tot := initPureGates_length N_tot
    let wWires : List Nat := (List.range W).map fun j => 2 + 2 ^ m + j
    have hwW_len : wWires.length = W := by simp [wWires]
    have hwW_mem : ∀ u ∈ wWires, u < gs0.length := fun u hu => by
      simp only [wWires, List.mem_map, List.mem_range] at hu
      rcases hu with ⟨j, hj, rfl⟩; rw [hlen0]; omega
    let Cval := witnessValidityAndLenCircuit m S
    have hCval := witnessValidityAndLenCircuit_spec m S
    have hCval_pure : ∀ gt ∈ Cval.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us :=
      pureGatesWF_pure hCval.1
    let rVal := emitSubCircuit gs0 wWires Cval
    obtain ⟨hwf1, hsuf1, hlen1, hout1, hev1⟩ :=
      emitSubCircuit_spec N_tot gs0 wWires Cval hwf0 hCval.2.1 (hCval.2.2.1.trans hwW_len.symm)
        hCval_pure hwW_mem
    have hwW_ext1 : ∀ u ∈ wWires, u < rVal.1.length := fun u hu =>
      lt_length_of_suffix hsuf1 (hwW_mem u hu)
    have h2_ext1 : ∀ r < 2 ^ m, 2 + r < rVal.1.length := fun r hr =>
      lt_length_of_suffix hsuf1 (by rw [hlen0]; dsimp only [N_tot]; omega)
    have h1_ext1 : 1 < rVal.1.length :=
      lt_length_of_suffix hsuf1 (hlen0.symm ▸ Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 2 N_tot))
    let U₀ := universalEvalCircuit m S
    have hU₀ := universalEvalCircuit_spec m S hSpos
    let U := KannanTheorem.stripOracleCircuit U₀
    have hU_wf : U.WellFormed := stripOracleCircuit_wellFormed hU₀.2.1
    have hU_vc : U.varCount = m + W := hU₀.2.2.1
    have hU_pure : ∀ gt ∈ U.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us :=
      stripOracleCircuit_pure U₀
    have hU_ev : ∀ z w' : Word, z.length = m → w'.length = W →
        evalPure U (z ++ w') = evalPure (KannanTheorem.witnessToCircuit m S w') z := by
      intro z w' hz hw'
      rw [evalPure_stripOracleCircuit]
      exact hU₀.2.2.2 z w' hz hw'
    have hU_g : U.gates.length ≤ 8 * (m + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 :=
      Nat.le_trans (gates_length_le_encode U) (Nat.le_trans (encode_stripOracleCircuit_length_le U₀) hU₀.1)
    have hloop := coverEvalLoop_spec m S hSpos U hU_wf hU_vc hU_pure hU_ev
      wWires hwW_len rVal.1 rVal.2 hwf1 hwW_ext1 h2_ext1 h1_ext1 hout1 (2 ^ m) (Nat.le_refl _)
    dsimp only [C, coveredCheckCircuit]
    simp only [hm7, ↓reduceIte]
    refine ⟨hloop.1, pureGatesWF_wellFormed hloop.1 hloop.2.2.2.1, rfl, ?_, ?_⟩
    · have hW_le := synthWitnessLen_le S
      have h1 : rVal.1.length ≤ 2 + 2 ^ m + W + (120 * (S + 6) ^ 3 + 50) := by
        have hcv : Cval.gates.length ≤ 120 * (S + 6) ^ 3 + 50 := hCval.2.2.2.1
        have hl1 : rVal.1.length = gs0.length + Cval.gates.length := hlen1
        dsimp only [N_tot] at hlen0
        omega
      have hmul : 2 ^ m * (U.gates.length + 12) ≤
          2 ^ m * (8 * (m + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 + 12) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2m_sum : 2 ^ m + 2 ^ m * (8 * (m + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 + 12) =
          2 ^ m * (8 * (m + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 + 13) := by
        rw [Nat.mul_add, Nat.mul_add]; omega
      change (coverEvalLoop m S U wWires rVal.1 rVal.2 (2 ^ m)).1.length ≤ _
      have hl := hloop.2.2.1
      omega
    · intro T w hT hw
      have hzw : (T ++ w).length = N_tot := by simp [N_tot, hT, hw]
      have hev0 := evalGates_initPureGates N_tot (T ++ w) hzw
      have h0_1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) rVal.1 []) 0 = false := by
        rw [evalGates_pure_prefix_ex (T ++ w) hsuf1 (by rw [hlen0]; omega), hev0]; rfl
      have h1_1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) rVal.1 []) 1 = true := by
        rw [evalGates_pure_prefix_ex (T ++ w) hsuf1 (by rw [hlen0]; omega), hev0]; rfl
      have hwW_1 : wWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) rVal.1 [])) = w := by
        have : wWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) rVal.1 [])) =
            wWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) gs0 [])) := by
          refine List.map_congr_left fun u hu =>
            evalGates_pure_prefix_ex (T ++ w) hsuf1 (hwW_mem u hu)
        rw [this, hev0]
        simpa only [wWires, List.map_map, Function.comp_def, List.append_assoc, List.append_nil, hw] using
          map_lookup_init ([false, true] ++ T) w [] (2 + 2 ^ m) (by simp [hT]; omega)
      have hT2_1 : ∀ r < 2 ^ m,
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) rVal.1 []) (2 + r) =
          OracleCircuit.lookup T r := fun r hr => by
        rw [evalGates_pure_prefix_ex (T ++ w) hsuf1 (by rw [hlen0]; omega), hev0]
        simp only [OracleCircuit.lookup, List.cons_append, List.nil_append]
        rw [show 2 + r = r + 1 + 1 from by omega, List.getElem?_cons_succ, List.getElem?_cons_succ,
          List.getElem?_append_left (hT ▸ hr)]
      have hval_ev : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) rVal.1 []) rVal.2 =
          evalPure Cval w := by
        change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w)
          (emitSubCircuit gs0 wWires Cval).1 []) _ = _
        rw [hev1 (T ++ w)]
        have : wWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) gs0 [])) = w := by
          rw [hev0]; simpa only [wWires, List.map_map, Function.comp_def, List.append_assoc, List.append_nil, hw] using
            map_lookup_init ([false, true] ++ T) w [] (2 + 2 ^ m) (by simp [hT]; omega)
        rw [this]
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w)
        (coverEvalLoop m S U wWires rVal.1 rVal.2 (2 ^ m)).1 []) _ = true ↔ _
      rw [hloop.2.2.2.2 T w hT hw h0_1 h1_1 hwW_1 hT2_1, hval_ev]
      rw [Bool.and_eq_true, (hCval.2.2.2.2 w hw), decide_eq_true_eq]
      have htab_iff : (∀ r < 2 ^ m,
          let ws := wordsOfLen m
          evalPure (KannanTheorem.witnessToCircuit m S w) (ws[r]!) =
          OracleCircuit.lookup T r) ↔ circuitTable m (KannanTheorem.witnessToCircuit m S w) = T := by
        have hlen_tab : (circuitTable m (KannanTheorem.witnessToCircuit m S w)).length = 2 ^ m :=
          circuitTable_length _ _
        let ws := wordsOfLen m
        constructor
        · intro h
          refine List.ext_getElem (by rw [hlen_tab, hT]) fun r hr1 hr2 => ?_
          have hr2m : r < 2 ^ m := hT ▸ hr2
          have hm' : r < ws.length := by rw [ConstructiveKarpLipton.wordsOfLen_length]; exact hr2m
          simp only [circuitTable, List.getElem_map]
          have hget : ws[r]! = ws[r] := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
          have hr_eq := h r hr2m
          dsimp only at hr_eq
          rw [hget] at hr_eq
          rw [hr_eq, OracleCircuit.lookup, List.getElem?_eq_getElem (hT ▸ hr2m), Option.getD_some]
        · intro heq r hr
          dsimp only
          have hm' : r < ws.length := by rw [ConstructiveKarpLipton.wordsOfLen_length]; exact hr
          have hget : ws[r]! = ws[r] := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
          rw [hget]
          have hget_tab := congrArg (fun l : Word => l[r]?) heq
          dsimp only [circuitTable] at hget_tab
          rw [List.getElem?_map, List.getElem?_eq_getElem hm', Option.map_some,
            List.getElem?_eq_getElem (hT ▸ hr)] at hget_tab
          have h1 := Option.some.inj hget_tab
          rw [OracleCircuit.lookup, List.getElem?_eq_getElem (hT ▸ hr), Option.getD_some]
          exact h1
      dsimp only [KannanTheorem.witnessCircuitCheck]
      simp only [Bool.and_eq_true, decide_eq_true_eq, htab_iff]
      constructor
      · rintro ⟨⟨hwf', hlen'⟩, htab'⟩; exact ⟨by omega, ⟨⟨hwf', hlen'⟩, htab'⟩⟩
      · rintro ⟨_, ⟨⟨hwf', hlen'⟩, htab'⟩⟩; exact ⟨⟨hwf', hlen'⟩, htab'⟩
  · dsimp only [C, coveredCheckCircuit]
    simp only [hm7, ↓reduceIte]
    refine ⟨fun ⟨i, hi⟩ => by simp at hi; subst hi; exact ⟨rfl, fun _ h => by cases h⟩,
      ⟨by simp, fun ⟨i, hi⟩ => by simp at hi; subst hi; rfl⟩, rfl,
      by simp only [List.length_singleton]; omega, ?_⟩
    intro T w hT hw
    constructor
    · intro h
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (T ++ w) [.falsum] []) 0 = true at h
      simp [OracleCircuit.evalGates, OracleCircuit.Gate.eval, OracleCircuit.lookup] at h
    · rintro ⟨_, hwcc⟩
      dsimp only [KannanTheorem.witnessCircuitCheck] at hwcc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hwcc
      have := witness_encode_ge_add7 m S w
      omega

attribute [local irreducible] coveredCheckCircuit

private def padWord (k : Nat) (w : Word) : Word :=
  w.take k ++ List.replicate (k - w.length) false

private theorem padWord_length (k : Nat) (w : Word) : (padWord k w).length = k := by
  simp only [padWord, List.length_append, List.length_take, List.length_replicate]; omega

private theorem padWord_eq_of_length_eq {k : Nat} {w : Word} (h : w.length = k) :
    padWord k w = w := by
  simp only [padWord, h, Nat.sub_self, List.replicate_zero, List.append_nil,
    List.take_of_length_le (Nat.le_of_eq h)]

private theorem padWord_take_of_le {k : Nat} {w : Word} (h : k ≤ w.length) :
    padWord k w = w.take k := by
  have hsub : k - w.length = 0 := Nat.sub_eq_zero_of_le h
  simp only [padWord, hsub, List.replicate_zero, List.append_nil]

private theorem map_wireAt_lookup_init_ft (pre mid suf : Word) (base off k : Nat)
    (hbase : 2 + pre.length = base) :
    ((List.range k).map fun i => if off + i < mid.length then base + (off + i) else 0).map
        (OracleCircuit.lookup (([false, true] ++ pre) ++ mid ++ suf)) =
      padWord k (mid.drop off) := by
  let full := ([false, true] ++ pre) ++ mid ++ suf
  have hpre_len : ([false, true] ++ pre).length = base := by simp; omega
  refine List.ext_getElem (by simp [padWord_length]) fun i hi1 hi2 => ?_
  have hik : i < k := by simpa only [List.length_map, List.length_range] using hi1
  simp only [List.getElem_map, List.getElem_range]
  by_cases hlt : off + i < mid.length
  · simp only [hlt, ↓reduceIte, OracleCircuit.lookup]
    rw [List.append_assoc, List.getElem?_append_right (by omega : ([false, true] ++ pre).length ≤ base + (off + i)),
      hpre_len, Nat.add_sub_cancel_left, List.getElem?_append_left hlt,
      List.getElem?_eq_getElem hlt, Option.getD_some]
    have htk : i < ((mid.drop off).take k).length := by simp; omega
    simp only [padWord, List.getElem_append_left htk, List.getElem_take, List.getElem_drop]
  · simp only [hlt, ↓reduceIte, OracleCircuit.lookup]
    have h0 : full[0]? = some false := rfl
    change full[0]?.getD false = _
    rw [h0, Option.getD_some]
    have hdl : ((mid.drop off).take k).length ≤ i := by simp; omega
    simp only [padWord, List.getElem_append_right hdl, List.getElem_replicate]

private theorem evalTable_padWord (m : Nat) (g z : Word) :
    evalTable m (padWord (2 ^ m) g) z = evalTable m (g.take (2 ^ m)) z := by
  dsimp only [evalTable, padWord]
  split_ifs with hz
  · by_cases hge : 2 ^ m ≤ g.length
    · rw [Nat.sub_eq_zero_of_le hge, List.replicate_zero, List.append_nil]
    · simp only [OracleCircuit.lookup]
      let idx := ConstructiveKarpLipton.wordIndex m z
      rcases Nat.lt_or_ge idx (g.take (2 ^ m)).length with hlt | hge'
      · rw [List.getElem?_append_left hlt]
      · rw [List.getElem?_append_right hge', List.getElem?_eq_none hge']
        let rep := List.replicate (2 ^ m - g.length) false
        cases hge2 : rep[idx - (g.take (2 ^ m)).length]? with
        | none => rfl
        | some b =>
            have hm := List.mem_of_getElem? hge2
            rw [List.mem_replicate] at hm; rw [hm.2]; rfl
  · rfl

private def tableDuelCircuit (n mg mv m : Nat) (C_cov : OracleCircuit.Circuit) (mU : Nat) :
    OracleCircuit.Circuit :=
  let tot := n + mg + mv
  let gs0 := initPureGates tot
  let xWires : List Nat := (List.range n).map fun i => 2 + i
  let gWires : List Nat := (List.range mg).map fun i => 2 + n + i
  let vWires : List Nat := (List.range mv).map fun i => 2 + n + mg + i
  let TgWires : List Nat := (List.range (2 ^ m)).map fun i => if i < mg then 2 + n + i else 0
  let ugWires : List Nat := (List.range mU).map fun i => if 2 ^ m + i < mg then 2 + n + (2 ^ m + i) else 0
  let TvWires : List Nat := (List.range (2 ^ m)).map fun i => if i < mv then 2 + n + mg + i else 0
  let uvWires : List Nat := (List.range mU).map fun i => if 2 ^ m + i < mv then 2 + n + mg + (2 ^ m + i) else 0
  let C_bg := KannanTheorem.stripOracleCircuit (evalTableMuxCircuit n mg m)
  let C_bv := KannanTheorem.stripOracleCircuit (evalTableMuxCircuit n mv m)
  let rBg := emitSubCircuit gs0 (xWires ++ gWires) C_bg
  let rBv := emitSubCircuit rBg.1 (xWires ++ vWires) C_bv
  let rLt := emitWExpr rBv.1 (wordLexLtExpr TgWires TvWires)
  let rCovGV := emitSubCircuit rLt.1 (xWires ++ TgWires ++ uvWires) C_cov
  let rCovVG := emitSubCircuit rCovGV.1 (xWires ++ TvWires ++ ugWires) C_cov
  let finExpr : WExpr := .and (.wire rBg.2)
    (.or (.wire rBv.2)
      (.or (.and (.wire rLt.2) (.neg (.wire rCovGV.2)))
        (.and (.neg (.wire rLt.2)) (.wire rCovVG.2))))
  let rFin := emitWExpr rCovVG.1 finExpr
  ⟨tot, rFin.1, rFin.2⟩

private theorem tableDuelCircuit_spec (n mg mv m : Nat) (C_cov : OracleCircuit.Circuit) (mU : Nat)
    (hC_wf : C_cov.WellFormed) (hC_vc : C_cov.varCount = n + 2 ^ m + mU)
    (hC_pure : ∀ gt ∈ C_cov.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us) :
    let C := tableDuelCircuit n mg mv m C_cov mU
    PureGatesWF (n + mg + mv) C.gates ∧ C.WellFormed ∧ C.varCount = n + mg + mv ∧
    C.gates.length ≤ 2 + n + mg + mv +
      8 * (n + mg + 10 * 2 ^ m + 1) ^ 2 +
      8 * (n + mv + 10 * 2 ^ m + 1) ^ 2 +
      15 * 2 ^ m + 2 * C_cov.gates.length + 20 ∧
    ∀ x g v : Word, x.length = n → g.length = mg → v.length = mv →
      let bg := evalTable m (g.take (2 ^ m)) (x.take m)
      let bv := evalTable m (v.take (2 ^ m)) (x.take m)
      let Tg := padWord (2 ^ m) g
      let ug := padWord mU (g.drop (2 ^ m))
      let Tv := padWord (2 ^ m) v
      let uv := padWord mU (v.drop (2 ^ m))
      evalPure C (x ++ g ++ v) =
        (if !bg then false
         else if bv then true
         else if wordLexLt Tg Tv then !evalPure C_cov (x ++ Tg ++ uv)
         else evalPure C_cov (x ++ Tv ++ ug)) := by
  unfold tableDuelCircuit
  extract_lets tot gs0 xWires gWires vWires TgWires ugWires TvWires uvWires C_bg C_bv rBg rBv rLt rCovGV rCovVG finExpr rFin
  dsimp only
  have hwf0 : PureGatesWF tot gs0 := initPureGates_wf tot
  have hlen0 : gs0.length = 2 + tot := initPureGates_length tot
  have hxW_mem : ∀ u ∈ xWires, u < gs0.length := fun u hu => by
    simp only [xWires, List.mem_map, List.mem_range] at hu
    rcases hu with ⟨i, hi, rfl⟩; rw [hlen0]; dsimp only [tot]; omega
  have hgW_mem : ∀ u ∈ gWires, u < gs0.length := fun u hu => by
    simp only [gWires, List.mem_map, List.mem_range] at hu
    rcases hu with ⟨i, hi, rfl⟩; rw [hlen0]; dsimp only [tot]; omega
  have hvW_mem : ∀ u ∈ vWires, u < gs0.length := fun u hu => by
    simp only [vWires, List.mem_map, List.mem_range] at hu
    rcases hu with ⟨i, hi, rfl⟩; rw [hlen0]; dsimp only [tot]; omega
  have hTg_mem : ∀ u ∈ TgWires, u < gs0.length := fun u hu => by
    simp only [TgWires, List.mem_map, List.mem_range] at hu
    rcases hu with ⟨i, _, rfl⟩; rw [hlen0]; dsimp only [tot]; split_ifs <;> omega
  have hug_mem : ∀ u ∈ ugWires, u < gs0.length := fun u hu => by
    simp only [ugWires, List.mem_map, List.mem_range] at hu
    rcases hu with ⟨i, _, rfl⟩; rw [hlen0]; dsimp only [tot]; split_ifs <;> omega
  have hTv_mem : ∀ u ∈ TvWires, u < gs0.length := fun u hu => by
    simp only [TvWires, List.mem_map, List.mem_range] at hu
    rcases hu with ⟨i, _, rfl⟩; rw [hlen0]; dsimp only [tot]; split_ifs <;> omega
  have huv_mem : ∀ u ∈ uvWires, u < gs0.length := fun u hu => by
    simp only [uvWires, List.mem_map, List.mem_range] at hu
    rcases hu with ⟨i, _, rfl⟩; rw [hlen0]; dsimp only [tot]; split_ifs <;> omega
  have hBg_spec := evalTableMuxCircuit_spec n mg m
  have hBv_spec := evalTableMuxCircuit_spec n mv m
  have hBg_g : C_bg.gates.length ≤ 8 * (n + mg + 10 * 2 ^ m + 1) ^ 2 :=
    Nat.le_trans (gates_length_le_encode C_bg)
      (Nat.le_trans (encode_stripOracleCircuit_length_le _) hBg_spec.1)
  have hBv_g : C_bv.gates.length ≤ 8 * (n + mv + 10 * 2 ^ m + 1) ^ 2 :=
    Nat.le_trans (gates_length_le_encode C_bv)
      (Nat.le_trans (encode_stripOracleCircuit_length_le _) hBv_spec.1)
  have hIn1_mem : ∀ u ∈ xWires ++ gWires, u < gs0.length := fun u hu => by
    rcases List.mem_append.mp hu with h | h; exact hxW_mem u h; exact hgW_mem u h
  obtain ⟨hwf1, hsuf1, hlen1, hout1, hev1⟩ := emitSubCircuit_spec tot gs0 (xWires ++ gWires) C_bg
    hwf0 (stripOracleCircuit_wellFormed hBg_spec.2.1)
    (by dsimp only [C_bg, KannanTheorem.stripOracleCircuit]; simp only [hBg_spec.2.2.1, xWires, gWires, List.length_append, List.length_map, List.length_range])
    (stripOracleCircuit_pure _) hIn1_mem
  have hIn2_mem : ∀ u ∈ xWires ++ vWires, u < rBg.1.length := fun u hu =>
    lt_length_of_suffix hsuf1 (by rcases List.mem_append.mp hu with h | h; exact hxW_mem u h; exact hvW_mem u h)
  obtain ⟨hwf2, hsuf2, hlen2, hout2, hev2⟩ := emitSubCircuit_spec tot rBg.1 (xWires ++ vWires) C_bv
    hwf1 (stripOracleCircuit_wellFormed hBv_spec.2.1)
    (by dsimp only [C_bv, KannanTheorem.stripOracleCircuit]; simp only [hBv_spec.2.2.1, xWires, vWires, List.length_append, List.length_map, List.length_range])
    (stripOracleCircuit_pure _) hIn2_mem
  have h02 : ∃ suf, rBv.1 = gs0 ++ suf := suffix_trans hsuf1 hsuf2
  have hTg_ext2 : ∀ u ∈ TgWires, u < rBv.1.length := fun u hu => lt_length_of_suffix h02 (hTg_mem u hu)
  have hTv_ext2 : ∀ u ∈ TvWires, u < rBv.1.length := fun u hu => lt_length_of_suffix h02 (hTv_mem u hu)
  have hlex := wordLexLtExpr_spec (n := tot) (B := rBv.1.length) TgWires TvWires hTg_ext2 hTv_ext2
  obtain ⟨hwf3, hsuf3, hcost3, hout3, hev3⟩ := emitWExpr_spec tot _ rBv.1 hwf2 hlex.1
  have h03 : ∃ suf, rLt.1 = gs0 ++ suf := suffix_trans h02 hsuf3
  have hIn4_mem : ∀ u ∈ xWires ++ TgWires ++ uvWires, u < rLt.1.length := fun u hu =>
    lt_length_of_suffix h03 (by
      simp only [List.mem_append] at hu
      rcases hu with (h | h) | h
      · exact hxW_mem u h
      · exact hTg_mem u h
      · exact huv_mem u h)
  obtain ⟨hwf4, hsuf4, hlen4, hout4, hev4⟩ := emitSubCircuit_spec tot rLt.1 (xWires ++ TgWires ++ uvWires) C_cov
    hwf3 hC_wf (by simp only [hC_vc, xWires, TgWires, uvWires, List.length_append, List.length_map, List.length_range]) hC_pure hIn4_mem
  have h04 : ∃ suf, rCovGV.1 = gs0 ++ suf := suffix_trans h03 hsuf4
  have hIn5_mem : ∀ u ∈ xWires ++ TvWires ++ ugWires, u < rCovGV.1.length := fun u hu =>
    lt_length_of_suffix h04 (by
      simp only [List.mem_append] at hu
      rcases hu with (h | h) | h
      · exact hxW_mem u h
      · exact hTv_mem u h
      · exact hug_mem u h)
  obtain ⟨hwf5, hsuf5, hlen5, hout5, hev5⟩ := emitSubCircuit_spec tot rCovGV.1 (xWires ++ TvWires ++ ugWires) C_cov
    hwf4 hC_wf (by simp only [hC_vc, xWires, TvWires, ugWires, List.length_append, List.length_map, List.length_range]) hC_pure hIn5_mem
  have h15 : ∃ suf, rCovVG.1 = rBg.1 ++ suf := suffix_trans hsuf2 (suffix_trans hsuf3 (suffix_trans hsuf4 hsuf5))
  have h25 : ∃ suf, rCovVG.1 = rBv.1 ++ suf := suffix_trans hsuf3 (suffix_trans hsuf4 hsuf5)
  have h35 : ∃ suf, rCovVG.1 = rLt.1 ++ suf := suffix_trans hsuf4 hsuf5
  have hfin_wf : finExpr.wf tot rCovVG.1.length :=
    ⟨lt_length_of_suffix h15 hout1,
      ⟨lt_length_of_suffix h25 hout2,
        ⟨⟨lt_length_of_suffix h35 hout3, lt_length_of_suffix hsuf5 hout4⟩,
          ⟨lt_length_of_suffix h35 hout3, hout5⟩⟩⟩⟩
  have hfin_c : finExpr.cost ≤ 18 := by dsimp only [finExpr, WExpr.cost]; omega
  obtain ⟨hwf6, hsuf6, hcost6, hout6, hev6⟩ := emitWExpr_spec tot finExpr rCovVG.1 hwf5 hfin_wf
  refine ⟨hwf6, pureGatesWF_wellFormed hwf6 hout6, rfl, ?_, ?_⟩
  · have hlex_c : (wordLexLtExpr TgWires TvWires).cost ≤ 15 * 2 ^ m + 1 := by
      have := hlex.2.1; simp only [TgWires, List.length_map, List.length_range] at this; exact this
    have h0l : gs0.length = 2 + n + mg + mv := by rw [hlen0]; dsimp only [tot]; omega
    have h1l : rBg.1.length = gs0.length + C_bg.gates.length := hlen1
    have h2l : rBv.1.length = rBg.1.length + C_bv.gates.length := hlen2
    have h3l : rLt.1.length ≤ rBv.1.length + (wordLexLtExpr TgWires TvWires).cost := hcost3
    have h4l : rCovGV.1.length = rLt.1.length + C_cov.gates.length := hlen4
    have h5l : rCovVG.1.length = rCovGV.1.length + C_cov.gates.length := hlen5
    have h6l : rFin.1.length ≤ rCovVG.1.length + finExpr.cost := hcost6
    change rFin.1.length ≤ _
    clear * - h0l h1l h2l h3l h4l h5l h6l hBg_g hBv_g hlex_c hfin_c
    omega
  · intro x g v hx hg hv
    let z := x ++ g ++ v
    have hz : z.length = tot := by simp only [z, tot, List.length_append, hx, hg, hv]
    have hev0 := evalGates_initPureGates tot z hz
    have hmap_x : xWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs0 [])) = x := by
      rw [hev0]
      have h := map_lookup_init [false, true] x (g ++ v) 2 (by rfl)
      simpa only [xWires, List.map_map, Function.comp_def, z, List.append_assoc, hx] using h
    have hmap_g : gWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs0 [])) = g := by
      rw [hev0]
      have h := map_lookup_init ([false, true] ++ x) g v (2 + n) (by simp [hx]; omega)
      simpa only [gWires, List.map_map, Function.comp_def, z, List.append_assoc, hg] using h
    have hmap_v : vWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs0 [])) = v := by
      rw [hev0]
      have h := map_lookup_init ([false, true] ++ x ++ g) v [] (2 + n + mg) (by simp [hx, hg]; omega)
      simpa only [vWires, List.map_map, Function.comp_def, z, List.append_assoc, List.append_nil, hv] using h
    have hmap_Tg : TgWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs0 [])) = padWord (2 ^ m) g := by
      rw [hev0]
      have h := map_wireAt_lookup_init_ft x g v (2 + n) 0 (2 ^ m) (by omega)
      simpa only [TgWires, List.map_map, Function.comp_def, z, List.append_assoc, Nat.zero_add,
        List.drop_zero, hg] using h
    have hmap_ug : ugWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs0 [])) = padWord mU (g.drop (2 ^ m)) := by
      rw [hev0]
      have h := map_wireAt_lookup_init_ft x g v (2 + n) (2 ^ m) mU (by omega)
      simpa only [ugWires, List.map_map, Function.comp_def, z, List.append_assoc, hg] using h
    have hmap_Tv : TvWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs0 [])) = padWord (2 ^ m) v := by
      rw [hev0]
      have h := map_wireAt_lookup_init_ft (x ++ g) v [] (2 + n + mg) 0 (2 ^ m) (by simp [hx, hg]; omega)
      simpa only [TvWires, List.map_map, Function.comp_def, z, List.append_assoc, List.append_nil,
        Nat.zero_add, List.drop_zero, hv] using h
    have hmap_uv : uvWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs0 [])) = padWord mU (v.drop (2 ^ m)) := by
      rw [hev0]
      have h := map_wireAt_lookup_init_ft (x ++ g) v [] (2 + n + mg) (2 ^ m) mU (by simp [hx, hg]; omega)
      simpa only [uvWires, List.map_map, Function.comp_def, z, List.append_assoc, List.append_nil, hv] using h
    have hpres : ∀ {gs' : List OracleCircuit.Gate} {ws : List Nat},
        (∃ suf, gs' = gs0 ++ suf) → (∀ u ∈ ws, u < gs0.length) →
        ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs' [])) =
          ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs0 [])) :=
      fun hsuf hmem => List.map_congr_left fun u hu => evalGates_pure_prefix_ex z hsuf (hmem u hu)
    have hbg_val : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rBg.1 []) rBg.2 =
        evalTable m (g.take (2 ^ m)) (x.take m) := by
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitSubCircuit gs0 (xWires ++ gWires) C_bg).1 []) _ = _
      rw [hev1 z, List.map_append, hmap_x, hmap_g, evalPure_stripOracleCircuit, hBg_spec.2.2.2 x g hx hg]
    have hbv_val : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rBv.1 []) rBv.2 =
        evalTable m (v.take (2 ^ m)) (x.take m) := by
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitSubCircuit rBg.1 (xWires ++ vWires) C_bv).1 []) _ = _
      rw [hev2 z, List.map_append, hpres hsuf1 hxW_mem, hpres hsuf1 hvW_mem, hmap_x, hmap_v,
        evalPure_stripOracleCircuit, hBv_spec.2.2.2 x v hx hv]
    have hlt_val : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rLt.1 []) rLt.2 =
        wordLexLt (padWord (2 ^ m) g) (padWord (2 ^ m) v) := by
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitWExpr rBv.1 _).1 []) _ = _
      rw [hev3 z, hlex.2.2 z _ (by simp only [TgWires, TvWires, List.length_map, List.length_range]),
        hpres h02 hTg_mem, hpres h02 hTv_mem, hmap_Tg, hmap_Tv]
    have hcovGV_val : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rCovGV.1 []) rCovGV.2 =
        evalPure C_cov (x ++ padWord (2 ^ m) g ++ padWord mU (v.drop (2 ^ m))) := by
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitSubCircuit rLt.1 _ C_cov).1 []) _ = _
      rw [hev4 z, List.map_append, List.map_append,
        hpres h03 hxW_mem, hpres h03 hTg_mem, hpres h03 huv_mem, hmap_x, hmap_Tg, hmap_uv]
    have hcovVG_val : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z rCovVG.1 []) rCovVG.2 =
        evalPure C_cov (x ++ padWord (2 ^ m) v ++ padWord mU (g.drop (2 ^ m))) := by
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitSubCircuit rCovGV.1 _ C_cov).1 []) _ = _
      rw [hev5 z, List.map_append, List.map_append,
        hpres h04 hxW_mem, hpres h04 hTv_mem, hpres h04 hug_mem, hmap_x, hmap_Tv, hmap_ug]
    change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (emitWExpr rCovVG.1 finExpr).1 []) _ = _
    rw [hev6 z]
    dsimp only [finExpr, WExpr.eval]
    rw [evalGates_pure_prefix_ex z h15 hout1, evalGates_pure_prefix_ex z h25 hout2,
      evalGates_pure_prefix_ex z h35 hout3, evalGates_pure_prefix_ex z hsuf5 hout4,
      hbg_val, hbv_val, hlt_val, hcovGV_val, hcovVG_val]
    cases evalTable m (g.take (2 ^ m)) (x.take m) <;>
      cases evalTable m (v.take (2 ^ m)) (x.take m) <;>
      cases wordLexLt (padWord (2 ^ m) g) (padWord (2 ^ m) v) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true,
        Bool.true_or, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

attribute [local irreducible] tableDuelCircuit

private theorem prefixVarCount_mono {S₁ S₂ : Nat} (h : S₁ ≤ S₂) :
    prefixVarCount S₁ ≤ prefixVarCount S₂ :=
  (KannanTheorem.prefixVarCount_spec S₁).2.2 (prefixVarCount S₂)
    (Nat.le_trans (Nat.add_le_add_right h 1) (KannanTheorem.prefixVarCount_spec S₂).1)

private theorem falsumCircuit_poly_spec (N m c C K : Nat) (hm : m ≤ c * (N + 1) ^ (2 * K))
    (hK : 1 ≤ K) (hc : c ≤ C) (hC : 2 ≤ C) :
    let Cf : OracleCircuit.Circuit := ⟨N + m, [.falsum], 0⟩
    (OracleCircuit.encode Cf).length ≤ 8 * (C + 1) ^ 2 * (N + 1) ^ (2 * K) ∧
    Cf.WellFormed ∧ Cf.varCount = N + m ∧ ∀ z, evalPure Cf z = false := by
  let Cf : OracleCircuit.Circuit := ⟨N + m, [.falsum], 0⟩
  have henc : (OracleCircuit.encode Cf).length ≤ N + m + 10 := by
    simp only [Cf, OracleCircuit.encode, OracleCircuit.encodeGates, OracleCircuit.encodeGate,
      OracleCircuit.unary_length, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_cons, List.length_nil]
    omega
  have h1 : 1 ≤ N + 1 := Nat.succ_pos N
  have hpow : 1 ≤ (N + 1) ^ (2 * K) := Nat.pow_pos h1
  have hNK : N ≤ (N + 1) ^ (2 * K) := Nat.le_trans (Nat.le_succ N)
    (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ 2 * K))
  have hsq : 1 + c + 10 ≤ 8 * (C + 1) ^ 2 := by
    have hle : C + 1 ≤ (C + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos C)
    have := Nat.mul_le_mul_left 8 hle; omega
  have h10 : N + m + 10 ≤ (1 + c + 10) * (N + 1) ^ (2 * K) := by
    simp only [Nat.add_mul, Nat.one_mul]; omega
  refine ⟨Nat.le_trans henc (Nat.le_trans h10 (Nat.mul_le_mul_right _ hsq)),
    ⟨Nat.zero_lt_one, fun ⟨i, hi⟩ => by simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi; rfl⟩,
    rfl, fun _ => rfl⟩

private def covInputLen (c k n : Nat) : Nat :=
  n + 2 ^ (prefixVarCount (c * (n + 1) ^ k))

private theorem covInputLen_strictMono (c k : Nat) {n₁ n₂ : Nat} (h : n₁ < n₂) :
    covInputLen c k n₁ < covInputLen c k n₂ := by
  dsimp only [covInputLen]
  have hS : c * (n₁ + 1) ^ k ≤ c * (n₂ + 1) ^ k :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
  have hm : prefixVarCount (c * (n₁ + 1) ^ k) ≤ prefixVarCount (c * (n₂ + 1) ^ k) :=
    prefixVarCount_mono hS
  have hp : 2 ^ prefixVarCount (c * (n₁ + 1) ^ k) ≤ 2 ^ prefixVarCount (c * (n₂ + 1) ^ k) :=
    Nat.pow_le_pow_right (by decide) hm
  omega

private def invCovInputLen (c k len : Nat) : Nat :=
  ((List.range (len + 1)).find? fun n => covInputLen c k n == len).getD 0

private theorem invCovInputLen_spec (c k n : Nat) :
    invCovInputLen c k (covInputLen c k n) = n := by
  dsimp only [invCovInputLen]
  have hle : n < covInputLen c k n + 1 := Nat.lt_succ_of_le (Nat.le_add_right _ _)
  cases hf : (List.range (covInputLen c k n + 1)).find? (fun m => covInputLen c k m == covInputLen c k n) with
  | none =>
      have hnot := List.find?_eq_none.mp hf n (List.mem_range.mpr hle)
      simp at hnot
  | some m =>
      simp only [Option.getD_some]
      have hm := List.find?_some hf
      simp only [beq_iff_eq] at hm
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := covInputLen_strictMono c k hlt; omega
      · have := covInputLen_strictMono c k hgt; omega

private theorem invCovInputLen_le (c k len : Nat) : invCovInputLen c k len ≤ len := by
  dsimp only [invCovInputLen]
  cases hf : (List.range (len + 1)).find? (fun n => covInputLen c k n == len) with
  | none => exact Nat.zero_le _
  | some m =>
      simp only [Option.getD_some]
      have hmem := List.mem_of_find?_eq_some hf
      simp only [List.mem_range] at hmem
      omega

private theorem firstHardTable_lt_covered {m S : Nat} (hS : S + 1 ≤ 2 ^ m) {T' : Word}
    (hT' : T'.length = 2 ^ m) (hlt : wordLexLt T' (firstHardTable m S) = true) :
    T' ∈ coveredTables m S := by
  obtain ⟨_, _, pre, _, hsplit, hpre_cov⟩ := ConstructiveKarpLipton.firstHardTable_spec hS
  exact hpre_cov T' ((KannanTheorem.mem_prefix_wordsOfLen_iff_wordLexLt hsplit hT').mpr hlt)

/-- **`J12b` Core Collapse (`100%` `[propext, Quot.sound]`):**
Under `SATCertificate.satWord ∈ P/poly`, every Kannan hard language `kannanHardLang c k` collapses
all the way into Hirsch–Volkovich's input-oblivious class `InPolyOM` (strictly strengthening
`F9`'s `o2p_collapse_under_karp_lipton` from `O_2^p` down into `OM ⊆ OMIN ∩ P^{prOMA} ∩ ZPP^{ONP}`). -/
theorem kannanHardLang_inPolyOM_of_inPPoly_satWord (c k : Nat)
    (h_sat : InPPoly SATCertificate.satWord) :
    InPolyOM (kannanHardLang c k) := by
  let S_fn : Nat → Nat := fun n => c * (n + 1) ^ k
  let m_fn : Nat → Nat := fun n => prefixVarCount (S_fn n)
  let covLang : Word → Bool := fun z =>
    let n := invCovInputLen c k z.length
    if z.length == covInputLen c k n then
      decide (z.drop n ∈ coveredTables (m_fn n) (S_fn n))
    else false
  let covVerif : Word → Word → Bool := fun z w =>
    let n := invCovInputLen c k z.length
    if z.length == covInputLen c k n then
      decide (m_fn n + 3 ≤ S_fn n) &&
        KannanTheorem.witnessCircuitCheck (m_fn n) (S_fn n) (z.drop n)
          (padWord (KannanTheorem.synthWitnessLen (S_fn n)) w)
    else false
  let cw0 := 9 * (c + 1) ^ 2
  let kw0 := 2 * k
  have hW_le : ∀ N : Nat,
      KannanTheorem.synthWitnessLen (S_fn (invCovInputLen c k N)) ≤ cw0 * (N + 1) ^ kw0 := by
    intro N
    let n := invCovInputLen c k N
    have hnN : n ≤ N := invCovInputLen_le c k N
    have h1 : 1 ≤ N + 1 := Nat.succ_pos N
    have hSn : S_fn n ≤ c * (N + 1) ^ k :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
    have hS1 : S_fn n + 1 ≤ (c + 1) * (N + 1) ^ k := by
      have hp1 : 1 ≤ (N + 1) ^ k := Nat.pow_pos h1
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hsq : (S_fn n + 1) ^ 2 ≤ (c + 1) ^ 2 * (N + 1) ^ kw0 := by
      have hp := Nat.pow_le_pow_left hS1 2
      rw [Nat.mul_pow, ← Nat.pow_mul (N + 1) k 2, Nat.mul_comm k 2] at hp
      exact hp
    exact Nat.le_trans (synthWitnessLen_le (S_fn n))
      (by have hm := Nat.mul_le_mul_left 9 hsq; rwa [← Nat.mul_assoc] at hm)
  have hcovVerif_circ : ∃ cf kf, HasPolyCircuits₂ covVerif cw0 kw0 cf kf := by
    let C_S := max c 1
    let K_S := max k 1
    let C_g := 120 * (C_S + 6) ^ 3 +
      (2 * C_S + 1) * (8 * (2 * C_S + 1 + cw0 + 45 * C_S ^ 3 + 130 * C_S ^ 2 + 205 * C_S + 10) ^ 2 + 13) +
      9 * (C_S + 1) ^ 2 + 60
    let K_g := 7 * K_S
    let C_tot := 5 + 2 * cw0 + C_g
    refine ⟨8 * (C_tot + 1) ^ 2, 2 * K_g, fun N mw hmw => ?_⟩
    let n := invCovInputLen c k N
    by_cases hmatch : N = covInputLen c k n
    · have hS_le : S_fn n ≤ C_S * (N + 1) ^ K_S := by
        have hnN : n ≤ N := invCovInputLen_le c k N
        have h1 : 1 ≤ N + 1 := Nat.succ_pos N
        exact Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k))
          (Nat.mul_le_mul (Nat.le_max_left c 1) (Nat.pow_le_pow_right h1 (Nat.le_max_left k 1)))
      let S := S_fn n
      let m := m_fn n
      let W := KannanTheorem.synthWitnessLen S
      have h2m_le : 2 ^ m ≤ 2 * S + 1 := (KannanTheorem.prefixVarCount_spec S).2.1
      have hm_le : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
      let Ccc := coveredCheckCircuit m S
      have hCcc := coveredCheckCircuit_spec m S
      let gs0 := initPureGates (N + mw)
      have hwf0 : PureGatesWF (N + mw) gs0 := initPureGates_wf (N + mw)
      have hlen0 : gs0.length = 2 + (N + mw) := initPureGates_length (N + mw)
      let tWires : List Nat := (List.range (2 ^ m)).map fun i => 2 + n + i
      let wWires : List Nat := (List.range W).map fun i => if i < mw then 2 + N + i else 0
      have hin_mem : ∀ u ∈ tWires ++ wWires, u < gs0.length := fun u hu => by
        rw [hlen0]
        simp only [tWires, wWires, List.mem_append, List.mem_map, List.mem_range] at hu
        rcases hu with ⟨i, hi, rfl⟩ | ⟨i, _, rfl⟩
        · have : n + 2 ^ m = N := hmatch.symm
          omega
        · split_ifs <;> omega
      let rC := emitSubCircuit gs0 (tWires ++ wWires) Ccc
      obtain ⟨hwf1, _, hlen1, hout1, hev1⟩ := emitSubCircuit_spec (N + mw) gs0 (tWires ++ wWires) Ccc
        hwf0 hCcc.2.1 (by rw [hCcc.2.2.1]; simp [tWires, wWires]; rfl) (pureGatesWF_pure hCcc.1) hin_mem
      let Cfin : OracleCircuit.Circuit := ⟨N + mw, rC.1, rC.2⟩
      have hCfin_wf : Cfin.WellFormed := pureGatesWF_wellFormed hwf1 hout1
      have hCfin_pure : ∀ gt ∈ Cfin.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us := pureGatesWF_pure hwf1
      have h1 : 1 ≤ N + 1 := Nat.succ_pos N
      have hpow1 : ∀ e, 1 ≤ (N + 1) ^ e := fun e => Nat.pow_pos h1
      have hNK : N ≤ (N + 1) ^ K_g := Nat.le_trans (Nat.le_succ N)
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by omega : 1 ≤ K_g))
      have hmwK : mw ≤ cw0 * (N + 1) ^ K_g := poly_bound_up hmw (Nat.le_refl _) (by omega)
      have hCcc_g : Ccc.gates.length ≤ C_g * (N + 1) ^ K_g := by
        have hS1 : S ≤ C_S * (N + 1) ^ K_S := hS_le
        have hS6 : S + 6 ≤ (C_S + 6) * (N + 1) ^ K_S := by
          have := hpow1 K_S; rw [Nat.add_mul]; omega
        have hS6_3 : (S + 6) ^ 3 ≤ (C_S + 6) ^ 3 * (N + 1) ^ (3 * K_S) := by
          have hp := Nat.pow_le_pow_left hS6 3
          rw [Nat.mul_pow, ← Nat.pow_mul (N + 1) K_S 3, Nat.mul_comm K_S 3] at hp; exact hp
        have hS1_2 : (S + 1) ^ 2 ≤ (C_S + 1) ^ 2 * (N + 1) ^ (2 * K_S) := by
          have h1s : S + 1 ≤ (C_S + 1) * (N + 1) ^ K_S := by have := hpow1 K_S; rw [Nat.add_mul]; omega
          have hp := Nat.pow_le_pow_left h1s 2
          rw [Nat.mul_pow, ← Nat.pow_mul (N + 1) K_S 2, Nat.mul_comm K_S 2] at hp; exact hp
        have h2mK : 2 ^ m ≤ (2 * C_S + 1) * (N + 1) ^ K_S := by
          have := hpow1 K_S; rw [Nat.add_mul, Nat.mul_assoc]; omega
        have hS2 : S ^ 2 ≤ C_S ^ 2 * (N + 1) ^ (2 * K_S) := by
          have hp := Nat.pow_le_pow_left hS1 2
          rw [Nat.mul_pow C_S, ← Nat.pow_mul (N + 1) K_S 2, Nat.mul_comm K_S 2] at hp; exact hp
        have hS3 : S ^ 3 ≤ C_S ^ 3 * (N + 1) ^ (3 * K_S) := by
          have hp := Nat.pow_le_pow_left hS1 3
          rw [Nat.mul_pow C_S, ← Nat.pow_mul (N + 1) K_S 3, Nat.mul_comm K_S 3] at hp; exact hp
        have hW3 : W ≤ cw0 * (N + 1) ^ (3 * K_S) := poly_bound_up (hW_le N) (Nat.le_refl _) (by omega)
        have hinner : m + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10 ≤
            (2 * C_S + 1 + cw0 + 45 * C_S ^ 3 + 130 * C_S ^ 2 + 205 * C_S + 10) * (N + 1) ^ (3 * K_S) := by
          have ha : m ≤ (2 * C_S + 1) * (N + 1) ^ (3 * K_S) :=
            poly_bound_up (Nat.le_trans hm_le h2mK) (Nat.le_refl _) (by omega)
          have hb : S ^ 2 ≤ C_S ^ 2 * (N + 1) ^ (3 * K_S) := poly_bound_up hS2 (Nat.le_refl _) (by omega)
          have hc : S ≤ C_S * (N + 1) ^ (3 * K_S) := poly_bound_up hS1 (Nat.le_refl _) (by omega)
          have hd : 1 ≤ (N + 1) ^ (3 * K_S) := hpow1 (3 * K_S)
          simp only [Nat.add_mul, Nat.one_mul]
          rw [Nat.add_mul, Nat.one_mul] at ha
          have h45 : 45 * S ^ 3 ≤ 45 * C_S ^ 3 * (N + 1) ^ (3 * K_S) := by
            have := Nat.mul_le_mul_left 45 hS3; rwa [← Nat.mul_assoc 45 (C_S ^ 3)] at this
          have h130 : 130 * S ^ 2 ≤ 130 * C_S ^ 2 * (N + 1) ^ (3 * K_S) := by
            have := Nat.mul_le_mul_left 130 hb; rwa [← Nat.mul_assoc 130 (C_S ^ 2)] at this
          have h205 : 205 * S ≤ 205 * C_S * (N + 1) ^ (3 * K_S) := by
            have := Nat.mul_le_mul_left 205 hc; rwa [← Nat.mul_assoc 205 C_S] at this
          clear * - ha hW3 h45 h130 h205 hd
          omega
        have hinner2 : (m + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 ≤
            (2 * C_S + 1 + cw0 + 45 * C_S ^ 3 + 130 * C_S ^ 2 + 205 * C_S + 10) ^ 2 * (N + 1) ^ (6 * K_S) := by
          have hp := Nat.pow_le_pow_left hinner 2
          rw [Nat.mul_pow (2 * C_S + 1 + cw0 + 45 * C_S ^ 3 + 130 * C_S ^ 2 + 205 * C_S + 10),
            ← Nat.pow_mul (N + 1) (3 * K_S) 2] at hp
          simpa only [show 3 * K_S * 2 = 6 * K_S from by omega] using hp
        have hprod : 2 ^ m * (8 * (m + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 + 13) ≤
            (2 * C_S + 1) * (8 * (2 * C_S + 1 + cw0 + 45 * C_S ^ 3 + 130 * C_S ^ 2 + 205 * C_S + 10) ^ 2 + 13) *
              (N + 1) ^ K_g := by
          have hbr : 8 * (m + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 + 13 ≤
              (8 * (2 * C_S + 1 + cw0 + 45 * C_S ^ 3 + 130 * C_S ^ 2 + 205 * C_S + 10) ^ 2 + 13) *
                (N + 1) ^ (6 * K_S) := by
            have := hpow1 (6 * K_S); have h8 := Nat.mul_le_mul_left 8 hinner2
            rw [Nat.add_mul, Nat.mul_assoc]; omega
          have hm2 := Nat.mul_le_mul h2mK hbr
          have heq : (2 * C_S + 1) * (N + 1) ^ K_S *
              ((8 * (2 * C_S + 1 + cw0 + 45 * C_S ^ 3 + 130 * C_S ^ 2 + 205 * C_S + 10) ^ 2 + 13) *
                (N + 1) ^ (6 * K_S)) =
              (2 * C_S + 1) * (8 * (2 * C_S + 1 + cw0 + 45 * C_S ^ 3 + 130 * C_S ^ 2 + 205 * C_S + 10) ^ 2 + 13) *
                (N + 1) ^ K_g := by
            have hp : (N + 1) ^ K_S * (N + 1) ^ (6 * K_S) = (N + 1) ^ K_g := by
              rw [← Nat.pow_add]; congr 1; omega
            calc _ = ((2 * C_S + 1) * (8 * (2 * C_S + 1 + cw0 + 45 * C_S ^ 3 + 130 * C_S ^ 2 + 205 * C_S + 10) ^ 2 + 13)) *
                    ((N + 1) ^ K_S * (N + 1) ^ (6 * K_S)) := by ac_rfl
              _ = _ := by rw [hp]
          exact heq ▸ hm2
        have ht1 : 120 * (S + 6) ^ 3 ≤ 120 * (C_S + 6) ^ 3 * (N + 1) ^ K_g := by
          have := poly_bound_up hS6_3 (Nat.le_refl _) (by omega : 3 * K_S ≤ K_g)
          have h120 := Nat.mul_le_mul_left 120 this
          rwa [← Nat.mul_assoc] at h120
        have ht3 : 9 * (S + 1) ^ 2 ≤ 9 * (C_S + 1) ^ 2 * (N + 1) ^ K_g := by
          have := poly_bound_up hS1_2 (Nat.le_refl _) (by omega : 2 * K_S ≤ K_g)
          have h9 := Nat.mul_le_mul_left 9 this
          rwa [← Nat.mul_assoc] at h9
        have h60 : 60 ≤ 60 * (N + 1) ^ K_g := Nat.le_mul_of_pos_right 60 (hpow1 K_g)
        have hbase : Ccc.gates.length ≤ 120 * (S + 6) ^ 3 +
            2 ^ m * (8 * (m + W + 45 * S ^ 3 + 130 * S ^ 2 + 205 * S + 10) ^ 2 + 13) +
            9 * (S + 1) ^ 2 + 60 := hCcc.2.2.2.1
        dsimp only [C_g]
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
        clear * - hbase ht1 hprod ht3 h60
        omega
      have hCfin_len : (OracleCircuit.encode Cfin).length ≤ 8 * (C_tot + 1) ^ 2 * (N + 1) ^ (2 * K_g) := by
        have henc := encode_pure_circuit_length_le Cfin hCfin_wf rfl hCfin_pure
        have hN_tot : Cfin.varCount + Cfin.gates.length + 1 ≤ (C_tot + 1) * (N + 1) ^ K_g := by
          have hgl : Cfin.gates.length = 2 + (N + mw) + Ccc.gates.length := by
            dsimp only [Cfin, rC]; rw [hlen1, hlen0]
          have h1g : 1 ≤ (N + 1) ^ K_g := hpow1 K_g
          dsimp only [Cfin, C_tot] at hgl ⊢
          simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          clear * - hgl hNK hmwK hCcc_g h1g
          omega
        have hsq := Nat.pow_le_pow_left hN_tot 2
        rw [Nat.mul_pow, ← Nat.pow_mul (N + 1) K_g 2, Nat.mul_comm K_g 2] at hsq
        exact Nat.le_trans henc (by have hm := Nat.mul_le_mul_left 8 hsq; rwa [← Nat.mul_assoc] at hm)
      refine ⟨Cfin, hCfin_len, hCfin_wf, rfl, fun z w hz hw => ?_⟩
      have hzw : (z ++ w).length = N + mw := by simp [hz, hw]
      have hev0 := evalGates_initPureGates (N + mw) (z ++ w) hzw
      have ht_len : (z.drop n).length = 2 ^ m := by
        have : n + 2 ^ m = N := hmatch.symm
        simp [hz]; omega
      have hmap_t : tWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (z ++ w) gs0 [])) = z.drop n := by
        rw [hev0]
        have hz_sp : z = z.take n ++ z.drop n := (List.take_append_drop n z).symm
        have htk_len : (z.take n).length = n := List.length_take_of_le (by have : n + 2 ^ m = N := hmatch.symm; omega)
        have h := map_lookup_init ([false, true] ++ z.take n) (z.drop n) w (2 + n) (by simp [htk_len]; omega)
        have hcat : ([false, true] ++ z.take n) ++ z.drop n ++ w = [false, true] ++ (z ++ w) := by
          rw [List.append_assoc, List.append_assoc, ← List.append_assoc (z.take n), ← hz_sp]
        rw [hcat, ht_len] at h
        simpa only [tWires, List.map_map, Function.comp_def] using h
      have hmap_w : wWires.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (z ++ w) gs0 [])) = padWord W w := by
        rw [hev0]
        have h := map_wireAt_lookup_init_ft z w [] (2 + N) 0 W (by simp [hz])
        simpa only [wWires, List.map_map, Function.comp_def, List.append_assoc, List.append_nil,
          Nat.zero_add, List.drop_zero, hw] using h
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (z ++ w) (emitSubCircuit gs0 (tWires ++ wWires) Ccc).1 [])
        (emitSubCircuit gs0 (tWires ++ wWires) Ccc).2 = _
      rw [hev1 (z ++ w), List.map_append, hmap_t, hmap_w]
      dsimp only [covVerif]
      rw [hz]
      change evalPure Ccc (z.drop n ++ padWord W w) =
        if (N == covInputLen c k n) = true then
          decide (m + 3 ≤ S) && KannanTheorem.witnessCircuitCheck m S (z.drop n) (padWord W w)
        else false
      simp only [hmatch, beq_self_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [hCcc.2.2.2.2 (z.drop n) (padWord W w) ht_len (padWord_length W w),
        Bool.and_eq_true, decide_eq_true_eq]
    · obtain ⟨hCf_len, hCf_wf, hCf_vc, hCf_ev⟩ := falsumCircuit_poly_spec N mw cw0 C_tot K_g
        (poly_bound_up hmw (Nat.le_refl _) (by omega)) (by omega) (by dsimp only [C_tot]; omega) (by dsimp only [C_tot]; omega)
      refine ⟨_, hCf_len, hCf_wf, hCf_vc, fun z w hz _ => ?_⟩
      rw [hCf_ev]; dsimp only [covVerif]
      have hne : (z.length == covInputLen c k (invCovInputLen c k z.length)) = false := by rw [hz]; exact beq_false_of_ne hmatch
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rcases hcovVerif_circ with ⟨cfV, kfV, hcovV_circ⟩
  have hcovLang_NP : ∀ z : Word, covLang z = true ↔
      ∃ w : Word, w.length = cw0 * (z.length + 1) ^ kw0 ∧ covVerif z w = true := by
    intro z
    dsimp only [covLang, covVerif]
    let n := invCovInputLen c k z.length
    change (if (z.length == covInputLen c k n) = true then
        decide (z.drop n ∈ coveredTables (m_fn n) (S_fn n)) else false) = true ↔
      ∃ w : Word, w.length = cw0 * (z.length + 1) ^ kw0 ∧
        (if (z.length == covInputLen c k n) = true then
          decide (m_fn n + 3 ≤ S_fn n) &&
            KannanTheorem.witnessCircuitCheck (m_fn n) (S_fn n) (z.drop n)
              (padWord (KannanTheorem.synthWitnessLen (S_fn n)) w)
        else false) = true
    by_cases hmatch : z.length = covInputLen c k n
    · have hb : (z.length == covInputLen c k n) = true := beq_iff_eq.mpr hmatch
      simp only [hb, ↓reduceIte, decide_eq_true_eq, Bool.and_eq_true]
      have ht_len : (z.drop n).length = 2 ^ (m_fn n) := by
        rw [List.length_drop, hmatch]; exact Nat.add_sub_cancel_left n (2 ^ (m_fn n))
      rw [KannanTheorem.mem_coveredTables_iff_exists_witness]
      constructor
      · rintro ⟨hm3, _, w, hw_len, hw_chk⟩
        have hWle : KannanTheorem.synthWitnessLen (S_fn n) ≤ cw0 * (z.length + 1) ^ kw0 := hW_le z.length
        let w_pad := w ++ List.replicate (cw0 * (z.length + 1) ^ kw0 - w.length) false
        refine ⟨w_pad, by simp only [w_pad, List.length_append, List.length_replicate]; omega, hm3, ?_⟩
        have htk : padWord (KannanTheorem.synthWitnessLen (S_fn n)) w_pad = w := by
          rw [padWord_take_of_le (by simp only [w_pad, List.length_append, List.length_replicate]; omega)]
          exact List.take_left' hw_len
        rw [htk]; exact hw_chk
      · rintro ⟨w, _, hm3, hw_chk⟩
        exact ⟨hm3, ht_len, padWord (KannanTheorem.synthWitnessLen (S_fn n)) w, padWord_length _ _, hw_chk⟩
    · have hb : (z.length == covInputLen c k n) = false := beq_false_of_ne hmatch
      simp [hb]
  obtain ⟨Vcov, cU, kU, cfU, kfU, hVcov_circ, hVcov_wit⟩ :=
    inCircuitNP_implies_inPolyONP_of_inPPoly_satWord covVerif cw0 kw0 cfV kfV hcovV_circ hcovLang_NP h_sat
  let mU_fn : Nat → Nat := fun n => cU * (covInputLen c k n + 1) ^ kU
  let C_N := 2 * max c 1 + 3
  let K_N := max k 1
  have hN_le : ∀ n : Nat, covInputLen c k n + 1 ≤ C_N * (n + 1) ^ K_N := by
    intro n
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h2m : 2 ^ m_fn n ≤ 2 * S_fn n + 1 := (KannanTheorem.prefixVarCount_spec (S_fn n)).2.1
    have hSn : S_fn n ≤ max c 1 * (n + 1) ^ K_N :=
      Nat.mul_le_mul (Nat.le_max_left c 1) (Nat.pow_le_pow_right h1 (Nat.le_max_left k 1))
    have h2Sn : 2 * S_fn n ≤ 2 * (max c 1 * (n + 1) ^ K_N) := Nat.mul_le_mul_left 2 hSn
    have hn1 : n + 1 ≤ (n + 1) ^ K_N := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right k 1)
    have h1K : 1 ≤ (n + 1) ^ K_N := Nat.pow_pos h1
    dsimp only [covInputLen, C_N, m_fn, S_fn] at h2m h2Sn ⊢
    simp only [Nat.add_mul, Nat.mul_assoc]
    omega
  let cg := (2 * max c 1 + 1) + cU * C_N ^ kU
  let kg := max K_N (K_N * kU)
  have h2m_mU_le : ∀ n : Nat, 2 ^ m_fn n + mU_fn n ≤ cg * (n + 1) ^ kg := by
    intro n
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h2m : 2 ^ m_fn n ≤ (2 * max c 1 + 1) * (n + 1) ^ kg := by
      have h2m0 : 2 ^ m_fn n ≤ 2 * S_fn n + 1 := (KannanTheorem.prefixVarCount_spec (S_fn n)).2.1
      have hSn : S_fn n ≤ max c 1 * (n + 1) ^ kg :=
        Nat.mul_le_mul (Nat.le_max_left c 1) (Nat.pow_le_pow_right h1 (le_trans (Nat.le_max_left k 1) (Nat.le_max_left _ _)))
      have h1k : 1 ≤ (n + 1) ^ kg := Nat.pow_pos h1
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
    have hmU : mU_fn n ≤ (cU * C_N ^ kU) * (n + 1) ^ kg := by
      have hp := Nat.pow_le_pow_left (hN_le n) kU
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K_N kU] at hp
      have hm := Nat.mul_le_mul_left cU hp
      rw [← Nat.mul_assoc] at hm
      exact poly_bound_up hm (Nat.le_refl _) (Nat.le_max_right _ _)
    dsimp only [cg]; rw [Nat.add_mul]; omega
  let D : Word → Word → Bool := fun x g =>
    evalTable (m_fn x.length) (g.take (2 ^ m_fn x.length)) (x.take (m_fn x.length))
  let Test : Word → Word → Word → Bool := fun x g v =>
    let n := x.length
    let m := m_fn n
    let bg := evalTable m (g.take (2 ^ m)) (x.take m)
    let bv := evalTable m (v.take (2 ^ m)) (x.take m)
    let Tg := padWord (2 ^ m) g
    let ug := padWord (mU_fn n) (g.drop (2 ^ m))
    let Tv := padWord (2 ^ m) v
    let uv := padWord (mU_fn n) (v.drop (2 ^ m))
    if !bg then false
    else if bv then true
    else if wordLexLt Tg Tv then !Vcov (x ++ Tg) uv
    else Vcov (x ++ Tv) ug
  have hD_circ : ∃ cd kd, HasPolyCircuits₂ D cg kg cd kd := by
    let C_d := 1 + cg + 10 * (2 * max c 1 + 1) + 1
    let K_d := max kg 1
    refine ⟨8 * C_d ^ 2, 2 * K_d, fun n mg hmg => ?_⟩
    have hs := evalTableMuxCircuit_spec n mg (m_fn n)
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hpow : 1 ≤ (n + 1) ^ K_d := Nat.pow_pos h1
    have hnK : n ≤ (n + 1) ^ K_d := Nat.le_trans (Nat.le_succ n)
      (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right kg 1))
    have hmgK : mg ≤ cg * (n + 1) ^ K_d := poly_bound_up hmg (Nat.le_refl _) (Nat.le_max_left kg 1)
    have h2mK : 2 ^ m_fn n ≤ (2 * max c 1 + 1) * (n + 1) ^ K_d := by
      have h2m0 : 2 ^ m_fn n ≤ 2 * S_fn n + 1 := (KannanTheorem.prefixVarCount_spec (S_fn n)).2.1
      have hSn : S_fn n ≤ max c 1 * (n + 1) ^ K_d :=
        Nat.mul_le_mul (Nat.le_max_left c 1)
          (Nat.pow_le_pow_right h1 (le_trans (Nat.le_max_left k 1) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left kg 1))))
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
    have h10m : 10 * 2 ^ m_fn n ≤ 10 * ((2 * max c 1 + 1) * (n + 1) ^ K_d) :=
      Nat.mul_le_mul_left 10 h2mK
    have hsum : n + mg + 10 * 2 ^ m_fn n + 1 ≤ C_d * (n + 1) ^ K_d := by
      dsimp only [C_d]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc] at h10m ⊢
      clear * - hnK hmgK h10m hpow; omega
    have hsq := Nat.pow_le_pow_left hsum 2
    rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K_d 2, Nat.mul_comm K_d 2] at hsq
    refine ⟨evalTableMuxCircuit n mg (m_fn n),
      Nat.le_trans hs.1 (by have hm := Nat.mul_le_mul_left 8 hsq; rwa [← Nat.mul_assoc] at hm),
      hs.2.1, hs.2.2.1, fun x g hx hg => by rw [hs.2.2.2 x g hx hg]; dsimp only [D]; rw [hx]⟩
  have hTest_circ : ∃ ct kt, HasPolyCircuits₃ Test cg kg cg kg ct kt := by
    let C_bm := 1 + cg + 10 * (2 * max c 1 + 1) + 1
    let C_u := cfU * C_N ^ kfU
    let K_u := K_N * kfU
    let K_t := max (max (2 * max kg 1) K_u) 1
    let C_t := 3 + 4 * cg + 16 * C_bm ^ 2 + 15 * (2 * max c 1 + 1) + 2 * C_u + 25
    refine ⟨8 * (C_t + 1) ^ 2, 2 * K_t, fun n mg mv hmg hmv => ?_⟩
    obtain ⟨C_cov0, hC0_len, hC0_wf, hC0_vc, hC0_ev⟩ :=
      hVcov_circ (covInputLen c k n) (mU_fn n) (Nat.le_refl _)
    let C_cov := KannanTheorem.stripOracleCircuit C_cov0
    have hC_wf : C_cov.WellFormed := stripOracleCircuit_wellFormed hC0_wf
    have hC_vc : C_cov.varCount = n + 2 ^ m_fn n + mU_fn n := hC0_vc
    have hC_pure : ∀ gt ∈ C_cov.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us :=
      stripOracleCircuit_pure C_cov0
    have htd := tableDuelCircuit_spec n mg mv (m_fn n) C_cov (mU_fn n) hC_wf hC_vc hC_pure
    let Cfin := tableDuelCircuit n mg mv (m_fn n) C_cov (mU_fn n)
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hpow : 1 ≤ (n + 1) ^ K_t := Nat.pow_pos h1
    have hnK : n ≤ (n + 1) ^ K_t := Nat.le_trans (Nat.le_succ n)
      (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right _ 1))
    have hmgK : mg ≤ cg * (n + 1) ^ K_t :=
      poly_bound_up hmg (Nat.le_refl _) (by omega)
    have hmvK : mv ≤ cg * (n + 1) ^ K_t :=
      poly_bound_up hmv (Nat.le_refl _) (by omega)
    have h2mK : 2 ^ m_fn n ≤ (2 * max c 1 + 1) * (n + 1) ^ (max kg 1) := by
      have h2m0 : 2 ^ m_fn n ≤ 2 * S_fn n + 1 := (KannanTheorem.prefixVarCount_spec (S_fn n)).2.1
      have hSn : S_fn n ≤ max c 1 * (n + 1) ^ (max kg 1) :=
        Nat.mul_le_mul (Nat.le_max_left c 1)
          (Nat.pow_le_pow_right h1 (le_trans (Nat.le_max_left k 1) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left kg 1))))
      have := Nat.pow_pos h1 (n := max kg 1)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
    have h10m_k : 10 * 2 ^ m_fn n ≤ 10 * ((2 * max c 1 + 1) * (n + 1) ^ (max kg 1)) :=
      Nat.mul_le_mul_left 10 h2mK
    have hbm_g : (n + mg + 10 * 2 ^ m_fn n + 1) ^ 2 ≤ C_bm ^ 2 * (n + 1) ^ K_t := by
      have h1k := Nat.pow_pos h1 (n := max kg 1)
      have hn1 : n ≤ (n + 1) ^ (max kg 1) := Nat.le_trans (Nat.le_succ n)
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right kg 1))
      have hmg1 : mg ≤ cg * (n + 1) ^ (max kg 1) := poly_bound_up hmg (Nat.le_refl _) (Nat.le_max_left kg 1)
      have hs : n + mg + 10 * 2 ^ m_fn n + 1 ≤ C_bm * (n + 1) ^ (max kg 1) := by
        dsimp only [C_bm]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc] at h10m_k ⊢
        clear * - hn1 hmg1 h10m_k h1k; omega
      have hp := Nat.pow_le_pow_left hs 2
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) (max kg 1) 2, Nat.mul_comm (max kg 1) 2] at hp
      exact poly_bound_up hp (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have hbm_v : (n + mv + 10 * 2 ^ m_fn n + 1) ^ 2 ≤ C_bm ^ 2 * (n + 1) ^ K_t := by
      have h1k := Nat.pow_pos h1 (n := max kg 1)
      have hn1 : n ≤ (n + 1) ^ (max kg 1) := Nat.le_trans (Nat.le_succ n)
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right kg 1))
      have hmv1 : mv ≤ cg * (n + 1) ^ (max kg 1) := poly_bound_up hmv (Nat.le_refl _) (Nat.le_max_left kg 1)
      have hs : n + mv + 10 * 2 ^ m_fn n + 1 ≤ C_bm * (n + 1) ^ (max kg 1) := by
        dsimp only [C_bm]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc] at h10m_k ⊢
        clear * - hn1 hmv1 h10m_k h1k; omega
      have hp := Nat.pow_le_pow_left hs 2
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) (max kg 1) 2, Nat.mul_comm (max kg 1) 2] at hp
      exact poly_bound_up hp (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have hCu_g : C_cov.gates.length ≤ C_u * (n + 1) ^ K_t := by
      have h1g : C_cov.gates.length ≤ cfU * (covInputLen c k n + 1) ^ kfU :=
        Nat.le_trans (gates_length_le_encode C_cov)
          (Nat.le_trans (encode_stripOracleCircuit_length_le C_cov0) hC0_len)
      have hp := Nat.pow_le_pow_left (hN_le n) kfU
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K_N kfU] at hp
      have hm := Nat.mul_le_mul_left cfU hp
      rw [← Nat.mul_assoc] at hm
      exact poly_bound_up (Nat.le_trans h1g hm) (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have h2mK_t : 2 ^ m_fn n ≤ (2 * max c 1 + 1) * (n + 1) ^ K_t :=
      poly_bound_up h2mK (Nat.le_refl _) (by omega)
    have hCfin_len : (OracleCircuit.encode Cfin).length ≤ 8 * (C_t + 1) ^ 2 * (n + 1) ^ (2 * K_t) := by
      have henc := encode_pure_circuit_length_le Cfin htd.2.1 rfl (pureGatesWF_pure htd.1)
      have hsum : Cfin.varCount + Cfin.gates.length + 1 ≤ (C_t + 1) * (n + 1) ^ K_t := by
        have hvc : Cfin.varCount = n + mg + mv := htd.2.2.1
        have hgl : Cfin.gates.length ≤ 2 + n + mg + mv +
            8 * (n + mg + 10 * 2 ^ m_fn n + 1) ^ 2 +
            8 * (n + mv + 10 * 2 ^ m_fn n + 1) ^ 2 +
            15 * 2 ^ m_fn n + 2 * C_cov.gates.length + 20 := htd.2.2.2.1
        dsimp only [C_t]
        have h16a := Nat.mul_le_mul_left 8 hbm_g
        have h16b := Nat.mul_le_mul_left 8 hbm_v
        have h15 := Nat.mul_le_mul_left 15 h2mK_t
        have h2u := Nat.mul_le_mul_left 2 hCu_g
        have h2mg : 2 * mg ≤ 2 * (cg * (n + 1) ^ K_t) := Nat.mul_le_mul_left 2 hmgK
        have h2mv : 2 * mv ≤ 2 * (cg * (n + 1) ^ K_t) := Nat.mul_le_mul_left 2 hmvK
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_assoc] at h15 ⊢
        clear * - hvc hgl hnK h2mg h2mv hpow h16a h16b h15 h2u
        omega
      have hsq := Nat.pow_le_pow_left hsum 2
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K_t 2, Nat.mul_comm K_t 2] at hsq
      exact Nat.le_trans henc (by have hm := Nat.mul_le_mul_left 8 hsq; rwa [← Nat.mul_assoc] at hm)
    refine ⟨Cfin, hCfin_len, htd.2.1, htd.2.2.1, fun x g v hx hg hv => ?_⟩
    rw [htd.2.2.2.2 x g v hx hg hv]
    dsimp only [Test]
    rw [hx]
    have hcgv : evalPure C_cov (x ++ padWord (2 ^ m_fn n) g ++ padWord (mU_fn n) (v.drop (2 ^ m_fn n))) =
        Vcov (x ++ padWord (2 ^ m_fn n) g) (padWord (mU_fn n) (v.drop (2 ^ m_fn n))) := by
      rw [evalPure_stripOracleCircuit]
      exact hC0_ev (x ++ padWord (2 ^ m_fn n) g) (padWord (mU_fn n) (v.drop (2 ^ m_fn n)))
        (by simp [covInputLen, hx, padWord_length, m_fn, S_fn]) (padWord_length _ _)
    have hcvg : evalPure C_cov (x ++ padWord (2 ^ m_fn n) v ++ padWord (mU_fn n) (g.drop (2 ^ m_fn n))) =
        Vcov (x ++ padWord (2 ^ m_fn n) v) (padWord (mU_fn n) (g.drop (2 ^ m_fn n))) := by
      rw [evalPure_stripOracleCircuit]
      exact hC0_ev (x ++ padWord (2 ^ m_fn n) v) (padWord (mU_fn n) (g.drop (2 ^ m_fn n)))
        (by simp [covInputLen, hx, padWord_length, m_fn, S_fn]) (padWord_length _ _)
    rw [hcgv, hcvg]
  rcases hD_circ with ⟨cd, kd, hDc⟩
  rcases hTest_circ with ⟨ct, kt, hTc⟩
  refine ⟨D, Test, cg, kg, cg, kg, cd, kd, ct, kt, hDc, hTc, fun n => ?_⟩
  let S := S_fn n
  let m := m_fn n
  have hS_dom : S + 1 ≤ 2 ^ m := (KannanTheorem.prefixVarCount_spec S).1
  obtain ⟨hTstar_len, hTstar_not, _⟩ := ConstructiveKarpLipton.firstHardTable_spec hS_dom
  let Tstar := firstHardTable m S
  obtain ⟨u_cov, hu_cov_len, hu_cov_corr⟩ := hVcov_wit (covInputLen c k n)
  have hlen_le : 2 ^ m + mU_fn n ≤ cg * (n + 1) ^ kg := h2m_mU_le n
  let g_hon := Tstar ++ u_cov ++ List.replicate (cg * (n + 1) ^ kg - (2 ^ m + mU_fn n)) false
  have hg_hon_len : g_hon.length = cg * (n + 1) ^ kg := by
    have hu_len' : u_cov.length = mU_fn n := hu_cov_len
    simp only [g_hon, Tstar, List.length_append, hTstar_len, hu_len', List.length_replicate]; omega
  have hg_take : g_hon.take (2 ^ m) = Tstar := by
    dsimp only [g_hon]; rw [List.append_assoc]; exact List.take_left' hTstar_len
  have hg_pad : padWord (2 ^ m) g_hon = Tstar := by
    rw [padWord_take_of_le (by rw [hg_hon_len]; omega), hg_take]
  have hg_u : padWord (mU_fn n) (g_hon.drop (2 ^ m)) = u_cov := by
    have hdrop : g_hon.drop (2 ^ m) = u_cov ++ List.replicate (cg * (n + 1) ^ kg - (2 ^ m + mU_fn n)) false := by
      dsimp only [g_hon]; rw [List.append_assoc, List.drop_left' hTstar_len]
    have hu_len' : u_cov.length = mU_fn n := hu_cov_len
    rw [hdrop, padWord_take_of_le (by simp [hu_len']), List.take_left' hu_len']
  have hcov_false : ∀ (x u' : Word), x.length = n → u'.length ≤ mU_fn n →
      Vcov (x ++ Tstar) u' = false := by
    intro x u' hx hu'
    have hl : (x ++ Tstar).length = covInputLen c k n := by
      simp [covInputLen, hx, Tstar, hTstar_len, m, m_fn, S_fn]
    have hcl : covLang (x ++ Tstar) = false := by
      dsimp only [covLang]
      simp only [hl, invCovInputLen_spec, beq_self_eq_true, ↓reduceIte, List.drop_left' hx]
      exact decide_eq_false hTstar_not
    exact (hu_cov_corr (x ++ Tstar) hl).2 hcl u' hu'
  have hcov_true : ∀ (x T' : Word), x.length = n → T'.length = 2 ^ m → wordLexLt T' Tstar = true →
      Vcov (x ++ T') u_cov = true := by
    intro x T' hx hT' hlt
    have hl : (x ++ T').length = covInputLen c k n := by
      simp [covInputLen, hx, hT', m, m_fn, S_fn]
    have hcl : covLang (x ++ T') = true := by
      dsimp only [covLang]
      simp only [hl, invCovInputLen_spec, beq_self_eq_true, ↓reduceIte, List.drop_left' hx]
      exact decide_eq_true (firstHardTable_lt_covered hS_dom hT' hlt)
    exact (hu_cov_corr (x ++ T') hl).1 hcl
  refine ⟨g_hon, g_hon, hg_hon_len, hg_hon_len, fun x hx => ?_⟩
  have hD_eq : D x g_hon = kannanHardLang c k x := by
    dsimp only [D, kannanHardLang]; rw [hx, hg_take]
  refine ⟨hD_eq, fun hLx v' _ => ?_, fun hLx g' _ => ?_⟩
  · have hbg : evalTable m (g_hon.take (2 ^ m)) (x.take m) = true := by
      rw [hg_take]; simpa only [kannanHardLang, hx] using hLx
    dsimp only [Test]
    rw [hx]
    change (if !evalTable m (g_hon.take (2 ^ m)) (x.take m) then false
      else if evalTable m (v'.take (2 ^ m)) (x.take m) then true
      else if wordLexLt (padWord (2 ^ m) g_hon) (padWord (2 ^ m) v') then
        !Vcov (x ++ padWord (2 ^ m) g_hon) (padWord (mU_fn n) (v'.drop (2 ^ m)))
      else Vcov (x ++ padWord (2 ^ m) v') (padWord (mU_fn n) (g_hon.drop (2 ^ m)))) = true
    rw [hbg, hg_pad, hg_u]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hbv : evalTable m (v'.take (2 ^ m)) (x.take m)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : Tstar ≠ padWord (2 ^ m) v' := by
        intro heq
        have hEv := evalTable_padWord m v' (x.take m)
        rw [← heq, ← hg_take, hbg, hbv] at hEv; exact Bool.noConfusion hEv
      rcases SymmetricAlternationKannan.wordLexLt_trichotomy_of_length_eq (hTstar_len.trans (padWord_length _ _).symm) hne with
        hlt | hgt
      · rw [hlt]; simp only [↓reduceIte, Bool.not_eq_true']
        exact hcov_false x _ hx (Nat.le_of_eq (padWord_length _ _))
      · have hnot : wordLexLt Tstar (padWord (2 ^ m) v') = false := KannanTheorem.wordLexLt_asymm hgt
        rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hcov_true x _ hx (padWord_length _ _) hgt
    · rfl
  · have hbv : evalTable m (g_hon.take (2 ^ m)) (x.take m) = false := by
      rw [hg_take]; simpa only [kannanHardLang, hx] using hLx
    dsimp only [Test]
    rw [hx]
    change (if !evalTable m (g'.take (2 ^ m)) (x.take m) then false
      else if evalTable m (g_hon.take (2 ^ m)) (x.take m) then true
      else if wordLexLt (padWord (2 ^ m) g') (padWord (2 ^ m) g_hon) then
        !Vcov (x ++ padWord (2 ^ m) g') (padWord (mU_fn n) (g_hon.drop (2 ^ m)))
      else Vcov (x ++ padWord (2 ^ m) g_hon) (padWord (mU_fn n) (g'.drop (2 ^ m)))) = false
    rw [hbv, hg_pad, hg_u]
    cases hbg : evalTable m (g'.take (2 ^ m)) (x.take m)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hne : padWord (2 ^ m) g' ≠ Tstar := by
        intro heq
        have hEv := evalTable_padWord m g' (x.take m)
        rw [heq, ← hg_take, hbv, hbg] at hEv; exact Bool.noConfusion hEv
      rcases SymmetricAlternationKannan.wordLexLt_trichotomy_of_length_eq ((padWord_length _ _).trans hTstar_len.symm) hne with
        hlt | hgt
      · rw [hlt]; simp only [↓reduceIte, Bool.not_eq_false']
        exact hcov_true x _ hx (padWord_length _ _) hlt
      · have hnot : wordLexLt (padWord (2 ^ m) g') Tstar = false := KannanTheorem.wordLexLt_asymm hgt
        rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hcov_false x _ hx (Nat.le_of_eq (padWord_length _ _))

/-- Maximum SAT input length needed to witness covering on `fixedTableDuelLang S₀` inside `InPolyOM`. -/
def omWindowMaxLen (S₀ : Nat) : Nat :=
  let m₀ := prefixVarCount S₀
  let C_cov := coveredCheckCircuit m₀ S₀
  (SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov (List.replicate (2 ^ m₀) false))).length + 1

/-- Computable finite-window counterexample search for `InPolyOM`: finds `l ∈ [N₀, omWindowMaxLen S₀)`
where `SATCertificate.satWord` fails `SIZE(c * (l + 1)^k)`, or returns `none`. -/
def omWindowCounterexample? (c k N₀ : Nat) : Option Nat :=
  let n₀ := SymmetricAlternationKannan.windowTargetLen c k N₀
  let S₀ := c * (n₀ + 1) ^ k
  (List.range (omWindowMaxLen S₀)).find? fun l =>
    decide (N₀ ≤ l) &&
      !KannanTheorem.hasCircuitBool SATCertificate.satWord l (c * (l + 1) ^ k)

/-- **Fixed-Window `OM` Placement (`100%` `[propext, Quot.sound]`):** Whenever `SATCertificate.satWord`
has circuits on every slice `l < omWindowMaxLen S₀`, `fixedTableDuelLang S₀` lies in `InPolyOM`. -/
theorem fixedTableDuelLang_inPolyOM_of_slices (S₀ : Nat)
    (hSlices : ∀ l < omWindowMaxLen S₀, ∃ C : OracleCircuit.Circuit,
      C.WellFormed ∧ C.varCount = l ∧
      ∀ y : Word, y.length = l → evalPure C y = SATCertificate.satWord y) :
    InPolyOM (SymmetricAlternationKannan.fixedTableDuelLang S₀) := by
  let m₀ := prefixVarCount S₀
  let C_cov := coveredCheckCircuit m₀ S₀
  have hCcc := coveredCheckCircuit_spec m₀ S₀
  let L_cov := (SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov (List.replicate (2 ^ m₀) false))).length
  have hL_eq : ∀ T : Word,
      (SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov T)).length = L_cov := fun T => by
    dsimp only [L_cov]; rw [encodeFormula_phiFromCircuit_length, encodeFormula_phiFromCircuit_length]
  obtain ⟨Cs, hCs_len, hCs_prop⟩ :=
    ConstructiveKarpLipton.finite_choice_list (L_cov + 1) hSlices
  let S_sat := max 1 ((Cs.map fun C => (OracleCircuit.encode C).length).foldl max 0)
  have hS_pos : 0 < S_sat := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 1 _)
  have hfold_ge : ∀ (xs : List Nat) (init x : Nat), x ∈ xs → x ≤ xs.foldl max init := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons a tl ih =>
        intro init x hx
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | htl
        · have hmono : ∀ (ys : List Nat) (v : Nat), v ≤ ys.foldl max v := by
            intro ys; induction ys with
            | nil => intro v; exact Nat.le_refl v
            | cons b ys ihy => intro v; exact Nat.le_trans (Nat.le_max_left v b) (ihy (max v b))
          exact Nat.le_trans (Nat.le_max_right init x) (hmono tl (max init x))
        · exact ih (max init a) x htl
  have hC_bound : ∀ l ≤ L_cov, ∃ C : OracleCircuit.Circuit,
      C.WellFormed ∧ C.varCount = l ∧ (OracleCircuit.encode C).length ≤ S_sat ∧
      ∀ y : Word, y.length = l → evalPure C y = SATCertificate.satWord y := fun l hl => by
    have hlt : l < L_cov + 1 := Nat.lt_succ_of_le hl
    have hltC : l < Cs.length := hCs_len.symm ▸ hlt
    obtain ⟨hwf, hvc, hev⟩ := hCs_prop l hltC
    have hmem : (OracleCircuit.encode Cs[l]).length ∈ Cs.map (fun C => (OracleCircuit.encode C).length) :=
      List.mem_map.mpr ⟨Cs[l], List.getElem_mem hltC, rfl⟩
    exact ⟨Cs[l], hwf, hvc, Nat.le_trans (hfold_ge _ 0 _ hmem) (Nat.le_max_right 1 _), hev⟩
  obtain ⟨u_sat, hu_sat_len, hu_sat_or⟩ := exists_satSelfReduceONPWitness L_cov S_sat hC_bound
  let M_sat := (L_cov + 1) * KannanTheorem.synthWitnessLen S_sat
  let S_const : Nat → Nat := fun _ => S_sat
  let Vcov : Word → Word → Bool := fun z u =>
    satSelfReduceONPRel S_const (SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov (z.drop (z.length - 2 ^ m₀)))) u
  let mg := 2 ^ m₀ + M_sat
  let D : Word → Word → Bool := fun x g => evalTable m₀ (g.take (2 ^ m₀)) (x.take m₀)
  let Test : Word → Word → Word → Bool := fun x g v =>
    let bg := evalTable m₀ (g.take (2 ^ m₀)) (x.take m₀)
    let bv := evalTable m₀ (v.take (2 ^ m₀)) (x.take m₀)
    let Tg := padWord (2 ^ m₀) g
    let ug := padWord M_sat (g.drop (2 ^ m₀))
    let Tv := padWord (2 ^ m₀) v
    let uv := padWord M_sat (v.drop (2 ^ m₀))
    if !bg then false
    else if bv then true
    else if wordLexLt Tg Tv then !satSelfReduceONPRel S_const (SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov Tg)) uv
    else satSelfReduceONPRel S_const (SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov Tv)) ug
  have hD_circ : ∃ cd kd, HasPolyCircuits₂ D mg 0 cd kd := by
    let C_d := 1 + mg + 10 * 2 ^ m₀ + 1
    refine ⟨8 * C_d ^ 2, 2, fun n mg' hmg' => ?_⟩
    have hs := evalTableMuxCircuit_spec n mg' m₀
    have hmg_le : mg' ≤ mg := by simpa using hmg'
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hmg1 : mg' ≤ mg * (n + 1) := Nat.le_trans hmg_le (Nat.le_mul_of_pos_right mg h1)
    have h10 : 10 * 2 ^ m₀ ≤ (10 * 2 ^ m₀) * (n + 1) := Nat.le_mul_of_pos_right _ h1
    have hsum : n + mg' + 10 * 2 ^ m₀ + 1 ≤ C_d * (n + 1) := by
      dsimp only [C_d]; simp only [Nat.add_mul, Nat.one_mul]; omega
    have hsq := Nat.pow_le_pow_left hsum 2
    rw [Nat.mul_pow] at hsq
    refine ⟨evalTableMuxCircuit n mg' m₀,
      Nat.le_trans hs.1 (by have hm := Nat.mul_le_mul_left 8 hsq; rwa [← Nat.mul_assoc] at hm),
      hs.2.1, hs.2.2.1, fun x g hx hg => hs.2.2.2 x g hx hg⟩
  have hTest_circ : ∃ ct kt, HasPolyCircuits₃ Test mg 0 mg 0 ct kt := by
    let Csat0 := satSelfReduceONPCircuit L_cov M_sat S_sat
    have hCs0 := satSelfReduceONPCircuit_spec L_cov M_sat S_sat hS_pos
    let Csat := KannanTheorem.stripOracleCircuit Csat0
    have hCs_wf : Csat.WellFormed := stripOracleCircuit_wellFormed hCs0.2.1
    have hCs_pure : ∀ gt ∈ Csat.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us := stripOracleCircuit_pure Csat0
    let C_bm := 1 + mg + 10 * 2 ^ m₀ + 1
    let C_t := 10 + 6 * mg + 16 * C_bm ^ 2 + 15 * 2 ^ m₀ + 2 * L_cov + 2 * Csat.gates.length + 30
    refine ⟨8 * (C_t + 1) ^ 2, 4, fun n mg' mv' hmg' hmv' => ?_⟩
    have hmg_le : mg' ≤ mg := by simpa using hmg'
    have hmv_le : mv' ≤ mg := by simpa using hmv'
    let totCov := n + 2 ^ m₀ + M_sat
    let gs0c := initPureGates totCov
    have hwf0c : PureGatesWF totCov gs0c := initPureGates_wf totCov
    have hlen0c : gs0c.length = 2 + totCov := initPureGates_length totCov
    let tWiresC : List Nat := (List.range (2 ^ m₀)).map fun i => 2 + n + i
    have htWc_mem : ∀ u ∈ tWiresC, u < gs0c.length := fun u hu => by
      rw [hlen0c]; simp only [tWiresC, List.mem_map, List.mem_range] at hu
      rcases hu with ⟨i, hi, rfl⟩; dsimp only [totCov]; omega
    let phiExprs : List WExpr :=
      (phiPref (2 ^ m₀) C_cov).map WExpr.const ++
      muxFlatExprs tWiresC (phiChunks (2 ^ m₀) C_cov) ++
      phiSuf.map WExpr.const
    have hm_spec := muxFlatExprs_spec (n := totCov) (B := gs0c.length) tWiresC (phiChunks (2 ^ m₀) C_cov)
      htWc_mem (by simp [phiChunks, tWiresC]) (phiChunks_length_eq (2 ^ m₀) C_cov)
    have hphi_len : phiExprs.length = L_cov := by
      have hb : L_cov = (phiPref (2 ^ m₀) C_cov).length +
          ((phiChunks (2 ^ m₀) C_cov).map (fun p => p.1.length)).sum + phiSuf.length := by
        dsimp only [L_cov]; exact encodeFormula_phiFromCircuit_length (2 ^ m₀) C_cov (List.replicate (2 ^ m₀) false)
      simp only [phiExprs, List.length_append, List.length_map, hm_spec.2.1, hb]
    have hphi_wf : ∀ e ∈ phiExprs, e.wf totCov gs0c.length := fun e he => by
      simp only [phiExprs, List.mem_append, List.mem_map] at he
      rcases he with (⟨_, _, rfl⟩ | hmem) | ⟨_, _, rfl⟩
      · trivial
      · exact (hm_spec.1 e hmem).1
      · trivial
    have hphi_c : ∀ e ∈ phiExprs, e.cost ≤ 1 := fun e he => by
      simp only [phiExprs, List.mem_append, List.mem_map] at he
      rcases he with (⟨_, _, rfl⟩ | hmem) | ⟨_, _, rfl⟩
      · exact Nat.le_refl 1
      · exact (hm_spec.1 e hmem).2
      · exact Nat.le_refl 1
    let rPhi := emitWExprList gs0c phiExprs
    obtain ⟨hwf1c, hsuf1c, hlen1c, hmem1c, hcost1c, _⟩ :=
      emitWExprList_spec totCov phiExprs gs0c 1 hwf0c hphi_wf hphi_c
    let uWiresC : List Nat := (List.range M_sat).map fun i => 2 + n + 2 ^ m₀ + i
    have hcIn_mem : ∀ u ∈ rPhi.2 ++ uWiresC, u < rPhi.1.length := fun u hu => by
      simp only [List.mem_append, uWiresC, List.mem_map, List.mem_range] at hu
      rcases hu with hu | ⟨i, hi, rfl⟩
      · exact hmem1c u hu
      · exact lt_length_of_suffix hsuf1c (by rw [hlen0c]; dsimp only [totCov]; omega)
    let rSatC := emitSubCircuit rPhi.1 (rPhi.2 ++ uWiresC) Csat
    obtain ⟨hwf2c, _, hlen2c, hout2c, hev2c⟩ :=
      emitSubCircuit_spec totCov rPhi.1 (rPhi.2 ++ uWiresC) Csat hwf1c hCs_wf
        (by dsimp only [Csat, KannanTheorem.stripOracleCircuit]; rw [hCs0.2.2.1, List.length_append, hlen1c, hphi_len]; simp [uWiresC])
        hCs_pure hcIn_mem
    let C_cov_sat : OracleCircuit.Circuit := ⟨totCov, rSatC.1, rSatC.2⟩
    have hCcs_wf : C_cov_sat.WellFormed := pureGatesWF_wellFormed hwf2c hout2c
    have hCcs_pure : ∀ gt ∈ C_cov_sat.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us := pureGatesWF_pure hwf2c
    have hCcs_g : C_cov_sat.gates.length ≤ 2 + n + 2 ^ m₀ + M_sat + L_cov + Csat.gates.length := by
      have h1l : rPhi.1.length ≤ gs0c.length + L_cov * 1 := hphi_len ▸ hcost1c
      have h2l : rSatC.1.length = rPhi.1.length + Csat.gates.length := hlen2c
      dsimp only [C_cov_sat, totCov] at hlen0c ⊢
      clear * - hlen0c h1l h2l; omega
    have hCcs_ev : ∀ x T u : Word, x.length = n → T.length = 2 ^ m₀ → u.length = M_sat →
        evalPure C_cov_sat (x ++ T ++ u) =
          satSelfReduceONPRel S_const (SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov T)) u := by
      intro x T u hx hT hu
      have hxtu : (x ++ T ++ u).length = totCov := by simp [totCov, hx, hT, hu]; omega
      have hev0c := evalGates_initPureGates totCov (x ++ T ++ u) hxtu
      have ht_map : tWiresC.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ T ++ u) gs0c [])) = T := by
        rw [hev0c]
        have h := map_lookup_init ([false, true] ++ x) T u (2 + n) (by simp [hx]; omega)
        simpa only [tWiresC, List.map_map, Function.comp_def, List.append_assoc, hT] using h
      have hu_map : uWiresC.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ T ++ u) rPhi.1 [])) = u := by
        have hpr : uWiresC.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ T ++ u) rPhi.1 [])) =
            uWiresC.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ T ++ u) gs0c [])) :=
          List.map_congr_left fun w hw => evalGates_pure_prefix_ex (x ++ T ++ u) hsuf1c (by
            rw [hlen0c]; simp only [uWiresC, List.mem_map, List.mem_range] at hw
            rcases hw with ⟨i, hi, rfl⟩; dsimp only [totCov]; omega)
        rw [hpr, hev0c]
        have h := map_lookup_init ([false, true] ++ x ++ T) u [] (2 + n + 2 ^ m₀) (by simp [hx, hT]; omega)
        simpa only [uWiresC, List.map_map, Function.comp_def, List.append_assoc, List.append_nil, hu] using h
      have hphi_map : rPhi.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ T ++ u) rPhi.1 [])) =
          SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov T) := by
        rw [emitWExprList_eval_map phiExprs gs0c 1 hwf0c hphi_wf hphi_c (x ++ T ++ u)]
        simp only [phiExprs, List.map_append]
        have hce : ∀ bs : Word, (bs.map WExpr.const).map
            (·.eval (x ++ T ++ u) (OracleCircuit.evalGates emptyOracle (x ++ T ++ u) gs0c [])) = bs := by
          intro bs; induction bs with | nil => rfl | cons b tl ih => simp only [List.map_cons, WExpr.eval, ih]
        have hp2 : (muxFlatExprs tWiresC (phiChunks (2 ^ m₀) C_cov)).map
            (·.eval (x ++ T ++ u) (OracleCircuit.evalGates emptyOracle (x ++ T ++ u) gs0c [])) =
            phiChunksFlat (2 ^ m₀) C_cov T := by
          rw [hm_spec.2.2 (x ++ T ++ u) _]
          dsimp only [phiChunksFlat]
          have hcongr : ∀ (l : List Nat) (f g : Nat → Word), (∀ r ∈ l, f r = g r) →
              l.flatMap f = l.flatMap g := by
            intro l f g hfg; induction l with
            | nil => rfl
            | cons a tl ih =>
                simp only [List.flatMap_cons]
                rw [hfg a List.mem_cons_self, ih fun r hr => hfg r (List.mem_cons_of_mem _ hr)]
          refine hcongr _ _ _ fun r hr => ?_
          have hrn : r < 2 ^ m₀ := by simp [phiChunks, List.mem_range] at hr; exact hr
          have htW_len : tWiresC.length = 2 ^ m₀ := by simp [tWiresC]
          have hlk : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ T ++ u) gs0c [])
              ((tWiresC[r]?).getD 0) = OracleCircuit.lookup T r := by
            have hrW : r < tWiresC.length := htW_len ▸ hrn
            rw [List.getElem?_eq_getElem hrW, Option.getD_some]
            have hget := congrArg (fun l : Word => l[r]?) ht_map
            rw [List.getElem?_map, List.getElem?_eq_getElem hrW, Option.map_some,
              List.getElem?_eq_getElem (hT ▸ hrn)] at hget
            have hlk' := Option.some.inj hget
            simp only [OracleCircuit.lookup, List.getElem?_eq_getElem (hT ▸ hrn), Option.getD_some]
            exact hlk'
          rw [hlk]
        rw [hce _, hp2, hce _, encodeFormula_phiFromCircuit_eq]
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (x ++ T ++ u) (emitSubCircuit rPhi.1 (rPhi.2 ++ uWiresC) Csat).1 [])
        (emitSubCircuit rPhi.1 (rPhi.2 ++ uWiresC) Csat).2 = _
      rw [hev2c (x ++ T ++ u), List.map_append, hphi_map, hu_map, evalPure_stripOracleCircuit,
        hCs0.2.2.2.2 _ u (hL_eq T) hu]
      dsimp only [satSelfReduceONPRel, S_const]
      rw [hL_eq T]
    have htd := tableDuelCircuit_spec n mg' mv' m₀ C_cov_sat M_sat hCcs_wf rfl hCcs_pure
    let Cfin := tableDuelCircuit n mg' mv' m₀ C_cov_sat M_sat
    have hCfin_len : (OracleCircuit.encode Cfin).length ≤ 8 * (C_t + 1) ^ 2 * (n + 1) ^ 4 := by
      have henc := encode_pure_circuit_length_le Cfin htd.2.1 rfl (pureGatesWF_pure htd.1)
      have h1 : 1 ≤ n + 1 := Nat.succ_pos n
      have hsq1 : 1 ≤ (n + 1) ^ 2 := Nat.pow_pos h1
      have hn2 : n ≤ (n + 1) ^ 2 := Nat.le_trans (Nat.le_succ n)
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (by decide : 1 ≤ 2))
      have hbm1 : (n + mg' + 10 * 2 ^ m₀ + 1) ^ 2 ≤ C_bm ^ 2 * (n + 1) ^ 2 := by
        have h10 : 10 * 2 ^ m₀ ≤ (10 * 2 ^ m₀) * (n + 1) := Nat.le_mul_of_pos_right _ h1
        have hmg1 : mg' ≤ mg * (n + 1) := Nat.le_trans hmg_le (Nat.le_mul_of_pos_right _ h1)
        have hs : n + mg' + 10 * 2 ^ m₀ + 1 ≤ C_bm * (n + 1) := by
          dsimp only [C_bm]; simp only [Nat.add_mul, Nat.one_mul]; omega
        have hp := Nat.pow_le_pow_left hs 2; rwa [Nat.mul_pow] at hp
      have hbm2 : (n + mv' + 10 * 2 ^ m₀ + 1) ^ 2 ≤ C_bm ^ 2 * (n + 1) ^ 2 := by
        have h10 : 10 * 2 ^ m₀ ≤ (10 * 2 ^ m₀) * (n + 1) := Nat.le_mul_of_pos_right _ h1
        have hmv1 : mv' ≤ mg * (n + 1) := Nat.le_trans hmv_le (Nat.le_mul_of_pos_right _ h1)
        have hs : n + mv' + 10 * 2 ^ m₀ + 1 ≤ C_bm * (n + 1) := by
          dsimp only [C_bm]; simp only [Nat.add_mul, Nat.one_mul]; omega
        have hp := Nat.pow_le_pow_left hs 2; rwa [Nat.mul_pow] at hp
      have hsum : Cfin.varCount + Cfin.gates.length + 1 ≤ (C_t + 1) * (n + 1) ^ 2 := by
        have hvc : Cfin.varCount = n + mg' + mv' := htd.2.2.1
        have hgl : Cfin.gates.length ≤ 2 + n + mg' + mv' +
            8 * (n + mg' + 10 * 2 ^ m₀ + 1) ^ 2 +
            8 * (n + mv' + 10 * 2 ^ m₀ + 1) ^ 2 +
            15 * 2 ^ m₀ + 2 * C_cov_sat.gates.length + 20 := htd.2.2.2.1
        have hmul1 : ∀ x : Nat, x ≤ x * (n + 1) ^ 2 := fun x => Nat.le_mul_of_pos_right x hsq1
        have hm_2m := hmul1 (2 ^ m₀)
        have hm_Ms := hmul1 M_sat
        have hm_Lc := hmul1 L_cov
        have hm_Cs := hmul1 Csat.gates.length
        dsimp only [C_t, mg] at hmg_le hmv_le hCcs_g ⊢
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        have h8a := Nat.mul_le_mul_left 8 hbm1
        have h8b := Nat.mul_le_mul_left 8 hbm2
        clear * - hvc hgl hCcs_g hmg_le hmv_le hn2 hsq1 h8a h8b hm_2m hm_Ms hm_Lc hm_Cs
        omega
      have hsq := Nat.pow_le_pow_left hsum 2
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) 2 2] at hsq
      exact Nat.le_trans henc (by have hm := Nat.mul_le_mul_left 8 hsq; rwa [← Nat.mul_assoc] at hm)
    refine ⟨Cfin, hCfin_len, htd.2.1, htd.2.2.1, fun x g v hx hg hv => ?_⟩
    rw [htd.2.2.2.2 x g v hx hg hv,
      hCcs_ev x _ _ hx (padWord_length _ _) (padWord_length _ _),
      hCcs_ev x _ _ hx (padWord_length _ _) (padWord_length _ _)]
  rcases hD_circ with ⟨cd, kd, hDc⟩
  rcases hTest_circ with ⟨ct, kt, hTc⟩
  refine ⟨D, Test, mg, 0, mg, 0, cd, kd, ct, kt, hDc, hTc, fun n => ?_⟩
  have hS_dom : S₀ + 1 ≤ 2 ^ m₀ := (KannanTheorem.prefixVarCount_spec S₀).1
  obtain ⟨hTstar_len, hTstar_not, _⟩ := ConstructiveKarpLipton.firstHardTable_spec hS_dom
  let Tstar := firstHardTable m₀ S₀
  let g_hon := Tstar ++ u_sat
  have hg_len : g_hon.length = mg * (n + 1) ^ 0 := by
    simp only [g_hon, Tstar, mg, List.length_append, hTstar_len, hu_sat_len, M_sat, Nat.pow_zero, Nat.mul_one]
  have hg_take : g_hon.take (2 ^ m₀) = Tstar := List.take_left' hTstar_len
  have hg_pad : padWord (2 ^ m₀) g_hon = Tstar := by
    rw [padWord_take_of_le (by simp [g_hon, Tstar, hTstar_len]), hg_take]
  have hg_u : padWord M_sat (g_hon.drop (2 ^ m₀)) = u_sat := by
    rw [show g_hon.drop (2 ^ m₀) = u_sat from List.drop_left' hTstar_len, padWord_eq_of_length_eq hu_sat_len]
  have hsat_iff_cov : ∀ T : Word, T.length = 2 ^ m₀ →
      (SATCertificate.satWord (SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov T)) = true ↔
        T ∈ coveredTables m₀ S₀) := fun T hT => by
    dsimp only [SATCertificate.satWord]
    rw [SATCertificate.decodeFormula_encodeFormula, FiniteSearch.sat_iff_satisfiable,
      satisfiable_phiFromCircuit_iff hCcc.2.1 hCcc.2.2.1 (pureGatesWF_pure hCcc.1) hT,
      KannanTheorem.mem_coveredTables_iff_exists_witness]
    constructor
    · rintro ⟨w, hw, hev⟩
      obtain ⟨hm3, hwcc⟩ := (hCcc.2.2.2.2 T w hT hw).mp hev
      exact ⟨hm3, hT, w, hw, hwcc⟩
    · rintro ⟨hm3, _, w, hw, hwcc⟩
      exact ⟨w, hw, (hCcc.2.2.2.2 T w hT hw).mpr ⟨hm3, hwcc⟩⟩
  have hcov_false : ∀ u' : Word,
      satSelfReduceONPRel S_const (SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov Tstar)) u' = false := by
    intro u'
    cases h : satSelfReduceONPRel S_const (SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov Tstar)) u'
    · rfl
    · exact absurd ((hsat_iff_cov Tstar hTstar_len).mp (satSelfReduceONPRel_sound S_const _ _ h)) hTstar_not
  have hcov_true : ∀ T' : Word, T'.length = 2 ^ m₀ → wordLexLt T' Tstar = true →
      satSelfReduceONPRel S_const (SATCertificate.encodeFormula (phiFromCircuit (2 ^ m₀) C_cov T')) u_sat = true := by
    intro T' hT' hlt
    rw [satSelfReduceONPRel_complete S_const L_cov u_sat hu_sat_or _ (hL_eq T')]
    exact (hsat_iff_cov T' hT').mpr (firstHardTable_lt_covered hS_dom hT' hlt)
  refine ⟨g_hon, g_hon, hg_len, hg_len, fun x _ => ?_⟩
  have hD_eq : D x g_hon = SymmetricAlternationKannan.fixedTableDuelLang S₀ x := by
    dsimp only [D, SymmetricAlternationKannan.fixedTableDuelLang]; rw [hg_take]
  refine ⟨hD_eq, fun hLx v' _ => ?_, fun hLx g' _ => ?_⟩
  · have hbg : evalTable m₀ (g_hon.take (2 ^ m₀)) (x.take m₀) = true := by
      rw [hg_take]; exact hLx
    dsimp only [Test]
    simp only [hbg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hg_pad, hg_u]
    cases hbv : evalTable m₀ (v'.take (2 ^ m₀)) (x.take m₀)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : Tstar ≠ padWord (2 ^ m₀) v' := by
        intro heq
        have hEv := evalTable_padWord m₀ v' (x.take m₀)
        rw [← heq, ← hg_take, hbg, hbv] at hEv; exact Bool.noConfusion hEv
      rcases SymmetricAlternationKannan.wordLexLt_trichotomy_of_length_eq (hTstar_len.trans (padWord_length _ _).symm) hne with
        hlt | hgt
      · rw [hlt]; simp only [↓reduceIte, Bool.not_eq_true']; exact hcov_false _
      · have hnot : wordLexLt Tstar (padWord (2 ^ m₀) v') = false := KannanTheorem.wordLexLt_asymm hgt
        rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact hcov_true _ (padWord_length _ _) hgt
    · rfl
  · have hbv : evalTable m₀ (g_hon.take (2 ^ m₀)) (x.take m₀) = false := by
      rw [hg_take]; exact hLx
    dsimp only [Test]
    simp only [hbv, hg_pad, hg_u]
    cases hbg : evalTable m₀ (g'.take (2 ^ m₀)) (x.take m₀)
    · rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hne : padWord (2 ^ m₀) g' ≠ Tstar := by
        intro heq
        have hEv := evalTable_padWord m₀ g' (x.take m₀)
        rw [heq, ← hg_take, hbv, hbg] at hEv; exact Bool.noConfusion hEv
      rcases SymmetricAlternationKannan.wordLexLt_trichotomy_of_length_eq ((padWord_length _ _).trans hTstar_len.symm) hne with
        hlt | hgt
      · rw [hlt]; simp only [↓reduceIte, Bool.not_eq_false']; exact hcov_true _ (padWord_length _ _) hlt
      · have hnot : wordLexLt (padWord (2 ^ m₀) g') Tstar = false := KannanTheorem.wordLexLt_asymm hgt
        rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hcov_false _

/-- **Constructive Finite-Window `OM` Dichotomy (`100%` `[propext, Quot.sound]`, zero `LEM`):**
Without `Classical.em` or `Classical.choice`, `omWindowCounterexample? c k N₀` computably resolves
every finite window `[N₀, omWindowMaxLen S₀)` into either an explicit slice `l` where `satWord`
fails `SIZE(c * (l + 1)^k)`, OR an explicit `InPolyOM` placement of `fixedTableDuelLang S₀`
simultaneously failing `SIZE(c * (n₀ + 1)^k)` at `n₀ = windowTargetLen c k N₀ ≥ N₀`. -/
theorem constructive_om_finite_window_dichotomy (c k N₀ : Nat) :
    let n₀ := SymmetricAlternationKannan.windowTargetLen c k N₀
    let S₀ := c * (n₀ + 1) ^ k
    let M₀ := omWindowMaxLen S₀
    (∃ l : Nat, N₀ ≤ l ∧ l < M₀ ∧
      ¬HasCircuitOfBitSize SATCertificate.satWord l (c * (l + 1) ^ k)) ∨
    (InPolyOM (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧ N₀ ≤ n₀ ∧
      ¬HasCircuitOfBitSize (SymmetricAlternationKannan.fixedTableDuelLang S₀) n₀ S₀) := by
  let n₀ := SymmetricAlternationKannan.windowTargetLen c k N₀
  let S₀ := c * (n₀ + 1) ^ k
  let M₀ := omWindowMaxLen S₀
  cases hce : omWindowCounterexample? c k N₀ with
  | some l =>
      have hl_mem := List.mem_of_find?_eq_some hce
      have hcond := List.find?_some hce
      simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl_mem hcond
      refine Or.inl ⟨l, hcond.1, hl_mem, fun hhas => ?_⟩
      rw [(KannanTheorem.hasCircuitBool_eq_true_iff SATCertificate.satWord l (c * (l + 1) ^ k)).mpr hhas] at hcond
      exact Bool.noConfusion hcond.2
  | none =>
      have hnone := List.find?_eq_none.mp hce
      have h_all : ∀ l < M₀, ∃ C : OracleCircuit.Circuit,
          C.WellFormed ∧ C.varCount = l ∧
          ∀ y : Word, y.length = l → evalPure C y = SATCertificate.satWord y := fun l hl => by
        by_cases hN : N₀ ≤ l
        · have hf := hnone l (List.mem_range.mpr hl)
          simp only [hN, decide_true, Bool.true_and, Bool.not_eq_true'] at hf
          have htr : KannanTheorem.hasCircuitBool SATCertificate.satWord l (c * (l + 1) ^ k) = true := by
            cases h : KannanTheorem.hasCircuitBool SATCertificate.satWord l (c * (l + 1) ^ k)
            · rw [h] at hf; exact absurd rfl hf
            · rfl
          obtain ⟨C, _, hcs⟩ :=
            (KannanTheorem.hasCircuitBool_eq_true_iff SATCertificate.satWord l (c * (l + 1) ^ k)).mp htr
          exact ⟨C, hcs.1, hcs.2.1, hcs.2.2⟩
        · have htc := KannanTheorem.truthTableCircuit_computesSlice SATCertificate.satWord l
          exact ⟨KannanTheorem.truthTableCircuit SATCertificate.satWord l, htc.1, htc.2.1, htc.2.2⟩
      exact Or.inr ⟨fixedTableDuelLang_inPolyOM_of_slices S₀ h_all,
        Nat.le_max_left N₀ _, SymmetricAlternationKannan.fixedTableDuelLang_not_size c k N₀⟩

/-! ### Part 2b: Complementation, General `Σ₂^p`/`Π₂^p` Collapse to `OM`, and Dichotomies -/

private def padSliceWires (off avail want : Nat) : List Nat :=
  (List.range want).map fun i => if i < avail then 2 + off + i else 0

private theorem padSliceWires_length (off avail want : Nat) :
    (padSliceWires off avail want).length = want := by
  simp [padSliceWires]

private theorem padSliceWires_lt {off avail want tot : Nat} (hfit : off + avail ≤ tot) :
    ∀ w ∈ padSliceWires off avail want, w < 2 + tot := by
  intro w hw
  simp only [padSliceWires, List.mem_map, List.mem_range] at hw
  rcases hw with ⟨i, _, rfl⟩
  split_ifs with hi <;> omega

private theorem map_padSliceWires_lookup {off avail want : Nat} (inp : Word)
    (hfit : off + avail ≤ inp.length) :
    (padSliceWires off avail want).map (OracleCircuit.lookup ([false, true] ++ inp)) =
      padWord want ((inp.drop off).take avail) := by
  have hseg_len : ((inp.drop off).take avail).length = avail := by
    rw [List.length_take, List.length_drop]; omega
  apply List.ext_getElem
  · simp [padSliceWires_length, padWord_length]
  · intro i hi1 hi2
    have hiw : i < want := by simpa [padSliceWires_length] using hi1
    simp only [padSliceWires, List.getElem_map, List.getElem_range]
    dsimp only [padWord]
    by_cases hia : i < avail
    · simp only [hia, ↓reduceIte]
      have hidx1 : 2 + off + i < ([false, true] ++ inp).length := by simp; omega
      have htk_len : (((inp.drop off).take avail).take want).length = min want avail := by
        rw [List.length_take, hseg_len]
      have hLHS : OracleCircuit.lookup ([false, true] ++ inp) (2 + off + i) = inp[off + i]'(by omega) := by
        rw [OracleCircuit.lookup, List.getElem?_eq_getElem hidx1, Option.getD_some,
          List.getElem_append_right (by simp; omega)]
        simp only [List.length_cons, List.length_nil]
        congr 1; omega
      let rhs := ((inp.drop off).take avail).take want ++
        List.replicate (want - ((inp.drop off).take avail).length) false
      have hRHS : rhs[i]'(by dsimp only [rhs]; rw [List.length_append, List.length_replicate, htk_len, hseg_len]; omega) =
          inp[off + i]'(by omega) := by
        dsimp only [rhs]
        rw [List.getElem_append_left (by rw [htk_len]; omega),
          List.getElem_take, List.getElem_take, List.getElem_drop]
      exact hLHS.trans hRHS.symm
    · simp only [hia, ↓reduceIte]
      have htk_len : (((inp.drop off).take avail).take want).length = avail := by
        rw [List.length_take, hseg_len]; omega
      have hLHS : OracleCircuit.lookup ([false, true] ++ inp) 0 = false := rfl
      let rhs := ((inp.drop off).take avail).take want ++
        List.replicate (want - ((inp.drop off).take avail).length) false
      have hRHS : rhs[i]'(by dsimp only [rhs]; rw [List.length_append, List.length_replicate, htk_len, hseg_len]; omega) =
          false := by
        dsimp only [rhs]
        rw [List.getElem_append_right (by rw [htk_len]; omega), List.getElem_replicate]
      exact hLHS.trans hRHS.symm

attribute [local irreducible] padSliceWires

private def routeNegCircuit (tot : Nat) (wires : List Nat) (C : OracleCircuit.Circuit)
    (negate : Bool) : OracleCircuit.Circuit :=
  let gs0 := initPureGates tot
  let rSub := emitSubCircuit gs0 wires C
  if negate then ⟨tot, rSub.1 ++ [.neg rSub.2], rSub.1.length⟩
  else ⟨tot, rSub.1, rSub.2⟩

private theorem routeNegCircuit_spec (tot : Nat) (wires : List Nat) (C : OracleCircuit.Circuit)
    (negate : Bool) (hCwf : C.WellFormed) (hWlen : wires.length = C.varCount)
    (hCpure : ∀ gt ∈ C.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us)
    (hWlt : ∀ w ∈ wires, w < 2 + tot) :
    let res := routeNegCircuit tot wires C negate
    res.WellFormed ∧ res.varCount = tot ∧
      (∀ gt ∈ res.gates, ∀ us, gt ≠ OracleCircuit.Gate.oracle us) ∧
      res.gates.length ≤ 2 + tot + C.gates.length + 1 ∧
      ∀ inp : Word, inp.length = tot →
        evalPure res inp =
          (if negate then !evalPure C (wires.map (OracleCircuit.lookup ([false, true] ++ inp)))
           else evalPure C (wires.map (OracleCircuit.lookup ([false, true] ++ inp)))) := by
  let gs0 := initPureGates tot
  have hwf0 := initPureGates_wf tot
  have hlen0 := initPureGates_length tot
  let rSub := emitSubCircuit gs0 wires C
  obtain ⟨hwf1, _, hlen1, hout1, hev1⟩ :=
    emitSubCircuit_spec tot gs0 wires C hwf0 hCwf hWlen.symm hCpure (fun w hw => hlen0 ▸ hWlt w hw)
  cases negate with
  | false =>
      refine ⟨pureGatesWF_wellFormed hwf1 hout1, rfl, pureGatesWF_pure hwf1,
        by dsimp only [routeNegCircuit]; change rSub.1.length ≤ _; rw [hlen1, hlen0]; omega, fun inp hinp => ?_⟩
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle inp rSub.1 []) rSub.2 = _
      rw [hev1 inp, evalGates_initPureGates tot inp hinp]
      rfl
  | true =>
      have hwf2 : PureGatesWF tot (rSub.1 ++ [.neg rSub.2]) :=
        pureGatesWF_append_one hwf1 (decide_eq_true hout1) (fun _ h => OracleCircuit.Gate.noConfusion h)
      refine ⟨pureGatesWF_wellFormed hwf2 (by simp), rfl, pureGatesWF_pure hwf2,
        by dsimp only [routeNegCircuit]; change (rSub.1 ++ [OracleCircuit.Gate.neg rSub.2]).length ≤ _; rw [List.length_append, List.length_singleton, hlen1, hlen0], fun inp hinp => ?_⟩
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle inp (rSub.1 ++ [OracleCircuit.Gate.neg rSub.2]) []) rSub.1.length = _
      rw [evalGates_append, OracleCircuit.evalGates, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
      have hacc : (OracleCircuit.evalGates emptyOracle inp rSub.1 []).length = rSub.1.length := by
        rw [evalGates_pure_length, List.length_nil, Nat.zero_add]
      rw [OracleCircuit.lookup, List.getElem?_append_right (by omega), hacc, Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some, hev1 inp, evalGates_initPureGates tot inp hinp]
      rfl

attribute [local irreducible] routeNegCircuit

/-- **`OM` Complementation (`100%` `[propext, Quot.sound]`):**
`InPolyOM` is closed under complementation by swapping the oblivious generator and refuter roles
(`g' := g ++ v`, `v' := g`) and negating both `D` and `Test`. -/
theorem inPolyOM_compl {L : Word → Bool} (hOM : InPolyOM L) :
    InPolyOM (fun x => !L x) := by
  obtain ⟨D, Test, cg, kg, cv, kv, cd, kd, ct, kt, hD, hTest, hWit⟩ := hOM
  let mg₀ : Nat → Nat := fun n => cg * (n + 1) ^ kg
  let mv₀ : Nat → Nat := fun n => cv * (n + 1) ^ kv
  let cg' := cg + cv
  let kg' := max kg kv
  let D' : Word → Word → Bool := fun x g' => !D x (padWord (mg₀ x.length) g')
  let Test' : Word → Word → Word → Bool := fun x g' v' =>
    !Test x (padWord (mg₀ x.length) v') (padWord (mv₀ x.length) (g'.drop (mg₀ x.length)))
  have hD'_circ : ∃ cd' kd', HasPolyCircuits₂ D' cg' kg' cd' kd' := by
    let C₀ := 6 + 2 * cg' + cd
    let K₀ := max (max kg' kd) 1
    refine ⟨8 * (C₀ + 1) ^ 2, 2 * K₀, fun n m hm => ?_⟩
    obtain ⟨C_D0, hCD_len, hCD_wf, hCD_vc, hCD_ev⟩ := hD n (mg₀ n) (Nat.le_refl _)
    let C_D := KannanTheorem.stripOracleCircuit C_D0
    let wires := padSliceWires 0 n n ++ padSliceWires n m (mg₀ n)
    have hWlen : wires.length = C_D.varCount := by
      simp only [wires, List.length_append, padSliceWires_length, C_D,
        KannanTheorem.stripOracleCircuit, hCD_vc]
    have hWlt : ∀ w ∈ wires, w < 2 + (n + m) := fun w hw => by
      simp only [wires, List.mem_append] at hw
      rcases hw with hw | hw
      · exact padSliceWires_lt (by omega) w hw
      · exact padSliceWires_lt (by omega) w hw
    have hspec := routeNegCircuit_spec (n + m) wires C_D true
      (stripOracleCircuit_wellFormed hCD_wf) hWlen (stripOracleCircuit_pure C_D0) hWlt
    let res := routeNegCircuit (n + m) wires C_D true
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hpow : 1 ≤ (n + 1) ^ K₀ := Nat.pow_pos h1
    have hnK : n ≤ (n + 1) ^ K₀ := Nat.le_trans (Nat.le_succ n)
      (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right _ 1))
    have hmK : m ≤ cg' * (n + 1) ^ K₀ :=
      poly_bound_up hm (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have hCDg : C_D.gates.length ≤ cd * (n + 1) ^ K₀ :=
      poly_bound_up (Nat.le_trans (gates_length_le_encode C_D)
        (Nat.le_trans (encode_stripOracleCircuit_length_le C_D0) hCD_len))
        (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hsum : res.varCount + res.gates.length + 1 ≤ (C₀ + 1) * (n + 1) ^ K₀ := by
      have hvc : res.varCount = n + m := hspec.2.1
      have hgl : res.gates.length ≤ 2 + (n + m) + C_D.gates.length + 1 := hspec.2.2.2.1
      dsimp only [C₀]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      clear * - hvc hgl hnK hmK hCDg hpow; omega
    have hlen : (OracleCircuit.encode res).length ≤ 8 * (C₀ + 1) ^ 2 * (n + 1) ^ (2 * K₀) := by
      have henc := encode_pure_circuit_length_le res hspec.1 rfl hspec.2.2.1
      have hsq := Nat.pow_le_pow_left hsum 2
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K₀ 2, Nat.mul_comm K₀ 2] at hsq
      exact Nat.le_trans henc (by have hm2 := Nat.mul_le_mul_left 8 hsq; rwa [← Nat.mul_assoc] at hm2)
    refine ⟨res, hlen, hspec.1, hspec.2.1, fun x g hx hg => ?_⟩
    rw [hspec.2.2.2.2 (x ++ g) (by simp [hx, hg])]
    simp only [↓reduceIte, wires, List.map_append]
    rw [map_padSliceWires_lookup (x ++ g) (by simp [hx, hg]),
      map_padSliceWires_lookup (x ++ g) (by simp [hx, hg])]
    have h1x : padWord n (((x ++ g).drop 0).take n) = x := by
      rw [List.drop_zero, List.take_left' hx, padWord_eq_of_length_eq hx]
    have h2g : padWord (mg₀ n) (((x ++ g).drop n).take m) = padWord (mg₀ n) g := by
      rw [List.drop_left' hx, List.take_of_length_le (by omega)]
    rw [h1x, h2g, evalPure_stripOracleCircuit, hCD_ev x (padWord (mg₀ n) g) hx (padWord_length _ _)]
    dsimp only [D']; rw [hx]
  have hTest'_circ : ∃ ct' kt', HasPolyCircuits₃ Test' cg' kg' cg kg ct' kt' := by
    let C₀ := 6 + 2 * cg' + 2 * cg + ct
    let K₀ := max (max (max kg' kg) kt) 1
    refine ⟨8 * (C₀ + 1) ^ 2, 2 * K₀, fun n mg' mv' hmg' hmv' => ?_⟩
    obtain ⟨C_T0, hCT_len, hCT_wf, hCT_vc, hCT_ev⟩ := hTest n (mg₀ n) (mv₀ n) (Nat.le_refl _) (Nat.le_refl _)
    let C_T := KannanTheorem.stripOracleCircuit C_T0
    let offG := n + min mg' (mg₀ n)
    let availG := mg' - mg₀ n
    let wires := padSliceWires 0 n n ++ padSliceWires (n + mg') mv' (mg₀ n) ++ padSliceWires offG availG (mv₀ n)
    have hWlen : wires.length = C_T.varCount := by
      simp only [wires, List.length_append, padSliceWires_length, C_T,
        KannanTheorem.stripOracleCircuit, hCT_vc]
    have hWlt : ∀ w ∈ wires, w < 2 + (n + mg' + mv') := fun w hw => by
      simp only [wires, List.mem_append] at hw
      rcases hw with (hw | hw) | hw
      · exact padSliceWires_lt (by omega) w hw
      · exact padSliceWires_lt (by omega) w hw
      · exact padSliceWires_lt (by dsimp only [offG, availG]; omega) w hw
    have hspec := routeNegCircuit_spec (n + mg' + mv') wires C_T true
      (stripOracleCircuit_wellFormed hCT_wf) hWlen (stripOracleCircuit_pure C_T0) hWlt
    let res := routeNegCircuit (n + mg' + mv') wires C_T true
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hpow : 1 ≤ (n + 1) ^ K₀ := Nat.pow_pos h1
    have hnK : n ≤ (n + 1) ^ K₀ := Nat.le_trans (Nat.le_succ n)
      (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right _ 1))
    have hmgK : mg' ≤ cg' * (n + 1) ^ K₀ :=
      poly_bound_up hmg' (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    have hmvK : mv' ≤ cg * (n + 1) ^ K₀ :=
      poly_bound_up hmv' (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    have hCTg : C_T.gates.length ≤ ct * (n + 1) ^ K₀ :=
      poly_bound_up (Nat.le_trans (gates_length_le_encode C_T)
        (Nat.le_trans (encode_stripOracleCircuit_length_le C_T0) hCT_len))
        (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hsum : res.varCount + res.gates.length + 1 ≤ (C₀ + 1) * (n + 1) ^ K₀ := by
      have hvc : res.varCount = n + mg' + mv' := hspec.2.1
      have hgl : res.gates.length ≤ 2 + (n + mg' + mv') + C_T.gates.length + 1 := hspec.2.2.2.1
      dsimp only [C₀]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      clear * - hvc hgl hnK hmgK hmvK hCTg hpow; omega
    have hlen : (OracleCircuit.encode res).length ≤ 8 * (C₀ + 1) ^ 2 * (n + 1) ^ (2 * K₀) := by
      have henc := encode_pure_circuit_length_le res hspec.1 rfl hspec.2.2.1
      have hsq := Nat.pow_le_pow_left hsum 2
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K₀ 2, Nat.mul_comm K₀ 2] at hsq
      exact Nat.le_trans henc (by have hm2 := Nat.mul_le_mul_left 8 hsq; rwa [← Nat.mul_assoc] at hm2)
    refine ⟨res, hlen, hspec.1, hspec.2.1, fun x g v hx hg hv => ?_⟩
    rw [hspec.2.2.2.2 (x ++ g ++ v) (by simp [hx, hg, hv]; omega)]
    simp only [↓reduceIte, wires, List.map_append]
    rw [map_padSliceWires_lookup (x ++ g ++ v) (by simp [hx, hg, hv]),
      map_padSliceWires_lookup (x ++ g ++ v) (by simp [hx, hg, hv]; omega),
      map_padSliceWires_lookup (x ++ g ++ v) (by simp [hx, hg, hv, offG, availG]; omega)]
    have h1x : padWord n (((x ++ g ++ v).drop 0).take n) = x := by
      rw [List.drop_zero, List.append_assoc, List.take_left' hx, padWord_eq_of_length_eq hx]
    have h2v : padWord (mg₀ n) (((x ++ g ++ v).drop (n + mg')).take mv') = padWord (mg₀ n) v := by
      rw [List.drop_left' (by simp [hx, hg]), List.take_of_length_le (by omega)]
    have h3g : (((x ++ g ++ v).drop offG).take availG) = g.drop (mg₀ n) := by
      by_cases hle : mg' ≤ mg₀ n
      · have ha0 : availG = 0 := by dsimp only [availG]; omega
        rw [ha0, List.take_zero, List.drop_of_length_le (by omega)]
      · have hoff : offG = n + mg₀ n := by dsimp only [offG]; omega
        have hdrop : (x ++ g ++ v).drop (n + mg₀ n) = g.drop (mg₀ n) ++ v := by
          rw [List.drop_append_of_le_length (by simp [hx, hg]; omega),
            List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hx,
            Nat.add_sub_cancel_left]
        rw [hoff, hdrop, List.take_left' (by simp [availG, hg])]
    rw [h1x, h2v, h3g, evalPure_stripOracleCircuit,
      hCT_ev x (padWord (mg₀ n) v) (padWord (mv₀ n) (g.drop (mg₀ n))) hx (padWord_length _ _) (padWord_length _ _)]
    dsimp only [Test']; rw [hx]
  rcases hD'_circ with ⟨cd', kd', hDc'⟩
  rcases hTest'_circ with ⟨ct', kt', hTc'⟩
  refine ⟨D', Test', cg', kg', cg, kg, cd', kd', ct', kt', hDc', hTc', fun n => ?_⟩
  obtain ⟨g, v, hg_len, hv_len, hspec⟩ := hWit n
  have hfit : mg₀ n + mv₀ n ≤ cg' * (n + 1) ^ kg' := by
    have h1 : mg₀ n ≤ cg * (n + 1) ^ kg' := poly_bound_up (Nat.le_refl _) (Nat.le_refl _) (Nat.le_max_left _ _)
    have h2 : mv₀ n ≤ cv * (n + 1) ^ kg' := poly_bound_up (Nat.le_refl _) (Nat.le_refl _) (Nat.le_max_right _ _)
    dsimp only [cg']; rw [Nat.add_mul]; omega
  let g_hon := g ++ v ++ List.replicate (cg' * (n + 1) ^ kg' - (mg₀ n + mv₀ n)) false
  have hgh_len : g_hon.length = cg' * (n + 1) ^ kg' := by
    simp only [g_hon, List.length_append, List.length_replicate, hg_len, hv_len]
    dsimp only [mg₀, mv₀] at hfit ⊢; omega
  have hgh_g : padWord (mg₀ n) g_hon = g := by
    rw [padWord_take_of_le (by rw [hgh_len]; omega)]
    dsimp only [g_hon]; rw [List.append_assoc, List.take_left' hg_len]
  have hgh_v : padWord (mv₀ n) (g_hon.drop (mg₀ n)) = v := by
    have hdrop : g_hon.drop (mg₀ n) = v ++ List.replicate (cg' * (n + 1) ^ kg' - (mg₀ n + mv₀ n)) false := by
      dsimp only [g_hon]; rw [List.append_assoc, List.drop_left' hg_len]
    rw [hdrop, padWord_take_of_le (by simp [hv_len]; dsimp only [mv₀]; omega), List.take_left' hv_len]
  refine ⟨g_hon, g, hgh_len, hg_len, fun x hx => ?_⟩
  obtain ⟨hDx, hYes, hNo⟩ := hspec x hx
  refine ⟨by dsimp only [D']; rw [hx, hgh_g, hDx], fun hLx v' hv' => ?_, fun hLx g' hg' => ?_⟩
  · have hLf : L x = false := by dsimp only at hLx; revert hLx; cases L x <;> decide
    dsimp only [Test']
    rw [hx, hgh_v, hNo hLf (padWord (mg₀ n) v') (by rw [padWord_length])]
    rfl
  · have hLt : L x = true := by dsimp only at hLx; revert hLx; cases L x <;> decide
    dsimp only [Test']
    rw [hx, padWord_eq_of_length_eq hg_len, hYes hLt (padWord (mv₀ n) (g'.drop (mg₀ n))) (by rw [padWord_length])]
    rfl

/-- Concrete circuit-bounded `Σ₂^p` (`InCircuitSigma2`): a pure poly-size 3-argument verifier `R x u v`
such that `L x = true ↔ ∃ u (|u| = c₁(n+1)^k₁), ∀ v (|v| = c₂(n+1)^k₂), R x u v = true`. -/
def InCircuitSigma2 (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ cf kf : Nat),
    HasPolyCircuits₃ R c₁ k₁ c₂ k₂ cf kf ∧
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length = c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length = c₂ * (x.length + 1) ^ k₂ → R x u v = true

/-- Concrete circuit-bounded `Π₂^p` (`InCircuitPi2`): complement of `InCircuitSigma2`. -/
def InCircuitPi2 (L : Word → Bool) : Prop :=
  InCircuitSigma2 (fun x => !L x)

private def shiftLen (f : Nat → Nat) (n : Nat) : Nat := n + f n

private def invShiftLen (f : Nat → Nat) (len : Nat) : Nat :=
  ((List.range (len + 1)).find? fun n => decide (shiftLen f n = len)).getD 0

private theorem shiftLen_strictMono {f : Nat → Nat} (hf : ∀ a b, a ≤ b → f a ≤ f b)
    {a b : Nat} (hab : a < b) : shiftLen f a < shiftLen f b := by
  have := hf a b (Nat.le_of_lt hab)
  dsimp only [shiftLen]; omega

private theorem invShiftLen_spec {f : Nat → Nat} (hf : ∀ a b, a ≤ b → f a ≤ f b) (n : Nat) :
    invShiftLen f (shiftLen f n) = n := by
  let L := shiftLen f n
  have hn_mem : n ∈ List.range (L + 1) := List.mem_range.mpr (by dsimp only [L, shiftLen]; omega)
  cases hfind : (List.range (L + 1)).find? (fun m => decide (shiftLen f m = L)) with
  | none =>
      have hnone := List.find?_eq_none.mp hfind n hn_mem
      simp [L] at hnone
  | some m =>
      have hm_eq : shiftLen f m = L := by simpa using List.find?_some hfind
      have hmn : m = n := by
        rcases Nat.lt_trichotomy m n with hlt | heq | hgt
        · exact absurd hm_eq (Nat.ne_of_lt (shiftLen_strictMono hf hlt))
        · exact heq
        · exact absurd hm_eq.symm (Nat.ne_of_lt (shiftLen_strictMono hf hgt))
      simp only [invShiftLen, L, hfind, Option.getD_some, hmn]

private theorem invShiftLen_le (f : Nat → Nat) (len : Nat) : invShiftLen f len ≤ len := by
  cases hfind : (List.range (len + 1)).find? (fun m => decide (shiftLen f m = len)) with
  | none => simp [invShiftLen, hfind]
  | some m =>
      have hm := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      simp only [invShiftLen, hfind, Option.getD_some]; omega

/-- **General `Σ₂^p` Collapse to `OM` (`TR26-328`, `100%` `[propext, Quot.sound]`):**
Under `InPPoly SATCertificate.satWord`, EVERY `InCircuitSigma2` language collapses directly into
`InPolyOM` via two iterated applications of `inCircuitNP_implies_inPolyONP_of_inPPoly_satWord`
(eliminating the inner `∀ v` quantifier into an `ONP` refuter `w_V`, then eliminating the outer
`∃ u` quantifier into an `ONP` generator `w_U`). -/
theorem inCircuitSigma2_implies_inPolyOM_of_inPPoly_satWord {L : Word → Bool}
    (hSig : InCircuitSigma2 L) (h_sat : InPPoly SATCertificate.satWord) :
    InPolyOM L := by
  obtain ⟨R, c₁, k₁, c₂, k₂, cf, kf, hR, hL⟩ := hSig
  let m₁ : Nat → Nat := fun n => c₁ * (n + 1) ^ k₁
  let m₂ : Nat → Nat := fun n => c₂ * (n + 1) ^ k₂
  have hm₁_mono : ∀ a b, a ≤ b → m₁ a ≤ m₁ b := fun a b hab =>
    Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.succ_le_succ hab) k₁)
  let N₁ : Nat → Nat := shiftLen m₁
  let n₁ : Nat → Nat := invShiftLen m₁
  let HasCounterV : Word → Bool := fun z =>
    let n := n₁ z.length
    if z.length == N₁ n then
      (wordsOfLen (m₂ n)).any fun v => !R (z.take n) (z.drop n) v
    else false
  let R₁ : Word → Word → Bool := fun z v =>
    let n := n₁ z.length
    if z.length == N₁ n then
      !R (z.take n) (z.drop n) (padWord (m₂ n) v)
    else false
  have hR₁_circ : ∃ cf₁ kf₁, HasPolyCircuits₂ R₁ c₂ k₂ cf₁ kf₁ := by
    let C₀ := 6 + 2 * c₂ + cf
    let K₀ := max (max k₂ kf) 1
    refine ⟨8 * (C₀ + 1) ^ 2, 2 * K₀, fun N mv hmv => ?_⟩
    let n := n₁ N
    have hn_le : n ≤ N := invShiftLen_le m₁ N
    by_cases hmatch : N = N₁ n
    · obtain ⟨C_R0, hCR_len, hCR_wf, hCR_vc, hCR_ev⟩ := hR n (m₁ n) (m₂ n) (Nat.le_refl _) (Nat.le_refl _)
      let C_R := KannanTheorem.stripOracleCircuit C_R0
      let wires := padSliceWires 0 N N ++ padSliceWires N mv (m₂ n)
      have hWlen : wires.length = C_R.varCount := by
        simp only [wires, List.length_append, padSliceWires_length, C_R,
          KannanTheorem.stripOracleCircuit, hCR_vc]
        dsimp only [N₁, shiftLen] at hmatch; omega
      have hWlt : ∀ w ∈ wires, w < 2 + (N + mv) := fun w hw => by
        simp only [wires, List.mem_append] at hw
        rcases hw with hw | hw
        · exact padSliceWires_lt (by omega) w hw
        · exact padSliceWires_lt (by omega) w hw
      have hspec := routeNegCircuit_spec (N + mv) wires C_R true
        (stripOracleCircuit_wellFormed hCR_wf) hWlen (stripOracleCircuit_pure C_R0) hWlt
      let res := routeNegCircuit (N + mv) wires C_R true
      have h1 : 1 ≤ N + 1 := Nat.succ_pos N
      have hpow : 1 ≤ (N + 1) ^ K₀ := Nat.pow_pos h1
      have hNK : N ≤ (N + 1) ^ K₀ := Nat.le_trans (Nat.le_succ N)
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right _ 1))
      have hmvK : mv ≤ c₂ * (N + 1) ^ K₀ :=
        poly_bound_up hmv (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      have hCRg : C_R.gates.length ≤ cf * (N + 1) ^ K₀ := by
        have h1g : C_R.gates.length ≤ cf * (n + 1) ^ kf :=
          Nat.le_trans (gates_length_le_encode C_R)
            (Nat.le_trans (encode_stripOracleCircuit_length_le C_R0) hCR_len)
        have h2g : cf * (n + 1) ^ kf ≤ cf * (N + 1) ^ kf :=
          Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (Nat.succ_le_succ hn_le) kf)
        exact poly_bound_up (Nat.le_trans h1g h2g) (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      have hsum : res.varCount + res.gates.length + 1 ≤ (C₀ + 1) * (N + 1) ^ K₀ := by
        have hvc : res.varCount = N + mv := hspec.2.1
        have hgl : res.gates.length ≤ 2 + (N + mv) + C_R.gates.length + 1 := hspec.2.2.2.1
        dsimp only [C₀]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        clear * - hvc hgl hNK hmvK hCRg hpow; omega
      have hlen : (OracleCircuit.encode res).length ≤ 8 * (C₀ + 1) ^ 2 * (N + 1) ^ (2 * K₀) := by
        have henc := encode_pure_circuit_length_le res hspec.1 rfl hspec.2.2.1
        have hsq := Nat.pow_le_pow_left hsum 2
        rw [Nat.mul_pow, ← Nat.pow_mul (N + 1) K₀ 2, Nat.mul_comm K₀ 2] at hsq
        exact Nat.le_trans henc (by have hm2 := Nat.mul_le_mul_left 8 hsq; rwa [← Nat.mul_assoc] at hm2)
      refine ⟨res, hlen, hspec.1, hspec.2.1, fun z v hz hv => ?_⟩
      rw [hspec.2.2.2.2 (z ++ v) (by simp [hz, hv])]
      simp only [↓reduceIte, wires, List.map_append]
      rw [map_padSliceWires_lookup (z ++ v) (by simp [hz, hv]),
        map_padSliceWires_lookup (z ++ v) (by simp [hz, hv])]
      have h1z : padWord N (((z ++ v).drop 0).take N) = z.take n ++ z.drop n := by
        rw [List.drop_zero, List.take_left' hz, padWord_eq_of_length_eq hz, List.take_append_drop]
      have h2v : padWord (m₂ n) (((z ++ v).drop N).take mv) = padWord (m₂ n) v := by
        rw [List.drop_left' hz, List.take_of_length_le (by omega)]
      rw [h1z, h2v, evalPure_stripOracleCircuit,
        hCR_ev (z.take n) (z.drop n) (padWord (m₂ n) v)
          (by rw [List.length_take]; omega)
          (by rw [List.length_drop, hz, hmatch]; dsimp only [N₁, shiftLen]; omega)
          (padWord_length _ _)]
      dsimp only [R₁]
      rw [hz, beq_iff_eq.mpr hmatch]
      simp only [↓reduceIte]
      rfl
    · obtain ⟨hCf_len, hCf_wf, hCf_vc, hCf_ev⟩ := falsumCircuit_poly_spec N mv c₂ C₀ K₀
        (poly_bound_up hmv (Nat.le_refl _) (by omega)) (by omega) (by dsimp only [C₀]; omega) (by dsimp only [C₀]; omega)
      refine ⟨_, hCf_len, hCf_wf, hCf_vc, fun z v hz _ => ?_⟩
      rw [hCf_ev]; dsimp only [R₁]
      have hne : (z.length == N₁ (n₁ z.length)) = false := by rw [hz]; exact beq_false_of_ne hmatch
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rcases hR₁_circ with ⟨cf₁, kf₁, hR₁c⟩
  have hCV_NP : ∀ z : Word, HasCounterV z = true ↔
      ∃ v : Word, v.length = c₂ * (z.length + 1) ^ k₂ ∧ R₁ z v = true := by
    intro z
    dsimp only [HasCounterV, R₁]
    let n := n₁ z.length
    have hn_le : n ≤ z.length := invShiftLen_le m₁ z.length
    have hm2_le : m₂ n ≤ c₂ * (z.length + 1) ^ k₂ :=
      Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (Nat.succ_le_succ hn_le) k₂)
    by_cases hmatch : z.length = N₁ n
    · have hb : (z.length == N₁ (n₁ z.length)) = true := beq_iff_eq.mpr hmatch
      simp only [hb, ↓reduceIte, List.any_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨v, hv_mem, hRf⟩
        have hv : v.length = m₂ n := (ConstructiveKarpLipton.mem_wordsOfLen_iff (m₂ n) v).mp hv_mem
        let v_pad := v ++ List.replicate (c₂ * (z.length + 1) ^ k₂ - v.length) false
        refine ⟨v_pad, by simp [v_pad]; omega, ?_⟩
        rw [padWord_take_of_le (by simp [v_pad]; dsimp only [n] at hv; omega), List.take_left' hv]
        exact hRf
      · rintro ⟨v, _, hRf⟩
        exact ⟨padWord (m₂ n) v, (ConstructiveKarpLipton.mem_wordsOfLen_iff (m₂ n) _).mpr (padWord_length _ _), hRf⟩
    · have hb : (z.length == N₁ (n₁ z.length)) = false := beq_false_of_ne hmatch
      simp [hb]
  obtain ⟨V_V, cw₁, kw₁, cfV₁, kfV₁, hVV_circ, hVV_wit⟩ :=
    inCircuitNP_implies_inPolyONP_of_inPPoly_satWord R₁ c₂ k₂ cf₁ kf₁ hR₁c hCV_NP h_sat
  -- Stage 2: Eliminate outer `∃ u` quantifier into `V_U` (`ONP`)
  let mv : Nat → Nat := fun n => cw₁ * (N₁ n + 1) ^ kw₁
  have hmv_mono : ∀ a b, a ≤ b → mv a ≤ mv b := fun a b hab => by
    have hNle : N₁ a ≤ N₁ b := by
      have := hm₁_mono a b hab; dsimp only [N₁, shiftLen]; omega
    exact Nat.mul_le_mul_left cw₁ (Nat.pow_le_pow_left (Nat.succ_le_succ hNle) kw₁)
  let N₂ : Nat → Nat := shiftLen mv
  let n₂ : Nat → Nat := invShiftLen mv
  let HasGoodU : Word → Bool := fun y =>
    let n := n₂ y.length
    if y.length == N₂ n then
      (wordsOfLen (m₁ n)).any fun u => !V_V (y.take n ++ u) (y.drop n)
    else false
  let R₂ : Word → Word → Bool := fun y u =>
    let n := n₂ y.length
    if y.length == N₂ n then
      !V_V (y.take n ++ padWord (m₁ n) u) (y.drop n)
    else false
  let C_N1 := 2 + c₁
  let K_N1 := max k₁ 1
  have hN1_le : ∀ n : Nat, N₁ n + 1 ≤ C_N1 * (n + 1) ^ K_N1 := fun n => by
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hn1 : n + 1 ≤ (n + 1) ^ K_N1 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right k₁ 1)
    have hm1 : m₁ n ≤ c₁ * (n + 1) ^ K_N1 := poly_bound_up (Nat.le_refl _) (Nat.le_refl _) (Nat.le_max_left k₁ 1)
    dsimp only [N₁, shiftLen, C_N1]; simp only [Nat.add_mul]; omega
  have hR₂_circ : ∃ cf₂ kf₂, HasPolyCircuits₂ R₂ c₁ k₁ cf₂ kf₂ := by
    let C_V := cfV₁ * C_N1 ^ kfV₁
    let K_V := K_N1 * kfV₁
    let C₀ := 6 + 2 * c₁ + C_V
    let K₀ := max (max k₁ K_V) 1
    refine ⟨8 * (C₀ + 1) ^ 2, 2 * K₀, fun N mu hmu => ?_⟩
    let n := n₂ N
    have hn_le : n ≤ N := invShiftLen_le mv N
    by_cases hmatch : N = N₂ n
    · obtain ⟨C_V0, hCV_len, hCV_wf, hCV_vc, hCV_ev⟩ := hVV_circ (N₁ n) (mv n) (Nat.le_refl _)
      let C_V' := KannanTheorem.stripOracleCircuit C_V0
      let wires := padSliceWires 0 n n ++ padSliceWires N mu (m₁ n) ++ padSliceWires n (mv n) (mv n)
      have hWlen : wires.length = C_V'.varCount := by
        simp only [wires, List.length_append, padSliceWires_length, C_V',
          KannanTheorem.stripOracleCircuit, hCV_vc, N₁, shiftLen]
      have hWlt : ∀ w ∈ wires, w < 2 + (N + mu) := fun w hw => by
        simp only [wires, List.mem_append] at hw
        rcases hw with (hw | hw) | hw
        · exact padSliceWires_lt (by omega) w hw
        · exact padSliceWires_lt (by omega) w hw
        · exact padSliceWires_lt (by dsimp only [N₂, shiftLen] at hmatch; omega) w hw
      have hspec := routeNegCircuit_spec (N + mu) wires C_V' true
        (stripOracleCircuit_wellFormed hCV_wf) hWlen (stripOracleCircuit_pure C_V0) hWlt
      let res := routeNegCircuit (N + mu) wires C_V' true
      have h1 : 1 ≤ N + 1 := Nat.succ_pos N
      have hpow : 1 ≤ (N + 1) ^ K₀ := Nat.pow_pos h1
      have hNK : N ≤ (N + 1) ^ K₀ := Nat.le_trans (Nat.le_succ N)
        (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right _ 1))
      have hmuK : mu ≤ c₁ * (N + 1) ^ K₀ :=
        poly_bound_up hmu (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      have hCVg : C_V'.gates.length ≤ C_V * (N + 1) ^ K₀ := by
        have h1g : C_V'.gates.length ≤ cfV₁ * (N₁ n + 1) ^ kfV₁ :=
          Nat.le_trans (gates_length_le_encode C_V')
            (Nat.le_trans (encode_stripOracleCircuit_length_le C_V0) hCV_len)
        have hp := Nat.pow_le_pow_left (hN1_le n) kfV₁
        rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K_N1 kfV₁] at hp
        have hm2 := Nat.mul_le_mul_left cfV₁ hp
        rw [← Nat.mul_assoc] at hm2
        have h3g : C_V * (n + 1) ^ K_V ≤ C_V * (N + 1) ^ K_V :=
          Nat.mul_le_mul_left C_V (Nat.pow_le_pow_left (Nat.succ_le_succ hn_le) K_V)
        exact poly_bound_up (Nat.le_trans (Nat.le_trans h1g hm2) h3g)
          (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      have hsum : res.varCount + res.gates.length + 1 ≤ (C₀ + 1) * (N + 1) ^ K₀ := by
        have hvc : res.varCount = N + mu := hspec.2.1
        have hgl : res.gates.length ≤ 2 + (N + mu) + C_V'.gates.length + 1 := hspec.2.2.2.1
        dsimp only [C₀]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        clear * - hvc hgl hNK hmuK hCVg hpow; omega
      have hlen : (OracleCircuit.encode res).length ≤ 8 * (C₀ + 1) ^ 2 * (N + 1) ^ (2 * K₀) := by
        have henc := encode_pure_circuit_length_le res hspec.1 rfl hspec.2.2.1
        have hsq := Nat.pow_le_pow_left hsum 2
        rw [Nat.mul_pow, ← Nat.pow_mul (N + 1) K₀ 2, Nat.mul_comm K₀ 2] at hsq
        exact Nat.le_trans henc (by have hm2 := Nat.mul_le_mul_left 8 hsq; rwa [← Nat.mul_assoc] at hm2)
      refine ⟨res, hlen, hspec.1, hspec.2.1, fun y u hy hu => ?_⟩
      rw [hspec.2.2.2.2 (y ++ u) (by simp [hy, hu])]
      simp only [↓reduceIte, wires, List.map_append]
      rw [map_padSliceWires_lookup (y ++ u) (by simp [hy, hu]; omega),
        map_padSliceWires_lookup (y ++ u) (by simp [hy, hu]),
        map_padSliceWires_lookup (y ++ u) (by simp [hy, hu]; dsimp only [N₂, shiftLen] at hmatch; omega)]
      have h1y : padWord n (((y ++ u).drop 0).take n) = y.take n := by
        rw [List.drop_zero, List.take_append_of_le_length (by omega),
          padWord_eq_of_length_eq (by rw [List.length_take]; omega)]
      have h2u : padWord (m₁ n) (((y ++ u).drop N).take mu) = padWord (m₁ n) u := by
        rw [List.drop_left' hy, List.take_of_length_le (by omega)]
      have h3y : padWord (mv n) (((y ++ u).drop n).take (mv n)) = y.drop n := by
        have hdy : (y.drop n).length = mv n := by
          rw [List.length_drop, hy, hmatch]; dsimp only [N₂, shiftLen]; omega
        rw [List.drop_append_of_le_length (by omega), List.take_left' hdy, padWord_eq_of_length_eq hdy]
      rw [h1y, h2u, h3y, evalPure_stripOracleCircuit,
        hCV_ev (y.take n ++ padWord (m₁ n) u) (y.drop n)
          (by simp [N₁, shiftLen, padWord_length]; omega)
          (by rw [List.length_drop, hy, hmatch]; dsimp only [N₂, shiftLen]; omega)]
      dsimp only [R₂]
      rw [hy, beq_iff_eq.mpr hmatch]
      simp only [↓reduceIte]
      rfl
    · obtain ⟨hCf_len, hCf_wf, hCf_vc, hCf_ev⟩ := falsumCircuit_poly_spec N mu c₁ C₀ K₀
        (poly_bound_up hmu (Nat.le_refl _) (by omega)) (by omega) (by dsimp only [C₀]; omega) (by dsimp only [C₀]; omega)
      refine ⟨_, hCf_len, hCf_wf, hCf_vc, fun y u hy _ => ?_⟩
      rw [hCf_ev]; dsimp only [R₂]
      have hne : (y.length == N₂ (n₂ y.length)) = false := by rw [hy]; exact beq_false_of_ne hmatch
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rcases hR₂_circ with ⟨cf₂, kf₂, hR₂c⟩
  have hGU_NP : ∀ y : Word, HasGoodU y = true ↔
      ∃ u : Word, u.length = c₁ * (y.length + 1) ^ k₁ ∧ R₂ y u = true := by
    intro y
    dsimp only [HasGoodU, R₂]
    let n := n₂ y.length
    have hn_le : n ≤ y.length := invShiftLen_le mv y.length
    have hm1_le : m₁ n ≤ c₁ * (y.length + 1) ^ k₁ :=
      Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (Nat.succ_le_succ hn_le) k₁)
    by_cases hmatch : y.length = N₂ n
    · have hb : (y.length == N₂ (n₂ y.length)) = true := beq_iff_eq.mpr hmatch
      simp only [hb, ↓reduceIte, List.any_eq_true, Bool.not_eq_true']
      constructor
      · rintro ⟨u, hu_mem, hVf⟩
        have hu : u.length = m₁ n := (ConstructiveKarpLipton.mem_wordsOfLen_iff (m₁ n) u).mp hu_mem
        let u_pad := u ++ List.replicate (c₁ * (y.length + 1) ^ k₁ - u.length) false
        refine ⟨u_pad, by simp [u_pad]; omega, ?_⟩
        rw [padWord_take_of_le (by simp [u_pad]; dsimp only [n] at hu; omega), List.take_left' hu]
        exact hVf
      · rintro ⟨u, _, hVf⟩
        exact ⟨padWord (m₁ n) u, (ConstructiveKarpLipton.mem_wordsOfLen_iff (m₁ n) _).mpr (padWord_length _ _), hVf⟩
    · have hb : (y.length == N₂ (n₂ y.length)) = false := beq_false_of_ne hmatch
      simp [hb]
  obtain ⟨V_U, cw₂, kw₂, cfV₂, kfV₂, hVU_circ, hVU_wit⟩ :=
    inCircuitNP_implies_inPolyONP_of_inPPoly_satWord R₂ c₁ k₁ cf₂ kf₂ hR₂c hGU_NP h_sat
  -- Stage 3: Assemble `InPolyOM L` from `(V_U, w_U, w_V)`
  let mu : Nat → Nat := fun n => cw₂ * (N₂ n + 1) ^ kw₂
  let C_mv := cw₁ * C_N1 ^ kw₁
  let K_mv := K_N1 * kw₁
  have hmv_le : ∀ n : Nat, mv n ≤ C_mv * (n + 1) ^ K_mv := fun n => by
    have hp := Nat.pow_le_pow_left (hN1_le n) kw₁
    rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K_N1 kw₁] at hp
    have hm2 := Nat.mul_le_mul_left cw₁ hp
    rwa [← Nat.mul_assoc] at hm2
  let C_N2 := 2 + C_mv
  let K_N2 := max K_mv 1
  have hN2_le : ∀ n : Nat, N₂ n + 1 ≤ C_N2 * (n + 1) ^ K_N2 := fun n => by
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hn1 : n + 1 ≤ (n + 1) ^ K_N2 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right K_mv 1)
    have hmv' : mv n ≤ C_mv * (n + 1) ^ K_N2 :=
      poly_bound_up (hmv_le n) (Nat.le_refl _) (Nat.le_max_left K_mv 1)
    dsimp only [N₂, shiftLen, C_N2]; simp only [Nat.add_mul]; omega
  let C_mu := cw₂ * C_N2 ^ kw₂
  let K_mu := K_N2 * kw₂
  have hmu_le : ∀ n : Nat, mu n ≤ C_mu * (n + 1) ^ K_mu := fun n => by
    have hp := Nat.pow_le_pow_left (hN2_le n) kw₂
    rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K_N2 kw₂] at hp
    have hm2 := Nat.mul_le_mul_left cw₂ hp
    rwa [← Nat.mul_assoc] at hm2
  let cg := C_mu + C_mv
  let kg := max K_mu K_mv
  let cv := C_mv
  let kv := K_mv
  let D : Word → Word → Bool := fun x g =>
    V_U (x ++ padWord (mv x.length) (g.drop (mu x.length))) (padWord (mu x.length) g)
  let Test : Word → Word → Word → Bool := fun x g v =>
    V_U (x ++ padWord (mv x.length) v) (padWord (mu x.length) g)
  let C_VU := cfV₂ * C_N2 ^ kfV₂
  let K_VU := K_N2 * kfV₂
  have hD_circ : ∃ cd kd, HasPolyCircuits₂ D cg kg cd kd := by
    let C₀ := 6 + 2 * cg + C_VU
    let K₀ := max (max kg K_VU) 1
    refine ⟨8 * (C₀ + 1) ^ 2, 2 * K₀, fun n mg hmg => ?_⟩
    obtain ⟨C_U0, hCU_len, hCU_wf, hCU_vc, hCU_ev⟩ := hVU_circ (N₂ n) (mu n) (Nat.le_refl _)
    let C_U := KannanTheorem.stripOracleCircuit C_U0
    let offV := n + min mg (mu n)
    let availV := mg - mu n
    let wires := padSliceWires 0 n n ++ padSliceWires offV availV (mv n) ++ padSliceWires n mg (mu n)
    have hWlen : wires.length = C_U.varCount := by
      simp only [wires, List.length_append, padSliceWires_length, C_U,
        KannanTheorem.stripOracleCircuit, hCU_vc, N₂, shiftLen]
    have hWlt : ∀ w ∈ wires, w < 2 + (n + mg) := fun w hw => by
      simp only [wires, List.mem_append] at hw
      rcases hw with (hw | hw) | hw
      · exact padSliceWires_lt (by omega) w hw
      · exact padSliceWires_lt (by dsimp only [offV, availV]; omega) w hw
      · exact padSliceWires_lt (by omega) w hw
    have hspec := routeNegCircuit_spec (n + mg) wires C_U false
      (stripOracleCircuit_wellFormed hCU_wf) hWlen (stripOracleCircuit_pure C_U0) hWlt
    let res := routeNegCircuit (n + mg) wires C_U false
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hpow : 1 ≤ (n + 1) ^ K₀ := Nat.pow_pos h1
    have hnK : n ≤ (n + 1) ^ K₀ := Nat.le_trans (Nat.le_succ n)
      (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right _ 1))
    have hmgK : mg ≤ cg * (n + 1) ^ K₀ :=
      poly_bound_up hmg (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    have hCUg : C_U.gates.length ≤ C_VU * (n + 1) ^ K₀ := by
      have h1g : C_U.gates.length ≤ cfV₂ * (N₂ n + 1) ^ kfV₂ :=
        Nat.le_trans (gates_length_le_encode C_U)
          (Nat.le_trans (encode_stripOracleCircuit_length_le C_U0) hCU_len)
      have hp := Nat.pow_le_pow_left (hN2_le n) kfV₂
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K_N2 kfV₂] at hp
      have hm2 := Nat.mul_le_mul_left cfV₂ hp
      rw [← Nat.mul_assoc] at hm2
      exact poly_bound_up (Nat.le_trans h1g hm2) (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hsum : res.varCount + res.gates.length + 1 ≤ (C₀ + 1) * (n + 1) ^ K₀ := by
      have hvc : res.varCount = n + mg := hspec.2.1
      have hgl : res.gates.length ≤ 2 + (n + mg) + C_U.gates.length + 1 := hspec.2.2.2.1
      dsimp only [C₀]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      clear * - hvc hgl hnK hmgK hCUg hpow; omega
    have hlen : (OracleCircuit.encode res).length ≤ 8 * (C₀ + 1) ^ 2 * (n + 1) ^ (2 * K₀) := by
      have henc := encode_pure_circuit_length_le res hspec.1 rfl hspec.2.2.1
      have hsq := Nat.pow_le_pow_left hsum 2
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K₀ 2, Nat.mul_comm K₀ 2] at hsq
      exact Nat.le_trans henc (by have hm2 := Nat.mul_le_mul_left 8 hsq; rwa [← Nat.mul_assoc] at hm2)
    refine ⟨res, hlen, hspec.1, hspec.2.1, fun x g hx hg => ?_⟩
    rw [hspec.2.2.2.2 (x ++ g) (by simp [hx, hg])]
    simp only [Bool.false_eq_true, ↓reduceIte, wires, List.map_append]
    rw [map_padSliceWires_lookup (x ++ g) (by simp [hx, hg]),
      map_padSliceWires_lookup (x ++ g) (by simp [hx, hg, offV, availV]; omega),
      map_padSliceWires_lookup (x ++ g) (by simp [hx, hg])]
    have h1x : padWord n (((x ++ g).drop 0).take n) = x := by
      rw [List.drop_zero, List.take_left' hx, padWord_eq_of_length_eq hx]
    have h2v : (((x ++ g).drop offV).take availV) = g.drop (mu n) := by
      by_cases hle : mg ≤ mu n
      · have ha0 : availV = 0 := by dsimp only [availV]; omega
        rw [ha0, List.take_zero, List.drop_of_length_le (by omega)]
      · have hoff : offV = n + mu n := by dsimp only [offV]; omega
        have hdrop : (x ++ g).drop (n + mu n) = g.drop (mu n) := by
          rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append, hx, Nat.add_sub_cancel_left]
        rw [hoff, hdrop, List.take_of_length_le (by simp [availV, hg])]
    have h3u : padWord (mu n) (((x ++ g).drop n).take mg) = padWord (mu n) g := by
      rw [List.drop_left' hx, List.take_of_length_le (by omega)]
    rw [h1x, h2v, h3u, evalPure_stripOracleCircuit,
      hCU_ev (x ++ padWord (mv n) (g.drop (mu n))) (padWord (mu n) g)
        (by simp [N₂, shiftLen, hx, padWord_length]) (padWord_length _ _)]
    dsimp only [D]; rw [hx]
  have hTest_circ : ∃ ct kt, HasPolyCircuits₃ Test cg kg cv kv ct kt := by
    let C₀ := 6 + 2 * cg + 2 * cv + C_VU
    let K₀ := max (max (max kg kv) K_VU) 1
    refine ⟨8 * (C₀ + 1) ^ 2, 2 * K₀, fun n mg mv' hmg hmv' => ?_⟩
    obtain ⟨C_U0, hCU_len, hCU_wf, hCU_vc, hCU_ev⟩ := hVU_circ (N₂ n) (mu n) (Nat.le_refl _)
    let C_U := KannanTheorem.stripOracleCircuit C_U0
    let wires := padSliceWires 0 n n ++ padSliceWires (n + mg) mv' (mv n) ++ padSliceWires n mg (mu n)
    have hWlen : wires.length = C_U.varCount := by
      simp only [wires, List.length_append, padSliceWires_length, C_U,
        KannanTheorem.stripOracleCircuit, hCU_vc, N₂, shiftLen]
    have hWlt : ∀ w ∈ wires, w < 2 + (n + mg + mv') := fun w hw => by
      simp only [wires, List.mem_append] at hw
      rcases hw with (hw | hw) | hw
      · exact padSliceWires_lt (by omega) w hw
      · exact padSliceWires_lt (by omega) w hw
      · exact padSliceWires_lt (by omega) w hw
    have hspec := routeNegCircuit_spec (n + mg + mv') wires C_U false
      (stripOracleCircuit_wellFormed hCU_wf) hWlen (stripOracleCircuit_pure C_U0) hWlt
    let res := routeNegCircuit (n + mg + mv') wires C_U false
    have h1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hpow : 1 ≤ (n + 1) ^ K₀ := Nat.pow_pos h1
    have hnK : n ≤ (n + 1) ^ K₀ := Nat.le_trans (Nat.le_succ n)
      (by simpa only [Nat.pow_one] using Nat.pow_le_pow_right h1 (Nat.le_max_right _ 1))
    have hmgK : mg ≤ cg * (n + 1) ^ K₀ :=
      poly_bound_up hmg (Nat.le_refl _) (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    have hmvK : mv' ≤ cv * (n + 1) ^ K₀ :=
      poly_bound_up hmv' (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
    have hCUg : C_U.gates.length ≤ C_VU * (n + 1) ^ K₀ := by
      have h1g : C_U.gates.length ≤ cfV₂ * (N₂ n + 1) ^ kfV₂ :=
        Nat.le_trans (gates_length_le_encode C_U)
          (Nat.le_trans (encode_stripOracleCircuit_length_le C_U0) hCU_len)
      have hp := Nat.pow_le_pow_left (hN2_le n) kfV₂
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K_N2 kfV₂] at hp
      have hm2 := Nat.mul_le_mul_left cfV₂ hp
      rw [← Nat.mul_assoc] at hm2
      exact poly_bound_up (Nat.le_trans h1g hm2) (Nat.le_refl _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hsum : res.varCount + res.gates.length + 1 ≤ (C₀ + 1) * (n + 1) ^ K₀ := by
      have hvc : res.varCount = n + mg + mv' := hspec.2.1
      have hgl : res.gates.length ≤ 2 + (n + mg + mv') + C_U.gates.length + 1 := hspec.2.2.2.1
      dsimp only [C₀]; simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      clear * - hvc hgl hnK hmgK hmvK hCUg hpow; omega
    have hlen : (OracleCircuit.encode res).length ≤ 8 * (C₀ + 1) ^ 2 * (n + 1) ^ (2 * K₀) := by
      have henc := encode_pure_circuit_length_le res hspec.1 rfl hspec.2.2.1
      have hsq := Nat.pow_le_pow_left hsum 2
      rw [Nat.mul_pow, ← Nat.pow_mul (n + 1) K₀ 2, Nat.mul_comm K₀ 2] at hsq
      exact Nat.le_trans henc (by have hm2 := Nat.mul_le_mul_left 8 hsq; rwa [← Nat.mul_assoc] at hm2)
    refine ⟨res, hlen, hspec.1, hspec.2.1, fun x g v hx hg hv => ?_⟩
    rw [hspec.2.2.2.2 (x ++ g ++ v) (by simp [hx, hg, hv]; omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, wires, List.map_append]
    rw [map_padSliceWires_lookup (x ++ g ++ v) (by simp [hx, hg, hv]),
      map_padSliceWires_lookup (x ++ g ++ v) (by simp [hx, hg, hv]; omega),
      map_padSliceWires_lookup (x ++ g ++ v) (by simp [hx, hg, hv])]
    have h1x : padWord n (((x ++ g ++ v).drop 0).take n) = x := by
      rw [List.drop_zero, List.append_assoc, List.take_left' hx, padWord_eq_of_length_eq hx]
    have h2v : padWord (mv n) (((x ++ g ++ v).drop (n + mg)).take mv') = padWord (mv n) v := by
      rw [List.drop_left' (by simp [hx, hg]), List.take_of_length_le (by omega)]
    have h3g : padWord (mu n) (((x ++ g ++ v).drop n).take mg) = padWord (mu n) g := by
      rw [List.append_assoc, List.drop_left' hx, List.take_left' hg]
    rw [h1x, h2v, h3g, evalPure_stripOracleCircuit,
      hCU_ev (x ++ padWord (mv n) v) (padWord (mu n) g)
        (by simp [N₂, shiftLen, hx, padWord_length]) (padWord_length _ _)]
    dsimp only [Test]; rw [hx]
  rcases hD_circ with ⟨cd, kd, hDc⟩
  rcases hTest_circ with ⟨ct, kt, hTc⟩
  refine ⟨D, Test, cg, kg, cv, kv, cd, kd, ct, kt, hDc, hTc, fun n => ?_⟩
  obtain ⟨w_V, hwV_len, hwV_spec⟩ := hVV_wit (N₁ n)
  obtain ⟨w_U, hwU_len, hwU_spec⟩ := hVU_wit (N₂ n)
  have hfit_g : mu n + mv n ≤ cg * (n + 1) ^ kg := by
    have h1 := poly_bound_up (hmu_le n) (Nat.le_refl _) (Nat.le_max_left K_mu K_mv)
    have h2 := poly_bound_up (hmv_le n) (Nat.le_refl _) (Nat.le_max_right K_mu K_mv)
    dsimp only [cg, kg]; rw [Nat.add_mul]; omega
  let g_hon := w_U ++ w_V ++ List.replicate (cg * (n + 1) ^ kg - (mu n + mv n)) false
  let v_hon := w_V ++ List.replicate (cv * (n + 1) ^ kv - mv n) false
  have hgh_len : g_hon.length = cg * (n + 1) ^ kg := by
    simp only [g_hon, List.length_append, List.length_replicate, hwU_len, hwV_len]
    dsimp only [mu, mv] at hfit_g ⊢; omega
  have hvh_len : v_hon.length = cv * (n + 1) ^ kv := by
    have hmv' := hmv_le n
    simp only [v_hon, List.length_append, List.length_replicate, hwV_len]
    dsimp only [mv, cv, kv] at hmv' ⊢; omega
  have hgh_u : padWord (mu n) g_hon = w_U := by
    rw [padWord_take_of_le (by rw [hgh_len]; omega)]
    dsimp only [g_hon]; rw [List.append_assoc, List.take_left' hwU_len]
  have hgh_v : padWord (mv n) (g_hon.drop (mu n)) = w_V := by
    have hdrop : g_hon.drop (mu n) = w_V ++ List.replicate (cg * (n + 1) ^ kg - (mu n + mv n)) false := by
      dsimp only [g_hon]; rw [List.append_assoc, List.drop_left' hwU_len]
    rw [hdrop, padWord_take_of_le (by simp [hwV_len]; dsimp only [mv]; omega), List.take_left' hwV_len]
  have hvh_v : padWord (mv n) v_hon = w_V := by
    rw [padWord_take_of_le (by simp [v_hon, hwV_len]; dsimp only [mv]; omega), List.take_left' hwV_len]
  refine ⟨g_hon, v_hon, hgh_len, hvh_len, fun x hx => ?_⟩
  have hGU_iff : ∀ v_pad : Word, v_pad.length = mv n →
      (HasGoodU (x ++ v_pad) = true ↔ ∃ u : Word, u.length = m₁ n ∧ V_V (x ++ u) v_pad = false) := by
    intro v_pad hvp
    have hlen : (x ++ v_pad).length = N₂ n := by simp [N₂, shiftLen, hx, hvp]
    have hn2_eq : n₂ (x ++ v_pad).length = n := by rw [hlen]; exact invShiftLen_spec hmv_mono n
    dsimp only [HasGoodU]
    rw [hn2_eq, hlen]
    simp only [beq_self_eq_true, ↓reduceIte, List.any_eq_true, Bool.not_eq_true',
      List.take_left' hx, List.drop_left' hx, ConstructiveKarpLipton.mem_wordsOfLen_iff]
  have hCV_iff : ∀ u : Word, u.length = m₁ n →
      (HasCounterV (x ++ u) = true ↔ ∃ v : Word, v.length = m₂ n ∧ R x u v = false) := by
    intro u hu
    have hlen : (x ++ u).length = N₁ n := by simp [N₁, shiftLen, hx, hu]
    have hn1_eq : n₁ (x ++ u).length = n := by rw [hlen]; exact invShiftLen_spec hm₁_mono n
    dsimp only [HasCounterV]
    rw [hn1_eq, hlen]
    simp only [beq_self_eq_true, ↓reduceIte, List.any_eq_true, Bool.not_eq_true',
      List.take_left' hx, List.drop_left' hx, ConstructiveKarpLipton.mem_wordsOfLen_iff]
  have hGU_hon_true : L x = true → ∀ v_pad : Word, v_pad.length = mv n → HasGoodU (x ++ v_pad) = true := by
    intro hLt v_pad hvp
    obtain ⟨u, hu, hall⟩ := (hL x).mp hLt
    rw [hGU_iff v_pad hvp]
    refine ⟨u, hx ▸ hu, ?_⟩
    have hCV_f : HasCounterV (x ++ u) = false := by
      cases hc : HasCounterV (x ++ u)
      · rfl
      · obtain ⟨v, hv, hRf⟩ := (hCV_iff u (hx ▸ hu)).mp hc
        rw [hall v (hx ▸ hv)] at hRf; exact Bool.noConfusion hRf
    exact (hwV_spec (x ++ u) (by simp [N₁, shiftLen, hx, hu]; rfl)).2 hCV_f v_pad (hvp ▸ Nat.le_refl _)
  have hGU_hon_false : L x = false → HasGoodU (x ++ w_V) = false := by
    intro hLf
    cases hg : HasGoodU (x ++ w_V)
    · rfl
    · obtain ⟨u, hu, hVf⟩ := (hGU_iff w_V hwV_len).mp hg
      have hCV_t : HasCounterV (x ++ u) = true := by
        rw [hCV_iff u hu]
        by_cases hall : ∀ v : Word, v.length = m₂ n → R x u v = true
        · have hLt : L x = true := (hL x).mpr ⟨u, hx ▸ hu, fun v hv => hall v (hx ▸ hv)⟩
          rw [hLt] at hLf; exact Bool.noConfusion hLf
        · -- Constructive witness extraction over `wordsOfLen (m₂ n)`
          cases hfind : (wordsOfLen (m₂ n)).find? (fun v => !R x u v) with
          | some v =>
              have hv_len : v.length = m₂ n :=
                (ConstructiveKarpLipton.mem_wordsOfLen_iff (m₂ n) v).mp (List.mem_of_find?_eq_some hfind)
              have hRf : R x u v = false := by simpa using List.find?_some hfind
              exact ⟨v, hv_len, hRf⟩
          | none =>
              exfalso; apply hall; intro v hv
              have hnone := List.find?_eq_none.mp hfind v ((ConstructiveKarpLipton.mem_wordsOfLen_iff (m₂ n) v).mpr hv)
              simpa using hnone
      have hVt := (hwV_spec (x ++ u) (by simp [N₁, shiftLen, hx, hu])).1 hCV_t
      rw [hVt] at hVf; exact Bool.noConfusion hVf
  have hD_eq : D x g_hon = L x := by
    dsimp only [D]; rw [hx, hgh_u, hgh_v]
    cases hLx : L x
    · exact (hwU_spec (x ++ w_V) (by simp [N₂, shiftLen, hx, hwV_len]; rfl)).2 (hGU_hon_false hLx) w_U (by omega)
    · exact (hwU_spec (x ++ w_V) (by simp [N₂, shiftLen, hx, hwV_len]; rfl)).1 (hGU_hon_true hLx w_V hwV_len)
  refine ⟨hD_eq, fun hLx v' _ => ?_, fun hLx g' _ => ?_⟩
  · dsimp only [Test]; rw [hx, hgh_u]
    exact (hwU_spec (x ++ padWord (mv n) v') (by simp [N₂, shiftLen, hx, padWord_length])).1
      (hGU_hon_true hLx (padWord (mv n) v') (padWord_length _ _))
  · dsimp only [Test]; rw [hx, hvh_v]
    exact (hwU_spec (x ++ w_V) (by simp [N₂, shiftLen, hx, hwV_len]; rfl)).2
      (hGU_hon_false hLx) (padWord (mu n) g') (by rw [padWord_length])

/-- **General `Π₂^p` Collapse to `OM` (`TR26-328`, `100%` `[propext, Quot.sound]`):**
immediate from `inCircuitSigma2_implies_inPolyOM_of_inPPoly_satWord` and `inPolyOM_compl`. -/
theorem inCircuitPi2_implies_inPolyOM_of_inPPoly_satWord {L : Word → Bool}
    (hPi : InCircuitPi2 L) (h_sat : InPPoly SATCertificate.satWord) :
    InPolyOM L := by
  have h := inPolyOM_compl (inCircuitSigma2_implies_inPolyOM_of_inPPoly_satWord hPi h_sat)
  have heq : (fun x => !(!L x)) = L := funext fun x => Bool.not_not (L x)
  rwa [heq] at h

/-- **The Ultimate Karp–Lipton Collapse to `OM` (`J12b`, Hirsch–Volkovich `TR26-328`, `100%` `[propext, Quot.sound]`):**
if `NP ⊆ P/poly` (`InPPoly SATCertificate.satWord`), then `SAT`, every Kannan hard language
`kannanHardLang c k`, every `InCircuitSigma2` language, and every `InCircuitPi2` language all
collapse into `InPolyOM` (`⊆ OMIN ∩ P^{prOMA} ∩ ZPP^{ONP} ⊆ O_2^p`), strictly strengthening `F9`'s
`o2p_collapse_under_karp_lipton`. -/
theorem ultimate_karp_lipton_collapse_to_OM (h_sat : InPPoly SATCertificate.satWord) :
    InPolyOM SATCertificate.satWord ∧
    (∀ c k : Nat, InPolyOM (KannanTheorem.kannanHardLang c k)) ∧
    (∀ L : Word → Bool, InCircuitSigma2 L → InPolyOM L) ∧
    (∀ L : Word → Bool, InCircuitPi2 L → InPolyOM L) :=
  ⟨satWord_inPolyOM_of_inPPoly h_sat,
   fun c k => kannanHardLang_inPolyOM_of_inPPoly_satWord c k h_sat,
   fun _ h => inCircuitSigma2_implies_inPolyOM_of_inPPoly_satWord h h_sat,
   fun _ h => inCircuitPi2_implies_inPolyOM_of_inPPoly_satWord h h_sat⟩

/-- Unconditional fixed-polynomial circuit lower bound for `kannanHardLang 1 (k + 1)`
(`100%` `[propext, Quot.sound]`): no `SIZE(c * (n + 1)^k)` circuit family computes it. -/
theorem kannanHardLang_not_inFixedPolySize (k : Nat) :
    ¬ SanthanamMA1LowerBound.InFixedPolySize (KannanTheorem.kannanHardLang 1 (k + 1)) k := by
  rintro ⟨c, hc⟩
  let n := max c (2 ^ (1 + (k + 1) + 5))
  have hnot := KannanTheorem.kannanHardLang_not_size_ae 1 (k + 1) (Nat.le_max_right c _)
  have hle : c * (n + 1) ^ k ≤ 1 * (n + 1) ^ (k + 1) := by
    rw [Nat.one_mul, Nat.pow_succ, Nat.mul_comm ((n + 1) ^ k) (n + 1)]
    exact Nat.mul_le_mul_right ((n + 1) ^ k) (Nat.le_trans (Nat.le_max_left c _) (Nat.le_succ n))
  obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hc n
  exact hnot ⟨C, Nat.le_trans hClen hle, hCwf, hCvc, hCev⟩

/-- **`OM` vs. `NP` Circuit Dichotomy (`J12b`):**
for every fixed degree `k`, either `NP ⊄ P/poly` (`¬InPPoly satWord`) OR `kannanHardLang 1 (k + 1)`
lies in `InPolyOM \ SIZE(n^k)` (and simultaneously in `OMIN ∩ P^{prOMA} ∩ ZPP^{ONP} ∩ O_2^p`). -/
theorem om_vs_np_circuit_dichotomy (k : Nat) :
    ¬ InPPoly SATCertificate.satWord ∨
    (InPolyOM (KannanTheorem.kannanHardLang 1 (k + 1)) ∧
      ¬ SanthanamMA1LowerBound.InFixedPolySize (KannanTheorem.kannanHardLang 1 (k + 1)) k) := by
  by_cases h_sat : InPPoly SATCertificate.satWord
  · exact Or.inr ⟨kannanHardLang_inPolyOM_of_inPPoly_satWord 1 (k + 1) h_sat,
      kannanHardLang_not_inFixedPolySize k⟩
  · exact Or.inl h_sat

/-- **Conditional `OM`/`OMIN` vs. Unconditional `MA/1` Fixed-Polynomial Lower Bound Hierarchy (`J12b`):**
places `OM ⊆ OMIN ∩ P^{prOMA} ∩ ZPP^{ONP} ⊆ O_2^p` and `F10`'s unconditional `MA/1 ⊄ SIZE(n^k)`
side-by-side at the bottom of the Karp–Lipton / Kannan collapse hierarchy. -/
theorem omin_and_om_fixed_poly_lower_bound_conditional (k : Nat) :
    (InPPoly SATCertificate.satWord →
      ∃ L : Word → Bool,
        InPolyOM L ∧ InPolyOMIN L ∧ InPolyP_prOMA L ∧ InPolyZPP_ONP L ∧ InPolyO2P L ∧
        ¬ SanthanamMA1LowerBound.InFixedPolySize L k) ∧
    (∃ L : Word → Bool, InPolyMA_Advice1 L ∧ ¬ SanthanamMA1LowerBound.InFixedPolySize L k) := by
  refine ⟨fun h_sat => ?_, SanthanamMA1LowerBound.santhanam_ma_advice1_circuit_lower_bound k⟩
  have hOM := kannanHardLang_inPolyOM_of_inPPoly_satWord 1 (k + 1) h_sat
  exact ⟨KannanTheorem.kannanHardLang 1 (k + 1),
    hOM, inPolyOM_implies_inPolyOMIN hOM, inPolyOM_implies_inPolyP_prOMA hOM,
    inPolyOM_implies_inPolyZPP_ONP hOM, inPolyOM_implies_inPolyO2P hOM,
    kannanHardLang_not_inFixedPolySize k⟩

end UltimateKarpLiptonSection4

/-! ## Section 5 (`J12c = BARRIER`): The Exact Input-Oblivious `P/poly` Ceiling & `J12` Synthesis

Proves unconditionally (`100%` `[propext, Quot.sound]`) that every purely input-oblivious class in
the `J12` lattice (`ONP`, `OMA`, `OM`, `OM_OGTD`, `OMIN`, `InCircuitO2P`) is strictly contained in
`P/poly`, formalizing why no purely input-oblivious collapse can separate from `P/poly` and
pinpointing the two exact escape hatches beyond `J12`. -/

section UltimateKarpLiptonBarrier

/-- Unconditional `ONP ⊆ P/poly` ceiling (`100%` `[propext, Quot.sound]`). -/
theorem inPolyONP_subseteq_inPPoly {L : Word → Bool} (h : InPolyONP L) : InPPoly L :=
  inPolyOM_implies_inPPoly (inPolyONP_implies_inPolyOM h)

/-- Unconditional `OMA ⊆ P/poly` ceiling (`100%` `[propext, Quot.sound]`). -/
theorem inPolyOMA_subseteq_inPPoly {L : Word → Bool} (h : InPolyOMA L) : InPPoly L :=
  inPolyOMA_implies_inPPoly h

/-- Unconditional `OM ⊆ P/poly` ceiling (`100%` `[propext, Quot.sound]`): hardwiring the
input-oblivious generator `g_n` into the decoder `D(x, g_n)` compiles every `L ∈ InPolyOM` into a
polynomial-size pure circuit family. -/
theorem inPolyOM_subseteq_inPPoly {L : Word → Bool} (h : InPolyOM L) : InPPoly L :=
  inPolyOM_implies_inPPoly h

/-- Unconditional `OM_OGTD ⊆ P/poly` ceiling (`100%` `[propext, Quot.sound]`). -/
theorem inPolyOM_OGTD_subseteq_inPPoly {L : Word → Bool} (h : InPolyOM_OGTD L) : InPPoly L :=
  inPolyOM_implies_inPPoly (inPolyOM_OGTD_implies_inPolyOM h)

/-- Unconditional `OMIN ⊆ P/poly` ceiling (`100%` `[propext, Quot.sound]`). -/
theorem inPolyOMIN_subseteq_inPPoly {L : Word → Bool} (h : InPolyOMIN L) : InPPoly L := by
  obtain ⟨D, _, cg, kg, _, _, cd, kd, _, _, hD, _, hWit⟩ := h
  exact hardwire_circuits₂_slice hD fun n => by
    obtain ⟨g, hg_len, hg_spec⟩ := hWit n
    exact ⟨g, hg_len ▸ Nat.le_refl _, fun x hx => (hg_spec x hx).1⟩

/-- Unconditional circuit-bounded `O_2^P ⊆ P/poly` ceiling (`100%` `[propext, Quot.sound]`):
hardwiring `g_n ++ v_n` directly into `C_n` produces a pure `P/poly` circuit deciding `L`. -/
theorem inCircuitO2P_subseteq_inPPoly {L : Word → Bool} (h : InCircuitO2P L) : InPPoly L := by
  obtain ⟨cg, kg, cv, kv, cf, kf, hSpec⟩ := h
  refine ⟨cf, kf, fun n => ?_⟩
  obtain ⟨C, g, v, hClen, hCwf, hCvc, _, hg_len, hv_len, hEv⟩ := hSpec n
  let C' := hardwireTail n (g ++ v) C
  have hgv_len : (g ++ v).length = cg * (n + 1) ^ kg + cv * (n + 1) ^ kv := by
    simp [hg_len, hv_len]
  have hle : n ≤ C.varCount := by rw [hCvc]; omega
  refine ⟨C', Nat.le_trans (encode_hardwireTail_length_le (g ++ v) hle) hClen,
    hardwireTail_wellFormed hCwf, rfl, fun x hx => ?_⟩
  rw [evalPure_hardwireTail (g ++ v) C hx, ← List.append_assoc]
  cases hLx : L x
  · exact (hEv x hx).2 hLx g hg_len
  · exact (hEv x hx).1 hLx v hv_len

/-- **The Exact Input-Oblivious `P/poly` Ceiling (`J12c`, `100%` `[propext, Quot.sound]`):**
every purely input-oblivious class in the `J12` hierarchy (`ONP`, `OMA`, `OM`, `OM_OGTD`, `OMIN`,
`InCircuitO2P`) is unconditionally contained in `InPPoly`. -/
theorem om_subseteq_ppoly_ceiling (L : Word → Bool) :
    (InPolyONP L → InPPoly L) ∧
    (InPolyOMA L → InPPoly L) ∧
    (InPolyOM L → InPPoly L) ∧
    (InPolyOM_OGTD L → InPPoly L) ∧
    (InPolyOMIN L → InPPoly L) ∧
    (InCircuitO2P L → InPPoly L) :=
  ⟨inPolyONP_subseteq_inPPoly,
   inPolyOMA_subseteq_inPPoly,
   inPolyOM_subseteq_inPPoly,
   inPolyOM_OGTD_subseteq_inPPoly,
   inPolyOMIN_subseteq_inPPoly,
   inCircuitO2P_subseteq_inPPoly⟩

/-- **`J12c = BARRIER`: Exact Collapse-vs-Separation Dichotomy & Escape Hatches
(`100%` `[propext, Quot.sound]`):**
1. **Unconditional Ceiling Barrier:** No language outside `P/poly` can belong to ANY purely
   input-oblivious class (`ONP`, `OMA`, `OM`, `OM_OGTD`, `OMIN`, `InCircuitO2P`).
2. **Escape Hatch (i) — Non-Oblivious Verification & `MA/1 → NP/1` Derandomization (`F10`):**
   under `PolyTimePRGDerandomizesMA`, every `InPolyMA_Advice1` language derandomizes into
   `InPolyNP_Advice1` (bypassing the oblivious ceiling via 1-bit non-oblivious advice).
3. **Escape Hatch (ii) — Fixed-Polynomial `SIZE(n^k)` Separations Inside `OM` / `OMIN` Coupled
   with Karp–Lipton Contradiction:** proving `InPolyOM (singleKannanLang c k)` collapses `SAT`
   into `P/poly`, while `InPPoly SATCertificate.satWord` forces `OM \ SIZE(n^k)` for every `k`
   (alongside the constructive finite-window `OM` dichotomy `constructive_om_finite_window_dichotomy`). -/
theorem om_ppoly_ceiling_blocks_unconditional_superpoly :
    (∀ L : Word → Bool, ¬ InPPoly L →
      ¬ InPolyONP L ∧ ¬ InPolyOMA L ∧ ¬ InPolyOM L ∧
      ¬ InPolyOM_OGTD L ∧ ¬ InPolyOMIN L ∧ ¬ InCircuitO2P L) ∧
    (SanthanamMA1LowerBound.PolyTimePRGDerandomizesMA →
      ∀ L : Word → Bool, InPolyMA_Advice1 L → InPolyNP_Advice1 L) ∧
    (∀ c k : Nat, InPolyOM (KannanTheorem.singleKannanLang c k) → InPPoly SATCertificate.satWord) ∧
    (InPPoly SATCertificate.satWord →
      ∀ k : Nat, ∃ L : Word → Bool, InPolyOM L ∧ ¬ SanthanamMA1LowerBound.InFixedPolySize L k) := by
  refine ⟨fun L hnot => ⟨fun h => hnot (inPolyONP_subseteq_inPPoly h),
      fun h => hnot (inPolyOMA_subseteq_inPPoly h),
      fun h => hnot (inPolyOM_subseteq_inPPoly h),
      fun h => hnot (inPolyOM_OGTD_subseteq_inPPoly h),
      fun h => hnot (inPolyOMIN_subseteq_inPPoly h),
      fun h => hnot (inCircuitO2P_subseteq_inPPoly h)⟩,
    fun hPRG _ hMA => SanthanamMA1LowerBound.prg_derandomizes_ma_advice1_to_np_advice1 hPRG hMA,
    fun c k hOM =>
      ObliviousSymmetricKannan.singleKannanLang_inPPoly_implies_satWord_inPPoly (inPolyOM_subseteq_inPPoly hOM),
    fun h_sat k => ⟨KannanTheorem.kannanHardLang 1 (k + 1),
      kannanHardLang_inPolyOM_of_inPPoly_satWord 1 (k + 1) h_sat,
      kannanHardLang_not_inFixedPolySize k⟩⟩

/-- **Node `J12` Complete Synthesis (`J12a` + `J12b` + `J12c`):**
bundles the input-oblivious second-level PH lattice (`TR26-250` + `TR26-328`), the ultimate
Karp–Lipton collapse into `OM`, the `OM` vs. `NP` circuit dichotomy and `F10` `MA/1` bridge, and
the exact input-oblivious `P/poly` ceiling barrier. -/
theorem j12_ultimate_karp_lipton_om_synthesis :
    (∀ L : Word → Bool,
      (InPolyONP L → InPolyOM L) ∧
      (InPolyOM L → InPolyOMIN L) ∧
      (InPolyOM L → InPolyO2P L) ∧
      (InPolyOM L → InPolyS2P L) ∧
      (InPolyOM L → InPolyP_prOMA L) ∧
      (InPolyOM L → InPolyZPP_ONP L) ∧
      (InPolyO2P L ↔ InPolyONP_prONP L) ∧
      (InCircuitO2P L ↔ InCircuitONP_prONP L)) ∧
    (InPPoly SATCertificate.satWord →
      InPolyOM SATCertificate.satWord ∧
      (∀ c k : Nat, InPolyOM (KannanTheorem.kannanHardLang c k)) ∧
      (∀ L : Word → Bool, InCircuitSigma2 L → InPolyOM L) ∧
      (∀ L : Word → Bool, InCircuitPi2 L → InPolyOM L)) ∧
    (∀ k : Nat, ¬ InPPoly SATCertificate.satWord ∨
      (InPolyOM (KannanTheorem.kannanHardLang 1 (k + 1)) ∧
        ¬ SanthanamMA1LowerBound.InFixedPolySize (KannanTheorem.kannanHardLang 1 (k + 1)) k)) ∧
    (∀ k : Nat, ∃ L : Word → Bool, InPolyMA_Advice1 L ∧ ¬ SanthanamMA1LowerBound.InFixedPolySize L k) ∧
    (∀ L : Word → Bool,
      (InPolyONP L → InPPoly L) ∧
      (InPolyOMA L → InPPoly L) ∧
      (InPolyOM L → InPPoly L) ∧
      (InPolyOM_OGTD L → InPPoly L) ∧
      (InPolyOMIN L → InPPoly L) ∧
      (InCircuitO2P L → InPPoly L)) := by
  refine ⟨fun L => ?_, ultimate_karp_lipton_collapse_to_OM,
    om_vs_np_circuit_dichotomy,
    SanthanamMA1LowerBound.santhanam_ma_advice1_circuit_lower_bound,
    om_subseteq_ppoly_ceiling⟩
  have hLat := om_inclusion_lattice L
  exact ⟨hLat.1, hLat.2.2.2.2.2.1, hLat.2.2.2.2.2.2.1, hLat.2.2.2.2.2.2.2.1,
    hLat.2.2.2.2.2.2.2.2.1, hLat.2.2.2.2.2.2.2.2.2.1,
    hLat.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hLat.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end UltimateKarpLiptonBarrier

end PNP.UltimateKarpLiptonOM


