/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AllenderKouckyTC0CompositionCore

/-!
# Allender–Koucký `TC⁰` & `ACC⁰[m]` Lower-Bound Amplification (`n^{1+1/t} ⇒ TC⁰ ⊊ NC¹, ACC⁰[m] ⊊ NC¹`)

This module completes the formalization of Eric Allender & Michal Koucký's (*CCC 2008*, pp. 25–30;
*J. ACM* 57(3):Article 14, 2010) lower-bound amplification theorem for constant-depth
unbounded-fan-in threshold circuits (`TC⁰`) and modular circuits (`ACC⁰[m]`) atop
`PNP.AllenderKouckyTC0CompositionCore`:

1. **Complexity Classes, `ProjReduces` Closure, & 7-Bit `S_5` Block Extraction (`Section 1`):**
   - Defines `InTC0Wires` and `InACC0 m`, and proves zero-depth-increase downward closure under
     pure bit projections (`inTC0_of_projReduces`, `inTC0Wires_of_projReduces`,
     `inACC0_of_projReduces`), equating `InTC0 wordProblemS5Word ↔ InTC0 bfvpWord ↔
     (∀ L, InNC1 L → InTC0 L)` (and likewise for `InTC0Wires` and `InACC0 m`).
   - Compiles any single-bit `wordProblemS5Word` circuit on `7 * (m + 1)` bits into an exact 7-bit
     `encodePerm5 ∘ wordProblemS5` block circuit (`s5BlockMultiTC0`, `s5BlockMultiACC0`) in depth
     `≤ C.depth + 1` via 120-way group-inverse testing across `S_5` (`perm5OfFin`).
2. **Allender–Koucký `TC⁰` & `ACC⁰[m]` Amplification & Separation Corollaries (`Section 2`):**
   - Defines `InNearLinearTC0 t`, `InNearLinearTC0Wires t`, and `InNearLinearACC0 m t`
     (`size ≤ B * (n + 2) * natCeilRoot t (n + 2)`), together with equivalence to the root-free
     power bound `size^t ≤ (B' * (n + 2))^t * (n + 2)` (`nearLinear_size_iff_pow_bound`).
   - Proves horizontal height-peeling self-reducibility amplification for canonical `bfvpWord`
     (`peelBfvpTC0`, `peelBfvpACC0`, `bfvp_poly_to_near_linear_tc0`, `bfvp_poly_to_near_linear_acc0`)
     alongside `k`-level `m`-ary block-tree amplification for `wordProblemS5Word`
     (`s5_poly_to_near_linear_tc0`, `s5_poly_to_near_linear_acc0`).
   - Establishes `allender_koucky_poly_to_near_linear_tc0`,
     `allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1`, and `allender_koucky_acc0_amplification`:
     any depth-independent `n^{1 + 1/t}` lower bound (`t ≥ 1`) for `wordProblemS5Word` or
     `bfvpWord` directly separates `TC⁰` (and `ACC⁰[m]`) from `NC¹`.

## Attribution & Prior Art

Builds on Allender–Koucký (*CCC 2008* / *JACM* 2010) and Barrington (*JCSS* 1989), connecting
`PNP.AllenderKouckySelfReducibilityCore`, `PNP.AllenderKouckyTC0CompositionCore`,
`PNP.ThresholdAndNaturalProofsFrontier`, `PNP.Depth3TC0AndPRFFrontier`, and
`PNP.WilliamsACC0Bridge`. Related Lean 4 prior art on `TC⁰` circuits appears in
`cslib-community/cslib-frontier` (`Computability/Circuit/Boolean/TC0/*`).

All definitions and proofs in this module rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.AllenderKouckyTC0Amplification

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.SecondOrderBoundedArith (InNC1)
open PNP.AlogtimeAndBFVP (BitProj evalProjList evalProjList_length lookup_evalProjList ProjReduces
  treeBits treeBits_add_two treeBits_pos bfvpHeight bfvpHeight_treeBits evalTreeBits
  evalTreeBits_congr bfvpWord bfvpWord_in_nc1 nc1_reduces_to_bfvp)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons TC0GateOp TC0Circuit
  ltfWireSum tc0EvalGates tc0GateDepth tc0Depths InTC0)
open PNP.Depth3TC0AndPRFFrontier (tc0GateFanIn tc0WireCount gates_length_le_wireCount)
open PNP.WilliamsACC0Bridge (ACC0GateOp ACC0Circuit acc0EvalGates acc0GateDepth acc0Depths)
open PNP.AllenderKouckySelfReducibility

/-! ## Section 1: Complexity Classes, `ProjReduces` Closure, & 7-Bit `S_5` Block Extraction -/

/-- Wire-count variant of `TC⁰`: constant-depth threshold circuit families with polynomial wire
count `tc0WireCount (C n) ≤ A * (n + 2) ^ k` and polynomial weights. -/
def InTC0Wires (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (C : Nat → TC0Circuit),
    (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
    (∀ n, tc0WireCount (C n) ≤ A * (n + 2) ^ k) ∧
    (∀ n, (C n).maxAbsWeight ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Every `InTC0Wires` language lies in `InTC0` (`gates.length ≤ tc0WireCount`). -/
theorem inTC0Wires_implies_inTC0 {L : Word → Bool} (h : InTC0Wires L) : InTC0 L := by
  rcases h with ⟨d, A, k, C, hwf, hvc, hdep, hwc, hwt, hev⟩
  exact ⟨d, A, k, C, hwf, hvc, hdep,
    fun n => Nat.le_trans (gates_length_le_wireCount (C n)) (hwc n), hwt, hev⟩

/-- Non-uniform `ACC⁰[m]`: languages decided by constant-depth polynomial-size unbounded-fan-in
`AND`/`OR`/`NOT`/`MOD_m` circuit families (`ACC0Circuit m`). -/
def InACC0 (m : Nat) (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (C : Nat → ACC0Circuit m),
    (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Exact correspondence for `TC0Circuit.toMulti`. -/
theorem toMultiTC0_spec (C : TC0Circuit) (hC : C.WellFormed) :
    let M := TC0Circuit.toMulti C
    M.WellFormed ∧ M.varCount = C.varCount ∧ M.outputs.length = 1 ∧ M.depth = C.depth ∧
    M.size = C.gates.length ∧ M.wireCount = tc0WireCount C ∧ M.maxAbsWeight = C.maxAbsWeight ∧
    (∀ x : Word, M.eval x = [C.eval x]) :=
  ⟨⟨fun _ ho => (List.mem_singleton.mp ho) ▸ hC.1, hC.2⟩, rfl, rfl, rfl, rfl, rfl, rfl,
   fun _ => rfl⟩

/-- Exact correspondence for `TC0MultiCircuit.toSingle` when `outputs.length = 1`. -/
theorem TC0MultiCircuit.toSingle_spec (M : TC0MultiCircuit) (hM : M.WellFormed)
    (hout : M.outputs.length = 1) :
    M.toSingle.WellFormed ∧ M.toSingle.varCount = M.varCount ∧ M.toSingle.depth = M.depth ∧
    M.toSingle.gates.length = M.size ∧ tc0WireCount M.toSingle = M.wireCount ∧
    M.toSingle.maxAbsWeight = M.maxAbsWeight ∧
    (∀ x : Word, M.toSingle.eval x = lookup (M.eval x) 0) := by
  cases ho : M.outputs with
  | nil => simp [ho] at hout
  | cons o rest =>
      have hr : rest = [] := by simpa [ho] using hout
      subst hr
      refine ⟨⟨by dsimp only [TC0MultiCircuit.toSingle]; rw [ho]; exact hM.1 o (by simp [ho]),
        hM.2⟩, rfl, rfl, rfl, rfl, rfl, fun x => ?_⟩
      simp [TC0MultiCircuit.toSingle, TC0MultiCircuit.eval, TC0Circuit.eval, ho, lookup]

/-- Exact correspondence for `ACC0Circuit.toMulti`. -/
theorem toMultiACC0_spec {m : Nat} (C : ACC0Circuit m) (hC : C.WellFormed) :
    let M := ACC0Circuit.toMulti C
    M.WellFormed ∧ M.varCount = C.varCount ∧ M.outputs.length = 1 ∧ M.depth = C.depth ∧
    M.size = C.gates.length ∧ (∀ x : Word, M.eval x = [C.eval x]) :=
  ⟨⟨fun _ ho => (List.mem_singleton.mp ho) ▸ hC.1, hC.2⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩

/-- Exact correspondence for `ACC0MultiCircuit.toSingle` when `outputs.length = 1`. -/
theorem ACC0MultiCircuit.toSingle_spec {m : Nat} (M : ACC0MultiCircuit m) (hM : M.WellFormed)
    (hout : M.outputs.length = 1) :
    M.toSingle.WellFormed ∧ M.toSingle.varCount = M.varCount ∧ M.toSingle.depth = M.depth ∧
    M.toSingle.gates.length = M.size ∧
    (∀ x : Word, M.toSingle.eval x = lookup (M.eval x) 0) := by
  cases ho : M.outputs with
  | nil => simp [ho] at hout
  | cons o rest =>
      have hr : rest = [] := by simpa [ho] using hout
      subst hr
      refine ⟨⟨by dsimp only [ACC0MultiCircuit.toSingle]; rw [ho]; exact hM.1 o (by simp [ho]),
        hM.2⟩, rfl, rfl, rfl, fun x => ?_⟩
      simp [ACC0MultiCircuit.toSingle, ACC0MultiCircuit.eval, ACC0Circuit.eval, ho, lookup]

private theorem poly_comp_pow_bound (A₁ k₁ k₂ n : Nat) :
    (A₁ * (n + 2) ^ k₁ + 2) ^ k₂ ≤ (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by
  have hpos : 1 ≤ (n + 2) ^ k₁ := Nat.pow_pos (by omega)
  have hbase : A₁ * (n + 2) ^ k₁ + 2 ≤ (A₁ + 2) * (n + 2) ^ k₁ := by rw [Nat.add_mul]; omega
  calc
    (A₁ * (n + 2) ^ k₁ + 2) ^ k₂ ≤ ((A₁ + 2) * (n + 2) ^ k₁) ^ k₂ := Nat.pow_le_pow_left hbase k₂
    _ = (A₁ + 2) ^ k₂ * ((n + 2) ^ k₁) ^ k₂ := Nat.mul_pow _ _ k₂
    _ = (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by rw [← Nat.pow_mul]

private def negUnitTC0 : TC0MultiCircuit := ⟨1, [.input 0, .neg 0], [1]⟩

private theorem negUnitTC0_wf : negUnitTC0.WellFormed :=
  ⟨fun o ho => by rw [List.mem_singleton.mp ho]; decide,
   fun ⟨i, _⟩ => by match i with | 0 => rfl | 1 => rfl⟩

private def negUnitACC0 (m : Nat) : ACC0MultiCircuit m := ⟨1, [.input 0, .neg 0], [1]⟩

private theorem negUnitACC0_wf (m : Nat) : (negUnitACC0 m).WellFormed :=
  ⟨fun o ho => by rw [List.mem_singleton.mp ho]; dsimp only [negUnitACC0, List.length_cons, List.length_nil]; omega,
   fun ⟨i, _⟩ => by match i with | 0 => rfl | 1 => rfl⟩

private def projWireSrc (negWires : List Nat) : BitProj → WireSrc
  | .const b => .const b
  | .bit idx => .input idx
  | .negBit idx => .wire (negWires.getD idx 0)

private theorem projWireSrc_valid_of (n preLen : Nat) (negWires : List Nat)
    (hneg_len : negWires.length = n) (hneg_lt : ∀ o ∈ negWires, o < preLen)
    (p : BitProj) (hp : p.valid n = true) :
    (projWireSrc negWires p).valid n preLen ∧
    (match projWireSrc negWires p with | .wire w => w < preLen | _ => True) := by
  cases p with
  | const _ => exact ⟨trivial, trivial⟩
  | bit idx =>
      have hlt : idx < n := of_decide_eq_true hp
      exact ⟨hlt, trivial⟩
  | negBit idx =>
      have hlt_n : idx < n := of_decide_eq_true hp
      have hi : idx < negWires.length := by rw [hneg_len]; exact hlt_n
      have hlt : negWires.getD idx 0 < preLen := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hneg_lt _ (List.getElem_mem hi)
      exact ⟨hlt, hlt⟩

private def buildProjTC0 (n : Nat) (ps : List BitProj) (C : TC0Circuit) : TC0Circuit :=
  let nb := replicateLayerTC0 n [] negUnitTC0 (fun i _ => .input i)
  let inp (j : Nat) : WireSrc := projWireSrc nb.2 (ps.getD j (.const false))
  let res := appendTC0Subcircuit nb.1 (TC0Circuit.toMulti C) inp
  (TC0MultiCircuit.mk n res.1 res.2).toSingle

private theorem buildProjTC0_spec (n : Nat) (ps : List BitProj) (hps : ∀ p ∈ ps, p.valid n = true)
    (C : TC0Circuit) (hC_wf : C.WellFormed) (hC_vc : C.varCount = ps.length) :
    let B := buildProjTC0 n ps C
    B.WellFormed ∧ B.varCount = n ∧ B.depth ≤ C.depth ∧
    B.gates.length = 3 * n + ps.length + C.gates.length ∧
    tc0WireCount B ≤ 8 * n + 2 * ps.length + 2 * tc0WireCount C ∧
    B.maxAbsWeight = C.maxAbsWeight ∧
    (∀ x : Word, B.eval x = C.eval (evalProjList ps x)) := by
  have hnb := replicateLayerTC0_spec n n 0 [] negUnitTC0 (fun i _ => .input i)
    (fun idx => absurd idx.isLt (Nat.not_lt_zero _)) (fun _ h => by simp [tc0Depths] at h)
    negUnitTC0_wf (fun i hi _ _ => hi)
  let nb := replicateLayerTC0 n [] negUnitTC0 (fun i _ => .input i)
  have hcm := toMultiTC0_spec C hC_wf
  have hnb_out : nb.2.length = n := by
    have h1 : negUnitTC0.outputs.length = 1 := rfl
    have h := hnb.2.2.2.1; rw [h1, Nat.mul_one] at h; exact h
  have hnb_len : nb.1.length = 3 * n := by
    have h1 : negUnitTC0.varCount + negUnitTC0.gates.length = 3 := rfl
    have h := hnb.2.2.1; rw [h1, List.length_nil, Nat.zero_add, Nat.mul_comm] at h; exact h
  have hinp_both : ∀ j < (TC0Circuit.toMulti C).varCount,
      (projWireSrc nb.2 (ps.getD j (.const false))).valid n nb.1.length ∧
      (match projWireSrc nb.2 (ps.getD j (.const false)) with | .wire w => w < nb.1.length | _ => True) := by
    intro j hj; rw [hcm.2.1, hC_vc] at hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact projWireSrc_valid_of n nb.1.length nb.2 hnb_out hnb.1 _ (hps _ (List.getElem_mem hj))
  let inp (j : Nat) : WireSrc := projWireSrc nb.2 (ps.getD j (.const false))
  have hv := appendTC0Subcircuit_valid n nb.1 (TC0Circuit.toMulti C) inp
    hnb.2.1 hcm.1 (fun j hj => (hinp_both j hj).1)
  have hnb_d0 : ∀ u ∈ tc0Depths nb.1, u ≤ 0 := hnb.2.2.2.2.1
  have hds := appendTC0Subcircuit_depths nb.1.length 0 C.depth nb.1 (TC0Circuit.toMulti C) inp
    (Nat.le_refl _)
    (fun w hw => by
      have hdl : (tc0Depths nb.1).length = nb.1.length := tc0Depths_length nb.1
      have hw' : w < (tc0Depths nb.1).length := by rw [hdl]; exact hw
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw', Option.getD_some]
      exact Nat.le_trans (hnb_d0 _ (List.getElem_mem hw')) (Nat.zero_le _))
    (fun u hu => Nat.le_trans (hnb_d0 u hu) (Nat.zero_le _))
    (by rw [Nat.zero_add, hcm.2.2.2.1]) (fun j hj => (hinp_both j hj).2)
  have hb := appendTC0Subcircuit_bounds nb.1 (TC0Circuit.toMulti C) inp
  let res := appendTC0Subcircuit nb.1 (TC0Circuit.toMulti C) inp
  have hs := TC0MultiCircuit.toSingle_spec ⟨n, res.1, res.2⟩ ⟨hv.1, hv.2.1⟩
    (by rw [hv.2.2.2, hcm.2.2.1])
  refine ⟨hs.1, rfl, ?_, ?_, ?_, ?_, fun x => ?_⟩
  · change (tc0Depths res.1).foldl max 0 ≤ C.depth
    exact foldl_max_le_of_mem _ id 0 C.depth (Nat.zero_le _) fun u hu => hds.2 u hu
  · change res.1.length = 3 * n + ps.length + C.gates.length
    rw [hv.2.2.1, hnb_len, hcm.2.1, hC_vc]; rfl
  · have hnb_wc : (TC0MultiCircuit.mk 0 nb.1 []).wireCount ≤ 8 * n := by
      have hw := hnb.2.2.2.2.2.2.1
      have hc : 2 * negUnitTC0.varCount + 2 * negUnitTC0.wireCount = 8 := rfl
      have hz : (TC0MultiCircuit.mk 0 [] []).wireCount = 0 := rfl
      rw [hc, hz, Nat.zero_add, Nat.mul_comm] at hw; exact hw
    have hb2 := hb.2
    rw [hcm.2.1, hC_vc, hcm.2.2.2.2.2.1] at hb2
    change (TC0MultiCircuit.mk 0 res.1 res.2).wireCount ≤ _
    exact Nat.le_trans hb2 (by omega)
  · have hnb_wt : (TC0MultiCircuit.mk 0 nb.1 []).maxAbsWeight = 0 :=
      Nat.eq_zero_of_le_zero hnb.2.2.2.2.2.1
    change (TC0MultiCircuit.mk 0 res.1 res.2).maxAbsWeight = C.maxAbsWeight
    rw [hb.1, hnb_wt, Nat.zero_max]; rfl
  · have hev := appendTC0Subcircuit_eval nb.1 (TC0Circuit.toMulti C) inp hcm.1
      (fun j hj => (hinp_both j hj).2) x
    change (TC0MultiCircuit.mk n res.1 res.2).toSingle.eval x = C.eval (evalProjList ps x)
    rw [hs.2.2.2.2.2.2 x]
    dsimp only [TC0MultiCircuit.eval]
    rw [hev.2, hcm.2.2.2.2.2.2.2]
    dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some]
    congr 1
    have hnb_ev : ∀ idx < n,
        lookup (tc0EvalGates x nb.1 []) (nb.2.getD idx 0) = !(lookup x idx) := fun idx hidx => by
      have hmap : nb.2.map (lookup (tc0EvalGates x nb.1 [])) =
          ((List.range n).map fun i => [!(lookup x i)]).flatten := (hnb.2.2.2.2.2.2.2 x).2
      have hflat : ((List.range n).map fun i => [!(lookup x i)]).flatten =
          (List.range n).map fun i => !(lookup x i) := by
        suffices h : ∀ l : List Nat,
            (l.map fun i => [!(lookup x i)]).flatten = l.map fun i => !(lookup x i) from h _
        intro l; induction l with
        | nil => rfl
        | cons _ l ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
      rw [hflat] at hmap
      have hi2 : idx < nb.2.length := by rw [hnb_out]; exact hidx
      have hget := congrArg (fun l => l[idx]?) hmap
      rw [List.getElem?_map, List.getElem?_eq_getElem hi2, Option.map_some,
        List.getElem?_map, List.getElem?_range hidx, Option.map_some] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      exact Option.some.inj hget
    rw [hcm.2.1, hC_vc]
    apply List.ext_getElem?; intro j
    by_cases hj : j < ps.length
    · dsimp only [evalWireSrcWord, inp]
      rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hpv := hps _ (List.getElem_mem hj)
      have hlu := lookup_evalProjList ps x j
      dsimp only [lookup] at hlu
      rw [List.getElem?_eq_getElem (by rw [evalProjList_length]; exact hj)] at hlu ⊢
      simp only [Option.getD_some] at hlu
      rw [hlu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]; congr 1
      cases hps_eq : ps[j]'hj with
      | const _ | bit _ => rfl
      | negBit idx =>
          rw [hps_eq] at hpv
          exact hnb_ev idx (of_decide_eq_true hpv)
    · dsimp only [evalWireSrcWord]
      rw [List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by rw [evalProjList_length]; omega)]

/-- **Downward Closure of `InTC0` under Pure Bit Projections (`inTC0_of_projReduces`):** -/
theorem inTC0_of_projReduces {L₁ L₂ : Word → Bool}
    (hred : ProjReduces L₁ L₂) (hL₂ : InTC0 L₂) : InTC0 L₁ := by
  rcases hred with ⟨A₁, k₁, projs, hlenB, hvalP, hevP⟩
  rcases hL₂ with ⟨d, A₂, k₂, C₂, hwf₂, hvc₂, hdep₂, hsz₂, hwt₂, hev₂⟩
  let E := k₁ * k₂ + k₁ + 1
  refine ⟨d, A₂ * (A₁ + 2) ^ k₂ + A₁ + 3, E,
    fun n => buildProjTC0 n (projs n) (C₂ (projs n).length),
    fun n => (buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).1,
    fun n => (buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.1,
    fun n => Nat.le_trans (buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.2.1 (hdep₂ _),
    fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · rw [(buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.2.2.1]
    have hsz : (C₂ (projs n).length).gates.length ≤ A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by
      calc
        (C₂ (projs n).length).gates.length ≤ A₂ * ((projs n).length + 2) ^ k₂ := hsz₂ _
        _ ≤ A₂ * (A₁ * (n + 2) ^ k₁ + 2) ^ k₂ :=
            Nat.mul_le_mul_left A₂ (Nat.pow_le_pow_left (Nat.add_le_add_right (hlenB n) 2) k₂)
        _ ≤ A₂ * ((A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂)) :=
            Nat.mul_le_mul_left A₂ (poly_comp_pow_bound A₁ k₁ k₂ n)
        _ = A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := (Nat.mul_assoc _ _ _).symm
    have hp_le := hlenB n
    have hA1 := Nat.mul_le_mul_left (A₂ * (A₁ + 2) ^ k₂)
      (Nat.pow_le_pow_right (n := n + 2) (by omega) (show k₁ * k₂ ≤ E by omega))
    have hA2 := Nat.mul_le_mul_left A₁
      (Nat.pow_le_pow_right (n := n + 2) (by omega) (show k₁ ≤ E by omega))
    have hA3 := Nat.mul_le_mul_left 3 (Nat.le_trans (show n ≤ (n + 2) ^ 1 by rw [Nat.pow_one]; omega)
      (Nat.pow_le_pow_right (n := n + 2) (by omega) (show 1 ≤ E by omega)))
    have hsum : (A₂ * (A₁ + 2) ^ k₂ + A₁ + 3) * (n + 2) ^ E =
        A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ E + A₁ * (n + 2) ^ E + 3 * (n + 2) ^ E := by
      rw [Nat.add_mul, Nat.add_mul]
    omega
  · rw [(buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.2.2.2.2.1]
    have hwt : (C₂ (projs n).length).maxAbsWeight ≤ A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by
      calc
        (C₂ (projs n).length).maxAbsWeight ≤ A₂ * ((projs n).length + 2) ^ k₂ := hwt₂ _
        _ ≤ A₂ * (A₁ * (n + 2) ^ k₁ + 2) ^ k₂ :=
            Nat.mul_le_mul_left A₂ (Nat.pow_le_pow_left (Nat.add_le_add_right (hlenB n) 2) k₂)
        _ ≤ A₂ * ((A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂)) :=
            Nat.mul_le_mul_left A₂ (poly_comp_pow_bound A₁ k₁ k₂ n)
        _ = A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := (Nat.mul_assoc _ _ _).symm
    exact Nat.le_trans hwt (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (show k₁ * k₂ ≤ E by omega)))
  · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    rw [(buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.2.2.2.2.2 x,
      hev₂ _ _ ((mem_wordsOfLen_iff _ _).mpr (evalProjList_length (projs n) x)), ← hxlen, hevP x]

/-- **Downward Closure of `InTC0Wires` under Pure Bit Projections (`inTC0Wires_of_projReduces`):** -/
theorem inTC0Wires_of_projReduces {L₁ L₂ : Word → Bool}
    (hred : ProjReduces L₁ L₂) (hL₂ : InTC0Wires L₂) : InTC0Wires L₁ := by
  rcases hred with ⟨A₁, k₁, projs, hlenB, hvalP, hevP⟩
  rcases hL₂ with ⟨d, A₂, k₂, C₂, hwf₂, hvc₂, hdep₂, hwc₂, hwt₂, hev₂⟩
  let E := k₁ * k₂ + k₁ + 1
  refine ⟨d, 2 * A₂ * (A₁ + 2) ^ k₂ + 2 * A₁ + 8, E,
    fun n => buildProjTC0 n (projs n) (C₂ (projs n).length),
    fun n => (buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).1,
    fun n => (buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.1,
    fun n => Nat.le_trans (buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.2.1 (hdep₂ _),
    fun n => ?_, fun n => ?_, fun n x hx => ?_⟩
  · dsimp only
    have hwc_le := (buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.2.2.2.1
    have hwc : tc0WireCount (C₂ (projs n).length) ≤ A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by
      calc
        tc0WireCount (C₂ (projs n).length) ≤ A₂ * ((projs n).length + 2) ^ k₂ := hwc₂ _
        _ ≤ A₂ * (A₁ * (n + 2) ^ k₁ + 2) ^ k₂ :=
            Nat.mul_le_mul_left A₂ (Nat.pow_le_pow_left (Nat.add_le_add_right (hlenB n) 2) k₂)
        _ ≤ A₂ * ((A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂)) :=
            Nat.mul_le_mul_left A₂ (poly_comp_pow_bound A₁ k₁ k₂ n)
        _ = A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := (Nat.mul_assoc _ _ _).symm
    have hp_le : 2 * (projs n).length ≤ 2 * A₁ * (n + 2) ^ k₁ := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (hlenB n)
    have hA1 := Nat.mul_le_mul_left (2 * A₂ * (A₁ + 2) ^ k₂)
      (Nat.pow_le_pow_right (n := n + 2) (by omega) (show k₁ * k₂ ≤ E by omega))
    have hA2 := Nat.mul_le_mul_left (2 * A₁)
      (Nat.pow_le_pow_right (n := n + 2) (by omega) (show k₁ ≤ E by omega))
    have hA3 := Nat.mul_le_mul_left 8 (Nat.le_trans (show n ≤ (n + 2) ^ 1 by rw [Nat.pow_one]; omega)
      (Nat.pow_le_pow_right (n := n + 2) (by omega) (show 1 ≤ E by omega)))
    have hsum : (2 * A₂ * (A₁ + 2) ^ k₂ + 2 * A₁ + 8) * (n + 2) ^ E =
        2 * A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ E + 2 * A₁ * (n + 2) ^ E + 8 * (n + 2) ^ E := by
      rw [Nat.add_mul, Nat.add_mul]
    have h2wc : 2 * tc0WireCount (C₂ (projs n).length) ≤
        2 * A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by
      have := Nat.mul_le_mul_left 2 hwc; rwa [← Nat.mul_assoc, ← Nat.mul_assoc] at this
    omega
  · rw [(buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.2.2.2.2.1]
    have hwt : (C₂ (projs n).length).maxAbsWeight ≤ A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by
      calc
        (C₂ (projs n).length).maxAbsWeight ≤ A₂ * ((projs n).length + 2) ^ k₂ := hwt₂ _
        _ ≤ A₂ * (A₁ * (n + 2) ^ k₁ + 2) ^ k₂ :=
            Nat.mul_le_mul_left A₂ (Nat.pow_le_pow_left (Nat.add_le_add_right (hlenB n) 2) k₂)
        _ ≤ A₂ * ((A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂)) :=
            Nat.mul_le_mul_left A₂ (poly_comp_pow_bound A₁ k₁ k₂ n)
        _ = A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := (Nat.mul_assoc _ _ _).symm
    have hmul_le : A₂ * (A₁ + 2) ^ k₂ ≤ 2 * A₂ * (A₁ + 2) ^ k₂ + 2 * A₁ + 8 := by
      rw [Nat.mul_assoc 2 A₂]; omega
    exact Nat.le_trans hwt (Nat.mul_le_mul hmul_le
      (Nat.pow_le_pow_right (by omega) (show k₁ * k₂ ≤ E by omega)))
  · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    rw [(buildProjTC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.2.2.2.2.2 x,
      hev₂ _ _ ((mem_wordsOfLen_iff _ _).mpr (evalProjList_length (projs n) x)), ← hxlen, hevP x]

private def buildProjACC0 {m : Nat} (n : Nat) (ps : List BitProj) (C : ACC0Circuit m) : ACC0Circuit m :=
  let nb := replicateLayerACC0 n [] (negUnitACC0 m) (fun i _ => .input i)
  let inp (j : Nat) : WireSrc := projWireSrc nb.2 (ps.getD j (.const false))
  let res := appendACC0Subcircuit nb.1 (ACC0Circuit.toMulti C) inp
  (ACC0MultiCircuit.mk n res.1 res.2).toSingle

private theorem buildProjACC0_spec {m : Nat} (n : Nat) (ps : List BitProj)
    (hps : ∀ p ∈ ps, p.valid n = true) (C : ACC0Circuit m) (hC_wf : C.WellFormed)
    (hC_vc : C.varCount = ps.length) :
    let B := buildProjACC0 n ps C
    B.WellFormed ∧ B.varCount = n ∧ B.depth ≤ C.depth ∧
    B.gates.length = 3 * n + ps.length + C.gates.length ∧
    (∀ x : Word, B.eval x = C.eval (evalProjList ps x)) := by
  have hnb := replicateLayerACC0_spec n n 0 [] (negUnitACC0 m) (fun i _ => .input i)
    (fun idx => absurd idx.isLt (Nat.not_lt_zero _)) (fun _ h => by simp [acc0Depths] at h)
    (negUnitACC0_wf m) (fun i hi _ _ => hi)
  let nb := replicateLayerACC0 n [] (negUnitACC0 m) (fun i _ => .input i)
  have hcm := toMultiACC0_spec C hC_wf
  have hnb_out : nb.2.length = n := by
    have h1 : (negUnitACC0 m).outputs.length = 1 := rfl
    have h := hnb.2.2.2.1; rw [h1, Nat.mul_one] at h; exact h
  have hnb_len : nb.1.length = 3 * n := by
    have h1 : (negUnitACC0 m).varCount + (negUnitACC0 m).gates.length = 3 := rfl
    have h := hnb.2.2.1; rw [h1, List.length_nil, Nat.zero_add, Nat.mul_comm] at h; exact h
  have hinp_both : ∀ j < (ACC0Circuit.toMulti C).varCount,
      (projWireSrc nb.2 (ps.getD j (.const false))).valid n nb.1.length ∧
      (match projWireSrc nb.2 (ps.getD j (.const false)) with | .wire w => w < nb.1.length | _ => True) := by
    intro j hj; rw [hcm.2.1, hC_vc] at hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact projWireSrc_valid_of n nb.1.length nb.2 hnb_out hnb.1 _ (hps _ (List.getElem_mem hj))
  let inp (j : Nat) : WireSrc := projWireSrc nb.2 (ps.getD j (.const false))
  have hv := appendACC0Subcircuit_valid n nb.1 (ACC0Circuit.toMulti C) inp
    hnb.2.1 hcm.1 (fun j hj => (hinp_both j hj).1)
  have hnb_d0 : ∀ u ∈ acc0Depths nb.1, u ≤ 0 := hnb.2.2.2.2.1
  have hds := appendACC0Subcircuit_depths nb.1.length 0 C.depth nb.1 (ACC0Circuit.toMulti C) inp
    (Nat.le_refl _)
    (fun w hw => by
      have hdl : (acc0Depths nb.1).length = nb.1.length := acc0Depths_length nb.1
      have hw' : w < (acc0Depths nb.1).length := by rw [hdl]; exact hw
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw', Option.getD_some]
      exact Nat.le_trans (hnb_d0 _ (List.getElem_mem hw')) (Nat.zero_le _))
    (fun u hu => Nat.le_trans (hnb_d0 u hu) (Nat.zero_le _))
    (by rw [Nat.zero_add, hcm.2.2.2.1]) (fun j hj => (hinp_both j hj).2)
  let res := appendACC0Subcircuit nb.1 (ACC0Circuit.toMulti C) inp
  have hs := ACC0MultiCircuit.toSingle_spec (m := m) ⟨n, res.1, res.2⟩ ⟨hv.1, hv.2.1⟩
    (by rw [hv.2.2.2, hcm.2.2.1])
  refine ⟨hs.1, rfl, ?_, ?_, fun x => ?_⟩
  · change (acc0Depths res.1).foldl max 0 ≤ C.depth
    exact foldl_max_le_of_mem _ id 0 C.depth (Nat.zero_le _) fun u hu => hds.2 u hu
  · change res.1.length = 3 * n + ps.length + C.gates.length
    rw [hv.2.2.1, hnb_len, hcm.2.1, hC_vc]; rfl
  · have hev := appendACC0Subcircuit_eval nb.1 (ACC0Circuit.toMulti C) inp hcm.1
      (fun j hj => (hinp_both j hj).2) x
    change (ACC0MultiCircuit.mk n res.1 res.2).toSingle.eval x = C.eval (evalProjList ps x)
    rw [hs.2.2.2.2 x]
    dsimp only [ACC0MultiCircuit.eval]
    rw [hev.2, hcm.2.2.2.2.2]
    dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some]
    congr 1
    have hnb_ev : ∀ idx < n,
        lookup (acc0EvalGates m x nb.1 []) (nb.2.getD idx 0) = !(lookup x idx) := fun idx hidx => by
      have hmap : nb.2.map (lookup (acc0EvalGates m x nb.1 [])) =
          ((List.range n).map fun i => [!(lookup x i)]).flatten := (hnb.2.2.2.2.2 x).2
      have hflat : ((List.range n).map fun i => [!(lookup x i)]).flatten =
          (List.range n).map fun i => !(lookup x i) := by
        suffices h : ∀ l : List Nat,
            (l.map fun i => [!(lookup x i)]).flatten = l.map fun i => !(lookup x i) from h _
        intro l; induction l with
        | nil => rfl
        | cons _ l ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
      rw [hflat] at hmap
      have hi2 : idx < nb.2.length := by rw [hnb_out]; exact hidx
      have hget := congrArg (fun l => l[idx]?) hmap
      rw [List.getElem?_map, List.getElem?_eq_getElem hi2, Option.map_some,
        List.getElem?_map, List.getElem?_range hidx, Option.map_some] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
      exact Option.some.inj hget
    rw [hcm.2.1, hC_vc]
    apply List.ext_getElem?; intro j
    by_cases hj : j < ps.length
    · dsimp only [evalWireSrcWord, inp]
      rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
      have hpv := hps _ (List.getElem_mem hj)
      have hlu := lookup_evalProjList ps x j
      dsimp only [lookup] at hlu
      rw [List.getElem?_eq_getElem (by rw [evalProjList_length]; exact hj)] at hlu ⊢
      simp only [Option.getD_some] at hlu
      rw [hlu, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]; congr 1
      cases hps_eq : ps[j]'hj with
      | const _ | bit _ => rfl
      | negBit idx =>
          rw [hps_eq] at hpv
          exact hnb_ev idx (of_decide_eq_true hpv)
    · dsimp only [evalWireSrcWord]
      rw [List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by rw [evalProjList_length]; omega)]

/-- **Downward Closure of `InACC0 m` under Pure Bit Projections (`inACC0_of_projReduces`):** -/
theorem inACC0_of_projReduces {m : Nat} {L₁ L₂ : Word → Bool}
    (hred : ProjReduces L₁ L₂) (hL₂ : InACC0 m L₂) : InACC0 m L₁ := by
  rcases hred with ⟨A₁, k₁, projs, hlenB, hvalP, hevP⟩
  rcases hL₂ with ⟨d, A₂, k₂, C₂, hwf₂, hvc₂, hdep₂, hsz₂, hev₂⟩
  let E := k₁ * k₂ + k₁ + 1
  refine ⟨d, A₂ * (A₁ + 2) ^ k₂ + A₁ + 3, E,
    fun n => buildProjACC0 n (projs n) (C₂ (projs n).length),
    fun n => (buildProjACC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).1,
    fun n => (buildProjACC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.1,
    fun n => Nat.le_trans (buildProjACC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.2.1 (hdep₂ _),
    fun n => ?_, fun n x hx => ?_⟩
  · rw [(buildProjACC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.2.2.1]
    have hsz : (C₂ (projs n).length).gates.length ≤ A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by
      calc
        (C₂ (projs n).length).gates.length ≤ A₂ * ((projs n).length + 2) ^ k₂ := hsz₂ _
        _ ≤ A₂ * (A₁ * (n + 2) ^ k₁ + 2) ^ k₂ :=
            Nat.mul_le_mul_left A₂ (Nat.pow_le_pow_left (Nat.add_le_add_right (hlenB n) 2) k₂)
        _ ≤ A₂ * ((A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂)) :=
            Nat.mul_le_mul_left A₂ (poly_comp_pow_bound A₁ k₁ k₂ n)
        _ = A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := (Nat.mul_assoc _ _ _).symm
    have hp_le := hlenB n
    have hA1 := Nat.mul_le_mul_left (A₂ * (A₁ + 2) ^ k₂)
      (Nat.pow_le_pow_right (n := n + 2) (by omega) (show k₁ * k₂ ≤ E by omega))
    have hA2 := Nat.mul_le_mul_left A₁
      (Nat.pow_le_pow_right (n := n + 2) (by omega) (show k₁ ≤ E by omega))
    have hA3 := Nat.mul_le_mul_left 3 (Nat.le_trans (show n ≤ (n + 2) ^ 1 by rw [Nat.pow_one]; omega)
      (Nat.pow_le_pow_right (n := n + 2) (by omega) (show 1 ≤ E by omega)))
    have hsum : (A₂ * (A₁ + 2) ^ k₂ + A₁ + 3) * (n + 2) ^ E =
        A₂ * (A₁ + 2) ^ k₂ * (n + 2) ^ E + A₁ * (n + 2) ^ E + 3 * (n + 2) ^ E := by
      rw [Nat.add_mul, Nat.add_mul]
    omega
  · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    rw [(buildProjACC0_spec n (projs n) (hvalP n) _ (hwf₂ _) (hvc₂ _)).2.2.2.2 x,
      hev₂ _ _ ((mem_wordsOfLen_iff _ _).mpr (evalProjList_length (projs n) x)), ← hxlen, hevP x]

/-- Exact collapse equivalence `InTC0 wordProblemS5Word ↔ InTC0 bfvpWord ↔ (∀ L, InNC1 L → InTC0 L)`. -/
theorem inTC0_s5_iff_bfvp_iff_nc1_sub_tc0 :
    (InTC0 wordProblemS5Word ↔ InTC0 bfvpWord) ∧
    (InTC0 wordProblemS5Word ↔ ∀ L, InNC1 L → InTC0 L) ∧
    (InTC0 bfvpWord ↔ ∀ L, InNC1 L → InTC0 L) :=
  ⟨⟨inTC0_of_projReduces s5_equiv_bfvp_proj_nc1.2.1,
    inTC0_of_projReduces s5_equiv_bfvp_proj_nc1.1⟩,
   ⟨fun h _ hL => inTC0_of_projReduces (nc1_reduces_to_wordProblemS5 hL) h,
    fun h => h _ wordProblemS5_in_nc1⟩,
   ⟨fun h _ hL => inTC0_of_projReduces (nc1_reduces_to_bfvp hL) h,
    fun h => h _ bfvpWord_in_nc1⟩⟩

/-- Exact wire-count collapse equivalence `InTC0Wires wordProblemS5Word ↔ InTC0Wires bfvpWord ↔
(∀ L, InNC1 L → InTC0Wires L)`. -/
theorem inTC0Wires_s5_iff_bfvp_iff_nc1_sub_tc0Wires :
    (InTC0Wires wordProblemS5Word ↔ InTC0Wires bfvpWord) ∧
    (InTC0Wires wordProblemS5Word ↔ ∀ L, InNC1 L → InTC0Wires L) ∧
    (InTC0Wires bfvpWord ↔ ∀ L, InNC1 L → InTC0Wires L) :=
  ⟨⟨inTC0Wires_of_projReduces s5_equiv_bfvp_proj_nc1.2.1,
    inTC0Wires_of_projReduces s5_equiv_bfvp_proj_nc1.1⟩,
   ⟨fun h _ hL => inTC0Wires_of_projReduces (nc1_reduces_to_wordProblemS5 hL) h,
    fun h => h _ wordProblemS5_in_nc1⟩,
   ⟨fun h _ hL => inTC0Wires_of_projReduces (nc1_reduces_to_bfvp hL) h,
    fun h => h _ bfvpWord_in_nc1⟩⟩

/-- Exact collapse equivalence `InACC0 m wordProblemS5Word ↔ InACC0 m bfvpWord ↔
(∀ L, InNC1 L → InACC0 m L)`. -/
theorem inACC0_s5_iff_bfvp_iff_nc1_sub_acc0 (m : Nat) :
    (InACC0 m wordProblemS5Word ↔ InACC0 m bfvpWord) ∧
    (InACC0 m wordProblemS5Word ↔ ∀ L, InNC1 L → InACC0 m L) ∧
    (InACC0 m bfvpWord ↔ ∀ L, InNC1 L → InACC0 m L) :=
  ⟨⟨inACC0_of_projReduces s5_equiv_bfvp_proj_nc1.2.1,
    inACC0_of_projReduces s5_equiv_bfvp_proj_nc1.1⟩,
   ⟨fun h _ hL => inACC0_of_projReduces (nc1_reduces_to_wordProblemS5 hL) h,
    fun h => h _ wordProblemS5_in_nc1⟩,
   ⟨fun h _ hL => inACC0_of_projReduces (nc1_reduces_to_bfvp hL) h,
    fun h => h _ bfvpWord_in_nc1⟩⟩

/-! ### 1.1: Uniform `k`-Input Disjunction Circuits & 7-Bit `S_5` Block Extraction -/

/-- Unbounded-fan-in disjunction gate in `TC0GateOp` via unit-weight threshold `1`. -/
def tc0OrGate (srcs : List Nat) : TC0GateOp :=
  .ltf srcs (List.replicate srcs.length 1) 1

private theorem ltfWireSum_ones (prev : List Bool) :
    ∀ srcs : List Nat,
      ltfWireSum prev srcs (List.replicate srcs.length 1) =
        ((srcs.filter (lookup prev)).length : Int)
  | [] => rfl
  | s :: srcs => by
      dsimp only [ltfWireSum]
      rw [List.length_cons, List.replicate_succ, List.zip_cons_cons, intSum_cons]
      have ih := ltfWireSum_ones prev srcs
      dsimp only [ltfWireSum] at ih
      rw [ih, List.filter_cons]
      cases lookup prev s <;> simp [Int.add_comm]

private theorem filter_length_pos_iff_any (p : Nat → Bool) :
    ∀ srcs : List Nat, (1 ≤ (srcs.filter p).length) ↔ (srcs.any p = true)
  | [] => by simp
  | s :: srcs => by
      rw [List.filter_cons, List.any_cons]
      cases p s
      · simp [filter_length_pos_iff_any p srcs]
      · simp

/-- Exact Boolean disjunction semantics of `tc0OrGate`. -/
theorem tc0OrGate_eval (x : Word) (prev : List Bool) (srcs : List Nat) :
    (tc0OrGate srcs).eval x prev = srcs.any (lookup prev) := by
  dsimp only [tc0OrGate, TC0GateOp.eval]
  rw [ltfWireSum_ones]
  have h1 : ((1 : Int) ≤ ((srcs.filter (lookup prev)).length : Int)) ↔
      (1 ≤ (srcs.filter (lookup prev)).length) := by omega
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, h1, filter_length_pos_iff_any]

/-- Uniform `k`-input, 1-output disjunction `TC0MultiCircuit` (`depth ≤ 1`, `size = k + 1`). -/
def orKTC0 (k : Nat) : TC0MultiCircuit :=
  ⟨k, (List.range k).map TC0GateOp.input ++ [tc0OrGate (List.range k)], [k]⟩

private theorem orKTC0_spec (k : Nat) :
    (orKTC0 k).WellFormed ∧ (orKTC0 k).varCount = k ∧ (orKTC0 k).outputs.length = 1 ∧
    (orKTC0 k).depth ≤ 1 ∧ (orKTC0 k).size = k + 1 ∧
    (orKTC0 k).maxAbsWeight ≤ 1 ∧ (orKTC0 k).wireCount ≤ 2 * k + 1 ∧
    (∀ w : Word, (orKTC0 k).eval w = [(List.range k).any (lookup w)]) := by
  have hlen : (orKTC0 k).gates.length = k + 1 := by simp [orKTC0]
  have hin_ev : ∀ (w : Word) (r : Nat),
      tc0EvalGates w ((List.range r).map TC0GateOp.input) [] = (List.range r).map (lookup w) := by
    intro w r; induction r with
    | zero => rfl
    | succ r ih =>
        dsimp only [tc0EvalGates] at ih ⊢
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.foldl_append, ih, List.map_append]; rfl
  have hin_ds : ∀ r : Nat,
      ((List.range r).map TC0GateOp.input).foldl (fun ds g => ds ++ [tc0GateDepth ds g]) [] =
        List.replicate r 0 := by
    intro r; induction r with
    | zero => rfl
    | succ r ih =>
        have hrep : List.replicate (r + 1) 0 = List.replicate r 0 ++ [0] := by
          rw [List.replicate_add]; rfl
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
          ih, hrep]; rfl
  refine ⟨⟨fun o ho => by rw [List.mem_singleton.mp ho, hlen]; omega, fun ⟨i, hi⟩ => ?_⟩,
    rfl, rfl, ?_, hlen, ?_, ?_, fun w => ?_⟩
  · let allG := (List.range k).map TC0GateOp.input ++ [tc0OrGate (List.range k)]
    have hi' : i < allG.length := hi
    change (allG[i]'hi').valid k i = true
    by_cases hlt : i < k
    · have hg : allG[i]'hi' = TC0GateOp.input i := by
        dsimp only [allG]; rw [List.getElem_append_left (by simp; exact hlt)]; simp
      rw [hg]; exact decide_eq_true hlt
    · have hieq : i = k := by rw [hlen] at hi; omega
      subst hieq
      have hg : allG[i]'hi' = tc0OrGate (List.range i) := by
        dsimp only [allG]; rw [List.getElem_append_right (by simp)]; simp
      rw [hg]; simp [tc0OrGate, TC0GateOp.valid]
  · dsimp only [orKTC0, TC0MultiCircuit.depth, tc0Depths]
    rw [List.foldl_append, hin_ds k, List.foldl_cons, List.foldl_nil]
    apply foldl_max_le_of_mem _ id 0 1 (Nat.zero_le 1)
    intro d hd; dsimp only [id]
    rcases List.mem_append.mp hd with hm | hm
    · rw [List.eq_of_mem_replicate hm]; omega
    · rw [List.mem_singleton.mp hm]
      dsimp only [tc0OrGate, tc0GateDepth]
      have hf0 : (List.range k).foldl (fun acc s => max acc ((List.replicate k 0).getD s 0)) 0 ≤ 0 := by
        apply foldl_max_le_of_mem _ _ 0 0 (Nat.le_refl 0)
        intro s hs
        have hs' : s < k := List.mem_range.mp hs
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp only [hs', ↓reduceIte, Option.getD_some, Nat.le_refl]
      omega
  · dsimp only [orKTC0, TC0MultiCircuit.maxAbsWeight]
    rw [List.foldl_append]
    have hin_wt : ∀ r : Nat,
        (TC0MultiCircuit.mk 0 ((List.range r).map TC0GateOp.input) []).maxAbsWeight = 0 := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
          dsimp only [TC0MultiCircuit.maxAbsWeight] at ih ⊢
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append, ih]
          rfl
    have hwk := hin_wt k; dsimp only [TC0MultiCircuit.maxAbsWeight] at hwk
    rw [hwk, List.foldl_cons, List.foldl_nil]
    dsimp only [tc0OrGate, Nat.zero_max]
    apply foldl_max_le_of_mem _ _ 0 1 (Nat.zero_le 1)
    intro w hw; rw [List.eq_of_mem_replicate hw]; decide
  · dsimp only [orKTC0, TC0MultiCircuit.wireCount]
    rw [List.foldl_append]
    have hin_wc : ∀ r : Nat,
        ((List.range r).map TC0GateOp.input).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 = r := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append, ih]
          rfl
    rw [hin_wc k, List.foldl_cons, List.foldl_nil]
    simp [tc0OrGate, tc0GateFanIn]; omega
  · dsimp only [orKTC0, TC0MultiCircuit.eval]
    have hevk := hin_ev w k; dsimp only [tc0EvalGates] at hevk ⊢
    rw [List.foldl_append, hevk]
    change [lookup (((List.range k).map (lookup w)) ++
      [(tc0OrGate (List.range k)).eval w ((List.range k).map (lookup w))]) k] = _
    dsimp only [lookup]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some, tc0OrGate_eval]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    exact ⟨fun ⟨s, hs, hlu⟩ => by
        dsimp only [lookup] at hlu
        rw [List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.getD_some] at hlu
        exact ⟨s, hs, hlu⟩,
      fun ⟨s, hs, hlu⟩ => ⟨s, hs, by
        dsimp only [lookup]
        rw [List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.getD_some]; exact hlu⟩⟩

/-- Uniform `k`-input, 1-output disjunction `ACC0MultiCircuit m` (`depth ≤ 1`, `size = k + 1`). -/
def orKACC0 (m k : Nat) : ACC0MultiCircuit m :=
  ⟨k, (List.range k).map ACC0GateOp.input ++ [ACC0GateOp.orGate (List.range k)], [k]⟩

private theorem orKACC0_spec (m k : Nat) :
    (orKACC0 m k).WellFormed ∧ (orKACC0 m k).varCount = k ∧ (orKACC0 m k).outputs.length = 1 ∧
    (orKACC0 m k).depth ≤ 1 ∧ (orKACC0 m k).size = k + 1 ∧
    (∀ w : Word, (orKACC0 m k).eval w = [(List.range k).any (lookup w)]) := by
  have hlen : (orKACC0 m k).gates.length = k + 1 := by simp [orKACC0]
  have hin_ev : ∀ (w : Word) (r : Nat),
      acc0EvalGates m w ((List.range r).map ACC0GateOp.input) [] = (List.range r).map (lookup w) := by
    intro w r; induction r with
    | zero => rfl
    | succ r ih =>
        dsimp only [acc0EvalGates] at ih ⊢
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.foldl_append, ih, List.map_append]; rfl
  have hin_ds : ∀ r : Nat,
      ((List.range r).map ACC0GateOp.input).foldl (fun ds g => ds ++ [acc0GateDepth ds g]) [] =
        List.replicate r 0 := by
    intro r; induction r with
    | zero => rfl
    | succ r ih =>
        have hrep : List.replicate (r + 1) 0 = List.replicate r 0 ++ [0] := by
          rw [List.replicate_add]; rfl
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
          ih, hrep]; rfl
  refine ⟨⟨fun o ho => by rw [List.mem_singleton.mp ho, hlen]; omega, fun ⟨i, hi⟩ => ?_⟩,
    rfl, rfl, ?_, hlen, fun w => ?_⟩
  · let allG := (List.range k).map ACC0GateOp.input ++ [ACC0GateOp.orGate (List.range k)]
    have hi' : i < allG.length := hi
    change (allG[i]'hi').valid k i = true
    by_cases hlt : i < k
    · have hg : allG[i]'hi' = ACC0GateOp.input i := by
        dsimp only [allG]; rw [List.getElem_append_left (by simp; exact hlt)]; simp
      rw [hg]; exact decide_eq_true hlt
    · have hieq : i = k := by rw [hlen] at hi; omega
      subst hieq
      have hg : allG[i]'hi' = ACC0GateOp.orGate (List.range i) := by
        dsimp only [allG]; rw [List.getElem_append_right (by simp)]; simp
      rw [hg]; simp [ACC0GateOp.valid]
  · dsimp only [orKACC0, ACC0MultiCircuit.depth, acc0Depths]
    rw [List.foldl_append, hin_ds k, List.foldl_cons, List.foldl_nil]
    apply foldl_max_le_of_mem _ id 0 1 (Nat.zero_le 1)
    intro d hd; dsimp only [id]
    rcases List.mem_append.mp hd with hm | hm
    · rw [List.eq_of_mem_replicate hm]; omega
    · rw [List.mem_singleton.mp hm]
      dsimp only [acc0GateDepth]
      have hf0 : (List.range k).foldl (fun acc s => max acc ((List.replicate k 0).getD s 0)) 0 ≤ 0 := by
        apply foldl_max_le_of_mem _ _ 0 0 (Nat.le_refl 0)
        intro s hs
        have hs' : s < k := List.mem_range.mp hs
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        simp only [hs', ↓reduceIte, Option.getD_some, Nat.le_refl]
      omega
  · dsimp only [orKACC0, ACC0MultiCircuit.eval]
    have hevk := hin_ev w k; dsimp only [acc0EvalGates] at hevk ⊢
    rw [List.foldl_append, hevk]
    change [lookup (((List.range k).map (lookup w)) ++
      [(ACC0GateOp.orGate (List.range k)).eval m w ((List.range k).map (lookup w))]) k] = _
    dsimp only [lookup]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.sub_self,
      List.getElem?_cons_zero, Option.getD_some]
    dsimp only [ACC0GateOp.eval]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range]
    exact ⟨fun ⟨s, hs, hlu⟩ => by
        dsimp only [lookup] at hlu
        rw [List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.getD_some] at hlu
        exact ⟨s, hs, hlu⟩,
      fun ⟨s, hs, hlu⟩ => ⟨s, hs, by
        dsimp only [lookup]
        rw [List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.getD_some]; exact hlu⟩⟩

private theorem range7_any_encodePerm5 (g : Perm5) :
    (List.range 7).any (lookup (encodePerm5 g)) = decide (g ≠ Perm5.id) := by
  rw [← encodePerm5_any_iff_ne_id g]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, id_eq]
  exact ⟨fun ⟨i, hi, hlu⟩ => by
      dsimp only [lookup] at hlu
      have hi' : i < (encodePerm5 g).length := by rw [encodePerm5_length]; exact hi
      rw [List.getElem?_eq_getElem hi', Option.getD_some] at hlu
      exact ⟨_, List.getElem_mem hi', hlu⟩,
    fun ⟨b, hb, hbt⟩ => by
      subst hbt
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hb
      refine ⟨i, by rw [encodePerm5_length] at hi; exact hi, ?_⟩
      dsimp only [lookup]; rw [List.getElem?_eq_getElem hi, Option.getD_some, hget]⟩

private def s5BlockInp (m i j : Nat) : WireSrc :=
  if j < 7 * m then .input j
  else .const (lookup (encodePerm5 (perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)⁻¹) (j - 7 * m))

private def s5BitMaskSrc (eqWires : List Nat) (b i : Nat) : WireSrc :=
  if lookup (encodePerm5 (perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)) b then
    .wire (eqWires.getD i 0)
  else
    .const false

private theorem s5_mul_inv_eq_id_iff (g τ : Perm5) :
    (g * τ⁻¹ = Perm5.id) ↔ (g = τ) := by
  constructor
  · intro h
    calc
      g = g * Perm5.id := (Perm5.mul_id g).symm
      _ = g * (τ⁻¹ * τ) := by rw [Perm5.inv_mul]
      _ = (g * τ⁻¹) * τ := (Perm5.mul_assoc g τ⁻¹ τ).symm
      _ = Perm5.id * τ := by rw [h]
      _ = τ := Perm5.id_mul τ
  · intro h; subst h; exact Perm5.mul_inv g

private theorem s5BlockInp_eval_eq (m i : Nat) (u : Word) (hu : u.length = 7 * m) :
    evalWireSrcWord u [] (7 * (m + 1)) (s5BlockInp m i) =
      u ++ encodePerm5 (perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)⁻¹ := by
  let τ := perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩
  apply List.ext_getElem?; intro j
  by_cases hj : j < 7 * (m + 1)
  · dsimp only [evalWireSrcWord]
    rw [List.getElem?_map, List.getElem?_range hj, Option.map_some]
    dsimp only [s5BlockInp]
    by_cases hjm : j < 7 * m
    · simp only [hjm, ↓reduceIte, WireSrc.eval, lookup]
      rw [List.getElem?_append_left (by omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    · simp only [hjm, ↓reduceIte, WireSrc.eval, lookup]
      rw [List.getElem?_append_right (by omega), hu,
        List.getElem?_eq_getElem (by rw [encodePerm5_length]; omega), Option.getD_some]
  · dsimp only [evalWireSrcWord]
    rw [List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by rw [List.length_append, hu, encodePerm5_length]; omega)]

private theorem s5_inverse_test_bit (m i : Nat) (u : Word) (hu : u.length = 7 * m) :
    let τ := perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩
    wordProblemS5Word (u ++ encodePerm5 τ⁻¹) =
      decide (wordProblemS5 (decodePerm5Blocks u) ≠ τ) := by
  intro τ
  dsimp only [wordProblemS5Word]
  have hmod : (u ++ encodePerm5 τ⁻¹).length % 7 = 0 := by
    rw [List.length_append, hu, encodePerm5_length]; omega
  simp only [hmod, beq_self_eq_true, ↓reduceIte]
  have hdec_app : decodePerm5Blocks (u ++ encodePerm5 τ⁻¹) = decodePerm5Blocks u ++ [τ⁻¹] := by
    rw [decodePerm5Blocks_append u (encodePerm5 τ⁻¹) (by rw [hu]; omega)]
    congr 1; simpa [encodePerm5List] using decodePerm5Blocks_encodePerm5List [τ⁻¹]
  rw [hdec_app, wordProblemS5_append, wordProblemS5_cons, wordProblemS5_nil, Perm5.mul_id]
  by_cases hgt : wordProblemS5 (decodePerm5Blocks u) = τ
  · simp [hgt]
  · simp [mt (s5_mul_inv_eq_id_iff _ _).mp hgt, hgt]

private theorem s5_mask_any_eq_bit (g : Perm5) (b : Nat) :
    ((List.range 120).any fun i =>
      if lookup (encodePerm5 (perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)) b then
        decide (g = perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)
      else false) = lookup (encodePerm5 g) b := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, _, hif⟩
    split_ifs at hif with hbit
    rw [of_decide_eq_true hif]; exact hbit
  · intro hbit
    let k := finOfPerm5 g
    have hmod : (⟨k.val % 120, Nat.mod_lt k.val (by decide)⟩ : Fin 120) = k :=
      Fin.ext (Nat.mod_eq_of_lt k.isLt)
    refine ⟨k.val, List.mem_range.mpr k.isLt, ?_⟩
    rw [hmod]; dsimp only [k]; rw [perm5OfFin_finOfPerm5]; simp [hbit]

private theorem flatten_singleton_map {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map fun a => [f a]).flatten = l.map f
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.flatten_cons, List.singleton_append, flatten_singleton_map f l]

private def s5BlockMultiTC0Gen (numG numB m : Nat) (C : TC0Circuit) : TC0MultiCircuit :=
  let rep := replicateLayerTC0 numG [] (TC0Circuit.toMulti C) (s5BlockInp m)
  let eqL := replicateLayerTC0 numG rep.1 negUnitTC0 (fun i _ => .wire (rep.2.getD i 0))
  let outL := replicateLayerTC0 numB eqL.1 (orKTC0 numG) (s5BitMaskSrc eqL.2)
  ⟨7 * m, outL.1, outL.2⟩

/-- Compiles a single-bit `TC0Circuit` `C` for `wordProblemS5Word` on `7 * (m + 1)` bits into an
exact 7-output `TC0MultiCircuit` computing `encodePerm5 (wordProblemS5 (decodePerm5Blocks u))` on
`7 * m`-bit words in depth `≤ C.depth + 1` via three `replicateLayerTC0` stages! -/
def s5BlockMultiTC0 (m : Nat) (C : TC0Circuit) : TC0MultiCircuit :=
  s5BlockMultiTC0Gen 120 7 m C

/-- **Exact Specification of `s5BlockMultiTC0` (`s5BlockMultiTC0_spec`):** -/
theorem s5BlockMultiTC0_spec (m : Nat) (C : TC0Circuit) (hC_wf : C.WellFormed)
    (hC_vc : C.varCount = 7 * (m + 1))
    (hC_ev : ∀ w ∈ wordsOfLen (7 * (m + 1)), C.eval w = wordProblemS5Word w) :
    let B := s5BlockMultiTC0 m C
    B.WellFormed ∧ B.varCount = 7 * m ∧ B.outputs.length = 7 ∧
    B.depth ≤ C.depth + 1 ∧
    B.size = 120 * (7 * (m + 1) + C.gates.length) + 2047 ∧
    B.maxAbsWeight ≤ max C.maxAbsWeight 1 ∧
    B.wireCount ≤ 120 * (14 * (m + 1) + 2 * tc0WireCount C) + 6074 ∧
    (∀ u : Word, u.length = 7 * m →
      B.eval u = encodePerm5 (wordProblemS5 (decodePerm5Blocks u))) := by
  suffices hgen : ∀ (numG numB : Nat), numG = 120 → numB = 7 →
      let B := s5BlockMultiTC0Gen numG numB m C
      B.WellFormed ∧ B.varCount = 7 * m ∧ B.outputs.length = numB ∧
      B.depth ≤ C.depth + 1 ∧
      B.size = numG * (7 * (m + 1) + C.gates.length) + 3 * numG + numB * (2 * numG + 1) ∧
      B.maxAbsWeight ≤ max C.maxAbsWeight 1 ∧
      B.wireCount ≤ numG * (14 * (m + 1) + 2 * tc0WireCount C) + 8 * numG +
        numB * (2 * numG + 2 * (2 * numG + 1)) ∧
      (∀ u : Word, u.length = 7 * m →
        B.eval u = encodePerm5 (wordProblemS5 (decodePerm5Blocks u))) by
    have hg := hgen 120 7 rfl rfl
    dsimp only [s5BlockMultiTC0] at hg ⊢
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, by have h := hg.2.2.2.2.1; omega,
      hg.2.2.2.2.2.1, by have h := hg.2.2.2.2.2.2.1; omega, hg.2.2.2.2.2.2.2⟩
  intro numG numB hG hB B
  dsimp only [B, s5BlockMultiTC0Gen]
  have hcm := toMultiTC0_spec C hC_wf
  have hinp_rep : ∀ i < numG, ∀ j < (TC0Circuit.toMulti C).varCount,
      (s5BlockInp m i j).valid (7 * m) 0 := by
    intro _ _ j _; dsimp only [s5BlockInp]; split_ifs with hj
    · exact hj
    · trivial
  have hrep := replicateLayerTC0_spec (7 * m) numG 0 [] (TC0Circuit.toMulti C) (s5BlockInp m)
    (fun idx => absurd idx.isLt (Nat.not_lt_zero _)) (fun _ h => by simp [tc0Depths] at h)
    hcm.1 hinp_rep
  let rep := replicateLayerTC0 numG [] (TC0Circuit.toMulti C) (s5BlockInp m)
  have hrep_out : rep.2.length = numG := by
    have h := hrep.2.2.2.1; rw [hcm.2.2.1, Nat.mul_one] at h; exact h
  have hrep_d : ∀ d ∈ tc0Depths rep.1, d ≤ C.depth := by
    intro d hd; have h := hrep.2.2.2.2.1 d hd; rw [Nat.zero_add, hcm.2.2.2.1] at h; exact h
  have heq_in : ∀ i < numG, ∀ j < negUnitTC0.varCount,
      (WireSrc.wire (rep.2.getD i 0)).valid (7 * m) rep.1.length := by
    intro i hi _ _
    have hi' : i < rep.2.length := by rw [hrep_out]; exact hi
    dsimp only [WireSrc.valid]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact hrep.1 _ (List.getElem_mem hi')
  have heq := replicateLayerTC0_spec (7 * m) numG C.depth rep.1 negUnitTC0
    (fun i _ => .wire (rep.2.getD i 0)) hrep.2.1 hrep_d negUnitTC0_wf heq_in
  let eqL := replicateLayerTC0 numG rep.1 negUnitTC0 (fun i _ => .wire (rep.2.getD i 0))
  have heq_out : eqL.2.length = numG := by
    have h1 : negUnitTC0.outputs.length = 1 := rfl
    have h := heq.2.2.2.1; rw [h1, Nat.mul_one] at h; exact h
  have heq_d : ∀ d ∈ tc0Depths eqL.1, d ≤ C.depth := by
    have h0 : negUnitTC0.depth = 0 := rfl
    intro d hd; have h := heq.2.2.2.2.1 d hd; rw [h0, Nat.add_zero] at h; exact h
  have hor_sp := orKTC0_spec numG
  have hout_in : ∀ b < numB, ∀ i < (orKTC0 numG).varCount,
      (s5BitMaskSrc eqL.2 b i).valid (7 * m) eqL.1.length := by
    intro b _ i hi
    rw [hor_sp.2.1] at hi
    dsimp only [s5BitMaskSrc]
    split_ifs
    · have hi' : i < eqL.2.length := by rw [heq_out]; exact hi
      dsimp only [WireSrc.valid]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact heq.1 _ (List.getElem_mem hi')
    · trivial
  have hout := replicateLayerTC0_spec (7 * m) numB C.depth eqL.1 (orKTC0 numG) (s5BitMaskSrc eqL.2)
    heq.2.1 heq_d hor_sp.1 hout_in
  let outL := replicateLayerTC0 numB eqL.1 (orKTC0 numG) (s5BitMaskSrc eqL.2)
  refine ⟨⟨hout.1, hout.2.1⟩, rfl,
    by have h := hout.2.2.2.1; rw [hor_sp.2.2.1, Nat.mul_one] at h; exact h,
    ?_, ?_, ?_, ?_, fun u hu => ?_⟩
  · change (tc0Depths outL.1).foldl max 0 ≤ C.depth + 1
    apply foldl_max_le_of_mem _ id 0 (C.depth + 1) (Nat.zero_le _)
    intro d hd; dsimp only [id]
    have h1 := hout.2.2.2.2.1 d hd; have h2 := hor_sp.2.2.2.1; omega
  · change outL.1.length = _
    have h1 := hout.2.2.1
    have h2 := heq.2.2.1
    have h3 := hrep.2.2.1
    have hc_neg : negUnitTC0.varCount + negUnitTC0.gates.length = 3 := rfl
    have hc_or : (orKTC0 numG).varCount + (orKTC0 numG).gates.length = 2 * numG + 1 := by
      rw [hor_sp.2.1]; have hs : (orKTC0 numG).gates.length = numG + 1 := hor_sp.2.2.2.2.1; omega
    rw [hc_or] at h1
    rw [hc_neg, Nat.mul_comm numG 3] at h2
    rw [List.length_nil, Nat.zero_add, hcm.2.1, hC_vc] at h3
    change outL.1.length = eqL.1.length + numB * (2 * numG + 1) at h1
    change eqL.1.length = rep.1.length + 3 * numG at h2
    change rep.1.length = numG * (7 * (m + 1) + C.gates.length) at h3
    rw [h1, h2, h3]
  · have h1 := hout.2.2.2.2.2.1
    have h2 := heq.2.2.2.2.2.1
    have hz_wt : (TC0MultiCircuit.mk 0 [] []).maxAbsWeight = 0 := rfl
    have h3 := hrep.2.2.2.2.2.1
    rw [hz_wt, Nat.zero_max, hcm.2.2.2.2.2.2.1] at h3
    have hn_wt : negUnitTC0.maxAbsWeight = 0 := rfl
    have ho_wt := hor_sp.2.2.2.2.2.1
    change (TC0MultiCircuit.mk 0 outL.1 []).maxAbsWeight ≤ max C.maxAbsWeight 1
    exact Nat.le_trans h1 (Nat.max_le.mpr
      ⟨Nat.le_trans h2 (Nat.max_le.mpr
        ⟨Nat.le_trans h3 (Nat.le_max_left _ _), by rw [hn_wt]; exact Nat.zero_le _⟩),
       Nat.le_trans ho_wt (Nat.le_max_right _ _)⟩)
  · have h1 := hout.2.2.2.2.2.2.1
    have h2 := heq.2.2.2.2.2.2.1
    have h3 := hrep.2.2.2.2.2.2.1
    have hz : (TC0MultiCircuit.mk 0 [] []).wireCount = 0 := rfl
    have hc_neg : 2 * negUnitTC0.varCount + 2 * negUnitTC0.wireCount = 8 := rfl
    have hc_or : 2 * (orKTC0 numG).varCount + 2 * (orKTC0 numG).wireCount ≤
        2 * numG + 2 * (2 * numG + 1) := by
      rw [hor_sp.2.1]; have := hor_sp.2.2.2.2.2.2.1; omega
    rw [hz, Nat.zero_add, hcm.2.1, hC_vc, hcm.2.2.2.2.2.1,
      show 2 * (7 * (m + 1)) = 14 * (m + 1) by omega] at h3
    rw [hc_neg, Nat.mul_comm numG 8] at h2
    have h1' : (TC0MultiCircuit.mk 0 outL.1 []).wireCount ≤
        (TC0MultiCircuit.mk 0 eqL.1 []).wireCount + numB * (2 * numG + 2 * (2 * numG + 1)) :=
      Nat.le_trans h1 (Nat.add_le_add_left (Nat.mul_le_mul_left numB hc_or) _)
    exact Nat.le_trans h1' (Nat.add_le_add_right (Nat.le_trans h2 (Nat.add_le_add_right h3 _)) _)
  · let g := wordProblemS5 (decodePerm5Blocks u)
    have hrep_i : ∀ i < numG,
        lookup (tc0EvalGates u rep.1 []) (rep.2.getD i 0) =
          decide (g ≠ perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩) := fun i hi => by
      have hmap : rep.2.map (lookup (tc0EvalGates u rep.1 [])) =
          ((List.range numG).map fun k =>
            [C.eval (evalWireSrcWord u [] (7 * (m + 1)) (s5BlockInp m k))]).flatten := by
        have hm := (hrep.2.2.2.2.2.2.2 u).2
        rw [hcm.2.1, hC_vc] at hm; exact hm
      rw [flatten_singleton_map] at hmap
      have hi' : i < rep.2.length := by rw [hrep_out]; exact hi
      have hget := congrArg (fun l => l[i]?) hmap
      rw [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
        List.getElem?_map, List.getElem?_range hi, Option.map_some] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
        Option.some.inj hget, s5BlockInp_eval_eq m i u hu,
        hC_ev _ ((mem_wordsOfLen_iff _ _).mpr
          (by rw [List.length_append, hu, encodePerm5_length]; omega))]
      exact s5_inverse_test_bit m i u hu
    have heq_i : ∀ i < numG,
        lookup (tc0EvalGates u eqL.1 []) (eqL.2.getD i 0) =
          decide (g = perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩) := fun i hi => by
      have hmap : eqL.2.map (lookup (tc0EvalGates u eqL.1 [])) =
          ((List.range numG).map fun k =>
            [!(lookup (tc0EvalGates u rep.1 []) (rep.2.getD k 0))]).flatten :=
        (heq.2.2.2.2.2.2.2 u).2
      rw [flatten_singleton_map] at hmap
      have hi' : i < eqL.2.length := by rw [heq_out]; exact hi
      have hget := congrArg (fun l => l[i]?) hmap
      rw [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
        List.getElem?_map, List.getElem?_range hi, Option.map_some] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
        Option.some.inj hget, hrep_i i hi]
      by_cases hgt : g = perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩ <;> simp [hgt]
    change outL.2.map (lookup (tc0EvalGates u outL.1 [])) = encodePerm5 g
    rw [(hout.2.2.2.2.2.2.2 u).2]
    have hmap7 : ((List.range numB).map fun b =>
        (orKTC0 numG).eval
          (evalWireSrcWord u (tc0EvalGates u eqL.1 []) (orKTC0 numG).varCount (s5BitMaskSrc eqL.2 b))) =
        (List.range numB).map fun b => [lookup (encodePerm5 g) b] := by
      apply List.map_congr_left
      intro b _
      rw [hor_sp.2.1, hor_sp.2.2.2.2.2.2.2]
      congr 1
      have hlu_b : ∀ i < numG,
          lookup (evalWireSrcWord u (tc0EvalGates u eqL.1 []) numG (s5BitMaskSrc eqL.2 b)) i =
            if lookup (encodePerm5 (perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)) b then
              decide (g = perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)
            else false := fun i hi => by
        have hl : lookup (evalWireSrcWord u (tc0EvalGates u eqL.1 []) numG (s5BitMaskSrc eqL.2 b)) i =
            (s5BitMaskSrc eqL.2 b i).eval u (tc0EvalGates u eqL.1 []) := by
          dsimp only [lookup, evalWireSrcWord]
          rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
        rw [hl]; dsimp only [s5BitMaskSrc]
        split_ifs
        · exact heq_i i hi
        · rfl
      have hany_eq : (List.range numG).any
          (lookup (evalWireSrcWord u (tc0EvalGates u eqL.1 []) numG (s5BitMaskSrc eqL.2 b))) =
          (List.range numG).any (fun i =>
            if lookup (encodePerm5 (perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)) b then
              decide (g = perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)
            else false) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range]
        exact ⟨fun ⟨i, hi, h1⟩ => ⟨i, hi, by rwa [← hlu_b i hi]⟩,
          fun ⟨i, hi, h1⟩ => ⟨i, hi, by rwa [hlu_b i hi]⟩⟩
      rw [hany_eq, hG, s5_mask_any_eq_bit g b]
    rw [hmap7, flatten_singleton_map, hB]
    apply List.ext_getElem?; intro b
    by_cases hb : b < 7
    · rw [List.getElem?_map, List.getElem?_range hb, Option.map_some]
      dsimp only [lookup]
      rw [List.getElem?_eq_getElem (by rw [encodePerm5_length]; exact hb), Option.getD_some]
    · rw [List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by rw [encodePerm5_length]; omega)]

private def s5BlockMultiACC0Gen {modM : Nat} (numG numB m : Nat)
    (C : ACC0Circuit modM) : ACC0MultiCircuit modM :=
  let rep := replicateLayerACC0 numG [] (ACC0Circuit.toMulti C) (s5BlockInp m)
  let eqL := replicateLayerACC0 numG rep.1 (negUnitACC0 modM) (fun i _ => .wire (rep.2.getD i 0))
  let outL := replicateLayerACC0 numB eqL.1 (orKACC0 modM numG) (s5BitMaskSrc eqL.2)
  ⟨7 * m, outL.1, outL.2⟩

/-- Compiles a single-bit `ACC0Circuit modM` `C` for `wordProblemS5Word` on `7 * (m + 1)` bits into
an exact 7-output `ACC0MultiCircuit modM` computing `encodePerm5 (wordProblemS5 (decodePerm5Blocks u))`
on `7 * m`-bit words in depth `≤ C.depth + 1`. -/
def s5BlockMultiACC0 {modM : Nat} (m : Nat) (C : ACC0Circuit modM) : ACC0MultiCircuit modM :=
  s5BlockMultiACC0Gen 120 7 m C

/-- **Exact Specification of `s5BlockMultiACC0` (`s5BlockMultiACC0_spec`):** -/
theorem s5BlockMultiACC0_spec {modM : Nat} (m : Nat) (C : ACC0Circuit modM) (hC_wf : C.WellFormed)
    (hC_vc : C.varCount = 7 * (m + 1))
    (hC_ev : ∀ w ∈ wordsOfLen (7 * (m + 1)), C.eval w = wordProblemS5Word w) :
    let B := s5BlockMultiACC0 m C
    B.WellFormed ∧ B.varCount = 7 * m ∧ B.outputs.length = 7 ∧
    B.depth ≤ C.depth + 1 ∧
    B.size = 120 * (7 * (m + 1) + C.gates.length) + 2047 ∧
    (∀ u : Word, u.length = 7 * m →
      B.eval u = encodePerm5 (wordProblemS5 (decodePerm5Blocks u))) := by
  suffices hgen : ∀ (numG numB : Nat), numG = 120 → numB = 7 →
      let B := s5BlockMultiACC0Gen numG numB m C
      B.WellFormed ∧ B.varCount = 7 * m ∧ B.outputs.length = numB ∧
      B.depth ≤ C.depth + 1 ∧
      B.size = numG * (7 * (m + 1) + C.gates.length) + 3 * numG + numB * (2 * numG + 1) ∧
      (∀ u : Word, u.length = 7 * m →
        B.eval u = encodePerm5 (wordProblemS5 (decodePerm5Blocks u))) by
    have hg := hgen 120 7 rfl rfl
    dsimp only [s5BlockMultiACC0] at hg ⊢
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.1, by have h := hg.2.2.2.2.1; omega, hg.2.2.2.2.2⟩
  intro numG numB hG hB B
  dsimp only [B, s5BlockMultiACC0Gen]
  have hcm := toMultiACC0_spec C hC_wf
  have hinp_rep : ∀ i < numG, ∀ j < (ACC0Circuit.toMulti C).varCount,
      (s5BlockInp m i j).valid (7 * m) 0 := by
    intro _ _ j _; dsimp only [s5BlockInp]; split_ifs with hj
    · exact hj
    · trivial
  have hrep := replicateLayerACC0_spec (7 * m) numG 0 [] (ACC0Circuit.toMulti C) (s5BlockInp m)
    (fun idx => absurd idx.isLt (Nat.not_lt_zero _)) (fun _ h => by simp [acc0Depths] at h)
    hcm.1 hinp_rep
  let rep := replicateLayerACC0 numG [] (ACC0Circuit.toMulti C) (s5BlockInp m)
  have hrep_out : rep.2.length = numG := by
    have h := hrep.2.2.2.1; rw [hcm.2.2.1, Nat.mul_one] at h; exact h
  have hrep_d : ∀ d ∈ acc0Depths rep.1, d ≤ C.depth := by
    intro d hd; have h := hrep.2.2.2.2.1 d hd; rw [Nat.zero_add, hcm.2.2.2.1] at h; exact h
  have heq_in : ∀ i < numG, ∀ j < (negUnitACC0 modM).varCount,
      (WireSrc.wire (rep.2.getD i 0)).valid (7 * m) rep.1.length := by
    intro i hi _ _
    have hi' : i < rep.2.length := by rw [hrep_out]; exact hi
    dsimp only [WireSrc.valid]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
    exact hrep.1 _ (List.getElem_mem hi')
  have heq := replicateLayerACC0_spec (7 * m) numG C.depth rep.1 (negUnitACC0 modM)
    (fun i _ => .wire (rep.2.getD i 0)) hrep.2.1 hrep_d (negUnitACC0_wf modM) heq_in
  let eqL := replicateLayerACC0 numG rep.1 (negUnitACC0 modM) (fun i _ => .wire (rep.2.getD i 0))
  have heq_out : eqL.2.length = numG := by
    have h1 : (negUnitACC0 modM).outputs.length = 1 := rfl
    have h := heq.2.2.2.1; rw [h1, Nat.mul_one] at h; exact h
  have heq_d : ∀ d ∈ acc0Depths eqL.1, d ≤ C.depth := by
    have h0 : (negUnitACC0 modM).depth = 0 := rfl
    intro d hd; have h := heq.2.2.2.2.1 d hd; rw [h0, Nat.add_zero] at h; exact h
  have hor_sp := orKACC0_spec modM numG
  have hout_in : ∀ b < numB, ∀ i < (orKACC0 modM numG).varCount,
      (s5BitMaskSrc eqL.2 b i).valid (7 * m) eqL.1.length := by
    intro _ _ i hi
    rw [hor_sp.2.1] at hi
    dsimp only [s5BitMaskSrc]
    split_ifs
    · have hi' : i < eqL.2.length := by rw [heq_out]; exact hi
      dsimp only [WireSrc.valid]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
      exact heq.1 _ (List.getElem_mem hi')
    · trivial
  have hout := replicateLayerACC0_spec (7 * m) numB C.depth eqL.1 (orKACC0 modM numG)
    (s5BitMaskSrc eqL.2) heq.2.1 heq_d hor_sp.1 hout_in
  let outL := replicateLayerACC0 numB eqL.1 (orKACC0 modM numG) (s5BitMaskSrc eqL.2)
  refine ⟨⟨hout.1, hout.2.1⟩, rfl,
    by have h := hout.2.2.2.1; rw [hor_sp.2.2.1, Nat.mul_one] at h; exact h,
    ?_, ?_, fun u hu => ?_⟩
  · change (acc0Depths outL.1).foldl max 0 ≤ C.depth + 1
    apply foldl_max_le_of_mem _ id 0 (C.depth + 1) (Nat.zero_le _)
    intro d hd; dsimp only [id]
    have h1 := hout.2.2.2.2.1 d hd; have h2 := hor_sp.2.2.2.1; omega
  · change outL.1.length = _
    have h1 := hout.2.2.1
    have h2 := heq.2.2.1
    have h3 := hrep.2.2.1
    have hc_neg : (negUnitACC0 modM).varCount + (negUnitACC0 modM).gates.length = 3 := rfl
    have hc_or : (orKACC0 modM numG).varCount + (orKACC0 modM numG).gates.length = 2 * numG + 1 := by
      rw [hor_sp.2.1]; have hs : (orKACC0 modM numG).gates.length = numG + 1 := hor_sp.2.2.2.2.1; omega
    rw [hc_or] at h1
    rw [hc_neg, Nat.mul_comm numG 3] at h2
    rw [List.length_nil, Nat.zero_add, hcm.2.1, hC_vc] at h3
    change outL.1.length = eqL.1.length + numB * (2 * numG + 1) at h1
    change eqL.1.length = rep.1.length + 3 * numG at h2
    change rep.1.length = numG * (7 * (m + 1) + C.gates.length) at h3
    rw [h1, h2, h3]
  · let g := wordProblemS5 (decodePerm5Blocks u)
    have hrep_i : ∀ i < numG,
        lookup (acc0EvalGates modM u rep.1 []) (rep.2.getD i 0) =
          decide (g ≠ perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩) := fun i hi => by
      have hmap : rep.2.map (lookup (acc0EvalGates modM u rep.1 [])) =
          ((List.range numG).map fun k =>
            [C.eval (evalWireSrcWord u [] (7 * (m + 1)) (s5BlockInp m k))]).flatten := by
        have hm := (hrep.2.2.2.2.2 u).2
        rw [hcm.2.1, hC_vc] at hm; exact hm
      rw [flatten_singleton_map] at hmap
      have hi' : i < rep.2.length := by rw [hrep_out]; exact hi
      have hget := congrArg (fun l => l[i]?) hmap
      rw [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
        List.getElem?_map, List.getElem?_range hi, Option.map_some] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
        Option.some.inj hget, s5BlockInp_eval_eq m i u hu,
        hC_ev _ ((mem_wordsOfLen_iff _ _).mpr
          (by rw [List.length_append, hu, encodePerm5_length]; omega))]
      exact s5_inverse_test_bit m i u hu
    have heq_i : ∀ i < numG,
        lookup (acc0EvalGates modM u eqL.1 []) (eqL.2.getD i 0) =
          decide (g = perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩) := fun i hi => by
      have hmap : eqL.2.map (lookup (acc0EvalGates modM u eqL.1 [])) =
          ((List.range numG).map fun k =>
            [!(lookup (acc0EvalGates modM u rep.1 []) (rep.2.getD k 0))]).flatten :=
        (heq.2.2.2.2.2 u).2
      rw [flatten_singleton_map] at hmap
      have hi' : i < eqL.2.length := by rw [heq_out]; exact hi
      have hget := congrArg (fun l => l[i]?) hmap
      rw [List.getElem?_map, List.getElem?_eq_getElem hi', Option.map_some,
        List.getElem?_map, List.getElem?_range hi, Option.map_some] at hget
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
        Option.some.inj hget, hrep_i i hi]
      by_cases hgt : g = perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩ <;> simp [hgt]
    change outL.2.map (lookup (acc0EvalGates modM u outL.1 [])) = encodePerm5 g
    rw [(hout.2.2.2.2.2 u).2]
    have hmap7 : ((List.range numB).map fun b =>
        (orKACC0 modM numG).eval
          (evalWireSrcWord u (acc0EvalGates modM u eqL.1 []) (orKACC0 modM numG).varCount
            (s5BitMaskSrc eqL.2 b))) =
        (List.range numB).map fun b => [lookup (encodePerm5 g) b] := by
      apply List.map_congr_left
      intro b _
      rw [hor_sp.2.1, hor_sp.2.2.2.2.2]
      congr 1
      have hlu_b : ∀ i < numG,
          lookup (evalWireSrcWord u (acc0EvalGates modM u eqL.1 []) numG (s5BitMaskSrc eqL.2 b)) i =
            if lookup (encodePerm5 (perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)) b then
              decide (g = perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)
            else false := fun i hi => by
        have hl : lookup (evalWireSrcWord u (acc0EvalGates modM u eqL.1 []) numG (s5BitMaskSrc eqL.2 b)) i =
            (s5BitMaskSrc eqL.2 b i).eval u (acc0EvalGates modM u eqL.1 []) := by
          dsimp only [lookup, evalWireSrcWord]
          rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
        rw [hl]; dsimp only [s5BitMaskSrc]
        split_ifs
        · exact heq_i i hi
        · rfl
      have hany_eq : (List.range numG).any
          (lookup (evalWireSrcWord u (acc0EvalGates modM u eqL.1 []) numG (s5BitMaskSrc eqL.2 b))) =
          (List.range numG).any (fun i =>
            if lookup (encodePerm5 (perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)) b then
              decide (g = perm5OfFin ⟨i % 120, Nat.mod_lt i (by decide)⟩)
            else false) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range]
        exact ⟨fun ⟨i, hi, h1⟩ => ⟨i, hi, by rwa [← hlu_b i hi]⟩,
          fun ⟨i, hi, h1⟩ => ⟨i, hi, by rwa [hlu_b i hi]⟩⟩
      rw [hany_eq, hG, s5_mask_any_eq_bit g b]
    rw [hmap7, flatten_singleton_map, hB]
    apply List.ext_getElem?; intro b
    by_cases hb : b < 7
    · rw [List.getElem?_map, List.getElem?_range hb, Option.map_some]
      dsimp only [lookup]
      rw [List.getElem?_eq_getElem (by rw [encodePerm5_length]; exact hb), Option.getD_some]
    · rw [List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by rw [encodePerm5_length]; omega)]

/-! ## Section 2: Allender–Koucký `TC⁰` & `ACC⁰[m]` Lower-Bound Amplification -/

/-- Near-linear `O(n^{1 + 1/t})` constant-depth `TC⁰` (gate-count measure): constant depth `d`,
constant factor `B`, weight exponent `wExp`, and size `≤ B * (n + 2) * natCeilRoot t (n + 2)`. -/
def InNearLinearTC0 (t : Nat) (L : Word → Bool) : Prop :=
  ∃ (d B wExp : Nat) (C : Nat → TC0Circuit),
    (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).gates.length ≤ B * (n + 2) * natCeilRoot t (n + 2)) ∧
    (∀ n, (C n).maxAbsWeight ≤ B * (n + 2) ^ wExp) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Near-linear `O(n^{1 + 1/t})` constant-depth `TC⁰` (wire-count measure). -/
def InNearLinearTC0Wires (t : Nat) (L : Word → Bool) : Prop :=
  ∃ (d B wExp : Nat) (C : Nat → TC0Circuit),
    (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
    (∀ n, tc0WireCount (C n) ≤ B * (n + 2) * natCeilRoot t (n + 2)) ∧
    (∀ n, (C n).maxAbsWeight ≤ B * (n + 2) ^ wExp) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Near-linear `O(n^{1 + 1/t})` constant-depth `ACC⁰[m]` (gate-count measure). -/
def InNearLinearACC0 (m t : Nat) (L : Word → Bool) : Prop :=
  ∃ (d B : Nat) (C : Nat → ACC0Circuit m),
    (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).gates.length ≤ B * (n + 2) * natCeilRoot t (n + 2)) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Upper bound `natCeilRoot t n ≤ n` for every `t ≥ 1` and `n : Nat`. -/
theorem natCeilRoot_le_self {t : Nat} (ht : 1 ≤ t) (n : Nat) : natCeilRoot t n ≤ n := by
  by_contra hgt
  have hlt : n < natCeilRoot t n := by omega
  have hmin := natCeilRoot_min ht n n hlt
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact absurd hmin (Nat.not_lt_zero _)
  · have hge : n ≤ n ^ t := by
      calc n = n ^ 1 := (Nat.pow_one n).symm
        _ ≤ n ^ t := Nat.pow_le_pow_right hpos ht
    omega

/-- Tight upper bound `(natCeilRoot t N) ^ t ≤ 2 ^ t * N` for `t ≥ 1, N ≥ 1`. -/
theorem pow_natCeilRoot_le {t N : Nat} (ht : 1 ≤ t) (hN : 1 ≤ N) :
    (natCeilRoot t N) ^ t ≤ 2 ^ t * N := by
  let r := natCeilRoot t N
  by_cases hr1 : r ≤ 1
  · have hrt : r ^ t ≤ 1 := by
      calc r ^ t ≤ 1 ^ t := Nat.pow_le_pow_left hr1 t
        _ = 1 := Nat.one_pow t
    have hpos : 1 ≤ 2 ^ t * N := Nat.mul_pos Nat.one_le_two_pow hN
    exact Nat.le_trans hrt hpos
  · have hr2 : r ≤ 2 * (r - 1) := by omega
    have hlt : (r - 1) ^ t < N := natCeilRoot_min ht N (r - 1) (by omega)
    calc
      r ^ t ≤ (2 * (r - 1)) ^ t := Nat.pow_le_pow_left hr2 t
      _ = 2 ^ t * (r - 1) ^ t := Nat.mul_pow 2 (r - 1) t
      _ ≤ 2 ^ t * N := Nat.mul_le_mul_left (2 ^ t) (Nat.le_of_lt hlt)

/-- **Equivalence of Ceiling-Root and Pure-Power `O(n^{1+1/t})` Bounds (`nearLinear_size_iff_pow_bound`):**
`s ≤ B * N * natCeilRoot t N` implies `s ^ t ≤ (2 * B * N) ^ t * N`, and conversely
`s ^ t ≤ (B * N) ^ t * N` implies `s ≤ B * N * natCeilRoot t N`. -/
theorem nearLinear_size_iff_pow_bound {t s B N : Nat} (ht : 1 ≤ t) (hN : 1 ≤ N) :
    (s ≤ B * N * natCeilRoot t N → s ^ t ≤ (2 * B * N) ^ t * N) ∧
    (s ^ t ≤ (B * N) ^ t * N → s ≤ B * N * natCeilRoot t N) := by
  constructor
  · intro hle
    calc
      s ^ t ≤ (B * N * natCeilRoot t N) ^ t := Nat.pow_le_pow_left hle t
      _ = (B * N) ^ t * (natCeilRoot t N) ^ t := Nat.mul_pow (B * N) _ t
      _ ≤ (B * N) ^ t * (2 ^ t * N) := Nat.mul_le_mul_left _ (pow_natCeilRoot_le ht hN)
      _ = (2 * (B * N)) ^ t * N := by rw [Nat.mul_pow 2 (B * N) t]; ac_rfl
      _ = (2 * B * N) ^ t * N := by rw [Nat.mul_assoc 2 B N]
  · intro hpow
    apply le_of_pow_le_pow ht
    rw [Nat.mul_pow (B * N) _ t]
    exact Nat.le_trans hpow (Nat.mul_le_mul_left _ (le_pow_natCeilRoot ht N))

/-- Every `InNearLinearTC0 t L` (`t ≥ 1`) lies in `InTC0 L`. -/
theorem inNearLinearTC0_implies_inTC0 {t : Nat} {L : Word → Bool} (ht : 1 ≤ t)
    (h : InNearLinearTC0 t L) : InTC0 L := by
  rcases h with ⟨d, B, wExp, C, hwf, hvc, hdep, hsz, hwt, hev⟩
  refine ⟨d, B + 1, max 2 wExp, C, hwf, hvc, hdep, fun n => ?_, fun n => ?_, hev⟩
  · have hr : natCeilRoot t (n + 2) ≤ n + 2 := natCeilRoot_le_self ht (n + 2)
    have hsq : B * (n + 2) * natCeilRoot t (n + 2) ≤ B * (n + 2) ^ 2 := by
      rw [Nat.pow_two, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hr
    have hp : (n + 2) ^ 2 ≤ (n + 2) ^ max 2 wExp := Nat.pow_le_pow_right (by omega) (Nat.le_max_left 2 wExp)
    calc (C n).gates.length ≤ B * (n + 2) ^ 2 := Nat.le_trans (hsz n) hsq
      _ ≤ (B + 1) * (n + 2) ^ max 2 wExp := Nat.mul_le_mul (by omega) hp
  · have hp : (n + 2) ^ wExp ≤ (n + 2) ^ max 2 wExp :=
      Nat.pow_le_pow_right (by omega) (Nat.le_max_right 2 wExp)
    exact Nat.le_trans (hwt n) (Nat.mul_le_mul (by omega) hp)

/-- Every `InNearLinearTC0Wires t L` (`t ≥ 1`) lies in `InNearLinearTC0 t L` and `InTC0Wires L`. -/
theorem inNearLinearTC0Wires_implies {t : Nat} {L : Word → Bool} (ht : 1 ≤ t)
    (h : InNearLinearTC0Wires t L) : InNearLinearTC0 t L ∧ InTC0Wires L := by
  rcases h with ⟨d, B, wExp, C, hwf, hvc, hdep, hwc, hwt, hev⟩
  refine ⟨⟨d, B, wExp, C, hwf, hvc, hdep,
      fun n => Nat.le_trans (gates_length_le_wireCount (C n)) (hwc n), hwt, hev⟩,
    ⟨d, B + 1, max 2 wExp, C, hwf, hvc, hdep, fun n => ?_, fun n => ?_, hev⟩⟩
  · have hr : natCeilRoot t (n + 2) ≤ n + 2 := natCeilRoot_le_self ht (n + 2)
    have hsq : B * (n + 2) * natCeilRoot t (n + 2) ≤ B * (n + 2) ^ 2 := by
      rw [Nat.pow_two, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hr
    have hp : (n + 2) ^ 2 ≤ (n + 2) ^ max 2 wExp := Nat.pow_le_pow_right (by omega) (Nat.le_max_left 2 wExp)
    exact Nat.le_trans (hwc n) (Nat.le_trans hsq (Nat.mul_le_mul (by omega) hp))
  · exact Nat.le_trans (hwt n) (Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right 2 wExp)))

/-- Every `InNearLinearACC0 m t L` (`t ≥ 1`) lies in `InACC0 m L`. -/
theorem inNearLinearACC0_implies_inACC0 {m t : Nat} {L : Word → Bool} (ht : 1 ≤ t)
    (h : InNearLinearACC0 m t L) : InACC0 m L := by
  rcases h with ⟨d, B, C, hwf, hvc, hdep, hsz, hev⟩
  refine ⟨d, B + 1, 2, C, hwf, hvc, hdep, fun n => ?_, hev⟩
  have hr : natCeilRoot t (n + 2) ≤ n + 2 := natCeilRoot_le_self ht (n + 2)
  have hsq : B * (n + 2) * natCeilRoot t (n + 2) ≤ B * (n + 2) ^ 2 := by
    rw [Nat.pow_two, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hr
  exact Nat.le_trans (hsz n) (Nat.le_trans hsq (Nat.mul_le_mul_right _ (by omega)))

/-! ### 2.1: `wordProblemS5Word` Block-Tree Amplification (`TC⁰`, `TC⁰`-Wires, & `ACC⁰[m]`) -/

private def constFalseTC0 (n : Nat) : TC0Circuit := ⟨n, [.const false], 0⟩

private def constFalseACC0 (m n : Nat) : ACC0Circuit m := ⟨n, [.const false], 0⟩

private def buildS5AmpTC0 (t c' : Nat) (C : Nat → TC0Circuit) (n : Nat) : TC0Circuit :=
  if n == 0 || n % 7 != 0 then
    constFalseTC0 n
  else
    let N := n / 7
    let k := c' * t
    let m := natCeilRoot k N
    let C_blk := s5BlockMultiTC0 m (C (7 * (m + 1)))
    let baseInp (p : Nat) : WireSrc := if p < n then .input p else .const false
    let treeM := composeBlockTreeTC0 n 7 m C_blk baseInp (k - 1)
    let top := appendTC0Subcircuit treeM.gates (orKTC0 7) (fun b => .wire (treeM.outputs.getD b 0))
    (TC0MultiCircuit.mk n top.1 top.2).toSingle

private def buildS5AmpACC0 {modM : Nat} (t c' : Nat) (C : Nat → ACC0Circuit modM)
    (n : Nat) : ACC0Circuit modM :=
  if n == 0 || n % 7 != 0 then
    constFalseACC0 modM n
  else
    let N := n / 7
    let k := c' * t
    let m := natCeilRoot k N
    let C_blk := s5BlockMultiACC0 m (C (7 * (m + 1)))
    let baseInp (p : Nat) : WireSrc := if p < n then .input p else .const false
    let treeM := composeBlockTreeACC0 n 7 m C_blk baseInp (k - 1)
    let top := appendACC0Subcircuit treeM.gates (orKACC0 modM 7)
      (fun b => .wire (treeM.outputs.getD b 0))
    (ACC0MultiCircuit.mk n top.1 top.2).toSingle

private theorem padZero_eq_encodePerm5_replicate_id :
    ∀ cnt : Nat, List.replicate (7 * cnt) false = encodePerm5List (List.replicate cnt Perm5.id)
  | 0 => rfl
  | cnt + 1 => by
      have hid : encodePerm5 Perm5.id = List.replicate 7 false := encodePerm5_id
      have h1 : 7 * (cnt + 1) = 7 + 7 * cnt := by omega
      have h2 : encodePerm5List (List.replicate (cnt + 1) Perm5.id) =
          encodePerm5 Perm5.id ++ encodePerm5List (List.replicate cnt Perm5.id) := by
        rw [List.replicate_succ]; rfl
      rw [h1, List.replicate_add, padZero_eq_encodePerm5_replicate_id cnt, h2, hid]

private theorem wordProblemS5_replicate_id :
    ∀ cnt : Nat, wordProblemS5 (List.replicate cnt Perm5.id) = Perm5.id
  | 0 => rfl
  | cnt + 1 => by
      rw [List.replicate_succ, wordProblemS5_cons, wordProblemS5_replicate_id cnt, Perm5.id_mul]

private theorem basePadWord_eq (x : Word) (M : Nat) (hle : x.length ≤ M) :
    evalWireSrcWord x [] M (fun p => if p < x.length then .input p else .const false) =
      x ++ List.replicate (M - x.length) false := by
  apply List.ext_getElem?; intro p
  by_cases hp : p < M
  · dsimp only [evalWireSrcWord]
    rw [List.getElem?_map, List.getElem?_range hp, Option.map_some]
    by_cases hpx : p < x.length
    · simp only [hpx, ↓reduceIte, WireSrc.eval, lookup, List.getElem?_append_left hpx,
        List.getElem?_eq_getElem hpx, Option.getD_some]
    · simp only [hpx, ↓reduceIte, WireSrc.eval]
      have hsub : p - x.length < M - x.length := by omega
      rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
      simp only [hsub, ↓reduceIte]
  · dsimp only [evalWireSrcWord]
    rw [List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by rw [List.length_append, List.length_replicate]; omega)]

private theorem wireForwardWord_eq (x vals : Word) (outs : List Nat) :
    evalWireSrcWord x vals outs.length (fun b => .wire (outs.getD b 0)) =
      outs.map (lookup vals) := by
  apply List.ext_getElem?; intro b
  by_cases hb : b < outs.length
  · dsimp only [evalWireSrcWord]
    rw [List.getElem?_map, List.getElem?_range hb, Option.map_some,
      List.getElem?_map, List.getElem?_eq_getElem hb, Option.map_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    rfl
  · dsimp only [evalWireSrcWord]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem s5_padded_reduceLayers_any (n m k : Nat) (hmod0 : n % 7 = 0)
    (hN_le : n / 7 ≤ m ^ k) (hk : 1 ≤ k) (f : Word → Word)
    (hf : ∀ u : Word, u.length = 7 * m →
      f u = encodePerm5 (wordProblemS5 (decodePerm5Blocks u)))
    (x : Word) (hxlen : x.length = n) :
    let v := evalWireSrcWord x [] (7 * m ^ k) (fun p => if p < n then .input p else .const false)
    (List.range 7).any (lookup (evalReduceLayers 7 m f k v)) = wordProblemS5Word x := by
  intro v
  have hn_eq : n = 7 * (n / 7) := by omega
  have hle_M : x.length ≤ 7 * m ^ k := by
    rw [hxlen, hn_eq]; exact Nat.mul_le_mul_left 7 hN_le
  have hv_eq : v = x ++ List.replicate (7 * (m ^ k - n / 7)) false := by
    dsimp only [v]
    have hfun : (fun p => if p < n then WireSrc.input p else .const false) =
        (fun p => if p < x.length then WireSrc.input p else .const false) := by
      simp only [hxlen]
    rw [hfun, basePadWord_eq x (7 * m ^ k) hle_M]
    congr 2; omega
  have hv_len : v.length = 7 * m ^ ((k - 1) + 1) := by
    rw [hv_eq, List.length_append, List.length_replicate, hxlen, show (k - 1) + 1 = k by omega]
    omega
  have hred := (evalReduceLayers_s5_spec m f hf (k - 1) v hv_len).1
  rw [show (k - 1) + 1 = k by omega] at hred
  rw [hred]
  have hdec : decodePerm5Blocks v =
      decodePerm5Blocks x ++ List.replicate (m ^ k - n / 7) Perm5.id := by
    rw [hv_eq, padZero_eq_encodePerm5_replicate_id,
      decodePerm5Blocks_append x _ (by rw [hxlen]; exact hmod0),
      decodePerm5Blocks_encodePerm5List]
  rw [hdec, wordProblemS5_append, wordProblemS5_replicate_id, Perm5.mul_id, range7_any_encodePerm5]
  dsimp only [wordProblemS5Word]
  rw [hxlen]
  simp [hmod0]

/-- **Allender–Koucký `S_5` Block-Tree Amplification for `TC⁰` (Gates & Wires):**
Given a constant-depth `TC0Circuit` family `C` deciding `wordProblemS5Word` with gate/wire growth
`O(n^c)`, constructs for EVERY `t ≥ 1` a constant-depth `TC0Circuit` family deciding
`wordProblemS5Word` of size `O(n · n^{1/t})`! -/
theorem s5_poly_to_near_linear_tc0 {t : Nat} (ht : 1 ≤ t) :
    (InTC0 wordProblemS5Word → InNearLinearTC0 t wordProblemS5Word) ∧
    (InTC0Wires wordProblemS5Word → InNearLinearTC0Wires t wordProblemS5Word) := by
  have hcore : ∀ (d A c W : Nat) (C : Nat → TC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ c) →
      (∀ n, (C n).maxAbsWeight ≤ A * (n + 2) ^ c) →
      (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = wordProblemS5Word x) →
      let c' := max c 1
      let k := c' * t
      let K_g := 7 + 120 * (14 + A * 16 ^ c') + 2047
      let K_w := 14 + 2 * (120 * (28 + 2 * W * 16 ^ c') + 6074)
      let B_g := k * K_g * 2 ^ (k + c') + 16
      let B_w := k * K_w * 2 ^ (k + c') + 45
      let B_wt := A * 5 ^ c' + 1
      ∀ n : Nat,
        let D := buildS5AmpTC0 t c' C n
        D.WellFormed ∧ D.varCount = n ∧ D.depth ≤ k * (d + 1) + 1 ∧
        D.gates.length ≤ B_g * (n + 2) * natCeilRoot t (n + 2) ∧
        ((∀ m', tc0WireCount (C m') ≤ W * (m' + 2) ^ c) →
          tc0WireCount D ≤ B_w * (n + 2) * natCeilRoot t (n + 2)) ∧
        D.maxAbsWeight ≤ B_wt * (n + 2) ^ c' ∧
        (∀ x ∈ wordsOfLen n, D.eval x = wordProblemS5Word x) := by
    intro d A c W C hwf hvc hdep hsz hwt hev c' k K_g K_w B_g B_w B_wt n
    have hc' : 1 ≤ c' := Nat.le_max_right c 1
    have hk : 1 ≤ k := Nat.mul_pos hc' ht
    have hr_pos : 1 ≤ natCeilRoot t (n + 2) := natCeilRoot_pos ht (by omega)
    dsimp only [buildS5AmpTC0]
    by_cases hbad : (n == 0 || n % 7 != 0) = true
    · simp only [hbad, ↓reduceIte]
      have hwf0 : (constFalseTC0 n).WellFormed :=
        ⟨by simp [constFalseTC0], fun ⟨i, hi⟩ => by simp [constFalseTC0] at hi; subst hi; rfl⟩
      have hd0 : (constFalseTC0 n).depth = 0 := rfl
      have hs0 : (constFalseTC0 n).gates.length = 1 := rfl
      have hwc0 : tc0WireCount (constFalseTC0 n) = 1 := rfl
      have hwt0 : (constFalseTC0 n).maxAbsWeight = 0 := rfl
      refine ⟨hwf0, rfl, by rw [hd0]; omega, ?_, fun _ => ?_, by rw [hwt0]; omega, fun x hx => ?_⟩
      · rw [hs0]
        have h1 : 1 ≤ B_g := by dsimp only [B_g]; omega
        have h2 : 1 ≤ (n + 2) * natCeilRoot t (n + 2) := Nat.mul_pos (by omega) hr_pos
        calc 1 = 1 * 1 := rfl
          _ ≤ B_g * ((n + 2) * natCeilRoot t (n + 2)) := Nat.mul_le_mul h1 h2
          _ = B_g * (n + 2) * natCeilRoot t (n + 2) := (Nat.mul_assoc _ _ _).symm
      · rw [hwc0]
        have h1 : 1 ≤ B_w := by dsimp only [B_w]; omega
        have h2 : 1 ≤ (n + 2) * natCeilRoot t (n + 2) := Nat.mul_pos (by omega) hr_pos
        calc 1 = 1 * 1 := rfl
          _ ≤ B_w * ((n + 2) * natCeilRoot t (n + 2)) := Nat.mul_le_mul h1 h2
          _ = B_w * (n + 2) * natCeilRoot t (n + 2) := (Nat.mul_assoc _ _ _).symm
      · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
        have hev0 : (constFalseTC0 n).eval x = false := rfl
        rw [hev0]
        dsimp only [wordProblemS5Word]
        rw [hxlen]
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hbad
        rcases hbad with rfl | hmod
        · have hx0 : x = [] := List.eq_nil_of_length_eq_zero hxlen
          subst hx0; rfl
        · simp [hmod]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hbad
      obtain ⟨hn0, hmod0⟩ := hbad
      let N := n / 7
      have hn_eq : n = 7 * N := by dsimp only [N]; omega
      have hN : 1 ≤ N := by omega
      have hak := ak_block_power_bound (c := c') (t := t) (N := N) hc' ht hN
      let m := natCeilRoot k N
      have hm_pos : 1 ≤ m := hak.1
      have hN_le_mk : N ≤ m ^ k := hak.2.1
      have hm_le_N : m ≤ N := natCeilRoot_le_self hk N
      have hblk := s5BlockMultiTC0_spec m (C (7 * (m + 1))) (hwf _) (hvc _) (hev _)
      let C_blk := s5BlockMultiTC0 m (C (7 * (m + 1)))
      let baseInp (p : Nat) : WireSrc := if p < n then .input p else .const false
      have hk_eq : (k - 1) + 1 = k := by omega
      have hbase : ∀ p < 7 * m ^ ((k - 1) + 1), (baseInp p).valid n 0 := by
        intro p _; dsimp only [baseInp]; split_ifs with hp
        · exact hp
        · trivial
      have htree := composeBlockTreeTC0_spec n 7 m hm_pos C_blk hblk.1 hblk.2.1 hblk.2.2.1
        (k - 1) baseInp hbase
      let treeM := composeBlockTreeTC0 n 7 m C_blk baseInp (k - 1)
      have hor7 := orKTC0_spec 7
      have htop_in : ∀ b < (orKTC0 7).varCount,
          (WireSrc.wire (treeM.outputs.getD b 0)).valid n treeM.gates.length ∧
          treeM.outputs.getD b 0 < treeM.gates.length := by
        intro b hb
        have hb' : b < treeM.outputs.length := by rw [htree.2.2.1]; exact hb
        have hlt : treeM.outputs.getD b 0 < treeM.gates.length := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some]
          exact htree.1.1 _ (List.getElem_mem hb')
        exact ⟨hlt, hlt⟩
      have hv_top := appendTC0Subcircuit_valid n treeM.gates (orKTC0 7)
        (fun b => .wire (treeM.outputs.getD b 0)) htree.1.2 hor7.1 (fun b hb => (htop_in b hb).1)
      have hds_top := appendTC0Subcircuit_depths treeM.gates.length (k * (d + 1)) (k * (d + 1) + 1)
        treeM.gates (orKTC0 7) (fun b => .wire (treeM.outputs.getD b 0)) (Nat.le_refl _)
        (fun w hw => by
          have hdl := tc0Depths_length treeM.gates
          have hw' : w < (tc0Depths treeM.gates).length := by rw [hdl]; exact hw
          have hmem := List.getElem_mem hw'
          have hle : (tc0Depths treeM.gates).getD w 0 ≤ treeM.depth := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw', Option.getD_some]
            dsimp only [TC0MultiCircuit.depth]
            suffices hm_le : ∀ (ds : List Nat) (x : Nat), x ∈ ds → x ≤ ds.foldl max 0 from
              hm_le _ _ hmem
            intro ds; induction ds using List.reverseRecOn with
            | nil => intro _ h; cases h
            | append_singleton ds a ih =>
                intro x hx; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                rcases List.mem_append.mp hx with h1 | h1
                · exact Nat.le_trans (ih x h1) (Nat.le_max_left _ _)
                · rw [List.mem_singleton.mp h1]; exact Nat.le_max_right _ _
          have ht_d := htree.2.2.2.1; rw [hk_eq] at ht_d
          exact Nat.le_trans hle (Nat.le_trans ht_d
            (Nat.mul_le_mul_left k (Nat.le_trans hblk.2.2.2.1 (Nat.add_le_add_right (hdep _) 1)))))
        (fun u hu => by
          have ht_d := htree.2.2.2.1; rw [hk_eq] at ht_d
          have hmem_le : u ≤ treeM.depth := by
            dsimp only [TC0MultiCircuit.depth]
            suffices hm_le : ∀ (ds : List Nat) (x : Nat), x ∈ ds → x ≤ ds.foldl max 0 from hm_le _ u hu
            intro ds; induction ds using List.reverseRecOn with
            | nil => intro _ h; cases h
            | append_singleton ds a ih =>
                intro x hx; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                rcases List.mem_append.mp hx with h1 | h1
                · exact Nat.le_trans (ih x h1) (Nat.le_max_left _ _)
                · rw [List.mem_singleton.mp h1]; exact Nat.le_max_right _ _
          have := Nat.le_trans hmem_le (Nat.le_trans ht_d
            (Nat.mul_le_mul_left k (Nat.le_trans hblk.2.2.2.1 (Nat.add_le_add_right (hdep _) 1))))
          omega)
        (by have := hor7.2.2.2.1; omega) (fun b hb => (htop_in b hb).2)
      have hb_top := appendTC0Subcircuit_bounds treeM.gates (orKTC0 7)
        (fun b => .wire (treeM.outputs.getD b 0))
      let top := appendTC0Subcircuit treeM.gates (orKTC0 7) (fun b => .wire (treeM.outputs.getD b 0))
      have hs := TC0MultiCircuit.toSingle_spec ⟨n, top.1, top.2⟩ ⟨hv_top.1, hv_top.2.1⟩
        (by rw [hv_top.2.2.2, hor7.2.2.1])
      have h16m : 7 * (m + 1) + 2 ≤ 16 * m := by omega
      have hpow16 : (7 * (m + 1) + 2) ^ c ≤ 16 ^ c' * m ^ c' := by
        calc (7 * (m + 1) + 2) ^ c ≤ (7 * (m + 1) + 2) ^ c' :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_left c 1)
          _ ≤ (16 * m) ^ c' := Nat.pow_le_pow_left h16m c'
          _ = 16 ^ c' * m ^ c' := Nat.mul_pow 16 m c'
      have hm_le_mc : m ≤ m ^ c' := by
        calc m = m ^ 1 := (Nat.pow_one m).symm
          _ ≤ m ^ c' := Nat.pow_le_pow_right hm_pos hc'
      have h1_le_mc : 1 ≤ m ^ c' := Nat.pow_pos hm_pos
      have hm_exp_eq : m ^ (k - 1) * m ^ c' = m ^ (k + c' - 1) := by
        rw [← Nat.pow_add, show (k - 1) + c' = k + c' - 1 by omega]
      have hN_root_le : N * natCeilRoot t N ≤ (n + 2) * natCeilRoot t (n + 2) :=
        Nat.mul_le_mul (by omega) (natCeilRoot_mono ht (by omega))
      refine ⟨hs.1, rfl, ?_, ?_, fun hwc => ?_, ?_, fun x hx => ?_⟩
      · change (tc0Depths top.1).foldl max 0 ≤ k * (d + 1) + 1
        exact foldl_max_le_of_mem _ id 0 _ (Nat.zero_le _) fun u hu => hds_top.2 u hu
      · have hblk_sz : C_blk.varCount + C_blk.size ≤ K_g * m ^ c' := by
          rw [hblk.2.1, hblk.2.2.2.2.1]
          have hCg : (C (7 * (m + 1))).gates.length ≤ A * 16 ^ c' * m ^ c' := by
            calc (C (7 * (m + 1))).gates.length ≤ A * (7 * (m + 1) + 2) ^ c := hsz _
              _ ≤ A * (16 ^ c' * m ^ c') := Nat.mul_le_mul_left A hpow16
              _ = A * 16 ^ c' * m ^ c' := (Nat.mul_assoc _ _ _).symm
          have h7m1 : 7 * (m + 1) ≤ 14 * m ^ c' := by have := Nat.mul_le_mul_left 14 hm_le_mc; omega
          have h7m : 7 * m ≤ 7 * m ^ c' := Nat.mul_le_mul_left 7 hm_le_mc
          have h2047 : 2047 ≤ 2047 * m ^ c' := by have := Nat.mul_le_mul_left 2047 h1_le_mc; omega
          have h120 : 120 * (7 * (m + 1) + (C (7 * (m + 1))).gates.length) ≤
              120 * (14 + A * 16 ^ c') * m ^ c' := by
            rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left 120
            rw [Nat.add_mul]; exact Nat.add_le_add h7m1 hCg
          dsimp only [K_g]; rw [Nat.add_mul, Nat.add_mul, ← Nat.add_assoc]
          exact Nat.add_le_add (Nat.add_le_add h7m h120) h2047
        have htr_sz : treeM.size ≤ k * K_g * m ^ (k + c' - 1) := by
          have ht_s := htree.2.2.2.2.1; rw [hk_eq] at ht_s
          calc treeM.size ≤ k * m ^ (k - 1) * (K_g * m ^ c') :=
              Nat.le_trans ht_s (Nat.mul_le_mul_left _ hblk_sz)
            _ = k * K_g * (m ^ (k - 1) * m ^ c') := by ac_rfl
            _ = k * K_g * m ^ (k + c' - 1) := by rw [hm_exp_eq]
        have htr_le : treeM.size ≤ k * K_g * 2 ^ (k + c') * ((n + 2) * natCeilRoot t (n + 2)) := by
          calc treeM.size ≤ k * K_g * (2 ^ (k + c') * N * natCeilRoot t N) :=
              Nat.le_trans htr_sz (Nat.mul_le_mul_left _ hak.2.2.1)
            _ = k * K_g * 2 ^ (k + c') * (N * natCeilRoot t N) := by ac_rfl
            _ ≤ k * K_g * 2 ^ (k + c') * ((n + 2) * natCeilRoot t (n + 2)) :=
              Nat.mul_le_mul_left _ hN_root_le
        change top.1.length ≤ B_g * (n + 2) * natCeilRoot t (n + 2)
        have htop_len : top.1.length = treeM.size + 15 := by
          rw [hv_top.2.2.1, hor7.2.1]
          have hs7 : (orKTC0 7).gates.length = 8 := hor7.2.2.2.2.1
          rw [hs7]; dsimp only [TC0MultiCircuit.size]
        rw [htop_len]
        have h16 : 15 ≤ 16 * ((n + 2) * natCeilRoot t (n + 2)) :=
          Nat.le_trans (by decide : 15 ≤ 16)
            (Nat.le_mul_of_pos_right 16 (Nat.mul_pos (by omega) hr_pos))
        rw [Nat.mul_assoc B_g]; dsimp only [B_g]; rw [Nat.add_mul]
        exact Nat.add_le_add htr_le h16
      · have hblk_wc : 2 * C_blk.varCount + 2 * C_blk.wireCount ≤ K_w * m ^ c' := by
          rw [hblk.2.1]
          have hCw : 2 * tc0WireCount (C (7 * (m + 1))) ≤ 2 * W * 16 ^ c' * m ^ c' := by
            have h1 : tc0WireCount (C (7 * (m + 1))) ≤ W * 16 ^ c' * m ^ c' := by
              calc tc0WireCount (C (7 * (m + 1))) ≤ W * (7 * (m + 1) + 2) ^ c := hwc _
                _ ≤ W * (16 ^ c' * m ^ c') := Nat.mul_le_mul_left W hpow16
                _ = W * 16 ^ c' * m ^ c' := (Nat.mul_assoc _ _ _).symm
            have h2 := Nat.mul_le_mul_left 2 h1
            rwa [← Nat.mul_assoc, ← Nat.mul_assoc] at h2
          have h14m1 : 14 * (m + 1) ≤ 28 * m ^ c' := by
            have := Nat.mul_le_mul_left 28 hm_le_mc; omega
          have h14m : 2 * (7 * m) ≤ 14 * m ^ c' := by
            have := Nat.mul_le_mul_left 14 hm_le_mc; omega
          have h6074 : 6074 ≤ 6074 * m ^ c' := by
            have := Nat.mul_le_mul_left 6074 h1_le_mc; omega
          have hbw := hblk.2.2.2.2.2.2.1
          have h120 : 120 * (14 * (m + 1) + 2 * tc0WireCount (C (7 * (m + 1)))) ≤
              120 * (28 + 2 * W * 16 ^ c') * m ^ c' := by
            rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left 120
            rw [Nat.add_mul]; exact Nat.add_le_add h14m1 hCw
          have hc_bound : C_blk.wireCount ≤ (120 * (28 + 2 * W * 16 ^ c') + 6074) * m ^ c' := by
            rw [Nat.add_mul]; exact Nat.le_trans hbw (Nat.add_le_add h120 h6074)
          dsimp only [K_w]
          rw [Nat.add_mul, Nat.mul_assoc 2]
          exact Nat.add_le_add h14m (Nat.mul_le_mul_left 2 hc_bound)
        have htr_wc : treeM.wireCount ≤ k * K_w * m ^ (k + c' - 1) := by
          have ht_w := htree.2.2.2.2.2.2.1; rw [hk_eq] at ht_w
          calc treeM.wireCount ≤ k * m ^ (k - 1) * (K_w * m ^ c') :=
              Nat.le_trans ht_w (Nat.mul_le_mul_left _ hblk_wc)
            _ = k * K_w * (m ^ (k - 1) * m ^ c') := by ac_rfl
            _ = k * K_w * m ^ (k + c' - 1) := by rw [hm_exp_eq]
        have htr_le : treeM.wireCount ≤ k * K_w * 2 ^ (k + c') * ((n + 2) * natCeilRoot t (n + 2)) := by
          calc treeM.wireCount ≤ k * K_w * (2 ^ (k + c') * N * natCeilRoot t N) :=
              Nat.le_trans htr_wc (Nat.mul_le_mul_left _ hak.2.2.1)
            _ = k * K_w * 2 ^ (k + c') * (N * natCeilRoot t N) := by ac_rfl
            _ ≤ k * K_w * 2 ^ (k + c') * ((n + 2) * natCeilRoot t (n + 2)) :=
              Nat.mul_le_mul_left _ hN_root_le
        rw [hs.2.2.2.2.1]
        have hor7_wc : 2 * (orKTC0 7).varCount + 2 * (orKTC0 7).wireCount ≤ 44 := by
          rw [hor7.2.1]; have := hor7.2.2.2.2.2.2.1; omega
        have htop_wc : (TC0MultiCircuit.mk n top.1 top.2).wireCount ≤ treeM.wireCount + 44 := by
          have hb2 : (TC0MultiCircuit.mk n top.1 top.2).wireCount ≤
              treeM.wireCount + (2 * (orKTC0 7).varCount + 2 * (orKTC0 7).wireCount) := by
            rw [← Nat.add_assoc]; exact hb_top.2
          exact Nat.le_trans hb2 (Nat.add_le_add_left hor7_wc _)
        have h45 : 44 ≤ 45 * ((n + 2) * natCeilRoot t (n + 2)) :=
          Nat.le_trans (by decide : 44 ≤ 45)
            (Nat.le_mul_of_pos_right 45 (Nat.mul_pos (by omega) hr_pos))
        rw [Nat.mul_assoc B_w]; dsimp only [B_w]; rw [Nat.add_mul]
        exact Nat.le_trans htop_wc (Nat.add_le_add htr_le h45)
      · rw [hs.2.2.2.2.2.1]
        have htop_wt : (TC0MultiCircuit.mk n top.1 top.2).maxAbsWeight ≤
            max (C (7 * (m + 1))).maxAbsWeight 1 := by
          have hb1 : (TC0MultiCircuit.mk n top.1 top.2).maxAbsWeight =
              max treeM.maxAbsWeight (orKTC0 7).maxAbsWeight := hb_top.1
          rw [hb1]
          exact Nat.max_le.mpr
            ⟨Nat.le_trans htree.2.2.2.2.2.1 hblk.2.2.2.2.2.1,
             Nat.le_trans hor7.2.2.2.2.2.1 (Nat.le_max_right _ _)⟩
        have h5n : 7 * (m + 1) + 2 ≤ 5 * (n + 2) := by omega
        have hC_wt : (C (7 * (m + 1))).maxAbsWeight ≤ A * 5 ^ c' * (n + 2) ^ c' := by
          calc (C (7 * (m + 1))).maxAbsWeight ≤ A * (7 * (m + 1) + 2) ^ c := hwt _
            _ ≤ A * (7 * (m + 1) + 2) ^ c' :=
                Nat.mul_le_mul_left A (Nat.pow_le_pow_right (by omega) (Nat.le_max_left c 1))
            _ ≤ A * (5 * (n + 2)) ^ c' := Nat.mul_le_mul_left A (Nat.pow_le_pow_left h5n c')
            _ = A * 5 ^ c' * (n + 2) ^ c' := by rw [Nat.mul_pow, ← Nat.mul_assoc]
        have h1_wt : 1 ≤ (n + 2) ^ c' := Nat.pow_pos (by omega)
        dsimp only [B_wt]; rw [Nat.add_mul, Nat.one_mul]
        exact Nat.le_trans htop_wt (Nat.max_le.mpr ⟨by omega, by omega⟩)
      · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
        rw [hs.2.2.2.2.2.2 x]
        have hev_top := (appendTC0Subcircuit_eval treeM.gates (orKTC0 7)
          (fun b => .wire (treeM.outputs.getD b 0)) hor7.1 (fun b hb => (htop_in b hb).2) x).2
        dsimp only [TC0MultiCircuit.eval]
        rw [hev_top]
        have h7eq : (orKTC0 7).varCount = treeM.outputs.length := by
          rw [hor7.2.1, htree.2.2.1]
        rw [h7eq, wireForwardWord_eq, show treeM.outputs.map (lookup (tc0EvalGates x treeM.gates [])) =
          treeM.eval x from rfl, hor7.2.2.2.2.2.2.2]
        dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some]
        have htr_ev := htree.2.2.2.2.2.2.2 x
        rw [hk_eq] at htr_ev
        rw [htr_ev]
        exact s5_padded_reduceLayers_any n m k hmod0 hN_le_mk hk C_blk.eval
          hblk.2.2.2.2.2.2.2 x hxlen
  refine ⟨fun ⟨d, A, c, C, hwf, hvc, hdep, hsz, hwt, hev⟩ => ?_,
    fun ⟨d, A, c, C, hwf, hvc, hdep, hwc, hwt, hev⟩ => ?_⟩
  · have hc := hcore d A c 0 C hwf hvc hdep hsz hwt hev
    exact ⟨max c 1 * t * (d + 1) + 1, _, max c 1, buildS5AmpTC0 t (max c 1) C,
      fun n => (hc n).1, fun n => (hc n).2.1, fun n => (hc n).2.2.1,
      fun n => Nat.le_trans (hc n).2.2.2.1
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_left _ (A * 5 ^ max c 1 + 1)))),
      fun n => Nat.le_trans (hc n).2.2.2.2.2.1
        (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)),
      fun n => (hc n).2.2.2.2.2.2⟩
  · have hsz : ∀ n, (C n).gates.length ≤ A * (n + 2) ^ c :=
      fun n => Nat.le_trans (gates_length_le_wireCount (C n)) (hwc n)
    have hc := hcore d A c A C hwf hvc hdep hsz hwt hev
    exact ⟨max c 1 * t * (d + 1) + 1, _, max c 1, buildS5AmpTC0 t (max c 1) C,
      fun n => (hc n).1, fun n => (hc n).2.1, fun n => (hc n).2.2.1,
      fun n => Nat.le_trans ((hc n).2.2.2.2.1 hwc)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))),
      fun n => Nat.le_trans (hc n).2.2.2.2.2.1
        (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)),
      fun n => (hc n).2.2.2.2.2.2⟩

/-- **Allender–Koucký `S_5` Block-Tree Amplification for `ACC⁰[modM]`:**
Given a constant-depth `ACC0Circuit modM` family deciding `wordProblemS5Word` of polynomial size
`O(n^c)`, constructs for EVERY `t ≥ 1` a constant-depth `ACC0Circuit modM` family deciding
`wordProblemS5Word` of near-linear size `O(n · n^{1/t})`. -/
theorem s5_poly_to_near_linear_acc0 {modM t : Nat} (ht : 1 ≤ t)
    (h : InACC0 modM wordProblemS5Word) : InNearLinearACC0 modM t wordProblemS5Word := by
  rcases h with ⟨d, A, c, C, hwf, hvc, hdep, hsz, hev⟩
  let c' := max c 1
  let k := c' * t
  let K_g := 7 + 120 * (14 + A * 16 ^ c') + 2047
  let B_g := k * K_g * 2 ^ (k + c') + 16
  have hc' : 1 ≤ c' := Nat.le_max_right c 1
  have hk : 1 ≤ k := Nat.mul_pos hc' ht
  have hmain : ∀ n : Nat,
      let D := buildS5AmpACC0 t c' C n
      D.WellFormed ∧ D.varCount = n ∧ D.depth ≤ k * (d + 1) + 1 ∧
      D.gates.length ≤ B_g * (n + 2) * natCeilRoot t (n + 2) ∧
      (∀ x ∈ wordsOfLen n, D.eval x = wordProblemS5Word x) := by
    intro n
    have hr_pos : 1 ≤ natCeilRoot t (n + 2) := natCeilRoot_pos ht (by omega)
    dsimp only [buildS5AmpACC0]
    by_cases hbad : (n == 0 || n % 7 != 0) = true
    · simp only [hbad, ↓reduceIte]
      have hwf0 : (constFalseACC0 modM n).WellFormed :=
        ⟨by simp [constFalseACC0], fun ⟨i, hi⟩ => by simp [constFalseACC0] at hi; subst hi; rfl⟩
      have hd0 : (constFalseACC0 modM n).depth = 0 := rfl
      have hs0 : (constFalseACC0 modM n).gates.length = 1 := rfl
      refine ⟨hwf0, rfl, by rw [hd0]; omega, ?_, fun x hx => ?_⟩
      · rw [hs0]
        have h1 : 1 ≤ B_g := by dsimp only [B_g]; omega
        have h2 : 1 ≤ (n + 2) * natCeilRoot t (n + 2) := Nat.mul_pos (by omega) hr_pos
        calc 1 = 1 * 1 := rfl
          _ ≤ B_g * ((n + 2) * natCeilRoot t (n + 2)) := Nat.mul_le_mul h1 h2
          _ = B_g * (n + 2) * natCeilRoot t (n + 2) := (Nat.mul_assoc _ _ _).symm
      · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
        have hev0 : (constFalseACC0 modM n).eval x = false := rfl
        rw [hev0]; dsimp only [wordProblemS5Word]; rw [hxlen]
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hbad
        rcases hbad with rfl | hmod
        · have hx0 := List.eq_nil_of_length_eq_zero hxlen; subst hx0; rfl
        · simp [hmod]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, not_not] at hbad
      obtain ⟨hn0, hmod0⟩ := hbad
      let N := n / 7
      have hn_eq : n = 7 * N := by dsimp only [N]; omega
      have hN : 1 ≤ N := by omega
      have hak := ak_block_power_bound (c := c') (t := t) (N := N) hc' ht hN
      let m := natCeilRoot k N
      have hm_pos : 1 ≤ m := hak.1
      have hN_le_mk : N ≤ m ^ k := hak.2.1
      have hblk := s5BlockMultiACC0_spec m (C (7 * (m + 1))) (hwf _) (hvc _) (hev _)
      let C_blk := s5BlockMultiACC0 m (C (7 * (m + 1)))
      let baseInp (p : Nat) : WireSrc := if p < n then .input p else .const false
      have hk_eq : (k - 1) + 1 = k := by omega
      have hbase : ∀ p < 7 * m ^ ((k - 1) + 1), (baseInp p).valid n 0 := by
        intro p _; dsimp only [baseInp]; split_ifs with hp
        · exact hp
        · trivial
      have htree := composeBlockTreeACC0_spec n 7 m hm_pos C_blk hblk.1 hblk.2.1 hblk.2.2.1
        (k - 1) baseInp hbase
      let treeM := composeBlockTreeACC0 n 7 m C_blk baseInp (k - 1)
      have hor7 := orKACC0_spec modM 7
      have htop_in : ∀ b < (orKACC0 modM 7).varCount,
          (WireSrc.wire (treeM.outputs.getD b 0)).valid n treeM.gates.length ∧
          treeM.outputs.getD b 0 < treeM.gates.length := by
        intro b hb
        have hb' : b < treeM.outputs.length := by rw [htree.2.2.1]; exact hb
        have hlt : treeM.outputs.getD b 0 < treeM.gates.length := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb', Option.getD_some]
          exact htree.1.1 _ (List.getElem_mem hb')
        exact ⟨hlt, hlt⟩
      have hv_top := appendACC0Subcircuit_valid n treeM.gates (orKACC0 modM 7)
        (fun b => .wire (treeM.outputs.getD b 0)) htree.1.2 hor7.1 (fun b hb => (htop_in b hb).1)
      have hds_top := appendACC0Subcircuit_depths treeM.gates.length (k * (d + 1)) (k * (d + 1) + 1)
        treeM.gates (orKACC0 modM 7) (fun b => .wire (treeM.outputs.getD b 0)) (Nat.le_refl _)
        (fun w hw => by
          have hdl := acc0Depths_length treeM.gates
          have hw' : w < (acc0Depths treeM.gates).length := by rw [hdl]; exact hw
          have hmem := List.getElem_mem hw'
          have hle : (acc0Depths treeM.gates).getD w 0 ≤ treeM.depth := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw', Option.getD_some]
            dsimp only [ACC0MultiCircuit.depth]
            suffices hm_le : ∀ (ds : List Nat) (x : Nat), x ∈ ds → x ≤ ds.foldl max 0 from
              hm_le _ _ hmem
            intro ds; induction ds using List.reverseRecOn with
            | nil => intro _ h; cases h
            | append_singleton ds a ih =>
                intro x hx; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                rcases List.mem_append.mp hx with h1 | h1
                · exact Nat.le_trans (ih x h1) (Nat.le_max_left _ _)
                · rw [List.mem_singleton.mp h1]; exact Nat.le_max_right _ _
          have ht_d := htree.2.2.2.1; rw [hk_eq] at ht_d
          exact Nat.le_trans hle (Nat.le_trans ht_d
            (Nat.mul_le_mul_left k (Nat.le_trans hblk.2.2.2.1 (Nat.add_le_add_right (hdep _) 1)))))
        (fun u hu => by
          have ht_d := htree.2.2.2.1; rw [hk_eq] at ht_d
          have hmem_le : u ≤ treeM.depth := by
            dsimp only [ACC0MultiCircuit.depth]
            suffices hm_le : ∀ (ds : List Nat) (x : Nat), x ∈ ds → x ≤ ds.foldl max 0 from hm_le _ u hu
            intro ds; induction ds using List.reverseRecOn with
            | nil => intro _ h; cases h
            | append_singleton ds a ih =>
                intro x hx; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                rcases List.mem_append.mp hx with h1 | h1
                · exact Nat.le_trans (ih x h1) (Nat.le_max_left _ _)
                · rw [List.mem_singleton.mp h1]; exact Nat.le_max_right _ _
          have := Nat.le_trans hmem_le (Nat.le_trans ht_d
            (Nat.mul_le_mul_left k (Nat.le_trans hblk.2.2.2.1 (Nat.add_le_add_right (hdep _) 1))))
          omega)
        (by have := hor7.2.2.2.1; omega) (fun b hb => (htop_in b hb).2)
      let top := appendACC0Subcircuit treeM.gates (orKACC0 modM 7)
        (fun b => .wire (treeM.outputs.getD b 0))
      have hs := ACC0MultiCircuit.toSingle_spec (m := modM) ⟨n, top.1, top.2⟩ ⟨hv_top.1, hv_top.2.1⟩
        (by rw [hv_top.2.2.2, hor7.2.2.1])
      have h16m : 7 * (m + 1) + 2 ≤ 16 * m := by omega
      have hpow16 : (7 * (m + 1) + 2) ^ c ≤ 16 ^ c' * m ^ c' := by
        calc (7 * (m + 1) + 2) ^ c ≤ (7 * (m + 1) + 2) ^ c' :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_left c 1)
          _ ≤ (16 * m) ^ c' := Nat.pow_le_pow_left h16m c'
          _ = 16 ^ c' * m ^ c' := Nat.mul_pow 16 m c'
      have hm_le_mc : m ≤ m ^ c' := by
        calc m = m ^ 1 := (Nat.pow_one m).symm
          _ ≤ m ^ c' := Nat.pow_le_pow_right hm_pos hc'
      have h1_le_mc : 1 ≤ m ^ c' := Nat.pow_pos hm_pos
      have hm_exp_eq : m ^ (k - 1) * m ^ c' = m ^ (k + c' - 1) := by
        rw [← Nat.pow_add, show (k - 1) + c' = k + c' - 1 by omega]
      have hN_root_le : N * natCeilRoot t N ≤ (n + 2) * natCeilRoot t (n + 2) :=
        Nat.mul_le_mul (by omega) (natCeilRoot_mono ht (by omega))
      refine ⟨hs.1, rfl, ?_, ?_, fun x hx => ?_⟩
      · change (acc0Depths top.1).foldl max 0 ≤ k * (d + 1) + 1
        exact foldl_max_le_of_mem _ id 0 _ (Nat.zero_le _) fun u hu => hds_top.2 u hu
      · have hblk_sz : C_blk.varCount + C_blk.size ≤ K_g * m ^ c' := by
          rw [hblk.2.1, hblk.2.2.2.2.1]
          have hCg : (C (7 * (m + 1))).gates.length ≤ A * 16 ^ c' * m ^ c' := by
            calc (C (7 * (m + 1))).gates.length ≤ A * (7 * (m + 1) + 2) ^ c := hsz _
              _ ≤ A * (16 ^ c' * m ^ c') := Nat.mul_le_mul_left A hpow16
              _ = A * 16 ^ c' * m ^ c' := (Nat.mul_assoc _ _ _).symm
          have h7m1 : 7 * (m + 1) ≤ 14 * m ^ c' := by have := Nat.mul_le_mul_left 14 hm_le_mc; omega
          have h7m : 7 * m ≤ 7 * m ^ c' := Nat.mul_le_mul_left 7 hm_le_mc
          have h2047 : 2047 ≤ 2047 * m ^ c' := by have := Nat.mul_le_mul_left 2047 h1_le_mc; omega
          have h120 : 120 * (7 * (m + 1) + (C (7 * (m + 1))).gates.length) ≤
              120 * (14 + A * 16 ^ c') * m ^ c' := by
            rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left 120
            rw [Nat.add_mul]; exact Nat.add_le_add h7m1 hCg
          dsimp only [K_g]; rw [Nat.add_mul, Nat.add_mul, ← Nat.add_assoc]
          exact Nat.add_le_add (Nat.add_le_add h7m h120) h2047
        have htr_sz : treeM.size ≤ k * K_g * m ^ (k + c' - 1) := by
          have ht_s := htree.2.2.2.2.1; rw [hk_eq] at ht_s
          calc treeM.size ≤ k * m ^ (k - 1) * (K_g * m ^ c') :=
              Nat.le_trans ht_s (Nat.mul_le_mul_left _ hblk_sz)
            _ = k * K_g * (m ^ (k - 1) * m ^ c') := by ac_rfl
            _ = k * K_g * m ^ (k + c' - 1) := by rw [hm_exp_eq]
        have htr_le : treeM.size ≤ k * K_g * 2 ^ (k + c') * ((n + 2) * natCeilRoot t (n + 2)) := by
          calc treeM.size ≤ k * K_g * (2 ^ (k + c') * N * natCeilRoot t N) :=
              Nat.le_trans htr_sz (Nat.mul_le_mul_left _ hak.2.2.1)
            _ = k * K_g * 2 ^ (k + c') * (N * natCeilRoot t N) := by ac_rfl
            _ ≤ k * K_g * 2 ^ (k + c') * ((n + 2) * natCeilRoot t (n + 2)) :=
              Nat.mul_le_mul_left _ hN_root_le
        change top.1.length ≤ B_g * (n + 2) * natCeilRoot t (n + 2)
        have htop_len : top.1.length = treeM.size + 15 := by
          rw [hv_top.2.2.1, hor7.2.1]
          have hs7 : (orKACC0 modM 7).gates.length = 8 := hor7.2.2.2.2.1
          rw [hs7]; dsimp only [ACC0MultiCircuit.size]
        rw [htop_len]
        have h16 : 15 ≤ 16 * ((n + 2) * natCeilRoot t (n + 2)) :=
          Nat.le_trans (by decide : 15 ≤ 16)
            (Nat.le_mul_of_pos_right 16 (Nat.mul_pos (by omega) hr_pos))
        rw [Nat.mul_assoc B_g]; dsimp only [B_g]; rw [Nat.add_mul]
        exact Nat.add_le_add htr_le h16
      · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
        rw [hs.2.2.2.2 x]
        have hev_top := (appendACC0Subcircuit_eval treeM.gates (orKACC0 modM 7)
          (fun b => .wire (treeM.outputs.getD b 0)) hor7.1 (fun b hb => (htop_in b hb).2) x).2
        dsimp only [ACC0MultiCircuit.eval]
        rw [hev_top]
        have h7eq : (orKACC0 modM 7).varCount = treeM.outputs.length := by
          rw [hor7.2.1, htree.2.2.1]
        rw [h7eq, wireForwardWord_eq,
          show treeM.outputs.map (lookup (acc0EvalGates modM x treeM.gates [])) = treeM.eval x from rfl,
          hor7.2.2.2.2.2]
        dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some]
        have htr_ev := htree.2.2.2.2.2 x
        rw [hk_eq] at htr_ev
        rw [htr_ev]
        exact s5_padded_reduceLayers_any n m k hmod0 hN_le_mk hk C_blk.eval
          hblk.2.2.2.2.2 x hxlen
  exact ⟨k * (d + 1) + 1, B_g, buildS5AmpACC0 t c' C,
    fun n => (hmain n).1, fun n => (hmain n).2.1, fun n => (hmain n).2.2.1,
    fun n => (hmain n).2.2.2.1, fun n => (hmain n).2.2.2.2⟩

/-! ### 2.2: Direct Horizontal Tree-Slice Amplification for Canonical `bfvpWord` -/

private theorem treeBits_mono {a b : Nat} (hle : a ≤ b) : treeBits a ≤ treeBits b := by
  have ha := treeBits_add_two a
  have hb := treeBits_add_two b
  have hp : 3 * 2 ^ a ≤ 3 * 2 ^ b := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) hle)
  omega

private theorem bfvpWord_of_length_eq (h : Nat) (w : Word) (hw : w.length = treeBits h) :
    bfvpWord w = evalTreeBits h w 0 := by
  dsimp only [bfvpWord]
  simp [hw, bfvpHeight_treeBits]

private theorem treeSubtreeOffset_comp :
    ∀ (a s b off idx u : Nat), idx < 2 ^ a → u < 2 ^ s →
      treeSubtreeOffset s b (treeSubtreeOffset a (s + b) off idx) u =
        treeSubtreeOffset (a + s) b off (idx * 2 ^ s + u)
  | 0, _, _, _, idx, _, hidx, _ => by
      have hz : idx = 0 := by simpa using hidx
      subst hz; simp [treeSubtreeOffset]
  | a + 1, s, b, off, idx, u, hidx, hu => by
      have ha_add : a + 1 + s = (a + s) + 1 := by omega
      rw [ha_add]
      dsimp only [treeSubtreeOffset]
      by_cases hlt : idx < 2 ^ a
      · have hprod : idx * 2 ^ s + u < 2 ^ (a + s) := by
          rw [Nat.pow_add]
          have h1 : (idx + 1) * 2 ^ s ≤ 2 ^ a * 2 ^ s := Nat.mul_le_mul_right _ hlt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        simp only [hlt, hprod, ↓reduceIte]
        exact treeSubtreeOffset_comp a s b (off + 2) idx u hlt hu
      · have hge : ¬ (idx * 2 ^ s + u < 2 ^ (a + s)) := by
          rw [Nat.pow_add]
          have h1 : 2 ^ a * 2 ^ s ≤ idx * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
          omega
        have hidx' : idx - 2 ^ a < 2 ^ a := by rw [Nat.pow_succ, Nat.mul_two] at hidx; omega
        have hsub : (idx - 2 ^ a) * 2 ^ s + u = idx * 2 ^ s + u - 2 ^ (a + s) := by
          rw [Nat.pow_add, Nat.sub_mul]
          have h1 : 2 ^ a * 2 ^ s ≤ idx * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
          omega
        have htb : treeBits (a + (s + b)) = treeBits (a + s + b) :=
          congrArg treeBits (Nat.add_assoc a s b).symm
        simp only [hlt, hge, ↓reduceIte, htb, ← hsub]
        exact treeSubtreeOffset_comp a s b (off + 2 + treeBits (a + s + b)) (idx - 2 ^ a) u hidx' hu

private def topTreeWireSrc (a b off leafBase : Nat) (leafWires : List Nat) (j : Nat) : WireSrc :=
  match (topTreeLayout a b off leafBase).getD j (.inl 0) with
  | .inl bitIdx => .input bitIdx
  | .inr leafIdx => .wire (leafWires.getD leafIdx 0)

private theorem topTreeWireSrc_valid {n preLen a b off leafBase : Nat} {leafWires : List Nat}
    (hoff : off + treeBits (a + b) ≤ n) (hleaf_len : leafBase + 2 ^ a ≤ leafWires.length)
    (hleaf_lt : ∀ o ∈ leafWires, o < preLen) {j : Nat} (hj : j < treeBits a) :
    (topTreeWireSrc a b off leafBase leafWires j).valid n preLen ∧
    (match topTreeWireSrc a b off leafBase leafWires j with | .wire w => w < preLen | _ => True) := by
  let lay := topTreeLayout a b off leafBase
  have hll : j < lay.length := by dsimp only [lay]; rw [topTreeLayout_length]; exact hj
  let e : Nat ⊕ Nat := lay[j]'hll
  have hget : (topTreeLayout a b off leafBase).getD j (.inl 0) = e := by
    change lay.getD j (.inl 0) = e
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hll, Option.getD_some]
  have hmem : e ∈ topTreeLayout a b off leafBase := List.getElem_mem hll
  have hv_e := topTreeLayout_valid a b off leafBase e hmem
  dsimp only [topTreeWireSrc]; rw [hget]
  rcases he : e with bitIdx | leafIdx
  · rw [he] at hv_e; dsimp only [WireSrc.valid]; exact ⟨by omega, trivial⟩
  · rw [he] at hv_e
    have hli : leafIdx < leafWires.length := by omega
    have hlt : leafWires.getD leafIdx 0 < preLen := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli, Option.getD_some]
      exact hleaf_lt _ (List.getElem_mem hli)
    exact ⟨hlt, hlt⟩

private theorem evalWireSrcWord_topTreeWireSrc (a b off leafBase : Nat) (leafWires : List Nat)
    (hleaf_len : leafBase + 2 ^ a ≤ leafWires.length) (x vals : Word) :
    evalWireSrcWord x vals (treeBits a) (topTreeWireSrc a b off leafBase leafWires) =
      evalTopTreeLayout a b off leafBase x (leafWires.map (lookup vals)) := by
  apply List.ext_getElem?; intro j
  by_cases hj : j < treeBits a
  · let lay := topTreeLayout a b off leafBase
    have hll : j < lay.length := by dsimp only [lay]; rw [topTreeLayout_length]; exact hj
    let e : Nat ⊕ Nat := lay[j]'hll
    have hget : (topTreeLayout a b off leafBase).getD j (.inl 0) = e := by
      change lay.getD j (.inl 0) = e
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hll, Option.getD_some]
    have hmem : e ∈ topTreeLayout a b off leafBase := List.getElem_mem hll
    have hv_e := topTreeLayout_valid a b off leafBase e hmem
    dsimp only [evalWireSrcWord, evalTopTreeLayout]
    rw [List.getElem?_map, List.getElem?_range hj, Option.map_some,
      List.getElem?_map, List.getElem?_eq_getElem hll, Option.map_some]
    congr 1
    dsimp only [topTreeWireSrc]; rw [hget]
    change _ = match e with | .inl idx => lookup x idx | .inr k => lookup (leafWires.map (lookup vals)) k
    rcases he : e with bitIdx | leafIdx
    · rfl
    · rw [he] at hv_e
      have hli : leafIdx < leafWires.length := by omega
      dsimp only [WireSrc.eval, lookup]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli, Option.getD_some,
        List.getElem?_map, List.getElem?_eq_getElem hli, Option.map_some, Option.getD_some]; rfl
  · dsimp only [evalWireSrcWord, evalTopTreeLayout]
    rw [List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by rw [List.length_map, topTreeLayout_length]; omega)]

private def idUnitTC0 : TC0MultiCircuit := ⟨1, [.input 0], [0]⟩

private theorem idUnitTC0_wf : idUnitTC0.WellFormed :=
  ⟨fun o ho => by rw [List.mem_singleton.mp ho]; decide,
   fun ⟨i, _⟩ => by match i with | 0 => rfl⟩

private def idUnitACC0 (m : Nat) : ACC0MultiCircuit m := ⟨1, [.input 0], [0]⟩

private theorem idUnitACC0_wf (m : Nat) : (idUnitACC0 m).WellFormed :=
  ⟨fun o ho => by rw [List.mem_singleton.mp ho]; dsimp only [idUnitACC0, List.length_singleton]; omega,
   fun ⟨i, _⟩ => by match i with | 0 => rfl⟩

/-- Iterated `j`-stage horizontal bottom-up height-peeling layer builder for `bfvpWord` in `TC⁰`. -/
def peelBfvpLayersTC0 (h s : Nat) (C_s : TC0Circuit) : Nat → List TC0GateOp × List Nat
  | 0 => replicateLayerTC0 (2 ^ h) [] idUnitTC0 (fun idx _ => .input (treeSubtreeOffset h 0 0 idx))
  | j + 1 =>
      let prev := peelBfvpLayersTC0 h s C_s j
      let remJ := h - (j + 1) * s
      replicateLayerTC0 (2 ^ remJ) prev.1 (TC0Circuit.toMulti C_s)
        (fun idx q => topTreeWireSrc s (j * s) (treeSubtreeOffset remJ (s + j * s) 0 idx)
          (idx * 2 ^ s) prev.2 q)

private theorem peelBfvpLayersTC0_spec (h s d : Nat) (C_s : TC0Circuit)
    (hCs_wf : C_s.WellFormed) (hCs_vc : C_s.varCount = treeBits s) (hCs_d : C_s.depth ≤ d)
    (hCs_ev : ∀ w ∈ wordsOfLen (treeBits s), C_s.eval w = bfvpWord w) :
    ∀ j : Nat, j * s ≤ h →
      let res := peelBfvpLayersTC0 h s C_s j
      (∀ o ∈ res.2, o < res.1.length) ∧
      (∀ idx : Fin res.1.length, (res.1[idx.val]).valid (treeBits h) idx.val = true) ∧
      res.2.length = 2 ^ (h - j * s) ∧
      (∀ u ∈ tc0Depths res.1, u ≤ j * d) ∧
      res.1.length ≤ 2 * 2 ^ h + j * 2 ^ h * (treeBits s + C_s.gates.length) ∧
      (TC0MultiCircuit.mk 0 res.1 []).maxAbsWeight ≤ C_s.maxAbsWeight ∧
      (TC0MultiCircuit.mk 0 res.1 []).wireCount ≤
        4 * 2 ^ h + j * 2 ^ h * (2 * treeBits s + 2 * tc0WireCount C_s) ∧
      (∀ (x : Word) (idx : Nat), idx < 2 ^ (h - j * s) →
        lookup (res.2.map (lookup (tc0EvalGates x res.1 []))) idx =
          evalTreeBits (j * s) x (treeSubtreeOffset (h - j * s) (j * s) 0 idx)) := by
  intro j
  induction j with
  | zero =>
      intro _
      dsimp only [peelBfvpLayersTC0]
      have hin0 : ∀ idx < 2 ^ h, ∀ q < idUnitTC0.varCount,
          (WireSrc.input (treeSubtreeOffset h 0 0 idx)).valid (treeBits h) 0 := by
        intro idx hidx _ _
        have hb := treeSubtreeOffset_bound h 0 0 idx hidx
        rw [Nat.add_zero] at hb
        dsimp only [WireSrc.valid]; dsimp only [treeBits] at hb; omega
      have h0 := replicateLayerTC0_spec (treeBits h) (2 ^ h) 0 [] idUnitTC0
        (fun idx _ => .input (treeSubtreeOffset h 0 0 idx))
        (fun idx => absurd idx.isLt (Nat.not_lt_zero _)) (fun _ hm => by simp [tc0Depths] at hm)
        idUnitTC0_wf hin0
      let res0 := replicateLayerTC0 (2 ^ h) [] idUnitTC0
        (fun idx _ => .input (treeSubtreeOffset h 0 0 idx))
      have hout0 : res0.2.length = 2 ^ h := by
        have h1 : idUnitTC0.outputs.length = 1 := rfl
        have h2 := h0.2.2.2.1; rw [h1, Nat.mul_one] at h2; exact h2
      refine ⟨h0.1, h0.2.1, by simpa using hout0,
        fun u hu => by
          have hd0 : idUnitTC0.depth = 0 := rfl
          have h1 := h0.2.2.2.2.1 u hu; rw [hd0] at h1; omega,
        by
          have h1 : idUnitTC0.varCount + idUnitTC0.gates.length = 2 := rfl
          have h2 := h0.2.2.1; rw [h1, List.length_nil, Nat.zero_add, Nat.mul_comm] at h2
          simp [h2],
        Nat.le_trans h0.2.2.2.2.2.1 (Nat.zero_le _),
        by
          have h1 : 2 * idUnitTC0.varCount + 2 * idUnitTC0.wireCount = 4 := rfl
          have hz : (TC0MultiCircuit.mk 0 [] []).wireCount = 0 := rfl
          have h2 := h0.2.2.2.2.2.2.1
          rw [hz, Nat.zero_add, h1, Nat.mul_comm] at h2; simp [h2],
        fun x idx hidx => ?_⟩
      simp only [Nat.zero_mul, Nat.sub_zero] at hidx ⊢
      have hmap : res0.2.map (lookup (tc0EvalGates x res0.1 [])) =
          ((List.range (2 ^ h)).map fun k => [lookup x (treeSubtreeOffset h 0 0 k)]).flatten :=
        (h0.2.2.2.2.2.2.2 x).2
      rw [flatten_singleton_map] at hmap
      rw [hmap]
      dsimp only [lookup, evalTreeBits]
      rw [List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
  | succ j ih =>
      intro hjs
      dsimp only [peelBfvpLayersTC0]
      have hj_le : j * s ≤ h := Nat.le_trans (Nat.mul_le_mul_right s (Nat.le_succ j)) hjs
      have hprev := ih hj_le
      let prev := peelBfvpLayersTC0 h s C_s j
      let remJ := h - (j + 1) * s
      have hrem_prev : h - j * s = remJ + s := by
        dsimp only [remJ]; rw [Nat.succ_mul] at hjs ⊢; omega
      have hrem_tot : remJ + (s + j * s) = h := by
        dsimp only [remJ]; rw [Nat.succ_mul] at hjs ⊢; omega
      have hcm := toMultiTC0_spec C_s hCs_wf
      have hinp : ∀ idx < 2 ^ remJ, ∀ q < (TC0Circuit.toMulti C_s).varCount,
          (topTreeWireSrc s (j * s) (treeSubtreeOffset remJ (s + j * s) 0 idx)
            (idx * 2 ^ s) prev.2 q).valid (treeBits h) prev.1.length := by
        intro idx hidx q hq
        rw [hcm.2.1, hCs_vc] at hq
        have hoff : treeSubtreeOffset remJ (s + j * s) 0 idx + treeBits (s + j * s) ≤ treeBits h := by
          have hb := treeSubtreeOffset_bound remJ (s + j * s) 0 idx hidx
          rw [Nat.zero_add, hrem_tot] at hb; exact hb
        have hll : idx * 2 ^ s + 2 ^ s ≤ prev.2.length := by
          rw [hprev.2.2.1, hrem_prev, Nat.pow_add]
          have h1 : (idx + 1) * 2 ^ s ≤ 2 ^ remJ * 2 ^ s := Nat.mul_le_mul_right _ hidx
          rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
        exact (topTreeWireSrc_valid hoff hll hprev.1 hq).1
      have hrep := replicateLayerTC0_spec (treeBits h) (2 ^ remJ) (j * d) prev.1
        (TC0Circuit.toMulti C_s)
        (fun idx q => topTreeWireSrc s (j * s) (treeSubtreeOffset remJ (s + j * s) 0 idx)
          (idx * 2 ^ s) prev.2 q)
        hprev.2.1 hprev.2.2.2.1 hcm.1 hinp
      let res := replicateLayerTC0 (2 ^ remJ) prev.1 (TC0Circuit.toMulti C_s)
        (fun idx q => topTreeWireSrc s (j * s) (treeSubtreeOffset remJ (s + j * s) 0 idx)
          (idx * 2 ^ s) prev.2 q)
      have hpow_le : 2 ^ remJ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by dsimp only [remJ]; omega)
      refine ⟨hrep.1, hrep.2.1,
        by have h1 := hrep.2.2.2.1; rw [hcm.2.2.1, Nat.mul_one] at h1; exact h1,
        fun u hu => by
          have h1 := hrep.2.2.2.2.1 u hu
          rw [hcm.2.2.2.1] at h1; rw [Nat.succ_mul]; have := hCs_d; omega,
        by
          have h1 : res.1.length = prev.1.length + 2 ^ remJ * (treeBits s + C_s.gates.length) := by
            have hr := hrep.2.2.1; rw [hcm.2.1, hCs_vc] at hr; exact hr
          have h2 : 2 ^ remJ * (treeBits s + C_s.gates.length) ≤
              2 ^ h * (treeBits s + C_s.gates.length) := Nat.mul_le_mul_right _ hpow_le
          have h3 := hprev.2.2.2.2.1
          calc res.1.length
              = prev.1.length + 2 ^ remJ * (treeBits s + C_s.gates.length) := h1
            _ ≤ (2 * 2 ^ h + j * 2 ^ h * (treeBits s + C_s.gates.length)) +
                  2 ^ h * (treeBits s + C_s.gates.length) := Nat.add_le_add h3 h2
            _ = 2 * 2 ^ h + (j + 1) * 2 ^ h * (treeBits s + C_s.gates.length) := by
                  rw [Nat.add_assoc, Nat.succ_mul j, Nat.add_mul],
        by
          have h1 := hrep.2.2.2.2.2.1
          rw [hcm.2.2.2.2.2.2.1] at h1
          exact Nat.le_trans h1 (Nat.max_le.mpr ⟨hprev.2.2.2.2.2.1, Nat.le_refl _⟩),
        by
          have h1 : (TC0MultiCircuit.mk 0 res.1 []).wireCount ≤
              (TC0MultiCircuit.mk 0 prev.1 []).wireCount +
                2 ^ remJ * (2 * treeBits s + 2 * tc0WireCount C_s) := by
            have hr := hrep.2.2.2.2.2.2.1; rw [hcm.2.1, hCs_vc, hcm.2.2.2.2.2.1] at hr; exact hr
          have h2 : 2 ^ remJ * (2 * treeBits s + 2 * tc0WireCount C_s) ≤
              2 ^ h * (2 * treeBits s + 2 * tc0WireCount C_s) := Nat.mul_le_mul_right _ hpow_le
          have h3 := hprev.2.2.2.2.2.2.1
          calc (TC0MultiCircuit.mk 0 res.1 []).wireCount
              ≤ (TC0MultiCircuit.mk 0 prev.1 []).wireCount +
                  2 ^ remJ * (2 * treeBits s + 2 * tc0WireCount C_s) := h1
            _ ≤ (4 * 2 ^ h + j * 2 ^ h * (2 * treeBits s + 2 * tc0WireCount C_s)) +
                  2 ^ h * (2 * treeBits s + 2 * tc0WireCount C_s) := Nat.add_le_add h3 h2
            _ = 4 * 2 ^ h + (j + 1) * 2 ^ h * (2 * treeBits s + 2 * tc0WireCount C_s) := by
                  rw [Nat.add_assoc, Nat.succ_mul j, Nat.add_mul],
        fun x idx hidx => ?_⟩
      have hmap : res.2.map (lookup (tc0EvalGates x res.1 [])) =
          ((List.range (2 ^ remJ)).map fun k =>
            [C_s.eval (evalWireSrcWord x (tc0EvalGates x prev.1 []) (treeBits s)
              (topTreeWireSrc s (j * s) (treeSubtreeOffset remJ (s + j * s) 0 k)
                (k * 2 ^ s) prev.2))]).flatten := by
        have hm := (hrep.2.2.2.2.2.2.2 x).2
        rw [hcm.2.1, hCs_vc] at hm; exact hm
      rw [flatten_singleton_map] at hmap
      rw [hmap]
      dsimp only [lookup]
      rw [List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
      have hll : idx * 2 ^ s + 2 ^ s ≤ prev.2.length := by
        rw [hprev.2.2.1, hrem_prev, Nat.pow_add]
        have h1 : (idx + 1) * 2 ^ s ≤ 2 ^ remJ * 2 ^ s := Nat.mul_le_mul_right _ hidx
        rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
      rw [evalWireSrcWord_topTreeWireSrc s (j * s) _ (idx * 2 ^ s) prev.2 hll x
        (tc0EvalGates x prev.1 []),
        hCs_ev _ ((mem_wordsOfLen_iff _ _).mpr (evalTopTreeLayout_length _ _ _ _ _ _)),
        bfvpWord_of_length_eq s _ (evalTopTreeLayout_length _ _ _ _ _ _)]
      have hblk := evalTreeBits_block_compose s (j * s)
        (treeSubtreeOffset remJ (s + j * s) 0 idx) (idx * 2 ^ s) x
        (prev.2.map (lookup (tc0EvalGates x prev.1 [])))
        (fun u hu => by
          have hu_tot : idx * 2 ^ s + u < 2 ^ (h - j * s) := by
            rw [hrem_prev, Nat.pow_add]
            have h1 : (idx + 1) * 2 ^ s ≤ 2 ^ remJ * 2 ^ s := Nat.mul_le_mul_right _ hidx
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          rw [hprev.2.2.2.2.2.2.2 x (idx * 2 ^ s + u) hu_tot, hrem_prev]
          exact (congrArg (evalTreeBits (j * s) x)
            (treeSubtreeOffset_comp remJ s (j * s) 0 idx u hidx hu)).symm)
      have hsj : s + j * s = (j + 1) * s := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hblk, hsj]

private def buildBfvpAmpTC0 (t c' : Nat) (C : Nat → TC0Circuit) (n : Nat) : TC0Circuit :=
  let h := bfvpHeight n
  if treeBits h != n then
    constFalseTC0 n
  else
    let k := c' * t
    let s := h / k
    let rem := h - k * s
    let layers := peelBfvpLayersTC0 h s (C (treeBits s)) k
    let top := appendTC0Subcircuit layers.1 (TC0Circuit.toMulti (C (treeBits rem)))
      (topTreeWireSrc rem (k * s) 0 0 layers.2)
    (TC0MultiCircuit.mk n top.1 top.2).toSingle

/-- **Direct Horizontal Tree-Slice `TC⁰` Amplification for `bfvpWord` (Gates & Wires):**
Given a constant-depth `TC0Circuit` family deciding `bfvpWord` of polynomial gate/wire size,
constructs for EVERY `t ≥ 1` a constant-depth `TC0Circuit` family deciding `bfvpWord` of size
`O(n · n^{1/t})` directly via `(c' * t)`-band horizontal tree slicing! -/
theorem bfvp_poly_to_near_linear_tc0 {t : Nat} (ht : 1 ≤ t) :
    (InTC0 bfvpWord → InNearLinearTC0 t bfvpWord) ∧
    (InTC0Wires bfvpWord → InNearLinearTC0Wires t bfvpWord) := by
  have hcore : ∀ (d A c W : Nat) (C : Nat → TC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) → (∀ n, (C n).depth ≤ d) →
      (∀ n, (C n).gates.length ≤ A * (n + 2) ^ c) →
      (∀ n, (C n).maxAbsWeight ≤ A * (n + 2) ^ c) →
      (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = bfvpWord x) →
      let c' := max c 1
      let k := c' * t
      let B_g := 2 + k * (3 + A * 3 ^ c') + (3 * 2 ^ k + A * (3 * 2 ^ k) ^ c') + 1
      let B_w := 4 + k * (6 + 2 * W * 3 ^ c') + (6 * 2 ^ k + 2 * W * (3 * 2 ^ k) ^ c') + 1
      ∀ n : Nat,
        let D := buildBfvpAmpTC0 t c' C n
        D.WellFormed ∧ D.varCount = n ∧ D.depth ≤ (k + 1) * d ∧
        D.gates.length ≤ B_g * (n + 2) * natCeilRoot t (n + 2) ∧
        ((∀ m', tc0WireCount (C m') ≤ W * (m' + 2) ^ c) →
          tc0WireCount D ≤ B_w * (n + 2) * natCeilRoot t (n + 2)) ∧
        D.maxAbsWeight ≤ (A + 1) * (n + 2) ^ c ∧
        (∀ x ∈ wordsOfLen n, D.eval x = bfvpWord x) := by
    intro d A c W C hwf hvc hdep hsz hwt hev c' k B_g B_w n
    have hc' : 1 ≤ c' := Nat.le_max_right c 1
    have hk : 1 ≤ k := Nat.mul_pos hc' ht
    have hr_pos : 1 ≤ natCeilRoot t (n + 2) := natCeilRoot_pos ht (by omega)
    have hprod_pos : 1 ≤ (n + 2) * natCeilRoot t (n + 2) := Nat.mul_pos (by omega) hr_pos
    dsimp only [buildBfvpAmpTC0]
    by_cases hbad : (treeBits (bfvpHeight n) != n) = true
    · simp only [hbad, ↓reduceIte]
      have hwf0 : (constFalseTC0 n).WellFormed :=
        ⟨by simp [constFalseTC0], fun ⟨i, hi⟩ => by simp [constFalseTC0] at hi; subst hi; rfl⟩
      refine ⟨hwf0, rfl, Nat.zero_le _, ?_, fun _ => ?_, Nat.zero_le _, fun x hx => ?_⟩
      · change 1 ≤ _
        rw [Nat.mul_assoc B_g]
        exact Nat.le_trans (show 1 ≤ B_g by dsimp only [B_g]; omega)
          (Nat.le_mul_of_pos_right B_g hprod_pos)
      · change 1 ≤ _
        rw [Nat.mul_assoc B_w]
        exact Nat.le_trans (show 1 ≤ B_w by dsimp only [B_w]; omega)
          (Nat.le_mul_of_pos_right B_w hprod_pos)
      · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
        change false = bfvpWord x
        dsimp only [bfvpWord]; rw [hxlen]
        have hne : ¬ (treeBits (bfvpHeight n) == n) = true := by
          simp only [bne_iff_ne, ne_eq, beq_iff_eq] at hbad ⊢; exact hbad
        simp [hne]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      let h := bfvpHeight n
      have hn_tb : treeBits h = n := by
        simp only [bne_iff_ne, ne_eq, not_not] at hbad; exact hbad
      have hn2 : n + 2 = 3 * 2 ^ h := by rw [← hn_tb]; exact treeBits_add_two h
      have h2h_le : 2 ^ h ≤ n + 2 := by omega
      let s := h / k
      let rem := h - k * s
      have hks_le : k * s ≤ h := Nat.mul_div_le h k
      have hs_le_h : s ≤ h :=
        Nat.le_trans (Nat.le_mul_of_pos_left s hk) hks_le
      have hrem_lt_k : rem < k := by
        have hdm := Nat.div_add_mod h k
        have hlt := Nat.mod_lt h hk
        dsimp only [rem, s]; omega
      have hrem_le_h : rem ≤ h := by dsimp only [rem]; omega
      have hrem_tot : rem + k * s = h := by dsimp only [rem]; omega
      have hlay := peelBfvpLayersTC0_spec h s d (C (treeBits s))
        (hwf _) (hvc _) (hdep _) (hev _) k hks_le
      let layers := peelBfvpLayersTC0 h s (C (treeBits s)) k
      have hcm_top := toMultiTC0_spec (C (treeBits rem)) (hwf _)
      have htop_in : ∀ q < (TC0Circuit.toMulti (C (treeBits rem))).varCount,
          (topTreeWireSrc rem (k * s) 0 0 layers.2 q).valid n layers.1.length ∧
          (match topTreeWireSrc rem (k * s) 0 0 layers.2 q with
            | .wire w => w < layers.1.length | _ => True) := by
        intro q hq
        rw [hcm_top.2.1, hvc _] at hq
        have hoff : 0 + treeBits (rem + k * s) ≤ n := by rw [Nat.zero_add, hrem_tot, hn_tb]
        have hll : 0 + 2 ^ rem ≤ layers.2.length := by rw [Nat.zero_add, hlay.2.2.1]
        exact topTreeWireSrc_valid hoff hll hlay.1 hq
      have hv_lay : ∀ idx : Fin layers.1.length, (layers.1[idx.val]).valid n idx.val = true := by
        intro idx; have hv := hlay.2.1 idx; rwa [hn_tb] at hv
      have hv_top := appendTC0Subcircuit_valid n layers.1 (TC0Circuit.toMulti (C (treeBits rem)))
        (topTreeWireSrc rem (k * s) 0 0 layers.2) hv_lay hcm_top.1 (fun q hq => (htop_in q hq).1)
      have hds_top := appendTC0Subcircuit_depths layers.1.length (k * d) ((k + 1) * d)
        layers.1 (TC0Circuit.toMulti (C (treeBits rem)))
        (topTreeWireSrc rem (k * s) 0 0 layers.2) (Nat.le_refl _)
        (fun w hw => by
          have hdl := tc0Depths_length layers.1
          have hw' : w < (tc0Depths layers.1).length := by rw [hdl]; exact hw
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw', Option.getD_some]
          exact hlay.2.2.2.1 _ (List.getElem_mem hw'))
        (fun u hu => Nat.le_trans (hlay.2.2.2.1 u hu)
          (by rw [Nat.succ_mul]; exact Nat.le_add_right _ _))
        (by rw [hcm_top.2.2.2.1, Nat.succ_mul]; exact Nat.add_le_add_left (hdep _) _)
        (fun q hq => (htop_in q hq).2)
      have hb_top := appendTC0Subcircuit_bounds layers.1 (TC0Circuit.toMulti (C (treeBits rem)))
        (topTreeWireSrc rem (k * s) 0 0 layers.2)
      let top := appendTC0Subcircuit layers.1 (TC0Circuit.toMulti (C (treeBits rem)))
        (topTreeWireSrc rem (k * s) 0 0 layers.2)
      have hs_single := TC0MultiCircuit.toSingle_spec ⟨n, top.1, top.2⟩ ⟨hv_top.1, hv_top.2.1⟩
        (by rw [hv_top.2.2.2, hcm_top.2.2.1])
      -- Key root bound `2 ^ (c' * s) ≤ natCeilRoot t (n + 2)`:
      have h2cs_root : 2 ^ (c' * s) ≤ natCeilRoot t (n + 2) := by
        apply le_of_pow_le_pow ht
        rw [← Nat.pow_mul, show c' * s * t = k * s by dsimp only [k]; ac_rfl]
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hks_le)
          (Nat.le_trans h2h_le (le_pow_natCeilRoot ht (n + 2)))
      have h2s_le : 2 ^ s ≤ 2 ^ (c' * s) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left s hc')
      have htbs_pow : (treeBits s + 2) ^ c ≤ 3 ^ c' * 2 ^ (c' * s) := by
        calc (treeBits s + 2) ^ c ≤ (treeBits s + 2) ^ c' :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_left c 1)
          _ = (3 * 2 ^ s) ^ c' := by rw [treeBits_add_two s]
          _ = 3 ^ c' * (2 ^ s) ^ c' := Nat.mul_pow 3 (2 ^ s) c'
          _ = 3 ^ c' * 2 ^ (c' * s) := by rw [← Nat.pow_mul, Nat.mul_comm s c']
      have htbs_le : treeBits s ≤ 3 * 2 ^ (c' * s) := by
        have := treeBits_add_two s; have := Nat.mul_le_mul_left 3 h2s_le; omega
      have htbr_le : treeBits rem + 2 ≤ 3 * 2 ^ k := by
        rw [treeBits_add_two rem]
        exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hrem_lt_k))
      have htbr_pow : (treeBits rem + 2) ^ c ≤ (3 * 2 ^ k) ^ c' :=
        Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left c 1))
          (Nat.pow_le_pow_left htbr_le c')
      have h2h_root : 2 ^ h * 2 ^ (c' * s) ≤ (n + 2) * natCeilRoot t (n + 2) :=
        Nat.mul_le_mul h2h_le h2cs_root
      have h2h_prod : 2 ^ h ≤ (n + 2) * natCeilRoot t (n + 2) :=
        Nat.le_trans h2h_le (Nat.le_mul_of_pos_right (n + 2) hr_pos)
      refine ⟨hs_single.1, rfl, ?_, ?_, fun hwc => ?_, ?_, fun x hx => ?_⟩
      · change (tc0Depths top.1).foldl max 0 ≤ (k + 1) * d
        exact foldl_max_le_of_mem _ id 0 _ (Nat.zero_le _) fun u hu => hds_top.2 u hu
      · have hCs_g : treeBits s + (C (treeBits s)).gates.length ≤ (3 + A * 3 ^ c') * 2 ^ (c' * s) := by
          have hg1 : (C (treeBits s)).gates.length ≤ A * 3 ^ c' * 2 ^ (c' * s) := by
            calc (C (treeBits s)).gates.length ≤ A * (treeBits s + 2) ^ c := hsz _
              _ ≤ A * (3 ^ c' * 2 ^ (c' * s)) := Nat.mul_le_mul_left A htbs_pow
              _ = A * 3 ^ c' * 2 ^ (c' * s) := (Nat.mul_assoc _ _ _).symm
          rw [Nat.add_mul]; exact Nat.add_le_add htbs_le hg1
        have hlay_le : layers.1.length ≤
            (2 + k * (3 + A * 3 ^ c')) * ((n + 2) * natCeilRoot t (n + 2)) := by
          have h1 : k * 2 ^ h * (treeBits s + (C (treeBits s)).gates.length) ≤
              k * (3 + A * 3 ^ c') * ((n + 2) * natCeilRoot t (n + 2)) := by
            calc k * 2 ^ h * (treeBits s + (C (treeBits s)).gates.length)
                ≤ k * 2 ^ h * ((3 + A * 3 ^ c') * 2 ^ (c' * s)) :=
                  Nat.mul_le_mul_left _ hCs_g
              _ = k * (3 + A * 3 ^ c') * (2 ^ h * 2 ^ (c' * s)) := by ac_rfl
              _ ≤ k * (3 + A * 3 ^ c') * ((n + 2) * natCeilRoot t (n + 2)) :=
                  Nat.mul_le_mul_left _ h2h_root
          rw [Nat.add_mul]
          exact Nat.le_trans hlay.2.2.2.2.1 (Nat.add_le_add (Nat.mul_le_mul_left 2 h2h_prod) h1)
        have hCr_g : treeBits rem + (C (treeBits rem)).gates.length ≤
            3 * 2 ^ k + A * (3 * 2 ^ k) ^ c' :=
          Nat.add_le_add (by omega)
            (Nat.le_trans (hsz _) (Nat.mul_le_mul_left A htbr_pow))
        change top.1.length ≤ B_g * (n + 2) * natCeilRoot t (n + 2)
        rw [hv_top.2.2.1, hcm_top.2.1, hvc _, show (TC0Circuit.toMulti (C (treeBits rem))).gates.length =
          (C (treeBits rem)).gates.length from rfl, Nat.add_assoc layers.1.length, Nat.mul_assoc B_g]
        dsimp only [B_g]; rw [Nat.add_mul, Nat.add_mul]
        exact Nat.le_trans (Nat.add_le_add hlay_le
          (Nat.le_trans hCr_g (Nat.le_mul_of_pos_right _ hprod_pos))) (Nat.le_add_right _ _)
      · have hCs_w : 2 * treeBits s + 2 * tc0WireCount (C (treeBits s)) ≤
            (6 + 2 * W * 3 ^ c') * 2 ^ (c' * s) := by
          have hw1 : 2 * tc0WireCount (C (treeBits s)) ≤ 2 * W * 3 ^ c' * 2 ^ (c' * s) := by
            have hc1 : tc0WireCount (C (treeBits s)) ≤ W * 3 ^ c' * 2 ^ (c' * s) := by
              calc tc0WireCount (C (treeBits s)) ≤ W * (treeBits s + 2) ^ c := hwc _
                _ ≤ W * (3 ^ c' * 2 ^ (c' * s)) := Nat.mul_le_mul_left W htbs_pow
                _ = W * 3 ^ c' * 2 ^ (c' * s) := (Nat.mul_assoc _ _ _).symm
            have hc2 := Nat.mul_le_mul_left 2 hc1
            rwa [← Nat.mul_assoc, ← Nat.mul_assoc] at hc2
          have htbs2 : 2 * treeBits s ≤ 6 * 2 ^ (c' * s) := by
            have := Nat.mul_le_mul_left 2 htbs_le; omega
          rw [Nat.add_mul]; exact Nat.add_le_add htbs2 hw1
        have hlay_w : (TC0MultiCircuit.mk 0 layers.1 []).wireCount ≤
            (4 + k * (6 + 2 * W * 3 ^ c')) * ((n + 2) * natCeilRoot t (n + 2)) := by
          have h1 : k * 2 ^ h * (2 * treeBits s + 2 * tc0WireCount (C (treeBits s))) ≤
              k * (6 + 2 * W * 3 ^ c') * ((n + 2) * natCeilRoot t (n + 2)) := by
            calc k * 2 ^ h * (2 * treeBits s + 2 * tc0WireCount (C (treeBits s)))
                ≤ k * 2 ^ h * ((6 + 2 * W * 3 ^ c') * 2 ^ (c' * s)) :=
                  Nat.mul_le_mul_left _ hCs_w
              _ = k * (6 + 2 * W * 3 ^ c') * (2 ^ h * 2 ^ (c' * s)) := by ac_rfl
              _ ≤ k * (6 + 2 * W * 3 ^ c') * ((n + 2) * natCeilRoot t (n + 2)) :=
                  Nat.mul_le_mul_left _ h2h_root
          rw [Nat.add_mul]
          exact Nat.le_trans hlay.2.2.2.2.2.2.1
            (Nat.add_le_add (Nat.mul_le_mul_left 4 h2h_prod) h1)
        have hCr_w : 2 * treeBits rem + 2 * tc0WireCount (C (treeBits rem)) ≤
            6 * 2 ^ k + 2 * W * (3 * 2 ^ k) ^ c' := by
          have hw1 : 2 * tc0WireCount (C (treeBits rem)) ≤ 2 * W * (3 * 2 ^ k) ^ c' := by
            have hc1 := Nat.le_trans (hwc _) (Nat.mul_le_mul_left W htbr_pow)
            have hc2 := Nat.mul_le_mul_left 2 hc1
            rwa [← Nat.mul_assoc] at hc2
          exact Nat.add_le_add (by omega) hw1
        rw [hs_single.2.2.2.2.1]
        have hb2 := hb_top.2
        rw [hcm_top.2.1, hvc _, hcm_top.2.2.2.2.2.1, Nat.add_assoc] at hb2
        change (TC0MultiCircuit.mk 0 top.1 []).wireCount ≤ B_w * (n + 2) * natCeilRoot t (n + 2)
        rw [Nat.mul_assoc B_w]; dsimp only [B_w]; rw [Nat.add_mul, Nat.add_mul]
        exact Nat.le_trans hb2 (Nat.le_trans
          (Nat.add_le_add hlay_w (Nat.le_trans hCr_w (Nat.le_mul_of_pos_right _ hprod_pos)))
          (Nat.le_add_right _ _))
      · rw [hs_single.2.2.2.2.2.1]
        have hb1 : (TC0MultiCircuit.mk n top.1 top.2).maxAbsWeight =
            max (TC0MultiCircuit.mk 0 layers.1 []).maxAbsWeight
              (C (treeBits rem)).maxAbsWeight := hb_top.1
        rw [hb1]
        have hws : (C (treeBits s)).maxAbsWeight ≤ A * (n + 2) ^ c :=
          Nat.le_trans (hwt _) (Nat.mul_le_mul_left A
            (Nat.pow_le_pow_left (Nat.add_le_add_right
              (Nat.le_trans (treeBits_mono hs_le_h) (Nat.le_of_eq hn_tb)) 2) c))
        have hwr : (C (treeBits rem)).maxAbsWeight ≤ A * (n + 2) ^ c :=
          Nat.le_trans (hwt _) (Nat.mul_le_mul_left A
            (Nat.pow_le_pow_left (Nat.add_le_add_right
              (Nat.le_trans (treeBits_mono hrem_le_h) (Nat.le_of_eq hn_tb)) 2) c))
        exact Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_trans hlay.2.2.2.2.2.1 hws, hwr⟩)
          (Nat.mul_le_mul_right _ (by omega))
      · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
        rw [hs_single.2.2.2.2.2.2 x]
        have hev_top := (appendTC0Subcircuit_eval layers.1
          (TC0Circuit.toMulti (C (treeBits rem)))
          (topTreeWireSrc rem (k * s) 0 0 layers.2) hcm_top.1 (fun q hq => (htop_in q hq).2) x).2
        dsimp only [TC0MultiCircuit.eval]
        rw [hev_top, hcm_top.2.2.2.2.2.2.2, hcm_top.2.1, hvc _]
        dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some]
        have hll : 0 + 2 ^ rem ≤ layers.2.length := by rw [Nat.zero_add, hlay.2.2.1]
        rw [evalWireSrcWord_topTreeWireSrc rem (k * s) 0 0 layers.2 hll x
          (tc0EvalGates x layers.1 []),
          hev _ _ ((mem_wordsOfLen_iff _ _).mpr (evalTopTreeLayout_length _ _ _ _ _ _)),
          bfvpWord_of_length_eq rem _ (evalTopTreeLayout_length _ _ _ _ _ _)]
        have hblk := evalTreeBits_block_compose rem (k * s) 0 0 x
          (layers.2.map (lookup (tc0EvalGates x layers.1 [])))
          (fun u hu => by simpa using hlay.2.2.2.2.2.2.2 x u hu)
        rw [hblk, hrem_tot, ← bfvpWord_of_length_eq h x (hxlen.trans hn_tb.symm)]
  refine ⟨fun ⟨d, A, c, C, hwf, hvc, hdep, hsz, hwt, hev⟩ => ?_,
    fun ⟨d, A, c, C, hwf, hvc, hdep, hwc, hwt, hev⟩ => ?_⟩
  · have hc := hcore d A c 0 C hwf hvc hdep hsz hwt hev
    exact ⟨(max c 1 * t + 1) * d, _, c, buildBfvpAmpTC0 t (max c 1) C,
      fun n => (hc n).1, fun n => (hc n).2.1, fun n => (hc n).2.2.1,
      fun n => Nat.le_trans (hc n).2.2.2.1
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_left _ (A + 1)))),
      fun n => Nat.le_trans (hc n).2.2.2.2.2.1
        (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)),
      fun n => (hc n).2.2.2.2.2.2⟩
  · have hsz : ∀ n, (C n).gates.length ≤ A * (n + 2) ^ c :=
      fun n => Nat.le_trans (gates_length_le_wireCount (C n)) (hwc n)
    have hc := hcore d A c A C hwf hvc hdep hsz hwt hev
    exact ⟨(max c 1 * t + 1) * d, _, c, buildBfvpAmpTC0 t (max c 1) C,
      fun n => (hc n).1, fun n => (hc n).2.1, fun n => (hc n).2.2.1,
      fun n => Nat.le_trans ((hc n).2.2.2.2.1 hwc)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_max_left _ (A + 1)))),
      fun n => Nat.le_trans (hc n).2.2.2.2.2.1
        (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)),
      fun n => (hc n).2.2.2.2.2.2⟩

/-- Iterated `j`-stage horizontal bottom-up height-peeling layer builder for `bfvpWord` in
`ACC⁰[modM]`. -/
def peelBfvpLayersACC0 {modM : Nat} (h s : Nat) (C_s : ACC0Circuit modM) :
    Nat → List ACC0GateOp × List Nat
  | 0 => replicateLayerACC0 (2 ^ h) [] (idUnitACC0 modM)
      (fun idx _ => .input (treeSubtreeOffset h 0 0 idx))
  | j + 1 =>
      let prev := peelBfvpLayersACC0 h s C_s j
      let remJ := h - (j + 1) * s
      replicateLayerACC0 (2 ^ remJ) prev.1 (ACC0Circuit.toMulti C_s)
        (fun idx q => topTreeWireSrc s (j * s) (treeSubtreeOffset remJ (s + j * s) 0 idx)
          (idx * 2 ^ s) prev.2 q)

private theorem peelBfvpLayersACC0_spec {modM : Nat} (h s d : Nat) (C_s : ACC0Circuit modM)
    (hCs_wf : C_s.WellFormed) (hCs_vc : C_s.varCount = treeBits s) (hCs_d : C_s.depth ≤ d)
    (hCs_ev : ∀ w ∈ wordsOfLen (treeBits s), C_s.eval w = bfvpWord w) :
    ∀ j : Nat, j * s ≤ h →
      let res := peelBfvpLayersACC0 h s C_s j
      (∀ o ∈ res.2, o < res.1.length) ∧
      (∀ idx : Fin res.1.length, (res.1[idx.val]).valid (treeBits h) idx.val = true) ∧
      res.2.length = 2 ^ (h - j * s) ∧
      (∀ u ∈ acc0Depths res.1, u ≤ j * d) ∧
      res.1.length ≤ 2 * 2 ^ h + j * 2 ^ h * (treeBits s + C_s.gates.length) ∧
      (∀ (x : Word) (idx : Nat), idx < 2 ^ (h - j * s) →
        lookup (res.2.map (lookup (acc0EvalGates modM x res.1 []))) idx =
          evalTreeBits (j * s) x (treeSubtreeOffset (h - j * s) (j * s) 0 idx)) := by
  intro j
  induction j with
  | zero =>
      intro _
      dsimp only [peelBfvpLayersACC0]
      have hin0 : ∀ idx < 2 ^ h, ∀ q < (idUnitACC0 modM).varCount,
          (WireSrc.input (treeSubtreeOffset h 0 0 idx)).valid (treeBits h) 0 := by
        intro idx hidx _ _
        have hb := treeSubtreeOffset_bound h 0 0 idx hidx
        rw [Nat.add_zero] at hb
        dsimp only [WireSrc.valid]; dsimp only [treeBits] at hb; omega
      have h0 := replicateLayerACC0_spec (treeBits h) (2 ^ h) 0 [] (idUnitACC0 modM)
        (fun idx _ => .input (treeSubtreeOffset h 0 0 idx))
        (fun idx => absurd idx.isLt (Nat.not_lt_zero _)) (fun _ hm => by simp [acc0Depths] at hm)
        (idUnitACC0_wf modM) hin0
      let res0 := replicateLayerACC0 (2 ^ h) [] (idUnitACC0 modM)
        (fun idx _ => .input (treeSubtreeOffset h 0 0 idx))
      have hout0 : res0.2.length = 2 ^ h := by
        have h1 : (idUnitACC0 modM).outputs.length = 1 := rfl
        have h2 := h0.2.2.2.1; rw [h1, Nat.mul_one] at h2; exact h2
      refine ⟨h0.1, h0.2.1, by simpa using hout0,
        fun u hu => by
          have hd0 : (idUnitACC0 modM).depth = 0 := rfl
          have h1 := h0.2.2.2.2.1 u hu; rw [hd0] at h1; omega,
        by
          have h1 : (idUnitACC0 modM).varCount + (idUnitACC0 modM).gates.length = 2 := rfl
          have h2 := h0.2.2.1; rw [h1, List.length_nil, Nat.zero_add, Nat.mul_comm] at h2
          simp [h2],
        fun x idx hidx => ?_⟩
      simp only [Nat.zero_mul, Nat.sub_zero] at hidx ⊢
      have hmap : res0.2.map (lookup (acc0EvalGates modM x res0.1 [])) =
          ((List.range (2 ^ h)).map fun k => [lookup x (treeSubtreeOffset h 0 0 k)]).flatten :=
        (h0.2.2.2.2.2 x).2
      rw [flatten_singleton_map] at hmap
      rw [hmap]
      dsimp only [lookup, evalTreeBits]
      rw [List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
  | succ j ih =>
      intro hjs
      dsimp only [peelBfvpLayersACC0]
      have hj_le : j * s ≤ h := Nat.le_trans (Nat.mul_le_mul_right s (Nat.le_succ j)) hjs
      have hprev := ih hj_le
      let prev := peelBfvpLayersACC0 h s C_s j
      let remJ := h - (j + 1) * s
      have hrem_prev : h - j * s = remJ + s := by
        dsimp only [remJ]; rw [Nat.succ_mul] at hjs ⊢; omega
      have hrem_tot : remJ + (s + j * s) = h := by
        dsimp only [remJ]; rw [Nat.succ_mul] at hjs ⊢; omega
      have hcm := toMultiACC0_spec C_s hCs_wf
      have hinp : ∀ idx < 2 ^ remJ, ∀ q < (ACC0Circuit.toMulti C_s).varCount,
          (topTreeWireSrc s (j * s) (treeSubtreeOffset remJ (s + j * s) 0 idx)
            (idx * 2 ^ s) prev.2 q).valid (treeBits h) prev.1.length := by
        intro idx hidx q hq
        rw [hcm.2.1, hCs_vc] at hq
        have hoff : treeSubtreeOffset remJ (s + j * s) 0 idx + treeBits (s + j * s) ≤ treeBits h := by
          have hb := treeSubtreeOffset_bound remJ (s + j * s) 0 idx hidx
          rw [Nat.zero_add, hrem_tot] at hb; exact hb
        have hll : idx * 2 ^ s + 2 ^ s ≤ prev.2.length := by
          rw [hprev.2.2.1, hrem_prev, Nat.pow_add]
          have h1 : (idx + 1) * 2 ^ s ≤ 2 ^ remJ * 2 ^ s := Nat.mul_le_mul_right _ hidx
          rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
        exact (topTreeWireSrc_valid hoff hll hprev.1 hq).1
      have hrep := replicateLayerACC0_spec (treeBits h) (2 ^ remJ) (j * d) prev.1
        (ACC0Circuit.toMulti C_s)
        (fun idx q => topTreeWireSrc s (j * s) (treeSubtreeOffset remJ (s + j * s) 0 idx)
          (idx * 2 ^ s) prev.2 q)
        hprev.2.1 hprev.2.2.2.1 hcm.1 hinp
      let res := replicateLayerACC0 (2 ^ remJ) prev.1 (ACC0Circuit.toMulti C_s)
        (fun idx q => topTreeWireSrc s (j * s) (treeSubtreeOffset remJ (s + j * s) 0 idx)
          (idx * 2 ^ s) prev.2 q)
      have hpow_le : 2 ^ remJ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by dsimp only [remJ]; omega)
      refine ⟨hrep.1, hrep.2.1,
        by have h1 := hrep.2.2.2.1; rw [hcm.2.2.1, Nat.mul_one] at h1; exact h1,
        fun u hu => by
          have h1 := hrep.2.2.2.2.1 u hu
          rw [hcm.2.2.2.1] at h1; rw [Nat.succ_mul]; have := hCs_d; omega,
        by
          have h1 : res.1.length = prev.1.length + 2 ^ remJ * (treeBits s + C_s.gates.length) := by
            have hr := hrep.2.2.1; rw [hcm.2.1, hCs_vc] at hr; exact hr
          have h2 : 2 ^ remJ * (treeBits s + C_s.gates.length) ≤
              2 ^ h * (treeBits s + C_s.gates.length) := Nat.mul_le_mul_right _ hpow_le
          have h3 := hprev.2.2.2.2.1
          calc res.1.length
              = prev.1.length + 2 ^ remJ * (treeBits s + C_s.gates.length) := h1
            _ ≤ (2 * 2 ^ h + j * 2 ^ h * (treeBits s + C_s.gates.length)) +
                  2 ^ h * (treeBits s + C_s.gates.length) := Nat.add_le_add h3 h2
            _ = 2 * 2 ^ h + (j + 1) * 2 ^ h * (treeBits s + C_s.gates.length) := by
                  rw [Nat.add_assoc, Nat.succ_mul j, Nat.add_mul],
        fun x idx hidx => ?_⟩
      have hmap : res.2.map (lookup (acc0EvalGates modM x res.1 [])) =
          ((List.range (2 ^ remJ)).map fun k =>
            [C_s.eval (evalWireSrcWord x (acc0EvalGates modM x prev.1 []) (treeBits s)
              (topTreeWireSrc s (j * s) (treeSubtreeOffset remJ (s + j * s) 0 k)
                (k * 2 ^ s) prev.2))]).flatten := by
        have hm := (hrep.2.2.2.2.2 x).2
        rw [hcm.2.1, hCs_vc] at hm; exact hm
      rw [flatten_singleton_map] at hmap
      rw [hmap]
      dsimp only [lookup]
      rw [List.getElem?_map, List.getElem?_range hidx, Option.map_some, Option.getD_some]
      have hll : idx * 2 ^ s + 2 ^ s ≤ prev.2.length := by
        rw [hprev.2.2.1, hrem_prev, Nat.pow_add]
        have h1 : (idx + 1) * 2 ^ s ≤ 2 ^ remJ * 2 ^ s := Nat.mul_le_mul_right _ hidx
        rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
      rw [evalWireSrcWord_topTreeWireSrc s (j * s) _ (idx * 2 ^ s) prev.2 hll x
        (acc0EvalGates modM x prev.1 []),
        hCs_ev _ ((mem_wordsOfLen_iff _ _).mpr (evalTopTreeLayout_length _ _ _ _ _ _)),
        bfvpWord_of_length_eq s _ (evalTopTreeLayout_length _ _ _ _ _ _)]
      have hblk := evalTreeBits_block_compose s (j * s)
        (treeSubtreeOffset remJ (s + j * s) 0 idx) (idx * 2 ^ s) x
        (prev.2.map (lookup (acc0EvalGates modM x prev.1 [])))
        (fun u hu => by
          have hu_tot : idx * 2 ^ s + u < 2 ^ (h - j * s) := by
            rw [hrem_prev, Nat.pow_add]
            have h1 : (idx + 1) * 2 ^ s ≤ 2 ^ remJ * 2 ^ s := Nat.mul_le_mul_right _ hidx
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          rw [hprev.2.2.2.2.2 x (idx * 2 ^ s + u) hu_tot, hrem_prev]
          exact (congrArg (evalTreeBits (j * s) x)
            (treeSubtreeOffset_comp remJ s (j * s) 0 idx u hidx hu)).symm)
      have hsj : s + j * s = (j + 1) * s := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hblk, hsj]

private def buildBfvpAmpACC0 {modM : Nat} (t c' : Nat) (C : Nat → ACC0Circuit modM)
    (n : Nat) : ACC0Circuit modM :=
  let h := bfvpHeight n
  if treeBits h != n then
    constFalseACC0 modM n
  else
    let k := c' * t
    let s := h / k
    let rem := h - k * s
    let layers := peelBfvpLayersACC0 h s (C (treeBits s)) k
    let top := appendACC0Subcircuit layers.1 (ACC0Circuit.toMulti (C (treeBits rem)))
      (topTreeWireSrc rem (k * s) 0 0 layers.2)
    (ACC0MultiCircuit.mk n top.1 top.2).toSingle

/-- **Direct Horizontal Tree-Slice `ACC⁰[modM]` Amplification for `bfvpWord`:**
Given a constant-depth `ACC0Circuit modM` family deciding `bfvpWord` of polynomial size, constructs
for EVERY `t ≥ 1` a constant-depth `ACC0Circuit modM` family deciding `bfvpWord` of size
`O(n · n^{1/t})`. -/
theorem bfvp_poly_to_near_linear_acc0 {modM t : Nat} (ht : 1 ≤ t)
    (h : InACC0 modM bfvpWord) : InNearLinearACC0 modM t bfvpWord := by
  rcases h with ⟨d, A, c, C, hwf, hvc, hdep, hsz, hev⟩
  let c' := max c 1
  let k := c' * t
  let B_g := 2 + k * (3 + A * 3 ^ c') + (3 * 2 ^ k + A * (3 * 2 ^ k) ^ c') + 1
  have hc' : 1 ≤ c' := Nat.le_max_right c 1
  have hk : 1 ≤ k := Nat.mul_pos hc' ht
  have hmain : ∀ n : Nat,
      let D := buildBfvpAmpACC0 t c' C n
      D.WellFormed ∧ D.varCount = n ∧ D.depth ≤ (k + 1) * d ∧
      D.gates.length ≤ B_g * (n + 2) * natCeilRoot t (n + 2) ∧
      (∀ x ∈ wordsOfLen n, D.eval x = bfvpWord x) := by
    intro n
    have hr_pos : 1 ≤ natCeilRoot t (n + 2) := natCeilRoot_pos ht (by omega)
    have hprod_pos : 1 ≤ (n + 2) * natCeilRoot t (n + 2) := Nat.mul_pos (by omega) hr_pos
    dsimp only [buildBfvpAmpACC0]
    by_cases hbad : (treeBits (bfvpHeight n) != n) = true
    · simp only [hbad, ↓reduceIte]
      have hwf0 : (constFalseACC0 modM n).WellFormed :=
        ⟨by simp [constFalseACC0], fun ⟨i, hi⟩ => by simp [constFalseACC0] at hi; subst hi; rfl⟩
      refine ⟨hwf0, rfl, Nat.zero_le _, ?_, fun x hx => ?_⟩
      · change 1 ≤ _
        rw [Nat.mul_assoc B_g]
        exact Nat.le_trans (show 1 ≤ B_g by dsimp only [B_g]; omega)
          (Nat.le_mul_of_pos_right B_g hprod_pos)
      · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
        change false = bfvpWord x
        dsimp only [bfvpWord]; rw [hxlen]
        have hne : ¬ (treeBits (bfvpHeight n) == n) = true := by
          simp only [bne_iff_ne, ne_eq, beq_iff_eq] at hbad ⊢; exact hbad
        simp [hne]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      let hh := bfvpHeight n
      have hn_tb : treeBits hh = n := by
        simp only [bne_iff_ne, ne_eq, not_not] at hbad; exact hbad
      have hn2 : n + 2 = 3 * 2 ^ hh := by rw [← hn_tb]; exact treeBits_add_two hh
      have h2h_le : 2 ^ hh ≤ n + 2 := by omega
      let s := hh / k
      let rem := hh - k * s
      have hks_le : k * s ≤ hh := Nat.mul_div_le hh k
      have hrem_lt_k : rem < k := by
        have hdm := Nat.div_add_mod hh k
        have hlt := Nat.mod_lt hh hk
        dsimp only [rem, s]; omega
      have hrem_tot : rem + k * s = hh := by dsimp only [rem]; omega
      have hlay := peelBfvpLayersACC0_spec hh s d (C (treeBits s))
        (hwf _) (hvc _) (hdep _) (hev _) k hks_le
      let layers := peelBfvpLayersACC0 hh s (C (treeBits s)) k
      have hcm_top := toMultiACC0_spec (C (treeBits rem)) (hwf _)
      have htop_in : ∀ q < (ACC0Circuit.toMulti (C (treeBits rem))).varCount,
          (topTreeWireSrc rem (k * s) 0 0 layers.2 q).valid n layers.1.length ∧
          (match topTreeWireSrc rem (k * s) 0 0 layers.2 q with
            | .wire w => w < layers.1.length | _ => True) := by
        intro q hq
        rw [hcm_top.2.1, hvc _] at hq
        have hoff : 0 + treeBits (rem + k * s) ≤ n := by rw [Nat.zero_add, hrem_tot, hn_tb]
        have hll : 0 + 2 ^ rem ≤ layers.2.length := by rw [Nat.zero_add, hlay.2.2.1]
        exact topTreeWireSrc_valid hoff hll hlay.1 hq
      have hv_lay : ∀ idx : Fin layers.1.length, (layers.1[idx.val]).valid n idx.val = true := by
        intro idx; have hv := hlay.2.1 idx; rwa [hn_tb] at hv
      have hv_top := appendACC0Subcircuit_valid n layers.1 (ACC0Circuit.toMulti (C (treeBits rem)))
        (topTreeWireSrc rem (k * s) 0 0 layers.2) hv_lay hcm_top.1 (fun q hq => (htop_in q hq).1)
      have hds_top := appendACC0Subcircuit_depths layers.1.length (k * d) ((k + 1) * d)
        layers.1 (ACC0Circuit.toMulti (C (treeBits rem)))
        (topTreeWireSrc rem (k * s) 0 0 layers.2) (Nat.le_refl _)
        (fun w hw => by
          have hdl := acc0Depths_length layers.1
          have hw' : w < (acc0Depths layers.1).length := by rw [hdl]; exact hw
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw', Option.getD_some]
          exact hlay.2.2.2.1 _ (List.getElem_mem hw'))
        (fun u hu => Nat.le_trans (hlay.2.2.2.1 u hu)
          (by rw [Nat.succ_mul]; exact Nat.le_add_right _ _))
        (by rw [hcm_top.2.2.2.1, Nat.succ_mul]; exact Nat.add_le_add_left (hdep _) _)
        (fun q hq => (htop_in q hq).2)
      let top := appendACC0Subcircuit layers.1 (ACC0Circuit.toMulti (C (treeBits rem)))
        (topTreeWireSrc rem (k * s) 0 0 layers.2)
      have hs_single := ACC0MultiCircuit.toSingle_spec (m := modM) ⟨n, top.1, top.2⟩
        ⟨hv_top.1, hv_top.2.1⟩ (by rw [hv_top.2.2.2, hcm_top.2.2.1])
      have h2cs_root : 2 ^ (c' * s) ≤ natCeilRoot t (n + 2) := by
        apply le_of_pow_le_pow ht
        rw [← Nat.pow_mul, show c' * s * t = k * s by dsimp only [k]; ac_rfl]
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hks_le)
          (Nat.le_trans h2h_le (le_pow_natCeilRoot ht (n + 2)))
      have h2s_le : 2 ^ s ≤ 2 ^ (c' * s) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left s hc')
      have htbs_pow : (treeBits s + 2) ^ c ≤ 3 ^ c' * 2 ^ (c' * s) := by
        calc (treeBits s + 2) ^ c ≤ (treeBits s + 2) ^ c' :=
            Nat.pow_le_pow_right (by omega) (Nat.le_max_left c 1)
          _ = (3 * 2 ^ s) ^ c' := by rw [treeBits_add_two s]
          _ = 3 ^ c' * (2 ^ s) ^ c' := Nat.mul_pow 3 (2 ^ s) c'
          _ = 3 ^ c' * 2 ^ (c' * s) := by rw [← Nat.pow_mul, Nat.mul_comm s c']
      have htbs_le : treeBits s ≤ 3 * 2 ^ (c' * s) := by
        have := treeBits_add_two s; have := Nat.mul_le_mul_left 3 h2s_le; omega
      have htbr_le : treeBits rem + 2 ≤ 3 * 2 ^ k := by
        rw [treeBits_add_two rem]
        exact Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hrem_lt_k))
      have htbr_pow : (treeBits rem + 2) ^ c ≤ (3 * 2 ^ k) ^ c' :=
        Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_max_left c 1))
          (Nat.pow_le_pow_left htbr_le c')
      have h2h_root : 2 ^ hh * 2 ^ (c' * s) ≤ (n + 2) * natCeilRoot t (n + 2) :=
        Nat.mul_le_mul h2h_le h2cs_root
      have h2h_prod : 2 ^ hh ≤ (n + 2) * natCeilRoot t (n + 2) :=
        Nat.le_trans h2h_le (Nat.le_mul_of_pos_right (n + 2) hr_pos)
      refine ⟨hs_single.1, rfl, ?_, ?_, fun x hx => ?_⟩
      · change (acc0Depths top.1).foldl max 0 ≤ (k + 1) * d
        exact foldl_max_le_of_mem _ id 0 _ (Nat.zero_le _) fun u hu => hds_top.2 u hu
      · have hCs_g : treeBits s + (C (treeBits s)).gates.length ≤ (3 + A * 3 ^ c') * 2 ^ (c' * s) := by
          have hg1 : (C (treeBits s)).gates.length ≤ A * 3 ^ c' * 2 ^ (c' * s) := by
            calc (C (treeBits s)).gates.length ≤ A * (treeBits s + 2) ^ c := hsz _
              _ ≤ A * (3 ^ c' * 2 ^ (c' * s)) := Nat.mul_le_mul_left A htbs_pow
              _ = A * 3 ^ c' * 2 ^ (c' * s) := (Nat.mul_assoc _ _ _).symm
          rw [Nat.add_mul]; exact Nat.add_le_add htbs_le hg1
        have hlay_le : layers.1.length ≤
            (2 + k * (3 + A * 3 ^ c')) * ((n + 2) * natCeilRoot t (n + 2)) := by
          have h1 : k * 2 ^ hh * (treeBits s + (C (treeBits s)).gates.length) ≤
              k * (3 + A * 3 ^ c') * ((n + 2) * natCeilRoot t (n + 2)) := by
            calc k * 2 ^ hh * (treeBits s + (C (treeBits s)).gates.length)
                ≤ k * 2 ^ hh * ((3 + A * 3 ^ c') * 2 ^ (c' * s)) :=
                  Nat.mul_le_mul_left _ hCs_g
              _ = k * (3 + A * 3 ^ c') * (2 ^ hh * 2 ^ (c' * s)) := by ac_rfl
              _ ≤ k * (3 + A * 3 ^ c') * ((n + 2) * natCeilRoot t (n + 2)) :=
                  Nat.mul_le_mul_left _ h2h_root
          rw [Nat.add_mul]
          exact Nat.le_trans hlay.2.2.2.2.1 (Nat.add_le_add (Nat.mul_le_mul_left 2 h2h_prod) h1)
        have hCr_g : treeBits rem + (C (treeBits rem)).gates.length ≤
            3 * 2 ^ k + A * (3 * 2 ^ k) ^ c' :=
          Nat.add_le_add (by omega)
            (Nat.le_trans (hsz _) (Nat.mul_le_mul_left A htbr_pow))
        change top.1.length ≤ B_g * (n + 2) * natCeilRoot t (n + 2)
        rw [hv_top.2.2.1, hcm_top.2.1, hvc _,
          show (ACC0Circuit.toMulti (C (treeBits rem))).gates.length =
            (C (treeBits rem)).gates.length from rfl, Nat.add_assoc layers.1.length, Nat.mul_assoc B_g]
        dsimp only [B_g]; rw [Nat.add_mul, Nat.add_mul]
        exact Nat.le_trans (Nat.add_le_add hlay_le
          (Nat.le_trans hCr_g (Nat.le_mul_of_pos_right _ hprod_pos))) (Nat.le_add_right _ _)
      · have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
        rw [hs_single.2.2.2.2 x]
        have hev_top := (appendACC0Subcircuit_eval layers.1
          (ACC0Circuit.toMulti (C (treeBits rem)))
          (topTreeWireSrc rem (k * s) 0 0 layers.2) hcm_top.1 (fun q hq => (htop_in q hq).2) x).2
        dsimp only [ACC0MultiCircuit.eval]
        rw [hev_top, hcm_top.2.2.2.2.2, hcm_top.2.1, hvc _]
        dsimp only [lookup, List.getElem?_cons_zero, Option.getD_some]
        have hll : 0 + 2 ^ rem ≤ layers.2.length := by rw [Nat.zero_add, hlay.2.2.1]
        rw [evalWireSrcWord_topTreeWireSrc rem (k * s) 0 0 layers.2 hll x
          (acc0EvalGates modM x layers.1 []),
          hev _ _ ((mem_wordsOfLen_iff _ _).mpr (evalTopTreeLayout_length _ _ _ _ _ _)),
          bfvpWord_of_length_eq rem _ (evalTopTreeLayout_length _ _ _ _ _ _)]
        have hblk := evalTreeBits_block_compose rem (k * s) 0 0 x
          (layers.2.map (lookup (acc0EvalGates modM x layers.1 [])))
          (fun u hu => by simpa using hlay.2.2.2.2.2 x u hu)
        rw [hblk, hrem_tot, ← bfvpWord_of_length_eq hh x (hxlen.trans hn_tb.symm)]
  exact ⟨(k + 1) * d, B_g, buildBfvpAmpACC0 t c' C,
    fun n => (hmain n).1, fun n => (hmain n).2.1, fun n => (hmain n).2.2.1,
    fun n => (hmain n).2.2.2.1, fun n => (hmain n).2.2.2.2⟩

/-! ### 2.3: Master Allender–Koucký Amplification & `TC⁰ ⊊ NC¹` / `ACC⁰[m] ⊊ NC¹` Corollaries -/

/-- **Allender–Koucký Polynomial-to-Near-Linear `TC⁰` Collapse (`allender_koucky_poly_to_near_linear_tc0`):**
*(Allender & Koucký CCC 2008 / JACM 2010, Theorems 1.1 & 3.1)*
If either `wordProblemS5Word` or `bfvpWord` lies in `InTC0` (respectively `InTC0Wires`), then for
**every** integer root parameter `t ≥ 1` (`ε = 1 / t > 0`), BOTH `wordProblemS5Word` and `bfvpWord`
have constant-depth `TC⁰` circuit families of barely super-linear size `O(n · n^{1/t})`
(`InNearLinearTC0 t`, and equivalently root-free power size `size^t ≤ (2 * B * (n + 2))^t * (n + 2)`). -/
theorem allender_koucky_poly_to_near_linear_tc0 :
    ((InTC0 wordProblemS5Word ∨ InTC0 bfvpWord) →
      ∀ t : Nat, 1 ≤ t →
        InNearLinearTC0 t wordProblemS5Word ∧ InNearLinearTC0 t bfvpWord) ∧
    ((InTC0Wires wordProblemS5Word ∨ InTC0Wires bfvpWord) →
      ∀ t : Nat, 1 ≤ t →
        InNearLinearTC0Wires t wordProblemS5Word ∧ InNearLinearTC0Wires t bfvpWord) := by
  constructor
  · intro hor t ht
    have hboth : InTC0 wordProblemS5Word ∧ InTC0 bfvpWord := by
      rcases hor with hs5 | hbf
      · exact ⟨hs5, inTC0_s5_iff_bfvp_iff_nc1_sub_tc0.1.mp hs5⟩
      · exact ⟨inTC0_s5_iff_bfvp_iff_nc1_sub_tc0.1.mpr hbf, hbf⟩
    exact ⟨(s5_poly_to_near_linear_tc0 ht).1 hboth.1,
      (bfvp_poly_to_near_linear_tc0 ht).1 hboth.2⟩
  · intro hor t ht
    have hboth : InTC0Wires wordProblemS5Word ∧ InTC0Wires bfvpWord := by
      rcases hor with hs5 | hbf
      · exact ⟨hs5, inTC0Wires_s5_iff_bfvp_iff_nc1_sub_tc0Wires.1.mp hs5⟩
      · exact ⟨inTC0Wires_s5_iff_bfvp_iff_nc1_sub_tc0Wires.1.mpr hbf, hbf⟩
    exact ⟨(s5_poly_to_near_linear_tc0 ht).2 hboth.1,
      (bfvp_poly_to_near_linear_tc0 ht).2 hboth.2⟩

/-- **Allender–Koucký `n^{1 + 1/t}` Lower-Bound Amplification (`allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1`):**
If there exists ANY fixed `t ≥ 1` (`ε = 1 / t > 0`) such that `wordProblemS5Word` or `bfvpWord`
fails to belong to `InNearLinearTC0 t` (i.e., for every constant depth `d`, constant `B`, and
weight exponent `wExp`, no depth-`d` `TC0Circuit` family of size `≤ B * (n + 2) * natCeilRoot t (n + 2)`
decides the language), then BOTH `wordProblemS5Word ∉ InTC0` and `bfvpWord ∉ InTC0`, separating
`InTC0` from `InNC1` (and likewise for `InNearLinearTC0Wires t` vs. `InTC0Wires`). -/
theorem allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1 :
    ((∃ t : Nat, 1 ≤ t ∧ (¬ InNearLinearTC0 t wordProblemS5Word ∨ ¬ InNearLinearTC0 t bfvpWord)) →
      ¬ InTC0 wordProblemS5Word ∧ ¬ InTC0 bfvpWord ∧
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0 L)) ∧
    ((∃ t : Nat, 1 ≤ t ∧
        (¬ InNearLinearTC0Wires t wordProblemS5Word ∨ ¬ InNearLinearTC0Wires t bfvpWord)) →
      ¬ InTC0Wires wordProblemS5Word ∧ ¬ InTC0Wires bfvpWord ∧
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0Wires L)) := by
  constructor
  · rintro ⟨t, ht, hnot⟩
    have hns5 : ¬ InTC0 wordProblemS5Word := fun hs5 => by
      have hamp := allender_koucky_poly_to_near_linear_tc0.1 (Or.inl hs5) t ht
      rcases hnot with h1 | h2
      · exact h1 hamp.1
      · exact h2 hamp.2
    have hnbf : ¬ InTC0 bfvpWord :=
      fun hbf => hns5 (inTC0_s5_iff_bfvp_iff_nc1_sub_tc0.1.mpr hbf)
    exact ⟨hns5, hnbf, ⟨wordProblemS5Word, wordProblemS5_in_nc1, hns5⟩⟩
  · rintro ⟨t, ht, hnot⟩
    have hns5 : ¬ InTC0Wires wordProblemS5Word := fun hs5 => by
      have hamp := allender_koucky_poly_to_near_linear_tc0.2 (Or.inl hs5) t ht
      rcases hnot with h1 | h2
      · exact h1 hamp.1
      · exact h2 hamp.2
    have hnbf : ¬ InTC0Wires bfvpWord :=
      fun hbf => hns5 (inTC0Wires_s5_iff_bfvp_iff_nc1_sub_tc0Wires.1.mpr hbf)
    exact ⟨hns5, hnbf, ⟨wordProblemS5Word, wordProblemS5_in_nc1, hns5⟩⟩

/-- **Allender–Koucký `ACC⁰[m]` Lower-Bound Amplification (`allender_koucky_acc0_amplification`):**
For every modulus `m`, polynomial-size `InACC0 m` circuits for `wordProblemS5Word` or `bfvpWord`
amplify to near-linear `O(n · n^{1/t})` constant-depth `InNearLinearACC0 m t` circuits for every
`t ≥ 1`; contrapositively, any depth-independent `n^{1 + 1/t}` `ACC⁰[m]` lower bound for either
problem refutes `InACC0 m` for both and separates `InACC0 m` from `InNC1`. -/
theorem allender_koucky_acc0_amplification (m : Nat) :
    ((InACC0 m wordProblemS5Word ∨ InACC0 m bfvpWord) →
      ∀ t : Nat, 1 ≤ t →
        InNearLinearACC0 m t wordProblemS5Word ∧ InNearLinearACC0 m t bfvpWord) ∧
    ((∃ t : Nat, 1 ≤ t ∧
        (¬ InNearLinearACC0 m t wordProblemS5Word ∨ ¬ InNearLinearACC0 m t bfvpWord)) →
      ¬ InACC0 m wordProblemS5Word ∧ ¬ InACC0 m bfvpWord ∧
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InACC0 m L)) := by
  constructor
  · intro hor t ht
    have hboth : InACC0 m wordProblemS5Word ∧ InACC0 m bfvpWord := by
      rcases hor with hs5 | hbf
      · exact ⟨hs5, (inACC0_s5_iff_bfvp_iff_nc1_sub_acc0 m).1.mp hs5⟩
      · exact ⟨(inACC0_s5_iff_bfvp_iff_nc1_sub_acc0 m).1.mpr hbf, hbf⟩
    exact ⟨s5_poly_to_near_linear_acc0 ht hboth.1,
      bfvp_poly_to_near_linear_acc0 ht hboth.2⟩
  · rintro ⟨t, ht, hnot⟩
    have hns5 : ¬ InACC0 m wordProblemS5Word := fun hs5 => by
      have hamp : InNearLinearACC0 m t wordProblemS5Word ∧ InNearLinearACC0 m t bfvpWord :=
        ⟨s5_poly_to_near_linear_acc0 ht hs5,
         bfvp_poly_to_near_linear_acc0 ht ((inACC0_s5_iff_bfvp_iff_nc1_sub_acc0 m).1.mp hs5)⟩
      rcases hnot with h1 | h2
      · exact h1 hamp.1
      · exact h2 hamp.2
    have hnbf : ¬ InACC0 m bfvpWord :=
      fun hbf => hns5 ((inACC0_s5_iff_bfvp_iff_nc1_sub_acc0 m).1.mpr hbf)
    exact ⟨hns5, hnbf, ⟨wordProblemS5Word, wordProblemS5_in_nc1, hns5⟩⟩

end PNP.AllenderKouckyTC0Amplification
