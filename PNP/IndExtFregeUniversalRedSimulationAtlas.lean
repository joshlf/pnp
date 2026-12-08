/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedAltQResExpansionSimulation
import PNP.QRATStrategyExtractionHardness
import PNP.ImplicationFreeDependencySchemesCore
import PNP.QBFProofSpaceGrandAtlas
import PNP.QBFQuantifierGatedSpaceLB
import PNP.QBFStrategyCapacitySpaceLB
import PNP.QBFExistentialSpaceBridge
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Universal `IndExtFrege + ∀-red` Simulation Atlas & QBF/Barrier Bridges (`Chew–Peitl '25`)

Establishes the unified `9`-way polynomial simulation atlas into dependency-isolated
indicator-extension Extended Frege with universal reduction (`IndExtFrege + ∀-red`), proving
that **`IndExtFrege + ∀-red` canonically `p`-simulates every major CDCL/expansion/dependency/QRAT
QBF and DQBF proof system**, and connects those simulations to all core QBF proof-space lower
bounds and complexity barriers across `PNP`:

1. **Shared `OnTape` / `BDeriv` Engine (`Section 0`):** bounded `FDeriv` derivations (`BDeriv`),
   polynomial propositional combinators, replay into `IndExtStep` (`onTape_emitList`,
   `onTape_emitUnivRed`, `onTape_compileFold`, `onTape_listForall`), and `IndExtDef` dependency
   lemmas.
2. **`DQ-Res`, `DQU-Res`, `Q-Res`, & `QU-Res` -> `IndExtFrege + ∀-red` (`Section 1`):**
   `dqRes_p_simulated_by_indExtFrege`, `dquRes_p_simulated_by_indExtFrege`,
   `qRes_p_simulated_by_indExtFrege`, `quRes_p_simulated_by_indExtFrege` (`defs = []`).
3. **`DQ-∀Exp+Res` & `∀Exp+Res` -> `IndExtFrege + ∀-red` (`Section 2`):** Henkin-guarded
   annotated-variable extensions (`dqForallExpRes_p_simulated_by_indExtFrege`,
   `forallExpRes_p_simulated_by_indExtFrege`).
4. **`IR-calc` -> `IndExtFrege + ∀-red` (`Section 3`):** Chew–Peitl '25 partial-assignment
   conditioned extensions `(⋀_{(u,b) ∈ τ} (u = b)) → (z_{x,τ} ↔ x)` with `∀-red` peeling for
   instantiation (`irCalc_p_simulated_by_indExtFrege`).
5. **`ExtQRAT` & `QRAT` -> `IndExtFrege + ∀-red` (`Section 4`):** hint-guided `rupCheck`
   compilation, `QRATA` Skolem-repair extensions, and Chew–Peitl '25 `u = ¬s`-conditioned
   `QRATU` inner-existential repair (`extQRAT_p_simulated_by_indExtFrege`,
   `qrat_p_simulated_by_indExtFrege`).
6. **`9`-Way Atlas & QBF/Barrier Bridges (`Sections 5–6`):** integrates **Beyersdorff–Chew–Clymo–
   Mahajan '19** (*SAT '19*, `doi:10.1007/978-3-030-24258-9_2`), **Chew–Clymo '20** (*IJCAR '20*,
   `doi:10.1007/978-3-030-51074-9_5`), **Beyersdorff–Blinkhorn–Peitl '20/'24** (*SAT '20*,
   `doi:10.1007/978-3-030-51825-7_28`; *ACM TOCL '24*, `doi:10.1145/3689345`), and **Chew–Peitl
   '25** (*SAT '25*, `doi:10.4230/LIPIcs.SAT.2025.11`) with the `6` live `PNP` proof-space and
   barrier anchors, isolating `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
   strictly to the single final capstone theorem.

### Provenance & Architecture Note
- **`0` direct `import Mathlib.*`:** imports strictly Modules 1–3 plus live `PNP` anchors.
- **Explicit Preceding Credit:** builds on `PNP` and credits the Lean 4 Extended Frege QBF proof
  infrastructure of `https://github.com/google-deepmind/formal-papers` (`91adefe6`:
  `ExtendedFrege/{Basic,Imps,ImpsPolyTime,Simulation,Pigeonhole}.lean`, `ExtendedFregeQBF.lean`).
-/

namespace PNP.IndExtFregeUniversalRedSimulationAtlas

open PNP.FiniteSearch PNP.DAGResolutionWidthSize PNP.QBFProofComplexityCore PNP.QBFStrategyLowerBounds
open PNP.PigeonholeTreeResolution hiding Word Clause CNF
open PNP.ExtendedAndSubstitutionFrege PNP.QBFFregeStrategyCore PNP.QuantifiedRATProofSystemCore
open PNP.IRMCalcCore PNP.IRMStrategySoundness PNP.HenkinDQBFAndDependencyCalc
open PNP.BoundedAltQResExpansionSimulation PNP.QRATStrategyExtractionHardness PNP.ImplicationFreeDependencySchemesCore
open PForm (var bot top formSize maxVarSucc listFormSize formSize_wrapImp wrapImp formSize_neg)
open List (mem_cons mem_map mem_append mem_filter mem_singleton length_map length_append all_eq_true)
open List (length_cons length_nil map_cons map_nil append_assoc getElem_map mem_filterMap sum_cons)
open Nat (add_mul succ_mul max_le zero_le le_self_pow)
open Bool (and_eq_true and_eq_true_iff false_eq_true or_eq_true)

/-! ## Section 0: Shared DAG, `OnTape`, & Bounded `BDeriv` Infrastructure -/
local notation "qcp" => qClauseToPForm
local notation "qlm" => qLitMapVar
local notation "p2d" => pcnfToDQBF
local notation "ieH" => indExtHyps
local notation "ieR" => indExtRun
local notation "ieS" => indExtStepsSize
local notation "ieC" => indExtStepsCheck
local notation "dmP" => dqbfMatrixPForms
local notation "dVB" => dqbfVarBound
local notation "clP" => condLitToPForm
local notation "ieD" => indExtDeps
local notation "qlP" => qLitToPForm
local notation "cIm" => condsImp
local notation "nLt" => negLits
local notation "oPt" => outerPart
local notation "rLt" => reduceLit
local notation "ieV" => indExtExtValid
local notation "ieA" => indExtAxiom
local notation "pSB" => pformSubstBool
private abbrev m0 := @List.mem_cons_self
private abbrev mC := @List.mem_cons_of_mem
private abbrev mL := @List.mem_append_left
private abbrev mR := @List.mem_append_right
private abbrev mM := @List.mem_map_of_mem
private abbrev mlL := @Nat.mul_le_mul_left
private abbrev mlR := @Nat.mul_le_mul_right
private abbrev ml2 := @Nat.mul_le_mul
private abbrev plL := @Nat.pow_le_pow_left
private abbrev plR := @Nat.pow_le_pow_right
private abbrev oP := @Nat.one_le_pow
private abbrev ltLe := @Nat.lt_of_lt_of_le
private abbrev lfLe := @List.length_filter_le
private abbrev fsQC := @formSize_qClauseToPForm_le
private abbrev IED := IndExtDef
private abbrev IES := IndExtStep
private abbrev ltVU := @lt_dqbfVarBound_of_mem_univ
private abbrev lT := @le_trans
local notation "lFS" => listFormSize
private theorem gdR (xs ys : List PForm) {k : Nat} (hk : xs.length ≤ k) : (xs ++ ys).getD k bot = ys.getD (k -
  xs.length) bot := by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hk, ← List.getD_eq_getElem?_getD]
private theorem irEqM (prev : List PForm) (out : List IES) : ieR prev out = prev ++ out.map IndExtStep.formula := by
  induction out generalizing prev with
  | nil => exact (List.append_nil prev).symm
  | cons _ _ ih => rw [indExtRun, ih, map_cons, append_assoc, List.singleton_append]
private theorem irLen (prev : List PForm) (ss : List IES) : (ieR prev ss).length = prev.length + ss.length :=
  by rw [irEqM, length_append, length_map]
private theorem irApp (prev : List PForm) (s₁ s₂ : List IES) : ieR prev (s₁ ++ s₂) = ieR (ieR prev s₁) s₂ := by
  induction s₁ generalizing prev with | nil => rfl | cons _ _ ih => simp [List.cons_append, indExtRun, ih]
private theorem icApp (hyps : List PForm) (Φ : DQBF) (base : Nat) (defs : List IED) (prev : List PForm) (s₁ s₂ :
  List IES) : ieC hyps Φ base defs prev (s₁ ++ s₂) = (ieC hyps Φ base defs prev s₁ && ieC hyps Φ base defs (ieR
  prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [indExtStepsCheck, indExtRun]
  | cons _ _ ih => simp [List.cons_append, indExtStepsCheck, indExtRun, ih, Bool.and_assoc]
private theorem flFS (fs : List PForm) (acc : Nat) : fs.foldl (fun a φ => a + φ.formSize) acc = acc + lFS fs := by
  induction fs generalizing acc with
  | nil => simp [listFormSize] | cons _ _ ih => simp only [List.foldl_cons, ih, listFormSize, map_cons, sum_cons]; omega
private theorem mSum {γ : Type} (f : γ → Nat) {x : γ} {xs : List γ} (hx : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with | nil => cases hx | cons _ _ ih =>
    rcases mem_cons.mp hx with rfl | h <;> [simp; exact Nat.le_trans (ih h) (by simp)]
private theorem lSum {γ : Type} (f : γ → Nat) (xs : List γ) : xs.length ≤ (xs.map (fun x => f x + 1)).sum := by
  induction xs with | nil => rfl | cons _ _ ih => simp only [length_cons, map_cons, sum_cons]; omega
private theorem eSz {p F B W cS cB k n C : Nat} (hW : 1 ≤ W) (hp : p * (F + 1) + F + 3 ≤ cS * W) (hB : B ≤ cB * W ^ k)
  (hkn : 2 + k ≤ n) (hC : 401 * cS ^ 2 * (cB + 1) ≤ C) : 401 * (p * (F + 1) + F + 3) ^ 2 * (B + 1) ≤ C * W ^ n := by
  have h1 : B + 1 ≤ (cB + 1) * W ^ k := (by have := oP k W hW; rw [add_mul, Nat.one_mul]; omega)
  exact lT (ml2 (mlL 401 (plL hp 2)) h1) (lT (le_of_eq (by rw [Nat.pow_add, Nat.mul_pow]; ring)) (ml2 hC (plR hW hkn)))
private theorem eSz2 {p F B W cS cB k n C : Nat} (hW : 1 ≤ W) (hp : p * (F + 1) + F + 3 ≤ cS * W ^ 2) (hB : B ≤ cB * W ^
  k) (hkn : 4 + k ≤ n) (hC : 401 * cS ^ 2 * (cB + 1) ≤ C) : 401 * (p * (F + 1) + F + 3) ^ 2 * (B + 1) ≤ C * W ^ n := by
  have h1 : B + 1 ≤ (cB + 1) * W ^ k := (by have := oP k W hW; rw [add_mul, Nat.one_mul]; omega)
  exact lT (ml2 (mlL 401 (plL hp 2)) h1) (lT (le_of_eq (by rw [Nat.pow_add, Nat.mul_pow, ← Nat.pow_mul]; ring))
    (ml2 hC (plR hW hkn)))
private def OnTape (base : Nat) (defs : List IED) (prev : List PForm) (φ : PForm) : Prop :=
  ∃ idx < prev.length, prev.getD idx bot = φ ∧ φ.maxVarSucc ≤ base + defs.length
private abbrev OT := OnTape
private theorem otM {base : Nat} {defs : List IED} {prev : List PForm} (blk : List IES) (hpres : ∀ k < prev.length, (ieR
  prev blk).getD k bot = prev.getD k bot) {φ : PForm} (h : OT base defs prev φ) : OT base defs (ieR prev blk) φ :=
  let ⟨idx, hi, heq, hmax⟩ := h; ⟨idx, by rw [irLen]; omega, (hpres idx hi).trans heq, hmax⟩
private theorem glIR (prev : List PForm) (out : List IES) (hne : out ≠ []) {goal : PForm} (hla : (ieR prev
  out).getD (prev.length + out.length - 1) bot = goal) : (out.getLast hne).formula = goal := by
  have hpos : 0 < out.length := List.length_pos_of_ne_nil hne
  rw [irEqM, gdR prev _ (by omega),
    show prev.length + out.length - 1 - prev.length = out.length - 1 by omega, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem (Nat.sub_lt hpos (Nat.zero_lt_succ 0)),
    Option.map_some, Option.getD_some, ← List.getLast_eq_getElem hne] at hla; exact hla
private theorem otE0 {hyps : List PForm} {D : DQBF} {base : Nat} {defs : List IED} (hhyps : ∀ h ∈ hyps,
  h.maxVarSucc ≤ base + defs.length) (prev : List PForm) (goal : PForm) (hmax : goal.maxVarSucc ≤ base + defs.length) (d
  : FDeriv ([] ++ hyps) goal) (B : Nat) (hd : d.treeSize ≤ B) : ∃ blk : List IES, 0 < blk.length ∧ ieC hyps D
  base defs prev blk = true ∧ (ieR prev blk).getD (prev.length + blk.length - 1) bot = goal ∧ OT base defs (ieR prev
  blk) goal ∧ (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ 1600 * B := by
  let blk := emitWrappedSteps (base + defs.length) prev.length [] goal d; have hsp := emitWrappedSteps_spec hyps D base
    defs hhyps prev [] goal hmax (fun _ hm => by cases hm) d; have hsz := hsp.2.2.2.2; simp only [map_nil, length_nil,
    listFormSize, List.sum_nil, Nat.zero_add, Nat.zero_mul, Nat.add_zero] at hsz; have h400 : 400 * 2 ^ 2 * d.treeSize =
    1600 * d.treeSize := (by ring); exact ⟨blk, hsp.1, hsp.2.1, hsp.2.2.1, ⟨prev.length + blk.length - 1,
    by rw [irLen]; exact Nat.sub_lt (Nat.add_pos_right _ hsp.1) Nat.one_pos, hsp.2.2.1, hmax⟩, hsp.2.2.2.1, lT hsz
    (h400 ▸ mlL 1600 hd)⟩
private theorem onTape_emitList {hyps : List PForm} {D : DQBF} {base : Nat} {defs : List IED} (hhyps : ∀ h ∈ hyps,
  h.maxVarSucc ≤ base + defs.length) (prev ps : List PForm) (hps : ∀ p ∈ ps, OT base defs prev p) (goal : PForm) (hmax :
  goal.maxVarSucc ≤ base + defs.length) (d : FDeriv (ps ++ hyps) goal) (F B : Nat) (hF : ∀ p ∈ ps, p.formSize ≤ F)
  (hgoal : goal.formSize ≤ F) (hd : d.treeSize ≤ B) : ∃ blk : List IES, 0 < blk.length ∧ ieC hyps D base defs
  prev blk = true ∧ (ieR prev blk).getD (prev.length + blk.length - 1) bot = goal ∧ OT base defs (ieR prev blk) goal ∧
  (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ 401 * (ps.length * (F + 1) + F + 3) ^ 2 *
  (B + 1) := by
  have hprems : ∃ prems : List (PForm × Nat), prems.map Prod.fst = ps ∧
      ∀ q ∈ prems, q.2 < prev.length ∧ prev.getD q.2 bot = q.1 ∧ q.1.maxVarSucc ≤ base + defs.length := by
    clear d hd hmax hgoal hF; induction ps with
    | nil => exact ⟨[], rfl, fun _ hm => by cases hm⟩
    | cons p ps ih =>
      obtain ⟨idx, hi, heq, hm⟩ := hps p m0; obtain ⟨rest, hmap, hrest⟩ := ih fun q hq => hps q (mC _ hq)
      exact ⟨(p, idx) :: rest, by simp [hmap], fun q hq => (mem_cons.mp hq).elim (· ▸ ⟨hi, heq, hm⟩) (hrest q)⟩
  obtain ⟨prems, hmap, hpr⟩ := hprems; let d' : FDeriv (prems.map Prod.fst ++ hyps) goal := hmap ▸ d
  let blk := emitWrappedSteps (base + defs.length) prev.length prems goal d'
  have hsp := emitWrappedSteps_spec hyps D base defs hhyps prev prems goal hmax hpr d'
  have hfs_ps : (ps.map formSize).sum ≤ ps.length * F := by
    clear * - hF; induction ps with | nil => simp | cons p ps ih =>
      have := hF p m0; have := ih fun q hq => hF q (mC _ hq)
      simp only [map_cons, sum_cons, length_cons, add_mul, Nat.one_mul]; omega
  have hprems_len : prems.length = ps.length := (by rw [← length_map Prod.fst, hmap]); have hlist_eq : (ps.map
    formSize).sum = lFS (prems.map Prod.fst) := (by rw [hmap]; rfl); have hmul_ps : ps.length * (F + 1) =
    ps.length * F + ps.length := (by ring); have hle_ps : ps.length ≤ ps.length * (F + 1) := Nat.le_mul_of_pos_right _
    (by omega); have hwrap_fs : (wrapImp (prems.map Prod.fst) goal).formSize ≤ ps.length * (F + 1) + F :=
    (by rw [formSize_wrapImp, hmap]; omega)
  have hts_d' : d'.treeSize ≤ B := by cases hmap; exact hd
  set S := ps.length * (F + 1) + F + 3; have hp1 : lFS (prems.map Prod.fst) + prems.length + 2 ≤ S :=
    (by rw [← hlist_eq]; omega); have hp2 : prems.length * (wrapImp (prems.map Prod.fst) goal).formSize ≤ S ^ 2 :=
    Nat.pow_two S ▸ ml2 (by omega) (by omega); have hm1 := ml2 (mlL 400 (plL hp1 2)) hts_d'; have h400 : 401 * S ^ 2 *
    (B + 1) = 400 * S ^ 2 * B + S ^ 2 * B + 401 * S ^ 2 := (by ring); have hsz' : ieS blk ≤ 401 * S ^ 2 * (B + 1) :=
    (by have := hsp.2.2.2.2; change ieS blk ≤ _ at this; omega); exact ⟨blk, hsp.1, hsp.2.1, hsp.2.2.1, ⟨prev.length +
    blk.length - 1, by rw [irLen]; exact Nat.sub_lt (Nat.add_pos_right _ hsp.1) Nat.one_pos, hsp.2.2.1, hmax⟩,
    hsp.2.2.2.1, hsz'⟩
private theorem onTape_emitUnivRed {hyps : List PForm} {Φ : DQBF} {base : Nat} {defs : List IED} (prev : List
  PForm) (u : Nat) (b : Bool) (φ : PForm) (hu : u ∈ Φ.univVars) (hall : pformIndVarsAllowed Φ base defs u φ = true)
  (hmax : (pSB u b φ).maxVarSucc ≤ base + defs.length) (hφ : OT base defs prev φ) : ∃ step : IES, ieC hyps Φ base
  defs prev [step] = true ∧ (ieR prev [step]).getD prev.length bot = pSB u b φ ∧ OT base defs (ieR prev [step]) (pSB u b
  φ) ∧ (∀ k < prev.length, (ieR prev [step]).getD k bot = prev.getD k bot) ∧ ieS [step] ≤ 3 * φ.formSize := by
  obtain ⟨idx, hi, heq, _⟩ := hφ; have hsp := emitOneUnivRed_spec hyps Φ base defs prev u b idx φ hi heq hu hall; exact
    ⟨emitOneUnivRed u b idx φ, hsp.1, hsp.2.1, ⟨prev.length, by rw [irLen]; simp, hsp.2.1, hmax⟩, hsp.2.2.1, hsp.2.2.2⟩
private theorem otPC {hyps : List PForm} {Φ : DQBF} {defs : List IED} {base topIdx : Nat} (hge : dVB Φ ≤ base)
  (prev : List PForm) (hpos : 0 < prev.length) (htL : topIdx < prev.length) (htE : prev.getD topIdx bot = top)
  (conds : List (Nat × Bool)) (body : PForm) (hbM : body.maxVarSucc ≤ base + defs.length) (hla : prev.getD
  (prev.length - 1) bot = cIm conds body) (hN : (conds.map Prod.fst).Nodup) (hcO : ∀ ub ∈ conds, ub.1 ∈
  Φ.univVars ∧ body.occursIn ub.1 = false ∧ ∀ v, body.occursIn v = true → ub.1 ∉ ieD Φ base defs v) : ∃ blk : List
  IES, blk.length = 2 * conds.length ∧ ieC hyps Φ base defs prev blk = true ∧ (ieR prev blk).getD (prev.length +
  blk.length - 1) bot = body ∧ OT base defs (ieR prev blk) body ∧ (∀ k < prev.length, (ieR prev blk).getD k bot =
  prev.getD k bot) ∧ ieS blk ≤ conds.length * (2 * (cIm conds body).formSize + 4) := by
  let b2 := emitUnivRedChain prev.length (prev.length - 1) topIdx body conds; have hb2 := emitUnivRedChain_spec hyps Φ
    hge defs topIdx body hbM conds prev (prev.length - 1) htL htE (by omega) (Or.inr rfl) hla hN
    hcO; exact ⟨b2, hb2.1, hb2.2.1, hb2.1 ▸ hb2.2.2.1, ⟨prev.length + b2.length - 1, by rw [irLen]; omega, hb2.1 ▸
    hb2.2.2.1, hbM⟩, hb2.2.2.2.1, hb2.2.2.2.2⟩
private theorem onTape_listForall {γ : Type} {hyps : List PForm} {Φ : DQBF} {base : Nat} {defs : List IED} (Q : γ
  → Prop) (P : γ → PForm) (B : Nat) (Inv : List PForm → Prop) (hInv_mono : ∀ prev blk, (∀ k < prev.length, (ieR prev
  blk).getD k bot = prev.getD k bot) → Inv prev → Inv (ieR prev blk)) (hstep : ∀ (prev : List PForm) (x : γ), Inv prev →
  Q x → ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ OT base defs (ieR prev blk) (P x) ∧ (∀ k <
  prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ B) : ∀ (xs : List γ) (prev : List PForm), Inv
  prev → (∀ x ∈ xs, Q x) → ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ (∀ x ∈ xs, OT base defs (ieR
  prev blk) (P x)) ∧ (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ xs.length * B
  | [], _, _, _ => ⟨[], rfl, (fun _ h => by cases h), (fun _ _ => rfl), zero_le _⟩
  | x :: xs, prev, hI, hQ => by
      obtain ⟨b1, hc1, ho1, hp1, hs1⟩ := hstep prev x hI (hQ x m0); obtain ⟨b2, hc2, ho2, hp2, hs2⟩ := onTape_listForall
        Q P B Inv hInv_mono hstep xs (ieR prev b1) (hInv_mono prev b1 hp1 hI) (fun y hy => hQ y (mC _ hy)); have hl1 :=
        irLen prev b1; exact ⟨b1 ++ b2, (by rw [icApp, hc1, Bool.true_and]; exact hc2),
        fun y hy => (by rw [irApp]; exact (mem_cons.mp hy).elim (· ▸ otM b2 hp2 ho1) (ho2 y)),
        fun k hk => (by rw [irApp]; exact (hp2 k (by omega)).trans (hp1 k hk)),
        by rw [indExtStepsSize_append, length_cons, succ_mul]; omega⟩
private theorem onTape_compileFold {σ γ : Type} {hyps : List PForm} {Φ : DQBF} {base : Nat} {defs : List IED}
  (clauseOf : σ → γ) (enc : γ → PForm) (validList : List γ → List σ → Bool) (hval_cons : ∀ prev s ss, validList prev (s
  :: ss) = true → validList (prev ++ [clauseOf s]) ss = true) (Inv : List γ → Prop) (Elem : σ → Prop) (B : Nat) (hstep :
  ∀ (prevC : List γ) (prevP : List PForm) (s : σ) (ss : List σ), Inv prevC → Elem s → validList prevC (s :: ss) = true →
  (∀ c ∈ prevC, OT base defs prevP (enc c)) → Inv (prevC ++ [clauseOf s]) ∧ ∃ blk : List IES, 0 < blk.length ∧
  ieC hyps Φ base defs prevP blk = true ∧ (ieR prevP blk).getD (prevP.length + blk.length - 1) bot = enc (clauseOf s) ∧
  OT base defs (ieR prevP blk) (enc (clauseOf s)) ∧ (∀ k < prevP.length, (ieR prevP blk).getD k bot = prevP.getD k bot)
  ∧ ieS blk ≤ B) : ∀ (ss : List σ) (prevC : List γ) (prevP : List PForm), Inv prevC → (∀ s ∈ ss, Elem s) → validList
  prevC ss = true → (∀ c ∈ prevC, OT base defs prevP (enc c)) → ∃ out : List IES, ieC hyps Φ base defs prevP out
  = true ∧ (∀ hne : ss ≠ [], 0 < out.length ∧ (ieR prevP out).getD (prevP.length + out.length - 1) bot = enc (clauseOf
  (ss.getLast hne))) ∧ (ss = [] → out = []) ∧ ieS out ≤ ss.length * B
  | [], _, _, _, _, _, _ => ⟨[], rfl, fun h => absurd rfl h, fun _ => rfl, zero_le _⟩
  | s :: ss, prevC, prevP, hInv, hEl, hvl, hmap => by
      obtain ⟨hInv1, blk, hpos, hck, hla, hon, hpres, hsz⟩ := hstep prevC prevP s ss hInv (hEl s m0) hvl hmap
      have hmap1 : ∀ c ∈ prevC ++ [clauseOf s], OT base defs (ieR prevP blk) (enc c) := fun c hc =>
        (mem_append.mp hc).elim (fun hm => otM blk hpres (hmap c hm)) fun hm => (mem_singleton.mp hm) ▸ hon
      obtain ⟨rest, hr_chk, hr_last, hr_nil, hr_sz⟩ := onTape_compileFold clauseOf enc validList hval_cons Inv Elem B
        hstep ss (prevC ++ [clauseOf s]) (ieR prevP blk) hInv1 (fun x hx => hEl x (mC _ hx)) (hval_cons prevC s ss hvl)
        hmap1; refine ⟨blk ++ rest, by rw [icApp, hck, Bool.true_and]; exact hr_chk, ?_, (fun h => by cases h),
        by rw [indExtStepsSize_append, length_cons, succ_mul]; omega⟩
      intro hne; cases ss with
      | nil => obtain rfl := hr_nil rfl; rw [List.append_nil]; exact ⟨hpos, by simpa using hla⟩
      | cons s' ss' =>
        have hrl := hr_last (List.cons_ne_nil _ _); have hlen1 := irLen prevP blk; refine ⟨by rw [length_append]; omega,
          ?_⟩; rw [irApp, show prevP.length + (blk ++ rest).length - 1 = (indExtRun prevP blk).length + rest.length - 1
          by rw [hlen1, length_append]; have := hrl.1; omega]; simpa [List.getLast_cons (List.cons_ne_nil s' ss')] using
          hrl.2
private theorem exBot {Φ : DQBF} {base : Nat} (hge : dVB Φ ≤ base) {defs : List IED} (hvl : ieV Φ base defs = true) {out
  : List IES} (hck : indExtStepsValid Φ base defs [] out = true) (hbot : OT base defs (ieR [] out) bot) {S : Nat} (hsz :
  ieS out ≤ S) : ∃ π : IndExtFregeProof Φ, π.proofSize ≤ lFS (ieH base defs) + S + 1 := by
  obtain ⟨idx, hidx, heq, _⟩ := hbot
  have hlen : idx < out.length := by rw [irLen, length_nil, Nat.zero_add] at hidx; exact hidx
  have hne : out.take (idx + 1) ≠ [] := by simp [List.ne_nil_of_length_pos (by omega : 0 < out.length)]
  have hv_take : indExtStepsValid Φ base defs [] (out.take (idx + 1)) = true := by
    have hv' := hck; rw [indExtStepsValid] at hv' ⊢
    rw [← List.take_append_drop (idx + 1) out, icApp, and_eq_true] at hv'; exact hv'.1
  have hla : ((out.take (idx + 1)).getLast hne).formula = bot := by
    have hl : (ieR [] out).getD idx bot = (out[idx]'hlen).formula := by
      rw [irEqM, List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlen]; rfl
    have h1 : (out.take (idx + 1)).getLast hne = out[idx]'hlen := by
      rw [List.getLast_eq_getElem, List.getElem_take]
      simp only [show (out.take (idx + 1)).length - 1 = idx by rw [List.length_take_of_le (by omega)]; omega]
    rw [h1, ← hl, heq]
  refine ⟨⟨base, hge, defs, hvl, out.take (idx + 1), hv_take, hne, hla⟩, ?_⟩
  have hst : lFS ((out.take (idx + 1)).map IndExtStep.formula) ≤ ieS out := by
    calc lFS ((out.take (idx + 1)).map IndExtStep.formula)
        ≤ ieS (out.take (idx + 1)) + ieS (out.drop (idx + 1)) := by
          simp only [indExtStepsSize_eq]; exact Nat.le_add_right _ _
      _ = ieS out := by rw [← indExtStepsSize_append, List.take_append_drop]
  dsimp only [IndExtFregeProof.proofSize]; rw [flFS, Nat.zero_add]; omega
/-! ### Bounded Hilbert Engine (`BDeriv`) & `PCNF`/`DQBF`/`IndExtDef` Helpers -/
private abbrev BDeriv (Γ : List PForm) (B : Nat) (φ : PForm) : Prop := ∃ d : FDeriv Γ φ, d.treeSize ≤ B
private abbrev BD := BDeriv
private theorem bm {Γ : List PForm} {B₁ B₂ : Nat} {φ : PForm} (hle : B₁ ≤ B₂) (h : BD Γ B₁ φ) :
    BD Γ B₂ φ := ⟨h.choose, lT h.choose_spec hle⟩
private theorem bc {Γ : List PForm} {B : Nat} {φ ψ : PForm} (heq : φ = ψ) (h : BD Γ B φ) :
    BD Γ B ψ := by subst heq; exact h
private theorem bw {Γ Γ' : List PForm} {B : Nat} {φ : PForm} (hsub : ∀ x ∈ Γ, x ∈ Γ') (h : BD Γ B φ) :
    BD Γ' B φ := ⟨h.choose.weaken hsub, by rw [FDeriv.treeSize_weaken]; exact h.choose_spec⟩
private theorem bh {Γ : List PForm} {φ : PForm} (h : φ ∈ Γ) : BD Γ φ.formSize φ := ⟨.hyp Γ φ h, le_refl _⟩
private theorem bmp {Γ : List PForm} {B₁ B₂ : Nat} {A B : PForm} (h1 : BD Γ B₁ (A.imp B)) (h2 : BD Γ B₂ A) : BD Γ (B₁ +
  B₂ + B.formSize) B := ⟨.mp h1.choose h2.choose, by
    have := h1.choose_spec; have := h2.choose_spec
    change h1.choose.treeSize + h2.choose.treeSize + B.formSize ≤ _; omega⟩
private theorem bded {Γ : List PForm} {B : Nat} (A : PForm) {C : PForm} (h : BD (A :: Γ) B C) : BD Γ (64 * (A.formSize +
  1) * (B + 1)) (A.imp C) := ⟨fDeriv_deduction_cons A h.choose, lT (fDeriv_deduction_cons_treeSize_le A h.choose)
  (ml2 (by omega) (by have := h.choose_spec; omega))⟩
private theorem befq (Γ : List PForm) (A : PForm) : BD Γ (32 * A.formSize + 80) (bot.imp A) :=
  ⟨fDeriv_efq Γ A, fDeriv_efq_treeSize_le Γ A⟩
private theorem bdne {Γ : List PForm} {B : Nat} {A : PForm} (h : BD Γ B A.neg.neg) : BD Γ (B + 3 * A.formSize + 6) A :=
  ⟨.mp (.axDN Γ A) h.choose, by
    have := h.choose_spec; change (FDeriv.axDN Γ A).treeSize + h.choose.treeSize + A.formSize ≤ _
    simp only [FDeriv.treeSize, formSize]; omega⟩
private theorem bMD (ps hyps : List PForm) {goal : PForm} {B : Nat} (h : BD (ps ++ hyps) B goal) : BD hyps (400 *
  (lFS ps + ps.length + 2) ^ 2 * B) (wrapImp ps goal) := ⟨fDeriv_multi_deduction ps hyps h.choose,
  lT (fDeriv_multi_deduction_treeSize_le ps hyps h.choose) (mlL _ h.choose_spec)⟩
private theorem bEW {α : Type} {Γ : List PForm} (f : α → PForm) {goal : PForm} (M B₀ B : Nat) (hM : ∀ x, (f x).formSize
  ≤ M) (xs : List α) (hxs : ∀ x ∈ xs, BD Γ B (f x)) (hd : BD Γ B₀ (wrapImp (xs.map f) goal)) : BD Γ (B₀ +
  xs.length * (B + xs.length * (M + 1) + goal.formSize)) goal := by
  choose fn hfn using hxs; exact ⟨fDeriv_elimMapWrap Γ f xs fn hd.choose,
    lT (fDeriv_elimMapWrap_treeSize_le Γ f M hM xs fn B hfn hd.choose) (Nat.add_le_add_right hd.choose_spec _)⟩
private theorem ba1 {Γ : List PForm} {B : Nat} {X Y : PForm} (h : BD Γ B (X.and Y)) : BD Γ (B + 40 * (X.formSize +
  Y.formSize + 6)) X := ⟨.mp (.axDN Γ X) (fDeriv_comp h.choose (.mp (.axS Γ X bot Y.neg) (fDeriv_liftImp X (.axK Γ bot
  Y)))), by
  suffices hs : ∀ d0 : FDeriv Γ ((X.imp (Y.imp bot)).imp bot), (FDeriv.mp (.axDN Γ X) (fDeriv_comp d0 (.mp (.axS Γ X bot
    (Y.imp bot)) (fDeriv_liftImp X (.axK Γ bot Y))))).treeSize ≤ d0.treeSize + 40 * (X.formSize + Y.formSize + 6) from
    lT (hs h.choose) (Nat.add_le_add_right h.choose_spec _)
  intro d0; rw [FDeriv.treeSize]; refine lT (Nat.add_le_add_right (Nat.add_le_add_left (fDeriv_comp_treeSize_le d0 _) _)
    X.formSize) ?_; simp only [FDeriv.treeSize, fDeriv_liftImp_treeSize, formSize]; omega⟩
private theorem ba2 {Γ : List PForm} {B : Nat} {X Y : PForm} (h : BD Γ B (X.and Y)) : BD Γ (B + 30 * (X.formSize +
  Y.formSize + 6)) Y := ⟨.mp (.axDN Γ Y) (fDeriv_comp h.choose (.axK Γ Y.neg X)), by
  suffices hs : ∀ d0 : FDeriv Γ ((X.imp (Y.imp bot)).imp bot), (FDeriv.mp (.axDN Γ Y) (fDeriv_comp d0 (.axK Γ (Y.imp
    bot) X))).treeSize ≤ d0.treeSize + 30 * (X.formSize + Y.formSize + 6) from lT (hs h.choose)
    (Nat.add_le_add_right h.choose_spec _)
  intro d0; rw [FDeriv.treeSize]; refine lT (Nat.add_le_add_right (Nat.add_le_add_left (fDeriv_comp_treeSize_le d0 _) _)
    Y.formSize) ?_; simp only [FDeriv.treeSize, formSize]; omega⟩
private theorem baI {Γ : List PForm} {B₁ B₂ : Nat} {X Y : PForm} (h1 : BD Γ B₁ X) (h2 : BD Γ B₂ Y) : BD Γ (64 *
  (X.formSize + Y.formSize + 4) * (B₁ + B₂ + X.formSize + 2 * Y.formSize + 8)) (X.and Y) := by
  let H := X.imp (Y.imp bot); have hb := bmp (bmp (bh (Γ := H :: Γ) m0) (bw (fun _ hx => mC _ hx) h1)) (bw (fun _ hx =>
    mC _ hx) h2); refine bm ?_ (bded H hb); have hH : H.formSize = X.formSize + Y.formSize + 3 :=
    (by simp [H, formSize]; omega); have hY : (Y.imp bot).formSize = Y.formSize + 2 := (by simp [formSize]; omega); rw
    [hH, hY]; exact ml2 (by omega) (by simp [formSize]; omega)
private theorem boL {Γ : List PForm} {B : Nat} {X Y : PForm} (h : BD Γ B X) :
    BD Γ (64 * (X.formSize + 3) * (B + 35 * Y.formSize + X.formSize + 85)) (X.or Y) := by
  have hy := bmp (befq (X.neg :: Γ) Y) (bmp (bh (Γ := X.neg :: Γ) m0) (bw (fun _ hx => mC _ hx) h)); refine bm ?_ (bded
    X.neg hy); change 64 * ((X.imp bot).formSize + 1) * _ ≤ _; simp [formSize]; exact ml2 (by omega) (by omega)
private theorem boR {Γ : List PForm} {B : Nat} {X Y : PForm} (h : BD Γ B Y) : BD Γ (B + 2 * X.formSize + 3 * Y.formSize
  + 10) (X.or Y) := bm (by simp only [FDeriv.treeSize, PForm.neg, PForm.or, formSize]; omega) (bmp ⟨.axK Γ Y X.neg,
  le_refl _⟩ h)
private theorem bCS {Γ : List PForm} {B₁ B₂ : Nat} (A : PForm) {C : PForm} (h1 : BD (A :: Γ) B₁ C) (h2 : BD (A.neg :: Γ)
  B₂ C) : BD Γ (400000 * (A.formSize + C.formSize + 4) ^ 3 * (B₁ + B₂ + 1)) C := by
  set X := A.formSize + C.formSize + 4; set Y := B₁ + B₂ + 1; let Γ' := C.neg :: Γ; have hX1 : 1 ≤ X := (by omega); have
    hY1 : 1 ≤ Y := (by omega)
  have hX2 : X ≤ X ^ 2 := by simpa [pow_one] using plR hX1 (by decide : 1 ≤ 2)
  have hX3 : X ^ 2 ≤ X ^ 3 := plR hX1 (by decide : 2 ≤ 3); have hXY : X ≤ X * Y := Nat.le_mul_of_pos_right X hY1; have
    hX2Y : X ^ 2 ≤ X ^ 2 * Y := Nat.le_mul_of_pos_right (X ^ 2) hY1; have hAf : (A.imp bot).formSize = A.formSize + 2 :=
    (by simp [formSize]; omega); have hCf : (C.imp bot).formSize = C.formSize + 2 := (by simp [formSize]; omega); have
    d1 : BD Γ' (64 * X * Y) (A.imp C) := bm (ml2 (mlL 64 (by omega)) (by omega)) (bded A (bw (fun x hx => (mem_cons.mp
    hx).elim (· ▸ m0) fun h => mC _ (mC _ h)) h1)); have d2 : BD Γ' (64 * X * Y) (A.neg.imp C) := bm
    (by simp only [PForm.neg]; rw [hAf]; exact ml2 (mlL 64 (by omega)) (by omega)) (bded A.neg (bw (fun x hx =>
    (mem_cons.mp hx).elim (· ▸ m0) fun h => mC _ (mC _ h)) h2))
  have hna : BD Γ' (4224 * X ^ 2 * Y) A.neg := by
    refine bm ?_ (bded A (bmp (bh (Γ := A :: Γ') (mC _ m0)) (bmp (bw (fun _ hx => mC _ hx) d1) (bh m0)))); rw [hCf];
      change 64 * (A.formSize + 1) * (_ + 1 + 1) ≤ _; have h1' : C.formSize + 2 + (64 * X * Y + A.formSize + C.formSize)
      + 1 + 1 ≤ 66 * X * Y := (by dsimp only [X] at *; nlinarith)
    exact lT (ml2 (mlL 64 (by omega)) h1') (le_of_eq (by ring : 64 * X * (66 * X * Y) = 4224 * X ^ 2 * Y))
  refine bm ?_ (bdne (bded C.neg (bmp (bh (Γ := Γ') m0) (bmp d2 hna)))); simp only [PForm.neg]; rw [hCf]; have hBf :
    bot.formSize = 1 := rfl; rw [hBf]; have h64 : 64 * X * Y ≤ 64 * X ^ 2 * Y := mlR Y (mlL 64 hX2); have hin :
    C.formSize + 2 + (64 * X * Y + 4224 * X ^ 2 * Y + C.formSize) + 1 + 1 ≤ 4292 * X ^ 2 * Y :=
    (by dsimp only [X] at *; nlinarith)
  have htop : 64 * (C.formSize + 2 + 1) * (C.formSize + 2 + (64 * X * Y + 4224 * X ^ 2 * Y + C.formSize) + 1 + 1) ≤
      274688 * X ^ 3 * Y := by
    exact lT (ml2 (mlL 64 (by omega)) hin) (le_of_eq (by ring : 64 * X * (4292 * X ^ 2 * Y) = 274688 * X ^ 3 * Y))
  have hX3Y : X ≤ X ^ 3 * Y := lT (lT hX2 hX3) (Nat.le_mul_of_pos_right _ hY1); nlinarith
private theorem lfsC (cs : List (Nat × Bool)) : lFS (cs.map clP) ≤ 3 * cs.length := by
  induction cs with
  | nil => simp [listFormSize]
  | cons p ps ih =>
    rcases p with ⟨u, b'⟩
    have hp : (clP (u, b')).formSize ≤ 3 := by cases b' <;> simp [condLitToPForm, PForm.neg, formSize]
    simp only [map_cons, listFormSize, sum_cons, length_cons] at ih ⊢; omega
private theorem bqE {Ξ : List PForm} {Bl M : Nat} : ∀ (ls : QClause) (B0 : Nat), ls.length ≤ M → (∀ l ∈ ls, BD Ξ Bl (qlP
  l).neg) → BD Ξ B0 (qcp ls) → BD Ξ (B0 + ls.length * (Bl + 6 * M + 7)) bot
  | [], _, _, _, hd => bm (by simp) hd
  | l :: ls, B0, hlen, hlit, hd => by
      rw [length_cons] at hlen; have hfs := fsQC ls; have hmp : BD Ξ (B0 + Bl + 6 * M + 7) (qcp ls) := bm (by omega)
        (bmp hd (hlit l m0)); refine bm ?_ (bqE (M := M) ls (B0 + Bl + 6 * M + 7) (by omega) (fun x hx => hlit x (mC _
        hx)) hmp); simp only [length_cons, add_mul, Nat.one_mul]; omega
private theorem bcB {ec : QClause} {conds : List (Nat × Bool)} {hyps : List PForm} {Bbot M : Nat} (hec : ec.length ≤ M)
  (hcs : conds.length ≤ M) (hbot : BD (nLt ec ++ (conds.map clP ++ hyps)) Bbot bot) : BD hyps (92160000 * (M + 1) ^ 4 *
  Bbot) (cIm conds (qcp ec)) := by
  set W := M + 1; have h1 : BD (conds.map clP ++ hyps) (14400 * W ^ 2 * Bbot) (qcp ec) := by
    refine bm ?_ (bc (qClauseToPForm_eq_wrapImp _).symm (bMD _ _ hbot))
    have hl := listFormSize_negLits_le ec; have hlen : (nLt ec).length = ec.length := by simp [negLits]
    have hsq : (lFS (nLt ec) + (nLt ec).length + 2) ^ 2 ≤ 36 * W ^ 2 := by
      exact lT (plL (by omega) 2) (le_of_eq (by ring : (6 * W) ^ 2 = 36 * W ^ 2))
    exact lT (mlR _ (mlL 400 hsq)) (le_of_eq (by ring : 400 * (36 * W ^ 2) * Bbot = 14400 * W ^ 2 * Bbot))
  refine bm ?_ (bMD (conds.map clP) hyps h1); have hcm := lfsC conds
  have hsq : (lFS (conds.map clP) + (conds.map clP).length + 2) ^ 2 ≤ 16 * W ^ 2 := by
    exact lT (plL (by simp only [length_map]; omega) 2) (le_of_eq (by ring : (4 * W) ^ 2 = 16 * W ^ 2))
  calc _ ≤ 400 * (16 * W ^ 2) * (14400 * W ^ 2 * Bbot) := mlR _ (mlL 400 hsq)
    _ = 92160000 * W ^ 4 * Bbot := by rw [show W ^ 4 = W ^ 2 * W ^ 2 by ring]; ring
private theorem bnI {Γ : List PForm} {B₁ B₂ : Nat} {z x : Nat} {s : Bool} (hiff : BD Γ B₁ ((var z).iff (var x))) (hnl :
  BD Γ B₂ (qlP ⟨z, s⟩).neg) : BD Γ (256 * (B₁ + B₂ + 500)) (qlP ⟨x, s⟩).neg := by
  have hfs : ((var z).imp (var x)).formSize + ((var x).imp (var z)).formSize + 6 = 12 := (by simp [formSize]); cases s
  · have himp := ba1 hiff; rw [hfs] at himp; have hvu := bmp himp (bdne (bc (by simp [qLitToPForm, PForm.neg]) hnl));
      have hd := bded (var x).neg (bmp (bh m0) (bw (fun _ hm => mC _ hm) hvu)); simp only [formSize_neg, formSize]
      at hd; exact bm (by omega) (bc (by simp [qLitToPForm, PForm.neg]) hd)
  · have himp := ba2 hiff; rw [hfs] at himp; have hnl0 : BD Γ B₂ (var z).neg := bc (by simp [qLitToPForm]) hnl; have hd
      := bded (var x) (bmp (bw (fun _ hm => mC _ hm) hnl0) (bmp (bw (fun _ hm => mC _ hm) himp) (bh m0))); simp only
      [formSize] at hd; exact bm (by omega) (bc (by simp [qLitToPForm, PForm.neg]) hd)
private theorem bnC {Γ : List PForm} {u : Nat} {s : Bool} (hm : clP (u, !s) ∈ Γ) : BD Γ 4000 (qlP ⟨u, s⟩).neg := by
  cases s
  · have h1 : BD Γ 3 (var u) := bm (by simp [condLitToPForm, formSize]) (bc (by simp [condLitToPForm]) (bh hm)); have hd
      := bded (var u).neg (bmp (bh m0) (bw (fun _ hx => mC _ hx) h1)); simp only [formSize_neg, formSize] at hd;
      exact bm (by omega) (bc (by simp [qLitToPForm, PForm.neg]) hd)
  · exact bm (by simp [condLitToPForm, PForm.neg, formSize]) (bc (by simp [condLitToPForm, qLitToPForm]) (bh hm))
private theorem mQO {P : Prefix} {q : Quant} {v : Nat} (h : quantOf P v = some q) : (q, v) ∈ P := by
  induction P with | nil => cases h | cons hd rest ih =>
    rcases hd with ⟨q', w⟩; simp only [quantOf] at h; by_cases hvw : v = w
    · subst hvw; simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact m0
    · simp only [hvw, ↓reduceIte] at h; exact mC _ (ih h)
private theorem qOM {P : Prefix} (hN : (prefixVars P).Nodup)
    {q : Quant} {v : Nat} (hm : (q, v) ∈ P) : quantOf P v = some q := by
  induction P with | nil => cases hm | cons hd rest ih =>
    rcases hd with ⟨q', w⟩; obtain ⟨hw, hrest⟩ := List.nodup_cons.mp hN
    rcases mem_cons.mp hm with h | h
    · cases h; simp [quantOf]
    · simp only [quantOf, show v ≠ w from fun he => hw (he ▸ mem_map.mpr ⟨(q, v), h, rfl⟩), ↓reduceIte]
      exact ih hrest h
private theorem mPU {Φ : PCNF} {u : Nat} : u ∈ (p2d Φ).univVars ↔ quantOf Φ.qprefix u = some .univ := by
  constructor
  · intro hu; simp only [pcnfToDQBF, mem_map, mem_filter, Prod.exists] at hu
    obtain ⟨q, w, ⟨hm, hq⟩, rfl⟩ := hu; obtain rfl : q = .univ := by simpa using hq
    exact qOM Φ.wf_prefix hm
  · intro hq; simp only [pcnfToDQBF, mem_map, mem_filter]; exact ⟨(.univ, u), ⟨mQO hq, rfl⟩, rfl⟩
private theorem mPE {Φ : PCNF} {y : Nat} : y ∈ (p2d Φ).existVars ↔ quantOf Φ.qprefix y = some .exist := by
  constructor
  · intro hy; simp only [pcnfToDQBF, mem_map, mem_filter, Prod.exists] at hy
    obtain ⟨q, w, ⟨hm, hq⟩, rfl⟩ := hy; obtain rfl : q = .exist := by simpa using hq
    exact qOM Φ.wf_prefix hm
  · intro hq; simp only [pcnfToDQBF, mem_map, mem_filter]; exact ⟨(.exist, y), ⟨mQO hq, rfl⟩, rfl⟩
private theorem mPD {Φ : PCNF} {y u : Nat} :
    u ∈ (p2d Φ).depSet y ↔ quantOf Φ.qprefix u = some .univ ∧ levelOf Φ.qprefix u < levelOf Φ.qprefix y := by
  constructor
  · intro hu; simp only [pcnfToDQBF, mem_map, mem_filter, and_eq_true, decide_eq_true_eq, Prod.exists] at hu
    obtain ⟨q, w, ⟨hm, hqu, hlt⟩, rfl⟩ := hu; obtain rfl : q = .univ := by simpa using hqu
    exact ⟨qOM Φ.wf_prefix hm, hlt⟩
  · rintro ⟨hq, hlt⟩; simp only [pcnfToDQBF, mem_map, mem_filter, and_eq_true, decide_eq_true_eq]
    exact ⟨(.univ, u), ⟨mQO hq, rfl, hlt⟩, rfl⟩
private theorem mvQL {l : QLit} {N : Nat} (h : l.var < N) : (qlP l).maxVarSucc ≤ N := by
  cases hs : l.sign <;> simp [qLitToPForm, hs, PForm.neg, maxVarSucc] <;> exact h
private theorem mvQC {c : QClause} {N : Nat} (hc : ∀ l ∈ c, l.var < N) : (qcp c).maxVarSucc ≤ N := by
  induction c with | nil => exact zero_le N | cons l ls ih =>
    simp only [qClauseToPForm, PForm.or, PForm.neg, maxVarSucc, max_le]
    exact ⟨⟨mvQL (hc l m0), zero_le N⟩, ih fun l' hl' => hc l' (mC _ hl')⟩
private theorem fsQL (l : QLit) : (qlP l).formSize ≤ 3 := by
  cases hs : l.sign <;> simp [qLitToPForm, hs, PForm.neg, formSize]
private theorem fsSB (u : Nat) (b : Bool) (φ : PForm) : (pSB u b φ).formSize ≤ 3 * φ.formSize := by
  have h := PForm.formSize_subst_le (fun v => if v = u then (if b then top else bot) else var v) φ 3 (by omega) (fun v _
    => by split <;> [cases b <;> simp [top, formSize]; simp [formSize]])
  rwa [Nat.mul_comm] at h
private theorem mvSB {u N : Nat} (b : Bool) : ∀ {φ : PForm}, φ.maxVarSucc ≤ N → (pSB u b φ).maxVarSucc ≤ N
  | .var w, h => by dsimp only [pformSubstBool, PForm.subst]; by_cases hwu : w = u
                    { subst hwu; cases b <;> simp [top, maxVarSucc] }; { simpa [hwu] using h }
  | .bot, _ => zero_le N | .imp _ _, h => let h' := max_le.mp h; max_le.mpr ⟨mvSB b h'.1, mvSB b h'.2⟩
private theorem occQC {c : QClause} {v : Nat} : (qcp c).occursIn v = true → ∃ l ∈ c, l.var = v := by
  induction c with | nil => simp [qClauseToPForm, PForm.occursIn] | cons l ls ih =>
    intro h; simp only [qClauseToPForm, PForm.or, PForm.occursIn, or_eq_true] at h; rcases h with hl | hls
    · exact ⟨l, m0, by
        cases hs : l.sign <;> simp [qLitToPForm, hs, PForm.neg, PForm.occursIn] at hl <;> exact hl.symm⟩
    · obtain ⟨l', hl', he⟩ := ih hls; exact ⟨l', mC _ hl', he⟩
private theorem evApp (Φ : DQBF) : ∀ (d₁ d₂ : List IED) (b : Nat), ieV Φ b d₁ = true → ieV Φ (b + d₁.length) d₂ =
  true → ieV Φ b (d₁ ++ d₂) = true
  | [], _, _, _, h2 => by simpa using h2
  | _ :: ds, d₂, b, h1, h2 => by
      simp only [indExtExtValid, List.cons_append, and_eq_true] at h1 ⊢
      exact ⟨h1.1, evApp Φ ds d₂ (b + 1) h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1 ds.length] using h2)⟩
private theorem bDepApp (Φ : DQBF) (base : Nat) : ∀ (d₁ d₂ : List IED) (acc : List (List Nat)), buildIndExtDeps Φ
  base (d₁ ++ d₂) acc = buildIndExtDeps Φ base d₂ (buildIndExtDeps Φ base d₁ acc)
  | [], _, _ => rfl | _ :: ds, d₂, _ => bDepApp Φ base ds d₂ _
private theorem bDepLen (Φ : DQBF) (base : Nat) :
    ∀ (ds : List IED) (acc : List (List Nat)), (buildIndExtDeps Φ base ds acc).length = acc.length + ds.length
  | [], _ => by simp [buildIndExtDeps]
  | _ :: ds, acc => by dsimp only [buildIndExtDeps]; rw [bDepLen Φ base ds]; simp; omega
private theorem bDepGD (Φ : DQBF) (base : Nat) : ∀ (ds : List IED) (acc : List (List Nat)) {i : Nat}, i <
  acc.length → (buildIndExtDeps Φ base ds acc).getD i [] = acc.getD i []
  | [], _, _, _ => rfl
  | _ :: ds, acc, i, hi => by
      dsimp only [buildIndExtDeps]; rw [bDepGD Φ base ds _ (by simp; omega), List.getD_eq_getElem?_getD,
        List.getElem?_append_left hi, ← List.getD_eq_getElem?_getD]
private theorem depAppL (Φ : DQBF) (base : Nat) (d₁ d₂ : List IED)
    {v : Nat} (hv : v < base + d₁.length) : ieD Φ base (d₁ ++ d₂) v = ieD Φ base d₁ v := by
  dsimp only [indExtDeps, lookupIndExtDeps]; by_cases hvb : v < base; { simp [hvb] }
  · have h1 : v - base < (buildIndExtDeps Φ base d₁ []).length := by rw [bDepLen]; simp; omega
    have h2 : v - base < (buildIndExtDeps Φ base (d₁ ++ d₂) []).length := (by rw [bDepLen]; simp; omega)
    simp only [hvb, ↓reduceIte, h1, h2]; rw [bDepApp, bDepGD Φ base d₂ _ h1]
private theorem axMem : ∀ (base : Nat) (defs : List IED) {j : Nat} (hj : j < defs.length), ieA (base + j)
  (defs[j]'hj) ∈ ieH base defs
  | _, [], _, hj => absurd hj (Nat.not_lt_zero _) | _, _ :: _, 0, _ => m0
  | base, _ :: ds, j + 1, hj => mC _ (by
      simpa [show (base + 1) + j = base + (j + 1) by omega] using axMem (base + 1) ds (Nat.lt_of_succ_lt_succ hj))
private theorem eTBS (Φ : DQBF) (base : Nat) (_hge : dVB Φ ≤ base) (defs : List IED)
    (hhM : ∀ h ∈ ieH base defs ++ dmP Φ, h.maxVarSucc ≤ base + defs.length) :
    let hyps := ieH base defs ++ dmP Φ
    ∃ bTop : List IES, 0 < bTop.length ∧ ieC hyps Φ base defs [] bTop = true ∧
      (ieR [] bTop).getD (bTop.length - 1) bot = top ∧ ieS bTop ≤ 100000 := by
  have hd_le : (fDeriv_top ([] ++ (ieH base defs ++ dmP Φ))).treeSize ≤ 44 := by
    dsimp only [fDeriv_top]; have h0 := fDeriv_id_treeSize_le ([] ++ (ieH base defs ++ dmP Φ)) bot; simp only [formSize,
      Nat.mul_one] at h0; exact h0
  obtain ⟨bTop, hp, hck, hla, _, _, hsz⟩ := otE0 (D := Φ) hhM [] top (by simp [top, maxVarSucc]) (fDeriv_top _)
    44 hd_le; exact ⟨bTop, hp, hck, by simpa using hla, lT hsz (by omega)⟩
/-! ## Section 1: `DQ-Res`, `DQU-Res`, `Q-Res`, & `QU-Res` -> `IndExtFrege + ∀-red` -/
/-- Total symbol complexity of a `DQResStep` list (clause lengths plus step overhead). -/
def dqresStepsSymSize : List DQResStep → Nat
  | [] => 0 | s :: ss => s.clause.length + 1 + dqresStepsSymSize ss
/-- Total symbol complexity of a `DQ-Res` proof plus underlying `DQBF` matrix and prefix bound. -/
def dqresSymSize {Φ : DQBF} (π : DQResProof Φ) : Nat := dqresStepsSymSize π.steps + (dmP Φ).length + dVB Φ + 1
/-- Total symbol complexity of a `DQU-Res` proof plus underlying `DQBF` matrix and prefix bound. -/
def dquresSymSize {Φ : DQBF} (π : DQUResProof Φ) : Nat := dqresStepsSymSize π.steps + (dmP Φ).length + dVB Φ + 1
/-- Total symbol complexity of a `Q-Res` proof plus underlying `PCNF`. -/
def qresSymSize {Φ : PCNF} (π : QResProof Φ) : Nat :=
  (π.steps.map (fun s => s.clause.length + 1)).sum + Φ.matrix.length + pcnfVarBound Φ + 1
/-- Total symbol complexity of a `QU-Res` proof plus underlying `PCNF`. -/
def quresSymSize {Φ : PCNF} (π : QUResProof Φ) : Nat :=
  (π.steps.map (fun s => s.clause.length + 1)).sum + Φ.matrix.length + pcnfVarBound Φ + 1
private theorem p32 {allow : Bool} {Φ : DQBF} {prev : List QClause} {s : DQResStep}
    (hprev : ∀ d ∈ prev, isNonTaut d = true ∧ ∀ l ∈ d, l.var < dVB Φ)
    (hv : s.isValid allow Φ prev = true) : isNonTaut s.clause = true ∧ ∀ l ∈ s.clause, l.var < dVB Φ := by
  cases s with
  | axiomClause c =>
    simp only [DQResStep.isValid, and_eq_true, decide_eq_true_eq] at hv
    exact ⟨hv.2, fun l hl => lt_dqbfVarBound_of_mem_matrix hv.1 hl⟩
  | univRed u idx c =>
    simp only [DQResStep.isValid] at hv; cases hget : prev[idx]? with
    | none => rw [hget] at hv; cases hv
    | some c₀ =>
      rw [hget] at hv; simp only [and_eq_true, decide_eq_true_eq, all_eq_true] at hv
      exact ⟨hv.2, fun l hl => (hprev c₀ (List.mem_of_getElem? hget)).2 l (hv.1.2 l hl).1⟩
  | resolve p iL iR c =>
    simp only [DQResStep.isValid] at hv; cases hL : prev[iL]? with
    | none => rw [hL] at hv; cases hv
    | some cL => cases hR : prev[iR]? with
        | none => rw [hL, hR] at hv; cases hv
        | some cR =>
          rw [hL, hR] at hv; simp only [and_eq_true, decide_eq_true_eq, all_eq_true, or_eq_true] at hv; exact
            ⟨hv.2, fun l hl => (hv.1.2 l hl).elim (fun h1 => (hprev cL (List.mem_of_getElem? hL)).2 l h1.1) (fun h2 =>
            (hprev cR (List.mem_of_getElem? hR)).2 l h2.1)⟩
private theorem p10 : ∀ ss : List DQResStep, ss.length ≤ dqresStepsSymSize ss
  | [] => Nat.le_refl 0 | s :: ss => by have := p10 ss; simp only [length_cons, dqresStepsSymSize]; omega
private theorem p18 : ∀ (ss : List DQResStep) {s : DQResStep}, s ∈ ss → s.clause.length + 1 ≤ dqresStepsSymSize ss
  | [], _, h => by cases h
  | x :: xs, s, h => by
      dsimp only [dqresStepsSymSize]; rcases mem_cons.mp h with rfl | h'
      { omega }; { exact Nat.le_trans (p18 xs h') (by omega) }
private theorem p1 (Φ : DQBF) (base u : Nat) {c₀ : QClause} (hdep : ∀ l ∈ c₀, !decide (l.var ∈ Φ.existVars) || !decide
  (u ∈ Φ.depSet l.var) = true) : pformIndVarsAllowed Φ base [] u (qcp c₀) = true := by
  refine (pformIndVarsAllowed_iff Φ base [] u _).mpr fun v hv => ?_
  obtain ⟨l, hl, rfl⟩ := occQC hv; by_cases hlb : l.var < base
  · by_cases hle : l.var ∈ Φ.existVars
    · right; have hd := hdep l hl
      simp only [hle, decide_true, Bool.not_true, Bool.false_or, Bool.not_eq_true', decide_eq_false_iff_not] at hd
      simpa [indExtDeps, lookupIndExtDeps, hlb, hle] using hd
    · by_cases hlu : l.var = u <;> [exact Or.inl hlu;
        exact Or.inr (by simp [indExtDeps, lookupIndExtDeps, hlb, hle, Ne.symm hlu])]
  · by_cases hlu : l.var = u <;> [exact Or.inl hlu;
      exact Or.inr (by simp [indExtDeps, lookupIndExtDeps, hlb, Ne.symm hlu, buildIndExtDeps])]
private theorem eRWS (Φ : DQBF) (defs : List IED) (base M piv : Nat) (hhM : ∀ h ∈ ieH base defs ++ dmP Φ,
  h.maxVarSucc ≤ base + defs.length) (pPF : List PForm) (cL cR c : QClause) (idxL idxR : Nat) (hLt : idxL <
  pPF.length) (hLe : pPF.getD idxL bot = qcp cL) (hLm : (qcp cL).maxVarSucc ≤ base + defs.length)
  (hRt : idxR < pPF.length) (hRe : pPF.getD idxR bot = qcp cR) (hRm : (qcp cR).maxVarSucc ≤ base +
  defs.length) (hc_max : (qcp c).maxVarSucc ≤ base + defs.length) (hLl : cL.length ≤ M) (hRl : cR.length ≤ M)
  (hc_len : c.length ≤ M) (hL_q : ∀ l ∈ cL, l = ⟨piv, true⟩ ∨ l ∈ c) (hR_q : ∀ l ∈ cR, l = ⟨piv, false⟩ ∨ l ∈ c) :
    let hyps := ieH base defs ++ dmP Φ
    let prems : List (PForm × Nat) := [(qClauseToPForm cL, idxL), (qClauseToPForm cR, idxR)]
    let d := fDeriv_qClause_resolve (prems.map Prod.fst ++ hyps) piv
      (.hyp (prems.map Prod.fst ++ hyps) (qcp cL) m0)
      (.hyp (prems.map Prod.fst ++ hyps) (qcp cR) (mC _ m0)) hL_q hR_q
    let blk := emitWrappedSteps (base + defs.length) pPF.length prems (qcp c) d
    0 < blk.length ∧ ieC hyps Φ base defs pPF blk = true ∧
    (ieR pPF blk).getD (pPF.length + blk.length - 1) bot = qcp c ∧
    (∀ k < pPF.length, (ieR pPF blk).getD k bot = pPF.getD k bot) ∧
    ieS blk ≤ 400000000000000 * (M + 1) ^ 6 := by
  let hyps := ieH base defs ++ dmP Φ; let prems : List (PForm × Nat) := [(qClauseToPForm cL, idxL), (qClauseToPForm cR,
    idxR)]; let d := fDeriv_qClause_resolve (prems.map Prod.fst ++ hyps) piv (.hyp (prems.map Prod.fst ++ hyps) (qcp
    cL) m0) (.hyp (prems.map Prod.fst ++ hyps) (qcp cR) (mC _ m0)) hL_q hR_q; have hcL_fs : (qcp cL).formSize ≤ 6 * (M +
    1) := (by have := fsQC cL; omega); have hcR_fs : (qcp cR).formSize ≤ 6 * (M + 1) := (by have := fsQC cR; omega);
    have hc_fs : (qcp c).formSize ≤ 6 * (M + 1) := (by have := fsQC c; omega); have hts :=
    fDeriv_qClause_resolve_treeSize_le (prems.map Prod.fst ++ hyps) piv (.hyp _ _ m0) (.hyp _ _ (mC _ m0)) hL_q hR_q;
    change d.treeSize ≤ 100000000 * (c.length + 1) ^ 2 * ((qcp cL).formSize + (qcp cR).formSize + (cL.length + cR.length
    + 2) ^ 2) at hts
  have hd_M : d.treeSize ≤ 3000000000 * (M + 1) ^ 4 := by
    have h2 : (cL.length + cR.length + 2) ^ 2 ≤ 4 * (M + 1) ^ 2 :=
      (by rw [show 4 * (M + 1) ^ 2 = (2 * (M + 1)) ^ 2 by ring]; exact plL (by omega) 2)
    have hp2 : M + 1 ≤ (M + 1) ^ 2 := le_self_pow (by decide) _
    calc d.treeSize ≤ 100000000 * (M + 1) ^ 2 * (16 * (M + 1) ^ 2) :=
          lT hts (ml2 (mlL _ (plL (by omega) 2)) (by omega))
      _ ≤ 3000000000 * (M + 1) ^ 4 := by rw [show (M + 1) ^ 4 = (M + 1) ^ 2 * (M + 1) ^ 2 by ring]; nlinarith
  have hsp := emitWrappedSteps_spec hyps Φ base defs hhM pPF prems (qcp c) hc_max (fun q hq => (mem_cons.mp
    hq).elim (· ▸ ⟨hLt, hLe, hLm⟩) fun h2 => (mem_singleton.mp h2) ▸ ⟨hRt, hRe, hRm⟩) d
  have h4 := ml2 (mlL 400 (plL (show lFS (prems.map Prod.fst) + prems.length + 2 ≤ 16 * (M + 1) by
      simp [prems, listFormSize]; omega) 2)) hd_M
  have hwrap : prems.length * (wrapImp (prems.map Prod.fst) (qcp c)).formSize ≤ 40 * (M + 1) ^ 6 :=
    (by rw [formSize_wrapImp]; simp [prems]; have := le_self_pow (show 6 ≠ 0 by decide) (M + 1); omega)
  have h3 : 400 * (lFS (prems.map Prod.fst) + prems.length + 2) ^ 2 * d.treeSize ≤ 307200000000000 * (M + 1) ^
    6 := lT h4 (by rw [show (M + 1) ^ 6 = (M + 1) ^ 2 * (M + 1) ^ 4 from by ring]; ring_nf; omega)
  exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, lT hsp.2.2.2.2 (by clear * - h3 hwrap; omega)⟩
private theorem dqRes1 {allow : Bool} {Φ : DQBF} {M : Nat} (pCl : List QClause) (pPF : List PForm) {s : DQResStep} (ss :
  List DQResStep) (hwf : ∀ d ∈ pCl, isNonTaut d = true ∧ (∀ l ∈ d, l.var < dVB Φ) ∧ d.length ≤ M) (hvl : dqStepsValid
  allow Φ pCl (s :: ss) = true) (hmap : ∀ c ∈ pCl, OT (dVB Φ) [] pPF (qcp c)) (hsM : s.clause.length ≤ M) : (∀ d ∈ pCl
  ++ [s.clause], isNonTaut d = true ∧ (∀ l ∈ d, l.var < dVB Φ) ∧ d.length ≤ M) ∧ ∃ blk : List IES, 0 < blk.length ∧ ieC
  (ieH (dVB Φ) [] ++ dmP Φ) Φ (dVB Φ) [] pPF blk = true ∧ (ieR pPF blk).getD (pPF.length + blk.length - 1) bot = qcp
  s.clause ∧ OT (dVB Φ) [] (ieR pPF blk) (qcp s.clause) ∧ (∀ k < pPF.length, (ieR pPF blk).getD k bot = pPF.getD k bot)
  ∧ ieS blk ≤ 400000000000000 * (M + 1) ^ 6 := by
  simp only [dqStepsValid, and_eq_true] at hvl; have hhM := indExtHyps_and_matrix_maxVarSucc_le Φ (Nat.le_refl _)
    [] rfl; have hwf_s := p32 (fun d hd => ⟨(hwf d hd).1, (hwf d hd).2.1⟩) hvl.1; have hs_max : (qcp
    s.clause).maxVarSucc ≤ dVB Φ + ([] : List IED).length := (by simpa using mvQC hwf_s.2)
  refine ⟨fun d hd => (mem_append.mp hd).elim (hwf d) fun hm => by
    rw [mem_singleton.mp hm]; exact ⟨hwf_s.1, hwf_s.2, hsM⟩, ?_⟩
  let hyps := ieH (dVB Φ) [] ++ dmP Φ; cases s with
  | axiomClause c =>
    have hc : c ∈ Φ.matrix := (by simp only [DQResStep.isValid, and_eq_true, decide_eq_true_eq] at hvl; exact hvl.1.1)
    obtain ⟨blk, hp, hck, hla, hon, hpr, hsz⟩ := otE0 (D := Φ) hhM pPF _ hs_max
      (.hyp _ _ (mR _ (mR _ (mM hc)))) (6 * (M + 1))
      (by change (qcp c).formSize ≤ _; have := fsQC c
          dsimp [DQResStep.clause] at hsM; omega)
    have h16 := plR (Nat.succ_pos M) (show 1 ≤ 6 by decide)
    exact ⟨blk, hp, hck, hla, hon, hpr, lT hsz (by
      rw [pow_one] at h16; calc 1600 * (6 * (M + 1)) = 9600 * (M + 1) := by ring
        _ ≤ _ := ml2 (by omega) h16)⟩
  | univRed u idx c =>
    have hs_v := hvl.1; dsimp only [DQResStep.isValid] at hs_v; cases hget : pCl[idx]? with
    | none => rw [hget] at hs_v; cases hs_v
    | some c₀ =>
      rw [hget] at hs_v; simp only [and_eq_true, decide_eq_true_eq, all_eq_true, or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not] at hs_v; have hc₀_mem := List.mem_of_getElem? hget; have hwc₀ := hwf c₀ hc₀_mem
      have hall := @p1 Φ (dVB Φ) u c₀ fun l hl => by
        by_cases hle : l.var ∈ Φ.existVars
        { simp [hle, (hs_v.1.1.1.2 l hl).resolve_left (by simp [hle])] }; { simp [hle] }
      let b := !(decide (⟨u, true⟩ ∈ c₀)); let φ₀ := qcp c₀; let ψ := pSB u b φ₀; have hψ_max := mvSB (u := u) b
        (by simpa [φ₀] using mvQC hwc₀.2.1); obtain ⟨uStep, hu_chk, _, hu_on, hu_pr, hu_sz⟩ := onTape_emitUnivRed (hyps
        := hyps) pPF u b φ₀ hs_v.1.1.1.1 hall hψ_max (hmap c₀ hc₀_mem)
      have hmiss : if b then ⟨u, true⟩ ∉ c₀ else ⟨u, false⟩ ∉ c₀ := by
        by_cases hp : ⟨u, true⟩ ∈ c₀
        · rw [show b = false by simp [b, hp]]; exact fun hf => nonTaut_no_complementary hwc₀.1 hp hf
        · rw [show b = true by simp [b, hp]]; exact hp
      let d := fDeriv_qClause_of_substBool ([ψ] ++ hyps) u b (.hyp ([ψ] ++ hyps) ψ m0) hmiss hs_v.1.1.2
      have hφ₀_fs : φ₀.formSize ≤ 6 * (M + 1) := by dsimp [φ₀]; have := fsQC c₀; omega
      have hc_fs : (qcp c).formSize ≤ 6 * (M + 1) := (by have := fsQC c; dsimp [DQResStep.clause] at hsM; omega)
      have hψ_fs : ψ.formSize ≤ 18 * (M + 1) := by dsimp [ψ]; have := fsSB u b φ₀; omega
      have htsM : d.treeSize ≤ 450720000 * (M + 1) ^ 4 := by
        have hts := fDeriv_qClause_of_substBool_treeSize_le ([ψ] ++ hyps) u b (.hyp ([ψ] ++ hyps) ψ m0) hmiss
          hs_v.1.1.2; have hM1_2 : M + 1 ≤ (M + 1) ^ 2 := le_self_pow (by decide) _; have h1 : ψ.formSize + 30030 *
          (c₀.length + 1) ^ 2 ≤ 30048 * (M + 1) ^ 2 := (by have := plL (show c₀.length + 1 ≤ M + 1 by omega) 2; omega);
          have hmul := ml2 (mlL 15000 (plL (show c.length + 1 ≤ M + 1 by dsimp [DQResStep.clause] at hsM; omega) 2)) h1
        rw [show 15000 * (M + 1) ^ 2 * (30048 * (M + 1) ^ 2) = 450720000 * (M + 1) ^ 4 by
          rw [show (M + 1) ^ 4 = (M + 1) ^ 2 * (M + 1) ^ 2 by ring]; ring] at hmul; exact lT hts hmul
      obtain ⟨bSteps, _, hb_chk, hb_last, hb_on, hb_pr, hb_sz⟩ := onTape_emitList (D := Φ) hhM (ieR pPF
        [uStep]) [ψ] (fun p hp => (mem_singleton.mp hp) ▸ hu_on) (qcp c) hs_max d (18 * (M + 1)) (450720000 * (M + 1) ^
        4) (fun p hp => (mem_singleton.mp hp) ▸ hψ_fs) (by omega) htsM; have hp1_len : (ieR pPF [uStep]).length =
        pPF.length + 1 := (by simpa using irLen pPF [uStep]); have hpow16 : M + 1 ≤ (M + 1) ^ 6 :=
        le_self_pow (by decide) _; have hb_bnd : ieS bSteps ≤ 300000000000000 * (M + 1) ^ 6 := lT hb_sz (eSz
        (cS := 40) (cB := 450720000) (k := 4) (Nat.succ_pos M) (by simp; omega) (le_refl _) (by omega) (by omega))
      have hcat : uStep :: bSteps = [uStep] ++ bSteps := rfl
      refine ⟨uStep :: bSteps, (by simp), (by rw [hcat, icApp, hu_chk]; exact hb_chk),
        (by rw [hcat, irApp, show pPF.length + ([uStep] ++ bSteps).length - 1 = (indExtRun pPF [uStep]).length +
          bSteps.length - 1 by rw [hp1_len]; simp]; exact hb_last), (by rw [hcat, irApp]; exact hb_on),
        fun k hk => (by rw [hcat, irApp]; exact (hb_pr k (by omega)).trans (hu_pr k hk)),
        (by rw [hcat, indExtStepsSize_append]; clear * - hb_bnd hu_sz hφ₀_fs hpow16; omega)⟩
  | resolve p iL iR c =>
    have hs_v := hvl.1; dsimp only [DQResStep.isValid] at hs_v; cases hL : pCl[iL]? with
    | none => rw [hL] at hs_v; cases hs_v
    | some cL => cases hR : pCl[iR]? with
        | none => rw [hL, hR] at hs_v; cases hs_v
        | some cR =>
          rw [hL, hR] at hs_v; simp only [and_eq_true, decide_eq_true_eq, all_eq_true, or_eq_true] at hs_v; have
            hwL := hwf cL (List.mem_of_getElem? hL); have hwR := hwf cR (List.mem_of_getElem? hR); obtain ⟨idxL, hLt,
            hLe, _⟩ := hmap cL (List.mem_of_getElem? hL); obtain ⟨idxR, hRt, hRe, _⟩ := hmap cR
            (List.mem_of_getElem? hR); have hres := eRWS Φ [] (dVB Φ) M p hhM pPF cL cR c idxL idxR hLt
            hLe (by simpa using mvQC hwL.2.1) hRt hRe (by simpa using mvQC hwR.2.1) hs_max hwL.2.2 hwR.2.2 hsM
            hs_v.1.1.1.2 hs_v.1.1.2; refine ⟨_, hres.1, hres.2.1, hres.2.2.1, ⟨_, ?_, hres.2.2.1, hs_max⟩, hres.2.2.2.1,
            hres.2.2.2.2⟩; rw [irLen]; exact Nat.sub_lt (Nat.add_pos_right _ hres.1) Nat.one_pos
private noncomputable def dqresToIndExt {allow : Bool} {Φ : DQBF} (steps : List DQResStep)
    (hvl : dqStepsValid allow Φ [] steps = true) (hne : steps ≠ []) (hla : (steps.getLast hne).clause = []) :
    { π : IndExtFregeProof Φ // π.proofSize ≤ 400000000000000 * (dqresStepsSymSize steps + 1) ^ 7 + 1 } := by
  let M := dqresStepsSymSize steps; have hfold := onTape_compileFold (Φ := Φ) (hyps := ieH (dVB Φ) [] ++ dmP Φ) (base :=
    dVB Φ) (defs := []) DQResStep.clause qcp (dqStepsValid allow Φ) (fun _ _ _ hv => (and_eq_true_iff.mp hv).2) (fun ds
    => ∀ d ∈ ds, isNonTaut d = true ∧ (∀ l ∈ d, l.var < dVB Φ) ∧ d.length ≤ M) (fun s => s.clause.length ≤ M)
    (400000000000000 * (M + 1) ^ 6) (fun pC pP s ss hI hsM hv hm => dqRes1 pC pP ss hI hv hm hsM) steps [] [] (fun _ hm
    => by cases hm) (fun s hs => by have := p18 steps hs; omega) hvl (fun _ hm => by cases hm);
    let out := Classical.choose hfold; have hsp := Classical.choose_spec hfold; have hout_ne : out ≠ [] :=
    List.ne_nil_of_length_pos (hsp.2.1 hne).1; have hout_last : (out.getLast hout_ne).formula = bot :=
    (by apply glIR [] out hout_ne; have hl := (hsp.2.1 hne).2; rw [hla] at hl; exact hl); have hlen_le :=
    p10 steps
  have hsz_le : lFS (ieH (dVB Φ) []) +
      (out.map IndExtStep.formula).foldl (fun acc φ => acc + φ.formSize) 0 + 1 ≤ 400000000000000 * (M + 1) ^ 7 + 1 := by
    change 0 + ieS out + 1 ≤ _; have hmul := mlR (400000000000000 * (M + 1) ^ 6) (show steps.length ≤ M + 1 by omega)
    rw [show (M + 1) * (400000000000000 * (M + 1) ^ 6) = 400000000000000 * (M + 1) ^ 7 by
      rw [Nat.pow_succ']; ring] at hmul
    have hsz' : ieS out ≤ steps.length * (400000000000000 * (M + 1) ^ 6) := hsp.2.2.2; omega
  exact ⟨⟨dVB Φ, Nat.le_refl _, [], rfl, out, hsp.1, hout_ne, hout_last⟩, hsz_le⟩
/-- **Polynomial `p`-Simulation (`DQ-Res ≤_p IndExtFrege + ∀-red`):**
Every `DQResProof Φ` compiles constructively into an `IndExtFregeProof Φ` of symbol size
`≤ 4 * 10^14 * (dqresSymSize π) ^ 7 + 1` with `defs = []`. -/
theorem dqRes_p_simulated_by_indExtFrege {Φ : DQBF} (π : DQResProof Φ) :
    ∃ π' : IndExtFregeProof Φ, π'.proofSize ≤ 400000000000000 * (dqresSymSize π) ^ 7 + 1 := by
  obtain ⟨π', hsz⟩ := dqresToIndExt π.steps π.valid π.nonempty π.last_nil; have := plL
    (by dsimp [dqresSymSize]; omega : dqresStepsSymSize π.steps + 1 ≤ dqresSymSize π) 7; exact ⟨π', by omega⟩
/-- **Polynomial `p`-Simulation (`DQU-Res ≤_p IndExtFrege + ∀-red`):**
Every `DQUResProof Φ` (allowing universal pivots) compiles constructively into an
`IndExtFregeProof Φ` of symbol size `≤ 4 * 10^14 * (dquresSymSize π) ^ 7 + 1`. -/
theorem dquRes_p_simulated_by_indExtFrege {Φ : DQBF} (π : DQUResProof Φ) :
    ∃ π' : IndExtFregeProof Φ, π'.proofSize ≤ 400000000000000 * (dquresSymSize π) ^ 7 + 1 := by
  obtain ⟨π', hsz⟩ := dqresToIndExt π.steps π.valid π.nonempty π.last_nil; have := plL
    (by dsimp [dquresSymSize]; omega : dqresStepsSymSize π.steps + 1 ≤ dquresSymSize π) 7; exact ⟨π', by omega⟩
private def p42 : QBFResStep → DQResStep
  | .axiomClause c => .axiomClause c | .univRed u idx c => .univRed u idx c | .resolve p iL iR c => .resolve p iL iR c
private theorem p27 (s : QBFResStep) : (p42 s).clause = s.clause := by cases s <;> rfl
private theorem q2dqV {allow : Bool} {Φ : PCNF} : ∀ (steps : List QBFResStep) (prev : List QClause), qbfStepsValid allow
  Φ prev steps = true → dqStepsValid allow (p2d Φ) prev (steps.map p42) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [qbfStepsValid, and_eq_true] at hv; have h1 : (p42 s).isValid allow (p2d Φ) prev = true := by
        have hsv := hv.1; cases s with
        | axiomClause c => exact hsv
        | univRed u idx c =>
          dsimp only [QBFResStep.isValid] at hsv; cases hget : prev[idx]? with
          | none => rw [hget] at hsv; cases hsv
          | some c₀ =>
            rw [hget] at hsv; simp only [and_eq_true, beq_iff_eq, decide_eq_true_eq, all_eq_true, or_eq_true,
              Bool.not_eq_true'] at hsv; obtain ⟨⟨⟨⟨huq, hlev⟩, hsub1⟩, hsub2⟩, hnt⟩ := hsv; dsimp only [p42,
              DQResStep.isValid]; rw [hget]; simp only [and_eq_true, decide_eq_true_eq, all_eq_true, or_eq_true,
              Bool.not_eq_true', decide_eq_false_iff_not]; refine ⟨⟨⟨⟨mPU.mpr huq, fun l hl => ?_⟩, hsub1⟩, hsub2⟩, hnt⟩
            by_cases hle : l.var ∈ (p2d Φ).existVars
            · right; intro hdep; have hlt_u := (mPD.mp hdep).2
              rcases hlev l hl with hbad | _; { rw [mPE.mp hle] at hbad; cases hbad }; { omega }
            · exact Or.inl hle
        | resolve p iL iR c =>
          dsimp only [QBFResStep.isValid] at hsv; cases hL : prev[iL]? with
          | none => rw [hL] at hsv; cases hsv
          | some cL => cases hR : prev[iR]? with
              | none => rw [hL, hR] at hsv; cases hsv
              | some cR =>
                rw [hL, hR] at hsv; simp only [and_eq_true, decide_eq_true_eq] at hsv
                have hpiv : (if allow then decide (p ∈ (p2d Φ).existVars ∨ p ∈ (p2d Φ).univVars)
                    else decide (p ∈ (p2d Φ).existVars)) = true := by
                  cases allow
                  · simp only [false_eq_true, ↓reduceIte, beq_iff_eq] at hsv
                    exact decide_eq_true (mPE.mpr hsv.1.1.1.1.1.1)
                  · simp only [↓reduceIte, decide_eq_true_eq] at hsv ⊢; obtain ⟨⟨q, w⟩, hmP, rfl⟩ := mem_map.mp
                      hsv.1.1.1.1.1.1; have hqw := qOM Φ.wf_prefix hmP
                    cases q <;> [exact Or.inl (mPE.mpr hqw);
                      exact Or.inr (mPU.mpr hqw)]
                dsimp only [p42, DQResStep.isValid]; rw [hL, hR]; simp only [and_eq_true, decide_eq_true_eq] at hpiv ⊢
                exact ⟨⟨⟨⟨⟨⟨hpiv, hsv.1.1.1.1.1.2⟩, hsv.1.1.1.1.2⟩, hsv.1.1.1.2⟩, hsv.1.1.2⟩, hsv.1.2⟩, hsv.2⟩
      simp only [map_cons, dqStepsValid, and_eq_true, p27]; exact ⟨h1, q2dqV ss (prev ++ [s.clause]) hv.2⟩
/-- Lift any `QResProof Φ` directly (`1×`) to `DQResProof (pcnfToDQBF Φ)`. -/
def qResToDQRes {Φ : PCNF} (π : QResProof Φ) : DQResProof (pcnfToDQBF Φ) where
  steps := π.steps.map p42; valid := q2dqV π.steps [] π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    have hl : (π.steps.map p42).getLast (fun h => π.nonempty (List.map_eq_nil_iff.mp h)) = p42
      (π.steps.getLast π.nonempty) := (by simp); rw [hl, p27]; exact π.last_nil
/-- Lift any `QUResProof Φ` directly (`1×`) to `DQUResProof (pcnfToDQBF Φ)`. -/
def quResToDQURes {Φ : PCNF} (π : QUResProof Φ) : DQUResProof (pcnfToDQBF Φ) where
  steps := π.steps.map p42; valid := q2dqV π.steps [] π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    have hl : (π.steps.map p42).getLast (fun h => π.nonempty (List.map_eq_nil_iff.mp h)) = p42
      (π.steps.getLast π.nonempty) := (by simp); rw [hl, p27]; exact π.last_nil
private theorem p14 (ss : List QBFResStep) :
    dqresStepsSymSize (ss.map p42) = (ss.map (fun s => s.clause.length + 1)).sum := by
  induction ss with | nil => rfl | cons s ss ih => simp [dqresStepsSymSize, p27, ih, Nat.add_assoc]
/-- **Polynomial `p`-Simulation (`Q-Res ≤_p IndExtFrege + ∀-red`):**
Every `QResProof Φ` compiles via `DQ-Res` into an `IndExtFregeProof (pcnfToDQBF Φ)` of
polynomial symbol size `≤ 4 * 10^14 * (qresSymSize π) ^ 7 + 1`. -/
theorem qRes_p_simulated_by_indExtFrege {Φ : PCNF} (π : QResProof Φ) :
    ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤ 400000000000000 * (qresSymSize π) ^ 7 + 1 := by
  obtain ⟨π', hsz⟩ := dqRes_p_simulated_by_indExtFrege (qResToDQRes π); have hb := dqbfVarBound_pcnfToDQBF_le Φ; have hm
    : (dmP (p2d Φ)).length = Φ.matrix.length := (by simp [dqbfMatrixPForms, pcnfToDQBF]); have h1 : dqresSymSize
    (qResToDQRes π) ≤ qresSymSize π :=
    (by dsimp only [dqresSymSize, qResToDQRes, qresSymSize]; rw [hm, p14]; omega); exact ⟨π',
    by have := plL h1 7; omega⟩
/-- **Polynomial `p`-Simulation (`QU-Res ≤_p IndExtFrege + ∀-red`):**
Every `QUResProof Φ` compiles via `DQU-Res` into an `IndExtFregeProof (pcnfToDQBF Φ)` of
polynomial symbol size `≤ 4 * 10^14 * (quresSymSize π) ^ 7 + 1`. -/
theorem quRes_p_simulated_by_indExtFrege {Φ : PCNF} (π : QUResProof Φ) :
    ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤ 400000000000000 * (quresSymSize π) ^ 7 + 1 := by
  obtain ⟨π', hsz⟩ := dquRes_p_simulated_by_indExtFrege (quResToDQURes π); have hb := dqbfVarBound_pcnfToDQBF_le Φ; have
    hm : (dmP (p2d Φ)).length = Φ.matrix.length := (by simp [dqbfMatrixPForms, pcnfToDQBF]); have h1 : dquresSymSize
    (quResToDQURes π) ≤ quresSymSize π :=
    (by dsimp only [dquresSymSize, quResToDQURes, quresSymSize]; rw [hm, p14]; omega); exact
    ⟨π', by have := plL h1 7; omega⟩
/-! ## Section 2: `DQ-∀Exp+Res` & `∀Exp+Res` -> `IndExtFrege + ∀-red` -/
/-- Symbol complexity of a `DQ-∀Exp+Res` proof together with its underlying `DQBF`. -/
def dqForallExpSymSize {Φ : DQBF} (π : DQForallExpResProof Φ) : Nat := π.annVars.length + (π.instantiations.map (fun p
  => p.1.length + p.2.length + 1)).sum + (π.dagProof.steps.map (fun s => s.clause.length + 1)).sum + (Φ.matrix.map (fun
  c => c.length + 1)).sum + Φ.univVars.length + dVB Φ + 1
/-- Symbol complexity of an `∀Exp+Res` proof together with its underlying `PCNF`. -/
def forallExpSymSize {Φ : PCNF} (π : ForallExpResProof Φ) : Nat := π.annVars.length + (π.instantiations.map (fun p =>
  p.1.length + p.2.length + 1)).sum + (π.dagProof.steps.map (fun s => s.clause.length + 1)).sum + (Φ.matrix.map (fun c
  => c.length + 1)).sum + (p2d Φ).univVars.length + pcnfVarBound Φ + 1
/-- Convert an annotated existential variable `av` to its Henkin-guarded `IndExtDef`
`(⋀_{u ∈ D(y)} (u = α(u))) → (z ↔ y)`. -/
def annVarToIndExt (Φ : DQBF) (av : AnnVar) : IndExtDef := if av.var ∈ Φ.existVars then
  { conds := (Φ.depSet av.var).map fun u => (u, lookupUAssign av.annot u), body := var av.var } else
  { conds := [], body := bot }
/-- Convert the full list of `AnnVar`s into guarded `IndExtDef` definitions. -/
def annVarsToIndExt (Φ : DQBF) (avs : List AnnVar) : List IndExtDef := avs.map (annVarToIndExt Φ)
private theorem p23 : ∀ xs : List Nat, xs.Nodup → nodupNatsBool xs = true
  | [], _ => rfl | x :: xs, h => by obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h; simp [nodupNatsBool, hx, p23 xs hxs]
private theorem p24 (Φ : DQBF) : ∀ (avs : List AnnVar) (b : Nat), dVB Φ ≤ b → ieV Φ b (annVarsToIndExt Φ avs) = true
  | [], _, _ => rfl
  | av :: avs, b, hb => by
      dsimp only [annVarsToIndExt, map_cons, indExtExtValid]
      suffices h1 : (annVarToIndExt Φ av).body.maxVarSucc ≤ b ∧ (annVarToIndExt Φ av).conds.all (fun ub => decide (ub.1
        ∈ Φ.univVars)) = true ∧ nodupNatsBool ((annVarToIndExt Φ av).conds.map Prod.fst) = true by
        change (decide ((annVarToIndExt Φ av).body.maxVarSucc ≤ b) && (annVarToIndExt Φ av).conds.all (fun ub => decide
          (ub.1 ∈ Φ.univVars)) && nodupNatsBool ((annVarToIndExt Φ av).conds.map Prod.fst) && ieV Φ (b + 1)
          (annVarsToIndExt Φ avs)) = true; simp only [and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨h1.1, h1.2.1⟩, h1.2.2⟩,
          p24 Φ avs (b + 1) (by omega)⟩
      by_cases he : av.var ∈ Φ.existVars
      · have hwf := Φ.wf_deps av.var he; have hlt := lt_dqbfVarBound_of_mem_exist he
        have hm : (annVarToIndExt Φ av).conds.map Prod.fst = Φ.depSet av.var := by
          dsimp only [annVarToIndExt]; simp only [he, ↓reduceIte]
          clear * -; induction Φ.depSet av.var with | nil => rfl | cons _ _ ih => simp [ih]
        refine ⟨by simp [annVarToIndExt, he, maxVarSucc]; omega, ?_, hm ▸ p23 _ hwf.1⟩
        rw [all_eq_true]; intro ub hub; simp only [annVarToIndExt, he, ↓reduceIte, mem_map] at hub
        obtain ⟨u, hu, rfl⟩ := hub; exact decide_eq_true (hwf.2 u hu)
      · dsimp only [annVarToIndExt]; split; { exact absurd ‹_› he }; { exact ⟨zero_le b, rfl, rfl⟩ }
private theorem p6 (Φ : DQBF) (base : Nat) (hge : dVB Φ ≤ base) : ∀ (avs : List AnnVar)
  (acc : List (List Nat)), (∀ d ∈ acc, d = []) → ∀ d ∈ buildIndExtDeps Φ base (annVarsToIndExt Φ avs) acc, d = []
  | [], _, hacc, _, hd => hacc _ hd
  | av :: avs, acc, hacc, _, hd => by
      apply p6 Φ base hge avs _ (fun d' hd' => ?_) _ hd
      rcases mem_append.mp hd' with h1 | h2
      · exact hacc d' h1
      · rw [mem_singleton.mp h2]; by_cases he : av.var ∈ Φ.existVars
        · have hlt : av.var < base := ltLe (lt_dqbfVarBound_of_mem_exist he) hge
          have hcond : ((annVarToIndExt Φ av).conds.map Prod.fst) = Φ.depSet av.var := by
            dsimp only [annVarToIndExt]; simp only [he, ↓reduceIte]
            clear hacc hd hd' h2 hlt; induction Φ.depSet av.var <;> simp [*]
          have hvars : (annVarToIndExt Φ av).body.varsList = [av.var] := by simp [annVarToIndExt, he]; rfl
          have hlu : lookupIndExtDeps Φ base acc av.var = Φ.depSet av.var := by simp [lookupIndExtDeps, hlt, he]
          have hfilt : ((annVarToIndExt Φ av).body.varsList.flatMap (lookupIndExtDeps Φ base acc)).filter (fun u =>
            !decide (u ∈ (annVarToIndExt Φ av).conds.map Prod.fst)) = [] :=
            (by rw [hvars, List.flatMap_singleton, hlu, hcond, List.filter_eq_nil_iff]; intro u hu; simp [hu])
          rw [hfilt]; rfl
        · simp [annVarToIndExt, he, PForm.varsList, dedupNats]
private theorem p25 (Φ : DQBF) (base : Nat) (hge : dVB Φ ≤ base) (avs : List AnnVar) {j : Nat} (hj
  : j < avs.length) : ieD Φ base (annVarsToIndExt Φ avs) (base + j) = [] := by
  have hlt : ¬ (base + j < base) := (by omega); have hlen : (buildIndExtDeps Φ base (annVarsToIndExt Φ avs) []).length =
    avs.length := (by rw [bDepLen]; simp [annVarsToIndExt]); dsimp only [indExtDeps, lookupIndExtDeps]; simp only [hlt,
    ↓reduceIte, Nat.add_sub_cancel_left, hlen, hj]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸
    hj), Option.getD_some]; exact p6 Φ base hge avs [] (fun _ hm => by cases hm) _
    (List.getElem_mem (hlen ▸ hj))
private def exQC {n : Nat} (base : Nat) (c : PigeonholeTreeResolution.Clause n) : QClause :=
  c.map fun l => ⟨base + l.var.val, l.sign⟩
private theorem p20 {Φ : DQBF} (avs : List AnnVar) (c : PigeonholeTreeResolution.Clause
  avs.length) : (qcp (exQC (dVB Φ) c)).maxVarSucc ≤ dVB Φ + (annVarsToIndExt Φ avs).length := mvQC fun _ hl =>
    let ⟨lt, _, he⟩ := mem_map.mp hl
    he ▸ by simp only [annVarsToIndExt, length_map]; exact Nat.add_lt_add_left lt.var.isLt _
private theorem p19 {us : List Nat} (g : Nat → Bool) {u : Nat} (hu : u ∈ us) :
    lookupUAssign (us.map fun w => (w, g w)) u = g u := by
  induction us with
  | nil => cases hu
  | cons w ws ih =>
    dsimp only [List.map, lookupUAssign, List.find?]; cases hbeq : (w == u) <;> dsimp only
    · exact ih ((mem_cons.mp hu).resolve_left fun h => by subst h; simp at hbeq)
    · exact congrArg g (eq_of_beq hbeq)
private theorem p17 {Φ : DQBF} {annVars : List AnnVar} {uMap : List (Nat × Bool)} : ∀ {c :
  QClause} {ec : PigeonholeTreeResolution.Clause annVars.length}, dqExpandExistLits Φ annVars c uMap = some ec → ∀ {l :
  QLit}, l ∈ c → l.var ∈ Φ.existVars → ∃ j : Fin annVars.length, indexOfAnnVar? annVars (dqAnnotOf Φ l.var uMap) = some
  j ∧ annVars[j.val] = dqAnnotOf Φ l.var uMap ∧ ⟨j, l.sign⟩ ∈ ec
  | [], _, _, _, hm, _ => by cases hm
  | a :: ls, ec, hexp, l, hl, he => by
      dsimp only [dqExpandExistLits] at hexp; by_cases hae : a.var ∈ Φ.existVars
      · simp only [hae, ↓reduceIte] at hexp; cases hidx : indexOfAnnVar? annVars (dqAnnotOf Φ a.var uMap) with
        | none => rw [hidx] at hexp; cases hexp
        | some j => cases hrest : dqExpandExistLits Φ annVars ls uMap with
            | none => rw [hidx, hrest] at hexp; cases hexp
            | some ec' =>
              rw [hidx, hrest] at hexp; injection hexp with hec; subst hec
              rcases mem_cons.mp hl with rfl | hls
              · exact ⟨j, hidx, indexOfAnnVar?_getElem hidx, m0⟩
              · obtain ⟨j', hj1, hj2, hm'⟩ := p17 hrest hls he; exact ⟨j', hj1, hj2, mC _ hm'⟩
      · simp only [hae, ↓reduceIte] at hexp; rcases mem_cons.mp hl with rfl | hls
        { exact absurd he hae }; { exact p17 hexp hls he }
private theorem p5 (Φ : DQBF) (base : Nat) : ∀ (avs : List AnnVar) (b : Nat),
  lFS (ieH b (annVarsToIndExt Φ avs)) ≤ avs.length * (6 * Φ.univVars.length + 20)
  | [], _ => by simp [annVarsToIndExt, indExtHyps, listFormSize]
  | av :: avs, b => by
      have ih := p5 Φ base avs (b + 1); have hlen : (annVarToIndExt Φ av).conds.length ≤ Φ.univVars.length := by
        dsimp only [annVarToIndExt]; by_cases he : av.var ∈ Φ.existVars
        · have hwf := Φ.wf_deps av.var he; simp only [he, ↓reduceIte, length_map]
          exact nodup_length_le_of_subset _ _ hwf.1 hwf.2
        · simp [he]
      have hbody : (annVarToIndExt Φ av).body.formSize = 1 := (by dsimp only [annVarToIndExt]; split <;> rfl); have hlfs
        := lfsC (annVarToIndExt Φ av).conds; have hiff : ((var b).iff (annVarToIndExt Φ av).body).formSize ≤ 15 :=
        (by simp only [PForm.iff, PForm.and, PForm.neg, formSize, hbody]; omega)
      have hwrap : (ieA b (annVarToIndExt Φ av)).formSize ≤ 6 * Φ.univVars.length + 20 := by
        dsimp only [indExtAxiom, condsImp]; rw [formSize_wrapImp, length_map]; dsimp only [listFormSize] at hlfs; omega
      dsimp only [annVarsToIndExt, listFormSize] at ih; change (List.map formSize (ieA b (annVarToIndExt Φ av) :: ieH (b
        + 1) (List.map (annVarToIndExt Φ) avs))).sum ≤ _; rw [map_cons, sum_cons, length_cons, succ_mul]; omega
private theorem dqExpAx (Φ : DQBF) (annVars : List AnnVar) (uMap : List (Nat × Bool)) (raw : QClause) (ec :
  PigeonholeTreeResolution.Clause annVars.length) (hraw : raw ∈ Φ.matrix) (huniv : dqUnivLitsFalsified Φ raw uMap =
  true) (hexist : dqExpandExistLits Φ annVars raw uMap = some ec) {M : Nat} (hrawM : raw.length ≤ M) (hecM : ec.length ≤
  M) (huM : Φ.univVars.length ≤ M) :
    let base := dVB Φ; let defs := annVarsToIndExt Φ annVars
    let conds := Φ.univVars.map (fun u => (u, lookupUAssign uMap u))
    BD ([] ++ (ieH base defs ++ dmP Φ)) (14000000000000 * (M + 1) ^ 7) (cIm conds (qcp (exQC base ec))) := by
  set base := dVB Φ; set defs := annVarsToIndExt Φ annVars; set conds := Φ.univVars.map (fun u => (u, lookupUAssign uMap
    u)); set hyps := ieH base defs ++ dmP Φ; set Ξ := nLt (exQC base ec) ++ (conds.map clP ++ hyps); set W := M + 1;
    have hW : 1 ≤ W := (by omega); have hW2 : 1 ≤ W ^ 2 := oP 2 W hW
  have hlit_neg : ∀ l ∈ raw, BD Ξ (140000 * W ^ 2) (qlP l).neg := fun l hl => by
    by_cases hle : l.var ∈ Φ.existVars
    · obtain ⟨j, _, hj_eq, hj_ec⟩ := p17 hexist hl hle
      have hx_mem : ieA (base + j.val) (annVarToIndExt Φ (annVars[j.val])) ∈ Ξ := mR _ (mR _ (mL _ (by
          have hj' : j.val < defs.length := by simp only [defs, annVarsToIndExt, length_map]; exact j.isLt
          have hget : defs[j.val]'hj' = annVarToIndExt Φ (annVars[j.val]) := by simp [defs, annVarsToIndExt]
          exact hget ▸ axMem base defs hj')))
      let deps := (Φ.depSet l.var).map fun u => (u, lookupUAssign uMap u)
      have hdef_eq : annVarToIndExt Φ (annVars[j.val]) = { conds := deps, body := var l.var } := by
        have hv_eq : (annVars[j.val]).var = l.var := (by rw [hj_eq]; rfl); have ha_eq : (annVars[j.val]).annot = deps :=
          (by rw [hj_eq]; rfl); simp only [annVarToIndExt, hv_eq, hle, ↓reduceIte, ha_eq]; exact congrArg (fun cs : List
          (Nat × Bool) => ({ conds := cs, body := var l.var } : IED)) (List.map_congr_left fun w hw => congrArg
          (w, ·) (p19 _ hw))
      have hdl : deps.length ≤ M := by
        have := nodup_length_le_of_subset _ _ (Φ.wf_deps l.var hle).1 (Φ.wf_deps l.var hle).2
        simp only [deps, length_map]; omega
      have hax_fs : (ieA (base + j.val) (annVarToIndExt Φ (annVars[j.val]))).formSize ≤ 6 * M + 20 := by
        dsimp only [indExtAxiom, condsImp]; rw [hdef_eq, formSize_wrapImp, length_map]; have hlfs := lfsC deps;
          dsimp only [listFormSize] at hlfs; have : ((var (base + j.val)).iff (var l.var)).formSize ≤ 15 :=
          (by simp [PForm.iff, PForm.and, PForm.neg, formSize]); dsimp only; omega
      have hiff : BD Ξ (28 * W ^ 2) ((var (base + j.val)).iff (var l.var)) := by
        refine bm ?_ (bEW clP 3 (6 * M + 20) 3
          (fun ub => by rcases ub with ⟨_, (_ | _)⟩ <;> simp [condLitToPForm, PForm.neg, formSize]) deps
          (fun ub hub => by
            obtain ⟨u, hu, rfl⟩ := mem_map.mp hub
            exact bm (by cases lookupUAssign uMap u <;> simp [condLitToPForm, PForm.neg, formSize]) (bh (mR _ (mL _ (mM
              (mem_map.mpr ⟨u, (Φ.wf_deps l.var hle).2 u hu, rfl⟩))))))
          (bm hax_fs (bc (by dsimp only [indExtAxiom, condsImp]; rw [hdef_eq]) (bh hx_mem))))
        have : ((var (base + j.val)).iff (var l.var)).formSize ≤ 15 :=
          (by simp [PForm.iff, PForm.and, PForm.neg, formSize]); dsimp only [W]; rw [Nat.pow_two]; nlinarith
      have hnl : BD Ξ 5 (qlP ⟨base + j.val, l.sign⟩).neg := bm
        (by simp only [formSize_neg]; have := fsQL ⟨base + j.val, l.sign⟩; omega) (bh (mL _ (mM (mem_map.mpr ⟨⟨j,
        l.sign⟩, hj_ec, rfl⟩)))); exact bm (by nlinarith [hW2]) (bnI hiff hnl)
    · have hu_mem : l.var ∈ Φ.univVars := (Φ.wf_matrix raw hraw l hl).resolve_right hle; have h1 := List.all_eq_true.mp
        huniv l hl; simp only [hle, ↓reduceIte, Bool.not_eq_true'] at h1
      have hlookup : lookupUAssign uMap l.var = !l.sign := by
        cases hlu : lookupUAssign uMap l.var <;> cases hs : l.sign <;> simp_all
      have hm : clP (l.var, !l.sign) ∈ Ξ := mR _ (mL _ (mM (by rw [← hlookup]; exact mem_map.mpr ⟨l.var, hu_mem, rfl⟩)))
      exact bm (by nlinarith [hW2]) (bnC hm)
  have hraw_fs := fsQC raw
  have hbot0 := bqE raw (6 * W) hrawM hlit_neg (bm (by dsimp [W]; omega) (bh (mR _ (mR _ (mR _ (mM hraw))))))
  have hbot : BD Ξ (140020 * W ^ 3) bot := by
    refine bm ?_ hbot0; have h1 := mlR (140000 * W ^ 2 + 6 * M + 7) (show raw.length ≤ W by omega); have h2 : 7 * W ^ 2
      ≤ 7 * W ^ 3 := mlL 7 (plR hW (by decide)); have h3 : W ≤ W ^ 3 := le_self_pow (by decide) W; have ha : W *
      (140000 * W ^ 2 + 7 * W) = 140000 * W ^ 3 + 7 * W ^ 2 := (by rw [Nat.pow_succ']; ring); have h4 : W * (140000 * W
      ^ 2 + 6 * M + 7) ≤ W * (140000 * W ^ 2 + 7 * W) := mlL W (by dsimp [W]; omega); omega
  refine bm ?_ (bcB (by simp [exQC]; exact hecM) (by simp [conds]; exact huM) hbot)
  rw [show 92160000 * W ^ 4 * (140020 * W ^ 3) = 12904243200000 * W ^ 7 by
    rw [show W ^ 7 = W ^ 4 * W ^ 3 by rw [← Nat.pow_add]]; ring]
  exact mlR _ (by omega)
private theorem dqExp1 {Φ : DQBF} {annVars : List AnnVar} {insts : List (QClause × List (Nat × Bool))} {M : Nat} (huM :
  Φ.univVars.length ≤ M) (hinstM : ∀ p ∈ insts, p.1.length ≤ M) (prevC : List (Option (PigeonholeTreeResolution.Clause
  annVars.length))) (pPF : List PForm) {s : DAGResStep annVars.length} (ss : List (DAGResStep annVars.length)) (hInv :
  none ∈ prevC ∧ ∀ d, some d ∈ prevC → d.length ≤ M) (hsM : s.clause.length ≤ M) (hs_val : dagStepsValid (dqExpandedCNF
  Φ annVars insts) (prevC.filterMap id) (s :: ss) = true) (hmap : ∀ c ∈ prevC, OT (dVB Φ) (annVarsToIndExt Φ annVars)
  pPF (c.elim top (fun d => qcp (exQC (dVB Φ) d)))) : (none ∈ prevC ++ [some s.clause] ∧ ∀ d, some d ∈ prevC ++ [some
  s.clause] → d.length ≤ M) ∧ ∃ blk : List IES, 0 < blk.length ∧ ieC (ieH (dVB Φ) (annVarsToIndExt Φ annVars) ++ dmP Φ)
  Φ (dVB Φ) (annVarsToIndExt Φ annVars) pPF blk = true ∧ (ieR pPF blk).getD (pPF.length + blk.length - 1) bot = qcp
  (exQC (dVB Φ) s.clause) ∧ OT (dVB Φ) (annVarsToIndExt Φ annVars) (ieR pPF blk) (qcp (exQC (dVB Φ) s.clause)) ∧ (∀ k <
  pPF.length, (ieR pPF blk).getD k bot = pPF.getD k bot) ∧ ieS blk ≤ 25000000000000000 * (M + 1) ^ 7 := by
  let base := dVB Φ; let defs := annVarsToIndExt Φ annVars; let hyps := ieH base defs ++ dmP Φ
  refine ⟨⟨mL _ hInv.1, fun d hd => (mem_append.mp hd).elim (hInv.2 d) fun hm => by
    injection mem_singleton.mp hm with heq; exact heq ▸ hsM⟩, ?_⟩
  have hhM := indExtHyps_and_matrix_maxVarSucc_le Φ (Nat.le_refl _) defs (p24 Φ annVars base
    (Nat.le_refl _)); have hs_max := p20 (Φ := Φ) annVars s.clause; have hM1 : 1 ≤ M + 1 :=
    (by omega); have hv_all := (and_eq_true_iff.mp hs_val).1
  cases s with
  | axiomClause ec =>
    obtain ⟨⟨raw, uMap⟩, hrm_inst, hax⟩ := List.mem_filterMap.mp (of_decide_eq_true hv_all)
    dsimp only [dqExpandAxiom] at hax
    cases hcond : (decide (raw ∈ Φ.matrix) && dqUnivLitsFalsified Φ raw uMap); { rw [hcond] at hax; cases hax }
    · rw [hcond] at hax; simp only [↓reduceIte] at hax; obtain ⟨hrm, huv⟩ := and_eq_true_iff.mp hcond; obtain ⟨topIdx,
        htL, htE, _⟩ := hmap none hInv.1; dsimp only [Option.elim] at htE; let conds := Φ.univVars.map (fun
        u => (u, lookupUAssign uMap u)); let body := qcp (exQC base ec)
      have hconds_max := maxVarSucc_condsImp_le conds body (fun ub hub =>
        let ⟨u, hu, he⟩ := mem_map.mp hub
        he ▸ ltLe (ltVU hu) (Nat.le_add_right _ _)) hs_max
      have hN : (conds.map Prod.fst).Nodup := by
        rw [show conds.map Prod.fst = Φ.univVars from by dsimp [conds]; induction Φ.univVars <;> simp [*]]
        exact Φ.wf_univ
      have hcO : ∀ ub ∈ conds, ub.1 ∈ Φ.univVars ∧ body.occursIn ub.1 = false ∧
          ∀ v, body.occursIn v = true → ub.1 ∉ ieD Φ base defs v := by
        intro ub hub; obtain ⟨u, hu, rfl⟩ := mem_map.mp hub; have hu_lt := ltVU hu; refine ⟨hu, ?_, fun v hv => ?_⟩
        · cases hoc : body.occursIn u <;> [rfl; exfalso]
          obtain ⟨l, hl, hlv⟩ := occQC hoc; obtain ⟨lt, _, hlt⟩ := mem_map.mp hl
          have : base + lt.var.val = u := (congrArg QLit.var hlt).trans hlv; omega
        · obtain ⟨l, hl, hlt⟩ := occQC hv; obtain ⟨lt, _, hlt'⟩ := mem_map.mp hl
          rw [← hlt, show l.var = base + lt.var.val from congrArg QLit.var hlt'.symm,
            p25 Φ base (Nat.le_refl _) annVars lt.var.isLt]; exact fun h => by cases h
      dsimp only [DAGResStep.clause] at hsM; have hax_bd := dqExpAx Φ annVars uMap raw ec (of_decide_eq_true hrm) huv
        hax (hinstM _ hrm_inst) hsM huM; obtain ⟨b1, hpos1, hchk1, hlast1, _, hpr1, hz1⟩ := otE0 (D := Φ) hhM
        pPF _ hconds_max hax_bd.choose _ hax_bd.choose_spec; have hp1_len := irLen pPF b1; obtain ⟨b2, _,
        hchk2, hlast2, hon2, hpr2, hz2⟩ := otPC (Nat.le_refl _) (ieR pPF b1) (by omega) (by omega) ((hpr1 topIdx
        htL).trans htE) conds body hs_max (by rw [hp1_len]; exact hlast1) hN hcO
      have hcf : (cIm conds body).formSize ≤ 10 * (M + 1) := by
        have hb := fsQC (exQC base ec); rw [show (exQC base ec).length = ec.length from length_map _] at hb; dsimp only
          [condsImp, body]; rw [formSize_wrapImp, length_map]; have := lfsC conds; dsimp only [listFormSize,
          conds] at this ⊢; simp only [length_map] at this ⊢; omega
      have hsz2_le : ieS b2 ≤ 24 * (M + 1) ^ 7 := by
        have hm := ml2 (show conds.length ≤ M + 1 by simp [conds]; omega) (show 2 * (cIm conds body).formSize + 4 ≤ 24 *
          (M + 1) by omega); rw [show (M + 1) * (24 * (M + 1)) = 24 * (M + 1) ^ 2 by rw [Nat.pow_two]; ring] at hm;
          exact lT hz2 (lT hm (mlL 24 (plR hM1 (by decide))))
      refine ⟨b1 ++ b2, (by rw [length_append]; omega), (by rw [icApp, hchk1, Bool.true_and]; exact hchk2),
        (by rw [irApp, length_append, show pPF.length + (b1.length + b2.length) - 1 = (indExtRun pPF b1).length +
          b2.length - 1 by rw [hp1_len]; omega]; exact hlast2), (by rw [irApp]; exact hon2),
        fun k hk => (by rw [irApp]; exact (hpr2 k (by omega)).trans (hpr1 k hk)), by
        rw [indExtStepsSize_append]; clear * - hz1 hsz2_le
        have h1 : 1600 * (14000000000000 * (M + 1) ^ 7) = 22400000000000000 * (M + 1) ^ 7 := (by ring); omega⟩
  | weaken idx ec =>
    have hs_v := hv_all; dsimp only [DAGResStep.isValid] at hs_v; let cs := prevC.filterMap id
    cases hget : cs[idx]? with
    | none => rw [show prevC.filterMap id = cs from rfl, hget] at hs_v; cases hs_v
    | some c₀ =>
      rw [show prevC.filterMap id = cs from rfl, hget] at hs_v; simp only [all_eq_true, decide_eq_true_eq] at hs_v;
        have hc₀_fm : some c₀ ∈ prevC :=
        (by obtain ⟨o, ho, heo⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hget); cases o <;> simp_all); have
        hc₀_len : c₀.length ≤ M := hInv.2 c₀ hc₀_fm
      have hsubQ : ∀ l ∈ exQC base c₀, l ∈ exQC base ec := fun _ hl =>
        let ⟨lt, hlt, he⟩ := mem_map.mp hl; he ▸ mem_map.mpr ⟨lt, hs_v lt hlt, rfl⟩
      let φ₀ := qcp (exQC base c₀); let φ := qcp (exQC base ec)
      let d := fDeriv_qClause_weaken ([φ₀] ++ hyps) (.hyp ([φ₀] ++ hyps) φ₀ m0) hsubQ
      have hφ₀_fs : φ₀.formSize ≤ 6 * (M + 1) := by
        have := fsQC (exQC base c₀)
        rw [show (exQC base c₀).length = c₀.length from length_map _] at this; dsimp [φ₀]; omega
      have hφ_fs : φ.formSize ≤ 6 * (M + 1) := by
        have := fsQC (exQC base ec); rw [show (exQC base ec).length = ec.length from length_map _] at this; dsimp only
          [DAGResStep.clause, φ] at hsM ⊢; omega
      have hd_M : d.treeSize ≤ 200000 * (M + 1) ^ 4 := by
        have hp2 : M + 1 ≤ (M + 1) ^ 2 := le_self_pow (by decide) _
        have h1 : φ₀.formSize + 7 * ((exQC base c₀).length + 1) ^ 2 ≤ 13 * (M + 1) ^ 2 := by
          have := plL (show (exQC base c₀).length + 1 ≤ M + 1 by
            rw [show (exQC base c₀).length = c₀.length from length_map _]; omega) 2; omega
        have he := plL (show (exQC base ec).length + 1 ≤ M + 1 by
          rw [show (exQC base ec).length = ec.length from length_map _]
          dsimp only [DAGResStep.clause] at hsM; omega) 2
        have hts := fDeriv_qClause_weaken_treeSize_le ([φ₀] ++ hyps) (.hyp ([φ₀] ++ hyps) φ₀ m0) hsubQ
        calc d.treeSize ≤ 15000 * (M + 1) ^ 2 * (13 * (M + 1) ^ 2) := lT hts (ml2 (mlL 15000 he) h1)
          _ ≤ 200000 * (M + 1) ^ 4 := by rw [show (M + 1) ^ 4 = (M + 1) ^ 2 * (M + 1) ^ 2 by ring]; nlinarith
      obtain ⟨blk, hp, hck, hla, hon, hpr, hsz⟩ := onTape_emitList (D := Φ) hhM pPF [φ₀] (fun p hp =>
        (mem_singleton.mp hp) ▸ hmap (some c₀) hc₀_fm) φ hs_max d (6 * (M + 1)) (200000 * (M + 1) ^ 4) (fun p hp =>
        (mem_singleton.mp hp) ▸ hφ₀_fs) hφ_fs hd_M; exact ⟨blk, hp, hck, hla, hon, hpr, lT hsz (eSz (cS := 16)
        (cB := 200000) (k := 4) hM1 (by simp; omega) (le_refl _) (by omega) (by omega))⟩
  | resolve p iL iR ec =>
    have hs_v := hv_all; dsimp only [DAGResStep.isValid] at hs_v; let cs := prevC.filterMap id; cases hL : cs[iL]? with
    | none => rw [show prevC.filterMap id = cs from rfl, hL] at hs_v; cases hs_v
    | some cL => cases hR : cs[iR]? with
        | none => rw [show prevC.filterMap id = cs from rfl, hL, hR] at hs_v; cases hs_v
        | some cR =>
          rw [show prevC.filterMap id = cs from rfl, hL, hR] at hs_v; simp only [and_eq_true, decide_eq_true_eq,
            all_eq_true, or_eq_true] at hs_v; have hcL_fm : some cL ∈ prevC :=
            (by obtain ⟨o, ho, heo⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hL); cases o <;> simp_all); have
            hcR_fm : some cR ∈ prevC :=
            (by obtain ⟨o, ho, heo⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hR); cases o <;> simp_all); obtain
            ⟨idxL, hLt, hLe, _⟩ := hmap (some cL) hcL_fm; obtain ⟨idxR, hRt, hRe, _⟩ := hmap (some cR) hcR_fm;
            dsimp only [Option.elim] at hLe hRe; have hres := eRWS Φ defs base M (base + p.val) hhM pPF
            (exQC base cL) (exQC base cR) (exQC base ec) idxL idxR hLt hLe (p20 annVars cL)
            hRt hRe (p20 annVars cR) hs_max (by simpa [exQC] using hInv.2 cL hcL_fm)
            (by simpa [exQC] using hInv.2 cR hcR_fm) (by simpa [exQC, DAGResStep.clause] using hsM) (fun l hl =>
            let ⟨lt, hlt, he⟩ := mem_map.mp hl; he ▸ (hs_v.1.2 lt hlt).elim (fun e => Or.inl (e ▸ rfl)) fun h2 => Or.inr
            (mem_map.mpr ⟨lt, h2, rfl⟩)) (fun l hl => let ⟨lt, hlt, he⟩ := mem_map.mp hl; he ▸ (hs_v.2 lt hlt).elim (fun
            e => Or.inl (e ▸ rfl)) fun h2 => Or.inr (mem_map.mpr ⟨lt, h2, rfl⟩)); have hp67 : (M + 1) ^ 6 ≤ (M + 1) ^ 7
            := (by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hM1); refine ⟨_, hres.1, hres.2.1, hres.2.2.1, ⟨_,
            ?_, hres.2.2.1, hs_max⟩, hres.2.2.2.1, lT hres.2.2.2.2 (lT (mlL _ hp67) (mlR _ (by omega)))⟩; rw
            [irLen]; exact Nat.sub_lt (Nat.add_pos_right _ hres.1) Nat.one_pos
private theorem dqExpTop {Φ : DQBF} {annVars : List AnnVar} {insts : List (QClause × List (Nat × Bool))} {M : Nat} (huM
  : Φ.univVars.length ≤ M) (hinstM : ∀ p ∈ insts, p.1.length ≤ M) (ss : List (DAGResStep annVars.length)) (hne : ss ≠
  []) (hla : (ss.getLast hne).clause = []) (hvl : dagStepsValid (dqExpandedCNF Φ annVars insts) [] ss = true) (hsM :
  ∀ s ∈ ss, s.clause.length ≤ M) (hhM : ∀ h ∈ ieH (dVB Φ) (annVarsToIndExt Φ annVars) ++ dmP Φ, h.maxVarSucc ≤ dVB
  Φ + (annVarsToIndExt Φ annVars).length) :
    let base := dVB Φ; let defs := annVarsToIndExt Φ annVars
    ∃ out : List IES, ieC (ieH base defs ++ dmP Φ) Φ base defs [] out = true ∧ out ≠ [] ∧ (ieR [] out).getD
      (out.length - 1) bot = bot ∧ ieS out ≤ 100000 + ss.length * (25000000000000000 * (M + 1) ^ 7) := by
  let base := dVB Φ; let defs := annVarsToIndExt Φ annVars; let hyps := ieH base defs ++ dmP Φ; obtain ⟨bTop, hbTop_pos,
    hbTop_check, htE, hbTop_sz⟩ := eTBS Φ base (Nat.le_refl _) defs hhM; let prevTop := ieR [] bTop; have
    hpTop_len : prevTop.length = bTop.length := (by simpa [prevTop] using irLen [] bTop); obtain ⟨rest, hr_chk, hr_last,
    _, hr_sz⟩ := onTape_compileFold (Φ := Φ) (hyps := hyps) (base := base) (defs := defs) (fun s : DAGResStep
    annVars.length => some s.clause) (Option.elim · top (fun c => qcp (exQC base c))) (fun prev ss' => dagStepsValid
    (dqExpandedCNF Φ annVars insts) (prev.filterMap id) ss') (fun prev s ss' hv => by simpa [List.filterMap_append]
    using (and_eq_true_iff.mp hv).2) (fun prevC => none ∈ prevC ∧ ∀ d, some d ∈ prevC → d.length ≤ M) (fun s =>
    s.clause.length ≤ M) (25000000000000000 * (M + 1) ^ 7) (fun prevC prevP s ss' hInv hsM hv hmap => dqExp1 huM hinstM
    prevC prevP ss' hInv hsM hv hmap) ss [none] prevTop ⟨m0, fun d hm => by cases mem_singleton.mp hm⟩ hsM hvl (fun c
    hc => (mem_singleton.mp hc) ▸ ⟨bTop.length - 1, by rw [hpTop_len]; exact Nat.sub_lt hbTop_pos Nat.one_pos, htE,
    by simp [top, maxVarSucc]⟩); refine ⟨bTop ++ rest, by rw [icApp, hbTop_check, Bool.true_and]; exact hr_chk,
    List.ne_nil_of_length_pos (by rw [length_append]; omega), ?_,
    by rw [indExtStepsSize_append]; clear * - hbTop_sz hr_sz; omega⟩
  rw [irApp, length_append,
    show bTop.length + rest.length - 1 = prevTop.length + rest.length - 1 by rw [hpTop_len]]
  have hl := (hr_last hne).2; rw [hla] at hl; exact hl
/-- **Polynomial `p`-Simulation (`DQ-∀Exp+Res ≤_p IndExtFrege + ∀-red`):**
Every `DQForallExpResProof Φ` compiles constructively into an `IndExtFregeProof Φ` of
polynomial symbol size `≤ 3 * 10^16 * (dqForallExpSymSize π) ^ 8 + 1`, encoding each
annotated variable `y^α` as an explicit Henkin-guarded indicator extension
`(⋀_{u ∈ D(y)} (u = α(u))) → (z ↔ y)`. -/
theorem dqForallExpRes_p_simulated_by_indExtFrege {Φ : DQBF} (π : DQForallExpResProof Φ) :
    ∃ π' : IndExtFregeProof Φ, π'.proofSize ≤ 30000000000000000 * (dqForallExpSymSize π) ^ 8 + 1 := by
  let base := dVB Φ; let defs := annVarsToIndExt Φ π.annVars; have hval_defs := p24 Φ π.annVars
    base (Nat.le_refl _); have hhM := indExtHyps_and_matrix_maxVarSucc_le Φ (Nat.le_refl _) defs hval_defs;
    let M := dqForallExpSymSize π - 1; have hM1 : M + 1 = dqForallExpSymSize π := Nat.sub_add_cancel
    (by dsimp [dqForallExpSymSize]; omega); have huM : Φ.univVars.length ≤ M :=
    (by dsimp [dqForallExpSymSize] at hM1; omega)
  have hinstM : ∀ p ∈ π.instantiations, p.1.length ≤ M := fun p hp => by
    have := mSum (fun q : QClause × List (Nat × Bool) => q.1.length + q.2.length + 1) hp
    dsimp [dqForallExpSymSize] at hM1; omega
  have hstepsM : ∀ s ∈ π.dagProof.steps, s.clause.length ≤ M := fun s hs => by
    have := mSum (fun t : DAGResStep π.annVars.length => t.clause.length + 1) hs
    dsimp [dqForallExpSymSize] at hM1; omega
  obtain ⟨out, hout_check, hout_ne, hout_bot, hout_sz⟩ := dqExpTop huM hinstM π.dagProof.steps
    π.dagProof.nonempty π.dagProof.last_nil π.dagProof.valid hstepsM hhM
  have hout_last : (out.getLast hout_ne).formula = bot := glIR [] out hout_ne (by simpa using hout_bot)
  have hlen_le : π.dagProof.steps.length ≤ M := by
    have := lSum (fun s : DAGResStep π.annVars.length => s.clause.length) π.dagProof.steps
    dsimp [dqForallExpSymSize] at hM1; omega
  have haM : π.annVars.length ≤ M := by dsimp [dqForallExpSymSize] at hM1; omega
  have hhyps_sz : lFS (ieH base defs) ≤ 26 * (M + 1) ^ 8 := by
    have h1 := p5 Φ base π.annVars base; have hm1 := ml2 (show π.annVars.length ≤ M + 1
      by omega) (show 6 * Φ.univVars.length + 20 ≤ 26 * (M + 1) by omega); rw [show (M + 1) * (26 * (M + 1)) = 26 * (M +
      1) ^ 2 by rw [Nat.pow_two]; ring] at hm1; exact lT h1 (lT hm1 (mlL 26 (plR (Nat.succ_pos M)
      (by decide))))
  have hrest_sz : π.dagProof.steps.length * (25000000000000000 * (M + 1) ^ 7) ≤ 25000000000000000 * (M + 1) ^ 8 := by
    have h2 := mlR (25000000000000000 * (M + 1) ^ 7) (show π.dagProof.steps.length ≤ M + 1 by omega)
    rwa [show (M + 1) * (25000000000000000 * (M + 1) ^ 7) = 25000000000000000 * (M + 1) ^ 8 by
      rw [Nat.pow_succ']; ring] at h2
  have h1_8 := oP 8 (M + 1) (by omega); refine ⟨⟨base, Nat.le_refl _, defs, hval_defs, out, hout_check, hout_ne,
    hout_last⟩, ?_⟩; change lFS (ieH base defs) + ieS out + 1 ≤ _; rw [← hM1]; omega
private theorem p22 {Φ : PCNF} {c : QClause} (hc : ∀ l ∈ c, l.var ∈ prefixVars Φ.qprefix)
    (uMap : List (Nat × Bool)) : univLitsFalsified Φ.qprefix c uMap = dqUnivLitsFalsified (p2d Φ) c uMap := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨⟨q, w⟩, hmP, hw⟩ := mem_map.mp (hc l m0); dsimp only at hw; have hqw : quantOf Φ.qprefix l.var = some q :=
      hw ▸ qOM Φ.wf_prefix hmP; dsimp only [univLitsFalsified, dqUnivLitsFalsified, List.all_cons]; refine congrArg₂ (·
      && ·) ?_ (ih (fun x hx => hc x (mC _ hx)))
    cases q; { simp [hqw, mPE.mpr hqw] }
    · have hnex : l.var ∉ (p2d Φ).existVars := fun h => by
        have := mPE.mp h; rw [hqw] at this; cases this
      simp [hqw, hnex]
private theorem p29 {Φ : PCNF} (annVars : List AnnVar) (uMap : List (Nat × Bool)) : ∀ {c : QClause}, (∀ l ∈ c, l.var ∈
  prefixVars Φ.qprefix) → expandExistLits Φ.qprefix annVars c uMap = dqExpandExistLits (p2d Φ) annVars c uMap
  | [], _ => rfl
  | l :: ls, hc => by
      obtain ⟨⟨q, w⟩, hmP, hw⟩ := mem_map.mp (hc l m0); dsimp only at hw; have hqw : quantOf Φ.qprefix l.var = some q :=
        hw ▸ qOM Φ.wf_prefix hmP; have ih := p29 annVars uMap (fun x hx => hc x (mC _ hx)); dsimp
        only [expandExistLits, dqExpandExistLits]; rw [hqw, show annotOf Φ.qprefix l.var uMap = dqAnnotOf (pcnfToDQBF Φ)
        l.var uMap from rfl, ih]
      cases q
      · simp only [mPE.mpr hqw, ↓reduceIte]; cases indexOfAnnVar? annVars (dqAnnotOf (p2d Φ) l.var uMap) <;>
          cases dqExpandExistLits (p2d Φ) annVars ls uMap <;> rfl
      · have hnex : l.var ∉ (p2d Φ).existVars := fun h => by
          have := mPE.mp h; rw [hqw] at this; cases this
        simp only [hnex, ↓reduceIte, show (some Quant.univ == some Quant.exist) = false from rfl, false_eq_true]
private theorem p9 (Φ : PCNF) (annVars : List AnnVar) (insts : List (QClause × List (Nat ×
  Bool))) : expandedCNF Φ annVars insts = dqExpandedCNF (p2d Φ) annVars insts := by
  dsimp only [expandedCNF, dqExpandedCNF]; congr 1; funext ⟨c, uMap⟩; dsimp only [expandAxiom, dqExpandAxiom]
  by_cases hc : c ∈ Φ.matrix
  · have hm : c ∈ (p2d Φ).matrix := hc; have hwf := Φ.wf_matrix c hc
    simp only [decide_eq_true hc, decide_eq_true hm, Bool.true_and, p22 hwf uMap]
    split <;> [exact p29 annVars uMap hwf; rfl]
  · have hm : c ∉ (p2d Φ).matrix := hc; simp [hc, hm]
private def p44 {N : Nat} {cnf₁ cnf₂ : List (PigeonholeTreeResolution.Clause N)} (h : cnf₁ = cnf₂)
    (π : DAGResProof cnf₁) : DAGResProof cnf₂ where
  steps := π.steps; nonempty := π.nonempty; valid := h ▸ π.valid; last_nil := π.last_nil
/-- Lift any `ForallExpResProof Φ` cleanly (`1×`) to `DQForallExpResProof (pcnfToDQBF Φ)`. -/
def forallExpToDQForallExp {Φ : PCNF} (π : ForallExpResProof Φ) : DQForallExpResProof (pcnfToDQBF Φ) where
  annVars := π.annVars; instantiations := π.instantiations
  dagProof := p44 (p9 Φ π.annVars π.instantiations) π.dagProof
/-- **Polynomial `p`-Simulation (`∀Exp+Res ≤_p IndExtFrege + ∀-red`):**
Every `ForallExpResProof Φ` compiles via `DQ-∀Exp+Res` into an `IndExtFregeProof (pcnfToDQBF Φ)`
of polynomial symbol size `≤ 3 * 10^16 * (forallExpSymSize π) ^ 8 + 1`. -/
theorem forallExpRes_p_simulated_by_indExtFrege {Φ : PCNF} (π : ForallExpResProof Φ) :
    ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤ 30000000000000000 * (forallExpSymSize π) ^ 8 + 1 := by
  obtain ⟨π', hsz⟩ := dqForallExpRes_p_simulated_by_indExtFrege (forallExpToDQForallExp π)
  have hb := dqbfVarBound_pcnfToDQBF_le Φ
  have h1 : dqForallExpSymSize (forallExpToDQForallExp π) ≤ forallExpSymSize π := by
    dsimp only [dqForallExpSymSize, forallExpToDQForallExp, forallExpSymSize, p44]
    have heq : (p2d Φ).matrix = Φ.matrix := rfl; rw [heq]; omega
  exact ⟨π', by have := plL h1 8; omega⟩
/-! ## Section 3: `IR-calc` -> `IndExtFrege + ∀-red` (`Chew–Peitl '25` Conditioned Extensions) -/
/-- Total symbol complexity of an `IRCalcProof` together with its underlying `PCNF`. -/
def irCalcSymSize {Φ : PCNF} (π : IRCalcProof Φ) : Nat := (π.steps.map (fun s => s.clause.length + 1)).sum +
  (Φ.matrix.map (fun c => c.length + 1)).sum + Φ.qprefix.length + pcnfVarBound Φ + 1
private def irIdx : List (Nat × List (Nat × Bool)) → (Nat × List (Nat × Bool)) → Nat
  | [], _ => 0 | q :: qs, p => if q == p then 0 else 1 + irIdx qs p
private theorem irIdxLt : ∀ {pairs : List (Nat × List (Nat × Bool))} {p}, p ∈ pairs → irIdx pairs p < pairs.length
  | [], _, h => by cases h
  | q :: qs, p, h => by
      dsimp only [irIdx]; by_cases hqp : q = p; { subst hqp; simp }
      · simp only [beq_false_of_ne hqp, false_eq_true, ↓reduceIte, length_cons]
        have := irIdxLt ((mem_cons.mp h).resolve_left fun he => hqp he.symm); omega
private theorem irIdxGe : ∀ {pairs : List (Nat × List (Nat × Bool))} {p} (h : p ∈ pairs),
    pairs[irIdx pairs p]'(irIdxLt h) = p
  | [], _, h => by cases h
  | q :: qs, p, h => by
      by_cases hqp : q = p; { subst hqp; simp [irIdx] }
      · have hm : p ∈ qs := (mem_cons.mp h).resolve_left fun he => hqp he.symm
        have heq : irIdx (q :: qs) p = irIdx qs p + 1 := by simp [irIdx, beq_false_of_ne hqp]; omega
        simp only [heq, List.getElem_cons_succ]; exact irIdxGe hm
private def p40 (steps : List IRStep) : List (Nat × List (Nat × Bool)) :=
  steps.flatMap fun s => s.clause.map fun l => (l.var, l.annot)
private def irDef1 (p : Nat × List (Nat × Bool)) : IED := { conds := p.2, body := var p.1 }
private def irDefs (pairs : List (Nat × List (Nat × Bool))) : List IED := pairs.map irDef1
private def irQC (base : Nat) (pairs : List (Nat × List (Nat × Bool))) (c : IRClause) : QClause :=
  c.map fun l => ⟨base + irIdx pairs (l.var, l.annot), l.sign⟩
private theorem iuQO {P : Prefix} {u : Nat} (hu : isUnivVar P u = true) : quantOf P u = some .univ := by
  dsimp only [isUnivVar] at hu; cases hq : quantOf P u with
  | none => simp [hq] at hu | some q => cases q <;> [simp [hq] at hu; rfl]
private theorem p28 {P : Prefix} {x : Nat} (hx : isExistVar P x = true) : quantOf P x = some .exist := by
  dsimp only [isExistVar] at hx; cases hq : quantOf P x with
  | none => simp [hq] at hx | some q => cases q <;> [rfl; simp [hq] at hx]
private theorem p13 {α : Type} (f : (Quant × Nat) → Option (Nat × α)) (hf : ∀ q u w b, f (q, u)
  = some (w, b) → w = u) : ∀ P : Prefix, ((P.filterMap f).map Prod.fst).Sublist (prefixVars P)
  | [] => List.Sublist.slnil
  | (q, u) :: rest => by
      dsimp only [List.filterMap, prefixVars, map_cons]; cases h : f (q, u) with
      | none => exact List.Sublist.cons u (p13 f hf rest)
      | some wb => obtain rfl : wb.1 = u := hf q u wb.1 wb.2 h
                   exact List.Sublist.cons_cons wb.1 (p13 f hf rest)
private theorem p30 {P : Prefix} (hN : (prefixVars P).Nodup) (x : Nat) (τ : List (Nat × Bool)) :
  ((canonAnnot P x τ).map Prod.fst).Nodup := hN.sublist (p13 _ (fun q u w b h => by
    dsimp only at h; split at h
    · cases hl : irLookup τ u with
      | none => rw [hl] at h; cases h
      | some b0 => rw [hl] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    · cases h) P)
private theorem mCanA {P : Prefix} (hN : (prefixVars P).Nodup) (x u : Nat) (b : Bool) (τ : List (Nat × Bool)) : (u, b)
  ∈ canonAnnot P x τ ↔ isUnivVar P u = true ∧ levelOf P u < levelOf P x ∧ irLookup τ u = some b := by
  dsimp only [canonAnnot]; rw [mem_filterMap]; constructor
  · rintro ⟨⟨q, w⟩, hm, hf⟩; dsimp only at hf; by_cases hc : (q == .univ && decide (levelOf P w < levelOf P x)) = true
    · simp only [hc, ↓reduceIte] at hf; cases hl : irLookup τ w with
      | none => rw [hl] at hf; cases hf
      | some b0 =>
        rw [hl] at hf; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf;
          obtain ⟨hq, hlt⟩ := and_eq_true_iff.mp hc; obtain rfl : q = .univ := beq_iff_eq.mp hq; exact ⟨by simp
          [isUnivVar, qOM hN hm], of_decide_eq_true hlt, hl⟩
    · simp only [hc, false_eq_true, ↓reduceIte] at hf; cases hf
  · rintro ⟨hu, hlt, hlk⟩
    exact ⟨(.univ, u), mQO (iuQO hu), by simp [decide_eq_true hlt, hlk]⟩
private theorem p7 {τ : List (Nat × Bool)} (hN : (τ.map Prod.fst).Nodup)
    {u : Nat} {b : Bool} (hm : (u, b) ∈ τ) : irLookup τ u = some b := by
  induction τ with | nil => cases hm | cons hd tl ih =>
    rcases hd with ⟨w, b0⟩; obtain ⟨hnin, htl⟩ := List.nodup_cons.mp hN; rcases mem_cons.mp hm with h | h
    · cases h; simp [irLookup]
    · have hne : w ≠ u := fun he => hnin (he ▸ mem_map.mpr ⟨(u, b), h, rfl⟩)
      simpa [irLookup, List.find?, beq_false_of_ne hne] using ih htl h
private theorem irLkS {τ ξ : List (Nat × Bool)} {u : Nat} {b : Bool}
    (h : irLookup τ u = some b) : irLookup (τ ++ ξ) u = some b := by
  induction τ with | nil => simp [irLookup] at h | cons hd tl ih =>
    dsimp only [irLookup, List.cons_append, List.find?] at h ⊢
    cases hb : (hd.1 == u) <;> simp only [hb] at h ⊢ <;> [exact ih h; exact h]
private theorem irLkN {τ ξ : List (Nat × Bool)} {u : Nat}
    (h : irLookup τ u = none) : irLookup (τ ++ ξ) u = irLookup ξ u := by
  induction τ with | nil => rfl | cons hd tl ih =>
    dsimp only [irLookup, List.cons_append, List.find?] at h ⊢
    cases hb : (hd.1 == u) <;> simp only [hb] at h ⊢ <;> [exact ih h; cases h]
private theorem p3 {τ : List (Nat × Bool)} {u : Nat} (h : u ∉ τ.map Prod.fst) : irLookup τ u = none := by
  induction τ with | nil => rfl | cons hd tl ih =>
    have hne : hd.1 ≠ u := fun he => h (he ▸ m0)
    simpa [irLookup, List.find?, beq_false_of_ne hne] using ih fun hm => h (mC _ hm)
private theorem p12 {Φ : PCNF} : ∀ (steps : List IRStep) (prev : List IRClause), irStepsValid Φ
  prev steps = true → ∀ s ∈ steps, irClauseWF Φ.qprefix s.clause = true
  | [], _, _, _, hm => by cases hm
  | s :: ss, prev, hv, x, hx => by
      simp only [irStepsValid, and_eq_true] at hv; rcases mem_cons.mp hx with rfl | hx'
      · have h1 := hv.1; cases x <;> simp only [IRStep.isValid, and_eq_true] at h1
        · exact h1.1.2
        { exact h1.1 }; { exact h1.1.2 }
      · exact p12 ss (prev ++ [s.clause]) hv.2 x hx'
private theorem p26 {Φ : PCNF} {pairs : List (Nat × List (Nat × Bool))} (hp : ∀ p ∈ pairs, isExistVar Φ.qprefix p.1 =
  true ∧ p.2 = canonAnnot Φ.qprefix p.1 p.2) : ∀ (b : Nat), dVB (p2d Φ) ≤ b → ieV (p2d Φ) b (irDefs pairs) = true := by
  induction pairs with
  | nil => intro _ _; rfl
  | cons p ps ih =>
    intro b hb; obtain ⟨hex, hcan⟩ := hp p m0; have hlt : p.1 < b := ltLe (lt_dqbfVarBound_of_mem_exist (mPE.mpr (p28
      hex))) hb; have hN : nodupNatsBool (p.2.map Prod.fst) = true := p23 _ (hcan ▸ p30 Φ.wf_prefix p.1 p.2)
    have hall : p.2.all (fun ub => decide (ub.1 ∈ (p2d Φ).univVars)) = true := by
      rw [all_eq_true]; intro ub hub; rw [hcan] at hub
      exact decide_eq_true (mPU.mpr (iuQO ((mCanA Φ.wf_prefix p.1 ub.1 ub.2 p.2).mp hub).1))
    change (decide ((var p.1).maxVarSucc ≤ b) && p.2.all (fun ub => decide (ub.1 ∈ (p2d Φ).univVars)) && nodupNatsBool
      (p.2.map Prod.fst) && ieV (p2d Φ) (b + 1) (irDefs ps)) = true; have hmv : (var p.1).maxVarSucc = p.1 + 1 := rfl;
      simp only [hmv, and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨by omega, hall⟩, hN⟩, ih (fun q hq => hp q (mC _ hq))
      (b + 1) (by omega)⟩
private theorem p4 (Φ : PCNF) (base : Nat) (hge : dVB (p2d Φ) ≤ base) : ∀ (ps : List
  (Nat × List (Nat × Bool))) (acc : List (List Nat)), (∀ p ∈ ps, isExistVar Φ.qprefix p.1 = true) → ∀ (j : Nat) (hj : j
  < ps.length), (buildIndExtDeps (p2d Φ) base (irDefs ps) acc).getD (acc.length + j) [] = dedupNats (((p2d Φ).depSet
  (ps[j]'hj).1).filter fun u => !decide (u ∈ (ps[j]'hj).2.map Prod.fst))
  | [], _, _, _, hj => by cases hj
  | p :: ps, acc, hp, j, hj => by
      have hmemE : p.1 ∈ (p2d Φ).existVars := mPE.mpr (p28 (hp p m0))
      have hlt : p.1 < base := ltLe (lt_dqbfVarBound_of_mem_exist hmemE) hge
      have hraw : (var p.1).varsList.flatMap (lookupIndExtDeps (p2d Φ) base acc) = (p2d Φ).depSet p.1 :=
        (by change ([p.1].flatMap (lookupIndExtDeps (p2d Φ) base acc)) = _; simp [lookupIndExtDeps, hlt, hmemE])
      let entry := dedupNats (((p2d Φ).depSet p.1).filter fun u => !decide (u ∈ p.2.map Prod.fst))
      have hstep : buildIndExtDeps (p2d Φ) base (irDefs (p :: ps)) acc =
          buildIndExtDeps (p2d Φ) base (irDefs ps) (acc ++ [entry]) := by
        change buildIndExtDeps (p2d Φ) base (irDef1 p :: irDefs ps) acc = _
        rw [buildIndExtDeps]; dsimp only [irDef1]; rw [hraw]; rfl
      rw [hstep]; cases j with
      | zero => rw [Nat.add_zero, bDepGD (pcnfToDQBF Φ) base _ _ (by simp)]; simp [List.getD_eq_getElem?_getD, entry]
      | succ j' =>
        have h1 := p4 Φ base hge ps (acc ++ [entry]) (fun q hq => hp q (mC _ hq)) j' (Nat.lt_of_succ_lt_succ hj); simpa
          only [length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 j', List.getElem_cons_succ] using h1
private theorem mDepIR {Φ : PCNF} {base : Nat} (hge : dVB (p2d Φ) ≤ base) {pairs : List (Nat × List (Nat × Bool))} (hp :
  ∀ p ∈ pairs, isExistVar Φ.qprefix p.1 = true) {j u : Nat} (hj : j < pairs.length) (hu : u ∈ ieD (p2d Φ) base (irDefs
  pairs) (base + j)) : quantOf Φ.qprefix u = some .univ ∧ levelOf Φ.qprefix u < levelOf Φ.qprefix (pairs[j]'hj).1 ∧ u ∉
  (pairs[j]'hj).2.map Prod.fst := by
  have hnb : ¬(base + j < base) := (by omega); have hlen : (buildIndExtDeps (p2d Φ) base (irDefs pairs) []).length =
    pairs.length := (by rw [bDepLen]; simp [irDefs]); dsimp only [indExtDeps, lookupIndExtDeps] at hu; simp only [hnb,
    ↓reduceIte, Nat.add_sub_cancel_left, hlen, hj] at hu; have hget := p4 Φ base hge
    pairs [] hp j hj; simp only [length_nil, Nat.zero_add] at hget; rw [hget] at hu
  have hsub : ∀ xs : List Nat, ∀ w ∈ dedupNats xs, w ∈ xs := by
    intro xs; induction xs with | nil => intro _ hm; cases hm | cons a as ih =>
      intro w hm; dsimp only [dedupNats] at hm; split at hm
      { exact mC _ (ih w hm) }; { exact (mem_cons.mp hm).elim (· ▸ m0) fun h => mC _ (ih w h) }
  obtain ⟨hd, hnin⟩ := mem_filter.mp (hsub _ u hu); have hdep := mPD.mp hd; exact ⟨hdep.1, hdep.2, by simpa using hnin⟩
private theorem p2 (Φ : PCNF) (pairs : List (Nat × List (Nat × Bool))) (hp : ∀ p ∈ pairs, p.2 = canonAnnot Φ.qprefix p.1
  p.2) : ∀ b : Nat, lFS (ieH b (irDefs pairs)) ≤ pairs.length * (6 * Φ.qprefix.length + 20) := by
  induction pairs with
  | nil => intro _; simp [irDefs, indExtHyps, listFormSize]
  | cons p ps ih =>
    intro b; have hlen : p.2.length ≤ Φ.qprefix.length := (hp p m0) ▸ List.length_filterMap_le _ _; have hlfs := lfsC
      p.2; have hiff : ((var b).iff (var p.1)).formSize ≤ 15 := (by simp [PForm.iff, PForm.and, PForm.neg, formSize])
    have hwrap : (ieA b (irDef1 p)).formSize ≤ 6 * Φ.qprefix.length + 20 := by
      dsimp only [indExtAxiom, condsImp, irDef1]; rw [formSize_wrapImp, length_map]
      dsimp only [listFormSize] at hlfs; omega
    have hih := ih (fun q hq => hp q (mC _ hq)) (b + 1); change (ieA b (irDef1 p)).formSize + lFS (ieH (b + 1)
      (irDefs ps)) ≤ _; rw [length_cons, succ_mul]; omega
private theorem occCI {v : Nat} : ∀ (cs : List (Nat × Bool)) (g : PForm),
    (cIm cs g).occursIn v = true → g.occursIn v = true ∨ v ∈ cs.map Prod.fst
  | [], _, h => Or.inl h
  | (u, b) :: rest, g, h => by
      dsimp only [condsImp, map_cons, PForm.wrapImp_cons, PForm.occursIn] at h
      rcases Bool.or_eq_true_iff.mp h with hc | hr
      · right; have hvu : v = u := by cases b <;> simp [condLitToPForm, PForm.neg, PForm.occursIn] at hc <;> exact hc
        subst hvu; exact m0
      · exact (occCI rest g hr).elim Or.inl fun hm => Or.inr (mC _ hm)
private theorem mvCI {N : Nat} : ∀ (cs : List (Nat × Bool)) {g : PForm},
    (∀ ub ∈ cs, ub.1 < N) → g.maxVarSucc ≤ N → (cIm cs g).maxVarSucc ≤ N
  | [], _, _, hg => hg
  | (u, b) :: rest, g, hcs, hg => by
      have hu : (clP (u, b)).maxVarSucc ≤ N :=
        (by have := hcs (u, b) m0; cases b <;> simp [condLitToPForm, PForm.neg, maxVarSucc] <;> omega)
      dsimp only [condsImp, map_cons, PForm.wrapImp_cons, maxVarSucc]
      exact max_le.mpr ⟨hu, mvCI rest (fun p hp => hcs p (mC _ hp)) hg⟩
private theorem otEC {Φ : DQBF} {defs : List IED} {base topIdx F B M : Nat} (hge : dVB Φ ≤ base) (hhM : ∀ h ∈ ieH base
  defs ++ dmP Φ, h.maxVarSucc ≤ base + defs.length) (prev : List PForm) (htL : topIdx < prev.length) (htE : prev.getD
  topIdx bot = top) (ps : List PForm) (hps : ∀ p ∈ ps, OT base defs prev p) (conds : List (Nat × Bool)) (body : PForm)
  (hbM : body.maxVarSucc ≤ base + defs.length) (hconds_max : (cIm conds body).maxVarSucc ≤ base + defs.length) (hN :
  (conds.map Prod.fst).Nodup) (hcO : ∀ ub ∈ conds, ub.1 ∈ Φ.univVars ∧ body.occursIn ub.1 = false ∧ ∀ v, body.occursIn v
  = true → ub.1 ∉ ieD Φ base defs v) (d : FDeriv (ps ++ (ieH base defs ++ dmP Φ)) (cIm conds body)) (hF : ∀ p ∈ ps,
  p.formSize ≤ F) (hcf : (cIm conds body).formSize ≤ F) (hd_le : d.treeSize ≤ B) (hconds_len : conds.length ≤ M) :
    let hyps := ieH base defs ++ dmP Φ
    ∃ blk : List IES, 0 < blk.length ∧ ieC hyps Φ base defs prev blk = true ∧ (ieR prev blk).getD (prev.length +
      blk.length - 1) bot = body ∧ OT base defs (ieR prev blk) body ∧ (∀ k < prev.length, (ieR prev blk).getD k bot =
      prev.getD k bot) ∧ ieS blk ≤ 401 * (ps.length * (F + 1) + F + 3) ^ 2 * (B + 1) + M * (2 * F + 4) := by
  obtain ⟨b1, hpos1, hchk1, hlast1, _, hpres1, hz1⟩ := onTape_emitList (D := Φ) hhM prev ps hps (cIm conds body)
    hconds_max d F B hF hcf hd_le; have hp1_len := irLen prev b1; obtain ⟨b2, _, hchk2, hlast2, hon2, hpres2, hz2⟩
    := otPC hge (ieR prev b1) (by omega) (by omega) ((hpres1 topIdx htL).trans htE) conds body hbM
    (by rw [hp1_len]; exact hlast1) hN hcO
  refine ⟨b1 ++ b2, (by rw [length_append]; omega), (by rw [icApp, hchk1, Bool.true_and]; exact hchk2),
    (by rw [irApp, length_append, show prev.length + (b1.length + b2.length) - 1 = (indExtRun prev b1).length +
      b2.length - 1 by rw [hp1_len]; omega]; exact hlast2), (by rw [irApp]; exact hon2),
    fun k hk => (by rw [irApp]; exact (hpres2 k (by omega)).trans (hpres1 k hk)),
    by rw [indExtStepsSize_append]; have := lT hz2 (ml2 hconds_len (by omega : 2 * (cIm conds body).formSize + 4 ≤ 2 *
      F + 4)); omega⟩
private theorem p36 {Γ : List PForm} {B₁ B₂ : Nat} {a b c : Nat} (h1 : BD Γ B₁ ((var a).iff (var c)))
  (h2 : BD Γ B₂ ((var b).iff (var c))) : BD Γ (2 * 10 ^ 8 * (B₁ + B₂ + 1)) ((var a).iff (var b)) := by
  have h1f : BD Γ (B₁ + 480) ((var a).imp (var c)) := bm (by simp [formSize]) (ba1 h1); have h1s : BD Γ (B₁ + 360) ((var
    c).imp (var a)) := bm (by simp [formSize]) (ba2 h1); have h2f : BD Γ (B₂ + 480) ((var b).imp (var c)) := bm
    (by simp [formSize]) (ba1 h2); have h2s : BD Γ (B₂ + 360) ((var c).imp (var b)) := bm (by simp [formSize]) (ba2 h2);
    have hab : BD Γ (128 * (B₁ + B₂ + 901)) ((var a).imp (var b)) := bm (by simp [formSize]; omega) (bded (var a) (bmp
    (bw (fun _ hm => mC _ hm) h2s) (bmp (bw (fun _ hm => mC _ hm) h1f) (bh m0)))); have hba : BD Γ (128 * (B₁ + B₂ +
    901)) ((var b).imp (var a)) := bm (by simp [formSize]; omega) (bded (var b) (bmp (bw (fun _ hm => mC _ hm) h1s) (bmp
    (bw (fun _ hm => mC _ hm) h2f) (bh m0)))); refine bm ?_ (baI hab hba); simp only [formSize]; omega
private theorem bECVI {Ξ : List PForm} {cs : List (Nat × Bool)} {a b M : Nat} (hcl : cs.length ≤ M) (hmem : cIm cs ((var
  a).iff (var b)) ∈ Ξ) (hpr : ∀ ub ∈ cs, clP ub ∈ Ξ) : BD Ξ (28 * (M + 1) ^ 2) ((var a).iff (var b)) := by
  have hiff_fs : ((var a).iff (var b)).formSize ≤ 15 := (by simp [PForm.iff, PForm.and, PForm.neg, formSize])
  have hfs : (cIm cs ((var a).iff (var b))).formSize ≤ 6 * M + 20 := by
    dsimp only [condsImp]; rw [formSize_wrapImp, length_map]
    have hlfs := lfsC cs; dsimp only [listFormSize] at hlfs; omega
  refine bm ?_ (bEW clP 3 (6 * M + 20) 3 (fun ub => by rcases ub with ⟨_, (_ | _)⟩ <;> simp [condLitToPForm, PForm.neg,
    formSize]) cs (fun ub hub => bm (by rcases ub with ⟨_, (_ | _)⟩ <;> simp [condLitToPForm, PForm.neg, formSize]) (bh
    (hpr ub hub))) (bm hfs (bh hmem))); rw [Nat.pow_two]; nlinarith
private theorem bCSrc {src ec : QClause} {conds : List (Nat × Bool)} {hyps : List PForm} {M : Nat} (hsrcM : src.length ≤
  M) (hecM : ec.length ≤ M) (hcsM : conds.length ≤ M) (hsrc_mem : qcp src ∈ nLt ec ++ (conds.map clP ++ hyps)) (hlit : ∀
  l ∈ src, BD (nLt ec ++ (conds.map clP ++ hyps)) (140000 * (M + 1) ^ 2) (qlP l).neg) : BD hyps (14000000000000 * (M +
  1) ^ 7) (cIm conds (qcp ec)) := by
  set W := M + 1; have hW : 1 ≤ W := (by omega); have hraw_fs := fsQC src; have hbot0 := bqE (M := M) src (6 * W) hsrcM
    hlit (bm (by dsimp [W]; omega) (bh hsrc_mem))
  have hbot : BD (nLt ec ++ (conds.map clP ++ hyps)) (140020 * W ^ 3) bot := by
    refine bm ?_ hbot0; have h1 := mlR (140000 * W ^ 2 + 6 * M + 7) (show src.length ≤ W by omega); have h2 : 7 * W ^ 2
      ≤ 7 * W ^ 3 := mlL 7 (plR hW (by decide)); have h3 : W ≤ W ^ 3 := le_self_pow (by decide) W; have ha : W *
      (140000 * W ^ 2 + 7 * W) = 140000 * W ^ 3 + 7 * W ^ 2 := (by rw [Nat.pow_succ']; ring); have h4 : W * (140000 * W
      ^ 2 + 6 * M + 7) ≤ W * (140000 * W ^ 2 + 7 * W) := mlL W (by dsimp [W]; omega); omega
  refine bm ?_ (bcB hecM hcsM hbot)
  rw [show 92160000 * W ^ 4 * (140020 * W ^ 3) = 12904243200000 * W ^ 7 by
    rw [show W ^ 7 = W ^ 4 * W ^ 3 by rw [← Nat.pow_add]]; ring]
  exact mlR _ (by omega)
private theorem canUP (Φ : PCNF) (ξ : List (Nat × Bool)) :
    let ξc := Φ.qprefix.filterMap fun (q, u) => if q == .univ then (irLookup ξ u).map (u, ·) else none
    ξc.length ≤ Φ.qprefix.length ∧ (ξc.map Prod.fst).Nodup ∧
    (∀ u b, (u, b) ∈ ξc ↔ isUnivVar Φ.qprefix u = true ∧ irLookup ξ u = some b) := by
  intro ξc; refine ⟨List.length_filterMap_le _ _, Φ.wf_prefix.sublist (p13 _ (fun q u w b h => by
    dsimp only at h; split at h; swap; { cases h }
    cases hl : irLookup ξ u with | none => rw [hl] at h; cases h | some b0 =>
      rw [hl] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm)
    Φ.qprefix), fun u b => ?_⟩
  dsimp only [ξc]; rw [mem_filterMap]; constructor
  · rintro ⟨⟨q, w⟩, hm, hf⟩; dsimp only at hf; by_cases hq : (q == .univ) = true
    · simp only [hq, ↓reduceIte] at hf; cases hl : irLookup ξ w with
      | none => rw [hl] at hf; cases hf
      | some b0 =>
        rw [hl] at hf; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf; obtain ⟨rfl, rfl⟩ := hf;
          obtain rfl : q = .univ := beq_iff_eq.mp hq; exact ⟨by simp [isUnivVar, qOM Φ.wf_prefix hm], hl⟩
    · simp only [hq, false_eq_true, ↓reduceIte] at hf; cases hf
  · rintro ⟨hu, hlk⟩; exact ⟨(.univ, u), mQO (iuQO hu), by simp [hlk]⟩
private theorem p16 {Φ : PCNF} : ∀ {raw : QClause} {ξ : List (Nat × Bool)}, univLitsFalsifying
  Φ.qprefix raw = some ξ → ∀ l ∈ raw, isUnivVar Φ.qprefix l.var = true → irLookup ξ l.var = some (!l.sign)
  | [], _, _, _, hl, _ => by cases hl
  | ql :: rs, ξ, heq, l, hl, hu => by
      dsimp only [univLitsFalsifying] at heq; cases htl : univLitsFalsifying Φ.qprefix rs with
      | none => rw [htl] at heq; cases heq
      | some acc =>
        rw [htl] at heq; by_cases hqu : isUnivVar Φ.qprefix ql.var = true
        · simp only [hqu, ↓reduceIte] at heq; cases hlk : irLookup acc ql.var with
          | some b0 =>
            rw [hlk] at heq; by_cases hb : (b0 == !ql.sign) = true
            · simp only [hb, ↓reduceIte, Option.some.injEq] at heq; subst heq; rcases mem_cons.mp hl with rfl | hrs
              { rw [hlk, beq_iff_eq.mp hb] }; { exact p16 htl l hrs hu }
            · simp only [hb, false_eq_true, ↓reduceIte] at heq; cases heq
          | none =>
            rw [hlk] at heq; injection heq with hs; subst hs
            rcases mem_cons.mp hl with rfl | hrs
            · simp [irLookup]
            · have hih := p16 htl l hrs hu
              have hne : ql.var ≠ l.var := fun he => by rw [he, hih] at hlk; cases hlk
              simpa [irLookup, List.find?, beq_false_of_ne hne] using hih
        · simp only [hqu, false_eq_true, ↓reduceIte, Option.some.injEq] at heq; subst heq
          rcases mem_cons.mp hl with rfl | hrs; { exact absurd hu hqu }; { exact p16 htl l hrs hu }
private theorem irAxBD {Φ : PCNF} {pairs : List (Nat × List (Nat × Bool))} {raw : QClause} {ξ : List (Nat × Bool)} {c :
  IRClause} {M : Nat} (hraw : raw ∈ Φ.matrix) (huf : univLitsFalsifying Φ.qprefix raw = some ξ) (hceq : irClauseEq c
  (irAxiomClause Φ.qprefix raw ξ) = true) (hp_mem : ∀ l ∈ c, (l.var, l.annot) ∈ pairs) (hrawM : raw.length ≤ M) (hcM :
  c.length ≤ M) (hpM : Φ.qprefix.length ≤ M) :
    let base := dVB (p2d Φ); let defs := irDefs pairs
    let ξc := Φ.qprefix.filterMap fun (q, u) => if q == .univ then (irLookup ξ u).map (u, ·) else none
    BD ([] ++ (ieH base defs ++ dmP (p2d Φ))) (14000000000000 * (M + 1) ^ 7) (cIm ξc (qcp (irQC base pairs c))) := by
  set base := dVB (p2d Φ); set defs := irDefs pairs
  set ξc := Φ.qprefix.filterMap fun (q, u) => if q == .univ then (irLookup ξ u).map (u, ·) else none
  set hyps := ieH base defs ++ dmP (p2d Φ); set Ξ := nLt (irQC base pairs c) ++ (ξc.map clP ++ ([] ++ hyps)); set W := M
    + 1; have hW2 : 1 ≤ W ^ 2 := oP 2 W (by omega); obtain ⟨hξ_len, _, hξ_mem⟩ := canUP Φ ξ; have hceq2 : ∀ l ∈
    irAxiomClause Φ.qprefix raw ξ, l ∈ c := fun l hl => of_decide_eq_true (List.all_eq_true.mp (and_eq_true_iff.mp
    hceq).2 l hl)
  refine bCSrc hrawM (by simp [irQC]; exact hcM) (lT hξ_len hpM) (mR _ (mR _ (mR _ (mR _ (mM hraw))))) fun ql hql => ?_
  have hqof : quantOf Φ.qprefix ql.var ≠ none := fun hn => by
    obtain ⟨⟨q, v⟩, hm, rfl⟩ := mem_map.mp (Φ.wf_matrix raw hraw ql hql); rw [qOM Φ.wf_prefix hm] at hn; cases hn
  cases hq : quantOf Φ.qprefix ql.var with
  | none => exact absurd hq hqof
  | some q => cases q with
    | exist =>
      let l : IRLit := ⟨ql.var, ql.sign, canonAnnot Φ.qprefix ql.var ξ⟩; have hl_c : l ∈ c := hceq2 l (mem_map.mpr ⟨ql,
        mem_filter.mpr ⟨hql, by simp [isExistVar, hq]⟩, rfl⟩); have hpair : (l.var, l.annot) ∈ pairs := hp_mem l hl_c;
        let j := irIdx pairs (l.var, l.annot); have hj : j < pairs.length := irIdxLt hpair; have hget :
        defs[j]'(by simp [defs, irDefs]; exact hj) = { conds := l.annot, body := var ql.var } :=
        (by simp only [defs, irDefs, getElem_map, irDef1, j, irIdxGe hpair]; rfl); have hax : cIm l.annot ((var (base +
        j)).iff (var ql.var)) ∈ ieH base defs :=
        (by have h0 := axMem base defs (by simp [defs, irDefs]; exact hj); rw [hget] at h0; exact h0)
      have hiff : BD Ξ (28 * W ^ 2) ((var (base + j)).iff (var ql.var)) := bECVI (lT (List.length_filterMap_le _
        _) hpM) (mR _ (mR _ (mR _ (mL _ hax)))) fun ub hub => by
            obtain ⟨hu, _, hlk⟩ := (mCanA Φ.wf_prefix ql.var ub.1 ub.2 ξ).mp hub
            exact mR _ (mL _ (mM ((hξ_mem ub.1 ub.2).mpr ⟨hu, hlk⟩)))
      have hnl : BD Ξ 5 (qlP ⟨base + j, ql.sign⟩).neg := bm
        (by simp only [formSize_neg]; have := fsQL ⟨base + j, ql.sign⟩; omega) (bh (mL _ (mM (mem_map.mpr ⟨l,
        hl_c, rfl⟩)))); exact bm (by dsimp only [W] at hW2 ⊢; nlinarith [hW2]) (bnI hiff hnl)
    | univ =>
      have hlk := p16 huf ql hql (by simp [isUnivVar, hq]); exact bm (by nlinarith [hW2]) (bnC
        (mR _ (mL _ (mM ((hξ_mem ql.var (!ql.sign)).mpr ⟨by simp [isUnivVar, hq], hlk⟩)))))
private def irIffF (Φ : PCNF) (base : Nat) (pairs : List (Nat × List (Nat × Bool)))
    (ξ : List (Nat × Bool)) (l₀ : IRLit) : PForm :=
  let τ' := irInstAnnot Φ.qprefix l₀.var l₀.annot ξ; let ξd := τ'.filter fun p => !decide (p.1 ∈ l₀.annot.map Prod.fst)
  cIm ξd ((var (base + irIdx pairs (l₀.var, τ'))).iff (var (base + irIdx pairs (l₀.var, l₀.annot))))
private theorem irLitOT {Φ : PCNF} {pairs : List (Nat × List (Nat × Bool))} {topIdx M : Nat} (hp_wf : ∀ p ∈ pairs,
  isExistVar Φ.qprefix p.1 = true ∧ p.2 = canonAnnot Φ.qprefix p.1 p.2) (hpM : Φ.qprefix.length ≤ M) (hhM : ∀ h ∈
  ieH (dVB (p2d Φ)) (irDefs pairs) ++ dmP (p2d Φ), h.maxVarSucc ≤ dVB (p2d Φ) + (irDefs pairs).length) (prev : List
  PForm) (htL : topIdx < prev.length) (htE : prev.getD topIdx bot = top) (ξ : List (Nat × Bool)) (l₀ : IRLit)
  (hl0_p : (l₀.var, l₀.annot) ∈ pairs) (hl1_p : (l₀.var, irInstAnnot Φ.qprefix l₀.var l₀.annot ξ) ∈ pairs) :
    let base := dVB (p2d Φ); let defs := irDefs pairs; let hyps := ieH base defs ++ dmP (p2d Φ)
    ∃ blk : List IES, ieC hyps (p2d Φ) base defs prev blk = true ∧ OT base defs (ieR prev blk) (irIffF Φ base pairs ξ
      l₀) ∧ (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ 10 ^ 25 * (M + 1) ^ 8 := by
  set base := dVB (p2d Φ); set defs := irDefs pairs; set hyps := ieH base defs ++ dmP (p2d Φ); set τ := l₀.annot; set τ'
    := irInstAnnot Φ.qprefix l₀.var τ ξ; set ξd := τ'.filter fun p => !decide (p.1 ∈ τ.map Prod.fst)
  set j₀ := irIdx pairs (l₀.var, τ); set j₁ := irIdx pairs (l₀.var, τ'); set z₀ := base + j₀; set z₁ := base + j₁; set
    body := irIffF Φ base pairs ξ l₀; set W := M + 1; have hW : 1 ≤ W := (by omega); have hW2 : 1 ≤ W ^ 2 := oP 2 W hW;
    have hj₀ : j₀ < pairs.length := irIdxLt hl0_p; have hj₁ : j₁ < pairs.length := irIdxLt hl1_p; obtain ⟨_, hcan0⟩ :=
    hp_wf (l₀.var, τ) hl0_p; dsimp only at hcan0; have hnd0 : (τ.map Prod.fst).Nodup := hcan0 ▸ p30
    Φ.wf_prefix l₀.var τ; have hτ_len : τ.length ≤ M := lT (hcan0 ▸ List.length_filterMap_le _ _) hpM; have
    hτ'_len : τ'.length ≤ M := lT (List.length_filterMap_le _ _) hpM; have hξd_len : ξd.length ≤ M := lT
    (lfLe _ _) hτ'_len; set Ξ := ξd.map clP ++ (τ.map clP ++ hyps); have hget0 :
    defs[j₀]'(by simp [defs, irDefs]; exact hj₀) = { conds := τ, body := var l₀.var } :=
    (by simp only [defs, irDefs, getElem_map, irDef1, j₀, irIdxGe hl0_p]); have hget1 :
    defs[j₁]'(by simp [defs, irDefs]; exact hj₁) = { conds := τ', body := var l₀.var } :=
    (by simp only [defs, irDefs, getElem_map, irDef1, j₁, irIdxGe hl1_p]); have hax0_m : ieA z₀
    { conds := τ, body := var l₀.var } ∈ ieH base defs := hget0 ▸ axMem base defs (by simp [defs, irDefs]; exact hj₀);
    have hax1_m : ieA z₁ { conds := τ', body := var l₀.var } ∈ ieH base defs := hget1 ▸ axMem base defs
    (by simp [defs, irDefs]; exact hj₁); have hiff0 : BD Ξ (28 * W ^ 2) ((var z₀).iff (var l₀.var)) := bECVI hτ_len (mR
    _ (mR _ (mL _ hax0_m))) fun ub hub => mR _ (mL _ (mM hub))
  have hiff1 : BD Ξ (28 * W ^ 2) ((var z₁).iff (var l₀.var)) := bECVI hτ'_len (mR _ (mR _ (mL _ hax1_m))) fun ⟨u, b⟩ hub
    => by
        by_cases hmem : u ∈ τ.map Prod.fst
        · obtain ⟨⟨u', b'⟩, hmu, heu⟩ := mem_map.mp hmem; dsimp only at heu; subst heu; have hlk1 := ((mCanA Φ.wf_prefix
            l₀.var u' b (τ ++ ξ)).mp hub).2.2; rw [irLkS (p7 hnd0 hmu)] at hlk1
          injection hlk1 with hb; subst hb
          exact mR _ (mL _ (mM hmu))
        · exact mL _ (mM (mem_filter.mpr ⟨hub, by simp [hmem]⟩))
  have hb2 := bMD (τ.map clP) ([] ++ hyps) (bw (fun _ h => h) (bMD (ξd.map clP) (τ.map clP ++ hyps) (p36 hiff1 hiff0)))
  have hsq_c : ∀ cs : List (Nat × Bool), cs.length ≤ M → (lFS (cs.map clP) + (cs.map clP).length + 2) ^ 2 ≤ 16
    * W ^ 2 := fun cs hl => by
    have := lfsC cs
    exact lT (plL (by simp only [length_map]; dsimp only [W]; omega) 2) (le_of_eq (by ring : (4 * W) ^ 2 = 16 * W ^ 2))
  have hderiv : BD ([] ++ hyps) (10 ^ 18 * W ^ 6) (cIm τ body) := by
    refine bm ?_ hb2
    have htr_le : 2 * 10 ^ 8 * (28 * W ^ 2 + 28 * W ^ 2 + 1) ≤ 12 * 10 ^ 9 * W ^ 2 := by nlinarith [hW2]
    calc _ ≤ 400 * (16 * W ^ 2) * (400 * (16 * W ^ 2) * (12 * 10 ^ 9 * W ^ 2)) := ml2 (mlL 400 (hsq_c τ hτ_len)) (ml2
        (mlL 400 (hsq_c ξd hξd_len)) htr_le)
      _ = (400 * 16 * 400 * 16 * 12 * 10 ^ 9) * (W ^ 2 * (W ^ 2 * W ^ 2)) := by ring
      _ ≤ 10 ^ 18 * W ^ 6 := by rw [show W ^ 2 * (W ^ 2 * W ^ 2) = W ^ 6 by ring]; exact mlR _ (by omega)
  have hqu_of_mem : ∀ ub ∈ τ, ub.1 ∈ (p2d Φ).univVars := fun ub hub =>
    mPU.mpr (iuQO ((mCanA Φ.wf_prefix l₀.var ub.1 ub.2 τ).mp (hcan0 ▸ hub)).1)
  have hqu_d : ∀ ub ∈ ξd, ub.1 ∈ (p2d Φ).univVars := fun ub hub =>
    mPU.mpr (iuQO ((mCanA Φ.wf_prefix l₀.var ub.1 ub.2 (τ ++ ξ)).mp (mem_filter.mp hub).1).1)
  have hbM : body.maxVarSucc ≤ base + defs.length := mvCI ξd (fun ub hub => ltLe (ltVU
    (hqu_d ub hub)) (Nat.le_add_right _ _)) (by
        simp only [PForm.iff, PForm.and, PForm.neg, maxVarSucc, max_le, defs, irDefs, length_map]
        dsimp only [z₀, z₁, j₀, j₁, τ, τ'] at hj₀ hj₁ ⊢; repeat' constructor <;> omega)
  have hconds_max : (cIm τ body).maxVarSucc ≤ base + defs.length := mvCI τ (fun ub hub => ltLe
    (ltVU (hqu_of_mem ub hub)) (Nat.le_add_right _ _)) hbM
  have hcf : (cIm τ body).formSize ≤ 30 * W := by
    have h1 := lfsC τ; have h2 := lfsC ξd; have h3 : ((var z₁).iff (var z₀)).formSize ≤ 15 :=
      (by simp [PForm.iff, PForm.and, PForm.neg, formSize]); dsimp only [condsImp, body, irIffF, z₀, z₁, j₀, j₁, τ, τ',
      ξd] at h1 h2 h3 hτ_len hξd_len ⊢; rw [formSize_wrapImp, formSize_wrapImp, length_map, length_map];
      dsimp only [listFormSize, W] at h1 h2 ⊢; omega
  have hcO : ∀ ub ∈ τ, ub.1 ∈ (p2d Φ).univVars ∧ body.occursIn ub.1 = false ∧
      ∀ v, body.occursIn v = true → ub.1 ∉ ieD (p2d Φ) base defs v := fun ub hub => by
    have hu_mem := hqu_of_mem ub hub; have hu_lt : ub.1 < base := ltVU hu_mem
    have hufst : ub.1 ∈ τ.map Prod.fst := mem_map.mpr ⟨ub, hub, rfl⟩
    have hbody_occ : ∀ v, body.occursIn v = true → v = z₁ ∨ v = z₀ ∨ v ∈ ξd.map Prod.fst := fun v hv => by
      rcases occCI ξd _ hv with hiff | hξ
      · simp only [PForm.iff, PForm.and, PForm.neg, PForm.occursIn, Bool.or_false, or_eq_true,
          decide_eq_true_eq] at hiff
        rcases hiff with ((h | h) | (h | h)) <;> [exact Or.inl h; exact Or.inr (Or.inl h);
          exact Or.inr (Or.inl h); exact Or.inl h]
      · exact Or.inr (Or.inr hξ)
    have hnu : body.occursIn ub.1 = false := by
      cases ho : body.occursIn ub.1 with
      | false => rfl
      | true => rcases hbody_occ ub.1 ho with he | he | hξ
                · omega
                · omega
                · obtain ⟨p, hp, hpe⟩ := mem_map.mp hξ
                  have hnf := (mem_filter.mp hp).2; rw [hpe] at hnf; simp [hufst] at hnf
    refine ⟨hu_mem, hnu, fun v hv hin => ?_⟩; rcases hbody_occ v hv with rfl | rfl | hξ
    · have hdep := mDepIR (le_refl base) (fun p hp => (hp_wf p hp).1) hj₁ hin; rw [irIdxGe hl1_p] at hdep; obtain ⟨hu1,
        hlt1, hlk1⟩ := (mCanA Φ.wf_prefix l₀.var ub.1 ub.2 τ).mp (hcan0 ▸ hub); exact hdep.2.2 (mem_map.mpr ⟨ub, (mCanA
        Φ.wf_prefix l₀.var ub.1 ub.2 (τ ++ ξ)).mpr ⟨hu1, hlt1, irLkS hlk1⟩, rfl⟩)
    · have hdep := mDepIR (le_refl base) (fun p hp => (hp_wf p hp).1) hj₀ hin
      rw [irIdxGe hl0_p] at hdep; exact hdep.2.2 hufst
    · obtain ⟨p, hp, rfl⟩ := mem_map.mp hξ; have hp_u := hqu_d p hp; have hp_lt : p.1 < base := ltVU hp_u
      have hp_ne : p.1 ∉ (p2d Φ).existVars := fun he => by
        have h1 := mPU.mp hp_u; have h2 := mPE.mp he; rw [h1] at h2; cases h2
      dsimp only [indExtDeps, lookupIndExtDeps] at hin; simp only [hp_lt, hp_ne, ↓reduceIte] at hin
      have hnf := (mem_filter.mp hp).2; rw [← mem_singleton.mp hin] at hnf; simp [hufst] at hnf
  obtain ⟨blk, _, hck, _, hon, hpres, hsz⟩ := otEC (le_refl base) hhM prev htL htE [] (fun _ hm => by cases hm) τ body
    hbM hconds_max hnd0 hcO hderiv.choose (fun _ hm => by cases hm) hcf hderiv.choose_spec hτ_len; refine ⟨blk, hck,
    hon, hpres, ?_⟩; have h1 := eSz (p := ([] : List PForm).length) (F := 30 * W) (B := 10 ^ 18 * W ^ 6) (cS := 33) (cB
    := 10 ^ 18) (k := 6) (n := 8) (C := 9 * 10 ^ 24) hW (by simp; omega) (le_refl _) (by omega) (by omega)
  have h2 : M * (2 * (30 * W) + 4) ≤ 64 * W ^ 8 := by
    have h0 := ml2 (show M ≤ W by omega) (show 2 * (30 * W) + 4 ≤ 64 * W by omega); rw [show W * (64 * W) = 64 * W ^ 2
      by ring] at h0; exact lT h0 (mlL 64 (plR hW (by decide : 2 ≤ 8)))
  have hsum : 9 * 10 ^ 24 + 64 ≤ 10 ^ 25 := (by omega); have htop := mlR (W ^ 8) hsum; omega
private theorem irInstBD {Φ : PCNF} {pairs : List (Nat × List (Nat × Bool))} {c₀ c : IRClause}
    {ξ : List (Nat × Bool)} {M : Nat} (hceq : irClauseEq c (irInstClause Φ.qprefix ξ c₀) = true)
    (hc0M : c₀.length ≤ M) (hcM : c.length ≤ M) (hpM : Φ.qprefix.length ≤ M) :
    let base := dVB (p2d Φ); let defs := irDefs pairs
    let ξc := Φ.qprefix.filterMap fun (q, u) => if q == .univ then (irLookup ξ u).map (u, ·) else none
    let ps := qcp (irQC base pairs c₀) :: c₀.map (irIffF Φ base pairs ξ)
    BD (ps ++ (ieH base defs ++ dmP (p2d Φ))) (14000000000000 * (M + 1) ^ 7) (cIm ξc (qcp (irQC base pairs c))) := by
  set base := dVB (p2d Φ); set defs := irDefs pairs
  set ξc := Φ.qprefix.filterMap fun (q, u) => if q == .univ then (irLookup ξ u).map (u, ·) else none
  set ps := qcp (irQC base pairs c₀) :: c₀.map (irIffF Φ base pairs ξ); set hyps := ieH base defs ++ dmP (p2d Φ); set Ξ
    := nLt (irQC base pairs c) ++ (ξc.map clP ++ (ps ++ hyps)); set W := M + 1; have hW2 : 1 ≤ W ^ 2 := oP 2 W
    (by omega); obtain ⟨hξ_len, _, hξ_mem⟩ := canUP Φ ξ; have hceq2 : ∀ l₀ ∈ c₀, irInstLit Φ.qprefix ξ l₀ ∈ c := fun l₀
    hl₀ => of_decide_eq_true (List.all_eq_true.mp (and_eq_true_iff.mp hceq).2 _ (mem_map.mpr ⟨l₀, hl₀, rfl⟩))
  refine bCSrc (by simp [irQC]; exact hc0M) (by simp [irQC]; exact hcM) (lT hξ_len hpM) (mR _ (mR _ (mL _ m0)))
    fun ql hql => ?_
  obtain ⟨l₀, hl₀, rfl⟩ := mem_map.mp hql; let τ' := irInstAnnot Φ.qprefix l₀.var l₀.annot ξ; let ξd := τ'.filter fun p
    => !decide (p.1 ∈ l₀.annot.map Prod.fst)
  let z₀ := base + irIdx pairs (l₀.var, l₀.annot); let z₁ := base + irIdx pairs (l₀.var, τ')
  have hiff : BD Ξ (28 * W ^ 2) ((var z₁).iff (var z₀)) := bECVI (lT (lfLe _ _) (lT
    (List.length_filterMap_le _ _) hpM)) (mR _ (mR _ (mL _ (mC _ (mM hl₀))))) fun ub hub => by
        obtain ⟨hmt, hnf⟩ := mem_filter.mp hub; obtain ⟨hu, _, hlk⟩ := (mCanA Φ.wf_prefix l₀.var ub.1 ub.2 (l₀.annot ++
          ξ)).mp hmt; rw [irLkN (p3 (by simpa using hnf))] at hlk; exact mR _ (mL _ (mM
          ((hξ_mem ub.1 ub.2).mpr ⟨hu, hlk⟩)))
  have hnl : BD Ξ 5 (qlP ⟨z₁, l₀.sign⟩).neg := bm (by simp only [formSize_neg]; have := fsQL ⟨z₁, l₀.sign⟩; omega)
    (bh (mL _ (mM (mem_map.mpr ⟨irInstLit Φ.qprefix ξ l₀, hceq2 l₀ hl₀, rfl⟩))))
  exact bm (by dsimp only [W] at hW2 ⊢; nlinarith [hW2]) (bnI hiff hnl)
private theorem irStep1 {Φ : PCNF} {pairs : List (Nat × List (Nat × Bool))} {M : Nat} (hp_wf : ∀ p ∈ pairs, isExistVar
  Φ.qprefix p.1 = true ∧ p.2 = canonAnnot Φ.qprefix p.1 p.2) (hpM : Φ.qprefix.length ≤ M) (hmM : ∀ raw ∈ Φ.matrix,
  raw.length ≤ M) (hhM : ∀ h ∈ ieH (dVB (p2d Φ)) (irDefs pairs) ++ dmP (p2d Φ), h.maxVarSucc ≤ dVB (p2d Φ) +
  (irDefs pairs).length) (prevC : List (Option IRClause)) (prevP : List PForm) (s : IRStep) (ss : List IRStep) (hInv :
  none ∈ prevC ∧ ∀ c, some c ∈ prevC → c.length ≤ M ∧ ∀ l ∈ c, (l.var, l.annot) ∈ pairs) (hsEl : s.clause.length ≤ M ∧ ∀
  l ∈ s.clause, (l.var, l.annot) ∈ pairs) (hvl : irStepsValid Φ (prevC.filterMap id) (s :: ss) = true) (hmap : ∀ c ∈
  prevC, OT (dVB (p2d Φ)) (irDefs pairs) prevP (c.elim top fun d => qcp (irQC (dVB (p2d Φ)) pairs d))) :
    let base := dVB (p2d Φ); let defs := irDefs pairs; let hyps := ieH base defs ++ dmP (p2d Φ)
    (none ∈ prevC ++ [some s.clause] ∧
      ∀ c, some c ∈ prevC ++ [some s.clause] → c.length ≤ M ∧ ∀ l ∈ c, (l.var, l.annot) ∈ pairs) ∧
    ∃ blk : List IES, 0 < blk.length ∧ ieC hyps (p2d Φ) base defs prevP blk = true ∧ (ieR prevP blk).getD
      (prevP.length + blk.length - 1) bot = qcp (irQC base pairs s.clause) ∧ OT base defs (ieR prevP blk) (qcp (irQC
      base pairs s.clause)) ∧ (∀ k < prevP.length, (ieR prevP blk).getD k bot = prevP.getD k bot) ∧ ieS blk ≤ 10 ^ 26 *
      (M + 1) ^ 11 := by
  set base := dVB (p2d Φ); set defs := irDefs pairs; set hyps := ieH base defs ++ dmP (p2d Φ); set W := M + 1; have hW :
    1 ≤ W := (by omega); refine ⟨⟨mL _ hInv.1, fun c hc => (mem_append.mp hc).elim (hInv.2 c) fun hm =>
    by injection mem_singleton.mp hm with he; exact he ▸ hsEl⟩, ?_⟩; obtain ⟨topIdx, htL, htE, _⟩ := hmap none
    hInv.1; have hsv : s.isValid Φ (prevC.filterMap id) = true := (and_eq_true_iff.mp hvl).1
  have hcl_max : ∀ {d : IRClause}, (∀ l ∈ d, (l.var, l.annot) ∈ pairs) → (qcp (irQC base pairs d)).maxVarSucc ≤ base +
    defs.length := fun hd => mvQC fun ql hql => by
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hql
      simp only [defs, irDefs, length_map]; exact Nat.add_lt_add_left (irIdxLt (hd l hl)) _
  have hcX : ∀ (ξ : List (Nat × Bool)) (c : IRClause), (∀ l ∈ c, (l.var, l.annot) ∈ pairs) →
      (∀ l ∈ c, ∀ u b, isUnivVar Φ.qprefix u = true → levelOf Φ.qprefix u < levelOf Φ.qprefix l.var →
        irLookup ξ u = some b → u ∈ l.annot.map Prod.fst) →
      let ξc := Φ.qprefix.filterMap fun (q, u) => if q == .univ then (irLookup ξ u).map (u, ·) else none
      (cIm ξc (qcp (irQC base pairs c))).maxVarSucc ≤ base + defs.length ∧
      ∀ ub ∈ ξc, ub.1 ∈ (p2d Φ).univVars ∧ (qcp (irQC base pairs c)).occursIn ub.1 = false ∧ ∀ v, (qcp (irQC base pairs
        c)).occursIn v = true → ub.1 ∉ ieD (p2d Φ) base defs v := by
    intro ξ c hc_p hcov ξc; obtain ⟨_, _, hξ_mem⟩ := canUP Φ ξ; refine ⟨mvCI ξc (fun ub hub => ltLe (ltVU (mPU.mpr (iuQO
      ((hξ_mem ub.1 ub.2).mp hub).1))) (Nat.le_add_right _ _)) (hcl_max hc_p), fun ub hub => ?_⟩; obtain ⟨hu, hlk⟩ :=
      (hξ_mem ub.1 ub.2).mp hub; have hu_mem := mPU.mpr (iuQO hu); have hu_lt := ltVU hu_mem
    refine ⟨hu_mem, ?_, fun v hv hin => ?_⟩
    · cases ho : (qcp (irQC base pairs c)).occursIn ub.1 with
      | false => rfl
      | true => obtain ⟨ql, hql, hqv⟩ := occQC ho; obtain ⟨l, _, rfl⟩ := mem_map.mp hql; dsimp only at hqv; omega
    · obtain ⟨ql, hql, rfl⟩ := occQC hv; obtain ⟨l, hl, rfl⟩ := mem_map.mp hql
      have hdep := mDepIR (le_refl base) (fun p hp => (hp_wf p hp).1) (irIdxLt (hc_p l hl)) hin
      rw [irIdxGe (hc_p l hl)] at hdep; exact hdep.2.2 (hcov l hl ub.1 ub.2 hu hdep.2.1 hlk)
  cases s with
  | axiomClause raw c =>
    dsimp only [IRStep.clause] at hsEl ⊢; dsimp only [IRStep.isValid] at hsv
    simp only [and_eq_true, decide_eq_true_eq] at hsv; obtain ⟨⟨hraw, _⟩, huf⟩ := hsv
    cases hξ : univLitsFalsifying Φ.qprefix raw with
    | none => rw [hξ] at huf; cases huf
    | some ξ =>
      rw [hξ] at huf; let ξc := Φ.qprefix.filterMap fun (q, u) => if q == .univ then (irLookup ξ u).map (u, ·) else none
      obtain ⟨hξ_len, hξ_nd, _⟩ := canUP Φ ξ; have hd := irAxBD hraw hξ huf hsEl.2 (hmM raw hraw) hsEl.1 hpM
      have hok := hcX ξ c hsEl.2 fun l hl u b hu hlt hlk => by
        have h1 := of_decide_eq_true (List.all_eq_true.mp (and_eq_true_iff.mp huf).1 l hl); obtain ⟨ql, _, rfl⟩ :=
          mem_map.mp h1; exact mem_map.mpr ⟨(u, b), (mCanA Φ.wf_prefix ql.var u b ξ).mpr ⟨hu, hlt, hlk⟩, rfl⟩
      have hcf : (cIm ξc (qcp (irQC base pairs c))).formSize ≤ 12 * W := by
        have h1 := lfsC ξc; have h2 : (qcp (irQC base pairs c)).formSize ≤ 6 * c.length + 1 :=
          (by simpa [irQC] using fsQC (irQC base pairs c)); dsimp only [condsImp]; rw [formSize_wrapImp,
          length_map]; have hξM : ξc.length ≤ M := lT hξ_len hpM; have := hsEl.1
        dsimp only [listFormSize, W] at h1 ⊢; omega
      obtain ⟨blk, hpos, hck, hla, hon, hpres, hsz⟩ := otEC (le_refl base) hhM prevP htL htE [] (fun _
        hm => by cases hm) ξc (qcp (irQC base pairs c)) (hcl_max hsEl.2) hok.1 hξ_nd hok.2 hd.choose (fun _ hm =>
        by cases hm) hcf hd.choose_spec (lT hξ_len hpM); refine ⟨blk, hpos, hck, hla, hon, hpres, ?_⟩; have
        h1 := eSz (p := ([] : List PForm).length) (F := 12 * W) (B := 14000000000000 * W ^ 7) (cS := 15) (cB :=
        14000000000000) (k := 7) (n := 11) (C := 9 * 10 ^ 25) hW (by simp; omega) (le_refl _) (by omega) (by omega)
      have h2 : M * (2 * (12 * W) + 4) ≤ 28 * W ^ 11 := by
        have h0 := ml2 (show M ≤ W by omega) (show 2 * (12 * W) + 4 ≤ 28 * W by omega); rw [show W * (28 * W) = 28 * W ^
          2 by ring] at h0; exact lT h0 (mlL 28 (plR hW (by decide : 2 ≤ 11)))
      have hsum : 9 * 10 ^ 25 + 28 ≤ 10 ^ 26 := (by omega); have htop := mlR (W ^ 11) hsum; dsimp only [W] at *; omega
  | inst idx ξ c =>
    dsimp only [IRStep.clause] at hsEl ⊢; dsimp only [IRStep.isValid] at hsv; rw [and_eq_true] at hsv
    let prevF := prevC.filterMap id
    change irClauseWF Φ.qprefix c = true ∧ (match prevF[idx]? with
      | none => false | some c₀ => irClauseEq c (irInstClause Φ.qprefix ξ c₀)) = true at hsv
    cases hget : prevF[idx]? with
    | none => rw [hget] at hsv; simp at hsv
    | some c₀ =>
      rw [hget] at hsv; have hceq := hsv.2; have hc0_mem : some c₀ ∈ prevC := by
        obtain ⟨x, hx, hid⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hget)
        dsimp only [id] at hid; rw [hid] at hx; exact hx
      obtain ⟨hc0M, hc0_p⟩ := hInv.2 c₀ hc0_mem; have hc0_on := hmap (some c₀) hc0_mem
      have hceq2 : ∀ l₀ ∈ c₀, irInstLit Φ.qprefix ξ l₀ ∈ c := fun l₀ hl₀ =>
        of_decide_eq_true (List.all_eq_true.mp (and_eq_true_iff.mp hceq).2 _ (mem_map.mpr ⟨l₀, hl₀, rfl⟩))
      obtain ⟨bL, hcL, honL, hpL, hszL⟩ := onTape_listForall (Φ := p2d Φ) (hyps := hyps) (base := base) (defs := defs)
        (· ∈ c₀) (irIffF Φ base pairs ξ) (10 ^ 25 * W ^ 8) (fun p0 => topIdx < p0.length ∧ p0.getD topIdx bot = top)
        (fun p0 blk hp hI => ⟨by rw [irLen]; omega, (hp topIdx hI.1).trans hI.2⟩) (fun p0 l₀ hI hl₀ => irLitOT hp_wf hpM
        hhM p0 hI.1 hI.2 ξ l₀ (hc0_p l₀ hl₀) (hsEl.2 _ (hceq2 l₀ hl₀))) c₀ prevP ⟨htL, htE⟩ fun _ h => h
      let pv1 := ieR prevP bL
      let ξc := Φ.qprefix.filterMap fun (q, u) => if q == .univ then (irLookup ξ u).map (u, ·) else none
      obtain ⟨hξ_len, hξ_nd, _⟩ := canUP Φ ξ; let ps := qcp (irQC base pairs c₀) :: c₀.map (irIffF Φ base pairs ξ)
      have hps_on : ∀ p ∈ ps, OT base defs pv1 p := fun p hp =>
        (mem_cons.mp hp).elim (· ▸ otM bL hpL hc0_on) fun hm =>
          let ⟨l₀, hl₀, he⟩ := mem_map.mp hm; he ▸ honL l₀ hl₀
      have hps_fs : ∀ p ∈ ps, p.formSize ≤ 20 * W := fun p hp => (mem_cons.mp hp).elim (· ▸ by
          have : (qcp (irQC base pairs c₀)).formSize ≤ 6 * c₀.length + 1 :=
            (by simpa [irQC] using fsQC (irQC base pairs c₀))
          dsimp only [W]; omega) fun hm => by
          obtain ⟨l₀, _, rfl⟩ := mem_map.mp hm; let τ' := irInstAnnot Φ.qprefix l₀.var l₀.annot ξ; let ξd := τ'.filter
            fun p => !decide (p.1 ∈ l₀.annot.map Prod.fst)
          have hlen : ξd.length ≤ M := lT (lfLe _ _) (lT (List.length_filterMap_le _ _) hpM); have hlfs :=
            lfsC ξd; dsimp only [irIffF, condsImp]; rw [formSize_wrapImp, length_map]
          have : ((var (base + irIdx pairs (l₀.var, τ'))).iff (var (base + irIdx pairs (l₀.var, l₀.annot)))).formSize ≤
            15 := (by simp [PForm.iff, PForm.and, PForm.neg, formSize])
          dsimp only [listFormSize, ξd, τ', W] at hlfs hlen this ⊢; omega
      have hd := irInstBD (pairs := pairs) hceq hc0M hsEl.1 hpM
      have hok := hcX ξ c hsEl.2 fun l hl u b hu hlt hlk => by
        have h1 := of_decide_eq_true (List.all_eq_true.mp (and_eq_true_iff.mp hceq).1 l hl)
        obtain ⟨l₀, _, rfl⟩ := mem_map.mp h1; cases h0 : irLookup l₀.annot u with
        | some b0 =>
          exact mem_map.mpr ⟨(u, b0), (mCanA Φ.wf_prefix l₀.var u b0 (l₀.annot ++ ξ)).mpr
          ⟨hu, hlt, irLkS h0⟩, rfl⟩
        | none => exact mem_map.mpr ⟨(u, b), (mCanA Φ.wf_prefix l₀.var u b (l₀.annot ++ ξ)).mpr
            ⟨hu, hlt, (irLkN h0).trans hlk⟩, rfl⟩
      have hcf : (cIm ξc (qcp (irQC base pairs c))).formSize ≤ 20 * W := by
        have h1 := lfsC ξc; have h2 : (qcp (irQC base pairs c)).formSize ≤ 6 * c.length + 1 :=
          (by simpa [irQC] using fsQC (irQC base pairs c)); dsimp only [condsImp]; rw [formSize_wrapImp,
          length_map]; have hξM : ξc.length ≤ M := lT hξ_len hpM; have := hsEl.1
        dsimp only [listFormSize, W] at h1 ⊢; omega
      obtain ⟨bE, hposE, hcE, hlastE, honE, hpE, hszE⟩ := otEC (le_refl base) hhM pv1
        (by dsimp only [pv1]; rw [irLen]; omega) ((hpL topIdx htL).trans htE) ps hps_on ξc (qcp (irQC base
        pairs c)) (hcl_max hsEl.2) hok.1 hξ_nd hok.2 hd.choose hps_fs hcf hd.choose_spec (lT hξ_len hpM)
      refine ⟨bL ++ bE, (by rw [length_append]; omega), (by rw [icApp, hcL, Bool.true_and]; exact hcE),
        (by rw [irApp, length_append, show prevP.length + (bL.length + bE.length) - 1 = pv1.length + bE.length - 1 by
          dsimp only [pv1]; rw [irLen]; omega]; exact hlastE), (by rw [irApp]; exact honE),
        fun k hk => (by rw [irApp, hpE k (by dsimp only [pv1]; rw [irLen]; omega)]; exact hpL k hk), ?_⟩
      rw [indExtStepsSize_append]; have hS : (ps.length * (20 * W + 1) + 20 * W + 3) ^ 2 ≤ 2025 * W ^ 4 := by
        have hps_len : ps.length ≤ W := by simp [ps]; omega
        have hW2 : W ≤ W ^ 2 := by simpa [pow_one] using plR hW (by decide : 1 ≤ 2)
        have h0 := ml2 hps_len (show 20 * W + 1 ≤ 21 * W by omega); rw [show W * (21 * W) = 21 * W ^ 2 by ring] at h0;
          exact lT (plL (show ps.length * (20 * W + 1) + 20 * W + 3 ≤ 45 * W ^ 2 by omega) 2)
          (by rw [show (45 * W ^ 2) ^ 2 = 2025 * W ^ 4 by ring])
      have hB : 14000000000000 * W ^ 7 + 1 ≤ 15000000000000 * W ^ 7 := by have := oP 7 W hW; omega
      have hM1 : M * (2 * (20 * W) + 4) ≤ 44 * W ^ 11 := by
        have h0 := ml2 (show M ≤ W by omega) (show 2 * (20 * W) + 4 ≤ 44 * W by omega); rw [show W * (44 * W) = 44 * W ^
          2 by ring] at h0; exact lT h0 (mlL 44 (plR hW (by decide : 2 ≤ 11)))
      have hL1 : c₀.length * (10 ^ 25 * W ^ 8) ≤ 10 ^ 25 * W ^ 11 := by
        have h0 := mlR (10 ^ 25 * W ^ 8) (show c₀.length ≤ W by omega); rw [show W * (10 ^ 25 * W ^ 8) = 10 ^ 25 * W ^ 9
          by ring] at h0; exact lT h0 (mlL (10 ^ 25) (plR hW (by decide : 9 ≤ 11)))
      have hE0 := ml2 (mlL 401 hS) hB; rw [show 401 * (2025 * W ^ 4) * (15000000000000 * W ^ 7) = (401 * 2025 *
        15000000000000) * W ^ 11 by ring] at hE0; have hsum : 10 ^ 25 + 401 * 2025 * 15000000000000 + 44 ≤ 10 ^ 26 :=
        (by omega); have htop := mlR (W ^ 11) hsum; dsimp only [W] at *; omega
  | resolve v τ iL iR c =>
    dsimp only [IRStep.clause] at hsEl ⊢; dsimp only [IRStep.isValid] at hsv; simp only [and_eq_true, decide_eq_true_eq]
      at hsv; obtain ⟨⟨⟨_, _⟩, _⟩, hrest⟩ := hsv; let prevF := prevC.filterMap id; change (match prevF[iL]?, prevF[iR]?
      with | some cL, some cR => _ | _, _ => false) = true at hrest
    cases hL : prevF[iL]? with
    | none => rw [hL] at hrest; cases hrest
    | some cL => cases hR : prevF[iR]? with
      | none => rw [hL, hR] at hrest; cases hrest
      | some cR =>
        rw [hL, hR] at hrest; simp only [and_eq_true, decide_eq_true_eq] at hrest; obtain ⟨⟨_, _⟩, hceq⟩ := hrest
        have hcL_mem : some cL ∈ prevC := by
          obtain ⟨x, hx, hid⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hL)
          dsimp only [id] at hid; rw [hid] at hx; exact hx
        have hcR_mem : some cR ∈ prevC := by
          obtain ⟨x, hx, hid⟩ := List.mem_filterMap.mp (List.mem_of_getElem? hR)
          dsimp only [id] at hid; rw [hid] at hx; exact hx
        obtain ⟨hcLM, _⟩ := hInv.2 cL hcL_mem; obtain ⟨hcRM, _⟩ := hInv.2 cR hcR_mem; obtain ⟨idxL, hiL_lt, hiL_eq,
          hiL_max⟩ := hmap (some cL) hcL_mem; obtain ⟨idxR, hiR_lt, hiR_eq, hiR_max⟩ := hmap (some cR) hcR_mem; have
          hceq2 := fun l hl => of_decide_eq_true (List.all_eq_true.mp (and_eq_true_iff.mp hceq).2 l hl)
        have hsp := eRWS (p2d Φ) defs base M (base + irIdx pairs (v, τ)) hhM prevP (irQC base pairs cL) (irQC base
          pairs cR) (irQC base pairs c) idxL idxR hiL_lt hiL_eq hiL_max hiR_lt hiR_eq hiR_max (hcl_max hsEl.2)
          (by simp [irQC]; exact hcLM) (by simp [irQC]; exact hcRM) (by simp [irQC]; exact hsEl.1) (fun ql hql => by
            obtain ⟨l, hl, rfl⟩ := mem_map.mp hql; by_cases he : l = ⟨v, true, τ⟩; { left; subst he; rfl }
            · right; exact mem_map.mpr ⟨l, hceq2 l (mL _ (mem_filter.mpr ⟨hl, bne_iff_ne.mpr he⟩)), rfl⟩)
          (fun ql hql => by
            obtain ⟨l, hl, rfl⟩ := mem_map.mp hql; by_cases he : l = ⟨v, false, τ⟩; { left; subst he; rfl }
            · right; exact mem_map.mpr ⟨l, hceq2 l (mR _ (mem_filter.mpr ⟨hl, bne_iff_ne.mpr he⟩)), rfl⟩)
        refine ⟨_, hsp.1, hsp.2.1, hsp.2.2.1, ⟨prevP.length + _ - 1,
          (by rw [irLen]; exact Nat.sub_lt (Nat.add_pos_right _ hsp.1) Nat.one_pos), hsp.2.2.1, hcl_max hsEl.2⟩,
          hsp.2.2.2.1, lT hsp.2.2.2.2 (lT (mlL 400000000000000 (plR hW (by decide : 6 ≤ 11))) (mlR _ (by omega)))⟩
/-- **Polynomial Simulation (`IR-calc ≤_p IndExtFrege + ∀-red`, `Chew–Peitl '25`):**
Every `IR-calc` refutation `π` of a closed `PCNF` `Φ` translates into an `IndExtFrege + ∀-red`
refutation on `pcnfToDQBF Φ` via partial-assignment conditioned extensions
`(⋀_{(u,b) ∈ τ} (u = b)) → (z_{x,τ} ↔ x)` with polynomial symbol size. -/
theorem irCalc_p_simulated_by_indExtFrege {Φ : PCNF} (π : IRCalcProof Φ) :
    ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤ 10 ^ 30 * (irCalcSymSize π) ^ 12 := by
  set M := irCalcSymSize π; set W := M + 1; have hW : 1 ≤ W := (by omega); set base := dVB (p2d Φ); set pairs :=
    p40 π.steps; set defs := irDefs pairs; set hyps := ieH base defs ++ dmP (p2d Φ); have hsteps_wf :=
    p12 π.steps [] π.valid
  have hp_wf : ∀ p ∈ pairs, isExistVar Φ.qprefix p.1 = true ∧ p.2 = canonAnnot Φ.qprefix p.1 p.2 := fun p hp => by
    obtain ⟨s, hs, hl⟩ := List.mem_flatMap.mp hp; obtain ⟨l, hlc, rfl⟩ := mem_map.mp hl; have h1 := List.all_eq_true.mp
      (hsteps_wf s hs) l hlc; simp only [and_eq_true, decide_eq_true_eq] at h1; exact h1
  have hExt := p26 hp_wf base (le_refl base); have hhM := indExtHyps_and_matrix_maxVarSucc_le (p2d Φ) (le_refl base)
    defs hExt; have hpM : Φ.qprefix.length ≤ M := (by dsimp only [M, irCalcSymSize]; omega)
  have hmM : ∀ raw ∈ Φ.matrix, raw.length ≤ M := fun raw hraw => by
    have := mSum (fun c : QClause => c.length + 1) hraw; dsimp only [M, irCalcSymSize]; omega
  have hsL : π.steps.length ≤ M :=
    (by have := lSum (fun s : IRStep => s.clause.length) π.steps; dsimp only [M, irCalcSymSize]; omega)
  have hpairs_len : pairs.length ≤ M := by
    have h1 : ∀ ss : List IRStep, (p40 ss).length ≤ (ss.map fun s => s.clause.length + 1).sum := fun ss => by
      induction ss with | nil => simp [p40] | cons s ss ih =>
        simp only [p40, List.flatMap_cons, length_append, length_map, map_cons, sum_cons] at ih ⊢; omega
    have := h1 π.steps; dsimp only [M, pairs, irCalcSymSize]; omega
  obtain ⟨bTop, hTopPos, hTopChk, hTopLast, hTopSz⟩ := eTBS (p2d Φ) base (le_refl base) defs hhM
  obtain ⟨out, hOutChk, hOutLast, _, hOutSz⟩ := onTape_compileFold (hyps := hyps) (Φ := p2d Φ) (base := base) (defs :=
    defs) (fun s : IRStep => some s.clause) (fun c : Option IRClause => c.elim top fun d => qcp (irQC base pairs d))
    (fun prev ss => irStepsValid Φ (prev.filterMap id) ss)
    (fun prev s ss hv => (by simp only [List.filterMap_append, id]; exact (and_eq_true_iff.mp hv).2))
    (fun prev => none ∈ prev ∧ ∀ c, some c ∈ prev → c.length ≤ M ∧ ∀ l ∈ c, (l.var, l.annot) ∈ pairs)
    (fun s => s.clause.length ≤ M ∧ ∀ l ∈ s.clause, (l.var, l.annot) ∈ pairs) (10 ^ 26 * W ^ 11)
    (fun prevC prevP s ss hInv hsEl hv hmap => irStep1 hp_wf hpM hmM hhM prevC prevP s ss hInv hsEl hv hmap) π.steps
    [none] (ieR [] bTop) ⟨m0, fun _ hm => by cases mem_singleton.mp hm⟩ (fun s hs => ⟨by
      have := mSum (fun t : IRStep => t.clause.length + 1) hs; dsimp only [M, irCalcSymSize]; omega,
      fun l hl => List.mem_flatMap.mpr ⟨s, hs, mem_map.mpr ⟨l, hl, rfl⟩⟩⟩)
    π.valid (fun c hc => (mem_singleton.mp hc) ▸ ⟨bTop.length - 1,
      by rw [irLen, length_nil, Nat.zero_add]; omega, hTopLast,
      by simp [top, maxVarSucc]⟩)
  obtain ⟨hOutPos, hOutBot⟩ := hOutLast π.nonempty; have hbot_eq : (some (π.steps.getLast π.nonempty).clause).elim top
    (fun d => qcp (irQC base pairs d)) = bot := (by rw [π.concludes_empty]; rfl); rw [hbot_eq] at hOutBot; have hall_chk
    : indExtStepsValid (p2d Φ) base defs [] (bTop ++ out) = true :=
    (by rw [indExtStepsValid, icApp, hTopChk, Bool.true_and]; exact hOutChk)
  have hbot_on : OT base defs (ieR [] (bTop ++ out)) bot := by
    rw [irApp]; refine ⟨(ieR [] bTop).length + out.length - 1, by simp only [irLen]; omega, hOutBot,
      by simp [maxVarSucc]⟩
  obtain ⟨π', hπ'_sz⟩ := exBot (le_refl base) hExt hall_chk hbot_on (le_refl _); refine ⟨π', lT hπ'_sz ?_⟩; have
    hhyps_sz := p2 Φ pairs (fun p hp => (hp_wf p hp).2) base; have hM1 : 1 ≤ M :=
    (by dsimp only [M, irCalcSymSize]; omega)
  have hW11 : W ^ 11 ≤ 2048 * M ^ 11 := by
    exact lT (plL (by dsimp only [W]; omega) 11) (le_of_eq (by ring : (2 * M) ^ 11 = 2048 * M ^ 11))
  have hM2 : M ^ 2 ≤ M ^ 12 := plR hM1 (by decide : 2 ≤ 12); have hM12 : 1 ≤ M ^ 12 := oP 12 M hM1
  have hh_le : lFS (ieH base defs) ≤ 26 * M ^ 2 := by
    have h1 := ml2 hpairs_len (show 6 * Φ.qprefix.length + 20 ≤ 26 * M by omega)
    rw [show M * (26 * M) = 26 * M ^ 2 by ring] at h1; dsimp only [defs]; omega
  have ho_le : ieS out ≤ 2048 * 10 ^ 26 * M ^ 12 := lT (hOutSz) (lT (ml2 hsL (mlL _ hW11)) (le_of_eq
    (by ring : M * (10 ^ 26 * (2048 * M ^ 11)) = 2048 * 10 ^ 26 * M ^ 12)))
  rw [indExtStepsSize_append]; have hsum : 26 + 100000 + 2048 * 10 ^ 26 + 1 ≤ 10 ^ 30 := by omega
  have htop := mlR (M ^ 12) hsum; dsimp only [defs] at hh_le ⊢; omega
/-! ## Section 4: `ExtQRAT` & `QRAT` -> `IndExtFrege + ∀-red` (`Chew–Peitl '25`) -/
private def p39 (H : List (QClause × List QClause)) : Nat :=
  (H.map fun p => p.1.length + (p.2.map (·.length + 1)).sum + 1).sum
private def qSS : QRATStep → Nat
  | .atAdd C hs => C.length + (hs.map (·.length + 1)).sum + 1
  | .qratAdd C _ H | .qratElim C _ H | .qratUniv C _ H => C.length + p39 H + 1
  | .univRed C _ | .delete C => C.length + 1
/-- Total symbol complexity of an `ExtQRATProof` together with its underlying `PCNF`. -/
def extQRATSymSize {Φ : PCNF} (π : ExtQRATProof Φ) : Nat :=
  (π.steps.map qSS).sum + (Φ.matrix.map (·.length + 1)).sum + π.extPrefix.length + pcnfVarBound Φ + 1
/-- Total symbol complexity of a `QRATProof` together with its underlying `PCNF`. -/
def qratSymSize {Φ : PCNF} (π : QRATProof Φ) : Nat :=
  (π.steps.map qSS).sum + (Φ.matrix.map (·.length + 1)).sum + Φ.qprefix.length + pcnfVarBound Φ + 1
private def p43 (c : QClause) : Nat := c.foldr (fun l a => max (l.var + 1) a) 0
private def p41 (cs : List QClause) : Nat := cs.foldr (fun c a => max (p43 c) a) 0
private def qSMV : QRATStep → Nat
  | .atAdd C hs => max (p43 C) (p41 hs)
  | .qratAdd C l H | .qratElim C l H | .qratUniv C l H =>
    max (max (p43 C) (l.var + 1)) (H.foldr (fun p a => max (max (p43 p.1) (p41 p.2)) a) 0)
  | .univRed C l => max (p43 C) (l.var + 1) | .delete C => p43 C
private def qratBase (Φ : PCNF) (P : Prefix) (steps : List QRATStep) : Nat := max (dVB (p2d Φ)) (max (P.foldr (fun p a
  => max (p.2 + 1) a) 0) (steps.foldr (fun s a => max (qSMV s) a) 0))
private theorem p31 {c : QClause} {l : QLit} (hl : l ∈ c) : l.var < p43 c := by
  induction c with | nil => cases hl | cons a as ih =>
    rcases mem_cons.mp hl with rfl | h'
    { exact ltLe (Nat.lt_succ_self _) (le_max_left _ _) }; { exact ltLe (ih h') (le_max_right _ _) }
private theorem p33 (Φ : PCNF) (P : Prefix) {steps : List QRATStep} {s : QRATStep} (hs : s ∈ steps) :
    qSMV s ≤ qratBase Φ P steps := by
  suffices h : qSMV s ≤ steps.foldr (fun t a => max (qSMV t) a) 0 from lT h (lT (le_max_right _ _) (le_max_right _ _))
  induction steps with | nil => cases hs | cons a as ih =>
    rcases mem_cons.mp hs with rfl | h'; { exact le_max_left _ _ }; { exact lT (ih h') (le_max_right _ _) }
private theorem qUExt : ∀ {Q P : Prefix},
    isExistPrefixExt Q P = true → (prefixVars P).Nodup → ∀ u, quantOf P u = some .univ ↔ quantOf Q u = some .univ := by
  intro Q P; induction P generalizing Q with
  | nil => intro heX _ u; cases Q with | nil => rfl | cons _ _ => cases heX
  | cons q P ih =>
    intro heX hN u; rcases q with ⟨qk, w⟩; obtain ⟨hwn, hN'⟩ := List.nodup_cons.mp hN; cases Q with
    | nil => cases qk with
        | univ => cases heX
        | exist =>
          have h1 := ih heX hN' u; by_cases huw : u = w
          { subst huw; simp [quantOf] }; { simp only [quantOf, huw, ↓reduceIte]; exact h1 }
    | cons p Q =>
      dsimp only [isExistPrefixExt] at heX; by_cases hpq : (p == (qk, w)) = true
      · simp only [hpq, ↓reduceIte] at heX; obtain rfl := beq_iff_eq.mp hpq
        have h1 := ih heX hN' u; by_cases huw : u = w
        { subst huw; simp [quantOf] }; { simp only [quantOf, huw, ↓reduceIte]; exact h1 }
      · simp only [hpq, false_eq_true, ↓reduceIte] at heX; cases qk with
        | univ => cases heX
        | exist =>
          have h1 := ih heX hN' u; by_cases huw : u = w
          · subst huw; have hsub := isExistPrefixExt_sublist heX
            have hnu : u ∉ prefixVars (p :: Q) := fun hm =>
              let ⟨x, hx1, hx2⟩ := mem_map.mp hm; hwn (mem_map.mpr ⟨x, hsub.subset hx1, hx2⟩)
            have hnq : quantOf (p :: Q) u = none := by
              cases hq : quantOf (p :: Q) u with
              | none => rfl | some q0 => exact absurd (mem_map.mpr ⟨(q0, u), mQO hq, rfl⟩) hnu
            rw [quantOf]; simp [hnq]
          · simp only [quantOf, huw, ↓reduceIte]; exact h1
private theorem lvExt : ∀ {Q P : Prefix}, isExistPrefixExt Q P = true → (prefixVars P).Nodup →
    ∀ {u y}, quantOf Q u = some .univ → quantOf Q y = some .exist → levelOf Q u < levelOf Q y →
      quantOf P y = some .exist ∧ levelOf P u < levelOf P y := by
  intro Q P; induction P generalizing Q with
  | nil => intro heX _ _ _ hu; cases Q with | nil => cases hu | cons _ _ => cases heX
  | cons q P ih =>
    intro heX hN u y hu hy hlt; rcases q with ⟨qk, w⟩; obtain ⟨hwn, hN'⟩ := List.nodup_cons.mp hN; cases Q with
    | nil => cases hu
    | cons p Q =>
      dsimp only [isExistPrefixExt] at heX; by_cases hpq : (p == (qk, w)) = true
      · simp only [hpq, ↓reduceIte] at heX; obtain rfl := beq_iff_eq.mp hpq; by_cases huw : u = w
        · subst huw; simp only [quantOf, ↓reduceIte, Option.some.injEq] at hu; subst hu
          have hyw : y ≠ u := fun he => by subst he; simp [quantOf] at hy
          have hmemP : (.exist, y) ∈ P := (isExistPrefixExt_sublist heX).subset (mQO
            (by simpa [quantOf, hyw] using hy)); exact ⟨by simp [quantOf, hyw, qOM hN' hmemP], by simp [levelOf, hyw]⟩
        · have hyw : y ≠ w := fun he => by subst he; simp [levelOf, huw] at hlt
          simp only [quantOf, huw, hyw, ↓reduceIte] at hu hy ⊢; simp only [levelOf, huw, hyw, ↓reduceIte] at hlt ⊢;
            obtain ⟨h1, h2⟩ := ih heX hN' hu hy (by omega); exact ⟨h1, by omega⟩
      · simp only [hpq, false_eq_true, ↓reduceIte] at heX; cases qk with
        | univ => cases heX
        | exist =>
          have hsub := isExistPrefixExt_sublist heX
          have hnu : u ≠ w := fun he => hwn (he ▸ mem_map.mpr ⟨(.univ, u), hsub.subset (mQO hu), rfl⟩)
          have hny : y ≠ w := fun he => hwn (he ▸ mem_map.mpr ⟨(.exist, y), hsub.subset (mQO hy), rfl⟩)
          obtain ⟨h1, h2⟩ := ih heX hN' hu hy hlt
          exact ⟨by simp [quantOf, hny, h1], by simp [levelOf, hnu, hny]; omega⟩
private def inEx (P : Prefix) (u : Nat) : List Nat :=
  P.filterMap fun (q, y) => if q == .exist && decide (levelOf P u < levelOf P y) then some y else none
private theorem mInEx {P : Prefix} (hN : (prefixVars P).Nodup) {u y : Nat} :
    y ∈ inEx P u ↔ quantOf P y = some .exist ∧ levelOf P u < levelOf P y := by
  dsimp only [inEx]; rw [mem_filterMap]; constructor
  · rintro ⟨⟨q, w⟩, hm, hf⟩; dsimp only at hf; by_cases hc : (q == .exist && decide (levelOf P u < levelOf P w)) = true
    · simp only [hc, ↓reduceIte, Option.some.injEq] at hf; subst hf; obtain ⟨hq, hlt⟩ := and_eq_true_iff.mp hc; obtain
        rfl : q = .exist := beq_iff_eq.mp hq; exact ⟨qOM hN hm, of_decide_eq_true hlt⟩
    · simp only [hc, false_eq_true, ↓reduceIte] at hf; cases hf
  · rintro ⟨hq, hlt⟩; exact ⟨(.exist, y), mQO hq, by simp [decide_eq_true hlt]⟩
private def natIdx? : List Nat → Nat → Option Nat
  | [], _ => none | x :: xs, v => if x == v then some 0 else (natIdx? xs v).map (· + 1)
private theorem natIdx?_some_iff : ∀ {xs : List Nat} {v j : Nat},
    natIdx? xs v = some j → ∃ hj : j < xs.length, xs[j]'hj = v
  | [], _, _, h => by cases h
  | x :: xs, v, j, h => by
      dsimp only [natIdx?] at h; by_cases hxv : x = v
      · subst hxv; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨Nat.zero_lt_succ _, rfl⟩
      · simp only [beq_false_of_ne hxv, false_eq_true, ↓reduceIte] at h; cases hi : natIdx? xs v with
        | none => rw [hi] at h; cases h
        | some j' => rw [hi] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                     obtain ⟨hj', he⟩ := natIdx?_some_iff hi; exact ⟨Nat.succ_lt_succ hj', he⟩
private theorem natIdx?_isSome_of_mem : ∀ {xs : List Nat} {v : Nat}, v ∈ xs → ∃ j, natIdx? xs v = some j
  | [], _, h => by cases h
  | x :: xs, v, h => by
      dsimp only [natIdx?]; by_cases hxv : x = v; { subst hxv; exact ⟨0, by simp⟩ }
      · simp only [beq_false_of_ne hxv, false_eq_true, ↓reduceIte]; obtain ⟨j, hj⟩ := natIdx?_isSome_of_mem
          ((mem_cons.mp h).resolve_left fun he => hxv he.symm); exact ⟨j + 1, by simp [hj]⟩
private theorem natIdx?_none_of_not_mem : ∀ {xs : List Nat} {v : Nat}, v ∉ xs → natIdx? xs v = none
  | [], _, _ => rfl
  | x :: xs, v, h => by
      have hne : x ≠ v := fun he => h (he ▸ m0)
      simp [natIdx?, beq_false_of_ne hne, natIdx?_none_of_not_mem fun hm => h (List.mem_cons_of_mem _ hm)]
private theorem p15 {Φ : DQBF} {base : Nat} {defs : List IED} {d : IED} {u : Nat} (hu : u ∈ ieD Φ base (defs ++ [d])
  (base + defs.length)) : (∃ v, d.body.occursIn v = true ∧ u ∈ ieD Φ base defs v) ∧ u ∉ d.conds.map Prod.fst := by
  have hnb : ¬(base + defs.length < base) := (by omega); have hlen1 : (buildIndExtDeps Φ base defs []).length =
    defs.length := (by rw [bDepLen]; simp); have hlen2 : base + defs.length - base < (buildIndExtDeps Φ base (defs ++
    [d]) []).length := (by rw [bDepLen]; simp); dsimp only [indExtDeps, lookupIndExtDeps] at hu; simp only [hnb,
    ↓reduceIte, hlen2] at hu; rw [bDepApp, Nat.add_sub_cancel_left] at hu; dsimp only [buildIndExtDeps] at hu; rw
    [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some] at hu
  have hsub : ∀ xs : List Nat, ∀ w ∈ dedupNats xs, w ∈ xs := by
    intro xs; induction xs with | nil => intro _ hm; cases hm | cons a as ih =>
      intro w hm; dsimp only [dedupNats] at hm; split at hm
      { exact mC _ (ih w hm) }; { exact (mem_cons.mp hm).elim (· ▸ m0) fun h => mC _ (ih w h) }
  obtain ⟨hraw, hnin⟩ := mem_filter.mp (hsub _ u hu); obtain ⟨v, hv_m, huv⟩ := List.mem_flatMap.mp hraw; exact ⟨⟨v,
    (PForm.mem_varsList_iff d.body v).mp hv_m, huv⟩, by simpa using hnin⟩
private def QDI (Φ : PCNF) (P : Prefix) (base : Nat) (defs : List IED) (vm : Nat → Nat) : Prop := (∀ v, quantOf P
  v ≠ some .exist → vm v = v) ∧ (∀ v, v < base → vm v < base + defs.length) ∧ (∀ v, v < base → ∀ u, u ∈ (p2d Φ).univVars
  → u ∈ ieD (p2d Φ) base defs (vm v) → (quantOf P v = some .exist ∧ levelOf P u < levelOf P v) ∨ v = u)
private theorem qDIM {Φ : PCNF} {P : Prefix} {base : Nat} {d₁ d₂ : List IED} {vm : Nat → Nat}
    (h : QDI Φ P base d₁ vm) : QDI Φ P base (d₁ ++ d₂) vm :=
  ⟨h.1, fun v hv => by rw [length_append]; have := h.2.1 v hv; omega, fun v hv u hu hin => by
    rw [depAppL (pcnfToDQBF Φ) base d₁ d₂ (h.2.1 v hv)] at hin; exact h.2.2 v hv u hu hin⟩
private def qNC (F : List QClause) (l : QLit) : List QClause := F.filter fun D => decide (qlitNeg l ∈ D)
private def qKL (P : Prefix) (vm : Nat → Nat) (F : List QClause) (l : QLit) : List PForm :=
  (qNC F l).map fun D => qcp ((oPt P l.var D).map (qlm vm))
private def qKF (P : Prefix) (vm : Nat → Nat) (F : List QClause) (l : QLit) : PForm := irConj (qKL P vm F l)
private theorem bConjI {Γ : List PForm} (xs : List PForm) (M B : Nat) (hM1 : 1 ≤ M) (hB1 : 1 ≤ B) (hxsM : ∀ x ∈ xs,
  x.formSize ≤ M) (hxs : ∀ x ∈ xs, BD Γ B x) : BD Γ (1000 * (xs.length + 1) ^ 3 * (M + 1) ^ 2 * B) (irConj xs) := by
  choose f hf using hxs; exact ⟨irConjIntro Γ xs f, irConjIntro_treeSize_le Γ xs f M B hB1 hM1 hxsM hf⟩
private theorem bConjE {Γ : List PForm} {xs : List PForm} {x : PForm} {B M : Nat} (h : BD Γ B (irConj xs)) (hx : x ∈ xs)
  (hM1 : 1 ≤ M) (hxsM : ∀ y ∈ xs, y.formSize ≤ M) : BD Γ (6000000 * (xs.length + 1) ^ 2 * (M + 1) ^ 3 * (B + 1)) x :=
  ⟨irConjElim h.choose hx, lT (irConjElim_treeSize_le h.choose hx M hM1 hxsM) (mlL _ (by have := h.choose_spec; omega))⟩
private theorem qlmNeg (vm : Nat → Nat) (l : QLit) : qlm vm (qlitNeg l) = qlitNeg (qlm vm l) := rfl
private theorem isTautM (vm : Nat → Nat) {c : QClause} (h : isTautology c = true) :
    isTautology (c.map (qlm vm)) = true :=
  let ⟨l, hl, hnl⟩ := List.any_eq_true.mp h
  List.any_eq_true.mpr ⟨qlm vm l, mM hl,
    decide_eq_true (mem_map.mpr ⟨qlitNeg l, of_decide_eq_true hnl, rfl⟩)⟩
private theorem mNegI (c : QClause) : (c.map qlitNeg).map qlitNeg = c := by
  induction c with | nil => rfl | cons l ls ih => simp only [map_cons, ih]; cases l; simp [qlitNeg]
private theorem occQCM {c : QClause} {l : QLit} (hl : l ∈ c) : (qcp c).occursIn l.var = true := by
  induction c with | nil => cases hl | cons a as ih =>
    rcases mem_cons.mp hl with rfl | hm
    · cases hs : l.sign <;> simp [qClauseToPForm, qLitToPForm, hs, PForm.or, PForm.neg, PForm.occursIn]
    · simp [qClauseToPForm, PForm.or, PForm.occursIn, ih hm]
private theorem otWQ {Φ : DQBF} {base M : Nat} {defs : List IED} (hhM : ∀ h ∈ ieH base defs ++ dmP Φ,
  h.maxVarSucc ≤ base + defs.length) (prev : List PForm) (c₁ c₂ : QClause) (h1M : c₁.length ≤ M) (h2M : c₂.length ≤ M)
  (h1_on : OT base defs prev (qcp c₁)) (h2_max : (qcp c₂).maxVarSucc ≤ base + defs.length) (hsub : ∀ l ∈ c₁, l ∈ c₂) :
    let hyps := ieH base defs ++ dmP Φ
    ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ OT base defs (ieR prev blk) (qcp c₂) ∧ (∀ k <
      prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ 10 ^ 15 * (M + 1) ^ 6 := by
  let hyps := ieH base defs ++ dmP Φ; set W := M + 1; have hW : 1 ≤ W := by omega
  let dW := fDeriv_qClause_weaken ([qClauseToPForm c₁] ++ hyps) (.hyp _ _ m0) hsub
  have hdW_sz : dW.treeSize ≤ 200000 * W ^ 4 := by
    have h0 := fDeriv_qClause_weaken_treeSize_le ([qClauseToPForm c₁] ++ hyps) (.hyp _ _ m0) hsub
    have h1 : (qcp c₁).formSize ≤ 6 * W := by have := fsQC c₁; dsimp only [W]; omega
    have hW1 : W ≤ W ^ 2 := by simpa [pow_one] using plR hW (by decide : 1 ≤ 2)
    have hle := ml2 (mlL 15000 (plL (show c₂.length + 1 ≤ W by omega) 2)) (Nat.add_le_add h1 (mlL 7 (plL (show c₁.length
      + 1 ≤ W by omega) 2))); have h6 : 15000 * W ^ 2 * (6 * W + 7 * W ^ 2) ≤ 195000 * W ^ 4 :=
      (by rw [show 195000 * W ^ 4 = 15000 * W ^ 2 * (13 * W ^ 2) by ring]; exact mlL _ (by omega)); dsimp only [dW];
      exact lT h0 (lT hle (lT h6 (mlR _ (by omega))))
  obtain ⟨blk, _, hck, _, hon, hpres, hsz⟩ := onTape_emitList (D := Φ) hhM prev [qClauseToPForm c₁] (fun _ hm =>
    (mem_singleton.mp hm) ▸ h1_on) (qcp c₂) h2_max dW (6 * W) (200000 * W ^ 4) (fun _ hm => (mem_singleton.mp hm) ▸
    by have := fsQC c₁; dsimp only [W]; omega) (by have := fsQC c₂; dsimp only [W]; omega) hdW_sz; exact ⟨blk, hck,
    hon, hpres, lT hsz (eSz (cS := 16) (cB := 200000) (k := 4) hW (by simp; omega) (le_refl _) (by omega)
    (by omega))⟩
private theorem otRR {Φ : DQBF} {base M : Nat} {defs : List IED} (hhM : ∀ h ∈ ieH base defs ++ dmP Φ, h.maxVarSucc ≤
  base + defs.length) (prev : List PForm) (l : QLit) (c : QClause) (hM : c.length + 1 ≤ M) (hpos : OT base defs prev
  (qcp (l :: c))) (hneg : OT base defs prev (qcp (qlitNeg l :: c))) (hc_max : (qcp c).maxVarSucc ≤ base + defs.length) :
    let hyps := ieH base defs ++ dmP Φ
    ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ OT base defs (ieR prev blk) (qcp c) ∧ (∀ k <
      prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ 400000000000000 * (M + 1) ^ 6 := by
  obtain ⟨iP, hiP_lt, hiP_eq, hiP_max⟩ := hpos; obtain ⟨iN, hiN_lt, hiN_eq, hiN_max⟩ := hneg; cases hls : l.sign with
  | true =>
    have hsp := eRWS Φ defs base M l.var hhM prev (l :: c) (qlitNeg l :: c) c iP iN hiP_lt hiP_eq hiP_max hiN_lt
      hiN_eq hiN_max hc_max (by simp; omega) (by simp; omega) (by omega) (fun q hq => (mem_cons.mp hq).elim (fun h =>
      Or.inl (by rw [h]; cases l; simp_all)) Or.inr) (fun q hq => (mem_cons.mp hq).elim (fun h => Or.inl
      (by rw [h]; cases l; simp_all [qlitNeg])) Or.inr); exact ⟨_, hsp.2.1, ⟨prev.length + _ - 1,
      by rw [irLen]; exact Nat.sub_lt (Nat.add_pos_right _ hsp.1) Nat.one_pos, hsp.2.2.1, hc_max⟩, hsp.2.2.2.1,
      hsp.2.2.2.2⟩
  | false =>
    have hsp := eRWS Φ defs base M l.var hhM prev (qlitNeg l :: c) (l :: c) c iN iP hiN_lt hiN_eq hiN_max hiP_lt
      hiP_eq hiP_max hc_max (by simp; omega) (by simp; omega) (by omega) (fun q hq => (mem_cons.mp hq).elim (fun h =>
      Or.inl (by rw [h]; cases l; simp_all [qlitNeg])) Or.inr) (fun q hq => (mem_cons.mp hq).elim (fun h => Or.inl
      (by rw [h]; cases l; simp_all)) Or.inr); exact ⟨_, hsp.2.1, ⟨prev.length + _ - 1,
      by rw [irLen]; exact Nat.sub_lt (Nat.add_pos_right _ hsp.1) Nat.one_pos, hsp.2.2.1, hc_max⟩, hsp.2.2.2.1,
      hsp.2.2.2.2⟩
private theorem otRC {Φ : DQBF} {base : Nat} {defs : List IED} {vm : Nat → Nat} {F : List QClause} {M : Nat}
  (hhM : ∀ h ∈ ieH base defs ++ dmP Φ, h.maxVarSucc ≤ base + defs.length) (hFl : ∀ D ∈ F, D.length ≤ M) (hFm
  : ∀ D ∈ F, (qcp (D.map (qlm vm))).maxVarSucc ≤ base + defs.length) : ∀ (hs : List QClause) (A : List QLit) (prev :
  List PForm), A.length + hs.length ≤ M → (∀ l ∈ A, vm l.var < base + defs.length) → (∀ D ∈ F, OT base defs prev (qcp
  (D.map (qlm vm)))) → rupCheck F A hs = true →
      let hyps := ieH base defs ++ dmP Φ
      ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ OT base defs (ieR prev blk) (qcp ((A.map
        qlitNeg).map (qlm vm))) ∧ (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ hs.length
        * (10 ^ 16 * (M + 1) ^ 6) := by
  intro hs; induction hs with
  | nil => intro A prev _ _ _ hr; cases hr
  | cons D hs ih =>
    intro A prev hAM hA_lt hFo hr; set W := M + 1; dsimp only [rupCheck] at hr; obtain ⟨hDF_b, hrest⟩ :=
      and_eq_true_iff.mp hr; have hDF := of_decide_eq_true hDF_b; have hD_on := hFo D hDF; have hD_len := hFl D
      hDF; have hD_max := hFm D hDF
    have hA_max : (qcp ((A.map qlitNeg).map (qlm vm))).maxVarSucc ≤ base + defs.length := mvQC fun q hq => by
        obtain ⟨l1, hl1, rfl⟩ := mem_map.mp hq; obtain ⟨l0, hl0, rfl⟩ := mem_map.mp hl1; exact hA_lt l0 hl0
    cases hfilt : D.filter (fun k => !litFalsified A k) with
    | nil =>
      have hsub : ∀ l ∈ D.map (qlm vm), l ∈ (A.map qlitNeg).map (qlm vm) := fun q hq => by
        obtain ⟨l, hl, rfl⟩ := mem_map.mp hq; have hfal : qlitNeg l ∈ A := by
          by_contra hnin; have hm : l ∈ D.filter (fun k => !litFalsified A k) :=
            mem_filter.mpr ⟨hl, by simp [litFalsified, hnin]⟩; rw [hfilt] at hm; cases hm
        exact mem_map.mpr ⟨l, mem_map.mpr ⟨qlitNeg l, hfal, by cases l; simp [qlitNeg]⟩, rfl⟩
      obtain ⟨blk, hck, hon, hpres, hsz⟩ := otWQ hhM prev (D.map (qlm vm)) ((A.map qlitNeg).map (qlm vm))
        (by simp; exact hD_len) (by simp; omega) hD_on hA_max hsub; refine ⟨blk, hck, hon, hpres, ?_⟩; have h15 : 10 ^
        15 * W ^ 6 ≤ 10 ^ 16 * W ^ 6 := mlR _ (by omega); simp only [length_cons, succ_mul]; dsimp only [W] at *; omega
    | cons k ks =>
      rw [hfilt] at hrest; obtain ⟨hall, hr'⟩ := and_eq_true_iff.mp hrest; have hkD : k ∈ D := (mem_filter.mp (hfilt ▸
        m0)).1; have hk_lt : vm k.var < base + defs.length := ltLe (PForm.lt_maxVarSucc_of_occursIn (occQCM (l := qlm vm
        k) (mM hkD))) hD_max; obtain ⟨b1, hc1, hon1, hp1, hz1⟩ := ih (k :: A) prev (by simp at hAM ⊢; omega) (fun l hl
        => (mem_cons.mp hl).elim (· ▸ hk_lt) (hA_lt l)) hFo hr'; let pv1 := ieR prev b1
      have hsub : ∀ l ∈ D.map (qlm vm), l ∈ qlm vm k :: (A.map qlitNeg).map (qlm vm) := fun q hq => by
        obtain ⟨l, hl, rfl⟩ := mem_map.mp hq; by_cases hfal : qlitNeg l ∈ A
        · exact mC _ (mem_map.mpr ⟨l, mem_map.mpr ⟨qlitNeg l, hfal, by cases l; simp [qlitNeg]⟩, rfl⟩)
        · have hmf : l ∈ k :: ks := hfilt ▸ mem_filter.mpr ⟨hl, by simp [litFalsified, hfal]⟩
          obtain rfl : l = k := (mem_cons.mp hmf).elim id fun hm => of_decide_eq_true (List.all_eq_true.mp hall l hm)
          exact m0
      have hkA_max : (qcp (qlm vm k :: (A.map qlitNeg).map (qlm vm))).maxVarSucc ≤ base + defs.length := mvQC fun q hq
        => (mem_cons.mp hq).elim (· ▸ hk_lt) fun hm => by
          obtain ⟨l1, hl1, rfl⟩ := mem_map.mp hm; obtain ⟨l0, hl0, rfl⟩ := mem_map.mp hl1; exact hA_lt l0 hl0
      obtain ⟨b2, hc2, hon2, hp2, hz2⟩ := otWQ hhM pv1 (D.map (qlm vm)) (qlm vm k :: (A.map qlitNeg).map (qlm
        vm)) (by simp; exact hD_len) (by simp at hAM ⊢; omega) (otM b1 hp1 hD_on) hkA_max hsub; let prev2 := ieR pv1
        b2; have hon1_2 : OT base defs prev2 (qcp (qlitNeg (qlm vm k) :: (A.map qlitNeg).map (qlm vm))) := otM b2 hp2
        (by simpa [map_cons, qlmNeg] using hon1); obtain ⟨b3, hc3, hon3, hp3, hsz3⟩ := otRR (M := M) hhM prev2
        (qlm vm k) ((A.map qlitNeg).map (qlm vm)) (by simp only [length_map]; simp only [length_cons] at hAM; omega)
        hon2 hon1_2 hA_max
      refine ⟨b1 ++ (b2 ++ b3),
        (by rw [icApp, hc1, Bool.true_and, icApp, hc2]; exact hc3), (by rw [irApp, irApp]; exact hon3),
        fun j hj => (by rw [irApp, irApp, hp3 j (by dsimp only [prev2, pv1]; rw [irLen, irLen]; omega),
          hp2 j (by dsimp only [pv1]; rw [irLen]; omega)]; exact hp1 j hj), ?_⟩
      rw [indExtStepsSize_append, indExtStepsSize_append]; have htop := mlR (W ^ 6) (show 10 ^ 15 + 400000000000000 ≤ 10
        ^ 16 by omega); simp only [length_cons, succ_mul]; dsimp only [W] at *; omega
private theorem otAC {Φ : DQBF} {base : Nat} {defs : List IED} {vm : Nat → Nat} {F : List QClause} {C : QClause}
  {hs : List QClause} {M : Nat} (hhM : ∀ h ∈ ieH base defs ++ dmP Φ, h.maxVarSucc ≤ base + defs.length) (hFl :
  ∀ D ∈ F, D.length ≤ M) (hFm : ∀ D ∈ F, (qcp (D.map (qlm vm))).maxVarSucc ≤ base + defs.length) (hCM : C.length +
  hs.length ≤ M) (hCL : ∀ l ∈ C, vm l.var < base + defs.length) (prev : List PForm) (hFo : ∀ D ∈ F, OT base defs
  prev (qcp (D.map (qlm vm)))) (hat : atCheck F C hs = true) :
    let hyps := ieH base defs ++ dmP Φ
    ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ OT base defs (ieR prev blk) (qcp (C.map (qlm vm))) ∧
      (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ (hs.length + 1) * (10 ^ 16 * (M + 1)
      ^ 6) := by
  let hyps := ieH base defs ++ dmP Φ; set W := M + 1; have hW : 1 ≤ W := by omega
  rcases Bool.or_eq_true_iff.mp hat with ht | hr
  · have ht' := isTautM vm ht
    have hC_max : (qcp (C.map (qlm vm))).maxVarSucc ≤ base + defs.length :=
      mvQC fun q hq => by obtain ⟨l, hl, rfl⟩ := mem_map.mp hq; exact hCL l hl
    let dT := fDeriv_qClause_taut ([] ++ hyps) ht'; have hdT_sz : dT.treeSize ≤ 200000 * W ^ 2 := by
      have h0 := fDeriv_qClause_taut_treeSize_le ([] ++ hyps) ht'; have h2 := mlL 165000 (plL (show (C.map (qlm
        vm)).length + 1 ≤ W by simp; omega) 2); dsimp only [dT]; omega
    obtain ⟨blk, _, hck, _, hon, hpres, hsz⟩ := otE0 (D := Φ) hhM prev _ hC_max dT (200000 * W ^ 2) hdT_sz
    refine ⟨blk, hck, hon, hpres, ?_⟩
    have h3 : 1600 * (200000 * W ^ 2) ≤ 10 ^ 16 * W ^ 6 := by
      calc 1600 * (200000 * W ^ 2) = (1600 * 200000) * W ^ 2 := by ring
        _ ≤ 10 ^ 16 * W ^ 6 := ml2 (by omega) (plR hW (by decide : 2 ≤ 6))
    have h4 : 10 ^ 16 * W ^ 6 ≤ (hs.length + 1) * (10 ^ 16 * W ^ 6) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    dsimp only [W] at *; omega
  · obtain ⟨blk, hck, hon, hpres, hsz⟩ := otRC hhM hFl hFm hs (C.map qlitNeg) prev
      (by simp; exact hCM) (fun l hl => by obtain ⟨l0, hl0, rfl⟩ := mem_map.mp hl; exact hCL l0 hl0) hFo hr
    rw [mNegI] at hon; exact ⟨blk, hck, hon, hpres, lT hsz (mlR _ (Nat.le_succ _))⟩
private theorem biR {Γ : List PForm} (v : Nat) : BD Γ 100000 ((var v).iff (var v)) := by
  have hid : BD Γ 44 ((var v).imp (var v)) := ⟨fDeriv_id Γ (var v),
    by have := fDeriv_id_treeSize_le Γ (var v); simp [formSize] at this ⊢; exact this⟩
  refine bm ?_ (baI hid hid); simp only [formSize]; omega
private theorem bqL {Γ : List PForm} {c : QClause} {l : QLit} {B M : Nat} (hM : c.length ≤ M) (hl : l ∈ c) (hd : BD Γ B
  (qlP l)) : BD Γ (20000 * (M + 1) ^ 2 * (B + 10)) (qcp c) := by
  set W := M + 1; have hnl : BD (nLt c ++ Γ) 5 (qlP l).neg := bm
    (by simp only [formSize_neg]; have := fsQL l; omega) (bh (mL _ (mM hl))); have hbot : BD (nLt c ++ Γ) (5 + B +
    1) bot := bmp hnl (bw (fun _ h => mR _ h) hd); refine bm ?_ (bc (qClauseToPForm_eq_wrapImp c).symm (bMD (nLt c) Γ
    hbot)); have hlfs := listFormSize_negLits_le c; have hnl : (nLt c).length = c.length := length_map _
  have hsq : (lFS (nLt c) + (nLt c).length + 2) ^ 2 ≤ 36 * W ^ 2 :=
    lT (plL (show lFS (nLt c) + (nLt c).length + 2 ≤ 6 * W by
      dsimp only [W]; omega) 2) (by rw [show (6 * W) ^ 2 = 36 * W ^ 2 by ring])
  calc _ ≤ 400 * (36 * W ^ 2) * (B + 10) := ml2 (mlL 400 hsq) (by omega)
    _ ≤ 20000 * W ^ 2 * (B + 10) := by
      rw [show 400 * (36 * W ^ 2) = 14400 * W ^ 2 by ring]; exact mlR _ (mlR _ (by omega))
private theorem bqSR {Γ : List PForm} {A B : QClause} {M B₁ B₂ : Nat} (hAM : A.length ≤ M) (hBM : B.length ≤ M) (hnA :
  BD Γ B₁ (qcp A).neg) (hAB : BD Γ B₂ (qcp (A ++ B))) : BD Γ (10 ^ 9 * (M + 1) ^ 4 * (B₁ + B₂ + 50 * (M + 1) ^ 2)) (qcp
  B) := by
  set W := M + 1; have hW2 : 1 ≤ W ^ 2 := oP 2 W (by omega); set Δ := nLt B ++ Γ; set Δ' := nLt A ++ Δ
  have hbot' : BD Δ' (B₂ + 40 * W ^ 2) bot := by
    refine bm ?_ (bEW (fun l => (qlP l).neg) 5 B₂ 5 (fun l => by simp only [formSize_neg]; have := fsQL l; omega)
      (A ++ B) (fun l hl => bm (by simp only [formSize_neg]; have := fsQL l; omega) (bh ((mem_append.mp hl).elim
      (fun h => mL _ (mM h)) fun h => mR _ (mL _ (mM h))))) (bc (qClauseToPForm_eq_wrapImp (A ++ B)) (bw (fun _ h => mR
      _ (mR _ h)) hAB))); have hlen : (A ++ B).length ≤ 2 * M := (by simp; omega); have hb : bot.formSize = 1 := rfl; rw
      [hb]; dsimp only [W]; rw [Nat.pow_two]; nlinarith
  have hsq : ∀ C : QClause, C.length ≤ M →
      (lFS (nLt C) + (nLt C).length + 2) ^ 2 ≤ 36 * W ^ 2 :=
    fun C hC => by have := listFormSize_negLits_le C; have : (nLt C).length = C.length := length_map _
                   exact lT (plL (show lFS (nLt C) + (nLt C).length + 2 ≤ 6 * W by
                     dsimp only [W]; omega) 2) (by rw [show (6 * W) ^ 2 = 36 * W ^ 2 by ring])
  have hA0 := bc (qClauseToPForm_eq_wrapImp A).symm (bMD (nLt A) Δ hbot'); have hbotB := bmp (bw (fun _ h => mR _ h)
    hnA) hA0; refine bm ?_ (bc (qClauseToPForm_eq_wrapImp B).symm (bMD (nLt B) Γ hbotB))
  have hinner : B₁ + 400 * (36 * W ^ 2) * (B₂ + 40 * W ^ 2) + bot.formSize ≤
      15000 * W ^ 2 * (B₁ + B₂ + 50 * W ^ 2) := by
    have hb : bot.formSize = 1 := rfl; rw [hb]; have : 400 * (36 * W ^ 2) * (B₂ + 40 * W ^ 2) ≤ 14400 * W ^ 2 * (B₁ + B₂
      + 50 * W ^ 2) := (by rw [show 400 * (36 * W ^ 2) = 14400 * W ^ 2 by ring]; exact mlL _ (by omega)); nlinarith
      [hW2]
  calc _ ≤ 400 * (36 * W ^ 2) * (15000 * W ^ 2 * (B₁ + B₂ + 50 * W ^ 2)) := ml2 (mlL 400 (hsq B hBM)) (lT
      (Nat.add_le_add_right (Nat.add_le_add_left (mlR _ (mlL 400 (hsq A hAM))) _) _) hinner)
    _ = (400 * 36 * 15000) * W ^ 4 * (B₁ + B₂ + 50 * W ^ 2) := by rw [show W ^ 4 = W ^ 2 * W ^ 2 by ring]; ring
    _ ≤ 10 ^ 9 * W ^ 4 * (B₁ + B₂ + 50 * W ^ 2) := mlR _ (mlR _ (by omega))
private theorem bgI {Γ : List PForm} {base j : Nat} {defs : List IED} {body : PForm} (hj : j < defs.length) (hd :
  defs[j]'hj = { conds := [], body := body }) (hsub : ∀ x ∈ ieH base defs, x ∈ Γ) : BD Γ (2 * body.formSize + 16) ((var
  (base + j)).iff body) := by
  have heq : ieA (base + j) (defs[j]'hj) = (var (base + j)).iff body := (by simp [indExtAxiom, condsImp, hd]); refine bm
    ?_ (bc heq (bh (hsub _ (axMem base defs hj)))); rw [heq]; simp [PForm.iff, PForm.and, PForm.neg, formSize]; omega
private theorem bOrN {Γ : List PForm} {B : Nat} {z x wK : Nat} (hdef : BD Γ B ((var z).iff ((var x).or (var wK)))) (hnK
  : BD Γ 4 (var wK).neg) : BD Γ (10 ^ 12 * (B + 2000)) ((var z).iff (var x)) := by
  have hf : BD Γ (B + 2000) ((var z).imp ((var x).or (var wK))) := bm
    (by simp only [PForm.or, PForm.neg, formSize]; omega) (ba1 hdef); have hs : BD Γ (B + 2000) (((var x).or (var
    wK)).imp (var z)) := bm (by simp only [PForm.or, PForm.neg, formSize]; omega) (ba2 hdef)
  have hzx : BD Γ (10 ^ 8 * (B + 2000)) ((var z).imp (var x)) := by
    let Γ1 := (var x).neg :: var z :: Γ; have hbot := bmp (bw (Γ' := Γ1) (fun _ h => mC _ (mC _ h)) hnK) (bmp (bmp (bw
      (Γ' := Γ1) (fun _ h => mC _ (mC _ h)) hf) (bh (mC _ m0))) (bh m0)); refine bm ?_ (bded (var z) (bdne (bded (var
      x).neg hbot))); simp only [PForm.neg, formSize]; omega
  have hxz : BD Γ (10 ^ 8 * (B + 2000)) ((var x).imp (var z)) := by
    refine bm ?_ (bded (var x) (bmp (bw (fun _ h => mC _ h) hs) (boL (Y := var wK) (bh (Γ := var x :: Γ) m0))))
    simp only [formSize]; omega
  refine bm ?_ (baI hzx hxz); simp only [formSize]; omega
private theorem bAnN {Γ : List PForm} {B : Nat} {z x wK : Nat} (hdef : BD Γ B ((var z).iff ((var x).and (var wK).neg)))
  (hnK : BD Γ 4 (var wK).neg) : BD Γ (10 ^ 12 * (B + 2000)) ((var z).iff (var x)) := by
  have hf : BD Γ (B + 2000) ((var z).imp ((var x).and (var wK).neg)) := bm
    (by simp only [PForm.and, PForm.neg, formSize]; omega) (ba1 hdef); have hs : BD Γ (B + 2000) (((var x).and (var
    wK).neg).imp (var z)) := bm (by simp only [PForm.and, PForm.neg, formSize]; omega) (ba2 hdef)
  have hzx : BD Γ (10 ^ 8 * (B + 2000)) ((var z).imp (var x)) := by
    refine bm ?_ (bded (var z) (ba1 (bmp (bw (Γ' := var z :: Γ) (fun _ h => mC _ h) hf) (bh m0))))
    simp only [PForm.and, PForm.neg, formSize]; omega
  have hxz : BD Γ (10 ^ 8 * (B + 2000)) ((var x).imp (var z)) := by
    refine bm ?_ (bded (var x) (bmp (bw (fun _ h => mC _ h) hs) (baI (bh (Γ := var x :: Γ) m0) (bw (fun _ h => mC _ h)
      hnK)))); simp only [PForm.neg, formSize]; omega
  refine bm ?_ (baI hzx hxz); simp only [formSize]; omega
private theorem bMxT {Γ : List PForm} {B : Nat} {z yF yO wK : Nat} (hdef : BD Γ B ((var z).iff (((var wK).and (var
  yF)).or (((var wK).neg).and (var yO))))) (hK : BD Γ 4 (var wK)) : BD Γ (10 ^ 15 * (B + 2000)) ((var z).iff (var yF))
  := by
  have hf : BD Γ (B + 4000) ((var z).imp (((var wK).and (var yF)).or (((var wK).neg).and (var yO)))) := bm
    (by simp only [PForm.or, PForm.and, PForm.neg, formSize]; omega) (ba1 hdef)
  have hs : BD Γ (B + 4000) ((((var wK).and (var yF)).or (((var wK).neg).and (var yO))).imp (var z)) := bm
    (by simp only [PForm.or, PForm.and, PForm.neg, formSize]; omega) (ba2 hdef)
  have hzy : BD Γ (10 ^ 10 * (B + 2000)) ((var z).imp (var yF)) := by
    let Γ1 := (var yF).neg :: var z :: Γ; have hn1 : BD Γ1 (64 * 12 * 2000) ((var wK).and (var yF)).neg := bm
      (by simp only [PForm.and, PForm.neg, formSize]; omega) (bded _ (bmp (bh (Γ := (var wK).and (var yF) :: Γ1) (mC _
      m0)) (ba2 (bh m0)))); have hbot := bmp (ba1 (bmp (bmp (bw (Γ' := Γ1) (fun _ h => mC _ (mC _ h)) hf) (bh (mC _
      m0))) hn1)) (bw (Γ' := Γ1) (fun _ h => mC _ (mC _ h)) hK); refine bm ?_ (bded (var z) (bdne (bded (var yF).neg
      hbot))); simp only [PForm.and, PForm.neg, formSize]; omega
  have hyz : BD Γ (10 ^ 10 * (B + 2000)) ((var yF).imp (var z)) := by
    refine bm ?_ (bded (var yF) (bmp (bw (fun _ h => mC _ h) hs) (boL (Y := ((var wK).neg).and (var yO)) (baI (bw (Γ' :=
      var yF :: Γ) (fun _ h => mC _ h) hK) (bh m0))))); simp only [PForm.and, PForm.neg, formSize]; omega
  refine bm ?_ (baI hzy hyz); simp only [formSize]; omega
private theorem bMxF {Γ : List PForm} {B : Nat} {z yF yO wK : Nat} (hdef : BD Γ B ((var z).iff (((var wK).and (var
  yF)).or (((var wK).neg).and (var yO))))) (hnK : BD Γ 4 (var wK).neg) : BD Γ (10 ^ 15 * (B + 2000)) ((var z).iff (var
  yO)) := by
  have hf : BD Γ (B + 4000) ((var z).imp (((var wK).and (var yF)).or (((var wK).neg).and (var yO)))) := bm
    (by simp only [PForm.or, PForm.and, PForm.neg, formSize]; omega) (ba1 hdef)
  have hs : BD Γ (B + 4000) ((((var wK).and (var yF)).or (((var wK).neg).and (var yO))).imp (var z)) := bm
    (by simp only [PForm.or, PForm.and, PForm.neg, formSize]; omega) (ba2 hdef)
  have hzy : BD Γ (10 ^ 10 * (B + 2000)) ((var z).imp (var yO)) := by
    let Γ1 := var z :: Γ; have hn1 : BD Γ1 (64 * 12 * 2000) ((var wK).and (var yF)).neg := bm
      (by simp only [PForm.and, PForm.neg, formSize]; omega) (bded _ (bmp (bw (fun _ h => mC _ (mC _ h)) hnK) (ba1 (bh
      (Γ := (var wK).and (var yF) :: Γ1) m0)))); refine bm ?_ (bded (var z) (ba2 (bmp (bmp (bw (Γ' := Γ1) (fun _ h => mC
      _ h) hf) (bh m0)) hn1))); simp only [PForm.and, PForm.neg, formSize]; omega
  have hyz : BD Γ (10 ^ 10 * (B + 2000)) ((var yO).imp (var z)) := by
    refine bm ?_ (bded (var yO) (bmp (bw (fun _ h => mC _ h) hs) (boR (X := (var wK).and (var yF)) (baI (bw (Γ' := var
      yO :: Γ) (fun _ h => mC _ h) hnK) (bh m0))))); simp only [PForm.and, PForm.neg, formSize]; omega
  refine bm ?_ (baI hzy hyz); simp only [formSize]; omega
/-! ### Pass 1: Pure `ExtQRAT` Extension-Definition Builder -/
private def qSD (P : Prefix) (base : Nat) (F : List QClause) (vm : Nat → Nat)
    (defs : List IED) : QRATStep → List IED × (Nat → Nat)
  | .qratAdd _ l _ =>
    let wK := base + defs.length; let x' := wK + 1; let dK : IED := { conds := [], body := qKF P vm F l };
      let dX : IED :=
      { conds := [], body := if l.sign then (var (vm l.var)).or (var wK) else (var (vm l.var)).and (var wK).neg }
    (defs ++ [dK, dX], fun v => if v == l.var then x' else vm v)
  | .qratUniv _ l _ =>
    let wK := base + defs.length; let inner := inEx P l.var
    let dK : IED := { conds := [], body := qKF P vm F l }
    let fD := inner.map fun y => IndExtDef.mk [(l.var, !l.sign)] (var (vm y))
    let vF := fun v => match natIdx? inner v with | some j => wK + 1 + j | none => vm v
    let nD := inner.map fun y => IndExtDef.mk []
      (((var wK).and (var (vF y))).or (((var wK).neg).and (var (vm y))))
    let vm' := fun v => match natIdx? inner v with | some j => wK + 1 + inner.length + j | none => vm v
    (defs ++ [dK] ++ fD ++ nD, vm')
  | _ => (defs, vm)
private def qBD (P : Prefix) (base : Nat) : List QClause → (Nat → Nat) → List IED → List QRATStep → List IED
  | _, _, defs, [] => defs
  | F, vm, defs, s :: ss =>
    match s.apply P F with
    | none => defs | some F' => let (defs', vm') := qSD P base F vm defs s; qBD P base F' vm' defs' ss
private theorem p35 : ∀ (d₁ d₂ : List IED) (b : Nat), ieH b (d₁ ++ d₂) = ieH b d₁ ++ ieH (b + d₁.length) d₂
  | [], _, _ => by simp [indExtHyps]
  | d :: ds, d₂, b => by
      simp only [List.cons_append, indExtHyps, p35 ds d₂ (b + 1), length_cons]
      rw [show b + 1 + ds.length = b + (ds.length + 1) by omega]
private theorem p34 (xs ys : List PForm) :
    lFS (xs ++ ys) = lFS xs + lFS ys := by simp [listFormSize]
private theorem p37 {v : Nat} : ∀ (ys : List PForm) (g : PForm),
    (wrapImp ys g).occursIn v = true → g.occursIn v = true ∨ ∃ y ∈ ys, y.occursIn v = true
  | [], _, h => Or.inl h
  | y :: ys, g, h => by
      simp only [PForm.wrapImp_cons, PForm.occursIn, or_eq_true] at h; exact h.elim (fun hy => Or.inr ⟨y, m0, hy⟩) fun
        hr => (p37 ys g hr).elim Or.inl fun ⟨z, hz, hzv⟩ => Or.inr ⟨z, mC _ hz, hzv⟩
private theorem p38 {xs : List PForm} {v : Nat} (h : (irConj xs).occursIn v = true) :
    ∃ x ∈ xs, x.occursIn v = true := by
  dsimp only [irConj, PForm.neg] at h; simp only [PForm.occursIn, Bool.or_false] at h
  exact (p37 xs bot h).resolve_left (by simp [PForm.occursIn])
private theorem qKFP {Φ : PCNF} {P : Prefix} {base M : Nat} {defs : List IED} {vm : Nat → Nat} {F : List QClause}
  {l : QLit} (hdep : QDI Φ P base defs vm) (hFL : ∀ D ∈ F, ∀ k ∈ D, k.var < base) (hFl : F.length ≤ M) (hFc : ∀
  D ∈ F, D.length ≤ M) : (qKF P vm F l).maxVarSucc ≤ base + defs.length ∧ (qKF P vm F l).formSize ≤ 10 * (M + 1) ^ 2 ∧ ∀
  v, (qKF P vm F l).occursIn v = true → ∀ u ∈ (p2d Φ).univVars, u ∈ ieD (p2d Φ) base defs v → levelOf P u < levelOf P
  l.var := by
  have hxM : ∀ x ∈ qKL P vm F l, x.maxVarSucc ≤ base + defs.length := fun x hx => by
    obtain ⟨D, hD, rfl⟩ := mem_map.mp hx; refine mvQC fun q hq => ?_
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; exact hdep.2.1 k.var (hFL D (mem_filter.mp hD).1 k (mem_of_mem_outerPart hk))
  have hxF : ∀ x ∈ qKL P vm F l, x.formSize ≤ 6 * M + 1 := fun x hx => by
    obtain ⟨D, hD, rfl⟩ := mem_map.mp hx; have h1 := fsQC ((oPt P l.var D).map (qlm vm)); have h2 : (oPt P l.var
      D).length ≤ D.length := lfLe _ _; have := hFc D (mem_filter.mp hD).1; simp only [length_map] at h1; omega
  have hlen : (qKL P vm F l).length ≤ M := (by dsimp only [qKL, qNC]; rw [length_map]; exact lT (lfLe _ _) hFl)
  refine ⟨irConj_maxVarSucc_le _ hxM, ?_, fun v hv u hu hin => ?_⟩
  · have hfs := irConj_formSize_le (qKL P vm F l) (6 * M + 1) hxF; have h1 := Nat.add_le_add_right (mlR (6 * M + 2)
      (show (qKL P vm F l).length ≤ M + 1 by omega)) 3; have h2 : (M + 1) * (6 * M + 2) + 3 ≤ 10 * (M + 1) ^ 2 :=
      (by rw [Nat.pow_two]; nlinarith); exact lT hfs (lT h1 h2)
  · obtain ⟨x, hx, hxv⟩ := p38 hv; obtain ⟨D, hD, rfl⟩ := mem_map.mp hx; obtain ⟨q, hq, rfl⟩ := occQC
      hxv; obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; have hlev := levelOf_lt_of_mem_outerPart hk
    rcases hdep.2.2 k.var (hFL D (mem_filter.mp hD).1 k (mem_of_mem_outerPart hk)) u hu hin with ⟨_, hlt⟩ | rfl
    { exact Nat.lt_trans hlt hlev }; { exact hlev }
private theorem p21 {Φ : DQBF} (base : Nat) : ∀ (ds : List IED) (off : Nat),
    (∀ d ∈ ds, d.body.maxVarSucc ≤ base + off ∧ d.conds.all (fun ub => decide (ub.1 ∈ Φ.univVars)) = true ∧
      nodupNatsBool (d.conds.map Prod.fst) = true) → ieV Φ (base + off) ds = true
  | [], _, _ => rfl
  | d :: ds, off, h => by
      have hd := h d m0; change (decide (d.body.maxVarSucc ≤ base + off) && d.conds.all (fun ub => decide (ub.1 ∈
        Φ.univVars)) && nodupNatsBool (d.conds.map Prod.fst) && ieV Φ (base + off + 1) ds) = true; simp only
        [and_eq_true, decide_eq_true_eq]; refine ⟨⟨⟨hd.1, hd.2.1⟩, hd.2.2⟩, ?_⟩; rw [show base + off + 1 = base + (off +
        1) by omega]
      exact p21 base ds (off + 1) fun d' hd' =>
        let ⟨h1, h2, h3⟩ := h d' (mC _ hd'); ⟨by omega, h2, h3⟩
private theorem depAppG {Φ : DQBF} {base : Nat} {defs : List IED} : ∀ (ds : List IED) {j u : Nat} (hj : j <
  ds.length), (∀ d ∈ ds, d.body.maxVarSucc ≤ base + defs.length) → u ∈ ieD Φ base (defs ++ ds) (base + defs.length + j)
  → (∃ v, (ds[j]'hj).body.occursIn v = true ∧ u ∈ ieD Φ base defs v) ∧ u ∉ (ds[j]'hj).conds.map Prod.fst := by
  intro ds j u hj hmax hu; have htake : defs ++ ds = (defs ++ ds.take j ++ [ds[j]'hj]) ++ ds.drop (j + 1) := by
    calc defs ++ ds = defs ++ (ds.take (j + 1) ++ ds.drop (j + 1)) := by rw [List.take_append_drop]
      _ = defs ++ ((ds.take j ++ [ds[j]'hj]) ++ ds.drop (j + 1)) := by rw [List.take_succ_eq_append_getElem hj]
      _ = (defs ++ ds.take j ++ [ds[j]'hj]) ++ ds.drop (j + 1) := by simp [append_assoc]
  rw [htake, depAppL Φ base _ _ (by simp; omega),
    show base + defs.length + j = base + (defs ++ ds.take j).length by
      simp [List.length_take_of_le (Nat.le_of_lt hj)]; omega] at hu
  obtain ⟨⟨v, hocc, hdep⟩, hnin⟩ := p15 hu; rw [depAppL Φ base defs (ds.take j) (Nat.lt_of_lt_of_le
    (PForm.lt_maxVarSucc_of_occursIn hocc) (hmax _ (List.getElem_mem hj)))] at hdep; exact ⟨⟨v, hocc, hdep⟩, hnin⟩
private theorem p8 (B : Nat) : ∀ (ds : List IED) (b : Nat), (∀ d ∈ ds, (ieA b d).formSize ≤ B) → (∀ d ∈ ds, ∀ b', (ieA
  b' d).formSize = (ieA b d).formSize) → lFS (ieH b ds) ≤ ds.length * B
  | [], _, _, _ => by simp [indExtHyps, listFormSize]
  | d :: ds, b, hB, heq => by
      have h1 := hB d m0; have h2 := p8 B ds (b + 1) (fun d' hd' =>
        by rw [heq d' (List.mem_cons_of_mem _ hd') (b + 1)]; exact hB d' (mC _ hd')) (fun d' hd' b' => (heq d' (mC _
        hd') b').trans (heq d' (mC _ hd') (b + 1)).symm); change (ieA b d).formSize + lFS (ieH (b + 1) ds) ≤ _;
        rw [length_cons, succ_mul]; omega
private theorem p11 (b₁ b₂ : Nat) (d : IED) : (ieA b₁ d).formSize = (ieA b₂ d).formSize := by
  dsimp only [indExtAxiom, condsImp]; rw [formSize_wrapImp, formSize_wrapImp]
  simp [PForm.iff, PForm.and, PForm.neg, formSize]
private theorem qSDS {Φ : PCNF} {P : Prefix} {base M : Nat} (heX : isExistPrefixExt Φ.qprefix P = true) (hN :
  (prefixVars P).Nodup) (hPl : ∀ p ∈ P, p.2 < base) (hPM : P.length ≤ M) {F F' : List QClause} {vm : Nat → Nat} {defs
  : List IED} {s : QRATStep} (hFL : ∀ c ∈ F, ∀ k ∈ c, k.var < base) (hFl : F.length ≤ M) (hFc : ∀ c ∈ F,
  c.length ≤ M) (hs_lt : qSMV s ≤ base) (hs_clen : qSS s ≤ M) (hsa : s.apply P F = some F') (hvl : ieV (p2d Φ) base
  defs = true) (hdep : QDI Φ P base defs vm) :
    let (defs', vm') := qSD P base F vm defs s
    (∃ ext, defs' = defs ++ ext) ∧ ieV (p2d Φ) base defs' = true ∧ QDI Φ P base defs' vm' ∧
    lFS (ieH base defs') ≤ lFS (ieH base defs) + 30 * (M + 1) ^ 2 + 200 * (M + 1) ∧
    (∀ c ∈ F', ∀ k ∈ c, k.var < base) ∧ (∀ c ∈ F', c.length ≤ M) ∧ F'.length ≤ F.length + 1 := by
  have hF'_props : (∀ c ∈ F', (∀ k ∈ c, k.var < base) ∧ c.length ≤ M) ∧ F'.length ≤ F.length + 1 := by
    have hadd : ∀ C : QClause, F' = F ++ [C] → (∀ k ∈ C, k.var < base) → C.length ≤ M → (∀ c ∈ F', (∀ k ∈ c, k.var <
      base) ∧ c.length ≤ M) ∧ F'.length ≤ F.length + 1 := fun C hF' hlt hlen => ⟨fun c hc => (mem_append.mp (hF' ▸
      hc)).elim (fun h => ⟨hFL c h, hFc c h⟩) fun h => (mem_singleton.mp h) ▸ ⟨hlt, hlen⟩, by simp [hF']⟩
    have her : ∀ C : QClause, F' = F.erase C → (∀ c ∈ F', (∀ k ∈ c, k.var < base) ∧ c.length ≤ M) ∧ F'.length ≤ F.length
      + 1 := fun C hF' => ⟨fun c hc => ⟨hFL c (mem_of_mem_erase (hF' ▸ hc)), hFc c (mem_of_mem_erase (hF' ▸ hc))⟩,
      hF' ▸ lT List.length_erase_le (Nat.le_succ _)⟩
    cases s with
    | atAdd C hs =>
      dsimp only [QRATStep.apply] at hsa; split at hsa; swap; { cases hsa }
      injection hsa with hF'; exact hadd C hF'.symm (fun k hk => ltLe (p31 hk) (lT (le_max_left _ _) hs_lt))
        (by dsimp only [qSS] at hs_clen; omega)
    | qratAdd C l H =>
      dsimp only [QRATStep.apply] at hsa; split at hsa; swap; { cases hsa }
      injection hsa with hF'; exact hadd C hF'.symm (fun k hk => ltLe (p31 hk) (lT (lT (le_max_left _ _)
        (le_max_left _ _)) hs_lt)) (by dsimp only [qSS] at hs_clen; omega)
    | qratElim C l H =>
      dsimp only [QRATStep.apply] at hsa; split at hsa; { injection hsa with hF'; exact her C hF'.symm }; { cases hsa }
    | qratUniv C l H =>
      dsimp only [QRATStep.apply] at hsa; split at hsa; swap; { cases hsa }
      injection hsa with hF'; exact hadd _ hF'.symm (fun k hk => ltLe (p31 (mem_reduceLit.mp hk).1) (lT (lT
        (le_max_left _ _) (le_max_left _ _)) hs_lt)) (lT (lfLe _ _) (by dsimp only [qSS] at hs_clen; omega))
    | univRed C l =>
      dsimp only [QRATStep.apply] at hsa; split at hsa; swap; { cases hsa }
      injection hsa with hF'; exact hadd _ hF'.symm (fun k hk => ltLe (p31 (mem_reduceLit.mp hk).1) (lT (le_max_left
        _ _) hs_lt)) (lT (lfLe _ _) (by dsimp only [qSS] at hs_clen; omega))
    | delete C => dsimp only [QRATStep.apply] at hsa; injection hsa with hF'; exact her C hF'.symm
  cases s with
  | atAdd _ _ | qratElim _ _ _ | univRed _ _ | delete _ =>
    exact ⟨⟨[], (List.append_nil _).symm⟩, hvl, hdep, by omega,
      fun c hc => (hF'_props.1 c hc).1, fun c hc => (hF'_props.1 c hc).2, hF'_props.2⟩
  | qratAdd C l H =>
    dsimp only [QRATStep.apply] at hsa; split at hsa
    · rename_i hcond; simp only [and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond; have hqx : quantOf P l.var = some
        .exist := hcond.1.1; have hx_lt : l.var < base := hPl (.exist, l.var) (mQO hqx); obtain ⟨hK_max, hK_fs,
        hK_dep⟩ := qKFP (l := l) hdep hFL hFl hFc; let wK := base + defs.length; let x' := wK + 1;
        let dK : IED := { conds := [], body := qKF P vm F l }; let dX : IED :=
        { conds := [], body := if l.sign then (var (vm l.var)).or (var wK) else (var (vm l.var)).and (var wK).neg }
      have hv1 : ieV (p2d Φ) base (defs ++ [dK]) = true := evApp _ defs [dK] base hvl (by
        change (decide (dK.body.maxVarSucc ≤ base + defs.length) && true && true && true) = true; simp [dK, hK_max])
      have hdX_max : dX.body.maxVarSucc ≤ base + defs.length + 1 := by
        have := hdep.2.1 l.var hx_lt; dsimp only [dX]; cases l.sign <;> simp only [↓reduceIte, false_eq_true, wK,
          PForm.or, PForm.and, PForm.neg, maxVarSucc, Nat.max_le, Nat.zero_le, and_true] <;> omega
      have hv2 : ieV (p2d Φ) base (defs ++ [dK, dX]) = true := by
        rw [show defs ++ [dK, dX] = (defs ++ [dK]) ++ [dX] by simp]; exact evApp _ (defs ++ [dK]) [dX] base hv1 (by
          change (decide (dX.body.maxVarSucc ≤ base + (defs ++ [dK]).length) && true && true && true) = true
          simp only [length_append, length_cons, length_nil, Bool.and_true, decide_eq_true_eq]; omega)
      have hdep' : QDI Φ P base (defs ++ [dK, dX]) (fun v => if v == l.var then x' else vm v) := by
        refine ⟨fun v hne => (by simp [beq_false_of_ne (show v ≠ l.var from fun he => hne (he ▸ hqx)), hdep.1 v hne]),
          fun v hv => by
            by_cases hvx : v = l.var
            · subst hvx; simp only [beq_self_eq_true, ↓reduceIte, x', wK, length_append, length_cons, length_nil]; omega
            · simp only [beq_false_of_ne hvx, false_eq_true, ↓reduceIte, length_append, length_cons, length_nil]
              have := hdep.2.1 v hv; omega, fun v hv u hu hin => ?_⟩
        by_cases hvx : v = l.var
        · subst hvx; simp only [beq_self_eq_true, ↓reduceIte] at hin; rw [show defs ++ [dK, dX] = (defs ++ [dK]) ++ [dX]
            by simp, show x' = base + (defs ++ [dK]).length by simp [x', wK]; omega] at hin; obtain ⟨⟨w, hocc, hdw⟩, _⟩
            := p15 hin
          have hw_cases : w = vm l.var ∨ w = wK := by
            dsimp only [dX] at hocc; cases hs : l.sign <;> simp only [hs, ↓reduceIte, false_eq_true, PForm.or,
              PForm.and, PForm.neg, PForm.occursIn, Bool.or_false, or_eq_true, decide_eq_true_eq] at hocc <;> exact hocc
          rcases hw_cases with rfl | rfl; { exact (qDIM (d₂ := [dK]) hdep).2.2 l.var hx_lt u hu hdw }
          { obtain ⟨⟨z, hzo, hdz⟩, _⟩ := p15 hdw; exact Or.inl ⟨hqx, hK_dep z hzo u hu hdz⟩ }
        · simp only [beq_false_of_ne hvx, false_eq_true, ↓reduceIte] at hin
          exact (qDIM (d₂ := [dK, dX]) hdep).2.2 v hv u hu hin
      have hsz : lFS (ieH base (defs ++ [dK, dX])) ≤ lFS (ieH base defs) + 30 * (M + 1) ^ 2 + 200 * (M + 1) := by
        rw [p35, p34]
        have h1 : (ieA (base + defs.length) dK).formSize ≤ 20 * (M + 1) ^ 2 + 16 := by
          simp only [indExtAxiom, condsImp, dK, map_nil, wrapImp, List.foldr, PForm.iff, PForm.and, PForm.neg, formSize]
          omega
        have h2 : (ieA (base + defs.length + 1) dX).formSize ≤ 60 := by
          dsimp only [dX]; cases l.sign <;> simp only [↓reduceIte, false_eq_true, indExtAxiom, condsImp, map_nil,
            wrapImp, List.foldr, PForm.or, PForm.and, PForm.neg, PForm.iff, formSize] <;> omega
        simp only [indExtHyps, listFormSize, map_cons, map_nil, sum_cons, List.sum_nil, Nat.add_zero]; omega
      exact ⟨⟨[dK, dX], rfl⟩, hv2, hdep', hsz, fun c hc => (hF'_props.1 c hc).1, fun c hc => (hF'_props.1 c hc).2,
        hF'_props.2⟩
    · cases hsa
  | qratUniv C l H =>
    dsimp only [QRATStep.apply] at hsa; split at hsa
    · rename_i hcond; simp only [and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond; have hu_mem : l.var ∈ (p2d
        Φ).univVars := mPU.mpr ((qUExt heX hN l.var).mp hcond.1.1.2); obtain ⟨hK_max, hK_fs, hK_dep⟩ := qKFP (l := l)
        hdep hFL hFl hFc; let wK := base + defs.length; let inner := inEx P l.var; let dK : IED :=
        { conds := [], body := qKF P vm F l }; let fD := inner.map fun y => IndExtDef.mk [(l.var, !l.sign)] (var
        (vm y))
      let vF := fun v => match natIdx? inner v with | some j => wK + 1 + j | none => vm v
      let nD := inner.map fun y => IndExtDef.mk []
        (((var wK).and (var (vF y))).or (((var wK).neg).and (var (vm y))))
      let vm' := fun v => match natIdx? inner v with | some j => wK + 1 + inner.length + j | none => vm v
      have hinner_len : inner.length ≤ M := lT (List.length_filterMap_le _ _) hPM
      have hv1 : ieV (p2d Φ) base (defs ++ [dK]) = true := evApp _ defs [dK] base hvl (by
          change (decide (dK.body.maxVarSucc ≤ base + defs.length) && true && true && true) = true; simp [dK, hK_max])
      have hfix_ok : ∀ d ∈ fD, d.body.maxVarSucc ≤ base + (defs ++ [dK]).length ∧ d.conds.all (fun ub => decide
        (ub.1 ∈ (p2d Φ).univVars)) = true ∧ nodupNatsBool (d.conds.map Prod.fst) = true := fun d hd => by
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hd; have := hdep.2.1 y (hPl (.exist, y) (mQO ((mInEx hN).mp hy).1)); exact
          ⟨by simp [maxVarSucc]; omega, by simp [hu_mem], by simp [nodupNatsBool]⟩
      have hv2 := evApp _ (defs ++ [dK]) fD base hv1 (p21 base fD (defs ++ [dK]).length hfix_ok)
      have hnew_ok : ∀ d ∈ nD, d.body.maxVarSucc ≤ base + (defs ++ [dK] ++ fD).length ∧ d.conds.all (fun ub =>
        decide (ub.1 ∈ (p2d Φ).univVars)) = true ∧ nodupNatsBool (d.conds.map Prod.fst) = true := fun d hd => by
        obtain ⟨y, hy, rfl⟩ := mem_map.mp hd; obtain ⟨j, hj⟩ := natIdx?_isSome_of_mem hy; have hj_lt :=
          (natIdx?_some_iff hj).1; have hvy := hdep.2.1 y (hPl (.exist, y) (mQO ((mInEx hN).mp hy).1)); refine ⟨?_,
          rfl, rfl⟩; rw [show vF y = wK + 1 + j by simp [vF, hj]]; simp only [PForm.or, PForm.and, PForm.neg,
          maxVarSucc, max_le, wK, fD, length_append, length_cons, length_nil, length_map, zero_le, and_true]; exact
          ⟨⟨by omega, by omega⟩, by omega, by omega⟩
      have hv3 := evApp _ (defs ++ [dK] ++ fD) nD base hv2 (p21 base nD (defs ++
        [dK] ++ fD).length hnew_ok); let defsAll := defs ++ [dK] ++ fD ++ nD; have hdep_all' : QDI Φ P
        base defsAll vm := (by simpa only [defsAll, append_assoc] using qDIM (d₂ := [dK] ++ fD ++ nD) hdep)
      have hdep' : QDI Φ P base defsAll vm' := by
        refine ⟨fun v hne => by simp [vm', natIdx?_none_of_not_mem (show v ∉ inner from
            fun hm => hne ((mInEx hN).mp hm).1), hdep.1 v hne],
          fun v hv => by dsimp only [vm']; cases hni : natIdx? inner v with
                         | none => exact hdep_all'.2.1 v hv
                         | some j => have hj := (natIdx?_some_iff hni).1
                                     simp only [defsAll, wK, fD, nD, length_append, length_cons,
                                       length_nil, length_map]; omega,
          fun v hv u hu hin => ?_⟩
        dsimp only [vm'] at hin; cases hni : natIdx? inner v with
        | none => rw [hni] at hin; exact hdep_all'.2.2 v hv u hu hin
        | some j =>
          rw [hni] at hin; obtain ⟨hj, hv_eq⟩ := natIdx?_some_iff hni; obtain ⟨hqv, hlev_v⟩ := (mInEx hN).mp (hv_eq ▸
            List.getElem_mem hj); dsimp only at hin
          rw [show wK + 1 + inner.length + j = base + (defs ++ [dK] ++ fD).length + j by
            simp [wK, fD]; omega] at hin
          obtain ⟨⟨w, hocc, hdw⟩, _⟩ := depAppG nD (by simp [nD]; exact hj) (fun d hd => (hnew_ok d hd).1)
            hin; have hgetN : nD[j]'(by simp [nD]; exact hj) = IndExtDef.mk [] (((var wK).and (var (vF
            v))).or (((var wK).neg).and (var (vm v)))) := (by simp [nD, hv_eq]); rw [hgetN] at hocc
          have hw_cases : w = wK ∨ w = vF v ∨ w = vm v := by
            simp only [PForm.or, PForm.and, PForm.neg, PForm.occursIn, Bool.or_false, or_eq_true,
              decide_eq_true_eq] at hocc
            rcases hocc with (h1 | h2) | (h3 | h4) <;>
              [exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inl h3; exact Or.inr (Or.inr h4)]
          rcases hw_cases with rfl | rfl | rfl
          · rw [depAppL (pcnfToDQBF Φ) base (defs ++ [dK]) fD (by simp [wK])] at hdw; obtain ⟨⟨z, hzo, hdz⟩, _⟩ :=
              p15 hdw; exact Or.inl ⟨hqv, Nat.lt_trans (hK_dep z hzo u hu hdz) hlev_v⟩
          · dsimp only [vF] at hdw; rw [hni] at hdw; dsimp only at hdw; rw [show wK + 1 + j = base + (defs ++
              [dK]).length + j by simp [wK]; omega] at hdw; obtain ⟨⟨z, hzo, hdz⟩, _⟩ := depAppG fD
              (by simp [fD]; exact hj) (fun d hd => (hfix_ok d hd).1) hdw; have hgetF :
              fD[j]'(by simp [fD]; exact hj) = IndExtDef.mk [(l.var, !l.sign)] (var (vm v)) :=
              (by simp [fD, hv_eq])
            rw [hgetF] at hzo; obtain rfl : z = vm v := by simpa [PForm.occursIn] using hzo
            rw [depAppL (pcnfToDQBF Φ) base defs [dK] (hdep.2.1 v hv)] at hdz; exact hdep.2.2 v hv u hu hdz
          · rw [append_assoc] at hdw; exact (qDIM (d₂ := [dK] ++ fD) hdep).2.2 v hv u hu hdw
      have hsz : lFS (ieH base defsAll) ≤ lFS (ieH base defs) + 30 * (M + 1) ^ 2 + 200 * (M + 1) := by
        dsimp only [defsAll]; rw [p35, p34, p35, p34, p35, p34]
        have h1 : lFS (ieH (base + defs.length) [dK]) ≤ 20 * (M + 1) ^ 2 + 16 := by
          simp only [indExtHyps, listFormSize, map_cons, map_nil, sum_cons, List.sum_nil, Nat.add_zero, indExtAxiom,
            condsImp, dK, wrapImp, List.foldr, PForm.iff, PForm.and, PForm.neg, formSize]; omega
        have h2 : lFS (ieH (base + (defs ++ [dK]).length) fD) ≤ inner.length * 25 := by
          simpa [fD] using p8 25 fD (base + (defs ++ [dK]).length) (fun d hd => by
            obtain ⟨y, _, rfl⟩ := mem_map.mp hd
            cases l.sign <;> simp [indExtAxiom, condsImp, condLitToPForm, PForm.iff, PForm.and, PForm.neg, formSize])
            fun _ _ b' => p11 b' _ _
        have h3 : lFS (ieH (base + (defs ++ [dK] ++ fD).length) nD) ≤ inner.length * 100 := by
          simpa [nD] using p8 100 nD (base + (defs ++ [dK] ++ fD).length) (fun d hd => by
            obtain ⟨y, _, rfl⟩ := mem_map.mp hd
            simp [indExtAxiom, condsImp, PForm.iff, PForm.or, PForm.and, PForm.neg, formSize]) fun _ _ b' => p11 b' _ _
        omega
      exact ⟨⟨[dK] ++ fD ++ nD, (by dsimp only [defsAll, dK, fD, nD, vF, inner, wK]; simp [append_assoc])⟩, hv3, hdep',
        hsz, fun c hc => (hF'_props.1 c hc).1, fun c hc => (hF'_props.1 c hc).2, hF'_props.2⟩
    · cases hsa
private theorem qBDS {Φ : PCNF} {P : Prefix} {base M : Nat} (heX : isExistPrefixExt Φ.qprefix P = true) (hN :
  (prefixVars P).Nodup) (hPl : ∀ p ∈ P, p.2 < base) (hPM : P.length ≤ M) : ∀ (steps : List QRATStep) (F Ffin : List
  QClause) (vm : Nat → Nat) (defs : List IED), F.length + steps.length ≤ M → (∀ c ∈ F, ∀ k ∈ c, k.var < base) → (∀
  c ∈ F, c.length ≤ M) → (∀ s ∈ steps, qSMV s ≤ base ∧ qSS s ≤ M) → runQRAT P F steps = some Ffin → ieV (p2d Φ) base
  defs = true → QDI Φ P base defs vm →
      let dFn := qBD P base F vm defs steps
      (∃ ext, dFn = defs ++ ext) ∧ ieV (p2d Φ) base dFn = true ∧
      lFS (ieH base dFn) ≤ lFS (ieH base defs) + steps.length * (30 * (M + 1) ^ 2 + 200 * (M + 1))
  | [], _, _, _, _, _, _, _, _, _, hvl, _ => ⟨⟨[], (List.append_nil _).symm⟩, hvl, by simp [qBD]⟩
  | s :: ss, F, Ffin, vm, defs, hlen, hFL, hFc, hs_ok, hrun, hvl, hdep => by
      dsimp only [runQRAT] at hrun; cases happ : s.apply P F with
      | none => rw [happ] at hrun; cases hrun
      | some F' =>
        rw [happ] at hrun; have hs0 := hs_ok s m0; have hsp := qSDS heX hN hPl hPM hFL (by simp at hlen; omega) hFc
          hs0.1 hs0.2 happ hvl hdep; rcases hst : qSD P base F vm defs s with ⟨defs', vm'⟩; rw [hst] at hsp; obtain
          ⟨⟨ext1, hdefs'⟩, hvl', hdep', hsz', hF'_lt, hF'_clen, hF'_len⟩ := hsp; obtain ⟨⟨ext2, hext2⟩, hvalF, hszF⟩ :=
          qBDS heX hN hPl hPM ss F' Ffin vm' defs' (by simp at hlen; omega) hF'_lt hF'_clen (fun t ht => hs_ok t (mC _
          ht)) hrun hvl' hdep'; dsimp only [qBD]; rw [happ, hst]; dsimp only; exact ⟨⟨ext1 ++ ext2, by rw [hext2,
          hdefs', append_assoc]⟩, hvalF, by rw [length_cons, succ_mul]; omega⟩
private theorem lhLen (H : List (QClause × List QClause)) (D : QClause) : (lookupHints H D).length ≤ p39 H := by
  dsimp only [lookupHints]; cases hf : H.find? (fun p => decide (p.1 = D)) with
  | none => exact zero_le _
  | some p =>
    dsimp only; have h1 : p.2.length ≤ (p.2.map (·.length + 1)).sum := lSum List.length p.2; have h2 : p.1.length +
      (p.2.map (·.length + 1)).sum + 1 ≤ p39 H := List.le_sum_of_mem (mM (List.mem_of_find?_eq_some hf));
      omega
private theorem biS {Γ : List PForm} {B a b : Nat} (h : BD Γ B ((var a).iff (var b))) : BD Γ (10 ^ 5 * (B + 500)) ((var
  b).iff (var a)) := bm (by simp only [formSize]; omega) (baI (bm (B₂ := B + 500) (by simp only [formSize]; omega) (ba2
  h)) (bm (B₂ := B + 500) (by simp only [formSize]; omega) (ba1 h)))
private theorem bqW {Γ : List PForm} {c₁ c₂ : QClause} {M B₀ : Nat} (h1 : c₁.length ≤ M) (h2 : c₂.length ≤ M) (hd : BD Γ
  B₀ (qcp c₁)) (hsub : ∀ l ∈ c₁, l ∈ c₂) : BD Γ (20000 * (M + 1) ^ 2 * (B₀ + 7 * (M + 1) ^ 2)) (qcp c₂) :=
  ⟨fDeriv_qClause_weaken Γ hd.choose hsub, lT (fDeriv_qClause_weaken_treeSize_le Γ hd.choose hsub) (lT (ml2
  (mlL 15000 (plL (by omega : c₂.length + 1 ≤ M + 1) 2)) (Nat.add_le_add hd.choose_spec (mlL 7 (plL
  (by omega : c₁.length + 1 ≤ M + 1) 2)))) (mlR _ (mlR _ (by decide))))⟩
private theorem bqS {Γ : List PForm} {vm₁ vm₂ : Nat → Nat} {c : QClause} {M B₀ B : Nat} (hM : c.length ≤ M) (hd : BD Γ
  B₀ (qcp (c.map (qlm vm₁)))) (hiff : ∀ l ∈ c, BD Γ B ((var (vm₁ l.var)).iff (var (vm₂ l.var)))) : BD Γ (20000 * (M + 1)
  ^ 3 * (B₀ + B + 1500 + 6 * M)) (qcp (c.map (qlm vm₂))) := by
  choose f hf using hiff; refine ⟨fDeriv_qClause_substIff Γ vm₁ vm₂ c hd.choose f, ?_⟩
  have h0 := fDeriv_qClause_substIff_treeSize_le Γ vm₁ vm₂ c hd.choose f B hf
  set W := M + 1; have hW : 1 ≤ W := (by omega); have hd0 := hd.choose_spec
  have hinner : hd.choose.treeSize + (c.length + 1) * (B + 1407 + 6 * c.length) ≤ W * (B₀ + B + 1500 + 6 * M) := by
    have h1 := ml2 (show c.length + 1 ≤ W by omega) (show B + 1407 + 6 * c.length ≤ B + 1500 + 6 * M by omega); have h2
      : B₀ ≤ W * B₀ := Nat.le_mul_of_pos_left _ hW; have h3 : W * B₀ + W * (B + 1500 + 6 * M) = W * (B₀ + B + 1500 + 6 *
      M) := (by ring); omega
  have hpow : 15000 * (c.length + 1) ^ 2 * (W * (B₀ + B + 1500 + 6 * M)) ≤ 20000 * W ^ 3 * (B₀ + B + 1500 + 6 * M) := by
    have h2 := mlR (W * (B₀ + B + 1500 + 6 * M)) (mlL 15000 (plL (show c.length + 1 ≤ W by omega) 2))
    rw [show 15000 * W ^ 2 * (W * (B₀ + B + 1500 + 6 * M)) = 15000 * W ^ 3 * (B₀ + B + 1500 + 6 * M) by ring] at h2
    exact lT h2 (mlR _ (mlR _ (by decide)))
  exact lT h0 (lT (mlL _ hinner) hpow)
private theorem otQAL {Φ : DQBF} {P : Prefix} {base M : Nat} {defs : List IED} {vm : Nat → Nat} {F : List QClause}
  {C₀ : QClause} {l : QLit} {H : List (QClause × List QClause)} (hhM : ∀ h ∈ ieH base defs ++ dmP Φ, h.maxVarSucc
  ≤ base + defs.length) (hFc : ∀ D ∈ F, D.length ≤ M) (hFm : ∀ D ∈ F, (qcp (D.map (qlm vm))).maxVarSucc ≤ base +
  defs.length) (hCl : C₀.length ≤ M) (hCL : ∀ k ∈ C₀, vm k.var < base + defs.length) (hHl : ∀ D ∈ F,
  (lookupHints H D).length ≤ M) (Ds : List QClause) (prev : List PForm) (hDs : ∀ D ∈ Ds, D ∈ F ∧ atCheck F (C₀ ++ oPt P
  l.var D) (lookupHints H D) = true) (hFo : ∀ D ∈ F, OT base defs prev (qcp (D.map (qlm vm)))) :
    let hyps := ieH base defs ++ dmP Φ
    ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ (∀ D ∈ Ds, OT base defs (ieR prev blk) (qcp ((C₀ ++
      oPt P l.var D).map (qlm vm)))) ∧ (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤
      Ds.length * ((M + 1) * (10 ^ 16 * (3 * M + 1) ^ 6)) :=
  onTape_listForall (Φ := Φ) (hyps := ieH base defs ++ dmP Φ) (base := base) (defs := defs) (fun D => D ∈ F ∧ atCheck F
    (C₀ ++ oPt P l.var D) (lookupHints H D) = true) (fun D => qcp ((C₀ ++ oPt P l.var D).map (qlm vm))) ((M + 1) * (10 ^
    16 * (3 * M + 1) ^ 6)) (fun p0 => ∀ D ∈ F, OT base defs p0 (qcp (D.map (qlm vm)))) (fun _ blk hp hI D hD => otM blk
    hp (hI D hD)) (fun p0 D hI hD0 => by
      have hD_lt : ∀ k ∈ C₀ ++ oPt P l.var D, vm k.var < base + defs.length := fun k hk =>
        (mem_append.mp hk).elim (hCL k) fun ho => ltLe (PForm.lt_maxVarSucc_of_occursIn (occQCM (l := qlm vm k) (mM
          (mem_of_mem_outerPart ho)))) (hFm D hD0.1)
      have hlen_at : (C₀ ++ oPt P l.var D).length + (lookupHints H D).length ≤ 3 * M := by
        have : (oPt P l.var D).length ≤ M := lT (lfLe _ _) (hFc D hD0.1); have := hHl D hD0.1; simp only
          [length_append]; omega
      obtain ⟨blk, hc, hon, hp, hsz⟩ := otAC (M := 3 * M) hhM (fun E hE => lT (hFc E hE) (by omega)) hFm hlen_at hD_lt
        p0 hI hD0.2; exact ⟨blk, hc, hon, hp, lT hsz (mlR _ (by have := hHl D hD0.1; omega))⟩)
    Ds prev hFo hDs
private theorem otQNK {Φ : DQBF} {P : Prefix} {base M off : Nat} {defs : List IED} {vm : Nat → Nat} {F : List
  QClause} {C₀ : QClause} {l : QLit} {H : List (QClause × List QClause)} (hhM : ∀ h ∈ ieH base defs ++ dmP Φ,
  h.maxVarSucc ≤ base + defs.length) (hFl : F.length ≤ M) (hFc : ∀ D ∈ F, D.length ≤ M) (hFm : ∀ D ∈ F, (qcp
  (D.map (qlm vm))).maxVarSucc ≤ base + defs.length) (hCl : C₀.length ≤ M) (hCL : ∀ k ∈ C₀, vm k.var < base +
  defs.length) (hHl : ∀ D ∈ F, (lookupHints H D).length ≤ M) (hqr : hasQRAT P F C₀ l H = true) (hoff : off <
  defs.length) (hdK : defs[off]'hoff = { conds := [], body := qKF P vm F l }) (hK_fs : (qKF P vm F l).formSize ≤ 10 *
  (M + 1) ^ 2) (prev : List PForm) (hFo : ∀ D ∈ F, OT base defs prev (qcp (D.map (qlm vm)))) :
    let hyps := ieH base defs ++ dmP Φ
    ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ OT base defs (ieR prev blk) ((var (base +
      off)).neg.imp (qcp (C₀.map (qlm vm)))) ∧ (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS
      blk ≤ 10 ^ 30 * (M + 1) ^ 17 := by
  let hyps := ieH base defs ++ dmP Φ; set W := M + 1; have hW : 1 ≤ W := (by omega); let Ds := qNC F l
  have hDo : ∀ D ∈ Ds, D ∈ F ∧ atCheck F (C₀ ++ oPt P l.var D) (lookupHints H D) = true := fun D hD => by
    obtain ⟨hDF, hnl⟩ := mem_filter.mp hD
    have hq := List.all_eq_true.mp hqr D hDF; rw [hnl, Bool.not_true, Bool.false_or] at hq; exact ⟨hDF, hq⟩
  obtain ⟨b1, hc1, hon1, hp1, hz1⟩ := otQAL hhM hFc hFm hCl hCL hHl Ds prev hDo hFo;
    let pv1 := ieR prev b1; let xs := Ds.map fun D => qcp ((C₀ ++ oPt P l.var D).map (qlm vm))
  let Cφ := qcp (C₀.map (qlm vm)); let wK := base + off; have hDl : Ds.length ≤ M := lT (lfLe _ _) hFl;
    have hCφ_fs : Cφ.formSize ≤ 6 * W := (by have := fsQC (C₀.map (qlm vm)); simp at this; dsimp only [Cφ, W]; omega)
  have hxF : ∀ x ∈ xs, x.formSize ≤ 13 * W := fun x hx => by
    obtain ⟨D, hD, rfl⟩ := mem_map.mp hx; have h1 := fsQC ((C₀ ++ oPt P l.var D).map (qlm vm)); have h2 : (oPt P l.var
      D).length ≤ M := lT (lfLe _ _) (hFc D (hDo D hD).1); simp only [length_map, length_append] at h1;
      dsimp only [W]; omega
  have hG_max : ((var wK).neg.imp Cφ).maxVarSucc ≤ base + defs.length := by
    simp only [maxVarSucc, PForm.neg, max_le, zero_le, and_true]
    exact ⟨by dsimp only [wK]; omega, mvQC fun q hq => by
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; exact hCL k hk⟩
  have hbd : BD (xs ++ hyps) (10 ^ 23 * W ^ 13) ((var wK).neg.imp Cφ) := by
    let Γ2 := Cφ.neg :: (var wK).neg :: (xs ++ hyps); have hconj : BD Γ2 (10 ^ 16 * W ^ 11) (qKF P vm F l) := by
      have hitem : ∀ y ∈ qKL P vm F l, BD Γ2 (10 ^ 11 * W ^ 6) y := fun y hy => by
        obtain ⟨D, hD, rfl⟩ := mem_map.mp hy
        have hAB : BD Γ2 (13 * W) (qcp (C₀.map (qlm vm) ++ (oPt P l.var D).map (qlm vm))) := by
          have hm : qcp ((C₀ ++ oPt P l.var D).map (qlm vm)) ∈ xs := mM hD; rw [← List.map_append]; exact bm (hxF _
            hm) (bh (mC _ (mC _ (mL _ hm))))
        have hnC : BD Γ2 (6 * W + 2) Cφ.neg := bm (by simp only [formSize_neg]; omega) (bh m0); refine bm ?_ (bqSR
          (M := M) (by simp; exact hCl) (by simp; exact lT (lfLe _ _) (hFc D (hDo D hD).1)) hnC hAB)
        have : W ≤ W ^ 2 := by simpa [pow_one] using plR hW (by decide : 1 ≤ 2)
        have : 1 ≤ W ^ 2 := oP 2 W hW; exact lT (mlL _ (show 6 * W + 2 + 13 * W + 50 * W ^ 2 ≤ 100 * W ^ 2
          by omega)) (by rw [show 10 ^ 9 * W ^ 4 * (100 * W ^ 2) = 10 ^ 11 * W ^ 6 by ring])
      have hK_el : ∀ y ∈ qKL P vm F l, y.formSize ≤ 6 * W := fun y hy => by
        obtain ⟨D, hD, rfl⟩ := mem_map.mp hy; have h1 := fsQC ((oPt P l.var D).map (qlm vm)); have h2 : (oPt P l.var
          D).length ≤ M := lT (lfLe _ _) (hFc D (hDo D hD).1); simp only [length_map] at h1; dsimp only [W]; omega
      refine bm ?_ (bConjI (qKL P vm F l) (6 * W) (10 ^ 11 * W ^ 6) (by omega) (by have := oP 6 W hW; omega) hK_el
        hitem)
      have hl : (qKL P vm F l).length + 1 ≤ W := (by dsimp only [qKL]; rw [length_map]; change Ds.length + 1 ≤ W; omega)
      calc 1000 * ((qKL P vm F l).length + 1) ^ 3 * (6 * W + 1) ^ 2 * (10 ^ 11 * W ^ 6) ≤ 1000 * W ^ 3 * (7 * W) ^ 2 *
          (10 ^ 11 * W ^ 6) := mlR _ (ml2 (mlL _ (plL hl 3)) (plL (by omega) 2))
        _ = (1000 * 49 * 10 ^ 11) * W ^ 11 := by ring
        _ ≤ 10 ^ 16 * W ^ 11 := mlR _ (by decide)
    have hgate : BD Γ2 (20 * W ^ 2 + 16) ((var wK).iff (qKF P vm F l)) := bm (by omega) (bgI hoff hdK fun x hx => mC _
      (mC _ (mR _ (mL _ hx)))); have hwK_imp : BD Γ2 (1000 * W ^ 2) ((qKF P vm F l).imp (var wK)) := bm
      (by have := oP 2 W hW; simp only [formSize]; omega) (ba2 hgate); have hbot : BD Γ2 (10 ^ 16 * W ^ 11 + 1000 * W ^
      2 + 10) bot := bm (by simp only [formSize]; omega) (bmp (bh (mC _ m0)) (bm (B₂ := 10 ^ 16 * W ^ 11 + 1000 * W ^ 2
      + 1) (by simp only [formSize]; omega) (bmp hwK_imp hconj)))
    have hC_d : BD ((var wK).neg :: (xs ++ hyps)) (10 ^ 20 * W ^ 12) Cφ := by
      refine bm ?_ (bdne (bded Cφ.neg hbot)); have hW11 := plR hW (by decide : 2 ≤ 11); have hW1 := oP 11 W hW
      have hW12 : W ≤ W ^ 12 := by simpa [pow_one] using plR hW (by decide : 1 ≤ 12)
      have hW12' := oP 12 W hW
      have hM := ml2 (mlL 64 (show Cφ.neg.formSize + 1 ≤ 9 * W by
        simp only [formSize_neg]; dsimp only [W] at *; omega))
        (show 10 ^ 16 * W ^ 11 + 1000 * W ^ 2 + 10 + 1 ≤ 2 * 10 ^ 16 * W ^ 11 by omega)
      rw [show 64 * (9 * W) * (2 * 10 ^ 16 * W ^ 11) = (64 * 18 * 10 ^ 16) * W ^ 12 by ring] at hM; omega
    refine bm ?_ (bded (var wK).neg hC_d); have := plR hW (by decide : 12 ≤ 13); have := oP 12 W hW; simp only
      [PForm.neg, formSize]; omega
  obtain ⟨b2, _, hc2, _, hon2, hp2, hz2⟩ := onTape_emitList (D := Φ) hhM pv1 xs (fun x hx =>
    by obtain ⟨D, hD, rfl⟩ := mem_map.mp hx; exact hon1 D hD) ((var wK).neg.imp Cφ) hG_max hbd.choose (13 * W) (10 ^ 23
    * W ^ 13) hxF (by simp only [PForm.neg, formSize]; omega) hbd.choose_spec; refine ⟨b1 ++ b2,
    by rw [icApp, hc1, Bool.true_and]; exact hc2, by rw [irApp]; exact hon2, fun k hk =>
    by rw [irApp, hp2 k (by dsimp only [pv1]; rw [irLen]; omega)]; exact hp1 k hk, ?_⟩; rw [indExtStepsSize_append]
  have h1 : ieS b1 ≤ 10 ^ 20 * W ^ 8 := by
    have h3p : (3 * M + 1) ^ 6 ≤ 729 * W ^ 6 :=
      lT (plL (by omega : 3 * M + 1 ≤ 3 * W) 6) (by rw [show (3 * W) ^ 6 = 729 * W ^ 6 by ring])
    calc ieS b1 ≤ Ds.length * (W * (10 ^ 16 * (3 * M + 1) ^ 6)) := hz1
      _ ≤ W * (W * (10 ^ 16 * (729 * W ^ 6))) := ml2 (by omega) (mlL _ (mlL _ h3p))
      _ = (729 * 10 ^ 16) * W ^ 8 := by ring
      _ ≤ 10 ^ 20 * W ^ 8 := mlR _ (by decide)
  have h2 : ieS b2 ≤ 5 * 10 ^ 29 * W ^ 17 := lT hz2
    (eSz2 (cS := 30) (cB := 10 ^ 23) (k := 13) (n := 17) (C := 5 * 10 ^ 29) hW (by
      have hx : xs.length ≤ W := by dsimp only [xs]; rw [length_map]; omega
      have hW2 : W ≤ W ^ 2 := by simpa [pow_one] using plR hW (by decide : 1 ≤ 2)
      have := ml2 hx (show 13 * W + 1 ≤ 14 * W by omega)
      rw [show W * (14 * W) = 14 * W ^ 2 by ring] at this; omega) (le_refl _) (by omega) (by decide))
  have := plR hW (by decide : 8 ≤ 17); dsimp only [W] at *; omega
private theorem bqKO {P : Prefix} {base M off : Nat} {defs : List IED} {vm vm' : Nat → Nat} {F : List QClause} {c
  : QClause} {l : QLit} {Γ : List PForm} (hFl : F.length ≤ M) (hFc : ∀ D ∈ F, D.length ≤ M) (hc_len : c.length ≤
  M) (hcF : c ∈ F) (hnlc : qlitNeg l ∈ c) (hoff : off < defs.length) (hdK : defs[off]'hoff =
  { conds := [], body := qKF P vm F l }) (hK_fs : (qKF P vm F l).formSize ≤ 10 * (M + 1) ^ 2) (hhS : ∀ x ∈ ieH
  base defs, x ∈ Γ) (hK : BD Γ 4 (var (base + off))) (hsub : ∀ q ∈ (oPt P l.var c).map (qlm vm), q ∈ c.map (qlm vm')) :
  BD Γ (10 ^ 19 * (M + 1) ^ 9) (qcp (c.map (qlm vm'))) := by
  set W := M + 1; have hW : 1 ≤ W := (by omega); have hW2 := oP 2 W hW; have hgate : BD Γ (20 * W ^ 2 + 16) ((var (base
    + off)).iff (qKF P vm F l)) := bm (by omega) (bgI hoff hdK hhS)
  have hKf : BD Γ (2000 * W ^ 2) (qKF P vm F l) := by
    have h1 : BD Γ (1500 * W ^ 2) ((var (base + off)).imp (qKF P vm F l)) := bm (by simp only [formSize]; omega) (ba1
      hgate); exact bm (by omega) (bmp h1 hK)
  have hcmem : qcp ((oPt P l.var c).map (qlm vm)) ∈ qKL P vm F l := mM (mem_filter.mpr ⟨hcF, decide_eq_true hnlc⟩)
  have hxF : ∀ y ∈ qKL P vm F l, y.formSize ≤ 6 * W := fun y hy => by
    obtain ⟨D, hD, rfl⟩ := mem_map.mp hy; have h1 := fsQC ((oPt P l.var D).map (qlm vm)); have h2 : (oPt P l.var
      D).length ≤ M := lT (lfLe _ _) (hFc D (mem_filter.mp hD).1); simp only [length_map] at h1; dsimp only [W]; omega
  have houter : BD Γ (10 ^ 13 * W ^ 7) (qcp ((oPt P l.var c).map (qlm vm))) := by
    refine bm ?_ (bConjE hKf hcmem (by omega) hxF); have hl : (qKL P vm F l).length + 1 ≤ W :=
      (by dsimp only [qKL, qNC]; rw [length_map]; exact Nat.succ_le_succ (lT (lfLe _ _) hFl))
    calc 6000000 * ((qKL P vm F l).length + 1) ^ 2 * (6 * W + 1) ^ 3 * (2000 * W ^ 2 + 1)
        ≤ 6000000 * W ^ 2 * (7 * W) ^ 3 * (2001 * W ^ 2) := ml2 (ml2
          (mlL _ (plL hl 2)) (plL (show 6 * W + 1 ≤ 7 * W by omega) 3))
          (show 2000 * W ^ 2 + 1 ≤ 2001 * W ^ 2 by omega)
      _ = (6000000 * 343 * 2001) * W ^ 7 := by ring
      _ ≤ 10 ^ 13 * W ^ 7 := mlR _ (by omega)
  refine bm ?_ (bqW (M := M) (by simp; exact lT (lfLe _ _) hc_len) (by simp; exact hc_len) houter hsub)
  have hW27 := plR hW (by decide : 2 ≤ 7)
  calc 20000 * W ^ 2 * (10 ^ 13 * W ^ 7 + 7 * W ^ 2) ≤ 20000 * W ^ 2 * (2 * 10 ^ 13 * W ^ 7) := mlL _ (by omega)
    _ = (20000 * 2 * 10 ^ 13) * W ^ 9 := by ring
    _ ≤ 10 ^ 19 * W ^ 9 := mlR _ (by omega)
private theorem otCS {Φ : DQBF} {base M wK cB : Nat} {defs : List IED} (hhM : ∀ h ∈ ieH base defs ++ dmP Φ,
  h.maxVarSucc ≤ base + defs.length) (prev : List PForm) (b0 : List IES) (ps : List PForm) (goal : PForm) (hcB :
  1 ≤ cB) (hc0 : ieC (ieH base defs ++ dmP Φ) Φ base defs prev b0 = true) (hp0 : ∀ k < prev.length, (ieR prev b0).getD k
  bot = prev.getD k bot) (hsz0 : ieS b0 ≤ cB * (M + 1) ^ 10) (hplen : ps.length ≤ 2) (hpfs : ∀ x ∈ ps, x.formSize ≤ 10 *
  (M + 1)) (hpon : ∀ x ∈ ps, OT base defs (ieR prev b0) x) (hg_max : goal.maxVarSucc ≤ base + defs.length) (hg_fs :
  goal.formSize ≤ 6 * (M + 1)) (hpos : BD (var wK :: (ps ++ (ieH base defs ++ dmP Φ))) (cB * (M + 1) ^ 10) goal) (hneg :
  BD ((var wK).neg :: (ps ++ (ieH base defs ++ dmP Φ))) (cB * (M + 1) ^ 10) goal) :
    let hyps := ieH base defs ++ dmP Φ
    ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ OT base defs (ieR prev blk) goal ∧ (∀ k <
      prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ 10 ^ 17 * cB * (M + 1) ^ 15 := by
  set W := M + 1; have hW : 1 ≤ W := (by omega); have hW10 := oP 10 W hW
  have hcs_bd : BD (ps ++ (ieH base defs ++ dmP Φ)) (2 * 10 ^ 9 * cB * W ^ 13) goal := by
    refine bm ?_ (bCS (var wK) hpos hneg); have h1p : ((var wK).formSize + goal.formSize + 4) ^ 3 ≤ 1331 * W ^ 3 :=
      lT (plL (by simp only [formSize]; omega : _ ≤ 11 * W) 3) (by rw [show (11 * W) ^ 3 = 1331 * W ^ 3 by ring])
    have h0 : cB * W ^ 10 + cB * W ^ 10 + 1 ≤ 3 * cB * W ^ 10 := by
      have : 1 ≤ cB * W ^ 10 := Nat.mul_pos hcB hW10; have : cB * W ^ 10 + cB * W ^ 10 + cB * W ^ 10 = 3 * cB * W ^ 10
        := (by ring); omega
    calc 400000 * ((var wK).formSize + goal.formSize + 4) ^ 3 * (cB * W ^ 10 + cB * W ^ 10 + 1)
        ≤ 400000 * (1331 * W ^ 3) * (3 * cB * W ^ 10) := ml2 (mlL _ h1p) h0
      _ = (400000 * 1331 * 3) * cB * W ^ 13 := by ring
      _ ≤ (2 * 10 ^ 9) * cB * W ^ 13 := mlR _ (mlR _ (by omega))
  obtain ⟨b1, _, hc1, _, hon1, hp1, hz1⟩ := onTape_emitList (D := Φ) hhM (ieR prev b0) ps hpon goal hg_max
    hcs_bd.choose (10 * W) (2 * 10 ^ 9 * cB * W ^ 13) hpfs (by omega) hcs_bd.choose_spec; refine ⟨b0 ++ b1,
    by rw [icApp, hc0, Bool.true_and]; exact hc1, by rw [irApp]; exact hon1, fun k hk =>
    by rw [irApp, hp1 k (by rw [irLen]; omega)]; exact hp0 k hk, ?_⟩; rw [indExtStepsSize_append]; have h1 : ieS b1 ≤ 10
    ^ 16 * cB * W ^ 15 := lT hz1 (eSz (cS := 40) (cB := 2 * 10 ^ 9 * cB) (k := 13) (n := 15) (C := 10 ^ 16 * cB)
    hW (by have := mlR (10 * W + 1) hplen; omega) (le_refl _) (by omega) (by omega)); have h0 : ieS b0 ≤ cB * W ^ 15 :=
    lT hsz0 (mlL cB (plR hW (by decide : 10 ≤ 15))); have hsum : cB + 10 ^ 16 * cB ≤ 10 ^ 17 * cB := (by omega);
    have := mlR (W ^ 15) hsum; rw [add_mul] at this; dsimp only [W] at *; omega
private theorem fsCL (u : Nat) (b : Bool) : (clP (u, b)).formSize ≤ 3 := by
  cases b <;> simp [condLitToPForm, PForm.neg, formSize]
private theorem mvCL (u : Nat) (b : Bool) : (clP (u, b)).maxVarSucc ≤ u + 1 := by
  cases b <;> simp [condLitToPForm, PForm.neg, maxVarSucc]
private theorem otSC1 {Φ : DQBF} {base M topIdx u cB k n C : Nat} {b : Bool} {defs : List IED} (hge : dVB Φ ≤
  base) (hhM : ∀ h ∈ ieH base defs ++ dmP Φ, h.maxVarSucc ≤ base + defs.length) (prev : List PForm) (htL :
  topIdx < prev.length) (htE : prev.getD topIdx bot = top) (src goal : PForm) (hu_lt : u < base) (hsrc_on : OT base
  defs prev src) (hsrc_fs : src.formSize ≤ 6 * (M + 1)) (hg_max : goal.maxVarSucc ≤ base + defs.length) (hg_fs :
  goal.formSize ≤ 6 * (M + 1)) (hcO : ∀ ub ∈ [(u, b)], ub.1 ∈ Φ.univVars ∧ goal.occursIn ub.1 = false ∧ ∀ v,
  goal.occursIn v = true → ub.1 ∉ ieD Φ base defs v) (hbd : BD ([src] ++ (ieH base defs ++ dmP Φ)) (cB * (M + 1) ^ k)
  (cIm [(u, b)] goal)) (hcB : 1 ≤ cB) (hkn : 2 + k ≤ n) (hC : 10 ^ 7 * cB ≤ C) :
    let hyps := ieH base defs ++ dmP Φ
    ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ OT base defs (ieR prev blk) goal ∧ (∀ k <
      prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ C * (M + 1) ^ n := by
  set W := M + 1; have hW : 1 ≤ W := (by omega); have hcl_fs := fsCL u b; have hcl_mv := mvCL u b
  have hcond_max : (cIm [(u, b)] goal).maxVarSucc ≤ base + defs.length := by
    simp only [condsImp, map_cons, map_nil, PForm.wrapImp_cons, PForm.wrapImp_nil, maxVarSucc, max_le]
    exact ⟨by omega, hg_max⟩
  have hcond_fs : (cIm [(u, b)] goal).formSize ≤ 10 * W :=
    (by simp only [condsImp, map_cons, map_nil, PForm.wrapImp_cons, PForm.wrapImp_nil, formSize]; omega); obtain ⟨blk,
    _, hc, _, hon, hp, hsz⟩ := otEC (F := 10 * W) (B := cB * W ^ k) (M := 1) hge hhM prev htL htE [src]
    (fun _ hm => (mem_singleton.mp hm) ▸ hsrc_on) [(u, b)] goal hg_max hcond_max (by simp) hcO hbd.choose (fun _
    hm => (mem_singleton.mp hm) ▸ by omega) hcond_fs hbd.choose_spec (le_refl 1); refine ⟨blk, hc, hon, hp, ?_⟩; have h1
    := eSz (p := [src].length) (F := 10 * W) (B := cB * W ^ k) (cS := 25) (cB := cB) (k := k) (n := n) (C := 10 ^ 6 *
    cB) hW (by simp; omega) (le_refl _) hkn (by omega)
  have hW1n : W ≤ W ^ n := by simpa [pow_one] using plR hW (by omega : 1 ≤ n)
  have hWn : 1 ≤ W ^ n := oP n W hW; have h2 : 1 * (2 * (10 * W) + 4) ≤ 24 * cB * W ^ n := by
    have : 1 * (2 * (10 * W) + 4) ≤ 24 * W ^ n := (by omega); exact lT this (mlR _ (Nat.le_mul_of_pos_right 24 hcB))
  have hsum : 10 ^ 6 * cB + 24 * cB ≤ C := by omega
  have := mlR (W ^ n) hsum; rw [add_mul] at this; dsimp only [W] at *; omega
private theorem brC {Γ : List PForm} {c : QClause} {l : QLit} {vm : Nat → Nat} {M B₀ : Nat} (hM : c.length ≤ M) (hvm_u :
  vm l.var = l.var) (hc : BD Γ B₀ (qcp (c.map (qlm vm)))) (hcond : BD Γ 4 (clP (l.var, !l.sign))) : BD Γ (10 ^ 5 * (M +
  1) ^ 2 * (B₀ + 4000 * (M + 1) ^ 2)) (qcp ((rLt c l).map (qlm vm))) := by
  set W := M + 1; let red := (rLt c l).map (qlm vm); let Δ := nLt red ++ Γ
  have hrL : red.length ≤ M := by dsimp only [red]; rw [length_map]; exact lT (lfLe _ _) hM
  have hlit_neg : ∀ k ∈ c, BD Δ 4000 (qlP (qlm vm k)).neg := fun k hk => by
    by_cases hkl : k = l
    · subst hkl; have hcΔ := bw (Γ' := Δ) (fun _ h => mR _ h) hcond; cases hs : k.sign
      · have h1 : BD Δ 4 (var k.var) := (by simpa [condLitToPForm, hs] using hcΔ); have hbot : BD ((var k.var).neg :: Δ)
          10 bot := bm (by simp only [formSize]; omega) (bmp (bh m0) (bw (fun _ h => mC _ h) h1)); exact bm
          (by simp only [PForm.neg, formSize]; omega) (bc (by simp [qLitToPForm, qLitMapVar, hvm_u, hs, PForm.neg])
          (bded (var k.var).neg hbot))
      · exact bm (by omega) (bc (by simp [condLitToPForm, qLitToPForm, qLitMapVar, hvm_u, hs]) hcΔ)
    · exact bm (by simp only [formSize_neg]; have := fsQL (qlm vm k); omega)
        (bh (mL _ (mM (mM (mem_reduceLit.mpr ⟨hk, hkl⟩)))))
  have hwrap : BD Δ B₀ (wrapImp (c.map fun k => (qlP (qlm vm k)).neg) bot) := bc
    (by rw [qClauseToPForm_eq_wrapImp]; dsimp only [negLits]; rw [List.map_map]; rfl) (bw (fun _ h => mR _ h) hc)
  have hbot : BD Δ (B₀ + 4000 * W ^ 2) bot := by
    refine bm ?_ (bEW (fun k => (qlP (qlm vm k)).neg) 5 B₀ 4000
      (fun k => by simp only [formSize_neg]; have := fsQL (qlm vm k); omega) c hlit_neg hwrap)
    have hb : bot.formSize = 1 := rfl; rw [hb]; dsimp only [W]; rw [Nat.pow_two]; nlinarith
  refine bm ?_ (bc (qClauseToPForm_eq_wrapImp red).symm (bMD (nLt red) Γ hbot))
  have hsq : (lFS (nLt red) + (nLt red).length + 2) ^ 2 ≤ 36 * W ^ 2 := by
    have := listFormSize_negLits_le red; have hnl : (nLt red).length = red.length := length_map _; exact lT (plL
      (show _ ≤ 6 * W by dsimp only [W]; omega) 2) (by rw [show (6 * W) ^ 2 = 36 * W ^ 2 by ring])
  calc _ ≤ 400 * (36 * W ^ 2) * (B₀ + 4000 * W ^ 2) := mlR _ (mlL _ hsq)
    _ = (400 * 36) * W ^ 2 * (B₀ + 4000 * W ^ 2) := by ring
    _ ≤ 10 ^ 5 * W ^ 2 * (B₀ + 4000 * W ^ 2) := mlR _ (mlR _ (by omega))
private theorem otQAC {Φ : DQBF} {P : Prefix} {base M off : Nat} {defs : List IED} {vm : Nat → Nat} {F : List QClause}
  {C c : QClause} {l : QLit} (hhM : ∀ h ∈ ieH base defs ++ dmP Φ, h.maxVarSucc ≤ base + defs.length) (hFl : F.length ≤
  M) (hFc : ∀ D ∈ F, D.length ≤ M) (hc_len : c.length ≤ M) (hvm_c : ∀ k ∈ c, vm k.var < base + defs.length) (hl_in : l ∈
  C) (hoff1 : off + 1 < defs.length) (hdK : defs[off]'(by omega) = { conds := [], body := qKF P vm F l }) (hdefX :
  defs[off + 1]'hoff1 = { conds := [], body := (if l.sign then (var (vm l.var)).or (var (base + off)) else (var (vm
  l.var)).and (var (base + off)).neg) }) (hK_fs : (qKF P vm F l).formSize ≤ 10 * (M + 1) ^ 2) (prev : List PForm)
  (hnegK_C : OT base defs prev ((var (base + off)).neg.imp (qcp (C.map (qlm vm))))) (hc_case : (c ∈ F ∧ OT base defs
  prev (qcp (c.map (qlm vm)))) ∨ c = C) :
    let hyps := ieH base defs ++ dmP Φ; let vm' := fun v => if v == l.var then base + off + 1 else vm v
    ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ OT base defs (ieR prev blk) (qcp (c.map (qlm vm')))
      ∧ (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ 10 ^ 43 * (M + 1) ^ 15 := by
  let hyps := ieH base defs ++ dmP Φ; let wK := base + off; let x' := wK + 1
  let vm' := fun v => if v == l.var then x' else vm v; set W := M + 1; have hW : 1 ≤ W := by omega
  have hc'_max : (qcp (c.map (qlm vm'))).maxVarSucc ≤ base + defs.length := mvQC fun q hq => by
    obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; dsimp only [qLitMapVar, vm']; by_cases hkl : k.var = l.var
    { simp only [hkl, beq_self_eq_true, ↓reduceIte, x', wK]; omega }
    { simp only [beq_false_of_ne hkl, false_eq_true, ↓reduceIte]; exact hvm_c k hk }
  have hc'_fs : (qcp (c.map (qlm vm'))).formSize ≤ 6 * W :=
    (by have := fsQC (c.map (qlm vm')); simp at this; dsimp only [W]; omega)
  by_cases hfast : (c ∈ F ∧ l ∉ c ∧ qlitNeg l ∉ c)
  · have hmap_eq : c.map (qlm vm') = c.map (qlm vm) := List.map_congr_left fun k hk => by
      have hne : k.var ≠ l.var := fun he => (eq_or_eq_qlitNeg_of_var_eq he).elim (fun h => hfast.2.1 (h ▸ hk))
        fun h => hfast.2.2 (h ▸ hk)
      simp only [qLitMapVar, vm', beq_false_of_ne hne, false_eq_true, ↓reduceIte]
    exact ⟨[], rfl, hmap_eq ▸ hc_case.elim And.right fun he => absurd (he ▸ hl_in) hfast.2.1, fun _ _ => rfl, zero_le _⟩
  · have hdefX_mk : ∀ (Γ : List PForm), (∀ x ∈ ieH base defs, x ∈ Γ) → BD Γ 100 ((var x').iff (if l.sign then (var (vm
      l.var)).or (var wK) else (var (vm l.var)).and (var wK).neg)) := fun Γ hsub => by
      have hg := bgI hoff1 hdefX hsub; rw [show base + (off + 1) = x' by dsimp only [x', wK]; omega] at hg; refine bm ?_
        hg; cases l.sign <;> simp only [↓reduceIte, false_eq_true, PForm.or, PForm.and, PForm.neg, formSize] <;> omega
    have hnB : ∀ (Γ : List PForm) (B₀ : Nat), (∀ x ∈ ieH base defs, x ∈ Γ) → BD Γ 4 (var wK).neg → BD Γ B₀ (qcp (c.map
      (qlm vm))) → B₀ ≤ 20 * W → BD Γ (10 ^ 26 * W ^ 10) (qcp (c.map (qlm vm'))) := fun Γ B₀ hsub hnK hcm hB₀ => by
      have hdX := hdefX_mk Γ hsub; have hiff_x : BD Γ (10 ^ 21) ((var (vm l.var)).iff (var x')) := by
        cases hs : l.sign
        { rw [hs] at hdX; simp only [false_eq_true, ↓reduceIte] at hdX; exact bm (by omega) (biS (bAnN hdX hnK)) }
        { rw [hs] at hdX; simp only [↓reduceIte] at hdX; exact bm (by omega) (biS (bOrN hdX hnK)) }
      refine bm ?_ (bqS (vm₂ := vm') (B := 10 ^ 21) hc_len hcm fun k _ => by
        by_cases hkl : k.var = l.var; { simp only [vm', hkl, beq_self_eq_true, ↓reduceIte]; exact hiff_x }
        · simp only [vm', beq_false_of_ne hkl, false_eq_true, ↓reduceIte]; exact bm (by omega) (biR (vm k.var)))
      have h1 : B₀ + 10 ^ 21 + 1500 + 6 * M ≤ 2 * 10 ^ 21 * W := (by dsimp only [W] at *; omega)
      exact lT (mlL _ h1) (lT (le_of_eq (by ring : 20000 * W ^ 3 * (2 * 10 ^ 21 * W) = (20000 * 2 * 10 ^ 21) * W ^ 4))
        (ml2 (by omega) (plR hW (by decide : 4 ≤ 10))))
    have hpos_lit : ∀ (Γ : List PForm), (∀ x ∈ ieH base defs, x ∈ Γ) → l ∈ c → BD Γ 4 (var wK) →
        BD Γ (10 ^ 26 * W ^ 10) (qcp (c.map (qlm vm'))) := fun Γ hsub hlc hK => by
      have hdX := hdefX_mk Γ hsub; have hlit : BD Γ (10 ^ 7) (qlP (qlm vm' l)) := by
        cases hs : l.sign
        · rw [hs] at hdX; simp only [false_eq_true, ↓reduceIte] at hdX; have hf : BD Γ 2000 ((var x').imp ((var (vm
            l.var)).and (var wK).neg)) := bm (by simp only [PForm.and, PForm.neg, formSize]; omega) (ba1 hdX); have hbot
            : BD (var x' :: Γ) 5000 bot := bm (by simp only [PForm.and, PForm.neg, formSize]; omega) (bmp (ba2 (bmp (bw
            (fun _ h => mC _ h) hf) (bh m0))) (bw (fun _ h => mC _ h) hK)); have hneg : BD Γ (10 ^ 7) (var x').neg := bm
            (by simp only [formSize]; omega) (bded (var x') hbot); simpa [qLitToPForm, qLitMapVar, vm', hs] using hneg
        · rw [hs] at hdX; simp only [↓reduceIte] at hdX; have hsd : BD Γ 2000 (((var (vm l.var)).or (var wK)).imp (var
            x')) := bm (by simp only [PForm.or, PForm.neg, formSize]; omega) (ba2 hdX); have hx' : BD Γ (10 ^ 7) (var
            x') := bm (by simp only [formSize]; omega) (bmp hsd (boR (X := var (vm l.var)) hK)); simpa [qLitToPForm,
            qLitMapVar, vm', hs] using hx'
      refine bm ?_ (bqL (M := M) (by simp; exact hc_len) (mM hlc) hlit)
      exact lT (le_of_eq (by ring : 20000 * W ^ 2 * (10 ^ 7 + 10) = (20000 * (10 ^ 7 + 10)) * W ^ 2))
        (ml2 (by omega) (plR hW (by decide : 2 ≤ 10)))
    have hfin := fun (src : PForm) (hon : OT base defs prev src) (hfs : src.formSize ≤ 10 * W) (hp : BD (var wK ::
      ([src] ++ hyps)) (10 ^ 26 * W ^ 10) (qcp (c.map (qlm vm')))) (hn : BD ((var wK).neg :: ([src] ++ hyps)) (10 ^ 26 *
      W ^ 10) (qcp (c.map (qlm vm')))) => otCS (wK := wK) (cB := 10 ^ 26) hhM prev [] [src] (qcp (c.map (qlm
      vm'))) (by omega) rfl (fun _ _ => rfl) (zero_le _) (by simp) (fun _ hm => (mem_singleton.mp hm) ▸ hfs) (fun _ hm
      => (mem_singleton.mp hm) ▸ hon) hc'_max hc'_fs hp hn
    rcases hc_case with ⟨hcF, hc_on⟩ | rfl
    · refine hfin (qcp (c.map (qlm vm))) hc_on
        (by have := fsQC (c.map (qlm vm)); simp at this; dsimp only [W]; omega) ?_ ?_
      · by_cases hlc : l ∈ c
        · exact hpos_lit _ (fun _ h => mC _ (mR _ (mL _ h))) hlc (bm (by simp [formSize]) (bh m0))
        · have hnlc : qlitNeg l ∈ c := by by_contra hnin; exact hfast ⟨hcF, hlc, hnin⟩
          refine bm (ml2 (by omega) (plR hW (by decide : 9 ≤ 10))) (bqKO hFl hFc hc_len hcF hnlc (by omega) hdK
            hK_fs (fun _ h => mC _ (mR _ (mL _ h))) (bm (by simp [formSize]) (bh m0)) fun q hq => by
                obtain ⟨k, hk, rfl⟩ := mem_map.mp hq
                have hne : k.var ≠ l.var := fun he => Nat.lt_irrefl _ (he ▸ levelOf_lt_of_mem_outerPart hk)
                refine mem_map.mpr ⟨k, mem_of_mem_outerPart hk, ?_⟩
                simp only [qLitMapVar, vm', beq_false_of_ne hne, false_eq_true, ↓reduceIte])
      · exact hnB _ (6 * W) (fun _ h => mC _ (mR _ (mL _ h))) (bm (by simp [PForm.neg, formSize]) (bh m0)) (bm
          (by have := fsQC (c.map (qlm vm)); simp at this; omega) (bh (mC _ m0))) (by omega)
    · refine hfin ((var wK).neg.imp (qcp (c.map (qlm vm)))) hnegK_C
        (by have := fsQC (c.map (qlm vm)); simp [PForm.neg, formSize] at this ⊢; dsimp only [W]; omega) ?_ ?_
      · exact hpos_lit _ (fun _ h => mC _ (mR _ (mL _ h))) hl_in (bm (by simp [formSize]) (bh m0))
      · refine hnB _ (20 * W) (fun _ h => mC _ (mR _ (mL _ h))) (bm (by simp [PForm.neg, formSize]) (bh m0)) (bm
          (by have := fsQC (c.map (qlm vm)); simp [PForm.neg, formSize] at this ⊢; dsimp only [W]; omega) (bmp (bh (mC _
          m0)) (bh m0))) (le_refl _)
private theorem otQAA {Φ : DQBF} {P : Prefix} {base M off : Nat} {defs : List IED} {vm : Nat → Nat} {F : List QClause}
  {C : QClause} {l : QLit} (hhM : ∀ h ∈ ieH base defs ++ dmP Φ, h.maxVarSucc ≤ base + defs.length) (hFl : F.length ≤ M)
  (hFc : ∀ D ∈ F, D.length ≤ M) (hCl : C.length ≤ M) (hF_vm : ∀ D ∈ F, ∀ k ∈ D, vm k.var < base + defs.length) (hC_vm :
  ∀ k ∈ C, vm k.var < base + defs.length) (hl_in : l ∈ C) (hoff1 : off + 1 < defs.length) (hdK : defs[off]'(by omega) =
  { conds := [], body := qKF P vm F l }) (hdefX : defs[off + 1]'hoff1 = { conds := [], body := (if l.sign then (var (vm
  l.var)).or (var (base + off)) else (var (vm l.var)).and (var (base + off)).neg) }) (hK_fs : (qKF P vm F l).formSize ≤
  10 * (M + 1) ^ 2) (cs : List QClause) (prev : List PForm) (hcs : ∀ c ∈ cs, c ∈ F ∨ c = C) (hnegK : OT base defs prev
  ((var (base + off)).neg.imp (qcp (C.map (qlm vm))))) (hFo : ∀ D ∈ F, OT base defs prev (qcp (D.map (qlm vm)))) :
    let hyps := ieH base defs ++ dmP Φ; let vm' := fun v => if v == l.var then base + off + 1 else vm v
    ∃ blk : List IES, ieC hyps Φ base defs prev blk = true ∧ (∀ c ∈ cs, OT base defs (ieR prev blk) (qcp (c.map
      (qlm vm')))) ∧ (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ cs.length * (10 ^ 43 *
      (M + 1) ^ 15) :=
  onTape_listForall (Φ := Φ) (hyps := ieH base defs ++ dmP Φ) (base := base) (defs := defs) (fun c => c ∈ F ∨ c = C)
    (fun c => qcp (c.map (qlm fun v => if v == l.var then base + off + 1 else vm v))) (10 ^ 43 * (M + 1) ^ 15) (fun p0
    => OT base defs p0 ((var (base + off)).neg.imp (qcp (C.map (qlm vm)))) ∧ ∀ D ∈ F, OT base defs p0 (qcp (D.map (qlm
    vm)))) (fun _ blk hp hI => ⟨otM blk hp hI.1, fun D hD => otM blk hp (hI.2 D hD)⟩) (fun p0 c hI hc0 => otQAC
    hhM hFl hFc (hc0.elim (hFc c) (· ▸ hCl)) (hc0.elim (hF_vm c) (· ▸ hC_vm)) hl_in hoff1 hdK
    hdefX hK_fs p0 hI.1 (hc0.elim (fun h => Or.inl ⟨h, hI.2 c h⟩) Or.inr)) cs prev ⟨hnegK, hFo⟩ hcs
private theorem smDepU {Φ : PCNF} {base u : Nat} {defs : List IED}
    (hu_lt : u < base) (hu_mem : u ∈ (p2d Φ).univVars) : u ∈ ieD (p2d Φ) base defs u := by
  have hnin : u ∉ (p2d Φ).existVars := fun he => by
    have h1 := mPU.mp hu_mem; have h2 := mPE.mp he; rw [h1] at h2; cases h2
  simp [indExtDeps, lookupIndExtDeps, hu_lt, hnin]
private theorem otQUC {Φ : PCNF} {P : Prefix} {base M off topIdx : Nat} {defs : List IED} {vm : Nat → Nat} {F : List
  QClause} {C c : QClause} {l : QLit} (hge : dVB (p2d Φ) ≤ base) (hN : (prefixVars P).Nodup) (hhM : ∀ h ∈ ieH base defs
  ++ dmP (p2d Φ), h.maxVarSucc ≤ base + defs.length) (hFl : F.length ≤ M) (hFc : ∀ D ∈ F, D.length ≤ M) (hc_len :
  c.length ≤ M) (hFL : ∀ D ∈ F, ∀ k ∈ D, k.var < base) (hCL : ∀ k ∈ C, k.var < base) (hdep : QDI Φ P base defs vm) (hquP
  : quantOf P l.var = some .univ) (hu_mem : l.var ∈ (p2d Φ).univVars) (hCF : C ∈ F) (hnlC : qlitNeg l ∉ C) (hoff_bound :
  off + 1 + 2 * (inEx P l.var).length ≤ defs.length) (hdK : defs[off]'(by omega) = IndExtDef.mk [] (qKF P vm F l))
  (hdefFix : ∀ (j : Nat) (hj : j < (inEx P l.var).length), defs[off + 1 + j]'(by omega) = IndExtDef.mk [(l.var,
  !l.sign)] (var (vm ((inEx P l.var).get ⟨j, hj⟩)))) (hdN : ∀ (j : Nat) (hj : j < (inEx P l.var).length), defs[off + 1
  + (inEx P l.var).length + j]'(by omega) = IndExtDef.mk [] (((var (base + off)).and (var (base + off + 1 + j))).or
  (((var (base + off)).neg).and (var (vm ((inEx P l.var).get ⟨j, hj⟩)))))) (hfN : ∀ (j : Nat) (hj : j < (inEx P
  l.var).length), l.var ∉ ieD (p2d Φ) base defs (base + off + 1 + j)) (hK_fs : (qKF P vm F l).formSize ≤ 10
  * (M + 1) ^ 2) (prev : List PForm) (htL : topIdx < prev.length) (htE : prev.getD topIdx bot = top) (hnegK_C : OT base
  defs prev ((var (base + off)).neg.imp (qcp ((rLt C l).map (qlm vm))))) (hc_case : (c ∈ F ∧ OT base defs prev (qcp
  (c.map (qlm vm)))) ∨ c = rLt C l) (hCo : OT base defs prev (qcp (C.map (qlm vm)))) :
    let hyps := ieH base defs ++ dmP (p2d Φ); let inner := inEx P l.var
    let vm' := fun v => match natIdx? inner v with | some j => base + off + 1 + inner.length + j | none => vm v
    ∃ blk : List IES, ieC hyps (p2d Φ) base defs prev blk = true ∧ OT base defs (ieR prev blk) (qcp (c.map (qlm
      vm'))) ∧ (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ 10 ^ 51 * (M + 1) ^ 15 := by
  let hyps := ieH base defs ++ dmP (p2d Φ); set inner := inEx P l.var; let wK := base + off
  let vF := fun v => match natIdx? inner v with | some j => wK + 1 + j | none => vm v
  let vm' := fun v => match natIdx? inner v with | some j => wK + 1 + inner.length + j | none => vm v
  set W := M + 1; have hW : 1 ≤ W := (by omega); have hu_lt : l.var < base := ltLe (ltVU hu_mem) hge; have hc_lt : ∀ k ∈
    c, k.var < base := hc_case.elim (fun h => hFL c h.1) (fun he k hk => hCL k (mem_reduceLit.mp (he ▸ hk)).1)
  have hc'_max : (qcp (c.map (qlm vm'))).maxVarSucc ≤ base + defs.length := mvQC fun q hq => by
      obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; cases hni : natIdx? inner k.var with
      | none => simpa [qLitMapVar, vm', hni] using hdep.2.1 k.var (hc_lt k hk)
      | some j => have hj := (natIdx?_some_iff hni).1
                  have heq : (qlm vm' k).var = base + off + 1 + inner.length + j := by simp [qLitMapVar, vm', hni, wK]
                  rw [heq]; omega
  have hc'_fs : (qcp (c.map (qlm vm'))).formSize ≤ 6 * W :=
    (by have := fsQC (c.map (qlm vm')); simp at this; dsimp only [W]; omega)
  have hvm_u : vm l.var = l.var := hdep.1 l.var (by rw [hquP]; intro h; cases h)
  have hmux_gate : ∀ (Γ : List PForm) (v j : Nat) (hni : natIdx? inner v = some j), (∀ x ∈ ieH base defs, x ∈ Γ) → BD Γ
    100 ((var (wK + 1 + inner.length + j)).iff (((var wK).and (var (wK + 1 + j))).or (((var wK).neg).and (var (vm v)))))
    := fun Γ v j hni hsub => by
      obtain ⟨hj, heq⟩ := natIdx?_some_iff hni
      have hg := bgI (by omega : off + 1 + inner.length + j < defs.length) (hdN j hj) hsub
      rw [List.get_eq_getElem, heq,
        show base + (off + 1 + inner.length + j) = wK + 1 + inner.length + j by dsimp only [wK]; omega] at hg
      exact bm (by simp only [PForm.or, PForm.and, PForm.neg, formSize]; omega) hg
  have hsubst_mux : ∀ (Γ : List PForm) (vm0 : Nat → Nat) (d : QClause) (B₀ : Nat), d.length ≤ M → B₀ ≤ 20 * W → (∀ k ∈
    d, BD Γ (10 ^ 24) ((var (vm0 k.var)).iff (var (vm' k.var)))) → BD Γ B₀ (qcp (d.map (qlm vm0))) → BD Γ (10 ^ 29 * W ^
    4) (qcp (d.map (qlm vm'))) := fun Γ vm0 d B₀ hd hB hiff hd0 => by
    refine bm ?_ (bqS (vm₂ := vm') (B := 10 ^ 24) hd hd0 hiff)
    have h1 : B₀ + 10 ^ 24 + 1500 + 6 * M ≤ 2 * 10 ^ 24 * W := by dsimp only [W] at *; omega
    exact lT (mlL _ h1) (lT (le_of_eq (by ring : 20000 * W ^ 3 * (2 * 10 ^ 24 * W) = (20000 * 2 * 10 ^ 24) * W ^ 4))
      (mlR _ (by omega)))
  have hnB : ∀ (Γ : List PForm) (B₀ : Nat), (∀ x ∈ ieH base defs, x ∈ Γ) → BD Γ 4 (var wK).neg → BD Γ B₀ (qcp
    (c.map (qlm vm))) → B₀ ≤ 20 * W → BD Γ (10 ^ 34 * W ^ 10) (qcp (c.map (qlm vm'))) := fun Γ B₀ hsub hnK hcm hB₀ => bm
    (ml2 (by omega) (plR hW (by decide : 4 ≤ 10))) (hsubst_mux Γ vm c B₀ hc_len hB₀ (fun k _ => by
        dsimp only [vm']; cases hni : natIdx? inner k.var with
        | none => exact bm (by omega) (biR (vm k.var))
        | some j => exact bm (by omega) (biS (bMxF (hmux_gate Γ k.var j hni hsub) hnK))) hcm)
  have hpos_fix : ∀ (Γ : List PForm) (d : QClause), d.length ≤ M → (∀ k ∈ d, k ∈ c) → (∀ x ∈ ieH base defs, x ∈ Γ) → BD
    Γ 4 (var wK) → BD Γ (6 * W) (qcp (d.map (qlm vF))) → BD Γ (10 ^ 34 * W ^ 10) (qcp (c.map (qlm vm'))) := fun Γ d
    hd_len hsub hhS hK hdfix => by
    have hs' := hsubst_mux Γ vF d (6 * W) hd_len (by omega) (fun k _ => by
      dsimp only [vF, vm']; cases hni : natIdx? inner k.var with
      | none => exact bm (by omega) (biR (vm k.var))
      | some j => exact bm (by omega) (biS (bMxT (hmux_gate Γ k.var j hni hhS) hK))) hdfix
    refine bm ?_ (bqW (c₂ := c.map (qlm vm')) (M := M) (by simp only [length_map]; exact hd_len)
      (by simp only [length_map]; exact hc_len) hs' fun q hq => by obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; exact mM (hsub
      k hk)); have hW24 := plR hW (by decide : 2 ≤ 4); have hW610 := plR hW (by decide : 6 ≤ 10)
    calc 20000 * W ^ 2 * (10 ^ 29 * W ^ 4 + 7 * W ^ 2) ≤ 20000 * W ^ 2 * (2 * 10 ^ 29 * W ^ 4) := mlL _ (by omega)
      _ = (20000 * 2 * 10 ^ 29) * W ^ 6 := by ring
      _ ≤ 10 ^ 34 * W ^ 10 := ml2 (by omega) hW610
  have heF : ∀ (d : QClause), d ∈ F → qlitNeg l ∉ d → OT base defs prev (qcp (d.map (qlm vm))) → ∃ bF : List
    IES, ieC hyps (p2d Φ) base defs prev bF = true ∧ OT base defs (ieR prev bF) (qcp ((rLt d l).map (qlm vF)))
    ∧ (∀ k < prev.length, (ieR prev bF).getD k bot = prev.getD k bot) ∧ ieS bF ≤ 10 ^ 34 * W ^ 10 := by
    intro d hdF hnld hd_on; let red := rLt d l
    have hd_len : d.length ≤ M := hFc d hdF; have hrL : red.length ≤ M := lT (lfLe _ _) hd_len
    have hrM : (qcp (red.map (qlm vF))).maxVarSucc ≤ base + defs.length := mvQC fun q hq => by
        obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; cases hni : natIdx? inner k.var with
        | none => simpa [qLitMapVar, vF, hni] using hdep.2.1 k.var (hFL d hdF k (mem_reduceLit.mp hk).1)
        | some j => have hj := (natIdx?_some_iff hni).1
                    have heq : (qlm vF k).var = base + off + 1 + j := by simp [qLitMapVar, vF, hni, wK]
                    rw [heq]; omega
    have hcond_bd : BD ([qClauseToPForm (d.map (qLitMapVar vm))] ++ hyps) (10 ^ 17 * W ^ 7)
        (cIm [(l.var, !l.sign)] (qcp (red.map (qlm vF)))) := by
      let Γc := clP (l.var, !l.sign) :: ([qClauseToPForm (d.map (qLitMapVar vm))] ++ hyps); have hcl_fs := fsCL l.var
        (!l.sign); have hcond_h : BD Γc 4 (clP (l.var, !l.sign)) := bm (by omega) (bh m0); have hd_h : BD Γc (6 * W)
        (qcp (d.map (qlm vm))) := bm (by have := fsQC (d.map (qlm vm)); simp at this; dsimp only [W]; omega) (bh (mC _
        m0))
      have hred_vm' : BD Γc (10 ^ 9 * W ^ 4) (qcp (red.map (qlm vm))) := by
        refine bm ?_ (brC hd_len hvm_u hd_h hcond_h)
        have : W ≤ W ^ 2 := by simpa [pow_one] using plR hW (by decide : 1 ≤ 2)
        exact lT (mlL _ (show 6 * W + 4000 * W ^ 2 ≤ 5000 * W ^ 2 by omega))
          (lT (le_of_eq (by ring : 10 ^ 5 * W ^ 2 * (5000 * W ^ 2) = (10 ^ 5 * 5000) * W ^ 4)) (mlR _ (by omega)))
      have hsub := bqS (vm₂ := vF) (B := 10 ^ 8) hrL hred_vm' fun k _ => by
        dsimp only [vF]; cases hni : natIdx? inner k.var with
        | none => exact bm (by omega) (biR (vm k.var))
        | some j =>
          obtain ⟨hj, heq⟩ := natIdx?_some_iff hni; have hax := axMem base defs (by omega : off + 1 + j < defs.length)
          rw [hdefFix j hj, List.get_eq_getElem, heq,
            show indExtAxiom (base + (off + 1 + j)) { conds := [(l.var, !l.sign)], body := var (vm k.var) } =
              (condLitToPForm (l.var, !l.sign)).imp ((var (wK + 1 + j)).iff (var (vm k.var))) by
              simp [indExtAxiom, condsImp, wK, Nat.add_assoc]] at hax
          exact bm (by simp only [PForm.iff, PForm.and, PForm.neg, formSize]; omega) (biS
            (bmp (bh (mC _ (mR _ (mL _ hax)))) hcond_h))
      refine bm ?_ (bc (by simp [condsImp]) (bded (clP (l.var, !l.sign)) hsub))
      have hW14 : W ≤ W ^ 4 := by simpa [pow_one] using plR hW (by decide : 1 ≤ 4)
      have hW41 := oP 4 W hW; have hW71 := oP 7 W hW
      have h1 : 10 ^ 9 * W ^ 4 + 10 ^ 8 + 1500 + 6 * M ≤ 2 * 10 ^ 9 * W ^ 4 := by dsimp only [W] at *; omega
      have h2 : 20000 * W ^ 3 * (10 ^ 9 * W ^ 4 + 10 ^ 8 + 1500 + 6 * M) + 1 ≤ 10 ^ 14 * W ^ 7 := by
        calc _ ≤ 20000 * W ^ 3 * (2 * 10 ^ 9 * W ^ 4) + W ^ 7 := Nat.add_le_add (mlL _ h1) hW71
          _ = (20000 * 2 * 10 ^ 9 + 1) * W ^ 7 := by ring
          _ ≤ 10 ^ 14 * W ^ 7 := mlR _ (by omega)
      exact lT (ml2 (mlL _ (by omega)) h2) (lT (le_of_eq
        (by ring : 64 * 5 * (10 ^ 14 * W ^ 7) = (64 * 5 * 10 ^ 14) * W ^ 7)) (mlR _ (by omega)))
    have hcO : ∀ ub ∈ [(l.var, !l.sign)], ub.1 ∈ (p2d Φ).univVars ∧ (qcp (red.map (qlm vF))).occursIn ub.1 =
      false ∧ ∀ v, (qcp (red.map (qlm vF))).occursIn v = true → ub.1 ∉ ieD (p2d Φ) base defs v := fun ub hub => by
      obtain rfl := mem_singleton.mp hub
      have hno : ∀ v, (qcp (red.map (qlm vF))).occursIn v = true → l.var ∉ ieD (p2d Φ) base defs v := fun v hv => by
        obtain ⟨q, hq, rfl⟩ := occQC hv; obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; have ⟨hkd, hkne⟩ := mem_reduceLit.mp hk;
          have hku : k.var ≠ l.var := fun he => (eq_or_eq_qlitNeg_of_var_eq he).elim hkne fun h => hnld (h ▸ hkd)
        dsimp only [qLitMapVar, vF]; cases hni : natIdx? inner k.var with
        | some j => exact hfN j (natIdx?_some_iff hni).1
        | none => intro hin; rcases hdep.2.2 k.var (hFL d hdF k hkd) l.var hu_mem hin with ⟨hqk, hlev⟩ | hkeq
                  · obtain ⟨j, hj⟩ := natIdx?_isSome_of_mem ((mInEx hN).mpr ⟨hqk, hlev⟩); rw [hni] at hj; cases hj
                  · exact hku hkeq
      refine ⟨hu_mem, ?_, hno⟩; cases ho : (qcp (red.map (qlm vF))).occursIn l.var with
      | false => rfl | true => exact absurd (smDepU hu_lt hu_mem) (hno l.var ho)
    exact otSC1 (n := 10) (C := 10 ^ 34) hge hhM prev htL htE (qcp (d.map (qlm vm))) (qcp (red.map (qlm
      vF))) hu_lt hd_on (by have := fsQC (d.map (qlm vm)); simp at this; omega) hrM
      (by have := fsQC (red.map (qlm vF)); simp at this; omega) hcO hcond_bd (by omega) (by omega) (by omega)
  have hfin := fun b0 ps hc0 hp0 hsz0 hplen hpfs hpon hpos hneg => otCS (wK := wK) (cB := 10 ^ 34) hhM prev b0 ps (qcp
    (c.map (qlm vm'))) (by omega) hc0 hp0 hsz0 hplen hpfs hpon hc'_max hc'_fs hpos hneg
  rcases hc_case with ⟨hcF, hc_on⟩ | rfl
  · by_cases hnlc : qlitNeg l ∈ c
    · refine hfin [] [qClauseToPForm (c.map (qLitMapVar vm))] rfl (fun _ _ => rfl) (zero_le _) (by simp)
        (fun _ hm => (mem_singleton.mp hm) ▸ by
          have := fsQC (c.map (qlm vm)); simp at this; omega)
        (fun _ hm => (mem_singleton.mp hm) ▸ hc_on) ?_ ?_
      · refine bm (ml2 (by omega) (plR hW (by decide : 9 ≤ 10))) (bqKO hFl hFc hc_len hcF hnlc (by omega) hdK
          hK_fs (fun _ h => mC _ (mR _ (mL _ h))) (bm (by simp [formSize]) (bh m0)) fun q hq => by
              obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; have hnin : k.var ∉ inner := fun hm => Nat.lt_asymm
                (levelOf_lt_of_mem_outerPart hk) ((mInEx hN).mp hm).2
              refine mem_map.mpr ⟨k, mem_of_mem_outerPart hk, ?_⟩
              simp only [qLitMapVar, vm', natIdx?_none_of_not_mem hnin])
      · exact hnB _ (6 * W) (fun _ h => mC _ (mR _ (mL _ h))) (bm (by simp only [PForm.neg, formSize]; omega) (bh m0))
          (bm (by have := fsQC (c.map (qlm vm)); simp at this; dsimp only [W]; omega) (bh (mC _ m0))) (by omega)
    · obtain ⟨bF, hcF', honF, hpF, hszF⟩ := heF c hcF hnlc hc_on
      let ps := [qClauseToPForm (c.map (qLitMapVar vm)), qClauseToPForm ((reduceLit c l).map (qLitMapVar vF))]
      refine hfin bF ps hcF' hpF hszF (by simp [ps]) (fun x hx => (mem_cons.mp hx).elim (· ▸ by
          have := fsQC (c.map (qlm vm)); simp at this; omega) fun hx' => by
          rw [mem_singleton.mp hx']; have := fsQC ((rLt c l).map (qlm vF))
          have hrl : (rLt c l).length ≤ M := lT (lfLe _ _) hc_len; simp at this; omega)
        (fun x hx => (mem_cons.mp hx).elim (· ▸ otM bF hpF hc_on) fun hx' => (mem_singleton.mp hx') ▸ honF) ?_ ?_
      · exact hpos_fix _ (rLt c l) (lT (lfLe _ _) hc_len) (fun k hk => (mem_reduceLit.mp hk).1)
          (fun _ h => mC _ (mR _ (mL _ h)))
          (bm (by simp only [formSize]; omega) (bh m0))
          (bm (by have := fsQC ((rLt c l).map (qlm vF)); have hrl : (rLt c l).length ≤ M := lT (lfLe _ _) hc_len
                  simp at this; dsimp only [W]; omega) (bh (mC _ (mC _ m0))))
      · exact hnB _ (6 * W) (fun _ h => mC _ (mR _ (mL _ h))) (bm (by simp only [PForm.neg, formSize]; omega) (bh m0))
          (bm (by have := fsQC (c.map (qlm vm)); simp at this; dsimp only [W]; omega) (bh (mC _ m0))) (by omega)
  · obtain ⟨bF, hcF', honF, hpF, hszF⟩ := heF C hCF hnlC hCo; let ps := [(var wK).neg.imp (qClauseToPForm
      ((reduceLit C l).map (qLitMapVar vm))), qClauseToPForm ((reduceLit C l).map (qLitMapVar vF))]
    refine hfin bF ps hcF' hpF hszF (by simp [ps]) (fun x hx => (mem_cons.mp hx).elim (· ▸ by
        have := fsQC ((rLt C l).map (qlm vm))
        simp [PForm.neg, formSize] at this ⊢; omega) fun hx' => by
        rw [mem_singleton.mp hx']; have := fsQC ((rLt C l).map (qlm vF)); simp at this; omega)
      (fun x hx => (mem_cons.mp hx).elim (· ▸ otM bF hpF hnegK_C) fun hx' => (mem_singleton.mp hx') ▸ honF) ?_ ?_
    · exact hpos_fix _ (rLt C l) hc_len (fun _ h => h) (fun _ h => mC _ (mR _ (mL _ h))) (bm
        (by simp only [formSize]; omega) (bh m0)) (bm
        (by have := fsQC ((rLt C l).map (qlm vF)); simp at this; dsimp only [W]; omega) (bh (mC _ (mC _ m0))))
    · exact hnB _ (20 * W)
        (fun _ h => mC _ (mR _ (mL _ h)))
        (bm (by simp only [PForm.neg, formSize]; omega) (bh m0))
        (bm (by have := fsQC ((rLt C l).map (qlm vm)); simp [PForm.neg, formSize] at this ⊢; dsimp only [W]; omega)
          (bmp (bh (mC _ m0)) (bh m0))) (le_refl _)
private theorem natIdx?_getElem_of_nodup : ∀ {xs : List Nat} (_hnd : xs.Nodup) {j : Nat} (hj : j < xs.length),
    natIdx? xs (xs.get ⟨j, hj⟩) = some j
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _) | _ :: _, _, 0, _ => by simp [natIdx?]
  | x :: xs, hN, j + 1, hj => by
      obtain ⟨hxn, hN'⟩ := List.nodup_cons.mp hN
      have hne : x ≠ xs.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := fun he => hxn (he ▸ List.get_mem _ _)
      dsimp only [natIdx?, List.get]; rw [beq_false_of_ne hne]; simp only [false_eq_true, ↓reduceIte]
      rw [natIdx?_getElem_of_nodup hN' (Nat.lt_of_succ_lt_succ hj)]; rfl
private theorem ndInEx {P : Prefix} (hN : (prefixVars P).Nodup) (u : Nat) : (inEx P u).Nodup := by
  have hsub : ∀ Q : Prefix, (Q.filterMap fun (q, y) =>
      if q == .exist && decide (levelOf P u < levelOf P y) then some y else none).Sublist (prefixVars Q) := by
    intro Q; induction Q with | nil => exact List.Sublist.slnil | cons p rest ih =>
      rcases p with ⟨q, y⟩; by_cases hc : (q == .exist && decide (levelOf P u < levelOf P y)) = true
      · simp only [List.filterMap_cons, hc, ↓reduceIte, prefixVars, map_cons]; exact List.Sublist.cons_cons y ih
      · simp only [List.filterMap_cons, hc, false_eq_true, ↓reduceIte, prefixVars, map_cons]; exact List.Sublist.cons y
          ih
  exact hN.sublist (hsub P)
private theorem geMid {α : Type} {L a b c : List α} {i : Nat} (hL : L = a ++ b ++ c) (hi : i < b.length) :
    L[a.length + i]'(by rw [hL]; simp; omega) = b[i]'hi := by
  subst hL; rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (Nat.le_add_right _ _)]; simp only
    [Nat.add_sub_cancel_left]
private theorem otQUA {Φ : PCNF} {P : Prefix} {base M off topIdx : Nat} {defs : List IED} {vm : Nat → Nat} {F : List
  QClause} {C : QClause} {l : QLit} (hge : dVB (p2d Φ) ≤ base) (hN : (prefixVars P).Nodup) (hhM : ∀ h ∈ ieH base defs ++
  dmP (p2d Φ), h.maxVarSucc ≤ base + defs.length) (hFl : F.length ≤ M) (hFc : ∀ D ∈ F, D.length ≤ M) (hFL : ∀ D ∈ F, ∀ k
  ∈ D, k.var < base) (hCL : ∀ k ∈ C, k.var < base) (hdep : QDI Φ P base defs vm) (hquP : quantOf P l.var = some .univ)
  (hu_mem : l.var ∈ (p2d Φ).univVars) (hCF : C ∈ F) (hnlC : qlitNeg l ∉ C) (hoff_bound : off + 1 + 2 * (inEx P
  l.var).length ≤ defs.length) (hdK : defs[off]'(by omega) = IndExtDef.mk [] (qKF P vm F l)) (hdefFix : ∀ (j : Nat) (hj
  : j < (inEx P l.var).length), defs[off + 1 + j]'(by omega) = IndExtDef.mk [(l.var, !l.sign)] (var (vm ((inEx P
  l.var).get ⟨j, hj⟩)))) (hdN : ∀ (j : Nat) (hj : j < (inEx P l.var).length), defs[off + 1 + (inEx P l.var).length +
  j]'(by omega) = IndExtDef.mk [] (((var (base + off)).and (var (base + off + 1 + j))).or (((var (base + off)).neg).and
  (var (vm ((inEx P l.var).get ⟨j, hj⟩)))))) (hfN : ∀ (j : Nat) (hj : j < (inEx P l.var).length), l.var ∉ ieD (p2d Φ)
  base defs (base + off + 1 + j)) (hK_fs : (qKF P vm F l).formSize ≤ 10 * (M + 1) ^ 2) (cs : List QClause) (prev : List
  PForm) (htL : topIdx < prev.length) (htE : prev.getD topIdx bot = top) (hcs : ∀ c ∈ cs, c ∈ F ∨ c = rLt C l) (hnegK :
  OT base defs prev ((var (base + off)).neg.imp (qcp ((rLt C l).map (qlm vm))))) (hFo : ∀ D ∈ F, OT base defs prev (qcp
  (D.map (qlm vm)))) :
    let hyps := ieH base defs ++ dmP (p2d Φ); let inner := inEx P l.var
    let vm' := fun v => match natIdx? inner v with | some j => base + off + 1 + inner.length + j | none => vm v
    ∃ blk : List IES, ieC hyps (p2d Φ) base defs prev blk = true ∧ (∀ c ∈ cs, OT base defs (ieR prev blk) (qcp (c.map
      (qlm vm')))) ∧ (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ cs.length * (10 ^ 51 *
      (M + 1) ^ 15) :=
  onTape_listForall (Φ := p2d Φ) (hyps := ieH base defs ++ dmP (p2d Φ)) (base := base) (defs := defs) (fun c => c ∈ F ∨
    c = rLt C l) (fun c => qcp (c.map (qlm fun v => match natIdx? (inEx P l.var) v with
      | some j => base + off + 1 + (inEx P l.var).length + j | none => vm v))) (10 ^ 51 * (M + 1) ^ 15)
    (fun p0 => topIdx < p0.length ∧ p0.getD topIdx bot = top ∧ OT base defs p0 ((var (base + off)).neg.imp (qcp ((rLt C
    l).map (qlm vm)))) ∧ ∀ D ∈ F, OT base defs p0 (qcp (D.map (qlm vm)))) (fun _ blk hp hI => ⟨by rw [irLen]; omega, (hp
    topIdx hI.1).trans hI.2.1, otM blk hp hI.2.2.1, fun D hD => otM blk hp (hI.2.2.2 D hD)⟩) (fun p0 c hI hc0 => otQUC
    hge hN hhM hFl hFc (hc0.elim (hFc c) fun he => he ▸ lT (lfLe _ _) (hFc C hCF)) hFL hCL hdep hquP hu_mem hCF hnlC
    hoff_bound hdK hdefFix hdN hfN hK_fs p0 hI.1 hI.2.1 hI.2.2.1 (hc0.elim (fun h => Or.inl ⟨h, hI.2.2.2 c h⟩) Or.inr)
    (hI.2.2.2 C hCF)) cs prev ⟨htL, htE, hnegK, hFo⟩ hcs
private theorem otQS {Φ : PCNF} {P : Prefix} {base M topIdx : Nat} {defs dFn : List IED} {vm : Nat → Nat} {F
  F' : List QClause} {s : QRATStep} (hge : dVB (p2d Φ) ≤ base) (heX : isExistPrefixExt Φ.qprefix P = true) (hN :
  (prefixVars P).Nodup) (hPl : ∀ p ∈ P, p.2 < base) (hhM : ∀ h ∈ ieH base dFn ++ dmP (p2d Φ), h.maxVarSucc ≤
  base + dFn.length) (hFL : ∀ c ∈ F, ∀ k ∈ c, k.var < base) (hFl : F.length ≤ M) (hFc : ∀ c ∈ F, c.length ≤
  M) (hs_lt : qSMV s ≤ base) (hs_sym : qSS s ≤ M) (hsa : s.apply P F = some F') (hdep : QDI Φ P base defs vm) (hpf
  : ∃ tail, dFn = (qSD P base F vm defs s).1 ++ tail) (prev : List PForm) (htL : topIdx < prev.length) (htE
  : prev.getD topIdx bot = top) (hFo : ∀ c ∈ F, OT base dFn prev (qcp (c.map (qlm vm)))) :
    let hyps := ieH base dFn ++ dmP (p2d Φ); let vm' := (qSD P base F vm defs s).2
    ∃ blk : List IES, ieC hyps (p2d Φ) base dFn prev blk = true ∧ (∀ c ∈ F', OT base dFn (ieR prev blk)
      (qcp (c.map (qlm vm')))) ∧ (∀ k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ 10 ^ 52 *
      (M + 1) ^ 17 := by
  set W := M + 1; have hW : 1 ≤ W := by omega
  have mkFmax : QDI Φ P base dFn vm → ∀ D ∈ F, (qcp (D.map (qlm vm))).maxVarSucc ≤ base + dFn.length := fun hd D
    hD => mvQC fun q hq => by obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; exact hd.2.1 k.var (hFL D hD k hk)
  cases s with
  | delete C =>
    dsimp only [QRATStep.apply] at hsa; injection hsa with hF'; subst hF'
    exact ⟨[], rfl, fun c hc => hFo c (mem_of_mem_erase hc), fun _ _ => rfl, zero_le _⟩
  | qratElim C l H =>
    dsimp only [QRATStep.apply] at hsa; split at hsa
    · injection hsa with hF'; subst hF'
      exact ⟨[], rfl, fun c hc => hFo c (mem_of_mem_erase hc), fun _ _ => rfl, zero_le _⟩
    · cases hsa
  | atAdd C hs =>
    dsimp only [QRATStep.apply] at hsa; split at hsa
    · rename_i hat; injection hsa with hF'; subst hF'; obtain ⟨tail, hta⟩ := hpf
      have hdepFin : QDI Φ P base dFn vm := hta ▸ qDIM hdep; have hhs_len : hs.length ≤ (hs.map (·.length +
        1)).sum := lSum List.length hs; have hCM : C.length + hs.length ≤ M := (by dsimp only [qSS] at hs_sym; omega);
        obtain ⟨blk, hck, hon, hpres, hsz⟩ := otAC hhM hFc (mkFmax hdepFin) hCM (fun k hk => hdepFin.2.1
        k.var (ltLe (p31 hk) (lT (le_max_left _ _) hs_lt))) prev hFo hat; refine ⟨blk,
        hck, fun c hc => (mem_append.mp hc).elim (fun h => otM blk hpres (hFo c h)) (fun h => (mem_singleton.mp h) ▸
        hon), hpres, ?_⟩
      calc ieS blk ≤ (hs.length + 1) * (10 ^ 16 * W ^ 6) := hsz
        _ ≤ W * (10 ^ 16 * W ^ 6) := mlR _ (by omega)
        _ = 10 ^ 16 * W ^ 7 := by ring
        _ ≤ 10 ^ 52 * W ^ 17 := ml2 (by omega) (plR hW (by decide : 7 ≤ 17))
    · cases hsa
  | univRed C l =>
    dsimp only [QRATStep.apply] at hsa; split at hsa
    · rename_i hcond; injection hsa with hF'; subst hF'
      simp only [and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcond;
        obtain ⟨⟨⟨hCF, hquP⟩, hnlC⟩, hurok⟩ := hcond; obtain ⟨tail, hta⟩ := hpf; have hdepFin : QDI Φ P base dFn
        vm := hta ▸ qDIM hdep; have hu_mem : l.var ∈ (p2d Φ).univVars := mPU.mpr ((qUExt heX hN l.var).mp hquP);
        have hu_lt : l.var < base := ltLe (ltVU hu_mem) hge; have hvm_u : vm l.var = l.var :=
        hdepFin.1 l.var (by rw [hquP]; intro h; cases h); let red := rLt C l; have hCl : C.length ≤ M := hFc C
        hCF
      have hrM : (qcp (red.map (qlm vm))).maxVarSucc ≤ base + dFn.length := mvQC fun q hq => by
          obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; exact hdepFin.2.1 k.var (hFL C hCF k (mem_reduceLit.mp hk).1)
      have hcond_bd : BD ([qClauseToPForm (C.map (qLitMapVar vm))] ++ (ieH base dFn ++ dmP (p2d Φ)))
          (10 ^ 12 * W ^ 4) (cIm [(l.var, !l.sign)] (qcp (red.map (qlm vm)))) := by
        have hcl_fs := fsCL l.var (!l.sign); have hded := bded (Γ := [qcp (C.map (qlm vm))] ++ (ieH base dFn ++ dmP (p2d
          Φ))) (clP (l.var, !l.sign)) (brC hCl hvm_u (bm (B₂ := 6 * W)
          (by have := fsQC (C.map (qlm vm)); simp at this; dsimp only [W]; omega) (bh (mC _ m0))) (bm (B₂ := 4)
          (by omega) (bh m0))); refine bm ?_ (bc (by simp [condsImp, red]) hded)
        have : W ≤ W ^ 2 := by simpa [pow_one] using plR hW (by decide : 1 ≤ 2)
        have hW41 := oP 4 W hW; have h1 : 10 ^ 5 * W ^ 2 * (6 * W + 4000 * W ^ 2) + 1 ≤ 10 ^ 9 * W ^ 4 := by
          exact lT (Nat.add_le_add (mlL _ (by omega)) hW41) (lT (le_of_eq
            (by ring : 10 ^ 5 * W ^ 2 * (5000 * W ^ 2) + W ^ 4 = (10 ^ 5 * 5000 + 1) * W ^ 4)) (mlR _ (by omega)))
        exact lT (ml2 (mlL _ (by omega)) h1) (lT (le_of_eq
          (by ring : 64 * 5 * (10 ^ 9 * W ^ 4) = (64 * 5 * 10 ^ 9) * W ^ 4)) (mlR _ (by omega)))
      have hcO : ∀ ub ∈ [(l.var, !l.sign)], ub.1 ∈ (p2d Φ).univVars ∧ (qcp (red.map (qlm vm))).occursIn ub.1 =
        false ∧ ∀ v, (qcp (red.map (qlm vm))).occursIn v = true → ub.1 ∉ ieD (p2d Φ) base dFn v := fun ub hub => by
        obtain rfl := mem_singleton.mp hub
        have hno : ∀ v, (qcp (red.map (qlm vm))).occursIn v = true →
            l.var ∉ ieD (p2d Φ) base dFn v := fun v hv => by
          obtain ⟨q, hq, rfl⟩ := occQC hv; obtain ⟨k, hk, rfl⟩ := mem_map.mp hq; have ⟨hkC, hkne⟩ := mem_reduceLit.mp
            hk; have hku : k.var ≠ l.var := fun he => (eq_or_eq_qlitNeg_of_var_eq he).elim hkne fun h => hnlC (h ▸ hkC)
          dsimp only [qLitMapVar]; intro hin
          rcases hdepFin.2.2 k.var (hFL C hCF k hkC) l.var hu_mem hin with ⟨hqk, hlev⟩ | hkeq
          · have hok := List.all_eq_true.mp hurok k hkC; simp only [hqk, beq_self_eq_true, Bool.not_true, Bool.false_or,
              decide_eq_true_eq] at hok; exact Nat.lt_asymm hlev hok
          · exact hku hkeq
        refine ⟨hu_mem, ?_, hno⟩; cases ho : (qcp (red.map (qlm vm))).occursIn l.var with
        | false => rfl | true => exact absurd (smDepU hu_lt hu_mem) (hno l.var ho)
      obtain ⟨blk, hck, hon, hpres, hsz⟩ := otSC1 (n := 17) (C := 10 ^ 52) hge hhM prev
        htL htE (qcp (C.map (qlm vm))) (qcp (red.map (qlm vm))) hu_lt
        (hFo C hCF) (by have := fsQC (C.map (qlm vm)); simp at this; omega) hrM
        (by have := fsQC (red.map (qlm vm))
            have hrl : red.length ≤ M := lT (lfLe _ _) hCl; simp at this; omega)
        hcO hcond_bd (by omega) (by omega) (by omega)
      exact ⟨blk, hck, fun c hc => (mem_append.mp hc).elim (fun h => otM blk hpres (hFo c h))
        (fun h => (mem_singleton.mp h) ▸ hon), hpres, hsz⟩
    · cases hsa
  | qratAdd C l H =>
    dsimp only [QRATStep.apply] at hsa; split at hsa
    · rename_i hcond; injection hsa with hF'; subst hF'
      simp only [and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond; obtain ⟨⟨_, hlC⟩, hqr⟩ := hcond; obtain ⟨tail,
        hta⟩ := hpf; dsimp only [qSD] at hta; let dK : IED := { conds := [], body := qKF P vm F l }
      let dX : IED := { conds := [], body := if l.sign then (var (vm l.var)).or (var (base + defs.length))
        else (var (vm l.var)).and (var (base + defs.length)).neg }
      have hta' : dFn = defs ++ [dK, dX] ++ tail := (by simpa [dK, dX, append_assoc] using hta); have hdepFin :
        QDI Φ P base dFn vm := (by simpa [append_assoc] using hta') ▸ qDIM hdep; have hK_fs : (qKF P vm F
        l).formSize ≤ 10 * W ^ 2 := (qKFP hdep hFL hFl hFc).2.1; have hoff1 : defs.length + 1 < dFn.length
        := (by rw [hta']; simp); have hdK : dFn[defs.length]'(by omega) = dK :=
        (by exact geMid hta' (i := 0) (by simp)); have hdefX : dFn[defs.length + 1]'hoff1 = dX :=
        (by exact geMid hta' (i := 1) (by simp)); have hCl : C.length ≤ M :=
        (by dsimp only [qSS] at hs_sym; omega); have hC_vm : ∀ k ∈ C, vm k.var < base + dFn.length := fun k hk =>
        hdepFin.2.1 k.var (ltLe (p31 hk) (lT (lT (le_max_left _ _) (le_max_left
        _ _)) hs_lt))
      have hHl : ∀ D ∈ F, (lookupHints H D).length ≤ M := fun D _ =>
        lT (lhLen H D) (by dsimp only [qSS] at hs_sym; omega)
      obtain ⟨b1, hc1, hon1, hp1, hz1⟩ := otQNK hhM hFl hFc (mkFmax hdepFin) hCl hC_vm hHl hqr
        (by omega) hdK hK_fs prev hFo; obtain ⟨b2, hc2, hon2, hp2, hz2⟩ := otQAA hhM hFl hFc hCl
        (fun D hD k hk => hdepFin.2.1 k.var (hFL D hD k hk)) hC_vm hlC hoff1 hdK hdefX hK_fs (F ++ [C]) (ieR prev
        b1) (fun c hc => (mem_append.mp hc).elim Or.inl (fun h => Or.inr (mem_singleton.mp h))) hon1 (fun D hD => otM b1
        hp1 (hFo D hD)); refine ⟨b1 ++ b2, by rw [icApp, hc1, Bool.true_and]; exact hc2, by rw [irApp]; exact hon2,
        fun k hk => by rw [irApp, hp2 k (by rw [irLen]; omega)]; exact hp1 k hk, ?_⟩; rw [indExtStepsSize_append]; have
        hW16 := plR hW (by decide : 16 ≤ 17); have h2 : ieS b2 ≤ 10 ^ 43 * W ^ 16 := lT hz2 (lT (mlR _
        (by simp; omega : (F ++ [C]).length ≤ W)) (by rw [show W * (10 ^ 43 * W ^ 15) = 10 ^ 43 * W ^ 16 by ring]));
        dsimp only [W] at *; omega
    · cases hsa
  | qratUniv C l H =>
    dsimp only [QRATStep.apply] at hsa; split at hsa
    · rename_i hcond; injection hsa with hF'; subst hF'
      simp only [and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
      obtain ⟨⟨⟨hCF, hquP⟩, hnlC⟩, hqr⟩ := hcond; obtain ⟨tail, hta⟩ := hpf; dsimp only [qSD] at hta
      let inner := inEx P l.var; let wK := base + defs.length; let dK : IED := { conds := [], body := qKF P vm F l }
      let fD := inner.map fun y => IndExtDef.mk [(l.var, !l.sign)] (var (vm y))
      let vF := fun v => match natIdx? inner v with | some j => wK + 1 + j | none => vm v
      let nD := inner.map fun y => IndExtDef.mk []
        (((var wK).and (var (vF y))).or (((var wK).neg).and (var (vm y))))
      have hta' : dFn = defs ++ ([dK] ++ fD ++ nD ++ tail) :=
        (by simpa [inner, wK, dK, fD, vF, nD, append_assoc] using hta); have hdepFin : QDI Φ P base
        dFn vm := hta' ▸ qDIM hdep; have hu_mem : l.var ∈ (p2d Φ).univVars := mPU.mpr ((qUExt heX hN l.var).mp
        hquP); have hK_fs : (qKF P vm F l).formSize ≤ 10 * W ^ 2 := (qKFP hdep hFL hFl hFc).2.1
      have hoff_b : defs.length + 1 + 2 * inner.length ≤ dFn.length := (by rw [hta']; simp [fD, nD]; omega)
      have hdK : dFn[defs.length]'(by omega) = dK := by
        have h1 : dFn = defs ++ [dK] ++ (fD ++ nD ++ tail) := by rw [hta']; simp [append_assoc]
        exact geMid h1 (i := 0) (by simp)
      have hdefFix : ∀ (j : Nat) (hj : j < inner.length), dFn[defs.length + 1 + j]'(by omega) =
          { conds := [(l.var, !l.sign)], body := var (vm (inner.get ⟨j, hj⟩)) } := fun j hj => by
        have h1 : dFn = (defs ++ [dK]) ++ fD ++ (nD ++ tail) := (by rw [hta']; simp [append_assoc]);
          have h2 := geMid h1 (i := j) (by simp [fD]; exact hj); simpa [fD, List.get_eq_getElem] using h2
      have hdN : ∀ (j : Nat) (hj : j < inner.length), dFn[defs.length + 1 + inner.length + j]'(by omega) =
          { conds := [], body := (((var wK).and (var (wK + 1 + j))).or
            (((var wK).neg).and (var (vm (inner.get ⟨j, hj⟩))))) } := fun j hj => by
        have h1 : dFn = (defs ++ [dK] ++ fD) ++ nD ++ tail := (by rw [hta']; simp [append_assoc]); have
          h2 := geMid h1 (i := j) (by simp [nD]; exact hj); have hni : natIdx? inner (inner[j]'hj) = some j :=
          (by simpa [List.get_eq_getElem] using natIdx?_getElem_of_nodup (ndInEx hN l.var) hj)
        have hlen : (defs ++ [dK] ++ fD).length + j = defs.length + 1 + inner.length + j := (by simp [fD]; omega)
        have h2' : dFn[defs.length + 1 + inner.length + j]'(by omega) = nD[j]'(by simp [nD]; exact hj) :=
          (by congr 1; exact hlen.symm : dFn[defs.length + 1 + inner.length + j]'_ = _).trans h2
        simpa [nD, vF, hni, List.get_eq_getElem] using h2'
      have hfN : ∀ (j : Nat) (hj : j < inner.length),
          l.var ∉ ieD (p2d Φ) base dFn (base + defs.length + 1 + j) := fun j hj hin => by
        rw [show dFn = (defs ++ [dK] ++ fD) ++ (nD ++ tail) by rw [hta']; simp [append_assoc],
          depAppL (pcnfToDQBF Φ) base _ _ (by simp [fD]; omega),
          show base + defs.length + 1 + j = base + (defs ++ [dK]).length + j by simp; omega] at hin
        have hnin := (depAppG fD (by simp [fD]; exact hj) (fun d hd => by
          obtain ⟨y, hy, rfl⟩ := mem_map.mp hd; have := hdep.2.1 y (hPl (.exist, y) (mQO ((mInEx hN).mp hy).1))
          simp [maxVarSucc]; omega) hin).2
        rw [show fD[j]'(by simp [fD]; exact hj) = IndExtDef.mk [(l.var, !l.sign)] (var (vm (inner[j]'hj))) by
          simp [fD]] at hnin; exact hnin (by simp)
      have hHl : ∀ D ∈ F, (lookupHints H D).length ≤ M := fun D _ =>
        lT (lhLen H D) (by dsimp only [qSS] at hs_sym; omega)
      obtain ⟨b1, hc1, hon1, hp1, hz1⟩ := otQNK hhM hFl hFc (mkFmax hdepFin) (lT (lfLe _ _) (hFc
        C hCF)) (fun k hk => hdepFin.2.1 k.var (hFL C hCF k (mem_reduceLit.mp hk).1)) hHl hqr (by omega) hdK
        hK_fs prev hFo; obtain ⟨b2, hc2, hon2, hp2, hz2⟩ := otQUA hge hN hhM hFl hFc hFL (hFL C
        hCF) hdepFin hquP hu_mem hCF hnlC hoff_b hdK hdefFix hdN hfN hK_fs (F ++ [reduceLit C l]) (ieR prev
        b1) (by rw [irLen]; omega) ((hp1 topIdx htL).trans htE) (fun c hc => (mem_append.mp hc).elim Or.inl (fun
        h => Or.inr (mem_singleton.mp h))) hon1 (fun D hD => otM b1 hp1 (hFo D hD)); refine ⟨b1 ++ b2,
        by rw [icApp, hc1, Bool.true_and]; exact hc2, by rw [irApp]; exact hon2, fun k hk =>
        by rw [irApp, hp2 k (by rw [irLen]; omega)]; exact hp1 k hk, ?_⟩; rw [indExtStepsSize_append]; have hW16 := plR
        hW (by decide : 16 ≤ 17); have h2 : ieS b2 ≤ 10 ^ 51 * W ^ 16 := lT hz2 (lT (mlR _
        (by simp; omega : (F ++ [reduceLit C l]).length ≤ W))
        (by rw [show W * (10 ^ 51 * W ^ 15) = 10 ^ 51 * W ^ 16 by ring])); dsimp only [W] at *; omega
    · cases hsa
private theorem otQR {Φ : PCNF} {P : Prefix} {base M topIdx : Nat} {dFn : List IED} (hge : dVB (p2d Φ) ≤ base) (heX :
  isExistPrefixExt Φ.qprefix P = true) (hN : (prefixVars P).Nodup) (hPl : ∀ p ∈ P, p.2 < base) (hPM : P.length ≤ M) (hhM
  : ∀ h ∈ ieH base dFn ++ dmP (p2d Φ), h.maxVarSucc ≤ base + dFn.length) : ∀ (steps : List QRATStep) (F Ffin : List
  QClause) (vm : Nat → Nat) (defs : List IED) (prev : List PForm), F.length + steps.length ≤ M → (∀ c ∈ F, ∀ k ∈ c,
  k.var < base) → (∀ c ∈ F, c.length ≤ M) → (∀ s ∈ steps, qSMV s ≤ base ∧ qSS s ≤ M) → runQRAT P F steps = some Ffin →
  ieV (p2d Φ) base defs = true → QDI Φ P base defs vm → dFn = qBD P base F vm defs steps → topIdx < prev.length →
  prev.getD topIdx bot = top → (∀ c ∈ F, OT base dFn prev (qcp (c.map (qlm vm)))) →
      let hyps := ieH base dFn ++ dmP (p2d Φ)
      ∃ blk : List IES, ieC hyps (p2d Φ) base dFn prev blk = true ∧ (∃ vmF : Nat → Nat, ∀ c ∈ Ffin, OT base
        dFn (ieR prev blk) (qcp (c.map (qlm vmF)))) ∧ ieS blk ≤ steps.length * (10 ^ 52 * (M + 1) ^ 17)
  | [], _, _, vm, _, _, _, _, _, _, hrun, _, _, _, _, _, hFo => by
      simp only [runQRAT, Option.some.injEq] at hrun; subst hrun; exact ⟨[], rfl, ⟨vm, hFo⟩, zero_le _⟩
  | s :: ss, F, Ffin, vm, defs, prev, hlen, hFL, hFc, hs_ok, hrun, hvl, hdep, hdefEq, htL, htE, hFo => by
      dsimp only [runQRAT] at hrun; cases happ : s.apply P F with
      | none => rw [happ] at hrun; cases hrun
      | some F' =>
        rw [happ] at hrun; have hs0 := hs_ok s m0
        have hsp := qSDS heX hN hPl hPM hFL (by simp at hlen; omega) hFc hs0.1 hs0.2 happ hvl hdep
        rcases hst : qSD P base F vm defs s with ⟨defs', vm'⟩; rw [hst] at hsp
        obtain ⟨_, hvl', hdep', _, hF'_lt, hF'_clen, hF'_len⟩ := hsp; have hbuild' : dFn = qBD P base F' vm' defs'
          ss := (by rw [hdefEq]; dsimp only [qBD]; rw [happ, hst]); have hpf' := (qBDS heX hN hPl hPM ss F' Ffin
          vm' defs' (by simp at hlen; omega) hF'_lt hF'_clen (fun t ht => hs_ok t (mC _ ht)) hrun hvl' hdep').1; obtain
          ⟨b1, hc1, hon1, hp1, hz1⟩ := otQS hge heX hN hPl hhM hFL (by simp at hlen; omega) hFc hs0.1
          hs0.2 happ hdep (by rw [hst, hbuild']; exact hpf') prev htL htE hFo; rw [hst] at hon1; obtain ⟨b2,
          hc2, hfin2, hz2⟩ := otQR hge heX hN hPl hPM hhM ss F' Ffin vm' defs' (ieR prev b1)
          (by simp at hlen; omega) hF'_lt hF'_clen (fun t ht => hs_ok t (mC _ ht)) hrun hvl' hdep' hbuild'
          (by rw [irLen]; omega) ((hp1 topIdx htL).trans htE) hon1; exact ⟨b1 ++ b2,
          by rw [icApp, hc1, Bool.true_and]; exact hc2, by rw [irApp]; exact hfin2,
          by rw [indExtStepsSize_append, length_cons, succ_mul]; omega⟩
private theorem otEM {Φ : PCNF} {base M : Nat} {defs : List IED} (hhM : ∀ h ∈ ieH base defs ++ dmP (p2d Φ),
  h.maxVarSucc ≤ base + defs.length) (hM : ∀ c ∈ Φ.matrix, c.length ≤ M) (cs : List QClause) (prev : List PForm) (hcs :
  ∀ c ∈ cs, c ∈ Φ.matrix) :
    let hyps := ieH base defs ++ dmP (p2d Φ)
    ∃ blk : List IES, ieC hyps (p2d Φ) base defs prev blk = true ∧ (∀ c ∈ cs, OT base defs (ieR prev blk) (qcp c)) ∧ (∀
      k < prev.length, (ieR prev blk).getD k bot = prev.getD k bot) ∧ ieS blk ≤ cs.length * (10000 * (M + 1)) :=
  onTape_listForall (Φ := p2d Φ) (hyps := ieH base defs ++ dmP (p2d Φ)) (base := base) (defs := defs) (· ∈ Φ.matrix) qcp
    (10000 * (M + 1)) (fun _ => True) (fun _ _ _ _ => trivial) (fun p0 c _ hcM => by
      have hmem : qcp c ∈ ieH base defs ++ dmP (p2d Φ) := mR _ (mM hcM); have hc_fs : (qcp c).formSize ≤ 6 * (M + 1) :=
        (by have := fsQC c; have := hM c hcM; omega); obtain ⟨blk, _, hc, _, hon, hp, hsz⟩ := otE0 (D := p2d Φ)
        hhM p0 (qcp c) (hhM _ hmem) (.hyp _ _ hmem) (6 * (M + 1)) hc_fs
      exact ⟨blk, hc, hon, hp, lT hsz (by omega)⟩) cs prev trivial hcs
private theorem qDII {Φ : PCNF} {P : Prefix} {base : Nat} (heX : isExistPrefixExt Φ.qprefix P = true) (hN :
  (prefixVars P).Nodup) : QDI Φ P base [] id := by
  refine ⟨fun _ _ => rfl, fun v hv => by simpa using hv, fun v hv u hu hin => ?_⟩
  dsimp only [id, indExtDeps, lookupIndExtDeps] at hin; simp only [hv, ↓reduceIte] at hin; by_cases he : v ∈ (p2d
    Φ).existVars
  · simp only [he, ↓reduceIte] at hin; simp only [pcnfToDQBF, mem_map, mem_filter] at hin; obtain ⟨⟨_, _⟩, ⟨_, hc⟩, rfl⟩
      := hin; exact Or.inl (lvExt heX hN (mPU.mp hu) (mPE.mp he) (of_decide_eq_true (and_eq_true_iff.mp hc).2))
  · simp only [he, ↓reduceIte, mem_singleton] at hin; exact Or.inr hin.symm
/-- **Polynomial Simulation (`ExtQRAT ≤_p IndExtFrege + ∀-red`, `Chew–Peitl '25`):**
Every `ExtQRAT` refutation `π` of a closed `PCNF` `Φ` translates into an `IndExtFrege + ∀-red`
refutation on `pcnfToDQBF Φ` via two-pass extension compilation (`QRATA` existential OR/AND-NOT
gates and `QRATU` conditioned universal-fixing + mux gates) with polynomial symbol size. -/
theorem extQRAT_p_simulated_by_indExtFrege {Φ : PCNF} (π : ExtQRATProof Φ) :
    ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤ 10 ^ 60 * (extQRATSymSize π) ^ 19 := by
  set M := extQRATSymSize π; set W := M + 1; set P := π.extPrefix; set base := qratBase Φ P π.steps
  have hge : dVB (p2d Φ) ≤ base := le_max_left _ _
  have hPl : ∀ p ∈ P, p.2 < base := fun p hp => by
    have haux : ∀ (Q : Prefix) (q : Quant × Nat), q ∈ Q → q.2 < Q.foldr (fun r a => max (r.2 + 1) a) 0 := by
      intro Q; induction Q with | nil => intro _ h; cases h | cons r rs ih =>
        intro q hq; rcases mem_cons.mp hq with rfl | hm
        { exact ltLe (Nat.lt_succ_self _) (le_max_left _ _) }; { exact ltLe (ih q hm) (le_max_right _ _) }
    exact ltLe (haux P p hp) (lT (le_max_left _ _) (le_max_right _ _))
  have hPM : P.length ≤ M := by dsimp only [M, P, extQRATSymSize]; omega
  have hmat_len : Φ.matrix.length ≤ (Φ.matrix.map (·.length + 1)).sum := lSum List.length Φ.matrix
  have hst_len : π.steps.length ≤ (π.steps.map qSS).sum := by
    induction π.steps with | nil => exact Nat.le_refl 0 | cons s ss ih =>
      have : 1 ≤ qSS s := by cases s <;> simp [qSS]
      simp only [length_cons, map_cons, sum_cons]; omega
  have hlen0 : Φ.matrix.length + π.steps.length ≤ M := (by dsimp only [M, extQRATSymSize]; omega); have hmat_lt : ∀ c ∈
    Φ.matrix, ∀ k ∈ c, k.var < base := fun c hc k hk => ltLe (lt_dqbfVarBound_of_mem_matrix (Φ := p2d Φ) hc hk) hge
  have hmat_clen : ∀ c ∈ Φ.matrix, c.length ≤ M := fun c hc => by
    have := mSum (fun d : QClause => d.length + 1) hc; dsimp only [M, extQRATSymSize]; omega
  have hsteps_ok : ∀ s ∈ π.steps, qSMV s ≤ base ∧ qSS s ≤ M := fun s hs =>
    ⟨p33 Φ P hs, by have := mSum qSS hs; dsimp only [M, extQRATSymSize]; omega⟩
  obtain ⟨Ffin, hrun, hnil⟩ := exists_of_qratRefutes π.refutes; set dFn := qBD P base Φ.matrix id [] π.steps; have
    hdep0 := qDII (base := base) π.prefix_ext π.prefix_nodup; have hbuild := qBDS π.prefix_ext π.prefix_nodup hPl hPM
    π.steps Φ.matrix Ffin id [] hlen0 hmat_lt hmat_clen hsteps_ok hrun rfl hdep0; have hExt : ieV (p2d Φ) base dFn =
    true := hbuild.2.1; have hhM := indExtHyps_and_matrix_maxVarSucc_le (p2d Φ) hge dFn hExt; obtain ⟨bTop,
    hTopPos, hTopChk, hTopLast, hTopSz⟩ := eTBS (p2d Φ) base hge dFn hhM; obtain ⟨bMat, hMatChk, hMatOn,
    hMatPres, hMatSz⟩ := otEM hhM hmat_clen Φ.matrix (ieR [] bTop) (fun _ h => h); have htL : bTop.length - 1
    < (ieR (ieR [] bTop) bMat).length := (by rw [irLen, irLen, length_nil, Nat.zero_add]; omega); have htE : (ieR
    (ieR [] bTop) bMat).getD (bTop.length - 1) bot = top := (hMatPres (bTop.length - 1)
    (by rw [irLen, length_nil, Nat.zero_add]; omega)).trans hTopLast
  have hF0_on : ∀ c ∈ Φ.matrix, OT base dFn (ieR (ieR [] bTop) bMat) (qcp (c.map (qlm id))) := fun c hc => by
      have hmap : ∀ d : QClause, d.map (qlm id) = d := fun d => by
        induction d with | nil => rfl | cons l ls ih => cases l; simp [qLitMapVar, ih]
      rw [hmap c]; exact hMatOn c hc
  obtain ⟨bRun, hRunChk, ⟨vmF, hFinOn⟩, hRunSz⟩ := otQR hge π.prefix_ext π.prefix_nodup hPl hPM hhM
    π.steps Φ.matrix Ffin id [] (ieR (ieR [] bTop) bMat) hlen0 hmat_lt hmat_clen hsteps_ok hrun rfl hdep0
    rfl htL htE hF0_on
  let out := bTop ++ bMat ++ bRun; have hall_chk : indExtStepsValid (p2d Φ) base dFn [] out = true :=
    (by rw [indExtStepsValid, icApp, icApp, irApp, hTopChk, hMatChk, hRunChk]; rfl); have hbot_on : OT base dFn (ieR
    [] out) bot := (by simpa only [out, irApp, map_nil, qClauseToPForm] using hFinOn [] hnil); obtain ⟨π', hπ'_sz⟩ :=
    exBot hge hExt hall_chk hbot_on (le_refl _); refine ⟨π', lT hπ'_sz ?_⟩; have hM1 : 1 ≤ M :=
    (by dsimp only [M, extQRATSymSize]; omega); have hW_le : W ≤ 2 * M := (by dsimp only [W]; omega); have hW17 : W ^ 17
    ≤ 2 ^ 17 * M ^ 17 := lT (plL hW_le 17) (by rw [show (2 * M) ^ 17 = 2 ^ 17 * M ^ 17 by ring])
  have hhyps_le : lFS (ieH base dFn) ≤ 1000 * M ^ 3 := by
    have h1 := hbuild.2.2; rw [show listFormSize (indExtHyps base []) = 0 from rfl, Nat.zero_add] at h1
    have hW2 : W ^ 2 ≤ 4 * M ^ 2 := lT (plL hW_le 2) (by rw [show (2 * M) ^ 2 = 4 * M ^ 2 by ring])
    have : M ≤ M ^ 2 := (by simpa [pow_one] using plR hM1 (by decide : 1 ≤ 2)); exact lT h1 (lT (ml2
      (by omega : π.steps.length ≤ M) (by omega : 30 * W ^ 2 + 200 * W ≤ 1000 * M ^ 2))
      (le_of_eq (by ring : M * (1000 * M ^ 2) = 1000 * M ^ 3)))
  have hmat_le : ieS bMat ≤ 20000 * M ^ 2 := lT hMatSz (lT (ml2 (show Φ.matrix.length ≤ M by omega) (show
    10000 * W ≤ 10000 * (2 * M) by omega)) (by rw [show M * (10000 * (2 * M)) = 20000 * M ^ 2 by ring])); have hrun_le :
    ieS bRun ≤ 2 ^ 17 * 10 ^ 52 * M ^ 18 := lT hRunSz (lT (ml2 (show π.steps.length ≤ M by omega) (mlL _
    hW17)) (by rw [show M * (10 ^ 52 * (2 ^ 17 * M ^ 17)) = 2 ^ 17 * 10 ^ 52 * M ^ 18 by ring])); have := plR hM1
    (by decide : 2 ≤ 19); have := plR hM1 (by decide : 3 ≤ 19); have := plR hM1 (by decide : 18 ≤ 19); have := oP 19 M
    hM1; rw [show indExtStepsSize out = indExtStepsSize bTop + indExtStepsSize bMat + indExtStepsSize bRun
    by simp only [out, indExtStepsSize_append]]; have := mlR (M ^ 19) (show 1000 + 100000 + 20000 + 2 ^ 17 * 10 ^ 52 + 1
    ≤ 10 ^ 60 by omega); omega
/-- **Polynomial Simulation (`QRAT ≤_p IndExtFrege + ∀-red`, `Chew–Peitl '25`):**
Every `QRAT` refutation `π` of a closed `PCNF` `Φ` lifts to an `ExtQRATProof` on the unchanged
prefix `Φ.qprefix` and therefore translates into an `IndExtFrege + ∀-red` refutation on
`pcnfToDQBF Φ` with polynomial symbol size. -/
theorem qrat_p_simulated_by_indExtFrege {Φ : PCNF} (π : QRATProof Φ) :
    ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤ 10 ^ 60 * (qratSymSize π) ^ 19 := by
  have hrefl : ∀ P : Prefix, isExistPrefixExt P P = true := fun P => (by induction P with | nil => rfl | cons _ _ ih =>
    simp [isExistPrefixExt, ih]); exact extQRAT_p_simulated_by_indExtFrege ⟨Φ.qprefix, Φ.wf_prefix, hrefl Φ.qprefix,
    π.steps, π.refutes⟩
/-! ## Section 5: Unified `9`-Way `IndExtFrege + ∀-red` Simulation Atlas -/
/-- **Unified `9`-Way `IndExtFrege + ∀-red` Simulation Atlas (`Chew–Peitl '25`):**
Assembles all `9` constructive polynomial simulations into dependency-isolated indicator-extension
Extended Frege with universal reduction (`QEF`, `DQ-Res`, `DQU-Res`, `Q-Res`, `QU-Res`,
`DQ-∀Exp+Res`, `∀Exp+Res`, `IR-calc`, and `ExtQRAT`/`QRAT`), together with unconditional soundness,
the Chew–Peitl '25 `u = b` guard necessity separation, the Beyersdorff–Blinkhorn–Peitl '20/'24
dependency-scheme hierarchy (`D^{imp} ⊂ D^{rrs} ⊂ D^{std}`), the Beyersdorff–Chew–Clymo–Mahajan
'19 bounded-alternation synthesis, and the Chew–Clymo '20 `QRAT+∀Exp` strategy-extraction hardness
theorem. -/
theorem indExtFrege_nine_way_simulation_atlas :
    -- (1) Nine polynomial simulations into `IndExtFrege + ∀-red`:
    ((∀ {Φ : PCNF} (π : QEFProof Φ), ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize = π.proofSize) ∧ (∀ {Φ : DQBF}
      (π : DQResProof Φ), ∃ π' : IndExtFregeProof Φ, π'.proofSize ≤ 400000000000000 * (dqresSymSize π) ^ 7 + 1) ∧ (∀ {Φ
      : DQBF} (π : DQUResProof Φ), ∃ π' : IndExtFregeProof Φ, π'.proofSize ≤ 400000000000000 * (dquresSymSize π) ^ 7 +
      1) ∧ (∀ {Φ : PCNF} (π : QResProof Φ), ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤ 400000000000000 *
      (qresSymSize π) ^ 7 + 1) ∧ (∀ {Φ : PCNF} (π : QUResProof Φ), ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize
      ≤ 400000000000000 * (quresSymSize π) ^ 7 + 1) ∧ (∀ {Φ : DQBF} (π : DQForallExpResProof Φ), ∃ π' : IndExtFregeProof
      Φ, π'.proofSize ≤ 30000000000000000 * (dqForallExpSymSize π) ^ 8 + 1) ∧ (∀ {Φ : PCNF} (π : ForallExpResProof Φ), ∃
      π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤ 30000000000000000 * (forallExpSymSize π) ^ 8 + 1) ∧ (∀ {Φ :
      PCNF} (π : IRCalcProof Φ), ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤ 10 ^ 30 * (irCalcSymSize π) ^
      12) ∧ (∀ {Φ : PCNF} (π : ExtQRATProof Φ), ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤ 10 ^ 60 *
      (extQRATSymSize π) ^ 19) ∧ (∀ {Φ : PCNF} (π : QRATProof Φ), ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤
      10 ^ 60 * (qratSymSize π) ^ 19)) ∧
    -- (2) Soundness & Chew–Peitl '25 `u = b` conditioning guard necessity:
    ((∀ {Φ : DQBF}, IndExtFregeProof Φ → DQBFFalse Φ) ∧ (∀ {Φ : PCNF}, IndExtFregeProof (pcnfToDQBF Φ) → evalPCNF Φ =
      false) ∧ (DQBFTrue guardWitnessDQBF ∧ (IndExtFregeProof guardWitnessDQBF → False) ∧ Nonempty
      (UnguardedIndExtFregeProof guardWitnessDQBF))) ∧
    -- (3) Strict dependency-scheme hierarchy `D^{imp} ⊂ D^{rrs} ⊂ D^{std}` (`BBP '20/'24`):
    ((0 ∈ depStd bbpDiffPCNF 3 ∧ 0 ∉ depRRS bbpDiffPCNF 3) ∧ (1 ∈ depRRS bbpDiffPCNF 3 ∧ 1 ∉ depImp bbpDiffPCNF 3) ∧ (∀
      {Φ : PCNF}, (QDResProof depImp Φ → evalPCNF Φ = false) ∧ (QDUResProof depImp Φ → evalPCNF Φ = false)) ∧ (∀ {D₁ D₂
      : DepScheme} {Φ : PCNF}, (∀ y u, u ∈ D₂ Φ y → u ∈ D₁ Φ y) → (∀ π : QDResProof D₁ Φ, ∃ π' : QDResProof D₂ Φ,
      π'.size = π.size) ∧ (∀ π : QDUResProof D₁ Φ, ∃ π' : QDUResProof D₂ Φ, π'.size = π.size))) ∧
    -- (4) Bounded-alternation mutual simulation vs unbounded separation (`BCCM '19`) & `QRAT` hardness (`CC '20`):
    ((∀ {Φ : PCNF}, IsPi3 Φ.qprefix → (∀ π : QResProof Φ, ∃ π' : ForallExpResProof Φ, π'.size ≤ π.size) ∧ (∀ π :
      ForallExpResProof Φ, ∃ π' : QResProof Φ, π'.size ≤ (Φ.qprefix.length + 1) * π.size + Φ.qprefix.length + 1)) ∧ (∀ n
      : Nat, (∃ π : QResProof (PNP.QBFStrategyAndSeparations.jmsPCNF n), π.size ≤ 7 * n + 1) ∧ (∀ π : ForallExpResProof
      (PNP.QBFStrategyAndSeparations.jmsPCNF n), 2 ^ n ≤ π.size)) ∧ (∀ (qs : List Bool) (f : FiniteSearch.Formula
      qs.length), evalPCNF (dualSwitchPCNF qs f) = false ∧ (∀ U : UnivStrategy (dualSwitchPCNF qs f), U.falsifies →
      U.resp 0 (fun _ => false) = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧ Nonempty (QRATExpProof (dualSwitchPCNF qs
      f)))) :=
  let b := boundedAlt_vs_unboundedAlt_synthesis
  ⟨⟨@qef_p_simulated_by_indExtFrege, @dqRes_p_simulated_by_indExtFrege, @dquRes_p_simulated_by_indExtFrege,
    @qRes_p_simulated_by_indExtFrege, @quRes_p_simulated_by_indExtFrege, @dqForallExpRes_p_simulated_by_indExtFrege,
    @forallExpRes_p_simulated_by_indExtFrege, @irCalc_p_simulated_by_indExtFrege, @extQRAT_p_simulated_by_indExtFrege,
    @qrat_p_simulated_by_indExtFrege⟩, ⟨@indExtFrege_sound, @indExtFrege_pcnf_sound, chewPeitl_guard_necessity⟩,
   ⟨bbp_scheme_strict_hierarchy.1, bbp_scheme_strict_hierarchy.2.1, fun {_} => ⟨qdres_schemes_sound.2.2.1,
    qdres_schemes_sound.2.2.2.2.2⟩, fun h => qdres_mono_deps_sim h⟩, ⟨fun h => b.1.2.2 h, fun n => ⟨b.2.2.2.2.1 n,
    b.2.2.2.2.2.1 n⟩, qrat_strategy_extraction_hardness_synthesis.2.2.2.2.2.2.2.2⟩⟩
/-! ## Section 6: QBF Space & Complexity-Barrier Bridges + Peano Capstone -/
/-- **Unconditional (Peano-Free) QBF Proof-Space & Barrier Bridge:**
Connects the `9`-way `IndExtFrege + ∀-red` simulation atlas to all `6` live `PNP` QBF proof-space
and complexity-barrier anchors (`QBFProofSpaceGrandAtlas`, `QBFQuantifierGatedSpaceLB`,
`QBFStrategyCapacitySpaceLB`, `QBFExistentialSpaceBridge`, `NaturalProofsBarrier`, and
`GrandBarrierSynthesis`) without invoking Peano arithmetic consistency. -/
theorem indExtFrege_qbf_space_barriers_bridge :
    -- (1) Universal QBF clause-space upper bounds (`QBFProofSpaceGrandAtlas`):
    ((∀ {Φ : PCNF}, evalPCNF Φ = false → ∃ π : PNP.QBFBlackboardSpaceCore.QResSpaceProof Φ, π.clauseSpace ≤
      PNP.QBFBlackboardSpaceCore.numExistVars Φ.qprefix + 2) ∧ (∀ {Φ : PCNF}, evalPCNF Φ = false → ∃ π :
      PNP.QBFBlackboardSpaceCore.ForallExpSpaceProof Φ, π.clauseSpace ≤ PNP.QBFBlackboardSpaceCore.numExistVars
      Φ.qprefix + 2)) ∧
    -- (2) Quantifier-gated & existential QBF space lower bounds (`PebXor`, `PHP`, `Tseitin`):
    ((∀ (h : Nat) (hh : 1 ≤ h) (π : PNP.QBFTreeStrahlerSpaceCore.TreeQResProof
      (PNP.QBFQuantifierGatedSpaceLB.qPebXorPCNF (PNP.treePebDAG h hh))), h / 2 ≤ π.strahlerSpace + 1) ∧ (∀ n : Nat, ∀ π
      : PNP.QBFBlackboardSpaceCore.QResSpaceProof (PNP.QBFQuantifierGatedSpaceLB.qPhpPCNF n), n ^ 2 / 4 ≤ π.totalSpace)
      ∧ (∀ (h : Nat) (hh : 1 ≤ h) (π : PNP.QBFTreeStrahlerSpaceCore.TreeQResProof (embedExistentialCNF (PNP.pebXorCNF
      (PNP.treePebDAG h hh)))), h / 2 ≤ π.strahlerSpace + 1) ∧ (∀ n : Nat, ∀ π :
      PNP.QBFBlackboardSpaceCore.QResSpaceProof (embedExistentialCNF (PNP.PigeonholeTreeResolution.phpCNF n)), n ^ 2 / 4
      ≤ π.totalSpace) ∧ (∀ (m : Nat) (hm : 1208 ≤ m), ∃ b : Fin (2 * m) → Bool, evalPCNF (embedExistentialCNF
      (PNP.AlgebraicVsSemiAlgebraicSpaceAtlas.expanderTseitin3CNF (PNP.ABSRWGenerator.explicitExpanderMat m)
      (PNP.ABSRWGenerator.explicitExpanderMat_exactRowWeight m (Nat.le_trans (Nat.le_add_right 8 1200) hm)) b)) =
      false)) ∧
    -- (3) Strategy-capacity space & length lower bounds (`Equality`, `KBKF`, `QParity`):
    ((∀ n : Nat, ∀ π : PNP.QBFBlackboardSpaceCore.QResSpaceProof (PNP.QBFSemanticHardFamilies.equalityQBF n), n ≤
      π.totalSpace ∧ 2 ^ n ≤ π.length) ∧ (∀ n : Nat, ∀ π : PNP.QBFBlackboardSpaceCore.QResSpaceProof
      (PNP.QBFStrategyAndSeparations.kbkfPCNF n), n + 1 ≤ π.totalSpace ∧ 2 ^ n ≤ π.length) ∧ (∀ n : Nat, ∀ π :
      PNP.QBFBlackboardSpaceCore.QResSpaceProof (qparityPCNF n), n + 1 ≤ π.totalSpace ∧ n + 1 ≤ π.maxWidth)) ∧
    -- (4) White-box non-extensionality, choice-free separations, & `7`-way `P ≠ NP` equivalence:
    ((∃ p₁ p₂ : BinaryMachine.Program, (∀ (x : BinaryMachine.Word) (m T : Nat) (w : BinaryMachine.Word), w.length = m →
      BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧ (∀ m : Nat, 1 ≤ m → ∀ T : Nat, ∃ w
      : BinaryMachine.Word, w.length = m ∧ BinaryMachine.evaluate p₁ w T = some true)) ∧
      (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧ ((¬SATCertificate.InP
      SATCertificate.satWord) ↔ (¬SATCertificate.satExists.Evalb (M := Nat) ![]))) :=
  let g := PNP.QBFProofSpaceGrandAtlas.qbf_proof_space_grand_atlas.1.1
  ⟨⟨fun h => let ⟨π, h1, _⟩ := g.1 h; ⟨π, h1⟩, fun h => let ⟨π, h1, _⟩ := g.2 h; ⟨π, h1⟩⟩,
   ⟨fun h hh π => (PNP.QBFQuantifierGatedSpaceLB.qPebXorPCNF_clauseSpace_lb h hh π).2,
    fun n => (PNP.QBFQuantifierGatedSpaceLB.qPhpPCNF_totalSpace_lb n).1,
    fun h hh => (PNP.QBFExistentialSpaceBridge.qbf_pebXor_tree_clauseSpace_lb h hh).1,
    fun n => (PNP.QBFExistentialSpaceBridge.qbf_php_totalSpace_lb n).1,
    fun m hm => let ⟨b, hev, _⟩ := PNP.QBFExistentialSpaceBridge.qbf_tseitin_space_lb m hm; ⟨b, hev⟩⟩,
   ⟨fun n π => let ⟨h1, _, h3⟩ := (PNP.QBFStrategyCapacitySpaceLB.equalityQBF_totalSpace_lb n).1 π; ⟨h1, h3⟩,
    fun n π => let ⟨h1, _, h3⟩ := (PNP.QBFStrategyCapacitySpaceLB.kbkf_totalSpace_and_exp_length_lb n).1 π; ⟨h1, h3⟩,
    fun n π => let ⟨h1, _, h3, _⟩ := PNP.QBFStrategyCapacitySpaceLB.qparity_totalSpace_and_length_lb n π; ⟨h1, h3⟩⟩,
   ⟨let ⟨p₁, p₂, h1, h2, _⟩ := PNP.NaturalProofsBarrier.compileTableauWord_non_extensional; ⟨p₁, p₂, h1, h2⟩,
     PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩
/-- **Final Peano-Conditional Capstone (`IndExtFrege + ∀-red` Atlas + `PNP` Barriers):**
Sole theorem in this file assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
uniting the unconditional `9`-way `IndExtFrege + ∀-red` simulation atlas and QBF proof-space
bridge with the Peano-conditional Natural Proofs hardness switch
(`switchedHardTable_genuinely_hard_in_nat`), PA unprovability
(`pa_cannot_prove_no_contradiction_trigger`), and four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`). -/
theorem indExtFrege_universal_simulation_and_barriers_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Full `9`-way `IndExtFrege + ∀-red` simulation atlas (`ExtQRAT`, `IR-calc`, guard):
    ((∀ {Φ : PCNF} (π : ExtQRATProof Φ), ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize ≤ 10 ^ 60 *
      (extQRATSymSize π) ^ 19) ∧ (∀ {Φ : PCNF} (π : IRCalcProof Φ), ∃ π' : IndExtFregeProof (pcnfToDQBF Φ), π'.proofSize
      ≤ 10 ^ 30 * (irCalcSymSize π) ^ 12) ∧ (DQBFTrue guardWitnessDQBF ∧ (IndExtFregeProof guardWitnessDQBF → False) ∧
      Nonempty (UnguardedIndExtFregeProof guardWitnessDQBF))) ∧
    -- (2) Peano-free QBF proof-space lower bounds & `7`-way `P ≠ NP` equivalence:
    ((∀ n : Nat, ∀ π : PNP.QBFBlackboardSpaceCore.QResSpaceProof (PNP.QBFQuantifierGatedSpaceLB.qPhpPCNF n), n ^ 2 / 4 ≤
      π.totalSpace) ∧ ((¬SATCertificate.InP SATCertificate.satWord) ↔ (¬SATCertificate.satExists.Evalb (M := Nat) ![])))
      ∧
    -- (3) Peano-conditional Natural Proofs hardness switch & PA unprovability:
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n → ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize (PNP.ConstructiveKarpLipton.evalTable
      n (PNP.NaturalProofsBarrier.switchedHardTable n S)) n S) ∧ (∀ K : Nat, FFL.FirstOrder.Arithmetic.Peano ⊢
      ∼PNP.FiniteObstruction.boundedProofLE K) ∧ (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.NaturalProofsBarrier.switchedGuardASTSentence) ∧ (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.NaturalProofsBarrier.switchedNonCollapsePiSentence)) ∧
    -- (4) Four-barrier & escape-route synthesis (`GrandBarrierSynthesis`):
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4)) :=
  let a := indExtFrege_nine_way_simulation_atlas; let b := indExtFrege_qbf_space_barriers_bridge
  let n := PNP.NaturalProofsBarrier.pa_cannot_prove_no_contradiction_trigger
  let g := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1
  ⟨⟨a.1.2.2.2.2.2.2.2.2.1, a.1.2.2.2.2.2.2.2.1, a.2.1.2.2⟩, ⟨b.2.1.2.1, b.2.2.2.2.2⟩,
   ⟨PNP.NaturalProofsBarrier.switchedHardTable_genuinely_hard_in_nat.2.2, n.1, n.2.1, n.2.2.2.1⟩,
   ⟨g.1.1, g.1.2.1, g.1.2.2.1, g.1.2.2.2.1, g.1.2.2.2.2.1⟩⟩

end PNP.IndExtFregeUniversalRedSimulationAtlas
