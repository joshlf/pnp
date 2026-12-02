/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HajosCalculusCore
import PNP.ExtendedFregeSimulatesHajos
import PNP.HajosSimulatesExtendedFrege
import PNP.ExtendedResEquivEF
import PNP.ExtendedAndSubstitutionFregeEquiv
import PNP.PKFregeToFregeCompiler
import PNP.FregeTreeAndDepthCore
import PNP.FregeTreeAndLogDepthEquiv
import PNP.BonetPitassiRazFregeBarrier
import PNP.GraphColoringProofComplexityAtlas
import PNP.OptimalProofSystems

/-!
# Grand Atlas: Graph `3`-Colorability, Hajós Calculus `≡_p EF`, and Cryptographic Non-Interpolation

This capstone module unites the Pitassi–Urquhart (*SIAM J. Discrete Math.* 8(3):464–483, 1995)
formalization of Hajós's 1961 graph-theoretic proof calculus (`PNP.HajosCalculusCore`,
`PNP.ExtendedFregeSimulatesHajos`, `PNP.HajosSimulatesExtendedFrege`) with the broader
propositional proof-complexity landscape:

1. **Unconditional `ER` & Hajós Simulation of Unrestricted `DAGFrege` (`Section 1`):**
   - Hash-consed Tseitin compilation `dagFregeToER : DAGFregeProof (.neg (cnfToBalBForm cnf)) →
     ERProof cnf` over the 13-schema Hilbert `BForm` Frege calculus (`PNP.FregeTreeAndDepthCore`),
     proving `er_p_simulates_dagFrege : PSimulates erSystem dagFregeCNFSystem`.
   - Composing with `ef_p_simulates_er` and `hajos_p_simulates_er` yields unconditional polynomial
     simulations `ef_p_simulates_dagFrege`, `hajos_p_simulates_dagFrege`,
     `hajos_p_simulates_treeFrege`, `hajos_p_simulates_pkFrege`, and `hajos_p_simulates_dagRes`.
2. **Diffie–Hellman Cryptographic Non-Interpolation Barrier for Hajós, `ER`, and `EF` (`Section 2`):**
   - Composing `hajos_p_simulates_dagFrege` / `er_p_simulates_dagFrege` / `ef_p_simulates_dagFrege`
     with `BonetPitassiRazFregeBarrier.frege_proves_dh_split_poly_size` yields polynomial-size
     refutations of `dhSplitCNF` in Hajós, `ER`, and `EF` (`hajos_proves_dh_split_poly_size`).
   - Applying `dh_poly_refutation_and_interpolation_breaks_dh` proves unconditionally that
     `DiffieHellmanBitHardness` rules out polynomial feasible interpolation for `hajosCNFSystem`,
     `erSystem`, and `efSymbolSystem` (`hajos_non_interpolation_barrier`,
     `er_non_interpolation_barrier`, `ef_non_interpolation_barrier`).
3. **Grand Graph-Coloring & Hajós–`EF` Proof-Complexity Atlas (`Section 3`):**
   - Bundles Hajós soundness and completeness (`hajos_sound_and_complete`), bidirectional
     Pitassi–Urquhart simulations (`er_p_simulates_hajos`, `ef_p_simulates_hajos`,
     `hajos_p_simulates_er`, `hajos_p_simulates_ef`), the full Extended Frege equivalence cluster
     (`ER ≡_p EF ≡_p SF ≡_p SF₀₁ ≡_p CF`), `PK-Frege`/`DAGFrege`/`TreeFrege` simulations, the
     Beame–Culberson–Mitchell–Moore `2^{Ω(n)}` Resolution/TreeRes/CDCL random `3`-coloring lower
     bounds (`PNP.GraphColoringProofComplexityAtlas`), the Diffie–Hellman non-interpolation
     barrier, and Cook–Reckhow `efRefutationVerifier` acceptance & `NP = coNP` characterization
     (`PNP.OptimalProofSystems`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.GraphColoringAndHajosEFAtlas

open PNP.FiniteSearch (Assignment)
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause
open PNP.BussFregePHP (PSimulates cnfSize length_lt_cnfSize cnfSize_append pkFregeSystem)
open PNP.ExtendedResAndPR
open PNP.ExtendedAndSubstitutionFrege
open PNP.PKFregeToFregeCompiler
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.BonetPitassiRazModExpLaws (barSzN bprW)
open PNP.BonetPitassiRazRepSqProof (padVarVec maxSz_padVarVec)
open PNP.BonetPitassiRazFregeBarrier
open PNP.GraphColoringProofComplexityAtlas
open PNP.OptimalProofSystems
open PNP.HajosCalculus
open PNP.HajosEF

/-! ## Section 1: Unconditional `ER`, `EF`, and Hajós Simulation of `DAGFrege` (`BForm`) -/

private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)

private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

/-- Linear search for an existing `RawGate` in `raw` starting at offset `i`. -/
private def findBGate (g : RawGate) : Nat → List RawGate → Option Nat
  | _, [] => none
  | i, x :: xs => if x = g then some i else findBGate g (i + 1) xs

private theorem findBGate_some {g : RawGate} :
    ∀ {i r : Nat} {xs : List RawGate},
      findBGate g i xs = some r → i ≤ r ∧ r < i + xs.length ∧ xs[r - i]? = some g
  | _, _, [], h => by cases h
  | i, r, x :: xs, h => by
      dsimp only [findBGate] at h
      by_cases hx : x = g
      · rw [ite_pos_eq hx] at h; injection h with hr; subst hr
        exact ⟨Nat.le_refl _, by rw [List.length_cons]; omega, by
          rw [Nat.sub_self, List.getElem?_cons_zero, hx]⟩
      · rw [ite_neg_eq hx] at h
        obtain ⟨h1, h2, h3⟩ := findBGate_some h
        exact ⟨by omega, by rw [List.length_cons]; omega, by
          rw [show r - i = (r - (i + 1)) + 1 by omega, List.getElem?_cons_succ]; exact h3⟩

private theorem findBGate_prefix {g : RawGate} :
    ∀ {i r : Nat} {xs : List RawGate} (ys : List RawGate),
      findBGate g i xs = some r → findBGate g i (xs ++ ys) = some r
  | _, _, [], _, h => by cases h
  | i, r, x :: xs, ys, h => by
      dsimp only [findBGate, List.cons_append] at h ⊢
      by_cases hx : x = g
      · rw [ite_pos_eq hx] at h ⊢; exact h
      · rw [ite_neg_eq hx] at h ⊢; exact findBGate_prefix ys h

private theorem findBGate_append_self {g : RawGate} :
    ∀ {i : Nat} {xs : List RawGate},
      findBGate g i xs = none → findBGate g i (xs ++ [g]) = some (i + xs.length)
  | i, [], _ => by
      dsimp only [List.nil_append, findBGate, List.length_nil]
      rw [ite_pos_eq rfl, Nat.add_zero]
  | i, x :: xs, h => by
      dsimp only [findBGate, List.cons_append] at h ⊢
      by_cases hx : x = g
      · rw [ite_pos_eq hx] at h; cases h
      · rw [ite_neg_eq hx] at h ⊢
        rw [findBGate_append_self h, List.length_cons]
        exact congrArg some (by omega)

/-- Hash-consing allocator for a single `RawGate` in `raw`. -/
private def ensureBGate (g : RawGate) (raw : List RawGate) : List RawGate × Nat :=
  match findBGate g 0 raw with
  | some r => (raw, r)
  | none => (raw ++ [g], raw.length)

private theorem ensureBGate_spec (n : Nat) (g : RawGate) (raw : List RawGate)
    (hVal : rawListValid n 0 raw = true)
    (hg1 : g.1.1 < n + raw.length) (hg2 : g.2.1 < n + raw.length) :
    let res := ensureBGate g raw
    (∃ sfx, res.1 = raw ++ sfx ∧ sfx.length ≤ 1) ∧
    rawListValid n 0 res.1 = true ∧
    res.2 < res.1.length ∧
    findBGate g 0 res.1 = some res.2 := by
  dsimp only [ensureBGate]
  cases hf : findBGate g 0 raw with
  | some r =>
      obtain ⟨_, hlt, _⟩ := findBGate_some hf
      rw [Nat.zero_add] at hlt
      exact ⟨⟨[], (List.append_nil raw).symm, Nat.zero_le _⟩, hVal, hlt, hf⟩
  | none =>
      refine ⟨⟨[g], rfl, Nat.le_refl 1⟩, ?_, ?_, ?_⟩
      · rw [rawListValid_append, hVal, Bool.true_and, Nat.zero_add]
        simp only [rawListValid, rawGateValid, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hg1, hg2⟩
      · rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _
      · have hap := findBGate_append_self hf; rwa [Nat.zero_add] at hap

private def evalBin (n : Nat) (raw : List RawGate) (mkG : RawWire → RawWire → RawGate)
    (pol : Bool) (o1 o2 : Option RawWire) : Option RawWire :=
  match o1, o2 with
  | some w1, some w2 => (findBGate (mkG w1 w2) 0 raw).map fun idx => (n + idx, pol)
  | _, _ => none

/-- Deterministic Tseitin wire lookup for a `BForm` relative to a hash-consed gate table `raw`. -/
private def evalBWire (n : Nat) (raw : List RawGate) : BForm → Option RawWire
  | .var i => some (if i < n then (i, true) else wFalse n)
  | .bot => some (wFalse n)
  | .top => some (wTrue n)
  | .neg φ => (evalBWire n raw φ).map negRawWire
  | .and φ ψ => evalBin n raw (fun a b => (a, b)) true (evalBWire n raw φ) (evalBWire n raw ψ)
  | .or φ ψ => evalBin n raw (fun a b => (negRawWire a, negRawWire b)) false (evalBWire n raw φ) (evalBWire n raw ψ)
  | .imp φ ψ => evalBin n raw (fun a b => (a, negRawWire b)) false (evalBWire n raw φ) (evalBWire n raw ψ)

private theorem evalBin_append {n : Nat} {raw : List RawGate} (sfx : List RawGate)
    {mkG : RawWire → RawWire → RawGate} {pol : Bool} {o1 o2 o1' o2' : Option RawWire} {w : RawWire}
    (h1 : ∀ a, o1 = some a → o1' = some a) (h2 : ∀ b, o2 = some b → o2' = some b)
    (h : evalBin n raw mkG pol o1 o2 = some w) : evalBin n (raw ++ sfx) mkG pol o1' o2' = some w := by
  dsimp only [evalBin] at h ⊢
  cases ho1 : o1 with
  | none => rw [ho1] at h; cases h
  | some w1 =>
      cases ho2 : o2 with
      | none => rw [ho1, ho2] at h; cases h
      | some w2 =>
          rw [ho1, ho2] at h; rw [h1 w1 ho1, h2 w2 ho2]; dsimp only at h ⊢
          cases hf : findBGate (mkG w1 w2) 0 raw with
          | none => rw [hf] at h; cases h
          | some idx => rw [hf] at h; rw [findBGate_prefix sfx hf]; exact h

private theorem evalBWire_append {n : Nat} {raw : List RawGate} (sfx : List RawGate) :
    ∀ {φ : BForm} {w : RawWire}, evalBWire n raw φ = some w → evalBWire n (raw ++ sfx) φ = some w
  | .var _, _, h | .bot, _, h | .top, _, h => h
  | .neg φ, w, h => by
      dsimp only [evalBWire] at h ⊢
      cases h1 : evalBWire n raw φ with
      | none => rw [h1] at h; cases h
      | some w1 => rw [h1] at h; rw [evalBWire_append sfx h1]; exact h
  | .and _ _, _, h | .or _ _, _, h | .imp _ _, _, h =>
      evalBin_append sfx (fun _ => evalBWire_append sfx) (fun _ => evalBWire_append sfx) h

/-- Pass 1: hash-consing Tseitin gate compiler for a single `BForm`. -/
private def compileBFormGates (n : Nat) (raw : List RawGate) : BForm → List RawGate × RawWire
  | .var i => (raw, if i < n then (i, true) else wFalse n)
  | .bot => (raw, wFalse n)
  | .top => (raw, wTrue n)
  | .neg φ => let r := compileBFormGates n raw φ; (r.1, negRawWire r.2)
  | .and φ ψ =>
      let r1 := compileBFormGates n raw φ; let r2 := compileBFormGates n r1.1 ψ
      let r3 := ensureBGate (r1.2, r2.2) r2.1; (r3.1, (n + r3.2, true))
  | .or φ ψ =>
      let r1 := compileBFormGates n raw φ; let r2 := compileBFormGates n r1.1 ψ
      let r3 := ensureBGate (negRawWire r1.2, negRawWire r2.2) r2.1; (r3.1, (n + r3.2, false))
  | .imp φ ψ =>
      let r1 := compileBFormGates n raw φ; let r2 := compileBFormGates n r1.1 ψ
      let r3 := ensureBGate (r1.2, negRawWire r2.2) r2.1; (r3.1, (n + r3.2, false))

private theorem compileBin_spec {n : Nat} {raw : List RawGate} {φ ψ : BForm}
    (mkG : RawWire → RawWire → RawGate) (pol : Bool)
    (hmk : ∀ a b, (mkG a b).1.1 = a.1 ∧ (mkG a b).2.1 = b.1)
    (h1 : let r1 := compileBFormGates n raw φ
      (∃ sfx, r1.1 = raw ++ sfx ∧ sfx.length ≤ φ.bSize) ∧ rawListValid n 0 r1.1 = true ∧
      r1.2.1 < n + r1.1.length ∧ evalBWire n r1.1 φ = some r1.2)
    (h2 : ∀ (r : List RawGate), 1 ≤ r.length → rawListValid n 0 r = true →
      let r2 := compileBFormGates n r ψ
      (∃ sfx, r2.1 = r ++ sfx ∧ sfx.length ≤ ψ.bSize) ∧ rawListValid n 0 r2.1 = true ∧
      r2.2.1 < n + r2.1.length ∧ evalBWire n r2.1 ψ = some r2.2)
    (hPos : 1 ≤ raw.length) :
    let r1 := compileBFormGates n raw φ; let r2 := compileBFormGates n r1.1 ψ
    let r3 := ensureBGate (mkG r1.2 r2.2) r2.1
    (∃ sfx, r3.1 = raw ++ sfx ∧ sfx.length ≤ φ.bSize + ψ.bSize + 1) ∧
    rawListValid n 0 r3.1 = true ∧ (n + r3.2) < n + r3.1.length ∧
    evalBin n r3.1 mkG pol (evalBWire n r3.1 φ) (evalBWire n r3.1 ψ) = some (n + r3.2, pol) := by
  obtain ⟨⟨s1, hs1, hsl1⟩, hv1, hlt1, hev1⟩ := h1
  have hPos1 : 1 ≤ (compileBFormGates n raw φ).1.length := by rw [hs1, List.length_append]; omega
  obtain ⟨⟨s2, hs2, hsl2⟩, hv2, hlt2, hev2⟩ := h2 _ hPos1 hv1
  have hm := hmk (compileBFormGates n raw φ).2 (compileBFormGates n (compileBFormGates n raw φ).1 ψ).2
  have hg1 : (mkG (compileBFormGates n raw φ).2
      (compileBFormGates n (compileBFormGates n raw φ).1 ψ).2).1.1 <
      n + (compileBFormGates n (compileBFormGates n raw φ).1 ψ).1.length := by
    rw [hm.1, hs2, List.length_append]; omega
  have hg2 : (mkG (compileBFormGates n raw φ).2
      (compileBFormGates n (compileBFormGates n raw φ).1 ψ).2).2.1 <
      n + (compileBFormGates n (compileBFormGates n raw φ).1 ψ).1.length := by rw [hm.2]; exact hlt2
  obtain ⟨⟨s3, hs3, hsl3⟩, hv3, hlt3, hf3⟩ := ensureBGate_spec n _ _ hv2 hg1 hg2
  refine ⟨⟨s1 ++ s2 ++ s3, by rw [hs3, hs2, hs1]; simp only [List.append_assoc],
    by rw [List.length_append, List.length_append]; omega⟩, hv3, by omega, ?_⟩
  have he1 : evalBWire n (ensureBGate (mkG (compileBFormGates n raw φ).2
      (compileBFormGates n (compileBFormGates n raw φ).1 ψ).2)
      (compileBFormGates n (compileBFormGates n raw φ).1 ψ).1).1 φ =
      some (compileBFormGates n raw φ).2 := by rw [hs3, hs2]; exact evalBWire_append s3 (evalBWire_append s2 hev1)
  have he2 : evalBWire n (ensureBGate (mkG (compileBFormGates n raw φ).2
      (compileBFormGates n (compileBFormGates n raw φ).1 ψ).2)
      (compileBFormGates n (compileBFormGates n raw φ).1 ψ).1).1 ψ =
      some (compileBFormGates n (compileBFormGates n raw φ).1 ψ).2 := by rw [hs3]; exact evalBWire_append s3 hev2
  dsimp only [evalBin]; rw [he1, he2]; dsimp only; rw [hf3]; rfl

private theorem compileBFormGates_spec (n : Nat) (raw : List RawGate) (φ : BForm)
    (hPos : 1 ≤ raw.length) (hVal : rawListValid n 0 raw = true) :
    let res := compileBFormGates n raw φ
    (∃ sfx, res.1 = raw ++ sfx ∧ sfx.length ≤ φ.bSize) ∧
    rawListValid n 0 res.1 = true ∧
    res.2.1 < n + res.1.length ∧
    evalBWire n res.1 φ = some res.2 := by
  induction φ generalizing raw with
  | var i =>
      refine ⟨⟨[], (List.append_nil raw).symm, by simp [BForm.bSize]⟩, hVal, ?_, rfl⟩
      dsimp only [compileBFormGates]; split_ifs <;> dsimp only [wFalse] <;> omega
  | bot => exact ⟨⟨[], (List.append_nil raw).symm, by simp [BForm.bSize]⟩, hVal,
      by dsimp [compileBFormGates, wFalse]; omega, rfl⟩
  | top => exact ⟨⟨[], (List.append_nil raw).symm, by simp [BForm.bSize]⟩, hVal,
      by dsimp [compileBFormGates, wTrue]; omega, rfl⟩
  | neg φ ih =>
      obtain ⟨⟨s, hs, hsl⟩, hv, hlt, hev⟩ := ih raw hPos hVal
      exact ⟨⟨s, hs, by dsimp [BForm.bSize]; omega⟩, hv, hlt,
        by dsimp only [compileBFormGates, evalBWire]; rw [hev]; rfl⟩
  | and φ ψ ih1 ih2 =>
      exact compileBin_spec (fun a b => (a, b)) true (fun _ _ => ⟨rfl, rfl⟩) (ih1 raw hPos hVal) ih2 hPos
  | or φ ψ ih1 ih2 =>
      exact compileBin_spec (fun a b => (negRawWire a, negRawWire b)) false
        (fun _ _ => ⟨rfl, rfl⟩) (ih1 raw hPos hVal) ih2 hPos
  | imp φ ψ ih1 ih2 =>
      exact compileBin_spec (fun a b => (a, negRawWire b)) false
        (fun _ _ => ⟨rfl, rfl⟩) (ih1 raw hPos hVal) ih2 hPos

/-- Compile a list of `BForm` lines sequentially into `raw`. -/
private def compileBFormList (n : Nat) (raw : List RawGate) : List BForm → List RawGate
  | [] => raw
  | φ :: rest => compileBFormList n (compileBFormGates n raw φ).1 rest

private theorem compileBFormList_spec (n : Nat) (raw : List RawGate) (fs : List BForm)
    (hPos : 1 ≤ raw.length) (hVal : rawListValid n 0 raw = true) :
    let raw' := compileBFormList n raw fs
    (∃ sfx, raw' = raw ++ sfx ∧ sfx.length ≤ (fs.map BForm.bSize).sum) ∧
    rawListValid n 0 raw' = true ∧
    (∀ φ ∈ fs, ∃ w, evalBWire n raw' φ = some w) := by
  induction fs generalizing raw with
  | nil => exact ⟨⟨[], (List.append_nil raw).symm, Nat.zero_le _⟩, hVal, fun _ h => by cases h⟩
  | cons φ rest ih =>
      obtain ⟨⟨s1, hs1, hsl1⟩, hv1, _, hev1⟩ := compileBFormGates_spec n raw φ hPos hVal
      have hPos1 : 1 ≤ (compileBFormGates n raw φ).1.length := by rw [hs1, List.length_append]; omega
      obtain ⟨⟨s2, hs2, hsl2⟩, hv2, hall2⟩ := ih _ hPos1 hv1
      refine ⟨⟨s1 ++ s2, by dsimp only [compileBFormList]; rw [hs2, hs1, List.append_assoc],
        by rw [List.length_append]; simp only [List.map_cons, List.sum_cons]; omega⟩, hv2, fun ψ hψ => ?_⟩
      rcases List.mem_cons.mp hψ with rfl | hmem
      · exact ⟨(compileBFormGates n raw ψ).2,
          by dsimp only [compileBFormList]; rw [hs2]; exact evalBWire_append s2 hev1⟩
      · exact hall2 ψ hmem

/-! ### Pass 2: Resolution Helpers for Tseitin `BForm` Gates, 13 Hilbert Axioms, and `cnfToBalBForm` -/

private theorem rawWireToLit_wFalse_neg {n K : Nat} (hN : 0 < n + K) :
    (rawWireToLit hN (wFalse n)).neg = rawWireToLit hN (wTrue n) := by rw [← rawWireToLit_neg]; rfl

private structure BinWires (n : Nat) (raw : List RawGate) (φ ψ : BForm) where
  w1 : RawWire
  w2 : RawWire
  h1 : evalBWire n raw φ = some w1
  h2 : evalBWire n raw ψ = some w2

private def unNegWire {n : Nat} {raw : List RawGate} {φ : BForm} {w : RawWire}
    (h : evalBWire n raw (.neg φ) = some w) :
    { w1 : RawWire // evalBWire n raw φ = some w1 ∧ w = negRawWire w1 } :=
  match h1 : evalBWire n raw φ with
  | none => False.elim (by dsimp only [evalBWire] at h; rw [h1] at h; cases h)
  | some w1 => ⟨w1, rfl, by dsimp only [evalBWire] at h; rw [h1] at h; injection h with hw; exact hw.symm⟩

private def unBinWire {n : Nat} {raw : List RawGate} {φ ψ : BForm}
    {mkG : RawWire → RawWire → RawGate} {pol : Bool} {w : RawWire}
    (h : evalBin n raw mkG pol (evalBWire n raw φ) (evalBWire n raw ψ) = some w) :
    BinWires n raw φ ψ :=
  match h1 : evalBWire n raw φ, h2 : evalBWire n raw ψ with
  | some w1, some w2 => ⟨w1, w2, h1, h2⟩
  | none, _ => False.elim (by dsimp only [evalBin] at h; rw [h1] at h; cases h)
  | some _, none => False.elim (by dsimp only [evalBin] at h; rw [h1, h2] at h; cases h)

private theorem evalBin_inv {n : Nat} {raw : List RawGate} {mkG : RawWire → RawWire → RawGate}
    {pol : Bool} {o1 o2 : Option RawWire} {w1 w2 w : RawWire}
    (h1 : o1 = some w1) (h2 : o2 = some w2) (h : evalBin n raw mkG pol o1 o2 = some w) :
    ∃ idx, raw[idx]? = some (mkG w1 w2) ∧ w = (n + idx, pol) := by
  dsimp only [evalBin] at h; rw [h1, h2] at h; dsimp only at h
  cases hf : findBGate (mkG w1 w2) 0 raw with
  | none => rw [hf] at h; cases h
  | some idx =>
      rw [hf] at h; injection h with hw
      obtain ⟨_, _, hget⟩ := findBGate_some hf; rw [Nat.sub_zero] at hget; exact ⟨idx, hget, hw.symm⟩

/-- Tseitin clauses of an implication gate `w ↔ (w1 → w2)`: `[w, w1]`, `[w, ¬w2]`, `[¬w, ¬w1, w2]`. -/
private theorem mem_imp_tseitin {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) {φ ψ : BForm} {w1 w2 w : RawWire}
    (h1 : evalBWire n raw φ = some w1) (h2 : evalBWire n raw ψ = some w2)
    (hImp : evalBWire n raw (.imp φ ψ) = some w) :
    let defs := raw.map (rawGateToERDef hN)
    let l1 := rawWireToLit hN w1; let l2 := rawWireToLit hN w2; let lw := rawWireToLit hN w
    [lw, l1] ∈ erExtendedCNF cnf defs ∧ [lw, l2.neg] ∈ erExtendedCNF cnf defs ∧
    [lw.neg, l1.neg, l2] ∈ erExtendedCNF cnf defs := by
  obtain ⟨idx, hget, hw⟩ := evalBin_inv h1 h2 hImp
  have hi : idx < raw.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcls := mem_tseitin_of_rawGet (cnf := cnf) hN hget
  have hlw : rawWireToLit hN w = ⟨⟨n + idx, by omega⟩, false⟩ := by rw [hw, rawWireToLit_eq_of_lt hN _ (by omega)]
  have hlwN : (rawWireToLit hN w).neg = ⟨⟨n + idx, by omega⟩, true⟩ := by rw [hlw]; rfl
  have hl2n : rawWireToLit hN (negRawWire w2) = (rawWireToLit hN w2).neg := rawWireToLit_neg hN w2
  have hl2nn : (rawWireToLit hN (negRawWire w2)).neg = rawWireToLit hN w2 := by rw [hl2n, lit_neg_neg]
  exact ⟨by rw [hlw]; exact hcls.1, by rw [hlw, ← hl2n]; exact hcls.2.1, by rw [hlwN, ← hl2nn]; exact hcls.2.2⟩

/-- Tseitin clauses of an AND gate `w ↔ (w1 ∧ w2)`: `[¬w, w1]`, `[¬w, w2]`, `[w, ¬w1, ¬w2]`. -/
private theorem mem_and_tseitin {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) {φ ψ : BForm} {w1 w2 w : RawWire}
    (h1 : evalBWire n raw φ = some w1) (h2 : evalBWire n raw ψ = some w2)
    (hAnd : evalBWire n raw (.and φ ψ) = some w) :
    let defs := raw.map (rawGateToERDef hN)
    let l1 := rawWireToLit hN w1; let l2 := rawWireToLit hN w2; let lw := rawWireToLit hN w
    [lw.neg, l1] ∈ erExtendedCNF cnf defs ∧ [lw.neg, l2] ∈ erExtendedCNF cnf defs ∧
    [lw, l1.neg, l2.neg] ∈ erExtendedCNF cnf defs := by
  obtain ⟨idx, hget, hw⟩ := evalBin_inv h1 h2 hAnd
  have hi : idx < raw.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcls := mem_tseitin_of_rawGet (cnf := cnf) hN hget
  have hlw : rawWireToLit hN w = ⟨⟨n + idx, by omega⟩, true⟩ := by rw [hw, rawWireToLit_eq_of_lt hN _ (by omega)]
  have hlwN : (rawWireToLit hN w).neg = ⟨⟨n + idx, by omega⟩, false⟩ := by rw [hlw]; rfl
  exact ⟨by rw [hlwN]; exact hcls.1, by rw [hlwN]; exact hcls.2.1, by rw [hlw]; exact hcls.2.2⟩

/-- Tseitin clauses of an OR gate `w ↔ (w1 ∨ w2)`: `[w, ¬w1]`, `[w, ¬w2]`, `[¬w, w1, w2]`. -/
private theorem mem_or_tseitin {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) {φ ψ : BForm} {w1 w2 w : RawWire}
    (h1 : evalBWire n raw φ = some w1) (h2 : evalBWire n raw ψ = some w2)
    (hOr : evalBWire n raw (.or φ ψ) = some w) :
    let defs := raw.map (rawGateToERDef hN)
    let l1 := rawWireToLit hN w1; let l2 := rawWireToLit hN w2; let lw := rawWireToLit hN w
    [lw, l1.neg] ∈ erExtendedCNF cnf defs ∧ [lw, l2.neg] ∈ erExtendedCNF cnf defs ∧
    [lw.neg, l1, l2] ∈ erExtendedCNF cnf defs := by
  obtain ⟨idx, hget, hw⟩ := evalBin_inv h1 h2 hOr
  have hi : idx < raw.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcls := mem_tseitin_of_rawGet (cnf := cnf) hN hget
  have hlw : rawWireToLit hN w = ⟨⟨n + idx, by omega⟩, false⟩ := by rw [hw, rawWireToLit_eq_of_lt hN _ (by omega)]
  have hlwN : (rawWireToLit hN w).neg = ⟨⟨n + idx, by omega⟩, true⟩ := by rw [hlw]; rfl
  have hl1n : rawWireToLit hN (negRawWire w1) = (rawWireToLit hN w1).neg := rawWireToLit_neg hN w1
  have hl2n : rawWireToLit hN (negRawWire w2) = (rawWireToLit hN w2).neg := rawWireToLit_neg hN w2
  have hl1nn : (rawWireToLit hN (negRawWire w1)).neg = rawWireToLit hN w1 := by rw [hl1n, lit_neg_neg]
  have hl2nn : (rawWireToLit hN (negRawWire w2)).neg = rawWireToLit hN w2 := by rw [hl2n, lit_neg_neg]
  exact ⟨by rw [hlw, ← hl1n]; exact hcls.1, by rw [hlw, ← hl2n]; exact hcls.2.1,
    by rw [hlwN, ← hl1nn, ← hl2nn]; exact hcls.2.2⟩

/-- Widen step budget of `DAGResStepOut`. -/
private def widenStep {N : Nat} {F : CNF N} {b : DAGResBuilder F} {B1 B2 : Nat} {C : Clause N}
    (h : B1 ≤ B2) (s : DAGResStepOut b B1 C) : DAGResStepOut b B2 C where
  out := s.out; lt := s.lt; up := Nat.le_trans s.up (Nat.add_le_add_left h _)
  idx := s.idx; hasC := s.hasC; mono := s.mono; lastEq := s.lastEq

/-- Sequential composition of two `DAGResStepOut` derivations. -/
private def stepThen {N : Nat} {F : CNF N} {b : DAGResBuilder F} {k1 k2 : Nat} {C1 C2 : Clause N}
    (s1 : DAGResStepOut b k1 C1) (s2 : DAGResStepOut s1.out k2 C2) : DAGResStepOut b (k1 + k2) C2 where
  out := s2.out; lt := Nat.lt_trans s1.lt s2.lt
  up := by have := s1.up; have := s2.up; omega
  idx := s2.idx; hasC := s2.hasC; mono := fun i X hi => s2.mono i X (s1.mono i X hi)
  lastEq := s2.lastEq

/-- Rewrite the clause target inside `DAGResBuilder.HasClause`. -/
private theorem hasClause_eq {N : Nat} {F : CNF N} {b : DAGResBuilder F}
    {i : Nat} {C1 C2 : Clause N} (h : b.HasClause i C1) (heq : C1 = C2) : b.HasClause i C2 :=
  heq ▸ h

/-- Resolve `[w, p]` and `[p.neg, q]` on `p` to derive `[w, q]` (`1` step). -/
private def resBin {N : Nat} {F : CNF N} (b : DAGResBuilder F) (w p q : Lit N)
    (i1 i2 : Nat) (h1 : b.HasClause i1 [w, p]) (h2 : b.HasClause i2 [p.neg, q]) :
    DAGResStepOut b 1 [w, q] :=
  dagPushResLit b p i1 i2 [w, p] [p.neg, q] [w, q] h1 h2
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr List.mem_cons_self
                    exact Or.inl (List.mem_singleton.mp hx'))
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inl rfl
                    rw [List.mem_singleton.mp hx']; exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))

/-- Resolve `[w, p]` and `[w, p.neg]` on `p` to derive `[w]` (`1` step). -/
private def resUnit {N : Nat} {F : CNF N} (b : DAGResBuilder F) (w p : Lit N)
    (i1 i2 : Nat) (h1 : b.HasClause i1 [w, p]) (h2 : b.HasClause i2 [w, p.neg]) :
    DAGResStepOut b 1 [w] :=
  dagPushResLit b p i1 i2 [w, p] [w, p.neg] [w] h1 h2
    (List.mem_cons_of_mem _ List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr List.mem_cons_self
                    exact Or.inl (List.mem_singleton.mp hx'))
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr List.mem_cons_self
                    exact Or.inl (List.mem_singleton.mp hx'))

/-- Resolve `[p.neg, q.neg, r]` with `[w, p]` and `[w, q]` to derive `[w, r]` (`2` steps). -/
private def resTern {N : Nat} {F : CNF N} (b : DAGResBuilder F) (w p q r : Lit N)
    (i3 iP iQ : Nat) (h3 : b.HasClause i3 [p.neg, q.neg, r])
    (hP : b.HasClause iP [w, p]) (hQ : b.HasClause iQ [w, q]) :
    DAGResStepOut b 2 [w, r] :=
  let s1 := dagPushResLit b p iP i3 [w, p] [p.neg, q.neg, r] [w, q.neg, r] hP h3
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr List.mem_cons_self
                    exact Or.inl (List.mem_singleton.mp hx'))
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inl rfl
                    exact Or.inr (List.mem_cons_of_mem _ hx'))
  stepThen s1 (dagPushResLit s1.out q iQ s1.idx [w, q] [w, q.neg, r] [w, r]
    (s1.mono _ _ hQ) s1.hasC
    (List.mem_cons_of_mem _ List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr List.mem_cons_self
                    exact Or.inl (List.mem_singleton.mp hx'))
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr List.mem_cons_self
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact Or.inl rfl
        · rw [List.mem_singleton.mp hx'']; exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))

/-- Resolve `[w, p]` with `[p.neg]` to derive `[w]` (`1` step). -/
private def resKillLit {N : Nat} {F : CNF N} (b : DAGResBuilder F) (w p : Lit N)
    (i1 i2 : Nat) (h1 : b.HasClause i1 [w, p]) (h2 : b.HasClause i2 [p.neg]) :
    DAGResStepOut b 1 [w] :=
  dagPushResLit b p i1 i2 [w, p] [p.neg] [w] h1 h2
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr List.mem_cons_self
                    exact Or.inl (List.mem_singleton.mp hx'))
    (fun x hx => Or.inl (List.mem_singleton.mp hx))

/-- From axioms `[lw, x]`, `[lw, y.neg]`, `[y, x.neg]`, derive `[lw]` in `5` steps. -/
private def emitAxChain2 {N : Nat} {F : CNF N} (b : DAGResBuilder F) (lw x y : Lit N)
    (h1 : [lw, x] ∈ F) (h2 : [lw, y.neg] ∈ F) (h3 : [y, x.neg] ∈ F) :
    DAGResStepOut b 5 [lw] :=
  let s1 := dagPushAx b [lw, x] h1
  let s2 := dagPushAx s1.out [lw, y.neg] h2
  let s3 := dagPushAx s2.out [y, x.neg] h3
  let s4 := resBin s3.out lw y.neg x.neg s2.idx s3.idx
    (s3.mono _ _ s2.hasC) (by rw [lit_neg_neg]; exact s3.hasC)
  let s5 := resUnit s4.out lw x s1.idx s4.idx
    (s4.mono _ _ (s3.mono _ _ (s2.mono _ _ s1.hasC))) s4.hasC
  stepThen s1 (stepThen s2 (stepThen s3 (stepThen s4 s5)))

/-- From axioms `[lw, x]`, `[lw, y.neg]`, `[x.neg, y]`, derive `[lw]` in `5` steps. -/
private def emitAxChain2R {N : Nat} {F : CNF N} (b : DAGResBuilder F) (lw x y : Lit N)
    (h1 : [lw, x] ∈ F) (h2 : [lw, y.neg] ∈ F) (h3 : [x.neg, y] ∈ F) :
    DAGResStepOut b 5 [lw] :=
  let s1 := dagPushAx b [lw, x] h1
  let s2 := dagPushAx s1.out [lw, y.neg] h2
  let s3 := dagPushAx s2.out [x.neg, y] h3
  let s4 := resBin s3.out lw x y s1.idx s3.idx (s3.mono _ _ (s2.mono _ _ s1.hasC)) s3.hasC
  let s5 := resUnit s4.out lw y s4.idx s2.idx s4.hasC (s4.mono _ _ (s3.mono _ _ s2.hasC))
  stepThen s1 (stepThen s2 (stepThen s3 (stepThen s4 s5)))

private theorem hcNN {n : Nat} {cnf : CNF n} {b : DAGResBuilder cnf} {i : Nat} {l l' : Lit n}
    (h : b.HasClause i [l, l']) : b.HasClause i [l.neg.neg, l'] := by rw [lit_neg_neg]; exact h

/-- Derive `[rawWireToLit hN w]` for any of the 13 Hilbert `FregeAxiom` schemas in `≤ 25` steps. -/
private def emitFregeAxiomWire {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (a : FregeAxiom) {w : RawWire}
    (hw : evalBWire n raw a.formula = some w)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    (iTrue : Nat) (hTrue : b.HasClause iTrue [rawWireToLit hN (wTrue n)]) :
    DAGResStepOut b 25 [rawWireToLit hN w] := by
  let lw := rawWireToLit hN w
  cases a with
  | axTop =>
      dsimp only [FregeAxiom.formula, evalBWire] at hw; injection hw with hwEq
      exact widenStep (by omega) (dagPushWeaken b iTrue [lw] [lw]
        (by dsimp only [lw]; rw [← hwEq]; exact hTrue) (fun _ h => h))
  | axBotE φ =>
      let ⟨wB, wφ, hB, hφ⟩ := unBinWire hw
      have hci := mem_imp_tseitin (cnf := cnf) hN hB hφ hw
      dsimp only [evalBWire] at hB; injection hB with hwB; subst hwB
      let s1 := dagPushAx b [lw, rawWireToLit hN (wFalse n)] hci.1
      let s2 := resKillLit s1.out lw (rawWireToLit hN (wFalse n)) s1.idx iTrue
        s1.hasC (by rw [rawWireToLit_wFalse_neg]; exact s1.mono _ _ hTrue)
      exact widenStep (by omega) (stepThen s1 s2)
  | axK φ ψ =>
      let ⟨wφ, w1, hφ, h1⟩ := unBinWire hw; let ⟨wψ, wφ', hψ, hφ'⟩ := unBinWire h1
      rw [hφ] at hφ'; injection hφ' with hE; subst hE
      have hcW := mem_imp_tseitin (cnf := cnf) hN hφ h1 hw
      have hc1 := mem_imp_tseitin (cnf := cnf) hN hψ hφ h1
      exact widenStep (by omega) (emitAxChain2 b lw (rawWireToLit hN wφ) (rawWireToLit hN w1) hcW.1 hcW.2.1 hc1.2.1)
  | axS φ ψ χ =>
      let ⟨w1, w23, h1, h23⟩ := unBinWire hw; let ⟨wφ, wbc, hφ, hbc⟩ := unBinWire h1
      let ⟨wψ, wχ, hψ, hχ⟩ := unBinWire hbc; let ⟨w2, w3, h2, h3⟩ := unBinWire h23
      let ⟨wφ2, wψ2, hφ2, hψ2⟩ := unBinWire h2; let ⟨wφ3, wχ3, hφ3, hχ3⟩ := unBinWire h3
      rw [hφ] at hφ2 hφ3; injection hφ2 with hE1; subst hE1; injection hφ3 with hE2; subst hE2
      rw [hψ] at hψ2; injection hψ2 with hE3; subst hE3; rw [hχ] at hχ3; injection hχ3 with hE4; subst hE4
      have hcW := mem_imp_tseitin (cnf := cnf) hN h1 h23 hw; have hc23 := mem_imp_tseitin (cnf := cnf) hN h2 h3 h23
      have hc3 := mem_imp_tseitin (cnf := cnf) hN hφ hχ h3; have hc2 := mem_imp_tseitin (cnf := cnf) hN hφ hψ h2
      have hc1 := mem_imp_tseitin (cnf := cnf) hN hφ hbc h1; have hcbc := mem_imp_tseitin (cnf := cnf) hN hψ hχ hbc
      let l1 := rawWireToLit hN w1; let l23 := rawWireToLit hN w23; let l2 := rawWireToLit hN w2
      let l3 := rawWireToLit hN w3; let lbc := rawWireToLit hN wbc; let lφ := rawWireToLit hN wφ
      let lψ := rawWireToLit hN wψ; let lχ := rawWireToLit hN wχ
      let a1 := dagPushAx b [lw, l1] hcW.1; let a2 := dagPushAx a1.out [lw, l23.neg] hcW.2.1
      let a3 := dagPushAx a2.out [l23, l2] hc23.1; let a4 := dagPushAx a3.out [l23, l3.neg] hc23.2.1
      let a5 := dagPushAx a4.out [l3, lφ] hc3.1; let a6 := dagPushAx a5.out [l3, lχ.neg] hc3.2.1
      let a7 := dagPushAx a6.out [l2.neg, lφ.neg, lψ] hc2.2.2
      let a8 := dagPushAx a7.out [l1.neg, lφ.neg, lbc] hc1.2.2
      let a9 := dagPushAx a8.out [lbc.neg, lψ.neg, lχ] hcbc.2.2
      let m2 := a9.mono _ _ (a8.mono _ _ (a7.mono _ _ (a6.mono _ _ (a5.mono _ _ (a4.mono _ _ (a3.mono _ _ a2.hasC))))))
      let r1 := resBin a9.out lw l23.neg l2 a2.idx a3.idx m2
        (hcNN (a9.mono _ _ (a8.mono _ _ (a7.mono _ _ (a6.mono _ _ (a5.mono _ _ (a4.mono _ _ a3.hasC)))))))
      let r2 := resBin r1.out lw l23.neg l3.neg a2.idx a4.idx (r1.mono _ _ m2)
        (hcNN (r1.mono _ _ (a9.mono _ _ (a8.mono _ _ (a7.mono _ _ (a6.mono _ _ (a5.mono _ _ a4.hasC)))))))
      let r3 := resBin r2.out lw l3.neg lφ r2.idx a5.idx r2.hasC
        (hcNN (r2.mono _ _ (r1.mono _ _ (a9.mono _ _ (a8.mono _ _ (a7.mono _ _ (a6.mono _ _ a5.hasC)))))))
      let r4 := resBin r3.out lw l3.neg lχ.neg r2.idx a6.idx (r3.mono _ _ r2.hasC)
        (hcNN (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ (a9.mono _ _ (a8.mono _ _ (a7.mono _ _ a6.hasC)))))))
      let r5 := resTern r4.out lw l2 lφ lψ a7.idx r1.idx r3.idx
        (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ (a9.mono _ _ (a8.mono _ _ a7.hasC))))))
        (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ r1.hasC))) (r4.mono _ _ r3.hasC)
      let r6 := resTern r5.out lw l1 lφ lbc a8.idx a1.idx r3.idx
        (r5.mono _ _ (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ (a9.mono _ _ a8.hasC))))))
        (r5.mono _ _ (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ (a9.mono _ _ (a8.mono _ _
          (a7.mono _ _ (a6.mono _ _ (a5.mono _ _ (a4.mono _ _ (a3.mono _ _ (a2.mono _ _ a1.hasC)))))))))))))
        (r5.mono _ _ (r4.mono _ _ r3.hasC))
      let r7 := resTern r6.out lw lbc lψ lχ a9.idx r6.idx r5.idx
        (r6.mono _ _ (r5.mono _ _ (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ a9.hasC))))))
        r6.hasC (r6.mono _ _ r5.hasC)
      let r8 := resUnit r7.out lw lχ r7.idx r4.idx r7.hasC (r7.mono _ _ (r6.mono _ _ (r5.mono _ _ r4.hasC)))
      exact widenStep (by omega) (stepThen a1 (stepThen a2 (stepThen a3 (stepThen a4 (stepThen a5
        (stepThen a6 (stepThen a7 (stepThen a8 (stepThen a9 (stepThen r1 (stepThen r2 (stepThen r3
        (stepThen r4 (stepThen r5 (stepThen r6 (stepThen r7 r8))))))))))))))))
  | axNegI φ =>
      let ⟨w1, wnφ, h1, hnφ⟩ := unBinWire hw; let ⟨wφ, wB, hφ, hB⟩ := unBinWire h1
      let ⟨wφ', hφ', hwn⟩ := unNegWire hnφ; rw [hφ] at hφ'; injection hφ' with hE; subst hE
      dsimp only [evalBWire] at hB; injection hB with hwB; subst hwB
      have hcW := mem_imp_tseitin (cnf := cnf) hN h1 hnφ hw
      have hc1 := mem_imp_tseitin (cnf := cnf) hN hφ (by rfl : evalBWire n raw .bot = some (wFalse n)) h1
      let l1 := rawWireToLit hN w1; let lφ := rawWireToLit hN wφ
      have hln : (rawWireToLit hN wnφ).neg = lφ := by rw [hwn, rawWireToLit_neg, lit_neg_neg]
      let s1 := dagPushAx b [lw, l1] hcW.1; let s2 := dagPushAx s1.out [lw, lφ] (hln ▸ hcW.2.1)
      let s3 := dagPushAx s2.out [l1.neg, lφ.neg, rawWireToLit hN (wFalse n)] hc1.2.2
      let s4 := resTern s3.out lw l1 lφ (rawWireToLit hN (wFalse n)) s3.idx s1.idx s2.idx
        s3.hasC (s3.mono _ _ (s2.mono _ _ s1.hasC)) (s3.mono _ _ s2.hasC)
      let s5 := resKillLit s4.out lw (rawWireToLit hN (wFalse n)) s4.idx iTrue s4.hasC
        (by rw [rawWireToLit_wFalse_neg]; exact s4.mono _ _ (s3.mono _ _ (s2.mono _ _ (s1.mono _ _ hTrue))))
      exact widenStep (by omega) (stepThen s1 (stepThen s2 (stepThen s3 (stepThen s4 s5))))
  | axNegE φ =>
      let ⟨wnφ, w1, hnφ, h1⟩ := unBinWire hw; let ⟨wφ, hφ, hwn⟩ := unNegWire hnφ
      let ⟨wφ', wB, hφ', hB⟩ := unBinWire h1; rw [hφ] at hφ'; injection hφ' with hE; subst hE
      have hcW := mem_imp_tseitin (cnf := cnf) hN hnφ h1 hw; have hc1 := mem_imp_tseitin (cnf := cnf) hN hφ hB h1
      let lφ := rawWireToLit hN wφ; let l1 := rawWireToLit hN w1
      have hln : rawWireToLit hN wnφ = lφ.neg := by rw [hwn, rawWireToLit_neg]
      exact widenStep (by omega) (emitAxChain2 b lw lφ.neg l1 (hln ▸ hcW.1) hcW.2.1 (by rw [lit_neg_neg]; exact hc1.1))
  | axDNE φ =>
      let ⟨wnnφ, wφ, hnnφ, hφ⟩ := unBinWire hw; let ⟨wnφ, hnφ, hwnn⟩ := unNegWire hnnφ
      let ⟨wφ', hφ', hwn⟩ := unNegWire hnφ; rw [hφ] at hφ'; injection hφ' with hE; subst hE
      have hcW := mem_imp_tseitin (cnf := cnf) hN hnnφ hφ hw; let lφ := rawWireToLit hN wφ
      have hlnn : rawWireToLit hN wnnφ = lφ := by rw [hwnn, hwn, rawWireToLit_neg, rawWireToLit_neg, lit_neg_neg]
      let s1 := dagPushAx b [lw, lφ] (hlnn ▸ hcW.1); let s2 := dagPushAx s1.out [lw, lφ.neg] hcW.2.1
      let s3 := resUnit s2.out lw lφ s1.idx s2.idx (s2.mono _ _ s1.hasC) s2.hasC
      exact widenStep (by omega) (stepThen s1 (stepThen s2 s3))
  | axAndI φ ψ =>
      let ⟨wφ, w1, hφ, h1⟩ := unBinWire hw; let ⟨wψ, wa, hψ, ha⟩ := unBinWire h1
      let ⟨wφ', wψ', hφ', hψ'⟩ := unBinWire ha
      rw [hφ] at hφ'; injection hφ' with hE1; subst hE1; rw [hψ] at hψ'; injection hψ' with hE2; subst hE2
      have hcW := mem_imp_tseitin (cnf := cnf) hN hφ h1 hw
      have hc1 := mem_imp_tseitin (cnf := cnf) hN hψ ha h1; have hca := mem_and_tseitin (cnf := cnf) hN hφ hψ ha
      let lφ := rawWireToLit hN wφ; let l1 := rawWireToLit hN w1
      let lψ := rawWireToLit hN wψ; let la := rawWireToLit hN wa
      let a1 := dagPushAx b [lw, lφ] hcW.1; let a2 := dagPushAx a1.out [lw, l1.neg] hcW.2.1
      let a3 := dagPushAx a2.out [l1, lψ] hc1.1; let a4 := dagPushAx a3.out [l1, la.neg] hc1.2.1
      let a5 := dagPushAx a4.out [la, lφ.neg, lψ.neg] hca.2.2
      let r1 := resBin a5.out lw l1.neg lψ a2.idx a3.idx
        (a5.mono _ _ (a4.mono _ _ (a3.mono _ _ a2.hasC)))
        (by rw [lit_neg_neg]; exact a5.mono _ _ (a4.mono _ _ a3.hasC))
      let r2 := resBin r1.out lw l1.neg la.neg a2.idx a4.idx
        (r1.mono _ _ (a5.mono _ _ (a4.mono _ _ (a3.mono _ _ a2.hasC))))
        (by rw [lit_neg_neg]; exact r1.mono _ _ (a5.mono _ _ a4.hasC))
      let r3w := dagPushWeaken r2.out a5.idx [la, lφ.neg, lψ.neg] [lφ.neg, lψ.neg, la]
        (r2.mono _ _ (r1.mono _ _ a5.hasC)) (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp)
      let r3 := resTern r3w.out lw lφ lψ la r3w.idx a1.idx r1.idx r3w.hasC
        (r3w.mono _ _ (r2.mono _ _ (r1.mono _ _ (a5.mono _ _ (a4.mono _ _ (a3.mono _ _ (a2.mono _ _ a1.hasC)))))))
        (r3w.mono _ _ (r2.mono _ _ r1.hasC))
      let r4 := resUnit r3.out lw la r3.idx r2.idx r3.hasC (r3.mono _ _ (r3w.mono _ _ r2.hasC))
      exact widenStep (by omega) (stepThen a1 (stepThen a2 (stepThen a3 (stepThen a4 (stepThen a5
        (stepThen r1 (stepThen r2 (stepThen r3w (stepThen r3 r4)))))))))
  | axAndEL φ ψ =>
      let ⟨wa, wφ, ha, hφ⟩ := unBinWire hw; let ⟨wφ', wψ, hφ', hψ⟩ := unBinWire ha
      rw [hφ] at hφ'; injection hφ' with hE; subst hE
      have hcW := mem_imp_tseitin (cnf := cnf) hN ha hφ hw; have hca := mem_and_tseitin (cnf := cnf) hN hφ hψ ha
      exact widenStep (by omega) (emitAxChain2R b lw (rawWireToLit hN wa) (rawWireToLit hN wφ) hcW.1 hcW.2.1 hca.1)
  | axAndER φ ψ =>
      let ⟨wa, wψ, ha, hψ⟩ := unBinWire hw; let ⟨wφ, wψ', hφ, hψ'⟩ := unBinWire ha
      rw [hψ] at hψ'; injection hψ' with hE; subst hE
      have hcW := mem_imp_tseitin (cnf := cnf) hN ha hψ hw; have hca := mem_and_tseitin (cnf := cnf) hN hφ hψ ha
      exact widenStep (by omega) (emitAxChain2R b lw (rawWireToLit hN wa) (rawWireToLit hN wψ) hcW.1 hcW.2.1 hca.2.1)
  | axOrIL φ ψ =>
      let ⟨wφ, wo, hφ, ho⟩ := unBinWire hw; let ⟨wφ', wψ, hφ', hψ⟩ := unBinWire ho
      rw [hφ] at hφ'; injection hφ' with hE; subst hE
      have hcW := mem_imp_tseitin (cnf := cnf) hN hφ ho hw; have hco := mem_or_tseitin (cnf := cnf) hN hφ hψ ho
      exact widenStep (by omega) (emitAxChain2 b lw (rawWireToLit hN wφ) (rawWireToLit hN wo) hcW.1 hcW.2.1 hco.1)
  | axOrIR φ ψ =>
      let ⟨wψ, wo, hψ, ho⟩ := unBinWire hw; let ⟨wφ, wψ', hφ, hψ'⟩ := unBinWire ho
      rw [hψ] at hψ'; injection hψ' with hE; subst hE
      have hcW := mem_imp_tseitin (cnf := cnf) hN hψ ho hw; have hco := mem_or_tseitin (cnf := cnf) hN hφ hψ ho
      exact widenStep (by omega) (emitAxChain2 b lw (rawWireToLit hN wψ) (rawWireToLit hN wo) hcW.1 hcW.2.1 hco.2.1)
  | axOrE φ ψ χ =>
      let ⟨w1, w23, h1, h23⟩ := unBinWire hw; let ⟨wφ, wχ, hφ, hχ⟩ := unBinWire h1
      let ⟨w2, w3, h2, h3⟩ := unBinWire h23; let ⟨wψ, wχ2, hψ, hχ2⟩ := unBinWire h2
      let ⟨wo, wχ3, ho, hχ3⟩ := unBinWire h3; let ⟨wφ', wψ', hφ', hψ'⟩ := unBinWire ho
      rw [hφ] at hφ'; injection hφ' with hE1; subst hE1; rw [hψ] at hψ'; injection hψ' with hE2; subst hE2
      rw [hχ] at hχ2 hχ3; injection hχ2 with hE3; subst hE3; injection hχ3 with hE4; subst hE4
      have hcW := mem_imp_tseitin (cnf := cnf) hN h1 h23 hw; have hc23 := mem_imp_tseitin (cnf := cnf) hN h2 h3 h23
      have hc3 := mem_imp_tseitin (cnf := cnf) hN ho hχ h3; have hco := mem_or_tseitin (cnf := cnf) hN hφ hψ ho
      have hc1 := mem_imp_tseitin (cnf := cnf) hN hφ hχ h1; have hc2 := mem_imp_tseitin (cnf := cnf) hN hψ hχ h2
      let l1 := rawWireToLit hN w1; let l23 := rawWireToLit hN w23; let l2 := rawWireToLit hN w2
      let l3 := rawWireToLit hN w3; let lo := rawWireToLit hN wo; let lφ := rawWireToLit hN wφ
      let lψ := rawWireToLit hN wψ; let lχ := rawWireToLit hN wχ
      let a1 := dagPushAx b [lw, l1] hcW.1; let a2 := dagPushAx a1.out [lw, l23.neg] hcW.2.1
      let a3 := dagPushAx a2.out [l23, l2] hc23.1; let a4 := dagPushAx a3.out [l23, l3.neg] hc23.2.1
      let a5 := dagPushAx a4.out [l3, lo] hc3.1; let a6 := dagPushAx a5.out [l3, lχ.neg] hc3.2.1
      let a7 := dagPushAx a6.out [lo.neg, lφ, lψ] hco.2.2
      let a8 := dagPushAx a7.out [l1.neg, lφ.neg, lχ] hc1.2.2
      let a9 := dagPushAx a8.out [l2.neg, lψ.neg, lχ] hc2.2.2
      let m2 := a9.mono _ _ (a8.mono _ _ (a7.mono _ _ (a6.mono _ _ (a5.mono _ _ (a4.mono _ _ (a3.mono _ _ a2.hasC))))))
      let r1 := resBin a9.out lw l23.neg l2 a2.idx a3.idx m2
        (hcNN (a9.mono _ _ (a8.mono _ _ (a7.mono _ _ (a6.mono _ _ (a5.mono _ _ (a4.mono _ _ a3.hasC)))))))
      let r2 := resBin r1.out lw l23.neg l3.neg a2.idx a4.idx (r1.mono _ _ m2)
        (hcNN (r1.mono _ _ (a9.mono _ _ (a8.mono _ _ (a7.mono _ _ (a6.mono _ _ (a5.mono _ _ a4.hasC)))))))
      let r3 := resBin r2.out lw l3.neg lo r2.idx a5.idx r2.hasC
        (hcNN (r2.mono _ _ (r1.mono _ _ (a9.mono _ _ (a8.mono _ _ (a7.mono _ _ (a6.mono _ _ a5.hasC)))))))
      let r4 := resBin r3.out lw l3.neg lχ.neg r2.idx a6.idx (r3.mono _ _ r2.hasC)
        (hcNN (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ (a9.mono _ _ (a8.mono _ _ (a7.mono _ _ a6.hasC)))))))
      let r5w := dagPushWeaken r4.out a8.idx [l1.neg, lφ.neg, lχ] [l1.neg, lχ.neg.neg, lφ.neg]
        (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ (a9.mono _ _ a8.hasC))))) (fun x hx => by
          simp only [lit_neg_neg, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp)
      let r5 := resTern r5w.out lw l1 lχ.neg lφ.neg r5w.idx a1.idx r4.idx r5w.hasC
        (r5w.mono _ _ (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ (a9.mono _ _ (a8.mono _ _
          (a7.mono _ _ (a6.mono _ _ (a5.mono _ _ (a4.mono _ _ (a3.mono _ _ (a2.mono _ _ a1.hasC)))))))))))))
        (r5w.mono _ _ r4.hasC)
      let r6w := dagPushWeaken r5.out a9.idx [l2.neg, lψ.neg, lχ] [l2.neg, lχ.neg.neg, lψ.neg]
        (r5.mono _ _ (r5w.mono _ _ (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ (r1.mono _ _ a9.hasC)))))) (fun x hx => by
          simp only [lit_neg_neg, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with rfl | rfl | rfl <;> simp)
      let r6 := resTern r6w.out lw l2 lχ.neg lψ.neg r6w.idx r1.idx r4.idx r6w.hasC
        (r6w.mono _ _ (r5.mono _ _ (r5w.mono _ _ (r4.mono _ _ (r3.mono _ _ (r2.mono _ _ r1.hasC))))))
        (r6w.mono _ _ (r5.mono _ _ (r5w.mono _ _ r4.hasC)))
      let r7w := dagPushWeaken r6.out a7.idx [lo.neg, lφ, lψ] [lo.neg, lφ.neg.neg, lψ]
        (r6.mono _ _ (r6w.mono _ _ (r5.mono _ _ (r5w.mono _ _ (r4.mono _ _ (r3.mono _ _ (r2.mono _ _
          (r1.mono _ _ (a9.mono _ _ (a8.mono _ _ a7.hasC)))))))))) (fun x hx => by rw [lit_neg_neg]; exact hx)
      let r7 := resTern r7w.out lw lo lφ.neg lψ r7w.idx r3.idx r5.idx r7w.hasC
        (r7w.mono _ _ (r6.mono _ _ (r6w.mono _ _ (r5.mono _ _ (r5w.mono _ _ (r4.mono _ _ r3.hasC))))))
        (r7w.mono _ _ (r6.mono _ _ (r6w.mono _ _ r5.hasC)))
      let r8 := resUnit r7.out lw lψ r7.idx r6.idx r7.hasC (r7.mono _ _ (r7w.mono _ _ r6.hasC))
      exact widenStep (by omega) (stepThen a1 (stepThen a2 (stepThen a3 (stepThen a4 (stepThen a5
        (stepThen a6 (stepThen a7 (stepThen a8 (stepThen a9 (stepThen r1 (stepThen r2 (stepThen r3
        (stepThen r4 (stepThen r5w (stepThen r5 (stepThen r6w (stepThen r6
        (stepThen r7w (stepThen r7 r8)))))))))))))))))))

private theorem evalBWire_litToBForm_eq {n : Nat} {raw : List RawGate} (hN : 0 < n + raw.length)
    (l : Lit n) {w : RawWire} (hw : evalBWire n raw (litToBForm l) = some w) :
    rawWireToLit hN w = liftLit raw.length l := by
  dsimp only [litToBForm] at hw
  cases hs : l.sign
  · simp only [hs, Bool.false_eq_true, ↓reduceIte, evalBWire, l.var.isLt, Option.map_some, Option.some.injEq] at hw
    subst hw
    rw [rawWireToLit_neg, rawWireToLit_eq_of_lt hN (l.var.val, true) (by have := l.var.isLt; omega)]
    dsimp only [Lit.neg, liftLit]; rw [hs]; rfl
  · simp only [hs, ↓reduceIte, evalBWire, l.var.isLt, Option.some.injEq] at hw
    subst hw
    rw [rawWireToLit_eq_of_lt hN (l.var.val, true) (by have := l.var.isLt; omega)]
    dsimp only [liftLit]; rw [hs]; rfl

/-- Replace an embedded `liftClause raw.length ls` segment inside a derived clause by its single
balanced-OR Tseitin wire `rawWireToLit hN wOr`, in `≤ max 1 (6 * ls.length - 5)` steps. -/
private def emitBalOrReplace {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) :
    (ls : List (Lit n)) → (pre suf : List (Lit (n + raw.length))) → {wOr : RawWire} →
    evalBWire n raw (balOr (ls.map litToBForm)) = some wOr →
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))) →
    (iCur : Nat) → b.HasClause iCur (pre ++ liftClause raw.length ls ++ suf) →
    DAGResStepOut b (max 1 (6 * ls.length - 5)) (pre ++ [rawWireToLit hN wOr] ++ suf)
  | [], pre, suf, wOr, _, b, iCur, hCur => by
      have hsub : ∀ x ∈ pre ++ liftClause raw.length ([] : Clause n) ++ suf,
          x ∈ pre ++ [rawWireToLit hN wOr] ++ suf := fun x hx => by
        simp only [liftClause, List.map_nil, List.append_nil, List.mem_append] at hx ⊢
        rcases hx with h | h; exact Or.inl (Or.inl h); exact Or.inr h
      exact widenStep (by omega) (dagPushWeaken b iCur _ _ hCur hsub)
  | [l], pre, suf, wOr, hOr, b, iCur, hCur => by
      have hOr' : evalBWire n raw (litToBForm l) = some wOr := by
        simpa only [List.map_cons, List.map_nil, balOr] using hOr
      have hlit := evalBWire_litToBForm_eq hN l hOr'
      have heq : pre ++ liftClause raw.length [l] ++ suf = pre ++ [rawWireToLit hN wOr] ++ suf := by
        dsimp only [liftClause]; rw [List.map_cons, List.map_nil, hlit]
      exact widenStep (by omega) (dagPushWeaken b iCur _ _ (hasClause_eq hCur heq) (fun _ h => h))
  | l1 :: l2 :: rest, pre, suf, wOr, hOr, b, iCur, hCur => by
      let ls := l1 :: l2 :: rest
      let half := ls.length / 2
      have hhalfPos : 1 ≤ half := by dsimp only [half, ls]; simp only [List.length_cons]; omega
      have hremPos : 1 ≤ ls.length - half := by dsimp only [half, ls]; simp only [List.length_cons]; omega
      have hlenTake : (ls.take half).length = half := by rw [List.length_take]; exact Nat.min_eq_left (by omega)
      have hlenDrop : (ls.drop half).length = ls.length - half := List.length_drop
      have hOrEq : balOr (ls.map litToBForm) =
          .or (balOr ((ls.take half).map litToBForm)) (balOr ((ls.drop half).map litToBForm)) := by
        dsimp only [ls, half]
        rw [balOr.eq_def]
        simp only [List.map_cons, List.length_cons, List.length_map, List.map_take, List.map_drop]
      rw [hOrEq] at hOr
      let ⟨w1, w2, hw1, hw2⟩ := unBinWire hOr
      have hco := mem_or_tseitin (cnf := cnf) hN hw1 hw2 hOr
      let lW1 := rawWireToLit hN w1; let lW2 := rawWireToLit hN w2; let lWOr := rawWireToLit hN wOr
      have hsplit : pre ++ liftClause raw.length ls ++ suf =
          pre ++ liftClause raw.length (ls.take half) ++ (liftClause raw.length (ls.drop half) ++ suf) := by
        dsimp only [liftClause]
        conv_lhs => rw [← List.take_append_drop half ls, List.map_append]
        simp only [List.append_assoc]
      let s1 := emitBalOrReplace hN (ls.take half) pre (liftClause raw.length (ls.drop half) ++ suf)
        hw1 b iCur (hasClause_eq hCur hsplit)
      have hs1eq : pre ++ [lW1] ++ (liftClause raw.length (ls.drop half) ++ suf) =
          (pre ++ [lW1]) ++ liftClause raw.length (ls.drop half) ++ suf := by
        simp only [List.append_assoc]
      let s2 := emitBalOrReplace hN (ls.drop half) (pre ++ [lW1]) suf
        hw2 s1.out s1.idx (hasClause_eq s1.hasC hs1eq)
      let a1 := dagPushAx s2.out [lWOr, lW1.neg] hco.1
      let a2 := dagPushAx a1.out [lWOr, lW2.neg] hco.2.1
      let r1 := dagPushResLit a2.out lW1 s2.idx a1.idx
        ((pre ++ [lW1]) ++ [lW2] ++ suf) [lWOr, lW1.neg] (pre ++ [lWOr, lW2] ++ suf)
        (a2.mono _ _ (a1.mono _ _ s2.hasC)) (a2.mono _ _ a1.hasC)
        (by simp)
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with ((h | rfl) | rfl) | h
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
          · exact Or.inr (Or.inr h))
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr (by simp)
                        exact Or.inl (List.mem_singleton.mp hx'))
      let r2 := dagPushResLit r1.out lW2 r1.idx a2.idx
        (pre ++ [lWOr, lW2] ++ suf) [lWOr, lW2.neg] (pre ++ [lWOr] ++ suf)
        r1.hasC (r1.mono _ _ a2.hasC) (by simp) (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun x hx => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
          rcases hx with (h | rfl | rfl) | h
          · exact Or.inr (Or.inl (Or.inl h))
          · exact Or.inr (Or.inl (Or.inr rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr h))
        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr (by simp)
                        exact Or.inl (List.mem_singleton.mp hx'))
      exact widenStep (by rw [hlenTake, hlenDrop]; dsimp only [ls] at *; omega)
        (stepThen s1 (stepThen s2 (stepThen a1 (stepThen a2 (stepThen r1 r2)))))
termination_by ls => ls.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Constructively locate a clause `C ∈ cnf` whose `clauseToBalBForm` equals `φ`. -/
private def findClauseForBForm {n : Nat} : (cnf : CNF n) → (φ : BForm) →
    φ ∈ cnf.map clauseToBalBForm → { C : Clause n // C ∈ cnf ∧ clauseToBalBForm C = φ }
  | [], _, h => False.elim (List.not_mem_nil h)
  | C :: rest, φ, h =>
      if heq : clauseToBalBForm C = φ then ⟨C, List.mem_cons_self, heq⟩
      else
        have hrest : φ ∈ rest.map clauseToBalBForm := by
          rcases List.mem_cons.mp (List.map_cons .. ▸ h) with h0 | h1
          · exact absurd h0.symm heq
          · exact h1
        let ⟨C', hC', hE'⟩ := findClauseForBForm rest φ hrest
        ⟨C', List.mem_cons_of_mem C hC', hE'⟩

private theorem clause_length_le_cnfSize_of_mem {n : Nat} :
    ∀ {cnf : CNF n} {C : Clause n}, C ∈ cnf → C.length ≤ cnfSize cnf
  | [], _, h => False.elim (List.not_mem_nil h)
  | C' :: rest, C, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · change C.length ≤ C.length + 1 + cnfSize rest; omega
      · have ih := clause_length_le_cnfSize_of_mem hmem
        change C.length ≤ C'.length + 1 + cnfSize rest; omega

private theorem balTree_leaves_pos : ∀ t : BalTree, 1 ≤ t.leaves.length
  | .leaf _ => Nat.le_refl 1
  | .node l r => by
      dsimp only [BalTree.leaves]; rw [List.length_append]
      have := balTree_leaves_pos l; have := balTree_leaves_pos r; omega

private theorem balTree_leaves_le_bSize : ∀ t : BalTree, t.leaves.length ≤ t.toForm.bSize
  | .leaf φ => φ.bSize_pos
  | .node l r => by
      dsimp only [BalTree.leaves, BalTree.toForm, BForm.bSize]; rw [List.length_append]
      have := balTree_leaves_le_bSize l; have := balTree_leaves_le_bSize r; omega

private theorem forestLeaves_le_bSize : ∀ F : BalForest, (forestLeaves F).length ≤ (forestForm F).bSize
  | [] => Nat.zero_le _
  | none :: rest => forestLeaves_le_bSize rest
  | some t :: rest => by
      dsimp only [forestLeaves, forestForm, BForm.bSize]; rw [List.length_append]
      have := balTree_leaves_le_bSize t; have := forestLeaves_le_bSize rest; omega

/-- Combine `[l1]`, `[l2]`, and Tseitin `[lw, l1.neg, l2.neg]` into `[lw]` in `3` steps. -/
private def emitAndCombine {N : Nat} {F : CNF N} (b : DAGResBuilder F) (lw l1 l2 : Lit N)
    (i1 i2 : Nat) (h1 : b.HasClause i1 [l1]) (h2 : b.HasClause i2 [l2])
    (hMem : [lw, l1.neg, l2.neg] ∈ F) : DAGResStepOut b 3 [lw] :=
  let a := dagPushAx b [lw, l1.neg, l2.neg] hMem
  let r1 := dagPushResLit a.out l1 i1 a.idx [l1] [lw, l1.neg, l2.neg] [lw, l2.neg]
    (a.mono _ _ h1) a.hasC List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr List.mem_cons_self
      · rcases List.mem_cons.mp hx' with rfl | hx''
        · exact Or.inl rfl
        · rw [List.mem_singleton.mp hx'']; exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self))
  let r2 := dagPushResLit r1.out l2 i2 r1.idx [l2] [lw, l2.neg] [lw]
    (r1.mono _ _ (a.mono _ _ h2)) r1.hasC List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    (fun x hx => Or.inl (List.mem_singleton.mp hx))
    (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inr List.mem_cons_self
                    exact Or.inl (List.mem_singleton.mp hx'))
  stepThen a (stepThen r1 r2)

/-- Derive `[w(t.toForm)]` for any `BalTree` whose leaves all encode clauses of `cnf`. -/
private def emitBalTree {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) :
    (t : BalTree) → (∀ φ ∈ t.leaves, φ ∈ cnf.map clauseToBalBForm) → {w : RawWire} →
    evalBWire n raw t.toForm = some w →
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))) →
    DAGResStepOut b (t.leaves.length * (6 * cnfSize cnf + 5) - 3) [rawWireToLit hN w]
  | .leaf φ, hmem, w, hw, b => by
      let ⟨C, hCmem, hCeq⟩ := findClauseForBForm cnf φ (hmem φ List.mem_cons_self)
      have hClen : C.length ≤ cnfSize cnf := clause_length_le_cnfSize_of_mem hCmem
      have haxMem : liftClause raw.length C ∈ erExtendedCNF cnf (raw.map (rawGateToERDef hN)) :=
        List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨C, hCmem, rfl⟩))
      let s0 := dagPushAx b (liftClause raw.length C) haxMem
      have hOr : evalBWire n raw (balOr (C.map litToBForm)) = some w := by
        dsimp only [BalTree.toForm] at hw; rw [← hCeq] at hw; exact hw
      have h0eq : liftClause raw.length C = [] ++ liftClause raw.length C ++ [] := by simp
      let s1 := stepThen s0 (emitBalOrReplace hN C [] [] hOr s0.out s0.idx (hasClause_eq s0.hasC h0eq))
      have h1eq : [] ++ [rawWireToLit hN w] ++ [] = [rawWireToLit hN w] := rfl
      exact
        { out := s1.out, lt := s1.lt
          up := by have := s1.up; dsimp only [BalTree.leaves, List.length_singleton]; omega
          idx := s1.idx, hasC := hasClause_eq s1.hasC h1eq, mono := s1.mono
          lastEq := fun hne => by rw [s1.lastEq hne, h1eq] }
  | .node l r, hmem, w, hw, b => by
      dsimp only [BalTree.toForm] at hw
      let ⟨w1, w2, hw1, hw2⟩ := unBinWire hw
      have hca := mem_and_tseitin (cnf := cnf) hN hw1 hw2 hw
      let sl := emitBalTree hN l (fun φ hφ => hmem φ (List.mem_append_left _ hφ)) hw1 b
      let sr := emitBalTree hN r (fun φ hφ => hmem φ (List.mem_append_right _ hφ)) hw2 sl.out
      let sc := emitAndCombine sr.out (rawWireToLit hN w) (rawWireToLit hN w1) (rawWireToLit hN w2)
        sl.idx sr.idx (sr.mono _ _ sl.hasC) sr.hasC hca.2.2
      exact widenStep (by
        have hl := balTree_leaves_pos l; have hr := balTree_leaves_pos r
        have hl5 : 5 ≤ l.leaves.length * (6 * cnfSize cnf + 5) :=
          Nat.le_trans (by omega : 5 ≤ 1 * (6 * cnfSize cnf + 5)) (Nat.mul_le_mul_right _ hl)
        have hr5 : 5 ≤ r.leaves.length * (6 * cnfSize cnf + 5) :=
          Nat.le_trans (by omega : 5 ≤ 1 * (6 * cnfSize cnf + 5)) (Nat.mul_le_mul_right _ hr)
        dsimp only [BalTree.leaves]; rw [List.length_append, Nat.add_mul]; omega)
        (stepThen sl (stepThen sr sc))

/-- Derive `[w(forestForm F)]` for any `BalForest` whose leaves all encode clauses of `cnf`. -/
private def emitForestForm {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) :
    (F : BalForest) → (∀ φ ∈ forestLeaves F, φ ∈ cnf.map clauseToBalBForm) → {w : RawWire} →
    evalBWire n raw (forestForm F) = some w →
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN)))) →
    (iTrue : Nat) → b.HasClause iTrue [rawWireToLit hN (wTrue n)] →
    DAGResStepOut b ((forestLeaves F).length * (6 * cnfSize cnf + 8) + 1) [rawWireToLit hN w]
  | [], _, w, hw, b, iTrue, hiTrue => by
      dsimp only [forestForm, evalBWire] at hw; injection hw with hE; subst hE
      exact widenStep (by omega) (dagPushWeaken b iTrue _ _ hiTrue (fun _ h => h))
  | none :: rest, hmem, w, hw, b, iTrue, hiTrue =>
      emitForestForm hN rest hmem hw b iTrue hiTrue
  | some t :: rest, hmem, w, hw, b, iTrue, hiTrue => by
      dsimp only [forestForm] at hw
      let ⟨w1, w2, hw1, hw2⟩ := unBinWire hw
      have hca := mem_and_tseitin (cnf := cnf) hN hw1 hw2 hw
      let st := emitBalTree hN t (fun φ hφ => hmem φ (List.mem_append_left _ hφ)) hw1 b
      let sr := emitForestForm hN rest (fun φ hφ => hmem φ (List.mem_append_right _ hφ)) hw2
        st.out iTrue (st.mono _ _ hiTrue)
      let sc := emitAndCombine sr.out (rawWireToLit hN w) (rawWireToLit hN w1) (rawWireToLit hN w2)
        st.idx sr.idx (sr.mono _ _ st.hasC) sr.hasC hca.2.2
      exact widenStep (by
        have ht := balTree_leaves_pos t
        have h3 : t.leaves.length * (6 * cnfSize cnf + 5) + 3 ≤ t.leaves.length * (6 * cnfSize cnf + 8) := by
          calc t.leaves.length * (6 * cnfSize cnf + 5) + 3
              ≤ t.leaves.length * (6 * cnfSize cnf + 5) + t.leaves.length * 3 :=
                Nat.add_le_add_left (Nat.le_trans (by omega : 3 ≤ 1 * 3) (Nat.mul_le_mul_right 3 ht)) _
            _ = t.leaves.length * (6 * cnfSize cnf + 8) := by rw [← Nat.mul_add, Nat.add_assoc]
        dsimp only [forestLeaves]; rw [List.length_append, Nat.add_mul]
        omega) (stepThen st (stepThen sr sc))

/-- Non-recursive single-step replay of `steps[k]` (`ax` or `mp`) into `DAGResBuilder`. -/
private def replayOneDAGFregeStep {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (steps : List DAGStep) (hVal : DAGStepsValid steps)
    (hEval : ∀ j (hj : j < steps.length), (evalBWire n raw (steps[j]).formula).isSome = true)
    (k : Nat) (hk : k < steps.length)
    (b : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    (iTrue : Nat) (hiTrue : b.HasClause iTrue [rawWireToLit hN (wTrue n)])
    (idxMap : Nat → Nat)
    (hMap : ∀ j (hj : j < k), ∀ w, evalBWire n raw (steps[j]'(Nat.lt_trans hj hk)).formula = some w →
      b.HasClause (idxMap j) [rawWireToLit hN w]) :
    { p : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))) × Nat //
      p.1.steps.length ≤ b.steps.length + 25 ∧
      (∀ i X, b.HasClause i X → p.1.HasClause i X) ∧
      (∀ w, evalBWire n raw (steps[k]).formula = some w → p.1.HasClause p.2 [rawWireToLit hN w]) } := by
  cases hs : steps[k] with
  | ax a =>
      have hfeq : (steps[k]).formula = a.formula := by rw [hs]; rfl
      have hEvk : (evalBWire n raw a.formula).isSome = true := hfeq ▸ hEval k hk
      cases hw0 : evalBWire n raw a.formula with
      | none => rw [hw0] at hEvk; cases hEvk
      | some w0 =>
          let st := emitFregeAxiomWire (cnf := cnf) hN a hw0 b iTrue hiTrue
          refine ⟨(st.out, st.idx), st.up, st.mono, fun w hw => ?_⟩
          dsimp only [DAGStep.formula] at hw; rw [hw0] at hw; injection hw with hE; subst hE; exact st.hasC
  | mp i j concl =>
      have hvk := hVal k hk; rw [hs] at hvk; dsimp only [DAGStep.isValid] at hvk
      let prev := (steps.take k).map DAGStep.formula
      cases hi : prev[i]? with
      | none =>
          change (match prev[i]?, prev[j]? with
            | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl) | _, _ => false) = true at hvk
          rw [hi] at hvk; cases hvk
      | some fi =>
          cases fi with
          | imp ant c =>
              cases hj : prev[j]? with
              | none =>
                  change (match prev[i]?, prev[j]? with
                    | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl) | _, _ => false) = true at hvk
                  rw [hi, hj] at hvk; cases hvk
              | some ant' =>
                  change (match prev[i]?, prev[j]? with
                    | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl) | _, _ => false) = true at hvk
                  rw [hi, hj] at hvk; dsimp only at hvk
                  simp only [decide_eq_true_eq] at hvk; obtain ⟨rfl, rfl⟩ := hvk
                  have hi_lt : i < k := by
                    have h1 := (List.getElem?_eq_some_iff.mp hi).1
                    dsimp only [prev] at h1; rw [List.length_map, List.length_take] at h1; omega
                  have hj_lt : j < k := by
                    have h1 := (List.getElem?_eq_some_iff.mp hj).1
                    dsimp only [prev] at h1; rw [List.length_map, List.length_take] at h1; omega
                  have hsi : (steps[i]'(Nat.lt_trans hi_lt hk)).formula = .imp ant c := by
                    have h1 := (List.getElem?_eq_some_iff.mp hi).2
                    simpa [prev, List.getElem_map, List.getElem_take] using h1
                  have hsj : (steps[j]'(Nat.lt_trans hj_lt hk)).formula = ant := by
                    have h1 := (List.getElem?_eq_some_iff.mp hj).2
                    simpa [prev, List.getElem_map, List.getElem_take] using h1
                  have hEvi := hEval i (Nat.lt_trans hi_lt hk); rw [hsi] at hEvi
                  cases hwImp : evalBWire n raw (.imp ant c) with
                  | none => rw [hwImp] at hEvi; cases hEvi
                  | some wImp =>
                      let ⟨wAnt, wC, hwAnt, hwC⟩ := unBinWire hwImp
                      have hci := mem_imp_tseitin (cnf := cnf) hN hwAnt hwC hwImp
                      have hbI : b.HasClause (idxMap i) [rawWireToLit hN wImp] :=
                        hMap i hi_lt wImp (hsi.symm ▸ hwImp)
                      have hbJ : b.HasClause (idxMap j) [rawWireToLit hN wAnt] :=
                        hMap j hj_lt wAnt (hsj.symm ▸ hwAnt)
                      let lI := rawWireToLit hN wImp; let lA := rawWireToLit hN wAnt; let lC := rawWireToLit hN wC
                      let a := dagPushAx b [lI.neg, lA.neg, lC] hci.2.2
                      let r1 := dagPushResLit a.out lI (idxMap i) a.idx [lI] [lI.neg, lA.neg, lC] [lA.neg, lC]
                        (a.mono _ _ hbI) a.hasC List.mem_cons_self List.mem_cons_self
                        (fun x hx => Or.inl (List.mem_singleton.mp hx))
                        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inl rfl; exact Or.inr hx')
                      let r2 := dagPushResLit r1.out lA (idxMap j) r1.idx [lA] [lA.neg, lC] [lC]
                        (r1.mono _ _ (a.mono _ _ hbJ)) r1.hasC List.mem_cons_self List.mem_cons_self
                        (fun x hx => Or.inl (List.mem_singleton.mp hx))
                        (fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exact Or.inl rfl; exact Or.inr hx')
                      let sAll := stepThen a (stepThen r1 r2)
                      refine ⟨(sAll.out, sAll.idx), Nat.le_trans sAll.up (by omega), sAll.mono, fun w hw => ?_⟩
                      dsimp only [DAGStep.formula] at hw; rw [hwC] at hw; injection hw with hE
                      subst hE; exact sAll.hasC
          | var _ | bot | top | neg _ | and _ _ | or _ _ =>
              change (match prev[i]?, prev[j]? with
                | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = concl) | _, _ => false) = true at hvk
              rw [hi] at hvk; cases hvk

/-- Replay the first `k` steps of a `DAGFregeProof` into `DAGResBuilder` (`≤ 25 * k` steps). -/
private def replayDAGFregeSteps {n : Nat} {cnf : CNF n} {raw : List RawGate}
    (hN : 0 < n + raw.length) (steps : List DAGStep) (hVal : DAGStepsValid steps)
    (hEval : ∀ j (hj : j < steps.length), (evalBWire n raw (steps[j]).formula).isSome = true)
    (b0 : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))))
    (iTrue : Nat) (hiTrue : b0.HasClause iTrue [rawWireToLit hN (wTrue n)]) :
    (k : Nat) → (hk : k ≤ steps.length) →
    { p : DAGResBuilder (erExtendedCNF cnf (raw.map (rawGateToERDef hN))) × (Nat → Nat) //
      p.1.steps.length ≤ b0.steps.length + k * 25 ∧
      (∀ i X, b0.HasClause i X → p.1.HasClause i X) ∧
      (∀ j (hj : j < k), ∀ w, evalBWire n raw (steps[j]'(Nat.lt_of_lt_of_le hj hk)).formula = some w →
        p.1.HasClause (p.2 j) [rawWireToLit hN w]) }
  | 0, _ => ⟨(b0, fun _ => 0), by simp, fun _ _ h => h, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | k + 1, hk =>
      match replayDAGFregeSteps hN steps hVal hEval b0 iTrue hiTrue k (Nat.le_of_succ_le hk) with
      | ⟨(b1, idxMap1), h1len, h1mono, h1map⟩ =>
          match replayOneDAGFregeStep hN steps hVal hEval k hk b1 iTrue (h1mono _ _ hiTrue) idxMap1 h1map with
          | ⟨(b2, idxNew), h2len, h2mono, h2has⟩ =>
              ⟨(b2, fun j => if j = k then idxNew else idxMap1 j),
                by dsimp only at h1len h2len ⊢; rw [Nat.add_mul, Nat.one_mul]; omega,
                fun i X hi => h2mono i X (h1mono i X hi),
                fun j hj w hw => by
                  by_cases hjk : j = k
                  · subst hjk; simp only [↓reduceIte]; exact h2has w hw
                  · simp only [hjk, ↓reduceIte]; exact h2mono _ _ (h1map j (by omega) w hw)⟩

private theorem steps_length_le_dagSize {φ : BForm} (π : DAGFregeProof φ) :
    π.steps.length ≤ π.dagSize := by
  have aux : ∀ l : List BForm, l.length ≤ (l.map BForm.bSize).sum := fun l => by
    induction l with
    | nil => simp
    | cons ψ rest ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; have := ψ.bSize_pos; omega
  have h := aux π.lines; dsimp only [DAGFregeProof.lines] at h; rw [List.length_map] at h; exact h

/-- **Hash-Consed Tseitin `DAGFrege → ER` Compiler (`dagFregeToERWithBounds`):**
Compiles any unrestricted `DAGFregeProof (.neg (cnfToBalBForm cnf))` into an Extended Resolution
refutation `ERProof cnf` of size `≤ 40 * (π.dagSize + cnfSize cnf + n + 2) ^ 2`. -/
def dagFregeToERWithBounds {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) :
    { π' : ERProof cnf // π'.size ≤ 40 * (π.dagSize + cnfSize cnf + n + 2) ^ 2 } := by
  by_cases hn : n = 0
  · subst hn
    have hunsat : cnf.Unsatisfiable := dagFregeCNFSystem.sound π
    have hnilMem : ([] : Clause 0) ∈ cnf := by
      by_contra hnot
      have hev : cnf.eval Fin.elim0 = true := by
        dsimp only [CNF.eval]; rw [List.all_eq_true]
        intro C hC; cases C with
        | nil => exact absurd hC hnot
        | cons l _ => exact Fin.elim0 l.var
      have hfalse := hunsat Fin.elim0; rw [hev] at hfalse; cases hfalse
    have hax : ([] : Clause (0 + 0)) ∈ erExtendedCNF cnf [] :=
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨([] : Clause 0), hnilMem, rfl⟩))
    let b0 := dagPushAx (DAGResBuilder.empty (erExtendedCNF cnf [])) [] hax
    have hne : b0.out.steps ≠ [] := fun h => by have := b0.lt; rw [h] at this; exact Nat.not_lt_zero _ this
    refine ⟨{ extCount := 0, extDefs := [], extLen := rfl, extValid := rfl,
              resProof := { steps := b0.out.steps, valid := b0.out.valid, nonempty := hne,
                            last_nil := b0.lastEq hne } }, ?_⟩
    have h1 : b0.out.steps.length ≤ 1 := by simpa [DAGResBuilder.empty] using b0.up
    dsimp only [ERProof.size, DAGResProof.size]
    have hsq : 4 ≤ (π.dagSize + cnfSize cnf + 0 + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega : 2 ≤ _) (by omega : 2 ≤ _)
    omega
  · have hnPos : 0 < n := Nat.pos_of_ne_zero hn
    let gb0 := GateBuf.init n hnPos
    let raw := compileBFormList n gb0.raw π.lines
    have hSpec := compileBFormList_spec n gb0.raw π.lines (by simp [gb0, GateBuf.init]) gb0.valid
    have hN : 0 < n + raw.length := by omega
    have hraw0 : raw[0]? = some ((0, true), (0, false)) := by
      obtain ⟨sfx, hsfx, _⟩ := hSpec.1; change raw = _ at hsfx; rw [hsfx]; dsimp only [gb0, GateBuf.init]; rfl
    let erDefs := raw.map (rawGateToERDef hN)
    let b0 := DAGResBuilder.empty (erExtendedCNF cnf erDefs)
    let sTrue := emitWTrue (cnf := cnf) hN hraw0 b0
    have hEvalStep : ∀ j (hj : j < π.steps.length), (evalBWire n raw (π.steps[j]).formula).isSome = true :=
      fun j hj => by
        obtain ⟨w, hw⟩ := hSpec.2.2 _ (List.mem_map.mpr ⟨π.steps[j], List.getElem_mem hj, rfl⟩)
        change evalBWire n raw _ = some w at hw; rw [hw]; rfl
    match replayDAGFregeSteps hN π.steps π.valid hEvalStep sTrue.out sTrue.idx sTrue.hasC
      π.steps.length (Nat.le_refl _) with
    | ⟨(b1, idxMap1), hb1Len, hb1Mono, hb1Map⟩ =>
        have hlenPos : 0 < π.steps.length := list_length_pos_of_ne_nil π.nonempty
        have hLastLt : π.steps.length - 1 < π.steps.length := Nat.sub_lt hlenPos Nat.one_pos
        have hLastEq : (π.steps[π.steps.length - 1]'hLastLt).formula = .neg (cnfToBalBForm cnf) := by
          rw [← List.getLast_eq_getElem π.nonempty]; exact π.concl_eq
        have hEvLast := hEvalStep (π.steps.length - 1) hLastLt
        cases hwNeg : evalBWire n raw (π.steps[π.steps.length - 1]'hLastLt).formula with
        | none => rw [hwNeg] at hEvLast; cases hEvLast
        | some wNeg =>
            have hwNeg' : evalBWire n raw (.neg (cnfToBalBForm cnf)) = some wNeg := hLastEq ▸ hwNeg
            let ⟨wCnf, hwCnf, hwNegEq⟩ := unNegWire hwNeg'
            have hHasNeg : b1.HasClause (idxMap1 (π.steps.length - 1)) [(rawWireToLit hN wCnf).neg] := by
              have h := hb1Map (π.steps.length - 1) hLastLt wNeg hwNeg
              rwa [hwNegEq, rawWireToLit_neg] at h
            let sCnf := emitForestForm hN (balAndForest (cnf.map clauseToBalBForm))
              (fun φ hφ => ((balAndForest_invariants (cnf.map clauseToBalBForm)).2.2.2.2 φ).mp hφ)
              hwCnf b1 sTrue.idx (hb1Mono _ _ sTrue.hasC)
            let sFin := dagPushResLit sCnf.out (rawWireToLit hN wCnf) sCnf.idx
              (idxMap1 (π.steps.length - 1)) [rawWireToLit hN wCnf] [(rawWireToLit hN wCnf).neg] []
              sCnf.hasC (sCnf.mono _ _ hHasNeg) List.mem_cons_self List.mem_cons_self
              (fun x hx => Or.inl (List.mem_singleton.mp hx))
              (fun x hx => Or.inl (List.mem_singleton.mp hx))
            have hFinNe : sFin.out.steps ≠ [] := fun h => by
              have := sFin.lt; rw [h] at this; exact Nat.not_lt_zero _ this
            refine ⟨{ extCount := raw.length, extDefs := erDefs, extLen := List.length_map ..,
                      extValid := rawListValid_to_erExtDefsValid hN 0 raw (by omega) hSpec.2.1,
                      resProof := { steps := sFin.out.steps, valid := sFin.out.valid,
                                    nonempty := hFinNe, last_nil := sFin.lastEq hFinNe } }, ?_⟩
            let Z := π.dagSize + cnfSize cnf + n + 2
            have hZ : 2 ≤ Z := by dsimp only [Z]; omega
            have hRawLen : raw.length ≤ π.dagSize + 1 := by
              obtain ⟨sfx, hsfx, hsfxLen⟩ := hSpec.1; change raw = _ at hsfx
              rw [hsfx, List.length_append]; dsimp only [gb0, GateBuf.init, List.length_singleton]
              exact Nat.le_trans (Nat.add_le_add_left hsfxLen 1) (by dsimp only [DAGFregeProof.dagSize]; omega)
            have hCnfBSize : (cnfToBalBForm cnf).bSize ≤ π.dagSize := by
              have h1 := π.line_bSize_le_dagSize (k := π.steps.length - 1) hLastLt
              rw [hLastEq] at h1; dsimp only [BForm.bSize] at h1; omega
            have hLeaves : (forestLeaves (balAndForest (cnf.map clauseToBalBForm))).length ≤ π.dagSize :=
              Nat.le_trans (forestLeaves_le_bSize _) hCnfBSize
            have hStepsLe : π.steps.length ≤ π.dagSize := steps_length_le_dagSize π
            have hTrueUp : sTrue.out.steps.length ≤ 3 := by simpa [b0, DAGResBuilder.empty] using sTrue.up
            have hCnfUp := sCnf.up; have hFinUp := sFin.up
            have hMul1 : (forestLeaves (balAndForest (cnf.map clauseToBalBForm))).length *
                (6 * cnfSize cnf + 8) ≤ 8 * (Z * Z) := by
              calc _ ≤ Z * (8 * Z) := Nat.mul_le_mul (by dsimp only [Z]; omega) (by dsimp only [Z]; omega)
                _ = 8 * (Z * Z) := by rw [Nat.mul_left_comm]
            have hZleZ2 : Z ≤ Z * Z := by
              calc Z = Z * 1 := (Nat.mul_one Z).symm
                _ ≤ Z * Z := Nat.mul_le_mul_left Z (by omega)
            have hSteps25 : π.steps.length * 25 ≤ 25 * (Z * Z) := by
              calc π.steps.length * 25 ≤ Z * 25 := Nat.mul_le_mul_right 25 (by dsimp only [Z]; omega)
                _ = 25 * Z := Nat.mul_comm Z 25
                _ ≤ 25 * (Z * Z) := Nat.mul_le_mul_left 25 hZleZ2
            have hRawZ2 : raw.length ≤ Z * Z := by dsimp only [Z] at hZleZ2 ⊢; omega
            dsimp only at hb1Len
            dsimp only [ERProof.size, DAGResProof.size]
            rw [Nat.pow_two]; dsimp only [Z] at hZleZ2 hMul1 hSteps25 hRawZ2 ⊢; omega

/-- Constructive `DAGFrege → ER` proof compiler (`dagFregeToER`). -/
def dagFregeToER {n : Nat} {cnf : CNF n} (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) :
    ERProof cnf :=
  (dagFregeToERWithBounds π).1

/-- **Extended Resolution `p`-Simulates Unrestricted `DAGFrege` (`er_p_simulates_dagFrege`):**
Every Hilbert `DAGFregeProof` of `¬cnfToBalBForm cnf` compiles to an `ERProof cnf` of size
`≤ 40 * (dagSize + cnfSize cnf + n + 2) ^ 2`. -/
theorem er_p_simulates_dagFrege : PSimulates erSystem dagFregeCNFSystem :=
  ⟨40, 2, fun π => ⟨dagFregeToER π, (dagFregeToERWithBounds π).2⟩⟩

/-- **Extended Frege `p`-Simulates Unrestricted `DAGFrege` (`ef_p_simulates_dagFrege`).** -/
theorem ef_p_simulates_dagFrege : PSimulates efSymbolSystem dagFregeCNFSystem :=
  psimulates_trans ef_p_simulates_er er_p_simulates_dagFrege

/-- **Hajós Calculus `p`-Simulates Unrestricted `DAGFrege` (`hajos_p_simulates_dagFrege`).** -/
theorem hajos_p_simulates_dagFrege : PSimulates hajosCNFSystem dagFregeCNFSystem :=
  psimulates_trans hajos_p_simulates_er er_p_simulates_dagFrege

/-- **Unrestricted `DAGFrege` `p`-Simulates `TreeFrege` (`dagFregeCNF_p_simulates_treeFrege`).** -/
theorem dagFregeCNF_p_simulates_treeFrege : PSimulates dagFregeCNFSystem treeFregeCNFSystem :=
  ⟨1, 1, fun π => by
    obtain ⟨π', hsz, _⟩ := dagFrege_p_simulates_treeFrege π
    exact ⟨π', by dsimp only [dagFregeCNFSystem, treeFregeCNFSystem]; rw [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- **Hajós Calculus `p`-Simulates Tree-Like Frege (`hajos_p_simulates_treeFrege`).** -/
theorem hajos_p_simulates_treeFrege : PSimulates hajosCNFSystem treeFregeCNFSystem :=
  psimulates_trans hajos_p_simulates_dagFrege dagFregeCNF_p_simulates_treeFrege

/-- **Hajós Calculus `p`-Simulates Gentzen `PK-Frege` (`hajos_p_simulates_pkFrege`).** -/
theorem hajos_p_simulates_pkFrege : PSimulates hajosCNFSystem pkFregeSystem :=
  psimulates_trans hajos_p_simulates_er er_p_simulates_pkFrege

/-- **Hajós Calculus `p`-Simulates DAG Resolution (`hajos_p_simulates_dagRes`).** -/
theorem hajos_p_simulates_dagRes : PSimulates hajosCNFSystem dagResSystem :=
  psimulates_trans hajos_p_simulates_er er_p_simulates_dagRes

/-! ## Section 2: Cryptographic Diffie–Hellman Non-Interpolation Barrier for Hajós, `ER`, and `EF` -/

private theorem balOr_bSize_ge_two_mul : ∀ (l : List BForm), 1 ≤ l.length →
    2 * l.length ≤ (balOr l).bSize + 1
  | [], h => by simp at h
  | [φ], _ => by simp only [balOr, List.length_singleton]; have := φ.bSize_pos; omega
  | φ :: ψ :: rest, _ => by
      let l := φ :: ψ :: rest
      let half := l.length / 2
      have h1 : 1 ≤ (l.take half).length := by rw [List.length_take]; dsimp only [l, half]; simp; omega
      have h2 : 1 ≤ (l.drop half).length := by rw [List.length_drop]; dsimp only [l, half]; simp; omega
      have ih1 := balOr_bSize_ge_two_mul (l.take half) h1
      have ih2 := balOr_bSize_ge_two_mul (l.drop half) h2
      have hEq : balOr l = .or (balOr (l.take half)) (balOr (l.drop half)) := by
        dsimp only [l, half]; rw [balOr.eq_def]
      change 2 * l.length ≤ (balOr l).bSize + 1
      rw [hEq]; dsimp only [BForm.bSize]
      rw [List.length_take] at ih1; rw [List.length_drop] at ih2
      dsimp only [l, half] at ih1 ih2 ⊢; omega
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_take, List.length_drop, List.length_cons]; omega

private theorem balTree_leafSizeSum_le_bSize : ∀ t : BalTree, t.leafSizeSum ≤ t.toForm.bSize
  | .leaf _ => Nat.le_refl _
  | .node l r => by
      dsimp only [BalTree.leafSizeSum, BalTree.toForm, BForm.bSize]
      have := balTree_leafSizeSum_le_bSize l; have := balTree_leafSizeSum_le_bSize r; omega

private theorem forestLeafSizeSum_le_bSize : ∀ F : BalForest,
    forestLeafSizeSum F ≤ (forestForm F).bSize
  | [] => Nat.zero_le _
  | none :: rest => forestLeafSizeSum_le_bSize rest
  | some t :: rest => by
      dsimp only [forestLeafSizeSum, forestForm, BForm.bSize]
      have := balTree_leafSizeSum_le_bSize t; have := forestLeafSizeSum_le_bSize rest; omega

/-- Every CNF has `cnfSize cnf ≤ 2 * (cnfToBalBForm cnf).bSize`. -/
theorem cnfSize_le_two_mul_bSize_cnfToBalBForm {n : Nat} (cnf : CNF n) :
    cnfSize cnf ≤ 2 * (cnfToBalBForm cnf).bSize := by
  have hcl : ∀ C : Clause n, C.length + 1 ≤ 2 * (clauseToBalBForm C).bSize := fun C => by
    cases C with
    | nil => simp only [clauseToBalBForm, List.map_nil, balOr, BForm.bSize, List.length_nil]; omega
    | cons l rest =>
        have h := balOr_bSize_ge_two_mul ((l :: rest).map litToBForm) (by simp)
        rw [List.length_map] at h; dsimp only [clauseToBalBForm]; simp only [List.length_cons] at h ⊢; omega
  have hsum : ∀ cs : CNF n, cnfSize cs ≤ 2 * ((cs.map clauseToBalBForm).map BForm.bSize).sum := by
    intro cs; induction cs with
    | nil => simp [cnfSize]
    | cons C rest ih =>
        change C.length + 1 + cnfSize rest ≤
          2 * ((clauseToBalBForm C).bSize + ((rest.map clauseToBalBForm).map BForm.bSize).sum)
        have := hcl C; omega
  have hinv := (balAndForest_invariants (cnf.map clauseToBalBForm)).2.2.2.1
  have hfle := forestLeafSizeSum_le_bSize (balAndForest (cnf.map clauseToBalBForm))
  rw [hinv] at hfle
  have hs := hsum cnf
  dsimp only [cnfToBalBForm, balAnd]; omega

/-- Polynomial upper bound on the total number of variables of `(dhSplitCNF k m g idx).toCNF`. -/
theorem dhSplitCNF_numVars_poly :
    ∃ C d : Nat, ∀ k m g idx : Nat,
      (dhPrivSize k + (dhAliceCircuit k m g idx).gates.length) +
        (dhPrivSize k + (dhBobCircuit k m g idx).gates.length) + 2 * k ≤ C * (k + 2) ^ d := by
  obtain ⟨Cf, df, hpoly⟩ := isPolyBound_dhFormulaSizeBound
  refine ⟨4 * Cf + 20, max df 2, fun k m g idx => ?_⟩
  have h6_16 : 6 * (k + 1) * (barSzN (bprW k) 4 1 + 1) ≤
      16 * (k + 1) * (barSzN (bprW k) 4 1 + 1) := Nat.mul_le_mul_right _ (by omega)
  have hmA : (dhAliceCircuit k m g idx).gates.length ≤ 2 * dhFormulaSizeBound k := by
    let pX := padVarVec (bprW k) k (fun j => dhPrivSize k + j.1)
    let pY := padVarVec (bprW k) k (fun j => dhPrivSize k + k + j.1)
    have h1 : (dhAliceCircuit k m g idx).size ≤ 2 * (dhPartyForm k m g idx true pX pY (fun p => p.1)).bSize :=
      compileBForm_size_le _ _
    have h2 := bSize_dhPartyForm_le (k := k) (m := m) (g := g) (idx := idx) true
      (maxSz_padVarVec (bprW k) k (fun j => dhPrivSize k + j.1))
      (maxSz_padVarVec (bprW k) k (fun j => dhPrivSize k + k + j.1)) (fun p => p.1)
    dsimp only [pX, pY, InterpCircuit.size, dhFormulaSizeBound] at h1 ⊢; omega
  have hmB : (dhBobCircuit k m g idx).gates.length ≤ 2 * dhFormulaSizeBound k := by
    let pX := padVarVec (bprW k) k (fun j => dhPrivSize k + j.1)
    let pY := padVarVec (bprW k) k (fun j => dhPrivSize k + k + j.1)
    have h1 : (dhBobCircuit k m g idx).size ≤ 2 * (dhPartyForm k m g idx false pY pX (fun p => p.1)).bSize :=
      compileBForm_size_le _ _
    have h2 := bSize_dhPartyForm_le (k := k) (m := m) (g := g) (idx := idx) false
      (maxSz_padVarVec (bprW k) k (fun j => dhPrivSize k + k + j.1))
      (maxSz_padVarVec (bprW k) k (fun j => dhPrivSize k + j.1)) (fun p => p.1)
    dsimp only [pX, pY, InterpCircuit.size, dhFormulaSizeBound] at h1 ⊢; omega
  have hf := hpoly k
  have hp1 : (k + 2) ^ df ≤ (k + 2) ^ max df 2 := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
  have hp2 : (k + 2) ^ 2 ≤ (k + 2) ^ max df 2 := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
  have hk2 : 16 * (k * k) + 4 * k ≤ 20 * (k + 2) ^ 2 := by
    rw [Nat.pow_two]; have : k * k ≤ (k + 2) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
    have : k ≤ (k + 2) * (k + 2) := Nat.le_trans (by omega : k ≤ k + 2) (Nat.le_mul_of_pos_right _ (by omega))
    omega
  have h1 : 4 * dhFormulaSizeBound k ≤ 4 * Cf * (k + 2) ^ max df 2 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 (Nat.le_trans hf (Nat.mul_le_mul_left Cf hp1))
  have h2 : 16 * (k * k) + 4 * k ≤ 20 * (k + 2) ^ max df 2 :=
    Nat.le_trans hk2 (Nat.mul_le_mul_left 20 hp2)
  have hAB : (dhAliceCircuit k m g idx).gates.length + (dhBobCircuit k m g idx).gates.length ≤
      4 * Cf * (k + 2) ^ max df 2 := Nat.le_trans (by omega) h1
  calc (dhPrivSize k + (dhAliceCircuit k m g idx).gates.length) +
        (dhPrivSize k + (dhBobCircuit k m g idx).gates.length) + 2 * k
      = (16 * (k * k) + 4 * k) +
          ((dhAliceCircuit k m g idx).gates.length + (dhBobCircuit k m g idx).gates.length) := by
        dsimp only [dhPrivSize]; omega
    _ ≤ 20 * (k + 2) ^ max df 2 + 4 * Cf * (k + 2) ^ max df 2 := Nat.add_le_add h2 hAB
    _ = (4 * Cf + 20) * (k + 2) ^ max df 2 := by rw [Nat.add_mul, Nat.add_comm]

/-- Any `CNFProofSystem` that `p`-simulates `dagFregeCNFSystem` refutes `dhSplitCNF` in polynomial
size, and hence cannot admit polynomial feasible interpolation under `DiffieHellmanBitHardness`. -/
theorem non_interpolation_barrier_of_p_simulates_dagFrege (S : CNFProofSystem)
    (hSim : PSimulates S dagFregeCNFSystem) :
    (∃ C d : Nat, ∀ {k m g idx : Nat}, 1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
      ∃ π : S.Proof (dhSplitCNF k m g idx).toCNF, S.size π ≤ C * (k + 2) ^ d) ∧
    (AdmitsPolyFeasibleInterpolation S → DiffieHellmanBitComputableInPPoly) ∧
    (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation S) := by
  obtain ⟨cS, dS, hS⟩ := hSim
  obtain ⟨Cr, dr, hpolyR⟩ := isPolyBound_dhFregeSplitBound
  obtain ⟨Cv, dv, hpolyV⟩ := dhSplitCNF_numVars_poly
  let D := max dr dv
  let Ctot := 3 * Cr + Cv + 2
  have href : ∀ {k m g idx : Nat}, 1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
      ∃ π : S.Proof (dhSplitCNF k m g idx).toCNF,
        S.size π ≤ cS * Ctot ^ dS * (k + 2) ^ (D * dS) := by
    intro k m g idx hk hm2 hmk hgm hidx
    obtain ⟨πF, hπF⟩ := frege_proves_dh_split_poly_size hk hm2 hmk hgm hidx
    obtain ⟨πS, hπS⟩ := hS πF
    refine ⟨πS, Nat.le_trans hπS ?_⟩
    have hLastLt : πF.steps.length - 1 < πF.steps.length :=
      Nat.sub_lt (list_length_pos_of_ne_nil πF.nonempty) Nat.one_pos
    have hCnfBSize : (cnfToBalBForm (dhSplitCNF k m g idx).toCNF).bSize ≤ πF.dagSize := by
      have h1 := πF.line_bSize_le_dagSize (k := πF.steps.length - 1) hLastLt
      rw [← List.getLast_eq_getElem πF.nonempty, πF.concl_eq] at h1
      dsimp only [BForm.bSize] at h1; omega
    have hCnfSz : cnfSize (dhSplitCNF k m g idx).toCNF ≤ 2 * πF.dagSize :=
      Nat.le_trans (cnfSize_le_two_mul_bSize_cnfToBalBForm _) (Nat.mul_le_mul_left 2 hCnfBSize)
    have hD1 : (k + 2) ^ dr ≤ (k + 2) ^ D := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
    have hD2 : (k + 2) ^ dv ≤ (k + 2) ^ D := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
    have h1D : 1 ≤ (k + 2) ^ D := Nat.pow_pos (by omega)
    have hR : πF.dagSize ≤ Cr * (k + 2) ^ D :=
      Nat.le_trans (Nat.le_trans hπF (hpolyR k)) (Nat.mul_le_mul_left Cr hD1)
    have hV : (dhPrivSize k + (dhAliceCircuit k m g idx).gates.length) +
        (dhPrivSize k + (dhBobCircuit k m g idx).gates.length) + 2 * k ≤ Cv * (k + 2) ^ D :=
      Nat.le_trans (hpolyV k m g idx) (Nat.mul_le_mul_left Cv hD2)
    have hbase : dagFregeCNFSystem.size πF + cnfSize (dhSplitCNF k m g idx).toCNF +
        ((dhPrivSize k + (dhAliceCircuit k m g idx).gates.length) +
          (dhPrivSize k + (dhBobCircuit k m g idx).gates.length) + 2 * k) + 2 ≤
        Ctot * (k + 2) ^ D := by
      dsimp only [dagFregeCNFSystem, Ctot]
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 3 Cr]; omega
    have hpow := Nat.mul_le_mul_left cS (Nat.pow_le_pow_left hbase dS)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc] at hpow; exact hpow
  have hbreak : AdmitsPolyFeasibleInterpolation S → DiffieHellmanBitComputableInPPoly := fun hInt =>
    dh_poly_refutation_and_interpolation_breaks_dh S (cS * Ctot ^ dS) (D * dS)
      (fun hk hm2 hmk hgm hidx => href hk hm2 hmk hgm hidx) hInt
  exact ⟨⟨cS * Ctot ^ dS, D * dS, href⟩, hbreak, fun hHard hInt => hHard (hbreak hInt)⟩

/-- **Unconditional Diffie–Hellman Non-Interpolation Barrier for the Hajós Calculus
(`hajos_non_interpolation_barrier`):**
1. Hajós (`hajosCNFSystem`) refutes `dhSplitCNF k m g idx` in polynomial size;
2. Polynomial feasible interpolation for Hajós implies `DiffieHellmanBitComputableInPPoly`;
3. Under `DiffieHellmanBitHardness`, `hajosCNFSystem` does not admit polynomial feasible
   interpolation. -/
theorem hajos_non_interpolation_barrier :
    (∃ C d : Nat, ∀ {k m g idx : Nat}, 1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
      ∃ π : hajosCNFSystem.Proof (dhSplitCNF k m g idx).toCNF, hajosCNFSystem.size π ≤ C * (k + 2) ^ d) ∧
    (AdmitsPolyFeasibleInterpolation hajosCNFSystem → DiffieHellmanBitComputableInPPoly) ∧
    (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation hajosCNFSystem) :=
  non_interpolation_barrier_of_p_simulates_dagFrege hajosCNFSystem hajos_p_simulates_dagFrege

/-- **Unconditional Diffie–Hellman Non-Interpolation Barrier for Extended Resolution (`ER`):**
Under `DiffieHellmanBitHardness`, `erSystem` does not admit polynomial feasible interpolation. -/
theorem er_non_interpolation_barrier :
    (∃ C d : Nat, ∀ {k m g idx : Nat}, 1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
      ∃ π : erSystem.Proof (dhSplitCNF k m g idx).toCNF, erSystem.size π ≤ C * (k + 2) ^ d) ∧
    (AdmitsPolyFeasibleInterpolation erSystem → DiffieHellmanBitComputableInPPoly) ∧
    (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation erSystem) :=
  non_interpolation_barrier_of_p_simulates_dagFrege erSystem er_p_simulates_dagFrege

/-- **Unconditional Diffie–Hellman Non-Interpolation Barrier for Extended Frege (`EF`):**
Under `DiffieHellmanBitHardness`, `efSymbolSystem` does not admit polynomial feasible
interpolation. -/
theorem ef_non_interpolation_barrier :
    (∃ C d : Nat, ∀ {k m g idx : Nat}, 1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
      ∃ π : efSymbolSystem.Proof (dhSplitCNF k m g idx).toCNF, efSymbolSystem.size π ≤ C * (k + 2) ^ d) ∧
    (AdmitsPolyFeasibleInterpolation efSymbolSystem → DiffieHellmanBitComputableInPPoly) ∧
    (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation efSymbolSystem) :=
  non_interpolation_barrier_of_p_simulates_dagFrege efSymbolSystem ef_p_simulates_dagFrege

/-! ## Section 3: Cook–Reckhow Verifier Bridge & Grand Graph-Coloring / Hajós–`EF` Atlas -/

/-- Every Hajós DAG refutation of `G` compiles constructively into an Extended Frege certificate
for `(threeColorCNF G).toFormula` accepted by `ExtendedFregeTFNPWitnessing.efRefutationVerifier`. -/
theorem hajosProof_accepted_by_efRefutationVerifier {G : HajosGraph} (π : HajosDAGProof G) :
    ∃ w : PNP.ParallelKtAndWeakProofBarrier.TTWord,
      efRefutationVerifier.accepts (SATCertificate.encodeFormula (threeColorCNF G).toFormula) w = true :=
  erProof_accepted_by_efRefutationVerifier (hajosToER π)

/-- **Grand Graph-Coloring & Hajós–Extended-Frege Proof-Complexity Atlas Package:**
Bundles the Pitassi–Urquhart (1995) Hajós `≡_p EF` equivalence with the full Extended Frege
equivalence cluster, the BCMM `2^{Ω(n)}` random `3`-coloring Resolution/TreeRes/CDCL lower bounds,
the Diffie–Hellman cryptographic non-interpolation barrier, and the Cook–Reckhow verifier bridge. -/
structure GraphColoringAndHajosEFAtlasPackage : Prop where
  -- Hajós (1961) soundness and completeness for DAG and tree proofs.
  hajos_sound_complete :
    ∀ G : HajosGraph, (¬ Is3Colorable G ↔ Nonempty (HajosDAGProof G)) ∧
      (¬ Is3Colorable G ↔ Nonempty (HajosProof G))
  -- Pitassi–Urquhart forward simulation: `ER` and `EF` `p`-simulate Hajós on `threeColorCNF G`.
  er_ef_p_sim_hajos :
    (∀ {G : HajosGraph} (π : HajosDAGProof G),
      ∃ π' : ERProof (threeColorCNF G), π'.size ≤ 550 * (π.size + 1) ^ 3) ∧
    (∃ C d : Nat, ∀ {G : HajosGraph} (π : HajosDAGProof G),
      ∃ π' : EFProof (threeColorCNF G), π'.symbolSize ≤ C * (π.size + 1) ^ d)
  -- Pitassi–Urquhart reverse simulation: Hajós `p`-simulates `ER`, `EF`, `DAGFrege`, `TreeFrege`, `PK-Frege`, `DAGRes`.
  hajos_p_sim_cluster :
    PSimulates hajosCNFSystem erSystem ∧
    PSimulates hajosCNFSystem efSymbolSystem ∧
    PSimulates hajosCNFSystem dagFregeCNFSystem ∧
    PSimulates hajosCNFSystem treeFregeCNFSystem ∧
    PSimulates hajosCNFSystem pkFregeSystem ∧
    PSimulates hajosCNFSystem dagResSystem
  -- Full Extended Frege equivalence cluster: `ER ≡_p EF ≡_p SF ≡_p SF₀₁ ≡_p CF`.
  ef_cluster_equiv :
    (PSimulates efSymbolSystem erSystem ∧ PSimulates erSystem efSymbolSystem) ∧
    ((∀ {goal : PForm} (π : PEFDeriv [] goal),
        ∃ π' : SFDeriv goal, π'.proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3) ∧
      (∀ {goal : PForm} (π : SFDeriv goal),
        ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4)) ∧
    ((∀ {goal : PForm} (π : PEFDeriv [] goal),
        ∃ π' : SF01Deriv goal, π'.proofSize ≤ cookReckhowEFToSFConst * (π.proofSize + 1) ^ 3) ∧
      (∀ {goal : PForm} (π : SF01Deriv goal),
        ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ sfToEFConst * (π.proofSize + 1) ^ 4)) ∧
    ((∀ {goal : PForm} (π : PEFDeriv [] goal),
        ∃ π' : CFDeriv goal, π'.proofSize ≤ efToCFConst * (π.proofSize + 1)) ∧
      (∀ {goal : PForm} (π : CFDeriv goal),
        ∃ π' : PEFDeriv [] goal, π'.proofSize ≤ cfToEFConst * (π.proofSize + goal.formSize + 1) ^ 2))
  -- Beame–Culberson–Mitchell–Moore (2005) random `3`-coloring `2^{Ω(n)}` Resolution/TreeRes/CDCL lower-bound atlas.
  bcmm_coloring_atlas : GraphColoringProofComplexityAtlasPackage
  -- Unconditional Diffie–Hellman cryptographic non-interpolation barrier for Hajós, `ER`, and `EF`.
  dh_non_interpolation :
    (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation hajosCNFSystem) ∧
    (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation erSystem) ∧
    (DiffieHellmanBitHardness → ¬ AdmitsPolyFeasibleInterpolation efSymbolSystem)
  -- Cook–Reckhow `efRefutationVerifier` acceptance of compiled Hajós proofs and `NP = coNP` bridge.
  cook_reckhow_bridge :
    (∀ {G : HajosGraph} (_ : HajosDAGProof G),
      ∃ w : PNP.ParallelKtAndWeakProofBarrier.TTWord,
        efRefutationVerifier.accepts (SATCertificate.encodeFormula (threeColorCNF G).toFormula) w = true) ∧
    ((∀ L : PNP.BinaryMachine.Word → Bool,
        SATCertificate.InNP L → PolyTimeReduces L satWord) →
      ((∀ L : PNP.BinaryMachine.Word → Bool,
          SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x)) ↔
        (∃ V : CookReckhowVerifier, PolyBoundedProofs V)))

/-- **Grand Graph `3`-Colorability & Hajós–Extended-Frege Proof-Complexity Atlas
(`graph_coloring_and_hajos_ef_grand_atlas`):**
Master Lean 4 theorem uniting:
1. Hajós's (1961) soundness and completeness for non-`3`-colorability;
2. Pitassi–Urquhart's (1995) bidirectional `p`-equivalence between the Hajós calculus and Extended
   Resolution / Extended Frege (`ER ≡_p EF ≡_p SF ≡_p SF₀₁ ≡_p CF`), plus Hajós `p`-simulations of
   `DAGFrege`, `TreeFrege`, `PK-Frege`, and `DAGRes`;
3. Beame–Culberson–Mitchell–Moore (2005) `2^{Ω(n)}` random `3`-coloring Resolution / `TreeRes` /
   `CDCL` lower bounds (`graph_coloring_proof_complexity_grand_atlas`);
4. The unconditional Diffie–Hellman cryptographic non-interpolation barrier ruling out polynomial
   feasible interpolation for Hajós, `ER`, and `EF` under `DiffieHellmanBitHardness`; and
5. Constructive `efRefutationVerifier` acceptance of Hajós refutations and the Cook–Reckhow
   `NP = coNP` characterization. -/
theorem graph_coloring_and_hajos_ef_grand_atlas : GraphColoringAndHajosEFAtlasPackage where
  hajos_sound_complete := fun G =>
    ⟨(hajos_sound_and_complete G).symm, ⟨fun h => ⟨hajos_complete G h⟩, fun ⟨π⟩ => hajosProof_sound π⟩⟩
  er_ef_p_sim_hajos := ⟨fun π => ⟨hajosToER π, er_p_simulates_hajos π⟩, ef_p_simulates_hajos⟩
  hajos_p_sim_cluster :=
    ⟨hajos_p_simulates_er, hajos_p_simulates_ef, hajos_p_simulates_dagFrege,
     hajos_p_simulates_treeFrege, hajos_p_simulates_pkFrege, hajos_p_simulates_dagRes⟩
  ef_cluster_equiv := ⟨er_p_equiv_ef, ef_p_equiv_sf, ef_p_equiv_sf01, ef_p_equivalent_cf⟩
  bcmm_coloring_atlas := graph_coloring_proof_complexity_grand_atlas
  dh_non_interpolation :=
    ⟨hajos_non_interpolation_barrier.2.2, er_non_interpolation_barrier.2.2,
     ef_non_interpolation_barrier.2.2⟩
  cook_reckhow_bridge :=
    ⟨fun π => hajosProof_accepted_by_efRefutationVerifier π,
     fun hCL => np_closed_under_complement_iff hCL⟩

end PNP.GraphColoringAndHajosEFAtlas
