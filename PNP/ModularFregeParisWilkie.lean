/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE and LICENSE-MIT.
-/
import PNP.ModularFregeTranslation

/-!
# Modular Frege Gate Extensionality and `V⁰[p] → AC⁰[p]`-Frege Paris–Wilkie Translation

This module develops two foundational components for constant-depth modular Frege systems
`AC⁰[p]`-Frege:

1. **`MOD_p` Gate Extensionality (`Section 1`):**
   - Appending arbitrary derivations into trace states (`AC0ModPTraceState.appendDeriv`),
   - Contextual elementwise equivalence lifting (`modPGateExtTrace`, `modPGateExtDeriv`,
     `modPGateExtIffDeriv`): deriving `H ∪ {.modPGate r xs} ⊢ [.modPGate r ys]` in polynomial
     size whenever `H ⊢ xᵢ ↔ yᵢ` holds for every index `i`, plus `modPAllTrueDeriv` for blocks of
     derivably true predicates.

2. **Paris–Wilkie Propositional Translation `V⁰[p] → AC⁰[p]`-Frege (`Section 2`):**
   - Soundness-preserving translation of every `V0ModPProof` derivation into polynomial-size,
     constant-depth `AC⁰[p]`-Frege (`v0ModP_translates_to_ac0ModPFrege`) and the reflection
     impossibility corollary `ac0ModP_lower_bound_implies_v0ModP_unprovable`.

## References
- Maciel & Pitassi (1998), *Towards a Lower Bound for Bounded-Depth `AC⁰[p]`-Frege*, §3.
- Paris & Wilkie (1985); Krajíček (1995), *Bounded Arithmetic, Propositional Logic, and Complexity
  Theory*, Ch. 9 & 12 (Paris–Wilkie translation for `V⁰[p]` and `AC⁰[p]`-Frege).
- Prior-art audit: credits `cslib-frontier` (`Logics/Propositional/ParitySystem/Tseitin.lean`,
  `Logics/Propositional/Frege.lean`) and `open-goat/pequalnp-proofs` (`Defs/ProofComplexityLin.lean`)
  for base propositional/Frege definitions; zero prior mechanizations of `AC⁰[p]`-Frege gate
  extensionality or `V⁰[p] → AC⁰[p]`-Frege translation exist in either repository.
-/

namespace PNP.ModularFregeParisWilkie

open PNP.ModularFregeCore
open PNP.ModularFregeTranslation
open PNP.ModularBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregeTseitinCore
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution
open PNP.BoundedDepthFregeAndInterpolation hiding Word

/-! ## Section 1: `MOD_p` Gate Extensionality and All-True Block Packing -/

/-- Append a complete `AC0ModPFregeDerivation` onto an `AC0ModPTraceState`, returning the new
trace state and the index containing `target`. -/
def AC0ModPTraceState.appendDeriv {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    {target : AC0ModPSequent p n} (st : AC0ModPTraceState p n hp cnf d)
    (D : AC0ModPFregeDerivation p hp cnf d target) :
    { out : AC0ModPTraceState p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 = some target ∧
      out.1.sumSize ≤ st.sumSize + D.symbolSize ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
  let stD : AC0ModPTraceState p n hp cnf d :=
    { steps := D.steps
      valid := D.valid
      depth_le := D.depth_le }
  let r := AC0ModPTraceState.appendState st stD
  ⟨(r.1.1, r.1.2 + (D.steps.length - 1)),
    r.2.2.2.2 (D.steps.length - 1) target D.getElem?_last,
    by
      have hss : stD.sumSize + 1 = D.symbolSize := rfl
      have hsum := r.2.2.1
      dsimp only
      omega,
    r.2.2.2.1⟩

/-- Sequent depth is at most `d` whenever every formula on both sides has depth at most `d`. -/
theorem seq_depth_le_of_mem {p n : Nat} {Γ Δ : List (AC0ModPFormula p n)} {D : Nat}
    (hL : ∀ x ∈ Γ, x.depth ≤ D) (hR : ∀ y ∈ Δ, y.depth ≤ D) :
    (AC0ModPSequent.mk Γ Δ).depth ≤ D :=
  seq_depth_le_of_all hL hR

/-- Trivial depth bound for the empty formula list. -/
private theorem seq_nil_d {p n : Nat} (D : Nat) :
    ∀ z ∈ ([] : List (AC0ModPFormula p n)), z.depth ≤ D := fun _ h => by cases h

/-- Prepend a formula depth bound onto a list depth bound. -/
private theorem seq_cons_d {p n : Nat} {a : AC0ModPFormula p n}
    {xs : List (AC0ModPFormula p n)} {D : Nat}
    (ha : a.depth ≤ D) (hxs : ∀ z ∈ xs, z.depth ≤ D) :
    ∀ z ∈ a :: xs, z.depth ≤ D := fun _ hz => by
  rcases List.mem_cons.mp hz with rfl | hrest
  · exact ha
  · exact hxs _ hrest

/-- Two-element list subset membership helper. -/
private theorem mem_pair_sub {α : Type _} {a b : α} {xs : List α}
    (ha : a ∈ xs) (hb : b ∈ xs) : ∀ z ∈ [a, b], z ∈ xs := fun _ hz => by
  rcases List.mem_cons.mp hz with rfl | hz1
  · exact ha
  · exact List.mem_singleton.mp hz1 ▸ hb

/-- Head-tail list insertion membership helper. -/
private theorem mem_ins2 {α : Type _} (a b : α) (xs : List α) :
    ∀ z ∈ a :: xs, z ∈ a :: b :: xs := fun _ hz => by
  rcases List.mem_cons.mp hz with rfl | hz1
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz1)

private theorem ext_chain_60 {s₀ s₁ s₂ s₃ s₄ s₅ B : Nat}
    (h1 : s₁ ≤ s₀ + 4 * B) (h2 : s₂ ≤ s₁ + 17 * B)
    (h3 : s₃ ≤ s₂ + 4 * B) (h4 : s₄ ≤ s₃ + 17 * B) (h5 : s₅ ≤ s₄ + 17 * B) :
    s₅ ≤ s₀ + 60 * B := by
  omega

private theorem ext_chain_160 {s₀ s₁ s₂ s₃ B : Nat}
    (h1 : s₁ ≤ s₀ + 60 * B) (h2 : s₂ ≤ s₁ + 60 * B) (h3 : s₃ ≤ s₂ + 17 * B) :
    s₃ ≤ s₀ + 160 * B := by
  omega

private def modPGateExtTrueBranch {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) (r : Fin p)
    (x y : AC0ModPFormula p n) (xs ys H : List (AC0ModPFormula p n))
    (idx_prev idx_xy : Nat)
    (h_prev : ac0ModPGet (ac0ModPRun hp [] st.steps) idx_prev =
      some ⟨.modPGate (prevMod hp r) xs :: H, [.modPGate (prevMod hp r) ys]⟩)
    (h_xy : ac0ModPGet (ac0ModPRun hp [] st.steps) idx_xy = some ⟨x :: H, [y]⟩)
    (B : Nat) (h8 : 8 ≤ B)
    (_hH_sz : AC0ModPCircuit.size.listSumSize H ≤ B - 8)
    (hbx : x.size + y.size + AC0ModPCircuit.size.listSumSize H ≤ B)
    (hbgx : (AC0ModPCircuit.modPGate r (x :: xs)).size ≤ B)
    (hbgp1x : (AC0ModPCircuit.modPGate (prevMod hp r) xs).size ≤ B)
    (hbgy : (AC0ModPCircuit.modPGate r (y :: ys)).size ≤ B)
    (hbgp1y : (AC0ModPCircuit.modPGate (prevMod hp r) ys).size ≤ B)
    (hx_d : x.depth ≤ d) (hy_d : y.depth ≤ d)
    (hH_d : ∀ h ∈ H, h.depth ≤ d)
    (hxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' xs).depth ≤ d)
    (hxxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (x :: xs)).depth ≤ d)
    (hys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' ys).depth ≤ d)
    (hyys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (y :: ys)).depth ≤ d) :
    { out : AC0ModPTraceState p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
        some ⟨x :: AC0ModPCircuit.modPGate r (x :: xs) :: H,
              [AC0ModPCircuit.modPGate r (y :: ys)]⟩ ∧
      out.1.sumSize ≤ st.sumSize + 60 * B ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
  let n0 := seq_nil_d (p := p) (n := n) d
  let sc {a xs} := @seq_cons_d p n a xs d
  let gx := AC0ModPCircuit.modPGate r (x :: xs)
  let gp1x := AC0ModPCircuit.modPGate (prevMod hp r) xs
  let gy := AC0ModPCircuit.modPGate r (y :: ys)
  let gp1y := AC0ModPCircuit.modPGate (prevMod hp r) ys
  let ⟨⟨st1, idx_s1⟩, hs1_get, hs1_sz, hs1_mono⟩ :=
    tracePushBound st (.modPStepTrueOut r x xs) rfl B
      (seq_depth_le_of_mem (sc hx_d (sc (hxxs_d r) n0))
        (sc (hxs_d (prevMod hp r)) n0))
      (by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, gx, gp1x]
        omega)
  let ⟨⟨st2, idx_c1⟩, hc1_get, hc1_sz, hc1_mono⟩ :=
    traceCutBound st1 idx_s1 idx_prev
      [x, gx] [gp1x] (gp1x :: H) [gp1y] gp1x (x :: gx :: H) [gp1y]
      hs1_get (hs1_mono _ _ h_prev)
      (mem_pair_sub (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_self ..)
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx1)))
      (fun _ hy => hy)
      (seq_depth_le_of_mem (sc hx_d (sc (hxxs_d r) hH_d))
        (sc (hxs_d (prevMod hp r)) (sc (hys_d (prevMod hp r)) n0)))
      (seq_depth_le_of_mem
        (sc (hxs_d (prevMod hp r)) (sc hx_d (sc (hxxs_d r) hH_d)))
        (sc (hys_d (prevMod hp r)) n0))
      (seq_depth_le_of_mem (sc hx_d (sc (hxxs_d r) hH_d))
        (sc (hys_d (prevMod hp r)) n0))
      B h8 hbgp1x
      (by
        dsimp only [AC0ModPCircuit.size.listSumSize, gx, gp1y]
        omega)
  let ⟨⟨st3, idx_s2⟩, hs2_get, hs2_sz, hs2_mono⟩ :=
    tracePushBound st2 (.modPStepTrueIn r y ys) rfl B
      (seq_depth_le_of_mem (sc hy_d (sc (hys_d (prevMod hp r)) n0))
        (sc (hyys_d r) n0))
      (by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, gp1y, gy]
        omega)
  let ⟨⟨st4, idx_c2⟩, hc2_get, hc2_sz, hc2_mono⟩ :=
    traceCutBound st3 idx_c1 idx_s2
      (x :: gx :: H) [gp1y] [y, gp1y] [gy] gp1y (x :: y :: gx :: H) [gy]
      (hs2_mono _ _ hc1_get) hs2_get
      (mem_ins2 x y (gx :: H))
      (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_self ..)
      (mem_pair_sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (List.mem_cons_self ..))
      (fun _ hy => hy)
      (seq_depth_le_of_mem (sc hx_d (sc hy_d (sc (hxxs_d r) hH_d)))
        (sc (hys_d (prevMod hp r)) (sc (hyys_d r) n0)))
      (seq_depth_le_of_mem
        (sc (hys_d (prevMod hp r))
          (sc hx_d (sc hy_d (sc (hxxs_d r) hH_d))))
        (sc (hyys_d r) n0))
      (seq_depth_le_of_mem (sc hx_d (sc hy_d (sc (hxxs_d r) hH_d)))
        (sc (hyys_d r) n0))
      B h8 hbgp1y
      (by
        dsimp only [AC0ModPCircuit.size.listSumSize, gx, gy]
        omega)
  let hxy4 := hc2_mono _ _ (hs2_mono _ _ (hc1_mono _ _ (hs1_mono _ _ h_xy)))
  let ⟨⟨st5, idx_c3⟩, hc3_get, hc3_sz, hc3_mono⟩ :=
    traceCutBound st4 idx_xy idx_c2
      (x :: H) [y] (x :: y :: gx :: H) [gy] y (x :: gx :: H) [gy]
      hxy4 hc2_get
      (mem_ins2 x gx H)
      (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_self ..)
      (fun _ hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx2))
      (fun _ hy => hy)
      (seq_depth_le_of_mem (sc hx_d (sc (hxxs_d r) hH_d))
        (sc hy_d (sc (hyys_d r) n0)))
      (seq_depth_le_of_mem (sc hy_d (sc hx_d (sc (hxxs_d r) hH_d)))
        (sc (hyys_d r) n0))
      (seq_depth_le_of_mem (sc hx_d (sc (hxxs_d r) hH_d))
        (sc (hyys_d r) n0))
      B h8 (by omega)
      (by
        dsimp only [AC0ModPCircuit.size.listSumSize, gx, gy]
        omega)
  ⟨(st5, idx_c3), hc3_get,
    ext_chain_60 hs1_sz hc1_sz hs2_sz hc2_sz hc3_sz,
    fun i S hi => hc3_mono _ _ (hc2_mono _ _ (hs2_mono _ _ (hc1_mono _ _ (hs1_mono _ _ hi))))⟩

private def modPGateExtFalseBranch {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) (r : Fin p)
    (x y : AC0ModPFormula p n) (xs ys H : List (AC0ModPFormula p n))
    (idx_r idx_yx : Nat)
    (h_r : ac0ModPGet (ac0ModPRun hp [] st.steps) idx_r =
      some ⟨AC0ModPCircuit.modPGate r xs :: H, [AC0ModPCircuit.modPGate r ys]⟩)
    (h_yx : ac0ModPGet (ac0ModPRun hp [] st.steps) idx_yx = some ⟨y :: H, [x]⟩)
    (B : Nat) (h8 : 8 ≤ B)
    (_hH_sz : AC0ModPCircuit.size.listSumSize H ≤ B - 8)
    (hbx : x.size + y.size + AC0ModPCircuit.size.listSumSize H ≤ B)
    (hbgx : (AC0ModPCircuit.modPGate r (x :: xs)).size ≤ B)
    (hbg0x : (AC0ModPCircuit.modPGate r xs).size ≤ B)
    (hbgy : (AC0ModPCircuit.modPGate r (y :: ys)).size ≤ B)
    (hbg0y : (AC0ModPCircuit.modPGate r ys).size ≤ B)
    (hx_d : x.depth ≤ d) (hy_d : y.depth ≤ d)
    (hH_d : ∀ h ∈ H, h.depth ≤ d)
    (hxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' xs).depth ≤ d)
    (hxxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (x :: xs)).depth ≤ d)
    (hys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' ys).depth ≤ d)
    (hyys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (y :: ys)).depth ≤ d) :
    { out : AC0ModPTraceState p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
        some ⟨AC0ModPCircuit.modPGate r (x :: xs) :: H,
              [x, AC0ModPCircuit.modPGate r (y :: ys)]⟩ ∧
      out.1.sumSize ≤ st.sumSize + 60 * B ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
  let n0 := seq_nil_d (p := p) (n := n) d
  let sc {a xs} := @seq_cons_d p n a xs d
  let gx := AC0ModPCircuit.modPGate r (x :: xs)
  let g0x := AC0ModPCircuit.modPGate r xs
  let gy := AC0ModPCircuit.modPGate r (y :: ys)
  let g0y := AC0ModPCircuit.modPGate r ys
  let ⟨⟨st1, idx_s1⟩, hs1_get, hs1_sz, hs1_mono⟩ :=
    tracePushBound st (.modPStepFalseOut r x xs) rfl B
      (seq_depth_le_of_mem (sc (hxxs_d r) n0)
        (sc hx_d (sc (hxs_d r) n0)))
      (by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, gx, g0x]
        omega)
  let ⟨⟨st2, idx_c1⟩, hc1_get, hc1_sz, hc1_mono⟩ :=
    traceCutBound st1 idx_s1 idx_r
      [gx] [x, g0x] (g0x :: H) [g0y] g0x (gx :: H) [x, g0y]
      hs1_get (hs1_mono _ _ h_r)
      (fun _ hx => List.mem_singleton.mp hx ▸ List.mem_cons_self ..)
      (mem_pair_sub (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..))
      (mem_ins2 g0x gx H)
      (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
      (seq_depth_le_of_mem (sc (hxxs_d r) hH_d)
        (sc (hxs_d r) (sc hx_d (sc (hys_d r) n0))))
      (seq_depth_le_of_mem (sc (hxs_d r) (sc (hxxs_d r) hH_d))
        (sc hx_d (sc (hys_d r) n0)))
      (seq_depth_le_of_mem (sc (hxxs_d r) hH_d)
        (sc hx_d (sc (hys_d r) n0)))
      B h8 hbg0x
      (by
        dsimp only [AC0ModPCircuit.size.listSumSize, gx, g0y]
        omega)
  let ⟨⟨st3, idx_s2⟩, hs2_get, hs2_sz, hs2_mono⟩ :=
    tracePushBound st2 (.modPStepFalseIn r y ys) rfl B
      (seq_depth_le_of_mem (sc (hys_d r) n0)
        (sc hy_d (sc (hyys_d r) n0)))
      (by
        dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
          AC0ModPCircuit.size.listSumSize, g0y, gy]
        omega)
  let ⟨⟨st4, idx_c2⟩, hc2_get, hc2_sz, hc2_mono⟩ :=
    traceCutBound st3 idx_c1 idx_s2
      (gx :: H) [x, g0y] [g0y] [y, gy] g0y (gx :: H) [x, y, gy]
      (hs2_mono _ _ hc1_get) hs2_get
      (fun _ hx => hx)
      (mem_pair_sub (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..))
      (fun _ hx => List.mem_singleton.mp hx ▸ List.mem_cons_self ..)
      (fun _ hy => by
        rcases List.mem_cons.mp hy with rfl | hy1
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · rw [List.mem_singleton.mp hy1]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (seq_depth_le_of_mem (sc (hxxs_d r) hH_d)
        (sc (hys_d r) (sc hx_d (sc hy_d (sc (hyys_d r) n0)))))
      (seq_depth_le_of_mem (sc (hys_d r) (sc (hxxs_d r) hH_d))
        (sc hx_d (sc hy_d (sc (hyys_d r) n0))))
      (seq_depth_le_of_mem (sc (hxxs_d r) hH_d)
        (sc hx_d (sc hy_d (sc (hyys_d r) n0))))
      B h8 hbg0y
      (by
        dsimp only [AC0ModPCircuit.size.listSumSize, gx, gy]
        omega)
  let hyx4 := hc2_mono _ _ (hs2_mono _ _ (hc1_mono _ _ (hs1_mono _ _ h_yx)))
  let ⟨⟨st5, idx_c3⟩, hc3_get, hc3_sz, hc3_mono⟩ :=
    traceCutBound st4 idx_c2 idx_yx
      (gx :: H) [x, y, gy] (y :: H) [x] y (gx :: H) [x, gy]
      hc2_get hyx4
      (fun _ hx => hx)
      (fun _ hy => by
        rcases List.mem_cons.mp hy with rfl | hy1
        · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · rcases List.mem_cons.mp hy1 with rfl | hy2
          · exact List.mem_cons_self ..
          · rw [List.mem_singleton.mp hy2]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (mem_ins2 y gx H)
      (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_self ..)
      (seq_depth_le_of_mem (sc (hxxs_d r) hH_d)
        (sc hy_d (sc hx_d (sc (hyys_d r) n0))))
      (seq_depth_le_of_mem (sc hy_d (sc (hxxs_d r) hH_d))
        (sc hx_d (sc (hyys_d r) n0)))
      (seq_depth_le_of_mem (sc (hxxs_d r) hH_d)
        (sc hx_d (sc (hyys_d r) n0)))
      B h8 (by omega)
      (by
        dsimp only [AC0ModPCircuit.size.listSumSize, gx, gy]
        omega)
  ⟨(st5, idx_c3), hc3_get,
    ext_chain_60 hs1_sz hc1_sz hs2_sz hc2_sz hc3_sz,
    fun i S hi => hc3_mono _ _ (hc2_mono _ _ (hs2_mono _ _ (hc1_mono _ _ (hs1_mono _ _ hi))))⟩

private def modPGateExtStep {p n : Nat} {hp : 0 < p} {cnf : CNF n} {d : Nat}
    (st : AC0ModPTraceState p n hp cnf d) (r : Fin p)
    (x y : AC0ModPFormula p n) (xs ys H : List (AC0ModPFormula p n))
    (idx_prev idx_r idx_xy idx_yx : Nat)
    (h_prev : ac0ModPGet (ac0ModPRun hp [] st.steps) idx_prev =
      some ⟨.modPGate (prevMod hp r) xs :: H, [.modPGate (prevMod hp r) ys]⟩)
    (h_r : ac0ModPGet (ac0ModPRun hp [] st.steps) idx_r =
      some ⟨.modPGate r xs :: H, [.modPGate r ys]⟩)
    (h_xy : ac0ModPGet (ac0ModPRun hp [] st.steps) idx_xy = some ⟨x :: H, [y]⟩)
    (h_yx : ac0ModPGet (ac0ModPRun hp [] st.steps) idx_yx = some ⟨y :: H, [x]⟩)
    (hx_d : x.depth ≤ d) (hy_d : y.depth ≤ d)
    (hH_d : ∀ h ∈ H, h.depth ≤ d)
    (hxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' xs).depth ≤ d)
    (hxxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (x :: xs)).depth ≤ d)
    (hys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' ys).depth ≤ d)
    (hyys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (y :: ys)).depth ≤ d) :
    { out : AC0ModPTraceState p n hp cnf d × Nat //
      ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
        some ⟨AC0ModPCircuit.modPGate r (x :: xs) :: H,
              [AC0ModPCircuit.modPGate r (y :: ys)]⟩ ∧
      out.1.sumSize ≤ st.sumSize + 160 *
        (x.size + y.size + AC0ModPCircuit.size.listSumSize xs +
          AC0ModPCircuit.size.listSumSize ys + AC0ModPCircuit.size.listSumSize H + 12) ∧
      ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
  let n0 := seq_nil_d (p := p) (n := n) d
  let sc {a xs} := @seq_cons_d p n a xs d
  let B := x.size + y.size + AC0ModPCircuit.size.listSumSize xs +
    AC0ModPCircuit.size.listSumSize ys + AC0ModPCircuit.size.listSumSize H + 12
  let gx := AC0ModPCircuit.modPGate r (x :: xs)
  let gy := AC0ModPCircuit.modPGate r (y :: ys)
  have h8 : 8 ≤ B := by
    dsimp only [B]
    omega
  have hH_sz : AC0ModPCircuit.size.listSumSize H ≤ B - 8 := by
    dsimp only [B]
    omega
  have hbx : x.size + y.size + AC0ModPCircuit.size.listSumSize H ≤ B := by
    dsimp only [B]
    omega
  have hbgx : gx.size ≤ B := by
    dsimp only [gx, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize, B]
    omega
  have hbgp1x : (AC0ModPCircuit.modPGate (prevMod hp r) xs).size ≤ B := by
    dsimp only [AC0ModPCircuit.size, B]
    omega
  have hbg0x : (AC0ModPCircuit.modPGate r xs).size ≤ B := by
    dsimp only [AC0ModPCircuit.size, B]
    omega
  have hbgy : gy.size ≤ B := by
    dsimp only [gy, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize, B]
    omega
  have hbgp1y : (AC0ModPCircuit.modPGate (prevMod hp r) ys).size ≤ B := by
    dsimp only [AC0ModPCircuit.size, B]
    omega
  have hbg0y : (AC0ModPCircuit.modPGate r ys).size ≤ B := by
    dsimp only [AC0ModPCircuit.size, B]
    omega
  let ⟨⟨st1, idx_f⟩, hf_get, hf_sz, hf_mono⟩ :=
    modPGateExtFalseBranch st r x y xs ys H idx_r idx_yx h_r h_yx
      B h8 hH_sz hbx hbgx hbg0x hbgy hbg0y hx_d hy_d hH_d hxs_d hxxs_d hys_d hyys_d
  let ⟨⟨st2, idx_t⟩, ht_get, ht_sz, ht_mono⟩ :=
    modPGateExtTrueBranch st1 r x y xs ys H idx_prev idx_xy
      (hf_mono _ _ h_prev) (hf_mono _ _ h_xy)
      B h8 hH_sz hbx hbgx hbgp1x hbgy hbgp1y hx_d hy_d hH_d hxs_d hxxs_d hys_d hyys_d
  let ⟨⟨st3, idx_c⟩, hc_get, hc_sz, hc_mono⟩ :=
    traceCutBound st2 idx_f idx_t
      (gx :: H) [x, gy] (x :: gx :: H) [gy] x (gx :: H) [gy]
      (ht_mono _ _ hf_get) ht_get
      (fun _ hx => hx)
      (fun _ hy => hy)
      (fun _ hx => hx)
      (fun _ hy => hy)
      (seq_depth_le_of_mem (sc (hxxs_d r) hH_d)
        (sc hx_d (sc (hyys_d r) n0)))
      (seq_depth_le_of_mem (sc hx_d (sc (hxxs_d r) hH_d))
        (sc (hyys_d r) n0))
      (seq_depth_le_of_mem (sc (hxxs_d r) hH_d)
        (sc (hyys_d r) n0))
      B h8 (by omega)
      (by
        dsimp only [AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize, gx, gy, B]
        omega)
  ⟨(st3, idx_c), hc_get, ext_chain_160 hf_sz ht_sz hc_sz,
    fun i S hi => hc_mono _ _ (ht_mono _ _ (hf_mono _ _ hi))⟩

/-- Base trace builder for `modPGateExtTrace` on an empty pair list. -/
private def modPGateExtBase {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (H : List (AC0ModPFormula p n)) (hd_H : ∀ h ∈ H, h.depth ≤ d) (hd1 : 1 ≤ d) :
    { T : ModPAllResiduesTrace p n hp cnf d
        (fun r => .modPGate r [] :: H) (fun r => [.modPGate r []]) //
      T.toTraceState.sumSize ≤ 4 * p * (AC0ModPCircuit.size.listSumSize H + 12) } :=
  let B := AC0ModPCircuit.size.listSumSize H + 12
  let stepFn (r : Fin p) (st : AC0ModPTraceState p n hp cnf d)
      (_ : ∀ i S, ac0ModPGet (ac0ModPRun hp [] (AC0ModPTraceState.empty hp cnf d).steps) i =
        some S → ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) :
      { out : AC0ModPTraceState p n hp cnf d × Nat //
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
          some ⟨AC0ModPCircuit.modPGate r [] :: H, [AC0ModPCircuit.modPGate r []]⟩ ∧
        out.1.sumSize ≤ st.sumSize + 4 * B ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
    have hdw : max (AC0ModPCircuit.modPGate (p := p) (n := n) r []).depth
        (AC0ModPSequent.mk (AC0ModPCircuit.modPGate r [] :: H)
          [AC0ModPCircuit.modPGate r []]).depth ≤ d :=
      Nat.max_le.mpr ⟨by
        dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
        omega,
        seq_depth_le_of_mem
          (fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz1
            · dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
              omega
            · exact hd_H z hz1)
          (fun z hz => by
            rw [List.mem_singleton.mp hz]
            dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
            omega)⟩
    let d_ax := AC0ModPFregeDerivation.axDeriv hp cnf (.modPGate r [])
    let d_raw := d_ax.structDeriv (AC0ModPCircuit.modPGate r [] :: H)
      [AC0ModPCircuit.modPGate r []]
      (fun _ hx => List.mem_singleton.mp hx ▸ List.mem_cons_self ..)
      (fun _ hy => hy)
    let d_st : AC0ModPFregeDerivation p hp cnf d
        ⟨AC0ModPCircuit.modPGate r [] :: H, [AC0ModPCircuit.modPGate r []]⟩ :=
      d_raw.weakenDepth hdw
    let out := st.appendDeriv d_st
    have hB2 : out.1.1.sumSize ≤ st.sumSize + 4 * B := by
      have hd_ax_sz : d_ax.symbolSize = 4 := by
        rw [AC0ModPFregeDerivation.axDeriv_symbolSize]
        rfl
      have hst_sz := d_ax.structDeriv_symbolSize (AC0ModPCircuit.modPGate r [] :: H)
        [AC0ModPCircuit.modPGate r []]
        (fun _ hx => List.mem_singleton.mp hx ▸ List.mem_cons_self ..)
        (fun _ hy => hy)
      have hw : d_st.symbolSize = d_raw.symbolSize :=
        AC0ModPFregeDerivation.weakenDepth_symbolSize d_raw hdw
      dsimp only [d_raw] at hw
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
        AC0ModPCircuit.size, B] at hst_sz
      have h2 := out.2.2.1
      omega
    ⟨out.1, out.2.1, hB2, out.2.2.2⟩
  let T := buildFinPTrace hp cnf d (4 * B) (AC0ModPTraceState.empty hp cnf d) stepFn
  ⟨T.1, Nat.le_trans T.2.1 (by
    have h0 : (AC0ModPTraceState.empty hp cnf d).sumSize = 0 := rfl
    rw [h0, Nat.zero_add]
    dsimp only [B]
    exact Nat.le_of_eq (by ac_rfl))⟩

/-- Arithmetic helper for one recursive extension step of `modPGateExtTrace`. -/
private theorem modPGateExtPairStep_arith
    {sumT sumA sumB sumRec dxy dyx M base step_rec step p B B_tot len : Nat}
    (hT : sumT ≤ sumB + p * (160 * B))
    (hyx : sumB ≤ sumA + dyx) (hxy : sumA ≤ sumRec + dxy)
    (hrec : sumRec ≤ base + len * step_rec)
    (hstep_le : step_rec ≤ step)
    (hDxy : dxy ≤ M) (hDyx : dyx ≤ M)
    (hadd : p * (160 * B) = 160 * p * B_tot)
    (hstep_eq : step = 2 * M + 160 * p * B_tot) :
    sumT ≤ base + (len + 1) * step := by
  have h1 : len * step_rec ≤ len * step := Nat.mul_le_mul_left len hstep_le
  rw [Nat.succ_mul]
  omega

/-- Inductive trace step for `modPGateExtTrace`. -/
private def modPGateExtPairStep {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (H : List (AC0ModPFormula p n)) (hd_H : ∀ h ∈ H, h.depth ≤ d)
    (x y : AC0ModPFormula p n) (rest : List (AC0ModPFormula p n × AC0ModPFormula p n))
    (M : Nat)
    (hd : 1 + max (AC0ModPCircuit.depth.listMaxDepth (((x, y) :: rest).map Prod.fst))
      (AC0ModPCircuit.depth.listMaxDepth (((x, y) :: rest).map Prod.snd)) ≤ d)
    (T' : ModPAllResiduesTrace p n hp cnf d
      (fun r => .modPGate r (rest.map Prod.fst) :: H)
      (fun r => [.modPGate r (rest.map Prod.snd)]))
    (hT' : T'.toTraceState.sumSize ≤
      4 * p * (AC0ModPCircuit.size.listSumSize H + 12) +
        rest.length * (2 * M + 160 * p *
          (AC0ModPCircuit.size.listSumSize (rest.map Prod.fst) +
            AC0ModPCircuit.size.listSumSize (rest.map Prod.snd) +
            AC0ModPCircuit.size.listSumSize H + 12)))
    (D_xy : AC0ModPFregeDerivation p hp cnf d ⟨x :: H, [y]⟩) (hD_xy : D_xy.symbolSize ≤ M)
    (D_yx : AC0ModPFregeDerivation p hp cnf d ⟨y :: H, [x]⟩) (hD_yx : D_yx.symbolSize ≤ M) :
    { T : ModPAllResiduesTrace p n hp cnf d
        (fun r => .modPGate r (((x, y) :: rest).map Prod.fst) :: H)
        (fun r => [.modPGate r (((x, y) :: rest).map Prod.snd)]) //
      T.toTraceState.sumSize ≤
        4 * p * (AC0ModPCircuit.size.listSumSize H + 12) +
          ((x, y) :: rest).length * (2 * M + 160 * p *
            (AC0ModPCircuit.size.listSumSize (((x, y) :: rest).map Prod.fst) +
              AC0ModPCircuit.size.listSumSize (((x, y) :: rest).map Prod.snd) +
              AC0ModPCircuit.size.listSumSize H + 12)) } :=
  let xs := rest.map Prod.fst
  let ys := rest.map Prod.snd
  let r_xy := T'.toTraceState.appendDeriv D_xy
  let r_yx := r_xy.1.1.appendDeriv D_yx
  let st_b := r_yx.1.1
  let B := x.size + y.size + AC0ModPCircuit.size.listSumSize xs +
    AC0ModPCircuit.size.listSumSize ys + AC0ModPCircuit.size.listSumSize H + 12
  have hd' : 1 + max (max x.depth (AC0ModPCircuit.depth.listMaxDepth xs))
      (max y.depth (AC0ModPCircuit.depth.listMaxDepth ys)) ≤ d := by
    simpa only [xs, ys, List.map_cons, AC0ModPCircuit.depth.listMaxDepth] using hd
  have hx_d : x.depth ≤ d := by omega
  have hy_d : y.depth ≤ d := by omega
  have hxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' xs).depth ≤ d := fun _ => by
    dsimp only [AC0ModPCircuit.depth]
    omega
  have hxxs_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (x :: xs)).depth ≤ d := fun _ => by
    dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
    omega
  have hys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' ys).depth ≤ d := fun _ => by
    dsimp only [AC0ModPCircuit.depth]
    omega
  have hyys_d : ∀ r' : Fin p, (AC0ModPCircuit.modPGate r' (y :: ys)).depth ≤ d := fun _ => by
    dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
    omega
  let stepFn (r : Fin p) (st : AC0ModPTraceState p n hp cnf d)
      (hmono : ∀ i S, ac0ModPGet (ac0ModPRun hp [] st_b.steps) i = some S →
        ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S) :
      { out : AC0ModPTraceState p n hp cnf d × Nat //
        ac0ModPGet (ac0ModPRun hp [] out.1.steps) out.2 =
          some ⟨.modPGate r (x :: xs) :: H, [.modPGate r (y :: ys)]⟩ ∧
        out.1.sumSize ≤ st.sumSize + 160 * B ∧
        ∀ i S, ac0ModPGet (ac0ModPRun hp [] st.steps) i = some S →
          ac0ModPGet (ac0ModPRun hp [] out.1.steps) i = some S } :=
    modPGateExtStep st r x y xs ys H (T'.idxs (prevMod hp r)) (T'.idxs r) r_xy.1.2 r_yx.1.2
      (hmono _ _ (r_yx.2.2.2 _ _ (r_xy.2.2.2 _ _ (T'.get_eq (prevMod hp r)))))
      (hmono _ _ (r_yx.2.2.2 _ _ (r_xy.2.2.2 _ _ (T'.get_eq r))))
      (hmono _ _ (r_yx.2.2.2 _ _ r_xy.2.1))
      (hmono _ _ r_yx.2.1)
      hx_d hy_d hd_H hxs_d hxxs_d hys_d hyys_d
  let T := buildFinPTrace hp cnf d (160 * B) st_b stepFn
  ⟨T.1, by
    let B_tot := AC0ModPCircuit.size.listSumSize (((x, y) :: rest).map Prod.fst) +
      AC0ModPCircuit.size.listSumSize (((x, y) :: rest).map Prod.snd) +
      AC0ModPCircuit.size.listSumSize H + 12
    let B_rec := AC0ModPCircuit.size.listSumSize xs + AC0ModPCircuit.size.listSumSize ys +
      AC0ModPCircuit.size.listSumSize H + 12
    have hB : B = B_tot := by
      dsimp only [B, B_tot, xs, ys, List.map, AC0ModPCircuit.size.listSumSize]
      omega
    have hsub : B_rec ≤ B_tot := by
      dsimp only [B_rec, B_tot, xs, ys, List.map, AC0ModPCircuit.size.listSumSize]
      omega
    have hstep_le : 2 * M + 160 * p * B_rec ≤ 2 * M + 160 * p * B_tot :=
      Nat.add_le_add_left (Nat.mul_le_mul_left (160 * p) hsub) (2 * M)
    have hadd : p * (160 * B) = 160 * p * B_tot := by
      rw [hB]
      ac_rfl
    change T.1.toTraceState.sumSize ≤
      4 * p * (AC0ModPCircuit.size.listSumSize H + 12) +
        ((x, y) :: rest).length * (2 * M + 160 * p * B_tot)
    exact modPGateExtPairStep_arith T.2.1 r_yx.2.2.1 r_xy.2.2.1 hT' hstep_le hD_xy hD_yx hadd rfl⟩

/-- Build a contextual all-residue trace `H ∪ {.modPGate r xs} ⊢ [.modPGate r ys]` in
polynomial size whenever each pair `(x, y) ∈ pairs` admits both directions `x :: H ⊢ [y]`
and `y :: H ⊢ [x]` of symbol size `≤ M`. -/
def modPGateExtTrace {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (H : List (AC0ModPFormula p n)) (hd_H : ∀ h ∈ H, h.depth ≤ d) :
    ∀ (pairs : List (AC0ModPFormula p n × AC0ModPFormula p n)) (M : Nat),
      1 + max (AC0ModPCircuit.depth.listMaxDepth (pairs.map Prod.fst))
        (AC0ModPCircuit.depth.listMaxDepth (pairs.map Prod.snd)) ≤ d →
      (∀ q ∈ pairs,
        { D : AC0ModPFregeDerivation p hp cnf d ⟨q.1 :: H, [q.2]⟩ // D.symbolSize ≤ M } ×
        { D : AC0ModPFregeDerivation p hp cnf d ⟨q.2 :: H, [q.1]⟩ // D.symbolSize ≤ M }) →
      { T : ModPAllResiduesTrace p n hp cnf d
          (fun r => .modPGate r (pairs.map Prod.fst) :: H)
          (fun r => [.modPGate r (pairs.map Prod.snd)]) //
        T.toTraceState.sumSize ≤
          4 * p * (AC0ModPCircuit.size.listSumSize H + 12) +
            pairs.length * (2 * M + 160 * p *
              (AC0ModPCircuit.size.listSumSize (pairs.map Prod.fst) +
                AC0ModPCircuit.size.listSumSize (pairs.map Prod.snd) +
                AC0ModPCircuit.size.listSumSize H + 12)) }
  | [], _, hd, _ => by
      have hd1 : 1 ≤ d := Nat.le_trans (Nat.le_add_right 1 _) hd
      let T := modPGateExtBase hp cnf d H hd_H hd1
      exact ⟨T.1, by
        simp only [List.map_nil, List.length_nil, Nat.zero_mul, Nat.add_zero]
        exact T.2⟩
  | (x, y) :: rest, M, hd, hderivs => by
      have hd_rest : 1 + max (AC0ModPCircuit.depth.listMaxDepth (rest.map Prod.fst))
          (AC0ModPCircuit.depth.listMaxDepth (rest.map Prod.snd)) ≤ d := by
        dsimp only [List.map, AC0ModPCircuit.depth.listMaxDepth] at hd
        omega
      let recT := modPGateExtTrace hp cnf d H hd_H rest M hd_rest
        (fun q hq => hderivs q (List.mem_cons_of_mem _ hq))
      let pxy := hderivs (x, y) (List.mem_cons_self ..)
      exact modPGateExtPairStep hp cnf d H hd_H x y rest M hd recT.1 recT.2
        pxy.1.1 pxy.1.2 pxy.2.1 pxy.2.2

/-- Extract a single-residue extensionality derivation `H ∪ {.modPGate r xs} ⊢ [.modPGate r ys]`
from pairwise equivalences `x :: H ⊢ [y]` and `y :: H ⊢ [x]`. -/
def modPGateExtDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (H : List (AC0ModPFormula p n))
    (hd_H : ∀ h ∈ H, h.depth ≤ d) (r : Fin p)
    (pairs : List (AC0ModPFormula p n × AC0ModPFormula p n)) (M : Nat)
    (hd : 1 + max (AC0ModPCircuit.depth.listMaxDepth (pairs.map Prod.fst))
      (AC0ModPCircuit.depth.listMaxDepth (pairs.map Prod.snd)) ≤ d)
    (hderivs : ∀ q ∈ pairs,
      { D : AC0ModPFregeDerivation p hp cnf d ⟨q.1 :: H, [q.2]⟩ // D.symbolSize ≤ M } ×
      { D : AC0ModPFregeDerivation p hp cnf d ⟨q.2 :: H, [q.1]⟩ // D.symbolSize ≤ M }) :
    { D : AC0ModPFregeDerivation p hp cnf d
        ⟨.modPGate r (pairs.map Prod.fst) :: H, [.modPGate r (pairs.map Prod.snd)]⟩ //
      D.symbolSize ≤
        5 * p * (AC0ModPCircuit.size.listSumSize H + 12) +
          pairs.length *
            (2 * M + 160 * p *
              (AC0ModPCircuit.size.listSumSize (pairs.map Prod.fst) +
                AC0ModPCircuit.size.listSumSize (pairs.map Prod.snd) +
                AC0ModPCircuit.size.listSumSize H + 12)) +
          (AC0ModPCircuit.size.listSumSize (pairs.map Prod.fst) +
            AC0ModPCircuit.size.listSumSize (pairs.map Prod.snd) +
            AC0ModPCircuit.size.listSumSize H + 12) } := by
  let ⟨T, hT⟩ := modPGateExtTrace hp cnf d H hd_H pairs M hd hderivs
  let ⟨D_raw, hD_raw⟩ := T.toDeriv r
  let S_tar : AC0ModPSequent p n :=
    ⟨.modPGate r (pairs.map Prod.fst) :: H, [.modPGate r (pairs.map Prod.snd)]⟩
  have hd_tar : S_tar.depth ≤ d := seq_depth_le_of_mem
    (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz1
      · dsimp only [AC0ModPCircuit.depth]
        omega
      · exact hd_H z hz1)
    (fun z hz => by
      rw [List.mem_singleton.mp hz]
      dsimp only [AC0ModPCircuit.depth]
      omega)
  have hd_w : max d S_tar.depth ≤ d := Nat.max_le.mpr ⟨Nat.le_refl d, hd_tar⟩
  let D := D_raw.weakenDepth hd_w
  refine ⟨D, ?_⟩
  have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize D_raw hd_w
  have hT_eq : (ac0ModPRun hp [] T.steps).foldl (fun acc S => acc + S.size) 0 =
      T.toTraceState.sumSize := rfl
  have hS_bd : S_tar.size + 1 ≤
      AC0ModPCircuit.size.listSumSize (pairs.map Prod.fst) +
        AC0ModPCircuit.size.listSumSize (pairs.map Prod.snd) +
        AC0ModPCircuit.size.listSumSize H + 12 := by
    dsimp only [S_tar, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
    omega
  have hp45 : 4 * p * (AC0ModPCircuit.size.listSumSize H + 12) ≤
      5 * p * (AC0ModPCircuit.size.listSumSize H + 12) := by
    have ha : 4 * p * (AC0ModPCircuit.size.listSumSize H + 12) =
        4 * (p * (AC0ModPCircuit.size.listSumSize H + 12)) := by ac_rfl
    have hb : 5 * p * (AC0ModPCircuit.size.listSumSize H + 12) =
        5 * (p * (AC0ModPCircuit.size.listSumSize H + 12)) := by ac_rfl
    omega
  dsimp only [D]
  rw [hw]
  dsimp only [S_tar] at hD_raw hS_bd
  rw [hT_eq] at hD_raw
  omega

/-- Arithmetic helper for `iffDerivSide`. -/
private theorem iffDerivSide_arith
    {sfin scut sw1 sst1 sw2 smp siff sx sy su sv sH siffF s1 s2 smpSeq : Nat}
    (hwf : sfin = scut) (hcut : scut ≤ sw1 + sw2 + s1)
    (hw1 : sw1 = sst1) (hst1 : sst1 = siff + s2)
    (hw2 : sw2 = smp) (hmp : smp ≤ 10 * smpSeq + 40)
    (hs1 : s1 = su + sH + sv + 1) (hs2 : s2 = su + sH + siffF + sv + 1)
    (hsmp : smpSeq = siffF + su + sH + sv + 1)
    (hsum : su + sv = sx + sy) (hiff : siffF = 2 * sx + 2 * sy + 5) :
    sfin ≤ siff + 50 * (sx + sy + sH + 12) := by
  omega

/-- Derive one direction `u :: H ⊢ [v]` from `D_iff : H ⊢ [x.iff y]` and modus ponens `D_mp`. -/
private def iffDerivSide {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (H : List (AC0ModPFormula p n)) (hd_H : ∀ h ∈ H, h.depth ≤ d)
    (x y u v : AC0ModPFormula p n) (hxy_d : (x.iff y).depth ≤ d)
    (hu_d : u.depth ≤ d) (hv_d : v.depth ≤ d)
    (hsum : u.size + v.size = x.size + y.size)
    (D_iff : AC0ModPFregeDerivation p hp cnf d ⟨H, [x.iff y]⟩)
    (D_mp : AC0ModPFregeDerivation p hp cnf
      (AC0ModPSequent.mk (x.iff y :: u :: H) [v]).depth ⟨x.iff y :: u :: H, [v]⟩)
    (hD_mp : D_mp.symbolSize ≤
      10 * (AC0ModPSequent.mk (x.iff y :: u :: H) [v]).size + 40) :
    { D : AC0ModPFregeDerivation p hp cnf d ⟨u :: H, [v]⟩ //
      D.symbolSize ≤ D_iff.symbolSize +
        50 * (x.size + y.size + AC0ModPCircuit.size.listSumSize H + 12) } :=
  let n0 := seq_nil_d (p := p) (n := n) d
  let sc {a xs} := @seq_cons_d p n a xs d
  have hd_l : max d (AC0ModPSequent.mk (u :: H) [x.iff y, v]).depth ≤ d :=
    Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem (sc hu_d hd_H)
      (sc hxy_d (sc hv_d n0))⟩
  have hd_r : (AC0ModPSequent.mk (x.iff y :: u :: H) [v]).depth ≤ d :=
    seq_depth_le_of_mem (sc hxy_d (sc hu_d hd_H))
      (sc hv_d n0)
  let D_raw := D_iff.structDeriv (u :: H) [x.iff y, v]
    (fun _ hx => List.mem_cons_of_mem _ hx)
    (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_self ..)
  let D_st := D_raw.weakenDepth hd_l
  have hd_fin : max (max d d) (AC0ModPSequent.mk (u :: H) [v]).depth ≤ d :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl d, Nat.le_refl d⟩,
      seq_depth_le_of_mem (sc hu_d hd_H) (sc hv_d n0)⟩
  let D_cut := D_st.cutDeriv (D_mp.weakenDepth hd_r)
  let D_fin := D_cut.weakenDepth hd_fin
  ⟨D_fin,
    iffDerivSide_arith
      (AC0ModPFregeDerivation.weakenDepth_symbolSize D_cut hd_fin)
      (D_st.cutDeriv_symbolSize (D_mp.weakenDepth hd_r))
      (AC0ModPFregeDerivation.weakenDepth_symbolSize D_raw hd_l)
      (D_iff.structDeriv_symbolSize (u :: H) [x.iff y, v] _ _)
      (AC0ModPFregeDerivation.weakenDepth_symbolSize D_mp hd_r)
      hD_mp
      (by simp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, Nat.add_zero, Nat.add_assoc])
      (by simp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, Nat.add_zero, Nat.add_assoc])
      (by simp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, Nat.add_zero, Nat.add_assoc])
      hsum (iff_size x y)⟩

/-- Convert a derivation `H ⊢ [x.iff y]` into the two implication-cut derivations
`x :: H ⊢ [y]` and `y :: H ⊢ [x]`. -/
def iffDerivToEquivPair {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (H : List (AC0ModPFormula p n)) (hd_H : ∀ h ∈ H, h.depth ≤ d)
    (x y : AC0ModPFormula p n) (hx_d : x.depth ≤ d) (hy_d : y.depth ≤ d)
    (hxy_d : (x.iff y).depth ≤ d)
    (D_iff : AC0ModPFregeDerivation p hp cnf d ⟨H, [x.iff y]⟩) :
    { D : AC0ModPFregeDerivation p hp cnf d ⟨x :: H, [y]⟩ //
      D.symbolSize ≤ D_iff.symbolSize +
        50 * (x.size + y.size + AC0ModPCircuit.size.listSumSize H + 12) } ×
    { D : AC0ModPFregeDerivation p hp cnf d ⟨y :: H, [x]⟩ //
      D.symbolSize ≤ D_iff.symbolSize +
        50 * (x.size + y.size + AC0ModPCircuit.size.listSumSize H + 12) } :=
  let mp1 := iffModusPonensLR hp cnf x y H []
  let mp2 := iffModusPonensRL hp cnf x y H []
  (iffDerivSide hp cnf d H hd_H x y x y hxy_d hx_d hy_d rfl D_iff mp1.1 mp1.2,
   iffDerivSide hp cnf d H hd_H x y y x hxy_d hy_d hx_d (Nat.add_comm ..) D_iff mp2.1 mp2.2)

/-- Base case derivation for `modPAllTrueDeriv` on `[]`. -/
private def modPAllTrueBase {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (H : List (AC0ModPFormula p n)) (hd_H : ∀ h ∈ H, h.depth ≤ d) (M : Nat)
    (hd : 1 + AC0ModPCircuit.depth.listMaxDepth ([] : List (AC0ModPFormula p n)) ≤ d) :
    { D : AC0ModPFregeDerivation p hp cnf d
        ⟨H, [.modPGate ⟨([] : List (AC0ModPFormula p n)).length % p,
          Nat.mod_lt ([] : List (AC0ModPFormula p n)).length hp⟩ []]⟩ //
      D.symbolSize ≤ (([] : List (AC0ModPFormula p n)).length + 1) *
        (M + 12 * (AC0ModPCircuit.size.listSumSize ([] : List (AC0ModPFormula p n)) +
          AC0ModPCircuit.size.listSumSize H + 12)) } :=
  have h0_eq :
      (⟨([] : List (AC0ModPFormula p n)).length % p,
        Nat.mod_lt ([] : List (AC0ModPFormula p n)).length hp⟩ : Fin p) = ⟨0, hp⟩ :=
    Fin.ext (Nat.zero_mod p)
  let d0 : AC0ModPFregeDerivation p hp cnf
      (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).depth
      ⟨[], [.modPGate ⟨0, hp⟩ []]⟩ :=
    AC0ModPFregeDerivation.ofStep hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
  have hd_w : max (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).depth
      (AC0ModPSequent.mk H [.modPGate ⟨0, hp⟩ []]).depth ≤ d :=
    Nat.max_le.mpr ⟨by
      simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
        AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
      dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
      omega,
      seq_depth_le_of_mem hd_H (fun z hz => by
        rw [List.mem_singleton.mp hz]
        dsimp only [AC0ModPCircuit.depth, AC0ModPCircuit.depth.listMaxDepth]
        dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
        omega)⟩
  let D_raw := (d0.structDeriv H [.modPGate ⟨0, hp⟩ []]
    (fun _ hx => by cases hx) (fun _ hy => hy)).weakenDepth hd_w
  let D := substDerivSeq (congrArg (fun q => AC0ModPSequent.mk H [.modPGate q []]) h0_eq.symm) D_raw
  ⟨D, by
    have hsub := substDerivSeq_symbolSize (congrArg (fun q =>
      AC0ModPSequent.mk H [.modPGate q []]) h0_eq.symm) D_raw
    have hw := AC0ModPFregeDerivation.weakenDepth_symbolSize
      (d0.structDeriv H [.modPGate ⟨0, hp⟩ []] (fun _ hx => by cases hx) (fun _ hy => hy)) hd_w
    have hst := d0.structDeriv_symbolSize H [.modPGate ⟨0, hp⟩ []]
      (fun _ hx => by cases hx) (fun _ hy => hy)
    have hd0_sz : d0.symbolSize = 3 := by
      calc d0.symbolSize
          = (AC0ModPFregeStep.sequent hp (.modPEmptyTrue (p := p) (n := n))).size + 1 :=
            AC0ModPFregeDerivation.ofStep_symbolSize hp cnf (.modPEmptyTrue (p := p) (n := n)) rfl
        _ = 3 := by
            simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size,
              AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
    dsimp only [D, D_raw] at hsub
    rw [hsub, hw, hst, hd0_sz]
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size,
      List.length_nil]
    omega⟩

/-- Pure-Nat arithmetic helper for `modPAllTrueStep`. -/
private theorem modPAllTrueStep_arith
    {sfin scut2 sw3 sst3 sws1 scut1 sw1 sst1 sw2 sst2 ssubst sstep
      sdrec sdx M len sx srest sH sgprev sgnext s1 s2 s3 s4 s5 : Nat}
    (hwf : sfin = scut2) (hc2 : scut2 ≤ sw3 + sws1 + s1)
    (hw3 : sw3 = sst3) (hst3 : sst3 = sdrec + s2)
    (hws1 : sws1 = scut1) (hc1 : scut1 ≤ sw1 + sw2 + s3)
    (hw1 : sw1 = sst1) (hst1 : sst1 = sdx + s4)
    (hw2 : sw2 = sst2) (hst2 : sst2 = ssubst + s5)
    (hsub : ssubst = sstep) (hstep : sstep = (sx + sgprev) + sgnext + 2)
    (hs1 : s1 = sH + sgnext + 1) (hs2 : s2 = sH + (sgprev + sgnext) + 1)
    (hs3 : s3 = sgprev + sH + sgnext + 1) (hs4 : s4 = sgprev + sH + (sx + sgnext) + 1)
    (hs5 : s5 = (sx + sgprev + sH) + sgnext + 1)
    (hgprev : sgprev = srest + 1) (hgnext : sgnext = sx + srest + 1)
    (hrec : sdrec ≤ (len + 1) * (M + 12 * (srest + sH + 12)))
    (hx : sdx ≤ M) :
    sfin ≤ (len + 2) * (M + 12 * (sx + srest + sH + 12)) := by
  have h1 : M + 12 * (srest + sH + 12) ≤ M + 12 * (sx + srest + sH + 12) := by omega
  have hrec' : sdrec ≤ (len + 1) * (M + 12 * (sx + srest + sH + 12)) :=
    Nat.le_trans hrec (Nat.mul_le_mul_left (len + 1) h1)
  rw [Nat.succ_mul]
  omega

/-- Inductive step derivation for `modPAllTrueDeriv` on `x :: rest`. -/
private def modPAllTrueStep {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (H : List (AC0ModPFormula p n)) (hd_H : ∀ h ∈ H, h.depth ≤ d) (M : Nat)
    (x : AC0ModPFormula p n) (rest : List (AC0ModPFormula p n))
    (hd : 1 + AC0ModPCircuit.depth.listMaxDepth (x :: rest) ≤ d)
    (D_rec : AC0ModPFregeDerivation p hp cnf d
      ⟨H, [.modPGate ⟨rest.length % p, Nat.mod_lt rest.length hp⟩ rest]⟩)
    (hD_rec : D_rec.symbolSize ≤ (rest.length + 1) *
      (M + 12 * (AC0ModPCircuit.size.listSumSize rest + AC0ModPCircuit.size.listSumSize H + 12)))
    (D_x : AC0ModPFregeDerivation p hp cnf d ⟨H, [x]⟩) (hD_x : D_x.symbolSize ≤ M) :
    { D : AC0ModPFregeDerivation p hp cnf d
        ⟨H, [.modPGate ⟨(x :: rest).length % p, Nat.mod_lt (x :: rest).length hp⟩ (x :: rest)]⟩ //
      D.symbolSize ≤ ((x :: rest).length + 1) *
        (M + 12 * (AC0ModPCircuit.size.listSumSize (x :: rest) +
          AC0ModPCircuit.size.listSumSize H + 12)) } :=
  let n0 := seq_nil_d (p := p) (n := n) d
  let sc {a xs} := @seq_cons_d p n a xs d
  let r_next : Fin p := ⟨(rest.length + 1) % p, Nat.mod_lt (rest.length + 1) hp⟩
  let r_prev : Fin p := ⟨rest.length % p, Nat.mod_lt rest.length hp⟩
  have hprev_eq : prevMod hp r_next = r_prev :=
    Fin.ext ((mod_succ_eq_iff_mod_eq_prevMod hp r_next rest.length).mp rfl).symm
  let g_prev := AC0ModPCircuit.modPGate r_prev rest
  let g_next := AC0ModPCircuit.modPGate r_next (x :: rest)
  let d_st : AC0ModPFregeDerivation p hp cnf
      (AC0ModPFregeStep.sequent hp (.modPStepTrueIn r_next x rest)).depth
      ⟨[x, AC0ModPCircuit.modPGate (prevMod hp r_next) rest], [g_next]⟩ :=
    AC0ModPFregeDerivation.ofStep hp cnf (.modPStepTrueIn r_next x rest) rfl
  let D_st := substDerivSeq (congrArg (fun q =>
    AC0ModPSequent.mk [x, AC0ModPCircuit.modPGate q rest] [g_next]) hprev_eq) d_st
  have hd_gnext : g_next.depth ≤ d := by
    dsimp only [g_next, AC0ModPCircuit.depth]
    omega
  have hd_gprev : g_prev.depth ≤ d := by
    dsimp only [g_prev, AC0ModPCircuit.depth]
    dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
    omega
  have hx_d : x.depth ≤ d := by
    dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
    omega
  have hd_st_le : (AC0ModPFregeStep.sequent hp (.modPStepTrueIn r_next x rest)).depth ≤ d := by
    dsimp only [AC0ModPFregeStep.sequent, AC0ModPSequent.depth,
      AC0ModPCircuit.depth.listMaxDepth, AC0ModPCircuit.depth]
    dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
    omega
  have hd_c1_l : max d (AC0ModPSequent.mk (g_prev :: H) [x, g_next]).depth ≤ d :=
    Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem (sc hd_gprev hd_H)
      (sc hx_d (sc hd_gnext n0))⟩
  have hd_c1_r : max (AC0ModPFregeStep.sequent hp (.modPStepTrueIn r_next x rest)).depth
      (AC0ModPSequent.mk (x :: g_prev :: H) [g_next]).depth ≤ d :=
    Nat.max_le.mpr ⟨hd_st_le, seq_depth_le_of_mem (sc hx_d (sc hd_gprev hd_H))
      (sc hd_gnext n0)⟩
  let D₁_raw := D_x.structDeriv (g_prev :: H) [x, g_next]
    (fun _ hx => List.mem_cons_of_mem _ hx)
    (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_self ..)
  let D₁ := D₁_raw.weakenDepth hd_c1_l
  let D₂_raw := D_st.structDeriv (x :: g_prev :: H) [g_next]
    (mem_pair_sub (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (fun _ hy => hy)
  let D₂ := D₂_raw.weakenDepth hd_c1_r
  have hd_step1 : max (max d d) (AC0ModPSequent.mk (g_prev :: H) [g_next]).depth ≤ d :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl d, Nat.le_refl d⟩,
      seq_depth_le_of_mem (sc hd_gprev hd_H) (sc hd_gnext n0)⟩
  let D_step1 := (D₁.cutDeriv D₂).weakenDepth hd_step1
  have hd_c2_l : max d (AC0ModPSequent.mk H [g_prev, g_next]).depth ≤ d :=
    Nat.max_le.mpr ⟨Nat.le_refl d,
      seq_depth_le_of_mem hd_H (sc hd_gprev (sc hd_gnext n0))⟩
  let D₃_raw := D_rec.structDeriv H [g_prev, g_next] (fun _ hx => hx)
    (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_self ..)
  let D₃ := D₃_raw.weakenDepth hd_c2_l
  have hd_fin : max (max d d) (AC0ModPSequent.mk H [g_next]).depth ≤ d :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl d, Nat.le_refl d⟩,
      seq_depth_le_of_mem hd_H (sc hd_gnext n0)⟩
  let D_fin := (D₃.cutDeriv D_step1).weakenDepth hd_fin
  ⟨D_fin, by
    have hstep : d_st.symbolSize = (x.size + g_prev.size) + g_next.size + 2 := by
      have hof : d_st.symbolSize =
          (AC0ModPFregeStep.sequent hp (.modPStepTrueIn r_next x rest)).size + 1 :=
        AC0ModPFregeDerivation.ofStep_symbolSize hp cnf (.modPStepTrueIn r_next x rest) rfl
      rw [hof]
      simp only [AC0ModPFregeStep.sequent, AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
        AC0ModPCircuit.size, g_prev, g_next, Nat.add_zero]
    exact modPAllTrueStep_arith
      (AC0ModPFregeDerivation.weakenDepth_symbolSize (D₃.cutDeriv D_step1) hd_fin)
      (D₃.cutDeriv_symbolSize D_step1)
      (AC0ModPFregeDerivation.weakenDepth_symbolSize D₃_raw hd_c2_l)
      (D_rec.structDeriv_symbolSize H [g_prev, g_next] _ _)
      (AC0ModPFregeDerivation.weakenDepth_symbolSize (D₁.cutDeriv D₂) hd_step1)
      (D₁.cutDeriv_symbolSize D₂)
      (AC0ModPFregeDerivation.weakenDepth_symbolSize D₁_raw hd_c1_l)
      (D_x.structDeriv_symbolSize (g_prev :: H) [x, g_next] _ _)
      (AC0ModPFregeDerivation.weakenDepth_symbolSize D₂_raw hd_c1_r)
      (D_st.structDeriv_symbolSize (x :: g_prev :: H) [g_next] _ _)
      (substDerivSeq_symbolSize _ d_st) hstep
      (by simp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, Nat.add_zero])
      (by simp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, Nat.add_zero, Nat.add_assoc])
      (by simp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, Nat.add_zero, Nat.add_assoc])
      (by simp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, Nat.add_zero, Nat.add_assoc])
      (by simp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, Nat.add_zero, Nat.add_assoc])
      (by dsimp only [g_prev, AC0ModPCircuit.size]; omega)
      (by dsimp only [g_next, AC0ModPCircuit.size, AC0ModPCircuit.size.listSumSize]; omega)
      hD_rec hD_x⟩

/-- Derive `[.modPGate ⟨xs.length % p, _⟩ xs]` from `H` whenever every `x ∈ xs` is
derivable from `H` in size `≤ M`. -/
def modPAllTrueDeriv {p n : Nat} (hp : 0 < p) (cnf : CNF n) (d : Nat)
    (H : List (AC0ModPFormula p n)) (hd_H : ∀ h ∈ H, h.depth ≤ d) (M : Nat) :
    ∀ xs : List (AC0ModPFormula p n),
      1 + AC0ModPCircuit.depth.listMaxDepth xs ≤ d →
      (∀ x ∈ xs, { D : AC0ModPFregeDerivation p hp cnf d ⟨H, [x]⟩ // D.symbolSize ≤ M }) →
      { D : AC0ModPFregeDerivation p hp cnf d
          ⟨H, [.modPGate ⟨xs.length % p, Nat.mod_lt xs.length hp⟩ xs]⟩ //
        D.symbolSize ≤ (xs.length + 1) *
          (M + 12 * (AC0ModPCircuit.size.listSumSize xs +
            AC0ModPCircuit.size.listSumSize H + 12)) }
  | [], hd, _ => modPAllTrueBase hp cnf d H hd_H M hd
  | x :: rest, hd, hfs =>
      have hd_rest : 1 + AC0ModPCircuit.depth.listMaxDepth rest ≤ d := by
        dsimp only [AC0ModPCircuit.depth.listMaxDepth] at hd
        omega
      let recD := modPAllTrueDeriv hp cnf d H hd_H M rest hd_rest
        (fun y hy => hfs y (List.mem_cons_of_mem _ hy))
      let dx := hfs x (List.mem_cons_self ..)
      modPAllTrueStep hp cnf d H hd_H M x rest hd recD.1 recD.2 dx.1 dx.2

/-! ## Section 2: `V⁰[p] → AC⁰[p]`-Frege Paris–Wilkie Translation -/

/-- Size bound of `negLDeriv`. -/
theorem negLDeriv_symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {φ : AC0ModPFormula p n} {Γ Δ : List (AC0ModPFormula p n)}
    (D : AC0ModPFregeDerivation p hp cnf d ⟨Γ, φ :: Δ⟩) :
    (negLDeriv D).symbolSize = D.symbolSize + (AC0ModPSequent.mk (.neg φ :: Γ) Δ).size :=
  AC0ModPFregeDerivation.extend1_symbolSize D _ _

/-- Size bound of `negRDeriv`. -/
theorem negRDeriv_symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d : Nat}
    {φ : AC0ModPFormula p n} {Γ Δ : List (AC0ModPFormula p n)}
    (D : AC0ModPFregeDerivation p hp cnf d ⟨φ :: Γ, Δ⟩) :
    (negRDeriv D).symbolSize = D.symbolSize + (AC0ModPSequent.mk Γ (.neg φ :: Δ)).size :=
  AC0ModPFregeDerivation.extend1_symbolSize D _ _

/-- Size bound of `orRDeriv`. -/
theorem orRDeriv_symbolSize {p : Nat} {hp : 0 < p} {n : Nat} {cnf : CNF n} {d k : Nat}
    {fs Γ Δ : List (AC0ModPFormula p n)} (hk : k < fs.length)
    (D : AC0ModPFregeDerivation p hp cnf d ⟨Γ, fs.getD k (.const false) :: Δ⟩) :
    (orRDeriv hk D).symbolSize = D.symbolSize + (AC0ModPSequent.mk Γ (.bigOr fs :: Δ)).size :=
  AC0ModPFregeDerivation.extend1_symbolSize D _ _

/-- Size of `constFalseLDeriv` is `3`. -/
theorem constFalseLDeriv_symbolSize {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) :
    (AC0ModPFregeDerivation.constFalseLDeriv hp cnf :
      AC0ModPFregeDerivation p hp cnf 0 ⟨[.const false], []⟩).symbolSize = 3 :=
  AC0ModPFregeDerivation.ofStep_symbolSize hp cnf .constFalseL rfl

/-- Size of `constTrueRDeriv` is `3`. -/
theorem constTrueRDeriv_symbolSize {p : Nat} (hp : 0 < p) {n : Nat} (cnf : CNF n) :
    (AC0ModPFregeDerivation.constTrueRDeriv hp cnf :
      AC0ModPFregeDerivation p hp cnf 0 ⟨[], [.const true]⟩).symbolSize = 3 :=
  AC0ModPFregeDerivation.ofStep_symbolSize hp cnf .constTrueR rfl

/-- Propositional Paris–Wilkie translation of a `V⁰[p]` sequent `Γ ⊢ Δ`. -/
def pwModPSequent {p : Nat} (hp : 0 < p) (n : Nat) (ρ : Nat → Nat)
    (Γ Δ : List (SigmaB0ModPForm p)) : AC0ModPSequent p n :=
  ⟨Γ.map (pwTranslateModP hp n ρ), Δ.map (pwTranslateModP hp n ρ)⟩

/-- Maximum quantifier depth across a list of `SigmaB0ModPForm` formulas. -/
def listMaxQDepth {p : Nat} : List (SigmaB0ModPForm p) → Nat
  | [] => 0
  | φ :: rest => max φ.qdepth (listMaxQDepth rest)

/-- Maximum size exponent across a list of `SigmaB0ModPForm` formulas. -/
def listMaxSizeExp {p : Nat} : List (SigmaB0ModPForm p) → Nat
  | [] => 0
  | φ :: rest => max φ.sizeExp (listMaxSizeExp rest)

/-- Every member of `xs` has `qdepth ≤ listMaxQDepth xs`. -/
theorem qdepth_le_listMaxQDepth {p : Nat} {φ : SigmaB0ModPForm p} :
    ∀ {xs : List (SigmaB0ModPForm p)}, φ ∈ xs → φ.qdepth ≤ listMaxQDepth xs
  | [], h => by cases h
  | x :: rest, h => by
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (qdepth_le_listMaxQDepth hrest) (Nat.le_max_right ..)

/-- Every member of `xs` has `sizeExp ≤ listMaxSizeExp xs`. -/
theorem sizeExp_le_listMaxSizeExp {p : Nat} {φ : SigmaB0ModPForm p} :
    ∀ {xs : List (SigmaB0ModPForm p)}, φ ∈ xs → φ.sizeExp ≤ listMaxSizeExp xs
  | [], h => by cases h
  | x :: rest, h => by
      rcases List.mem_cons.mp h with rfl | hrest
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (sizeExp_le_listMaxSizeExp hrest) (Nat.le_max_right ..)

/-- Sequent depth bound for `pwModPSequent` in terms of `listMaxQDepth`. -/
theorem pwModPSequent_depth_le {p : Nat} (hp : 0 < p) (n : Nat) (ρ : Nat → Nat)
    (Γ Δ : List (SigmaB0ModPForm p)) :
    (pwModPSequent hp n ρ Γ Δ).depth ≤ max (listMaxQDepth Γ) (listMaxQDepth Δ) := by
  apply seq_depth_le_of_mem
  · intro z hz
    rw [List.mem_map] at hz
    obtain ⟨φ, hφ, rfl⟩ := hz
    exact Nat.le_trans (pwTranslateModP_depth_le hp n φ ρ)
      (Nat.le_trans (qdepth_le_listMaxQDepth hφ) (Nat.le_max_left ..))
  · intro z hz
    rw [List.mem_map] at hz
    obtain ⟨φ, hφ, rfl⟩ := hz
    exact Nat.le_trans (pwTranslateModP_depth_le hp n φ ρ)
      (Nat.le_trans (qdepth_le_listMaxQDepth hφ) (Nat.le_max_right ..))

/-- Head-tail decomposition of `AC0ModPCircuit.size.listSumSize`. -/
theorem listSumSize_cons_pw {p n : Nat} (a : AC0ModPFormula p n)
    (as : List (AC0ModPFormula p n)) :
    AC0ModPCircuit.size.listSumSize (a :: as) = a.size + AC0ModPCircuit.size.listSumSize as := rfl

/-- `singleLen n X ≤ B` whenever `n + 2 ≤ B`. -/
theorem singleLen_le_of_le {n B : Nat} (hB : n + 2 ≤ B) (X : Nat) : singleLen n X ≤ B := by
  cases X with
  | zero =>
      simp only [singleLen, ↓reduceIte]
      omega
  | succ k =>
      simp only [singleLen, Nat.add_one_ne_zero, ↓reduceIte]
      omega

/-- Polynomial power bound on `NumTerm.evalLen ρ (singleLen n) t` when `∀ y, ρ y ≤ B ^ E_env`. -/
theorem numTerm_evalLen_le_pow {n B E_env : Nat} (hB : n + 2 ≤ B) (hE : 1 ≤ E_env)
    (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env) (t : NumTerm) :
    NumTerm.evalLen ρ (singleLen n) t ≤ B ^ (E_env * t.polyExp) := by
  have hB2 : 2 ≤ B := by omega
  have hB_le : B ≤ B ^ E_env := Nat.le_self_pow (by omega) B
  have hBE : 2 ≤ B ^ E_env := Nat.le_trans hB2 hB_le
  have hLen : ∀ X, singleLen n X ≤ B ^ E_env := fun X =>
    Nat.le_trans (singleLen_le_of_le hB X) hB_le
  have hpow := NumTerm.evalLen_le_pow (B ^ E_env) hBE ρ (singleLen n) hρ hLen t
  rw [← Nat.pow_mul] at hpow
  exact hpow

/-- Polynomial size bound on `pwTranslateModP hp n ρ φ` when `∀ y, ρ y ≤ B ^ E_env`. -/
theorem pwTranslateModP_size_le_pow_env {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (φ : SigmaB0ModPForm p) :
    (pwTranslateModP hp n ρ φ).size ≤ B ^ (E_env * φ.sizeExp) := by
  have hB_le : B ≤ B ^ E_env := Nat.le_self_pow (by omega) B
  have hBE_ge : n + 2 ≤ B ^ E_env := Nat.le_trans hB hB_le
  have hsz := pwTranslateModP_size_le_pow hp n φ (B ^ E_env) hBE_ge ρ hρ
  rw [← Nat.pow_mul] at hsz
  exact hsz

/-- `listSumSize` of translated formula list when `∀ y, ρ y ≤ B ^ E_env`. -/
theorem listSumSize_pwMap_le {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env) :
    ∀ xs : List (SigmaB0ModPForm p),
      AC0ModPCircuit.size.listSumSize (xs.map (pwTranslateModP hp n ρ)) ≤
        xs.length * B ^ (E_env * listMaxSizeExp xs)
  | [] => by simp [AC0ModPCircuit.size.listSumSize]
  | x :: rest => by
      rw [List.map_cons, listSumSize_cons_pw, List.length_cons, Nat.succ_mul, Nat.add_comm _ (B ^ _)]
      have hx : (pwTranslateModP hp n ρ x).size ≤ B ^ (E_env * listMaxSizeExp (x :: rest)) := by
        refine Nat.le_trans (pwTranslateModP_size_le_pow_env hp hB hE ρ hρ x) ?_
        apply Nat.pow_le_pow_right (by omega)
        exact Nat.mul_le_mul_left E_env (by
          dsimp only [listMaxSizeExp]
          exact Nat.le_max_left ..)
      have hrest_le : B ^ (E_env * listMaxSizeExp rest) ≤ B ^ (E_env * listMaxSizeExp (x :: rest)) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left E_env (by
          dsimp only [listMaxSizeExp]
          exact Nat.le_max_right ..))
      have hrest := Nat.le_trans (listSumSize_pwMap_le hp hB hE ρ hρ rest)
        (Nat.mul_le_mul_left rest.length hrest_le)
      exact Nat.add_le_add hx hrest

/-- Arithmetic helper: `NumTerm.evalLen` depends only on variables up to `t.maxVar`. -/
theorem numTerm_evalLen_congr (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ t : NumTerm, (∀ x ≤ t.maxVar, ρ₁ x = ρ₂ x) →
      NumTerm.evalLen ρ₁ L t = NumTerm.evalLen ρ₂ L t
  | .var a, h => h a (by rw [NumTerm.maxVar.eq_1])
  | .zero, _ => rfl
  | .one, _ => rfl
  | .len _, _ => rfl
  | .add a b, h => by
      have ha : ∀ x ≤ a.maxVar, ρ₁ x = ρ₂ x := fun x hx =>
        h x (Nat.le_trans hx (Nat.le_max_left ..))
      have hb : ∀ x ≤ b.maxVar, ρ₁ x = ρ₂ x := fun x hx =>
        h x (Nat.le_trans hx (Nat.le_max_right ..))
      change NumTerm.evalLen ρ₁ L a + NumTerm.evalLen ρ₁ L b =
        NumTerm.evalLen ρ₂ L a + NumTerm.evalLen ρ₂ L b
      rw [numTerm_evalLen_congr ρ₁ ρ₂ L a ha, numTerm_evalLen_congr ρ₁ ρ₂ L b hb]
  | .mul a b, h => by
      have ha : ∀ x ≤ a.maxVar, ρ₁ x = ρ₂ x := fun x hx =>
        h x (Nat.le_trans hx (Nat.le_max_left ..))
      have hb : ∀ x ≤ b.maxVar, ρ₁ x = ρ₂ x := fun x hx =>
        h x (Nat.le_trans hx (Nat.le_max_right ..))
      rw [NumTerm.evalLen.eq_6, NumTerm.evalLen.eq_6,
        numTerm_evalLen_congr ρ₁ ρ₂ L a ha, numTerm_evalLen_congr ρ₁ ρ₂ L b hb]

/-- Left branch of `max` monotonicity. -/
private theorem le_max_l {x a b : Nat} (h : x ≤ a) : x ≤ max a b :=
  Nat.le_trans h (Nat.le_max_left ..)

/-- Right branch of `max` monotonicity. -/
private theorem le_max_r {x a b : Nat} (h : x ≤ b) : x ≤ max a b :=
  Nat.le_trans h (Nat.le_max_right ..)

/-- Middle component of nested `max` monotonicity. -/
private theorem le_max_rl {x a b c : Nat} (h : x ≤ b) : x ≤ max a (max b c) :=
  le_max_r (le_max_l h)

/-- Rightmost component of nested `max` monotonicity. -/
private theorem le_max_rr {x a b c : Nat} (h : x ≤ c) : x ≤ max a (max b c) :=
  le_max_r (le_max_r h)

/-- Binder-arm helper for `pwTranslateModP_congr_env`. -/
private theorem pwTranslateModP_congr_env_binder {p : Nat} (hp : 0 < p) (n a : Nat)
    (b : NumTerm) (φ : SigmaB0ModPForm p) (ρ₁ ρ₂ : Nat → Nat)
    (hb : ∀ x ≤ b.maxVar, ρ₁ x = ρ₂ x)
    (hφ : ∀ x ≤ φ.maxVar, ρ₁ x = ρ₂ x)
    (ih : ∀ ρ₁' ρ₂', (∀ x ≤ φ.maxVar, ρ₁' x = ρ₂' x) →
      pwTranslateModP hp n ρ₁' φ = pwTranslateModP hp n ρ₂' φ) :
    (List.range (NumTerm.evalLen ρ₁ (singleLen n) b)).map
      (fun i => pwTranslateModP hp n (updateEnv ρ₁ a i) φ) =
    (List.range (NumTerm.evalLen ρ₂ (singleLen n) b)).map
      (fun i => pwTranslateModP hp n (updateEnv ρ₂ a i) φ) := by
  rw [numTerm_evalLen_congr ρ₁ ρ₂ _ b hb]
  apply List.map_congr_left
  intro i _
  apply ih
  intro x hx
  by_cases hxa : x = a
  · subst hxa
    simp [updateEnv]
  · simp [updateEnv, hxa]
    exact hφ x hx

/-- `pwTranslateModP` depends only on `ρ` up to `φ.maxVar`. -/
theorem pwTranslateModP_congr_env {p : Nat} (hp : 0 < p) (n : Nat) :
    ∀ (φ : SigmaB0ModPForm p) (ρ₁ ρ₂ : Nat → Nat),
      (∀ x ≤ φ.maxVar, ρ₁ x = ρ₂ x) →
      pwTranslateModP hp n ρ₁ φ = pwTranslateModP hp n ρ₂ φ
  | .eq a b, ρ₁, ρ₂, h => by
      rw [pwTranslateModP.eq_1, pwTranslateModP.eq_1,
        numTerm_evalLen_congr ρ₁ ρ₂ _ a (fun x hx => h x (le_max_l hx)),
        numTerm_evalLen_congr ρ₁ ρ₂ _ b (fun x hx => h x (le_max_r hx))]
  | .le a b, ρ₁, ρ₂, h => by
      rw [pwTranslateModP.eq_2, pwTranslateModP.eq_2,
        numTerm_evalLen_congr ρ₁ ρ₂ _ a (fun x hx => h x (le_max_l hx)),
        numTerm_evalLen_congr ρ₁ ρ₂ _ b (fun x hx => h x (le_max_r hx))]
  | .lt a b, ρ₁, ρ₂, h => by
      rw [pwTranslateModP.eq_3, pwTranslateModP.eq_3,
        numTerm_evalLen_congr ρ₁ ρ₂ _ a (fun x hx => h x (le_max_l hx)),
        numTerm_evalLen_congr ρ₁ ρ₂ _ b (fun x hx => h x (le_max_r hx))]
  | .mem a X, ρ₁, ρ₂, h => by
      rw [pwTranslateModP.eq_4, pwTranslateModP.eq_4, numTerm_evalLen_congr ρ₁ ρ₂ _ a h]
  | .const _, _, _, _ => rfl
  | .neg φ, ρ₁, ρ₂, h => by
      rw [pwTranslateModP.eq_6, pwTranslateModP.eq_6, pwTranslateModP_congr_env hp n φ ρ₁ ρ₂ h]
  | .and φ ψ, ρ₁, ρ₂, h => by
      rw [pwTranslateModP.eq_7, pwTranslateModP.eq_7,
        pwTranslateModP_congr_env hp n φ ρ₁ ρ₂ (fun x hx => h x (le_max_l hx)),
        pwTranslateModP_congr_env hp n ψ ρ₁ ρ₂ (fun x hx => h x (le_max_r hx))]
  | .or φ ψ, ρ₁, ρ₂, h => by
      rw [pwTranslateModP.eq_8, pwTranslateModP.eq_8,
        pwTranslateModP_congr_env hp n φ ρ₁ ρ₂ (fun x hx => h x (le_max_l hx)),
        pwTranslateModP_congr_env hp n ψ ρ₁ ρ₂ (fun x hx => h x (le_max_r hx))]
  | .bAll a b φ, ρ₁, ρ₂, h => by
      rw [pwTranslateModP.eq_9, pwTranslateModP.eq_9]
      congr 1
      exact pwTranslateModP_congr_env_binder hp n a b φ ρ₁ ρ₂
        (fun x hx => h x (le_max_rl hx))
        (fun x hx => h x (le_max_rr hx))
        (fun ρ₁' ρ₂' => pwTranslateModP_congr_env hp n φ ρ₁' ρ₂')
  | .bEx a b φ, ρ₁, ρ₂, h => by
      rw [pwTranslateModP.eq_10, pwTranslateModP.eq_10]
      congr 1
      exact pwTranslateModP_congr_env_binder hp n a b φ ρ₁ ρ₂
        (fun x hx => h x (le_max_rl hx))
        (fun x hx => h x (le_max_rr hx))
        (fun ρ₁' ρ₂' => pwTranslateModP_congr_env hp n φ ρ₁' ρ₂')
  | .modP_zero a b φ, ρ₁, ρ₂, h => by
      rw [pwTranslateModP.eq_11, pwTranslateModP.eq_11]
      congr 1
      exact pwTranslateModP_congr_env_binder hp n a b φ ρ₁ ρ₂
        (fun x hx => h x (le_max_rl hx))
        (fun x hx => h x (le_max_rr hx))
        (fun ρ₁' ρ₂' => pwTranslateModP_congr_env hp n φ ρ₁' ρ₂')

/-- Binder-arm helper for `pwTranslateModP_freshen`. -/
private theorem pwTranslateModP_freshen_binder {p : Nat} (hp : 0 < p) (n a : Nat)
    (b : NumTerm) (φ : SigmaB0ModPForm p) (ren : Nat → Nat) (next : Nat) (ρ ρ' : Nat → Nat)
    (hb_ρ : ∀ w ≤ b.maxVar, ρ' (ren w) = ρ w)
    (hφ_lt : ∀ w ≤ φ.maxVar, ren w < next)
    (hφ_ρ : ∀ w ≤ φ.maxVar, ρ' (ren w) = ρ w)
    (ih : ∀ ρ₁ ρ₂, (∀ w ≤ φ.maxVar, updateEnv ren a next w < next + 1) →
      (∀ w ≤ φ.maxVar, ρ₂ (updateEnv ren a next w) = ρ₁ w) →
      pwTranslateModP hp n ρ₂ (φ.freshen (updateEnv ren a next) (next + 1)).1 =
        pwTranslateModP hp n ρ₁ φ) :
    (List.range (NumTerm.evalLen ρ' (singleLen n) (b.mapVar ren))).map
      (fun i => pwTranslateModP hp n (updateEnv ρ' next i)
        (φ.freshen (updateEnv ren a next) (next + 1)).1) =
    (List.range (NumTerm.evalLen ρ (singleLen n) b)).map
      (fun i => pwTranslateModP hp n (updateEnv ρ a i) φ) := by
  rw [NumTerm.evalLen_mapVar ren ρ ρ' _ b hb_ρ]
  apply List.map_congr_left
  intro i _
  apply ih
  · intro w hw
    by_cases hwa : w = a
    · subst hwa
      simp [updateEnv]
    · have hw0 := hφ_lt w hw
      simp [updateEnv, hwa]
      omega
  · intro w hw
    by_cases hwa : w = a
    · subst hwa
      simp [updateEnv]
    · have hne : ren w ≠ next := Nat.ne_of_lt (hφ_lt w hw)
      simp [updateEnv, hwa, hne]
      exact hφ_ρ w hw

/-- Freshening preserves `pwTranslateModP` when `ren` maps variables `< next` and agrees with `ρ`
through `ρ'`. -/
theorem pwTranslateModP_freshen {p : Nat} (hp : 0 < p) (n : Nat) :
    ∀ (φ : SigmaB0ModPForm p) (ren : Nat → Nat) (next : Nat) (ρ ρ' : Nat → Nat),
      (∀ w ≤ φ.maxVar, ren w < next) →
      (∀ w ≤ φ.maxVar, ρ' (ren w) = ρ w) →
      pwTranslateModP hp n ρ' (φ.freshen ren next).1 = pwTranslateModP hp n ρ φ
  | .eq a b, ren, next, ρ, ρ', _, hρ => by
      change pwTranslateModP hp n ρ' (.eq (a.mapVar ren) (b.mapVar ren)) = pwTranslateModP hp n ρ (.eq a b)
      rw [pwTranslateModP.eq_1, pwTranslateModP.eq_1,
        NumTerm.evalLen_mapVar ren ρ ρ' _ a (fun w hw => hρ w (le_max_l hw)),
        NumTerm.evalLen_mapVar ren ρ ρ' _ b (fun w hw => hρ w (le_max_r hw))]
  | .le a b, ren, next, ρ, ρ', _, hρ => by
      change pwTranslateModP hp n ρ' (.le (a.mapVar ren) (b.mapVar ren)) = pwTranslateModP hp n ρ (.le a b)
      rw [pwTranslateModP.eq_2, pwTranslateModP.eq_2,
        NumTerm.evalLen_mapVar ren ρ ρ' _ a (fun w hw => hρ w (le_max_l hw)),
        NumTerm.evalLen_mapVar ren ρ ρ' _ b (fun w hw => hρ w (le_max_r hw))]
  | .lt a b, ren, next, ρ, ρ', _, hρ => by
      change pwTranslateModP hp n ρ' (.lt (a.mapVar ren) (b.mapVar ren)) = pwTranslateModP hp n ρ (.lt a b)
      rw [pwTranslateModP.eq_3, pwTranslateModP.eq_3,
        NumTerm.evalLen_mapVar ren ρ ρ' _ a (fun w hw => hρ w (le_max_l hw)),
        NumTerm.evalLen_mapVar ren ρ ρ' _ b (fun w hw => hρ w (le_max_r hw))]
  | .mem a X, ren, next, ρ, ρ', _, hρ => by
      change pwTranslateModP hp n ρ' (.mem (a.mapVar ren) X) = pwTranslateModP hp n ρ (.mem a X)
      rw [pwTranslateModP.eq_4, pwTranslateModP.eq_4, NumTerm.evalLen_mapVar ren ρ ρ' _ a hρ]
  | .const b, ren, next, ρ, ρ', _, _ => rfl
  | .neg φ, ren, next, ρ, ρ', hlt, hρ => by
      change pwTranslateModP hp n ρ' ((φ.freshen ren next).1.neg) = pwTranslateModP hp n ρ φ.neg
      rw [pwTranslateModP.eq_6, pwTranslateModP.eq_6, pwTranslateModP_freshen hp n φ ren next ρ ρ' hlt hρ]
  | .and φ ψ, ren, next, ρ, ρ', hlt, hρ => by
      rw [SigmaB0ModPForm.freshen.eq_7, pwTranslateModP.eq_7, pwTranslateModP.eq_7,
        pwTranslateModP_freshen hp n φ ren next ρ ρ'
          (fun w hw => hlt w (le_max_l hw))
          (fun w hw => hρ w (le_max_l hw)),
        pwTranslateModP_freshen hp n ψ ren (φ.freshen ren next).2 ρ ρ'
          (fun w hw => Nat.lt_of_lt_of_le (hlt w (le_max_r hw))
            (SigmaB0ModPForm.freshen_le_snd ren φ next))
          (fun w hw => hρ w (le_max_r hw))]
  | .or φ ψ, ren, next, ρ, ρ', hlt, hρ => by
      rw [SigmaB0ModPForm.freshen.eq_8, pwTranslateModP.eq_8, pwTranslateModP.eq_8,
        pwTranslateModP_freshen hp n φ ren next ρ ρ'
          (fun w hw => hlt w (le_max_l hw))
          (fun w hw => hρ w (le_max_l hw)),
        pwTranslateModP_freshen hp n ψ ren (φ.freshen ren next).2 ρ ρ'
          (fun w hw => Nat.lt_of_lt_of_le (hlt w (le_max_r hw))
            (SigmaB0ModPForm.freshen_le_snd ren φ next))
          (fun w hw => hρ w (le_max_r hw))]
  | .bAll a b φ, ren, next, ρ, ρ', hlt, hρ => by
      rw [SigmaB0ModPForm.freshen.eq_9, pwTranslateModP.eq_9, pwTranslateModP.eq_9]
      congr 1
      refine pwTranslateModP_freshen_binder hp n a b φ ren next ρ ρ'
        (fun w hw => hρ w (le_max_rl hw))
        (fun w hw => hlt w (le_max_rr hw))
        (fun w hw => hρ w (le_max_rr hw))
        (fun ρ₁ ρ₂ => pwTranslateModP_freshen hp n φ (updateEnv ren a next) (next + 1) ρ₁ ρ₂)
  | .bEx a b φ, ren, next, ρ, ρ', hlt, hρ => by
      rw [SigmaB0ModPForm.freshen.eq_10, pwTranslateModP.eq_10, pwTranslateModP.eq_10]
      congr 1
      refine pwTranslateModP_freshen_binder hp n a b φ ren next ρ ρ'
        (fun w hw => hρ w (le_max_rl hw))
        (fun w hw => hlt w (le_max_rr hw))
        (fun w hw => hρ w (le_max_rr hw))
        (fun ρ₁ ρ₂ => pwTranslateModP_freshen hp n φ (updateEnv ren a next) (next + 1) ρ₁ ρ₂)
  | .modP_zero a b φ, ren, next, ρ, ρ', hlt, hρ => by
      rw [SigmaB0ModPForm.freshen.eq_11, pwTranslateModP.eq_11, pwTranslateModP.eq_11]
      congr 1
      refine pwTranslateModP_freshen_binder hp n a b φ ren next ρ ρ'
        (fun w hw => hρ w (le_max_rl hw))
        (fun w hw => hlt w (le_max_rr hw))
        (fun w hw => hρ w (le_max_rr hw))
        (fun ρ₁ ρ₂ => pwTranslateModP_freshen hp n φ (updateEnv ren a next) (next + 1) ρ₁ ρ₂)

/-- Variable-occurrence predicate for `NumTerm` over allowed predicate `P`. -/
def numTermVarsProp (P : Nat → Prop) : NumTerm → Prop
  | .var y => P y
  | .zero => True
  | .one => True
  | .len _ => True
  | .add a b => numTermVarsProp P a ∧ numTermVarsProp P b
  | .mul a b => numTermVarsProp P a ∧ numTermVarsProp P b

/-- `NumTerm.substNum` is the identity when `x` does not satisfy `P`. -/
theorem numTerm_substNum_unused {x : Nat} (s : NumTerm) {P : Nat → Prop} (hx : ¬ P x) :
    ∀ t : NumTerm, numTermVarsProp P t → t.substNum x s = t
  | .var y, hy => by
      rw [NumTerm.substNum.eq_1]
      have hne : y ≠ x := fun h => hx (h ▸ hy)
      simp [hne]
  | .zero, _ => rfl
  | .one, _ => rfl
  | .len _, _ => rfl
  | .add a b, h => by
      have ha := numTerm_substNum_unused s hx a h.1
      have hb := numTerm_substNum_unused s hx b h.2
      change (a.substNum x s).add (b.substNum x s) = a.add b
      rw [ha, hb]
  | .mul a b, h => by
      rw [NumTerm.substNum.eq_6, numTerm_substNum_unused s hx a h.1,
        numTerm_substNum_unused s hx b h.2]

/-- Every variable in `NumTerm.mapVar ren t` satisfies `v < lo ∨ v ∈ bound` when `ren` maps
`0..t.maxVar` into `{v | v < lo ∨ v ∈ bound}`. -/
theorem numTermVarsProp_mapVar (lo : Nat) (bound : List Nat) (ren : Nat → Nat) :
    ∀ t : NumTerm, (∀ w ≤ t.maxVar, ren w < lo ∨ ren w ∈ bound) →
      numTermVarsProp (fun v => v < lo ∨ v ∈ bound) (t.mapVar ren)
  | .var w, h => h w (by rw [NumTerm.maxVar.eq_1])
  | .zero, _ => trivial
  | .one, _ => trivial
  | .len _, _ => trivial
  | .add a b, h => ⟨
      numTermVarsProp_mapVar lo bound ren a (fun w hw => h w (le_max_l hw)),
      numTermVarsProp_mapVar lo bound ren b (fun w hw => h w (le_max_r hw))⟩
  | .mul a b, h => ⟨
      numTermVarsProp_mapVar lo bound ren a (fun w hw => by
        apply h w
        rw [NumTerm.maxVar.eq_6]
        exact le_max_l hw),
      numTermVarsProp_mapVar lo bound ren b (fun w hw => by
        apply h w
        rw [NumTerm.maxVar.eq_6]
        exact le_max_r hw)⟩

/-- Binder-arm helper for `substNumRaw_freshen_unused`. -/
private theorem substNumRaw_freshen_unused_body {p : Nat} (x : Nat) (s : NumTerm) (lo : Nat)
    (a : Nat) (φ : SigmaB0ModPForm p) (ren : Nat → Nat) (next : Nat) (bound : List Nat)
    (_hln : lo ≤ next) (hnb : x ∉ bound)
    (hmap : ∀ w ≤ φ.maxVar, ren w < lo ∨ ren w ∈ bound)
    (ih : ∀ (bound' : List Nat), lo ≤ next + 1 → x ∉ bound' →
      (∀ w ≤ φ.maxVar, updateEnv ren a next w < lo ∨ updateEnv ren a next w ∈ bound') →
      (φ.freshen (updateEnv ren a next) (next + 1)).1.substNumRaw x s =
        (φ.freshen (updateEnv ren a next) (next + 1)).1) :
    (if next = x then (φ.freshen (updateEnv ren a next) (next + 1)).1
     else (φ.freshen (updateEnv ren a next) (next + 1)).1.substNumRaw x s) =
      (φ.freshen (updateEnv ren a next) (next + 1)).1 := by
  split_ifs with hne
  · rfl
  · apply ih (next :: bound) (by omega)
    · intro hm
      rcases List.mem_cons.mp hm with heq | hmem
      · exact hne heq.symm
      · exact hnb hmem
    · intro w hw
      by_cases hwa : w = a
      · subst hwa
        simp [updateEnv]
      · simp [updateEnv, hwa]
        rcases hmap w hw with hlt | hin
        · exact Or.inl hlt
        · exact Or.inr (Or.inr hin)

/-- `substNumRaw` is a no-op on `(φ.freshen ren next).1` when `x ≥ lo`, `x ∉ bound`, `lo ≤ next`,
and `∀ w ≤ φ.maxVar, ren w < lo ∨ ren w ∈ bound`. -/
theorem substNumRaw_freshen_unused {p : Nat} (x : Nat) (s : NumTerm) (lo : Nat) (hx_ge : lo ≤ x) :
    ∀ (φ : SigmaB0ModPForm p) (ren : Nat → Nat) (next : Nat) (bound : List Nat),
      lo ≤ next →
      x ∉ bound →
      (∀ w ≤ φ.maxVar, ren w < lo ∨ ren w ∈ bound) →
      (φ.freshen ren next).1.substNumRaw x s = (φ.freshen ren next).1
  | .eq a b, ren, next, bound, _, hnb, hmap => by
      have hnx : ¬ (x < lo ∨ x ∈ bound) := fun h => h.elim (fun h1 => by omega) hnb
      change SigmaB0ModPForm.eq ((a.mapVar ren).substNum x s) ((b.mapVar ren).substNum x s) =
        SigmaB0ModPForm.eq (a.mapVar ren) (b.mapVar ren)
      rw [numTerm_substNum_unused s hnx _ (numTermVarsProp_mapVar lo bound ren a
          (fun w hw => hmap w (le_max_l hw))),
        numTerm_substNum_unused s hnx _ (numTermVarsProp_mapVar lo bound ren b
          (fun w hw => hmap w (le_max_r hw)))]
  | .le a b, ren, next, bound, _, hnb, hmap => by
      have hnx : ¬ (x < lo ∨ x ∈ bound) := fun h => h.elim (fun h1 => by omega) hnb
      change SigmaB0ModPForm.le ((a.mapVar ren).substNum x s) ((b.mapVar ren).substNum x s) =
        SigmaB0ModPForm.le (a.mapVar ren) (b.mapVar ren)
      rw [numTerm_substNum_unused s hnx _ (numTermVarsProp_mapVar lo bound ren a
          (fun w hw => hmap w (le_max_l hw))),
        numTerm_substNum_unused s hnx _ (numTermVarsProp_mapVar lo bound ren b
          (fun w hw => hmap w (le_max_r hw)))]
  | .lt a b, ren, next, bound, _, hnb, hmap => by
      have hnx : ¬ (x < lo ∨ x ∈ bound) := fun h => h.elim (fun h1 => by omega) hnb
      change SigmaB0ModPForm.lt ((a.mapVar ren).substNum x s) ((b.mapVar ren).substNum x s) =
        SigmaB0ModPForm.lt (a.mapVar ren) (b.mapVar ren)
      rw [numTerm_substNum_unused s hnx _ (numTermVarsProp_mapVar lo bound ren a
          (fun w hw => hmap w (le_max_l hw))),
        numTerm_substNum_unused s hnx _ (numTermVarsProp_mapVar lo bound ren b
          (fun w hw => hmap w (le_max_r hw)))]
  | .mem a X, ren, next, bound, _, hnb, hmap => by
      have hnx : ¬ (x < lo ∨ x ∈ bound) := fun h => h.elim (fun h1 => by omega) hnb
      change SigmaB0ModPForm.mem ((a.mapVar ren).substNum x s) X = SigmaB0ModPForm.mem (a.mapVar ren) X
      rw [numTerm_substNum_unused s hnx _ (numTermVarsProp_mapVar lo bound ren a hmap)]
  | .const _, _, _, _, _, _, _ => rfl
  | .neg φ, ren, next, bound, hln, hnb, hmap => by
      change ((φ.freshen ren next).1.substNumRaw x s).neg = (φ.freshen ren next).1.neg
      rw [substNumRaw_freshen_unused x s lo hx_ge φ ren next bound hln hnb hmap]
  | .and φ ψ, ren, next, bound, hln, hnb, hmap => by
      change SigmaB0ModPForm.and ((φ.freshen ren next).1.substNumRaw x s)
          ((ψ.freshen ren (φ.freshen ren next).2).1.substNumRaw x s) =
        SigmaB0ModPForm.and (φ.freshen ren next).1 (ψ.freshen ren (φ.freshen ren next).2).1
      rw [substNumRaw_freshen_unused x s lo hx_ge φ ren next bound hln hnb
          (fun w hw => hmap w (le_max_l hw)),
        substNumRaw_freshen_unused x s lo hx_ge ψ ren (φ.freshen ren next).2 bound
          (Nat.le_trans hln (SigmaB0ModPForm.freshen_le_snd ren φ next)) hnb
          (fun w hw => hmap w (le_max_r hw))]
  | .or φ ψ, ren, next, bound, hln, hnb, hmap => by
      change SigmaB0ModPForm.or ((φ.freshen ren next).1.substNumRaw x s)
          ((ψ.freshen ren (φ.freshen ren next).2).1.substNumRaw x s) =
        SigmaB0ModPForm.or (φ.freshen ren next).1 (ψ.freshen ren (φ.freshen ren next).2).1
      rw [substNumRaw_freshen_unused x s lo hx_ge φ ren next bound hln hnb
          (fun w hw => hmap w (le_max_l hw)),
        substNumRaw_freshen_unused x s lo hx_ge ψ ren (φ.freshen ren next).2 bound
          (Nat.le_trans hln (SigmaB0ModPForm.freshen_le_snd ren φ next)) hnb
          (fun w hw => hmap w (le_max_r hw))]
  | .bAll a b φ, ren, next, bound, hln, hnb, hmap => by
      rw [SigmaB0ModPForm.freshen.eq_9, SigmaB0ModPForm.substNumRaw.eq_9]
      have hb := numTermVarsProp_mapVar lo bound ren b
        (fun w hw => hmap w (le_max_rl hw))
      have hnx : ¬ (x < lo ∨ x ∈ bound) := fun h => h.elim (fun h1 => by omega) hnb
      rw [numTerm_substNum_unused s hnx _ hb]
      congr 1
      exact substNumRaw_freshen_unused_body x s lo a φ ren next bound hln hnb
        (fun w hw => hmap w (le_max_rr hw))
        (fun bound' => substNumRaw_freshen_unused x s lo hx_ge φ (updateEnv ren a next) (next + 1) bound')
  | .bEx a b φ, ren, next, bound, hln, hnb, hmap => by
      rw [SigmaB0ModPForm.freshen.eq_10, SigmaB0ModPForm.substNumRaw.eq_10]
      have hb := numTermVarsProp_mapVar lo bound ren b
        (fun w hw => hmap w (le_max_rl hw))
      have hnx : ¬ (x < lo ∨ x ∈ bound) := fun h => h.elim (fun h1 => by omega) hnb
      rw [numTerm_substNum_unused s hnx _ hb]
      congr 1
      exact substNumRaw_freshen_unused_body x s lo a φ ren next bound hln hnb
        (fun w hw => hmap w (le_max_rr hw))
        (fun bound' => substNumRaw_freshen_unused x s lo hx_ge φ (updateEnv ren a next) (next + 1) bound')
  | .modP_zero a b φ, ren, next, bound, hln, hnb, hmap => by
      rw [SigmaB0ModPForm.freshen.eq_11, SigmaB0ModPForm.substNumRaw.eq_11]
      have hb := numTermVarsProp_mapVar lo bound ren b
        (fun w hw => hmap w (le_max_rl hw))
      have hnx : ¬ (x < lo ∨ x ∈ bound) := fun h => h.elim (fun h1 => by omega) hnb
      rw [numTerm_substNum_unused s hnx _ hb]
      congr 1
      exact substNumRaw_freshen_unused_body x s lo a φ ren next bound hln hnb
        (fun w hw => hmap w (le_max_rr hw))
        (fun bound' => substNumRaw_freshen_unused x s lo hx_ge φ (updateEnv ren a next) (next + 1) bound')

/-- Binder-arm helper for `pwTranslateModP_substNumRaw`. -/
private theorem pwTranslateModP_substNumRaw_binder {p : Nat} (hp : 0 < p) (n x a : Nat)
    (s b : NumTerm) (φ : SigmaB0ModPForm p) (next : Nat) (ρ : Nat → Nat)
    (ha : next ≤ a) (hx : x < next) (hs : s.maxVar < next)
    (ih : ∀ ρ', pwTranslateModP hp n ρ' (φ.substNumRaw x s) =
      pwTranslateModP hp n (updateEnv ρ' x (NumTerm.evalLen ρ' (singleLen n) s)) φ) :
    (List.range (NumTerm.evalLen ρ (singleLen n) (b.substNum x s))).map
      (fun i => pwTranslateModP hp n (updateEnv ρ a i) (φ.substNumRaw x s)) =
    (List.range (NumTerm.evalLen (updateEnv ρ x (NumTerm.evalLen ρ (singleLen n) s))
      (singleLen n) b)).map
      (fun i => pwTranslateModP hp n (updateEnv
        (updateEnv ρ x (NumTerm.evalLen ρ (singleLen n) s)) a i) φ) := by
  rw [NumTerm.evalLen_substNum]
  apply List.map_congr_left
  intro i _
  have hne : a ≠ x := by omega
  have hs_eq : NumTerm.evalLen (updateEnv ρ a i) (singleLen n) s =
      NumTerm.evalLen ρ (singleLen n) s := by
    apply numTerm_evalLen_congr
    intro w hw
    have hwa : w ≠ a := by omega
    simp [updateEnv, hwa]
  rw [ih (updateEnv ρ a i), hs_eq]
  apply pwTranslateModP_congr_env hp n φ
  intro w _
  by_cases hwa : w = a
  · subst hwa
    simp [updateEnv, hne]
  · by_cases hwx : w = x
    · subst hwx
      simp [updateEnv, hne.symm]
    · simp [updateEnv, hwa, hwx]

/-- `pwTranslateModP` commutation for raw number-term substitution under `boundVarsGe`. -/
theorem pwTranslateModP_substNumRaw {p : Nat} (hp : 0 < p) (n : Nat) (x : Nat) (s : NumTerm) :
    ∀ (φ : SigmaB0ModPForm p) (next : Nat) (ρ : Nat → Nat),
      SigmaB0ModPForm.boundVarsGe next φ →
      x < next →
      s.maxVar < next →
      pwTranslateModP hp n ρ (φ.substNumRaw x s) =
        pwTranslateModP hp n (updateEnv ρ x (NumTerm.evalLen ρ (singleLen n) s)) φ
  | .eq a b, next, ρ, _, _, _ => by
      change pwTranslateModP hp n ρ (.eq (a.substNum x s) (b.substNum x s)) =
        pwTranslateModP hp n (updateEnv ρ x _) (.eq a b)
      rw [pwTranslateModP.eq_1, pwTranslateModP.eq_1,
        NumTerm.evalLen_substNum, NumTerm.evalLen_substNum]
  | .le a b, next, ρ, _, _, _ => by
      change pwTranslateModP hp n ρ (.le (a.substNum x s) (b.substNum x s)) =
        pwTranslateModP hp n (updateEnv ρ x _) (.le a b)
      rw [pwTranslateModP.eq_2, pwTranslateModP.eq_2,
        NumTerm.evalLen_substNum, NumTerm.evalLen_substNum]
  | .lt a b, next, ρ, _, _, _ => by
      change pwTranslateModP hp n ρ (.lt (a.substNum x s) (b.substNum x s)) =
        pwTranslateModP hp n (updateEnv ρ x _) (.lt a b)
      rw [pwTranslateModP.eq_3, pwTranslateModP.eq_3,
        NumTerm.evalLen_substNum, NumTerm.evalLen_substNum]
  | .mem a X, next, ρ, _, _, _ => by
      change pwTranslateModP hp n ρ (.mem (a.substNum x s) X) =
        pwTranslateModP hp n (updateEnv ρ x _) (.mem a X)
      rw [pwTranslateModP.eq_4, pwTranslateModP.eq_4, NumTerm.evalLen_substNum]
  | .const _, _, _, _, _, _ => rfl
  | .neg φ, next, ρ, hbv, hx, hs => by
      change pwTranslateModP hp n ρ ((φ.substNumRaw x s).neg) =
        pwTranslateModP hp n (updateEnv ρ x _) φ.neg
      rw [pwTranslateModP.eq_6, pwTranslateModP.eq_6,
        pwTranslateModP_substNumRaw hp n x s φ next ρ hbv hx hs]
  | .and φ ψ, next, ρ, hbv, hx, hs => by
      change pwTranslateModP hp n ρ ((φ.substNumRaw x s).and (ψ.substNumRaw x s)) =
        pwTranslateModP hp n (updateEnv ρ x _) (φ.and ψ)
      rw [pwTranslateModP.eq_7, pwTranslateModP.eq_7,
        pwTranslateModP_substNumRaw hp n x s φ next ρ hbv.1 hx hs,
        pwTranslateModP_substNumRaw hp n x s ψ next ρ hbv.2 hx hs]
  | .or φ ψ, next, ρ, hbv, hx, hs => by
      change pwTranslateModP hp n ρ ((φ.substNumRaw x s).or (ψ.substNumRaw x s)) =
        pwTranslateModP hp n (updateEnv ρ x _) (φ.or ψ)
      rw [pwTranslateModP.eq_8, pwTranslateModP.eq_8,
        pwTranslateModP_substNumRaw hp n x s φ next ρ hbv.1 hx hs,
        pwTranslateModP_substNumRaw hp n x s ψ next ρ hbv.2 hx hs]
  | .bAll a b φ, next, ρ, hbv, hx, hs => by
      rw [SigmaB0ModPForm.boundVarsGe.eq_9] at hbv
      have hne : a ≠ x := by omega
      rw [SigmaB0ModPForm.substNumRaw.eq_9]
      simp only [hne, ↓reduceIte]
      rw [pwTranslateModP.eq_9, pwTranslateModP.eq_9]
      congr 1
      exact pwTranslateModP_substNumRaw_binder hp n x a s b φ next ρ hbv.1 hx hs
        (fun ρ' => pwTranslateModP_substNumRaw hp n x s φ next ρ' hbv.2 hx hs)
  | .bEx a b φ, next, ρ, hbv, hx, hs => by
      rw [SigmaB0ModPForm.boundVarsGe.eq_10] at hbv
      have hne : a ≠ x := by omega
      rw [SigmaB0ModPForm.substNumRaw.eq_10]
      simp only [hne, ↓reduceIte]
      rw [pwTranslateModP.eq_10, pwTranslateModP.eq_10]
      congr 1
      exact pwTranslateModP_substNumRaw_binder hp n x a s b φ next ρ hbv.1 hx hs
        (fun ρ' => pwTranslateModP_substNumRaw hp n x s φ next ρ' hbv.2 hx hs)
  | .modP_zero a b φ, next, ρ, hbv, hx, hs => by
      rw [SigmaB0ModPForm.boundVarsGe.eq_11] at hbv
      have hne : a ≠ x := by omega
      rw [SigmaB0ModPForm.substNumRaw.eq_11]
      simp only [hne, ↓reduceIte]
      rw [pwTranslateModP.eq_11, pwTranslateModP.eq_11]
      congr 1
      exact pwTranslateModP_substNumRaw_binder hp n x a s b φ next ρ hbv.1 hx hs
        (fun ρ' => pwTranslateModP_substNumRaw hp n x s φ next ρ' hbv.2 hx hs)

/-- Full substitution invariance of `pwTranslateModP` under `SigmaB0ModPForm.substNum`
for ALL variables `x`. -/
theorem pwTranslateModP_substNum {p : Nat} (hp : 0 < p) (n : Nat) (x : Nat) (s : NumTerm)
    (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) :
    pwTranslateModP hp n ρ (φ.substNum x s) =
      pwTranslateModP hp n (updateEnv ρ x (NumTerm.evalLen ρ (singleLen n) s)) φ := by
  dsimp only [SigmaB0ModPForm.substNum]
  set next := max φ.maxVar s.maxVar + 1
  by_cases hx : x < next
  · have hbv : SigmaB0ModPForm.boundVarsGe next (φ.freshen id next).1 :=
      SigmaB0ModPForm.freshen_boundVarsGe id φ next
    have hs : s.maxVar < next := by omega
    rw [pwTranslateModP_substNumRaw hp n x s (φ.freshen id next).1 next ρ hbv hx hs]
    apply pwTranslateModP_freshen hp n φ id next
      (updateEnv ρ x (NumTerm.evalLen ρ (singleLen n) s))
      (updateEnv ρ x (NumTerm.evalLen ρ (singleLen n) s))
    · intro w hw
      dsimp only [id_eq]
      omega
    · intro _ _
      rfl
  · have hx_ge : next ≤ x := by omega
    rw [substNumRaw_freshen_unused x s next hx_ge φ id next [] (Nat.le_refl _)
      (by simp) (fun w hw => Or.inl (by
        dsimp only [id_eq]
        omega))]
    rw [pwTranslateModP_freshen hp n φ id next ρ ρ
      (fun w hw => by
        dsimp only [id_eq]
        omega)
      (fun _ _ => rfl)]
    apply pwTranslateModP_congr_env hp n φ
    intro w hw
    have hwx : w ≠ x := by omega
    simp [updateEnv, hwx]

/-- `SigmaB0ModPForm.qdepth` is preserved by `freshen` and `substNumRaw`. -/
theorem qdepth_freshen {p : Nat} (ren : Nat → Nat) (next : Nat) :
    ∀ φ : SigmaB0ModPForm p, (φ.freshen ren next).1.qdepth = φ.qdepth
  | .eq _ _ => rfl
  | .le _ _ => rfl
  | .lt _ _ => rfl
  | .mem _ _ => rfl
  | .const _ => rfl
  | .neg φ => by
      change (φ.freshen ren next).1.qdepth = φ.qdepth
      exact qdepth_freshen ren next φ
  | .and φ ψ => by
      change 1 + max (φ.freshen ren next).1.qdepth (ψ.freshen ren (φ.freshen ren next).2).1.qdepth =
        1 + max φ.qdepth ψ.qdepth
      rw [qdepth_freshen ren next φ, qdepth_freshen ren (φ.freshen ren next).2 ψ]
  | .or φ ψ => by
      change 1 + max (φ.freshen ren next).1.qdepth (ψ.freshen ren (φ.freshen ren next).2).1.qdepth =
        1 + max φ.qdepth ψ.qdepth
      rw [qdepth_freshen ren next φ, qdepth_freshen ren (φ.freshen ren next).2 ψ]
  | .bAll a _ φ => by
      change 1 + (φ.freshen (updateEnv ren a next) (next + 1)).1.qdepth = 1 + φ.qdepth
      rw [qdepth_freshen (updateEnv ren a next) (next + 1) φ]
  | .bEx a _ φ => by
      change 1 + (φ.freshen (updateEnv ren a next) (next + 1)).1.qdepth = 1 + φ.qdepth
      rw [qdepth_freshen (updateEnv ren a next) (next + 1) φ]
  | .modP_zero a _ φ => by
      rw [SigmaB0ModPForm.freshen.eq_11, SigmaB0ModPForm.qdepth.eq_11,
        SigmaB0ModPForm.qdepth.eq_11, qdepth_freshen (updateEnv ren a next) (next + 1) φ]

/-- `SigmaB0ModPForm.qdepth` is preserved by `substNumRaw`. -/
theorem qdepth_substNumRaw {p : Nat} (x : Nat) (s : NumTerm) :
    ∀ φ : SigmaB0ModPForm p, (φ.substNumRaw x s).qdepth = φ.qdepth
  | .eq _ _ => rfl
  | .le _ _ => rfl
  | .lt _ _ => rfl
  | .mem _ _ => rfl
  | .const _ => rfl
  | .neg φ => by
      change (φ.substNumRaw x s).qdepth = φ.qdepth
      exact qdepth_substNumRaw x s φ
  | .and φ ψ => by
      change 1 + max (φ.substNumRaw x s).qdepth (ψ.substNumRaw x s).qdepth =
        1 + max φ.qdepth ψ.qdepth
      rw [qdepth_substNumRaw x s φ, qdepth_substNumRaw x s ψ]
  | .or φ ψ => by
      change 1 + max (φ.substNumRaw x s).qdepth (ψ.substNumRaw x s).qdepth =
        1 + max φ.qdepth ψ.qdepth
      rw [qdepth_substNumRaw x s φ, qdepth_substNumRaw x s ψ]
  | .bAll a _ φ => by
      change 1 + (if a = x then φ else φ.substNumRaw x s).qdepth = 1 + φ.qdepth
      split_ifs
      · rfl
      · rw [qdepth_substNumRaw x s φ]
  | .bEx a _ φ => by
      change 1 + (if a = x then φ else φ.substNumRaw x s).qdepth = 1 + φ.qdepth
      split_ifs
      · rfl
      · rw [qdepth_substNumRaw x s φ]
  | .modP_zero a _ φ => by
      rw [SigmaB0ModPForm.substNumRaw.eq_11, SigmaB0ModPForm.qdepth.eq_11,
        SigmaB0ModPForm.qdepth.eq_11]
      split_ifs
      · rfl
      · rw [qdepth_substNumRaw x s φ]

/-- `SigmaB0ModPForm.qdepth` is invariant under `substNum`. -/
theorem qdepth_substNum {p : Nat} (x : Nat) (s : NumTerm) (φ : SigmaB0ModPForm p) :
    (φ.substNum x s).qdepth = φ.qdepth := by
  dsimp only [SigmaB0ModPForm.substNum]
  rw [qdepth_substNumRaw, qdepth_freshen]

/-- Every arithmetic atom translates to `.const (satModPArithAtom ρ (singleLen n) φ)`. -/
theorem pwTranslateModP_of_isArithAtom {p : Nat} (hp : 0 < p) (n : Nat) (ρ : Nat → Nat) :
    ∀ φ : SigmaB0ModPForm p, φ.isArithAtom = true →
      pwTranslateModP hp n ρ φ = .const (satModPArithAtom ρ (singleLen n) φ)
  | .eq a b, _ => by
      rw [pwTranslateModP.eq_1]
      rfl
  | .le a b, _ => by
      rw [pwTranslateModP.eq_2]
      rfl
  | .lt a b, _ => by
      rw [pwTranslateModP.eq_3]
      rfl
  | .mem _ _, h => by cases h
  | .const _, h => by cases h
  | .neg _, h => by cases h
  | .and _ _, h => by cases h
  | .or _ _, h => by cases h
  | .bAll _ _ _, h => by cases h
  | .bEx _ _ _, h => by cases h
  | .modP_zero _ _ _, h => by cases h

/-- Constructive `Prop`-to-`Type` preimage extractor on mapped `Nat` indices. -/
def findMappedNatIdx {α : Type} [DecidableEq α] (f : Nat → α) :
    ∀ (ks : List Nat) (y : α), y ∈ ks.map f → { k : Nat // k ∈ ks ∧ f k = y }
  | [], _, hy => False.elim (by cases hy)
  | k :: rest, y, hy =>
      if h : f k = y then ⟨k, List.mem_cons_self .., h⟩
      else
        let hrest : y ∈ rest.map f := by
          rw [List.map_cons, List.mem_cons] at hy
          exact hy.resolve_left (fun eq => h eq.symm)
        let ⟨k', hk', heq⟩ := findMappedNatIdx f rest y hrest
        ⟨k', List.mem_cons_of_mem _ hk', heq⟩

/-- Constructive `Prop`-to-`Type` preimage extractor for mapped pairs on `List Nat`. -/
def findMappedNatPair {α : Type} [DecidableEq α] (f : Nat → α × α) :
    ∀ (ks : List Nat) (q : α × α), q ∈ ks.map f → { k : Nat // k ∈ ks ∧ f k = q }
  | [], _, hq => False.elim (by cases hq)
  | k :: rest, q, hq =>
      if h : f k = q then ⟨k, List.mem_cons_self .., h⟩
      else
        let hrest : q ∈ rest.map f := by
          rw [List.map_cons, List.mem_cons] at hq
          exact hq.resolve_left (fun eq => h eq.symm)
        let ⟨k', hk', heq⟩ := findMappedNatPair f rest q hrest
        ⟨k', List.mem_cons_of_mem _ hk', heq⟩

/-- Constructive witness extractor from `∃ δ ∈ Δ, satModPArithAtom ρ L δ = true`. -/
def findTrueArithAtom {p : Nat} (ρ L : Nat → Nat) :
    ∀ (Δ : List (SigmaB0ModPForm p)),
      (∃ δ ∈ Δ, satModPArithAtom ρ L δ = true) →
      { δ : SigmaB0ModPForm p // δ ∈ Δ ∧ satModPArithAtom ρ L δ = true }
  | [], h => False.elim (by
      obtain ⟨_, hm, _⟩ := h
      cases hm)
  | x :: rest, h =>
      if hx : satModPArithAtom ρ L x = true then ⟨x, List.mem_cons_self .., hx⟩
      else
        have hrest : ∃ δ ∈ rest, satModPArithAtom ρ L δ = true := by
          obtain ⟨δ, hm, hsat⟩ := h
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact False.elim (hx hsat)
          · exact ⟨δ, hm', hsat⟩
        let ⟨δ, hmem, hsat⟩ := findTrueArithAtom ρ L rest hrest
        ⟨δ, List.mem_cons_of_mem _ hmem, hsat⟩











/-- Nil equation for `AC0ModPCircuit.size.listSumSize`. -/
theorem listSumSize_nil_pw {p n : Nat} :
    AC0ModPCircuit.size.listSumSize ([] : List (AC0ModPFormula p n)) = 0 := rfl

/-- Helper arithmetic bound: `m + 1 ≤ 3 ^ m` for all `m : Nat`. -/
theorem nat_add_one_le_three_pow : ∀ m : Nat, m + 1 ≤ 3 ^ m
  | 0 => by decide
  | m + 1 => by
      have ih := nat_add_one_le_three_pow m
      rw [Nat.pow_succ]
      omega

/-- Helper arithmetic bound: `c ≤ K ^ e` whenever `3 ≤ K` and `c ≤ 3 ^ e`. -/
theorem nat_le_pow_of_le_three_pow {c K e : Nat} (hK : 3 ≤ K) (hc : c ≤ 3 ^ e) :
    c ≤ K ^ e :=
  Nat.le_trans hc (Nat.pow_le_pow_left hK e)

/-- Helper arithmetic bound: `A ^ e₁ ≤ A ^ e₂` when `1 ≤ A` and `e₁ ≤ e₂`. -/
theorem nat_pow_mono {A e₁ e₂ : Nat} (hA : 1 ≤ A) (he : e₁ ≤ e₂) :
    A ^ e₁ ≤ A ^ e₂ :=
  Nat.pow_le_pow_right hA he

/-- Power monotonicity ladder `S, S^2, S^3 ≤ S^4` when `1 ≤ S`. -/
theorem pow_le_pow4_pw {S : Nat} (hS : 1 ≤ S) :
    S ≤ S ^ 4 ∧ S ^ 2 ≤ S ^ 4 ∧ S ^ 3 ≤ S ^ 4 := by
  have h1 : S ≤ S ^ 4 := by
    calc S = S * 1 := (Nat.mul_one S).symm
      _ ≤ S * (S * S * S) := Nat.mul_le_mul_left S (Nat.mul_pos (Nat.mul_pos hS hS) hS)
      _ = S ^ 4 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          ac_rfl
  have h2 : S ^ 2 ≤ S ^ 4 := by
    calc S ^ 2 = S * S := Nat.pow_two S
      _ = S * S * 1 := (Nat.mul_one _).symm
      _ ≤ S * S * (S * S) := Nat.mul_le_mul_left _ (Nat.mul_pos hS hS)
      _ = S ^ 4 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          ac_rfl
  have h3 : S ^ 3 ≤ S ^ 4 := by
    rw [Nat.pow_succ S 3]
    exact Nat.le_mul_of_pos_right _ hS
  exact ⟨h1, h2, h3⟩

/-- Helper: `((List.range N).map f).getD k d = f k` for `k < N`. -/
theorem getD_map_range {α : Type} (f : Nat → α) (d : α) :
    ∀ (N k : Nat), k < N → ((List.range N).map f).getD k d = f k
  | 0, _, hk => False.elim (by omega)
  | N + 1, k, hk => by
      rw [List.range_succ, List.map_append, List.map_singleton, List.getD_eq_getElem?_getD]
      by_cases hkn : k < N
      · have hlen : k < ((List.range N).map f).length := by
          rw [List.length_map, List.length_range]
          exact hkn
        rw [List.getElem?_append_left hlen]
        have ih := getD_map_range f d N k hkn
        rw [List.getD_eq_getElem?_getD] at ih
        exact ih
      · have hkeq : k = N := by omega
        subst hkeq
        have hlen : ((List.range k).map f).length = k := by
          rw [List.length_map, List.length_range]
        rw [List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self,
          List.getElem?_cons_zero]
        rfl

/-- Cons helper for list-membership depth bounds. -/
theorem list_mem_depth_cons {p n : Nat} {x : AC0ModPFormula p n}
    {xs : List (AC0ModPFormula p n)} {d : Nat}
    (hx : x.depth ≤ d) (hxs : ∀ z ∈ xs, z.depth ≤ d) :
    ∀ z ∈ x :: xs, z.depth ≤ d := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz1
  · exact hx
  · exact hxs z hz1

/-- Empty-list membership depth vacuity helper. -/
theorem list_mem_depth_nil {p n : Nat} (d : Nat) :
    ∀ z ∈ ([] : List (AC0ModPFormula p n)), z.depth ≤ d := fun _ h => by cases h

/-- Helper: depth of `.modPGate r xs` is `≤ 1 + D` when every member has depth `≤ D`. -/
theorem modPGate_depth_le_of_mem {p n : Nat} (r : Fin p) (xs : List (AC0ModPFormula p n))
    (D : Nat) (hxs : ∀ x ∈ xs, x.depth ≤ D) :
    (AC0ModPCircuit.modPGate r xs).depth ≤ 1 + D := by
  rw [AC0ModPCircuit.depth.eq_6]
  exact Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le D xs hxs) 1

/-- Uniform `v0EnvMult` bound tracking maximum term nesting depth along any branch. -/
def v0EnvMult {p : Nat} : {Γ Δ : List (SigmaB0ModPForm p)} →
    V0ModPProof p Γ Δ → Nat
  | _, _, .ax _ => 1
  | _, _, .weakL _ d => v0EnvMult d
  | _, _, .weakR _ d => v0EnvMult d
  | _, _, .contrL _ d => v0EnvMult d
  | _, _, .contrR _ d => v0EnvMult d
  | _, _, .exchL _ _ d => v0EnvMult d
  | _, _, .exchR _ _ d => v0EnvMult d
  | _, _, .cut _ d₁ d₂ => max (v0EnvMult d₁) (v0EnvMult d₂)
  | _, _, .constFalseL => 1
  | _, _, .constTrueR => 1
  | _, _, .negL _ d => v0EnvMult d
  | _, _, .negR _ d => v0EnvMult d
  | _, _, .andL₁ _ _ d => v0EnvMult d
  | _, _, .andL₂ _ _ d => v0EnvMult d
  | _, _, .andR _ _ d₁ d₂ => max (v0EnvMult d₁) (v0EnvMult d₂)
  | _, _, .orL _ _ d₁ d₂ => max (v0EnvMult d₁) (v0EnvMult d₂)
  | _, _, .orR₁ _ _ d => v0EnvMult d
  | _, _, .orR₂ _ _ d => v0EnvMult d
  | _, _, .bAllL _ _ _ _ d => v0EnvMult d
  | _, _, .bAllR _ b _ _ d => b.polyExp * v0EnvMult d
  | _, _, .bExL _ b _ _ d => b.polyExp * v0EnvMult d
  | _, _, .bExR _ _ _ _ d => v0EnvMult d
  | _, _, .basicAddZero _ => 1
  | _, _, .basicAddSucc _ _ => 1
  | _, _, .basicMulZero _ => 1
  | _, _, .basicMulSucc _ _ => 1
  | _, _, .basicLtZero _ => 1
  | _, _, .basicLtSucc _ _ => 1
  | _, _, .basicLeIff _ _ => 1
  | _, _, .basicEqRefl _ => 1
  | _, _, .basicEqSymm _ _ => 1
  | _, _, .basicEqTrans _ _ _ => 1
  | _, _, .basicMemLtLen _ _ => 1
  | _, _, .basicMemCong _ _ _ => 1
  | _, _, .basicArith _ _ => 1
  | _, _, .ind _ t _ _ d₀ d_step => max (v0EnvMult d₀) (t.polyExp * v0EnvMult d_step)
  | _, _, .modPZeroEmpty _ _ => 1
  | _, _, .modPZeroStepFalse _ _ _ => 1
  | _, _, .modPZeroCong _ _ _ _ => 1
  | _, _, .modPZeroExt _ _ _ _ => 1
  | _, _, .modPZeroPeriod _ _ _ _ => 1

/-- Maximum quantifier depth across `Γ` and `Δ`. -/
def seqMaxQDepth {p : Nat} (Γ Δ : List (SigmaB0ModPForm p)) : Nat :=
  max (listMaxQDepth Γ) (listMaxQDepth Δ)

/-- Maximum size exponent across `Γ` and `Δ`. -/
def seqMaxSizeExp {p : Nat} (Γ Δ : List (SigmaB0ModPForm p)) : Nat :=
  max (listMaxSizeExp Γ) (listMaxSizeExp Δ)

/-- Compact polynomial exponent bound for `pwModPSequent hp n ρ Γ Δ`. -/
def seqSizeBound {p : Nat} (Γ Δ : List (SigmaB0ModPForm p)) : Nat :=
  seqMaxSizeExp Γ Δ + Γ.length + Δ.length + 2

/-- Depth bound sufficient for translating `π` into `AC⁰[p]`-Frege. -/
def v0DepthBound {p : Nat} {Γ Δ : List (SigmaB0ModPForm p)} (d : V0ModPProof p Γ Δ) : Nat :=
  match d with
  | .ax _ => seqMaxQDepth Γ Δ
  | .weakL _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .weakR _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .contrL _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .contrR _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .exchL _ _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .exchR _ _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .cut _ d₁ d₂ => max (seqMaxQDepth Γ Δ) (max (v0DepthBound d₁) (v0DepthBound d₂))
  | .constFalseL => seqMaxQDepth Γ Δ
  | .constTrueR => seqMaxQDepth Γ Δ
  | .negL _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .negR _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .andL₁ _ _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .andL₂ _ _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .andR _ _ d₁ d₂ => max (seqMaxQDepth Γ Δ) (max (v0DepthBound d₁) (v0DepthBound d₂))
  | .orL _ _ d₁ d₂ => max (seqMaxQDepth Γ Δ) (max (v0DepthBound d₁) (v0DepthBound d₂))
  | .orR₁ _ _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .orR₂ _ _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .bAllL _ _ _ _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .bAllR _ _ _ _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .bExL _ _ _ _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .bExR _ _ _ _ d => max (seqMaxQDepth Γ Δ) (v0DepthBound d)
  | .basicAddZero _ => seqMaxQDepth Γ Δ
  | .basicAddSucc _ _ => seqMaxQDepth Γ Δ
  | .basicMulZero _ => seqMaxQDepth Γ Δ
  | .basicMulSucc _ _ => seqMaxQDepth Γ Δ
  | .basicLtZero _ => seqMaxQDepth Γ Δ
  | .basicLtSucc _ _ => seqMaxQDepth Γ Δ + 3
  | .basicLeIff _ _ => seqMaxQDepth Γ Δ + 3
  | .basicEqRefl _ => seqMaxQDepth Γ Δ
  | .basicEqSymm _ _ => seqMaxQDepth Γ Δ
  | .basicEqTrans _ _ _ => seqMaxQDepth Γ Δ
  | .basicMemLtLen _ _ => seqMaxQDepth Γ Δ
  | .basicMemCong _ _ _ => seqMaxQDepth Γ Δ
  | .basicArith _ _ => seqMaxQDepth Γ Δ
  | .ind _ _ _ _ d₀ d_step => max (seqMaxQDepth Γ Δ + 3) (max (v0DepthBound d₀) (v0DepthBound d_step))
  | .modPZeroEmpty _ _ => seqMaxQDepth Γ Δ + 2
  | .modPZeroStepFalse _ _ φ => φ.qdepth + 3
  | .modPZeroCong _ _ _ _ => seqMaxQDepth Γ Δ + 3
  | .modPZeroExt _ _ φ ψ => max (3 + max φ.qdepth ψ.qdepth) (1 + ψ.qdepth)
  | .modPZeroPeriod _ _ φ _ => φ.qdepth + 3

/-- Polynomial size exponent bound for `compileV0ModPProof` relative to `(p + B) ^ (E_env * ·)`. -/
def v0SizeExp {p : Nat} {Γ Δ : List (SigmaB0ModPForm p)} (d : V0ModPProof p Γ Δ) : Nat :=
  match d with
  | .ax _ => seqSizeBound Γ Δ + 4
  | .weakL _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .weakR _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .contrL _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .contrR _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .exchL _ _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .exchR _ _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .cut _ d₁ d₂ => max (v0SizeExp d₁) (v0SizeExp d₂) + seqSizeBound Γ Δ + 3
  | .constFalseL => seqSizeBound Γ Δ + 4
  | .constTrueR => seqSizeBound Γ Δ + 4
  | .negL _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .negR _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .andL₁ _ _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .andL₂ _ _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .andR _ _ d₁ d₂ => max (v0SizeExp d₁) (v0SizeExp d₂) + seqSizeBound Γ Δ + 3
  | .orL _ _ d₁ d₂ => max (v0SizeExp d₁) (v0SizeExp d₂) + seqSizeBound Γ Δ + 3
  | .orR₁ _ _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .orR₂ _ _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 2
  | .bAllL _ _ _ _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 4
  | .bAllR _ b _ _ d => b.polyExp * (max (v0SizeExp d) (seqSizeBound Γ Δ) + 3) + 6
  | .bExL _ b _ _ d => b.polyExp * (max (v0SizeExp d) (seqSizeBound Γ Δ) + 3) + 6
  | .bExR _ _ _ _ d => max (v0SizeExp d) (seqSizeBound Γ Δ) + 4
  | .basicAddZero _ => seqSizeBound Γ Δ + 4
  | .basicAddSucc _ _ => seqSizeBound Γ Δ + 4
  | .basicMulZero _ => seqSizeBound Γ Δ + 4
  | .basicMulSucc _ _ => seqSizeBound Γ Δ + 4
  | .basicLtZero _ => seqSizeBound Γ Δ + 4
  | .basicLtSucc _ _ => seqSizeBound Γ Δ + 8
  | .basicLeIff _ _ => seqSizeBound Γ Δ + 8
  | .basicEqRefl _ => seqSizeBound Γ Δ + 4
  | .basicEqSymm _ _ => seqSizeBound Γ Δ + 4
  | .basicEqTrans _ _ _ => seqSizeBound Γ Δ + 4
  | .basicMemLtLen _ _ => seqSizeBound Γ Δ + 4
  | .basicMemCong _ _ _ => seqSizeBound Γ Δ + 4
  | .basicArith _ _ => seqSizeBound Γ Δ + 4
  | .ind _ t φ _ d₀ d_step =>
      max (v0SizeExp d₀) (t.polyExp * (max (v0SizeExp d_step) (φ.sizeExp + seqSizeBound Γ Δ + 4) + 3) + 2) + 3
  | .modPZeroEmpty _ _ => seqSizeBound Γ Δ + 8
  | .modPZeroStepFalse _ t φ => 4 * (t.polyExp * (φ.sizeExp + 1) + 4) + 18
  | .modPZeroCong _ _ _ _ => seqSizeBound Γ Δ + 4
  | .modPZeroExt _ t φ ψ => 4 * (t.polyExp * (max φ.sizeExp ψ.sizeExp + 2) + 6) + 20
  | .modPZeroPeriod _ t φ _ => 5 * ((t.polyExp + 1) * (φ.sizeExp + 2) + 8) + 24

/-- Sequent size bound for `pwModPSequent` against `(p + B) ^ (E_env * seqSizeBound Γ Δ)`. -/
theorem pwModPSequent_size_le_pow {p : Nat} (hp : 0 < p) {n B E_env : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (Γ Δ : List (SigmaB0ModPForm p)) :
    (pwModPSequent hp n ρ Γ Δ).size ≤ (p + B) ^ (E_env * seqSizeBound Γ Δ) := by
  let K := p + B
  have hK3 : 3 ≤ K := by
    dsimp only [K]
    omega
  have hL := listSumSize_pwMap_le hp hB hE ρ hρ Γ
  have hR := listSumSize_pwMap_le hp hB hE ρ hρ Δ
  have hBK : B ≤ K := Nat.le_add_left B p
  have hL' : AC0ModPCircuit.size.listSumSize (Γ.map (pwTranslateModP hp n ρ)) ≤
      Γ.length * K ^ (E_env * seqMaxSizeExp Γ Δ) :=
    Nat.le_trans hL (Nat.mul_le_mul_left _ (Nat.le_trans
      (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (Nat.le_max_left ..)))
      (Nat.pow_le_pow_left hBK _)))
  have hR' : AC0ModPCircuit.size.listSumSize (Δ.map (pwTranslateModP hp n ρ)) ≤
      Δ.length * K ^ (E_env * seqMaxSizeExp Γ Δ) :=
    Nat.le_trans hR (Nat.mul_le_mul_left _ (Nat.le_trans
      (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (Nat.le_max_right ..)))
      (Nat.pow_le_pow_left hBK _)))
  have h1_le : 1 ≤ K ^ (E_env * seqMaxSizeExp Γ Δ) := Nat.pow_pos (by omega)
  have h_sum : (pwModPSequent hp n ρ Γ Δ).size ≤
      (Γ.length + Δ.length + 1) * K ^ (E_env * seqMaxSizeExp Γ Δ) := by
    dsimp only [pwModPSequent, AC0ModPSequent.size]
    have h_m : (Γ.length + Δ.length + 1) * K ^ (E_env * seqMaxSizeExp Γ Δ) =
        Γ.length * K ^ (E_env * seqMaxSizeExp Γ Δ) +
        Δ.length * K ^ (E_env * seqMaxSizeExp Γ Δ) + 1 * K ^ (E_env * seqMaxSizeExp Γ Δ) := by
      rw [Nat.add_mul, Nat.add_mul]
    rw [h_m, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add hL' hR') h1_le
  have hc : Γ.length + Δ.length + 1 ≤ K ^ (Γ.length + Δ.length) :=
    nat_le_pow_of_le_three_pow hK3 (nat_add_one_le_three_pow _)
  have hcE : K ^ (Γ.length + Δ.length) ≤ K ^ (E_env * (Γ.length + Δ.length)) :=
    nat_pow_mono (by omega) (Nat.le_mul_of_pos_left _ hE)
  calc (pwModPSequent hp n ρ Γ Δ).size
      ≤ (Γ.length + Δ.length + 1) * K ^ (E_env * seqMaxSizeExp Γ Δ) := h_sum
    _ ≤ K ^ (E_env * (Γ.length + Δ.length)) * K ^ (E_env * seqMaxSizeExp Γ Δ) :=
        Nat.mul_le_mul_right _ (Nat.le_trans hc hcE)
    _ = K ^ (E_env * (Γ.length + Δ.length) + E_env * seqMaxSizeExp Γ Δ) :=
        (Nat.pow_add K _ _).symm
    _ ≤ K ^ (E_env * seqSizeBound Γ Δ) := by
        apply nat_pow_mono (by omega)
        rw [← Nat.mul_add]
        apply Nat.mul_le_mul_left E_env
        dsimp only [seqSizeBound]
        omega

/-- Sum of two power bounds absorbed into `K ^ (E_env * (max e₁ e₂ + 1))`. -/
theorem add_pow_env_le {K E_env e₁ e₂ : Nat} (hK : 3 ≤ K) (hE : 1 ≤ E_env) :
    K ^ (E_env * e₁) + K ^ (E_env * e₂) ≤ K ^ (E_env * (max e₁ e₂ + 1)) := by
  have hm1 : K ^ (E_env * e₁) ≤ K ^ (E_env * max e₁ e₂) :=
    nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (Nat.le_max_left ..))
  have hm2 : K ^ (E_env * e₂) ≤ K ^ (E_env * max e₁ e₂) :=
    nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (Nat.le_max_right ..))
  have h2 : K ^ (E_env * max e₁ e₂) + K ^ (E_env * max e₁ e₂) =
      2 * K ^ (E_env * max e₁ e₂) := by omega
  calc K ^ (E_env * e₁) + K ^ (E_env * e₂)
      ≤ K ^ (E_env * max e₁ e₂) + K ^ (E_env * max e₁ e₂) := Nat.add_le_add hm1 hm2
    _ = 2 * K ^ (E_env * max e₁ e₂) := h2
    _ ≤ K * K ^ (E_env * max e₁ e₂) := Nat.mul_le_mul_right _ (by omega)
    _ = K ^ (E_env * max e₁ e₂ + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ ≤ K ^ (E_env * (max e₁ e₂ + 1)) := by
        apply nat_pow_mono (by omega)
        rw [Nat.mul_add, Nat.mul_one]
        omega

/-- Constant factor absorption: `c * S ≤ K ^ (E_env * (e + k))` when `c ≤ 3 ^ k` and `S ≤ K ^ (E_env * e)`. -/
theorem const_mul_pow_le {c K E_env e k S : Nat} (hK : 3 ≤ K) (hE : 1 ≤ E_env)
    (hc : c ≤ 3 ^ k) (hS : S ≤ K ^ (E_env * e)) :
    c * S ≤ K ^ (E_env * (e + k)) := by
  have hcK : c ≤ K ^ (E_env * k) :=
    Nat.le_trans (nat_le_pow_of_le_three_pow hK hc)
      (nat_pow_mono (by omega) (Nat.le_mul_of_pos_left k hE))
  calc c * S ≤ K ^ (E_env * k) * K ^ (E_env * e) := Nat.mul_le_mul hcK hS
    _ = K ^ (E_env * k + E_env * e) := (Nat.pow_add K _ _).symm
    _ = K ^ (E_env * (e + k)) := by
        rw [Nat.add_comm (E_env * k), ← Nat.mul_add]

/-- Combine `c * S^m ≤ K ^ (E_env * (m * base + k))` when `c ≤ 3 ^ k` and `S = K ^ (E_env * base)`. -/
theorem const_mul_pow_self_le {c K E_env base m k : Nat} (hK : 3 ≤ K) (hE : 1 ≤ E_env)
    (hc : c ≤ 3 ^ k) :
    c * (K ^ (E_env * base)) ^ m ≤ K ^ (E_env * (m * base + k)) := by
  have hcK : c ≤ K ^ (E_env * k) :=
    Nat.le_trans (nat_le_pow_of_le_three_pow hK hc)
      (nat_pow_mono (by omega) (Nat.le_mul_of_pos_left k hE))
  calc c * (K ^ (E_env * base)) ^ m
      ≤ K ^ (E_env * k) * K ^ (E_env * base * m) := by
        rw [← Nat.pow_mul]
        exact Nat.mul_le_mul_right _ hcK
    _ = K ^ (E_env * k + E_env * base * m) := (Nat.pow_add K _ _).symm
    _ = K ^ (E_env * (m * base + k)) := by
        rw [Nat.add_comm (E_env * k)]
        congr 1
        rw [Nat.mul_add, Nat.mul_comm m base, Nat.mul_assoc]

/-- Uniform size bound `≤ 16 * S` for small intermediate sequents (`≤ 4` LHS, `≤ 3` RHS, elements `≤ 2 * S`). -/
theorem pwSeqSizeBound43 {p n : Nat} (S : Nat) (hS : 1 ≤ S)
    (xs ys : List (AC0ModPFormula p n))
    (hx : xs.length ≤ 4) (hy : ys.length ≤ 3)
    (hxs : ∀ z ∈ xs, z.size ≤ 2 * S) (hys : ∀ z ∈ ys, z.size ≤ 2 * S) :
    (AC0ModPSequent.mk xs ys).size ≤ 16 * S := by
  have h1 := AC0ModPCircuit.listSumSize_le (2 * S) xs hxs
  have h2 := AC0ModPCircuit.listSumSize_le (2 * S) ys hys
  dsimp only [AC0ModPSequent.size]
  have h3 : xs.length * (2 * S) ≤ 4 * (2 * S) := Nat.mul_le_mul_right _ hx
  have h4 : ys.length * (2 * S) ≤ 3 * (2 * S) := Nat.mul_le_mul_right _ hy
  omega

/-- Structural lift and depth-weakening wrapper preserving polynomial size. -/
def pwStructWrap {p n : Nat} (hp : 0 < p) {d₁ d₂ : Nat}
    {S₁ S₂ : AC0ModPSequent p n}
    (D : AC0ModPFregeDerivation p hp [] d₁ S₁)
    (hL : ∀ φ ∈ S₁.lhs, φ ∈ S₂.lhs)
    (hR : ∀ ψ ∈ S₁.rhs, ψ ∈ S₂.rhs)
    (hd : max d₁ S₂.depth ≤ d₂) :
    { D' : AC0ModPFregeDerivation p hp [] d₂ S₂ //
      D'.symbolSize = D.symbolSize + S₂.size } :=
  ⟨(D.structDeriv S₂.lhs S₂.rhs hL hR).weakenDepth hd, by
    rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, D.structDeriv_symbolSize]⟩

/-- Cut wrapper preserving depth and adding sizes cleanly. -/
def pwCutWrap {p n : Nat} (hp : 0 < p) {d : Nat}
    {φ : AC0ModPFormula p n} {Γ Δ : List (AC0ModPFormula p n)}
    (D₁ : AC0ModPFregeDerivation p hp [] d ⟨Γ, φ :: Δ⟩)
    (D₂ : AC0ModPFregeDerivation p hp [] d ⟨φ :: Γ, Δ⟩)
    (hd : (AC0ModPSequent.mk Γ Δ).depth ≤ d) :
    { D' : AC0ModPFregeDerivation p hp [] d ⟨Γ, Δ⟩ //
      D'.symbolSize ≤ D₁.symbolSize + D₂.symbolSize + (AC0ModPSequent.mk Γ Δ).size } :=
  have hmax : max (max d d) (AC0ModPSequent.mk Γ Δ).depth ≤ d :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_refl d, Nat.le_refl d⟩, hd⟩
  ⟨(D₁.cutDeriv D₂).weakenDepth hmax, by
    rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
    exact D₁.cutDeriv_symbolSize D₂⟩

/-- `andR` over a 2-element list `[a, b]` from individual derivations `D₁` and `D₂`. -/
def pwAndRPair {p n : Nat} (hp : 0 < p) {d : Nat}
    {Γ Δ : List (AC0ModPFormula p n)} {a b : AC0ModPFormula p n}
    (D₁ : AC0ModPFregeDerivation p hp [] d ⟨Γ, a :: Δ⟩)
    (D₂ : AC0ModPFregeDerivation p hp [] d ⟨Γ, b :: Δ⟩) :
    { D : AC0ModPFregeDerivation p hp [] (max d (AC0ModPSequent.mk Γ (.bigAnd [a, b] :: Δ)).depth)
        ⟨Γ, .bigAnd [a, b] :: Δ⟩ //
      D.symbolSize ≤
        2 * max D₁.symbolSize D₂.symbolSize + (AC0ModPSequent.mk Γ (.bigAnd [a, b] :: Δ)).size + 1 } :=
  let M := max D₁.symbolSize D₂.symbolSize
  andRDeriv hp [] d [a, b] Γ Δ M (fun φ hφ =>
    if h : φ = a then ⟨substDerivSeq (congrArg (fun x => AC0ModPSequent.mk Γ (x :: Δ)) h.symm) D₁, by
      rw [substDerivSeq_symbolSize]
      exact Nat.le_max_left ..⟩
    else
      have hb : φ = b := by
        rw [List.mem_cons, List.mem_singleton] at hφ
        exact hφ.resolve_left h
      ⟨substDerivSeq (congrArg (fun x => AC0ModPSequent.mk Γ (x :: Δ)) hb.symm) D₂, by
        rw [substDerivSeq_symbolSize]
        exact Nat.le_max_right ..⟩)

/-- `orL` over a 2-element list `[a, b]` from individual derivations `D₁` and `D₂`. -/
def pwOrLPair {p n : Nat} (hp : 0 < p) {d : Nat}
    {Γ Δ : List (AC0ModPFormula p n)} {a b : AC0ModPFormula p n}
    (D₁ : AC0ModPFregeDerivation p hp [] d ⟨a :: Γ, Δ⟩)
    (D₂ : AC0ModPFregeDerivation p hp [] d ⟨b :: Γ, Δ⟩) :
    { D : AC0ModPFregeDerivation p hp [] (max d (AC0ModPSequent.mk (.bigOr [a, b] :: Γ) Δ).depth)
        ⟨.bigOr [a, b] :: Γ, Δ⟩ //
      D.symbolSize ≤
        2 * max D₁.symbolSize D₂.symbolSize + (AC0ModPSequent.mk (.bigOr [a, b] :: Γ) Δ).size + 1 } :=
  let M := max D₁.symbolSize D₂.symbolSize
  orLDeriv hp [] d [a, b] Γ Δ M (fun φ hφ =>
    if h : φ = a then ⟨substDerivSeq (congrArg (fun x => AC0ModPSequent.mk (x :: Γ) Δ) h.symm) D₁, by
      rw [substDerivSeq_symbolSize]
      exact Nat.le_max_left ..⟩
    else
      have hb : φ = b := by
        rw [List.mem_cons, List.mem_singleton] at hφ
        exact hφ.resolve_left h
      ⟨substDerivSeq (congrArg (fun x => AC0ModPSequent.mk (x :: Γ) Δ) hb.symm) D₂, by
        rw [substDerivSeq_symbolSize]
        exact Nat.le_max_right ..⟩)

/-- Split `List.range (a + b)` cleanly into `List.range a` and shifted `List.range b`. -/
theorem list_range_add_pw (a : Nat) :
    ∀ b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (a + ·)
  | 0 => by simp
  | b + 1 => by
      rw [← Nat.add_assoc, List.range_succ, list_range_add_pw a b,
        List.range_succ, List.map_append, List.map_singleton, List.append_assoc]

/-- Depth bound `≤ k + 2` for `x.iff y` when `x.depth ≤ k` and `y.depth ≤ k`. -/
theorem iff_depth_add2_le {p n k : Nat} (x y : AC0ModPFormula p n)
    (hx : x.depth ≤ k) (hy : y.depth ≤ k) :
    (x.iff y).depth ≤ k + 2 := by
  dsimp only [AC0ModPFormula.iff, AC0ModPFormula.imp]
  rw [AC0ModPCircuit.depth.eq_5]
  refine Nat.le_trans (Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le (k + 1)
    [AC0ModPCircuit.bigOr [AC0ModPCircuit.neg x, y],
      AC0ModPCircuit.bigOr [AC0ModPCircuit.neg y, x]] (fun z hz => ?_)) 1) (by omega)
  rcases List.mem_cons.mp hz with rfl | hz1
  · rw [AC0ModPCircuit.depth.eq_4]
    refine Nat.le_trans (Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le k
      [AC0ModPCircuit.neg x, y] (fun w hw => ?_)) 1) (by omega)
    rcases List.mem_cons.mp hw with rfl | hw1
    · rw [AC0ModPCircuit.depth.eq_3]; exact hx
    · rw [List.mem_singleton.mp hw1]; exact hy
  · rw [List.mem_singleton.mp hz1, AC0ModPCircuit.depth.eq_4]
    refine Nat.le_trans (Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le k
      [AC0ModPCircuit.neg y, x] (fun w hw => ?_)) 1) (by omega)
    rcases List.mem_cons.mp hw with rfl | hw1
    · rw [AC0ModPCircuit.depth.eq_3]; exact hy
    · rw [List.mem_singleton.mp hw1]; exact hx

/-- Derive `[] ⊢ [(.const b₁).iff (.const b₂)]` when `b₁ = b₂`. -/
def pwConstIffSelf {p n : Nat} (hp : 0 < p) {d : Nat} (hd : 2 ≤ d)
    (b₁ b₂ : Bool) (heq : b₁ = b₂) :
    { D : AC0ModPFregeDerivation p hp [] d
        ⟨[], [AC0ModPFormula.iff (p := p) (n := n) (.const b₁) (.const b₂)]⟩ //
      D.symbolSize ≤ 500 } := by
  subst heq
  let L : AC0ModPFormula p n := .const b₁
  let d₀ := AC0ModPFregeDerivation.axDeriv hp [] L
  have hd0 : L.depth ≤ 2 := by
    dsimp only [L]
    rw [AC0ModPCircuit.depth.eq_2]
    omega
  let d₁ := d₀.weakenDepth hd0
  have hL0 : L.depth ≤ 0 := by
    dsimp only [L]
    rw [AC0ModPCircuit.depth.eq_2]
  have hd_iff : max 2 (AC0ModPSequent.mk (p := p) (n := n) [] [L.iff L]).depth ≤ d := by
    have hseq : (AC0ModPSequent.mk (p := p) (n := n) [] [L.iff L]).depth ≤ 2 :=
      seq_depth_le_of_mem (list_mem_depth_nil 2)
        (list_mem_depth_cons (iff_depth_add2_le L L hL0 hL0) (list_mem_depth_nil 2))
    exact Nat.max_le.mpr ⟨hd, Nat.le_trans hseq hd⟩
  cases iffIntroDeriv hp [] 2 L L [] [] d₁ d₁ with
  | mk D hD =>
  refine ⟨D.weakenDepth hd_iff, ?_⟩
  rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
  have hd1_sz : d₁.symbolSize = 4 := by
    dsimp only [d₁, d₀, L]
    rw [AC0ModPFregeDerivation.weakenDepth_symbolSize,
      AC0ModPFregeDerivation.axDeriv_symbolSize, AC0ModPCircuit.size.eq_2]
  have hiff_sz : (AC0ModPSequent.mk (p := p) (n := n) [] [L.iff L]).size ≤ 10 := by
    dsimp only [AC0ModPSequent.size, AC0ModPFormula.iff, AC0ModPFormula.imp, L,
      AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
    omega
  omega

/-- Left-to-right helper when bit `k` of `[b₂, b₃]` is `true`. -/
private def pwConstOrIff_trueBit {p n : Nat} (hp : 0 < p) (b₁ b₂ b₃ : Bool) (k : Nat)
    (hk_lt : k < ([AC0ModPCircuit.const (p := p) (n := n) b₂, .const b₃]).length)
    (hk_eq : ([AC0ModPCircuit.const (p := p) (n := n) b₂, .const b₃]).getD k (.const false) =
      .const true)
    (hLt_d : (AC0ModPSequent.mk [AC0ModPCircuit.const (p := p) (n := n) b₁]
      [.const true]).depth ≤ 3)
    (hLR_d : (AC0ModPSequent.mk [AC0ModPCircuit.const (p := p) (n := n) b₁]
      [.bigOr [.const b₂, .const b₃]]).depth ≤ 3) :
    { D : AC0ModPFregeDerivation p hp [] 3
        ⟨[AC0ModPCircuit.const (p := p) (n := n) b₁], [.bigOr [.const b₂, .const b₃]]⟩ //
      D.symbolSize ≤ 50 } :=
  let L : AC0ModPFormula p n := .const b₁
  let fs : List (AC0ModPFormula p n) := [.const b₂, .const b₃]
  let dc0 := (AC0ModPFregeDerivation.constTrueRDeriv hp (p := p) (n := n) []).structDeriv
    [L] [.const true] (fun _ hx => by cases hx) (fun _ hy => hy)
  let dc_raw := substDerivSeq (congrArg (fun x => AC0ModPSequent.mk [L] [x]) hk_eq.symm) dc0
  let dc := dc_raw.weakenDepth (Nat.max_le.mpr ⟨Nat.zero_le 3, hLt_d⟩)
  let dr_raw := orRDeriv hk_lt dc
  let dr := dr_raw.weakenDepth (Nat.max_le.mpr ⟨Nat.le_refl 3, hLR_d⟩)
  ⟨dr, by
    have hLR_sz : (AC0ModPSequent.mk [AC0ModPCircuit.const (p := p) (n := n) b₁]
        [.bigOr [.const b₂, .const b₃]]).size ≤ 8 := by
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
      omega
    have hLt_sz : (AC0ModPSequent.mk [AC0ModPCircuit.const (p := p) (n := n) b₁]
        [AC0ModPCircuit.const true]).size ≤ 6 := by
      dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size, L]
      omega
    have h1 := AC0ModPFregeDerivation.weakenDepth_symbolSize dr_raw
      (Nat.max_le.mpr ⟨Nat.le_refl 3, hLR_d⟩)
    have h2 := orRDeriv_symbolSize hk_lt dc
    have h3 := AC0ModPFregeDerivation.weakenDepth_symbolSize dc_raw
      (Nat.max_le.mpr ⟨Nat.zero_le 3, hLt_d⟩)
    have h4 := substDerivSeq_symbolSize
      (congrArg (fun x => AC0ModPSequent.mk [L] [x]) hk_eq.symm) dc0
    have h5 := (AC0ModPFregeDerivation.constTrueRDeriv hp (p := p) (n := n) []).structDeriv_symbolSize
      [L] [.const true] (fun _ hx => by cases hx) (fun _ hy => hy)
    have h6 := constTrueRDeriv_symbolSize hp (p := p) (n := n) []
    dsimp only [dr, dr_raw, dc, dc_raw, dc0, fs, L] at h1 h2 h3 h4 h5 h6 ⊢
    omega⟩

/-- Left-to-right branch for `pwConstOrIff`. -/
private def pwConstOrIff_L {p n : Nat} (hp : 0 < p) (b₁ b₂ b₃ : Bool) (heq : b₁ = (b₂ || b₃))
    (hLt_d : (AC0ModPSequent.mk [AC0ModPCircuit.const (p := p) (n := n) b₁]
      [.const true]).depth ≤ 3)
    (hLR_d : (AC0ModPSequent.mk [AC0ModPCircuit.const (p := p) (n := n) b₁]
      [.bigOr [.const b₂, .const b₃]]).depth ≤ 3) :
    { D : AC0ModPFregeDerivation p hp [] 3
        ⟨[AC0ModPCircuit.const (p := p) (n := n) b₁], [.bigOr [.const b₂, .const b₃]]⟩ //
      D.symbolSize ≤ 50 } :=
  match b₁, b₂, b₃, heq with
  | b₁, true, b₃, _ =>
      pwConstOrIff_trueBit hp b₁ true b₃ 0 (Nat.zero_lt_succ 1) rfl hLt_d hLR_d
  | b₁, false, true, _ =>
      pwConstOrIff_trueBit hp b₁ false true 1 (Nat.lt_succ_self 1) rfl hLt_d hLR_d
  | false, false, false, _ =>
      let df := emitFromConstFalse hp []
        [AC0ModPCircuit.const (p := p) (n := n) false]
        [.bigOr [.const false, .const false]] (List.mem_cons_self ..)
      ⟨df.1.weakenDepth hLR_d, by
        rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
        have hdf := df.2
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hdf
        omega⟩
  | true, false, false, h => False.elim (Bool.noConfusion h)

/-- Right-to-left branch for `pwConstOrIff`. -/
private def pwConstOrIff_R {p n : Nat} (hp : 0 < p) (b₁ b₂ b₃ : Bool) (heq : b₁ = (b₂ || b₃))
    (hRL_d : (AC0ModPSequent.mk [.bigOr [AC0ModPCircuit.const (p := p) (n := n) b₂, .const b₃]]
      [.const b₁]).depth ≤ 3) :
    { D : AC0ModPFregeDerivation p hp [] 3
        ⟨[.bigOr [AC0ModPCircuit.const (p := p) (n := n) b₂, .const b₃]], [.const b₁]⟩ //
      D.symbolSize ≤ 50 } :=
  match b₁, b₂, b₃, heq with
  | true, b₂, b₃, _ =>
      let dt := emitFromConstTrue hp [] [.bigOr [.const b₂, .const b₃]]
        [AC0ModPCircuit.const (p := p) (n := n) true] (List.mem_cons_self ..)
      ⟨dt.1.weakenDepth hRL_d, by
        rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
        have hdt := dt.2
        dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size] at hdt
        omega⟩
  | false, false, false, _ =>
      let df0 := emitFromConstFalse hp []
        [AC0ModPCircuit.const (p := p) (n := n) false] [.const false] (List.mem_cons_self ..)
      have hfl_d : (AC0ModPSequent.mk [AC0ModPCircuit.const (p := p) (n := n) false]
          [.const false]).depth ≤ 3 :=
        seq_depth_le_of_mem
          (list_mem_depth_cons (by
            rw [AC0ModPCircuit.depth.eq_2]
            omega) (list_mem_depth_nil 3))
          (list_mem_depth_cons (by
            rw [AC0ModPCircuit.depth.eq_2]
            omega) (list_mem_depth_nil 3))
      let df := df0.1.weakenDepth hfl_d
      let d_or := pwOrLPair hp df df
      have hd_or_d : max 3 (AC0ModPSequent.mk
          [.bigOr [AC0ModPCircuit.const (p := p) (n := n) false, .const false]]
          [.const false]).depth ≤ 3 :=
        Nat.max_le.mpr ⟨Nat.le_refl 3, hRL_d⟩
      ⟨d_or.1.weakenDepth hd_or_d, by
        rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
        have h_or := d_or.2
        have hdf0 := df0.2
        have h_df_sz : df.symbolSize ≤ 10 := by
          dsimp only [df]
          rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
          dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize,
            AC0ModPCircuit.size] at hdf0
          omega
        have hRL2_sz : (AC0ModPSequent.mk
            [AC0ModPCircuit.bigOr [AC0ModPCircuit.const (p := p) (n := n) false, .const false]]
            [.const false]).size ≤ 8 := by
          dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
          omega
        omega⟩
  | false, true, _, h => False.elim (Bool.noConfusion h)
  | false, false, true, h => False.elim (Bool.noConfusion h)

/-- Derive `[] ⊢ [(.const b₁).iff (.bigOr [.const b₂, .const b₃])]` when `b₁ = (b₂ || b₃)`. -/
def pwConstOrIff {p n : Nat} (hp : 0 < p) {d : Nat} (hd : 3 ≤ d)
    (b₁ b₂ b₃ : Bool) (heq : b₁ = (b₂ || b₃)) :
    { D : AC0ModPFregeDerivation p hp [] d
        ⟨[], [AC0ModPFormula.iff (p := p) (n := n) (.const b₁) (.bigOr [.const b₂, .const b₃])]⟩ //
      D.symbolSize ≤ 900 } :=
  let L : AC0ModPFormula p n := .const b₁
  let R : AC0ModPFormula p n := .bigOr [.const b₂, .const b₃]
  have hR_d1 : R.depth ≤ 1 := by
    dsimp only [R]
    rw [AC0ModPCircuit.depth.eq_4]
    refine Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le 0 _ fun z hz => ?_) 1
    rcases List.mem_cons.mp hz with rfl | hz1
    · rw [AC0ModPCircuit.depth.eq_2]
    · rw [List.mem_singleton.mp hz1, AC0ModPCircuit.depth.eq_2]
  have hR_d : R.depth ≤ 3 := Nat.le_trans hR_d1 (by omega)
  have hL_d1 : L.depth ≤ 1 := by
    dsimp only [L]
    rw [AC0ModPCircuit.depth.eq_2]
    omega
  have hL_d : L.depth ≤ 3 := Nat.le_trans hL_d1 (by omega)
  have hLR_d : (AC0ModPSequent.mk [L] [R]).depth ≤ 3 :=
    seq_depth_le_of_mem (list_mem_depth_cons hL_d (list_mem_depth_nil 3))
      (list_mem_depth_cons hR_d (list_mem_depth_nil 3))
  have hRL_d : (AC0ModPSequent.mk [R] [L]).depth ≤ 3 :=
    seq_depth_le_of_mem (list_mem_depth_cons hR_d (list_mem_depth_nil 3))
      (list_mem_depth_cons hL_d (list_mem_depth_nil 3))
  have hLt_d : (AC0ModPSequent.mk [L] [AC0ModPCircuit.const true]).depth ≤ 3 :=
    seq_depth_le_of_mem (list_mem_depth_cons hL_d (list_mem_depth_nil 3))
      (list_mem_depth_cons (by
        rw [AC0ModPCircuit.depth.eq_2]
        omega) (list_mem_depth_nil 3))
  let p1 := pwConstOrIff_L hp b₁ b₂ b₃ heq hLt_d hLR_d
  let p2 := pwConstOrIff_R hp b₁ b₂ b₃ heq hRL_d
  have hd_iff : max 3 (AC0ModPSequent.mk [] [L.iff R]).depth ≤ d := by
    have hseq : (AC0ModPSequent.mk (p := p) (n := n) [] [L.iff R]).depth ≤ 3 :=
      seq_depth_le_of_mem (list_mem_depth_nil 3)
        (list_mem_depth_cons (iff_depth_add2_le L R hL_d1 hR_d1) (list_mem_depth_nil 3))
    exact Nat.max_le.mpr ⟨hd, Nat.le_trans hseq hd⟩
  let D := iffIntroDeriv hp [] 3 L R [] [] p1.1 p2.1
  ⟨D.1.weakenDepth hd_iff, by
    rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
    have hiff_sz : (AC0ModPSequent.mk [] [L.iff R]).size ≤ 20 := by
      dsimp only [AC0ModPSequent.size, L, R]
      rw [listSumSize_nil_pw, listSumSize_cons_pw, listSumSize_nil_pw, iff_size,
        AC0ModPCircuit.size.eq_4, listSumSize_cons_pw, listSumSize_cons_pw, listSumSize_nil_pw,
        AC0ModPCircuit.size.eq_2, AC0ModPCircuit.size.eq_2, AC0ModPCircuit.size.eq_2]
      omega
    have hD := D.2
    have hp1 := p1.2
    have hp2 := p2.2
    omega⟩

/-- Sequent size bound over the 5 zero-step base formulas. -/
private theorem pwZeroStep_seq_bound {p n : Nat} (S : Nat) (hS : 1 ≤ S)
    (fN gNew gOld gCons : AC0ModPFormula p n)
    (hneg : (AC0ModPCircuit.neg fN).size ≤ 2 * S)
    (hgNew : gNew.size ≤ S) (hgOld : gOld.size ≤ S) (hgCons : gCons.size ≤ S) (hfN : fN.size ≤ S)
    {xs ys : List (AC0ModPFormula p n)} (hx : xs.length ≤ 4) (hy : ys.length ≤ 3)
    (hxs : ∀ z ∈ xs, z = .neg fN ∨ z = gNew ∨ z = gOld ∨ z = gCons ∨ z = fN)
    (hys : ∀ z ∈ ys, z = .neg fN ∨ z = gNew ∨ z = gOld ∨ z = gCons ∨ z = fN) :
    (AC0ModPSequent.mk xs ys).size ≤ 16 * S :=
  pwSeqSizeBound43 S hS xs ys hx hy
    (fun z hz => by
      rcases hxs z hz with rfl | rfl | rfl | rfl | rfl
      · exact hneg
      · exact Nat.le_trans hgNew (by omega)
      · exact Nat.le_trans hgOld (by omega)
      · exact Nat.le_trans hgCons (by omega)
      · exact Nat.le_trans hfN (by omega))
    (fun z hz => by
      rcases hys z hz with rfl | rfl | rfl | rfl | rfl
      · exact hneg
      · exact Nat.le_trans hgNew (by omega)
      · exact Nat.le_trans hgOld (by omega)
      · exact Nat.le_trans hgCons (by omega)
      · exact Nat.le_trans hfN (by omega))

/-- Pure-Nat arithmetic helper for `pwZeroStep_dir1` and `pwZeroStep_dir2`. -/
private theorem pwZeroStep_dir_arith
    {sfin s5 s4 s3 s2 s1 sdp sdst sneg sa sb sc sd se sf S : Nat}
    (hfin : sfin = s5 + sf)
    (h5 : s5 ≤ s3 + s4 + se) (h4 : s4 = sdp + sd)
    (h3 : s3 ≤ s1 + s2 + sc) (h2 : s2 = sneg + sb) (h1 : s1 = sdst + sa)
    (hdp : sdp ≤ 900 * S ^ 4 + 3 * S) (hdst : sdst ≤ 4 * S) (hdneg : sneg ≤ 6 * S)
    (ha : sa ≤ 16 * S) (hb : sb ≤ 16 * S) (hc : sc ≤ 16 * S)
    (hd : sd ≤ 16 * S) (he : se ≤ 16 * S) (hf : sf ≤ 16 * S) :
    sfin ≤ 900 * S ^ 4 + 120 * S := by
  omega

/-- Direction 1 derivation (`[gNew, .neg fN] ⊢ [gOld]`) for `compileModPZeroStepFalse`. -/
private def pwZeroStep_dir1 {p n : Nat} (hp : 0 < p) (d S : Nat) (hS : 1 ≤ S)
    (fN gNew gOld gCons : AC0ModPFormula p n)
    (hfN_d : fN.depth ≤ d) (hnegN_d : (AC0ModPCircuit.neg fN).depth ≤ d)
    (hgNew_d : gNew.depth ≤ d) (hgOld_d : gOld.depth ≤ d) (hgCons_d : gCons.depth ≤ d)
    (hneg : (AC0ModPCircuit.neg fN).size ≤ 2 * S)
    (hgNew : gNew.size ≤ S) (hgOld : gOld.size ≤ S) (hgCons : gCons.size ≤ S) (hfN : fN.size ≤ S)
    (dp1 : AC0ModPFregeDerivation p hp [] d ⟨[gNew], [gCons]⟩)
    (hdp1 : dp1.symbolSize ≤ 900 * S ^ 4 + 3 * S)
    (d_out : AC0ModPFregeDerivation p hp [] d ⟨[gCons], [fN, gOld]⟩)
    (hd_out : d_out.symbolSize ≤ 4 * S)
    (d_negL : AC0ModPFregeDerivation p hp [] d ⟨[.neg fN, fN], []⟩)
    (hd_negL : d_negL.symbolSize ≤ 6 * S) :
    { D : AC0ModPFregeDerivation p hp [] d ⟨[gNew, .neg fN], [gOld]⟩ //
      D.symbolSize ≤ 900 * S ^ 4 + 120 * S } :=
  let hnil := seq_nil_d (p := p) (n := n) d
  let c {a xs} := @seq_cons_d p n a xs d
  let dp1_w := pwStructWrap hp dp1 (S₂ := AC0ModPSequent.mk [.neg fN, gNew] [gCons, gOld])
    (fun _ hx => List.mem_singleton.mp hx ▸ List.mem_cons_of_mem _ (List.mem_singleton_self ..))
    (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_self ..)
    (Nat.max_le.mpr ⟨Nat.le_refl d,
      seq_depth_le_of_mem (c hnegN_d (c hgNew_d hnil)) (c hgCons_d (c hgOld_d hnil))⟩)
  let dout_w := pwStructWrap hp d_out (S₂ := AC0ModPSequent.mk [gCons, .neg fN, gNew] [fN, gOld])
    (fun _ hx => List.mem_singleton.mp hx ▸ List.mem_cons_self ..)
    (mem_pair_sub (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_singleton_self ..)))
    (Nat.max_le.mpr ⟨Nat.le_refl d,
      seq_depth_le_of_mem (c hgCons_d (c hnegN_d (c hgNew_d hnil))) (c hfN_d (c hgOld_d hnil))⟩)
  let dneg_w := pwStructWrap hp d_negL (S₂ := AC0ModPSequent.mk [fN, gCons, .neg fN, gNew] [gOld])
    (mem_pair_sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      (List.mem_cons_self ..))
    (fun _ hy => by cases hy)
    (Nat.max_le.mpr ⟨Nat.le_refl d,
      seq_depth_le_of_mem (c hfN_d (c hgCons_d (c hnegN_d (c hgNew_d hnil)))) (c hgOld_d hnil)⟩)
  let d1_c := pwCutWrap hp dout_w.1 dneg_w.1
    (seq_depth_le_of_mem (c hgCons_d (c hnegN_d (c hgNew_d hnil))) (c hgOld_d hnil))
  let dir1_pre := pwCutWrap hp dp1_w.1 d1_c.1
    (seq_depth_le_of_mem (c hnegN_d (c hgNew_d hnil)) (c hgOld_d hnil))
  let dir1 := pwStructWrap hp dir1_pre.1 (S₂ := AC0ModPSequent.mk [gNew, .neg fN] [gOld])
    (mem_pair_sub (List.mem_cons_of_mem _ (List.mem_singleton_self ..)) (List.mem_cons_self ..))
    (fun _ hy => hy)
    (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem (c hgNew_d (c hnegN_d hnil)) (c hgOld_d hnil)⟩)
  let b {xs ys} := pwZeroStep_seq_bound S hS fN gNew gOld gCons hneg hgNew hgOld hgCons hfN (xs := xs) (ys := ys)
  ⟨dir1.1, pwZeroStep_dir_arith dir1.2
    (Nat.le_trans dir1_pre.2
      (Nat.add_le_add_right (Nat.le_of_eq (Nat.add_comm dp1_w.1.symbolSize _)) _))
    dp1_w.2 d1_c.2 dneg_w.2 dout_w.2 hdp1 hd_out hd_negL
    (b (by simp) (by simp) (by simp) (by simp))
    (b (by simp) (by simp) (by simp) (by simp))
    (b (by simp) (by simp) (by simp) (by simp))
    (b (by simp) (by simp) (by simp) (by simp))
    (b (by simp) (by simp) (by simp) (by simp))
    (b (by simp) (by simp) (by simp) (by simp))⟩

/-- Direction 2 derivation (`[gOld, .neg fN] ⊢ [gNew]`) for `compileModPZeroStepFalse`. -/
private def pwZeroStep_dir2 {p n : Nat} (hp : 0 < p) (d S : Nat) (hS : 1 ≤ S)
    (fN gNew gOld gCons : AC0ModPFormula p n)
    (hfN_d : fN.depth ≤ d) (hnegN_d : (AC0ModPCircuit.neg fN).depth ≤ d)
    (hgNew_d : gNew.depth ≤ d) (hgOld_d : gOld.depth ≤ d) (hgCons_d : gCons.depth ≤ d)
    (hneg : (AC0ModPCircuit.neg fN).size ≤ 2 * S)
    (hgNew : gNew.size ≤ S) (hgOld : gOld.size ≤ S) (hgCons : gCons.size ≤ S) (hfN : fN.size ≤ S)
    (dp2 : AC0ModPFregeDerivation p hp [] d ⟨[gCons], [gNew]⟩)
    (hdp2 : dp2.symbolSize ≤ 900 * S ^ 4 + 3 * S)
    (d_in : AC0ModPFregeDerivation p hp [] d ⟨[gOld], [fN, gCons]⟩)
    (hd_in : d_in.symbolSize ≤ 4 * S)
    (d_negL : AC0ModPFregeDerivation p hp [] d ⟨[.neg fN, fN], []⟩)
    (hd_negL : d_negL.symbolSize ≤ 6 * S) :
    { D : AC0ModPFregeDerivation p hp [] d ⟨[gOld, .neg fN], [gNew]⟩ //
      D.symbolSize ≤ 900 * S ^ 4 + 120 * S } :=
  let hnil := seq_nil_d (p := p) (n := n) d
  let c {a xs} := @seq_cons_d p n a xs d
  let din_w := pwStructWrap hp d_in (S₂ := AC0ModPSequent.mk [.neg fN, gOld] [fN, gCons, gNew])
    (fun _ hx => List.mem_singleton.mp hx ▸ List.mem_cons_of_mem _ (List.mem_singleton_self ..))
    (mem_pair_sub (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    (Nat.max_le.mpr ⟨Nat.le_refl d,
      seq_depth_le_of_mem (c hnegN_d (c hgOld_d hnil)) (c hfN_d (c hgCons_d (c hgNew_d hnil)))⟩)
  let dneg_w2 := pwStructWrap hp d_negL (S₂ := AC0ModPSequent.mk [fN, .neg fN, gOld] [gCons, gNew])
    (mem_pair_sub (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_cons_self ..))
    (fun _ hy => by cases hy)
    (Nat.max_le.mpr ⟨Nat.le_refl d,
      seq_depth_le_of_mem (c hfN_d (c hnegN_d (c hgOld_d hnil))) (c hgCons_d (c hgNew_d hnil))⟩)
  let d2_c := pwCutWrap hp din_w.1 dneg_w2.1
    (seq_depth_le_of_mem (c hnegN_d (c hgOld_d hnil)) (c hgCons_d (c hgNew_d hnil)))
  let dp2_w := pwStructWrap hp dp2 (S₂ := AC0ModPSequent.mk [gCons, .neg fN, gOld] [gNew])
    (fun _ hx => List.mem_singleton.mp hx ▸ List.mem_cons_self ..)
    (fun _ hy => List.mem_singleton.mp hy ▸ List.mem_cons_self ..)
    (Nat.max_le.mpr ⟨Nat.le_refl d,
      seq_depth_le_of_mem (c hgCons_d (c hnegN_d (c hgOld_d hnil))) (c hgNew_d hnil)⟩)
  let dir2_pre := pwCutWrap hp d2_c.1 dp2_w.1
    (seq_depth_le_of_mem (c hnegN_d (c hgOld_d hnil)) (c hgNew_d hnil))
  let dir2 := pwStructWrap hp dir2_pre.1 (S₂ := AC0ModPSequent.mk [gOld, .neg fN] [gNew])
    (mem_pair_sub (List.mem_cons_of_mem _ (List.mem_singleton_self ..)) (List.mem_cons_self ..))
    (fun _ hy => hy)
    (Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem (c hgOld_d (c hnegN_d hnil)) (c hgNew_d hnil)⟩)
  let b {xs ys} := pwZeroStep_seq_bound S hS fN gNew gOld gCons hneg hgNew hgOld hgCons hfN (xs := xs) (ys := ys)
  ⟨dir2.1, pwZeroStep_dir_arith dir2.2 dir2_pre.2 dp2_w.2 d2_c.2 dneg_w2.2 din_w.2
    hdp2 hd_in hd_negL
    (b (by simp) (by simp) (by simp) (by simp))
    (b (by simp) (by simp) (by simp) (by simp))
    (b (by simp) (by simp) (by simp) (by simp))
    (b (by simp) (by simp) (by simp) (by simp))
    (b (by simp) (by simp) (by simp) (by simp))
    (b (by simp) (by simp) (by simp) (by simp))⟩

/-- Sequent rewrite lemma for `compileModPZeroStepFalse`. -/
private theorem compileModPZeroStepFalse_heq {p : Nat} (hp : 0 < p) (n : Nat)
    (ρ : Nat → Nat) (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm p) :
    let N := NumTerm.evalLen ρ (singleLen n) t
    let f : Nat → AC0ModPFormula p n := fun i => pwTranslateModP hp n (updateEnv ρ x i) φ
    let fs := (List.range N).map f
    let fN := f N
    let gOld : AC0ModPFormula p n := .modPGate ⟨0, hp⟩ fs
    let gNew : AC0ModPFormula p n := .modPGate ⟨0, hp⟩ (fs ++ [fN])
    AC0ModPSequent.mk [.neg fN] [gNew.iff gOld] =
      pwModPSequent hp n ρ [(φ.substNum x t).neg]
        [(SigmaB0ModPForm.modP_zero x (t.add .one) φ).iff (.modP_zero x t φ)] := by
  intro N f fs fN gOld gNew
  dsimp only [pwModPSequent, List.map_cons, List.map_nil]
  have h_fN_eq : fN = pwTranslateModP hp n ρ (φ.substNum x t) :=
    (pwTranslateModP_substNum hp n x t φ ρ).symm
  have h_old_eq : gOld = pwTranslateModP hp n ρ (.modP_zero x t φ) := by rw [pwTranslateModP.eq_11]
  have h_new_eq : gNew = pwTranslateModP hp n ρ (.modP_zero x (t.add .one) φ) := by
    rw [pwTranslateModP.eq_11]
    have h_add : NumTerm.evalLen ρ (singleLen n) (t.add .one) = N + 1 := rfl
    rw [h_add, List.range_succ, List.map_append, List.map_singleton]
  have h_neg_eq : AC0ModPCircuit.neg fN = pwTranslateModP hp n ρ (φ.substNum x t).neg := by
    rw [pwTranslateModP.eq_6, ← h_fN_eq]
  have h_iff_eq : gNew.iff gOld =
      pwTranslateModP hp n ρ
        ((SigmaB0ModPForm.modP_zero x (t.add .one) φ).iff (.modP_zero x t φ)) := by
    dsimp only [SigmaB0ModPForm.iff, SigmaB0ModPForm.imp]
    rw [pwTranslateModP.eq_7, pwTranslateModP.eq_8, pwTranslateModP.eq_8,
      pwTranslateModP.eq_6, pwTranslateModP.eq_6, ← h_new_eq, ← h_old_eq]
    rfl
  rw [h_neg_eq, h_iff_eq]
  rfl

/-- Pure-Nat final arithmetic bound for `compileModPZeroStepFalse`. -/
private theorem compileModPZeroStepFalse_fin_arith
    {sfin sd1 sd2 sseq S : Nat} (hS : 1 ≤ S)
    (hfin : sfin ≤ sd1 + sd2 + 25 * sseq + 240)
    (hd1 : sd1 ≤ 900 * S ^ 4 + 120 * S)
    (hd2 : sd2 ≤ 900 * S ^ 4 + 120 * S)
    (hseq : sseq ≤ 6 * S) :
    sfin ≤ 2500 * S ^ 4 := by
  have hS_pow4 : S ≤ S ^ 4 := (pow_le_pow4_pw hS).1
  have h2 : 1 ≤ S ^ 4 := Nat.pow_pos hS
  omega

/-- Compilation helper for `V0ModPProof.modPZeroStepFalse x t φ`. -/
def compileModPZeroStepFalse {p : Nat} (hp : 0 < p) {n B E_env d : Nat}
    (hB : n + 2 ≤ B) (hE : 1 ≤ E_env) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B ^ E_env)
    (x : Nat) (t : NumTerm) (φ : SigmaB0ModPForm p)
    (hd : 3 + φ.qdepth ≤ d) :
    { D : AC0ModPFregeDerivation p hp [] d
        (pwModPSequent hp n ρ [(φ.substNum x t).neg]
          [(SigmaB0ModPForm.modP_zero x (t.add .one) φ).iff (.modP_zero x t φ)]) //
      D.symbolSize ≤ (p + B) ^ (E_env * (4 * (t.polyExp * (φ.sizeExp + 1) + 4) + 18)) } := by
  let K := p + B
  have hK3 : 3 ≤ K := by
    dsimp only [K]
    omega
  let N := NumTerm.evalLen ρ (singleLen n) t
  let f : Nat → AC0ModPFormula p n := fun i => pwTranslateModP hp n (updateEnv ρ x i) φ
  let fs := (List.range N).map f
  let fN := f N
  let gOld : AC0ModPFormula p n := .modPGate ⟨0, hp⟩ fs
  let gNew : AC0ModPFormula p n := .modPGate ⟨0, hp⟩ (fs ++ [fN])
  let gCons : AC0ModPFormula p n := .modPGate ⟨0, hp⟩ (fN :: fs)
  let eS := t.polyExp * (φ.sizeExp + 1) + 4
  let S := K ^ (E_env * eS)
  have hS1 : 1 ≤ S := Nat.pow_pos (by omega)
  have htp_pos : 1 ≤ t.polyExp * (φ.sizeExp + 1) :=
    Nat.mul_pos (NumTerm.polyExp_pos t) (Nat.succ_pos φ.sizeExp)
  have htp_prod : t.polyExp * (φ.sizeExp + 1) = t.polyExp * φ.sizeExp + t.polyExp := by
    rw [Nat.mul_add, Nat.mul_one]
  have ht_le_eS : t.polyExp + 1 ≤ eS := by
    dsimp only [eS]
    rw [htp_prod]
    omega
  have hbase_le_eS : t.polyExp * (φ.sizeExp + 1) + 3 ≤ eS := by
    dsimp only [eS]
    omega
  have hN_le : N ≤ K ^ (E_env * t.polyExp) :=
    Nat.le_trans (numTerm_evalLen_le_pow hB hE ρ hρ t) (Nat.pow_le_pow_left (Nat.le_add_left B p) _)
  have hf_d : ∀ i, (f i).depth ≤ φ.qdepth := fun i => pwTranslateModP_depth_le hp n φ _
  have hf_sz : ∀ i ≤ N, (f i).size ≤ K ^ (E_env * t.polyExp * φ.sizeExp) := fun i hi => by
    have hρ' : ∀ y, updateEnv ρ x i y ≤ B ^ (E_env * t.polyExp) := fun y => by
      by_cases hy : y = x
      · subst hy
        simp only [updateEnv, ↓reduceIte]
        exact Nat.le_trans hi (numTerm_evalLen_le_pow hB hE ρ hρ t)
      · simp only [updateEnv, hy, ↓reduceIte]
        exact Nat.le_trans (hρ y) (nat_pow_mono (by omega)
          (Nat.le_mul_of_pos_right E_env (NumTerm.polyExp_pos t)))
    have hsz := pwTranslateModP_size_le_pow_env hp hB (Nat.mul_pos hE (NumTerm.polyExp_pos t))
      (updateEnv ρ x i) hρ' φ
    exact Nat.le_trans hsz (Nat.pow_le_pow_left (Nat.le_add_left B p) _)
  have hfs_base : AC0ModPCircuit.size.listSumSize fs ≤
      K ^ (E_env * (t.polyExp * (φ.sizeExp + 1))) := by
    have hel : ∀ z ∈ fs, z.size ≤ K ^ (E_env * t.polyExp * φ.sizeExp) := fun z hz => by
      rw [List.mem_map] at hz
      obtain ⟨i, hi, rfl⟩ := hz
      exact hf_sz i (Nat.le_of_lt (List.mem_range.mp hi))
    have hls := AC0ModPCircuit.listSumSize_le _ fs hel
    rw [List.length_map, List.length_range] at hls
    refine Nat.le_trans hls (Nat.le_trans (Nat.mul_le_mul_right _ hN_le) ?_)
    rw [← Nat.pow_add]
    exact nat_pow_mono (by omega) (by
      rw [Nat.mul_assoc, Nat.add_comm (E_env * t.polyExp), ← Nat.mul_add, htp_prod])
  have hfN_base : fN.size ≤ K ^ (E_env * (t.polyExp * (φ.sizeExp + 1))) := by
    refine Nat.le_trans (hf_sz N (Nat.le_refl N)) (nat_pow_mono (by omega) ?_)
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left E_env
    rw [htp_prod]
    omega
  have hfN_S : fN.size ≤ S :=
    Nat.le_trans hfN_base (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env (by omega)))
  have hN_S : (fs ++ [fN]).length + 1 ≤ S := by
    rw [List.length_append, List.length_singleton, List.length_map, List.length_range]
    have h0 : 1 ≤ K ^ (E_env * t.polyExp) := Nat.pow_pos (by omega)
    have h1 : N + 2 ≤ 3 * K ^ (E_env * t.polyExp) := by omega
    exact Nat.le_trans h1
      (Nat.le_trans (const_mul_pow_le hK3 hE (by decide : 3 ≤ 3 ^ 1) (Nat.le_refl _))
        (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env ht_le_eS)))
  have hfs_S : AC0ModPCircuit.size.listSumSize (fs ++ [fN]) + 8 ≤ S := by
    rw [listSumSize_append, listSumSize_cons_pw, listSumSize_nil_pw]
    have h8 : 8 ≤ 8 * K ^ (E_env * (t.polyExp * (φ.sizeExp + 1))) :=
      Nat.le_mul_of_pos_right 8 (Nat.pow_pos (by omega))
    have hsum : AC0ModPCircuit.size.listSumSize fs + (fN.size + 0) + 8 ≤
        10 * K ^ (E_env * (t.polyExp * (φ.sizeExp + 1))) := by omega
    exact Nat.le_trans hsum
      (Nat.le_trans (const_mul_pow_le hK3 hE (by decide : 10 ≤ 3 ^ 3) (Nat.le_refl _))
        (nat_pow_mono (by omega) (Nat.mul_le_mul_left E_env hbase_le_eS)))
  have hperm1 : (fs ++ [fN]).Perm (fN :: fs) := List.perm_append_comm
  let dp1_pair := modPPermDeriv hp [] ⟨0, hp⟩ hperm1
  let dp2_pair := modPPermDeriv hp [] ⟨0, hp⟩ hperm1.symm
  have hf_all : ∀ z ∈ fs ++ [fN], z.depth ≤ φ.qdepth := fun z hz => by
    rcases List.mem_append.mp hz with hz1 | hz2
    · rw [List.mem_map] at hz1
      obtain ⟨i, _, rfl⟩ := hz1
      exact hf_d i
    · rw [List.mem_singleton.mp hz2]
      exact hf_d N
  have hfs_d : ∀ z ∈ fs, z.depth ≤ φ.qdepth := fun z hz => by
    rw [List.mem_map] at hz
    obtain ⟨i, _, rfl⟩ := hz
    exact hf_d i
  have hfc_all : ∀ z ∈ fN :: fs, z.depth ≤ φ.qdepth := list_mem_depth_cons (hf_d N) hfs_d
  have hdp1_d : 1 + AC0ModPCircuit.depth.listMaxDepth (fN :: fs) ≤ d :=
    Nat.le_trans
      (Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le φ.qdepth (fN :: fs) hfc_all) 1)
      (by omega)
  have hdp2_d : 1 + AC0ModPCircuit.depth.listMaxDepth (fs ++ [fN]) ≤ d :=
    Nat.le_trans
      (Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le φ.qdepth (fs ++ [fN]) hf_all) 1)
      (by omega)
  let dp1 := dp1_pair.1.weakenDepth hdp1_d
  let dp2 := dp2_pair.1.weakenDepth hdp2_d
  have hgNew_d : gNew.depth ≤ d :=
    Nat.le_trans (modPGate_depth_le_of_mem _ _ _ hf_all) (by omega)
  have hgOld_d : gOld.depth ≤ d :=
    Nat.le_trans (modPGate_depth_le_of_mem _ _ _ hfs_d) (by omega)
  have hgCons_d : gCons.depth ≤ d :=
    Nat.le_trans (modPGate_depth_le_of_mem _ _ _ hfc_all) (by omega)
  have hfN_d : fN.depth ≤ d := Nat.le_trans (hf_d N) (by omega)
  have hnegN_d : (AC0ModPCircuit.neg fN).depth ≤ d := by
    rw [AC0ModPCircuit.depth.eq_3]
    exact hfN_d
  have hnil := list_mem_depth_nil (p := p) (n := n) d
  have hvalid_out :
      AC0ModPFregeStep.isValid hp [] [] (.modPStepFalseOut ⟨0, hp⟩ fN fs) = true := rfl
  have hvalid_in :
      AC0ModPFregeStep.isValid hp [] [] (.modPStepFalseIn ⟨0, hp⟩ fN fs) = true := rfl
  have hseq_out :
      AC0ModPFregeStep.sequent hp (.modPStepFalseOut ⟨0, hp⟩ fN fs) = ⟨[gCons], [fN, gOld]⟩ := rfl
  have hseq_in :
      AC0ModPFregeStep.sequent hp (.modPStepFalseIn ⟨0, hp⟩ fN fs) = ⟨[gOld], [fN, gCons]⟩ := rfl
  let d_out0 : AC0ModPFregeDerivation p hp []
      (AC0ModPFregeStep.sequent hp (.modPStepFalseOut ⟨0, hp⟩ fN fs)).depth
      ⟨[gCons], [fN, gOld]⟩ :=
    substDerivSeq hseq_out
      (AC0ModPFregeDerivation.ofStep hp [] (.modPStepFalseOut ⟨0, hp⟩ fN fs) hvalid_out)
  let d_in0 : AC0ModPFregeDerivation p hp []
      (AC0ModPFregeStep.sequent hp (.modPStepFalseIn ⟨0, hp⟩ fN fs)).depth
      ⟨[gOld], [fN, gCons]⟩ :=
    substDerivSeq hseq_in
      (AC0ModPFregeDerivation.ofStep hp [] (.modPStepFalseIn ⟨0, hp⟩ fN fs) hvalid_in)
  have hd_out_le : (AC0ModPFregeStep.sequent hp (.modPStepFalseOut ⟨0, hp⟩ fN fs)).depth ≤ d := by
    rw [hseq_out]
    exact seq_depth_le_of_mem
      (list_mem_depth_cons hgCons_d hnil)
      (list_mem_depth_cons hfN_d (list_mem_depth_cons hgOld_d hnil))
  have hd_in_le : (AC0ModPFregeStep.sequent hp (.modPStepFalseIn ⟨0, hp⟩ fN fs)).depth ≤ d := by
    rw [hseq_in]
    exact seq_depth_le_of_mem
      (list_mem_depth_cons hgOld_d hnil)
      (list_mem_depth_cons hfN_d (list_mem_depth_cons hgCons_d hnil))
  let d_out := d_out0.weakenDepth hd_out_le
  let d_in := d_in0.weakenDepth hd_in_le
  let d_negL := (negLDeriv (AC0ModPFregeDerivation.axDeriv hp [] fN)).weakenDepth
    (Nat.max_le.mpr ⟨hfN_d, seq_depth_le_of_mem
      (list_mem_depth_cons hnegN_d (list_mem_depth_cons hfN_d hnil)) hnil⟩)
  have hp_S : p ≤ K := Nat.le_add_right p B
  have hgNew_S : gNew.size ≤ S := by
    rw [AC0ModPCircuit.size.eq_6]
    omega
  have hgOld_S : gOld.size ≤ S := by
    rw [AC0ModPCircuit.size.eq_6]
    have h1 : AC0ModPCircuit.size.listSumSize fs ≤
        AC0ModPCircuit.size.listSumSize (fs ++ [fN]) := by
      rw [listSumSize_append]
      omega
    omega
  have hgCons_S : gCons.size ≤ S := by
    rw [AC0ModPCircuit.size.eq_6, listSumSize_cons_pw]
    have h1 : AC0ModPCircuit.size.listSumSize (fs ++ [fN]) =
        AC0ModPCircuit.size.listSumSize fs + fN.size := by
      rw [listSumSize_append, listSumSize_cons_pw, listSumSize_nil_pw, Nat.add_zero]
    omega
  have hcons_len : (fN :: fs).length + 1 ≤ S := by
    rw [List.length_cons]
    rw [List.length_append, List.length_singleton] at hN_S
    omega
  have hcons_sum : AC0ModPCircuit.size.listSumSize (fN :: fs) + 8 ≤ S := by
    rw [listSumSize_cons_pw]
    rw [listSumSize_append, listSumSize_cons_pw, listSumSize_nil_pw] at hfs_S
    omega
  have h1_le_eS : 1 ≤ eS := by
    dsimp only [eS]
    omega
  have hp_to_S : p ≤ S := Nat.le_trans hp_S (Nat.le_trans (Nat.le_self_pow (by omega : E_env ≠ 0) K)
    (nat_pow_mono (by omega) (Nat.le_mul_of_pos_right E_env h1_le_eS)))
  have hdp_perm_bd : ∀ (zs : List (AC0ModPFormula p n)),
      zs.length + 1 ≤ S → AC0ModPCircuit.size.listSumSize zs + 8 ≤ S →
      900 * p * (zs.length + 1) * (zs.length + 1) * (AC0ModPCircuit.size.listSumSize zs + 8) +
        (AC0ModPCircuit.size.listSumSize zs * 2 + 12) ≤ 900 * S ^ 4 + 3 * S := fun zs hzl hzs => by
    have hp4 : p * (zs.length + 1) * (zs.length + 1) *
        (AC0ModPCircuit.size.listSumSize zs + 8) ≤ S * S * S * S :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp_to_S hzl) hzl) hzs
    have hS4 : S * S * S * S = S ^ 4 := by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have h1 : 900 * (p * (zs.length + 1) * (zs.length + 1) *
        (AC0ModPCircuit.size.listSumSize zs + 8)) ≤ 900 * S ^ 4 :=
      Nat.mul_le_mul_left 900 (hS4 ▸ hp4)
    have h_f1 : 900 * p * (zs.length + 1) * (zs.length + 1) *
        (AC0ModPCircuit.size.listSumSize zs + 8) =
        900 * (p * (zs.length + 1) * (zs.length + 1) *
          (AC0ModPCircuit.size.listSumSize zs + 8)) := by ac_rfl
    omega
  have hdp1_S : dp1.symbolSize ≤ 900 * S ^ 4 + 3 * S := by
    dsimp only [dp1]
    rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
    exact Nat.le_trans dp1_pair.2 (hdp_perm_bd (fN :: fs) hcons_len hcons_sum)
  have hdp2_S : dp2.symbolSize ≤ 900 * S ^ 4 + 3 * S := by
    dsimp only [dp2]
    rw [AC0ModPFregeDerivation.weakenDepth_symbolSize]
    exact Nat.le_trans dp2_pair.2 (hdp_perm_bd (fs ++ [fN]) hN_S hfs_S)
  have hd_out_S : d_out.symbolSize ≤ 4 * S := by
    dsimp only [d_out, d_out0]
    rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, substDerivSeq_symbolSize,
      AC0ModPFregeDerivation.ofStep_symbolSize hp [] (.modPStepFalseOut ⟨0, hp⟩ fN fs) hvalid_out,
      hseq_out]
    dsimp only [AC0ModPSequent.size]
    rw [listSumSize_cons_pw, listSumSize_nil_pw, listSumSize_cons_pw, listSumSize_cons_pw,
      listSumSize_nil_pw]
    omega
  have hd_in_S : d_in.symbolSize ≤ 4 * S := by
    dsimp only [d_in, d_in0]
    rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, substDerivSeq_symbolSize,
      AC0ModPFregeDerivation.ofStep_symbolSize hp [] (.modPStepFalseIn ⟨0, hp⟩ fN fs) hvalid_in,
      hseq_in]
    dsimp only [AC0ModPSequent.size]
    rw [listSumSize_cons_pw, listSumSize_nil_pw, listSumSize_cons_pw, listSumSize_cons_pw,
      listSumSize_nil_pw]
    omega
  have hd_negL_S : d_negL.symbolSize ≤ 6 * S := by
    dsimp only [d_negL]
    rw [AC0ModPFregeDerivation.weakenDepth_symbolSize, negLDeriv_symbolSize,
      AC0ModPFregeDerivation.axDeriv_symbolSize]
    dsimp only [AC0ModPSequent.size, AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
    omega
  have hneg_sz : (AC0ModPCircuit.neg fN).size ≤ 2 * S := by
    dsimp only [AC0ModPCircuit.size]
    omega
  let dir1 := pwZeroStep_dir1 hp d S hS1 fN gNew gOld gCons hfN_d hnegN_d hgNew_d hgOld_d hgCons_d
    hneg_sz hgNew_S hgOld_S hgCons_S hfN_S dp1 hdp1_S d_out hd_out_S d_negL hd_negL_S
  let dir2 := pwZeroStep_dir2 hp d S hS1 fN gNew gOld gCons hfN_d hnegN_d hgNew_d hgOld_d hgCons_d
    hneg_sz hgNew_S hgOld_S hgCons_S hfN_S dp2 hdp2_S d_in hd_in_S d_negL hd_negL_S
  let D_fin := iffIntroDeriv hp [] d gNew gOld [.neg fN] [] dir1.1 dir2.1
  have hD_fin_d : max d (AC0ModPSequent.mk [.neg fN] [gNew.iff gOld]).depth ≤ d := by
    have h_iff_d : (gNew.iff gOld).depth ≤ d := by
      have h1 := modPGate_depth_le_of_mem ⟨0, hp⟩ (fs ++ [fN]) φ.qdepth hf_all
      have h2 := modPGate_depth_le_of_mem ⟨0, hp⟩ fs φ.qdepth hfs_d
      exact Nat.le_trans (iff_depth_add2_le gNew gOld h1 h2) (by omega)
    exact Nat.max_le.mpr ⟨Nat.le_refl d, seq_depth_le_of_mem
      (list_mem_depth_cons hnegN_d hnil) (list_mem_depth_cons h_iff_d hnil)⟩
  have heq_target := compileModPZeroStepFalse_heq hp n ρ x t φ
  let D_out := substDerivSeq heq_target (D_fin.1.weakenDepth hD_fin_d)
  refine ⟨D_out, ?_⟩
  have hfin_seq : (AC0ModPSequent.mk [.neg fN] [gNew.iff gOld]).size ≤ 6 * S := by
    dsimp only [AC0ModPSequent.size, AC0ModPFormula.iff, AC0ModPFormula.imp,
      AC0ModPCircuit.size.listSumSize, AC0ModPCircuit.size]
    omega
  have h_out_sz : D_out.symbolSize = D_fin.1.symbolSize := by
    dsimp only [D_out]
    rw [substDerivSeq_symbolSize, AC0ModPFregeDerivation.weakenDepth_symbolSize]
  have h_tot : D_out.symbolSize ≤ 2500 * S ^ 4 :=
    compileModPZeroStepFalse_fin_arith hS1
      (Nat.le_trans (Nat.le_of_eq h_out_sz) D_fin.2) dir1.2 dir2.2 hfin_seq
  exact Nat.le_trans h_tot
    (const_mul_pow_self_le hK3 hE (by decide : 2500 ≤ 3 ^ 18) (m := 4) (base := eS))

end PNP.ModularFregeParisWilkie
