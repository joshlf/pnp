/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.STConnMonotoneKWGameCore
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Block Hitting Families & Monotone Reachability Circuit Reduction (`Volkov08` Statements 1–3)

Formalizes the combinatorial core and monotone circuit reductions from S. A. Volkov,
*"Improved Monotone Circuit Depth Upper Bound for Directed Graph Reachability"*
(`arXiv:0809.3614`, 2008), Statements 1–3:

1. **Balanced `OR` Trees & Exact DAG Matrix Squaring (`Statement 1`):**
   - `balancedOrWire`: constructs a balanced `OR` tree in `MonoBuilder n` of exact depth
     `≤ D + Nat.clog 2 ws.length` using at most `ws.length` gates.
   - `reachExactCircuit` and `reachLeCircuit`: binary-halving DAG `MonotoneCircuit (n * n)`
     constructions realizing exact `l`-step walk reachability (`Reach_{n,l}`) and `≤ l`-step
     promise reachability (`Reach^p_{n,l}`) in depth `≤ Nat.clog 2 l * (Nat.clog 2 n + 1)`
     and polynomial gate size `≤ 4 * (Nat.clog 2 l + 1) * n ^ 3`.

2. **Ordered `(n, m, s, l, d)`-Block Hitting Families (`BlockHittingFamily`):**
   - Formalizes `(n, m, s, l, d)`-families `sets : Fin m → Finset (Fin n)` with `|sets i| ≤ s`
     and the hitting invariant `m * d ≤ l * A.card → n + 1 ≤ (A.biUnion sets).card + d`.
   - **`Statement 2` (`blockHittingFamily_statement2`):** proves that for any injective walk
     `A : Fin (l' + 1) → Fin n` with `1 ≤ l' ≤ l`, `1 ≤ d`, and `d ≤ l`, some block `sets idx`
     contains `k - 1` checkpoints (`k ≤ l / d`) spacing the path into segments of length `≤ 2 * d`,
     together with the explicit small-`l` counterexample `statement2_negctrl_d_gt_l` showing why
     the `d ≤ l` guard is necessary when `1 ≤ l' ≤ 2 * d`.

3. **Monotone Circuit Composition Reduction (`Statement 3`):**
   - **`volkovStepCircuit` (`blockHittingFamily_statement3`):** pads each block with `s` and `t`
     into `Fin (s + 2)` (extending unused slots with isolated zero-degree vertices when
     `|S| < s + 2`), computes the `2 * d`-closure `G'` once via `buildHalvingPow`, evaluates `m`
     parallel relocated clones of `C'`, and takes their balanced `OR`, realizing `Reach^p_{n,l}`
     in depth `≤ Nat.clog 2 m + Nat.clog 2 (2 * d) * (Nat.clog 2 n + 1) + circuitDepth C'`.
-/

set_option autoImplicit false

namespace PNP.Volkov08BlockHittingFamilyCore

open PNP.FiniteSearch (Assignment)
open PNP.BoundedDepthFregeAndInterpolation
  (MonoWire MonoGate MonotoneCircuit evalMonoGates evalMonoGates_length MonoWire.valid_mono
    evalMonoGates_append)
open PNP.MonotoneNCHierarchyCore
  (MonoBuilder wireDepth gateDepth evalMonoGateDepths
    evalMonoGateDepths_length wireDepth_append ComputesMonoFn circuitDepth
    MonoBP MonoBP.reachWithin)
open PNP.STConnMonotoneKWGameCore
  (stEdgeIdx stEdgeSrc stEdgeDst stEdgeSrc_stEdgeIdx stEdgeDst_stEdgeIdx
    stSource stSink stConnBP stConnFn monoBP_reachWithin_step_mono
    stConnBP_reachWithin_of_walk)

/-! ## Section 1: Balanced `OR` Builder (`Nat.clog 2`) & Binary-Halving Matrix Squaring (`Statement 1`) -/

/-- Pairwise `OR` pass combining adjacent wires in `MonoBuilder n` (halving list length in depth `+ 1`). -/
def pairOrWires {n : Nat} :
    (b : MonoBuilder n) → (ws : List (MonoWire n)) →
    (∀ w ∈ ws, w.valid b.gates.length = true) →
    { p : MonoBuilder n × List (MonoWire n) //
      (∀ w ∈ p.2, w.valid p.1.gates.length = true) ∧
      p.2.length = (ws.length + 1) / 2 ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ws.length / 2 ∧
      (∀ (w : MonoWire n), w.valid b.gates.length = true →
        (∀ z : Assignment n,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment n,
        (p.2.any fun w => w.eval z (evalMonoGates z p.1.gates [])) =
          ws.any fun w => w.eval z (evalMonoGates z b.gates [])) ∧
      ∀ (D : Nat), (∀ w ∈ ws, wireDepth (evalMonoGateDepths b.gates []) w ≤ D) →
        ∀ w ∈ p.2, wireDepth (evalMonoGateDepths p.1.gates []) w ≤ D + 1 }
  | b, [], _ => by
      refine ⟨(b, []), ?_, by simp, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, ?_⟩
      · intro _ h; cases h
      · intro _ _ _ h; cases h
  | b, [w], hw => by
      refine ⟨(b, [w]), ?_, by simp, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, ?_⟩
      · intro u hu
        rcases List.mem_singleton.mp hu with rfl
        exact hw u List.mem_cons_self
      · intro D hD u hu
        rcases List.mem_singleton.mp hu with rfl
        exact Nat.le_trans (hD u List.mem_cons_self) (Nat.le_succ D)
  | b, w₁ :: w₂ :: rest, hw => by
      have hw₁ : w₁.valid b.gates.length = true := hw w₁ List.mem_cons_self
      have hw₂ : w₂.valid b.gates.length = true := hw w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
      have hg : (MonoGate.or w₁ w₂).valid b.gates.length = true :=
        Bool.and_eq_true_iff.mpr ⟨hw₁, hw₂⟩
      let e := b.emit (.or w₁ w₂) hg
      have he := b.emit_spec (.or w₁ w₂) hg
      have hlen1 : b.gates.length ≤ e.1.gates.length := by rw [he.1]; exact Nat.le_succ _
      have hrest : ∀ u ∈ rest, u.valid e.1.gates.length = true := fun u hu =>
        MonoWire.valid_mono hlen1 (hw u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
      obtain ⟨⟨b2, ws2⟩, hws2_val, hws2_len, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        pairOrWires e.1 rest hrest
      refine ⟨(b2, e.2 :: ws2), ?_, ?_, Nat.le_trans hlen1 hmono2, ?_, ?_, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact MonoWire.valid_mono hmono2 he.2.1
        · exact hws2_val u hu'
      · simp only [List.length_cons] at hws2_len ⊢; omega
      · have he1 : e.1.gates.length = b.gates.length + 1 := he.1
        simp only [List.length_cons] at hsz2 ⊢; omega
      · intro w hwb
        have hwe : w.valid e.1.gates.length = true := MonoWire.valid_mono hlen1 hwb
        exact ⟨fun z => ((hpres2 w hwe).1 z).trans (he.2.2.1 z w hwb),
          (hpres2 w hwe).2.trans (he.2.2.2.1 w hwb)⟩
      · intro z
        simp only [List.any_cons]
        have he2_eq : e.2.eval z (evalMonoGates z b2.gates []) =
            (w₁.eval z (evalMonoGates z b.gates []) || w₂.eval z (evalMonoGates z b.gates [])) := by
          rw [(hpres2 e.2 he.2.1).1 z, he.2.2.2.2.1 z]; rfl
        have hrest_eq : (rest.any fun u => u.eval z (evalMonoGates z e.1.gates [])) =
            (rest.any fun u => u.eval z (evalMonoGates z b.gates [])) := by
          have hall : ∀ u ∈ rest, u.eval z (evalMonoGates z e.1.gates []) =
              u.eval z (evalMonoGates z b.gates []) := fun u hu =>
            he.2.2.1 z u (hw u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
          clear * - hall
          induction rest with
          | nil => rfl
          | cons a as ih =>
              simp only [List.any_cons, hall a List.mem_cons_self,
                ih (fun u hu => hall u (List.mem_cons_of_mem _ hu))]
        have hrest_eq2 : (rest.any fun u => u.eval z (evalMonoGates z e.1.gates [])) =
            (ws2.any fun u => u.eval z (evalMonoGates z b2.gates [])) :=
          (hev2 z).symm
        rw [he2_eq, ← hrest_eq2, hrest_eq, Bool.or_assoc]
      · intro D hD u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · rw [(hpres2 e.2 he.2.1).2, he.2.2.2.2.2]
          dsimp only [gateDepth]
          have hd1 := hD w₁ List.mem_cons_self
          have hd2 := hD w₂ (List.mem_cons_of_mem _ List.mem_cons_self)
          omega
        · refine hdep2 D (fun v hv => ?_) u hu'
          have hvb : v.valid b.gates.length = true :=
            hw v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
          rw [he.2.2.2.1 v hvb]
          exact hD v (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))

/-- Fuel-bounded balanced `OR` tree in `MonoBuilder n` of depth `≤ D + fuel` and size `≤ ws.length`. -/
def balancedOrAuxWire {n : Nat} :
    (fuel : Nat) → (b : MonoBuilder n) → (ws : List (MonoWire n)) →
    (∀ w ∈ ws, w.valid b.gates.length = true) →
    ws.length ≤ 2 ^ fuel →
    { p : MonoBuilder n × MonoWire n //
      p.2.valid p.1.gates.length = true ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ws.length ∧
      (∀ (w : MonoWire n), w.valid b.gates.length = true →
        (∀ z : Assignment n,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment n,
        p.2.eval z (evalMonoGates z p.1.gates []) =
          ws.any fun w => w.eval z (evalMonoGates z b.gates [])) ∧
      ∀ (D : Nat), (∀ w ∈ ws, wireDepth (evalMonoGateDepths b.gates []) w ≤ D) →
        wireDepth (evalMonoGateDepths p.1.gates []) p.2 ≤ D + fuel }
  | _, b, [], _, _ =>
      ⟨(b, .const false), rfl, Nat.le_refl _, Nat.le_refl _,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, fun _ _ => Nat.zero_le _⟩
  | _, b, [w], hw, _ =>
      ⟨(b, w), hw w List.mem_cons_self, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun z => by simp,
        fun D hD => Nat.le_trans (hD w List.mem_cons_self) (Nat.le_add_right D _)⟩
  | 0, _, _ :: _ :: _, _, hlen => by
      simp only [List.length_cons, Nat.pow_zero] at hlen; omega
  | fuel + 1, b, w₁ :: w₂ :: rest, hw, hlen => by
      obtain ⟨⟨b1, ws1⟩, hws1_val, hws1_len, hmono1, hsz1, hpres1, hev1, hdep1⟩ :=
        pairOrWires b (w₁ :: w₂ :: rest) hw
      have hws1_pow : ws1.length ≤ 2 ^ fuel := by
        simp only [List.length_cons] at hws1_len hlen
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      obtain ⟨⟨b2, out⟩, hout_val, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        balancedOrAuxWire fuel b1 ws1 hws1_val hws1_pow
      refine ⟨(b2, out), hout_val, Nat.le_trans hmono1 hmono2, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons] at hws1_len hsz1 hsz2 ⊢; omega
      · intro w hwb
        have hwb1 : w.valid b1.gates.length = true := MonoWire.valid_mono hmono1 hwb
        exact ⟨fun z => ((hpres2 w hwb1).1 z).trans ((hpres1 w hwb).1 z),
          (hpres2 w hwb1).2.trans (hpres1 w hwb).2⟩
      · intro z; rw [hev2 z, hev1 z]
      · intro D hD
        have hd := hdep2 (D + 1) (hdep1 D hD)
        omega

/-- Balanced `OR` tree in `MonoBuilder n` of exact depth `≤ D + Nat.clog 2 ws.length`
and size `≤ ws.length` new gates. -/
def balancedOrWire {n : Nat} (b : MonoBuilder n) (ws : List (MonoWire n))
    (hw : ∀ w ∈ ws, w.valid b.gates.length = true) :
    { p : MonoBuilder n × MonoWire n //
      p.2.valid p.1.gates.length = true ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ws.length ∧
      (∀ (w : MonoWire n), w.valid b.gates.length = true →
        (∀ z : Assignment n,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment n,
        p.2.eval z (evalMonoGates z p.1.gates []) =
          ws.any fun w => w.eval z (evalMonoGates z b.gates [])) ∧
      ∀ (D : Nat), (∀ w ∈ ws, wireDepth (evalMonoGateDepths b.gates []) w ≤ D) →
        wireDepth (evalMonoGateDepths p.1.gates []) p.2 ≤ D + Nat.clog 2 ws.length } :=
  balancedOrAuxWire (Nat.clog 2 ws.length) b ws hw (Nat.le_pow_clog (by decide) ws.length)

/-- Emit conjunction wires `A u w ∧ B w v` for `w ∈ ws` inside `MonoBuilder N`. -/
def emitAndPairs {N n : Nat} (A B : Fin n → Fin n → MonoWire N) (u v : Fin n) :
    (b : MonoBuilder N) → (ws : List (Fin n)) →
    (∀ a c, (A a c).valid b.gates.length = true) →
    (∀ a c, (B a c).valid b.gates.length = true) →
    { p : MonoBuilder N × List (MonoWire N) //
      p.2.length = ws.length ∧
      (∀ x ∈ p.2, x.valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ws.length ∧
      (∀ (w : MonoWire N), w.valid b.gates.length = true →
        (∀ z : Assignment N,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ z : Assignment N,
        (p.2.any fun x => x.eval z (evalMonoGates z p.1.gates [])) =
          ws.any fun w => (A u w).eval z (evalMonoGates z b.gates []) &&
            (B w v).eval z (evalMonoGates z b.gates [])) ∧
      ∀ (dA dB : Nat),
        (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (A a c) ≤ dA) →
        (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (B a c) ≤ dB) →
        ∀ x ∈ p.2, wireDepth (evalMonoGateDepths p.1.gates []) x ≤ max dA dB + 1 }
  | b, [], _, _ => by
      refine ⟨(b, []), rfl, ?_, Nat.le_refl _, Nat.le_refl _,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl, ?_⟩
      · intro _ h; cases h
      · intro _ _ _ _ _ h; cases h
  | b, w :: ws, hA, hB => by
      have hg : (MonoGate.and (A u w) (B w v)).valid b.gates.length = true :=
        Bool.and_eq_true_iff.mpr ⟨hA u w, hB w v⟩
      let e := b.emit (.and (A u w) (B w v)) hg
      have he := b.emit_spec (.and (A u w) (B w v)) hg
      have hlen1 : b.gates.length ≤ e.1.gates.length := by rw [he.1]; exact Nat.le_succ _
      have hA1 : ∀ a c, (A a c).valid e.1.gates.length = true := fun a c =>
        MonoWire.valid_mono hlen1 (hA a c)
      have hB1 : ∀ a c, (B a c).valid e.1.gates.length = true := fun a c =>
        MonoWire.valid_mono hlen1 (hB a c)
      obtain ⟨⟨b2, rest⟩, hlen2, hval2, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        emitAndPairs A B u v e.1 ws hA1 hB1
      refine ⟨(b2, e.2 :: rest), by simp [hlen2], ?_, Nat.le_trans hlen1 hmono2, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact MonoWire.valid_mono hmono2 he.2.1
        · exact hval2 x hx'
      · have he1 : e.1.gates.length = b.gates.length + 1 := he.1
        simp only [List.length_cons] at hsz2 ⊢; omega
      · intro x hxb
        have hxe : x.valid e.1.gates.length = true := MonoWire.valid_mono hlen1 hxb
        exact ⟨fun z => ((hpres2 x hxe).1 z).trans (he.2.2.1 z x hxb),
          (hpres2 x hxe).2.trans (he.2.2.2.1 x hxb)⟩
      · intro z
        simp only [List.any_cons]
        rw [hev2 z]
        have he2_eq : e.2.eval z (evalMonoGates z b2.gates []) =
            ((A u w).eval z (evalMonoGates z b.gates []) &&
              (B w v).eval z (evalMonoGates z b.gates [])) := by
          rw [(hpres2 e.2 he.2.1).1 z, he.2.2.2.2.1 z]; rfl
        have hws_eq : (ws.any fun w' =>
            (A u w').eval z (evalMonoGates z e.1.gates []) &&
              (B w' v).eval z (evalMonoGates z e.1.gates [])) =
            (ws.any fun w' =>
              (A u w').eval z (evalMonoGates z b.gates []) &&
                (B w' v).eval z (evalMonoGates z b.gates [])) :=
          congrArg (List.any ws) (funext fun w' => by
            rw [he.2.2.1 z (A u w') (hA u w'), he.2.2.1 z (B w' v) (hB w' v)])
        rw [he2_eq, hws_eq]
      · intro dA dB hdA hdB x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [(hpres2 e.2 he.2.1).2, he.2.2.2.2.2]
          dsimp only [gateDepth]
          have h1 := hdA u w
          have h2 := hdB w v
          omega
        · refine hdep2 dA dB (fun a c => ?_) (fun a c => ?_) x hx'
          · rw [he.2.2.2.1 (A a c) (hA a c)]; exact hdA a c
          · rw [he.2.2.2.1 (B a c) (hB a c)]; exact hdB a c

/-- Boolean matrix product over a list of coordinate pairs `ps : List (Fin n × Fin n)`. -/
def matMulAux {N n : Nat} (A B : Fin n → Fin n → MonoWire N) :
    (b : MonoBuilder N) → (ps : List (Fin n × Fin n)) →
    (∀ a c, (A a c).valid b.gates.length = true) →
    (∀ a c, (B a c).valid b.gates.length = true) →
    { p : MonoBuilder N × (Fin n → Fin n → MonoWire N) //
      (∀ a c, (p.2 a c).valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + ps.length * (2 * n) ∧
      (∀ (w : MonoWire N), w.valid b.gates.length = true →
        (∀ z : Assignment N,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ (z : Assignment N) (u v : Fin n), (u, v) ∈ ps →
        (p.2 u v).eval z (evalMonoGates z p.1.gates []) =
          (List.finRange n).any fun w =>
            (A u w).eval z (evalMonoGates z b.gates []) &&
              (B w v).eval z (evalMonoGates z b.gates [])) ∧
      ∀ (dA dB : Nat),
        (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (A a c) ≤ dA) →
        (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (B a c) ≤ dB) →
        ∀ u v, (u, v) ∈ ps →
          wireDepth (evalMonoGateDepths p.1.gates []) (p.2 u v) ≤
            max dA dB + (Nat.clog 2 n + 1) }
  | b, [], _, _ => by
      refine ⟨(b, fun _ _ => .const false), fun _ _ => rfl, Nat.le_refl _, by simp,
        fun _ _ => ⟨fun _ => rfl, rfl⟩, ?_, ?_⟩
      · intro _ _ _ h; cases h
      · intro _ _ _ _ _ _ h; cases h
  | b, (u, v) :: ps, hA, hB => by
      obtain ⟨⟨b1, ws1⟩, hws1_len, hws1_val, hmono1, hsz1, hpres1, hev1, hdep1⟩ :=
        emitAndPairs A B u v b (List.finRange n) hA hB
      obtain ⟨⟨b2, out_uv⟩, hout_val, hmono2, hsz2, hpres2, hev2, hdep2⟩ :=
        balancedOrWire b1 ws1 hws1_val
      dsimp only at hws1_len hws1_val hmono1 hsz1 hpres1 hev1 hdep1
      dsimp only at hout_val hmono2 hsz2 hpres2 hev2 hdep2
      have hlen12 : b.gates.length ≤ b2.gates.length := Nat.le_trans hmono1 hmono2
      have hA2 : ∀ a c, (A a c).valid b2.gates.length = true := fun a c =>
        MonoWire.valid_mono hlen12 (hA a c)
      have hB2 : ∀ a c, (B a c).valid b2.gates.length = true := fun a c =>
        MonoWire.valid_mono hlen12 (hB a c)
      obtain ⟨⟨b3, fn3⟩, hfn3_val, hmono3, hsz3, hpres3, hev3, hdep3⟩ :=
        matMulAux A B b2 ps hA2 hB2
      dsimp only at hfn3_val hmono3 hsz3 hpres3 hev3 hdep3
      let fn : Fin n → Fin n → MonoWire N := fun a c =>
        if a = u ∧ c = v then out_uv else fn3 a c
      have hpres12 : ∀ (w : MonoWire N), w.valid b.gates.length = true →
          (∀ z : Assignment N,
            w.eval z (evalMonoGates z b2.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths b2.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwb1 : w.valid b1.gates.length = true := MonoWire.valid_mono hmono1 hwb
        exact ⟨fun z => ((hpres2 w hwb1).1 z).trans ((hpres1 w hwb).1 z),
          (hpres2 w hwb1).2.trans (hpres1 w hwb).2⟩
      have hpres13 : ∀ (w : MonoWire N), w.valid b.gates.length = true →
          (∀ z : Assignment N,
            w.eval z (evalMonoGates z b3.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
          wireDepth (evalMonoGateDepths b3.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w := by
        intro w hwb
        have hwb2 : w.valid b2.gates.length = true := MonoWire.valid_mono hlen12 hwb
        exact ⟨fun z => ((hpres3 w hwb2).1 z).trans ((hpres12 w hwb).1 z),
          (hpres3 w hwb2).2.trans (hpres12 w hwb).2⟩
      refine ⟨(b3, fn), ?_, Nat.le_trans hlen12 hmono3, ?_, hpres13, ?_, ?_⟩
      · intro a c
        dsimp only [fn]
        split
        · exact MonoWire.valid_mono hmono3 hout_val
        · exact hfn3_val a c
      · simp only [List.length_finRange] at hws1_len hsz1 hsz2
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at hsz3 ⊢
        omega
      · intro z a c hac
        dsimp only [fn]
        by_cases hEq : a = u ∧ c = v
        · rcases hEq with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [(hpres3 out_uv hout_val).1 z, hev2 z, hev1 z]
        · simp only [hEq, ↓reduceIte]
          have hac' : (a, c) ∈ ps := by
            rcases List.mem_cons.mp hac with h | h
            · cases h; exact False.elim (hEq ⟨rfl, rfl⟩)
            · exact h
          rw [hev3 z a c hac']
          exact congrArg (List.any (List.finRange n)) (funext fun w => by
            rw [(hpres12 (A a w) (hA a w)).1 z, (hpres12 (B w c) (hB w c)).1 z])
      · intro dA dB hdA hdB a c hac
        dsimp only [fn]
        by_cases hEq : a = u ∧ c = v
        · rcases hEq with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte]
          rw [(hpres3 out_uv hout_val).2]
          have hdep_ws1 := hdep1 dA dB hdA hdB
          have hdep_out := hdep2 (max dA dB + 1) hdep_ws1
          rw [hws1_len, List.length_finRange] at hdep_out
          omega
        · simp only [hEq, ↓reduceIte]
          have hac' : (a, c) ∈ ps := by
            rcases List.mem_cons.mp hac with h | h
            · cases h; exact False.elim (hEq ⟨rfl, rfl⟩)
            · exact h
          refine hdep3 dA dB (fun a' c' => ?_) (fun a' c' => ?_) a c hac'
          · rw [(hpres12 (A a' c') (hA a' c')).2]; exact hdA a' c'
          · rw [(hpres12 (B a' c') (hB a' c')).2]; exact hdB a' c'

/-- Multiply two `n × n` wire matrices `A` and `B` inside `MonoBuilder N`. -/
def matMulBuilder {N n : Nat} (A B : Fin n → Fin n → MonoWire N)
    (b : MonoBuilder N)
    (hA : ∀ a c, (A a c).valid b.gates.length = true)
    (hB : ∀ a c, (B a c).valid b.gates.length = true) :
    { p : MonoBuilder N × (Fin n → Fin n → MonoWire N) //
      (∀ a c, (p.2 a c).valid p.1.gates.length = true) ∧
      b.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length ≤ b.gates.length + 2 * n ^ 3 ∧
      (∀ (w : MonoWire N), w.valid b.gates.length = true →
        (∀ z : Assignment N,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b.gates []) w) ∧
      (∀ (z : Assignment N) (u v : Fin n),
        (p.2 u v).eval z (evalMonoGates z p.1.gates []) =
          (List.finRange n).any fun w =>
            (A u w).eval z (evalMonoGates z b.gates []) &&
              (B w v).eval z (evalMonoGates z b.gates [])) ∧
      ∀ (dA dB : Nat),
        (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (A a c) ≤ dA) →
        (∀ a c, wireDepth (evalMonoGateDepths b.gates []) (B a c) ≤ dB) →
        ∀ u v, wireDepth (evalMonoGateDepths p.1.gates []) (p.2 u v) ≤
          max dA dB + (Nat.clog 2 n + 1) } := by
  let allPairs : List (Fin n × Fin n) :=
    (List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u, v)
  have hlen : allPairs.length = n * n := by
    dsimp only [allPairs]
    have hfl : ∀ (l : List (Fin n)),
        (l.flatMap fun u => (List.finRange n).map fun v => (u, v)).length = l.length * n := by
      intro l
      induction l with
      | nil => simp
      | cons _ _ ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map,
            List.length_finRange, ih, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    rw [hfl, List.length_finRange]
  have hmem : ∀ u v : Fin n, (u, v) ∈ allPairs := fun u v =>
    List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩
  obtain ⟨p, hval, hmono, hsz, hpres, hev, hdep⟩ := matMulAux A B b allPairs hA hB
  have hsz' : p.1.gates.length ≤ b.gates.length + 2 * n ^ 3 := by
    rw [hlen] at hsz
    have hmul : n * n * (2 * n) = 2 * n ^ 3 := by ring
    omega
  exact ⟨p, hval, hmono, hsz', hpres, fun z u v => hev z u v (hmem u v),
    fun dA dB hdA hdB u v => hdep dA dB hdA hdB u v (hmem u v)⟩

/-- Exact Boolean matrix power semantics `matPow M0 M1 k z u v` (`k = 0 => M0`,
`k + 1 => ∑_w matPow k u w ∧ M1 w v`). -/
def matPowBool {N n : Nat} (M0 M1 : Assignment N → Fin n → Fin n → Bool) :
    Nat → Assignment N → Fin n → Fin n → Bool
  | 0, z, u, v => M0 z u v
  | k + 1, z, u, v => (List.finRange n).any fun w => matPowBool M0 M1 k z u w && M1 z w v

/-- First power `matPowBool` starting at the identity matrix equals `M1`. -/
theorem matPowBool_one {N n : Nat} (M1 : Assignment N → Fin n → Fin n → Bool)
    (z : Assignment N) (u v : Fin n) :
    matPowBool (fun _ a c => decide (a = c)) M1 1 z u v = M1 z u v := by
  dsimp only [matPowBool]
  cases hv : M1 z u v with
  | true =>
      exact List.any_eq_true.mpr
        ⟨u, List.mem_finRange u, Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, hv⟩⟩
  | false =>
      apply List.any_eq_false.mpr
      intro w _
      by_cases huw : u = w
      · subst huw; simp [hv]
      · simp [decide_eq_false huw]

/-- Associativity of Boolean matrix multiplication `matPowBool` when `M0` is the identity matrix. -/
theorem matPowBool_add_general {N n : Nat} (M1 : Assignment N → Fin n → Fin n → Bool)
    (a b : Nat) (z : Assignment N) (u v : Fin n) :
    matPowBool (fun _ x y => decide (x = y)) M1 (a + b) z u v =
      (List.finRange n).any fun w =>
        matPowBool (fun _ x y => decide (x = y)) M1 a z u w &&
        matPowBool (fun _ x y => decide (x = y)) M1 b z w v := by
  induction b generalizing a u v with
  | zero =>
      simp only [Nat.add_zero, matPowBool]
      cases h : matPowBool (fun _ x y => decide (x = y)) M1 a z u v with
      | true =>
          symm
          exact List.any_eq_true.mpr
            ⟨v, List.mem_finRange v, Bool.and_eq_true_iff.mpr ⟨h, decide_eq_true rfl⟩⟩
      | false =>
          symm
          apply List.any_eq_false.mpr
          intro w _
          by_cases hwv : w = v
          · subst hwv; simp [h]
          · simp [decide_eq_false hwv]
  | succ b ih =>
      rw [← Nat.add_assoc]
      dsimp only [matPowBool]
      have hrewrite : (fun w =>
          matPowBool (fun _ x y => decide (x = y)) M1 (a + b) z u w && M1 z w v) =
          (fun w =>
            ((List.finRange n).any fun x =>
              matPowBool (fun _ x y => decide (x = y)) M1 a z u x &&
              matPowBool (fun _ x y => decide (x = y)) M1 b z x w) && M1 z w v) := by
        funext w; rw [ih a u w]
      rw [hrewrite]
      exact Bool.eq_iff_iff.mpr <| by
        simp only [Bool.and_eq_true, List.any_eq_true]
        constructor
        · rintro ⟨w, hw, ⟨x, hx, hax, hbxw⟩, hwv⟩
          exact ⟨x, hx, hax, w, hw, hbxw, hwv⟩
        · rintro ⟨x, hx, hax, w, hw, hbxw, hwv⟩
          exact ⟨w, hw, ⟨x, hx, hax, hbxw⟩, hwv⟩

/-- `Nat.clog 2` doubling identity for positive `h`. -/
theorem clog2_two_mul_pos {h : Nat} (hh : 1 ≤ h) :
    Nat.clog 2 (2 * h) = Nat.clog 2 h + 1 := by
  have hclog := Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < 2 * h)
  have hdiv : (2 * h + 2 - 1) / 2 = h := by omega
  rw [hclog, hdiv, Nat.add_comm]

/-- `Nat.clog 2` odd-halving identity `(2 * h + 1) → h + 1`. -/
theorem clog2_two_mul_add_one (h : Nat) (hh : 1 ≤ h) :
    Nat.clog 2 (2 * h + 1) = Nat.clog 2 (h + 1) + 1 := by
  have hclog := Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < 2 * h + 1)
  have hdiv : (2 * h + 1 + 2 - 1) / 2 = h + 1 := by omega
  rw [hclog, hdiv, Nat.add_comm]

/-- `Nat.clog 2` even-successor halving identity `(2 * h + 2) → h + 1`. -/
theorem clog2_two_mul_add_two (h : Nat) :
    Nat.clog 2 (2 * h + 2) = Nat.clog 2 (h + 1) + 1 := by
  have hclog := Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < 2 * h + 2)
  have hdiv : (2 * h + 2 + 2 - 1) / 2 = h + 1 := by omega
  rw [hclog, hdiv, Nat.add_comm]

/-- Base case `(I, M1)` for `buildHalvingPow` at `m = 0`. -/
def buildHalvingPowZero {N n : Nat} (M1 : Fin n → Fin n → MonoWire N)
    (hM1_val : ∀ u v, (M1 u v).valid 0 = true)
    (hM1_dep : ∀ u v, wireDepth [] (M1 u v) ≤ 0)
    (k : Nat) :
    { p : MonoBuilder N × ((Fin n → Fin n → MonoWire N) × (Fin n → Fin n → MonoWire N)) //
      (∀ u v, (p.2.1 u v).valid p.1.gates.length = true) ∧
      (∀ u v, (p.2.2 u v).valid p.1.gates.length = true) ∧
      p.1.gates.length ≤ (k + 1) * (4 * n ^ 3) ∧
      (∀ (z : Assignment N) (u v : Fin n),
        (p.2.1 u v).eval z (evalMonoGates z p.1.gates []) =
          matPowBool (fun _ a c => decide (a = c)) (fun z a c => (M1 a c).eval z []) 0 z u v) ∧
      (∀ (z : Assignment N) (u v : Fin n),
        (p.2.2 u v).eval z (evalMonoGates z p.1.gates []) =
          matPowBool (fun _ a c => decide (a = c)) (fun z a c => (M1 a c).eval z []) 1 z u v) ∧
      (∀ u v, wireDepth (evalMonoGateDepths p.1.gates []) (p.2.1 u v) ≤
        Nat.clog 2 0 * (Nat.clog 2 n + 1)) ∧
      (∀ u v, wireDepth (evalMonoGateDepths p.1.gates []) (p.2.2 u v) ≤
        Nat.clog 2 1 * (Nat.clog 2 n + 1)) } := by
  let b0 := MonoBuilder.empty N
  let I : Fin n → Fin n → MonoWire N := fun u v => if u = v then .const true else .const false
  refine ⟨(b0, (I, M1)), ?_, hM1_val, by simp [b0, MonoBuilder.empty], ?_, ?_, ?_, ?_⟩
  · intro u v; dsimp only [I]; split <;> rfl
  · intro z u v; dsimp only [I, matPowBool]; by_cases huv : u = v <;> simp [huv, MonoWire.eval]
  · intro z u v; rw [matPowBool_one]; rfl
  · intro u v; dsimp only [I, b0, MonoBuilder.empty]; split <;> exact Nat.zero_le _
  · intro u v; dsimp only [b0, MonoBuilder.empty]; exact Nat.le_trans (hM1_dep u v) (Nat.zero_le _)

/-- Base case `(M1, M1^2)` for `buildHalvingPow` at `m = 1`. -/
def buildHalvingPowOne {N n : Nat} (M1 : Fin n → Fin n → MonoWire N)
    (hM1_val : ∀ u v, (M1 u v).valid 0 = true)
    (hM1_dep : ∀ u v, wireDepth [] (M1 u v) ≤ 0)
    (k : Nat) :
    { p : MonoBuilder N × ((Fin n → Fin n → MonoWire N) × (Fin n → Fin n → MonoWire N)) //
      (∀ u v, (p.2.1 u v).valid p.1.gates.length = true) ∧
      (∀ u v, (p.2.2 u v).valid p.1.gates.length = true) ∧
      p.1.gates.length ≤ (k + 1) * (4 * n ^ 3) ∧
      (∀ (z : Assignment N) (u v : Fin n),
        (p.2.1 u v).eval z (evalMonoGates z p.1.gates []) =
          matPowBool (fun _ a c => decide (a = c)) (fun z a c => (M1 a c).eval z []) 1 z u v) ∧
      (∀ (z : Assignment N) (u v : Fin n),
        (p.2.2 u v).eval z (evalMonoGates z p.1.gates []) =
          matPowBool (fun _ a c => decide (a = c)) (fun z a c => (M1 a c).eval z []) 2 z u v) ∧
      (∀ u v, wireDepth (evalMonoGateDepths p.1.gates []) (p.2.1 u v) ≤
        Nat.clog 2 1 * (Nat.clog 2 n + 1)) ∧
      (∀ u v, wireDepth (evalMonoGateDepths p.1.gates []) (p.2.2 u v) ≤
        Nat.clog 2 2 * (Nat.clog 2 n + 1)) } := by
  let b0 := MonoBuilder.empty N
  obtain ⟨⟨b1, M2⟩, hM2_val, hmono, hM2_sz, hM2_pres, hM2_ev, hM2_dep⟩ :=
    matMulBuilder M1 M1 b0 hM1_val hM1_val
  dsimp only at hM2_val hmono hM2_sz hM2_pres hM2_ev hM2_dep
  have hM1_val1 : ∀ u v, (M1 u v).valid b1.gates.length = true := fun u v =>
    MonoWire.valid_mono hmono (hM1_val u v)
  refine ⟨(b1, (M1, M2)), hM1_val1, hM2_val, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : b0.gates.length = 0 := rfl
    rw [h0, Nat.zero_add] at hM2_sz
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have hmul : 4 * n ^ 3 ≤ (k + 1) * (4 * n ^ 3) := by
      calc 4 * n ^ 3 = 1 * (4 * n ^ 3) := (Nat.one_mul _).symm
        _ ≤ (k + 1) * (4 * n ^ 3) := Nat.mul_le_mul_right _ hk1
    change b1.gates.length ≤ (k + 1) * (4 * n ^ 3)
    omega
  · intro z u v
    rw [(hM2_pres (M1 u v) (hM1_val u v)).1 z, matPowBool_one]; rfl
  · intro z u v
    rw [hM2_ev z u v, show (2 : Nat) = 1 + 1 from rfl, matPowBool_add_general]
    exact congrArg (List.any (List.finRange n)) (funext fun w => by
      rw [matPowBool_one, matPowBool_one]; rfl)
  · intro u v
    rw [(hM2_pres (M1 u v) (hM1_val u v)).2]
    exact Nat.le_trans (hM1_dep u v) (Nat.zero_le _)
  · intro u v
    have h := hM2_dep 0 0 hM1_dep hM1_dep u v
    have hc2 : Nat.clog 2 2 = 1 := by decide
    change wireDepth (evalMonoGateDepths b1.gates []) (M2 u v) ≤ Nat.clog 2 2 * (Nat.clog 2 n + 1)
    rw [hc2, Nat.one_mul]
    rw [max_self, Nat.zero_add] at h
    exact h

/-- Build consecutive matrix powers `(M^m, M^{m+1})` via binary halving in `k` layers (`m ≤ 2^k`). -/
def buildHalvingPow {N n : Nat} (M1 : Fin n → Fin n → MonoWire N)
    (hM1_val : ∀ u v, (M1 u v).valid 0 = true)
    (hM1_dep : ∀ u v, wireDepth [] (M1 u v) ≤ 0) :
    (k m : Nat) → m ≤ 2 ^ k →
    { p : MonoBuilder N × ((Fin n → Fin n → MonoWire N) × (Fin n → Fin n → MonoWire N)) //
      (∀ u v, (p.2.1 u v).valid p.1.gates.length = true) ∧
      (∀ u v, (p.2.2 u v).valid p.1.gates.length = true) ∧
      p.1.gates.length ≤ (k + 1) * (4 * n ^ 3) ∧
      (∀ (z : Assignment N) (u v : Fin n),
        (p.2.1 u v).eval z (evalMonoGates z p.1.gates []) =
          matPowBool (fun _ a c => decide (a = c)) (fun z a c => (M1 a c).eval z []) m z u v) ∧
      (∀ (z : Assignment N) (u v : Fin n),
        (p.2.2 u v).eval z (evalMonoGates z p.1.gates []) =
          matPowBool (fun _ a c => decide (a = c)) (fun z a c => (M1 a c).eval z []) (m + 1) z u v) ∧
      (∀ u v, wireDepth (evalMonoGateDepths p.1.gates []) (p.2.1 u v) ≤
        Nat.clog 2 m * (Nat.clog 2 n + 1)) ∧
      (∀ u v, wireDepth (evalMonoGateDepths p.1.gates []) (p.2.2 u v) ≤
        Nat.clog 2 (m + 1) * (Nat.clog 2 n + 1)) }
  | 0, 0, _ => buildHalvingPowZero M1 hM1_val hM1_dep 0
  | 0, 1, _ => buildHalvingPowOne M1 hM1_val hM1_dep 0
  | 0, m + 2, hm => by
      simp only [Nat.pow_zero] at hm; omega
  | k + 1, m, hm => by
      by_cases hm0 : m = 0
      · subst hm0; exact buildHalvingPowZero M1 hM1_val hM1_dep (k + 1)
      · have hh_le : m / 2 ≤ 2 ^ k := by
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
        by_cases hm1 : m = 1
        · subst hm1; exact buildHalvingPowOne M1 hM1_val hM1_dep (k + 1)
        · have hh1 : 1 ≤ m / 2 := by omega
          obtain ⟨⟨b0, ⟨Mh, Mh1⟩⟩, hMh_val, hMh1_val, hsz0, hMh_ev, hMh1_ev, hMh_dep, hMh1_dep⟩ :=
            buildHalvingPow M1 hM1_val hM1_dep k (m / 2) hh_le
          dsimp only at hMh_val hMh1_val hsz0 hMh_ev hMh1_ev hMh_dep hMh1_dep
          by_cases heven : m % 2 = 0
          · have hm_eq : m = m / 2 + m / 2 := by omega
            have hm1_eq : m + 1 = m / 2 + (m / 2 + 1) := by omega
            obtain ⟨⟨b1, Ma⟩, hMa_val, hmono1, hsz1, hpres1, hMa_ev, hMa_dep⟩ :=
              matMulBuilder Mh Mh b0 hMh_val hMh_val
            dsimp only at hMa_val hmono1 hsz1 hpres1 hMa_ev hMa_dep
            have hMh_val1 : ∀ a c, (Mh a c).valid b1.gates.length = true := fun a c =>
              MonoWire.valid_mono hmono1 (hMh_val a c)
            have hMh1_val1 : ∀ a c, (Mh1 a c).valid b1.gates.length = true := fun a c =>
              MonoWire.valid_mono hmono1 (hMh1_val a c)
            obtain ⟨⟨b2, Mb⟩, hMb_val, hmono2, hsz2, hpres2, hMb_ev, hMb_dep⟩ :=
              matMulBuilder Mh Mh1 b1 hMh_val1 hMh1_val1
            dsimp only at hMb_val hmono2 hsz2 hpres2 hMb_ev hMb_dep
            have hMa_val2 : ∀ a c, (Ma a c).valid b2.gates.length = true := fun a c =>
              MonoWire.valid_mono hmono2 (hMa_val a c)
            refine ⟨(b2, (Ma, Mb)), hMa_val2, hMb_val, ?_, ?_, ?_, ?_, ?_⟩
            · have hmul : (k + 1 + 1) * (4 * n ^ 3) = (k + 1) * (4 * n ^ 3) + 4 * n ^ 3 := by
                rw [Nat.add_mul, Nat.one_mul]
              change b2.gates.length ≤ (k + 1 + 1) * (4 * n ^ 3)
              omega
            · intro z u v
              rw [(hpres2 (Ma u v) (hMa_val u v)).1 z, hMa_ev z u v]
              conv_rhs => rw [hm_eq]
              rw [matPowBool_add_general]
              exact congrArg (List.any (List.finRange n)) (funext fun w => by
                rw [hMh_ev z u w, hMh_ev z w v])
            · intro z u v
              rw [hMb_ev z u v]
              conv_rhs => rw [hm1_eq]
              rw [matPowBool_add_general]
              exact congrArg (List.any (List.finRange n)) (funext fun w => by
                rw [(hpres1 (Mh u w) (hMh_val u w)).1 z, (hpres1 (Mh1 w v) (hMh1_val w v)).1 z,
                  hMh_ev z u w, hMh1_ev z w v])
            · intro u v
              rw [(hpres2 (Ma u v) (hMa_val u v)).2]
              have hd := hMa_dep (Nat.clog 2 (m / 2) * (Nat.clog 2 n + 1))
                (Nat.clog 2 (m / 2) * (Nat.clog 2 n + 1)) hMh_dep hMh_dep u v
              rw [max_self] at hd
              have hcl : Nat.clog 2 m = Nat.clog 2 (m / 2) + 1 := by
                have h2 : m = 2 * (m / 2) := by omega
                conv_lhs => rw [h2]
                exact clog2_two_mul_pos hh1
              rw [hcl, Nat.add_mul, Nat.one_mul]
              exact hd
            · intro u v
              have hd := hMb_dep (Nat.clog 2 (m / 2) * (Nat.clog 2 n + 1))
                (Nat.clog 2 (m / 2 + 1) * (Nat.clog 2 n + 1))
                (fun a c => by rw [(hpres1 (Mh a c) (hMh_val a c)).2]; exact hMh_dep a c)
                (fun a c => by rw [(hpres1 (Mh1 a c) (hMh1_val a c)).2]; exact hMh1_dep a c) u v
              have hmono_cl : Nat.clog 2 (m / 2) ≤ Nat.clog 2 (m / 2 + 1) :=
                Nat.clog_mono_right 2 (Nat.le_succ _)
              have hmax : max (Nat.clog 2 (m / 2) * (Nat.clog 2 n + 1))
                  (Nat.clog 2 (m / 2 + 1) * (Nat.clog 2 n + 1)) =
                  Nat.clog 2 (m / 2 + 1) * (Nat.clog 2 n + 1) :=
                max_eq_right (Nat.mul_le_mul_right _ hmono_cl)
              rw [hmax] at hd
              have hcl : Nat.clog 2 (m + 1) = Nat.clog 2 (m / 2 + 1) + 1 := by
                have h2 : m + 1 = 2 * (m / 2) + 1 := by omega
                rw [h2, clog2_two_mul_add_one (m / 2) hh1]
              rw [hcl, Nat.add_mul, Nat.one_mul]
              exact hd
          · have hm_eq : m = m / 2 + (m / 2 + 1) := by omega
            have hm1_eq : m + 1 = (m / 2 + 1) + (m / 2 + 1) := by omega
            obtain ⟨⟨b1, Ma⟩, hMa_val, hmono1, hsz1, hpres1, hMa_ev, hMa_dep⟩ :=
              matMulBuilder Mh Mh1 b0 hMh_val hMh1_val
            dsimp only at hMa_val hmono1 hsz1 hpres1 hMa_ev hMa_dep
            have hMh1_val1 : ∀ a c, (Mh1 a c).valid b1.gates.length = true := fun a c =>
              MonoWire.valid_mono hmono1 (hMh1_val a c)
            obtain ⟨⟨b2, Mb⟩, hMb_val, hmono2, hsz2, hpres2, hMb_ev, hMb_dep⟩ :=
              matMulBuilder Mh1 Mh1 b1 hMh1_val1 hMh1_val1
            dsimp only at hMb_val hmono2 hsz2 hpres2 hMb_ev hMb_dep
            have hMa_val2 : ∀ a c, (Ma a c).valid b2.gates.length = true := fun a c =>
              MonoWire.valid_mono hmono2 (hMa_val a c)
            refine ⟨(b2, (Ma, Mb)), hMa_val2, hMb_val, ?_, ?_, ?_, ?_, ?_⟩
            · have hmul : (k + 1 + 1) * (4 * n ^ 3) = (k + 1) * (4 * n ^ 3) + 4 * n ^ 3 := by
                rw [Nat.add_mul, Nat.one_mul]
              change b2.gates.length ≤ (k + 1 + 1) * (4 * n ^ 3)
              omega
            · intro z u v
              rw [(hpres2 (Ma u v) (hMa_val u v)).1 z, hMa_ev z u v]
              conv_rhs => rw [hm_eq]
              rw [matPowBool_add_general]
              exact congrArg (List.any (List.finRange n)) (funext fun w => by
                rw [hMh_ev z u w, hMh1_ev z w v])
            · intro z u v
              rw [hMb_ev z u v]
              conv_rhs => rw [hm1_eq]
              rw [matPowBool_add_general]
              exact congrArg (List.any (List.finRange n)) (funext fun w => by
                rw [(hpres1 (Mh1 u w) (hMh1_val u w)).1 z, (hpres1 (Mh1 w v) (hMh1_val w v)).1 z,
                  hMh1_ev z u w, hMh1_ev z w v])
            · intro u v
              rw [(hpres2 (Ma u v) (hMa_val u v)).2]
              have hd := hMa_dep (Nat.clog 2 (m / 2) * (Nat.clog 2 n + 1))
                (Nat.clog 2 (m / 2 + 1) * (Nat.clog 2 n + 1)) hMh_dep hMh1_dep u v
              have hmono_cl : Nat.clog 2 (m / 2) ≤ Nat.clog 2 (m / 2 + 1) :=
                Nat.clog_mono_right 2 (Nat.le_succ _)
              have hmax : max (Nat.clog 2 (m / 2) * (Nat.clog 2 n + 1))
                  (Nat.clog 2 (m / 2 + 1) * (Nat.clog 2 n + 1)) =
                  Nat.clog 2 (m / 2 + 1) * (Nat.clog 2 n + 1) :=
                max_eq_right (Nat.mul_le_mul_right _ hmono_cl)
              rw [hmax] at hd
              have hcl : Nat.clog 2 m = Nat.clog 2 (m / 2 + 1) + 1 := by
                have h2 : m = 2 * (m / 2) + 1 := by omega
                conv_lhs => rw [h2]
                exact clog2_two_mul_add_one (m / 2) hh1
              rw [hcl, Nat.add_mul, Nat.one_mul]
              exact hd
            · intro u v
              have hd := hMb_dep (Nat.clog 2 (m / 2 + 1) * (Nat.clog 2 n + 1))
                (Nat.clog 2 (m / 2 + 1) * (Nat.clog 2 n + 1))
                (fun a c => by rw [(hpres1 (Mh1 a c) (hMh1_val a c)).2]; exact hMh1_dep a c)
                (fun a c => by rw [(hpres1 (Mh1 a c) (hMh1_val a c)).2]; exact hMh1_dep a c) u v
              rw [max_self] at hd
              have hcl : Nat.clog 2 (m + 1) = Nat.clog 2 (m / 2 + 1) + 1 := by
                have h2 : m + 1 = 2 * (m / 2) + 2 := by omega
                rw [h2, clog2_two_mul_add_two (m / 2)]
              rw [hcl, Nat.add_mul, Nat.one_mul]
              exact hd

/-- Directed walk of exact length `l` from `u` to `v` in adjacency assignment `z`. -/
def hasWalkOfLen (n : Nat) : Nat → Assignment (n * n) → Fin n → Fin n → Bool
  | 0, _, u, v => decide (u = v)
  | l + 1, z, u, v => (List.finRange n).any fun w => hasWalkOfLen n l z u w && z (stEdgeIdx n w v)

/-- `Reach_{n, l}`: `true` iff `G(z)` has a directed walk of exact length `l` from `0` to `n - 1`. -/
def reachExactFn (n : Nat) (hn : 2 ≤ n) (l : Nat) (z : Assignment (n * n)) : Bool :=
  hasWalkOfLen n l z (stSource n hn) (stSink n hn)

/-- `Reach_{\le l}`: `true` iff `G(z)` has a directed walk of length `≤ l` from `0` to `n - 1`. -/
def reachLeFn (n : Nat) (hn : 2 ≤ n) (l : Nat) (z : Assignment (n * n)) : Bool :=
  (stConnBP n hn).reachWithin z l (stSource n hn) (stSink n hn)

/-- Promise reachability specification `Reach^p_{n, l}`: outputs `true` whenever a path of length
`≤ l` from `0` to `n - 1` exists, and outputs `false` whenever no path from `0` to `n - 1` exists. -/
def RealizesReachPromise (n : Nat) (hn : 2 ≤ n) (l : Nat)
    (f : Assignment (n * n) → Bool) : Prop :=
  (∀ z : Assignment (n * n), reachLeFn n hn l z = true → f z = true) ∧
  (∀ z : Assignment (n * n), stConnFn n hn z = false → f z = false)

/-- Exact equivalence between `hasWalkOfLen` and `matPowBool` instantiated with edge variables. -/
theorem hasWalkOfLen_eq_matPowBool (n : Nat) (l : Nat) (z : Assignment (n * n)) (u v : Fin n) :
    hasWalkOfLen n l z u v =
      matPowBool (fun _ a c => decide (a = c))
        (fun z a c => (MonoWire.var (stEdgeIdx n a c)).eval z []) l z u v := by
  induction l generalizing u v with
  | zero => rfl
  | succ l ih =>
      dsimp only [hasWalkOfLen, matPowBool]
      exact congrArg (List.any (List.finRange n)) (funext fun w => by rw [ih u w]; rfl)

/-- Exact equivalence between `(stConnBP n hn).reachWithin z l u v` and `matPowBool` on `I ∨ A`. -/
theorem reachWithin_eq_matPowBool {n : Nat} (hn : 2 ≤ n) (l : Nat)
    (z : Assignment (n * n)) (u v : Fin n) :
    (stConnBP n hn).reachWithin z l u v =
      matPowBool (fun _ a c => decide (a = c))
        (fun z a c =>
          ((if a = c then (.const true : MonoWire (n * n)) else .var (stEdgeIdx n a c))).eval z [])
        l z u v := by
  induction l generalizing u v with
  | zero => rfl
  | succ l ih =>
      dsimp only [MonoBP.reachWithin, matPowBool]
      rw [ih u v]
      cases h0 : matPowBool (fun _ a c => decide (a = c))
          (fun z a c =>
            ((if a = c then (.const true : MonoWire (n * n)) else .var (stEdgeIdx n a c))).eval z [])
          l z u v with
      | true =>
          symm
          refine List.any_eq_true.mpr ⟨v, List.mem_finRange v, Bool.and_eq_true_iff.mpr ⟨h0, ?_⟩⟩
          simp [MonoWire.eval]
      | false =>
          rw [Bool.false_or]
          change ((List.finRange n).any fun w : Fin n =>
            (stConnBP n hn).reachWithin z l u w &&
              ((stConnBP n hn).edge w v).eval z) = _
          have hst : (fun w : Fin n =>
              (stConnBP n hn).reachWithin z l u w &&
              ((stConnBP n hn).edge w v).eval z) =
              (fun w : Fin n =>
                matPowBool (fun _ a c => decide (a = c))
                  (fun z a c =>
                    ((if a = c then (.const true : MonoWire (n * n))
                      else .var (stEdgeIdx n a c))).eval z [])
                  l z u w &&
                ((if w = v then (.const true : MonoWire (n * n))
                  else .var (stEdgeIdx n w v))).eval z []) := by
            funext w
            rw [ih u w]
            by_cases hwv : w = v
            · subst hwv
              have hfw : matPowBool (fun _ a c => decide (a = c))
                  (fun z a c =>
                    ((if a = c then (.const true : MonoWire (n * n))
                      else .var (stEdgeIdx n a c))).eval z [])
                  l z u w = false := h0
              simp [hfw]
            · simp only [hwv, ↓reduceIte, MonoWire.eval]
              rfl
          exact congrArg (List.any (List.finRange n)) hst

/-- Any `reachWithin z l u v = true` gives a walk of length `len ≤ l` from `u` to `v`. -/
theorem reachWithin_to_walk {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n)) :
    ∀ (t : Nat) (a b : Fin n),
      (stConnBP n hn).reachWithin z t a b = true →
      ∃ (len : Nat) (p : Fin (len + 1) → Fin n),
        len ≤ t ∧ p ⟨0, Nat.zero_lt_succ len⟩ = a ∧ p ⟨len, Nat.lt_succ_self len⟩ = b ∧
        ∀ i : Fin len, z (stEdgeIdx n (p i.castSucc) (p i.succ)) = true := by
  intro t
  induction t with
  | zero =>
      intro a b h0
      have heq : a = b := of_decide_eq_true h0
      subst heq
      exact ⟨0, fun _ => a, Nat.le_refl 0, rfl, rfl, fun i => Fin.elim0 i⟩
  | succ t iht =>
      intro a b hs
      dsimp only [MonoBP.reachWithin] at hs
      rcases Bool.or_eq_true_iff.mp hs with h1 | h2
      · obtain ⟨len, p, hle, hp0, hpl, hpe⟩ := iht a b h1
        exact ⟨len, p, Nat.le_trans hle (Nat.le_succ t), hp0, hpl, hpe⟩
      · obtain ⟨w, _, hpair⟩ := List.any_eq_true.mp h2
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpair
        obtain ⟨len, p, hle, hp0, hpl, hpe⟩ := iht a w h1
        refine ⟨len + 1, fun j => if hj : j.val ≤ len then p ⟨j.val, by omega⟩ else b,
          Nat.succ_le_succ hle, ?_, ?_, fun i => ?_⟩
        · dsimp only; simp only [Nat.zero_le, ↓reduceDIte]
          rw [show (⟨0, by omega⟩ : Fin (len + 1)) = ⟨0, Nat.zero_lt_succ len⟩ from rfl]
          exact hp0
        · dsimp only
          have hnot : ¬ len + 1 ≤ len := by omega
          simp only [hnot, ↓reduceDIte]
        by_cases hi : i.val + 1 ≤ len
        · have hi0 : i.val ≤ len := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi, ↓reduceDIte]
          exact hpe ⟨i.val, by omega⟩
        · have hieq : i.val = len := by omega
          have hi0 : i.val ≤ len := by omega
          simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi, ↓reduceDIte]
          have hpeq : p ⟨i.val, by omega⟩ = w := by
            have : (⟨i.val, by omega⟩ : Fin (len + 1)) = ⟨len, Nat.lt_succ_self len⟩ :=
              Fin.ext hieq
            rw [this]; exact hpl
          rw [hpeq]; exact h2

/-- Shorten any walk to a simple (injective) path of length `len' ≤ len` and `len' < n`. -/
theorem walk_to_simple_path {n : Nat} :
    ∀ (len : Nat) (z : Assignment (n * n)) (u v : Fin n) (p : Fin (len + 1) → Fin n),
      p ⟨0, Nat.zero_lt_succ len⟩ = u → p ⟨len, Nat.lt_succ_self len⟩ = v →
      (∀ i : Fin len, z (stEdgeIdx n (p i.castSucc) (p i.succ)) = true) →
      ∃ (len' : Nat) (q : Fin (len' + 1) → Fin n),
        len' ≤ len ∧ len' + 1 ≤ n ∧ Function.Injective q ∧
        q ⟨0, Nat.zero_lt_succ len'⟩ = u ∧ q ⟨len', Nat.lt_succ_self len'⟩ = v ∧
        ∀ i : Fin len', z (stEdgeIdx n (q i.castSucc) (q i.succ)) = true := by
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
      intro z u v p hp0 hpl hpe
      by_cases hinj : Function.Injective p
      · have hcard := Fintype.card_le_of_injective p hinj
        simp only [Fintype.card_fin] at hcard
        exact ⟨len, p, Nat.le_refl _, hcard, hinj, hp0, hpl, hpe⟩
      · have hdup : ∃ a b : Fin (len + 1), a.val < b.val ∧ p a = p b := by
          by_contra hnone
          apply hinj
          intro a b hab
          by_contra hne
          rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact hnone ⟨a, b, hlt, hab⟩
          · exact hnone ⟨b, a, hgt, hab.symm⟩
        obtain ⟨a, b, hab, hpab⟩ := hdup
        let len' := len - (b.val - a.val)
        have hlen'_lt : len' < len := by dsimp only [len']; omega
        let q : Fin (len' + 1) → Fin n := fun j =>
          if hj : j.val ≤ a.val then p ⟨j.val, by omega⟩
          else p ⟨j.val + (b.val - a.val), by omega⟩
        have hq0 : q ⟨0, Nat.zero_lt_succ len'⟩ = u := by
          dsimp only [q]; simp only [Nat.zero_le, ↓reduceDIte]; exact hp0
        have hql : q ⟨len', Nat.lt_succ_self len'⟩ = v := by
          dsimp only [q]
          by_cases hle' : len' ≤ a.val
          · have hbe : b.val = len := by dsimp only [len'] at hle'; omega
            have hae : len' = a.val := by dsimp only [len'] at hle' ⊢; omega
            simp only [hle', ↓reduceDIte]
            have hpa : p ⟨len', by omega⟩ = p a := congrArg p (Fin.ext hae)
            have hpb : p b = p ⟨len, Nat.lt_succ_self len⟩ := congrArg p (Fin.ext hbe)
            rw [hpa, hpab, hpb, hpl]
          · simp only [hle', ↓reduceDIte]
            have hsum : len' + (b.val - a.val) = len := by dsimp only [len']; omega
            have heq : p ⟨len' + (b.val - a.val), by omega⟩ = p ⟨len, Nat.lt_succ_self len⟩ :=
              congrArg p (Fin.ext hsum)
            rw [heq, hpl]
        have hqe : ∀ i : Fin len', z (stEdgeIdx n (q i.castSucc) (q i.succ)) = true := by
          intro i
          dsimp only [q]
          by_cases hi1 : i.val + 1 ≤ a.val
          · have hi0 : i.val ≤ a.val := by omega
            simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
            exact hpe ⟨i.val, by omega⟩
          · by_cases hi0 : i.val ≤ a.val
            · have hia : i.val = a.val := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
              have hpa : p ⟨i.val, by omega⟩ = p b := by
                rw [← hpab]; exact congrArg p (Fin.ext hia)
              have hpb1 : (⟨i.val + 1 + (b.val - a.val), by omega⟩ : Fin (len + 1)) =
                  (⟨b.val, by omega⟩ : Fin len).succ := by
                apply Fin.ext; simp; omega
              rw [hpa, hpb1]
              exact hpe ⟨b.val, by omega⟩
            · simp only [Fin.val_castSucc, Fin.val_succ, hi0, hi1, ↓reduceDIte]
              have heq1 : (⟨i.val + 1 + (b.val - a.val), by omega⟩ : Fin (len + 1)) =
                  (⟨i.val + (b.val - a.val), by omega⟩ : Fin len).succ := by
                apply Fin.ext; simp; omega
              rw [heq1]
              exact hpe ⟨i.val + (b.val - a.val), by omega⟩
        obtain ⟨len'', r, hrlen, hcard, hinj', hr0, hrl, hre⟩ := ih len' hlen'_lt z u v q hq0 hql hqe
        exact ⟨len'', r, Nat.le_trans hrlen (Nat.le_of_lt hlen'_lt), hcard, hinj', hr0, hrl, hre⟩

/-- Transitivity of `MonoBP.reachWithin` over summed step bounds `a + b`. -/
theorem monoBP_reachWithin_trans_volkov {m : Nat} (bp : MonoBP m) (z : Assignment m) :
    ∀ (a b : Nat) (u w v : Fin bp.numStates),
      bp.reachWithin z a u w = true → bp.reachWithin z b w v = true →
      bp.reachWithin z (a + b) u v = true := by
  intro a b
  induction b with
  | zero =>
      intro u w v hu hw
      dsimp only [MonoBP.reachWithin] at hw
      have heq : w = v := of_decide_eq_true hw
      subst heq; simpa using hu
  | succ b ih =>
      intro u w v hu hw
      dsimp only [MonoBP.reachWithin] at hw
      rcases Bool.or_eq_true_iff.mp hw with h1 | h2
      · exact monoBP_reachWithin_step_mono bp z (by omega : a + b ≤ a + (b + 1)) u v (ih u w v hu h1)
      · obtain ⟨mid, _, hpair⟩ := List.any_eq_true.mp h2
        obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hpair
        have hrec := ih u w mid hu h1
        have hstep : bp.reachWithin z ((a + b) + 1) u v = true := by
          dsimp only [MonoBP.reachWithin]
          exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
            ⟨mid, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨hrec, h2⟩⟩))
        simpa [Nat.add_assoc] using hstep

/-- Stabilization of `(stConnBP n hn).reachWithin` at `n` steps via simple paths. -/
theorem stConnBP_stabilizes_at_n_volkov {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n))
    (u v : Fin n) (t : Nat) (_ht : n ≤ t)
    (hreach : (stConnBP n hn).reachWithin z t u v = true) :
    (stConnBP n hn).reachWithin z n u v = true := by
  obtain ⟨len, p, _, hp0, hpl, hpe⟩ := reachWithin_to_walk hn z t u v hreach
  obtain ⟨len', q, _, hcard, _, hq0, hql, hqe⟩ := walk_to_simple_path len z u v p hp0 hpl hpe
  have hr := stConnBP_reachWithin_of_walk hn z len' q hqe
  rw [hq0, hql] at hr
  exact monoBP_reachWithin_step_mono (stConnBP n hn) z (by omega : len' ≤ n) u v hr

/-- Explicit `MonotoneCircuit (n * n)` realizing exact-length `Reach_{n, l}` (`Statement 1`). -/
def reachExactCircuit (n : Nat) (hn : 2 ≤ n) (l : Nat) : MonotoneCircuit (n * n) :=
  let M1 : Fin n → Fin n → MonoWire (n * n) := fun u v => .var (stEdgeIdx n u v)
  let res := buildHalvingPow M1 (fun _ _ => rfl) (fun _ _ => Nat.le_refl 0)
    (Nat.clog 2 l) l (Nat.le_pow_clog (by decide) l)
  res.1.1.toCircuit (res.1.2.1 (stSource n hn) (stSink n hn))

/-- **`Statement 1` (Exact-Length `Reach_{n, l}`):** `reachExactCircuit n hn l` is well-formed,
computes `reachExactFn n hn l`, has depth `≤ Nat.clog 2 l * (Nat.clog 2 n + 1)`, and size
`≤ (Nat.clog 2 l + 1) * (4 * n ^ 3)`. -/
theorem reachExactCircuit_spec (n : Nat) (hn : 2 ≤ n) (l : Nat) :
    (reachExactCircuit n hn l).WellFormed ∧
    (∀ z : Assignment (n * n), (reachExactCircuit n hn l).eval z = reachExactFn n hn l z) ∧
    circuitDepth (reachExactCircuit n hn l) ≤ Nat.clog 2 l * (Nat.clog 2 n + 1) ∧
    (reachExactCircuit n hn l).size ≤ (Nat.clog 2 l + 1) * (4 * n ^ 3) := by
  let M1 : Fin n → Fin n → MonoWire (n * n) := fun u v => .var (stEdgeIdx n u v)
  let res := buildHalvingPow M1 (fun _ _ => rfl) (fun _ _ => Nat.le_refl 0)
    (Nat.clog 2 l) l (Nat.le_pow_clog (by decide) l)
  refine ⟨res.1.1.toCircuit_wellFormed _ (res.2.1 _ _), fun z => ?_, ?_, ?_⟩
  · change (res.1.2.1 (stSource n hn) (stSink n hn)).eval z (evalMonoGates z res.1.1.gates []) =
      reachExactFn n hn l z
    rw [res.2.2.2.2.1 z (stSource n hn) (stSink n hn), ← hasWalkOfLen_eq_matPowBool]
    rfl
  · exact res.2.2.2.2.2.2.1 (stSource n hn) (stSink n hn)
  · exact res.2.2.2.1

/-- Explicit `MonotoneCircuit (n * n)` realizing `≤ l`-step reachability `Reach_{\le l}` and `Reach^p_{n, l}`. -/
def reachLeCircuit (n : Nat) (hn : 2 ≤ n) (l : Nat) : MonotoneCircuit (n * n) :=
  let M1 : Fin n → Fin n → MonoWire (n * n) := fun u v =>
    if u = v then .const true else .var (stEdgeIdx n u v)
  let res := buildHalvingPow M1 (fun u v => by dsimp only [M1]; split <;> rfl)
    (fun u v => by dsimp only [M1]; split <;> exact Nat.le_refl 0)
    (Nat.clog 2 l) l (Nat.le_pow_clog (by decide) l)
  res.1.1.toCircuit (res.1.2.1 (stSource n hn) (stSink n hn))

/-- **`Statement 1` (Promise & `≤ l`-Closure Variant):** `reachLeCircuit n hn l` is well-formed,
computes `reachLeFn n hn l` (and hence `RealizesReachPromise n hn l`), has depth
`≤ Nat.clog 2 l * (Nat.clog 2 n + 1)`, and size `≤ (Nat.clog 2 l + 1) * (4 * n ^ 3)`. -/
theorem reachLeCircuit_spec (n : Nat) (hn : 2 ≤ n) (l : Nat) :
    (reachLeCircuit n hn l).WellFormed ∧
    (∀ z : Assignment (n * n), (reachLeCircuit n hn l).eval z = reachLeFn n hn l z) ∧
    RealizesReachPromise n hn l (reachLeCircuit n hn l).eval ∧
    circuitDepth (reachLeCircuit n hn l) ≤ Nat.clog 2 l * (Nat.clog 2 n + 1) ∧
    (reachLeCircuit n hn l).size ≤ (Nat.clog 2 l + 1) * (4 * n ^ 3) := by
  let M1 : Fin n → Fin n → MonoWire (n * n) := fun u v =>
    if u = v then .const true else .var (stEdgeIdx n u v)
  let res := buildHalvingPow M1 (fun u v => by dsimp only [M1]; split <;> rfl)
    (fun u v => by dsimp only [M1]; split <;> exact Nat.le_refl 0)
    (Nat.clog 2 l) l (Nat.le_pow_clog (by decide) l)
  have heval : ∀ z : Assignment (n * n),
      (reachLeCircuit n hn l).eval z = reachLeFn n hn l z := by
    intro z
    change (res.1.2.1 (stSource n hn) (stSink n hn)).eval z (evalMonoGates z res.1.1.gates []) =
      reachLeFn n hn l z
    rw [res.2.2.2.2.1 z (stSource n hn) (stSink n hn), ← reachWithin_eq_matPowBool hn l z]
    rfl
  refine ⟨res.1.1.toCircuit_wellFormed _ (res.2.1 _ _), heval, ⟨fun z hz => ?_, fun z hno => ?_⟩,
    res.2.2.2.2.2.2.1 (stSource n hn) (stSink n hn), res.2.2.2.1⟩
  · rw [heval z, hz]
  · rw [heval z]
    cases hle : reachLeFn n hn l z with
    | false => rfl
    | true =>
        exfalso
        have hst : stConnFn n hn z = true := by
          dsimp only [stConnFn, MonoBP.eval]
          by_cases hln : l ≤ n
          · exact monoBP_reachWithin_step_mono (stConnBP n hn) z hln _ _ hle
          · exact stConnBP_stabilizes_at_n_volkov hn z
              (stSource n hn) (stSink n hn) l (by omega) hle
        rw [hno] at hst
        cases hst

/-! ## Section 2: Simple Walks, `Reach^p_{n, l}` Stabilization, & `BlockHittingFamily` -/

/-- Any `reachLeFn n hn l z = true` yields an injective simple path of length `1 ≤ l' ≤ l`. -/
theorem reachLeFn_exists_simple_path {n : Nat} (hn : 2 ≤ n) (l : Nat) (z : Assignment (n * n))
    (hz : reachLeFn n hn l z = true) :
    ∃ (l' : Nat) (A : Fin (l' + 1) → Fin n),
      1 ≤ l' ∧ l' ≤ l ∧ Function.Injective A ∧
      A ⟨0, Nat.zero_lt_succ l'⟩ = stSource n hn ∧
      A ⟨l', Nat.lt_succ_self l'⟩ = stSink n hn ∧
      ∀ i : Fin l', z (stEdgeIdx n (A i.castSucc) (A i.succ)) = true := by
  obtain ⟨len, p, hle, hp0, hpl, hpe⟩ :=
    reachWithin_to_walk hn z l (stSource n hn) (stSink n hn) hz
  obtain ⟨l', A, hl'le, _, hAinj, hA0, hAl', hAe⟩ :=
    walk_to_simple_path len z (stSource n hn) (stSink n hn) p hp0 hpl hpe
  have hl'1 : 1 ≤ l' := by
    by_contra h0
    have hl0 : l' = 0 := by omega
    subst hl0
    have hsrc_eq : stSource n hn = stSink n hn := hA0.symm.trans hAl'
    have hv := congrArg Fin.val hsrc_eq
    dsimp only [stSource, stSink] at hv
    omega
  exact ⟨l', A, hl'1, Nat.le_trans hl'le hle, hAinj, hA0, hAl', hAe⟩

/-- `stConnFn n hn z = true` implies `reachLeFn n hn l z = true` whenever `n - 1 ≤ l`. -/
theorem reachLeFn_of_stConnFn {n : Nat} (hn : 2 ≤ n) {l : Nat} (hl : n - 1 ≤ l)
    (z : Assignment (n * n)) (hst : stConnFn n hn z = true) :
    reachLeFn n hn l z = true := by
  obtain ⟨len, p, _, hp0, hpl, hpe⟩ :=
    reachWithin_to_walk hn z n (stSource n hn) (stSink n hn) hst
  obtain ⟨l', A, _, hcard, _, hA0, hAl', hAe⟩ :=
    walk_to_simple_path len z (stSource n hn) (stSink n hn) p hp0 hpl hpe
  have hr := stConnBP_reachWithin_of_walk hn z l' A hAe
  rw [hA0, hAl'] at hr
  exact monoBP_reachWithin_step_mono (stConnBP n hn) z (by omega : l' ≤ l) _ _ hr

/-- Any well-formed `MonotoneCircuit` realizing `Reach^p_{n, l}` with `n - 1 ≤ l` computes
exact directed `s-t` connectivity `stConnFn n hn`. -/
theorem realizesReachPromise_to_computes {n : Nat} (hn : 2 ≤ n) {l : Nat} (hl : n - 1 ≤ l)
    (C : MonotoneCircuit (n * n)) (hWF : C.WellFormed)
    (hprom : RealizesReachPromise n hn l C.eval) :
    ComputesMonoFn C (stConnFn n hn) := by
  refine ⟨hWF, fun z => ?_⟩
  cases hst : stConnFn n hn z with
  | true => exact hprom.1 z (reachLeFn_of_stConnFn hn hl z hst)
  | false => exact hprom.2 z hst

/-- Ordered `(n, m, s, l, d)`-block hitting family over vertex universe `Fin n`:
every `S_i` has cardinality `≤ s`, and any subfamily `A ⊆ Fin m` of size `|A| ≥ m * d / l`
covers at least `n - d + 1` vertices (`n + 1 ≤ (A.biUnion sets).card + d`). -/
structure BlockHittingFamily (n m s l d : Nat) where
  -- Indexed collection `(S_0, ..., S_{m-1})` of vertex subsets inside `Fin n`.
  sets : Fin m → Finset (Fin n)
  -- Upper bound `|S_i| ≤ s` on each block cardinality.
  card_le : ∀ i : Fin m, (sets i).card ≤ s
  -- Hitting property: any index subset `A` with `|A| ≥ m * d / l` covers `≥ n - d + 1` vertices.
  hit_large : ∀ A : Finset (Fin m), m * d ≤ l * A.card →
    n + 1 ≤ (A.biUnion sets).card + d

/-- Total universe cardinality bound `|⋃_{i=0}^{m-1} S_i| ≤ n`. -/
theorem BlockHittingFamily.union_card_le {n m s l d : Nat} (M : BlockHittingFamily n m s l d) :
    ((Finset.univ : Finset (Fin m)).biUnion M.sets).card ≤ n := by
  calc ((Finset.univ : Finset (Fin m)).biUnion M.sets).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = n := Fintype.card_fin n

/-- Padding every block `S_i` with source `0` and sink `n - 1` produces an
`(n, m, s + 2, l, d)`-family. -/
def BlockHittingFamily.addEndpoints {n m s l d : Nat} (hn : 2 ≤ n)
    (M : BlockHittingFamily n m s l d) :
    BlockHittingFamily n m (s + 2) l d where
  sets i := insert (stSource n hn) (insert (stSink n hn) (M.sets i))
  card_le i := by
    have h1 : (insert (stSource n hn) (insert (stSink n hn) (M.sets i))).card ≤
        (insert (stSink n hn) (M.sets i)).card + 1 := Finset.card_insert_le _ _
    have h2 : (insert (stSink n hn) (M.sets i)).card ≤ (M.sets i).card + 1 :=
      Finset.card_insert_le _ _
    have h3 := M.card_le i
    omega
  hit_large A hA := by
    have hsub : A.biUnion M.sets ⊆
        A.biUnion (fun i => insert (stSource n hn) (insert (stSink n hn) (M.sets i))) := by
      intro x hx
      obtain ⟨i, hiA, hxi⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨i, hiA, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxi)⟩
    have hcard := Finset.card_le_card hsub
    have hhit := M.hit_large A hA
    omega

/-! ## Section 3: `Statement 2` (`d ≤ l` Guard & Small-`l` Counterexample) and `Statement 3` -/

/-- **`Statement 2` (Volkov08):** For any `(n, m, s, l, d)`-family `M` (`0 < m`, `1 ≤ d`, `d ≤ l`)
and any simple path `A : Fin (l' + 1) → Fin n` (`1 ≤ l' ≤ l`), some block `M.sets idx` hits
checkpoints `0 = i_0 < i_1 < ... < i_k = l'` with `k ≤ l / d` and steps `i_{j+1} - i_j ≤ 2 * d`. -/
theorem blockHittingFamily_statement2 {n m s l d : Nat} (M : BlockHittingFamily n m s l d)
    (hm : 0 < m) (hd : 1 ≤ d) (hdl : d ≤ l)
    {l' : Nat} (hl'1 : 1 ≤ l') (hl' : l' ≤ l)
    (A : Fin (l' + 1) → Fin n) (hA : Function.Injective A) :
    ∃ (idx : Fin m) (k : Nat) (seq : Fin (k + 1) → Fin (l' + 1)),
      1 ≤ k ∧ k ≤ l / d ∧
      (seq ⟨0, Nat.zero_lt_succ k⟩).val = 0 ∧
      (seq ⟨k, Nat.lt_succ_self k⟩).val = l' ∧
      (∀ j : Fin k, (seq j.castSucc).val < (seq j.succ).val ∧
        (seq j.succ).val - (seq j.castSucc).val ≤ 2 * d) ∧
      (∀ j : Nat, 1 ≤ j → (hj : j < k) → A (seq ⟨j, by omega⟩) ∈ M.sets idx) := by
  by_cases hsmall : l' ≤ 2 * d
  · have hkd : 1 ≤ l / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    let seq : Fin 2 → Fin (l' + 1) := fun j =>
      if j.val = 0 then ⟨0, Nat.zero_lt_succ l'⟩ else ⟨l', Nat.lt_succ_self l'⟩
    refine ⟨⟨0, hm⟩, 1, seq, le_rfl, hkd, rfl, rfl, fun j => ?_, fun j hj1 hjk => by omega⟩
    fin_cases j
    dsimp only [seq]
    change (0 : Nat) < l' ∧ l' - 0 ≤ 2 * d
    omega
  · have hbig : 2 * d + 1 ≤ l' := by omega
    let k := l' / d
    have hk2 : 2 ≤ k := (Nat.le_div_iff_mul_le hd).mpr (by omega)
    have hkl : k ≤ l / d := Nat.div_le_div_right hl'
    let B : Fin (k - 1) → Finset (Fin n) := fun j =>
      (Finset.univ : Finset (Fin d)).image fun t =>
        A ⟨(j.val + 1) * d + t.val, by
          have hkdl : k * d ≤ l' := Nat.div_mul_le_self l' d
          have hjt : (j.val + 1) * d + t.val < k * d := by
            have h1 : j.val + 1 ≤ k - 1 := by omega
            have h2 : (j.val + 1) * d ≤ (k - 1) * d := Nat.mul_le_mul_right d h1
            have h3 : (k - 1) * d + d = k * d := by
              rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (by nlinarith)
            omega
          omega⟩
    have hB_card : ∀ j : Fin (k - 1), (B j).card = d := by
      intro j
      dsimp only [B]
      rw [Finset.card_image_of_injective]
      · exact Fintype.card_fin d
      · intro t₁ t₂ ht
        have hinj := hA ht
        have hv : (j.val + 1) * d + t₁.val = (j.val + 1) * d + t₂.val := by
          simpa only [Fin.mk.injEq] using congrArg Fin.val hinj
        exact Fin.ext (by omega)
    have hex_hit : ∃ idx : Fin m, ∀ j : Fin (k - 1), (M.sets idx ∩ B j).Nonempty := by
      by_contra hnone
      have hbad : ∀ idx : Fin m, ∃ j : Fin (k - 1), Disjoint (M.sets idx) (B j) := by
        intro idx
        by_contra hnodisj
        apply hnone
        refine ⟨idx, fun j => ?_⟩
        by_contra he
        apply hnodisj
        refine ⟨j, Finset.disjoint_left.mpr fun x hxM hxB => he ⟨x, Finset.mem_inter.mpr ⟨hxM, hxB⟩⟩⟩
      let F : Fin (k - 1) → Finset (Fin m) := fun j =>
        (Finset.univ : Finset (Fin m)).filter fun idx => Disjoint (M.sets idx) (B j)
      have hcov : (Finset.univ : Finset (Fin m)) ⊆ (Finset.univ : Finset (Fin (k - 1))).biUnion F := by
        intro idx _
        obtain ⟨j, hj⟩ := hbad idx
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      have hsum : m ≤ ∑ j : Fin (k - 1), (F j).card := by
        calc m = (Finset.univ : Finset (Fin m)).card := (Fintype.card_fin m).symm
          _ ≤ ((Finset.univ : Finset (Fin (k - 1))).biUnion F).card := Finset.card_le_card hcov
          _ ≤ ∑ j : Fin (k - 1), (F j).card := Finset.card_biUnion_le
      have hex_j : ∃ j : Fin (k - 1), m ≤ (k - 1) * (F j).card := by
        by_contra hlt
        have hlt_all : ∀ j : Fin (k - 1), (F j).card * (k - 1) < m := by
          intro j
          by_contra hge
          apply hlt
          exact ⟨j, by rw [Nat.mul_comm]; omega⟩
        have hsum_lt : (∑ j : Fin (k - 1), (F j).card) * (k - 1) < (k - 1) * m := by
          rw [Finset.sum_mul]
          have hkpos : 0 < k - 1 := by omega
          have hne : (Finset.univ : Finset (Fin (k - 1))).Nonempty :=
            ⟨⟨0, hkpos⟩, Finset.mem_univ _⟩
          calc ∑ j : Fin (k - 1), (F j).card * (k - 1)
              < ∑ _j : Fin (k - 1), m := Finset.sum_lt_sum_of_nonempty hne (fun j _ => hlt_all j)
            _ = (k - 1) * m := by simp [Fintype.card_fin]
        nlinarith
      obtain ⟨j, hFj⟩ := hex_j
      have hmul_le : m * d ≤ l * (F j).card := by
        have hkdl : (k - 1) * d ≤ l := by
          have hkdl' : k * d ≤ l' := Nat.div_mul_le_self l' d
          have hle : (k - 1) * d ≤ k * d := Nat.mul_le_mul_right d (Nat.sub_le k 1)
          omega
        calc m * d ≤ ((k - 1) * (F j).card) * d := Nat.mul_le_mul_right d hFj
          _ = ((k - 1) * d) * (F j).card := by ring
          _ ≤ l * (F j).card := Nat.mul_le_mul_right _ hkdl
      have hhit := M.hit_large (F j) hmul_le
      have hdisj : Disjoint ((F j).biUnion M.sets) (B j) := by
        rw [Finset.disjoint_left]
        intro x hxU hxB
        obtain ⟨idx, hidxF, hxM⟩ := Finset.mem_biUnion.mp hxU
        have hdj := (Finset.mem_filter.mp hidxF).2
        exact Finset.disjoint_left.mp hdj hxM hxB
      have hcard_un : ((F j).biUnion M.sets).card + (B j).card ≤ n := by
        rw [← Finset.card_union_of_disjoint hdisj]
        calc (((F j).biUnion M.sets) ∪ B j).card
            ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = n := Fintype.card_fin n
      rw [hB_card j] at hcard_un
      omega
    obtain ⟨idx, hidx⟩ := hex_hit
    have hpick : ∀ j : Fin (k - 1),
        ∃ pos : Fin (l' + 1),
          (j.val + 1) * d ≤ pos.val ∧ pos.val < (j.val + 2) * d ∧ A pos ∈ M.sets idx := by
      intro j
      obtain ⟨x, hx⟩ := hidx j
      obtain ⟨hxM, hxB⟩ := Finset.mem_inter.mp hx
      dsimp only [B] at hxB
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hxB
      refine ⟨⟨(j.val + 1) * d + t.val, ?_⟩, Nat.le_add_right _ _, ?_, hxM⟩
      · have hkdl : k * d ≤ l' := Nat.div_mul_le_self l' d
        have h1 : j.val + 1 ≤ k - 1 := by omega
        have h2 : (j.val + 1) * d ≤ (k - 1) * d := Nat.mul_le_mul_right d h1
        have h3 : (k - 1) * d + d = k * d := by
          rw [Nat.sub_mul, Nat.one_mul]; exact Nat.sub_add_cancel (by nlinarith)
        omega
      · simp only [Nat.add_mul, Nat.one_mul]; omega
    let fpick : Fin (k - 1) → Fin (l' + 1) := fun j => Classical.choose (hpick j)
    have hfspec : ∀ j : Fin (k - 1),
        (j.val + 1) * d ≤ (fpick j).val ∧ (fpick j).val < (j.val + 2) * d ∧
        A (fpick j) ∈ M.sets idx := fun j => Classical.choose_spec (hpick j)
    let seq : Fin (k + 1) → Fin (l' + 1) := fun r =>
      if hr0 : r.val = 0 then ⟨0, Nat.zero_lt_succ l'⟩
      else if hrk : r.val = k then ⟨l', Nat.lt_succ_self l'⟩
      else fpick ⟨r.val - 1, by omega⟩
    refine ⟨idx, k, seq, by omega, hkl, ?_, ?_, ?_, ?_⟩
    · dsimp only [seq]; simp
    · dsimp only [seq]; simp [show k ≠ 0 by omega]
    · intro j
      have hkdl : k * d ≤ l' := Nat.div_mul_le_self l' d
      have hklt : l' < (k + 1) * d := by
        dsimp only [k]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (l' / d) d]
        have := Nat.div_add_mod l' d
        have := Nat.mod_lt l' hd
        omega
      dsimp only [seq]
      by_cases hj0 : j.val = 0
      · have hs0 : (j.castSucc : Fin (k + 1)).val = 0 := hj0
        have hs1 : (j.succ : Fin (k + 1)).val ≠ 0 := by
          have : (j.succ : Fin (k + 1)).val = j.val + 1 := rfl; omega
        have hnk : (j.succ : Fin (k + 1)).val ≠ k := by
          have : (j.succ : Fin (k + 1)).val = j.val + 1 := rfl; omega
        simp only [hs0, ↓reduceDIte, hs1, hnk]
        have hf0 := hfspec ⟨0, by omega⟩
        have hsc0 : (⟨(j.succ : Fin (k + 1)).val - 1, by omega⟩ : Fin (k - 1)) =
            ⟨0, by omega⟩ := Fin.ext (by simp [hj0])
        rw [hsc0]
        have hf_lo : d ≤ (fpick ⟨0, by omega⟩).val := by simpa using hf0.1
        have hf_hi : (fpick ⟨0, by omega⟩).val < 2 * d := by simpa using hf0.2.1
        omega
      · by_cases hjk : j.val + 1 = k
        · have hj_ne0 : (j.castSucc : Fin (k + 1)).val ≠ 0 := hj0
          have hj_nek : (j.castSucc : Fin (k + 1)).val ≠ k := by
            have : (j.castSucc : Fin (k + 1)).val = j.val := rfl; omega
          have hs_k : (j.succ : Fin (k + 1)).val = k := hjk
          have hk_ne0 : k ≠ 0 := by omega
          simp only [hj_ne0, ↓reduceDIte, hj_nek, hs_k, hk_ne0]
          have hf := hfspec ⟨j.val - 1, by omega⟩
          have hsub : (j.val - 1 + 1) * d = j.val * d := by
            rw [show j.val - 1 + 1 = j.val by omega]
          have hjm : j.val * d = (k - 1) * d := by rw [show j.val = k - 1 by omega]
          have hgap : (k - 1) * d + 2 * d = (k + 1) * d := by
            rw [Nat.sub_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]
            have : d ≤ k * d := Nat.le_mul_of_pos_left d (by omega)
            omega
          have hidx_cs : (⟨(j.castSucc : Fin (k + 1)).val - 1, by omega⟩ : Fin (k - 1)) =
              ⟨j.val - 1, by omega⟩ := Fin.ext rfl
          rw [hidx_cs]
          have hf_lo : (k - 1) * d ≤ (fpick ⟨j.val - 1, by omega⟩).val := by
            rw [← hjm, ← hsub]; exact hf.1
          have hf_hi : (fpick ⟨j.val - 1, by omega⟩).val < k * d := by
            simpa only [show j.val - 1 + 2 = k by omega] using hf.2.1
          omega
        · have hj_ne0 : (j.castSucc : Fin (k + 1)).val ≠ 0 := hj0
          have hj_nek : (j.castSucc : Fin (k + 1)).val ≠ k := by
            have : (j.castSucc : Fin (k + 1)).val = j.val := rfl; omega
          have hs_ne0 : (j.succ : Fin (k + 1)).val ≠ 0 := by
            have : (j.succ : Fin (k + 1)).val = j.val + 1 := rfl; omega
          have hs_nek : (j.succ : Fin (k + 1)).val ≠ k := hjk
          simp only [hj_ne0, ↓reduceDIte, hj_nek, hs_ne0, hs_nek]
          have hidx_cs : (⟨(j.castSucc : Fin (k + 1)).val - 1, by omega⟩ : Fin (k - 1)) =
              ⟨j.val - 1, by omega⟩ := Fin.ext rfl
          have hidx_sc : (⟨(j.succ : Fin (k + 1)).val - 1, by omega⟩ : Fin (k - 1)) =
              ⟨j.val, by omega⟩ := Fin.ext (by simp)
          rw [hidx_cs, hidx_sc]
          have hf1 := hfspec ⟨j.val - 1, by omega⟩
          have hf2 := hfspec ⟨j.val, by omega⟩
          have hf1_hi : (fpick ⟨j.val - 1, by omega⟩).val < (j.val + 1) * d := by
            simpa only [show j.val - 1 + 2 = j.val + 1 by omega] using hf1.2.1
          have hf1_lo : j.val * d ≤ (fpick ⟨j.val - 1, by omega⟩).val := by
            simpa only [show j.val - 1 + 1 = j.val by omega] using hf1.1
          have hf2_lo : (j.val + 1) * d ≤ (fpick ⟨j.val, by omega⟩).val := hf2.1
          have hf2_hi : (fpick ⟨j.val, by omega⟩).val < (j.val + 2) * d := hf2.2.1
          have h2d : (j.val + 2) * d - j.val * d = 2 * d := by
            rw [Nat.add_mul]; omega
          omega
    · intro j hj1 hjk
      dsimp only [seq]
      have hj0 : j ≠ 0 := by omega
      have hjnk : j ≠ k := by omega
      simp only [hj0, ↓reduceDIte, hjnk]
      exact (hfspec ⟨j - 1, by omega⟩).2.2

/-- Negative control for `Statement 2`: when `d > l` (`l = 2, d = 3, l' = 2`), `l / d = 0` so no
positive-step partition `1 ≤ k ≤ l / d` can exist despite a valid `(4, 1, 4, 2, 3)`-family. -/
theorem statement2_negctrl_d_gt_l :
    ∃ M : BlockHittingFamily 4 1 4 2 3,
      ¬ ∃ (idx : Fin 1) (k : Nat) (seq : Fin (k + 1) → Fin 4),
        1 ≤ k ∧ k ≤ 2 / 3 ∧
        (seq ⟨0, Nat.zero_lt_succ k⟩).val = 0 ∧
        (seq ⟨k, Nat.lt_succ_self k⟩).val = 3 ∧
        (∀ j : Fin k, (seq j.castSucc).val < (seq j.succ).val ∧
          (seq j.succ).val - (seq j.castSucc).val ≤ 2 * 3) ∧
        (∀ j : Nat, 1 ≤ j → j < k → (hj4 : j < 4) → (⟨j, hj4⟩ : Fin 4) ∈ M.sets idx) := by
  refine ⟨⟨fun _ => Finset.univ, fun _ => by simp [Fintype.card_fin], fun A hA => by
    have hcard : A.card ≤ 1 := by simpa using Finset.card_le_univ A
    have : 1 * 3 ≤ 2 * A.card := hA
    omega⟩, ?_⟩
  rintro ⟨_, k, _, hk1, hkd, _⟩
  have : 2 / 3 = 0 := by decide
  omega

/-- Induced graph edge assignment on `Fin (s + 2)` from a partial injection `emb : Fin (s + 2) → Option (Fin n)`
and base edge assignment `base : Fin n → Fin n → Bool` (padding unmapped slots with `false`). -/
def inducedSubgraphAssign (n s : Nat) (emb : Fin (s + 2) → Option (Fin n))
    (base : Fin n → Fin n → Bool) : Assignment ((s + 2) * (s + 2)) :=
  fun e =>
    let u := stEdgeSrc (by omega : 0 < s + 2) e
    let v := stEdgeDst (by omega : 0 < s + 2) e
    match emb u, emb v with
    | some u', some v' => base u' v'
    | _, _ => false

/-- Translate a `MonoWire (m)` into `MonoWire N` via gate-index offset and variable wire lookup. -/
def translateMonoWire {m N : Nat} (offset : Nat) (varMap : Fin m → MonoWire N) :
    MonoWire m → MonoWire N
  | .const b => .const b
  | .var v => varMap v
  | .gate idx => .gate (offset + idx)

/-- Translate a `MonoGate (m)` into `MonoGate N`. -/
def translateMonoGate {m N : Nat} (offset : Nat) (varMap : Fin m → MonoWire N) :
    MonoGate m → MonoGate N
  | .and l r => .and (translateMonoWire offset varMap l) (translateMonoWire offset varMap r)
  | .or l r => .or (translateMonoWire offset varMap l) (translateMonoWire offset varMap r)

/-- Validity of `translateMonoWire` at shifted bound `offset + bound`. -/
theorem translateMonoWire_valid {m N : Nat} (offset bound : Nat)
    (varMap : Fin m → MonoWire N) (hvar : ∀ v, (varMap v).valid offset = true) :
    ∀ {w : MonoWire m}, w.valid bound = true →
      (translateMonoWire offset varMap w).valid (offset + bound) = true
  | .const _, _ => rfl
  | .var v, _ => MonoWire.valid_mono (Nat.le_add_right offset bound) (hvar v)
  | .gate idx, hw => by
      have hidx : idx < bound := of_decide_eq_true hw
      simp only [translateMonoWire, MonoWire.valid, decide_eq_true_eq]
      omega

/-- Evaluation of `translateMonoWire` at shifted offset inside an extended gate evaluation list. -/
theorem translateMonoWire_eval {m N : Nat} (offset : Nat) (varMap : Fin m → MonoWire N)
    (b0 b : MonoBuilder N) (z : Assignment N)
    (hvar_val : ∀ v, (varMap v).valid b0.gates.length = true)
    (hpre : ∀ (w : MonoWire N), w.valid b0.gates.length = true →
      w.eval z (evalMonoGates z b.gates []) = w.eval z (evalMonoGates z b0.gates []))
    (gs_m : List Bool)
    (hmatch : ∀ (j : Nat), j < gs_m.length →
      (evalMonoGates z b.gates []).getD (offset + j) false = gs_m.getD j false) :
    ∀ {w : MonoWire m}, w.valid gs_m.length = true →
      (translateMonoWire offset varMap w).eval z (evalMonoGates z b.gates []) =
        w.eval (fun v => (varMap v).eval z (evalMonoGates z b0.gates [])) gs_m
  | .const _, _ => rfl
  | .var v, _ => by
      dsimp only [translateMonoWire, MonoWire.eval]
      exact hpre (varMap v) (hvar_val v)
  | .gate j, hw => by
      have hj : j < gs_m.length := of_decide_eq_true hw
      dsimp only [translateMonoWire, MonoWire.eval]
      exact hmatch j hj

/-- Depth bound of `translateMonoWire` when every variable wire has depth `≤ D_w`. -/
theorem translateMonoWire_depth {m N : Nat} (offset : Nat) (varMap : Fin m → MonoWire N)
    (b0 b : MonoBuilder N) (D_w : Nat)
    (hvar_val : ∀ v, (varMap v).valid b0.gates.length = true)
    (hvar_dep : ∀ v, wireDepth (evalMonoGateDepths b0.gates []) (varMap v) ≤ D_w)
    (hpre : ∀ (w : MonoWire N), w.valid b0.gates.length = true →
      wireDepth (evalMonoGateDepths b.gates []) w = wireDepth (evalMonoGateDepths b0.gates []) w)
    (ds_m : List Nat)
    (hmatch : ∀ (j : Nat), j < ds_m.length →
      wireDepth (evalMonoGateDepths b.gates []) (@MonoWire.gate N (offset + j)) ≤ D_w + ds_m.getD j 0) :
    ∀ {w : MonoWire m}, w.valid ds_m.length = true →
      wireDepth (evalMonoGateDepths b.gates []) (translateMonoWire offset varMap w) ≤
        D_w + wireDepth ds_m w
  | .const _, _ => by simp [translateMonoWire, wireDepth]
  | .var v, _ => by
      change wireDepth (evalMonoGateDepths b.gates []) (varMap v) ≤ D_w + 0
      rw [hpre (varMap v) (hvar_val v)]
      exact Nat.le_trans (hvar_dep v) (Nat.le_add_right D_w 0)
  | .gate j, hw => by
      have hj : j < ds_m.length := of_decide_eq_true hw
      dsimp only [translateMonoWire, wireDepth]
      exact hmatch j hj

/-- Emit the first `n_emit ≤ gs.length` translated gates of `gs` into `MonoBuilder N`. -/
def emitCircuitPrefixAux {m N : Nat} (offset : Nat) (varMap : Fin m → MonoWire N)
    (b0 : MonoBuilder N) (hoff : b0.gates.length = offset)
    (hvar_val : ∀ v, (varMap v).valid b0.gates.length = true)
    (D_w : Nat) (hvar_dep : ∀ v, wireDepth (evalMonoGateDepths b0.gates []) (varMap v) ≤ D_w)
    (gs : List (MonoGate m))
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) :
    (n_emit : Nat) → n_emit ≤ gs.length →
    { b : MonoBuilder N //
      b.gates.length = offset + n_emit ∧
      (∀ (w : MonoWire N), w.valid b0.gates.length = true →
        (∀ z : Assignment N,
          w.eval z (evalMonoGates z b.gates []) = w.eval z (evalMonoGates z b0.gates [])) ∧
        wireDepth (evalMonoGateDepths b.gates []) w = wireDepth (evalMonoGateDepths b0.gates []) w) ∧
      (∀ (z : Assignment N) (j : Nat), j < n_emit →
        (evalMonoGates z b.gates []).getD (offset + j) false =
          (evalMonoGates (fun v => (varMap v).eval z (evalMonoGates z b0.gates []))
            (gs.take n_emit) []).getD j false) ∧
      (∀ (j : Nat), j < n_emit →
        wireDepth (evalMonoGateDepths b.gates []) (@MonoWire.gate N (offset + j)) ≤
          D_w + (evalMonoGateDepths (gs.take n_emit) []).getD j 0) }
  | 0, _ =>
      ⟨b0, by omega, fun _ _ => ⟨fun _ => rfl, rfl⟩,
        fun _ _ hj => False.elim (Nat.not_lt_zero _ hj),
        fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | n_emit + 1, hn => by
      obtain ⟨b_prev, hlen_prev, hpres_prev, hev_prev, hdep_prev⟩ :=
        emitCircuitPrefixAux offset varMap b0 hoff hvar_val D_w hvar_dep gs hgs n_emit (by omega)
      have hn_lt : n_emit < gs.length := by omega
      let g_orig := gs[n_emit]
      let g_new := translateMonoGate offset varMap g_orig
      have hg_orig_val : g_orig.valid n_emit = true := hgs n_emit hn_lt
      have hg_new_val : g_new.valid b_prev.gates.length = true := by
        rw [hlen_prev]
        have hvar_off : ∀ v, (varMap v).valid offset = true := fun v => hoff ▸ hvar_val v
        cases hg : g_orig with
        | and l r =>
            have hval := hg_orig_val
            rw [hg] at hval
            obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hval
            dsimp only [g_new]; rw [hg]
            exact Bool.and_eq_true_iff.mpr
              ⟨translateMonoWire_valid offset n_emit varMap hvar_off hl,
               translateMonoWire_valid offset n_emit varMap hvar_off hr⟩
        | or l r =>
            have hval := hg_orig_val
            rw [hg] at hval
            obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hval
            dsimp only [g_new]; rw [hg]
            exact Bool.and_eq_true_iff.mpr
              ⟨translateMonoWire_valid offset n_emit varMap hvar_off hl,
               translateMonoWire_valid offset n_emit varMap hvar_off hr⟩
      let e := b_prev.emit g_new hg_new_val
      have he := b_prev.emit_spec g_new hg_new_val
      have hlen_b0_prev : b0.gates.length ≤ b_prev.gates.length := by omega
      have htake_succ : gs.take (n_emit + 1) = gs.take n_emit ++ [g_orig] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hn_lt]; rfl
      have htake_len : (gs.take n_emit).length = n_emit := List.length_take_of_le (by omega)
      refine ⟨e.1, by rw [he.1, hlen_prev]; omega, fun w hwb0 => ?_, fun z j hj => ?_, fun j hj => ?_⟩
      · have hw_prev : w.valid b_prev.gates.length = true := MonoWire.valid_mono hlen_b0_prev hwb0
        exact ⟨fun z => (he.2.2.1 z w hw_prev).trans ((hpres_prev w hwb0).1 z),
          (he.2.2.2.1 w hw_prev).trans (hpres_prev w hwb0).2⟩
      · let z' := fun v => (varMap v).eval z (evalMonoGates z b0.gates [])
        have heval_len : (evalMonoGates z' (gs.take n_emit) []).length = n_emit := by
          rw [evalMonoGates_length, List.length_nil, Nat.zero_add, htake_len]
        have hev_gs : ∀ j' < n_emit,
            (evalMonoGates z' (gs.take (n_emit + 1)) []).getD j' false =
              (evalMonoGates z' (gs.take n_emit) []).getD j' false := by
          intro j' hj'
          rw [htake_succ]
          have hw' : (MonoWire.gate j' : MonoWire m).valid (gs.take n_emit).length = true := by
            rw [htake_len]; exact decide_eq_true hj'
          exact MonoWire.eval_append z' (gs.take n_emit) [g_orig] hw'
        by_cases hj_lt : j < n_emit
        · rw [hev_gs j hj_lt]
          have hw_prev : (MonoWire.gate (offset + j) : MonoWire N).valid b_prev.gates.length = true := by
            rw [hlen_prev]; exact decide_eq_true (by omega)
          have h1 := he.2.2.1 z (.gate (offset + j)) hw_prev
          dsimp only [MonoWire.eval] at h1
          rw [h1]
          exact hev_prev z j hj_lt
        · have hj_eq : j = n_emit := by omega
          subst j
          have he_gate : e.2 = .gate (offset + n_emit) := by
            dsimp only [e, MonoBuilder.emit]; rw [hlen_prev]
          have h5 : (evalMonoGates z e.1.gates []).getD (offset + n_emit) false =
              g_new.eval z (evalMonoGates z b_prev.gates []) := by
            have hval := he.2.2.2.2.1 z
            rw [he_gate] at hval
            exact hval
          have h6 : (evalMonoGates z' (gs.take (n_emit + 1)) []).getD n_emit false =
              g_orig.eval z' (evalMonoGates z' (gs.take n_emit) []) := by
            rw [htake_succ]
            have hsnoc := PNP.BoundedDepthFregeAndInterpolation.evalMonoGates_snoc_getD
              z' (gs.take n_emit) g_orig
            rwa [htake_len] at hsnoc
          rw [h5, h6]
          have hmatch : ∀ k < (evalMonoGates z' (gs.take n_emit) []).length,
              (evalMonoGates z b_prev.gates []).getD (offset + k) false =
                (evalMonoGates z' (gs.take n_emit) []).getD k false := by
            intro k hk; rw [heval_len] at hk; exact hev_prev z k hk
          cases hg : g_orig with
          | and l r =>
              have hval := hg_orig_val; rw [hg] at hval
              obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hval
              have hl' : l.valid (evalMonoGates z' (gs.take n_emit) []).length = true := by
                rw [heval_len]; exact hl
              have hr' : r.valid (evalMonoGates z' (gs.take n_emit) []).length = true := by
                rw [heval_len]; exact hr
              dsimp only [g_new]; rw [hg]
              dsimp only [translateMonoGate, MonoGate.eval]
              rw [translateMonoWire_eval offset varMap b0 b_prev z hvar_val
                    (fun w hw => (hpres_prev w hw).1 z) _ hmatch hl',
                  translateMonoWire_eval offset varMap b0 b_prev z hvar_val
                    (fun w hw => (hpres_prev w hw).1 z) _ hmatch hr']
          | or l r =>
              have hval := hg_orig_val; rw [hg] at hval
              obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hval
              have hl' : l.valid (evalMonoGates z' (gs.take n_emit) []).length = true := by
                rw [heval_len]; exact hl
              have hr' : r.valid (evalMonoGates z' (gs.take n_emit) []).length = true := by
                rw [heval_len]; exact hr
              dsimp only [g_new]; rw [hg]
              dsimp only [translateMonoGate, MonoGate.eval]
              rw [translateMonoWire_eval offset varMap b0 b_prev z hvar_val
                    (fun w hw => (hpres_prev w hw).1 z) _ hmatch hl',
                  translateMonoWire_eval offset varMap b0 b_prev z hvar_val
                    (fun w hw => (hpres_prev w hw).1 z) _ hmatch hr']
      · have hdep_len : (evalMonoGateDepths (gs.take n_emit) []).length = n_emit := by
          rw [evalMonoGateDepths_length, List.length_nil, Nat.zero_add, htake_len]
        have hdep_gs : ∀ j' < n_emit,
            (evalMonoGateDepths (gs.take (n_emit + 1)) []).getD j' 0 =
              (evalMonoGateDepths (gs.take n_emit) []).getD j' 0 := by
          intro j' hj'
          rw [htake_succ]
          have hw' : (MonoWire.gate j' : MonoWire m).valid (gs.take n_emit).length = true := by
            rw [htake_len]; exact decide_eq_true hj'
          exact wireDepth_append (gs.take n_emit) [g_orig] hw'
        by_cases hj_lt : j < n_emit
        · rw [hdep_gs j hj_lt]
          have hw_prev : (MonoWire.gate (offset + j) : MonoWire N).valid b_prev.gates.length = true := by
            rw [hlen_prev]; exact decide_eq_true (by omega)
          have h1 := he.2.2.2.1 (.gate (offset + j)) hw_prev
          rw [h1]
          exact hdep_prev j hj_lt
        · have hj_eq : j = n_emit := by omega
          subst j
          have he_gate : e.2 = .gate (offset + n_emit) := by
            dsimp only [e, MonoBuilder.emit]; rw [hlen_prev]
          have h5 : wireDepth (evalMonoGateDepths e.1.gates []) (@MonoWire.gate N (offset + n_emit)) =
              gateDepth (evalMonoGateDepths b_prev.gates []) g_new := by
            have hval := he.2.2.2.2.2
            rw [he_gate] at hval
            exact hval
          have h6 : (evalMonoGateDepths (gs.take (n_emit + 1)) []).getD n_emit 0 =
              gateDepth (evalMonoGateDepths (gs.take n_emit) []) g_orig := by
            rw [htake_succ]
            have hsnoc := PNP.MonotoneNCHierarchyCore.evalMonoGateDepths_snoc_getD
              (gs.take n_emit) g_orig
            rwa [htake_len] at hsnoc
          rw [h5, h6]
          have hmatch : ∀ k < (evalMonoGateDepths (gs.take n_emit) []).length,
              wireDepth (evalMonoGateDepths b_prev.gates []) (@MonoWire.gate N (offset + k)) ≤
                D_w + (evalMonoGateDepths (gs.take n_emit) []).getD k 0 := by
            intro k hk; rw [hdep_len] at hk; exact hdep_prev k hk
          cases hg : g_orig with
          | and l r =>
              have hval := hg_orig_val; rw [hg] at hval
              obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hval
              have hl' : l.valid (evalMonoGateDepths (gs.take n_emit) []).length = true := by
                rw [hdep_len]; exact hl
              have hr' : r.valid (evalMonoGateDepths (gs.take n_emit) []).length = true := by
                rw [hdep_len]; exact hr
              dsimp only [g_new]; rw [hg]
              dsimp only [translateMonoGate, gateDepth]
              have hdl := translateMonoWire_depth offset varMap b0 b_prev D_w hvar_val hvar_dep
                (fun w hw => (hpres_prev w hw).2) _ hmatch hl'
              have hdr := translateMonoWire_depth offset varMap b0 b_prev D_w hvar_val hvar_dep
                (fun w hw => (hpres_prev w hw).2) _ hmatch hr'
              omega
          | or l r =>
              have hval := hg_orig_val; rw [hg] at hval
              obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp hval
              have hl' : l.valid (evalMonoGateDepths (gs.take n_emit) []).length = true := by
                rw [hdep_len]; exact hl
              have hr' : r.valid (evalMonoGateDepths (gs.take n_emit) []).length = true := by
                rw [hdep_len]; exact hr
              dsimp only [g_new]; rw [hg]
              dsimp only [translateMonoGate, gateDepth]
              have hdl := translateMonoWire_depth offset varMap b0 b_prev D_w hvar_val hvar_dep
                (fun w hw => (hpres_prev w hw).2) _ hmatch hl'
              have hdr := translateMonoWire_depth offset varMap b0 b_prev D_w hvar_val hvar_dep
                (fun w hw => (hpres_prev w hw).2) _ hmatch hr'
              omega

/-- Relocate a well-formed `MonotoneCircuit m` into `MonoBuilder N` over input wires `varMap`. -/
def relocateCircuitInto {m N : Nat} (C' : MonotoneCircuit m) (hWF' : C'.WellFormed)
    (varMap : Fin m → MonoWire N) (b0 : MonoBuilder N)
    (hvar_val : ∀ v, (varMap v).valid b0.gates.length = true)
    (D_w : Nat) (hvar_dep : ∀ v, wireDepth (evalMonoGateDepths b0.gates []) (varMap v) ≤ D_w) :
    { p : MonoBuilder N × MonoWire N //
      p.2.valid p.1.gates.length = true ∧
      b0.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length = b0.gates.length + C'.gates.length ∧
      (∀ (w : MonoWire N), w.valid b0.gates.length = true →
        (∀ z : Assignment N,
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b0.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b0.gates []) w) ∧
      (∀ z : Assignment N,
        p.2.eval z (evalMonoGates z p.1.gates []) =
          C'.eval (fun v => (varMap v).eval z (evalMonoGates z b0.gates []))) ∧
      wireDepth (evalMonoGateDepths p.1.gates []) p.2 ≤ D_w + circuitDepth C' } := by
  let off := b0.gates.length
  obtain ⟨b1, hlen1, hpres1, hev1, hdep1⟩ :=
    emitCircuitPrefixAux off varMap b0 rfl hvar_val D_w hvar_dep C'.gates hWF'.2 C'.gates.length
      (Nat.le_refl _)
  have htake : C'.gates.take C'.gates.length = C'.gates := List.take_length
  let out := translateMonoWire off varMap C'.output
  have hout_val : out.valid b1.gates.length = true := by
    rw [hlen1]
    exact translateMonoWire_valid off C'.gates.length varMap hvar_val hWF'.1
  refine ⟨(b1, out), hout_val, by change b0.gates.length ≤ b1.gates.length; omega,
    by change b1.gates.length = b0.gates.length + C'.gates.length; omega, hpres1, fun z => ?_, ?_⟩
  · let z' := fun v => (varMap v).eval z (evalMonoGates z b0.gates [])
    have hev_len : (evalMonoGates z' C'.gates []).length = C'.gates.length := by
      rw [evalMonoGates_length, List.length_nil, Nat.zero_add]
    have hmatch : ∀ j < (evalMonoGates z' C'.gates []).length,
        (evalMonoGates z b1.gates []).getD (off + j) false =
          (evalMonoGates z' C'.gates []).getD j false := by
      intro j hj; rw [hev_len] at hj
      have h := hev1 z j hj
      rwa [htake] at h
    have hout_len : C'.output.valid (evalMonoGates z' C'.gates []).length = true := by
      rw [hev_len]; exact hWF'.1
    exact translateMonoWire_eval off varMap b0 b1 z hvar_val
      (fun w hw => (hpres1 w hw).1 z) _ hmatch hout_len
  · have hdep_len : (evalMonoGateDepths C'.gates []).length = C'.gates.length := by
      rw [evalMonoGateDepths_length, List.length_nil, Nat.zero_add]
    have hmatch : ∀ j < (evalMonoGateDepths C'.gates []).length,
        wireDepth (evalMonoGateDepths b1.gates []) (@MonoWire.gate N (off + j)) ≤
          D_w + (evalMonoGateDepths C'.gates []).getD j 0 := by
      intro j hj; rw [hdep_len] at hj
      have h := hdep1 j hj
      rwa [htake] at h
    have hout_len : C'.output.valid (evalMonoGateDepths C'.gates []).length = true := by
      rw [hdep_len]; exact hWF'.1
    exact translateMonoWire_depth off varMap b0 b1 D_w hvar_val hvar_dep
      (fun w hw => (hpres1 w hw).2) _ hmatch hout_len

/-- Build the `Fin (s + 2) → Option (Fin n)` vertex embedding for block `S ⊆ Fin n`:
`0 ↦ some 0`, `s + 1 ↦ some (n - 1)`, internal indices `1..s` enumerate `S \ {0, n - 1}`
in ascending order and pad remaining unused slots with `none` (isolated zero vertices). -/
def blockVertexEmb (n s : Nat) (hn : 2 ≤ n) (S : Finset (Fin n)) :
    Fin (s + 2) → Option (Fin n) :=
  let internal := (List.finRange n).filter fun v =>
    decide (v ∈ S) && decide (v ≠ stSource n hn) && decide (v ≠ stSink n hn)
  fun u =>
    if u.val = 0 then some (stSource n hn)
    else if u.val = s + 1 then some (stSink n hn)
    else internal[u.val - 1]?

/-- Surjectivity of `blockVertexEmb`: every `v ∈ S` (plus `0` and `n - 1`) is hit by `blockVertexEmb`. -/
theorem blockVertexEmb_surj {n s : Nat} (hn : 2 ≤ n) {S : Finset (Fin n)} (hS : S.card ≤ s)
    {v : Fin n} (hv : v ∈ insert (stSource n hn) (insert (stSink n hn) S)) :
    ∃ u : Fin (s + 2), blockVertexEmb n s hn S u = some v := by
  by_cases hv0 : v = stSource n hn
  · subst hv0
    refine ⟨⟨0, by omega⟩, by simp [blockVertexEmb]⟩
  · by_cases hv1 : v = stSink n hn
    · subst hv1
      refine ⟨⟨s + 1, by omega⟩, ?_⟩
      simp [blockVertexEmb]
    · have hvS : v ∈ S := by
        rcases Finset.mem_insert.mp hv with h | h
        · exact False.elim (hv0 h)
        · rcases Finset.mem_insert.mp h with h' | h'
          · exact False.elim (hv1 h')
          · exact h'
      let internal := (List.finRange n).filter fun x =>
        decide (x ∈ S) && decide (x ≠ stSource n hn) && decide (x ≠ stSink n hn)
      have hmem : v ∈ internal := List.mem_filter.mpr
        ⟨List.mem_finRange v, by simp [hvS, hv0, hv1]⟩
      have hnd : internal.Nodup := (List.nodup_finRange n).filter _
      have hsub_S : internal.toFinset ⊆ S := by
        intro x hx
        have hx' := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
        exact hx'.1.1
      have hlen_le : internal.length ≤ s := by
        calc internal.length = internal.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ S.card := Finset.card_le_card hsub_S
          _ ≤ s := hS
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem
      refine ⟨⟨j + 1, by omega⟩, ?_⟩
      dsimp only [blockVertexEmb]
      have hj0 : j + 1 ≠ 0 := by omega
      have hjs : j + 1 ≠ s + 1 := by omega
      simp only [hj0, ↓reduceIte, hjs, Nat.add_sub_cancel]
      exact (List.getElem?_eq_getElem hj_lt).trans (congrArg some hj_eq)

/-- Endpoint preservation: `blockVertexEmb` maps `0 ↦ some (stSource n hn)` and
`s + 1 ↦ some (stSink n hn)`. -/
theorem blockVertexEmb_endpoints (n s : Nat) (hn : 2 ≤ n) (S : Finset (Fin n)) :
    blockVertexEmb n s hn S (stSource (s + 2) (by omega)) = some (stSource n hn) ∧
    blockVertexEmb n s hn S (stSink (s + 2) (by omega)) = some (stSink n hn) := by
  refine ⟨by simp [blockVertexEmb, stSource], ?_⟩
  simp only [blockVertexEmb, stSink, show s + 2 - 1 = s + 1 by omega,
    show s + 1 ≠ 0 by omega, ↓reduceIte]

/-- Build relocated clones of `C'` across indices `0..k-1` (`k ≤ m`) inside `MonoBuilder (n * n)`. -/
def buildClonesAux {n m s : Nat} (hn : 2 ≤ n)
    (sets : Fin m → Finset (Fin n))
    (C' : MonotoneCircuit ((s + 2) * (s + 2))) (hWF' : C'.WellFormed)
    (closureWires : Fin n → Fin n → MonoWire (n * n))
    (b0 : MonoBuilder (n * n))
    (hcl_val : ∀ u v, (closureWires u v).valid b0.gates.length = true)
    (D_cl : Nat)
    (hcl_dep : ∀ u v, wireDepth (evalMonoGateDepths b0.gates []) (closureWires u v) ≤ D_cl) :
    (k : Nat) → (hk : k ≤ m) →
    { p : MonoBuilder (n * n) × List (MonoWire (n * n)) //
      p.2.length = k ∧
      (∀ w ∈ p.2, w.valid p.1.gates.length = true) ∧
      b0.gates.length ≤ p.1.gates.length ∧
      p.1.gates.length = b0.gates.length + k * C'.gates.length ∧
      (∀ (w : MonoWire (n * n)), w.valid b0.gates.length = true →
        (∀ z : Assignment (n * n),
          w.eval z (evalMonoGates z p.1.gates []) = w.eval z (evalMonoGates z b0.gates [])) ∧
        wireDepth (evalMonoGateDepths p.1.gates []) w = wireDepth (evalMonoGateDepths b0.gates []) w) ∧
      (∀ z : Assignment (n * n),
        (p.2.any fun w => w.eval z (evalMonoGates z p.1.gates [])) =
          ((List.finRange k).any fun i =>
            let idx : Fin m := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩
            let base : Fin n → Fin n → Bool := fun u v =>
              (closureWires u v).eval z (evalMonoGates z b0.gates [])
            C'.eval (inducedSubgraphAssign n s (blockVertexEmb n s hn (sets idx)) base))) ∧
      ∀ w ∈ p.2, wireDepth (evalMonoGateDepths p.1.gates []) w ≤ D_cl + circuitDepth C' }
  | 0, _ =>
      ⟨(b0, []), rfl, fun _ h => False.elim (List.not_mem_nil h), Nat.le_refl _,
        by change b0.gates.length = b0.gates.length + 0 * C'.gates.length
           rw [Nat.zero_mul, Nat.add_zero],
        fun _ _ => ⟨fun _ => rfl, rfl⟩, fun _ => rfl,
        fun _ h => False.elim (List.not_mem_nil h)⟩
  | k + 1, hk => by
      obtain ⟨⟨bk, outsk⟩, hlen_k, hval_k, hmono_k, hsz_k, hpres_k, hev_k, hdep_k⟩ :=
        buildClonesAux hn sets C' hWF' closureWires b0 hcl_val D_cl hcl_dep k (by omega)
      dsimp only at hlen_k hval_k hmono_k hsz_k hpres_k hev_k hdep_k
      let idx : Fin m := ⟨k, hk⟩
      let varMap : Fin ((s + 2) * (s + 2)) → MonoWire (n * n) := fun e =>
        let u := stEdgeSrc (by omega : 0 < s + 2) e
        let v := stEdgeDst (by omega : 0 < s + 2) e
        match blockVertexEmb n s hn (sets idx) u, blockVertexEmb n s hn (sets idx) v with
        | some u', some v' => closureWires u' v'
        | _, _ => .const false
      have hvar_val : ∀ v, (varMap v).valid bk.gates.length = true := by
        intro v
        dsimp only [varMap]
        cases blockVertexEmb n s hn (sets idx) (stEdgeSrc (by omega : 0 < s + 2) v) with
        | none => rfl
        | some u' =>
            cases blockVertexEmb n s hn (sets idx) (stEdgeDst (by omega : 0 < s + 2) v) with
            | none => rfl
            | some v' => exact MonoWire.valid_mono hmono_k (hcl_val u' v')
      have hvar_dep : ∀ v, wireDepth (evalMonoGateDepths bk.gates []) (varMap v) ≤ D_cl := by
        intro v
        dsimp only [varMap]
        cases blockVertexEmb n s hn (sets idx) (stEdgeSrc (by omega : 0 < s + 2) v) with
        | none => exact Nat.zero_le _
        | some u' =>
            cases blockVertexEmb n s hn (sets idx) (stEdgeDst (by omega : 0 < s + 2) v) with
            | none => exact Nat.zero_le _
            | some v' =>
                rw [(hpres_k (closureWires u' v') (hcl_val u' v')).2]
                exact hcl_dep u' v'
      obtain ⟨⟨bk1, out_k⟩, hout_val, hmono_k1, hsz_k1, hpres_k1, hev_k1, hdep_k1⟩ :=
        relocateCircuitInto C' hWF' varMap bk hvar_val D_cl hvar_dep
      dsimp only at hout_val hmono_k1 hsz_k1 hpres_k1 hev_k1 hdep_k1
      refine ⟨(bk1, outsk ++ [out_k]), by simp [hlen_k], ?_, Nat.le_trans hmono_k hmono_k1, ?_,
        ?_, ?_, ?_⟩
      · intro w hw
        rcases List.mem_append.mp hw with hw' | hw'
        · exact MonoWire.valid_mono hmono_k1 (hval_k w hw')
        · simp only [List.mem_singleton] at hw'; subst hw'; exact hout_val
      · change bk1.gates.length = b0.gates.length + (k + 1) * C'.gates.length
        rw [hsz_k1, hsz_k]
        exact (by ring : b0.gates.length + k * C'.gates.length + C'.gates.length =
          b0.gates.length + (k + 1) * C'.gates.length)
      · intro w hwb0
        have hwbk : w.valid bk.gates.length = true := MonoWire.valid_mono hmono_k hwb0
        exact ⟨fun z => ((hpres_k1 w hwbk).1 z).trans ((hpres_k w hwb0).1 z),
          (hpres_k1 w hwbk).2.trans (hpres_k w hwb0).2⟩
      · intro z
        rw [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        have hpre_any : (outsk.any fun w => w.eval z (evalMonoGates z bk1.gates [])) =
            (outsk.any fun w => w.eval z (evalMonoGates z bk.gates [])) := by
          have hmem : ∀ w ∈ outsk, w.eval z (evalMonoGates z bk1.gates []) =
              w.eval z (evalMonoGates z bk.gates []) := fun w hw =>
            (hpres_k1 w (hval_k w hw)).1 z
          clear * - hmem
          induction outsk with
          | nil => rfl
          | cons a as ih =>
              simp only [List.any_cons, hmem a List.mem_cons_self,
                ih (fun w hw => hmem w (List.mem_cons_of_mem _ hw))]
        rw [hpre_any, hev_k z, hev_k1 z]
        have hvar_eq : (fun e => (varMap e).eval z (evalMonoGates z bk.gates [])) =
            inducedSubgraphAssign n s (blockVertexEmb n s hn (sets idx))
              (fun u v => (closureWires u v).eval z (evalMonoGates z b0.gates [])) := by
          funext e
          dsimp only [varMap, inducedSubgraphAssign]
          cases h1 : blockVertexEmb n s hn (sets idx) (stEdgeSrc (by omega : 0 < s + 2) e) with
          | none => rfl
          | some u' =>
              cases h2 : blockVertexEmb n s hn (sets idx) (stEdgeDst (by omega : 0 < s + 2) e) with
              | none => rfl
              | some v' => exact (hpres_k (closureWires u' v') (hcl_val u' v')).1 z
        rw [hvar_eq]
        have hfr : List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [⟨k, Nat.lt_succ_self k⟩] :=
          @List.finRange_succ_last k
        rw [hfr, List.any_append, List.any_map, List.any_cons, List.any_nil, Bool.or_false]
        rfl
      · intro w hw
        rcases List.mem_append.mp hw with hw' | hw'
        · rw [(hpres_k1 w (hval_k w hw')).2]
          exact hdep_k w hw'
        · simp only [List.mem_singleton] at hw'; subst hw'; exact hdep_k1

/-- Explicit `MonotoneCircuit (n * n)` constructed in `Statement 3` from an `(n, m, s, l, d)`-family `M`
and an inner circuit `C'` on `s + 2` vertices. -/
def volkovStepCircuit {n m s l d : Nat} (hn : 2 ≤ n) (M : BlockHittingFamily n m s l d)
    (C' : MonotoneCircuit ((s + 2) * (s + 2))) (hWF' : C'.WellFormed) :
    MonotoneCircuit (n * n) :=
  let M1 : Fin n → Fin n → MonoWire (n * n) := fun u v =>
    if u = v then .const true else .var (stEdgeIdx n u v)
  let clRes := buildHalvingPow M1 (fun u v => by dsimp only [M1]; split <;> rfl)
    (fun u v => by dsimp only [M1]; split <;> exact Nat.le_refl 0)
    (Nat.clog 2 (2 * d)) (2 * d) (Nat.le_pow_clog (by decide) (2 * d))
  let D_cl := Nat.clog 2 (2 * d) * (Nat.clog 2 n + 1)
  let clonesRes := buildClonesAux hn M.sets C' hWF' clRes.1.2.1 clRes.1.1 clRes.2.1 D_cl
    clRes.2.2.2.2.2.2.1 m (Nat.le_refl m)
  let orRes := balancedOrWire clonesRes.1.1 clonesRes.1.2 clonesRes.2.2.1
  orRes.1.1.toCircuit orRes.1.2

/-- Soundness helper: if `z` has no directed `s-t` path, then `inducedSubgraphAssign` on `2*d`-closure
also has no directed `s-t` path on `Fin (s + 2)`. -/
theorem inducedClosure_no_stPath {n s d2 : Nat} (hn : 2 ≤ n)
    (emb : Fin (s + 2) → Option (Fin n))
    (hemb : emb (stSource (s + 2) (by omega)) = some (stSource n hn) ∧
      emb (stSink (s + 2) (by omega)) = some (stSink n hn))
    (z : Assignment (n * n)) (hno : stConnFn n hn z = false) :
    let base : Fin n → Fin n → Bool := fun u v => (stConnBP n hn).reachWithin z d2 u v
    stConnFn (s + 2) (by omega) (inducedSubgraphAssign n s emb base) = false := by
  intro base
  cases hsub : stConnFn (s + 2) (by omega) (inducedSubgraphAssign n s emb base) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨len, p, _, hp0, hpl, hpe⟩ := reachWithin_to_walk (by omega : 2 ≤ s + 2)
        (inducedSubgraphAssign n s emb base) (s + 2)
        (stSource (s + 2) (by omega)) (stSink (s + 2) (by omega)) hsub
      have hwalk_z : ∀ k : Nat, (hk : k ≤ len) →
          ∃ u' : Fin n, emb (p ⟨k, by omega⟩) = some u' ∧
            (stConnBP n hn).reachWithin z (k * d2) (stSource n hn) u' = true := by
        intro k
        induction k with
        | zero =>
            intro _
            refine ⟨stSource n hn, ?_, ?_⟩
            · have h0 : p ⟨0, by omega⟩ = stSource (s + 2) (by omega) := hp0
              rw [h0, hemb.1]
            · rw [Nat.zero_mul]; simp [MonoBP.reachWithin]; rfl
        | succ k ih =>
            intro hk
            obtain ⟨u', hu'emb, hu'reach⟩ := ih (by omega)
            have hedge := hpe ⟨k, by omega⟩
            dsimp only [inducedSubgraphAssign] at hedge
            simp only [stEdgeSrc_stEdgeIdx, stEdgeDst_stEdgeIdx] at hedge
            have h1 : (⟨k, by omega⟩ : Fin len).castSucc = ⟨k, by omega⟩ := rfl
            have h2 : (⟨k, by omega⟩ : Fin len).succ = ⟨k + 1, by omega⟩ := rfl
            rw [h1, h2, hu'emb] at hedge
            cases hv : emb (p ⟨k + 1, by omega⟩) with
            | none => rw [hv] at hedge; cases hedge
            | some v' =>
                rw [hv] at hedge
                refine ⟨v', rfl, ?_⟩
                have htr := monoBP_reachWithin_trans_volkov (stConnBP n hn) z
                  (k * d2) d2 (stSource n hn) u' v' hu'reach hedge
                rw [Nat.add_mul, Nat.one_mul]
                exact htr
      obtain ⟨t', ht'emb, ht'reach⟩ := hwalk_z len (Nat.le_refl len)
      have hlen_t : p ⟨len, by omega⟩ = stSink (s + 2) (by omega) := hpl
      rw [hlen_t, hemb.2] at ht'emb
      have htsink : t' = stSink n hn := Option.some.inj ht'emb.symm
      subst htsink
      have hst : stConnFn n hn z = true := by
        dsimp only [stConnFn, MonoBP.eval]
        by_cases hle : len * d2 ≤ n
        · exact monoBP_reachWithin_step_mono (stConnBP n hn) z hle _ _ ht'reach
        · exact stConnBP_stabilizes_at_n_volkov hn z
            (stSource n hn) (stSink n hn) (len * d2) (by omega) ht'reach
      rw [hno] at hst
      cases hst

/-- **`Statement 3` (Volkov08):** Given an `(n, m, s, l, d)`-family `M` (`2 ≤ n`, `0 < m`, `1 ≤ d`,
`d ≤ l`) and a well-formed `MonotoneCircuit ((s + 2) * (s + 2))` `C'` realizing `Reach^p_{s+2, l/d}`,
`volkovStepCircuit hn M C' hWF'` is well-formed, realizes `Reach^p_{n, l}`, has depth
`≤ Nat.clog 2 m + Nat.clog 2 (2 * d) * (Nat.clog 2 n + 1) + circuitDepth C'`, and size
`≤ (Nat.clog 2 (2 * d) + 1) * (4 * n ^ 3) + m * C'.size + m`. -/
theorem blockHittingFamily_statement3 {n m s l d : Nat} (hn : 2 ≤ n) (hm : 0 < m)
    (hd : 1 ≤ d) (hdl : d ≤ l) (M : BlockHittingFamily n m s l d)
    (C' : MonotoneCircuit ((s + 2) * (s + 2))) (hWF' : C'.WellFormed)
    (hC' : RealizesReachPromise (s + 2) (by omega) (l / d) C'.eval) :
    let C := volkovStepCircuit hn M C' hWF'
    C.WellFormed ∧
    RealizesReachPromise n hn l C.eval ∧
    circuitDepth C ≤ Nat.clog 2 m + Nat.clog 2 (2 * d) * (Nat.clog 2 n + 1) + circuitDepth C' ∧
    C.size ≤ (Nat.clog 2 (2 * d) + 1) * (4 * n ^ 3) + m * C'.size + m := by
  let M1 : Fin n → Fin n → MonoWire (n * n) := fun u v =>
    if u = v then .const true else .var (stEdgeIdx n u v)
  let clRes := buildHalvingPow M1 (fun u v => by dsimp only [M1]; split <;> rfl)
    (fun u v => by dsimp only [M1]; split <;> exact Nat.le_refl 0)
    (Nat.clog 2 (2 * d)) (2 * d) (Nat.le_pow_clog (by decide) (2 * d))
  let D_cl := Nat.clog 2 (2 * d) * (Nat.clog 2 n + 1)
  let clonesRes := buildClonesAux hn M.sets C' hWF' clRes.1.2.1 clRes.1.1 clRes.2.1 D_cl
    clRes.2.2.2.2.2.2.1 m (Nat.le_refl m)
  let orRes := balancedOrWire clonesRes.1.1 clonesRes.1.2 clonesRes.2.2.1
  have hcl_eval : ∀ z u v,
      (clRes.1.2.1 u v).eval z (evalMonoGates z clRes.1.1.gates []) =
        (stConnBP n hn).reachWithin z (2 * d) u v := by
    intro z u v
    rw [clRes.2.2.2.2.1 z u v, ← reachWithin_eq_matPowBool hn (2 * d) z u v]
  have heval_C : ∀ z,
      (volkovStepCircuit hn M C' hWF').eval z =
        (List.finRange m).any fun idx =>
          C'.eval (inducedSubgraphAssign n s (blockVertexEmb n s hn (M.sets idx))
            (fun u v => (stConnBP n hn).reachWithin z (2 * d) u v)) := by
    intro z
    change orRes.1.2.eval z (evalMonoGates z orRes.1.1.gates []) = _
    rw [orRes.2.2.2.2.2.1 z, clonesRes.2.2.2.2.2.2.1 z]
    apply congrArg (List.any (List.finRange m))
    funext idx
    have heq_base : (fun u v => (clRes.1.2.1 u v).eval z (evalMonoGates z clRes.1.1.gates [])) =
        (fun u v => (stConnBP n hn).reachWithin z (2 * d) u v) := by
      funext u v; exact hcl_eval z u v
    rw [heq_base]
    rfl
  refine ⟨orRes.1.1.toCircuit_wellFormed _ orRes.2.1, ⟨fun z hz => ?_, fun z hno => ?_⟩, ?_, ?_⟩
  · rw [heval_C z]
    obtain ⟨l', A, hl'1, hl', hAinj, hA0, hAl', hAe⟩ := reachLeFn_exists_simple_path hn l z hz
    obtain ⟨idx, k, seq, hk1, hkd, hseq0, hseqk, hstep, hmem⟩ :=
      blockHittingFamily_statement2 M hm hd hdl hl'1 hl' A hAinj
    refine List.any_eq_true.mpr ⟨idx, List.mem_finRange idx, ?_⟩
    apply hC'.1
    have hpts : ∀ j : Fin (k + 1),
        ∃ u : Fin (s + 2), blockVertexEmb n s hn (M.sets idx) u = some (A (seq j)) := by
      intro j
      apply blockVertexEmb_surj hn (M.card_le idx)
      by_cases hj0 : j.val = 0
      · have hj_eq : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj0
        have heq : seq j = ⟨0, Nat.zero_lt_succ l'⟩ := by rw [hj_eq]; exact Fin.ext hseq0
        rw [heq, hA0]
        exact Finset.mem_insert_self _ _
      · by_cases hjk : j.val = k
        · have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
          have heq : seq j = ⟨l', Nat.lt_succ_self l'⟩ := by rw [hj_eq]; exact Fin.ext hseqk
          rw [heq, hAl']
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · have hj1 : 1 ≤ j.val := by omega
          have hjk_lt : j.val < k := by omega
          have hmemj := hmem j.val hj1 hjk_lt
          have hjeq : (⟨j.val, by omega⟩ : Fin (k + 1)) = j := Fin.ext rfl
          rw [hjeq] at hmemj
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmemj)
    let upath : Fin (k + 1) → Fin (s + 2) := fun j =>
      if hj0 : j.val = 0 then stSource (s + 2) (by omega)
      else if hjk : j.val = k then stSink (s + 2) (by omega)
      else Classical.choose (hpts j)
    have hupath_emb : ∀ j : Fin (k + 1),
        blockVertexEmb n s hn (M.sets idx) (upath j) = some (A (seq j)) := by
      intro j
      dsimp only [upath]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceDIte]
        rw [(blockVertexEmb_endpoints n s hn (M.sets idx)).1]
        have hj_eq : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj0
        have heq : seq j = ⟨0, Nat.zero_lt_succ l'⟩ := by rw [hj_eq]; exact Fin.ext hseq0
        rw [heq, hA0]
      · by_cases hjk : j.val = k
        · have hne_k0 : k ≠ 0 := by omega
          simp only [↓reduceDIte, hjk, hne_k0]
          rw [(blockVertexEmb_endpoints n s hn (M.sets idx)).2]
          have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
          have heq : seq j = ⟨l', Nat.lt_succ_self l'⟩ := by rw [hj_eq]; exact Fin.ext hseqk
          rw [heq, hAl']
        · simp only [hj0, ↓reduceDIte, hjk]
          exact Classical.choose_spec (hpts j)
    have hupath_edges : ∀ j : Fin k,
        inducedSubgraphAssign n s (blockVertexEmb n s hn (M.sets idx))
          (fun u v => (stConnBP n hn).reachWithin z (2 * d) u v)
          (stEdgeIdx (s + 2) (upath j.castSucc) (upath j.succ)) = true := by
      intro j
      dsimp only [inducedSubgraphAssign]
      simp only [stEdgeSrc_stEdgeIdx, stEdgeDst_stEdgeIdx]
      rw [hupath_emb j.castSucc, hupath_emb j.succ]
      obtain ⟨hlt, hgap⟩ := hstep j
      let subLen := (seq j.succ).val - (seq j.castSucc).val
      let subWalk : Fin (subLen + 1) → Fin n := fun t =>
        A ⟨(seq j.castSucc).val + t.val, by
          have := (seq j.succ).isLt; omega⟩
      have hsub_edges : ∀ t : Fin subLen,
          z (stEdgeIdx n (subWalk t.castSucc) (subWalk t.succ)) = true := by
        intro t
        have := hAe ⟨(seq j.castSucc).val + t.val, by
          have := (seq j.succ).isLt; omega⟩
        exact this
      have hr := stConnBP_reachWithin_of_walk hn z subLen subWalk hsub_edges
      have hs0 : subWalk ⟨0, Nat.zero_lt_succ subLen⟩ = A (seq j.castSucc) :=
        congrArg A (Fin.ext (Nat.add_zero _))
      have hsl : subWalk ⟨subLen, Nat.lt_succ_self subLen⟩ = A (seq j.succ) := by
        apply congrArg A; apply Fin.ext; dsimp only [subLen]; omega
      rw [hs0, hsl] at hr
      exact monoBP_reachWithin_step_mono (stConnBP n hn) z hgap _ _ hr
    have hr_sub := stConnBP_reachWithin_of_walk (by omega : 2 ≤ s + 2)
      (inducedSubgraphAssign n s (blockVertexEmb n s hn (M.sets idx))
        (fun u v => (stConnBP n hn).reachWithin z (2 * d) u v))
      k upath hupath_edges
    have hu0 : upath ⟨0, Nat.zero_lt_succ k⟩ = stSource (s + 2) (by omega) := by
      simp [upath]
    have huk : upath ⟨k, Nat.lt_succ_self k⟩ = stSink (s + 2) (by omega) := by
      simp [upath, show k ≠ 0 by omega]
    rw [hu0, huk] at hr_sub
    exact monoBP_reachWithin_step_mono (stConnBP (s + 2) (by omega)) _ hkd _ _ hr_sub
  · rw [heval_C z]
    apply List.any_eq_false.mpr
    intro idx _
    rw [hC'.2 _ (inducedClosure_no_stPath hn (blockVertexEmb n s hn (M.sets idx))
      (blockVertexEmb_endpoints n s hn (M.sets idx)) z hno)]
    simp
  · change wireDepth (evalMonoGateDepths orRes.1.1.gates []) orRes.1.2 ≤ _
    have hm_len : clonesRes.1.2.length = m := clonesRes.2.1
    have hlog_eq : Nat.clog 2 clonesRes.1.2.length = Nat.clog 2 m := congrArg (Nat.clog 2) hm_len
    have hdep := orRes.2.2.2.2.2.2 (D_cl + circuitDepth C') clonesRes.2.2.2.2.2.2.2
    have hdep' : wireDepth (evalMonoGateDepths orRes.1.1.gates []) orRes.1.2 ≤
        D_cl + circuitDepth C' + Nat.clog 2 m :=
      Nat.le_trans hdep (Nat.add_le_add_left (le_of_eq hlog_eq) _)
    dsimp only [D_cl] at hdep'
    omega
  · change orRes.1.1.gates.length ≤ _
    have hm_len : clonesRes.1.2.length = m := clonesRes.2.1
    have h1 := orRes.2.2.2.1
    have h2 := clonesRes.2.2.2.2.1
    have h3 := clRes.2.2.2.1
    have h1' : orRes.1.1.gates.length ≤ clonesRes.1.1.gates.length + m :=
      Nat.le_trans h1 (Nat.add_le_add_left (le_of_eq hm_len) _)
    have hszC : C'.size = C'.gates.length := rfl
    have hszM : m * C'.size = m * C'.gates.length := congrArg (m * ·) hszC
    omega

end PNP.Volkov08BlockHittingFamilyCore

