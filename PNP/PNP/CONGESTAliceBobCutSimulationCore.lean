/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GraphOrderingPrincipleCore
import PNP.RW92DisjointnessToMatchingRedCore

/-!
# Synchronous `CONGEST` Model, Alice–Bob Cut Simulation, and Disjointness Lifting

This module formalizes the synchronous `B`-bit `CONGEST` distributed message-passing model on finite
undirected graphs `SimpleGraphSpec n`, proves the bit-exact Alice–Bob `s`-`t` cut-simulation
theorem, and connects cut-bounded distributed protocols directly to the repository's unconditional
randomized and Merlin–Arthur Set-Disjointness lower bounds:

1. **Bit-Streaming Combinators on `DetCommProtocol` (`Section 1`):**
   - Constructive bit-vector transmission combinators `aliceSendBits` and `bobSendBits` on
     `DetCommProtocol X Y α`, with exact `.eval` and `.ccCost` bounds.
   - Boolean negation invariance `hasBPPCost_neg` and zero-padding monotonicity
     `disj_hasMACost_mono` for `HasMACost (disjFn m)`.
2. **Synchronous `B`-Bit `CONGEST` Model (`Section 2`):**
   - `CONGESTMsg B := Fin B → Bool`, `CONGESTProtocol n B State Inp Out`, synchronous round
     execution `runState`, designated-decider output `runDecider`, and all-nodes-accept
     verification output `runAllAccept`.
   - Public-coin randomized (`PubRandCONGESTProtocol`) and distributed Merlin–Arthur
     (`DMACONGESTProtocol`) variants.
3. **Cut-Split Instances & Exact `≤ 2 * r * c * B` Cut-Simulation Theorems (`Section 3`):**
   - `CutSplitInstance X Y n Inp`: any two-party graph family whose `A`-internal edges/inputs
     depend only on `x : X`, whose `B`-internal edges/inputs depend only on `y : Y`, and whose
     crossing edges `E(A, B)` form a fixed cut `cutEdges` of capacity `c = cutEdges.length`.
   - Exact transcript compilation `cutSimTranscript` (`ccCost ≤ 2 * r * c * B`), single-decider
     compilation `cutSimDecider` (`ccCost ≤ 2 * r * c * B` whenever `1 ≤ r`, `1 ≤ c`, `1 ≤ B`,
     and `≤ 2 * r * c * B + 1` unconditionally), and all-nodes-accept compilation `cutSimAllAccept`
     (`ccCost ≤ 2 * r * c * B + 2`).
   - Direct lifts to `HasCCCost`, `HasBPPCost`, and `HasMACost`.
4. **Direct Bridges to Live `RW92` & `GPW` Disjointness Lower Bounds (`Section 4`):**
   - Arbitrary-length Klauck (2003) `MA(DISJ_N) = Ω(√N)` bound `klauck_disj_ma_general` derived
     unconditionally from `GPWQueryToCommClassLiftingCore.disj_ma_lb`.
   - Unconditional `CONGEST` round lower bounds `congest_cut_disj_bpp_lb`,
     `congest_cut_intersect_bpp_lb`, and `congest_cut_disj_ma_lb` transferring `razborov_disj_linear`
     and `disj_ma_lb` across any `c`-edge cut, plus a choice-free `decide` witness on `K₂`.

## References

- Alexander A. Razborov (1992), *On the distributional complexity of disjointness*,
  Theoretical Computer Science 106(2):385–390 (`doi:10.1016/0304-3975(92)90260-M`).
- Hartmut Klauck (2003), *Rectangle size bounds and threshold covers in communication complexity*,
  18th IEEE Annual Conference on Computational Complexity, pp. 118–134
  (`doi:10.1109/CCC.2003.1214415`).
- Atish Das Sarma, Stephan Holzer, Liah Kor, Amos Korman, Danupon Nanongkai, Gopal Pandurangan,
  David Peleg, and Roger Wattenhofer (2011/2012), *Distributed verification and hardness of
  distributed approximation*, STOC 2011 (`doi:10.1145/1993636.1993686`) / SIAM J. Comput.
  41(5):1235–1265 (`doi:10.1137/11085178X`).
-/

namespace PNP.CONGESTAliceBobCutSimulationCore

open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost)
open PNP.CommunicationComplexityClassesCore (PubRandProtocol countFin HasBPPCost HasMACost
  HasN1Cost negFn protMapOut protMapOut_eval protMapOut_ccCost)
open PNP.GPWQueryToCommClassLiftingCore (disjFn intersectFn negFn_disjFn disj_bpp_lb disj_ma_lb
  disj_n1_lb)
open PNP.RW92DisjointnessToMatchingRedCore (padVec disjFn_padVec disjFn_eq_true_iff
  razborov_disj_linear)

/-! ## Section 1: Bit-Streaming Combinators and Two-Party Communication Utilities -/

/-- Alice transmits a single Boolean bit `bit x` and continues with `cont (bit x)`. -/
def aliceSendBit {X Y α : Type} (bit : X → Bool) (cont : Bool → DetCommProtocol X Y α) :
    DetCommProtocol X Y α :=
  .alice bit (cont false) (cont true)

/-- Exact evaluation semantics of `aliceSendBit`. -/
@[simp] theorem aliceSendBit_eval {X Y α : Type} (bit : X → Bool)
    (cont : Bool → DetCommProtocol X Y α) (x : X) (y : Y) :
    (aliceSendBit bit cont).eval x y = (cont (bit x)).eval x y := by
  dsimp only [aliceSendBit, DetCommProtocol.eval]
  cases bit x <;> rfl

/-- Exact communication cost bound for `aliceSendBit`. -/
theorem aliceSendBit_ccCost_le {X Y α : Type} (bit : X → Bool)
    (cont : Bool → DetCommProtocol X Y α) {m : Nat} (h : ∀ b, (cont b).ccCost ≤ m) :
    (aliceSendBit bit cont).ccCost ≤ 1 + m := by
  dsimp only [aliceSendBit, DetCommProtocol.ccCost]
  have h0 := h false
  have h1 := h true
  omega

/-- Bob transmits a single Boolean bit `bit y` and continues with `cont (bit y)`. -/
def bobSendBit {X Y α : Type} (bit : Y → Bool) (cont : Bool → DetCommProtocol X Y α) :
    DetCommProtocol X Y α :=
  .bob bit (cont false) (cont true)

/-- Exact evaluation semantics of `bobSendBit`. -/
@[simp] theorem bobSendBit_eval {X Y α : Type} (bit : Y → Bool)
    (cont : Bool → DetCommProtocol X Y α) (x : X) (y : Y) :
    (bobSendBit bit cont).eval x y = (cont (bit y)).eval x y := by
  dsimp only [bobSendBit, DetCommProtocol.eval]
  cases bit y <;> rfl

/-- Exact communication cost bound for `bobSendBit`. -/
theorem bobSendBit_ccCost_le {X Y α : Type} (bit : Y → Bool)
    (cont : Bool → DetCommProtocol X Y α) {m : Nat} (h : ∀ b, (cont b).ccCost ≤ m) :
    (bobSendBit bit cont).ccCost ≤ 1 + m := by
  dsimp only [bobSendBit, DetCommProtocol.ccCost]
  have h0 := h false
  have h1 := h true
  omega

/-- Alice transmits a `k`-bit vector `bits x : Fin k → Bool` sequentially (index `0` first)
and passes the reconstructed vector to `cont`. -/
def aliceSendBits {X Y α : Type} :
    (k : Nat) → (X → Fin k → Bool) → ((Fin k → Bool) → DetCommProtocol X Y α) →
      DetCommProtocol X Y α
  | 0, _, cont => cont (fun i => Fin.elim0 i)
  | k + 1, bits, cont =>
      .alice (fun x => bits x 0)
        (aliceSendBits k (fun x i => bits x i.succ) (fun v => cont (Fin.cons false v)))
        (aliceSendBits k (fun x i => bits x i.succ) (fun v => cont (Fin.cons true v)))

/-- Exact evaluation semantics of `aliceSendBits`. -/
theorem aliceSendBits_eval {X Y α : Type} :
    ∀ (k : Nat) (bits : X → Fin k → Bool) (cont : (Fin k → Bool) → DetCommProtocol X Y α)
      (x : X) (y : Y),
      (aliceSendBits k bits cont).eval x y = (cont (bits x)).eval x y
  | 0, bits, cont, x, y => by
      dsimp only [aliceSendBits]
      have hfun : (fun i : Fin 0 => Fin.elim0 i) = bits x := by funext i; exact Fin.elim0 i
      rw [hfun]
  | k + 1, bits, cont, x, y => by
      dsimp only [aliceSendBits, DetCommProtocol.eval]
      rcases Bool.eq_false_or_eq_true (bits x 0) with h0 | h0
      · simp only [h0, ↓reduceIte]
        rw [aliceSendBits_eval k]
        have hcons : Fin.cons true (fun i : Fin k => bits x i.succ) = bits x := by
          funext i
          refine Fin.cases ?_ (fun j => rfl) i
          simpa [Fin.cons] using h0.symm
        rw [hcons]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        rw [aliceSendBits_eval k]
        have hcons : Fin.cons false (fun i : Fin k => bits x i.succ) = bits x := by
          funext i
          refine Fin.cases ?_ (fun j => rfl) i
          simpa [Fin.cons] using h0.symm
        rw [hcons]

/-- Communication cost bound for `aliceSendBits`: transmitting `k` bits adds at most `k`. -/
theorem aliceSendBits_ccCost_le {X Y α : Type} :
    ∀ (k : Nat) (bits : X → Fin k → Bool) (cont : (Fin k → Bool) → DetCommProtocol X Y α)
      {m : Nat}, (∀ v, (cont v).ccCost ≤ m) →
      (aliceSendBits k bits cont).ccCost ≤ k + m
  | 0, _, cont, m, h => by simpa [aliceSendBits] using h (fun i => Fin.elim0 i)
  | k + 1, bits, cont, m, h => by
      dsimp only [aliceSendBits, DetCommProtocol.ccCost]
      have hF := aliceSendBits_ccCost_le k (fun x i => bits x i.succ)
        (fun v => cont (Fin.cons false v)) (fun v => h (Fin.cons false v))
      have hT := aliceSendBits_ccCost_le k (fun x i => bits x i.succ)
        (fun v => cont (Fin.cons true v)) (fun v => h (Fin.cons true v))
      omega

/-- Bob transmits a `k`-bit vector `bits y : Fin k → Bool` sequentially (index `0` first)
and passes the reconstructed vector to `cont`. -/
def bobSendBits {X Y α : Type} :
    (k : Nat) → (Y → Fin k → Bool) → ((Fin k → Bool) → DetCommProtocol X Y α) →
      DetCommProtocol X Y α
  | 0, _, cont => cont (fun i => Fin.elim0 i)
  | k + 1, bits, cont =>
      .bob (fun y => bits y 0)
        (bobSendBits k (fun y i => bits y i.succ) (fun v => cont (Fin.cons false v)))
        (bobSendBits k (fun y i => bits y i.succ) (fun v => cont (Fin.cons true v)))

/-- Exact evaluation semantics of `bobSendBits`. -/
theorem bobSendBits_eval {X Y α : Type} :
    ∀ (k : Nat) (bits : Y → Fin k → Bool) (cont : (Fin k → Bool) → DetCommProtocol X Y α)
      (x : X) (y : Y),
      (bobSendBits k bits cont).eval x y = (cont (bits y)).eval x y
  | 0, bits, cont, x, y => by
      dsimp only [bobSendBits]
      have hfun : (fun i : Fin 0 => Fin.elim0 i) = bits y := by funext i; exact Fin.elim0 i
      rw [hfun]
  | k + 1, bits, cont, x, y => by
      dsimp only [bobSendBits, DetCommProtocol.eval]
      rcases Bool.eq_false_or_eq_true (bits y 0) with h0 | h0
      · simp only [h0, ↓reduceIte]
        rw [bobSendBits_eval k]
        have hcons : Fin.cons true (fun i : Fin k => bits y i.succ) = bits y := by
          funext i
          refine Fin.cases ?_ (fun j => rfl) i
          simpa [Fin.cons] using h0.symm
        rw [hcons]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        rw [bobSendBits_eval k]
        have hcons : Fin.cons false (fun i : Fin k => bits y i.succ) = bits y := by
          funext i
          refine Fin.cases ?_ (fun j => rfl) i
          simpa [Fin.cons] using h0.symm
        rw [hcons]

/-- Communication cost bound for `bobSendBits`: transmitting `k` bits adds at most `k`. -/
theorem bobSendBits_ccCost_le {X Y α : Type} :
    ∀ (k : Nat) (bits : Y → Fin k → Bool) (cont : (Fin k → Bool) → DetCommProtocol X Y α)
      {m : Nat}, (∀ v, (cont v).ccCost ≤ m) →
      (bobSendBits k bits cont).ccCost ≤ k + m
  | 0, _, cont, m, h => by simpa [bobSendBits] using h (fun i => Fin.elim0 i)
  | k + 1, bits, cont, m, h => by
      dsimp only [bobSendBits, DetCommProtocol.ccCost]
      have hF := bobSendBits_ccCost_le k (fun y i => bits y i.succ)
        (fun v => cont (Fin.cons false v)) (fun v => h (Fin.cons false v))
      have hT := bobSendBits_ccCost_le k (fun y i => bits y i.succ)
        (fun v => cont (Fin.cons true v)) (fun v => h (Fin.cons true v))
      omega

/-- Flattens a `(c × B)` matrix of bits into a linear `(c * B)`-bit vector. -/
def flattenBitMatrix {c B : Nat} (M : Fin c → Fin B → Bool) : Fin (c * B) → Bool :=
  fun idx =>
    if hB : 0 < B then
      M ⟨idx.val / B, (Nat.div_lt_iff_lt_mul hB).mpr idx.isLt⟩
        ⟨idx.val % B, Nat.mod_lt idx.val hB⟩
    else
      false

/-- Unflattens a linear `(c * B)`-bit vector back into a `(c × B)` bit matrix. -/
def unflattenBitMatrix {c B : Nat} (v : Fin (c * B) → Bool) : Fin c → Fin B → Bool :=
  fun i j =>
    v ⟨i.val * B + j.val, by
      calc i.val * B + j.val < i.val * B + B := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * B := by rw [Nat.succ_mul]
        _ ≤ c * B := Nat.mul_le_mul_right B i.isLt⟩

/-- Left-inverse identity `unflattenBitMatrix (flattenBitMatrix M) = M`. -/
theorem unflatten_flattenBitMatrix {c B : Nat} (M : Fin c → Fin B → Bool) :
    unflattenBitMatrix (flattenBitMatrix M) = M := by
  funext i j
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le j.val) j.isLt
  dsimp only [unflattenBitMatrix, flattenBitMatrix]
  simp only [hB, ↓reduceDIte]
  have hdiv : (i.val * B + j.val) / B = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  have hmod : (i.val * B + j.val) % B = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- Alice transmits `c` messages of `B` bits each (`c * B` bits total). -/
def aliceSendMsgVec {X Y α : Type} (c B : Nat) (msgs : X → Fin c → Fin B → Bool)
    (cont : (Fin c → Fin B → Bool) → DetCommProtocol X Y α) : DetCommProtocol X Y α :=
  aliceSendBits (c * B) (fun x => flattenBitMatrix (msgs x)) (fun v => cont (unflattenBitMatrix v))

/-- Exact evaluation semantics of `aliceSendMsgVec`. -/
theorem aliceSendMsgVec_eval {X Y α : Type} (c B : Nat) (msgs : X → Fin c → Fin B → Bool)
    (cont : (Fin c → Fin B → Bool) → DetCommProtocol X Y α) (x : X) (y : Y) :
    (aliceSendMsgVec c B msgs cont).eval x y = (cont (msgs x)).eval x y := by
  dsimp only [aliceSendMsgVec]
  rw [aliceSendBits_eval, unflatten_flattenBitMatrix]

/-- Communication cost bound for `aliceSendMsgVec` (`c * B` bits plus continuation cost). -/
theorem aliceSendMsgVec_ccCost_le {X Y α : Type} (c B : Nat) (msgs : X → Fin c → Fin B → Bool)
    (cont : (Fin c → Fin B → Bool) → DetCommProtocol X Y α) {m : Nat}
    (h : ∀ M, (cont M).ccCost ≤ m) :
    (aliceSendMsgVec c B msgs cont).ccCost ≤ c * B + m :=
  aliceSendBits_ccCost_le (c * B) _ _ (fun v => h (unflattenBitMatrix v))

/-- Bob transmits `c` messages of `B` bits each (`c * B` bits total). -/
def bobSendMsgVec {X Y α : Type} (c B : Nat) (msgs : Y → Fin c → Fin B → Bool)
    (cont : (Fin c → Fin B → Bool) → DetCommProtocol X Y α) : DetCommProtocol X Y α :=
  bobSendBits (c * B) (fun y => flattenBitMatrix (msgs y)) (fun v => cont (unflattenBitMatrix v))

/-- Exact evaluation semantics of `bobSendMsgVec`. -/
theorem bobSendMsgVec_eval {X Y α : Type} (c B : Nat) (msgs : Y → Fin c → Fin B → Bool)
    (cont : (Fin c → Fin B → Bool) → DetCommProtocol X Y α) (x : X) (y : Y) :
    (bobSendMsgVec c B msgs cont).eval x y = (cont (msgs y)).eval x y := by
  dsimp only [bobSendMsgVec]
  rw [bobSendBits_eval, unflatten_flattenBitMatrix]

/-- Communication cost bound for `bobSendMsgVec` (`c * B` bits plus continuation cost). -/
theorem bobSendMsgVec_ccCost_le {X Y α : Type} (c B : Nat) (msgs : Y → Fin c → Fin B → Bool)
    (cont : (Fin c → Fin B → Bool) → DetCommProtocol X Y α) {m : Nat}
    (h : ∀ M, (cont M).ccCost ≤ m) :
    (bobSendMsgVec c B msgs cont).ccCost ≤ c * B + m :=
  bobSendBits_ccCost_le (c * B) _ _ (fun v => h (unflattenBitMatrix v))

/-- Public-coin `BPP` communication complexity is invariant under negating the Boolean output. -/
theorem hasBPPCost_neg {X Y : Type} {f : X → Y → Bool} {c : Nat}
    (h : HasBPPCost (negFn f) c) : HasBPPCost f c := by
  obtain ⟨π, hcost, herr⟩ := h
  refine ⟨{
    R := π.R
    hR := π.hR
    prot := fun r => protMapOut (fun b => !b) (π.prot r)
    cost := π.cost
    cost_le := fun r => by rw [protMapOut_ccCost]; exact π.cost_le r
  }, hcost, fun x y => ?_⟩
  have hxy := herr x y
  have heq : (fun r => (protMapOut (fun b => !b) (π.prot r)).eval x y != f x y) =
      (fun r => (π.prot r).eval x y != negFn f x y) := by
    funext r
    rw [protMapOut_eval]
    dsimp only [negFn]
    cases (π.prot r).eval x y <;> cases f x y <;> rfl
  dsimp only
  rw [heq]
  exact hxy

/-- Deterministic communication complexity implies `BPP` communication complexity with `R = 1`. -/
theorem hasCCCost_to_hasBPPCost {X Y : Type} {f : X → Y → Bool} {c : Nat}
    (h : HasCCCost f c) : HasBPPCost f c := by
  obtain ⟨π, hcost, hcomp⟩ := h
  refine ⟨{
    R := 1
    hR := Nat.zero_lt_one
    prot := fun _ => π
    cost := c
    cost_le := fun _ => hcost
  }, Nat.le_refl c, fun x y => ?_⟩
  dsimp only
  have hzero : countFin (fun (_ : Fin 1) => π.eval x y != f x y) = 0 := by
    dsimp only [countFin]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _
    simp [hcomp x y]
  rw [hzero]
  omega

/-- Pulls back a deterministic communication protocol along input maps `gX : X' → X` and `gY : Y' → Y`. -/
def comapDetProt {X Y X' Y' α : Type} (gX : X' → X) (gY : Y' → Y) :
    DetCommProtocol X Y α → DetCommProtocol X' Y' α
  | .leaf a => .leaf a
  | .alice f l r => .alice (fun x' => f (gX x')) (comapDetProt gX gY l) (comapDetProt gX gY r)
  | .bob g l r => .bob (fun y' => g (gY y')) (comapDetProt gX gY l) (comapDetProt gX gY r)

/-- Exact evaluation semantics of `comapDetProt`. -/
theorem comapDetProt_eval {X Y X' Y' α : Type} (gX : X' → X) (gY : Y' → Y) :
    ∀ (π : DetCommProtocol X Y α) (x' : X') (y' : Y'),
      (comapDetProt gX gY π).eval x' y' = π.eval (gX x') (gY y')
  | .leaf _, _, _ => rfl
  | .alice f l r, x', y' => by
      dsimp only [comapDetProt, DetCommProtocol.eval]
      split <;> exact comapDetProt_eval gX gY _ x' y'
  | .bob g l r, x', y' => by
      dsimp only [comapDetProt, DetCommProtocol.eval]
      split <;> exact comapDetProt_eval gX gY _ x' y'

/-- `comapDetProt` preserves communication cost identically. -/
theorem comapDetProt_ccCost {X Y X' Y' α : Type} (gX : X' → X) (gY : Y' → Y) :
    ∀ π : DetCommProtocol X Y α, (comapDetProt gX gY π).ccCost = π.ccCost
  | .leaf _ => rfl
  | .alice _ l r => by
      dsimp only [comapDetProt, DetCommProtocol.ccCost]
      rw [comapDetProt_ccCost gX gY l, comapDetProt_ccCost gX gY r]
  | .bob _ l r => by
      dsimp only [comapDetProt, DetCommProtocol.ccCost]
      rw [comapDetProt_ccCost gX gY l, comapDetProt_ccCost gX gY r]

/-- Precomposing a `BPP` protocol along maps `gX : X' → X` and `gY : Y' → Y` preserves cost. -/
theorem hasBPPCost_comap {X Y X' Y' : Type} (gX : X' → X) (gY : Y' → Y)
    {f : X → Y → Bool} {c : Nat} (h : HasBPPCost f c) :
    HasBPPCost (fun x' y' => f (gX x') (gY y')) c := by
  obtain ⟨π, hcost, herr⟩ := h
  refine ⟨{
    R := π.R
    hR := π.hR
    prot := fun r => comapDetProt gX gY (π.prot r)
    cost := π.cost
    cost_le := fun r => by rw [comapDetProt_ccCost]; exact π.cost_le r
  }, hcost, fun x' y' => ?_⟩
  simpa only [comapDetProt_eval] using herr (gX x') (gY y')

/-- Precomposing a `HasMACost` protocol along maps `gX : X' → X` and `gY : Y' → Y` preserves both
proof size `m` and communication cost `c`. -/
theorem hasMACost_comap {X Y X' Y' : Type} (gX : X' → X) (gY : Y' → Y)
    {f : X → Y → Bool} {m c : Nat} (h : HasMACost f m c) :
    HasMACost (fun x' y' => f (gX x') (gY y')) m c := by
  obtain ⟨R, hR, prot, hcost, hcomp, hsound⟩ := h
  refine ⟨R, hR, fun w r => comapDetProt gX gY (prot w r),
    fun w r => by rw [comapDetProt_ccCost]; exact hcost w r,
    fun x' y' ht => ?_,
    fun x' y' hf w => ?_⟩
  · simpa only [comapDetProt_eval] using hcomp (gX x') (gY y') ht
  · simpa only [comapDetProt_eval] using hsound (gX x') (gY y') hf w

/-- Merlin–Arthur communication complexity of `DISJ` is monotone in the input length via
zero-padding `padVec`. -/
theorem disj_hasMACost_mono {m' m mw c : Nat} (hm : m' ≤ m) (h : HasMACost (disjFn m) mw c) :
    HasMACost (disjFn m') mw c := by
  have hcom := hasMACost_comap (padVec (m' := m') (m := m)) (padVec (m' := m') (m := m)) h
  have heq : (fun x y => disjFn m (padVec x) (padVec y)) = disjFn m' := by
    funext x y
    exact disjFn_padVec hm x y
  rwa [heq] at hcom

/-! ## Section 2: Synchronous `B`-Bit `CONGEST` Network Model -/

/-- A `B`-bit `CONGEST` message transmitted along a single directed link in one synchronous round. -/
abbrev CONGESTMsg (B : Nat) := Fin B → Bool

/-- Synchronous `B`-bit `CONGEST` protocol on an `n`-vertex graph (`KT₀` model: each vertex sees
its own incident adjacency row `G.adj v` and its local input `inp v`, exchanges one `B`-bit message
with each neighbor per round, and maps its final state to `Out v`). -/
structure CONGESTProtocol (n B : Nat) (State Inp Out : Fin n → Type) where
  -- Initial local state of vertex `v` from its incident edges and local input.
  init : (v : Fin n) → (Fin n → Bool) → Inp v → State v
  -- `B`-bit message sent by vertex `u` to neighbor `v` at round `t`.
  msg : Nat → (u v : Fin n) → State u → CONGESTMsg B
  -- Synchronous state update of vertex `v` at round `t` given incoming neighbor messages.
  step : Nat → (v : Fin n) → (Fin n → Bool) → State v →
    (Fin n → Option (CONGESTMsg B)) → State v
  -- Local output extracted from vertex `v`'s state.
  out : (v : Fin n) → State v → Out v

/-- Synchronous execution state of `CONGESTProtocol` `P` on graph `G` and local inputs `inp` after
`t` communication rounds. -/
def CONGESTProtocol.runState {n B : Nat} {State Inp Out : Fin n → Type}
    (P : CONGESTProtocol n B State Inp Out) (G : SimpleGraphSpec n) (inp : ∀ v, Inp v) :
    Nat → (v : Fin n) → State v
  | 0, v => P.init v (G.adj v) (inp v)
  | t + 1, v =>
      let prev := P.runState G inp t
      P.step t v (G.adj v) (prev v)
        (fun u => if G.adj u v then some (P.msg t u v (prev u)) else none)

/-- Local output of vertex `v` after `r` rounds of `CONGESTProtocol` `P`. -/
def CONGESTProtocol.runOut {n B : Nat} {State Inp Out : Fin n → Type}
    (P : CONGESTProtocol n B State Inp Out) (G : SimpleGraphSpec n) (inp : ∀ v, Inp v)
    (r : Nat) (v : Fin n) : Out v :=
  P.out v (P.runState G inp r v)

/-- All-nodes-accept Boolean verification output (`∧_{v ∈ Fin n} out v`) after `r` rounds. -/
def CONGESTProtocol.runAllAccept {n B : Nat} {State Inp : Fin n → Type}
    (P : CONGESTProtocol n B State Inp (fun _ => Bool)) (G : SimpleGraphSpec n)
    (inp : ∀ v, Inp v) (r : Nat) : Bool :=
  (List.finRange n).all (fun v => P.runOut G inp r v)

/-- Characterization of `runAllAccept = true`: every vertex outputs `true`. -/
theorem CONGESTProtocol.runAllAccept_eq_true_iff {n B : Nat} {State Inp : Fin n → Type}
    (P : CONGESTProtocol n B State Inp (fun _ => Bool)) (G : SimpleGraphSpec n)
    (inp : ∀ v, Inp v) (r : Nat) :
    P.runAllAccept G inp r = true ↔ ∀ v : Fin n, P.runOut G inp r v = true := by
  dsimp only [CONGESTProtocol.runAllAccept]
  rw [List.all_eq_true]
  exact ⟨fun h v => h v (List.mem_finRange v), fun h v _ => h v⟩

/-- Public-coin randomized `r`-round `B`-bit `CONGEST` protocol with `R > 0` equally likely random
seeds. -/
structure PubRandCONGESTProtocol (n B r : Nat) (State Inp Out : Fin n → Type) where
  -- Number of public random coins (`0 < R`).
  R : Nat
  -- Nonemptiness of the random sample space.
  hR : 0 < R
  -- Deterministic `CONGEST` protocol executed on random seed `ω : Fin R`.
  prot : Fin R → CONGESTProtocol n B State Inp Out

/-- Distributed Merlin–Arthur (`dMA`) `r`-round `B`-bit `CONGEST` protocol: Merlin supplies an
`m`-bit witness `w : Fin (2 ^ m)` before Arthur reveals public coins `ω : Fin R`, and the network
then executes `r` synchronous rounds of `B`-bit `CONGEST`. -/
structure DMACONGESTProtocol (n B r m : Nat) (State Inp : Fin n → Type) where
  -- Number of public random coins (`0 < R`).
  R : Nat
  -- Nonemptiness of the random sample space.
  hR : 0 < R
  -- Deterministic `CONGEST` verifier indexed by Merlin's `m`-bit witness and Arthur's seed.
  prot : Fin (2 ^ m) → Fin R → CONGESTProtocol n B State Inp (fun _ => Bool)

/-! ## Section 3: Cut-Split Instances and Exact `≤ 2 * r * c * B` Cut-Simulation Theorems -/

/-- A two-party graph/input family `G(x, y)` partitioned across an Alice–Bob cut `side : Fin n → Bool`
(`false` = Alice `A`, `true` = Bob `B`) whose crossing edges form a fixed list `cutEdges` of
capacity `c = cutEdges.length`. Internal edges and local inputs on `A` depend only on `x : X`,
while internal edges and local inputs on `B` depend only on `y : Y`. -/
structure CutSplitInstance (X Y : Type) (n : Nat) (Inp : Fin n → Type) where
  -- Vertex partition: `false` belongs to Alice (`A`), `true` belongs to Bob (`B`).
  side : Fin n → Bool
  -- Ordered list of crossing edges `(u, v)` with `u ∈ A` and `v ∈ B`.
  cutEdges : List (Fin n × Fin n)
  -- Every entry of `cutEdges` crosses from `A` (`false`) to `B` (`true`).
  cut_side : ∀ e ∈ cutEdges, side e.1 = false ∧ side e.2 = true
  -- Cut edge list contains no duplicate edges.
  cut_nodup : cutEdges.Nodup
  -- Full graph `G(x, y)` on `Fin n`.
  graph : X → Y → SimpleGraphSpec n
  -- Alice-side internal adjacency predicate.
  adjA : X → Fin n → Fin n → Bool
  -- Bob-side internal adjacency predicate.
  adjB : Y → Fin n → Fin n → Bool
  -- Internal edges inside `A` depend only on `x`.
  adj_A_eq : ∀ x y u v, side u = false → side v = false → (graph x y).adj u v = adjA x u v
  -- Internal edges inside `B` depend only on `y`.
  adj_B_eq : ∀ x y u v, side u = true → side v = true → (graph x y).adj u v = adjB y u v
  -- Crossing edges between `A` and `B` are fixed and equal to `cutEdges`.
  adj_cut_iff : ∀ x y u v, side u = false → side v = true →
    ((graph x y).adj u v = true ↔ (u, v) ∈ cutEdges)
  -- Full local input vector `inp(x, y)`.
  inp : X → Y → (v : Fin n) → Inp v
  -- Alice's local input function for vertices in `A`.
  inpA : X → (v : Fin n) → Inp v
  -- Bob's local input function for vertices in `B`.
  inpB : Y → (v : Fin n) → Inp v
  -- Inputs in `A` depend only on `x`.
  inp_A_eq : ∀ x y v, side v = false → inp x y v = inpA x v
  -- Inputs in `B` depend only on `y`.
  inp_B_eq : ∀ x y v, side v = true → inp x y v = inpB y v

/-- Cut capacity `c = |E(A, B)|` of a `CutSplitInstance`. -/
abbrev CutSplitInstance.cutCap {X Y : Type} {n : Nat} {Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) : Nat :=
  I.cutEdges.length

/-- Alice's exact incident adjacency row for any vertex `v ∈ A` (depends only on `x`). -/
def CutSplitInstance.adjRowA {X Y : Type} {n : Nat} {Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (x : X) (v : Fin n) : Fin n → Bool :=
  fun u => if I.side u = false then I.adjA x v u else I.cutEdges.contains (v, u)

/-- Bob's exact incident adjacency row for any vertex `v ∈ B` (depends only on `y`). -/
def CutSplitInstance.adjRowB {X Y : Type} {n : Nat} {Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (y : Y) (v : Fin n) : Fin n → Bool :=
  fun u => if I.side u = true then I.adjB y v u else I.cutEdges.contains (u, v)

/-- `adjRowA x v` matches `(I.graph x y).adj v` identically for every `v ∈ A`. -/
theorem CutSplitInstance.adjRowA_eq {X Y : Type} {n : Nat} {Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (x : X) (y : Y) {v : Fin n} (hv : I.side v = false) :
    I.adjRowA x v = (I.graph x y).adj v := by
  funext u
  dsimp only [CutSplitInstance.adjRowA]
  cases hu : I.side u with
  | false =>
      simp only [↓reduceIte]
      exact (I.adj_A_eq x y v u hv hu).symm
  | true =>
      simp only [Bool.true_eq_false, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem]
      exact (I.adj_cut_iff x y v u hv hu).symm

/-- `adjRowB y v` matches `(I.graph x y).adj v` identically for every `v ∈ B`. -/
theorem CutSplitInstance.adjRowB_eq {X Y : Type} {n : Nat} {Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (x : X) (y : Y) {v : Fin n} (hv : I.side v = true) :
    I.adjRowB y v = (I.graph x y).adj v := by
  funext u
  dsimp only [CutSplitInstance.adjRowB]
  cases hu : I.side u with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply Bool.eq_iff_iff.mpr
      rw [List.contains_iff_mem, (I.graph x y).symm v u]
      exact (I.adj_cut_iff x y u v hu hv).symm
  | true =>
      simp only [↓reduceIte]
      exact (I.adj_B_eq x y v u hv hu).symm

/-- Looks up the message associated with crossing edge `e` inside a `cutCap`-indexed message vector. -/
def lookupCutMsg {n B : Nat} (cutEdges : List (Fin n × Fin n))
    (vec : Fin cutEdges.length → CONGESTMsg B) (e : Fin n × Fin n) : Option (CONGESTMsg B) :=
  (cutEdges.finIdxOf? e).map vec

/-- Exact retrieval lemma for `lookupCutMsg`: looking up `e` returns `some (f e)` iff `e ∈ cutEdges`. -/
theorem lookupCutMsg_of_fn {n B : Nat} (cutEdges : List (Fin n × Fin n))
    (f : Fin n × Fin n → CONGESTMsg B) (e : Fin n × Fin n) :
    lookupCutMsg cutEdges (fun i => f (cutEdges[i.val]'i.isLt)) e =
      if e ∈ cutEdges then some (f e) else none := by
  dsimp only [lookupCutMsg]
  cases hidx : cutEdges.finIdxOf? e with
  | none =>
      have hnot : e ∉ cutEdges := by
        intro hmem
        have hsome := List.finIdxOf?_eq_none_iff.mp hidx
        exact hsome hmem
      simp [hnot]
  | some idx =>
      have hget : cutEdges[idx.val]'idx.isLt = e := List.finIdxOf?_eq_some_iff.mp hidx |>.1
      have hmem : e ∈ cutEdges := hget ▸ List.getElem_mem idx.isLt
      simp [hmem, hget]

/-- One round of cut-crossing messages: Alice-to-Bob cut vector paired with Bob-to-Alice cut vector. -/
abbrev CutRoundMsgs (c B : Nat) := (Fin c → CONGESTMsg B) × (Fin c → CONGESTMsg B)

/-- Alice's local simulation of states for vertices in `A` given her input `x` and a chronological
list `hist` of prior cut-message rounds (oldest round first). -/
def simAliceState {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out) (x : X) :
    Nat → List (CutRoundMsgs I.cutCap B) → (v : Fin n) → State v
  | 0, _, v => P.init v (I.adjRowA x v) (I.inpA x v)
  | t + 1, hist, v =>
      let prev := simAliceState I P x t hist
      let bVec : Fin I.cutCap → CONGESTMsg B :=
        match hist[t]? with
        | some (_, bv) => bv
        | none => fun _ _ => false
      P.step t v (I.adjRowA x v) (prev v) (fun u =>
        if I.side u = false then
          if I.adjA x u v then some (P.msg t u v (prev u)) else none
        else
          lookupCutMsg I.cutEdges bVec (v, u))

/-- Bob's local simulation of states for vertices in `B` given his input `y` and a chronological
list `hist` of prior cut-message rounds (oldest round first). -/
def simBobState {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out) (y : Y) :
    Nat → List (CutRoundMsgs I.cutCap B) → (v : Fin n) → State v
  | 0, _, v => P.init v (I.adjRowB y v) (I.inpB y v)
  | t + 1, hist, v =>
      let prev := simBobState I P y t hist
      let aVec : Fin I.cutCap → CONGESTMsg B :=
        match hist[t]? with
        | some (av, _) => av
        | none => fun _ _ => false
      P.step t v (I.adjRowB y v) (prev v) (fun u =>
        if I.side u = true then
          if I.adjB y u v then some (P.msg t u v (prev u)) else none
        else
          lookupCutMsg I.cutEdges aVec (u, v))

/-- Appending future rounds to `hist` does not alter `simAliceState` at earlier round `t`. -/
theorem simAliceState_append {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out) (x : X) :
    ∀ (t : Nat) (hist extra : List (CutRoundMsgs I.cutCap B)),
      t ≤ hist.length →
      simAliceState I P x t (hist ++ extra) = simAliceState I P x t hist
  | 0, _, _, _ => rfl
  | t + 1, hist, extra, ht => by
      funext v
      dsimp only [simAliceState]
      have hlt : t < hist.length := Nat.lt_of_succ_le ht
      rw [simAliceState_append I P x t hist extra (Nat.le_of_lt hlt)]
      rw [List.getElem?_append_left hlt]

/-- Appending future rounds to `hist` does not alter `simBobState` at earlier round `t`. -/
theorem simBobState_append {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out) (y : Y) :
    ∀ (t : Nat) (hist extra : List (CutRoundMsgs I.cutCap B)),
      t ≤ hist.length →
      simBobState I P y t (hist ++ extra) = simBobState I P y t hist
  | 0, _, _, _ => rfl
  | t + 1, hist, extra, ht => by
      funext v
      dsimp only [simBobState]
      have hlt : t < hist.length := Nat.lt_of_succ_le ht
      rw [simBobState_append I P y t hist extra (Nat.le_of_lt hlt)]
      rw [List.getElem?_append_left hlt]

/-- Exact true cut-message pair emitted during round `t` of `P` on `(I.graph x y, I.inp x y)`. -/
def trueCutRound {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out)
    (x : X) (y : Y) (t : Nat) : CutRoundMsgs I.cutCap B :=
  let st := P.runState (I.graph x y) (I.inp x y) t
  (fun i =>
      let e := I.cutEdges[i.val]'i.isLt
      P.msg t e.1 e.2 (st e.1),
   fun i =>
      let e := I.cutEdges[i.val]'i.isLt
      P.msg t e.2 e.1 (st e.2))

/-- Chronological list of the first `t` true cut-message rounds. -/
def trueCutHist {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out)
    (x : X) (y : Y) : Nat → List (CutRoundMsgs I.cutCap B)
  | 0 => []
  | t + 1 => trueCutHist I P x y t ++ [trueCutRound I P x y t]

/-- Length of `trueCutHist` after `t` rounds is exactly `t`. -/
@[simp] theorem trueCutHist_length {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out)
    (x : X) (y : Y) : ∀ t, (trueCutHist I P x y t).length = t
  | 0 => rfl
  | t + 1 => by simp [trueCutHist, trueCutHist_length I P x y t]

/-- Lookup of round `k < t` in `trueCutHist I P x y t` returns `some (trueCutRound I P x y k)`. -/
theorem trueCutHist_getElem? {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out)
    (x : X) (y : Y) : ∀ {t k : Nat}, k < t →
      GetElem?.getElem? (trueCutHist I P x y t) k = some (trueCutRound I P x y k) := by
  intro t
  induction t with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero _)
  | succ t ih =>
      intro k hk
      dsimp only [trueCutHist]
      by_cases hlt : k < t
      · rw [List.getElem?_append_left (by rw [trueCutHist_length]; exact hlt)]
        exact ih hlt
      · have hkeq : k = t := by omega
        subst hkeq
        rw [List.getElem?_append_right (by rw [trueCutHist_length])]
        simp [trueCutHist_length]

/-- **Core State-Simulation Invariant:** On `trueCutHist I P x y t`, `simAliceState` agrees
identically with `P.runState` on every vertex in `A`, and `simBobState` agrees identically with
`P.runState` on every vertex in `B`. -/
theorem simStates_eq_runState {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out)
    (x : X) (y : Y) :
    ∀ t : Nat,
      (∀ v, I.side v = false →
        simAliceState I P x t (trueCutHist I P x y t) v = P.runState (I.graph x y) (I.inp x y) t v) ∧
      (∀ v, I.side v = true →
        simBobState I P y t (trueCutHist I P x y t) v = P.runState (I.graph x y) (I.inp x y) t v)
  | 0 => by
      constructor
      · intro v hv
        dsimp only [simAliceState, CONGESTProtocol.runState]
        rw [I.adjRowA_eq x y hv, I.inp_A_eq x y v hv]
      · intro v hv
        dsimp only [simBobState, CONGESTProtocol.runState]
        rw [I.adjRowB_eq x y hv, I.inp_B_eq x y v hv]
  | t + 1 => by
      obtain ⟨ihA, ihB⟩ := simStates_eq_runState I P x y t
      have hlen : t ≤ (trueCutHist I P x y t).length := by rw [trueCutHist_length]
      have hA_prev : simAliceState I P x t (trueCutHist I P x y (t + 1)) =
          simAliceState I P x t (trueCutHist I P x y t) :=
        simAliceState_append I P x t (trueCutHist I P x y t) [trueCutRound I P x y t] hlen
      have hB_prev : simBobState I P y t (trueCutHist I P x y (t + 1)) =
          simBobState I P y t (trueCutHist I P x y t) :=
        simBobState_append I P y t (trueCutHist I P x y t) [trueCutRound I P x y t] hlen
      have hget : GetElem?.getElem? (trueCutHist I P x y (t + 1)) t = some (trueCutRound I P x y t) :=
        trueCutHist_getElem? I P x y (Nat.lt_succ_self t)
      constructor
      · intro v hv
        dsimp only [simAliceState, CONGESTProtocol.runState]
        rw [hA_prev, hget, I.adjRowA_eq x y hv, ihA v hv]
        congr 1
        funext u
        cases hu : I.side u with
        | false =>
            simp only [↓reduceIte]
            rw [← I.adj_A_eq x y u v hu hv, ihA u hu]
        | true =>
            simp only [Bool.true_eq_false, ↓reduceIte]
            dsimp only [trueCutRound]
            rw [lookupCutMsg_of_fn I.cutEdges
              (fun e => P.msg t e.2 e.1 (P.runState (I.graph x y) (I.inp x y) t e.2)) (v, u)]
            have hadj : (I.graph x y).adj u v = decide ((v, u) ∈ I.cutEdges) := by
              rw [(I.graph x y).symm u v]
              apply Bool.eq_iff_iff.mpr
              rw [decide_eq_true_iff]
              exact I.adj_cut_iff x y v u hv hu
            by_cases hmem : (v, u) ∈ I.cutEdges
            · simp [hmem, hadj]
            · simp [hmem, hadj]
      · intro v hv
        dsimp only [simBobState, CONGESTProtocol.runState]
        rw [hB_prev, hget, I.adjRowB_eq x y hv, ihB v hv]
        congr 1
        funext u
        cases hu : I.side u with
        | true =>
            simp only [↓reduceIte]
            rw [← I.adj_B_eq x y u v hu hv, ihB u hu]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp only [trueCutRound]
            rw [lookupCutMsg_of_fn I.cutEdges
              (fun e => P.msg t e.1 e.2 (P.runState (I.graph x y) (I.inp x y) t e.1)) (u, v)]
            have hadj : (I.graph x y).adj u v = decide ((u, v) ∈ I.cutEdges) := by
              apply Bool.eq_iff_iff.mpr
              rw [decide_eq_true_iff]
              exact I.adj_cut_iff x y u v hu hv
            by_cases hmem : (u, v) ∈ I.cutEdges
            · simp [hmem, hadj]
            · simp [hmem, hadj]

/-- Inductive helper building a `DetCommProtocol` that simulates `rem` additional rounds of `P`
starting from round `t` and history `hist`, then invokes `cont` on the completed cut history. -/
def cutSimLoop {X Y α : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out) :
    (rem t : Nat) → List (CutRoundMsgs I.cutCap B) →
      (List (CutRoundMsgs I.cutCap B) → DetCommProtocol X Y α) →
      DetCommProtocol X Y α
  | 0, _, hist, cont => cont hist
  | rem + 1, t, hist, cont =>
      aliceSendMsgVec I.cutCap B
        (fun x i =>
          let e := I.cutEdges[i.val]'i.isLt
          P.msg t e.1 e.2 (simAliceState I P x t hist e.1))
        (fun aVec =>
          bobSendMsgVec I.cutCap B
            (fun y i =>
              let e := I.cutEdges[i.val]'i.isLt
              P.msg t e.2 e.1 (simBobState I P y t hist e.2))
            (fun bVec =>
              cutSimLoop I P rem (t + 1) (hist ++ [(aVec, bVec)]) cont))

/-- Exact evaluation semantics of `cutSimLoop`: starting from `trueCutHist I P x y t`, simulating
`rem` rounds yields `trueCutHist I P x y (t + rem)`. -/
theorem cutSimLoop_eval {X Y α : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out) :
    ∀ (rem t : Nat) (cont : List (CutRoundMsgs I.cutCap B) → DetCommProtocol X Y α)
      (x : X) (y : Y),
      (cutSimLoop I P rem t (trueCutHist I P x y t) cont).eval x y =
        (cont (trueCutHist I P x y (t + rem))).eval x y
  | 0, t, cont, x, y => by simp [cutSimLoop]
  | rem + 1, t, cont, x, y => by
      dsimp only [cutSimLoop]
      rw [aliceSendMsgVec_eval, bobSendMsgVec_eval]
      obtain ⟨hA, hB⟩ := simStates_eq_runState I P x y t
      have hpair :
          ((fun i : Fin I.cutCap =>
              let e := I.cutEdges[i.val]'i.isLt
              P.msg t e.1 e.2 (simAliceState I P x t (trueCutHist I P x y t) e.1)),
           (fun i : Fin I.cutCap =>
              let e := I.cutEdges[i.val]'i.isLt
              P.msg t e.2 e.1 (simBobState I P y t (trueCutHist I P x y t) e.2))) =
          trueCutRound I P x y t := by
        dsimp only [trueCutRound]
        congr 1
        · funext i
          have hmem : I.cutEdges[i.val]'i.isLt ∈ I.cutEdges := List.getElem_mem i.isLt
          rw [hA _ (I.cut_side _ hmem).1]
        · funext i
          have hmem : I.cutEdges[i.val]'i.isLt ∈ I.cutEdges := List.getElem_mem i.isLt
          rw [hB _ (I.cut_side _ hmem).2]
      rw [hpair]
      have hhist : trueCutHist I P x y t ++ [trueCutRound I P x y t] =
          trueCutHist I P x y (t + 1) := rfl
      rw [hhist, cutSimLoop_eval I P rem (t + 1) cont x y, Nat.add_right_comm, Nat.add_assoc]

/-- Exact communication cost bound for `cutSimLoop`: `rem` rounds add at most
`2 * rem * I.cutCap * B` bits. -/
theorem cutSimLoop_ccCost_le {X Y α : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out) :
    ∀ (rem t : Nat) (hist : List (CutRoundMsgs I.cutCap B))
      (cont : List (CutRoundMsgs I.cutCap B) → DetCommProtocol X Y α) {m : Nat},
      (∀ h, (cont h).ccCost ≤ m) →
      (cutSimLoop I P rem t hist cont).ccCost ≤ 2 * rem * I.cutCap * B + m
  | 0, _, hist, cont, m, hm => by simpa [cutSimLoop] using hm hist
  | rem + 1, t, hist, cont, m, hm => by
      dsimp only [cutSimLoop]
      refine Nat.le_trans (aliceSendMsgVec_ccCost_le I.cutCap B _ _
        (m := I.cutCap * B + (2 * rem * I.cutCap * B + m))
        (fun aVec => bobSendMsgVec_ccCost_le I.cutCap B _ _
          (fun bVec => cutSimLoop_ccCost_le I P rem (t + 1) (hist ++ [(aVec, bVec)]) cont hm))) ?_
      have hring : I.cutCap * B + (I.cutCap * B + (2 * rem * I.cutCap * B + m)) =
          2 * (rem + 1) * I.cutCap * B + m := by ring
      omega

/-- **Transcript Cut-Simulation Protocol (`cutSimTranscript`):**
Simulates `r` rounds of `B`-bit `CONGEST` across a cut of capacity `c = I.cutCap` using at most
`2 * r * c * B` total bits, returning the complete chronological cut transcript. -/
def cutSimTranscript {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out) (r : Nat) :
    DetCommProtocol X Y (List (CutRoundMsgs I.cutCap B)) :=
  cutSimLoop I P r 0 [] (fun hist => .leaf hist)

/-- `cutSimTranscript` produces `trueCutHist I P x y r` identically. -/
theorem cutSimTranscript_eval {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out) (r : Nat)
    (x : X) (y : Y) :
    (cutSimTranscript I P r).eval x y = trueCutHist I P x y r := by
  dsimp only [cutSimTranscript]
  have h := cutSimLoop_eval I P r 0 (fun hist => .leaf hist) x y
  simpa [trueCutHist, DetCommProtocol.eval] using h

/-- **Exact `≤ 2 * r * c * B` Transcript Cost Bound (`cutSimTranscript_ccCost_le`).** -/
theorem cutSimTranscript_ccCost_le {X Y : Type} {n B : Nat} {State Inp Out : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp Out) (r : Nat) :
    (cutSimTranscript I P r).ccCost ≤ 2 * r * I.cutCap * B := by
  have h := cutSimLoop_ccCost_le I P r 0 [] (fun hist => .leaf hist) (m := 0) (fun _ => Nat.le_refl 0)
  simpa [cutSimTranscript] using h

/-- **Sharp Single-Decider Cut-Simulation Protocol (`cutSimDeciderSharp`):**
When `r ≥ 1` and designated decider `v₀ ∈ A`, Alice omits her final-round cut messages to Bob
(Bob sends his final `c * B` bits, then Alice announces the 1-bit decision `out v₀`), yielding
total cost `≤ 2 * r * c * B` whenever `1 ≤ c` and `1 ≤ B` (and `≤ 2 * r * c * B + 1` always). -/
def cutSimDeciderSharp {X Y : Type} {n B : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp (fun _ => Bool))
    (r : Nat) (v₀ : Fin n) : DetCommProtocol X Y Bool :=
  match r with
  | 0 =>
      if I.side v₀ = false then
        aliceSendBit (fun x => P.out v₀ (simAliceState I P x 0 [] v₀)) (fun b => .leaf b)
      else
        bobSendBit (fun y => P.out v₀ (simBobState I P y 0 [] v₀)) (fun b => .leaf b)
  | r' + 1 =>
      cutSimLoop I P r' 0 [] (fun hist =>
        if I.side v₀ = false then
          bobSendMsgVec I.cutCap B
            (fun y i =>
              let e := I.cutEdges[i.val]'i.isLt
              P.msg r' e.2 e.1 (simBobState I P y r' hist e.2))
            (fun bVec =>
              aliceSendBit
                (fun x => P.out v₀ (simAliceState I P x (r' + 1) (hist ++ [(fun _ _ => false, bVec)]) v₀))
                (fun b => .leaf b))
        else
          aliceSendMsgVec I.cutCap B
            (fun x i =>
              let e := I.cutEdges[i.val]'i.isLt
              P.msg r' e.1 e.2 (simAliceState I P x r' hist e.1))
            (fun aVec =>
              bobSendBit
                (fun y => P.out v₀ (simBobState I P y (r' + 1) (hist ++ [(aVec, fun _ _ => false)]) v₀))
                (fun b => .leaf b)))

/-- Exact evaluation semantics of `cutSimDeciderSharp`: matches `P.runOut (I.graph x y) (I.inp x y) r v₀`. -/
theorem cutSimDeciderSharp_eval {X Y : Type} {n B : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp (fun _ => Bool))
    (r : Nat) (v₀ : Fin n) (x : X) (y : Y) :
    (cutSimDeciderSharp I P r v₀).eval x y = P.runOut (I.graph x y) (I.inp x y) r v₀ := by
  cases r with
  | zero =>
      dsimp only [cutSimDeciderSharp]
      cases hv : I.side v₀ with
      | false =>
          simp only [↓reduceIte, aliceSendBit_eval, DetCommProtocol.eval]
          have h0 := (simStates_eq_runState I P x y 0).1 v₀ hv
          dsimp only [trueCutHist, CONGESTProtocol.runOut] at h0 ⊢
          rw [h0]
      | true =>
          simp only [Bool.true_eq_false, ↓reduceIte, bobSendBit_eval, DetCommProtocol.eval]
          have h0 := (simStates_eq_runState I P x y 0).2 v₀ hv
          dsimp only [trueCutHist, CONGESTProtocol.runOut] at h0 ⊢
          rw [h0]
  | succ r' =>
      dsimp only [cutSimDeciderSharp]
      have hloop := cutSimLoop_eval I P r' 0 (fun hist =>
        if I.side v₀ = false then
          bobSendMsgVec I.cutCap B
            (fun y i => let e := I.cutEdges[i.val]'i.isLt; P.msg r' e.2 e.1 (simBobState I P y r' hist e.2))
            (fun bVec =>
              aliceSendBit
                (fun x => P.out v₀ (simAliceState I P x (r' + 1) (hist ++ [(fun _ _ => false, bVec)]) v₀))
                (fun b => .leaf b))
        else
          aliceSendMsgVec I.cutCap B
            (fun x i => let e := I.cutEdges[i.val]'i.isLt; P.msg r' e.1 e.2 (simAliceState I P x r' hist e.1))
            (fun aVec =>
              bobSendBit
                (fun y => P.out v₀ (simBobState I P y (r' + 1) (hist ++ [(aVec, fun _ _ => false)]) v₀))
                (fun b => .leaf b))) x y
      simp only [trueCutHist, Nat.zero_add] at hloop
      rw [hloop]
      obtain ⟨hA, hB⟩ := simStates_eq_runState I P x y r'
      obtain ⟨hA1, hB1⟩ := simStates_eq_runState I P x y (r' + 1)
      have hlen : r' ≤ (trueCutHist I P x y r').length := by rw [trueCutHist_length]
      cases hv : I.side v₀ with
      | false =>
          simp only [↓reduceIte, bobSendMsgVec_eval, aliceSendBit_eval, DetCommProtocol.eval]
          have hst : simAliceState I P x (r' + 1)
              (trueCutHist I P x y r' ++ [(fun _ _ => false,
                fun i =>
                  let e := I.cutEdges[i.val]'i.isLt
                  P.msg r' e.2 e.1 (simBobState I P y r' (trueCutHist I P x y r') e.2))]) v₀ =
              simAliceState I P x (r' + 1) (trueCutHist I P x y (r' + 1)) v₀ := by
            dsimp only [simAliceState, trueCutHist]
            rw [simAliceState_append I P x r' _ _ hlen, simAliceState_append I P x r' _ _ hlen]
            rw [List.getElem?_append_right (by rw [trueCutHist_length])]
            rw [List.getElem?_append_right (by rw [trueCutHist_length])]
            simp only [trueCutHist_length, Nat.sub_self, List.getElem?_cons_zero]
            have hbv : (fun i : Fin I.cutCap =>
                let e := I.cutEdges[i.val]'i.isLt
                P.msg r' e.2 e.1 (simBobState I P y r' (trueCutHist I P x y r') e.2)) =
                (trueCutRound I P x y r').2 := by
              funext i
              have hmem := List.getElem_mem i.isLt
              dsimp only [trueCutRound]
              rw [hB _ (I.cut_side _ hmem).2]
            rw [hbv]
          rw [hst, hA1 v₀ hv]
          rfl
      | true =>
          simp only [Bool.true_eq_false, ↓reduceIte, aliceSendMsgVec_eval, bobSendBit_eval,
            DetCommProtocol.eval]
          have hst : simBobState I P y (r' + 1)
              (trueCutHist I P x y r' ++ [(
                fun i =>
                  let e := I.cutEdges[i.val]'i.isLt
                  P.msg r' e.1 e.2 (simAliceState I P x r' (trueCutHist I P x y r') e.1),
                fun _ _ => false)]) v₀ =
              simBobState I P y (r' + 1) (trueCutHist I P x y (r' + 1)) v₀ := by
            dsimp only [simBobState, trueCutHist]
            rw [simBobState_append I P y r' _ _ hlen, simBobState_append I P y r' _ _ hlen]
            rw [List.getElem?_append_right (by rw [trueCutHist_length])]
            rw [List.getElem?_append_right (by rw [trueCutHist_length])]
            simp only [trueCutHist_length, Nat.sub_self, List.getElem?_cons_zero]
            have hav : (fun i : Fin I.cutCap =>
                let e := I.cutEdges[i.val]'i.isLt
                P.msg r' e.1 e.2 (simAliceState I P x r' (trueCutHist I P x y r') e.1)) =
                (trueCutRound I P x y r').1 := by
              funext i
              have hmem := List.getElem_mem i.isLt
              dsimp only [trueCutRound]
              rw [hA _ (I.cut_side _ hmem).1]
            rw [hav]
          rw [hst, hB1 v₀ hv]
          rfl

/-- **Exact `≤ 2 * r * c * B` Single-Decider Cost Bound (`cutSimDeciderSharp_ccCost_le`):**
Whenever `1 ≤ r`, `1 ≤ I.cutCap`, and `1 ≤ B`, simulating an `r`-round `CONGEST` decider costs at
most `2 * r * I.cutCap * B` bits (strictly with zero additive overhead!). -/
theorem cutSimDeciderSharp_ccCost_le {X Y : Type} {n B : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp (fun _ => Bool))
    {r : Nat} (hr : 1 ≤ r) (hc : 1 ≤ I.cutCap) (hB : 1 ≤ B) (v₀ : Fin n) :
    (cutSimDeciderSharp I P r v₀).ccCost ≤ 2 * r * I.cutCap * B := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  dsimp only [cutSimDeciderSharp]
  refine Nat.le_trans (cutSimLoop_ccCost_le I P r' 0 [] _ (m := I.cutCap * B + 1) (fun hist => ?_)) ?_
  · cases hv : I.side v₀ with
    | false =>
        simp only [↓reduceIte]
        exact bobSendMsgVec_ccCost_le I.cutCap B _ _ (m := 1)
          (fun _ => aliceSendBit_ccCost_le (m := 0) _ _ (fun _ => Nat.le_refl 0))
    | true =>
        simp only [Bool.true_eq_false, ↓reduceIte]
        exact aliceSendMsgVec_ccCost_le I.cutCap B _ _ (m := 1)
          (fun _ => bobSendBit_ccCost_le (m := 0) _ _ (fun _ => Nat.le_refl 0))
  · have hcb : 1 ≤ I.cutCap * B := Nat.mul_pos hc hB
    have hring : 2 * r'.succ * I.cutCap * B = 2 * r' * I.cutCap * B + 2 * (I.cutCap * B) := by
      rw [Nat.succ_eq_add_one]; ring
    omega

/-- Unrestricted single-decider cost bound `≤ 2 * r * c * B + 1` (valid even when `r = 0`). -/
theorem cutSimDeciderSharp_ccCost_le_plus_one {X Y : Type} {n B : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp (fun _ => Bool))
    (r : Nat) (v₀ : Fin n) :
    (cutSimDeciderSharp I P r v₀).ccCost ≤ 2 * r * I.cutCap * B + 1 := by
  cases r with
  | zero =>
      dsimp only [cutSimDeciderSharp]
      cases I.side v₀ <;> simp [aliceSendBit, bobSendBit, DetCommProtocol.ccCost]
  | succ r' =>
      dsimp only [cutSimDeciderSharp]
      refine Nat.le_trans (cutSimLoop_ccCost_le I P r' 0 [] _ (m := I.cutCap * B + 1) (fun hist => ?_)) ?_
      · cases hv : I.side v₀ with
        | false =>
            simp only [↓reduceIte]
            exact bobSendMsgVec_ccCost_le I.cutCap B _ _ (m := 1)
              (fun _ => aliceSendBit_ccCost_le (m := 0) _ _ (fun _ => Nat.le_refl 0))
        | true =>
            simp only [Bool.true_eq_false, ↓reduceIte]
            exact aliceSendMsgVec_ccCost_le I.cutCap B _ _ (m := 1)
              (fun _ => bobSendBit_ccCost_le (m := 0) _ _ (fun _ => Nat.le_refl 0))
      · have hring : 2 * (r' + 1) * I.cutCap * B = 2 * r' * I.cutCap * B + 2 * (I.cutCap * B) := by ring
        omega

/-- **All-Nodes-Accept Cut-Simulation Protocol (`cutSimAllAccept`):**
Simulates `r` rounds of `CONGEST` across the cut (`2 * r * c * B` bits), then Alice sends 1 bit
(`∧_{v ∈ A} out v`) and Bob sends 1 bit (`∧_{v ∈ B} out v`), yielding exact all-nodes acceptance in
at most `2 * r * c * B + 2` bits. -/
def cutSimAllAccept {X Y : Type} {n B : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp (fun _ => Bool))
    (r : Nat) : DetCommProtocol X Y Bool :=
  cutSimLoop I P r 0 [] (fun hist =>
    aliceSendBit
      (fun x => (List.finRange n).all (fun v =>
        if I.side v = false then P.out v (simAliceState I P x r hist v) else true))
      (fun aOk =>
        bobSendBit
          (fun y => (List.finRange n).all (fun v =>
            if I.side v = true then P.out v (simBobState I P y r hist v) else true))
          (fun bOk => .leaf (aOk && bOk))))

/-- Exact evaluation semantics of `cutSimAllAccept`: agrees identically with `P.runAllAccept`. -/
theorem cutSimAllAccept_eval {X Y : Type} {n B : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp (fun _ => Bool))
    (r : Nat) (x : X) (y : Y) :
    (cutSimAllAccept I P r).eval x y = P.runAllAccept (I.graph x y) (I.inp x y) r := by
  dsimp only [cutSimAllAccept]
  have hloop := cutSimLoop_eval I P r 0 (fun hist =>
    aliceSendBit
      (fun x => (List.finRange n).all (fun v =>
        if I.side v = false then P.out v (simAliceState I P x r hist v) else true))
      (fun aOk =>
        bobSendBit
          (fun y => (List.finRange n).all (fun v =>
            if I.side v = true then P.out v (simBobState I P y r hist v) else true))
          (fun bOk => .leaf (aOk && bOk)))) x y
  simp only [trueCutHist, Nat.zero_add] at hloop
  rw [hloop, aliceSendBit_eval, bobSendBit_eval, DetCommProtocol.eval]
  obtain ⟨hA, hB⟩ := simStates_eq_runState I P x y r
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true, P.runAllAccept_eq_true_iff]
  constructor
  · rintro ⟨ha, hb⟩ v
    cases hv : I.side v with
    | false =>
        have h := ha v (List.mem_finRange v)
        simp only [hv, ↓reduceIte] at h
        dsimp only [CONGESTProtocol.runOut]
        rwa [← hA v hv]
    | true =>
        have h := hb v (List.mem_finRange v)
        simp only [hv, ↓reduceIte] at h
        dsimp only [CONGESTProtocol.runOut]
        rwa [← hB v hv]
  · intro hall
    constructor
    · intro v _
      cases hv : I.side v with
      | false =>
          simp only [↓reduceIte]
          rw [hA v hv]
          exact hall v
      | true => simp
    · intro v _
      cases hv : I.side v with
      | true =>
          simp only [↓reduceIte]
          rw [hB v hv]
          exact hall v
      | false => simp

/-- Exact communication cost bound for `cutSimAllAccept`: `≤ 2 * r * c * B + 2`. -/
theorem cutSimAllAccept_ccCost_le {X Y : Type} {n B : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : CONGESTProtocol n B State Inp (fun _ => Bool))
    (r : Nat) :
    (cutSimAllAccept I P r).ccCost ≤ 2 * r * I.cutCap * B + 2 := by
  dsimp only [cutSimAllAccept]
  exact cutSimLoop_ccCost_le I P r 0 [] _ (m := 2) (fun hist =>
    aliceSendBit_ccCost_le (m := 1) _ _ (fun _ =>
      bobSendBit_ccCost_le (m := 0) _ _ (fun _ => Nat.le_refl 0)))

/-- **Public-Coin `CONGEST` Cut Simulation (Single Decider, Exact `2 * r * c * B`):**
Any `r`-round `B`-bit public-coin `CONGEST` protocol deciding `f : X → Y → Bool` at a designated
vertex `v₀` over `I` (`1 ≤ r, c, B`) yields `HasBPPCost f (2 * r * I.cutCap * B)`. -/
theorem congest_cut_sim_bpp_decider {X Y : Type} {n B r : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : PubRandCONGESTProtocol n B r State Inp (fun _ => Bool))
    (v₀ : Fin n) (hr : 1 ≤ r) (hc : 1 ≤ I.cutCap) (hB : 1 ≤ B) {f : X → Y → Bool}
    (hsol : ∀ x y,
      3 * countFin (fun ω => (P.prot ω).runOut (I.graph x y) (I.inp x y) r v₀ != f x y) ≤ P.R) :
    HasBPPCost f (2 * r * I.cutCap * B) := by
  refine ⟨{
    R := P.R
    hR := P.hR
    prot := fun ω => cutSimDeciderSharp I (P.prot ω) r v₀
    cost := 2 * r * I.cutCap * B
    cost_le := fun ω => cutSimDeciderSharp_ccCost_le I (P.prot ω) hr hc hB v₀
  }, Nat.le_refl _, fun x y => ?_⟩
  dsimp only
  have heq : (fun ω => (cutSimDeciderSharp I (P.prot ω) r v₀).eval x y != f x y) =
      (fun ω => (P.prot ω).runOut (I.graph x y) (I.inp x y) r v₀ != f x y) := by
    funext ω
    rw [cutSimDeciderSharp_eval]
  rw [heq]
  exact hsol x y

/-- **Public-Coin `CONGEST` Cut Simulation (All-Nodes-Accept, `2 * r * c * B + 2`):**
Any `r`-round `B`-bit public-coin `CONGEST` verification protocol deciding `f` via all-nodes
acceptance over `I` yields `HasBPPCost f (2 * r * I.cutCap * B + 2)`. -/
theorem congest_cut_sim_bpp_allAccept {X Y : Type} {n B r : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : PubRandCONGESTProtocol n B r State Inp (fun _ => Bool))
    {f : X → Y → Bool}
    (hsol : ∀ x y,
      3 * countFin (fun ω => (P.prot ω).runAllAccept (I.graph x y) (I.inp x y) r != f x y) ≤ P.R) :
    HasBPPCost f (2 * r * I.cutCap * B + 2) := by
  refine ⟨{
    R := P.R
    hR := P.hR
    prot := fun ω => cutSimAllAccept I (P.prot ω) r
    cost := 2 * r * I.cutCap * B + 2
    cost_le := fun ω => cutSimAllAccept_ccCost_le I (P.prot ω) r
  }, Nat.le_refl _, fun x y => ?_⟩
  dsimp only
  have heq : (fun ω => (cutSimAllAccept I (P.prot ω) r).eval x y != f x y) =
      (fun ω => (P.prot ω).runAllAccept (I.graph x y) (I.inp x y) r != f x y) := by
    funext ω
    rw [cutSimAllAccept_eval]
  rw [heq]
  exact hsol x y

/-- **Distributed Merlin–Arthur (`dMA`) Cut Simulation (`congest_cut_sim_dma_allAccept`):**
Any `dMA` `CONGEST` protocol with `m`-bit Merlin proof and `r` rounds of `B`-bit verification over
cut-split instance `I` compiles directly into `HasMACost f m (2 * r * I.cutCap * B + 2)`. -/
theorem congest_cut_sim_dma_allAccept {X Y : Type} {n B r m : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance X Y n Inp) (P : DMACONGESTProtocol n B r m State Inp)
    {f : X → Y → Bool}
    (hcomp : ∀ x y, f x y = true → ∃ w : Fin (2 ^ m),
      2 * P.R ≤ 3 * countFin (fun ω => (P.prot w ω).runAllAccept (I.graph x y) (I.inp x y) r))
    (hsound : ∀ x y, f x y = false → ∀ w : Fin (2 ^ m),
      3 * countFin (fun ω => (P.prot w ω).runAllAccept (I.graph x y) (I.inp x y) r) ≤ P.R) :
    HasMACost f m (2 * r * I.cutCap * B + 2) := by
  refine ⟨P.R, P.hR, fun w ω => cutSimAllAccept I (P.prot w ω) r,
    fun w ω => cutSimAllAccept_ccCost_le I (P.prot w ω) r,
    fun x y ht => ?_, fun x y hf w => ?_⟩
  · obtain ⟨w, hw⟩ := hcomp x y ht
    refine ⟨w, ?_⟩
    have heq : (fun ω => (cutSimAllAccept I (P.prot w ω) r).eval x y) =
        (fun ω => (P.prot w ω).runAllAccept (I.graph x y) (I.inp x y) r) := by
      funext ω; exact cutSimAllAccept_eval I (P.prot w ω) r x y
    rw [heq]
    exact hw
  · have heq : (fun ω => (cutSimAllAccept I (P.prot w ω) r).eval x y) =
        (fun ω => (P.prot w ω).runAllAccept (I.graph x y) (I.inp x y) r) := by
      funext ω; exact cutSimAllAccept_eval I (P.prot w ω) r x y
    rw [heq]
    exact hsound x y hf w

/-! ## Section 4: Direct Bridges to Live `RW92` & `GPW` Disjointness Lower Bounds -/

/-- **Arbitrary-Length Klauck (2003) `MA(DISJ_N) = Ω(√N)` Lower Bound (`klauck_disj_ma_general`):**
For every length `N : Nat`, any Merlin–Arthur protocol solving `DISJ_N` with `m`-bit proof and
`c`-bit communication satisfies `N ≤ 2304 * (m + 10) * c + 192 * m + 1342`, derived directly
from `GPWQueryToCommClassLiftingCore.disj_ma_lb`. -/
theorem klauck_disj_ma_general {N m c : Nat} (h : HasMACost (disjFn N) m c) :
    N ≤ 2304 * (m + 10) * c + 192 * m + 1342 := by
  by_cases hN : 191 ≤ N
  · have hr : 1 ≤ (N + 1) / 192 := (Nat.le_div_iff_mul_le (by decide : 0 < 192)).mpr (by omega)
    have hle : 192 * ((N + 1) / 192) - 1 ≤ N := by omega
    have hlb := disj_ma_lb hr (disj_hasMACost_mono hle h)
    have hNle : N ≤ 192 * ((N + 1) / 192) + 190 := by omega
    have hmul : 192 * ((N + 1) / 192) ≤ 192 * (12 * (m + 10) * c + m + 6) :=
      Nat.mul_le_mul_left 192 hlb
    have hring : 192 * (12 * (m + 10) * c + m + 6) + 190 =
        2304 * (m + 10) * c + 192 * m + 1342 := by ring
    omega
  · omega

/-- Diagonal `Ω(√N)` corollary of `klauck_disj_ma_general`: if both proof length `m` and
communication cost `c` are bounded by `p`, then `N ≤ 2304 * (p + 10) * p + 192 * p + 1342`. -/
theorem klauck_disj_ma_diag {N m c p : Nat} (h : HasMACost (disjFn N) m c)
    (hm : m ≤ p) (hc : c ≤ p) :
    N ≤ 2304 * (p + 10) * p + 192 * p + 1342 := by
  have h1 := klauck_disj_ma_general h
  have hmul : (m + 10) * c ≤ (p + 10) * p :=
    Nat.mul_le_mul (Nat.add_le_add_right hm 10) hc
  have h2 : 2304 * (m + 10) * c ≤ 2304 * (p + 10) * p := by
    rw [Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2304 hmul
  omega

/-- **Unconditional `CONGEST` Cut Lower Bound for `DISJ_N` (Single Decider):**
Any `r`-round `B`-bit public-coin `CONGEST` protocol deciding `disjFn N` at vertex `v₀` across a
`c`-edge cut (`1 ≤ r, c, B`) satisfies `N ≤ 46080 * r * c * B + 1342`. -/
theorem congest_cut_disj_bpp_decider_lb {N n B r : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance (Fin N → Bool) (Fin N → Bool) n Inp)
    (P : PubRandCONGESTProtocol n B r State Inp (fun _ => Bool))
    (v₀ : Fin n) (hr : 1 ≤ r) (hc : 1 ≤ I.cutCap) (hB : 1 ≤ B)
    (hsol : ∀ x y,
      3 * countFin (fun ω => (P.prot ω).runOut (I.graph x y) (I.inp x y) r v₀ != disjFn N x y) ≤ P.R) :
    N ≤ 46080 * r * I.cutCap * B + 1342 := by
  have hbpp := congest_cut_sim_bpp_decider I P v₀ hr hc hB hsol
  have hlin := razborov_disj_linear hbpp
  have hring : 23040 * (2 * r * I.cutCap * B) + 1342 = 46080 * r * I.cutCap * B + 1342 := by ring
  omega

/-- **Unconditional `CONGEST` Cut Lower Bound for `DISJ_N` (All-Nodes-Accept):**
Any `r`-round `B`-bit public-coin `CONGEST` protocol deciding `disjFn N` via all-nodes acceptance
across a `c`-edge cut satisfies `N ≤ 46080 * r * c * B + 47422`. -/
theorem congest_cut_disj_bpp_allAccept_lb {N n B r : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance (Fin N → Bool) (Fin N → Bool) n Inp)
    (P : PubRandCONGESTProtocol n B r State Inp (fun _ => Bool))
    (hsol : ∀ x y,
      3 * countFin (fun ω => (P.prot ω).runAllAccept (I.graph x y) (I.inp x y) r != disjFn N x y) ≤ P.R) :
    N ≤ 46080 * r * I.cutCap * B + 47422 := by
  have hbpp := congest_cut_sim_bpp_allAccept I P hsol
  have hlin := razborov_disj_linear hbpp
  have hring : 23040 * (2 * r * I.cutCap * B + 2) + 1342 = 46080 * r * I.cutCap * B + 47422 := by ring
  omega

/-- **Unconditional `CONGEST` Cut Lower Bound for `INTERSECT_N = ¬DISJ_N` (All-Nodes-Accept):**
Any `r`-round `B`-bit public-coin `CONGEST` protocol deciding `intersectFn N` (equivalently
`negFn (disjFn N)`) across a `c`-edge cut satisfies `N ≤ 46080 * r * c * B + 47422`. -/
theorem congest_cut_intersect_bpp_allAccept_lb {N n B r : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance (Fin N → Bool) (Fin N → Bool) n Inp)
    (P : PubRandCONGESTProtocol n B r State Inp (fun _ => Bool))
    (hsol : ∀ x y,
      3 * countFin (fun ω => (P.prot ω).runAllAccept (I.graph x y) (I.inp x y) r != intersectFn N x y) ≤ P.R) :
    N ≤ 46080 * r * I.cutCap * B + 47422 := by
  have hbpp_neg : HasBPPCost (negFn (disjFn N)) (2 * r * I.cutCap * B + 2) := by
    rw [negFn_disjFn]
    exact congest_cut_sim_bpp_allAccept I P hsol
  have hlin := razborov_disj_linear (hasBPPCost_neg hbpp_neg)
  have hring : 23040 * (2 * r * I.cutCap * B + 2) + 1342 = 46080 * r * I.cutCap * B + 47422 := by ring
  omega

/-- **Unconditional `dMA` `CONGEST` Cut Lower Bound for `DISJ_N` (`congest_cut_disj_ma_lb`):**
Any `dMA` protocol with `m`-bit proof and `r` rounds of `B`-bit `CONGEST` over a `c`-edge cut
deciding `disjFn N` satisfies `N ≤ 2304 * (m + 10) * (2 * r * c * B + 2) + 192 * m + 1342`. -/
theorem congest_cut_disj_ma_lb {N n B r m : Nat} {State Inp : Fin n → Type}
    (I : CutSplitInstance (Fin N → Bool) (Fin N → Bool) n Inp)
    (P : DMACONGESTProtocol n B r m State Inp)
    (hcomp : ∀ x y, disjFn N x y = true → ∃ w : Fin (2 ^ m),
      2 * P.R ≤ 3 * countFin (fun ω => (P.prot w ω).runAllAccept (I.graph x y) (I.inp x y) r))
    (hsound : ∀ x y, disjFn N x y = false → ∀ w : Fin (2 ^ m),
      3 * countFin (fun ω => (P.prot w ω).runAllAccept (I.graph x y) (I.inp x y) r) ≤ P.R) :
    N ≤ 2304 * (m + 10) * (2 * r * I.cutCap * B + 2) + 192 * m + 1342 :=
  klauck_disj_ma_general (congest_cut_sim_dma_allAccept I P hcomp hsound)

/-! ## Section 5: Choice-Free Concrete `K₂` Cut-Simulation Witness -/

/-- Complete 2-vertex graph `K₂` (`0 — 1`). -/
def k2Graph : SimpleGraphSpec 2 where
  adj u v := decide (u ≠ v)
  symm u v := by revert u v; decide
  irrefl u := by revert u; decide

/-- Cut-split instance on `K₂` with Alice at `0`, Bob at `1`, cut edge `(0, 1)` (`c = 1`), and
single Boolean inputs `x, y : Bool`. -/
def k2CutInstance : CutSplitInstance Bool Bool 2 (fun _ => Bool) where
  side v := decide (v.val = 1)
  cutEdges := [(0, 1)]
  cut_side := by
    intro e he
    cases he with
    | head => exact ⟨rfl, rfl⟩
    | tail _ h => cases h
  cut_nodup := List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil
  graph _ _ := k2Graph
  adjA _ _ _ := false
  adjB _ _ _ := false
  adj_A_eq := by
    intro _ _ u v hu hv
    rcases u with ⟨u, hu2⟩; rcases v with ⟨v, hv2⟩
    match u, v, hu2, hv2, hu, hv with
    | 0, 0, _, _, _, _ => rfl
    | 0, 1, _, _, _, hv => cases hv
    | 1, _, _, _, hu, _ => cases hu
    | _ + 2, _, hu2, _, _, _ => exact absurd hu2 (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
    | 0, _ + 2, _, hv2, _, _ => exact absurd hv2 (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
  adj_B_eq := by
    intro _ _ u v hu hv
    rcases u with ⟨u, hu2⟩; rcases v with ⟨v, hv2⟩
    match u, v, hu2, hv2, hu, hv with
    | 1, 1, _, _, _, _ => rfl
    | 1, 0, _, _, _, hv => cases hv
    | 0, _, _, _, hu, _ => cases hu
    | _ + 2, _, hu2, _, _, _ => exact absurd hu2 (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
    | 1, _ + 2, _, hv2, _, _ => exact absurd hv2 (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
  adj_cut_iff := by
    intro _ _ u v hu hv
    rcases u with ⟨u, hu2⟩; rcases v with ⟨v, hv2⟩
    match u, v, hu2, hv2, hu, hv with
    | 0, 1, _, _, _, _ => exact ⟨fun _ => List.Mem.head _, fun _ => rfl⟩
    | 0, 0, _, _, _, hv => cases hv
    | 1, _, _, _, hu, _ => cases hu
    | _ + 2, _, hu2, _, _, _ => exact absurd hu2 (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
    | 0, _ + 2, _, hv2, _, _ => exact absurd hv2 (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
  inp x y v := if v.val = 0 then x else y
  inpA x _ := x
  inpB y _ := y
  inp_A_eq := by
    intro _ _ v hv
    rcases v with ⟨v, hv2⟩
    match v, hv2, hv with
    | 0, _, _ => rfl
    | 1, _, hv => cases hv
    | _ + 2, hv2, _ => exact absurd hv2 (Nat.not_lt_of_ge (Nat.le_add_left 2 _))
  inp_B_eq := by
    intro _ _ v hv
    rcases v with ⟨v, hv2⟩
    match v, hv2, hv with
    | 1, _, _ => rfl
    | 0, _, hv => cases hv
    | _ + 2, hv2, _ => exact absurd hv2 (Nat.not_lt_of_ge (Nat.le_add_left 2 _))

/-- Concrete 1-round, 1-bit `CONGEST` protocol on `K₂` computing `x == y` at vertex `0`: each node
sends its input bit across edge `(0, 1)` in round 0, and compares its own bit with the received bit. -/
def k2EqProtocol : CONGESTProtocol 2 1 (fun _ => Bool × Bool) (fun _ => Bool) (fun _ => Bool) where
  init _ _ b := (b, false)
  msg _ _ _ st _ := st.1
  step _ v _ st incoming :=
    match incoming (if v.val = 0 then 1 else 0) with
    | some m => (st.1, st.1 == m 0)
    | none => (st.1, false)
  out _ st := st.2

/-- **Choice-Free `decide` Witness (`witness_k2_cut_sim_eq`):**
On `K₂` (`c = 1`, `B = 1`, `r = 1`), `cutSimDeciderSharp` has exact communication cost `≤ 2` and
evaluates identically to `(x == y)` on all four Boolean input pairs `(x, y)` (zero `Classical.choice`). -/
theorem witness_k2_cut_sim_eq :
    (cutSimDeciderSharp k2CutInstance k2EqProtocol 1 0).ccCost ≤ 2 ∧
    (∀ x y : Bool, (cutSimDeciderSharp k2CutInstance k2EqProtocol 1 0).eval x y = (x == y)) := by
  refine ⟨by decide, fun x y => ?_⟩
  cases x <;> cases y <;> decide

end PNP.CONGESTAliceBobCutSimulationCore
