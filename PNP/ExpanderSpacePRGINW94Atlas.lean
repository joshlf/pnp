/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.INW94SpectralExpanderCore
import PNP.INW94RecursiveGeneratorCore
import PNP.INW94ROBPAndNetworkFoolingTheorem
import PNP.HardnessVsRandomnessNW
import PNP.DeterministicQueryLiftingCore
import PNP.TreeEvalCatalyticSpace
import PNP.SelfReduciblePSPACE
import PNP.RegularResAndROBP

/-!
# Expander-walk space-bounded PRGs: the INW (1994) atlas

This capstone module collects the formalization of Impagliazzo, Nisan, and Wigderson,
*Pseudorandomness for network algorithms* (STOC 1994, `doi:10.1145/195058.195190`), from
`PNP.INW94SpectralExpanderCore`, `PNP.INW94RecursiveGeneratorCore`, and
`PNP.INW94ROBPAndNetworkFoolingTheorem`. It also connects that development to five other
modules of the repository.

## Bridges

1. **Nisan–Wigderson distinguishers (`PNP.HardnessVsRandomnessNW`).** `distinguishGap_eq` turns
   the cross-multiplied counting gap of that module into
   `2 ^ d * 2 ^ m * |Pr[D(G(U_d))] - Pr[D(U_m)]|`. The concrete INW generator, viewed as a map
   `inwBitGen : (Fin d → Bool) → (Fin (2 ^ k) → Bool)`, is never distinguished in the sense of
   `DistinguishesWithInvAdv` by a width-`w` read-once branching-program test with any
   `invEps < 2 ^ e` (`inwBitGen_not_distinguished`).
2. **Deterministic communication protocols (`PNP.DeterministicQueryLiftingCore`).** Every Boolean
   `DetCommProtocol` of cost `c` is an `INW94RecursiveGeneratorCore.Protocol` with at most `c`
   bits (`toProtocol`, `eval_toProtocol`). A random expander edge therefore fools it within
   `lam * √(2 ^ c)`; in particular this applies to the two halves of the INW generator
   (`detComm_fooled_by_inw_halves`).
3. **Tree evaluation (`PNP.TreeEvalCatalyticSpace`).** Running a width-`w` program of length
   `2 ^ k` is a binary `TreeEval` instance of height `k` whose values are state maps
   `Fin w → Fin w` (`evalTree_robpTree`). The published depth-first pebbling evaluator computes
   the run with at most `k + 1` clean registers (`robp_pebbling_registers`).
4. **Quantified Boolean formulas (`PNP.SelfReduciblePSPACE`).** Evaluating a quantifier prefix
   over a balanced binary truth table (`wordQBF`) agrees with the published evaluator
   `evalQBFGen`, after addressing the leaves by least-significant bit first, and with the bottom-up
   `qbfLayer` fold (`wordQBF_eq_evalQBFGen`, `wordQBF_eq_foldr_qbfLayer`).
5. **Clauses and assignments (`PNP.RegularResAndROBP`).** The satisfaction of a clause
   (`PigeonholeTreeResolution.Clause.eval`) by an assignment read left to right is computed by a
   width-`2` layered branching program (`clause_robp`). Hence INW-generated assignments satisfy
   every clause with nearly the uniform probability (`inw94_fools_clause`).

The capstone `expander_space_prg_inw94_atlas` packages the four pillars: expanders, the
composition lemma, the fooling theorems, and the bridges.

## Scope

The concrete generator uses the explicit AGHP Cayley expander with
`lam = (m - 1) / 2 ^ ℓ` on `2 ^ m` vertices. The composition lemma is proved with constant
`lam * w` in the max-row `L₁` norm. The machine model throughout is the layered read-once
branching program; space-bounded Turing machines are not formalized here.
-/

namespace PNP.ExpanderSpacePRGINW94Atlas

open Finset PNP.INW94SpectralExpanderCore PNP.INW94RecursiveGeneratorCore
  PNP.INW94ROBPAndNetworkFoolingTheorem

section NWBridge

/-- Counting the accepted vectors in the list `allFinVecs n` is counting a `Finset`. -/
theorem filter_allFinVecs_length (n : ℕ) (D : (Fin n → Bool) → Bool) :
    ((PNP.HardnessVsRandomnessNW.allFinVecs n).filter D).length
      = (Finset.univ.filter fun v => D v = true).card := by
  have hnd := (PNP.HardnessVsRandomnessNW.allFinVecs_nodup n).filter D
  rw [← List.toFinset_card_of_nodup hnd, List.toFinset_filter]
  congr 1
  ext v
  simp [PNP.HardnessVsRandomnessNW.mem_allFinVecs]

/-- Acceptance counts are uniform averages times the number of inputs. -/
theorem avg_boolReal_eq_count {X : Type} [Fintype X] (D : X → Bool) :
    avg (fun x => boolReal (D x)) = ((Finset.univ.filter fun x => D x = true).card : ℝ)
      / Fintype.card X := by
  unfold avg boolReal
  rw [Finset.sum_boole]

/-- The counting gap of the Nisan–Wigderson module is the scaled difference of acceptance
probabilities: `distinguishGap = 2 ^ d * 2 ^ m * |Pr[D(G(U_d))] - Pr[D(U_m)]|`. -/
theorem distinguishGap_eq (d m : ℕ) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) :
    (PNP.HardnessVsRandomnessNW.distinguishGap d m G D : ℝ)
      = 2 ^ d * 2 ^ m * |avg (fun z => boolReal (D (G z))) - avg (fun y => boolReal (D y))| := by
  have hg : (PNP.HardnessVsRandomnessNW.genAcceptCount d m G D : ℝ)
      = 2 ^ d * avg (fun z => boolReal (D (G z))) := by
    rw [avg_boolReal_eq_count, PNP.HardnessVsRandomnessNW.genAcceptCount,
      filter_allFinVecs_length d (fun z => D (G z))]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    field_simp
  have ha : (PNP.HardnessVsRandomnessNW.acceptCount m D : ℝ)
      = 2 ^ m * avg (fun y => boolReal (D y)) := by
    rw [avg_boolReal_eq_count, PNP.HardnessVsRandomnessNW.acceptCount,
      filter_allFinVecs_length m D]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    field_simp
  unfold PNP.HardnessVsRandomnessNW.distinguishGap
  simp only
  split_ifs with h
  · rw [Nat.cast_sub h]
    push_cast
    rw [hg, ha]
    have h' : (2 : ℝ) ^ m * avg (fun y => boolReal (D y)) * 2 ^ d
        ≤ 2 ^ d * avg (fun z => boolReal (D (G z))) * 2 ^ m := by
      rw [← hg, ← ha]
      exact_mod_cast h
    have hpos : (0 : ℝ) < 2 ^ d * 2 ^ m := by positivity
    rw [abs_of_nonneg (by nlinarith)]
    ring
  · push Not at h
    rw [Nat.cast_sub h.le]
    push_cast
    rw [hg, ha]
    have h' : (2 : ℝ) ^ d * avg (fun z => boolReal (D (G z))) * 2 ^ m
        < 2 ^ m * avg (fun y => boolReal (D y)) * 2 ^ d := by
      rw [← hg, ← ha]
      exact_mod_cast h
    have hpos : (0 : ℝ) < 2 ^ d * 2 ^ m := by positivity
    rw [abs_of_neg (by nlinarith)]
    ring

/-- A generator whose acceptance probabilities against `D` differ by less than `1 / invEps` is
not distinguished by `D` in the sense of `DistinguishesWithInvAdv`. -/
theorem not_distinguishes_of_close (d m : ℕ) (G : (Fin d → Bool) → (Fin m → Bool))
    (D : (Fin m → Bool) → Bool) (invEps : ℕ)
    (h : (invEps : ℝ) * |avg (fun z => boolReal (D (G z))) - avg (fun y => boolReal (D y))| < 1) :
    ¬ PNP.HardnessVsRandomnessNW.DistinguishesWithInvAdv d m G D invEps := by
  intro hd
  unfold PNP.HardnessVsRandomnessNW.DistinguishesWithInvAdv at hd
  have hd' : ((2 ^ d * 2 ^ m : ℕ) : ℝ)
      ≤ (invEps : ℝ) * (PNP.HardnessVsRandomnessNW.distinguishGap d m G D : ℝ) := by
    exact_mod_cast hd
  rw [distinguishGap_eq] at hd'
  push_cast at hd'
  have hpos : (0 : ℝ) < 2 ^ d * 2 ^ m := by positivity
  nlinarith

/-- A chosen identification of concrete seeds with bit vectors of length `inwSeedBits`. -/
noncomputable def seedBitsEquiv (b k c e : ℕ) :
    ConcreteSeed b (inwEll b k c e) k ≃ (Fin (inwSeedBits b k c e) → Bool) :=
  Fintype.equivOfCardEq (by
    rw [card_concreteSeed b (inwEll_ne_zero b k c e) k]
    exact (by simp : Fintype.card (Fin (inwSeedBits b k c e) → Bool) = 2 ^ inwSeedBits b k c e).symm)

/-- The concrete INW generator with one-bit blocks, as a map from `inwSeedBits 1 k c e` seed bits
to `2 ^ k` output bits. -/
noncomputable def inwBitGen (k c e : ℕ) :
    (Fin (inwSeedBits 1 k c e) → Bool) → (Fin (2 ^ k) → Bool) :=
  fun z i => (Word.toVector (inwGen (concreteTower 1 (inwEll_ne_zero 1 k c e)) k
    ((seedBitsEquiv 1 k c e).symm z))).get i 0

/-- The one-bit blocks of a bit vector, in order. -/
def bitsToBlocks {m : ℕ} (y : Fin m → Bool) : List (Block 1) :=
  List.ofFn (fun i => fun _ : Fin 1 => y i)

/-- The Boolean test computed by a width-`w` layered program reading one bit per layer. -/
def robpTest {w m : ℕ} (layers : List (Layer w (Block 1))) (s : Fin w) (acc : Finset (Fin w))
    (y : Fin m → Bool) : Bool :=
  decide (runList layers s (bitsToBlocks y) ∈ acc)

/-- Bit vectors are vectors of one-bit blocks. -/
def bitsEquivBlocks (m : ℕ) : (Fin m → Bool) ≃ List.Vector (Block 1) m where
  toFun y := List.Vector.ofFn (fun i => fun _ : Fin 1 => y i)
  invFun v i := v.get i 0
  left_inv y := by
    funext i
    simp
  right_inv v := by
    ext i j
    rw [Subsingleton.elim j 0]
    simp

/-- Reading a vector of one-bit blocks bit by bit returns the same list of blocks. -/
theorem bitsToBlocks_get {m : ℕ} (v : List.Vector (Block 1) m) :
    bitsToBlocks (fun i => v.get i 0) = v.toList := by
  have h : (fun i => fun _ : Fin 1 => v.get i 0) = v.get := by
    funext i j
    rw [Subsingleton.elim j 0]
  rw [bitsToBlocks, h, ← List.Vector.toList_ofFn, List.Vector.ofFn_get]

/-- The Boolean value of a decided proposition. -/
theorem boolReal_decide (P : Prop) [Decidable P] :
    boolReal (decide P) = if P then 1 else 0 := by
  by_cases h : P <;> simp [boolReal, h]

/-- **Bridge to `HardnessVsRandomnessNW`.** The concrete INW bit generator with width parameter
`c` and error exponent `e` is not distinguished, in the sense of `DistinguishesWithInvAdv`, by
any test computed by a width-`w ≤ 2 ^ c` layered read-once branching program over its `2 ^ k`
output bits, for any `invEps < 2 ^ e`. -/
theorem inwBitGen_not_distinguished (k c e w : ℕ) (hw : w ≤ 2 ^ c)
    (layers : List (Layer w (Block 1))) (hl : layers.length = 2 ^ k) (s : Fin w)
    (acc : Finset (Fin w)) (invEps : ℕ) (hinv : invEps < 2 ^ e) :
    ¬ PNP.HardnessVsRandomnessNW.DistinguishesWithInvAdv (inwSeedBits 1 k c e) (2 ^ k)
      (inwBitGen k c e) (robpTest layers s acc) invEps := by
  apply not_distinguishes_of_close
  obtain ⟨P, rfl⟩ := Word.exists_of_list k layers hl
  set T := concreteTower 1 (inwEll_ne_zero 1 k c e)
  have hgen : avg (fun z => boolReal (robpTest (Word.toList P) s acc (inwBitGen k c e z)))
      = genAccept T k P s acc := by
    unfold genAccept
    rw [← avg_equiv (seedBitsEquiv 1 k c e).symm]
    congr 1
    funext z
    show boolReal (robpTest (Word.toList P) s acc (fun i => (Word.toVector (inwGen T k
      ((seedBitsEquiv 1 k c e).symm z))).get i 0)) = _
    rw [robpTest, bitsToBlocks_get, boolReal_decide, run_eq_runList]
    rfl
  have huni : avg (fun y : Fin (2 ^ k) → Bool => boolReal (robpTest (Word.toList P) s acc y))
      = uniAccept P s acc := by
    unfold uniAccept
    rw [← avg_equiv (bitsEquivBlocks (2 ^ k)).symm, ← avg_word_eq_avg_vector k]
    congr 1
    funext x
    show boolReal (robpTest (Word.toList P) s acc (fun i => (Word.toVector x).get i 0)) = _
    rw [robpTest, bitsToBlocks_get, boolReal_decide, run_eq_runList]
    rfl
  rw [hgen, huni]
  have h := (inw94_fools_robp_explicit 1 k c e w hw P s acc).1
  have hinv' : (invEps : ℝ) < 2 ^ e := by exact_mod_cast hinv
  have hpos : (0 : ℝ) < 2 ^ e := by positivity
  calc (invEps : ℝ) * |genAccept T k P s acc - uniAccept P s acc|
      ≤ invEps * (1 / 2 ^ e) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ < 1 := by
        rw [mul_one_div, div_lt_one hpos]
        exact hinv'

end NWBridge

section CommBridge

/-- Raise the communication bound of a protocol from `n` to any `m ≥ n`. -/
def Protocol.castLE {X Y : Type} : {n : ℕ} → Protocol X Y n → (m : ℕ) → n ≤ m → Protocol X Y m
  | _, .out b, _, _ => .out b
  | _, .alice f next, m + 1, h =>
    .alice f (fun b => Protocol.castLE (next b) m (Nat.le_of_succ_le_succ h))
  | _, .alice _ _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _, .bob g next, m + 1, h =>
    .bob g (fun b => Protocol.castLE (next b) m (Nat.le_of_succ_le_succ h))
  | _, .bob _ _, 0, h => absurd h (Nat.not_succ_le_zero _)

/-- Raising the communication bound does not change the output. -/
theorem Protocol.eval_castLE {X Y : Type} : {n : ℕ} → (p : Protocol X Y n) → (m : ℕ) →
    (h : n ≤ m) → (x : X) → (y : Y) → (Protocol.castLE p m h).eval x y = p.eval x y
  | _, .out _, _, _, _, _ => rfl
  | _, .alice f next, m + 1, h, x, y => by
    simp only [Protocol.castLE, Protocol.eval]
    exact Protocol.eval_castLE (next (f x)) m _ x y
  | _, .alice _ _, 0, h, _, _ => absurd h (Nat.not_succ_le_zero _)
  | _, .bob g next, m + 1, h, x, y => by
    simp only [Protocol.castLE, Protocol.eval]
    exact Protocol.eval_castLE (next (g y)) m _ x y
  | _, .bob _ _, 0, h, _, _ => absurd h (Nat.not_succ_le_zero _)

/-- A Boolean `DetCommProtocol` of cost `c` as a protocol with at most `c` bits. -/
def toProtocol {X Y : Type} :
    (prot : PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y Bool) → Protocol X Y prot.ccCost
  | .leaf o => .out o
  | .alice f l r =>
    (Protocol.alice (n := max l.ccCost r.ccCost) f (fun b =>
      if b then Protocol.castLE (toProtocol r) (max l.ccCost r.ccCost) (le_max_right _ _)
      else Protocol.castLE (toProtocol l) (max l.ccCost r.ccCost) (le_max_left _ _)) :
      Protocol X Y (max l.ccCost r.ccCost + 1))
  | .bob g l r =>
    (Protocol.bob (n := max l.ccCost r.ccCost) g (fun b =>
      if b then Protocol.castLE (toProtocol r) (max l.ccCost r.ccCost) (le_max_right _ _)
      else Protocol.castLE (toProtocol l) (max l.ccCost r.ccCost) (le_max_left _ _)) :
      Protocol X Y (max l.ccCost r.ccCost + 1))

/-- The translated protocol computes the same function. -/
theorem eval_toProtocol {X Y : Type} :
    (prot : PNP.DeterministicQueryLiftingCore.DetCommProtocol X Y Bool) → (x : X) → (y : Y) →
      (toProtocol prot).eval x y = prot.eval x y
  | .leaf _, _, _ => rfl
  | .alice f l r, x, y => by
    simp only [toProtocol, Protocol.eval, PNP.DeterministicQueryLiftingCore.DetCommProtocol.eval]
    cases f x <;> simp [Protocol.eval_castLE, eval_toProtocol]
  | .bob g l r, x, y => by
    simp only [toProtocol, Protocol.eval, PNP.DeterministicQueryLiftingCore.DetCommProtocol.eval]
    cases g y <;> simp [Protocol.eval_castLE, eval_toProtocol]

/-- **Bridge to `DeterministicQueryLiftingCore`.** A uniformly random edge of a `lam`-mixing graph
fools every Boolean deterministic communication protocol of cost `prot.ccCost` within
`lam * Real.sqrt (2 ^ prot.ccCost)`. -/
theorem detComm_fooled_by_expander_edge {X L : Type} [Fintype X] [Fintype L] [Nonempty X]
    [Nonempty L] {G : LabelledGraph X L} {lam : ℝ} (hG : HasMixing G lam) (hlam : 0 ≤ lam)
    (prot : PNP.DeterministicQueryLiftingCore.DetCommProtocol X X Bool) :
    |avg (fun x => avg (fun e => boolReal (prot.eval x (G.nbr x e))))
        - avg (fun x => avg (fun y => boolReal (prot.eval x y)))| ≤ lam * Real.sqrt (2 ^ prot.ccCost) := by
  have h := inw_two_party_protocol hG hlam (toProtocol prot)
  simp only [eval_toProtocol] at h
  exact h

/-- Applied to the INW generator: replacing two independent level-`k` generator outputs by the
expander-correlated halves `inwGen k z` and `inwGen k (Γ_k(z, e))` changes the acceptance
probability of any Boolean `DetCommProtocol` on the halves by at most
`lam_k * Real.sqrt (2 ^ prot.ccCost)`. -/
theorem detComm_fooled_by_inw_halves {Sym : Type} [Fintype Sym] [Nonempty Sym]
    {Lab : ℕ → Type} [∀ k, Fintype (Lab k)] [∀ k, Nonempty (Lab k)] (T : INWTower Sym Lab)
    (k : ℕ) (prot : PNP.DeterministicQueryLiftingCore.DetCommProtocol (Word Sym k) (Word Sym k) Bool) :
    |avg (fun z => avg (fun e => boolReal (prot.eval (inwGen T k z)
        (inwGen T k ((T.graph k).nbr z e)))))
      - avg (fun z => avg (fun z' => boolReal (prot.eval (inwGen T k z) (inwGen T k z'))))|
        ≤ T.lam k * Real.sqrt (2 ^ prot.ccCost) := by
  have h := inw_two_party_protocol (T.mixing k) (T.lam_nonneg k)
    ((toProtocol prot).comap (inwGen T k) (inwGen T k))
  simp only [Protocol.eval_comap, eval_toProtocol] at h
  exact h

end CommBridge

section TreeEvalBridge

variable {Sym : Type} {w : ℕ}

/-- The binary `TreeEval` instance of a program run: leaves are the single-layer state maps
`s ↦ δ_t(s, x_t)`, and each internal node composes its left child's map with its right child's. -/
def robpTree : {k : ℕ} → Prog w Sym k → Word Sym k →
    PNP.TreeEvalCatalyticSpace.TreeEvalTree 2 (Fin w → Fin w) k
  | 0, P, x => .leaf (fun s => (P : Layer w Sym) s (x : Sym))
  | k + 1, P, x =>
    .node (fun f s => f 1 (f 0 s))
      (fun i => if i = 0 then robpTree (k := k) (P : Prog w Sym k × Prog w Sym k).1
          (x : Word Sym k × Word Sym k).1
        else robpTree (k := k) (P : Prog w Sym k × Prog w Sym k).2 (x : Word Sym k × Word Sym k).2)

/-- **Bridge to `TreeEvalCatalyticSpace`.** The `TreeEval` value of `robpTree P x` is the state map
`s ↦ run P s x`. -/
theorem evalTree_robpTree : {k : ℕ} → (P : Prog w Sym k) → (x : Word Sym k) →
    PNP.TreeEvalCatalyticSpace.evalTree (robpTree P x) = fun s => run P s x
  | 0, _, _ => rfl
  | k + 1, P, x => by
    obtain ⟨P1, P2⟩ := (P : Prog w Sym k × Prog w Sym k)
    obtain ⟨x1, x2⟩ := (x : Word Sym k × Word Sym k)
    funext s
    show PNP.TreeEvalCatalyticSpace.evalTree (robpTree (k := k) P2 x2)
        (PNP.TreeEvalCatalyticSpace.evalTree (robpTree (k := k) P1 x1) s) = run P2 (run P1 s x1) x2
    rw [evalTree_robpTree P1 x1, evalTree_robpTree P2 x2]

/-- The published depth-first pebbling evaluator computes the state map of a length-`2 ^ k`
program run using at most `k + 1` clean registers, each holding one map `Fin w → Fin w`. -/
theorem robp_pebbling_registers {k : ℕ} (P : Prog w Sym k) (x : Word Sym k) :
    (PNP.TreeEvalCatalyticSpace.pebbleRun (robpTree P x) ⟨[], 0⟩).regs = [fun s => run P s x] ∧
      (PNP.TreeEvalCatalyticSpace.pebbleRun (robpTree P x) ⟨[], 0⟩).maxRegs ≤ k + 1 := by
  obtain ⟨h1, h2⟩ := PNP.TreeEvalCatalyticSpace.pebbleRun_empty (robpTree P x)
  refine ⟨by rw [h1, evalTree_robpTree], h2.trans (le_of_eq ?_)⟩
  simp [PNP.TreeEvalCatalyticSpace.pebbleRegs]

end TreeEvalBridge

section QBFBridge

/-- The quantifier combination: `∃` is `or` and `∀` is `and`. -/
def qbfCombine (q b₀ b₁ : Bool) : Bool := if q then b₀ || b₁ else b₀ && b₁

/-- Quantifier-prefix evaluation over a balanced binary truth table of height `k`: the first
quantifier of `qs` combines the values of the two halves. -/
def wordQBF : (k : ℕ) → List Bool → Word Bool k → Bool
  | 0, _, x => (x : Bool)
  | k + 1, qs, x => qbfCombine (qs.headD false)
      (wordQBF k qs.tail (x : Word Bool k × Word Bool k).1)
      (wordQBF k qs.tail (x : Word Bool k × Word Bool k).2)

/-- The truth-table entry at address `t`, read least-significant bit first: the low bit of `t`
selects the half at the top of the tree. -/
def lsbLookup : {k : ℕ} → Word Bool k → ℕ → Bool
  | 0, x, _ => (x : Bool)
  | k + 1, x, t => if t % 2 = 0 then lsbLookup (k := k) (x : Word Bool k × Word Bool k).1 (t / 2)
      else lsbLookup (k := k) (x : Word Bool k × Word Bool k).2 (t / 2)

/-- Reading the even addresses of a level-`k + 1` table reads the left half. -/
theorem lsbLookup_even {k : ℕ} (x : Word Bool (k + 1)) (a : ℕ) :
    lsbLookup x (2 * a) = lsbLookup (x : Word Bool k × Word Bool k).1 a := by
  have h1 : 2 * a % 2 = 0 := by omega
  have h2 : 2 * a / 2 = a := by omega
  simp only [lsbLookup, h1, h2, ite_true]

/-- Reading the odd addresses of a level-`k + 1` table reads the right half. -/
theorem lsbLookup_odd {k : ℕ} (x : Word Bool (k + 1)) (a : ℕ) :
    lsbLookup x (2 * a + 1) = lsbLookup (x : Word Bool k × Word Bool k).2 a := by
  have h1 : ¬ ((2 * a + 1) % 2 = 0) := by omega
  have h2 : (2 * a + 1) / 2 = a := by omega
  simp only [lsbLookup, h1, h2, ite_false]

/-- **Bridge to `SelfReduciblePSPACE`.** For a quantifier prefix of length `k`, balanced-tree
quantifier evaluation agrees with the published evaluator `evalQBFGen` under
least-significant-bit-first addressing. -/
theorem wordQBF_eq_evalQBFGen :
    (k : ℕ) → (qs : List Bool) → qs.length = k → (x : Word Bool k) →
      wordQBF k qs x = PNP.SelfReduciblePSPACE.evalQBFGen qs (lsbLookup x)
  | 0, [], _, _ => rfl
  | 0, _ :: _, h, _ => by simp at h
  | _ + 1, [], h, _ => by simp at h
  | k + 1, q :: qs, h, x => by
    have hl : qs.length = k := by simpa using h
    simp only [wordQBF, PNP.SelfReduciblePSPACE.evalQBFGen, qbfCombine, List.headD_cons,
      List.tail_cons, lsbLookup_even, lsbLookup_odd]
    rw [wordQBF_eq_evalQBFGen k qs hl, wordQBF_eq_evalQBFGen k qs hl]
    rfl

/-- Balanced-tree quantifier evaluation agrees with the published bottom-up `qbfLayer` fold over
the full truth table. -/
theorem wordQBF_eq_foldr_qbfLayer (qs : List Bool) (x : Word Bool qs.length) :
    wordQBF qs.length qs x = (qs.foldr PNP.SelfReduciblePSPACE.qbfLayer
      ((List.range (2 ^ qs.length)).map (lsbLookup x))).getD 0 false := by
  rw [PNP.SelfReduciblePSPACE.foldr_qbfLayer_evalQBFGen, wordQBF_eq_evalQBFGen _ qs rfl]

end QBFBridge

section ClauseBridge

/-- The assignment whose `i`-th variable is the `i`-th entry of a list of bits (default `false`). -/
def listAssign {n : ℕ} (x : List Bool) : PNP.FiniteSearch.Assignment n :=
  fun i => x.getD i false

/-- Layer `t` of the width-`2` program for a clause `C`: state `1` records that some literal of
`C` on an already-read variable is satisfied, and layer `t` reads variable `t`. -/
def clauseLayer {n : ℕ} (C : PNP.PigeonholeTreeResolution.Clause n) (t : ℕ) : Layer 2 Bool :=
  fun s a => if s = 1 ∨ C.any (fun l => l.var.val == t && a == l.sign) = true then 1 else 0

/-- The first `j` layers of the clause program. -/
def clauseLayers {n : ℕ} (C : PNP.PigeonholeTreeResolution.Clause n) (j : ℕ) :
    List (Layer 2 Bool) :=
  (List.range j).map (clauseLayer C)

/-- Some literal of `C` on a variable `< j` is satisfied by the bits `x`. -/
def clausePrefixSat {n : ℕ} (C : PNP.PigeonholeTreeResolution.Clause n) (x : List Bool)
    (j : ℕ) : Bool :=
  C.any (fun l => decide (l.var.val < j) && (x.getD l.var false == l.sign))

/-- Extending the prefix by variable `j`. -/
theorem clausePrefixSat_succ {n : ℕ} (C : PNP.PigeonholeTreeResolution.Clause n)
    (x : List Bool) (j : ℕ) :
    clausePrefixSat C x (j + 1) = true ↔ clausePrefixSat C x j = true ∨
      C.any (fun l => l.var.val == j && x.getD j false == l.sign) = true := by
  simp only [clausePrefixSat, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨l, hl, h1, h2⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h | h
    · exact Or.inl ⟨l, hl, h, h2⟩
    · exact Or.inr ⟨l, hl, h, by rw [← h]; exact h2⟩
  · rintro (⟨l, hl, h1, h2⟩ | ⟨l, hl, h1, h2⟩)
    · exact ⟨l, hl, by omega, h2⟩
    · exact ⟨l, hl, by omega, by rw [h1]; exact h2⟩

/-- The clause program tracks the prefix invariant `clausePrefixSat`. -/
theorem runList_clauseLayers {n : ℕ} (C : PNP.PigeonholeTreeResolution.Clause n)
    (x : List Bool) : ∀ j, j ≤ x.length →
      runList (clauseLayers C j) 0 (x.take j) = if clausePrefixSat C x j = true then 1 else 0
  | 0, _ => by
    simp [clauseLayers, runList, clausePrefixSat]
  | j + 1, hj => by
    have hlt : j < x.length := by omega
    have hx : x.take (j + 1) = x.take j ++ [x.getD j false] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have hlay : clauseLayers C (j + 1) = clauseLayers C j ++ [clauseLayer C j] := by
      simp [clauseLayers, List.range_succ]
    have hlen : (clauseLayers C j).length = (x.take j).length := by
      simp only [clauseLayers, List.length_map, List.length_range, List.length_take]
      omega
    rw [hlay, hx, runList_append _ _ _ _ _ hlen, runList_clauseLayers C x j (by omega)]
    simp only [runList, clauseLayer]
    have h01 : ((0 : Fin 2) = 1) = False := eq_false (by decide)
    by_cases hP : clausePrefixSat C x j = true
    · have h' := (clausePrefixSat_succ C x j).mpr (Or.inl hP)
      simp only [hP, h', ↓reduceIte, true_or]
    · by_cases hQ : C.any (fun l => l.var.val == j && x.getD j false == l.sign) = true
      · have h' := (clausePrefixSat_succ C x j).mpr (Or.inr hQ)
        simp only [hP, hQ, h', ↓reduceIte, or_true]
      · have hB : ¬ clausePrefixSat C x (j + 1) = true := fun h =>
          ((clausePrefixSat_succ C x j).mp h).elim hP hQ
        simp only [hP, hQ, hB, Bool.false_eq_true, ↓reduceIte, h01, or_self]

/-- **Bridge to `RegularResAndROBP`.** Satisfaction of a clause over `n` variables by the
assignment read from a list of `n` bits is computed by the width-`2` layered program
`clauseLayers C n`, which reads the variables in order. -/
theorem clause_robp {n : ℕ} (C : PNP.PigeonholeTreeResolution.Clause n) (x : List Bool)
    (hx : x.length = n) :
    runList (clauseLayers C n) 0 x = if C.eval (listAssign x) = true then 1 else 0 := by
  have h := runList_clauseLayers C x n (by omega)
  rw [List.take_of_length_le (by omega)] at h
  rw [h]
  have heq : clausePrefixSat C x n = C.eval (listAssign x) := by
    simp only [clausePrefixSat, PNP.PigeonholeTreeResolution.Clause.eval,
      PNP.PigeonholeTreeResolution.Lit.eval, listAssign]
    congr 1
    funext l
    simp [l.var.isLt]
  rw [heq]

/-- INW-generated assignments satisfy every clause on `2 ^ k` variables with nearly the uniform
probability: the difference is at most `inwErr T.lam 2 k`. -/
theorem inw94_fools_clause {Lab : ℕ → Type} [∀ k, Fintype (Lab k)] [∀ k, Nonempty (Lab k)]
    (T : INWTower Bool Lab) (k : ℕ) (C : PNP.PigeonholeTreeResolution.Clause (2 ^ k)) :
    |avg (fun z => boolReal (C.eval (listAssign (Word.toList (inwGen T k z)))))
      - avg (fun v : List.Vector Bool (2 ^ k) => boolReal (C.eval (listAssign v.toList)))|
        ≤ inwErr T.lam 2 k := by
  have h := inw94_fools_layered_robp T k (clauseLayers C (2 ^ k))
    (by simp [clauseLayers]) 0 {1}
  have key : ∀ y : List Bool, y.length = 2 ^ k →
      (if runList (clauseLayers C (2 ^ k)) 0 y ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0)
        = boolReal (C.eval (listAssign y)) := by
    intro y hy
    rw [clause_robp C y hy]
    cases C.eval (listAssign y) <;> simp [boolReal]
  have e1 : (fun z => (if runList (clauseLayers C (2 ^ k)) 0 (Word.toList (inwGen T k z))
      ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0))
      = fun z => boolReal (C.eval (listAssign (Word.toList (inwGen T k z)))) := by
    funext z
    exact key _ (Word.toList_length _)
  have e2 : (fun v : List.Vector Bool (2 ^ k) => (if runList (clauseLayers C (2 ^ k)) 0 v.toList
      ∈ ({1} : Finset (Fin 2)) then (1 : ℝ) else 0))
      = fun v => boolReal (C.eval (listAssign v.toList)) := by
    funext v
    exact key _ v.toList_length
  rw [e1, e2] at h
  exact h

end ClauseBridge

section Atlas

/-- **Pillar 1: explicit spectral expanders.** For all `m` and `t`, the AGHP Cayley graph on
`2 ^ m` vertices with `ℓ = Nat.log 2 m + 1 + t` is a spectral expander with
`lam = (m - 1) / 2 ^ ℓ ≤ 2 ^ (-t)`, and every spectral expander has the corresponding mixing
property. -/
theorem inw94_expander_pillar :
    (∀ m t : ℕ, IsSpectral (cubeExpander m (Nat.log 2 m + 1 + t))
        (((m - 1 : ℕ) : ℝ) / 2 ^ (Nat.log 2 m + 1 + t)) ∧
      ((m - 1 : ℕ) : ℝ) / 2 ^ (Nat.log 2 m + 1 + t) ≤ 1 / 2 ^ t) ∧
    (∀ (V L : Type) [Fintype V] [Fintype L] [Nonempty V] [Nonempty L]
      (G : LabelledGraph V L) (lam : ℝ), IsSpectral G lam → HasMixing G lam) :=
  ⟨fun m t => ⟨(exists_cube_expander_small_lambda m t).1,
    (exists_cube_expander_small_lambda m t).2.1⟩,
    fun _ _ _ _ _ _ _ _ h => expander_mixing_lemma h⟩

/-- **Pillar 2: the INW composition lemma** with constant `lam * w` in the max-row `L₁` norm. -/
theorem inw94_composition_pillar :
    ∀ (w : ℕ) (X L : Type) [Fintype X] [Fintype L] [Nonempty X] (G : LabelledGraph X L)
      (lam : ℝ) (A B : X → Matrix (Fin w) (Fin w) ℝ), HasMixing G lam → 0 ≤ lam →
      (∀ x, IsStochastic (A x)) → (∀ x, IsStochastic (B x)) →
      RowL1Le (edgeMat G A B - avgMat A * avgMat B) (lam * w) :=
  fun _ _ _ _ _ _ _ _ A B hG hlam hA hB => inw_one_step_error hG hlam A B hA hB

/-- **Pillar 3: fooling theorems.** The explicit generator fools width-`w ≤ 2 ^ c` programs of
length `2 ^ k` within `2 ^ (-e)`, its seed length is `O(log² n)` in the polynomial regime, and
the exhaustive-enumeration estimate decides every bounded-error program. -/
theorem inw94_fooling_pillar :
    (∀ (b k c e w : ℕ) (P : Prog w (Block b) k) (s : Fin w) (acc : Finset (Fin w)),
      w ≤ 2 ^ c →
      |genAccept (concreteTower b (inwEll_ne_zero b k c e)) k P s acc - uniAccept P s acc|
        ≤ 1 / 2 ^ e) ∧
    (∀ C b k c e : ℕ, b ≤ C * (k + 1) → c ≤ C * (k + 1) → e ≤ C * (k + 1) →
      inwSeedBits b k c e ≤ (25 * C + 30) * (k + 1) ^ 2) ∧
    (∀ (b k c w : ℕ) (P : Prog w (Block b) k) (s : Fin w) (acc : Finset (Fin w)),
      w ≤ 2 ^ c → 2 / 3 ≤ uniAccept P s acc →
        1 / 2 < genAccept (concreteTower b (inwEll_ne_zero b k c 3)) k P s acc) ∧
    (∀ (b k c w : ℕ) (P : Prog w (Block b) k) (s : Fin w) (acc : Finset (Fin w)),
      w ≤ 2 ^ c → uniAccept P s acc ≤ 1 / 3 →
        genAccept (concreteTower b (inwEll_ne_zero b k c 3)) k P s acc < 1 / 2) :=
  ⟨fun b k c e w P s acc hw => (inw94_fools_robp_explicit b k c e w hw P s acc).1,
    fun C b k c e hb hc he => inwSeedBits_le_sq C b k c e hb hc he,
    fun b k c w P s acc hw hu => (inw94_rl_deterministic_space_sim b k c w hw P s acc).2.2.1 hu,
    fun b k c w P s acc hw hu => (inw94_rl_deterministic_space_sim b k c w hw P s acc).2.2.2 hu⟩

/-- **Pillar 4: bridges** to `HardnessVsRandomnessNW`, `TreeEvalCatalyticSpace`,
`SelfReduciblePSPACE`, and `RegularResAndROBP`. (The bridge to `DeterministicQueryLiftingCore`
is `detComm_fooled_by_inw_halves`.) -/
theorem inw94_bridge_pillar :
    (∀ (k c e w : ℕ) (layers : List (Layer w (Block 1))) (s : Fin w) (acc : Finset (Fin w))
      (invEps : ℕ), w ≤ 2 ^ c → layers.length = 2 ^ k → invEps < 2 ^ e →
      ¬ PNP.HardnessVsRandomnessNW.DistinguishesWithInvAdv (inwSeedBits 1 k c e) (2 ^ k)
        (inwBitGen k c e) (robpTest layers s acc) invEps) ∧
    (∀ (Sym : Type) (w k : ℕ) (P : Prog w Sym k) (x : Word Sym k),
      (PNP.TreeEvalCatalyticSpace.pebbleRun (robpTree P x) ⟨[], 0⟩).maxRegs ≤ k + 1) ∧
    (∀ (k : ℕ) (qs : List Bool) (x : Word Bool k), qs.length = k →
      wordQBF k qs x = PNP.SelfReduciblePSPACE.evalQBFGen qs (lsbLookup x)) ∧
    (∀ (n : ℕ) (C : PNP.PigeonholeTreeResolution.Clause n) (x : List Bool), x.length = n →
      runList (clauseLayers C n) 0 x = if C.eval (listAssign x) = true then 1 else 0) :=
  ⟨fun k c e w layers s acc invEps hw hl hinv =>
      inwBitGen_not_distinguished k c e w hw layers hl s acc invEps hinv,
    fun _ _ _ P x => (robp_pebbling_registers P x).2,
    fun k qs x hq => wordQBF_eq_evalQBFGen k qs hq x,
    fun _ C x hx => clause_robp C x hx⟩

/-- **Capstone: the INW (1994) expander-walk space-bounded PRG atlas.** The conjunction of the
expander pillar, the composition-lemma pillar, the fooling pillar, and the bridge pillar. -/
theorem expander_space_prg_inw94_atlas :
    ((∀ m t : ℕ, IsSpectral (cubeExpander m (Nat.log 2 m + 1 + t))
        (((m - 1 : ℕ) : ℝ) / 2 ^ (Nat.log 2 m + 1 + t)) ∧
      ((m - 1 : ℕ) : ℝ) / 2 ^ (Nat.log 2 m + 1 + t) ≤ 1 / 2 ^ t) ∧
    (∀ (V L : Type) [Fintype V] [Fintype L] [Nonempty V] [Nonempty L]
      (G : LabelledGraph V L) (lam : ℝ), IsSpectral G lam → HasMixing G lam)) ∧
    (∀ (w : ℕ) (X L : Type) [Fintype X] [Fintype L] [Nonempty X] (G : LabelledGraph X L)
      (lam : ℝ) (A B : X → Matrix (Fin w) (Fin w) ℝ), HasMixing G lam → 0 ≤ lam →
      (∀ x, IsStochastic (A x)) → (∀ x, IsStochastic (B x)) →
      RowL1Le (edgeMat G A B - avgMat A * avgMat B) (lam * w)) ∧
    (∀ (b k c e w : ℕ) (P : Prog w (Block b) k) (s : Fin w) (acc : Finset (Fin w)),
      w ≤ 2 ^ c →
      |genAccept (concreteTower b (inwEll_ne_zero b k c e)) k P s acc - uniAccept P s acc|
        ≤ 1 / 2 ^ e) ∧
    (∀ (k c e w : ℕ) (layers : List (Layer w (Block 1))) (s : Fin w) (acc : Finset (Fin w))
      (invEps : ℕ), w ≤ 2 ^ c → layers.length = 2 ^ k → invEps < 2 ^ e →
      ¬ PNP.HardnessVsRandomnessNW.DistinguishesWithInvAdv (inwSeedBits 1 k c e) (2 ^ k)
        (inwBitGen k c e) (robpTest layers s acc) invEps) :=
  ⟨inw94_expander_pillar, inw94_composition_pillar, inw94_fooling_pillar.1,
    inw94_bridge_pillar.1⟩

end Atlas

end PNP.ExpanderSpacePRGINW94Atlas
