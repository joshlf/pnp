/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeterministicQueryLiftingCore
import PNP.QueryTFNPProofComplexityResBridge
import PNP.TreeCPCommunicationCore

/-!
# Degree-`k` Threshold Proofs `Th(k)` and Communication Proof Systems `T^{cc}`, `R^{cc}`

This module sets up the semantic proof systems studied by Beame, Huynh, and Pitassi
(*Hardness Amplification in Proof Complexity*, STOC 2010) and proves the generic
proof-to-protocol simulations on which their lower bounds rest.

1. **Degree-`k` polynomial threshold lines (`Poly`, `polyLine`, `IsThLine`):** a line is
   `p(x) ≥ 0` for a multilinear integer polynomial `p` given as a list of weighted monomials;
   `IsThLine k W ℓ` says that `ℓ` is such a line of degree `≤ k` and total weight `≤ W`.
2. **Abstract communication models (`CommModel`):** a protocol type with evaluation, cost,
   constant protocols, and Boolean sequential composition. Two instances are provided:
   two-party deterministic protocols (`detModel`, built on
   `PNP.DeterministicQueryLiftingCore.DetCommProtocol`) and `k`-party number-on-forehead
   protocols (`NOFProtocol`, `nofModel`).
3. **Semantic tree-like proofs (`SemTree`):** binary trees of semantic lines whose leaves are
   axioms (tagged by index) or hypothesis leaves, with unary and binary semantic inferences.
   Rank is depth and size is the number of nodes. Soundness (`semTree_sound`) holds for every
   valid tree; `thK_sound`, `tcc_sound`, and `rcc_sound` specialize it to the systems
   - `ThKRefutation k W` (every derived line is a degree-`≤ k` threshold line),
   - `TccRefutation M c e` (every line is computable at cost `≤ c` in model `M`, except
     axiom `e`, which may be expensive),
   - `RccRefutation M c` (each binary inference has a cost-`≤ c` protocol locating a
     falsified premise).
4. **Embeddings:** `tcc_embeds_into_rcc`; the party-partition embedding
   `thK_embeds_into_tcc` of degree-`(k - 1)` threshold proofs into `k`-party NOF proofs of cost
   `k * b` whenever `2 W < 2 ^ b`; the two-party degree-`1` protocol `th1_detComm_hasCost`;
   degree/weight monotonicity `thKRefutation_mono`; and the size-preserving embedding of
   tree-like Cutting Planes into tree-like `Th(1)` (`treeCP_embeds_into_treeTh1`).
5. **Proof-to-protocol simulations:** `rcc_rank_protocol` turns a depth-`d` `R^{cc}`
   refutation into a protocol of cost `c * d` for the falsified-axiom search problem, and
   `tcc_size_protocol` turns a tree-like `T^{cc}` refutation with `L` axiom leaves into a
   protocol of cost `c * (t + 3)` whenever `2 ^ t * L ≤ 3 ^ t` (a balanced
   tree-separator argument in the style of Impagliazzo, Pitassi, and Urquhart).
6. **Tree resolution rank versus decision trees (`treeRes_rank_eq_dt_depth`).**

## References

- Paul Beame, Trinh Huynh, and Toniann Pitassi, *Hardness amplification in proof complexity*,
  STOC 2010, pp. 87–96, `doi:10.1145/1806689.1806703`.
- Russell Impagliazzo, Toniann Pitassi, and Alasdair Urquhart, *Upper and lower bounds for
  tree-like cutting planes proofs*, LICS 1994.
- Toniann Pitassi and Nathan Segerlind, *Exponential lower bounds and integrality gaps for
  tree-like Lovász–Schrijver procedures*, SIAM J. Comput. 41(1):128–159, 2012.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.DegreeKThresholdAndCCProofCore

open PNP.FiniteSearch (Assignment)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_comm
  intSum_congr intSum_ite_eq_of_nodup_mem)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasRelDTDepth hasRelDTDepth_iff_solvesDT)
open PNP.PigeonholeTreeResolution (CNF Clause Lit TreeResProof nodup_length_le_of_subset)

/-! ## Section 1: Multilinear Polynomial Threshold Lines -/

/-- A multilinear monomial over variables `V`, given as the list of its variables. -/
abbrev Monomial (V : Type) := List V

/-- A multilinear integer polynomial over `V`: a list of `(coefficient, monomial)` terms. -/
abbrev Poly (V : Type) := List (Int × Monomial V)

/-- Value of a monomial at a Boolean point: `1` if every variable is true, else `0`. -/
def monoEval {V : Type} (mo : Monomial V) (σ : V → Bool) : Int :=
  if mo.all σ then 1 else 0

/-- Value of a polynomial at a Boolean point. -/
def polyEval {V : Type} (p : Poly V) (σ : V → Bool) : Int :=
  intSum p (fun t => t.1 * monoEval t.2 σ)

/-- The threshold line `p(σ) ≥ 0` as a Boolean predicate. -/
def polyLine {V : Type} (p : Poly V) (σ : V → Bool) : Bool :=
  decide (0 ≤ polyEval p σ)

/-- Total weight of a polynomial: the sum of the absolute values of its coefficients. -/
def polyWeight {V : Type} : Poly V → Nat
  | [] => 0
  | t :: p => t.1.natAbs + polyWeight p

/-- Every monomial of `p` has at most `k` variables. -/
def DegLe {V : Type} (k : Nat) (p : Poly V) : Prop :=
  ∀ t ∈ p, t.2.length ≤ k

/-- `ℓ` is a degree-`≤ k`, weight-`≤ W` polynomial threshold line. -/
def IsThLine {V : Type} (k W : Nat) (ℓ : (V → Bool) → Bool) : Prop :=
  ∃ p : Poly V, DegLe k p ∧ polyWeight p ≤ W ∧ ∀ σ, ℓ σ = polyLine p σ

/-- Monomial values agree on two points that agree on the monomial's variables. -/
theorem monoEval_congr {V : Type} {mo : Monomial V} {σ τ : V → Bool}
    (h : ∀ v ∈ mo, σ v = τ v) : monoEval mo σ = monoEval mo τ := by
  have hall : mo.all σ = mo.all τ := by
    induction mo with
    | nil => rfl
    | cons v vs ih =>
        simp only [List.all_cons]
        rw [h v List.mem_cons_self, ih (fun w hw => h w (List.mem_cons_of_mem v hw))]
  simp only [monoEval, hall]

/-- A coefficient times a `0/1` monomial value lies between `-|c|` and `|c|`. -/
theorem coeff_mul_mono_bounds {V : Type} (c : Int) (mo : Monomial V) (σ : V → Bool) :
    -(c.natAbs : Int) ≤ c * monoEval mo σ ∧ c * monoEval mo σ ≤ c.natAbs := by
  have hc := Int.natAbs_eq c
  unfold monoEval
  split <;> rcases hc with hc | hc <;> omega

/-- Any sum of terms bounded by the coefficient magnitudes is bounded by the total weight. -/
theorem intSum_weight_bounds {V : Type} (p : Poly V) (f : Int × Monomial V → Int)
    (hf : ∀ t ∈ p, -(t.1.natAbs : Int) ≤ f t ∧ f t ≤ t.1.natAbs) :
    -(polyWeight p : Int) ≤ intSum p f ∧ intSum p f ≤ polyWeight p := by
  induction p with
  | nil => simp [polyWeight]
  | cons t p ih =>
      have ht := hf t List.mem_cons_self
      have hp := ih (fun s hs => hf s (List.mem_cons_of_mem t hs))
      simp only [intSum_cons, polyWeight, Int.natCast_add]
      omega

/-- Threshold lines are monotone in the degree and weight bounds. -/
theorem isThLine_mono {V : Type} {k k' W W' : Nat} {ℓ : (V → Bool) → Bool}
    (hk : k ≤ k') (hW : W ≤ W') (h : IsThLine k W ℓ) : IsThLine k' W' ℓ := by
  obtain ⟨p, hdeg, hw, hsem⟩ := h
  exact ⟨p, fun t ht => Nat.le_trans (hdeg t ht) hk, Nat.le_trans hw hW, hsem⟩

/-- The contradictory line `-1 ≥ 0` is a degree-`0`, weight-`1` threshold line. -/
theorem isThLine_false {V : Type} (k : Nat) : IsThLine (V := V) k 1 (fun _ => false) := by
  refine ⟨[(-1, [])], fun t ht => ?_, by simp [polyWeight], fun σ => ?_⟩
  · simp only [List.mem_singleton] at ht
    subst ht
    exact Nat.zero_le k
  · simp [polyLine, polyEval, monoEval]

/-! ## Section 2: Abstract Communication Models -/

/-- An abstract communication model on inputs `I`: protocols with outputs in any type, their
evaluation and cost, cost-`0` constant protocols, and sequential composition after a Boolean
sub-protocol whose cost is additive. -/
structure CommModel (I : Type) where
  -- Protocols with output type `α`.
  Proto : Type → Type
  -- Output of a protocol on an input.
  eval : {α : Type} → Proto α → I → α
  -- Worst-case communication cost.
  cost : {α : Type} → Proto α → Nat
  -- The protocol that communicates nothing and outputs a constant.
  pure : {α : Type} → α → Proto α
  -- Run a Boolean protocol, then continue according to its output.
  bindB : {α : Type} → Proto Bool → (Bool → Proto α) → Proto α
  eval_pure : ∀ {α : Type} (a : α) (i : I), eval (pure a) i = a
  cost_pure : ∀ {α : Type} (a : α), cost (pure a) = 0
  eval_bindB : ∀ {α : Type} (p : Proto Bool) (k : Bool → Proto α) (i : I),
    eval (bindB p k) i = eval (k (eval p i)) i
  cost_bindB : ∀ {α : Type} (p : Proto Bool) (k : Bool → Proto α),
    cost (bindB p k) ≤ cost p + max (cost (k false)) (cost (k true))

/-- The Boolean function `f` is computable at cost `≤ c` in model `M`. -/
def CommModel.HasCost {I : Type} (M : CommModel I) (f : I → Bool) (c : Nat) : Prop :=
  ∃ π : M.Proto Bool, M.cost π ≤ c ∧ ∀ i, M.eval π i = f i

/-- Cost bounds transfer along pointwise equality and a larger budget. -/
theorem CommModel.HasCost.congr {I : Type} {M : CommModel I} {f g : I → Bool} {c c' : Nat}
    (h : M.HasCost f c) (hfg : ∀ i, f i = g i) (hc : c ≤ c') : M.HasCost g c' := by
  obtain ⟨π, hπc, hπ⟩ := h
  exact ⟨π, Nat.le_trans hπc hc, fun i => (hπ i).trans (hfg i)⟩

/-- Constant functions cost nothing. -/
theorem CommModel.hasCost_const {I : Type} (M : CommModel I) (b : Bool) (c : Nat) :
    M.HasCost (fun _ => b) c :=
  ⟨M.pure b, by rw [M.cost_pure]; exact Nat.zero_le c, fun i => M.eval_pure b i⟩

/-- Negation is free. -/
theorem CommModel.HasCost.not {I : Type} {M : CommModel I} {f : I → Bool} {c : Nat}
    (h : M.HasCost f c) : M.HasCost (fun i => !f i) c := by
  obtain ⟨π, hπc, hπ⟩ := h
  refine ⟨M.bindB π (fun b => M.pure (!b)), ?_, fun i => ?_⟩
  · have hb := M.cost_bindB π (fun b => M.pure (!b))
    simp only [M.cost_pure, Nat.max_self, Nat.add_zero] at hb
    exact Nat.le_trans hb hπc
  · rw [M.eval_bindB, M.eval_pure, hπ]

/-! ### Two-party deterministic protocols -/

/-- Sequential composition of two-party protocols after a Boolean protocol. -/
def detBind {X Y α : Type} :
    DetCommProtocol X Y Bool → (Bool → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | .leaf b, k => k b
  | .alice f l r, k => .alice f (detBind l k) (detBind r k)
  | .bob g l r, k => .bob g (detBind l k) (detBind r k)

/-- Evaluation of `detBind`. -/
theorem detBind_eval {X Y α : Type} (p : DetCommProtocol X Y Bool)
    (k : Bool → DetCommProtocol X Y α) (x : X) (y : Y) :
    (detBind p k).eval x y = (k (p.eval x y)).eval x y := by
  induction p with
  | leaf b => rfl
  | alice f l r ihl ihr =>
      simp only [detBind, DetCommProtocol.eval]
      cases f x <;> simp [ihl, ihr]
  | bob g l r ihl ihr =>
      simp only [detBind, DetCommProtocol.eval]
      cases g y <;> simp [ihl, ihr]

/-- Cost of `detBind` is additive. -/
theorem detBind_cost {X Y α : Type} (p : DetCommProtocol X Y Bool)
    (k : Bool → DetCommProtocol X Y α) :
    (detBind p k).ccCost ≤ p.ccCost + max (k false).ccCost (k true).ccCost := by
  induction p with
  | leaf b => cases b <;> simp [detBind, DetCommProtocol.ccCost]
  | alice f l r ihl ihr =>
      simp only [detBind, DetCommProtocol.ccCost]
      omega
  | bob g l r ihl ihr =>
      simp only [detBind, DetCommProtocol.ccCost]
      omega

/-- Post-processing of outputs, which costs nothing. -/
def detMap {X Y α β : Type} (f : α → β) : DetCommProtocol X Y α → DetCommProtocol X Y β
  | .leaf a => .leaf (f a)
  | .alice g l r => .alice g (detMap f l) (detMap f r)
  | .bob g l r => .bob g (detMap f l) (detMap f r)

/-- Evaluation of `detMap`. -/
theorem detMap_eval {X Y α β : Type} (f : α → β) (p : DetCommProtocol X Y α) (x : X) (y : Y) :
    (detMap f p).eval x y = f (p.eval x y) := by
  induction p with
  | leaf a => rfl
  | alice g l r ihl ihr =>
      simp only [detMap, DetCommProtocol.eval]
      cases g x <;> simp [ihl, ihr]
  | bob g l r ihl ihr =>
      simp only [detMap, DetCommProtocol.eval]
      cases g y <;> simp [ihl, ihr]

/-- `detMap` preserves cost. -/
theorem detMap_cost {X Y α β : Type} (f : α → β) (p : DetCommProtocol X Y α) :
    (detMap f p).ccCost = p.ccCost := by
  induction p with
  | leaf a => rfl
  | alice g l r ihl ihr => simp only [detMap, DetCommProtocol.ccCost, ihl, ihr]
  | bob g l r ihl ihr => simp only [detMap, DetCommProtocol.ccCost, ihl, ihr]

/-- Two-party deterministic protocols on `X × Y` as a communication model. -/
def detModel (X Y : Type) : CommModel (X × Y) where
  Proto α := DetCommProtocol X Y α
  eval π i := π.eval i.1 i.2
  cost π := π.ccCost
  pure a := .leaf a
  bindB := detBind
  eval_pure _ _ := rfl
  cost_pure _ := rfl
  eval_bindB p k i := detBind_eval p k i.1 i.2
  cost_bindB p k := detBind_cost p k

/-- Splitting `a % 2 ^ (j + 1)` according to bit `j`. -/
theorem mod_two_pow_succ_split (a j : Nat) :
    a % 2 ^ (j + 1) = a % 2 ^ j + (if a.testBit j then 2 ^ j else 0) := by
  have hdiv : (a / 2 ^ j) % 2 = if Nat.testBit a j then 1 else 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h2 : (a / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases h1 : (a / 2 ^ j) % 2 = 1
    · simp [h1]
    · have h0 : (a / 2 ^ j) % 2 = 0 := by omega
      simp [h0]
  have hsplit : a % 2 ^ (j + 1) = a % 2 ^ j + 2 ^ j * ((a / 2 ^ j) % 2) := by
    have hdm := (Nat.div_add_mod (a % 2 ^ (j + 1)) (2 ^ j)).symm
    have hmod : (a % 2 ^ (j + 1)) % 2 ^ j = a % 2 ^ j := by
      rw [Nat.pow_succ]
      exact Nat.mod_mod_of_dvd _ (dvd_mul_right (2 ^ j) 2)
    have hdiv' : (a % 2 ^ (j + 1)) / 2 ^ j = (a / 2 ^ j) % 2 := by
      rw [Nat.pow_succ]
      exact Nat.mod_mul_right_div_self a (2 ^ j) 2
    rw [hdiv', hmod, Nat.add_comm (2 ^ j * (a / 2 ^ j % 2))] at hdm
    exact hdm
  rw [hsplit, hdiv]
  cases Nat.testBit a j <;> simp

/-- Alice announces the low `j` bits of `f x`, then the protocol continues with the received
value. -/
def aliceSend {X Y α : Type} (f : X → Nat) :
    Nat → (Nat → DetCommProtocol X Y α) → DetCommProtocol X Y α
  | 0, k => k 0
  | j + 1, k =>
      .alice (fun x => Nat.testBit (f x) j) (aliceSend f j k)
        (aliceSend f j (fun low => k (2 ^ j + low)))

/-- Evaluation of `aliceSend`: the continuation receives `f x % 2 ^ j`. -/
theorem aliceSend_eval {X Y α : Type} (f : X → Nat) (x : X) (y : Y) :
    ∀ (j : Nat) (k : Nat → DetCommProtocol X Y α),
      (aliceSend f j k).eval x y = (k (f x % 2 ^ j)).eval x y
  | 0, k => by simp [aliceSend, Nat.mod_one]
  | j + 1, k => by
      simp only [aliceSend, DetCommProtocol.eval]
      rw [mod_two_pow_succ_split]
      cases htb : Nat.testBit (f x) j
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact aliceSend_eval f x y j k
      · simp only [↓reduceIte]
        rw [aliceSend_eval f x y j (fun low => k (2 ^ j + low)), Nat.add_comm]

/-- Cost of `aliceSend`. -/
theorem aliceSend_cost {X Y α : Type} (f : X → Nat) :
    ∀ (j : Nat) (k : Nat → DetCommProtocol X Y α) (C : Nat),
      (∀ v, (k v).ccCost ≤ C) → (aliceSend f j k).ccCost ≤ j + C
  | 0, k, C, h => by simpa [aliceSend] using h 0
  | j + 1, k, C, h => by
      simp only [aliceSend, DetCommProtocol.ccCost]
      have hl := aliceSend_cost f j k C h
      have hr := aliceSend_cost f j (fun low => k (2 ^ j + low)) C (fun v => h _)
      omega

/-! ### `k`-party number-on-forehead protocols -/

/-- A `k`-party number-on-forehead protocol on inputs `(i : Fin k) → X i`: when party `j`
speaks, its bit may depend on every input except its own. -/
inductive NOFProtocol (k : Nat) (X : Fin k → Type) (α : Type) where
  | leaf (a : α)
  | speak (j : Fin k) (f : ((i : Fin k) → i ≠ j → X i) → Bool) (l r : NOFProtocol k X α)

/-- Execute a number-on-forehead protocol. -/
def NOFProtocol.eval {k : Nat} {X : Fin k → Type} {α : Type} :
    NOFProtocol k X α → ((i : Fin k) → X i) → α
  | .leaf a, _ => a
  | .speak _ f l r, x => if f (fun i _ => x i) then r.eval x else l.eval x

/-- Worst-case number of bits broadcast. -/
def NOFProtocol.cost {k : Nat} {X : Fin k → Type} {α : Type} : NOFProtocol k X α → Nat
  | .leaf _ => 0
  | .speak _ _ l r => max l.cost r.cost + 1

/-- Sequential composition of NOF protocols. -/
def nofBind {k : Nat} {X : Fin k → Type} {α : Type} :
    NOFProtocol k X Bool → (Bool → NOFProtocol k X α) → NOFProtocol k X α
  | .leaf b, c => c b
  | .speak j f l r, c => .speak j f (nofBind l c) (nofBind r c)

/-- Evaluation of `nofBind`. -/
theorem nofBind_eval {k : Nat} {X : Fin k → Type} {α : Type} (p : NOFProtocol k X Bool)
    (c : Bool → NOFProtocol k X α) (x : (i : Fin k) → X i) :
    (nofBind p c).eval x = (c (p.eval x)).eval x := by
  induction p with
  | leaf b => rfl
  | speak j f l r ihl ihr =>
      simp only [nofBind, NOFProtocol.eval]
      cases f (fun i _ => x i) <;> simp [ihl, ihr]

/-- Cost of `nofBind` is additive. -/
theorem nofBind_cost {k : Nat} {X : Fin k → Type} {α : Type} (p : NOFProtocol k X Bool)
    (c : Bool → NOFProtocol k X α) :
    (nofBind p c).cost ≤ p.cost + max (c false).cost (c true).cost := by
  induction p with
  | leaf b => cases b <;> simp [nofBind, NOFProtocol.cost]
  | speak j f l r ihl ihr =>
      simp only [nofBind, NOFProtocol.cost]
      omega

/-- `k`-party number-on-forehead protocols as a communication model. -/
def nofModel (k : Nat) (X : Fin k → Type) : CommModel ((i : Fin k) → X i) where
  Proto α := NOFProtocol k X α
  eval π x := π.eval x
  cost π := π.cost
  pure a := .leaf a
  bindB := nofBind
  eval_pure _ _ := rfl
  cost_pure _ := rfl
  eval_bindB p c x := nofBind_eval p c x
  cost_bindB p c := nofBind_cost p c

/-- Party `j` announces the low `n` bits of `f` applied to its view. -/
def nofSend {k : Nat} {X : Fin k → Type} {α : Type} (j : Fin k)
    (f : ((i : Fin k) → i ≠ j → X i) → Nat) :
    Nat → (Nat → NOFProtocol k X α) → NOFProtocol k X α
  | 0, c => c 0
  | n + 1, c =>
      .speak j (fun w => Nat.testBit (f w) n) (nofSend j f n c)
        (nofSend j f n (fun low => c (2 ^ n + low)))

/-- Evaluation of `nofSend`. -/
theorem nofSend_eval {k : Nat} {X : Fin k → Type} {α : Type} (j : Fin k)
    (f : ((i : Fin k) → i ≠ j → X i) → Nat) (x : (i : Fin k) → X i) :
    ∀ (n : Nat) (c : Nat → NOFProtocol k X α),
      (nofSend j f n c).eval x = (c (f (fun i _ => x i) % 2 ^ n)).eval x
  | 0, c => by simp [nofSend, Nat.mod_one]
  | n + 1, c => by
      simp only [nofSend, NOFProtocol.eval]
      rw [mod_two_pow_succ_split]
      cases htb : Nat.testBit (f (fun i _ => x i)) n
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact nofSend_eval j f x n c
      · simp only [↓reduceIte]
        rw [nofSend_eval j f x n (fun low => c (2 ^ n + low)), Nat.add_comm]

/-- Cost of `nofSend`. -/
theorem nofSend_cost {k : Nat} {X : Fin k → Type} {α : Type} (j : Fin k)
    (f : ((i : Fin k) → i ≠ j → X i) → Nat) :
    ∀ (n : Nat) (c : Nat → NOFProtocol k X α) (C : Nat),
      (∀ v, (c v).cost ≤ C) → (nofSend j f n c).cost ≤ n + C
  | 0, c, C, h => by simpa [nofSend] using h 0
  | n + 1, c, C, h => by
      simp only [nofSend, NOFProtocol.cost]
      have hl := nofSend_cost j f n c C h
      have hr := nofSend_cost j f n (fun low => c (2 ^ n + low)) C (fun v => h _)
      omega

/-! ## Section 3: Semantic Tree-Like Proofs -/

/-- A tree-like semantic derivation over inputs `I`. Every node carries its line. A leaf is an
axiom occurrence (`tag = some i`) or a hypothesis leaf (`tag = none`); inner nodes are
semantic inferences from one or two premises. -/
inductive SemTree (I : Type) where
  | leaf (tag : Option Nat) (line : I → Bool)
  | node1 (line : I → Bool) (t : SemTree I)
  | node2 (line : I → Bool) (l r : SemTree I)

namespace SemTree

variable {I : Type}

/-- The line derived at the root. -/
def line : SemTree I → I → Bool
  | .leaf _ ℓ => ℓ
  | .node1 ℓ _ => ℓ
  | .node2 ℓ _ _ => ℓ

/-- Depth (rank) of the derivation. -/
def depth : SemTree I → Nat
  | .leaf _ _ => 0
  | .node1 _ t => t.depth + 1
  | .node2 _ l r => max l.depth r.depth + 1

/-- Number of nodes. -/
def size : SemTree I → Nat
  | .leaf _ _ => 1
  | .node1 _ t => t.size + 1
  | .node2 _ l r => l.size + r.size + 1

/-- Number of axiom leaves. -/
def axLeaves : SemTree I → Nat
  | .leaf (some _) _ => 1
  | .leaf none _ => 0
  | .node1 _ t => t.axLeaves
  | .node2 _ l r => l.axLeaves + r.axLeaves

/-- The axiom leaves, as `(index, line)` pairs, from left to right. -/
def axList : SemTree I → List (Nat × (I → Bool))
  | .leaf (some i) ℓ => [(i, ℓ)]
  | .leaf none _ => []
  | .node1 _ t => t.axList
  | .node2 _ l r => l.axList ++ r.axList

/-- The axiom list has one entry per axiom leaf. -/
theorem axList_length : ∀ T : SemTree I, T.axList.length = T.axLeaves
  | .leaf (some _) _ => rfl
  | .leaf none _ => rfl
  | .node1 _ t => axList_length t
  | .node2 _ l r => by simp [axList, axLeaves, axList_length l, axList_length r]

/-- Axiom leaves are leaves: there are at most as many as nodes. -/
theorem axLeaves_le_size : ∀ T : SemTree I, T.axLeaves ≤ T.size
  | .leaf (some _) _ => Nat.le_refl 1
  | .leaf none _ => Nat.zero_le 1
  | .node1 _ t => by have := axLeaves_le_size t; simp only [axLeaves, size]; omega
  | .node2 _ l r => by
      have := axLeaves_le_size l
      have := axLeaves_le_size r
      simp only [axLeaves, size]; omega

end SemTree

/-- The `i`-th axiom of `Φ` (the constant-true line when out of range). -/
def axLine {I : Type} (Φ : List (I → Bool)) (i : Nat) : I → Bool :=
  Φ[i]?.getD (fun _ => true)

/-- Axiom `i` of `Φ` exists and is falsified at `x`. -/
def AxFalse {I : Type} (Φ : List (I → Bool)) (x : I) (i : Nat) : Prop :=
  i < Φ.length ∧ axLine Φ i x = false

namespace SemTree

variable {I : Type}

/-- Local validity: axiom leaves carry exactly their axiom and inferences are semantically
sound. -/
def Valid (Φ : List (I → Bool)) : SemTree I → Prop
  | .leaf (some i) ℓ => i < Φ.length ∧ ∀ x, ℓ x = axLine Φ i x
  | .leaf none _ => True
  | .node1 ℓ t => t.Valid Φ ∧ ∀ x, t.line x = true → ℓ x = true
  | .node2 ℓ l r => l.Valid Φ ∧ r.Valid Φ ∧ ∀ x, l.line x = true → r.line x = true → ℓ x = true

/-- Every hypothesis leaf is true at `x`. -/
def HypsTrue (x : I) : SemTree I → Prop
  | .leaf (some _) _ => True
  | .leaf none ℓ => ℓ x = true
  | .node1 _ t => t.HypsTrue x
  | .node2 _ l r => l.HypsTrue x ∧ r.HypsTrue x

/-- Every non-axiom line (inner nodes and hypothesis leaves) satisfies `P`. -/
def NonAxLines (P : (I → Bool) → Prop) : SemTree I → Prop
  | .leaf (some _) _ => True
  | .leaf none ℓ => P ℓ
  | .node1 ℓ t => P ℓ ∧ t.NonAxLines P
  | .node2 ℓ l r => P ℓ ∧ l.NonAxLines P ∧ r.NonAxLines P

/-- Monotonicity of `NonAxLines` in the predicate. -/
theorem NonAxLines.mono {P Q : (I → Bool) → Prop} (hPQ : ∀ ℓ, P ℓ → Q ℓ) :
    ∀ {T : SemTree I}, T.NonAxLines P → T.NonAxLines Q
  | .leaf (some _) _, _ => trivial
  | .leaf none _, h => hPQ _ h
  | .node1 _ t, h => ⟨hPQ _ h.1, NonAxLines.mono hPQ (T := t) h.2⟩
  | .node2 _ l r, h => ⟨hPQ _ h.1, NonAxLines.mono hPQ (T := l) h.2.1,
      NonAxLines.mono hPQ (T := r) h.2.2⟩

/-- **Generic soundness:** in a valid tree whose hypotheses hold at `x`, a root falsified at `x`
forces some axiom leaf `(i, ℓ)` with `ℓ x = false`, and then axiom `i` is falsified at `x`. -/
theorem exists_false_axLeaf {Φ : List (I → Bool)} (x : I) :
    ∀ T : SemTree I, T.Valid Φ → T.HypsTrue x → T.line x = false →
      ∃ e ∈ T.axList, e.2 x = false ∧ AxFalse Φ x e.1
  | .leaf (some i) ℓ, hv, _, hl => by
      refine ⟨(i, ℓ), List.mem_singleton_self _, hl, hv.1, ?_⟩
      rw [← hv.2 x]; exact hl
  | .leaf none ℓ, _, hh, hl => by
      simp only [HypsTrue] at hh
      simp only [line] at hl
      rw [hh] at hl; cases hl
  | .node1 ℓ t, hv, hh, hl => by
      cases ht : t.line x with
      | false => exact exists_false_axLeaf x t hv.1 hh ht
      | true =>
          have := hv.2 x ht
          simp only [line] at hl
          rw [this] at hl; cases hl
  | .node2 ℓ l r, hv, hh, hl => by
      cases hlx : l.line x with
      | false =>
          obtain ⟨e, he, h1, h2⟩ := exists_false_axLeaf x l hv.1 hh.1 hlx
          exact ⟨e, List.mem_append_left _ he, h1, h2⟩
      | true =>
          cases hrx : r.line x with
          | false =>
              obtain ⟨e, he, h1, h2⟩ := exists_false_axLeaf x r hv.2.1 hh.2 hrx
              exact ⟨e, List.mem_append_right _ he, h1, h2⟩
          | true =>
              have := hv.2.2 x hlx hrx
              simp only [line] at hl
              rw [this] at hl; cases hl

/-- Axiom-list entries of a valid tree carry their axiom lines. -/
theorem axList_valid {Φ : List (I → Bool)} :
    ∀ T : SemTree I, T.Valid Φ → ∀ e ∈ T.axList, e.1 < Φ.length ∧ ∀ x, e.2 x = axLine Φ e.1 x
  | .leaf (some i) ℓ, hv, e, he => by
      simp only [axList, List.mem_singleton] at he
      subst he; exact hv
  | .leaf none _, _, e, he => by simp [axList] at he
  | .node1 _ t, hv, e, he => axList_valid t hv.1 e he
  | .node2 _ l r, hv, e, he => by
      rcases List.mem_append.mp he with h | h
      · exact axList_valid l hv.1 e h
      · exact axList_valid r hv.2.1 e h

/-- Pull a derivation back along a map of inputs `g : J → I`. -/
def pull {J : Type} (g : J → I) : SemTree I → SemTree J
  | .leaf tag ℓ => .leaf tag (fun y => ℓ (g y))
  | .node1 ℓ t => .node1 (fun y => ℓ (g y)) (pull g t)
  | .node2 ℓ l r => .node2 (fun y => ℓ (g y)) (pull g l) (pull g r)

variable {J : Type} (g : J → I)

/-- Root line of a pulled-back tree. -/
theorem pull_line : ∀ (T : SemTree I) (y : J), (T.pull g).line y = T.line (g y)
  | .leaf _ _, _ => rfl
  | .node1 _ _, _ => rfl
  | .node2 _ _ _, _ => rfl

/-- Pulling back preserves depth. -/
theorem pull_depth : ∀ T : SemTree I, (T.pull g).depth = T.depth
  | .leaf _ _ => rfl
  | .node1 _ t => by simp [pull, depth, pull_depth t]
  | .node2 _ l r => by simp [pull, depth, pull_depth l, pull_depth r]

/-- Pulling back preserves the number of axiom leaves. -/
theorem pull_axLeaves : ∀ T : SemTree I, (T.pull g).axLeaves = T.axLeaves
  | .leaf (some _) _ => rfl
  | .leaf none _ => rfl
  | .node1 _ t => by simp [pull, axLeaves, pull_axLeaves t]
  | .node2 _ l r => by simp [pull, axLeaves, pull_axLeaves l, pull_axLeaves r]

/-- Pulling back preserves size. -/
theorem pull_size : ∀ T : SemTree I, (T.pull g).size = T.size
  | .leaf _ _ => rfl
  | .node1 _ t => by simp [pull, size, pull_size t]
  | .node2 _ l r => by simp [pull, size, pull_size l, pull_size r]

/-- Hypotheses of a pulled-back tree hold at `y` iff they hold at `g y`. -/
theorem pull_hypsTrue (y : J) : ∀ T : SemTree I, (T.pull g).HypsTrue y ↔ T.HypsTrue (g y)
  | .leaf (some _) _ => Iff.rfl
  | .leaf none _ => Iff.rfl
  | .node1 _ t => pull_hypsTrue y t
  | .node2 _ l r => by
      simp only [pull, HypsTrue]
      rw [pull_hypsTrue y l, pull_hypsTrue y r]

/-- Axioms of a pulled-back formula. -/
theorem axLine_map_pull (Φ : List (I → Bool)) (i : Nat) (y : J) :
    axLine (Φ.map (fun ℓ y => ℓ (g y))) i y = axLine Φ i (g y) := by
  simp only [axLine, List.getElem?_map]
  cases Φ[i]? <;> rfl

/-- Pulling back preserves validity. -/
theorem pull_valid {Φ : List (I → Bool)} :
    ∀ T : SemTree I, T.Valid Φ → (T.pull g).Valid (Φ.map (fun ℓ y => ℓ (g y)))
  | .leaf (some i) ℓ, hv => by
      refine ⟨by simpa using hv.1, fun y => ?_⟩
      rw [axLine_map_pull]; exact hv.2 (g y)
  | .leaf none _, _ => trivial
  | .node1 ℓ t, hv => by
      refine ⟨pull_valid t hv.1, fun y hy => ?_⟩
      rw [pull_line] at hy
      exact hv.2 (g y) hy
  | .node2 ℓ l r, hv => by
      refine ⟨pull_valid l hv.1, pull_valid r hv.2.1, fun y hl hr => ?_⟩
      rw [pull_line] at hl hr
      exact hv.2.2 (g y) hl hr

/-- Pulling back transports `NonAxLines`. -/
theorem pull_nonAxLines {P : (I → Bool) → Prop} {Q : (J → Bool) → Prop}
    (hPQ : ∀ ℓ, P ℓ → Q (fun y => ℓ (g y))) :
    ∀ T : SemTree I, T.NonAxLines P → (T.pull g).NonAxLines Q
  | .leaf (some _) _, _ => trivial
  | .leaf none _, h => hPQ _ h
  | .node1 _ t, h => ⟨hPQ _ h.1, pull_nonAxLines hPQ t h.2⟩
  | .node2 _ l r, h => ⟨hPQ _ h.1, pull_nonAxLines hPQ l h.2.1, pull_nonAxLines hPQ r h.2.2⟩

end SemTree

/-! ## Section 4: The Proof Systems `Th(k)`, `T^{cc}`, `R^{cc}` and Their Soundness -/

/-- A semantic refutation of `Φ`: a valid tree whose hypothesis leaves are tautologies and whose
root line is identically false. -/
structure Refutation {I : Type} (Φ : List (I → Bool)) (T : SemTree I) : Prop where
  valid : T.Valid Φ
  hyps : ∀ x, T.HypsTrue x
  root : ∀ x, T.line x = false

/-- **Soundness of semantic refutations (`semTree_sound`):** if `Φ` has a refutation then every
input falsifies some axiom of `Φ`. -/
theorem semTree_sound {I : Type} {Φ : List (I → Bool)} {T : SemTree I} (h : Refutation Φ T)
    (x : I) : ∃ i, AxFalse Φ x i := by
  obtain ⟨e, _, _, he⟩ := SemTree.exists_false_axLeaf x T h.valid (h.hyps x) (h.root x)
  exact ⟨e.1, he⟩

/-- A tree-like `Th(k)` refutation with weight bound `W`: every derived line (and every
hypothesis leaf) is a degree-`≤ k`, weight-`≤ W` threshold line. -/
structure ThKRefutation {V : Type} (k W : Nat) (Φ : List ((V → Bool) → Bool))
    (T : SemTree (V → Bool)) : Prop where
  refutes : Refutation Φ T
  lines : T.NonAxLines (IsThLine k W)

/-- A tree-like `T^{cc}` refutation in model `M` at cost `c`: every non-axiom line is computable
at cost `≤ c`, and so is every axiom except possibly the designated axiom `e` (choose
`e = Φ.length` when all axioms are cheap). -/
structure TccRefutation {I : Type} (M : CommModel I) (c e : Nat) (Φ : List (I → Bool))
    (T : SemTree I) : Prop where
  refutes : Refutation Φ T
  lines : T.NonAxLines (fun ℓ => M.HasCost ℓ c)
  axioms : ∀ i, i ≠ e → i < Φ.length → M.HasCost (axLine Φ i) c

/-- Every binary inference has a cost-`≤ c` protocol which, whenever the conclusion is false,
names a false premise (`false` = left, `true` = right). -/
def SemTree.StepsLocal {I : Type} (M : CommModel I) (c : Nat) : SemTree I → Prop
  | .leaf _ _ => True
  | .node1 _ t => t.StepsLocal M c
  | .node2 ℓ l r =>
      (∃ σ : M.Proto Bool, M.cost σ ≤ c ∧ ∀ x, ℓ x = false →
        (M.eval σ x = false → l.line x = false) ∧ (M.eval σ x = true → r.line x = false)) ∧
      l.StepsLocal M c ∧ r.StepsLocal M c

/-- A tree-like `R^{cc}` refutation in model `M` at cost `c`. -/
structure RccRefutation {I : Type} (M : CommModel I) (c : Nat) (Φ : List (I → Bool))
    (T : SemTree I) : Prop where
  refutes : Refutation Φ T
  steps : T.StepsLocal M c

/-- **`Th(k)` soundness (`thK_sound`).** -/
theorem thK_sound {V : Type} {k W : Nat} {Φ : List ((V → Bool) → Bool)} {T : SemTree (V → Bool)}
    (h : ThKRefutation k W Φ T) (σ : V → Bool) : ∃ i, AxFalse Φ σ i :=
  semTree_sound h.refutes σ

/-- **`T^{cc}` soundness (`tcc_sound`).** -/
theorem tcc_sound {I : Type} {M : CommModel I} {c e : Nat} {Φ : List (I → Bool)}
    {T : SemTree I} (h : TccRefutation M c e Φ T) (x : I) : ∃ i, AxFalse Φ x i :=
  semTree_sound h.refutes x

/-- **`R^{cc}` soundness (`rcc_sound`).** -/
theorem rcc_sound {I : Type} {M : CommModel I} {c : Nat} {Φ : List (I → Bool)}
    {T : SemTree I} (h : RccRefutation M c Φ T) (x : I) : ∃ i, AxFalse Φ x i :=
  semTree_sound h.refutes x

/-- **Degree/weight monotonicity of `Th(k)` (`thKRefutation_mono`):**
`Th(k, W) ⊆ Th(k', W')` for `k ≤ k'` and `W ≤ W'`, with the same tree. -/
theorem thKRefutation_mono {V : Type} {k k' W W' : Nat} {Φ : List ((V → Bool) → Bool)}
    {T : SemTree (V → Bool)} (hk : k ≤ k') (hW : W ≤ W') (h : ThKRefutation k W Φ T) :
    ThKRefutation k' W' Φ T :=
  ⟨h.refutes, SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono hk hW hℓ) h.lines⟩

/-- `T^{cc}` is monotone in the cost bound. -/
theorem tccRefutation_mono {I : Type} {M : CommModel I} {c c' e : Nat} {Φ : List (I → Bool)}
    {T : SemTree I} (hc : c ≤ c') (h : TccRefutation M c e Φ T) : TccRefutation M c' e Φ T :=
  ⟨h.refutes, SemTree.NonAxLines.mono (fun _ hℓ => hℓ.congr (fun _ => rfl) hc) h.lines,
    fun i hi hlt => (h.axioms i hi hlt).congr (fun _ => rfl) hc⟩

namespace SemTree

variable {I : Type}

/-- The tree is an axiom leaf with index `e`. -/
def isAxLeaf (e : Nat) : SemTree I → Bool
  | .leaf (some i) _ => i == e
  | _ => false

/-- In a `T^{cc}`-style tree, the root line of any subtree other than an `e`-leaf is cheap. -/
theorem line_hasCost_of_not_isAxLeaf {M : CommModel I} {c e : Nat} {Φ : List (I → Bool)}
    (hax : ∀ i, i ≠ e → i < Φ.length → M.HasCost (axLine Φ i) c) :
    ∀ T : SemTree I, T.Valid Φ → T.NonAxLines (fun ℓ => M.HasCost ℓ c) →
      T.isAxLeaf e = false → M.HasCost T.line c
  | .leaf (some i) ℓ, hv, _, he => by
      have hie : i ≠ e := by simpa [isAxLeaf] using he
      exact (hax i hie hv.1).congr (fun x => (hv.2 x).symm) (Nat.le_refl c)
  | .leaf none _, _, hl, _ => hl
  | .node1 _ _, _, hl, _ => hl.1
  | .node2 _ _ _, _, hl, _ => hl.1

/-- Lines of `e`-leaves in a valid tree are the axiom `e`. -/
theorem line_of_isAxLeaf {Φ : List (I → Bool)} {e : Nat} :
    ∀ T : SemTree I, T.Valid Φ → T.isAxLeaf e = true → ∀ x, T.line x = axLine Φ e x
  | .leaf (some i) ℓ, hv, he, x => by
      have hie : i = e := by simpa [isAxLeaf] using he
      subst hie; exact hv.2 x
  | .leaf none _, _, he, _ => by simp [isAxLeaf] at he
  | .node1 _ _, _, he, _ => by simp [isAxLeaf] at he
  | .node2 _ _ _, _, he, _ => by simp [isAxLeaf] at he

/-- Local premise-locating protocols exist at every binary node of a `T^{cc}`-style tree. -/
theorem stepsLocal_of_tcc {M : CommModel I} {c e : Nat} {Φ : List (I → Bool)}
    (hax : ∀ i, i ≠ e → i < Φ.length → M.HasCost (axLine Φ i) c) :
    ∀ T : SemTree I, T.Valid Φ → T.NonAxLines (fun ℓ => M.HasCost ℓ c) → T.StepsLocal M c
  | .leaf _ _, _, _ => trivial
  | .node1 _ t, hv, hl => stepsLocal_of_tcc hax t hv.1 hl.2
  | .node2 ℓ l r, hv, hl => by
      refine ⟨?_, stepsLocal_of_tcc hax l hv.1 hl.2.1, stepsLocal_of_tcc hax r hv.2.1 hl.2.2⟩
      cases hle : l.isAxLeaf e with
      | false =>
          obtain ⟨σ, hσc, hσ⟩ := line_hasCost_of_not_isAxLeaf hax l hv.1 hl.2.1 hle
          refine ⟨σ, hσc, fun x hx => ⟨fun h0 => by rw [← hσ x]; exact h0, fun h1 => ?_⟩⟩
          cases hr : r.line x with
          | false => rfl
          | true =>
              have := hv.2.2 x (by rw [← hσ x]; exact h1) hr
              rw [this] at hx; cases hx
      | true =>
          cases hre : r.isAxLeaf e with
          | false =>
              obtain ⟨σ, hσc, hσ⟩ :=
                (line_hasCost_of_not_isAxLeaf hax r hv.2.1 hl.2.2 hre).not
              refine ⟨σ, hσc, fun x hx => ⟨fun h0 => ?_, fun h1 => ?_⟩⟩
              · rw [hσ x] at h0
                cases hlx : l.line x with
                | false => rfl
                | true =>
                    have hrx : r.line x = true := by simpa using h0
                    have := hv.2.2 x hlx hrx
                    rw [this] at hx; cases hx
              · rw [hσ x] at h1
                simpa using h1
          | true =>
              refine ⟨M.pure true, by rw [M.cost_pure]; exact Nat.zero_le c,
                fun x hx => ⟨fun h0 => (by rw [M.eval_pure] at h0; cases h0), fun _ => ?_⟩⟩
              have hl' := line_of_isAxLeaf l hv.1 hle x
              have hr' := line_of_isAxLeaf r hv.2.1 hre x
              cases hrx : r.line x with
              | false => rfl
              | true =>
                  have hlx : l.line x = true := by rw [hl', ← hr', hrx]
                  have := hv.2.2 x hlx hrx
                  rw [this] at hx; cases hx

end SemTree

/-- **`T^{cc} ⊆ R^{cc}` (`tcc_embeds_into_rcc`):** every tree-like `T^{cc}` refutation at cost
`c` (even with one expensive axiom) is an `R^{cc}` refutation at cost `c` on the same tree. -/
theorem tcc_embeds_into_rcc {I : Type} {M : CommModel I} {c e : Nat} {Φ : List (I → Bool)}
    {T : SemTree I} (h : TccRefutation M c e Φ T) : RccRefutation M c Φ T :=
  ⟨h.refutes, SemTree.stepsLocal_of_tcc h.axioms T h.refutes.valid h.lines⟩

/-! ## Section 5: Rank Simulation — Depth-`d` `R^{cc}` Proofs Give Cost-`c d` Protocols -/

/-- The protocol `π` solves the falsified-axiom search problem of `Φ`. -/
def SolvesSearch {I : Type} (M : CommModel I) (Φ : List (I → Bool)) (π : M.Proto Nat) : Prop :=
  ∀ x, AxFalse Φ x (M.eval π x)

/-- Walking down a valid tree with local premise-locating protocols. -/
theorem SemTree.walk_protocol {I : Type} (M : CommModel I) (c : Nat) (Φ : List (I → Bool)) :
    ∀ T : SemTree I, T.Valid Φ → T.StepsLocal M c →
      ∃ π : M.Proto Nat, M.cost π ≤ c * T.depth ∧
        ∀ x, T.HypsTrue x → T.line x = false → AxFalse Φ x (M.eval π x)
  | .leaf (some i) ℓ, hv, _ => by
      refine ⟨M.pure i, by rw [M.cost_pure]; exact Nat.zero_le _, fun x _ hl => ?_⟩
      rw [M.eval_pure]
      refine ⟨hv.1, ?_⟩
      rw [← hv.2 x]; exact hl
  | .leaf none ℓ, _, _ => by
      refine ⟨M.pure 0, by rw [M.cost_pure]; exact Nat.zero_le _, fun x hh hl => ?_⟩
      simp only [SemTree.HypsTrue] at hh
      simp only [SemTree.line] at hl
      rw [hh] at hl; cases hl
  | .node1 ℓ t, hv, hs => by
      obtain ⟨π, hπc, hπ⟩ := SemTree.walk_protocol M c Φ t hv.1 hs
      refine ⟨π, ?_, fun x hh hl => hπ x hh ?_⟩
      · simp only [SemTree.depth]
        exact Nat.le_trans hπc (Nat.mul_le_mul_left c (Nat.le_succ _))
      · cases ht : t.line x with
        | false => rfl
        | true =>
            have := hv.2 x ht
            simp only [SemTree.line] at hl
            rw [this] at hl; cases hl
  | .node2 ℓ l r, hv, hs => by
      obtain ⟨⟨σ, hσc, hσ⟩, hsl, hsr⟩ := hs
      obtain ⟨πl, hlc, hl⟩ := SemTree.walk_protocol M c Φ l hv.1 hsl
      obtain ⟨πr, hrc, hr⟩ := SemTree.walk_protocol M c Φ r hv.2.1 hsr
      refine ⟨M.bindB σ (fun b => if b then πr else πl), ?_, fun x hh hx => ?_⟩
      · have hb := M.cost_bindB σ (fun b => if b then πr else πl)
        simp only [Bool.false_eq_true, ↓reduceIte] at hb
        simp only [SemTree.depth]
        have h1 : c * l.depth ≤ c * max l.depth r.depth :=
          Nat.mul_le_mul_left c (Nat.le_max_left _ _)
        have h2 : c * r.depth ≤ c * max l.depth r.depth :=
          Nat.mul_le_mul_left c (Nat.le_max_right _ _)
        rw [Nat.mul_succ]
        omega
      · rw [M.eval_bindB]
        have hloc := hσ x hx
        cases hb : M.eval σ x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hl x hh.1 (hloc.1 hb)
        · simp only [↓reduceIte]
          exact hr x hh.2 (hloc.2 hb)

/-- **Rank simulation (`rcc_rank_protocol`):** a depth-`d` tree-like `R^{cc}` refutation of `Φ`
at cost `c` yields a protocol of cost `≤ c * d` solving the falsified-axiom search problem. -/
theorem rcc_rank_protocol {I : Type} {M : CommModel I} {c : Nat} {Φ : List (I → Bool)}
    {T : SemTree I} (h : RccRefutation M c Φ T) :
    ∃ π : M.Proto Nat, M.cost π ≤ c * T.depth ∧ SolvesSearch M Φ π := by
  obtain ⟨π, hπc, hπ⟩ := SemTree.walk_protocol M c Φ T h.refutes.valid h.steps
  exact ⟨π, hπc, fun x => hπ x (h.refutes.hyps x) (h.refutes.root x)⟩

/-! ## Section 6: Size Simulation — Balanced Tree Separators -/

/-- A list of axiom leaves is scannable at cost `c` except for the axiom `e`. -/
def ScanOK {I : Type} (M : CommModel I) (c e : Nat) (Φ : List (I → Bool))
    (L : List (Nat × (I → Bool))) : Prop :=
  ∀ a ∈ L, a.1 < Φ.length ∧ (∀ x, a.2 x = axLine Φ a.1 x) ∧ (a.1 = e ∨ M.HasCost a.2 c)

/-- Scanning protocol: evaluate the cheap axiom leaves one by one and report the first falsified
one; if none is falsified, report `e`. -/
theorem scan_protocol {I : Type} (M : CommModel I) (c e : Nat) (Φ : List (I → Bool)) :
    ∀ L : List (Nat × (I → Bool)), ScanOK M c e Φ L →
      ∃ π : M.Proto Nat, M.cost π ≤ c * L.length ∧
        ∀ x, AxFalse Φ x (M.eval π x) ∨ (M.eval π x = e ∧ ∀ a ∈ L, a.1 ≠ e → a.2 x = true)
  | [], _ => ⟨M.pure e, by rw [M.cost_pure]; exact Nat.zero_le _,
      fun x => Or.inr ⟨M.eval_pure e x, fun a ha => by cases ha⟩⟩
  | a :: L, hok => by
      obtain ⟨π, hπc, hπ⟩ := scan_protocol M c e Φ L (fun b hb => hok b (List.mem_cons_of_mem a hb))
      obtain ⟨hlt, hline, hcheap⟩ := hok a List.mem_cons_self
      by_cases hae : a.1 = e
      · refine ⟨π, Nat.le_trans hπc (Nat.mul_le_mul_left c (Nat.le_succ _)), fun x => ?_⟩
        rcases hπ x with h | ⟨h1, h2⟩
        · exact Or.inl h
        · refine Or.inr ⟨h1, fun b hb hbe => ?_⟩
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact absurd hae hbe
          · exact h2 b hb' hbe
      · obtain ⟨σ, hσc, hσ⟩ := hcheap.resolve_left hae
        refine ⟨M.bindB σ (fun b => if b then π else M.pure a.1), ?_, fun x => ?_⟩
        · have hb := M.cost_bindB σ (fun b => if b then π else M.pure a.1)
          simp only [Bool.false_eq_true, ↓reduceIte, M.cost_pure] at hb
          simp only [List.length_cons, Nat.mul_succ]
          omega
        · rw [M.eval_bindB, hσ x]
          cases hax : a.2 x
          · simp only [Bool.false_eq_true, ↓reduceIte, M.eval_pure]
            exact Or.inl ⟨hlt, by rw [← hline x]; exact hax⟩
          · simp only [↓reduceIte]
            rcases hπ x with h | ⟨h1, h2⟩
            · exact Or.inl h
            · refine Or.inr ⟨h1, fun b hb hbe => ?_⟩
              rcases List.mem_cons.mp hb with rfl | hb'
              · exact hax
              · exact h2 b hb' hbe

namespace SemTree

variable {I : Type}

/-- Every line is cheap except `e`-axiom leaves. -/
def CheapExcept (M : CommModel I) (c e : Nat) : SemTree I → Prop
  | .leaf (some i) ℓ => i = e ∨ M.HasCost ℓ c
  | .leaf none ℓ => M.HasCost ℓ c
  | .node1 ℓ t => M.HasCost ℓ c ∧ t.CheapExcept M c e
  | .node2 ℓ l r => M.HasCost ℓ c ∧ l.CheapExcept M c e ∧ r.CheapExcept M c e

/-- A `T^{cc}`-style tree is `CheapExcept`. -/
theorem cheapExcept_of_tcc {M : CommModel I} {c e : Nat} {Φ : List (I → Bool)}
    (hax : ∀ i, i ≠ e → i < Φ.length → M.HasCost (axLine Φ i) c) :
    ∀ T : SemTree I, T.Valid Φ → T.NonAxLines (fun ℓ => M.HasCost ℓ c) → T.CheapExcept M c e
  | .leaf (some i) ℓ, hv, _ => by
      by_cases hie : i = e
      · exact Or.inl hie
      · exact Or.inr ((hax i hie hv.1).congr (fun x => (hv.2 x).symm) (Nat.le_refl c))
  | .leaf none _, _, hl => hl
  | .node1 _ t, hv, hl => ⟨hl.1, cheapExcept_of_tcc hax t hv.1 hl.2⟩
  | .node2 _ l r, hv, hl =>
      ⟨hl.1, cheapExcept_of_tcc hax l hv.1 hl.2.1, cheapExcept_of_tcc hax r hv.2.1 hl.2.2⟩

/-- The axiom list of a valid `CheapExcept` tree is scannable. -/
theorem scanOK_axList {M : CommModel I} {c e : Nat} {Φ : List (I → Bool)} :
    ∀ T : SemTree I, T.Valid Φ → T.CheapExcept M c e → ScanOK M c e Φ T.axList
  | .leaf (some i) ℓ, hv, hc, a, ha => by
      simp only [axList, List.mem_singleton] at ha
      subst ha; exact ⟨hv.1, hv.2, hc⟩
  | .leaf none _, _, _, a, ha => by simp [axList] at ha
  | .node1 _ t, hv, hc, a, ha => scanOK_axList t hv.1 hc.2 a ha
  | .node2 _ l r, hv, hc, a, ha => by
      rcases List.mem_append.mp ha with h | h
      · exact scanOK_axList l hv.1 hc.2.1 a h
      · exact scanOK_axList r hv.2.1 hc.2.2 a h

/-- Root lines of `CheapExcept` trees with at least two axiom leaves are cheap. -/
theorem line_hasCost_of_two_le {M : CommModel I} {c e : Nat} :
    ∀ T : SemTree I, T.CheapExcept M c e → 2 ≤ T.axLeaves → M.HasCost T.line c
  | .leaf (some _) _, _, h => by simp [axLeaves] at h
  | .leaf none _, _, h => by simp [axLeaves] at h
  | .node1 _ _, hc, _ => hc.1
  | .node2 _ _ _, hc, _ => hc.1

/-- Descend toward the heavier child until reaching a subtree with at most `2A/3` axiom
leaves; return that subtree and the tree in which it is replaced by a hypothesis leaf. -/
def descend (A : Nat) : SemTree I → SemTree I × SemTree I
  | .leaf tag ℓ => (.leaf tag ℓ, .leaf none ℓ)
  | .node1 ℓ t => ((descend A t).1, .node1 ℓ (descend A t).2)
  | .node2 ℓ l r =>
      if r.axLeaves ≤ l.axLeaves then
        if 3 * l.axLeaves ≤ 2 * A then (l, .node2 ℓ (.leaf none l.line) r)
        else ((descend A l).1, .node2 ℓ (descend A l).2 r)
      else
        if 3 * r.axLeaves ≤ 2 * A then (r, .node2 ℓ l (.leaf none r.line))
        else ((descend A r).1, .node2 ℓ l (descend A r).2)

/-- Specification of `descend` (the balanced separator lemma). -/
theorem descend_spec {M : CommModel I} {c e : Nat} {Φ : List (I → Bool)} (A : Nat)
    (hA : 4 ≤ A) :
    ∀ T : SemTree I, 2 * A < 3 * T.axLeaves →
      (descend A T).1.axLeaves + (descend A T).2.axLeaves = T.axLeaves ∧
      A ≤ 3 * (descend A T).1.axLeaves ∧ 3 * (descend A T).1.axLeaves ≤ 2 * A ∧
      (T.Valid Φ → (descend A T).1.Valid Φ ∧ (descend A T).2.Valid Φ) ∧
      (T.CheapExcept M c e →
        (descend A T).1.CheapExcept M c e ∧ (descend A T).2.CheapExcept M c e) ∧
      (∀ x, T.HypsTrue x → (descend A T).1.HypsTrue x ∧
        ((descend A T).1.line x = true → (descend A T).2.HypsTrue x)) ∧
      (∀ x, (descend A T).2.line x = T.line x)
  | .leaf (some _) _, h => by simp [axLeaves] at h; omega
  | .leaf none _, h => by simp [axLeaves] at h
  | .node1 ℓ t, h => by
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        descend_spec (M := M) (c := c) (e := e) (Φ := Φ) A hA t (by simpa [axLeaves] using h)
      refine ⟨by simpa [descend, axLeaves] using h1, by simpa [descend] using h2,
        by simpa [descend] using h3, fun hv => ?_, fun hc => ?_, fun x hh => ?_, fun x => rfl⟩
      · obtain ⟨hs, hr⟩ := h4 hv.1
        exact ⟨hs, hr, fun y hy => hv.2 y (by rw [← h7 y]; exact hy)⟩
      · obtain ⟨hs, hr⟩ := h5 hc.2
        exact ⟨hs, hc.1, hr⟩
      · exact h6 x hh
  | .node2 ℓ l r, h => by
      simp only [axLeaves] at h
      by_cases hrl : r.axLeaves ≤ l.axLeaves
      · by_cases hl3 : 3 * l.axLeaves ≤ 2 * A
        · have hd : descend A (.node2 ℓ l r) = (l, .node2 ℓ (.leaf none l.line) r) := by
            simp [descend, hrl, hl3]
          rw [hd]
          refine ⟨by dsimp only [axLeaves]; omega, by dsimp only; omega, hl3,
            fun hv => ⟨hv.1, trivial, hv.2.1, fun y hy hr' => hv.2.2 y hy hr'⟩,
            fun hc => ⟨hc.2.1, hc.1, line_hasCost_of_two_le l hc.2.1 (by omega), hc.2.2⟩,
            fun x hh => ⟨hh.1, fun hlx => ⟨hlx, hh.2⟩⟩, fun x => rfl⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
            descend_spec (M := M) (c := c) (e := e) (Φ := Φ) A hA l (by omega)
          have hd : descend A (.node2 ℓ l r) =
              ((descend A l).1, .node2 ℓ (descend A l).2 r) := by
            simp [descend, hrl, hl3]
          rw [hd]
          refine ⟨by dsimp only [axLeaves]; omega, h2, h3, fun hv => ?_, fun hc => ?_,
            fun x hh => ?_, fun x => rfl⟩
          · obtain ⟨hs, hr'⟩ := h4 hv.1
            exact ⟨hs, hr', hv.2.1, fun y hy hry => hv.2.2 y (by rw [← h7 y]; exact hy) hry⟩
          · obtain ⟨hs, hr'⟩ := h5 hc.2.1
            exact ⟨hs, hc.1, hr', hc.2.2⟩
          · obtain ⟨hs, hr'⟩ := h6 x hh.1
            exact ⟨hs, fun hsx => ⟨hr' hsx, hh.2⟩⟩
      · by_cases hr3 : 3 * r.axLeaves ≤ 2 * A
        · have hd : descend A (.node2 ℓ l r) = (r, .node2 ℓ l (.leaf none r.line)) := by
            simp [descend, hrl, hr3]
          rw [hd]
          refine ⟨by dsimp only [axLeaves]; omega, by dsimp only; omega, hr3,
            fun hv => ⟨hv.2.1, hv.1, trivial, fun y hl' hy => hv.2.2 y hl' hy⟩,
            fun hc => ⟨hc.2.2, hc.1, hc.2.1, line_hasCost_of_two_le r hc.2.2 (by omega)⟩,
            fun x hh => ⟨hh.2, fun hrx => ⟨hh.1, hrx⟩⟩, fun x => rfl⟩
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
            descend_spec (M := M) (c := c) (e := e) (Φ := Φ) A hA r (by omega)
          have hd : descend A (.node2 ℓ l r) =
              ((descend A r).1, .node2 ℓ l (descend A r).2) := by
            simp [descend, hrl, hr3]
          rw [hd]
          refine ⟨by dsimp only [axLeaves]; omega, h2, h3, fun hv => ?_, fun hc => ?_,
            fun x hh => ?_, fun x => rfl⟩
          · obtain ⟨hs, hr'⟩ := h4 hv.2.1
            exact ⟨hs, hv.1, hr', fun y hly hy => hv.2.2 y hly (by rw [← h7 y]; exact hy)⟩
          · obtain ⟨hs, hr'⟩ := h5 hc.2.2
            exact ⟨hs, hc.1, hc.2.1, hr'⟩
          · obtain ⟨hs, hr'⟩ := h6 x hh.2
            exact ⟨hs, fun hsx => ⟨hh.1, hr' hsx⟩⟩

end SemTree

/-- Splitting the potential `2 ^ t L ≤ 3 ^ t` across a `2/3`-balanced separator. -/
theorem pot_split {t a A : Nat} (hA : 2 ^ (t + 1) * A ≤ 3 ^ (t + 1)) (ha : 3 * a ≤ 2 * A) :
    2 ^ t * a ≤ 3 ^ t := by
  have h1 : 2 ^ t * (3 * a) ≤ 2 ^ t * (2 * A) := Nat.mul_le_mul_left _ ha
  have h2 : 2 ^ t * (2 * A) = 2 ^ (t + 1) * A := by rw [Nat.pow_succ]; ac_rfl
  have h3 : 3 ^ (t + 1) = 3 * 3 ^ t := by rw [Nat.pow_succ, Nat.mul_comm]
  have h4 : 2 ^ t * (3 * a) = 3 * (2 ^ t * a) := by ac_rfl
  omega

/-- Size simulation for trees with at most one expensive axiom. -/
theorem SemTree.size_protocol {I : Type} (M : CommModel I) (c e : Nat) (Φ : List (I → Bool)) :
    ∀ (t : Nat) (T : SemTree I), T.Valid Φ → T.CheapExcept M c e → 2 ^ t * T.axLeaves ≤ 3 ^ t →
      ∃ π : M.Proto Nat, M.cost π ≤ c * (t + 3) ∧
        ∀ x, T.HypsTrue x → T.line x = false → AxFalse Φ x (M.eval π x) := by
  intro t
  induction t with
  | zero =>
      intro T hv hc hpot
      have hle : T.axLeaves ≤ 3 := by simp at hpot; omega
      exact small_case T hv hc hle 0
  | succ t ih =>
      intro T hv hc hpot
      by_cases hle : T.axLeaves ≤ 3
      · exact small_case T hv hc hle (t + 1)
      · have hA : 4 ≤ T.axLeaves := by omega
        have hspec := SemTree.descend_spec (M := M) (c := c) (e := e) (Φ := Φ) T.axLeaves hA T
          (by omega)
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hspec
        set s := (SemTree.descend T.axLeaves T).1
        set rt := (SemTree.descend T.axLeaves T).2
        obtain ⟨hsv, hrv⟩ := h4 hv
        obtain ⟨hsc, hrc⟩ := h5 hc
        obtain ⟨πs, hsc', hs⟩ := ih s hsv hsc (pot_split hpot h3)
        obtain ⟨πr, hrc', hr⟩ := ih rt hrv hrc (pot_split hpot (by omega))
        have hs2 : 2 ≤ s.axLeaves := by omega
        obtain ⟨σ, hσc, hσ⟩ := SemTree.line_hasCost_of_two_le s hsc hs2
        refine ⟨M.bindB σ (fun b => if b then πr else πs), ?_, fun x hh hx => ?_⟩
        · have hb := M.cost_bindB σ (fun b => if b then πr else πs)
          simp only [Bool.false_eq_true, ↓reduceIte] at hb
          have : c * (t + 1 + 3) = c + c * (t + 3) := by ring
          rw [this]
          omega
        · rw [M.eval_bindB, hσ x]
          obtain ⟨hhs, hhr⟩ := h6 x hh
          cases hsx : s.line x
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact hs x hhs hsx
          · simp only [↓reduceIte]
            exact hr x (hhr hsx) (by rw [h7 x]; exact hx)
where
  small_case (T : SemTree I) (hv : T.Valid Φ) (hc : T.CheapExcept M c e) (hle : T.axLeaves ≤ 3)
      (t : Nat) :
      ∃ π : M.Proto Nat, M.cost π ≤ c * (t + 3) ∧
        ∀ x, T.HypsTrue x → T.line x = false → AxFalse Φ x (M.eval π x) := by
    obtain ⟨π, hπc, hπ⟩ := scan_protocol M c e Φ T.axList (SemTree.scanOK_axList T hv hc)
    refine ⟨π, ?_, fun x hh hx => ?_⟩
    · rw [SemTree.axList_length] at hπc
      exact Nat.le_trans hπc (Nat.mul_le_mul_left c (by omega))
    · rcases hπ x with h | ⟨h1, h2⟩
      · exact h
      · obtain ⟨a, ha, hax, haf⟩ := SemTree.exists_false_axLeaf x T hv hh hx
        by_cases hae : a.1 = e
        · rw [h1, ← hae]; exact haf
        · have := h2 a ha hae
          rw [this] at hax; cases hax

/-- **Size simulation (`tcc_size_protocol`):** a tree-like `T^{cc}` refutation of `Φ` at cost
`c` with `L` axiom leaves yields a protocol of cost `≤ c * (t + 3)` solving the falsified-axiom
search problem, for every `t` with `2 ^ t * L ≤ 3 ^ t`. -/
theorem tcc_size_protocol {I : Type} {M : CommModel I} {c e : Nat} {Φ : List (I → Bool)}
    {T : SemTree I} (h : TccRefutation M c e Φ T) (t : Nat) (ht : 2 ^ t * T.axLeaves ≤ 3 ^ t) :
    ∃ π : M.Proto Nat, M.cost π ≤ c * (t + 3) ∧ SolvesSearch M Φ π := by
  obtain ⟨π, hπc, hπ⟩ := SemTree.size_protocol M c e Φ t T h.refutes.valid
    (SemTree.cheapExcept_of_tcc h.axioms T h.refutes.valid h.lines) ht
  exact ⟨π, hπc, fun x => hπ x (h.refutes.hyps x) (h.refutes.root x)⟩

/-- **Contrapositive size bound (`tcc_size_lb_of_search_lb`):** if every protocol solving the
search problem of `Φ` costs more than `c * (t + 3)`, every tree-like `T^{cc}` refutation at
cost `c` has more than `(3/2)^t` axiom leaves (`3 ^ t < 2 ^ t * L`). -/
theorem tcc_size_lb_of_search_lb {I : Type} {M : CommModel I} {c e : Nat} {Φ : List (I → Bool)}
    {T : SemTree I} (h : TccRefutation M c e Φ T) (t : Nat)
    (hlb : ∀ π : M.Proto Nat, SolvesSearch M Φ π → c * (t + 3) < M.cost π) :
    3 ^ t < 2 ^ t * T.axLeaves := by
  by_contra hcon
  obtain ⟨π, hπc, hπ⟩ := tcc_size_protocol h t (by omega)
  have := hlb π hπ
  omega

/-- **Contrapositive rank bound (`rcc_rank_lb_of_search_lb`):** if every protocol solving the
search problem of `Φ` costs at least `L`, every `R^{cc}` refutation at cost `c` has
`L ≤ c * depth`. -/
theorem rcc_rank_lb_of_search_lb {I : Type} {M : CommModel I} {c : Nat} {Φ : List (I → Bool)}
    {T : SemTree I} (h : RccRefutation M c Φ T) (L : Nat)
    (hlb : ∀ π : M.Proto Nat, SolvesSearch M Φ π → L ≤ M.cost π) : L ≤ c * T.depth := by
  obtain ⟨π, hπc, hπ⟩ := rcc_rank_protocol h
  exact Nat.le_trans (hlb π hπ) hπc

/-! ## Section 7: Threshold Lines Are Cheap — Party-Partition Protocols -/

section TwoParty

variable {V X Y : Type} (owner : V → Bool) (ea : X → V → Bool) (eb : Y → V → Bool)

/-- The two-party encoding: Alice holds the variables with `owner v = true`. -/
def splitEnc (x : X) (y : Y) : V → Bool := fun v => if owner v then ea x v else eb y v

/-- Alice's share: the terms whose monomials consist of Alice variables. -/
def aliceShare (p : Poly V) (x : X) : Int :=
  intSum p (fun t => if t.2.all owner then t.1 * monoEval t.2 (ea x) else 0)

/-- Bob's share: all remaining terms. -/
def bobShare (p : Poly V) (y : Y) : Int :=
  intSum p (fun t => if t.2.all owner then 0 else t.1 * monoEval t.2 (eb y))

/-- Every monomial lies on one side of the partition. -/
def SplitPure (p : Poly V) : Prop :=
  ∀ t ∈ p, t.2.all owner = true ∨ ∀ v ∈ t.2, owner v = false

/-- Degree-`≤ 1` polynomials are split-pure for every partition. -/
theorem splitPure_of_degLe_one {p : Poly V} (h : DegLe 1 p) : SplitPure owner p := by
  intro t ht
  have hlen := h t ht
  match hmo : t.2, hlen with
  | [], _ => exact Or.inl rfl
  | [v], _ =>
      cases hv : owner v
      · exact Or.inr (fun w hw => by simp only [List.mem_singleton] at hw; subst hw; exact hv)
      · exact Or.inl (by simp [hv])
  | _ :: _ :: _, hl => simp at hl

/-- The shares add up to the polynomial at the encoded point. -/
theorem shares_sum {p : Poly V} (hp : SplitPure owner p) (x : X) (y : Y) :
    aliceShare owner ea p x + bobShare owner eb p y = polyEval p (splitEnc owner ea eb x y) := by
  simp only [aliceShare, bobShare, polyEval]
  rw [← PNP.ThresholdAndNaturalProofsFrontier.intSum_add]
  apply intSum_congr
  intro t ht
  by_cases hall : t.2.all owner = true
  · simp only [hall, ↓reduceIte, Int.add_zero]
    congr 1
    exact monoEval_congr (fun v hv => by
      have : owner v = true := List.all_eq_true.mp hall v hv
      simp [splitEnc, this])
  · have hall' : t.2.all owner = false := by simpa using hall
    simp only [hall', Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    rcases hp t ht with h | h
    · exact absurd h hall
    · congr 1
      exact monoEval_congr (fun v hv => by simp [splitEnc, h v hv])

/-- The two-party threshold protocol: Alice announces her share (offset by `W`) in `b` bits and
Bob announces the answer. -/
def th1Proto (p : Poly V) (W b : Nat) : DetCommProtocol X Y Bool :=
  aliceSend (fun x => (aliceShare owner ea p x + W).toNat) b
    (fun v => .bob (fun y => decide (0 ≤ (v : Int) - W + bobShare owner eb p y)) (.leaf false)
      (.leaf true))

/-- **Two-party threshold protocol (`th1_detComm_hasCost`):** every split-pure (in particular
every degree-`≤ 1`) threshold line of weight `≤ W` is computed at cost `≤ b + 1` on the encoded
inputs whenever `2 W < 2 ^ b`. -/
theorem th1_detComm_hasCost {p : Poly V} {W b : Nat} (hp : SplitPure owner p)
    (hW : polyWeight p ≤ W) (hb : 2 * W < 2 ^ b) :
    (detModel X Y).HasCost (fun i => polyLine p (splitEnc owner ea eb i.1 i.2)) (b + 1) := by
  refine ⟨th1Proto owner ea eb p W b, ?_, fun i => ?_⟩
  · show (th1Proto owner ea eb p W b).ccCost ≤ b + 1
    exact aliceSend_cost _ b _ 1 (fun v => by simp [DetCommProtocol.ccCost])
  · show (th1Proto owner ea eb p W b).eval i.1 i.2 = _
    simp only [th1Proto]
    rw [aliceSend_eval]
    have hbd := intSum_weight_bounds p
      (fun t => if t.2.all owner then t.1 * monoEval t.2 (ea i.1) else 0)
      (fun t _ => by
        split
        · exact coeff_mul_mono_bounds t.1 t.2 (ea i.1)
        · omega)
    have hA : -(polyWeight p : Int) ≤ aliceShare owner ea p i.1 ∧
        aliceShare owner ea p i.1 ≤ polyWeight p := hbd
    have hnn : 0 ≤ aliceShare owner ea p i.1 + W := by omega
    have hlt : (aliceShare owner ea p i.1 + W).toNat < 2 ^ b := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hcast : (((aliceShare owner ea p i.1 + W).toNat : Nat) : Int) =
        aliceShare owner ea p i.1 + W := Int.toNat_of_nonneg hnn
    simp only [DetCommProtocol.eval, polyLine, ← shares_sum owner ea eb hp i.1 i.2, hcast]
    have heq : aliceShare owner ea p i.1 + ↑W - ↑W + bobShare owner eb p i.2 =
        aliceShare owner ea p i.1 + bobShare owner eb p i.2 := by omega
    rw [heq]
    cases decide (0 ≤ aliceShare owner ea p i.1 + bobShare owner eb p i.2) <;> rfl

/-- **Clauses are cheap for two parties (`clause_detComm_hasCost`):** a disjunction of
literal predicates costs two bits (Alice, then Bob, announces the disjunction of their
literals). -/
theorem clause_detComm_hasCost (lits : List (V × Bool)) :
    (detModel X Y).HasCost
      (fun i => lits.any (fun lt => splitEnc owner ea eb i.1 i.2 lt.1 == lt.2)) 2 := by
  refine ⟨.alice (fun x => lits.any (fun lt => owner lt.1 && (ea x lt.1 == lt.2)))
    (.bob (fun y => lits.any (fun lt => !owner lt.1 && (eb y lt.1 == lt.2))) (.leaf false)
      (.leaf true)) (.leaf true), ?_, fun i => ?_⟩
  · show DetCommProtocol.ccCost _ ≤ 2
    simp [DetCommProtocol.ccCost]
  show DetCommProtocol.eval _ i.1 i.2 =
    lits.any (fun lt => splitEnc owner ea eb i.1 i.2 lt.1 == lt.2)
  have hsplit : lits.any (fun lt => splitEnc owner ea eb i.1 i.2 lt.1 == lt.2) =
      (lits.any (fun lt => owner lt.1 && (ea i.1 lt.1 == lt.2)) ||
        lits.any (fun lt => !owner lt.1 && (eb i.2 lt.1 == lt.2))) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨lt, hlt, h⟩
      cases ho : owner lt.1
      · exact Or.inr ⟨lt, hlt, ho, by simpa [splitEnc, ho] using h⟩
      · exact Or.inl ⟨lt, hlt, ho, by simpa [splitEnc, ho] using h⟩
    · rintro (⟨lt, hlt, ho, h⟩ | ⟨lt, hlt, ho, h⟩)
      · exact ⟨lt, hlt, by simpa [splitEnc, ho] using h⟩
      · exact ⟨lt, hlt, by simpa [splitEnc, ho] using h⟩
  rw [hsplit]
  simp only [DetCommProtocol.eval]
  by_cases hA : lits.any (fun lt => owner lt.1 && (ea i.1 lt.1 == lt.2)) = true <;>
    by_cases hB : lits.any (fun lt => !owner lt.1 && (eb i.2 lt.1 == lt.2)) = true <;>
    simp [hA, hB]

end TwoParty

section NOF

variable {k : Nat} {B : Fin k → Type}

/-- Boolean variables of a `k`-party instance: party `j` holds a block of variables `B j`. -/
abbrev NOFVar (B : Fin k → Type) := (j : Fin k) × B j

/-- The Boolean point encoded by a `k`-party input. -/
def nofEnc (x : (j : Fin k) → B j → Bool) : NOFVar B → Bool := fun v => x v.1 v.2

/-- The partial point visible to party `j` (its own block reads as `false`). -/
def viewEnc (j : Fin k) (w : (i : Fin k) → i ≠ j → (B i → Bool)) : NOFVar B → Bool :=
  fun v => if h : v.1 = j then false else w v.1 h v.2

/-- The first party whose block does not meet the monomial. -/
def ownerOf (hk : 0 < k) (mo : Monomial (NOFVar B)) : Fin k :=
  ((List.finRange k).find? (fun j => mo.all (fun v => decide (v.1 ≠ j)))).getD ⟨0, hk⟩

/-- A monomial on fewer than `k` variables misses the block of `ownerOf`. -/
theorem ownerOf_spec (hk : 0 < k) (mo : Monomial (NOFVar B)) (hlen : mo.length < k) :
    ∀ v ∈ mo, v.1 ≠ ownerOf hk mo := by
  unfold ownerOf
  cases hf : (List.finRange k).find? (fun j => mo.all (fun v => decide (v.1 ≠ j))) with
  | some j =>
      have hj := List.find?_some hf
      intro v hv
      simpa using List.all_eq_true.mp hj v hv
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf
      have hsub : ∀ j ∈ List.finRange k, j ∈ mo.map Sigma.fst := by
        intro j hj
        have hj' := hnone j hj
        simp only [List.all_eq_true, decide_eq_true_eq, not_forall, not_not] at hj'
        obtain ⟨v, hv, hvj⟩ := hj'
        exact List.mem_map.mpr ⟨v, hv, hvj⟩
      have hle := nodup_length_le_of_subset _ _ (List.nodup_finRange k) hsub
      simp only [List.length_finRange, List.length_map] at hle
      omega

/-- Party `j`'s share, computed from its view. -/
def partyShare (hk : 0 < k) (p : Poly (NOFVar B)) (j : Fin k)
    (w : (i : Fin k) → i ≠ j → (B i → Bool)) : Int :=
  intSum p (fun t => if ownerOf hk t.2 = j then t.1 * monoEval t.2 (viewEnc j w) else 0)

/-- Party `j`'s share at the true input. -/
theorem partyShare_view (hk : 0 < k) {p : Poly (NOFVar B)} (hp : DegLe (k - 1) p) (j : Fin k)
    (x : (i : Fin k) → B i → Bool) :
    partyShare hk p j (fun i _ => x i) =
      intSum p (fun t => if ownerOf hk t.2 = j then t.1 * monoEval t.2 (nofEnc x) else 0) := by
  apply intSum_congr
  intro t ht
  split
  · rename_i hown
    rw [monoEval_congr (fun v hv => ?_)]
    have hne := ownerOf_spec hk t.2 (by have := hp t ht; omega) v hv
    rw [hown] at hne
    simp [viewEnc, hne, nofEnc]
  · rfl

/-- The party shares add up to the polynomial at the encoded point. -/
theorem partyShares_sum (hk : 0 < k) {p : Poly (NOFVar B)} (hp : DegLe (k - 1) p)
    (x : (i : Fin k) → B i → Bool) :
    intSum (List.finRange k) (fun j => partyShare hk p j (fun i _ => x i)) =
      polyEval p (nofEnc x) := by
  rw [intSum_congr (fun j _ => partyShare_view hk hp j x), intSum_comm]
  apply intSum_congr
  intro t _
  exact intSum_ite_eq_of_nodup_mem (List.nodup_finRange k) (List.mem_finRange _)
    (fun _ => t.1 * monoEval t.2 (nofEnc x))

/-- Party shares are bounded by the weight. -/
theorem partyShare_bounds (hk : 0 < k) (p : Poly (NOFVar B)) (j : Fin k)
    (w : (i : Fin k) → i ≠ j → (B i → Bool)) :
    -(polyWeight p : Int) ≤ partyShare hk p j w ∧ partyShare hk p j w ≤ polyWeight p :=
  intSum_weight_bounds p _ (fun t _ => by
    split
    · exact coeff_mul_mono_bounds t.1 t.2 _
    · omega)

/-- Parties in `js` announce their shares in turn; the answer is then determined. -/
def nofThProto (hk : 0 < k) (p : Poly (NOFVar B)) (W b : Nat) :
    List (Fin k) → Int → NOFProtocol k (fun j => B j → Bool) Bool
  | [], acc => .leaf (decide (0 ≤ acc))
  | j :: js, acc =>
      nofSend j (fun w => (partyShare hk p j w + W).toNat) b
        (fun v => nofThProto hk p W b js (acc + (v : Int) - W))

/-- Evaluation of the NOF threshold protocol. -/
theorem nofThProto_eval (hk : 0 < k) {p : Poly (NOFVar B)} {W b : Nat}
    (hW : polyWeight p ≤ W) (hb : 2 * W < 2 ^ b) (x : (i : Fin k) → B i → Bool) :
    ∀ (js : List (Fin k)) (acc : Int),
      (nofThProto hk p W b js acc).eval x =
        decide (0 ≤ acc + intSum js (fun j => partyShare hk p j (fun i _ => x i)))
  | [], acc => by simp [nofThProto, NOFProtocol.eval]
  | j :: js, acc => by
      simp only [nofThProto]
      rw [nofSend_eval]
      have hbd := partyShare_bounds hk p j (fun i _ => x i)
      have hnn : 0 ≤ partyShare hk p j (fun i _ => x i) + W := by omega
      have hlt : (partyShare hk p j (fun i _ => x i) + W).toNat < 2 ^ b := by omega
      rw [Nat.mod_eq_of_lt hlt, nofThProto_eval hk hW hb x js, Int.toNat_of_nonneg hnn,
        intSum_cons]
      congr 2
      omega

/-- Cost of the NOF threshold protocol. -/
theorem nofThProto_cost (hk : 0 < k) (p : Poly (NOFVar B)) (W b : Nat) :
    ∀ (js : List (Fin k)) (acc : Int), (nofThProto hk p W b js acc).cost ≤ b * js.length
  | [], _ => by simp [nofThProto, NOFProtocol.cost]
  | j :: js, acc => by
      simp only [nofThProto, List.length_cons]
      have := nofSend_cost j (fun w => (partyShare hk p j w + W).toNat) b
        (fun v => nofThProto hk p W b js (acc + (v : Int) - W)) (b * js.length)
        (fun v => nofThProto_cost hk p W b js _)
      rw [Nat.mul_succ]; omega

/-- **Party-partition protocol (`thLine_nof_hasCost`):** every degree-`≤ k - 1` threshold line of
weight `≤ W` over a `k`-party variable partition is computed by a `k`-party NOF protocol of cost
`≤ k * b` whenever `2 W < 2 ^ b`. -/
theorem thLine_nof_hasCost (hk : 0 < k) {W b : Nat} {ℓ : (NOFVar B → Bool) → Bool}
    (hℓ : IsThLine (k - 1) W ℓ) (hb : 2 * W < 2 ^ b) :
    (nofModel k (fun j => B j → Bool)).HasCost (fun x => ℓ (nofEnc x)) (k * b) := by
  obtain ⟨p, hdeg, hw, hsem⟩ := hℓ
  refine ⟨nofThProto hk p W b (List.finRange k) 0, ?_, fun x => ?_⟩
  · have := nofThProto_cost hk p W b (List.finRange k) 0
    simp only [List.length_finRange] at this
    show (nofThProto hk p W b (List.finRange k) 0).cost ≤ k * b
    rw [Nat.mul_comm]; exact this
  · show (nofThProto hk p W b (List.finRange k) 0).eval x = _
    rw [nofThProto_eval hk hw hb x, Int.zero_add, partyShares_sum hk hdeg x]
    exact (hsem (nofEnc x)).symm

/-- **Party-partition embedding `Th(k - 1) ⊆ T^{cc}(k, k b)` (`thK_embeds_into_tcc`):** pulling
a tree-like `Th(k - 1)` refutation (weight `≤ W`, `2 W < 2 ^ b`) back along the `k`-party
encoding yields a tree-like `k`-party NOF `T^{cc}` refutation of cost `k * b` with the same
depth, size, and axiom leaves, provided the axioms other than `e` are degree-`≤ k - 1` threshold
lines of weight `≤ W`. -/
theorem thK_embeds_into_tcc (hk : 0 < k) {W b e : Nat} {Φ : List ((NOFVar B → Bool) → Bool)}
    {T : SemTree (NOFVar B → Bool)} (h : ThKRefutation (k - 1) W Φ T) (hb : 2 * W < 2 ^ b)
    (hax : ∀ i, i ≠ e → i < Φ.length → IsThLine (k - 1) W (axLine Φ i)) :
    TccRefutation (nofModel k (fun j => B j → Bool)) (k * b) e
        (Φ.map (fun ℓ x => ℓ (nofEnc x))) (T.pull nofEnc) ∧
      (T.pull nofEnc).depth = T.depth ∧ (T.pull nofEnc).size = T.size ∧
      (T.pull nofEnc).axLeaves = T.axLeaves := by
  refine ⟨⟨⟨SemTree.pull_valid nofEnc T h.refutes.valid,
    fun x => (SemTree.pull_hypsTrue nofEnc x T).mpr (h.refutes.hyps _),
    fun x => by rw [SemTree.pull_line]; exact h.refutes.root _⟩,
    SemTree.pull_nonAxLines nofEnc (fun ℓ hℓ => thLine_nof_hasCost hk hℓ hb) T h.lines,
    fun i hi hlt => ?_⟩, SemTree.pull_depth _ T, SemTree.pull_size _ T,
    SemTree.pull_axLeaves _ T⟩
  have hlt' : i < Φ.length := by simpa using hlt
  exact (thLine_nof_hasCost hk (hax i hi hlt') hb).congr
    (fun x => (SemTree.axLine_map_pull nofEnc Φ i x).symm) (Nat.le_refl _)

end NOF

/-! ## Section 8: Tree Resolution Rank, Cutting Planes, and the Hierarchy -/

/-- **Tree-resolution rank equals decision-tree depth (`treeRes_rank_eq_dt_depth`):** an
unsatisfiable CNF has a tree-like resolution refutation of depth `≤ d` iff its falsified-clause
search problem has a decision tree of depth `≤ d`. -/
theorem treeRes_rank_eq_dt_depth {n d : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable) :
    (∃ p : TreeResProof cnf, PNP.QueryTFNPBridge.treeResDepth p.tree ≤ d) ↔
      HasRelDTDepth (fun (x : Assignment n) (s : Fin cnf.length) =>
        (cnf[s.val]'s.isLt).eval x = false) d :=
  (PNP.QueryTFNPBridge.treeRes_depth_iff_solvesDT hunsat).trans
    (hasRelDTDepth_iff_solvesDT (PNP.QueryTFNPBridge.cnfSearchProblem cnf hunsat) rfl rfl d).symm

section CuttingPlanes

open PNP.BoundedDepthFregeAndInterpolation (CPLineq clauseToCPLineq clauseToCPLineq_sound)
open PNP.TreeCPCommunicationCore (TreeCPTree TreeCPProof axiomNonneg_eval_true
  axiomUpper_eval_true)

/-- The degree-`1` polynomial of a Cutting Planes inequality `∑ c_v x_v ≥ rhs`. -/
def cpPoly {n : Nat} (l : CPLineq n) : Poly (Fin n) :=
  (List.finRange n).map (fun v => (l.coeffs v, [v])) ++ [(-l.rhs, [])]

/-- Cutting Planes inequalities are degree-`1` threshold lines. -/
theorem cpPoly_line {n : Nat} (l : CPLineq n) (a : Assignment n) :
    l.eval a = polyLine (cpPoly l) a := by
  have hsum : polyEval (cpPoly l) a = l.lhs a - l.rhs := by
    simp only [polyEval, cpPoly, intSum_append, PNP.ThresholdAndNaturalProofsFrontier.intSum_map,
      intSum_cons, intSum_nil, CPLineq.lhs]
    have : intSum (List.finRange n) (fun v => l.coeffs v * monoEval [v] a) =
        intSum (List.finRange n) (fun i => if a i then l.coeffs i else 0) :=
      intSum_congr (fun v _ => by cases hav : a v <;> simp [monoEval, hav])
    rw [this]
    simp [monoEval]
    omega
  simp only [CPLineq.eval, polyLine, hsum]
  exact decide_eq_decide.mpr (by omega)

/-- `cpPoly` has degree `≤ 1`. -/
theorem cpPoly_degLe {n : Nat} (l : CPLineq n) : DegLe 1 (cpPoly l) := by
  intro t ht
  simp only [cpPoly, List.mem_append, List.mem_map, List.mem_singleton] at ht
  rcases ht with ⟨v, _, rfl⟩ | rfl <;> simp

/-- The largest polynomial weight of a line in a tree-like Cutting Planes derivation. -/
def cpMaxWeight {n : Nat} {cnf : CNF n} : {l : CPLineq n} → TreeCPTree cnf l → Nat
  | _, .axiomNonneg v =>
      polyWeight (cpPoly (⟨fun w => if w == v then 1 else 0, 0⟩ : CPLineq n))
  | _, .axiomUpper v =>
      polyWeight (cpPoly (⟨fun w => if w == v then -1 else 0, -1⟩ : CPLineq n))
  | _, .axiomClause c _ => polyWeight (cpPoly (clauseToCPLineq c))
  | _, @TreeCPTree.add _ _ l₁ l₂ t₁ t₂ =>
      max (polyWeight (cpPoly (l₁.add l₂))) (max (cpMaxWeight t₁) (cpMaxWeight t₂))
  | _, @TreeCPTree.scale _ _ k l t => max (polyWeight (cpPoly (l.scale k))) (cpMaxWeight t)
  | _, @TreeCPTree.div _ _ d _ l _ t => max (polyWeight (cpPoly (l.div d))) (cpMaxWeight t)

/-- The CNF as a list of axiom lines. -/
def cnfLines {n : Nat} (cnf : CNF n) : List (Assignment n → Bool) :=
  cnf.map (fun c a => c.eval a)

/-- Translation of a tree-like Cutting Planes derivation into a semantic tree. -/
def cpToSem {n : Nat} {cnf : CNF n} : {l : CPLineq n} → TreeCPTree cnf l → SemTree (Assignment n)
  | _, .axiomNonneg v => .leaf none (⟨fun w => if w == v then 1 else 0, 0⟩ : CPLineq n).eval
  | _, .axiomUpper v => .leaf none (⟨fun w => if w == v then -1 else 0, -1⟩ : CPLineq n).eval
  | _, .axiomClause c _ => .node1 (clauseToCPLineq c).eval (.leaf (some (cnf.idxOf c)) c.eval)
  | _, @TreeCPTree.add _ _ l₁ l₂ t₁ t₂ => .node2 (l₁.add l₂).eval (cpToSem t₁) (cpToSem t₂)
  | _, @TreeCPTree.scale _ _ k l t => .node1 (l.scale k).eval (cpToSem t)
  | _, @TreeCPTree.div _ _ d _ l _ t => .node1 (l.div d).eval (cpToSem t)

/-- Root line of the translation. -/
theorem cpToSem_line {n : Nat} {cnf : CNF n} {l : CPLineq n} (t : TreeCPTree cnf l) :
    (cpToSem t).line = l.eval := by
  cases t <;> simp only [cpToSem, SemTree.line]

/-- The translation is a valid tree whose hypothesis leaves are tautologies, whose non-axiom
lines are degree-`1` threshold lines of weight `≤ cpMaxWeight t`, with no more axiom leaves
than the original leaves and at most twice its size. -/
theorem cpToSem_spec {n : Nat} {cnf : CNF n} {l : CPLineq n} (t : TreeCPTree cnf l) :
    (cpToSem t).Valid (cnfLines cnf) ∧ (∀ a, (cpToSem t).HypsTrue a) ∧
      (cpToSem t).NonAxLines (IsThLine 1 (cpMaxWeight t)) ∧
      (cpToSem t).axLeaves ≤ t.leaves ∧ (cpToSem t).size ≤ 2 * t.size := by
  have hth : ∀ (l' : CPLineq n) (W : Nat), polyWeight (cpPoly l') ≤ W →
      IsThLine (V := Fin n) 1 W l'.eval :=
    fun l' W hW => ⟨cpPoly l', cpPoly_degLe l', hW, cpPoly_line l'⟩
  induction t with
  | axiomNonneg v =>
      dsimp only [cpToSem, SemTree.Valid, SemTree.HypsTrue, SemTree.NonAxLines, SemTree.axLeaves,
        SemTree.size, TreeCPTree.leaves, TreeCPTree.size, cpMaxWeight]
      exact ⟨trivial, fun a => axiomNonneg_eval_true v a, hth _ _ (Nat.le_refl _), by omega,
        by omega⟩
  | axiomUpper v =>
      dsimp only [cpToSem, SemTree.Valid, SemTree.HypsTrue, SemTree.NonAxLines, SemTree.axLeaves,
        SemTree.size, TreeCPTree.leaves, TreeCPTree.size, cpMaxWeight]
      exact ⟨trivial, fun a => axiomUpper_eval_true v a, hth _ _ (Nat.le_refl _), by omega,
        by omega⟩
  | axiomClause c hc =>
      dsimp only [cpToSem, SemTree.Valid, SemTree.HypsTrue, SemTree.NonAxLines, SemTree.axLeaves,
        SemTree.size, TreeCPTree.leaves, TreeCPTree.size, cpMaxWeight, SemTree.line]
      have hlt : cnf.idxOf c < cnf.length := List.idxOf_lt_length_of_mem hc
      refine ⟨⟨⟨by simpa [cnfLines] using hlt, fun a => ?_⟩,
        fun a ha => clauseToCPLineq_sound c a ha⟩, fun _ => trivial,
        ⟨hth _ _ (Nat.le_refl _), trivial⟩, by omega, by omega⟩
      all_goals simp [axLine, cnfLines, List.getElem?_map, List.getElem?_eq_getElem hlt,
        List.getElem_idxOf hlt]
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [cpToSem, SemTree.Valid, SemTree.HypsTrue, SemTree.NonAxLines, cpMaxWeight,
        SemTree.axLeaves, SemTree.size, TreeCPTree.leaves, TreeCPTree.size]
      obtain ⟨v₁, h₁, l₁, a₁, s₁⟩ := ih₁
      obtain ⟨v₂, h₂, l₂, a₂, s₂⟩ := ih₂
      refine ⟨⟨v₁, v₂, fun a ha hb => ?_⟩, fun a => ⟨h₁ a, h₂ a⟩, ⟨hth _ _ (Nat.le_max_left _ _),
        SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono (Nat.le_refl 1)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hℓ) l₁,
        SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono (Nat.le_refl 1)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hℓ) l₂⟩, ?_, ?_⟩
      · rw [cpToSem_line] at ha hb
        exact CPLineq.add_sound ha hb
      · omega
      · omega
  | scale k t ih =>
      simp only [cpToSem, SemTree.Valid, SemTree.HypsTrue, SemTree.NonAxLines, cpMaxWeight,
        SemTree.axLeaves, SemTree.size, TreeCPTree.leaves, TreeCPTree.size]
      obtain ⟨v, h, lt, a, s⟩ := ih
      refine ⟨⟨v, fun a ha => ?_⟩, h, ⟨hth _ _ (Nat.le_max_left _ _),
        SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono (Nat.le_refl 1)
          (Nat.le_max_right _ _) hℓ) lt⟩, a, ?_⟩
      · rw [cpToSem_line] at ha
        exact CPLineq.scale_sound k ha
      · omega
  | div d hd hdiv t ih =>
      simp only [cpToSem, SemTree.Valid, SemTree.HypsTrue, SemTree.NonAxLines, cpMaxWeight,
        SemTree.axLeaves, SemTree.size, TreeCPTree.leaves, TreeCPTree.size]
      obtain ⟨v, h, lt, a, s⟩ := ih
      refine ⟨⟨v, fun a ha => ?_⟩, h, ⟨hth _ _ (Nat.le_max_left _ _),
        SemTree.NonAxLines.mono (fun _ hℓ => isThLine_mono (Nat.le_refl 1)
          (Nat.le_max_right _ _) hℓ) lt⟩, a, ?_⟩
      · rw [cpToSem_line] at ha
        exact CPLineq.div_sound hd hdiv ha
      · omega

/-- **Tree-like Cutting Planes embeds into tree-like `Th(1)`
(`treeCP_embeds_into_treeTh1`):** every tree-like Cutting Planes refutation of `cnf` becomes a
tree-like `Th(1)` refutation of the clause lines of `cnf` whose weight bound is the largest
line weight of the original proof, with no more axiom leaves and at most twice the size. -/
theorem treeCP_embeds_into_treeTh1 {n : Nat} {cnf : CNF n} (π : TreeCPProof cnf) :
    ∃ T : SemTree (Assignment n), ThKRefutation 1 (cpMaxWeight π.tree) (cnfLines cnf) T ∧
      T.axLeaves ≤ π.leaves ∧ T.size ≤ 2 * π.size := by
  obtain ⟨hv, hh, hl, ha, hs⟩ := cpToSem_spec π.tree
  refine ⟨cpToSem π.tree, ⟨⟨hv, hh, fun a => ?_⟩, hl⟩, ha, hs⟩
  rw [cpToSem_line]
  exact PNP.BoundedDepthFregeAndInterpolation.CPLineq.isContradiction_unsat π.contra a

end CuttingPlanes

end PNP.DegreeKThresholdAndCCProofCore
