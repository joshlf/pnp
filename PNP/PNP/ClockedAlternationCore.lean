import PNP.BinaryBlock
import PNP.BinaryTapeCongruence
import PNP.ConstructiveKarpLipton
import PNP.KannanTheorem
import PNP.SymmetricAlternationKannan
import PNP.ObliviousSymmetricKannan
import PNP.NearMaxCircuitAndLinearBounds
import PNP.SanthanamMA1LowerBound

/-!
# Clocked Binary-Machine Alternation Kernel: Classes and Reusable `StackBlock` Compiler

This module provides the foundational infrastructure for grounding bounded-alternation and
Merlin–Arthur complexity classes in concrete polynomial-time clocked `BinaryMachine.Program`
verifiers running on self-delimiting tuple encodings:

1. **Choice-free `BinaryMachine` semantics (`Section 1`):**
   Defines a zero-axiom evaluator `bmEvaluate` on `BinaryMachine.Program` (replacing upstream
   `Encodable.encode` indexing with a 3-way pattern match while proving
   `bmEvaluate_eq_evaluate : bmEvaluate p x t = BinaryMachine.evaluate p x t`) alongside
   self-delimiting tuple encodings `bmTuple2`, `bmTuple3`, and `bmTuple4`.
2. **Uniform clocked `BinaryMachine` classes (`Section 2`):**
   Defines `InBM_P`, `InBM_NP`, `InBM_NP_Advice1`, `InBM_O2P`, `InBM_O2P_Advice1`, `InBM_S2P`,
   `InBM_S2P_Advice1`, `InBM_Sigma2`, `InBM_Pi2`, `InBM_Sigma3`, and `InBM_MA_Advice1`, together
   with choice-free compatibility reductions to the pure-predicate classes `InPoly*`.
3. **Choice-free `BinaryBlock` & `StackBlock` compiler (`Section 3`):**
   Compiles structured multi-register bit-stack machines (`StackBlock k m`) to finite
   `BinaryMachine.Program` tables with uniform polynomial step bounds (`compileStackProgram_poly`),
   paired with the abstract `SBState` / `SB` library (`sbPackPair`, `sbUnpackPair`, `sbCmpWords`,
   `sbUnaryMul`, `sbUnaryScaleConst`, `sbUnaryPowConst`, and universal simulator `sbSimBM`).
-/

namespace PNP.ClockedAlternationCore

open PNP.OracleCircuit
open PNP.FiniteSearch
open PNP.BinaryMachine
open PNP.ClockedSearch
open PNP.BinaryBlock
open PNP.BinarySubroutineComposition
open PNP.BinaryTapeCongruence
open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ConstructiveKarpLipton
open PNP.KannanTheorem
open PNP.SymmetricAlternationKannan
open PNP.ObliviousSymmetricKannan
open PNP.NearMaxCircuitAndLinearBounds
open PNP.SanthanamMA1LowerBound

/-- Boolean word alias (`List Bool`). -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Choice-Free `BinaryMachine` Semantics and Self-Delimiting Tuple Encodings -/

/-- Direct three-way index of a tape symbol (`none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`)
without invoking `Encodable.encode`, keeping `bmStep` and `bmEvaluate` axiom-free. -/
def bmSymIdx : Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

/-- Equivalence between `bmSymIdx` and `Encodable.encode` on `Symbol`. -/
theorem bmSymIdx_eq_encode (a : Symbol) : bmSymIdx a = Encodable.encode a := by
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

/-- Choice-free instruction-table lookup on a `BinaryMachine.Program`. -/
def bmLookup (p : Program) (q : Nat) (a : Symbol) : Option Instruction :=
  (p[q]?).bind fun row => row[bmSymIdx a]?

/-- Equivalence between `bmLookup` and `BinaryMachine.lookup`. -/
theorem bmLookup_eq_lookup (p : Program) (q : Nat) (a : Symbol) :
    bmLookup p q a = BinaryMachine.lookup p q a := by
  simp only [bmLookup, BinaryMachine.lookup, bmSymIdx_eq_encode]

/-- Choice-free single-step transition function on `BinaryMachine.Config`. -/
def bmStep (p : Program) (c : Config) : Option Config :=
  (bmLookup p c.1 c.2.2.1).bind fun ins =>
    if ins.1 < p.length then (action ins.2 c.2).map (ins.1, ·) else none

/-- Equivalence between `bmStep` and `BinaryMachine.step`. -/
theorem bmStep_eq_step (p : Program) (c : Config) : bmStep p c = BinaryMachine.step p c := by
  simp only [bmStep, BinaryMachine.step, bmLookup_eq_lookup]

/-- Choice-free halted-output observation for `BinaryMachine.Program`. -/
def bmHaltOutput (p : Program) (c : Config) : Option Bool :=
  (bmLookup p c.1 c.2.2.1).bind fun ins => if ins.2 = 0 then c.2.2.1 else none

/-- Equivalence between `bmHaltOutput` and `BinaryMachine.haltOutput`. -/
theorem bmHaltOutput_eq_haltOutput (p : Program) (c : Config) :
    bmHaltOutput p c = BinaryMachine.haltOutput p c := by
  simp only [bmHaltOutput, BinaryMachine.haltOutput, bmLookup_eq_lookup]

/-- Any configuration producing a halted output under `bmHaltOutput` has no next step. -/
theorem bmHaltOutput_halts (p : Program) (c : Config) {b : Bool}
    (h : bmHaltOutput p c = some b) : bmStep p c = none := by
  unfold bmHaltOutput at h
  cases hl : bmLookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      rw [hl, Option.bind_some] at h
      have ho : ins.2 = 0 := by
        cases h0 : decide (ins.2 = 0) with
        | true => exact of_decide_eq_true h0
        | false =>
            have hne : ins.2 ≠ 0 := of_decide_eq_false h0
            simp [hne] at h
      simp [bmStep, hl, ho, action]

/-- Choice-free single clock tick advancing `c` while stopped-flag is clear. -/
def bmTick (p : Program) (state : Config × Nat) : Config × Nat :=
  match bmStep p state.1 with
  | some next => (next, state.2 + 1)
  | none => state

/-- Choice-free bounded simulation of `p` for `fuel` steps. -/
def bmBoundedRun (p : Program) (fuel : Nat) (c : Config) : Config × Nat :=
  Nat.rec (c, 0) (fun _ state => bmTick p state) fuel

/-- Equivalence between `bmBoundedRun` and `BinaryMachine.boundedRun`. -/
theorem bmBoundedRun_eq_boundedRun (p : Program) (fuel : Nat) (c : Config) :
    bmBoundedRun p fuel c = BinaryMachine.boundedRun p fuel c := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
      change bmTick p (bmBoundedRun p fuel c) = BinaryMachine.tick p (BinaryMachine.boundedRun p fuel c)
      rw [ih]
      simp only [bmTick, BinaryMachine.tick, bmStep_eq_step]
      cases BinaryMachine.step p (BinaryMachine.boundedRun p fuel c).1 <;> rfl

/-- Choice-free clocked evaluation of `p : BinaryMachine.Program` on `input` within `fuel` steps. -/
def bmEvaluate (p : Program) (input : Word) (fuel : Nat) : Option Bool :=
  bmHaltOutput p (bmBoundedRun p fuel (initial input)).1

/-- Equivalence between `bmEvaluate` and `BinaryMachine.evaluate`. -/
theorem bmEvaluate_eq_evaluate (p : Program) (input : Word) (fuel : Nat) :
    bmEvaluate p input fuel = BinaryMachine.evaluate p input fuel := by
  simp only [bmEvaluate, BinaryMachine.evaluate, bmHaltOutput_eq_haltOutput, bmBoundedRun_eq_boundedRun]

private theorem bmTick_executes {p : Program} {fuel : Nat} {c : Config} :
    Executes (bmStep p) c (bmBoundedRun p fuel c).2 (bmBoundedRun p fuel c).1 ∧
      (bmBoundedRun p fuel c).2 ≤ fuel := by
  induction fuel with
  | zero => exact ⟨Executes.refl c, Nat.le_refl 0⟩
  | succ fuel ih =>
      rcases ih with ⟨hex, hle⟩
      change Executes (bmStep p) c (bmTick p (bmBoundedRun p fuel c)).2
        (bmTick p (bmBoundedRun p fuel c)).1 ∧ (bmTick p (bmBoundedRun p fuel c)).2 ≤ fuel + 1
      dsimp only [bmTick]
      cases hs : bmStep p (bmBoundedRun p fuel c).1 with
      | none => exact ⟨hex, Nat.le_trans hle (Nat.le_succ fuel)⟩
      | some nxt =>
          have hadd : Executes (bmStep p) c ((bmBoundedRun p fuel c).2 + 1) nxt :=
            execComp hex (Executes.next hs (Executes.refl nxt))
          exact ⟨hadd, Nat.succ_le_succ hle⟩

private theorem bmBoundedRun_rec_shift (p : Program) (m : Nat) (c₀ : Config) (n₀ : Nat) :
    Nat.rec (c₀, n₀) (fun _ s => bmTick p s) m =
      ((bmBoundedRun p m c₀).1, n₀ + (bmBoundedRun p m c₀).2) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
      change bmTick p (Nat.rec (c₀, n₀) (fun _ s => bmTick p s) m) =
        ((bmTick p (bmBoundedRun p m c₀)).1, n₀ + (bmTick p (bmBoundedRun p m c₀)).2)
      rw [ihm]
      dsimp only [bmTick]
      cases bmStep p (bmBoundedRun p m c₀).1 <;> simp [Nat.add_assoc]

private theorem bmBoundedRun_of_executes_halt {p : Program} {c fin : Config} {t fuel : Nat}
    (hex : Executes (bmStep p) c t fin) (hh : bmStep p fin = none) (hle : t ≤ fuel) :
    bmBoundedRun p fuel c = (fin, t) := by
  have hrun_add : ∀ k s a, bmBoundedRun p (s + k) a = Nat.rec (bmBoundedRun p s a) (fun _ st => bmTick p st) k := by
    intro k s a
    induction k with
    | zero => rfl
    | succ k ihk =>
        change bmTick p (bmBoundedRun p (s + k) a) = bmTick p (Nat.rec _ _ k)
        rw [ihk]
  have exact_t : ∀ {s a fin'}, Executes (bmStep p) a s fin' → bmBoundedRun p s a = (fin', s) := by
    intro s a fin' he
    induction he with
    | refl => rfl
    | @next a a' fin'' s' hs _ ih =>
        have hstep1 : bmBoundedRun p 1 a = (a', 1) := by
          change bmTick p (a, 0) = (a', 1)
          simp only [bmTick, hs]
        have hcomm := hrun_add s' 1 a
        rw [Nat.add_comm 1 s'] at hcomm
        rw [hcomm, hstep1, bmBoundedRun_rec_shift, ih]
        ext <;> simp [Nat.add_comm]
  have h1 := exact_t hex
  have htail : ∀ m, Nat.rec (fin, t) (fun _ st => bmTick p st) m = (fin, t) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ihm =>
        change bmTick p (Nat.rec (fin, t) _ m) = _
        rw [ihm]
        simp only [bmTick, hh]
  rw [show fuel = t + (fuel - t) by omega, hrun_add, h1, htail]

/-- Choice-free characterization of `bmEvaluate p input fuel = some b`. -/
theorem bmEvaluate_spec (p : Program) (input : Word) (fuel : Nat) (b : Bool) :
    bmEvaluate p input fuel = some b ↔
      ∃ t ≤ fuel, ∃ final : Config,
        Executes (bmStep p) (initial input) t final ∧ bmHaltOutput p final = some b := by
  constructor
  · intro h
    obtain ⟨hex, hle⟩ := bmTick_executes (p := p) (fuel := fuel) (c := initial input)
    exact ⟨(bmBoundedRun p fuel (initial input)).2, hle,
      (bmBoundedRun p fuel (initial input)).1, hex, h⟩
  · rintro ⟨t, ht, fin, hex, ho⟩
    unfold bmEvaluate
    rw [bmBoundedRun_of_executes_halt hex (bmHaltOutput_halts p fin ho) ht]
    exact ho

/-- Halting execution within `fuel` steps yields `bmEvaluate p x fuel = some b`. -/
theorem bmEvaluate_of_executes_halt {p : Program} {x : Word} {t fuel : Nat}
    {final : Config} {b : Bool} (ht : t ≤ fuel)
    (he : Executes (bmStep p) (initial x) t final) (ho : bmHaltOutput p final = some b) :
    bmEvaluate p x fuel = some b :=
  (bmEvaluate_spec p x fuel b).mpr ⟨t, ht, final, he, ho⟩

/-- Fuel monotonicity for halting `bmEvaluate` outputs. -/
theorem bmEvaluate_mono_fuel {p : Program} {x : Word} {t₁ t₂ : Nat} {b : Bool}
    (hle : t₁ ≤ t₂) (h : bmEvaluate p x t₁ = some b) :
    bmEvaluate p x t₂ = some b := by
  rw [bmEvaluate_spec] at h ⊢
  obtain ⟨t, ht, fin, hex, ho⟩ := h
  exact ⟨t, Nat.le_trans ht hle, fin, hex, ho⟩

/-- Self-delimiting 2-tuple packet `pairProof x u`. -/
def bmTuple2 (x u : Word) : Word := pairProof x u

/-- Self-delimiting 3-tuple packet `pairProof x (pairProof u v)`. -/
def bmTuple3 (x u v : Word) : Word := pairProof x (pairProof u v)

/-- Self-delimiting 4-tuple packet `pairProof x (pairProof u (pairProof v w))`. -/
def bmTuple4 (x u v w : Word) : Word := pairProof x (pairProof u (pairProof v w))

/-- Exact bit length of `bmTuple2 x u`. -/
@[simp] theorem bmTuple2_length (x u : Word) :
    (bmTuple2 x u).length = 2 * x.length + u.length + 1 := by
  simp [bmTuple2, pairProof, SATCertificate.unary_length]; omega

/-- Exact bit length of `bmTuple3 x u v`. -/
@[simp] theorem bmTuple3_length (x u v : Word) :
    (bmTuple3 x u v).length = 2 * x.length + (2 * u.length + v.length + 1) + 1 := by
  simp [bmTuple3, pairProof, SATCertificate.unary_length]; omega

/-- Exact bit length of `bmTuple4 x u v w`. -/
@[simp] theorem bmTuple4_length (x u v w : Word) :
    (bmTuple4 x u v w).length =
      2 * x.length + (2 * u.length + (2 * v.length + w.length + 1) + 1) + 1 := by
  simp [bmTuple4, pairProof, SATCertificate.unary_length]; omega

/-- Round-trip unpacking lemma for `bmTuple2 x u`. -/
@[simp] theorem unpackPairProof_bmTuple2 (x u : Word) :
    unpackPairProof (bmTuple2 x u) = some (x, u) :=
  unpackPairProof_pairProof x u

/-- Monotone polynomial lifting inequality for witness and clock bounds. -/
theorem bmPolyBound_lift {u n₀ n₁ c₀ k₀ C K : Nat}
    (hu : u ≤ c₀ * n₀ ^ k₀) (hc : c₀ ≤ C) (hk : k₀ ≤ K) (h1 : 1 ≤ n₀) (hn : n₀ ≤ n₁) :
    u ≤ C * n₁ ^ K :=
  Nat.le_trans hu (Nat.mul_le_mul hc
    (Nat.le_trans (Nat.pow_le_pow_right h1 hk) (Nat.pow_le_pow_left hn K)))

/-! ## Section 2: Uniform Clocked `BinaryMachine` Classes and Upstream Compatibility -/

/-- Genuine clocked `BinaryMachine` polynomial-time class `P`: `p` decides `L x` within
`ct * (|x| + 2) ^ kt` transitions. -/
def InBM_P (L : Word → Bool) : Prop :=
  ∃ (p : Program) (ct kt : Nat),
    ∀ x : Word, bmEvaluate p x (ct * (x.length + 2) ^ kt) = some (L x)

/-- Genuine clocked `BinaryMachine` nondeterministic polynomial-time class `NP`: `p` decides
the `(x, u)` packet within `ct * (|bmTuple2 x u| + 2) ^ kt` transitions. -/
def InBM_NP (L : Word → Bool) : Prop :=
  ∃ (p : Program) (c₁ k₁ ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        let pkt := bmTuple2 x u
        bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true

/-- Genuine clocked `BinaryMachine` `NP / 1` with 1-bit advice `a : Nat → Bool`. -/
def InBM_NP_Advice1 (L : Word → Bool) : Prop :=
  ∃ (p : Program) (a : Nat → Bool) (c₁ k₁ ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        let pkt := bmTuple2 (a x.length :: x) u
        bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true

/-- Genuine clocked `BinaryMachine` second-level alternation class `Σ₂^p` (`∃ u ∀ v`) on
`bmTuple3 x u v` packets clocked in `ct * (|pkt| + 2) ^ kt`. -/
def InBM_Sigma2 (L : Word → Bool) : Prop :=
  ∃ (p : Program) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
          let pkt := bmTuple3 x u v
          bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true

/-- Genuine clocked `BinaryMachine` second-level co-alternation class `Π₂^p` (`∀ u ∃ v`) on
`bmTuple3 x u v` packets clocked in `ct * (|pkt| + 2) ^ kt`. -/
def InBM_Pi2 (L : Word → Bool) : Prop :=
  ∃ (p : Program) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
          let pkt := bmTuple3 x u v
          bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true

/-- Genuine clocked `BinaryMachine` symmetric alternation class `S₂^p` on `bmTuple3 x u v`. -/
def InBM_S2P (L : Word → Bool) : Prop :=
  ∃ (p : Program) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ x : Word,
      (L x = true →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
            let pkt := bmTuple3 x u v
            bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true) ∧
      (L x = false →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
          ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
            let pkt := bmTuple3 x u v
            bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some false)

/-- Genuine clocked `BinaryMachine` symmetric alternation with 1-bit advice `S₂^p / 1`. -/
def InBM_S2P_Advice1 (L : Word → Bool) : Prop :=
  ∃ (p : Program) (a : Nat → Bool) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ x : Word,
      (L x = true →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
            let pkt := bmTuple3 (a x.length :: x) u v
            bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true) ∧
      (L x = false →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
          ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
            let pkt := bmTuple3 (a x.length :: x) u v
            bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some false)

/-- Genuine clocked `BinaryMachine` oblivious symmetric alternation class `O₂^p`: for every
input length `n`, fixed oblivious witnesses `(u, v)` work uniformly across all `x ∈ {0,1}^n`. -/
def InBM_O2P (L : Word → Bool) : Prop :=
  ∃ (p : Program) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ n : Nat,
      ∃ u v : Word,
        u.length ≤ c₁ * (n + 1) ^ k₁ ∧
        v.length ≤ c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true →
            ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ →
              let pkt := bmTuple3 x u v'
              bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true) ∧
          (L x = false →
            ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ →
              let pkt := bmTuple3 x u' v
              bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some false)

/-- Genuine clocked `BinaryMachine` oblivious symmetric alternation with 1-bit advice `O₂^p / 1`. -/
def InBM_O2P_Advice1 (L : Word → Bool) : Prop :=
  ∃ (p : Program) (a : Nat → Bool) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ n : Nat,
      ∃ u v : Word,
        u.length ≤ c₁ * (n + 1) ^ k₁ ∧
        v.length ≤ c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true →
            ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ →
              let pkt := bmTuple3 (a n :: x) u v'
              bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true) ∧
          (L x = false →
            ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ →
              let pkt := bmTuple3 (a n :: x) u' v
              bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some false)

/-- Genuine clocked `BinaryMachine` third-level alternation class `Σ₃^p` (`∃ u ∀ v ∃ w`) on
`bmTuple4 x u v w` packets clocked in `ct * (|pkt| + 2) ^ kt`. -/
def InBM_Sigma3 (L : Word → Bool) : Prop :=
  ∃ (p : Program) (c₁ k₁ c₂ k₂ c₃ k₃ ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
          ∃ w : Word, w.length ≤ c₃ * (x.length + 1) ^ k₃ ∧
            let pkt := bmTuple4 x u v w
            bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true

/-- Genuine clocked `BinaryMachine` Merlin–Arthur class with 1-bit advice `MA / 1`. -/
def InBM_MA_Advice1 (L : Word → Bool) : Prop :=
  ∃ (p : Program) (a : Nat → Bool) (cw kw cr kr ct kt : Nat),
    ∀ x : Word,
      let mw := cw * (x.length + 1) ^ kw
      let mr := cr * (x.length + 1) ^ kr
      (L x = true →
        ∃ u : Word, u.length ≤ mw ∧
          2 * 2 ^ mr ≤
            3 * ((wordsOfLen mr).filter fun r =>
              let pkt := bmTuple3 (a x.length :: x) u r
              bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true).length) ∧
      (L x = false →
        ∀ u : Word, u.length ≤ mw →
          3 * ((wordsOfLen mr).filter fun r =>
            let pkt := bmTuple3 (a x.length :: x) u r
            bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) == some true).length ≤ 2 ^ mr)

/-! ### Immediate Choice-Free Reductions to Pure-Predicate Classes (`InPoly*`) -/

/-- Choice-free projection `InBM_S2P L → InPolyS2P L` using `bmEvaluate`. -/
theorem inBM_S2P_implies_inPolyS2P_cf {L : Word → Bool} (h : InBM_S2P L) :
    InPolyS2P L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨fun x u v =>
      let pkt := bmTuple3 x u v
      decide (bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true),
    c₁, k₁, c₂, k₂, fun x => ⟨?_, ?_⟩⟩
  · intro hLx
    obtain ⟨u, hu, hall⟩ := (hp x).1 hLx
    exact ⟨u, hu, fun v hv => decide_eq_true (hall v hv)⟩
  · intro hLx
    obtain ⟨v, hv, hall⟩ := (hp x).2 hLx
    refine ⟨v, hv, fun u hu => ?_⟩
    dsimp only
    rw [hall u hu]
    rfl

/-- Choice-free projection `InBM_O2P L → InPolyO2P L` using `bmEvaluate`. -/
theorem inBM_O2P_implies_inPolyO2P_cf {L : Word → Bool} (h : InBM_O2P L) :
    InPolyO2P L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨fun x u v =>
      let pkt := bmTuple3 x u v
      decide (bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true),
    c₁, k₁, c₂, k₂, fun n => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hp n
  refine ⟨u, v, hu, hv, fun x hx => ⟨fun hLx v' hv' => decide_eq_true ((hspec x hx).1 hLx v' hv'),
    fun hLx u' hu' => ?_⟩⟩
  dsimp only
  rw [(hspec x hx).2 hLx u' hu']
  rfl

/-- Choice-free projection `InBM_Sigma2 L → InPolySigma2 L`. -/
theorem inBM_Sigma2_implies_inPolySigma2_cf {L : Word → Bool} (h : InBM_Sigma2 L) :
    InPolySigma2 L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨fun x u v =>
      let pkt := bmTuple3 x u v
      decide (bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true),
    c₁, k₁, c₂, k₂, fun x => ?_⟩
  rw [hp x]
  refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun v =>
    imp_congr_right fun _ => ?_
  dsimp only
  rw [decide_eq_true_eq]

/-- Choice-free projection `InBM_Pi2 L → InPolyPi2 L`. -/
theorem inBM_Pi2_implies_inPolyPi2_cf {L : Word → Bool} (h : InBM_Pi2 L) :
    InPolyPi2 L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨fun x u v =>
      let pkt := bmTuple3 x u v
      decide (bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true),
    c₁, k₁, c₂, k₂, fun x => ?_⟩
  rw [hp x]
  refine forall_congr' fun u => imp_congr_right fun _ => exists_congr fun v =>
    and_congr_right fun _ => ?_
  dsimp only
  rw [decide_eq_true_eq]

/-- Choice-free projection `InBM_Sigma3 L → InPolySigma3 L`. -/
theorem inBM_Sigma3_implies_inPolySigma3_cf {L : Word → Bool} (h : InBM_Sigma3 L) :
    InPolySigma3 L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, c₃, k₃, ct, kt, hp⟩
  refine ⟨fun x u v w =>
      let pkt := bmTuple4 x u v w
      decide (bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true),
    c₁, k₁, c₂, k₂, c₃, k₃, fun x => ?_⟩
  rw [hp x]
  refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun v =>
    imp_congr_right fun _ => exists_congr fun w => and_congr_right fun _ => ?_
  dsimp only
  rw [decide_eq_true_eq]

/-- Choice-free projection `InBM_MA_Advice1 L → InPolyMA_Advice1 L`. -/
theorem inBM_MA_Advice1_implies_inPolyMA_Advice1_cf {L : Word → Bool} (h : InBM_MA_Advice1 L) :
    InPolyMA_Advice1 L := by
  rcases h with ⟨p, a, cw, kw, cr, kr, ct, kt, hp⟩
  refine ⟨fun b x u r =>
      let pkt := bmTuple3 (b :: x) u r
      decide (bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true),
    a, cw, kw, cr, kr, fun x => ?_⟩
  have hbeq : ∀ u, (fun r => decide (bmEvaluate p (bmTuple3 (a x.length :: x) u r)
      (ct * ((bmTuple3 (a x.length :: x) u r).length + 2) ^ kt) = some true)) =
      (fun r => bmEvaluate p (bmTuple3 (a x.length :: x) u r)
        (ct * ((bmTuple3 (a x.length :: x) u r).length + 2) ^ kt) == some true) := by
    intro u; funext r
    cases bmEvaluate p (bmTuple3 (a x.length :: x) u r)
        (ct * ((bmTuple3 (a x.length :: x) u r).length + 2) ^ kt) with
    | none => rfl
    | some b => cases b <;> rfl
  constructor
  · intro hLx
    obtain ⟨u, hu, hm⟩ := (hp x).1 hLx
    refine ⟨u, hu, ?_⟩
    simpa only [hbeq u] using hm
  · intro hLx u hu
    simpa only [hbeq u] using (hp x).2 hLx u hu

/-! ## Section 3: Choice-Free `BinaryBlock` Kernel and `StackBlock` Word-Register Compiler

To verify polynomial-time `BinaryMachine.Program`s without hand-authoring thousands of lines of
raw 1-tape Turing machine state tables for each referee predicate, we build a choice-free
execution kernel (`bmStep` / `bmEvaluate`) for `BinaryBlock.Block`, then compile structured
`k`-register bit-stack machines (`StackBlock k m`) into `BinaryBlock.Block m` with a single
uniform polynomial step-bound theorem (`compileStackBlock_exec`). -/

/-! ### 3A. Choice-Free `BinaryBlock` Execution Lemmas -/

private theorem constRow_bmLookup (next op : Nat) (a : Symbol) :
    GetElem?.getElem? (constRow next op) (bmSymIdx a) = some (next, op) := by
  cases a with | none => rfl | some b => cases b <;> rfl

private theorem branchRow_bmLookup (i0 i1 i2 : Instruction) (a : Symbol) :
    GetElem?.getElem? (branchRow i0 i1 i2) (bmSymIdx a) =
      some (match a with | none => i0 | some false => i1 | some true => i2) := by
  cases a with | none => rfl | some b => cases b <;> rfl

private theorem bmAtom_exec {op : Nat} {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    {t t' : TapeData} (h : Installed (Block.atom op) p base exits) (ha : action op t = some t') :
    Executes (bmStep p) (base, t) 1 (exits 0, t') := by
  have h0 := Nat.add_zero base ▸ h.2.2 0 Nat.zero_lt_one
  refine Executes.next ?_ (Executes.refl _)
  simp only [bmStep, bmLookup, h0, Block.atom, Option.bind_some, List.getElem?_cons_zero]
  rw [constRow_bmLookup]
  simp only [Option.bind_some, h.1 0, ↓reduceIte, ha]
  rfl

private theorem bmBranch3_exec {k : Nat} {b0 b1 b2 : Fin k × Nat} {p : Program}
    {base : Nat} {exits : Fin k → Nat} {t t' : TapeData}
    (h : Installed (Block.branch3 b0 b1 b2) p base exits)
    (ha : action (match t.2.1 with | none => b0.2 | some false => b1.2 | some true => b2.2) t = some t') :
    Executes (bmStep p) (base, t) 1
      (exits (match t.2.1 with | none => b0.1 | some false => b1.1 | some true => b2.1), t') := by
  have h0 := Nat.add_zero base ▸ h.2.2 0 Nat.zero_lt_one
  refine Executes.next ?_ (Executes.refl _)
  rcases t with ⟨l, none | false | true, r⟩ <;>
    (simp only [bmStep, bmLookup, h0, Block.branch3, Option.bind_some, List.getElem?_cons_zero]
     rw [branchRow_bmLookup]
     simp only [Option.bind_some, h.1, ↓reduceIte, ha]
     rfl)

private theorem bmHaltBool_exec (b : Bool) {p : Program} {base : Nat} {exits : Fin 0 → Nat}
    (h : Installed (Block.haltBool b) p base exits) (t : TapeData) :
    Executes (bmStep p) (base, t) 1 (base + 1, write (some b) t) ∧
      bmHaltOutput p (base + 1, write (some b) t) = some b := by
  have h0 := Nat.add_zero base ▸ h.2.2 0 Nat.zero_lt_two
  have h1 := h.2.2 1 Nat.one_lt_two
  refine ⟨Executes.next ?_ (Executes.refl _), ?_⟩
  · simp only [bmStep, bmLookup, h0, Block.haltBool, Option.bind_some, List.getElem?_cons_zero]
    rw [constRow_bmLookup]
    simp only [Option.bind_some, Nat.lt_of_succ_le h.2.1, ↓reduceIte]
    cases b <;> rfl
  · simp only [bmHaltOutput, bmLookup, h1, Block.haltBool, Option.bind_some,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [constRow_bmLookup]
    cases b <;> rfl

/-- Sequence `k` copies of a 1-exit `Block 1`. -/
def bmRepSeq : Nat → Block 1 → Block 1
  | 0, _ => Block.nop
  | n + 1, B => B.seq (bmRepSeq n B)

/-- State count of `bmRepSeq n B`. -/
@[simp] theorem bmRepSeq_len (n : Nat) (B : Block 1) : (bmRepSeq n B).len = n * B.len := by
  induction n with
  | zero => simp [bmRepSeq]
  | succ n ih => simp [bmRepSeq, ih, Nat.succ_mul, Nat.add_comm]

/-- `Block 3` sequential composition (`C₀`, `C₁`, `C₂` for exits `0`, `1`, `2`). -/
def bmSeq3 {k : Nat} (B : Block 3) (C₀ C₁ C₂ : Block k) : Block k :=
  ⟨B.len + C₀.len + C₁.len + C₂.len, fun base exits =>
    let b0 := base + B.len
    let b1 := b0 + C₀.len
    let b2 := b1 + C₁.len
    let ex3 : Fin 3 → Nat := fun
      | ⟨0, _⟩ => entry C₀ b0 exits
      | ⟨1, _⟩ => entry C₁ b1 exits
      | ⟨_ + 2, _⟩ => entry C₂ b2 exits
    B.rows base ex3 ++ C₀.rows b0 exits ++ C₁.rows b1 exits ++ C₂.rows b2 exits,
   fun _ _ => by simp only [List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length,
     C₂.rows_length, Nat.add_assoc]⟩

/-- State count of `bmSeq3 B C₀ C₁ C₂`. -/
@[simp] theorem bmSeq3_len {k : Nat} (B : Block 3) (C₀ C₁ C₂ : Block k) :
    (bmSeq3 B C₀ C₁ C₂).len = B.len + C₀.len + C₁.len + C₂.len := rfl

private def bmExits3 (e0 e1 e2 : Nat) : Fin 3 → Nat
  | ⟨0, _⟩ => e0
  | ⟨1, _⟩ => e1
  | ⟨_ + 2, _⟩ => e2

@[simp] private theorem bmExits3_0 (e0 e1 e2 : Nat) : bmExits3 e0 e1 e2 0 = e0 := rfl
@[simp] private theorem bmExits3_1 (e0 e1 e2 : Nat) : bmExits3 e0 e1 e2 1 = e1 := rfl
@[simp] private theorem bmExits3_2 (e0 e1 e2 : Nat) : bmExits3 e0 e1 e2 2 = e2 := rfl

private theorem Installed.bmSeq3_parts {k : Nat} {B : Block 3} {C₀ C₁ C₂ : Block k}
    {p : Program} {base : Nat} {exits : Fin k → Nat}
    (h : Installed (bmSeq3 B C₀ C₁ C₂) p base exits)
    (h0 : 0 < k ∨ 0 < C₀.len) (h1 : 0 < k ∨ 0 < C₁.len) (h2 : 0 < k ∨ 0 < C₂.len) :
    Installed B p base (bmExits3 (entry C₀ (base + B.len) exits)
        (entry C₁ (base + B.len + C₀.len) exits)
        (entry C₂ (base + B.len + C₀.len + C₁.len) exits)) ∧
      Installed C₀ p (base + B.len) exits ∧
      Installed C₁ p (base + B.len + C₀.len) exits ∧
      Installed C₂ p (base + B.len + C₀.len + C₁.len) exits := by
  obtain ⟨he, hb, hg⟩ := h
  simp only [bmSeq3] at hb hg
  have hb' : base + B.len + C₀.len + C₁.len + C₂.len ≤ p.length := by
    simpa only [Nat.add_assoc] using hb
  have hc0 : Installed C₀ p (base + B.len) exits :=
    ⟨he, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hb'), fun j hj => by
      rw [Nat.add_assoc, hg (B.len + j) (by omega), List.append_assoc, List.append_assoc,
        List.getElem?_append_right ((B.rows_length _ _).symm ▸ Nat.le_add_right _ _),
        B.rows_length, Nat.add_sub_cancel_left,
        List.getElem?_append_left ((C₀.rows_length _ _).symm ▸ hj)]⟩
  have hc1 : Installed C₁ p (base + B.len + C₀.len) exits :=
    ⟨he, Nat.le_trans (Nat.le_add_right _ _) hb', fun j hj => by
      have hr := hg (B.len + C₀.len + j) (by omega)
      simp only [← Nat.add_assoc] at hr
      rw [hr, List.append_assoc,
        List.getElem?_append_right (by rw [List.length_append, B.rows_length, C₀.rows_length]; exact Nat.le_add_right _ _),
        List.length_append, B.rows_length, C₀.rows_length, Nat.add_sub_cancel_left,
        List.getElem?_append_left ((C₁.rows_length _ _).symm ▸ hj)]⟩
  have hc2 : Installed C₂ p (base + B.len + C₀.len + C₁.len) exits :=
    ⟨he, hb', fun j hj => by
      have hr := hg (B.len + C₀.len + C₁.len + j) (by omega)
      simp only [← Nat.add_assoc] at hr
      rw [hr,
        List.getElem?_append_right (by
          rw [List.length_append, List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length]
          exact Nat.le_add_right _ _),
        List.length_append, List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length,
        Nat.add_sub_cancel_left]⟩
  refine ⟨⟨fun i => ?_, Nat.le_trans (Nat.le_add_right _ _) hc0.2.1, fun j hj => ?_⟩, hc0, hc1, hc2⟩
  · rcases i with ⟨_ | _ | _, hi⟩
    · exact hc0.entry_lt h0
    · exact hc1.entry_lt h1
    · exact hc2.entry_lt h2
  · rw [hg j (by omega), List.append_assoc, List.append_assoc,
      List.getElem?_append_left ((B.rows_length _ _).symm ▸ hj)]
    rfl

private theorem entry_bmSeq3 {k : Nat} (B : Block 3) (C₀ C₁ C₂ : Block k)
    (base : Nat) (exits : Fin k → Nat) (hpos : 0 < B.len) :
    entry (bmSeq3 B C₀ C₁ C₂) base exits = base := by
  exact entry_of_pos (by simp only [bmSeq3_len]; omega) base exits

/-- Compile a `Block 2` decision block directly (`0 ↦ false`, `1 ↦ true`) into a `Program`. -/
def bmCompileBoolBlock (B : Block 2) : Program :=
  (B.seq2 (Block.haltBool false) (Block.haltBool true)).toProgram

/-- Evaluation theorem for `bmCompileBoolBlock`: reaching exit `if ans then 1 else 0`
within `fuel` steps yields `bmEvaluate (bmCompileBoolBlock B) x (fuel + 1) = some ans`. -/
theorem bmCompileBoolBlock_eval {B : Block 2} (hpos : 0 < B.len) {x : Word} {fuel : Nat}
    {ans : Bool}
    (hrun : ∀ {exB : Fin 2 → Nat},
      Installed B (bmCompileBoolBlock B) 0 exB →
      ∃ tf td, tf ≤ fuel ∧
        Executes (bmStep (bmCompileBoolBlock B)) (initial x) tf (exB (if ans then 1 else 0), td)) :
    bmEvaluate (bmCompileBoolBlock B) x (fuel + 1) = some ans := by
  have hall : Installed (B.seq2 (Block.haltBool false) (Block.haltBool true))
      (bmCompileBoolBlock B) 0 Fin.elim0 := Installed.toProgram _
  obtain ⟨iB, iF, iT⟩ := hall.seq2_parts (Or.inr (by simp)) (Or.inr (by simp))
  obtain ⟨tf, td, htf, hex⟩ := hrun iB
  have _ := hpos
  cases ans
  · simp only [Bool.false_eq_true, ↓reduceIte, exits2_zero] at hex
    rw [entry_of_pos (by simp)] at hex
    obtain ⟨eh, ho⟩ := bmHaltBool_exec false iF td
    exact bmEvaluate_of_executes_halt (Nat.add_le_add_right htf 1) (execComp hex eh) ho
  · simp only [↓reduceIte, exits2_one] at hex
    rw [entry_of_pos (by simp)] at hex
    obtain ⟨eh, ho⟩ := bmHaltBool_exec true iT td
    exact bmEvaluate_of_executes_halt (Nat.add_le_add_right htf 1) (execComp hex eh) ho

/-! ### 3B. Framed Multi-Register Stack Machine (`StackBlock k m`) and Compiler

We represent `k` `Word` registers `regs = [w₀, ..., w_{k-1}]` on a 1-tape `BinaryMachine` via
`stStackTape regs M := stEncodeFields (regs.map (true :: ·)) ++ stBlanks M` with `M ≥ 2`.
Because every encoded field starts with a `true` sentinel bit and contains no blanks, the entire
register arena has no consecutive `none`s until the trailing blank sentinel `[none, none]`.
Thus `push r b` and `pop r` shift only the suffix of the arena to the right, always returning to
the blank cell immediately before field `0` with `M' ≥ 2`. -/

/-- Trailing blank padding of length `n`. -/
def stBlanks (n : Nat) : List Symbol := List.replicate n none

/-- Field-delimited tape serialization (`none` terminates each field). -/
def stEncodeFields : List Word → List Symbol
  | [] => []
  | w :: ws => w.map some ++ none :: stEncodeFields ws

@[simp] private theorem stEncodeFields_nil : stEncodeFields [] = [] := rfl
@[simp] private theorem stEncodeFields_cons (w : Word) (ws : List Word) :
    stEncodeFields (w :: ws) = w.map some ++ none :: stEncodeFields ws := rfl

private theorem stEncodeFields_append (ws₁ ws₂ : List Word) :
    stEncodeFields (ws₁ ++ ws₂) = stEncodeFields ws₁ ++ stEncodeFields ws₂ := by
  induction ws₁ with
  | nil => rfl
  | cons w ws ih => simp [stEncodeFields, ih, List.append_assoc]

/-- Prefix every register word with a `true` sentinel bit so empty registers remain non-empty fields. -/
def stackWords (regs : List Word) : List Word := regs.map (true :: ·)

/-- Canonical 1-tape representation of `k` registers with `M` trailing blanks. -/
def stStackTape (regs : List Word) (M : Nat) : List Symbol :=
  stEncodeFields (stackWords regs) ++ stBlanks M

/-- Total bit length across all registers. -/
def regsTotalLen : List Word → Nat
  | [] => 0
  | w :: ws => w.length + regsTotalLen ws

private theorem regsTotalLen_set_le (regs : List Word) (i : Nat) (w : Word) :
    regsTotalLen (regs.set i w) ≤ regsTotalLen regs + w.length := by
  induction regs generalizing i with
  | nil => simp [regsTotalLen]
  | cons r rs ih =>
      cases i with
      | zero => simp [List.set, regsTotalLen]; omega
      | succ i =>
          have h := ih i
          simp [List.set, regsTotalLen]
          omega

private theorem regsTotalLen_set_cons (regs : List Word) (i : Nat) (b : Bool) (tl : Word)
    (hi : regs[i]? = some (b :: tl)) :
    regsTotalLen (regs.set i tl) + 1 = regsTotalLen regs := by
  induction regs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          simp [List.set, regsTotalLen, hi]; omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hi
          have h := ih i hi
          simp [List.set, regsTotalLen]; omega

private theorem stSkipFieldRight_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed ((Block.atom 2).seq (Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2)))) p base exits)
    (w : Word) (L R : List Symbol) :
    Executes (bmStep p) (base, L, none, w.map some ++ none :: R) (w.length + 2)
      (exits 0, w.reverse.map some ++ none :: L, none, R) := by
  have h1 := h.seq_left (Or.inr (by simp))
  have h2 := h.seq_right.loop (by simp)
  have e1 := bmAtom_exec h1 (t := (L, none, w.map some ++ none :: R))
    (t' := (none :: L, (w.map some ++ none :: R).head?.getD none, (w.map some ++ none :: R).tail)) rfl
  rw [exits1_app, entry_of_pos (by simp)] at e1
  have hloop : ∀ (u : Word) (L' : List Symbol),
      Executes (bmStep p) (base + 1, L', (u.map some ++ none :: R).head?.getD none,
          (u.map some ++ none :: R).tail)
        (u.length + 1)
        (exits 0, u.reverse.map some ++ L', none, R) := by
    intro u
    induction u with
    | nil =>
        intro L'
        have eb := bmBranch3_exec h2 (t := (L', none, R)) (t' := (L', none, R)) rfl
        simpa using eb
    | cons b u ih =>
        intro L'
        have eb := bmBranch3_exec h2 (t := (L', some b, u.map some ++ none :: R))
          (t' := right (L', some b, u.map some ++ none :: R)) (by cases b <;> rfl)
        dsimp only [Block.atom_len] at eb
        cases b
        · simp only at eb
          have ecomp := execComp eb (ih (some false :: L'))
          rw [show (1 : Nat) + (u.length + 1) = (false :: u).length + 1 by simp only [List.length_cons]; omega] at ecomp
          simpa only [right, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.nil_append, List.append_assoc, List.singleton_append, List.cons_append, List.head?_cons,
            Option.getD_some, List.tail_cons] using ecomp
        · simp only at eb
          have ecomp := execComp eb (ih (some true :: L'))
          rw [show (1 : Nat) + (u.length + 1) = (true :: u).length + 1 by simp only [List.length_cons]; omega] at ecomp
          simpa only [right, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
            List.nil_append, List.append_assoc, List.singleton_append, List.cons_append, List.head?_cons,
            Option.getD_some, List.tail_cons] using ecomp
  have e2 := hloop w (none :: L)
  have eall := execComp e1 e2
  rw [show (1 : Nat) + (w.length + 1) = w.length + 2 by omega] at eall
  simpa only [List.append_assoc] using eall

private theorem stSkipFieldLeft_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed ((Block.atom 1).seq (Block.loop (Block.branch3 (0, 3) (1, 1) (1, 1)))) p base exits)
    (w : Word) (L R : List Symbol) :
    Executes (bmStep p) (base, w.reverse.map some ++ none :: L, none, R) (w.length + 2)
      (exits 0, L, none, w.map some ++ none :: R) := by
  have h1 := h.seq_left (Or.inr (by simp))
  have h2 := h.seq_right.loop (by simp)
  have e1 := bmAtom_exec h1 (t := (w.reverse.map some ++ none :: L, none, R))
    (t' := left (w.reverse.map some ++ none :: L, none, R)) rfl
  rw [exits1_app, entry_of_pos (by simp)] at e1
  have hloop : ∀ (u : Word) (R' : List Symbol),
      Executes (bmStep p) (base + 1, (u.reverse.map some ++ none :: L).tail,
          (u.reverse.map some ++ none :: L).head?.getD none, R')
        (u.length + 1)
        (exits 0, L, none, u.map some ++ R') := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
        intro R'
        have eb := bmBranch3_exec h2 (t := (L, none, R')) (t' := (L, none, R')) rfl
        simpa using eb
    | append_singleton u b ih =>
        intro R'
        have hrev : (u ++ [b]).reverse.map some ++ none :: L =
            some b :: (u.reverse.map some ++ none :: L) := by simp
        rw [hrev]
        have eb := bmBranch3_exec h2 (t := (u.reverse.map some ++ none :: L, some b, R'))
          (t' := left (u.reverse.map some ++ none :: L, some b, R')) (by cases b <;> rfl)
        dsimp only [Block.atom_len] at eb
        cases b
        · simp only at eb
          have ecomp := execComp eb (ih (some false :: R'))
          simpa only [left, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.singleton_append, List.head?_cons, Option.getD_some, List.tail_cons,
            List.length_append, List.length_singleton, Nat.add_comm 1] using ecomp
        · simp only at eb
          have ecomp := execComp eb (ih (some true :: R'))
          simpa only [left, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.singleton_append, List.head?_cons, Option.getD_some, List.tail_cons,
            List.length_append, List.length_singleton, Nat.add_comm 1] using ecomp
  have e2 := hloop w (none :: R)
  have eall := execComp e1 e2
  rw [show (1 : Nat) + (w.length + 1) = w.length + 2 by omega] at eall
  simpa only [left] using eall

private def stSkipRight : Block 1 :=
  (Block.atom 2).seq (Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2)))

private def stSkipLeft : Block 1 :=
  (Block.atom 1).seq (Block.loop (Block.branch3 (0, 3) (1, 1) (1, 1)))

@[simp] private theorem stSkipRight_len : stSkipRight.len = 2 := rfl
@[simp] private theorem stSkipLeft_len : stSkipLeft.len = 2 := rfl

/-- Left-delimited field encoding placing `none` before each serialized word (`none :: w_map` per word). -/
def stEncodeSepLeft : List Word → List Symbol
  | [] => []
  | w :: ws => none :: (w.map some ++ stEncodeSepLeft ws)

@[simp] private theorem stEncodeSepLeft_nil : stEncodeSepLeft [] = [] := rfl
@[simp] private theorem stEncodeSepLeft_cons (w : Word) (ws : List Word) :
    stEncodeSepLeft (w :: ws) = none :: (w.map some ++ stEncodeSepLeft ws) := rfl

private theorem stEncodeSepLeft_append_singleton (ws : List Word) (w : Word) :
    stEncodeSepLeft (ws ++ [w]) = stEncodeSepLeft ws ++ none :: w.map some := by
  induction ws with
  | nil => simp [stEncodeSepLeft]
  | cons u us ih => simp [stEncodeSepLeft, ih, List.append_assoc]

private theorem stSkipFieldsRight_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (ws : List Word) (h : Installed (bmRepSeq ws.length stSkipRight) p base exits)
    (L R : List Symbol) :
    ∃ t ≤ 2 * ws.length + (stEncodeFields ws).length,
      Executes (bmStep p) (entry (bmRepSeq ws.length stSkipRight) base exits, L, none, stEncodeFields ws ++ R) t
        (exits 0, (stEncodeSepLeft ws).reverse ++ L, none, R) := by
  induction ws generalizing base L with
  | nil =>
      refine ⟨0, le_rfl, ?_⟩
      simp only [List.length_nil, stEncodeFields_nil, List.nil_append, stEncodeSepLeft_nil, List.reverse_nil]
      exact Executes.refl _
  | cons w ws ih =>
      simp only [List.length_cons, bmRepSeq] at h
      have hpos : 0 < (bmRepSeq (ws.length + 1) stSkipRight).len := by simp only [bmRepSeq_len, stSkipRight_len]; omega
      have hl := h.seq_left (by
        by_cases h0 : ws.length = 0
        · left; omega
        · right; rw [bmRepSeq_len, stSkipRight_len]; exact Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide))
      have hr := h.seq_right
      have e1 := stSkipFieldRight_exec hl w L (stEncodeFields ws ++ R)
      rw [exits1_app] at e1
      obtain ⟨t2, ht2, e2⟩ := ih hr (w.reverse.map some ++ none :: L)
      have hcomp := execComp e1 e2
      have hst_len : (stEncodeFields (w :: ws)).length = w.length + 1 + (stEncodeFields ws).length := by
        simp only [stEncodeFields_cons, List.length_append, List.length_map, List.length_cons]; omega
      refine ⟨(w.length + 2) + t2, by rw [List.length_cons, hst_len]; omega, ?_⟩
      rw [List.length_cons, entry_of_pos hpos]
      simpa only [stEncodeFields_cons, stEncodeSepLeft_cons, List.reverse_cons, List.reverse_append,
        List.map_reverse, List.singleton_append, List.cons_append, List.nil_append, List.append_assoc] using hcomp

private theorem stSkipFieldsLeft_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (ws : List Word) (h : Installed (bmRepSeq ws.length stSkipLeft) p base exits)
    (L R : List Symbol) :
    ∃ t ≤ 2 * ws.length + (stEncodeFields ws).length,
      Executes (bmStep p) (entry (bmRepSeq ws.length stSkipLeft) base exits, (stEncodeSepLeft ws).reverse ++ L, none, R) t
        (exits 0, L, none, stEncodeFields ws ++ R) := by
  induction ws using List.reverseRecOn generalizing base R with
  | nil =>
      refine ⟨0, le_rfl, ?_⟩
      simp only [List.length_nil, stEncodeFields_nil, stEncodeSepLeft_nil, List.reverse_nil, List.nil_append]
      exact Executes.refl _
  | append_singleton ws w ih =>
      simp only [List.length_append, List.length_singleton, bmRepSeq] at h
      have hpos : 0 < (bmRepSeq (ws.length + 1) stSkipLeft).len := by simp only [bmRepSeq_len, stSkipLeft_len]; omega
      have hl := h.seq_left (by
        by_cases h0 : ws.length = 0
        · left; omega
        · right; rw [bmRepSeq_len, stSkipLeft_len]; exact Nat.mul_pos (Nat.pos_of_ne_zero h0) (by decide))
      have hr := h.seq_right
      have hst : stEncodeFields (ws ++ [w]) = stEncodeFields ws ++ w.map some ++ [none] := by
        simp [stEncodeFields_append]
      have hrev : (stEncodeSepLeft (ws ++ [w])).reverse ++ L =
          w.reverse.map some ++ none :: ((stEncodeSepLeft ws).reverse ++ L) := by
        simp only [stEncodeSepLeft_append_singleton, List.reverse_append, List.reverse_cons,
          List.map_reverse, List.cons_append, List.nil_append, List.append_assoc]
      rw [hrev]
      have e1 := stSkipFieldLeft_exec hl w ((stEncodeSepLeft ws).reverse ++ L) R
      rw [exits1_app] at e1
      obtain ⟨t2, ht2, e2⟩ := ih hr (w.map some ++ none :: R)
      have hcomp := execComp e1 e2
      have hst_len : (stEncodeFields (ws ++ [w])).length = (stEncodeFields ws).length + w.length + 1 := by
        simp only [hst, List.length_append, List.length_map, List.length_cons, List.length_nil]
      refine ⟨(w.length + 2) + t2, by rw [List.length_append, List.length_singleton, hst_len]; omega, ?_⟩
      rw [List.length_append, List.length_singleton, entry_of_pos hpos]
      simpa only [hst, List.singleton_append, List.cons_append, List.nil_append, List.append_assoc] using hcomp

/-- 6-state linear right-shifter inserting `b₀` and halting at the trailing `[none, none]` pair. -/
def stShiftRightCore (b₀ : Bool) : Block 1 :=
  ⟨6, fun base exits =>
    let qF := if b₀ then base + 1 else base
    let qT := if b₀ then base else base + 1
    let row0 := branchRow (base + 3, if b₀ then 5 else 4)
      (base + 4, if b₀ then 5 else 4) (base + 5, if b₀ then 5 else 4)
    let row1 := branchRow (base + 3, if !b₀ then 5 else 4)
      (base + 4, if !b₀ then 5 else 4) (base + 5, if !b₀ then 5 else 4)
    let row2 := branchRow (exits 0, 3) (base + 4, 3) (base + 5, 3)
    [row0, row1, row2, constRow (base + 2) 2, constRow qF 2, constRow qT 2],
   fun _ _ => rfl⟩

@[simp] private theorem stShiftRightCore_len (b₀ : Bool) : (stShiftRightCore b₀).len = 6 := rfl

/-- Guarantee at least two trailing `none` cells in `R` when starting at `none` with `L ≠ []` or `L = []`. -/
def stPadBlanks2 : Block 1 :=
  (Block.atom 2).seq ((Block.atom 2).seq ((Block.atom 1).seq (Block.atom 1)))

@[simp] private theorem stPadBlanks2_len : stPadBlanks2.len = 4 := rfl

private theorem stPadBlanks2_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed stPadBlanks2 p base exits) (L R : List Symbol)
    (hR : ∀ s ∈ R, s = none) :
    ∃ M' ≥ 2,
      Executes (bmStep p) (base, L, none, R) 4 (exits 0, L, none, stBlanks M') := by
  have i1 := h.seq_left (Or.inr (by simp))
  have i2 := h.seq_right.seq_left (Or.inr (by simp))
  have i3 := h.seq_right.seq_right.seq_left (Or.inr (by simp))
  have i4 := h.seq_right.seq_right.seq_right
  cases R with
  | nil =>
      refine ⟨2, le_rfl, ?_⟩
      have s1 := bmAtom_exec i1 (t := (L, none, [])) (t' := (none :: L, none, [])) rfl
      rw [exits1_app, entry_of_pos (by simp)] at s1
      have s2 := bmAtom_exec i2 (t := (none :: L, none, [])) (t' := (none :: none :: L, none, [])) rfl
      rw [exits1_app, entry_of_pos (by simp)] at s2
      have s3 := bmAtom_exec i3 (t := (none :: none :: L, none, [])) (t' := (none :: L, none, [none])) rfl
      rw [exits1_app, entry_of_pos (by simp)] at s3
      have s4 := bmAtom_exec i4 (t := (none :: L, none, [none])) (t' := (L, none, [none, none])) rfl
      exact execComp s1 (execComp s2 (execComp s3 s4))
  | cons a R1 =>
      have ha : a = none := hR a (by simp)
      subst ha
      cases R1 with
      | nil =>
          refine ⟨2, le_rfl, ?_⟩
          have s1 := bmAtom_exec i1 (t := (L, none, [none])) (t' := (none :: L, none, [])) rfl
          rw [exits1_app, entry_of_pos (by simp)] at s1
          have s2 := bmAtom_exec i2 (t := (none :: L, none, [])) (t' := (none :: none :: L, none, [])) rfl
          rw [exits1_app, entry_of_pos (by simp)] at s2
          have s3 := bmAtom_exec i3 (t := (none :: none :: L, none, [])) (t' := (none :: L, none, [none])) rfl
          rw [exits1_app, entry_of_pos (by simp)] at s3
          have s4 := bmAtom_exec i4 (t := (none :: L, none, [none])) (t' := (L, none, [none, none])) rfl
          exact execComp s1 (execComp s2 (execComp s3 s4))
      | cons b R2 =>
          have hb : b = none := hR b (by simp)
          subst hb
          have hR2 : R2 = stBlanks R2.length := by
            clear * - hR
            induction R2 with
            | nil => rfl
            | cons c R2 ih =>
                have hc : c = none := hR c (by simp)
                subst hc
                have htail := ih (fun s hs => hR s (by simp [hs]))
                change (none :: R2) = none :: List.replicate R2.length none
                exact congrArg (none :: ·) htail
          refine ⟨R2.length + 2, by omega, ?_⟩
          have s1 := bmAtom_exec i1 (t := (L, none, none :: none :: R2)) (t' := (none :: L, none, none :: R2)) rfl
          rw [exits1_app, entry_of_pos (by simp)] at s1
          have s2 := bmAtom_exec i2 (t := (none :: L, none, none :: R2)) (t' := (none :: none :: L, none, R2)) rfl
          rw [exits1_app, entry_of_pos (by simp)] at s2
          have s3 := bmAtom_exec i3 (t := (none :: none :: L, none, R2)) (t' := (none :: L, none, none :: R2)) rfl
          rw [exits1_app, entry_of_pos (by simp)] at s3
          have s4 := bmAtom_exec i4 (t := (none :: L, none, none :: R2)) (t' := (L, none, none :: none :: R2)) rfl
          have heq : stBlanks (R2.length + 2) = none :: none :: R2 := by
            simpa [stBlanks, List.replicate_succ] using congrArg (fun x => none :: none :: x) hR2.symm
          rw [← heq] at s4
          exact execComp s1 (execComp s2 (execComp s3 s4))

/-- Serialize `w₀ :: ws` without the final `none` field terminator. -/
def stEncodeFieldsInit : Word → List Word → List Symbol
  | w₀, [] => w₀.map some
  | w₀, w₁ :: ws => w₀.map some ++ none :: stEncodeFieldsInit w₁ ws

private theorem stEncodeFields_eq_init (w₀ : Word) (ws : List Word) :
    stEncodeFields (w₀ :: ws) = stEncodeFieldsInit w₀ ws ++ [none] := by
  induction ws generalizing w₀ with
  | nil => simp [stEncodeFields, stEncodeFieldsInit]
  | cons w₁ ws ih =>
      simp only [stEncodeFields, stEncodeFieldsInit, List.append_assoc, List.cons_append]
      exact congrArg (fun x => w₀.map some ++ none :: x) (ih w₁)

private theorem stEncodeSepLeft_eq_init (w₀ : Word) (ws : List Word) :
    stEncodeSepLeft (w₀ :: ws) = none :: stEncodeFieldsInit w₀ ws := by
  induction ws generalizing w₀ with
  | nil => simp [stEncodeSepLeft, stEncodeFieldsInit]
  | cons w₁ ws ih =>
      simp only [stEncodeSepLeft_cons, stEncodeFieldsInit, ih w₁]

private theorem bmStep_of_row_const {p : Program} {q tgt op : Nat} (hq : p[q]? = some (constRow tgt op))
    (htgt : tgt < p.length) (t t' : TapeData) (ha : action op t = some t') :
    bmStep p (q, t) = some (tgt, t') := by
  simp only [bmStep, bmLookup, hq, Option.bind_some]
  rw [constRow_bmLookup]
  simp only [Option.bind_some, htgt, ↓reduceIte, ha]
  rfl

private theorem bmStep_of_row_branch {p : Program} {q : Nat} {i0 i1 i2 : Instruction}
    (hq : p[q]? = some (branchRow i0 i1 i2))
    (ins : Instruction)
    (l : List Symbol) (t21 : Symbol) (r : List Symbol)
    (hins : ins = match t21 with | none => i0 | some false => i1 | some true => i2)
    (htgt : ins.1 < p.length) (t' : TapeData) (ha : action ins.2 (l, t21, r) = some t') :
    bmStep p (q, (l, t21, r)) = some (ins.1, t') := by
  simp only [bmStep, bmLookup, hq, Option.bind_some]
  rw [branchRow_bmLookup, ← hins]
  simp only [Option.bind_some, htgt, ↓reduceIte, ha]
  rfl

private theorem stShiftRight_word_exec {p : Program} {b₀ : Bool} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (stShiftRightCore b₀) p base exits)
    (b_c : Bool) (u : Word) (L R : List Symbol) :
    let qF := if b₀ then base + 1 else base
    let qT := if b₀ then base else base + 1
    let R_in := u.map some ++ none :: R
    ∃ t ≤ 2 * u.length + 2,
      Executes (bmStep p) (if b_c then qT else qF, L, R_in.head?.getD none, R_in.tail) t
        (base + 2, (u.reverse.map some) ++ some b_c :: L, R.head?.getD none, R.tail) := by
  have hlt_q : ∀ i < 6, base + i < p.length := fun i hi =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) (stShiftRightCore_len b₀ ▸ h.2.1)
  have hr : ∀ i < 6, p[base + i]? = GetElem?.getElem? ((stShiftRightCore b₀).rows base exits) i :=
    fun i hi => h.2.2 i (by simp only [stShiftRightCore_len]; omega)
  let qF := if b₀ then base + 1 else base
  let qT := if b₀ then base else base + 1
  have hqF_lt : qF < p.length := by cases b₀ <;> simp only [qF] <;> [exact hlt_q 0 (by omega); exact hlt_q 1 (by omega)]
  have hqT_lt : qT < p.length := by cases b₀ <;> simp only [qT] <;> [exact hlt_q 1 (by omega); exact hlt_q 0 (by omega)]
  have hrF : p[qF]? = some (branchRow (base + 3, 4) (base + 4, 4) (base + 5, 4)) := by
    cases b₀
    · exact (Nat.add_zero base ▸ hr 0 (by omega))
    · exact hr 1 (by omega)
  have hrT : p[qT]? = some (branchRow (base + 3, 5) (base + 4, 5) (base + 5, 5)) := by
    cases b₀
    · exact hr 1 (by omega)
    · exact (Nat.add_zero base ▸ hr 0 (by omega))
  have hr3 : p[base + 3]? = some (constRow (base + 2) 2) := hr 3 (by omega)
  have hr4 : p[base + 4]? = some (constRow qF 2) := hr 4 (by omega)
  have hr5 : p[base + 5]? = some (constRow qT 2) := hr 5 (by omega)
  have step_carry : ∀ (c : Bool) (hd : Symbol) (L' R' : List Symbol),
      let qNxt := match hd with | none => base + 3 | some false => base + 4 | some true => base + 5
      bmStep p (if c then qT else qF, L', hd, R') = some (qNxt, L', some c, R') := by
    intro c hd L' R'
    cases c with
    | false =>
        cases hd with
        | none => exact bmStep_of_row_branch hrF (base + 3, 4) L' none R' rfl (hlt_q 3 (by omega)) _ rfl
        | some b =>
            cases b with
            | false => exact bmStep_of_row_branch hrF (base + 4, 4) L' (some false) R' rfl (hlt_q 4 (by omega)) _ rfl
            | true => exact bmStep_of_row_branch hrF (base + 5, 4) L' (some true) R' rfl (hlt_q 5 (by omega)) _ rfl
    | true =>
        cases hd with
        | none => exact bmStep_of_row_branch hrT (base + 3, 5) L' none R' rfl (hlt_q 3 (by omega)) _ rfl
        | some b =>
            cases b with
            | false => exact bmStep_of_row_branch hrT (base + 4, 5) L' (some false) R' rfl (hlt_q 4 (by omega)) _ rfl
            | true => exact bmStep_of_row_branch hrT (base + 5, 5) L' (some true) R' rfl (hlt_q 5 (by omega)) _ rfl
  have step_move : ∀ (idx : Nat) (_ : idx = 3 ∨ idx = 4 ∨ idx = 5) (L' : List Symbol) (hd : Symbol) (R' : List Symbol),
      let tgt := if idx = 3 then base + 2 else if idx = 4 then qF else qT
      bmStep p (base + idx, L', hd, R') = some (tgt, hd :: L', R'.head?.getD none, R'.tail) := by
    intro idx hidx L' hd R'
    rcases hidx with rfl | rfl | rfl
    · exact bmStep_of_row_const hr3 (hlt_q 2 (by omega)) (L', hd, R') _ rfl
    · exact bmStep_of_row_const hr4 hqF_lt (L', hd, R') _ rfl
    · exact bmStep_of_row_const hr5 hqT_lt (L', hd, R') _ rfl
  induction u generalizing b_c L with
  | nil =>
      have s1 := step_carry b_c none L R
      have s2 := step_move 3 (Or.inl rfl) L (some b_c) R
      exact ⟨2, le_rfl, Executes.next s1 (Executes.next s2 (Executes.refl _))⟩
  | cons a u ih =>
      have s1 := step_carry b_c (some a) L (u.map some ++ none :: R)
      cases a
      · have s2 := step_move 4 (Or.inr (Or.inl rfl)) L (some b_c) (u.map some ++ none :: R)
        obtain ⟨t', ht', e'⟩ := ih false (some b_c :: L)
        refine ⟨t' + 1 + 1, by simp only [List.length_cons]; omega, ?_⟩
        simpa only [List.map_cons, List.cons_append, List.head?_cons, Option.getD_some,
          List.tail_cons, List.reverse_cons, List.map_append, List.map_nil, List.nil_append,
          List.append_assoc, List.singleton_append, List.map_reverse] using Executes.next s1 (Executes.next s2 e')
      · have s2 := step_move 5 (Or.inr (Or.inr rfl)) L (some b_c) (u.map some ++ none :: R)
        obtain ⟨t', ht', e'⟩ := ih true (some b_c :: L)
        refine ⟨t' + 1 + 1, by simp only [List.length_cons]; omega, ?_⟩
        simpa only [List.map_cons, List.cons_append, List.head?_cons, Option.getD_some,
          List.tail_cons, List.reverse_cons, List.map_append, List.map_nil, List.nil_append,
          List.append_assoc, List.singleton_append, List.map_reverse] using Executes.next s1 (Executes.next s2 e')

private theorem stShiftRight_fields_exec {p : Program} {b₀ : Bool} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (stShiftRightCore b₀) p base exits)
    (ws : List Word) (hws : ∀ u ∈ ws, u ≠ []) (L R : List Symbol) :
    let R_in := stEncodeFields ws ++ none :: R
    ∃ t ≤ 2 * (stEncodeFields ws).length + 1,
      Executes (bmStep p) (base + 2, L, R_in.head?.getD none, R_in.tail) t
        (exits 0, (stEncodeSepLeft ws).reverse ++ L, none, R) := by
  have hlt_q : ∀ i < 6, base + i < p.length := fun i hi =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) (stShiftRightCore_len b₀ ▸ h.2.1)
  have hr : ∀ i < 6, p[base + i]? = GetElem?.getElem? ((stShiftRightCore b₀).rows base exits) i :=
    fun i hi => h.2.2 i (by simp only [stShiftRightCore_len]; omega)
  let qF := if b₀ then base + 1 else base
  let qT := if b₀ then base else base + 1
  have hqF_lt : qF < p.length := by cases b₀ <;> simp only [qF] <;> [exact hlt_q 0 (by omega); exact hlt_q 1 (by omega)]
  have hqT_lt : qT < p.length := by cases b₀ <;> simp only [qT] <;> [exact hlt_q 1 (by omega); exact hlt_q 0 (by omega)]
  have hr2 : p[base + 2]? = some (branchRow (exits 0, 3) (base + 4, 3) (base + 5, 3)) := hr 2 (by omega)
  have hr4 : p[base + 4]? = some (constRow qF 2) := hr 4 (by omega)
  have hr5 : p[base + 5]? = some (constRow qT 2) := hr 5 (by omega)
  induction ws generalizing L with
  | nil =>
      simp only [stEncodeFields_nil, List.nil_append, List.length_nil, stEncodeSepLeft_nil,
        List.reverse_nil, Nat.mul_zero, Nat.zero_add, List.head?_cons, Option.getD_some, List.tail_cons]
      have s1 := bmStep_of_row_branch hr2 (exits 0, 3) L none R rfl (h.1 0) _ rfl
      exact ⟨1, le_rfl, Executes.next s1 (Executes.refl _)⟩
  | cons w ws ih =>
      have hw := hws w (List.mem_cons_self ..)
      cases w with
      | nil => exact False.elim (hw rfl)
      | cons c u =>
          have s1 : bmStep p (base + 2, L, some c, u.map some ++ none :: (stEncodeFields ws ++ none :: R)) =
              some (if c then base + 5 else base + 4, L, none, u.map some ++ none :: (stEncodeFields ws ++ none :: R)) := by
            cases c
            · exact bmStep_of_row_branch hr2 (base + 4, 3) L (some false) _ rfl (hlt_q 4 (by omega)) _ rfl
            · exact bmStep_of_row_branch hr2 (base + 5, 3) L (some true) _ rfl (hlt_q 5 (by omega)) _ rfl
          have s2 : bmStep p (if c then base + 5 else base + 4, L, none, u.map some ++ none :: (stEncodeFields ws ++ none :: R)) =
              some (if c then qT else qF, none :: L,
                (u.map some ++ none :: (stEncodeFields ws ++ none :: R)).head?.getD none,
                (u.map some ++ none :: (stEncodeFields ws ++ none :: R)).tail) := by
            cases c
            · exact bmStep_of_row_const hr4 hqF_lt (L, none, u.map some ++ none :: (stEncodeFields ws ++ none :: R)) _ rfl
            · exact bmStep_of_row_const hr5 hqT_lt (L, none, u.map some ++ none :: (stEncodeFields ws ++ none :: R)) _ rfl
          obtain ⟨tw, htw, ew⟩ := stShiftRight_word_exec h c u (none :: L) (stEncodeFields ws ++ none :: R)
          obtain ⟨tws, htws, ews⟩ := ih (fun z hz => hws z (List.mem_cons_of_mem _ hz)) (u.reverse.map some ++ some c :: none :: L)
          have hst_len : (stEncodeFields ((c :: u) :: ws)).length = u.length + 2 + (stEncodeFields ws).length := by
            simp only [stEncodeFields_cons, List.map_cons, List.cons_append, List.length_append,
              List.length_cons, List.length_map]; omega
          refine ⟨tw + tws + 1 + 1, by rw [hst_len]; omega, ?_⟩
          simpa only [stEncodeFields_cons, stEncodeSepLeft_cons, List.map_cons, List.cons_append,
            List.head?_cons, Option.getD_some, List.tail_cons, List.reverse_append, List.reverse_cons,
            List.map_reverse, List.singleton_append, List.nil_append, List.append_assoc] using
            Executes.next s1 (Executes.next s2 (execComp ew ews))

private theorem stShiftRightCore_exec {p : Program} {b₀ : Bool} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (stShiftRightCore b₀) p base exits)
    (w₀ : Word) (ws : List Word) (hws : ∀ u ∈ ws, u ≠ []) (L R : List Symbol) :
    let R_in := stEncodeFields (w₀ :: ws) ++ none :: R
    ∃ t ≤ 2 * (stEncodeFieldsInit w₀ ws).length + 5,
      Executes (bmStep p) (base, L, R_in.head?.getD none, R_in.tail) t
        (exits 0, (stEncodeFieldsInit (b₀ :: w₀) ws).reverse ++ L, none, R) := by
  obtain ⟨tw, htw, ew⟩ := stShiftRight_word_exec h b₀ w₀ L (stEncodeFields ws ++ none :: R)
  obtain ⟨tws, htws, ews⟩ := stShiftRight_fields_exec h ws hws (w₀.reverse.map some ++ some b₀ :: L) R
  have hq0 : (if b₀ then (if b₀ then base else base + 1) else (if b₀ then base + 1 else base)) = base := by
    cases b₀ <;> rfl
  rw [hq0] at ew
  have hcomp := execComp ew ews
  have hL : (stEncodeSepLeft ws).reverse ++ (w₀.reverse.map some ++ some b₀ :: L) =
      (stEncodeFieldsInit (b₀ :: w₀) ws).reverse ++ L := by
    cases ws with
    | nil =>
        simp only [stEncodeSepLeft_nil, List.reverse_nil, List.nil_append, stEncodeFieldsInit,
          List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append, List.map_reverse]
    | cons w₁ ws' =>
        rw [stEncodeSepLeft_eq_init w₁ ws']
        simp only [stEncodeFieldsInit, List.map_cons, List.cons_append, List.reverse_append,
          List.reverse_cons, List.nil_append, List.append_assoc, List.map_reverse]
  rw [hL] at hcomp
  refine ⟨tw + tws, ?_, ?_⟩
  · have h2 : w₀.length + (stEncodeFields ws).length ≤ (stEncodeFieldsInit w₀ ws).length + 1 := by
      cases ws with
      | nil => simp [stEncodeFields, stEncodeFieldsInit]
      | cons w₁ ws' =>
          have h1 : stEncodeFields (w₁ :: ws') = stEncodeFieldsInit w₁ ws' ++ [none] :=
            stEncodeFields_eq_init w₁ ws'
          simp only [h1, stEncodeFieldsInit, List.length_append, List.length_map,
            List.length_cons, List.length_nil]
          omega
    omega
  · simpa only [stEncodeFields_cons, List.cons_append, List.append_assoc] using hcomp

/-- 10-state linear left-shifter deleting the symbol under the cursor and halting at the
trailing `[none, none]` pair (`M' = M + 2`). -/
def stShiftLeftCore : Block 1 :=
  ⟨10, fun base exits =>
    [ constRow (base + 1) 2,
      branchRow (base + 4, 2) (base + 2, 1) (base + 3, 1),
      constRow (base + 5) 4,
      constRow (base + 5) 5,
      branchRow (base + 7, 1) (base + 6, 1) (base + 6, 1),
      constRow base 2,
      constRow (base + 8) 1,
      constRow (base + 9) 1,
      constRow (base + 5) 3,
      constRow (exits 0) 3 ],
   fun _ _ => rfl⟩

@[simp] private theorem stShiftLeftCore_len : stShiftLeftCore.len = 10 := rfl

private theorem stShiftLeft_step_word {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed stShiftLeftCore p base exits) (u : Word) (L' : List Symbol) (hd' : Symbol)
    (R' : List Symbol) :
    ∃ hd'' : Symbol,
      Executes (bmStep p) (base, L', hd', u.map some ++ R') (4 * u.length)
        (base, u.reverse.map some ++ L', hd'', R') := by
  have hlt : ∀ i < 10, base + i < p.length := fun i hi =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) (stShiftLeftCore_len ▸ h.2.1)
  have hr0 : p[base]? = some (constRow (base + 1) 2) :=
    Nat.add_zero base ▸ h.2.2 0 (by simp only [stShiftLeftCore_len]; omega)
  have hr1 : p[base + 1]? = some (branchRow (base + 4, 2) (base + 2, 1) (base + 3, 1)) :=
    h.2.2 1 (by simp only [stShiftLeftCore_len]; omega)
  have hr2 : p[base + 2]? = some (constRow (base + 5) 4) :=
    h.2.2 2 (by simp only [stShiftLeftCore_len]; omega)
  have hr3 : p[base + 3]? = some (constRow (base + 5) 5) :=
    h.2.2 3 (by simp only [stShiftLeftCore_len]; omega)
  have hr5 : p[base + 5]? = some (constRow base 2) :=
    h.2.2 5 (by simp only [stShiftLeftCore_len]; omega)
  induction u generalizing L' hd' with
  | nil => exact ⟨hd', Executes.refl _⟩
  | cons b u ih =>
      have s0 := bmStep_of_row_const hr0 (hlt 1 (by omega)) (L', hd', some b :: (u.map some ++ R'))
        (hd' :: L', some b, u.map some ++ R') rfl
      have s1 : bmStep p (base + 1, hd' :: L', some b, u.map some ++ R') =
          some (if b then base + 3 else base + 2, L', hd', some b :: (u.map some ++ R')) := by
        cases b
        · exact bmStep_of_row_branch hr1 (base + 2, 1) (hd' :: L') (some false) (u.map some ++ R')
            rfl (hlt 2 (by omega)) _ rfl
        · exact bmStep_of_row_branch hr1 (base + 3, 1) (hd' :: L') (some true) (u.map some ++ R')
            rfl (hlt 3 (by omega)) _ rfl
      have s2 : bmStep p (if b then base + 3 else base + 2, L', hd', some b :: (u.map some ++ R')) =
          some (base + 5, L', some b, some b :: (u.map some ++ R')) := by
        cases b
        · exact bmStep_of_row_const hr2 (hlt 5 (by omega)) _ _ rfl
        · exact bmStep_of_row_const hr3 (hlt 5 (by omega)) _ _ rfl
      have s3 := bmStep_of_row_const hr5 (hlt 0 (by omega))
        (L', some b, some b :: (u.map some ++ R')) (some b :: L', some b, u.map some ++ R') rfl
      have step4 := Executes.next s0 (Executes.next s1 (Executes.next s2 (Executes.next s3 (Executes.refl _))))
      obtain ⟨hd'', rem⟩ := ih (some b :: L') (some b)
      have hcomp := execComp step4 rem
      rw [show 4 + 4 * u.length = 4 * (b :: u).length by simp only [List.length_cons, Nat.mul_add]; omega] at hcomp
      exact ⟨hd'', by simpa only [List.map_cons, List.cons_append, List.reverse_cons,
        List.map_append, List.map_nil, List.nil_append, List.append_assoc, List.singleton_append] using hcomp⟩

private theorem stShiftLeftCore_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed stShiftLeftCore p base exits)
    (w₀ : Word) (ws : List Word) (hws : ∀ u ∈ ws, u ≠ []) (L : List Symbol) (hd : Symbol) (M : Nat) :
    let body := stEncodeFieldsInit w₀ ws
    ∃ t ≤ 6 * body.length + 5,
      Executes (bmStep p) (base, L, hd, body ++ none :: none :: stBlanks M) t
        (exits 0, body.reverse ++ L, none, stBlanks (M + 2)) := by
  have hlt : ∀ i < 10, base + i < p.length := fun i hi =>
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi base) (stShiftLeftCore_len ▸ h.2.1)
  have hr0 : p[base]? = some (constRow (base + 1) 2) :=
    Nat.add_zero base ▸ h.2.2 0 (by simp only [stShiftLeftCore_len]; omega)
  have hr1 : p[base + 1]? = some (branchRow (base + 4, 2) (base + 2, 1) (base + 3, 1)) :=
    h.2.2 1 (by simp only [stShiftLeftCore_len]; omega)
  have hr4 : p[base + 4]? = some (branchRow (base + 7, 1) (base + 6, 1) (base + 6, 1)) :=
    h.2.2 4 (by simp only [stShiftLeftCore_len]; omega)
  have hr5 : p[base + 5]? = some (constRow base 2) :=
    h.2.2 5 (by simp only [stShiftLeftCore_len]; omega)
  have hr6 : p[base + 6]? = some (constRow (base + 8) 1) :=
    h.2.2 6 (by simp only [stShiftLeftCore_len]; omega)
  have hr7 : p[base + 7]? = some (constRow (base + 9) 1) :=
    h.2.2 7 (by simp only [stShiftLeftCore_len]; omega)
  have hr8 : p[base + 8]? = some (constRow (base + 5) 3) :=
    h.2.2 8 (by simp only [stShiftLeftCore_len]; omega)
  have hr9 : p[base + 9]? = some (constRow (exits 0) 3) :=
    h.2.2 9 (by simp only [stShiftLeftCore_len]; omega)
  have step_sep : ∀ L' hd' (c : Bool) R',
      Executes (bmStep p) (base, L', hd', none :: some c :: R') 6
        (base, none :: L', none, some c :: R') := by
    intro L' hd' c R'
    have s0 := bmStep_of_row_const hr0 (hlt 1 (by omega)) (L', hd', none :: some c :: R') _ rfl
    have s1 := bmStep_of_row_branch hr1 (base + 4, 2) (hd' :: L') none (some c :: R') rfl (hlt 4 (by omega)) _ rfl
    have s2 : bmStep p (base + 4, none :: hd' :: L', some c, R') =
        some (base + 6, hd' :: L', none, some c :: R') := by
      cases c
      · exact bmStep_of_row_branch hr4 (base + 6, 1) (none :: hd' :: L') (some false) R' rfl (hlt 6 (by omega)) _ rfl
      · exact bmStep_of_row_branch hr4 (base + 6, 1) (none :: hd' :: L') (some true) R' rfl (hlt 6 (by omega)) _ rfl
    have s3 := bmStep_of_row_const hr6 (hlt 8 (by omega)) (hd' :: L', none, some c :: R') _ rfl
    have s4 := bmStep_of_row_const hr8 (hlt 5 (by omega)) (L', hd', none :: some c :: R') _ rfl
    have s5 := bmStep_of_row_const hr5 (hlt 0 (by omega)) (L', none, none :: some c :: R') _ rfl
    exact Executes.next s0 (Executes.next s1 (Executes.next s2
      (Executes.next s3 (Executes.next s4 (Executes.next s5 (Executes.refl _))))))
  have step_end : ∀ L' hd',
      Executes (bmStep p) (base, L', hd', none :: none :: stBlanks M) 5
        (exits 0, L', none, stBlanks (M + 2)) := by
    intro L' hd'
    have s0 := bmStep_of_row_const hr0 (hlt 1 (by omega)) (L', hd', none :: none :: stBlanks M) _ rfl
    have s1 := bmStep_of_row_branch hr1 (base + 4, 2) (hd' :: L') none (none :: stBlanks M) rfl (hlt 4 (by omega)) _ rfl
    have s2 : bmStep p (base + 4, none :: hd' :: L', none, stBlanks M) =
        some (base + 7, hd' :: L', none, none :: stBlanks M) :=
      bmStep_of_row_branch hr4 (base + 7, 1) (none :: hd' :: L') none (stBlanks M) rfl (hlt 7 (by omega)) _ rfl
    have s3 := bmStep_of_row_const hr7 (hlt 9 (by omega)) (hd' :: L', none, none :: stBlanks M) _ rfl
    have s4 := bmStep_of_row_const hr9 (h.1 0) (L', hd', none :: none :: stBlanks M)
      (L', none, stBlanks (M + 2))
      (by simp only [action, write, stBlanks, List.replicate_succ, ↓reduceIte]; rfl)
    exact Executes.next s0 (Executes.next s1 (Executes.next s2 (Executes.next s3 (Executes.next s4 (Executes.refl _)))))
  induction ws generalizing w₀ L hd with
  | nil =>
      obtain ⟨hd'', ew⟩ := stShiftLeft_step_word h w₀ L hd (none :: none :: stBlanks M)
      have ee := step_end (w₀.reverse.map some ++ L) hd''
      refine ⟨4 * w₀.length + 5, by simp only [stEncodeFieldsInit, List.length_map]; omega, ?_⟩
      simpa only [stEncodeFieldsInit, List.map_reverse] using execComp ew ee
  | cons w₁ ws ih =>
      have hw₁ : w₁ ≠ [] := hws w₁ (List.mem_cons_self ..)
      cases w₁ with
      | nil => exact False.elim (hw₁ rfl)
      | cons c u =>
          dsimp only
          have hinit_split : stEncodeFieldsInit w₀ ((c :: u) :: ws) ++ none :: none :: stBlanks M =
              w₀.map some ++ none :: some c :: (stEncodeFieldsInit u ws ++ none :: none :: stBlanks M) := by
            cases ws <;> simp only [stEncodeFieldsInit, List.map_cons, List.cons_append, List.append_assoc]
          have hrev_split : (stEncodeFieldsInit w₀ ((c :: u) :: ws)).reverse =
              (stEncodeFieldsInit u ws).reverse ++ [some c, none] ++ w₀.reverse.map some := by
            cases ws <;> simp only [stEncodeFieldsInit, List.map_cons, List.cons_append,
              List.reverse_append, List.reverse_cons, List.nil_append,
              List.append_assoc, List.map_reverse]
          have hlen_eq : (stEncodeFieldsInit w₀ ((c :: u) :: ws)).length =
              w₀.length + 2 + (stEncodeFieldsInit u ws).length := by
            cases ws <;> simp only [stEncodeFieldsInit, List.map_cons, List.length_append,
              List.length_map, List.length_cons] <;> omega
          rw [hinit_split]
          obtain ⟨hd'', ew⟩ := stShiftLeft_step_word h w₀ L hd (none :: some c :: (stEncodeFieldsInit u ws ++ none :: none :: stBlanks M))
          have esep := step_sep (w₀.reverse.map some ++ L) hd'' c (stEncodeFieldsInit u ws ++ none :: none :: stBlanks M)
          obtain ⟨hd''', ec⟩ := stShiftLeft_step_word h [c] (none :: (w₀.reverse.map some ++ L)) none
            (stEncodeFieldsInit u ws ++ none :: none :: stBlanks M)
          obtain ⟨t_rem, ht_rem, erem⟩ := ih u (fun z hz => hws z (List.mem_cons_of_mem _ hz))
            (some c :: none :: (w₀.reverse.map some ++ L)) hd'''
          have ec' : Executes (bmStep p) (base, none :: (w₀.reverse.map some ++ L), none,
              some c :: (stEncodeFieldsInit u ws ++ none :: none :: stBlanks M))
              4 (base, some c :: none :: (w₀.reverse.map some ++ L), hd''',
                stEncodeFieldsInit u ws ++ none :: none :: stBlanks M) := by
            rw [show (4 : Nat) = 4 * [c].length from rfl]
            simpa only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
              List.reverse_cons, List.reverse_nil] using ec
          have hfull := execComp (execComp ew esep) (execComp ec' erem)
          have hL_eq : (stEncodeFieldsInit u ws).reverse ++ (some c :: none :: (w₀.reverse.map some ++ L)) =
              (stEncodeFieldsInit w₀ ((c :: u) :: ws)).reverse ++ L := by
            rw [hrev_split]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          have ht_eq : (4 * w₀.length + 6) + (4 + t_rem) = 4 * w₀.length + 6 + 4 + t_rem := by omega
          rw [hL_eq, ht_eq] at hfull
          exact ⟨4 * w₀.length + 6 + 4 + t_rem, by rw [hlen_eq]; omega, hfull⟩

private theorem stEncodeSepLeft_append (xs ys : List Word) :
    stEncodeSepLeft (xs ++ ys) = stEncodeSepLeft xs ++ stEncodeSepLeft ys := by
  induction xs with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append, stEncodeSepLeft_cons, ih, List.append_assoc]

private theorem stEncodeSepLeft_cons_true (w : Word) (ws : List Word) :
    stEncodeSepLeft ((true :: w) :: ws) = none :: some true :: stEncodeFieldsInit w ws := by
  cases ws with
  | nil => simp [stEncodeSepLeft, stEncodeFieldsInit]
  | cons w₁ ws' =>
      rw [stEncodeSepLeft_cons, stEncodeSepLeft_eq_init w₁ ws']
      simp only [stEncodeFieldsInit, List.map_cons, List.cons_append]

private theorem stEncodeFieldsInit_len_le (w : Word) (ws : List Word) :
    (stEncodeFieldsInit w ws).length ≤ w.length + (stEncodeFields ws).length := by
  cases ws with
  | nil => simp [stEncodeFieldsInit, stEncodeFields]
  | cons w₁ ws' =>
      have h1 := stEncodeFields_eq_init w₁ ws'
      simp only [stEncodeFieldsInit, h1, List.length_append, List.length_map,
        List.length_cons, List.length_nil]
      omega

private theorem stEncodeFields_stackWords_len (regs : List Word) :
    (stEncodeFields (stackWords regs)).length = regsTotalLen regs + 2 * regs.length := by
  induction regs with
  | nil => rfl
  | cons w ws ih =>
      change (stEncodeFields ((true :: w) :: stackWords ws)).length =
        w.length + regsTotalLen ws + 2 * (ws.length + 1)
      simp only [stEncodeFields_cons, List.map_cons, List.cons_append,
        List.length_append, List.length_cons, List.length_map]
      omega

private theorem stackWords_ne_nil (regs : List Word) : ∀ u ∈ stackWords regs, u ≠ [] := by
  intro u hu
  simp only [stackWords, List.mem_map] at hu
  obtain ⟨w, _, rfl⟩ := hu
  simp

private theorem stStackWords_split {regs : List Word} {i : Nat} (hi : i < regs.length)
    (w : Word) (hw : regs[i] = w) :
    stackWords regs = stackWords (regs.take i) ++ (true :: w) :: stackWords (regs.drop (i + 1)) := by
  have hsplit : regs = regs.take i ++ regs[i] :: regs.drop (i + 1) := by
    have := List.take_append_drop i regs
    rw [List.drop_eq_getElem_cons hi] at this
    exact this.symm
  conv_lhs => rw [hsplit, hw]
  simp only [stackWords, List.map_append, List.map_cons]

private theorem list_set_split {α : Type*} (l : List α) (i : Nat) (z : α) (hi : i < l.length) :
    l.set i z = l.take i ++ z :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => exact absurd hi (by simp)
  | cons a as ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [List.set_cons_succ, List.take_succ_cons, List.drop_succ_cons,
            List.cons_append]
          exact congrArg (a :: ·) (ih i (Nat.lt_of_succ_lt_succ hi))

private theorem stStackWords_set_split {regs : List Word} {i : Nat} (hi : i < regs.length) (z : Word) :
    stackWords (regs.set i z) = stackWords (regs.take i) ++ (true :: z) :: stackWords (regs.drop (i + 1)) := by
  rw [list_set_split regs i z hi]
  simp only [stackWords, List.map_append, List.map_cons]

private theorem stEncodeSepLeft_rev_stackSet {regs : List Word} {i : Nat} (hi : i < regs.length)
    (z : Word) (L : List Symbol) :
    (stEncodeSepLeft (stackWords (regs.set i z))).reverse ++ L =
      (stEncodeFieldsInit z (stackWords (regs.drop (i + 1)))).reverse ++
        some true :: none :: ((stEncodeSepLeft (stackWords (regs.take i))).reverse ++ L) := by
  rw [stStackWords_set_split hi z, stEncodeSepLeft_append, stEncodeSepLeft_cons_true]
  simp only [List.reverse_append, List.reverse_cons, List.nil_append,
    List.cons_append, List.append_assoc]

private theorem stRegs_drop_total_len (regs : List Word) (i : Nat) :
    regsTotalLen (regs.take i) + regsTotalLen (regs.drop (i + 1)) ≤ regsTotalLen regs := by
  induction regs generalizing i with
  | nil => simp [regsTotalLen]
  | cons r rs ih =>
      cases i with
      | zero => simp [regsTotalLen]
      | succ i =>
          have h := ih i
          simp only [List.take_succ_cons, List.drop_succ_cons, regsTotalLen]
          omega

private theorem regsTotalLen_append (xs ys : List Word) :
    regsTotalLen (xs ++ ys) = regsTotalLen xs + regsTotalLen ys := by
  induction xs with
  | nil => simp only [List.nil_append, regsTotalLen, Nat.zero_add]
  | cons x xs ih => simp only [List.cons_append, regsTotalLen, ih, Nat.add_assoc]

private theorem stRegs_split_total_len (regs : List Word) {i : Nat} (hi : i < regs.length) :
    regsTotalLen (regs.take i) + regs[i].length + regsTotalLen (regs.drop (i + 1)) = regsTotalLen regs := by
  have hsplit : regs = regs.take i ++ regs[i] :: regs.drop (i + 1) := by
    have := List.take_append_drop i regs
    rw [List.drop_eq_getElem_cons hi] at this
    exact this.symm
  conv_rhs => rw [hsplit, regsTotalLen_append]
  simp only [regsTotalLen]; omega

private theorem entry_bmRepSeq_seq {n m : Nat} (B : Block 1) (C : Block m) (base : Nat)
    (exits : Fin m → Nat) (hC : 0 < C.len) :
    entry (bmRepSeq n B) base (exits1 (entry C (base + (bmRepSeq n B).len) exits)) = base := by
  have hCne : C.len ≠ 0 := Nat.ne_of_gt hC
  by_cases h0 : n = 0
  · subst h0; simp [entry, bmRepSeq, hCne]
  · by_cases hB : B.len = 0
    · simp [entry, bmRepSeq_len, hB, hCne]
    · have hm : n * B.len ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero hB))
      simp [entry, bmRepSeq_len, hm]

/-- Push one bit `b` onto register `r` of a `k`-register framed stack tape. -/
def stPushBlock (k : Nat) (r : Fin k) (b : Bool) : Block 1 :=
  (bmRepSeq r.val stSkipRight).seq
    ((Block.atom 2).seq ((Block.atom 2).seq
      ((stShiftRightCore b).seq
        (stPadBlanks2.seq (bmRepSeq k stSkipLeft)))))

@[simp] private theorem stPushBlock_len (k : Nat) (r : Fin k) (b : Bool) :
    (stPushBlock k r b).len = 2 * r.val + 2 * k + 12 := by
  simp only [stPushBlock, Block.seq_len, bmRepSeq_len, stSkipRight_len, stSkipLeft_len,
    Block.atom_len, stShiftRightCore_len, stPadBlanks2_len]
  omega

private theorem stPushBlock_exec {k : Nat} (r : Fin k) (b : Bool)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (stPushBlock k r b) p base exits)
    (regs : List Word) (hlen : regs.length = k) (L : List Symbol) (M : Nat) (hM : 2 ≤ M) :
    let regs' := regs.set r.val (b :: regs[r.val])
    ∃ t ≤ 4 * regsTotalLen regs + 12 * k + 15, ∃ M' ≥ 2,
      Executes (bmStep p) (base, L, none, stStackTape regs M) t
        (exits 0, L, none, stStackTape regs' M') := by
  have hi : r.val < regs.length := hlen.symm ▸ r.isLt
  have i1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have i2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i3 := h.seq_right.seq_right.seq_left (Or.inl (by omega))
  have i4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  have htake_len : (stackWords (regs.take r.val)).length = r.val := by
    simp only [stackWords, List.length_map, List.length_take]; omega
  rw [← htake_len] at i1
  have hM_split : stBlanks M = none :: stBlanks (M - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    rfl
  let regs₁ := regs.take r.val
  let w := regs[r.val]
  let regs₂ := regs.drop (r.val + 1)
  have hsplit := stStackWords_split hi w rfl
  have hst : stStackTape regs M = stEncodeFields (stackWords regs₁) ++
      (some true :: (w.map some ++ none :: (stEncodeFields (stackWords regs₂) ++ none :: stBlanks (M - 1)))) := by
    simp only [regs₁, regs₂, w, stStackTape, hsplit, stEncodeFields_append, stEncodeFields_cons,
      List.map_cons, List.cons_append, hM_split, List.append_assoc]
  obtain ⟨t1, ht1, e1⟩ := stSkipFieldsRight_exec (stackWords regs₁) i1 L
    (some true :: (w.map some ++ none :: (stEncodeFields (stackWords regs₂) ++ none :: stBlanks (M - 1))))
  rw [htake_len] at e1
  rw [exits1_app, entry_bmRepSeq_seq stSkipRight _ base _ (by simp), entry_of_pos (by simp)] at e1
  have s2 := bmAtom_exec i2 (t := ((stEncodeSepLeft (stackWords regs₁)).reverse ++ L, none,
    some true :: (w.map some ++ none :: (stEncodeFields (stackWords regs₂) ++ none :: stBlanks (M - 1)))))
    (t' := (none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, some true,
      w.map some ++ none :: (stEncodeFields (stackWords regs₂) ++ none :: stBlanks (M - 1)))) rfl
  rw [exits1_app, entry_of_pos (by simp)] at s2
  have hR_shift : stEncodeFields (w :: stackWords regs₂) ++ none :: stBlanks (M - 1) =
      w.map some ++ none :: (stEncodeFields (stackWords regs₂) ++ none :: stBlanks (M - 1)) := by
    simp only [stEncodeFields_cons, List.append_assoc, List.cons_append]
  have s3 := bmAtom_exec i3 (t := (none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, some true,
    w.map some ++ none :: (stEncodeFields (stackWords regs₂) ++ none :: stBlanks (M - 1))))
    (t' := (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L,
      (stEncodeFields (w :: stackWords regs₂) ++ none :: stBlanks (M - 1)).head?.getD none,
      (stEncodeFields (w :: stackWords regs₂) ++ none :: stBlanks (M - 1)).tail))
    (by rw [← hR_shift]; rfl)
  rw [exits1_app, entry_of_pos (by simp)] at s3
  obtain ⟨t4, ht4, e4⟩ := stShiftRightCore_exec i4 w (stackWords regs₂)
    (stackWords_ne_nil regs₂) (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L)
    (stBlanks (M - 1))
  rw [exits1_app, entry_of_pos (by simp)] at e4
  have hblanks : ∀ s ∈ stBlanks (M - 1), s = none := fun s hs => List.eq_of_mem_replicate hs
  obtain ⟨M', hM', e5⟩ := stPadBlanks2_exec i5
    ((stEncodeFieldsInit (b :: w) (stackWords regs₂)).reverse ++
      (some true :: none :: ((stEncodeSepLeft (stackWords regs₁)).reverse ++ L)))
    (stBlanks (M - 1)) hblanks
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  rw [exits1_app, entry_of_pos (by simp only [bmRepSeq_len, stSkipLeft_len]; exact Nat.mul_pos hk0 (by omega))] at e5
  let regs' := regs.set r.val (b :: w)
  have hk_eq : (stackWords regs').length = k := by
    simp only [regs', stackWords, List.length_map, List.length_set, hlen]
  have i6' : Installed (bmRepSeq (stackWords regs').length stSkipLeft) p
      (base + (bmRepSeq r.val stSkipRight).len + (Block.atom 2).len + (Block.atom 2).len +
        (stShiftRightCore b).len + stPadBlanks2.len) exits := by
    rw [hk_eq]; exact i6
  obtain ⟨t6, ht6, e6⟩ := stSkipFieldsLeft_exec (stackWords regs') i6' L (stBlanks M')
  rw [entry_of_pos (by simp only [bmRepSeq_len, stSkipLeft_len, hk_eq]; exact Nat.mul_pos hk0 (by omega))] at e6
  have hL_rev : (stEncodeFieldsInit (b :: w) (stackWords regs₂)).reverse ++
      (some true :: none :: ((stEncodeSepLeft (stackWords regs₁)).reverse ++ L)) =
      (stEncodeSepLeft (stackWords regs')).reverse ++ L := by
    dsimp only [regs₁, regs₂, regs', w]
    exact (stEncodeSepLeft_rev_stackSet hi (b :: w) L).symm
  rw [← hL_rev] at e6
  have hcomp := execComp e1 (execComp s2 (execComp s3 (execComp e4 (execComp e5 e6))))
  have hl1 : (stEncodeFields (stackWords regs₁)).length ≤ regsTotalLen regs + 2 * k := by
    dsimp only [regs₁]
    rw [stEncodeFields_stackWords_len]
    have h1 : (regs.take r.val).length ≤ k := by simp only [List.length_take]; omega
    have h2 := stRegs_split_total_len regs hi
    omega
  have hl2 : (stEncodeFieldsInit w (stackWords regs₂)).length ≤ regsTotalLen regs + 2 * k := by
    dsimp only [regs₂, w]
    have hle := stEncodeFieldsInit_len_le (regs[r.val]) (stackWords (regs.drop (r.val + 1)))
    rw [stEncodeFields_stackWords_len] at hle
    have hsplit_len := stRegs_split_total_len regs hi
    have hdrop : (regs.drop (r.val + 1)).length ≤ k := by simp only [List.length_drop]; omega
    omega
  have hl3 : (stEncodeFields (stackWords regs')).length ≤ regsTotalLen regs + 1 + 2 * k := by
    rw [stEncodeFields_stackWords_len]
    have hlen' : regs'.length = k := by simp only [regs', List.length_set, hlen]
    have hsplit_len := stRegs_split_total_len regs hi
    have htot' : regsTotalLen regs' = regsTotalLen regs + 1 := by
      have hs : regs' = regs.take r.val ++ (b :: regs[r.val]) :: regs.drop (r.val + 1) := by
        simpa only [regs', w] using list_set_split regs r.val (b :: regs[r.val]) hi
      rw [hs, regsTotalLen_append]; simp only [regsTotalLen, List.length_cons]; omega
    omega
  refine ⟨t1 + (1 + (1 + (t4 + (4 + t6)))), ?_, M', hM', ?_⟩
  · have hrk : r.val ≤ k := Nat.le_of_lt r.isLt
    dsimp only [regs₁, regs₂, w] at ht1 ht4 hl1 hl2
    rw [htake_len] at ht1
    rw [hk_eq] at ht6
    omega
  · rw [hst]
    simpa only [stStackTape] using hcomp

/-- Pop register `r` of a `k`-register stack tape, exiting at `0` (empty), `1` (`false`), or `2` (`true`). -/
def stPopBlock (k : Nat) (r : Fin k) : Block 3 :=
  (bmRepSeq r.val stSkipRight).seq
    ((Block.atom 2).seq ((Block.atom 2).seq
      (bmSeq3 (Block.branch3 (0, 3) (1, 3) (2, 3))
        ((Block.atom 1).seq ((Block.atom 1).seq (Block.retarget (bmRepSeq r.val stSkipLeft) (fun _ => 0))))
        ((stShiftLeftCore).seq (Block.retarget (bmRepSeq k stSkipLeft) (fun _ => 1)))
        ((stShiftLeftCore).seq (Block.retarget (bmRepSeq k stSkipLeft) (fun _ => 2))))))

@[simp] private theorem stPopBlock_len (k : Nat) (r : Fin k) :
    (stPopBlock k r).len = 4 * r.val + 4 * k + 25 := by
  simp only [stPopBlock, Block.seq_len, bmRepSeq_len, stSkipRight_len, stSkipLeft_len,
    Block.atom_len, bmSeq3_len, Block.branch3_len, Block.retarget_len, stShiftLeftCore_len]
  omega

private theorem Installed.bmRepSeq_congr {n m : Nat} (B : Block 1) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (h : Installed (bmRepSeq n B) p base exits) (heq : m = n) :
    Installed (bmRepSeq m B) p base exits := heq ▸ h

private theorem entry_retarget_zero3 (B : Block 1) (base : Nat) (exits : Fin 3 → Nat) :
    entry (B.retarget (fun _ => 0)) base exits = entry B base (fun _ => exits 0) := by
  by_cases h0 : B.len = 0 <;> simp [entry, Block.retarget, h0]

private theorem entry_retarget_pos {m k : Nat} (B : Block m) (f : Fin m → Fin k)
    (hpos : 0 < B.len) (base : Nat) (exits : Fin k → Nat) :
    entry (B.retarget f) base exits = base := by
  have hne : B.len ≠ 0 := Nat.ne_of_gt hpos
  simp [entry, Block.retarget, hne]

private theorem stPopBlock_empty_exec {k : Nat} (r : Fin k)
    {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (stPopBlock k r) p base exits)
    (regs : List Word) (hlen : regs.length = k) (hempty : regs[r.val] = [])
    (L : List Symbol) (M : Nat) (_hM : 2 ≤ M) :
    ∃ t ≤ 4 * regsTotalLen regs + 8 * k + 7,
      Executes (bmStep p) (base, L, none, stStackTape regs M) t
        (exits 0, L, none, stStackTape regs M) := by
  have hi : r.val < regs.length := hlen.symm ▸ r.isLt
  have i1 := h.seq_left (Or.inr (by simp))
  have i2 := h.seq_right.seq_left (Or.inr (by simp))
  have i3 := h.seq_right.seq_right.seq_left (Or.inl (by omega))
  obtain ⟨ibr, ib0, _, _⟩ := Installed.bmSeq3_parts (h.seq_right.seq_right.seq_right)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have ia0a := ib0.seq_left (Or.inl (by omega))
  have ia0b := ib0.seq_right.seq_left (Or.inl (by omega))
  have ia0r := Installed.retarget (ib0.seq_right.seq_right)
  have htake_len : (stackWords (regs.take r.val)).length = r.val := by
    simp only [stackWords, List.length_map, List.length_take]; omega
  rw [← htake_len] at i1
  let regs₁ := regs.take r.val
  let regs₂ := regs.drop (r.val + 1)
  have hsplit := stStackWords_split hi [] hempty
  have hst : stStackTape regs M = stEncodeFields (stackWords regs₁) ++
      (some true :: none :: (stEncodeFields (stackWords regs₂) ++ stBlanks M)) := by
    dsimp only [regs₁, regs₂]
    simp only [stStackTape, hsplit, stEncodeFields_append, stEncodeFields_cons,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_assoc]
  obtain ⟨t1, ht1, e1⟩ := stSkipFieldsRight_exec (stackWords regs₁) i1 L
    (some true :: none :: (stEncodeFields (stackWords regs₂) ++ stBlanks M))
  rw [htake_len] at e1
  rw [exits1_app, entry_bmRepSeq_seq stSkipRight _ base _ (by simp), entry_of_pos (by simp)] at e1
  have s2 := bmAtom_exec i2 (t := ((stEncodeSepLeft (stackWords regs₁)).reverse ++ L, none,
    some true :: none :: (stEncodeFields (stackWords regs₂) ++ stBlanks M)))
    (t' := (none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, some true,
      none :: (stEncodeFields (stackWords regs₂) ++ stBlanks M))) rfl
  rw [exits1_app, entry_of_pos (by simp)] at s2
  have s3 := bmAtom_exec i3 (t := (none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, some true,
    none :: (stEncodeFields (stackWords regs₂) ++ stBlanks M)))
    (t' := (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, none,
      stEncodeFields (stackWords regs₂) ++ stBlanks M)) rfl
  rw [exits1_app, entry_of_pos (by simp)] at s3
  have s4 := bmBranch3_exec ibr (t := (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L,
    none, stEncodeFields (stackWords regs₂) ++ stBlanks M))
    (t' := (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, none,
      stEncodeFields (stackWords regs₂) ++ stBlanks M)) rfl
  rw [bmExits3_0, entry_of_pos (by simp)] at s4
  have s5 := bmAtom_exec ia0a (t := (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L,
    none, stEncodeFields (stackWords regs₂) ++ stBlanks M))
    (t' := (none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, some true,
      none :: (stEncodeFields (stackWords regs₂) ++ stBlanks M))) rfl
  rw [exits1_app, entry_of_pos (by simp)] at s5
  have s6 := bmAtom_exec ia0b (t := (none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, some true,
    none :: (stEncodeFields (stackWords regs₂) ++ stBlanks M)))
    (t' := ((stEncodeSepLeft (stackWords regs₁)).reverse ++ L, none,
      some true :: none :: (stEncodeFields (stackWords regs₂) ++ stBlanks M))) rfl
  rw [exits1_app, entry_retarget_zero3 (bmRepSeq r.val stSkipLeft)] at s6
  have ia0r' : Installed (bmRepSeq (stackWords regs₁).length stSkipLeft) p
      (base + (bmRepSeq r.val stSkipRight).len + (Block.atom 2).len + (Block.atom 2).len +
        (Block.branch3 (k := 3) (0, 3) (1, 3) (2, 3)).len + (Block.atom 1).len + (Block.atom 1).len)
      (fun _ => exits 0) := by
    rw [htake_len]; exact ia0r
  obtain ⟨t7, ht7, e7⟩ := stSkipFieldsLeft_exec (stackWords regs₁) ia0r' L
    (some true :: none :: (stEncodeFields (stackWords regs₂) ++ stBlanks M))
  rw [htake_len] at e7
  have hcomp := execComp e1 (execComp s2 (execComp s3 (execComp s4 (execComp s5 (execComp s6 e7)))))
  have hl1 : (stEncodeFields (stackWords regs₁)).length ≤ regsTotalLen regs + 2 * k := by
    dsimp only [regs₁]
    rw [stEncodeFields_stackWords_len]
    have h1 : (regs.take r.val).length ≤ k := by simp only [List.length_take]; omega
    have h2 := stRegs_split_total_len regs hi
    omega
  refine ⟨t1 + (1 + (1 + (1 + (1 + (1 + t7))))), ?_, ?_⟩
  · have hrk : r.val ≤ k := Nat.le_of_lt r.isLt
    dsimp only [regs₁] at ht1 ht7 hl1
    rw [htake_len] at ht1 ht7; omega
  · rw [hst]; exact hcomp

private theorem stPopBlock_cons_exec {k : Nat} (r : Fin k)
    {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (stPopBlock k r) p base exits)
    (regs : List Word) (hlen : regs.length = k) (c : Bool) (tl : Word)
    (hcons : regs[r.val] = c :: tl) (L : List Symbol) (M : Nat) (hM : 2 ≤ M) :
    let regs' := regs.set r.val tl
    ∃ t ≤ 8 * regsTotalLen regs + 20 * k + 15, ∃ M' ≥ 2,
      Executes (bmStep p) (base, L, none, stStackTape regs M) t
        (exits (if c then 2 else 1), L, none, stStackTape regs' M') := by
  have hi : r.val < regs.length := hlen.symm ▸ r.isLt
  have hk0 : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have i1 := h.seq_left (Or.inr (by simp))
  have i2 := h.seq_right.seq_left (Or.inr (by simp))
  have i3 := h.seq_right.seq_right.seq_left (Or.inl (by omega))
  obtain ⟨ibr, _, ib1, ib2⟩ := Installed.bmSeq3_parts (h.seq_right.seq_right.seq_right)
    (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have htake_len : (stackWords (regs.take r.val)).length = r.val := by
    simp only [stackWords, List.length_map, List.length_take]; omega
  rw [← htake_len] at i1
  let regs₁ := regs.take r.val
  let regs₂ := regs.drop (r.val + 1)
  have hM_split : stBlanks M = none :: stBlanks (M - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    rfl
  have hM_back : stBlanks ((M - 1) + 2) = stBlanks (M + 1) := by
    congr 1; omega
  have hsplit := stStackWords_split hi (c :: tl) hcons
  have hst : stStackTape regs M = stEncodeFields (stackWords regs₁) ++
      (some true :: some c :: (stEncodeFieldsInit tl (stackWords regs₂) ++ none :: none :: stBlanks (M - 1))) := by
    dsimp only [regs₁, regs₂]
    have hbody : stEncodeFields ((true :: c :: tl) :: stackWords (regs.drop (r.val + 1))) ++ stBlanks M =
        some true :: some c :: (stEncodeFieldsInit tl (stackWords (regs.drop (r.val + 1))) ++ none :: none :: stBlanks (M - 1)) := by
      cases hw2 : stackWords (regs.drop (r.val + 1)) with
      | nil =>
          simp only [stEncodeFields, stEncodeFieldsInit, List.map_cons, List.cons_append,
            List.nil_append, hM_split, List.append_assoc]
      | cons u us =>
          rw [stEncodeFields_cons, stEncodeFields_eq_init u us]
          simp only [stEncodeFieldsInit, List.map_cons, List.cons_append, List.nil_append,
            hM_split, List.append_assoc]
    rw [stStackTape, hsplit, stEncodeFields_append, List.append_assoc, hbody]
  obtain ⟨t1, ht1, e1⟩ := stSkipFieldsRight_exec (stackWords regs₁) i1 L
    (some true :: some c :: (stEncodeFieldsInit tl (stackWords regs₂) ++ none :: none :: stBlanks (M - 1)))
  rw [htake_len] at e1
  rw [exits1_app, entry_bmRepSeq_seq stSkipRight _ base _ (by simp), entry_of_pos (by simp)] at e1
  have s2 := bmAtom_exec i2 (t := ((stEncodeSepLeft (stackWords regs₁)).reverse ++ L, none,
    some true :: some c :: (stEncodeFieldsInit tl (stackWords regs₂) ++ none :: none :: stBlanks (M - 1))))
    (t' := (none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, some true,
      some c :: (stEncodeFieldsInit tl (stackWords regs₂) ++ none :: none :: stBlanks (M - 1)))) rfl
  rw [exits1_app, entry_of_pos (by simp)] at s2
  have s3 := bmAtom_exec i3 (t := (none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, some true,
    some c :: (stEncodeFieldsInit tl (stackWords regs₂) ++ none :: none :: stBlanks (M - 1))))
    (t' := (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, some c,
      stEncodeFieldsInit tl (stackWords regs₂) ++ none :: none :: stBlanks (M - 1))) rfl
  rw [exits1_app, entry_of_pos (by simp)] at s3
  let regs' := regs.set r.val tl
  have hk_eq : (stackWords regs').length = k := by
    simp only [regs', stackWords, List.length_map, List.length_set, hlen]
  have hL_rev : (stEncodeFieldsInit tl (stackWords regs₂)).reverse ++
      (some true :: none :: ((stEncodeSepLeft (stackWords regs₁)).reverse ++ L)) =
      (stEncodeSepLeft (stackWords regs')).reverse ++ L := by
    dsimp only [regs₁, regs₂, regs']
    exact (stEncodeSepLeft_rev_stackSet hi tl L).symm
  have hl1 : (stEncodeFields (stackWords regs₁)).length ≤ regsTotalLen regs + 2 * k := by
    dsimp only [regs₁]
    rw [stEncodeFields_stackWords_len]
    have h1 : (regs.take r.val).length ≤ k := by simp only [List.length_take]; omega
    have h2 := stRegs_split_total_len regs hi
    omega
  have hl2 : (stEncodeFieldsInit tl (stackWords regs₂)).length ≤ regsTotalLen regs + 2 * k := by
    dsimp only [regs₂]
    have hle := stEncodeFieldsInit_len_le tl (stackWords (regs.drop (r.val + 1)))
    rw [stEncodeFields_stackWords_len] at hle
    have hsplit_len := stRegs_split_total_len regs hi
    have htl_len : regs[r.val].length = tl.length + 1 := by simp only [hcons, List.length_cons]
    have hdrop : (regs.drop (r.val + 1)).length ≤ k := by simp only [List.length_drop]; omega
    omega
  have hl3 : (stEncodeFields (stackWords regs')).length ≤ regsTotalLen regs + 2 * k := by
    rw [stEncodeFields_stackWords_len]
    have hlen' : regs'.length = k := by simp only [regs', List.length_set, hlen]
    have htot' : regsTotalLen regs' ≤ regsTotalLen regs := by
      have htot_eq := regsTotalLen_set_cons regs r.val c tl
        (by rw [List.getElem?_eq_getElem hi]; exact congrArg some hcons)
      change regsTotalLen regs' + 1 = regsTotalLen regs at htot_eq
      omega
    omega
  cases c
  · have s4 := bmBranch3_exec ibr (t := (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L,
      some false, stEncodeFieldsInit tl (stackWords regs₂) ++ none :: none :: stBlanks (M - 1)))
      (t' := (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, none,
        stEncodeFieldsInit tl (stackWords regs₂) ++ none :: none :: stBlanks (M - 1))) rfl
    rw [bmExits3_1, entry_of_pos (by simp)] at s4
    obtain ⟨t5, ht5, e5⟩ := stShiftLeftCore_exec (ib1.seq_left (Or.inl (by omega))) tl
      (stackWords regs₂) (stackWords_ne_nil regs₂)
      (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L) none (M - 1)
    rw [exits1_app, entry_retarget_pos (bmRepSeq k stSkipLeft) _
      (by simp only [bmRepSeq_len, stSkipLeft_len]; exact Nat.mul_pos hk0 (by omega)), hM_back] at e5
    have ib1r := Installed.bmRepSeq_congr stSkipLeft (Installed.retarget (ib1.seq_right)) hk_eq
    obtain ⟨t6, ht6, e6⟩ := stSkipFieldsLeft_exec (stackWords regs') ib1r L (stBlanks (M + 1))
    rw [entry_of_pos (by simp only [bmRepSeq_len, stSkipLeft_len, hk_eq]; exact Nat.mul_pos hk0 (by omega)), ← hL_rev] at e6
    have hcomp := execComp e1 (execComp s2 (execComp s3 (execComp s4 (execComp e5 e6))))
    refine ⟨t1 + (1 + (1 + (1 + (t5 + t6)))), ?_, M + 1, by omega, ?_⟩
    · have hrk : r.val ≤ k := Nat.le_of_lt r.isLt
      rw [htake_len] at ht1; rw [hk_eq] at ht6
      dsimp only [regs₁, regs₂] at ht1 ht5 hl1 hl2
      omega
    · rw [hst]; exact hcomp
  · have s4 := bmBranch3_exec ibr (t := (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L,
      some true, stEncodeFieldsInit tl (stackWords regs₂) ++ none :: none :: stBlanks (M - 1)))
      (t' := (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L, none,
        stEncodeFieldsInit tl (stackWords regs₂) ++ none :: none :: stBlanks (M - 1))) rfl
    rw [bmExits3_2, entry_of_pos (by simp)] at s4
    obtain ⟨t5, ht5, e5⟩ := stShiftLeftCore_exec (ib2.seq_left (Or.inl (by omega))) tl
      (stackWords regs₂) (stackWords_ne_nil regs₂)
      (some true :: none :: (stEncodeSepLeft (stackWords regs₁)).reverse ++ L) none (M - 1)
    rw [exits1_app, entry_retarget_pos (bmRepSeq k stSkipLeft) _
      (by simp only [bmRepSeq_len, stSkipLeft_len]; exact Nat.mul_pos hk0 (by omega)), hM_back] at e5
    have ib2r := Installed.bmRepSeq_congr stSkipLeft (Installed.retarget (ib2.seq_right)) hk_eq
    obtain ⟨t6, ht6, e6⟩ := stSkipFieldsLeft_exec (stackWords regs') ib2r L (stBlanks (M + 1))
    rw [entry_of_pos (by simp only [bmRepSeq_len, stSkipLeft_len, hk_eq]; exact Nat.mul_pos hk0 (by omega)), ← hL_rev] at e6
    have hcomp := execComp e1 (execComp s2 (execComp s3 (execComp s4 (execComp e5 e6))))
    refine ⟨t1 + (1 + (1 + (1 + (t5 + t6)))), ?_, M + 1, by omega, ?_⟩
    · have hrk : r.val ≤ k := Nat.le_of_lt r.isLt
      rw [htake_len] at ht1; rw [hk_eq] at ht6
      dsimp only [regs₁, regs₂] at ht1 ht5 hl1 hl2
      omega
    · rw [hst]; exact hcomp

/-- Initialize a `k`-register framed stack tape (`k ≥ 1`) starting directly from `initial x`. -/
def stInitStackBlock (k : Nat) : Block 1 :=
  (Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2))).seq
    ((bmRepSeq (k - 1) ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))).seq
      (stPadBlanks2.seq
        ((bmRepSeq (k - 1) stSkipLeft).seq
          (stSkipLeft.seq
            ((Block.atom 2).seq
              ((stShiftRightCore true).seq
                (stPadBlanks2.seq (bmRepSeq k stSkipLeft))))))))

@[simp] private theorem stInitStackBlock_len {k : Nat} (hk : 0 < k) :
    (stInitStackBlock k).len = 7 * k + 13 := by
  simp only [stInitStackBlock, Block.seq_len, Block.loop_len, Block.branch3_len, bmRepSeq_len,
    Block.atom_len, stPadBlanks2_len, stSkipLeft_len, stShiftRightCore_len]
  omega

private theorem stSkipRightEof_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (Block.loop (Block.branch3 (0, 3) (1, 2) (1, 2))) p base exits)
    (w : Word) (L : List Symbol) :
    Executes (bmStep p) (base, L, (w.map some).head?.getD none, (w.map some).tail) (w.length + 1)
      (exits 0, w.reverse.map some ++ L, none, []) := by
  have h2 := h.loop (by simp)
  induction w generalizing L with
  | nil =>
      have eb := bmBranch3_exec h2 (t := (L, none, [])) (t' := (L, none, [])) rfl
      simpa using eb
  | cons b u ih =>
      have eb := bmBranch3_exec h2 (t := (L, some b, u.map some))
        (t' := right (L, some b, u.map some)) (by cases b <;> rfl)
      cases b
      · simp only [exits2_one] at eb
        have ecomp := execComp eb (ih (some false :: L))
        rw [show (1 : Nat) + (u.length + 1) = (false :: u).length + 1 by simp only [List.length_cons]; omega] at ecomp
        simpa only [right, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.nil_append, List.append_assoc, List.singleton_append, List.head?_cons,
          Option.getD_some, List.tail_cons] using ecomp
      · simp only [exits2_one] at eb
        have ecomp := execComp eb (ih (some true :: L))
        rw [show (1 : Nat) + (u.length + 1) = (true :: u).length + 1 by simp only [List.length_cons]; omega] at ecomp
        simpa only [right, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
          List.nil_append, List.append_assoc, List.singleton_append, List.head?_cons,
          Option.getD_some, List.tail_cons] using ecomp

private theorem stSkipLeft_eof_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed stSkipLeft p base exits) (w : Word) (R : List Symbol) :
    Executes (bmStep p) (base, w.reverse.map some, none, R) (w.length + 2)
      (exits 0, [], none, w.map some ++ none :: R) := by
  have h1 := h.seq_left (Or.inr (by simp))
  have h2 := h.seq_right.loop (by simp)
  have hloop : ∀ (v : Word) (c : Bool) (R' : List Symbol),
      Executes (bmStep p) (base + 1, v.reverse.map some, some c, R') (v.length + 2)
        (exits 0, [], none, (v ++ [c]).map some ++ R') := by
    intro v
    induction v using List.reverseRecOn with
    | nil =>
        intro c R'
        have eb1 := bmBranch3_exec h2 (t := ([], some c, R'))
          (t' := left ([], some c, R')) (by cases c <;> rfl)
        have eb2 := bmBranch3_exec h2 (t := ([], none, some c :: R'))
          (t' := ([], none, some c :: R')) rfl
        cases c <;>
          simpa [left, exits2_one, exits2_zero, Block.atom_len] using execComp eb1 eb2
    | append_singleton u a ih =>
        intro c R'
        have hrev : (u ++ [a]).reverse.map some = some a :: u.reverse.map some := by simp
        rw [hrev]
        have eb1 := bmBranch3_exec h2 (t := (some a :: u.reverse.map some, some c, R'))
          (t' := left (some a :: u.reverse.map some, some c, R')) (by cases c <;> rfl)
        cases c
        · simp only [exits2_one, left, List.head?_cons, Option.getD_some, List.tail_cons, Block.atom_len] at eb1
          have ecomp := execComp eb1 (ih a (some false :: R'))
          rw [show 1 + (u.length + 2) = (u ++ [a]).length + 2 by simp; omega] at ecomp
          simpa only [List.append_assoc, List.map_append, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append] using ecomp
        · simp only [exits2_one, left, List.head?_cons, Option.getD_some, List.tail_cons, Block.atom_len] at eb1
          have ecomp := execComp eb1 (ih a (some true :: R'))
          rw [show 1 + (u.length + 2) = (u ++ [a]).length + 2 by simp; omega] at ecomp
          simpa only [List.append_assoc, List.map_append, List.map_cons, List.map_nil,
            List.cons_append, List.nil_append] using ecomp
  cases w using List.reverseRecOn with
  | nil =>
      have e1 := bmAtom_exec h1 (t := ([], none, R)) (t' := ([], none, none :: R)) rfl
      rw [exits1_app, entry_of_pos (by simp)] at e1
      have eb := bmBranch3_exec h2 (t := ([], none, none :: R)) (t' := ([], none, none :: R)) rfl
      simpa using execComp e1 eb
  | append_singleton v b =>
      have hrev : (v ++ [b]).reverse.map some = some b :: v.reverse.map some := by simp
      rw [hrev]
      have e1 := bmAtom_exec h1 (t := (some b :: v.reverse.map some, none, R))
        (t' := (v.reverse.map some, some b, none :: R)) rfl
      rw [exits1_app, entry_of_pos (by simp)] at e1
      have e2 := hloop v b (none :: R)
      have eall := execComp e1 e2
      rw [show 1 + (v.length + 2) = (v ++ [b]).length + 2 by simp; omega] at eall
      simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.cons_append, List.nil_append] using eall

private theorem stAppendEmptyFields_exec {n : Nat} {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (bmRepSeq n ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))) p base exits)
    (L : List Symbol) :
    Executes (bmStep p) (entry (bmRepSeq n ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))) base exits,
      L, none, []) (3 * n)
      (exits 0, (stEncodeSepLeft (List.replicate n [true])).reverse ++ L, none, []) := by
  induction n generalizing base L with
  | zero =>
      simp only [Nat.mul_zero, List.replicate_zero, stEncodeSepLeft_nil, List.reverse_nil, List.nil_append]
      exact Executes.refl _
  | succ n ih =>
      simp only [bmRepSeq] at h
      have hpos : 0 < (bmRepSeq (n + 1) ((Block.atom 2).seq ((Block.atom 5).seq (Block.atom 2)))).len := by
        simp only [bmRepSeq_len, Block.seq_len, Block.atom_len]; omega
      have hl := h.seq_left (Or.inl Nat.zero_lt_one)
      have hr := h.seq_right
      have h1 := hl.seq_left (Or.inl Nat.zero_lt_one)
      have h2 := hl.seq_right.seq_left (Or.inl Nat.zero_lt_one)
      have h3 := hl.seq_right.seq_right
      have s1 := bmAtom_exec h1 (t := (L, none, [])) (t' := (none :: L, none, [])) rfl
      rw [exits1_app, entry_of_pos (by simp)] at s1
      have s2 := bmAtom_exec h2 (t := (none :: L, none, [])) (t' := (none :: L, some true, [])) rfl
      rw [exits1_app, entry_of_pos (by simp)] at s2
      have s3 := bmAtom_exec h3 (t := (none :: L, some true, [])) (t' := (some true :: none :: L, none, [])) rfl
      rw [exits1_app] at s3
      have erest := ih hr (some true :: none :: L)
      have hcomp := execComp s1 (execComp s2 (execComp s3 erest))
      have hrev : (stEncodeSepLeft (List.replicate n [true])).reverse ++ (some true :: none :: L) =
          (stEncodeSepLeft (List.replicate (n + 1) [true])).reverse ++ L := by
        simp only [List.replicate_succ, stEncodeSepLeft_cons, List.map_cons, List.map_nil,
          List.reverse_cons, List.nil_append, List.append_assoc, List.cons_append]
      rw [hrev] at hcomp
      rw [entry_of_pos hpos, show 3 * (n + 1) = 1 + (1 + (1 + 3 * n)) by omega]
      exact hcomp

private theorem stInitStackBlock_exec {k : Nat} (hk : 0 < k)
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (stInitStackBlock k) p base exits) (x : Word) :
    ∃ t ≤ 6 * x.length + 15 * k + 26, ∃ M' ≥ 2,
      Executes (bmStep p) (base, [], (x.map some).head?.getD none, (x.map some).tail) t
        (exits 0, [], none, stStackTape (x :: List.replicate (k - 1) []) M') := by
  have i1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have i2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i4a := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i4b := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i5 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have e1 := stSkipRightEof_exec i1 x []
  rw [exits1_app, entry_of_pos (by simp)] at e1
  simp only [List.append_nil] at e1
  have e2 := stAppendEmptyFields_exec i2 (x.reverse.map some)
  rw [exits1_app, entry_bmRepSeq_seq _ _ _ _ (by simp), entry_of_pos (by simp)] at e2
  obtain ⟨M1, hM1, e3⟩ := stPadBlanks2_exec i3
    ((stEncodeSepLeft (List.replicate (k - 1) [true])).reverse ++ x.reverse.map some)
    [] (fun _ hs => by simp at hs)
  rw [exits1_app, entry_of_pos (by simp)] at e3
  let repTrue := List.replicate (k - 1) ([true] : Word)
  have hrep_len_list : repTrue.length = k - 1 := List.length_replicate
  rw [← hrep_len_list] at i4a
  obtain ⟨t4a, ht4a, e4a⟩ := stSkipFieldsLeft_exec repTrue i4a (x.reverse.map some) (stBlanks M1)
  dsimp only [repTrue] at e4a
  rw [hrep_len_list] at e4a
  rw [exits1_app, entry_bmRepSeq_seq stSkipLeft _ _ _ (by simp), entry_of_pos (by simp)] at e4a
  have e4b := stSkipLeft_eof_exec i4b x (stEncodeFields repTrue ++ stBlanks M1)
  rw [exits1_app, entry_of_pos (by simp)] at e4b
  have hM1_split : stBlanks M1 = none :: stBlanks (M1 - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, M1 = m + 1 := ⟨M1 - 1, by omega⟩
    rfl
  have hst_mid : x.map some ++ none :: (stEncodeFields repTrue ++ stBlanks M1) =
      stEncodeFields (x :: repTrue) ++ none :: stBlanks (M1 - 1) := by
    simp only [stEncodeFields_cons, hM1_split, List.append_assoc, List.cons_append]
  have s5 := bmAtom_exec i5 (t := ([], none, x.map some ++ none :: (stEncodeFields repTrue ++ stBlanks M1)))
    (t' := ([none], (stEncodeFields (x :: repTrue) ++ none :: stBlanks (M1 - 1)).head?.getD none,
      (stEncodeFields (x :: repTrue) ++ none :: stBlanks (M1 - 1)).tail))
    (by rw [← hst_mid]; rfl)
  rw [exits1_app, entry_of_pos (by simp)] at s5
  have hrep_ne : ∀ u ∈ repTrue, u ≠ ([] : Word) := by
    intro u hu
    dsimp only [repTrue] at hu
    rw [List.mem_replicate] at hu
    simp [hu.2]
  obtain ⟨t6, ht6, e6⟩ := stShiftRightCore_exec i6 x repTrue hrep_ne [none] (stBlanks (M1 - 1))
  rw [exits1_app, entry_of_pos (by simp)] at e6
  obtain ⟨M2, hM2, e7⟩ := stPadBlanks2_exec i7
    ((stEncodeFieldsInit (true :: x) repTrue).reverse ++ [none])
    (stBlanks (M1 - 1)) (fun _ hs => List.eq_of_mem_replicate hs)
  rw [exits1_app, entry_of_pos (by simp only [bmRepSeq_len, stSkipLeft_len]; exact Nat.mul_pos hk (by omega))] at e7
  let regsInit := x :: List.replicate (k - 1) ([] : Word)
  have hstack_eq : stackWords regsInit = (true :: x) :: repTrue := by
    simp only [regsInit, repTrue, stackWords, List.map_cons, List.map_replicate]
  have hk_init : (stackWords regsInit).length = k := by
    simp only [regsInit, stackWords, List.length_map, List.length_cons, List.length_replicate]; omega
  have hinit_true : ∀ (u : Word) (ws : List Word),
      stEncodeFieldsInit (true :: u) ws = some true :: stEncodeFieldsInit u ws := by
    intro u ws; cases ws <;> simp [stEncodeFieldsInit]
  have hL_end : (stEncodeFieldsInit (true :: x) repTrue).reverse ++ [none] =
      (stEncodeSepLeft (stackWords regsInit)).reverse ++ [] := by
    rw [hstack_eq, stEncodeSepLeft_cons_true, ← hinit_true x repTrue]
    simp only [List.reverse_cons, List.append_nil]
  have i8' := Installed.bmRepSeq_congr stSkipLeft i8 hk_init
  obtain ⟨t8, ht8, e8⟩ := stSkipFieldsLeft_exec (stackWords regsInit) i8' [] (stBlanks M2)
  rw [entry_of_pos (by simp only [bmRepSeq_len, stSkipLeft_len, hk_init]; exact Nat.mul_pos hk (by omega)), ← hL_end] at e8
  have hcomp := execComp e1 (execComp e2 (execComp e3 (execComp e4a (execComp e4b (execComp s5 (execComp e6 (execComp e7 e8)))))))
  have hrep_len : (stEncodeFields repTrue).length = 2 * (k - 1) := by
    dsimp only [repTrue]
    clear * -
    induction (k - 1) with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, stEncodeFields_cons, ih]; omega
  have hlen_init : (stEncodeFieldsInit x repTrue).length ≤ x.length + 2 * (k - 1) := by
    have hle := stEncodeFieldsInit_len_le x repTrue
    omega
  have hlen_end : (stEncodeFields (stackWords regsInit)).length = x.length + 2 * k := by
    have htot : regsTotalLen regsInit = x.length := by
      have hrt : ∀ n, regsTotalLen (List.replicate n ([] : Word)) = 0 := by
        intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, regsTotalLen, ih]
      simp [regsInit, regsTotalLen, hrt]
    rw [stEncodeFields_stackWords_len, htot]
    simp only [regsInit, List.length_cons, List.length_replicate]; omega
  refine ⟨(x.length + 1) + (3 * (k - 1) + (4 + (t4a + ((x.length + 2) + (1 + (t6 + (4 + t8))))))), ?_, M2, hM2, ?_⟩
  · rw [hrep_len_list] at ht4a
    rw [hk_init] at ht8
    omega
  · simpa only [stStackTape, List.append_nil] using hcomp

/-! ### `bmSeqN`, `StackBlock k m`, and Compiled Polynomial-Time Simulation -/

private def bmListLen {m : Nat} : List (Block m) → Nat
  | [] => 0
  | b :: bs => b.len + bmListLen bs

private def bmListOffset {m : Nat} : List (Block m) → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | b :: bs, i + 1 => b.len + bmListOffset bs i

private def bmListRows {m : Nat} (bs : List (Block m)) (base : Nat) (exits : Fin m → Nat) : Program :=
  match bs with
  | [] => []
  | b :: bs => b.rows base exits ++ bmListRows bs (base + b.len) exits

private theorem bmListRows_length {m : Nat} (bs : List (Block m)) (base : Nat) (exits : Fin m → Nat) :
    (bmListRows bs base exits).length = bmListLen bs := by
  induction bs generalizing base with
  | nil => rfl
  | cons b bs ih => dsimp only [bmListRows, bmListLen]; rw [List.length_append, b.rows_length, ih]

private theorem bmList_get {m : Nat} (bs : List (Block m)) {p : Program} {base : Nat}
    {exits : Fin m → Nat} (hex : ∀ j, exits j < p.length)
    (hb : base + bmListLen bs ≤ p.length)
    (hg : ∀ j < bmListLen bs, p[base + j]? = GetElem?.getElem? (bmListRows bs base exits) j) :
    ∀ (i : Nat) (hi : i < bs.length), Installed (bs[i]) p (base + bmListOffset bs i) exits := by
  induction bs generalizing base with
  | nil => intro i hi; exact absurd hi (by simp)
  | cons b bs ih =>
      intro i hi
      simp only [bmListLen] at hb hg
      rcases i with _ | i
      · dsimp only [bmListOffset, List.getElem_cons_zero]
        refine ⟨hex, by omega, fun j hj => ?_⟩
        simpa [bmListRows, List.getElem?_append_left (b.rows_length base exits ▸ hj)] using
          hg j (by omega)
      · have hb' : (base + b.len) + bmListLen bs ≤ p.length := by omega
        have hi' : i < bs.length := by simp at hi; omega
        have hrows' : ∀ j < bmListLen bs,
            p[(base + b.len) + j]? = GetElem?.getElem? (bmListRows bs (base + b.len) exits) j := by
          intro j hj
          have hr := hg (b.len + j) (by omega)
          rw [← Nat.add_assoc] at hr
          rw [hr, bmListRows, List.getElem?_append_right (b.rows_length base exits ▸ Nat.le_add_right _ _),
            b.rows_length, Nat.add_sub_cancel_left]
        have heq_off : bmListOffset (b :: bs) (i + 1) = b.len + bmListOffset bs i := rfl
        have heq_el : GetElem.getElem (b :: bs) (i + 1) hi = GetElem.getElem bs i hi' := rfl
        rw [heq_off, heq_el, ← Nat.add_assoc]
        exact ih (base := base + b.len) hb' hrows' i hi'

/-- N-way sequential composition connecting exit `i : Fin n` of `A` to `B i`. -/
def bmSeqN {n m : Nat} (A : Block n) (B : Fin n → Block m) : Block m :=
  ⟨A.len + bmListLen (List.ofFn B), fun base exits =>
    let bs := List.ofFn B
    let exA : Fin n → Nat := fun i => entry (B i) (base + A.len + bmListOffset bs i.val) exits
    A.rows base exA ++ bmListRows bs (base + A.len) exits,
   fun base exits => by dsimp only; rw [List.length_append, A.rows_length, bmListRows_length]⟩

/-- State count of `bmSeqN A B`. -/
@[simp] theorem bmSeqN_len {n m : Nat} (A : Block n) (B : Fin n → Block m) :
    (bmSeqN A B).len = A.len + bmListLen (List.ofFn B) := rfl

private theorem bmSeqN_parts {n m : Nat} {A : Block n} {B : Fin n → Block m}
    {p : Program} {base : Nat} {exits : Fin m → Nat}
    (h : Installed (bmSeqN A B) p base exits) (hpos : ∀ i : Fin n, 0 < m ∨ 0 < (B i).len) :
    Installed A p base (fun i => entry (B i) (base + A.len + bmListOffset (List.ofFn B) i.val) exits) ∧
      ∀ i : Fin n, Installed (B i) p (base + A.len + bmListOffset (List.ofFn B) i.val) exits := by
  obtain ⟨he, hb, hg⟩ := h
  simp only [bmSeqN] at hb hg
  have hbs : ∀ (i : Nat) (hi : i < (List.ofFn B).length),
      Installed (GetElem.getElem (List.ofFn B) i hi) p (base + A.len + bmListOffset (List.ofFn B) i) exits := by
    apply bmList_get (List.ofFn B) he (by omega)
    intro j hj
    have hr := hg (A.len + j) (by omega)
    rw [← Nat.add_assoc] at hr
    rw [hr, List.getElem?_append_right (by rw [A.rows_length]; exact Nat.le_add_right _ _),
      A.rows_length, Nat.add_sub_cancel_left]
  have hB : ∀ i : Fin n, Installed (B i) p (base + A.len + bmListOffset (List.ofFn B) i.val) exits := by
    intro i
    have hel := hbs i.val (by simp)
    rw [List.getElem_ofFn] at hel
    exact hel
  refine ⟨⟨fun i => (hB i).entry_lt (hpos i), by omega, fun j hj => ?_⟩, hB⟩
  simpa [List.getElem?_append_left (A.rows_length _ _ ▸ hj)] using hg j (by omega)

/-- Multi-register framed stack block DSL (`k` binary word registers, `m` continuation exits).
For `loop B`, exit `0` breaks out of the loop and exit `1` repeats `B`. -/
inductive StackBlock (k : Nat) : Nat → Type
  | push (r : Fin k) (b : Bool) : StackBlock k 1
  | pop (r : Fin k) : StackBlock k 3
  | nop : StackBlock k 1
  | retarget {n m : Nat} (B : StackBlock k n) (f : Fin n → Fin m) : StackBlock k m
  | seq {n m : Nat} (A : StackBlock k n) (B : Fin n → StackBlock k m) : StackBlock k m
  | loop (B : StackBlock k 2) : StackBlock k 1

/-- Big-step operational semantics of `StackBlock` tracking stack step count and peak total length. -/
inductive StackExec (k : Nat) : {m : Nat} → StackBlock k m → List Word → Fin m → List Word → Nat → Nat → Prop
  | nop (regs : List Word) :
      StackExec k .nop regs 0 regs 1 (regsTotalLen regs)
  | push (r : Fin k) (b : Bool) (regs : List Word) (hlen : regs.length = k) :
      StackExec k (.push r b) regs 0 (regs.set r.val (b :: regs[r.val]'(hlen.symm ▸ r.isLt)))
        1 (regsTotalLen regs + 1)
  | pop_empty (r : Fin k) (regs : List Word) (hlen : regs.length = k)
      (hempty : regs[r.val]'(hlen.symm ▸ r.isLt) = []) :
      StackExec k (.pop r) regs 0 regs 1 (regsTotalLen regs)
  | pop_cons (r : Fin k) (regs : List Word) (hlen : regs.length = k) (c : Bool) (tl : Word)
      (hcons : regs[r.val]'(hlen.symm ▸ r.isLt) = c :: tl) :
      StackExec k (.pop r) regs (if c then 2 else 1) (regs.set r.val tl) 1 (regsTotalLen regs)
  | retarget {n m : Nat} (B : StackBlock k n) (f : Fin n → Fin m)
      (regs : List Word) (q : Fin n) (regs' : List Word) (s pk : Nat) :
      StackExec k B regs q regs' s pk →
      StackExec k (.retarget B f) regs (f q) regs' s pk
  | seq {n m : Nat} (A : StackBlock k n) (B : Fin n → StackBlock k m)
      (regs : List Word) (q₁ : Fin n) (regs₁ : List Word) (q₂ : Fin m) (regs' : List Word)
      (s₁ pk₁ s₂ pk₂ : Nat) :
      StackExec k A regs q₁ regs₁ s₁ pk₁ →
      StackExec k (B q₁) regs₁ q₂ regs' s₂ pk₂ →
      StackExec k (.seq A B) regs q₂ regs' (s₁ + s₂) (max pk₁ pk₂)
  | loop_exit (B : StackBlock k 2)
      (regs : List Word) (regs' : List Word) (s pk : Nat) :
      StackExec k B regs 0 regs' s pk →
      StackExec k (.loop B) regs 0 regs' s pk
  | loop_step (B : StackBlock k 2)
      (regs regs₁ : List Word) (regs' : List Word) (s₁ pk₁ s₂ pk₂ : Nat) :
      StackExec k B regs 1 regs₁ s₁ pk₁ →
      StackExec k (.loop B) regs₁ 0 regs' s₂ pk₂ →
      StackExec k (.loop B) regs 0 regs' (s₁ + s₂) (max pk₁ pk₂)

private theorem stackExec_len_bounds {k m : Nat} {B : StackBlock k m}
    {regs : List Word} {q : Fin m} {regs' : List Word} {s pk : Nat}
    (h : StackExec k B regs q regs' s pk) (hlen : regs.length = k) :
    regs'.length = k ∧ regsTotalLen regs' ≤ regsTotalLen regs + s ∧ pk ≤ regsTotalLen regs + s := by
  induction h with
  | nop regs => exact ⟨hlen, by omega, by omega⟩
  | push r b regs hlen =>
      refine ⟨by simp [hlen], ?_, le_rfl⟩
      have hi : r.val < regs.length := hlen.symm ▸ r.isLt
      have hs := regsTotalLen_set_le regs r.val (b :: regs[r.val])
      simp only [List.length_cons] at hs
      have htot := stRegs_split_total_len regs hi
      have hsplit : regs.set r.val (b :: regs[r.val]) = regs.take r.val ++ (b :: regs[r.val]) :: regs.drop (r.val + 1) :=
        list_set_split regs r.val (b :: regs[r.val]) hi
      rw [hsplit, regsTotalLen_append]
      simp only [regsTotalLen, List.length_cons]; omega
  | pop_empty r regs hlen _ => exact ⟨hlen, by omega, by omega⟩
  | pop_cons r regs hlen c tl hcons =>
      refine ⟨by simp [hlen], ?_, by omega⟩
      have heq := regsTotalLen_set_cons regs r.val c tl
        (by rw [List.getElem?_eq_getElem (hlen.symm ▸ r.isLt)]; exact congrArg some hcons)
      omega
  | retarget _ _ _ _ _ _ _ _ ih => exact ih hlen
  | seq _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨h1, htot1, hpk1⟩ := ih₁ hlen
      obtain ⟨h2, htot2, hpk2⟩ := ih₂ h1
      exact ⟨h2, by omega, by omega⟩
  | loop_exit _ _ _ _ _ _ ih => exact ih hlen
  | loop_step _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨h1, htot1, hpk1⟩ := ih₁ hlen
      obtain ⟨h2, htot2, hpk2⟩ := ih₂ h1
      exact ⟨h2, by omega, by omega⟩

/-- Compile a `StackBlock k m` (`0 < k`) into a raw 1-tape `BinaryMachine.Block m`. -/
def compileStackBlock (k : Nat) : {m : Nat} → StackBlock k m → Block m
  | _, .push r b => stPushBlock k r b
  | _, .pop r => stPopBlock k r
  | _, .nop => Block.atom 3
  | _, .retarget B f => (compileStackBlock k B).retarget f
  | _, .seq A B => bmSeqN (compileStackBlock k A) (fun i => compileStackBlock k (B i))
  | _, .loop B => Block.loop (compileStackBlock k B)

private theorem compileStackBlock_len_pos (k : Nat) {m : Nat} (B : StackBlock k m) :
    0 < (compileStackBlock k B).len := by
  induction B with
  | push _ _ => simp [compileStackBlock]
  | pop _ => simp [compileStackBlock]
  | nop => simp [compileStackBlock]
  | retarget _ _ ih => simp [compileStackBlock, ih]
  | seq _ _ ihA _ => simp [compileStackBlock]; omega
  | loop _ ih => simp [compileStackBlock, Block.loop, ih]

/-- Soundness of the `compileStackBlock` compiler: every `StackExec` trace compiles into
a `BinaryMachine` execution preserving the stack tape with quadratic step overhead. -/
theorem compileStackBlock_exec {k m : Nat} {B : StackBlock k m}
    {regs : List Word} {q : Fin m} {regs' : List Word} {s pk : Nat}
    (hexec : StackExec k B regs q regs' s pk)
    (hlen : regs.length = k) :
    ∀ {p : Program} {base : Nat} {exits : Fin m → Nat},
      Installed (compileStackBlock k B) p base exits →
      ∀ (L : List Symbol) (M : Nat) (_ : 2 ≤ M),
      ∃ t ≤ s * (8 * pk + 20 * k + 15), ∃ M' ≥ 2,
        Executes (bmStep p) (base, L, none, stStackTape regs M) t
          (exits q, L, none, stStackTape regs' M') := by
  induction hexec with
  | nop regs =>
      intro p base exits h L M hM
      refine ⟨1, by omega, M, hM, ?_⟩
      simpa only [compileStackBlock] using bmAtom_exec h (t := (L, none, stStackTape regs M))
        (t' := (L, none, stStackTape regs M)) rfl
  | push r b regs hlen' =>
      intro p base exits h L M hM
      obtain ⟨t, ht, M', hM', e⟩ := stPushBlock_exec r b h regs hlen' L M hM
      exact ⟨t, by omega, M', hM', e⟩
  | pop_empty r regs hlen' hempty =>
      intro p base exits h L M hM
      obtain ⟨t, ht, e⟩ := stPopBlock_empty_exec r h regs hlen' hempty L M hM
      exact ⟨t, by omega, M, hM, e⟩
  | pop_cons r regs hlen' c tl hcons =>
      intro p base exits h L M hM
      obtain ⟨t, ht, M', hM', e⟩ := stPopBlock_cons_exec r h regs hlen' c tl hcons L M hM
      exact ⟨t, by omega, M', hM', e⟩
  | retarget B f regs q regs' s pk hB ih =>
      intro p base exits h L M hM
      dsimp only [compileStackBlock] at h
      exact ih hlen h.retarget L M hM
  | @seq n m A B regs q₁ regs₁ q₂ regs' s₁ pk₁ s₂ pk₂ hA hB ihA ihB =>
      intro p base exits h L M hM
      dsimp only [compileStackBlock] at h
      obtain ⟨iA, iB⟩ := bmSeqN_parts h (fun i => Or.inr (compileStackBlock_len_pos k (B i)))
      obtain ⟨t1, ht1, M1, hM1, e1⟩ := ihA hlen iA L M hM
      have hlen1 := (stackExec_len_bounds hA hlen).1
      obtain ⟨t2, ht2, M2, hM2, e2⟩ := ihB hlen1 (iB q₁) L M1 hM1
      rw [entry_of_pos (compileStackBlock_len_pos k (B q₁))] at e1
      refine ⟨t1 + t2, ?_, M2, hM2, execComp e1 e2⟩
      have h1 : s₁ * (8 * pk₁ + 20 * k + 15) ≤ s₁ * (8 * max pk₁ pk₂ + 20 * k + 15) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : s₂ * (8 * pk₂ + 20 * k + 15) ≤ s₂ * (8 * max pk₁ pk₂ + 20 * k + 15) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul]; omega
  | loop_exit B regs regs' s pk hB ih =>
      intro p base exits h L M hM
      dsimp only [compileStackBlock] at h
      have iB := Installed.loop (compileStackBlock_len_pos k B) h
      simpa only [exits2_zero] using ih hlen iB L M hM
  | loop_step B regs regs₁ regs' s₁ pk₁ s₂ pk₂ hB hloop ihB ihloop =>
      intro p base exits h L M hM
      dsimp only [compileStackBlock] at h
      have iB := Installed.loop (compileStackBlock_len_pos k B) h
      obtain ⟨t1, ht1, M1, hM1, e1⟩ := ihB hlen iB L M hM
      have hlen1 := (stackExec_len_bounds hB hlen).1
      obtain ⟨t2, ht2, M2, hM2, e2⟩ := ihloop hlen1 h L M1 hM1
      rw [exits2_one] at e1
      refine ⟨t1 + t2, ?_, M2, hM2, execComp e1 e2⟩
      have h1 : s₁ * (8 * pk₁ + 20 * k + 15) ≤ s₁ * (8 * max pk₁ pk₂ + 20 * k + 15) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : s₂ * (8 * pk₂ + 20 * k + 15) ≤ s₂ * (8 * max pk₁ pk₂ + 20 * k + 15) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [Nat.add_mul]; omega

/-- Compile a 2-exit `StackBlock` into a standalone clocked `BinaryMachine.Program`. -/
def compileStackProgram (k : Nat) (B : StackBlock k 2) : Program :=
  bmCompileBoolBlock ((stInitStackBlock k).seq (compileStackBlock k B))

/-- Evaluation theorem for `compileStackProgram k B` from an explicit `StackExec` trace. -/
theorem compileStackProgram_eval {k : Nat} (hk : 0 < k) (B : StackBlock k 2)
    {x : Word} {ans : Bool} {regs' : List Word} {s pk fuel : Nat}
    (hexec : StackExec k B (x :: List.replicate (k - 1) []) (if ans then 1 else 0) regs' s pk)
    (hfuel : 6 * x.length + 15 * k + 26 + s * (8 * (x.length + s) + 20 * k + 15) ≤ fuel) :
    bmEvaluate (compileStackProgram k B) x (fuel + 1) = some ans := by
  apply bmCompileBoolBlock_eval (by simp only [Block.seq_len]; exact Nat.add_pos_right _ (compileStackBlock_len_pos k B))
  intro exB hinst
  have iInit := hinst.seq_left (Or.inl (by omega))
  have iMain := hinst.seq_right
  obtain ⟨t1, ht1, M1, hM1, e1⟩ := stInitStackBlock_exec hk iInit x
  rw [exits1_app, entry_of_pos (compileStackBlock_len_pos k B)] at e1
  have hlen0 : (x :: List.replicate (k - 1) ([] : Word)).length = k := by
    simp only [List.length_cons, List.length_replicate]; omega
  obtain ⟨t2, ht2, M2, _, e2⟩ := compileStackBlock_exec hexec hlen0 iMain [] M1 hM1
  have hpk := (stackExec_len_bounds hexec hlen0).2.2
  have htot0 : regsTotalLen (x :: List.replicate (k - 1) []) = x.length := by
    have hrt : ∀ n, regsTotalLen (List.replicate n ([] : Word)) = 0 := by
      intro n; induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, regsTotalLen, ih]
    simp [regsTotalLen, hrt]
  have hpk' : pk ≤ x.length + s := by rw [← htot0]; exact hpk
  refine ⟨t1 + t2, ([], none, stStackTape regs' M2), ?_, ?_⟩
  · have hmul : s * (8 * pk + 20 * k + 15) ≤ s * (8 * (x.length + s) + 20 * k + 15) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · unfold initial
    exact execComp e1 e2

/-! ### 3C. Reusable `StackBlock` Library, Clocked Simulator, and Inclusion Hierarchy -/

/-- Sequence a 2-exit `StackBlock` with continuations `(B₀, B₁)`. -/
def sbSeq2 {k m : Nat} (A : StackBlock k 2) (B₀ B₁ : StackBlock k m) : StackBlock k m :=
  A.seq (Fin.cases B₀ (fun _ => B₁))

/-- Sequence a 3-exit `StackBlock` with continuations `(B₀, B₁, B₂)`. -/
def sbSeq3 {k m : Nat} (A : StackBlock k 3) (B₀ B₁ B₂ : StackBlock k m) : StackBlock k m :=
  A.seq (fun | ⟨0, _⟩ => B₀ | ⟨1, _⟩ => B₁ | ⟨_ + 2, _⟩ => B₂)

/-- Pop register `r` and branch to `B0` (empty), `Bf` (`false`), or `Bt` (`true`). -/
def sbIfPop {k m : Nat} (r : Fin k) (B0 Bf Bt : StackBlock k m) : StackBlock k m :=
  sbSeq3 (.pop r) B0 Bf Bt

/-- Return at constant exit `q : Fin m` without changing registers (`1` stack step). -/
def sbRet {k m : Nat} (q : Fin m) : StackBlock k m :=
  StackBlock.retarget .nop (fun _ => q)

private theorem sbRet_exec {k m : Nat} (q : Fin m) (regs : List Word) :
    StackExec k (sbRet q) regs q regs 1 (regsTotalLen regs) :=
  StackExec.retarget _ _ _ 0 _ _ _ (.nop regs)

private theorem sbSeq2_exec0 {k m : Nat} {A : StackBlock k 2} {B₀ B₁ : StackBlock k m}
    {regs regs₁ regs' : List Word} {q : Fin m} {s₁ pk₁ s₂ pk₂ : Nat}
    (hA : StackExec k A regs 0 regs₁ s₁ pk₁) (hB : StackExec k B₀ regs₁ q regs' s₂ pk₂) :
    StackExec k (sbSeq2 A B₀ B₁) regs q regs' (s₁ + s₂) (max pk₁ pk₂) :=
  StackExec.seq A _ regs 0 regs₁ q regs' s₁ pk₁ s₂ pk₂ hA hB

private theorem sbSeq2_exec1 {k m : Nat} {A : StackBlock k 2} {B₀ B₁ : StackBlock k m}
    {regs regs₁ regs' : List Word} {q : Fin m} {s₁ pk₁ s₂ pk₂ : Nat}
    (hA : StackExec k A regs 1 regs₁ s₁ pk₁) (hB : StackExec k B₁ regs₁ q regs' s₂ pk₂) :
    StackExec k (sbSeq2 A B₀ B₁) regs q regs' (s₁ + s₂) (max pk₁ pk₂) :=
  StackExec.seq A _ regs 1 regs₁ q regs' s₁ pk₁ s₂ pk₂ hA hB

private theorem sbSeq3_exec0 {k m : Nat} {A : StackBlock k 3} {B₀ B₁ B₂ : StackBlock k m}
    {regs regs₁ regs' : List Word} {q : Fin m} {s₁ pk₁ s₂ pk₂ : Nat}
    (hA : StackExec k A regs 0 regs₁ s₁ pk₁) (hB : StackExec k B₀ regs₁ q regs' s₂ pk₂) :
    StackExec k (sbSeq3 A B₀ B₁ B₂) regs q regs' (s₁ + s₂) (max pk₁ pk₂) :=
  StackExec.seq A _ regs 0 regs₁ q regs' s₁ pk₁ s₂ pk₂ hA hB

private theorem sbSeq3_exec1 {k m : Nat} {A : StackBlock k 3} {B₀ B₁ B₂ : StackBlock k m}
    {regs regs₁ regs' : List Word} {q : Fin m} {s₁ pk₁ s₂ pk₂ : Nat}
    (hA : StackExec k A regs 1 regs₁ s₁ pk₁) (hB : StackExec k B₁ regs₁ q regs' s₂ pk₂) :
    StackExec k (sbSeq3 A B₀ B₁ B₂) regs q regs' (s₁ + s₂) (max pk₁ pk₂) :=
  StackExec.seq A _ regs 1 regs₁ q regs' s₁ pk₁ s₂ pk₂ hA hB

private theorem sbSeq3_exec2 {k m : Nat} {A : StackBlock k 3} {B₀ B₁ B₂ : StackBlock k m}
    {regs regs₁ regs' : List Word} {q : Fin m} {s₁ pk₁ s₂ pk₂ : Nat}
    (hA : StackExec k A regs 2 regs₁ s₁ pk₁) (hB : StackExec k B₂ regs₁ q regs' s₂ pk₂) :
    StackExec k (sbSeq3 A B₀ B₁ B₂) regs q regs' (s₁ + s₂) (max pk₁ pk₂) :=
  StackExec.seq A _ regs 2 regs₁ q regs' s₁ pk₁ s₂ pk₂ hA hB

/-- Two-way sequential composition with `StackBlock k 1`. -/
def sbSeq1 {k m : Nat} (A : StackBlock k 1) (B : StackBlock k m) : StackBlock k m :=
  A.seq (fun _ => B)

private theorem sbSeq1_exec {k m : Nat} {A : StackBlock k 1} {B : StackBlock k m}
    {regs regs₁ regs' : List Word} {q : Fin m} {s₁ pk₁ s₂ pk₂ : Nat}
    (hA : StackExec k A regs 0 regs₁ s₁ pk₁) (hB : StackExec k B regs₁ q regs' s₂ pk₂) :
    StackExec k (sbSeq1 A B) regs q regs' (s₁ + s₂) (max pk₁ pk₂) :=
  StackExec.seq A _ regs 0 regs₁ q regs' s₁ pk₁ s₂ pk₂ hA hB

/-- Push a constant word `w` onto register `r` (right-to-left so `w` sits at top of stack `r`). -/
def sbPushWord (k : Nat) (r : Fin k) : Word → StackBlock k 1
  | [] => .nop
  | b :: bs => sbSeq1 (sbPushWord k r bs) (.push r b)

/-- Clear register `r` (`regs[r] := []`). -/
def sbClear (k : Nat) (r : Fin k) : StackBlock k 1 :=
  .loop (sbIfPop r (sbRet 0) (sbRet 1) (sbRet 1))

/-- Move and reverse register `src` onto the front of `dst` (`src ≠ dst`). -/
def sbRevInto (k : Nat) (src dst : Fin k) : StackBlock k 1 :=
  .loop (sbIfPop src (sbRet 0) (sbSeq1 (.push dst false) (sbRet 1)) (sbSeq1 (.push dst true) (sbRet 1)))

/-- Copy `src` onto the front of `dst`, restoring `src` using scratch register `scr` (which must be `[]`). -/
def sbCopyWord (k : Nat) (src dst scr : Fin k) : StackBlock k 1 :=
  sbSeq1 (sbRevInto k src scr)
    (.loop (sbIfPop scr (sbRet 0)
      (sbSeq1 (.push src false) (sbSeq1 (.push dst false) (sbRet 1)))
      (sbSeq1 (.push src true) (sbSeq1 (.push dst true) (sbRet 1)))))

/-! #### Register Accessors, `compileStackProgram_poly`, and `SBRuns` Combinator Calculus -/

private def regGet (regs : List Word) (i : Nat) : Word :=
  regs[i]?.getD []

private theorem regGet_eq_getElem (regs : List Word) {i : Nat} (hi : i < regs.length) :
    regs[i]'hi = regGet regs i := by
  simp [regGet, List.getElem?_eq_getElem hi]

/-- Compile a polynomial-step `StackBlock k 2` directly into an explicit clocked
`BinaryMachine.Program` decision bound on `bmEvaluate`. -/
theorem compileStackProgram_poly {k : Nat} (hk : 0 < k) (B : StackBlock k 2)
    (ans : Word → Bool) (C d : Nat)
    (hrun : ∀ x : Word, ∃ regs' s pk, s ≤ C * (x.length + 2) ^ d ∧
      StackExec k B (x :: List.replicate (k - 1) []) (if ans x then 1 else 0) regs' s pk) :
    ∃ (p : Program) (ct kt : Nat),
      ∀ x : Word, bmEvaluate p x (ct * (x.length + 2) ^ kt) = some (ans x) := by
  let D := max d 1
  let C₁ := max C 1
  let ct := C₁ * (8 * C₁ + 20 * k + 23) + 15 * k + 34
  let kt := 2 * D
  refine ⟨compileStackProgram k B, ct, kt, fun x => ?_⟩
  obtain ⟨regs', s, pk, hs, hex⟩ := hrun x
  let n := x.length + 2
  have hn1 : 1 ≤ n := by omega
  have hdD : d ≤ D := le_max_left d 1
  have h1D : 1 ≤ D := le_max_right d 1
  have hD_lt : D ≤ kt := by dsimp only [kt]; omega
  have hn_pow_D : n ≤ n ^ D := by
    calc n = n ^ 1 := (Nat.pow_one n).symm
      _ ≤ n ^ D := Nat.pow_le_pow_right hn1 h1D
  have hpow_dD : n ^ d ≤ n ^ D := Nat.pow_le_pow_right hn1 hdD
  have hsD : s ≤ C₁ * n ^ D :=
    le_trans hs (Nat.mul_le_mul (le_max_left C 1) hpow_dD)
  have h1_powD : 1 ≤ n ^ D := Nat.one_le_pow D n hn1
  have h1_pow2D : 1 ≤ n ^ kt := Nat.one_le_pow kt n hn1
  have hxs : x.length + s ≤ (C₁ + 1) * n ^ D := by
    have hx : x.length ≤ n ^ D := le_trans (by omega) hn_pow_D
    calc x.length + s ≤ n ^ D + C₁ * n ^ D := Nat.add_le_add hx hsD
      _ = (C₁ + 1) * n ^ D := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hlin : (8 * (x.length + s)) + (20 * k + 15) ≤ (8 * C₁ + 20 * k + 23) * n ^ D := by
    have h8 : 8 * (x.length + s) ≤ 8 * ((C₁ + 1) * n ^ D) := Nat.mul_le_mul_left 8 hxs
    have hc : 20 * k + 15 ≤ (20 * k + 15) * n ^ D := Nat.le_mul_of_pos_right _ h1_powD
    calc (8 * (x.length + s)) + (20 * k + 15)
      _ ≤ 8 * ((C₁ + 1) * n ^ D) + (20 * k + 15) * n ^ D := Nat.add_le_add h8 hc
      _ = (8 * C₁ + 20 * k + 23) * n ^ D := by ring
  have hmul : s * (8 * (x.length + s) + 20 * k + 15) ≤
      C₁ * (8 * C₁ + 20 * k + 23) * n ^ kt := by
    calc s * (8 * (x.length + s) + 20 * k + 15)
      _ ≤ (C₁ * n ^ D) * ((8 * C₁ + 20 * k + 23) * n ^ D) := by
          simpa only [Nat.add_assoc] using Nat.mul_le_mul hsD hlin
      _ = C₁ * (8 * C₁ + 20 * k + 23) * (n ^ D * n ^ D) := by ring
      _ = C₁ * (8 * C₁ + 20 * k + 23) * n ^ kt := by
          rw [← Nat.pow_add, show D + D = kt by dsimp only [kt]; omega]
  have hpref : (6 * x.length) + (15 * k + 27) ≤ (15 * k + 33) * n ^ kt := by
    have hn_le_2D : n ≤ n ^ kt :=
      le_trans hn_pow_D (Nat.pow_le_pow_right hn1 hD_lt)
    have h6 : 6 * x.length ≤ 6 * n ^ kt := by
      have : x.length ≤ n := by omega
      exact le_trans (Nat.mul_le_mul_left 6 this) (Nat.mul_le_mul_left 6 hn_le_2D)
    have hc : 15 * k + 27 ≤ (15 * k + 27) * n ^ kt := Nat.le_mul_of_pos_right _ h1_pow2D
    calc (6 * x.length) + (15 * k + 27)
      _ ≤ 6 * n ^ kt + (15 * k + 27) * n ^ kt := Nat.add_le_add h6 hc
      _ = (15 * k + 33) * n ^ kt := by ring
  have hct_pos : 0 < ct * n ^ kt := Nat.mul_pos (by dsimp only [ct]; omega) h1_pow2D
  have hfuel : 6 * x.length + 15 * k + 26 + s * (8 * (x.length + s) + 20 * k + 15) ≤ ct * n ^ kt - 1 := by
    have hsum : 6 * x.length + 15 * k + 27 + s * (8 * (x.length + s) + 20 * k + 15) ≤ ct * n ^ kt := by
      calc (6 * x.length + (15 * k + 27)) + s * (8 * (x.length + s) + 20 * k + 15)
        _ ≤ (15 * k + 33) * n ^ kt + C₁ * (8 * C₁ + 20 * k + 23) * n ^ kt := Nat.add_le_add hpref hmul
        _ ≤ ct * n ^ kt := by dsimp only [ct]; rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hev := compileStackProgram_eval hk B hex hfuel
  rwa [Nat.sub_add_cancel hct_pos] at hev

/-- Push `|src|` copies of `true` onto `dst`, restoring `src` (`scr = []`). -/
def sbPushLenOnes (k : Nat) (src dst scr : Fin k) : StackBlock k 1 :=
  sbSeq1 (.loop (sbIfPop src (sbRet 0)
      (sbSeq1 (.push dst true) (sbSeq1 (.push scr false) (sbRet 1)))
      (sbSeq1 (.push dst true) (sbSeq1 (.push scr true) (sbRet 1)))))
    (sbRevInto k scr src)

/-! #### Abstract `Fin k → Word` Register-State Layer (`SBState` / `SB`) -/

/-- Functional register-file state assigning a `Word` to each of the `k` stack registers. -/
abbrev SBState (k : Nat) := Fin k → Word

/-- Pointwise update of register `r` in an `SBState`. -/
def sbUpd {k : Nat} (st : SBState k) (r : Fin k) (w : Word) : SBState k :=
  fun i => if i = r then w else st i

/-- Updating a register to its current contents leaves `st` unchanged. -/
theorem sbUpd_eq_self {k : Nat} (st : SBState k) (r : Fin k) :
    sbUpd st r (st r) = st :=
  funext fun i => by by_cases h : i = r <;> simp [sbUpd, h]

/-- Consecutive updates to the same register overwrite the earlier value. -/
theorem sbUpd_override {k : Nat} (st : SBState k) (r : Fin k) (u v : Word) :
    sbUpd (sbUpd st r u) r v = sbUpd st r v :=
  funext fun i => by by_cases h : i = r <;> simp [sbUpd, h]

/-- Reading back an updated register yields the written word. -/
@[simp] theorem sbUpd_self {k : Nat} (st : SBState k) (r : Fin k) (w : Word) :
    sbUpd st r w r = w := by simp [sbUpd]

/-- Reading a distinct register `i ≠ r` after updating `r` leaves `st i` unchanged. -/
@[simp] theorem sbUpd_ne {k : Nat} (st : SBState k) {r i : Fin k} (h : i ≠ r) (w : Word) :
    sbUpd st r w i = st i := by simp [sbUpd, h]

/-- Symmetric form of `sbUpd_ne` for hypotheses `r ≠ i`. -/
@[simp] theorem sbUpd_ne' {k : Nat} (st : SBState k) {r i : Fin k} (h : r ≠ i) (w : Word) :
    sbUpd st r w i = st i := by simp [sbUpd, h.symm]

private theorem regGet_ofFn {k : Nat} (st : SBState k) (r : Fin k) :
    regGet (List.ofFn st) r.val = st r := by
  simp [regGet]

private theorem ofFn_set_eq_sbUpd {k : Nat} (st : SBState k) (r : Fin k) (w : Word) :
    (List.ofFn st).set r.val w = List.ofFn (sbUpd st r w) := by
  apply List.ext_getElem (by simp)
  intro i hi1 hi2
  by_cases hir : r.val = i
  · subst hir; simp [sbUpd]
  · simp [List.getElem_set_ne hir, sbUpd, Fin.ext_iff, Ne.symm hir]

private theorem ofFn_init {k : Nat} (hk : 0 < k) (x : Word) :
    (x :: List.replicate (k - 1) []) = List.ofFn (fun i : Fin k => if i.val = 0 then x else []) := by
  apply List.ext_getElem (by simp; omega)
  intro i _ _; cases i <;> simp

/-- Execution predicate for `StackBlock k m` from register state `st` to exit `q` and state `st'`
within at most `bd` stack transitions. -/
def SB {k m : Nat} (B : StackBlock k m) (st : SBState k) (q : Fin m)
    (st' : SBState k) (bd : Nat) : Prop :=
  ∃ s pk, s ≤ bd ∧ StackExec k B (List.ofFn st) q (List.ofFn st') s pk

/-- Weaken the step bound of an `SB` execution judgment. -/
theorem sb_weaken {k m : Nat} {B : StackBlock k m} {st st' : SBState k} {q : Fin m} {b₁ b₂ : Nat}
    (h : SB B st q st' b₁) (hle : b₁ ≤ b₂) : SB B st q st' b₂ := by
  obtain ⟨s, pk, hs, hex⟩ := h; exact ⟨s, pk, le_trans hs hle, hex⟩

/-- Compile any polynomial-step `SB` decider (`k ≥ 1`) into a clocked `BinaryMachine.Program`. -/
theorem sb_poly {k : Nat} (hk : 0 < k) (B : StackBlock k 2)
    (ans : Word → Bool) (C d : Nat)
    (hrun : ∀ x : Word, ∃ st',
      SB B (fun i : Fin k => if i.val = 0 then x else []) (if ans x then 1 else 0) st'
        (C * (x.length + 2) ^ d)) :
    ∃ (p : Program) (ct kt : Nat),
      ∀ x : Word, bmEvaluate p x (ct * (x.length + 2) ^ kt) = some (ans x) := by
  apply compileStackProgram_poly hk B ans C d
  intro x; obtain ⟨st', s, pk, hs, hex⟩ := hrun x
  rw [← ofFn_init hk x] at hex; exact ⟨List.ofFn st', s, pk, hs, hex⟩

/-- `SB` specification for `.nop`. -/
theorem sb_nop {k : Nat} (st : SBState k) : SB .nop st 0 st 1 := ⟨1, _, le_rfl, .nop _⟩

/-- `SB` specification for `sbRet q`. -/
theorem sb_ret {k m : Nat} (q : Fin m) (st : SBState k) : SB (sbRet q) st q st 1 :=
  ⟨1, _, le_rfl, sbRet_exec q _⟩

/-- `SB` specification for `.push r b`. -/
theorem sb_push {k : Nat} (r : Fin k) (b : Bool) (st : SBState k) :
    SB (.push r b) st 0 (sbUpd st r (b :: st r)) 1 := by
  unfold SB
  exact ⟨1, _, le_rfl, by simpa [ofFn_set_eq_sbUpd] using StackExec.push r b (List.ofFn st) List.length_ofFn⟩

/-- `SB` composition rule for `sbSeq1`. -/
theorem sb_seq1 {k m : Nat} {A : StackBlock k 1} {B : StackBlock k m}
    {s₀ s₁ s₂ : SBState k} {q : Fin m} {b₁ b₂ : Nat}
    (hA : SB A s₀ 0 s₁ b₁) (hB : SB B s₁ q s₂ b₂) : SB (sbSeq1 A B) s₀ q s₂ (b₁ + b₂) := by
  obtain ⟨s₁', p₁, h₁, e₁⟩ := hA; obtain ⟨s₂', p₂, h₂, e₂⟩ := hB
  exact ⟨s₁' + s₂', max p₁ p₂, Nat.add_le_add h₁ h₂, sbSeq1_exec e₁ e₂⟩

/-- `SB` composition rule for `sbSeq2` when `A` takes exit `0`. -/
theorem sb_seq2_0 {k m : Nat} {A : StackBlock k 2} {B₀ B₁ : StackBlock k m}
    {s₀ s₁ s₂ : SBState k} {q : Fin m} {b₁ b₂ : Nat}
    (hA : SB A s₀ 0 s₁ b₁) (hB : SB B₀ s₁ q s₂ b₂) : SB (sbSeq2 A B₀ B₁) s₀ q s₂ (b₁ + b₂) := by
  obtain ⟨s₁', p₁, h₁, e₁⟩ := hA; obtain ⟨s₂', p₂, h₂, e₂⟩ := hB
  exact ⟨s₁' + s₂', max p₁ p₂, Nat.add_le_add h₁ h₂, sbSeq2_exec0 e₁ e₂⟩

/-- `SB` composition rule for `sbSeq2` when `A` takes exit `1`. -/
theorem sb_seq2_1 {k m : Nat} {A : StackBlock k 2} {B₀ B₁ : StackBlock k m}
    {s₀ s₁ s₂ : SBState k} {q : Fin m} {b₁ b₂ : Nat}
    (hA : SB A s₀ 1 s₁ b₁) (hB : SB B₁ s₁ q s₂ b₂) : SB (sbSeq2 A B₀ B₁) s₀ q s₂ (b₁ + b₂) := by
  obtain ⟨s₁', p₁, h₁, e₁⟩ := hA; obtain ⟨s₂', p₂, h₂, e₂⟩ := hB
  exact ⟨s₁' + s₂', max p₁ p₂, Nat.add_le_add h₁ h₂, sbSeq2_exec1 e₁ e₂⟩

/-- `SB` rule for `sbIfPop` on an empty register `st r = []`. -/
theorem sb_ifPop_empty {k m : Nat} {r : Fin k} {B0 Bf Bt : StackBlock k m}
    {st st' : SBState k} {q : Fin m} {b : Nat}
    (he : st r = []) (hB : SB B0 st q st' b) : SB (sbIfPop r B0 Bf Bt) st q st' (1 + b) := by
  obtain ⟨s₂, p₂, h₂, e₂⟩ := hB
  exact ⟨1 + s₂, max _ p₂, Nat.add_le_add le_rfl h₂,
    sbSeq3_exec0 (StackExec.pop_empty r (List.ofFn st) List.length_ofFn (by simpa using he)) e₂⟩

/-- `SB` rule for `sbIfPop` on `st r = false :: tl`. -/
theorem sb_ifPop_false {k m : Nat} {r : Fin k} {B0 Bf Bt : StackBlock k m}
    {st st' : SBState k} {q : Fin m} {tl : Word} {b : Nat}
    (hc : st r = false :: tl) (hB : SB Bf (sbUpd st r tl) q st' b) :
    SB (sbIfPop r B0 Bf Bt) st q st' (1 + b) := by
  obtain ⟨s₂, p₂, h₂, e₂⟩ := hB
  rw [← ofFn_set_eq_sbUpd] at e₂
  exact ⟨1 + s₂, max _ p₂, Nat.add_le_add le_rfl h₂,
    sbSeq3_exec1 (StackExec.pop_cons r (List.ofFn st) List.length_ofFn false tl (by simpa using hc)) e₂⟩

/-- `SB` rule for `sbIfPop` on `st r = true :: tl`. -/
theorem sb_ifPop_true {k m : Nat} {r : Fin k} {B0 Bf Bt : StackBlock k m}
    {st st' : SBState k} {q : Fin m} {tl : Word} {b : Nat}
    (hc : st r = true :: tl) (hB : SB Bt (sbUpd st r tl) q st' b) :
    SB (sbIfPop r B0 Bf Bt) st q st' (1 + b) := by
  obtain ⟨s₂, p₂, h₂, e₂⟩ := hB
  rw [← ofFn_set_eq_sbUpd] at e₂
  exact ⟨1 + s₂, max _ p₂, Nat.add_le_add le_rfl h₂,
    sbSeq3_exec2 (StackExec.pop_cons r (List.ofFn st) List.length_ofFn true tl (by simpa using hc)) e₂⟩

/-- `SB` exit rule for `.loop B` on body exit `0`. -/
theorem sb_loop_exit {k : Nat} {B : StackBlock k 2} {st st' : SBState k} {bd : Nat}
    (h : SB B st 0 st' bd) : SB (.loop B) st 0 st' bd := by
  obtain ⟨s, pk, hs, e⟩ := h; exact ⟨s, pk, hs, StackExec.loop_exit B _ _ s pk e⟩

/-- `SB` step rule for `.loop B` on body exit `1`. -/
theorem sb_loop_step {k : Nat} {B : StackBlock k 2} {s₀ s₁ s₂ : SBState k} {b₁ b₂ : Nat}
    (h1 : SB B s₀ 1 s₁ b₁) (h2 : SB (.loop B) s₁ 0 s₂ b₂) : SB (.loop B) s₀ 0 s₂ (b₁ + b₂) := by
  obtain ⟨s₁', p₁, h₁, e₁⟩ := h1; obtain ⟨s₂', p₂, h₂, e₂⟩ := h2
  exact ⟨s₁' + s₂', max p₁ p₂, Nat.add_le_add h₁ h₂, StackExec.loop_step B _ _ _ s₁' p₁ s₂' p₂ e₁ e₂⟩

/-- `SB` specification for `sbPushWord`: prepends `w` onto `st r` in `|w| + 1` steps. -/
theorem sb_pushWord {k : Nat} (r : Fin k) (w : Word) (st : SBState k) :
    SB (sbPushWord k r w) st 0 (sbUpd st r (w ++ st r)) (w.length + 1) := by
  induction w with
  | nil => simpa [sbPushWord, sbUpd_eq_self] using sb_nop st
  | cons b bs ih =>
      have h := sb_seq1 ih (sb_push r b (sbUpd st r (bs ++ st r)))
      simpa [sbPushWord, sbUpd_self, sbUpd_override] using h

/-- `SB` specification for `sbClear`: clears register `r` in `2 * |st r| + 2` steps. -/
theorem sb_clear {k : Nat} (r : Fin k) (st : SBState k) :
    SB (sbClear k r) st 0 (sbUpd st r []) (2 * (st r).length + 2) := by
  have hgen : ∀ (u : Word) (s0 : SBState k), s0 r = u →
      SB (sbClear k r) s0 0 (sbUpd s0 r []) (2 * u.length + 2) := by
    intro u; induction u with
    | nil =>
        intro s0 hu
        have heq : sbUpd s0 r [] = s0 := by rw [← hu, sbUpd_eq_self]
        rw [heq]; exact sb_loop_exit (sb_ifPop_empty hu (sb_ret (0 : Fin 2) s0))
    | cons b tl ih =>
        intro s0 hu
        have hih := ih (sbUpd s0 r tl) (sbUpd_self s0 r tl)
        rw [sbUpd_override] at hih
        cases b
        · exact sb_weaken (sb_loop_step (sb_ifPop_false hu (sb_ret (1 : Fin 2) _)) hih) (by simp; omega)
        · exact sb_weaken (sb_loop_step (sb_ifPop_true hu (sb_ret (1 : Fin 2) _)) hih) (by simp; omega)
  exact hgen (st r) st rfl

/-- `SB` specification for `sbRevInto`: moves the reversal of `st src` onto `st dst`. -/
theorem sb_revInto {k : Nat} {src dst : Fin k} (hne : src ≠ dst) (st : SBState k) :
    SB (sbRevInto k src dst) st 0 (sbUpd (sbUpd st src []) dst ((st src).reverse ++ st dst))
      (3 * (st src).length + 2) := by
  have hgen : ∀ (u : Word) (s0 : SBState k), s0 src = u →
      SB (sbRevInto k src dst) s0 0 (sbUpd (sbUpd s0 src []) dst (u.reverse ++ s0 dst))
        (3 * u.length + 2) := by
    intro u; induction u with
    | nil =>
        intro s0 hu
        have heq : sbUpd (sbUpd s0 src []) dst (([] : Word).reverse ++ s0 dst) = s0 := by
          funext i; by_cases hd : i = dst <;> by_cases hs : i = src <;>
            simp [sbUpd, hd, hs, hu, hne]
        rw [heq]; exact sb_loop_exit (sb_ifPop_empty hu (sb_ret (0 : Fin 2) s0))
    | cons b tl ih =>
        intro s0 hu
        let s1 := sbUpd s0 src tl
        let s2 := sbUpd s1 dst (b :: s1 dst)
        have hih := ih s2 (by simp [s2, s1, sbUpd, hne])
        have heq : sbUpd (sbUpd s2 src []) dst (tl.reverse ++ s2 dst) =
            sbUpd (sbUpd s0 src []) dst ((b :: tl).reverse ++ s0 dst) := by
          funext i; by_cases hd : i = dst <;> by_cases hs : i = src <;>
            simp [s2, s1, sbUpd, hd, hs, hne, hne.symm, List.append_assoc]
        rw [heq] at hih
        have hstep := sb_seq1 (sb_push dst b s1) (sb_ret (1 : Fin 2) s2)
        cases b
        · exact sb_weaken (sb_loop_step (sb_ifPop_false hu hstep) hih) (by simp; omega)
        · exact sb_weaken (sb_loop_step (sb_ifPop_true hu hstep) hih) (by simp; omega)
  exact hgen (st src) st rfl

/-- `SB` specification for `sbCopyWord`: prepends `st src` onto `st dst`, preserving `src` (`scr = []`). -/
theorem sb_copyWord {k : Nat} {src dst scr : Fin k}
    (h12 : src ≠ dst) (h13 : src ≠ scr) (h23 : dst ≠ scr) (st : SBState k) (hscr : st scr = []) :
    SB (sbCopyWord k src dst scr) st 0 (sbUpd st dst (st src ++ st dst)) (7 * (st src).length + 5) := by
  have e1 := sb_revInto h13 st
  let s1 := sbUpd (sbUpd st src []) scr ((st src).reverse ++ st scr)
  have hloop : ∀ (w : Word) (sa : SBState k), sa scr = w →
      SB (.loop (sbIfPop scr (sbRet 0)
          (sbSeq1 (.push src false) (sbSeq1 (.push dst false) (sbRet 1)))
          (sbSeq1 (.push src true) (sbSeq1 (.push dst true) (sbRet 1)))))
        sa 0 (sbUpd (sbUpd (sbUpd sa scr []) src (w.reverse ++ sa src)) dst (w.reverse ++ sa dst))
        (4 * w.length + 2) := by
    intro w; induction w with
    | nil =>
        intro sa hw
        have heq : sbUpd (sbUpd (sbUpd sa scr []) src (([] : Word).reverse ++ sa src))
            dst (([] : Word).reverse ++ sa dst) = sa := by
          funext i; by_cases hd : i = dst <;> by_cases hs : i = src <;> by_cases hc : i = scr <;>
            simp [sbUpd, hd, hs, hc, hw, h12, h13.symm, h23.symm]
        rw [heq]; exact sb_loop_exit (sb_ifPop_empty hw (sb_ret (0 : Fin 2) sa))
    | cons b tl ih =>
        intro sa hw
        let s'1 := sbUpd sa scr tl
        let s'2 := sbUpd s'1 src (b :: s'1 src)
        let s'3 := sbUpd s'2 dst (b :: s'2 dst)
        have hih := ih s'3 (by simp [s'3, s'2, s'1, sbUpd, h23.symm, h13.symm])
        have heq : sbUpd (sbUpd (sbUpd s'3 scr []) src (tl.reverse ++ s'3 src)) dst (tl.reverse ++ s'3 dst) =
            sbUpd (sbUpd (sbUpd sa scr []) src ((b :: tl).reverse ++ sa src)) dst ((b :: tl).reverse ++ sa dst) := by
          funext i; by_cases hd : i = dst <;> by_cases hs : i = src <;> by_cases hc : i = scr <;>
            simp [s'3, s'2, s'1, sbUpd, hd, hs, hc, h12, h13, h23, h12.symm, h13.symm, h23.symm, List.append_assoc]
        rw [heq] at hih
        have hstep := sb_seq1 (sb_push src b s'1) (sb_seq1 (sb_push dst b s'2) (sb_ret (1 : Fin 2) s'3))
        cases b
        · exact sb_weaken (sb_loop_step (sb_ifPop_false hw hstep) hih) (by simp; omega)
        · exact sb_weaken (sb_loop_step (sb_ifPop_true hw hstep) hih) (by simp; omega)
  have e2 := hloop (s1 scr) s1 rfl
  have heq : sbUpd (sbUpd (sbUpd s1 scr []) src ((s1 scr).reverse ++ s1 src)) dst ((s1 scr).reverse ++ s1 dst) =
      sbUpd st dst (st src ++ st dst) := by
    funext i; by_cases hd : i = dst <;> by_cases hs : i = src <;> by_cases hc : i = scr <;>
      simp [s1, sbUpd, hd, hs, hc, hscr, h12, h13, h23, h12.symm, h13.symm, h23.symm]
  have hs1c : (s1 scr).length = (st src).length := by simp [s1, hscr]
  have hcomb := sb_seq1 e1 e2
  rw [heq] at hcomb
  rw [hs1c] at hcomb
  exact sb_weaken hcomb (by omega)

/-- `SB` specification for `sbPushLenOnes`: prepends `|st src|` `true`s onto `st dst` (`scr = []`). -/
theorem sb_pushLenOnes {k : Nat} {src dst scr : Fin k}
    (h12 : src ≠ dst) (h13 : src ≠ scr) (h23 : dst ≠ scr) (st : SBState k) (hscr : st scr = []) :
    SB (sbPushLenOnes k src dst scr) st 0
      (sbUpd st dst (List.replicate (st src).length true ++ st dst)) (7 * (st src).length + 7) := by
  have hloop : ∀ (u : Word) (s0 : SBState k), s0 src = u →
      SB (.loop (sbIfPop src (sbRet 0)
          (sbSeq1 (.push dst true) (sbSeq1 (.push scr false) (sbRet 1)))
          (sbSeq1 (.push dst true) (sbSeq1 (.push scr true) (sbRet 1)))))
        s0 0 (sbUpd (sbUpd (sbUpd s0 src []) dst (List.replicate u.length true ++ s0 dst))
          scr (u.reverse ++ s0 scr)) (4 * u.length + 2) := by
    intro u
    induction u with
    | nil =>
        intro s0 hu
        have heq : sbUpd (sbUpd (sbUpd s0 src []) dst (List.replicate 0 true ++ s0 dst))
            scr (([] : Word).reverse ++ s0 scr) = s0 := by
          funext i; by_cases h3 : i = scr <;> by_cases h2 : i = dst <;> by_cases h1 : i = src <;>
            simp [sbUpd, h1, h2, h3, hu, h12, h13, h23]
        rw [List.length_nil, heq]
        exact sb_loop_exit (sb_ifPop_empty hu (sb_ret 0 s0))
    | cons b tl ih =>
        intro s0 hu
        let s1 := sbUpd s0 src tl
        let s2 := sbUpd s1 dst (true :: s1 dst)
        let s3 := sbUpd s2 scr (b :: s2 scr)
        have hih := ih s3 (by simp [s3, s2, s1, sbUpd, h13, h12, h13.symm, h12.symm])
        have heq : sbUpd (sbUpd (sbUpd s3 src []) dst (List.replicate tl.length true ++ s3 dst))
            scr (tl.reverse ++ s3 scr) =
            sbUpd (sbUpd (sbUpd s0 src []) dst (List.replicate (b :: tl).length true ++ s0 dst))
              scr ((b :: tl).reverse ++ s0 scr) := by
          funext i
          by_cases hic : i = scr <;> by_cases hid : i = dst <;> by_cases his : i = src <;>
            simp [s3, s2, s1, sbUpd, hic, hid, his, h12, h13, h23, h12.symm, h13.symm, h23.symm,
              List.replicate_succ', List.append_assoc]
        rw [heq] at hih
        have hstep := sb_seq1 (sb_push dst true s1) (sb_seq1 (sb_push scr b s2) (sb_ret (1 : Fin 2) s3))
        cases b
        · exact sb_weaken (sb_loop_step (sb_ifPop_false hu hstep) hih) (by simp; omega)
        · exact sb_weaken (sb_loop_step (sb_ifPop_true hu hstep) hih) (by simp; omega)
  have e1 := hloop (st src) st rfl
  let s1 := sbUpd (sbUpd (sbUpd st src []) dst (List.replicate (st src).length true ++ st dst))
    scr ((st src).reverse ++ st scr)
  have e2 := sb_revInto h13.symm s1
  have heq : sbUpd (sbUpd s1 scr []) src ((s1 scr).reverse ++ s1 src) =
      sbUpd st dst (List.replicate (st src).length true ++ st dst) := by
    funext i
    by_cases his : i = src <;> by_cases hic : i = scr <;> by_cases hid : i = dst <;>
      simp [s1, sbUpd, his, hic, hid, h12, h13, h23, h12.symm, h13.symm, h23.symm, hscr]
  have hs1c : (s1 scr).length = (st src).length := by simp [s1, hscr]
  have hcomb := sb_seq1 e1 e2
  rw [heq] at hcomb
  rw [hs1c] at hcomb
  exact sb_weaken hcomb (by omega)

/-- Prepend `pairProof u v` onto `out`, preserving `u` and `r_v` (`scr = []`). -/
def sbPackPair (k : Nat) (u r_v out scr : Fin k) : StackBlock k 1 :=
  sbSeq1 (sbCopyWord k r_v out scr)
    (sbSeq1 (sbCopyWord k u out scr)
      (sbSeq1 (.push out false) (sbPushLenOnes k u out scr)))

/-- `SB` specification for `sbPackPair`: prepends `pairProof (st u) (st r_v)` onto `out` (`scr = []`). -/
theorem sb_packPair {k : Nat} {u r_v out scr : Fin k}
    (h13 : u ≠ out) (h14 : u ≠ scr) (h23 : r_v ≠ out) (h24 : r_v ≠ scr) (h34 : out ≠ scr)
    (st : SBState k) (hscr : st scr = []) :
    SB (sbPackPair k u r_v out scr) st 0
      (sbUpd st out (pairProof (st u) (st r_v) ++ st out))
      (14 * (st u).length + 7 * (st r_v).length + 20) := by
  have e1 := sb_copyWord h23 h24 h34 st hscr
  let s1 := sbUpd st out (st r_v ++ st out)
  have e2 := sb_copyWord h13 h14 h34 s1 (by simp [s1, h34.symm, hscr])
  let s2 := sbUpd s1 out (s1 u ++ s1 out)
  have e3 := sb_push out false s2
  let s3 := sbUpd s2 out (false :: s2 out)
  have e4 := sb_pushLenOnes h13 h14 h34 s3 (by simp [s3, s2, s1, h34.symm, hscr])
  have heq : sbUpd s3 out (List.replicate (s3 u).length true ++ s3 out) =
      sbUpd st out (pairProof (st u) (st r_v) ++ st out) := by
    funext i
    by_cases hio : i = out <;> simp [s3, s2, s1, sbUpd, hio, h13, pairProof, SATCertificate.unary, List.append_assoc]
  have hs1u : (s1 u).length = (st u).length := by simp [s1, h13]
  have hs3u : (s3 u).length = (st u).length := by simp [s3, s2, s1, h13]
  have hcomb := sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 e4))
  rw [heq] at hcomb
  rw [hs1u, hs3u] at hcomb
  exact sb_weaken hcomb (by omega)

/-- `SB` composition rule for `sbSeq3` on exit `0`. -/
theorem sb_seq3_0 {k m : Nat} {A : StackBlock k 3} {B₀ B₁ B₂ : StackBlock k m}
    {s₀ s₁ s₂ : SBState k} {q : Fin m} {b₁ b₂ : Nat}
    (hA : SB A s₀ 0 s₁ b₁) (hB : SB B₀ s₁ q s₂ b₂) :
    SB (sbSeq3 A B₀ B₁ B₂) s₀ q s₂ (b₁ + b₂) := by
  obtain ⟨t1, p1, ht1, e1⟩ := hA; obtain ⟨t2, p2, ht2, e2⟩ := hB
  exact ⟨t1 + t2, max p1 p2, Nat.add_le_add ht1 ht2, sbSeq3_exec0 e1 e2⟩

/-- `SB` composition rule for `sbSeq3` on exit `1`. -/
theorem sb_seq3_1 {k m : Nat} {A : StackBlock k 3} {B₀ B₁ B₂ : StackBlock k m}
    {s₀ s₁ s₂ : SBState k} {q : Fin m} {b₁ b₂ : Nat}
    (hA : SB A s₀ 1 s₁ b₁) (hB : SB B₁ s₁ q s₂ b₂) :
    SB (sbSeq3 A B₀ B₁ B₂) s₀ q s₂ (b₁ + b₂) := by
  obtain ⟨t1, p1, ht1, e1⟩ := hA; obtain ⟨t2, p2, ht2, e2⟩ := hB
  exact ⟨t1 + t2, max p1 p2, Nat.add_le_add ht1 ht2, sbSeq3_exec1 e1 e2⟩

/-- `SB` composition rule for `sbSeq3` on exit `2`. -/
theorem sb_seq3_2 {k m : Nat} {A : StackBlock k 3} {B₀ B₁ B₂ : StackBlock k m}
    {s₀ s₁ s₂ : SBState k} {q : Fin m} {b₁ b₂ : Nat}
    (hA : SB A s₀ 2 s₁ b₁) (hB : SB B₂ s₁ q s₂ b₂) :
    SB (sbSeq3 A B₀ B₁ B₂) s₀ q s₂ (b₁ + b₂) := by
  obtain ⟨t1, p1, ht1, e1⟩ := hA; obtain ⟨t2, p2, ht2, e2⟩ := hB
  exact ⟨t1 + t2, max p1 p2, Nat.add_le_add ht1 ht2, sbSeq3_exec2 e1 e2⟩

/-- Unpack `pairProof a b` from `pkt` into `u := a`, `v := b`, clearing `pkt` (`u = v = scr = []`);
exits `0` on valid header and `1` on truncated header. -/
def sbUnpackPair (k : Nat) (pkt u v scr : Fin k) : StackBlock k 2 :=
  sbSeq1 (.loop (sbIfPop pkt (sbRet 0) (sbSeq1 (.push scr false) (sbRet 0))
      (sbSeq1 (.push scr true) (sbRet 1))))
    (sbIfPop scr (sbRet 1)
      (sbSeq1 (.loop (sbIfPop scr (sbSeq1 (.push scr false) (sbRet 0)) (sbRet 0)
          (sbIfPop pkt (sbRet 0)
            (sbSeq1 (.push v false) (sbRet 1))
            (sbSeq1 (.push v true) (sbRet 1)))))
        (sbIfPop scr (sbRet 1)
          (sbSeq1 (sbRevInto k v u)
            (sbSeq1 (sbRevInto k pkt scr)
              (sbSeq1 (sbRevInto k scr v) (sbRet 0))))
          (sbRet 1)))
      (sbRet 1))

/-- `SB` specification for `sbUnpackPair` on valid `pairProof a b` inputs (`u = v = scr = []`). -/
theorem sb_unpackPair_some {k : Nat} {pkt u v scr : Fin k}
    (h12 : pkt ≠ u) (h13 : pkt ≠ v) (h14 : pkt ≠ scr)
    (h23 : u ≠ v) (h24 : u ≠ scr) (h34 : v ≠ scr)
    (a b : Word) (st : SBState k)
    (hpkt : st pkt = pairProof a b) (hu : st u = []) (hv : st v = []) (hscr : st scr = []) :
    SB (sbUnpackPair k pkt u v scr) st 0 (sbUpd (sbUpd (sbUpd st pkt []) u a) v b)
      (6 * (pairProof a b).length + 10) := by
  let L1 : StackBlock k 1 :=
    .loop (sbIfPop pkt (sbRet 0) (sbSeq1 (.push scr false) (sbRet 0)) (sbSeq1 (.push scr true) (sbRet 1)))
  have hL1 : ∀ (n : Nat) (s0 : SBState k), s0 pkt = List.replicate n true ++ false :: (a ++ b) →
      SB L1 s0 0 (sbUpd (sbUpd s0 pkt (a ++ b)) scr (false :: List.replicate n true ++ s0 scr))
        (3 * n + 3) := by
    intro n
    induction n with
    | zero =>
        intro s0 hs
        let s1 := sbUpd s0 pkt (a ++ b)
        let s2 := sbUpd s1 scr (false :: s1 scr)
        have heq : s2 = sbUpd (sbUpd s0 pkt (a ++ b)) scr (false :: List.replicate 0 true ++ s0 scr) := by
          funext i; simp only [s2, s1, sbUpd]; split_ifs <;> simp_all
        rw [← heq]
        exact sb_loop_exit (sb_ifPop_false hs (sb_seq1 (sb_push scr false s1) (sb_ret (0 : Fin 2) s2)))
    | succ n ih =>
        intro s0 hs
        let s1 := sbUpd s0 pkt (List.replicate n true ++ false :: (a ++ b))
        let s2 := sbUpd s1 scr (true :: s1 scr)
        have hih := ih s2 (by simp [s2, s1, sbUpd, h14])
        have heq : sbUpd (sbUpd s2 pkt (a ++ b)) scr (false :: List.replicate n true ++ s2 scr) =
            sbUpd (sbUpd s0 pkt (a ++ b)) scr (false :: List.replicate (n + 1) true ++ s0 scr) := by
          funext i; simp only [s2, s1, sbUpd]; split_ifs <;> simp_all [List.replicate_succ']
        rw [heq] at hih
        exact sb_weaken (sb_loop_step (sb_ifPop_true hs (sb_seq1 (sb_push scr true s1) (sb_ret (1 : Fin 2) s2))) hih)
          (by omega)
  let L2 : StackBlock k 1 :=
    .loop (sbIfPop scr (sbSeq1 (.push scr false) (sbRet 0)) (sbRet 0)
      (sbIfPop pkt (sbRet 0) (sbSeq1 (.push v false) (sbRet 1)) (sbSeq1 (.push v true) (sbRet 1))))
  have hL2 : ∀ (w : Word) (s0 : SBState k), s0 scr = List.replicate w.length true → s0 pkt = w ++ b →
      SB L2 s0 0 (sbUpd (sbUpd (sbUpd s0 scr [false]) pkt b) v (w.reverse ++ s0 v))
        (4 * w.length + 3) := by
    intro w
    induction w with
    | nil =>
        intro s0 hsc hp
        let s1 := sbUpd s0 scr (false :: s0 scr)
        have heq : sbUpd (sbUpd (sbUpd s0 scr [false]) pkt b) v (([] : Word).reverse ++ s0 v) = s1 := by
          funext i
          by_cases hic : i = scr
          · rw [hic]; simp [*, s1]
          · by_cases hip : i = pkt
            · rw [hip]; simp [*, s1]
            · by_cases hiv : i = v
              · rw [hiv]; simp [*, s1]
              · simp [*, s1]
        rw [heq]
        exact sb_loop_exit (sb_ifPop_empty hsc (sb_seq1 (sb_push scr false s0) (sb_ret (0 : Fin 2) s1)))
    | cons c tl ih =>
        intro s0 hsc hp
        have hsc' : s0 scr = true :: List.replicate tl.length true := by
          simpa [List.replicate_succ] using hsc
        let s1 := sbUpd s0 scr (List.replicate tl.length true)
        let s2 := sbUpd s1 pkt (tl ++ b)
        let s3 := sbUpd s2 v (c :: s2 v)
        have hih := ih s3 (by simp [*, s3, s2, s1]) (by simp [*, s3, s2, s1])
        have heq : sbUpd (sbUpd (sbUpd s3 scr [false]) pkt b) v (tl.reverse ++ s3 v) =
            sbUpd (sbUpd (sbUpd s0 scr [false]) pkt b) v ((c :: tl).reverse ++ s0 v) := by
          funext i
          by_cases hiv : i = v
          · rw [hiv]; simp [*, s3, s2, s1, List.append_assoc]
          · by_cases hip : i = pkt
            · rw [hip]; simp [*, s3, s2, s1]
            · by_cases hic : i = scr
              · rw [hic]; simp [*, s3, s2, s1]
              · simp [*, s3, s2, s1]
        rw [heq] at hih
        have hp' : s1 pkt = c :: (tl ++ b) := by simp [s1, h14, hp]
        cases c
        · exact sb_weaken (sb_loop_step (sb_ifPop_true hsc' (sb_ifPop_false hp'
            (sb_seq1 (sb_push v false s2) (sb_ret (1 : Fin 2) s3)))) hih) (by simp; omega)
        · exact sb_weaken (sb_loop_step (sb_ifPop_true hsc' (sb_ifPop_true hp'
            (sb_seq1 (sb_push v true s2) (sb_ret (1 : Fin 2) s3)))) hih) (by simp; omega)
  have e1 := hL1 a.length st (by simpa [pairProof, SATCertificate.unary, List.append_assoc] using hpkt)
  let s1 := sbUpd (sbUpd st pkt (a ++ b)) scr (false :: List.replicate a.length true ++ st scr)
  let s2 := sbUpd s1 scr (List.replicate a.length true)
  have hs1scr : s1 scr = false :: List.replicate a.length true := by simp [s1, hscr]
  have e2 := hL2 a s2 (by simp [s2]) (by simp [s2, s1, h14])
  let s3 := sbUpd (sbUpd (sbUpd s2 scr [false]) pkt b) v (a.reverse ++ s2 v)
  let s4 := sbUpd s3 scr []
  have hs3scr : s3 scr = false :: [] := by simp [s3, h34, h14]
  have e3 := sb_revInto h23.symm s4
  let s5 := sbUpd (sbUpd s4 v []) u ((s4 v).reverse ++ s4 u)
  have e4 := sb_revInto h14 s5
  let s6 := sbUpd (sbUpd s5 pkt []) scr ((s5 pkt).reverse ++ s5 scr)
  have e5 := sb_revInto h34.symm s6
  let s7 := sbUpd (sbUpd s6 scr []) v ((s6 scr).reverse ++ s6 v)
  have h4v_eq : s4 v = a.reverse := by simp [s4, s3, s2, s1, h34, h13, hv]
  have h4u_eq : s4 u = [] := by simp [s4, s3, s2, s1, h24, h23, h12, hu]
  have h4p_eq : s4 pkt = b := by simp [s4, s3, s2, s1, h14, h13]
  have h5p_eq : s5 pkt = b := by simp [s5, h12, h13, h4p_eq]
  have h5c_eq : s5 scr = [] := by simp [s5, s4, h24, h34]
  have h5u_eq : s5 u = a := by simp [s5, h4v_eq, h4u_eq]
  have h5v_eq : s5 v = [] := by simp [s5, h23]
  have h6c_eq : s6 scr = b.reverse := by simp [s6, h5p_eq, h5c_eq]
  have h6v_eq : s6 v = [] := by simp [s6, h34, h13, h5v_eq]
  have hs6_eq : s7 = sbUpd (sbUpd (sbUpd st pkt []) u a) v b := by
    funext i
    by_cases hiv : i = v
    · rw [hiv]; simp [s7, h6c_eq, h6v_eq]
    · by_cases hiu : i = u
      · rw [hiu]; simp [s7, s6, h23, h24, h12, h5u_eq]
      · by_cases hip : i = pkt
        · rw [hip]; simp [s7, s6, h13, h14, h12]
        · by_cases his : i = scr
          · rw [his]; simp [s7, h34, hscr, h14, h24]
          · simp [s7, s6, s5, s4, s3, s2, s1, hiv, hiu, hip, his]
  have h4v : (s4 v).length = a.length := by simp [h4v_eq]
  have h5p : (s5 pkt).length = b.length := by simp [h5p_eq]
  have h6s : (s6 scr).length = b.length := by simp [h6c_eq]
  have hlen : (pairProof a b).length = 2 * a.length + b.length + 1 := by
    simp [pairProof, SATCertificate.unary_length]; omega
  exact sb_weaken (by
    rw [← hs6_eq]
    exact sb_seq1 e1 (sb_ifPop_false hs1scr (sb_seq1 e2 (sb_ifPop_false hs3scr
      (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 (sb_ret (0 : Fin 2) s7)))))))) (by omega)

/-- Destructively compare `st a` and `st b` (`scr = []`):
exit `0` if `st a = st b`, exit `1` if `wordLexLt (st a) (st b)`, exit `2` otherwise,
preserving all registers other than `a`, `b`, `scr`. -/
def sbCmpWords (k : Nat) (a b scr : Fin k) : StackBlock k 3 :=
  let stopT := sbSeq1 (.push scr true) (sbRet 0)
  let loopBody :=
    sbIfPop a (sbIfPop b (sbRet 0) stopT stopT)
      (sbIfPop b stopT (sbRet 1) (sbSeq1 (.push scr false) (sbRet 0)))
      (sbIfPop b stopT stopT (sbRet 1))
  sbSeq1 (.loop loopBody) (sbIfPop scr (sbRet 0) (sbRet 1) (sbRet 2))

private def cmpFlag (u v : Word) : Word :=
  if u == v then [] else if wordLexLt u v then [false] else [true]

/-- `SB` specification for `sbCmpWords`: destructively compares `st a` and `st b` (`scr = []`). -/
theorem sb_cmpWords {k : Nat} {a b scr : Fin k}
    (h12 : a ≠ b) (h13 : a ≠ scr) (h23 : b ≠ scr)
    (st : SBState k) (hscr : st scr = []) :
    ∃ st', SB (sbCmpWords k a b scr) st
      (if st a == st b then 0 else if wordLexLt (st a) (st b) then 1 else 2)
      st' (4 * (st a).length + 7) ∧ ∀ r, r ≠ a → r ≠ b → r ≠ scr → st' r = st r := by
  let stopT : StackBlock k 2 := sbSeq1 (.push scr true) (sbRet 0)
  let loopBody : StackBlock k 2 :=
    sbIfPop a (sbIfPop b (sbRet 0) stopT stopT)
      (sbIfPop b stopT (sbRet 1) (sbSeq1 (.push scr false) (sbRet 0)))
      (sbIfPop b stopT stopT (sbRet 1))
  have hloop : ∀ (u v : Word) (s0 : SBState k), s0 a = u → s0 b = v → s0 scr = [] →
      ∃ s1, SB (.loop loopBody) s0 0 s1 (4 * u.length + 5) ∧
        s1 scr = cmpFlag u v ∧ ∀ r, r ≠ a → r ≠ b → r ≠ scr → s1 r = s0 r := by
    intro u; induction u with
    | nil =>
        intro v s0 ha hb hsc
        cases v with
        | nil => exact ⟨s0, sb_weaken (sb_loop_exit (sb_ifPop_empty ha (sb_ifPop_empty hb (sb_ret (0 : Fin 2) s0)))) (by omega),
            by simp [cmpFlag, hsc], fun _ _ _ _ => rfl⟩
        | cons c vs =>
            let s1 := sbUpd s0 b vs
            let s2 := sbUpd s1 scr (true :: s1 scr)
            have hs2c : s2 scr = cmpFlag [] (c :: vs) := by
              cases c <;> simp [s2, s1, h23, hsc, cmpFlag, wordLexLt]
            have hrest : ∀ r, r ≠ a → r ≠ b → r ≠ scr → s2 r = s0 r := fun r _ r2 r3 => by simp [s2, s1, r2, r3]
            cases c
            · exact ⟨s2, sb_weaken (sb_loop_exit (sb_ifPop_empty ha (sb_ifPop_false hb
                (sb_seq1 (sb_push scr true s1) (sb_ret (0 : Fin 2) s2))))) (by omega), hs2c, hrest⟩
            · exact ⟨s2, sb_weaken (sb_loop_exit (sb_ifPop_empty ha (sb_ifPop_true hb
                (sb_seq1 (sb_push scr true s1) (sb_ret (0 : Fin 2) s2))))) (by omega), hs2c, hrest⟩
    | cons x us ih =>
        intro v s0 ha hb hsc
        let s1 := sbUpd s0 a us
        have hb1 : s1 b = v := by simp [s1, h12, hb]
        have hsc1 : s1 scr = [] := by simp [s1, h13, hsc]
        cases v with
        | nil =>
            let s2 := sbUpd s1 scr (true :: s1 scr)
            have hs2c : s2 scr = cmpFlag (x :: us) [] := by
              cases x <;> simp [s2, hsc1, cmpFlag, wordLexLt]
            have hstep : SB loopBody s0 0 s2 4 := by
              have hbE := sb_seq1 (sb_push scr true s1) (sb_ret (0 : Fin 2) s2)
              cases x
              · exact sb_ifPop_false ha (sb_ifPop_empty hb1 hbE)
              · exact sb_ifPop_true ha (sb_ifPop_empty hb1 hbE)
            exact ⟨s2, sb_weaken (sb_loop_exit hstep) (by omega), hs2c,
              fun r r1 _ r3 => by simp [s2, s1, r1, r3]⟩
        | cons y vs =>
            let s2 := sbUpd s1 b vs
            have h2a : s2 a = us := by simp [s2, s1, h12]
            have h2b : s2 b = vs := by simp [s2]
            have h2c : s2 scr = [] := by simp [s2, h23, hsc1]
            cases x <;> cases y
            · obtain ⟨sf, hsf, hfc, hrest⟩ := ih vs s2 h2a h2b h2c
              have hc : cmpFlag (false :: us) (false :: vs) = cmpFlag us vs := by
                cases h : (us == vs) <;> cases hlt : wordLexLt us vs <;> simp [cmpFlag, wordLexLt, h, hlt]
              exact ⟨sf, sb_weaken (sb_loop_step (sb_ifPop_false ha (sb_ifPop_false hb1 (sb_ret (1 : Fin 2) s2))) hsf)
                (by simp; omega), hfc.trans hc.symm, fun r r1 r2 r3 => by rw [hrest r r1 r2 r3]; simp [s2, s1, r1, r2]⟩
            · let s3 := sbUpd s2 scr (false :: s2 scr)
              exact ⟨s3, sb_weaken (sb_loop_exit (sb_ifPop_false ha (sb_ifPop_true hb1
                (sb_seq1 (sb_push scr false s2) (sb_ret (0 : Fin 2) s3))))) (by omega),
                by simp [s3, h2c, cmpFlag, wordLexLt], fun r r1 r2 r3 => by simp [s3, s2, s1, r1, r2, r3]⟩
            · let s3 := sbUpd s2 scr (true :: s2 scr)
              exact ⟨s3, sb_weaken (sb_loop_exit (sb_ifPop_true ha (sb_ifPop_false hb1
                (sb_seq1 (sb_push scr true s2) (sb_ret (0 : Fin 2) s3))))) (by omega),
                by simp [s3, h2c, cmpFlag, wordLexLt], fun r r1 r2 r3 => by simp [s3, s2, s1, r1, r2, r3]⟩
            · obtain ⟨sf, hsf, hfc, hrest⟩ := ih vs s2 h2a h2b h2c
              have hc : cmpFlag (true :: us) (true :: vs) = cmpFlag us vs := by
                cases h : (us == vs) <;> cases hlt : wordLexLt us vs <;> simp [cmpFlag, wordLexLt, h, hlt]
              exact ⟨sf, sb_weaken (sb_loop_step (sb_ifPop_true ha (sb_ifPop_true hb1 (sb_ret (1 : Fin 2) s2))) hsf)
                (by simp; omega), hfc.trans hc.symm, fun r r1 r2 r3 => by rw [hrest r r1 r2 r3]; simp [s2, s1, r1, r2]⟩
  obtain ⟨s1, hs1, hsc1, hrest1⟩ := hloop (st a) (st b) st rfl rfl hscr
  by_cases hEq : (st a == st b) = true
  · refine ⟨s1, ?_, hrest1⟩
    simp only [hEq, ↓reduceIte]
    exact sb_weaken (sb_seq1 hs1 (sb_ifPop_empty (by rw [hsc1]; simp [cmpFlag, hEq]) (sb_ret (0 : Fin 3) s1))) (by omega)
  · have hEqF : (st a == st b) = false := Bool.eq_false_iff.mpr hEq
    by_cases hLt : wordLexLt (st a) (st b) = true
    · refine ⟨sbUpd s1 scr [], ?_, fun r r1 r2 r3 => by simp [r3, hrest1 r r1 r2 r3]⟩
      simp only [hEqF, hLt, ↓reduceIte, Bool.false_eq_true]
      exact sb_weaken (sb_seq1 hs1 (sb_ifPop_false (r := scr) (st := s1) (tl := [])
        (by rw [hsc1]; simp [cmpFlag, hEqF, hLt]) (sb_ret (1 : Fin 3) _))) (by omega)
    · have hLtF : wordLexLt (st a) (st b) = false := Bool.eq_false_iff.mpr hLt
      refine ⟨sbUpd s1 scr [], ?_, fun r r1 r2 r3 => by simp [r3, hrest1 r r1 r2 r3]⟩
      simp only [hEqF, hLtF, ↓reduceIte, Bool.false_eq_true]
      exact sb_weaken (sb_seq1 hs1 (sb_ifPop_true (r := scr) (st := s1) (tl := [])
        (by rw [hsc1]; simp [cmpFlag, hEqF, hLtF]) (sb_ret (2 : Fin 3) _))) (by omega)

/-- Multiply unary lengths: pops `rA`, prepends `|rA| * |rB|` copies of `true` onto `rOut` (`scr = []`). -/
def sbUnaryMul (k : Nat) (rA rB rOut scr : Fin k) : StackBlock k 1 :=
  .loop (sbIfPop rA (sbRet 0)
    (sbSeq1 (sbPushLenOnes k rB rOut scr) (sbRet 1))
    (sbSeq1 (sbPushLenOnes k rB rOut scr) (sbRet 1)))

/-- `SB` specification for `sbUnaryMul` (`scr = []`). -/
theorem sb_unaryMul {k : Nat} {rA rB rOut scr : Fin k}
    (h12 : rA ≠ rB) (h13 : rA ≠ rOut) (h14 : rA ≠ scr)
    (h23 : rB ≠ rOut) (h24 : rB ≠ scr) (h34 : rOut ≠ scr)
    (st : SBState k) (hscr : st scr = []) :
    SB (sbUnaryMul k rA rB rOut scr) st 0
      (sbUpd (sbUpd st rA []) rOut (List.replicate ((st rA).length * (st rB).length) true ++ st rOut))
      ((st rA).length * (7 * (st rB).length + 10) + 2) := by
  have hgen : ∀ (u : Word) (s0 : SBState k), s0 rA = u → s0 scr = [] →
      SB (sbUnaryMul k rA rB rOut scr) s0 0
        (sbUpd (sbUpd s0 rA []) rOut (List.replicate (u.length * (s0 rB).length) true ++ s0 rOut))
        (u.length * (7 * (s0 rB).length + 10) + 2) := by
    intro u; induction u with
    | nil =>
        intro s0 ha _
        have heq : sbUpd (sbUpd s0 rA []) rOut (List.replicate 0 true ++ s0 rOut) = s0 := by
          funext i; by_cases ho : i = rOut
          · rw [ho]; simp
          · by_cases ha' : i = rA
            · rw [ha']; simp [ha, h13]
            · simp [ho, ha']
        simp only [List.length_nil, Nat.zero_mul]; rw [heq]
        exact sb_loop_exit (sb_ifPop_empty ha (sb_ret (0 : Fin 2) s0))
    | cons b tl ih =>
        intro s0 ha hsc
        let s1 := sbUpd s0 rA tl
        have e1 := sb_pushLenOnes h23 h24 h34 s1 (by simp [s1, h14, hsc])
        let s2 := sbUpd s1 rOut (List.replicate (s1 rB).length true ++ s1 rOut)
        have hs1b : s1 rB = s0 rB := by simp [s1, h12.symm]
        have hs2b : s2 rB = s0 rB := by simp [s2, h23, hs1b]
        have hih := ih s2 (by simp [s2, s1, h13.symm]) (by simp [s2, s1, h34.symm, h14, hsc])
        have heq : sbUpd (sbUpd s2 rA []) rOut (List.replicate (tl.length * (s2 rB).length) true ++ s2 rOut) =
            sbUpd (sbUpd s0 rA []) rOut (List.replicate ((b :: tl).length * (s0 rB).length) true ++ s0 rOut) := by
          funext i; by_cases ho : i = rOut
          · rw [ho, hs2b]; simp only [sbUpd_self, s2, s1, sbUpd_ne _ h13.symm, hs1b]
            rw [List.length_cons, Nat.succ_mul, ← List.append_assoc, ← List.replicate_add,
              Nat.add_comm (tl.length * (s0 rB).length), List.replicate_add, List.append_assoc]
          · by_cases ha' : i = rA
            · rw [ha']; simp [s2, s1, h13]
            · simp [s2, s1, ho, ha']
        rw [heq, hs2b] at hih
        have hstep := sb_seq1 e1 (sb_ret (1 : Fin 2) s2)
        rw [hs1b] at hstep
        cases b
        · exact sb_weaken (sb_loop_step (sb_ifPop_false ha hstep) hih) (by simp only [List.length_cons, Nat.succ_mul]; omega)
        · exact sb_weaken (sb_loop_step (sb_ifPop_true ha hstep) hih) (by simp only [List.length_cons, Nat.succ_mul]; omega)
  exact hgen (st rA) st rfl hscr

/-- Prepend `c * |rN|` copies of `true` onto `rOut`, preserving `rN` (`scr = []`). -/
def sbUnaryScaleConst (k : Nat) (c : Nat) (rN rOut scr : Fin k) : StackBlock k 1 :=
  match c with
  | 0 => .nop
  | c + 1 => sbSeq1 (sbUnaryScaleConst k c rN rOut scr) (sbPushLenOnes k rN rOut scr)

/-- `SB` specification for `sbUnaryScaleConst` (`scr = []`). -/
theorem sb_unaryScaleConst {k : Nat} (c : Nat) {rN rOut scr : Fin k}
    (h12 : rN ≠ rOut) (h13 : rN ≠ scr) (h23 : rOut ≠ scr)
    (st : SBState k) (hscr : st scr = []) :
    SB (sbUnaryScaleConst k c rN rOut scr) st 0
      (sbUpd st rOut (List.replicate (c * (st rN).length) true ++ st rOut))
      (c * (7 * (st rN).length + 7) + 1) := by
  induction c with
  | zero => simpa [sbUnaryScaleConst, sbUpd_eq_self] using sb_nop st
  | succ c ih =>
      let s1 := sbUpd st rOut (List.replicate (c * (st rN).length) true ++ st rOut)
      have e2 := sb_pushLenOnes h12 h13 h23 s1 (by simp [s1, h23.symm, hscr])
      have hs1n : s1 rN = st rN := by simp [s1, h12]
      have heq : sbUpd s1 rOut (List.replicate (s1 rN).length true ++ s1 rOut) =
          sbUpd st rOut (List.replicate ((c + 1) * (st rN).length) true ++ st rOut) := by
        funext i; by_cases ho : i = rOut
        · rw [ho, hs1n]; simp only [sbUpd_self, s1]
          rw [Nat.succ_mul, Nat.add_comm (c * (st rN).length), List.replicate_add, List.append_assoc]
        · simp [s1, ho]
      have hcomb := sb_seq1 ih e2
      rw [heq, hs1n] at hcomb
      exact sb_weaken hcomb (by simp [Nat.succ_mul]; omega)

/-- Compute `|rN| ^ d` in unary on `rOut`, preserving `rN` (`rOut = scr1 = scr2 = []`, `1 ≤ |rN|`). -/
def sbUnaryPowConst (k : Nat) : Nat → Fin k → Fin k → Fin k → Fin k → StackBlock k 1
  | 0, _, rOut, _, _ => .push rOut true
  | d + 1, rN, rOut, scr1, scr2 =>
      sbSeq1 (sbUnaryPowConst k d rN rOut scr1 scr2)
        (sbSeq1 (sbRevInto k rOut scr1) (sbUnaryMul k scr1 rN rOut scr2))

/-- `SB` specification for `sbUnaryPowConst` (`rOut = scr1 = scr2 = []`, `1 ≤ |st rN|`). -/
theorem sb_unaryPowConst {k : Nat} (d : Nat) {rN rOut scr1 scr2 : Fin k}
    (h12 : rN ≠ rOut) (h13 : rN ≠ scr1) (h14 : rN ≠ scr2)
    (h23 : rOut ≠ scr1) (h24 : rOut ≠ scr2) (h34 : scr1 ≠ scr2)
    (st : SBState k) (hro : st rOut = []) (hs1 : st scr1 = []) (hs2 : st scr2 = [])
    (hm : 1 ≤ (st rN).length) :
    SB (sbUnaryPowConst k d rN rOut scr1 scr2) st 0
      (sbUpd st rOut (List.replicate ((st rN).length ^ d) true))
      ((d + 1) * ((st rN).length ^ d * (7 * (st rN).length + 14) + 5)) := by
  induction d with
  | zero =>
      have heq : sbUpd st rOut (true :: st rOut) = sbUpd st rOut (List.replicate ((st rN).length ^ 0) true) := by
        simp [hro]
      exact sb_weaken (by rw [← heq]; exact sb_push rOut true st) (by omega)
  | succ d ih =>
      let s1 := sbUpd st rOut (List.replicate ((st rN).length ^ d) true)
      have e2 := sb_revInto h23 s1
      let s2 := sbUpd (sbUpd s1 rOut []) scr1 ((s1 rOut).reverse ++ s1 scr1)
      have e3 := sb_unaryMul h13.symm h23.symm h34 h12 h14 h24 s2 (by simp [s2, s1, h34.symm, h24.symm, hs2])
      have hs2n : s2 rN = st rN := by simp [s2, s1, h12, h13]
      have hs2c : s2 scr1 = List.replicate ((st rN).length ^ d) true := by simp [s2, s1, h23.symm, hs1]
      have hs2o : s2 rOut = [] := by simp [s2, h23.symm]
      have hs1o : (s1 rOut).length = (st rN).length ^ d := by simp [s1]
      have heq : sbUpd (sbUpd s2 scr1 []) rOut
          (List.replicate ((s2 scr1).length * (s2 rN).length) true ++ s2 rOut) =
          sbUpd st rOut (List.replicate ((st rN).length ^ (d + 1)) true) := by
        funext i; by_cases ho : i = rOut
        · rw [ho, hs2c, hs2n, hs2o]; simp [Nat.pow_succ]
        · by_cases hc : i = scr1
          · rw [hc]; simp [h23.symm, hs1]
          · simp [s2, s1, ho, hc]
      have hcomb := sb_seq1 ih (sb_seq1 e2 e3)
      rw [heq, hs1o, hs2c, hs2n] at hcomb
      have hpow_le : (st rN).length ^ d ≤ (st rN).length ^ (d + 1) := by
        rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hm
      have hstep_le : (st rN).length ^ d * (7 * (st rN).length + 14) + 5 ≤
          (st rN).length ^ (d + 1) * (7 * (st rN).length + 14) + 5 :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hpow_le) 5
      have hmul_le := Nat.mul_le_mul_left (d + 1) hstep_le
      have hrem : 3 * (st rN).length ^ d + 2 + ((st rN).length ^ d * (7 * (st rN).length + 10) + 2) ≤
          (st rN).length ^ (d + 1) * (7 * (st rN).length + 14) + 5 := by
        have : 3 * (st rN).length ^ d + (st rN).length ^ d * (7 * (st rN).length + 10) =
            (st rN).length ^ d * (7 * (st rN).length + 13) := by ring
        have : (st rN).length ^ d * (7 * (st rN).length + 13) ≤ (st rN).length ^ d * (7 * (st rN).length + 14) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hsum_le : (d + 1) * ((st rN).length ^ d * (7 * (st rN).length + 14) + 5) +
          (3 * (st rN).length ^ d + 2 + ((st rN).length ^ d * (7 * (st rN).length + 10) + 2)) ≤
          (d + 1 + 1) * ((st rN).length ^ (d + 1) * (7 * (st rN).length + 14) + 5) := by
        rw [Nat.succ_mul (d + 1)]; exact Nat.add_le_add hmul_le hrem
      simp only [List.length_replicate] at hcomb
      exact sb_weaken hcomb hsum_le

private def sbMatchNat (k m : Nat) : Nat → Nat → Fin (k + 7) →
    (Nat → StackBlock (k + 7) m) → StackBlock (k + 7) m → StackBlock (k + 7) m
  | 0, _, _, _, fb => fb
  | n + 1, off, r, f, fb => sbIfPop r (f off) fb (sbMatchNat k m n (off + 1) r f fb)

private theorem sb_matchNat {k m : Nat} {n off q : Nat} {r : Fin (k + 7)}
    {f : Nat → StackBlock (k + 7) m} {fb : StackBlock (k + 7) m}
    {st st' : SBState (k + 7)} {ret : Fin m} {bd : Nat}
    (hq : q < n) (hr : st r = List.replicate q true)
    (hf : SB (f (off + q)) (sbUpd st r []) ret st' bd) :
    SB (sbMatchNat k m n off r f fb) st ret st' (q + 1 + bd) := by
  induction n generalizing off q st with
  | zero => omega
  | succ n ih =>
      cases q with
      | zero =>
          have h0 : st r = [] := hr
          have hf0 : SB (f off) st ret st' bd := by
            have h1 := hf
            rw [← h0, sbUpd_eq_self] at h1
            simpa only [Nat.add_zero] using h1
          exact sb_weaken (sb_ifPop_empty h0 hf0) (by omega)
      | succ q' =>
          have hr' : st r = true :: List.replicate q' true := by simpa [List.replicate_succ] using hr
          have hf' : SB (f ((off + 1) + q')) (sbUpd (sbUpd st r (List.replicate q' true)) r []) ret st' bd := by
            rw [show off + (q' + 1) = (off + 1) + q' by omega] at hf
            simpa [sbUpd_override] using hf
          exact sb_weaken (sb_ifPop_true hr' (ih (by omega) (by simp) hf')) (by omega)

private def encSym : Symbol → Word
  | none => [false, false]
  | some false => [true, false]
  | some true => [true, true]

private def encSyms : List Symbol → Word
  | [] => []
  | s :: ss => encSym s ++ encSyms ss

private def encOptBool : Option Bool → Word
  | none => []
  | some false => [true, false]
  | some true => [true, true]

private def sbPopSym {k m : Nat} (r : Fin (k + 7)) (Bnone Bfalse Btrue : StackBlock (k + 7) m) :
    StackBlock (k + 7) m :=
  sbIfPop r Bnone (sbIfPop r Bnone Bnone Bnone) (sbIfPop r Bnone Bfalse Btrue)

private theorem sb_popSym_cons {k m : Nat} {r : Fin (k + 7)}
    {Bnone Bfalse Btrue : StackBlock (k + 7) m} (s : Symbol) (ss : List Symbol)
    {st st' : SBState (k + 7)} {ret : Fin m} {bd : Nat}
    (h : SB (match s with | none => Bnone | some false => Bfalse | some true => Btrue)
      (sbUpd st r (encSyms ss)) ret st' bd)
    (hs : st r = encSym s ++ encSyms ss) :
    SB (sbPopSym r Bnone Bfalse Btrue) st ret st' (2 + bd) := by
  cases s with
  | none =>
      have h1 : sbUpd st r (false :: encSyms ss) r = false :: encSyms ss := by simp
      exact sb_weaken (sb_ifPop_false hs (sb_ifPop_false h1 (by simpa [sbUpd_override] using h))) (by omega)
  | some b =>
      cases b
      · have h1 : sbUpd st r (false :: encSyms ss) r = false :: encSyms ss := by simp
        exact sb_weaken (sb_ifPop_true hs (sb_ifPop_false h1 (by simpa [sbUpd_override] using h))) (by omega)
      · have h1 : sbUpd st r (true :: encSyms ss) r = true :: encSyms ss := by simp
        exact sb_weaken (sb_ifPop_true hs (sb_ifPop_true h1 (by simpa [sbUpd_override] using h))) (by omega)

private theorem sb_popSym_nil {k m : Nat} {r : Fin (k + 7)}
    {Bnone Bfalse Btrue : StackBlock (k + 7) m}
    {st st' : SBState (k + 7)} {ret : Fin m} {bd : Nat}
    (hr : st r = []) (h : SB Bnone st ret st' bd) :
    SB (sbPopSym r Bnone Bfalse Btrue) st ret st' (2 + bd) :=
  sb_weaken (sb_ifPop_empty hr h) (by omega)

private theorem sb_popSym_tail {k m : Nat} {r : Fin (k + 7)}
    {Bnone Bfalse Btrue : StackBlock (k + 7) m} (l : List Symbol)
    {st st' : SBState (k + 7)} {ret : Fin m} {bd : Nat}
    (hr : st r = encSyms l)
    (h : SB (match l.head?.getD none with | none => Bnone | some false => Bfalse | some true => Btrue)
      (sbUpd st r (encSyms l.tail)) ret st' bd) :
    SB (sbPopSym r Bnone Bfalse Btrue) st ret st' (2 + bd) := by
  cases l with
  | nil =>
      have h0 : st r = [] := hr
      have h1 : SB Bnone (sbUpd st r []) ret st' bd := h
      rw [← h0, sbUpd_eq_self] at h1
      exact sb_popSym_nil h0 h1
  | cons s ss =>
      cases s with
      | none => exact sb_popSym_cons none ss (by simpa using h) (by simpa [encSyms] using hr)
      | some b =>
          cases b
          · exact sb_popSym_cons (some false) ss (by simpa using h) (by simpa [encSyms] using hr)
          · exact sb_popSym_cons (some true) ss (by simpa using h) (by simpa [encSyms] using hr)

/-- Inequality helper for distinct `Fin n` register literals `⟨a, _⟩ ≠ ⟨b, _⟩`. -/
theorem mkFin_ne {n a b : Nat} {ha : a < n} {hb : b < n} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := Fin.ne_of_val_ne h

private def sbActOp (k op : Nat) (s : Symbol) : StackBlock (k + 7) 1 :=
  let rL : Fin (k + 7) := ⟨3, by omega⟩
  let rM : Fin (k + 7) := ⟨4, by omega⟩
  let rR : Fin (k + 7) := ⟨5, by omega⟩
  let readM (src : Fin (k + 7)) := sbPopSym src (sbPushWord (k + 7) rM (encSym none))
    (sbPushWord (k + 7) rM (encSym (some false))) (sbPushWord (k + 7) rM (encSym (some true)))
  if op = 1 then sbSeq1 (sbPushWord (k + 7) rR (encSym s)) (readM rL)
  else if op = 2 then sbSeq1 (sbPushWord (k + 7) rL (encSym s)) (readM rR)
  else if op = 3 then sbPushWord (k + 7) rM (encSym none)
  else if op = 4 then sbPushWord (k + 7) rM (encSym (some false))
  else sbPushWord (k + 7) rM (encSym (some true))

private theorem sb_actOp {k op : Nat} (hop1 : 1 ≤ op) (hop5 : op ≤ 5) (m : Symbol)
    (l r : List Symbol) (sa : SBState (k + 7))
    (hl : sa ⟨3, by omega⟩ = encSyms l) (hm : sa ⟨4, by omega⟩ = []) (hr : sa ⟨5, by omega⟩ = encSyms r) :
    let t' := (action op (l, m, r)).getD (l, m, r)
    SB (sbActOp k op m) sa 0
      (sbUpd (sbUpd (sbUpd sa ⟨3, by omega⟩ (encSyms t'.1)) ⟨4, by omega⟩ (encSym t'.2.1))
        ⟨5, by omega⟩ (encSyms t'.2.2)) 9 := by
  let rL : Fin (k + 7) := ⟨3, by omega⟩
  let rM : Fin (k + 7) := ⟨4, by omega⟩
  let rR : Fin (k + 7) := ⟨5, by omega⟩
  have n34 : rL ≠ rM := mkFin_ne (by decide)
  have n35 : rL ≠ rR := mkFin_ne (by decide)
  have n45 : rM ≠ rR := mkFin_ne (by decide)
  change sa rL = encSyms l at hl
  change sa rM = [] at hm
  change sa rR = encSyms r at hr
  rcases (show op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · simp only [sbActOp, ↓reduceIte, action, left, Option.getD_some]
    have e1 := sb_pushWord rR (encSym m) sa
    let s1 := sbUpd sa rR (encSym m ++ sa rR)
    have hpop : SB (sbPopSym rL (sbPushWord (k + 7) rM (encSym none))
        (sbPushWord (k + 7) rM (encSym (some false))) (sbPushWord (k + 7) rM (encSym (some true)))) s1 0
        (sbUpd (sbUpd s1 rL (encSyms l.tail)) rM (encSym (l.head?.getD none) ++ s1 rM)) 5 := by
      refine sb_popSym_tail (r := rL) (st := s1) (bd := 3) l (by simp only [s1, sbUpd_ne _ n35, hl]) ?_
      cases hhd : l.head?.getD none with
      | none =>
          have hp := sb_pushWord rM (encSym none) (sbUpd s1 rL (encSyms l.tail))
          rw [sbUpd_ne _ n34.symm] at hp
          exact sb_weaken hp (by decide)
      | some b =>
          cases b
          · have hp := sb_pushWord rM (encSym (some false)) (sbUpd s1 rL (encSyms l.tail))
            rw [sbUpd_ne _ n34.symm] at hp
            exact sb_weaken hp (by decide)
          · have hp := sb_pushWord rM (encSym (some true)) (sbUpd s1 rL (encSyms l.tail))
            rw [sbUpd_ne _ n34.symm] at hp
            exact sb_weaken hp (by decide)
    have heq : sbUpd (sbUpd s1 rL (encSyms l.tail)) rM (encSym (l.head?.getD none) ++ s1 rM) =
        sbUpd (sbUpd (sbUpd sa rL (encSyms l.tail)) rM (encSym (l.head?.getD none))) rR (encSyms (m :: r)) := by
      funext i; by_cases i3 : i = rL
      · rw [i3]; simp [s1, n34, n35]
      · by_cases i4 : i = rM
        · rw [i4]; simp [s1, n45, hm]
        · by_cases i5 : i = rR
          · rw [i5]; simp [s1, n35.symm, n45.symm, hr, encSyms]
          · simp [s1, i3, i4, i5]
    have hml : (encSym m).length ≤ 2 := by
      cases m with | none => decide | some b => cases b <;> decide
    rw [heq] at hpop
    exact sb_weaken (sb_seq1 e1 hpop) (by omega)
  · simp only [sbActOp, ↓reduceIte, OfNat.ofNat_ne_one, action, right, Option.getD_some]
    have e1 := sb_pushWord rL (encSym m) sa
    let s1 := sbUpd sa rL (encSym m ++ sa rL)
    have hpop : SB (sbPopSym rR (sbPushWord (k + 7) rM (encSym none))
        (sbPushWord (k + 7) rM (encSym (some false))) (sbPushWord (k + 7) rM (encSym (some true)))) s1 0
        (sbUpd (sbUpd s1 rR (encSyms r.tail)) rM (encSym (r.head?.getD none) ++ s1 rM)) 5 := by
      refine sb_popSym_tail (r := rR) (st := s1) (bd := 3) r (by simp only [s1, sbUpd_ne _ n35.symm, hr]) ?_
      cases hhd : r.head?.getD none with
      | none =>
          have hp := sb_pushWord rM (encSym none) (sbUpd s1 rR (encSyms r.tail))
          rw [sbUpd_ne _ n45] at hp
          exact sb_weaken hp (by decide)
      | some b =>
          cases b
          · have hp := sb_pushWord rM (encSym (some false)) (sbUpd s1 rR (encSyms r.tail))
            rw [sbUpd_ne _ n45] at hp
            exact sb_weaken hp (by decide)
          · have hp := sb_pushWord rM (encSym (some true)) (sbUpd s1 rR (encSyms r.tail))
            rw [sbUpd_ne _ n45] at hp
            exact sb_weaken hp (by decide)
    have heq : sbUpd (sbUpd s1 rR (encSyms r.tail)) rM (encSym (r.head?.getD none) ++ s1 rM) =
        sbUpd (sbUpd (sbUpd sa rL (encSyms (m :: l))) rM (encSym (r.head?.getD none))) rR (encSyms r.tail) := by
      funext i; by_cases i3 : i = rL
      · rw [i3]; simp [s1, n34, n35, hl, encSyms]
      · by_cases i4 : i = rM
        · rw [i4]; simp [s1, n34.symm, n45.symm, hm]
        · by_cases i5 : i = rR
          · rw [i5]; simp [s1, n45.symm]
          · simp [s1, i3, i4, i5]
    have hml : (encSym m).length ≤ 2 := by
      cases m with | none => decide | some b => cases b <;> decide
    rw [heq] at hpop
    exact sb_weaken (sb_seq1 e1 hpop) (by omega)
  · dsimp only [sbActOp, action, write]
    simp only [show (3 : Nat) ≠ 1 by decide, show (3 : Nat) ≠ 2 by decide, ↓reduceIte, Option.getD_some]
    change SB (sbPushWord (k + 7) rM (encSym none)) sa 0
      (sbUpd (sbUpd (sbUpd sa rL (encSyms l)) rM (encSym none)) rR (encSyms r)) 9
    rw [← hl, sbUpd_eq_self, ← hr, ← sbUpd_ne sa n45.symm (encSym none), sbUpd_eq_self]
    simpa [hm] using sb_weaken (sb_pushWord rM (encSym none) sa) (by decide : 3 ≤ 9)
  · dsimp only [sbActOp, action, write]
    simp only [show (4 : Nat) ≠ 1 by decide, show (4 : Nat) ≠ 2 by decide, show (4 : Nat) ≠ 3 by decide,
      ↓reduceIte, Option.getD_some]
    change SB (sbPushWord (k + 7) rM (encSym (some false))) sa 0
      (sbUpd (sbUpd (sbUpd sa rL (encSyms l)) rM (encSym (some false))) rR (encSyms r)) 9
    rw [← hl, sbUpd_eq_self, ← hr, ← sbUpd_ne sa n45.symm (encSym (some false)), sbUpd_eq_self]
    simpa [hm] using sb_weaken (sb_pushWord rM (encSym (some false)) sa) (by decide : 3 ≤ 9)
  · dsimp only [sbActOp, action, write]
    simp only [show (5 : Nat) ≠ 1 by decide, show (5 : Nat) ≠ 2 by decide, show (5 : Nat) ≠ 3 by decide,
      show (5 : Nat) ≠ 4 by decide, ↓reduceIte, Option.getD_some]
    change SB (sbPushWord (k + 7) rM (encSym (some true))) sa 0
      (sbUpd (sbUpd (sbUpd sa rL (encSyms l)) rM (encSym (some true))) rR (encSyms r)) 9
    rw [← hl, sbUpd_eq_self, ← hr, ← sbUpd_ne sa n45.symm (encSym (some true)), sbUpd_eq_self]
    simpa [hm] using sb_weaken (sb_pushWord rM (encSym (some true)) sa) (by decide : 3 ≤ 9)

/-- Simulate `p : BinaryMachine.Program` for `fuel` steps (`st ⟨0, _⟩ = x`, `st ⟨1, _⟩ = 1^fuel`,
registers `2..6 = []`), returning exit `0` (`some true`), `1` (`some false`), or `2` (`none`)
while preserving registers `7..k+6`. -/
def sbSimBM (p : Program) (k : Nat) : StackBlock (k + 7) 3 :=
  match p with
  | [] => sbRet 2
  | _ :: _ =>
      let rX : Fin (k + 7) := ⟨0, by omega⟩
      let rFuel : Fin (k + 7) := ⟨1, by omega⟩
      let rQ : Fin (k + 7) := ⟨2, by omega⟩
      let rM : Fin (k + 7) := ⟨4, by omega⟩
      let rR : Fin (k + 7) := ⟨5, by omega⟩
      let rScr : Fin (k + 7) := ⟨6, by omega⟩
      let initR := sbSeq1 (sbRevInto (k + 7) rX rScr)
        (.loop (sbIfPop rScr (sbRet 0)
          (sbSeq1 (sbPushWord (k + 7) rR [true, false]) (sbRet 1))
          (sbSeq1 (sbPushWord (k + 7) rR [true, true]) (sbRet 1))))
      let init := sbIfPop rX (sbPushWord (k + 7) rM [false, false])
        (sbSeq1 (sbPushWord (k + 7) rM [true, false]) initR)
        (sbSeq1 (sbPushWord (k + 7) rM [true, true]) initR)
      let haltSym (q : Nat) (s : Symbol) : StackBlock (k + 7) 2 :=
        match bmLookup p q s with
        | some ins => if ins.2 = 0 then sbSeq1 (sbPushWord (k + 7) rScr (encOptBool s)) (sbRet 0) else sbRet 0
        | none => sbRet 0
      let haltBlock := sbMatchNat k 2 p.length 0 rQ
        (fun q => sbPopSym rM (haltSym q none) (haltSym q (some false)) (haltSym q (some true))) (sbRet 0)
      let stepSym (q : Nat) (s : Symbol) : StackBlock (k + 7) 2 :=
        match bmLookup p q s with
        | some (q', op) =>
            if q' < p.length ∧ 1 ≤ op ∧ op ≤ 5 then
              sbSeq1 (sbActOp k op s) (sbSeq1 (sbPushWord (k + 7) rQ (List.replicate q' true)) (sbRet 1))
            else haltSym q s
        | none => sbRet 0
      let stepBlock := sbMatchNat k 2 p.length 0 rQ
        (fun q => sbPopSym rM (stepSym q none) (stepSym q (some false)) (stepSym q (some true))) (sbRet 0)
      sbSeq1 init
        (sbSeq1 (.loop (sbIfPop rFuel haltBlock stepBlock stepBlock))
          (sbIfPop rScr (sbRet 2) (sbRet 2)
            (sbIfPop rScr (sbRet 2) (sbRet 1) (sbRet 0))))

private theorem encSyms_append (a b : List Symbol) : encSyms (a ++ b) = encSyms a ++ encSyms b := by
  induction a with | nil => rfl | cons s ss ih => simp [encSyms, ih, List.append_assoc]

/-- `SB` simulation theorem for `sbSimBM p k`: simulates `bmEvaluate p x fuel` in
`8 * |x| + (fuel + 1) * (2 * |p| + 18) + 20` stack steps, preserving registers `7..k+6`. -/
theorem sb_simBM (p : Program) (k fuel : Nat) (x : Word) (st : SBState (k + 7))
    (hx : st ⟨0, by omega⟩ = x) (hf : st ⟨1, by omega⟩ = List.replicate fuel true)
    (h2 : st ⟨2, by omega⟩ = []) (h3 : st ⟨3, by omega⟩ = [])
    (h4 : st ⟨4, by omega⟩ = []) (h5 : st ⟨5, by omega⟩ = []) (h6 : st ⟨6, by omega⟩ = []) :
    ∃ st', SB (sbSimBM p k) st
      (match bmEvaluate p x fuel with | some true => 0 | some false => 1 | none => 2)
      st' (8 * x.length + (fuel + 1) * (2 * p.length + 18) + 20) ∧
      ∀ r : Fin (k + 7), 7 ≤ r.val → st' r = st r := by
  cases p with
  | nil =>
      have hstep0 : ∀ c, bmStep [] c = none := fun c => by simp [bmStep, bmLookup]
      have hrun0 : ∀ f c, (bmBoundedRun [] f c).1 = c := by
        intro f; induction f with | zero => intro c; rfl | succ f ih =>
          intro c; change (bmTick [] (bmBoundedRun [] f c)).1 = c; rw [bmTick, ih, hstep0, ih]
      have heval : bmEvaluate [] x fuel = none := by
        simp [bmEvaluate, bmHaltOutput, bmLookup, hrun0]
      rw [heval]
      exact ⟨st, sb_weaken (sb_ret (2 : Fin 3) st) (by omega), fun _ _ => rfl⟩
  | cons row0 rows =>
      let p : Program := row0 :: rows
      have hp_pos : 0 < p.length := by simp [p]
      let rX : Fin (k + 7) := ⟨0, by omega⟩
      let rFuel : Fin (k + 7) := ⟨1, by omega⟩
      let rQ : Fin (k + 7) := ⟨2, by omega⟩
      let rL : Fin (k + 7) := ⟨3, by omega⟩
      let rM : Fin (k + 7) := ⟨4, by omega⟩
      let rR : Fin (k + 7) := ⟨5, by omega⟩
      let rScr : Fin (k + 7) := ⟨6, by omega⟩
      have n01 : rX ≠ rFuel := mkFin_ne (by decide)
      have n02 : rX ≠ rQ := mkFin_ne (by decide)
      have n03 : rX ≠ rL := mkFin_ne (by decide)
      have n04 : rX ≠ rM := mkFin_ne (by decide)
      have n05 : rX ≠ rR := mkFin_ne (by decide)
      have n06 : rX ≠ rScr := mkFin_ne (by decide)
      have n12 : rFuel ≠ rQ := mkFin_ne (by decide)
      have n13 : rFuel ≠ rL := mkFin_ne (by decide)
      have n14 : rFuel ≠ rM := mkFin_ne (by decide)
      have n15 : rFuel ≠ rR := mkFin_ne (by decide)
      have n16 : rFuel ≠ rScr := mkFin_ne (by decide)
      have n23 : rQ ≠ rL := mkFin_ne (by decide)
      have n24 : rQ ≠ rM := mkFin_ne (by decide)
      have n25 : rQ ≠ rR := mkFin_ne (by decide)
      have n26 : rQ ≠ rScr := mkFin_ne (by decide)
      have n34 : rL ≠ rM := mkFin_ne (by decide)
      have n35 : rL ≠ rR := mkFin_ne (by decide)
      have n36 : rL ≠ rScr := mkFin_ne (by decide)
      have n45 : rM ≠ rR := mkFin_ne (by decide)
      have n46 : rM ≠ rScr := mkFin_ne (by decide)
      have n56 : rR ≠ rScr := mkFin_ne (by decide)
      change st rX = x at hx
      change st rFuel = List.replicate fuel true at hf
      change st rQ = [] at h2
      change st rL = [] at h3
      change st rM = [] at h4
      change st rR = [] at h5
      change st rScr = [] at h6
      let initR := sbSeq1 (sbRevInto (k + 7) rX rScr)
        (.loop (sbIfPop rScr (sbRet 0)
          (sbSeq1 (sbPushWord (k + 7) rR [true, false]) (sbRet 1))
          (sbSeq1 (sbPushWord (k + 7) rR [true, true]) (sbRet 1))))
      have eInit : ∃ sI, SB (sbIfPop rX (sbPushWord (k + 7) rM [false, false])
          (sbSeq1 (sbPushWord (k + 7) rM [true, false]) initR)
          (sbSeq1 (sbPushWord (k + 7) rM [true, true]) initR)) st 0 sI (8 * x.length + 10) ∧
          sI rFuel = List.replicate fuel true ∧ sI rQ = [] ∧
          sI rL = encSyms (initial x).2.1 ∧ sI rM = encSym (initial x).2.2.1 ∧
          sI rR = encSyms (initial x).2.2.2 ∧ sI rScr = [] ∧
          ∀ r : Fin (k + 7), 7 ≤ r.val → sI r = st r := by
        have hinitR : ∀ (w : Word) (s0 : SBState (k + 7)), s0 rX = w → s0 rScr = [] → s0 rR = [] →
            SB initR s0 0 (sbUpd (sbUpd s0 rX []) rR (encSyms (w.map some))) (8 * w.length + 5) := by
          intro w s0 hw hsc hr0
          have e1 := sb_revInto n06 s0
          let s1 := sbUpd (sbUpd s0 rX []) rScr (s0 rX).reverse
          have hs1c : s1 rScr = w.reverse := by simp [s1, hw]
          have hloop : ∀ (u : Word) (sa : SBState (k + 7)), sa rScr = u →
              SB (.loop (sbIfPop rScr (sbRet 0) (sbSeq1 (sbPushWord (k + 7) rR [true, false]) (sbRet 1))
                (sbSeq1 (sbPushWord (k + 7) rR [true, true]) (sbRet 1))))
                sa 0 (sbUpd (sbUpd sa rScr []) rR (encSyms (u.reverse.map some) ++ sa rR)) (5 * u.length + 2) := by
            intro u; induction u with
            | nil =>
                intro sa hu
                have heq : sbUpd (sbUpd sa rScr []) rR (encSyms (([] : Word).reverse.map some) ++ sa rR) = sa := by
                  funext i; by_cases hr : i = rR
                  · rw [hr]; simp [encSyms]
                  · by_cases hc : i = rScr <;> simp [hr, hc, hu, n56.symm]
                rw [heq]; exact sb_loop_exit (sb_ifPop_empty hu (sb_ret (0 : Fin 2) sa))
            | cons b tl ih =>
                intro sa hu
                let sa1 := sbUpd sa rScr tl
                let sa2 := sbUpd sa1 rR (encSym (some b) ++ sa1 rR)
                have hih := ih sa2 (by simp [sa2, sa1, n56])
                have heq : sbUpd (sbUpd sa2 rScr []) rR (encSyms (tl.reverse.map some) ++ sa2 rR) =
                    sbUpd (sbUpd sa rScr []) rR (encSyms ((b :: tl).reverse.map some) ++ sa rR) := by
                  funext i; by_cases hr : i = rR
                  · rw [hr]; simp [sa2, sa1, n56, List.reverse_cons, List.map_append, encSyms_append, encSyms, List.append_assoc]
                  · by_cases hc : i = rScr <;> simp [sa2, sa1, hr, hc, n56.symm]
                rw [heq] at hih
                have hp := sb_pushWord rR (encSym (some b)) sa1
                cases b
                · exact sb_weaken (sb_loop_step (sb_ifPop_false hu (sb_seq1 hp (sb_ret (1 : Fin 2) sa2))) hih)
                    (by simp [encSym]; omega)
                · exact sb_weaken (sb_loop_step (sb_ifPop_true hu (sb_seq1 hp (sb_ret (1 : Fin 2) sa2))) hih)
                    (by simp [encSym]; omega)
          have e2 := hloop w.reverse s1 hs1c
          have heq : sbUpd (sbUpd s1 rScr []) rR (encSyms (w.reverse.reverse.map some) ++ s1 rR) =
              sbUpd (sbUpd s0 rX []) rR (encSyms (w.map some)) := by
            funext i; by_cases hr : i = rR
            · rw [hr]; simp [s1, n05, n56, hr0]
            · by_cases hc : i = rScr
              · rw [hc]; simp [n06.symm, hsc, n56.symm]
              · by_cases hx' : i = rX <;> simp [s1, hr, hc, hx', n05, n06]
          have hcomb := sb_seq1 (by simpa [hsc] using e1) e2
          rw [heq] at hcomb
          exact sb_weaken hcomb (by simp [hw]; omega)
        cases x with
        | nil =>
            exact ⟨sbUpd st rM (encSym none),
              sb_weaken (sb_ifPop_empty hx (by simpa [h4, encSym] using sb_pushWord rM [false, false] st))
                (by decide),
              by simp [n14, hf], by simp [n24, h2], by simp [initial, encSyms, n34, h3], by simp [initial],
              by simp [initial, encSyms, n45, h5], by simp [n46, h6],
              fun r hr => by rw [sbUpd_ne _ (fun h => by simp [rM, h] at hr)]⟩
        | cons b tl =>
            let s1 := sbUpd st rX tl
            let s2 := sbUpd s1 rM (encSym (some b))
            have htl := hinitR tl s2 (by simp [s2, s1, n04]) (by simp [s2, s1, n06, n46, h6]) (by simp [s2, s1, n05, n45, h5])
            have hpush := sb_pushWord rM [true, b] s1
            have hs1m : [true, b] ++ s1 rM = encSym (some b) := by cases b <;> simp [s1, n04.symm, h4, encSym]
            rw [hs1m] at hpush
            refine ⟨sbUpd (sbUpd s2 rX []) rR (encSyms (tl.map some)), ?_,
              by dsimp only [s2, s1]; rw [sbUpd_ne _ n15, sbUpd_ne _ n01.symm, sbUpd_ne _ n14, sbUpd_ne _ n01.symm, hf],
              by dsimp only [s2, s1]; rw [sbUpd_ne _ n25, sbUpd_ne _ n02.symm, sbUpd_ne _ n24, sbUpd_ne _ n02.symm, h2],
              by dsimp only [s2, s1]; rw [sbUpd_ne _ n35, sbUpd_ne _ n03.symm, sbUpd_ne _ n34, sbUpd_ne _ n03.symm, h3]; rfl,
              by dsimp only [s2, s1]; rw [sbUpd_ne _ n45, sbUpd_ne _ n04.symm]; simp [initial],
              by simp [initial],
              by dsimp only [s2, s1]; rw [sbUpd_ne _ n56.symm, sbUpd_ne _ n06.symm, sbUpd_ne _ n46.symm, sbUpd_ne _ n06.symm, h6],
              fun r hr => by
                dsimp only [s2, s1]
                rw [sbUpd_ne _ (fun h => by simp [rR, h] at hr), sbUpd_ne _ (fun h => by simp [rX, h] at hr),
                  sbUpd_ne _ (fun h => by simp [rM, h] at hr), sbUpd_ne _ (fun h => by simp [rX, h] at hr)]⟩
            cases b
            · exact sb_weaken (sb_ifPop_false hx (sb_seq1 hpush htl)) (by simp; omega)
            · exact sb_weaken (sb_ifPop_true hx (sb_seq1 hpush htl)) (by simp; omega)
      obtain ⟨sI, hsI, hIF, hIQ, hIL, hIM, hIR, hIS, hIrest⟩ := eInit
      let haltSym (q : Nat) (s : Symbol) : StackBlock (k + 7) 2 :=
        match bmLookup p q s with
        | some ins => if ins.2 = 0 then sbSeq1 (sbPushWord (k + 7) rScr (encOptBool s)) (sbRet 0) else sbRet 0
        | none => sbRet 0
      let haltBlock := sbMatchNat k 2 p.length 0 rQ
        (fun q => sbPopSym rM (haltSym q none) (haltSym q (some false)) (haltSym q (some true))) (sbRet 0)
      let stepSym (q : Nat) (s : Symbol) : StackBlock (k + 7) 2 :=
        match bmLookup p q s with
        | some (q', op) =>
            if q' < p.length ∧ 1 ≤ op ∧ op ≤ 5 then
              sbSeq1 (sbActOp k op s) (sbSeq1 (sbPushWord (k + 7) rQ (List.replicate q' true)) (sbRet 1))
            else haltSym q s
        | none => sbRet 0
      let stepBlock := sbMatchNat k 2 p.length 0 rQ
        (fun q => sbPopSym rM (stepSym q none) (stepSym q (some false)) (stepSym q (some true))) (sbRet 0)
      have hHaltSym : ∀ (q : Nat) (l : List Symbol) (m : Symbol) (r : List Symbol) (sa : SBState (k + 7)),
          sa rQ = [] → sa rM = [] → sa rScr = [] →
          ∃ sf, SB (haltSym q m) sa 0 sf 5 ∧
            sf rScr = encOptBool (bmHaltOutput p (q, l, m, r)) ∧
            ∀ r' : Fin (k + 7), 7 ≤ r'.val → sf r' = sa r' := by
        intro q l m r sa _ _ hsc
        dsimp only [haltSym, bmHaltOutput]
        cases bmLookup p q m with
        | none => exact ⟨sa, sb_weaken (sb_ret 0 sa) (by decide), hsc, fun _ _ => rfl⟩
        | some ins =>
            by_cases hop0 : ins.2 = 0
            · simp only [hop0, ↓reduceIte]
              refine ⟨sbUpd sa rScr (encOptBool m ++ sa rScr),
                sb_weaken (sb_seq1 (sb_pushWord rScr (encOptBool m) sa) (sb_ret (0 : Fin 2) _)) (by
                  cases m with | none => decide | some b => cases b <;> decide),
                by simp only [sbUpd_self, hsc, List.append_nil, hop0, Option.bind_some, ↓reduceIte],
                fun r' hr' => by rw [sbUpd_ne _ (fun h => by simp [rScr, h] at hr')]⟩
            · simp only [hop0, ↓reduceIte]
              exact ⟨sa, sb_weaken (sb_ret 0 sa) (by decide), by simpa [hop0, encOptBool] using hsc, fun _ _ => rfl⟩
      have hRun : ∀ (f : Nat) (c : Config) (sa : SBState (k + 7)),
          c.1 < p.length → sa rFuel = List.replicate f true → sa rQ = List.replicate c.1 true →
          sa rL = encSyms c.2.1 → sa rM = encSym c.2.2.1 → sa rR = encSyms c.2.2.2 → sa rScr = [] →
          ∃ sf, SB (.loop (sbIfPop rFuel haltBlock stepBlock stepBlock)) sa 0 sf ((f + 1) * (2 * p.length + 18)) ∧
            sf rScr = encOptBool (bmHaltOutput p (bmBoundedRun p f c).1) ∧
            ∀ r' : Fin (k + 7), 7 ≤ r'.val → sf r' = sa r' := by
        intro f; induction f with
        | zero =>
            intro c sa hcp hsf hsq hsl hsm hsr hsc
            rcases c with ⟨q, l, m, r⟩
            obtain ⟨sf, hbt, hsfc, hsfrest⟩ := hHaltSym q l m r (sbUpd (sbUpd sa rQ []) rM [])
              (by simp [n24]) (by simp) (by simp [n26, n46, hsc])
            have hpop : SB (sbPopSym rM (haltSym q none) (haltSym q (some false)) (haltSym q (some true)))
                (sbUpd sa rQ []) 0 sf 7 :=
              sb_popSym_cons m [] (by cases m with | none => exact hbt | some b => cases b <;> exact hbt)
                (by simp [n24, hsm, encSyms])
            exact ⟨sf, sb_weaken (sb_loop_exit (sb_ifPop_empty hsf
                (sb_matchNat hcp hsq (by simpa only [Nat.zero_add] using hpop))))
              (by simp at hcp ⊢; omega), hsfc, fun r' hr' => by
              rw [hsfrest r' hr', sbUpd_ne _ (fun h => by simp [rM, h] at hr'),
                sbUpd_ne _ (fun h => by simp [rQ, h] at hr')]⟩
        | succ f ih =>
            intro c sa hcp hsf hsq hsl hsm hsr hsc
            have hsf' : sa rFuel = true :: List.replicate f true := by simpa [List.replicate_succ] using hsf
            let s1 := sbUpd sa rFuel (List.replicate f true)
            rcases c with ⟨q, l, m, r⟩
            have h1q : s1 rQ = List.replicate q true := by simp [s1, n12, hsq]
            have h1l : s1 rL = encSyms l := by simp [s1, n13, hsl]
            have h1m : s1 rM = encSym m := by simp [s1, n14, hsm]
            have h1r : s1 rR = encSyms r := by simp [s1, n15, hsr]
            have h1c : s1 rScr = [] := by simp [s1, n16, hsc]
            let s2 := sbUpd (sbUpd s1 rQ []) rM []
            cases hlkp : bmLookup p q m with
            | none =>
                have hsnone : bmStep p (q, l, m, r) = none := by simp [bmStep, hlkp]
                have hbrun : (bmBoundedRun p (f + 1) (q, l, m, r)).1 = (q, l, m, r) :=
                  congrArg Prod.fst (bmBoundedRun_of_executes_halt (Executes.refl (q, l, m, r)) hsnone (Nat.zero_le _))
                have hhn : bmHaltOutput p (q, l, m, r) = none := by simp [bmHaltOutput, hlkp]
                have hst : SB (stepSym q m) s2 0 s2 1 := by dsimp [stepSym]; rw [hlkp]; exact sb_ret 0 s2
                have hpop : SB (sbPopSym rM (stepSym q none) (stepSym q (some false)) (stepSym q (some true)))
                    (sbUpd s1 rQ []) 0 s2 3 :=
                  sb_popSym_cons m [] (by cases m with | none => exact hst | some b => cases b <;> exact hst)
                    (by simp [n24, h1m, encSyms])
                have hmul : 2 * p.length + 18 ≤ (f + 1 + 1) * (2 * p.length + 18) :=
                  Nat.le_mul_of_pos_left _ (by omega)
                refine ⟨s2, sb_weaken (sb_loop_exit (sb_ifPop_true hsf'
                    (sb_matchNat hcp h1q (by simpa only [Nat.zero_add] using hpop)))) (by omega),
                  by rw [hbrun, hhn]; simp [s2, n26, n46, h1c, encOptBool], fun r' hr' => by
                    have hF : r' ≠ rFuel := fun h => by simp [rFuel, h] at hr'
                    have hQ : r' ≠ rQ := fun h => by simp [rQ, h] at hr'
                    have hM : r' ≠ rM := fun h => by simp [rM, h] at hr'
                    dsimp only [s2, s1]
                    rw [sbUpd_ne _ hM, sbUpd_ne _ hQ, sbUpd_ne _ hF]⟩
            | some ins =>
                rcases ins with ⟨q', op⟩
                by_cases hcond : q' < p.length ∧ 1 ≤ op ∧ op ≤ 5
                · obtain ⟨hq', hop1, hop5⟩ := hcond
                  let t' := (action op (l, m, r)).getD (l, m, r)
                  have hact : action op (l, m, r) = some t' := by
                    rcases (show op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 by omega) with rfl | rfl | rfl | rfl | rfl <;>
                      simp [t', action]
                  have hsb := sb_actOp hop1 hop5 m l r s2
                    (by show s2 rL = encSyms l; simp [s2, n23, n34, h1l])
                    (by show s2 rM = []; simp [s2])
                    (by show s2 rR = encSyms r; simp [s2, n25, n45, h1r])
                  let s3 := sbUpd (sbUpd (sbUpd s2 rL (encSyms t'.1)) rM (encSym t'.2.1)) rR (encSyms t'.2.2)
                  let s4 := sbUpd s3 rQ (List.replicate q' true ++ s3 rQ)
                  have hs3q : s3 rQ = [] := by simp [s3, s2, n23, n24, n25]
                  have hstep : SB (stepSym q m) s2 1 s4 (q' + 11) := by
                    simp only [stepSym, hlkp, hq', hop1, hop5, and_self, ↓reduceIte]
                    exact sb_weaken (sb_seq1 hsb
                      (sb_seq1 (sb_pushWord rQ (List.replicate q' true) s3) (sb_ret (1 : Fin 2) s4)))
                      (by simp [List.length_replicate]; omega)
                  have hpop : SB (sbPopSym rM (stepSym q none) (stepSym q (some false)) (stepSym q (some true)))
                      (sbUpd s1 rQ []) 1 s4 (q' + 13) :=
                    sb_weaken (sb_popSym_cons m []
                      (by cases m with | none => exact hstep | some b => cases b <;> exact hstep)
                      (by simp [n24, h1m, encSyms])) (by omega)
                  obtain ⟨sf, hsf_run, hsfc, hsfrest⟩ := ih (q', t') s4 hq'
                    (by simp [s4, s3, s2, n12, n13, n14, n15, s1])
                    (by simp [s4, hs3q])
                    (by simp [s4, s3, n23, n34, n35])
                    (by simp [s4, s3, n24, n45])
                    (by simp [s4, s3, n25])
                    (by simp [s4, s3, s2, n26, n36, n46, n56, h1c])
                  have htick : (bmBoundedRun p (f + 1) (q, l, m, r)).1 = (bmBoundedRun p f (q', t')).1 := by
                    have hstep_eq : bmStep p (q, l, m, r) = some (q', t') := by
                      simp [bmStep, hlkp, hq', hact]
                    have htick_gen : ∀ n,
                        (bmBoundedRun p (n + 1) (q, l, m, r)).1 = (bmBoundedRun p n (q', t')).1 := by
                      intro n; induction n with
                      | zero => change (bmTick p ((q, l, m, r), 0)).1 = (q', t'); simp [bmTick, hstep_eq]
                      | succ m' ihm =>
                          change (bmTick p (bmBoundedRun p (m' + 1) (q, l, m, r))).1 =
                            (bmTick p (bmBoundedRun p m' (q', t'))).1
                          rcases ha : bmBoundedRun p (m' + 1) (q, l, m, r) with ⟨c₁, t₁⟩
                          rcases hb : bmBoundedRun p m' (q', t') with ⟨c₂, t₂⟩
                          have hc : c₁ = c₂ := by simpa [ha, hb] using ihm
                          subst hc; dsimp only [bmTick]; cases bmStep p c₁ <;> rfl
                    exact htick_gen f
                  refine ⟨sf, sb_weaken (sb_loop_step (sb_ifPop_true hsf'
                      (sb_matchNat hcp h1q (by simpa only [Nat.zero_add] using hpop))) hsf_run)
                    (by simp [Nat.succ_mul] at *; omega),
                    by rw [htick]; exact hsfc, fun r' hr' => by
                      have hF : r' ≠ rFuel := fun h => by simp [rFuel, h] at hr'
                      have hQ : r' ≠ rQ := fun h => by simp [rQ, h] at hr'
                      have hL : r' ≠ rL := fun h => by simp [rL, h] at hr'
                      have hM : r' ≠ rM := fun h => by simp [rM, h] at hr'
                      have hR : r' ≠ rR := fun h => by simp [rR, h] at hr'
                      dsimp only [s4, s3, s2, s1] at hsfrest
                      rw [hsfrest r' hr', sbUpd_ne _ hQ, sbUpd_ne _ hR, sbUpd_ne _ hM,
                        sbUpd_ne _ hL, sbUpd_ne _ hM, sbUpd_ne _ hQ, sbUpd_ne _ hF]⟩
                · have hsnone : bmStep p (q, l, m, r) = none := by
                    simp only [bmStep, hlkp, Option.bind_some]
                    split_ifs with hql
                    · rcases op with _ | _ | _ | _ | _ | _ | op <;> simp [action] at * <;> omega
                    · rfl
                  have hbrun : (bmBoundedRun p (f + 1) (q, l, m, r)).1 = (q, l, m, r) :=
                    congrArg Prod.fst (bmBoundedRun_of_executes_halt (Executes.refl (q, l, m, r)) hsnone (Nat.zero_le _))
                  obtain ⟨sf, hbt, hsfc, hsfrest⟩ := hHaltSym q l m r s2 (by simp [s2, n24]) (by simp [s2]) (by simp [s2, n26, n46, h1c])
                  have hst : SB (stepSym q m) s2 0 sf 5 := by
                    simp only [stepSym, hlkp, hcond, ↓reduceIte]; exact hbt
                  have hpop : SB (sbPopSym rM (stepSym q none) (stepSym q (some false)) (stepSym q (some true)))
                      (sbUpd s1 rQ []) 0 sf 7 :=
                    sb_popSym_cons m [] (by cases m with | none => exact hst | some b => cases b <;> exact hst)
                      (by simp [n24, h1m, encSyms])
                  have hmul : 2 * p.length + 18 ≤ (f + 1 + 1) * (2 * p.length + 18) :=
                    Nat.le_mul_of_pos_left _ (by omega)
                  exact ⟨sf, sb_weaken (sb_loop_exit (sb_ifPop_true hsf'
                      (sb_matchNat hcp h1q (by simpa only [Nat.zero_add] using hpop)))) (by omega),
                    by rw [hbrun]; exact hsfc, fun r' hr' => by
                      have hF : r' ≠ rFuel := fun h => by simp [rFuel, h] at hr'
                      have hQ : r' ≠ rQ := fun h => by simp [rQ, h] at hr'
                      have hM : r' ≠ rM := fun h => by simp [rM, h] at hr'
                      dsimp only [s2, s1] at hsfrest
                      rw [hsfrest r' hr', sbUpd_ne _ hM, sbUpd_ne _ hQ, sbUpd_ne _ hF]⟩
      obtain ⟨sf, hsf, hsfc, hsfrest⟩ := hRun fuel (initial x) sI hp_pos hIF hIQ hIL hIM hIR hIS
      have hout : ∀ r' : Fin (k + 7), 7 ≤ r'.val → sf r' = st r' := fun r' hr' => (hsfrest r' hr').trans (hIrest r' hr')
      cases hev : bmEvaluate p x fuel with
      | none =>
          have hsfc' : sf rScr = [] := by
            have := hsfc
            rw [← show bmEvaluate p x fuel = bmHaltOutput p (bmBoundedRun p fuel (initial x)).1 from rfl, hev] at this
            simpa [encOptBool] using this
          exact ⟨sf, sb_weaken (sb_seq1 hsI (sb_seq1 hsf (sb_ifPop_empty hsfc' (sb_ret (2 : Fin 3) sf))))
            (by dsimp only [p] at *; omega), hout⟩
      | some b =>
          have hsfc' : sf rScr = [true, b] := by
            have := hsfc
            rw [← show bmEvaluate p x fuel = bmHaltOutput p (bmBoundedRun p fuel (initial x)).1 from rfl, hev] at this
            cases b <;> simpa [encOptBool] using this
          cases b
          · exact ⟨sbUpd sf rScr [], sb_weaken (sb_seq1 hsI (sb_seq1 hsf (sb_ifPop_true hsfc'
              (sb_ifPop_false (r := rScr) (st := sbUpd sf rScr [false]) (tl := []) (by simp)
                (by simpa [sbUpd_override] using sb_ret (1 : Fin 3) (sbUpd sf rScr []))))))
              (by dsimp only [p] at *; omega),
              fun r' hr' => (sbUpd_ne sf (fun h => by simp [rScr, h] at hr') []).trans (hout r' hr')⟩
          · exact ⟨sbUpd sf rScr [], sb_weaken (sb_seq1 hsI (sb_seq1 hsf (sb_ifPop_true hsfc'
              (sb_ifPop_true (r := rScr) (st := sbUpd sf rScr [true]) (tl := []) (by simp)
                (by simpa [sbUpd_override] using sb_ret (0 : Fin 3) (sbUpd sf rScr []))))))
              (by dsimp only [p] at *; omega),
              fun r' hr' => (sbUpd_ne sf (fun h => by simp [rScr, h] at hr') []).trans (hout r' hr')⟩

end PNP.ClockedAlternationCore
