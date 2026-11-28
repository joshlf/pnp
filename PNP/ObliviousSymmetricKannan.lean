import PNP.SymmetricAlternationKannan

/-!
# Oblivious Symmetric Alternation (`O_2^p`), Karp–Lipton Dichotomy, 1-Bit Advice & `P/poly` Ceiling

Formalizes Chakaravarthy–Roy's oblivious symmetric alternation class `O_2^p` and its interaction
with Karp–Lipton collapse, fixed-polynomial circuit lower bounds, 1-bit advice, and the `P/poly`
ceiling:
- **Section 1:** Defines `InPolyO2P` and the physical 1-tape `BinaryMachine` class `InBM_O2P`,
  proving `O_2^p ⊆ S_2^p ∩ Σ₂^p ∩ Π₂^p ∩ P/poly` via `Classical.choice`-free circuit hardwiring
  and the `tableauDAG` circuit translation.
- **Section 2:** Proves the Karp–Lipton collapse into `O_2^p` (`InPPoly satWord → InPolyO2P
  (kannanHardLang c k)` and `NP ⊆ O_2^p`), the upper bound `kannanHardLang c k ∈ P/poly`, and the
  `o2p_vs_np_dichotomy` separating either `NP` from `P/poly` or `O_2^p` from `SIZE(c(n+1)^k)`.
- **Section 3:** Proves a choice-free finite-window `O_2^p` vs. `SAT` dichotomy
  (`constructive_o2p_finite_window_dichotomy`), defines 1-bit advice classes `InPolyNP_Advice1`
  and `InPolyO2P_Advice1`, places `singleKannanLang ∈ O_2^p / 1` under `SAT ∈ P/poly`, and
  establishes 1-bit advice fiber lifting and threshold elimination.
- **Section 4:** Establishes the `P/poly` ceiling (`O_2^p, O_2^p/1 ⊆ P/poly`), demonstrates why
  dropping the skeptic lets an all-`true` prover spoof `tableDuelRel` in `NP / 1`, and packages
  the randomized verification interface `AMSelfCheckSpec → InPolyMA_Advice1` (`MA / 1`).
-/

namespace PNP.ObliviousSymmetricKannan

open PNP.OracleCircuit
open PNP.FiniteSearch
open PNP.ConstructiveKarpLipton
open PNP.KannanTheorem
open PNP.SymmetricAlternationKannan

/-- Binary input word type, aliasing `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

private theorem poly_bound_lift {u n₀ n₁ c₀ k₀ C K : Nat}
    (hu : u ≤ c₀ * n₀ ^ k₀) (hc : c₀ ≤ C) (hk : k₀ ≤ K) (h1 : 1 ≤ n₀) (hn : n₀ ≤ n₁) :
    u ≤ C * n₁ ^ K :=
  Nat.le_trans hu (Nat.mul_le_mul hc (Nat.le_trans (Nat.pow_le_pow_right h1 hk) (Nat.pow_le_pow_left hn K)))

/-! ## Section 1: Oblivious Symmetric Alternation Class `O_2^p` (`InPolyO2P` & `InBM_O2P`) -/

/-- Polynomial-witness `NP` specification (`∃ w`, `|w| ≤ c (n+1)^k`) over a total Boolean verifier. -/
def InPolyNP (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word → Bool) (c k : Nat),
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ k ∧ V x w = true

/-- Oblivious symmetric alternation `O_2^p` (Chakaravarthy–Roy `2006`) over a total Boolean
referee `R`: for every input length `n`, there exist **input-independent** witnesses `(u, v)`
depending ONLY on `n` that defeat all adversarial counter-witnesses across `{0,1}^n`. -/
def InPolyO2P (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ : Nat),
    ∀ n : Nat,
      ∃ u v : Word,
        u.length ≤ c₁ * (n + 1) ^ k₁ ∧
        v.length ≤ c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R x u v' = true) ∧
          (L x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R x u' v = false)

/-- Physical 1-tape `BinaryMachine` oblivious symmetric alternation class `O_2^p`. -/
def InBM_O2P (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ n : Nat,
      ∃ u v : Word,
        u.length = c₁ * (n + 1) ^ k₁ ∧
        v.length = c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true →
            ∀ v' : Word, v'.length = c₂ * (n + 1) ^ k₂ →
              BinaryMachine.evaluate p (x ++ u ++ v') (ct * (n + 1) ^ kt) = some true) ∧
          (L x = false →
            ∀ u' : Word, u'.length = c₁ * (n + 1) ^ k₁ →
              BinaryMachine.evaluate p (x ++ u' ++ v) (ct * (n + 1) ^ kt) = some false)

/-- Splitting the pair `(u, v)` in `InPolyO2P` into separate `∃ u` (for yes-instances of length `n`)
and `∃ v` (for no-instances of length `n`) is equivalent (`Classical.choice`-free). -/
theorem inPolyO2P_split_oblivious_iff {R : Word → Word → Word → Bool} {L : Word → Bool}
    {c₁ k₁ c₂ k₂ n : Nat} :
    (∃ u v : Word,
      u.length ≤ c₁ * (n + 1) ^ k₁ ∧
      v.length ≤ c₂ * (n + 1) ^ k₂ ∧
      ∀ x : Word, x.length = n →
        (L x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R x u v' = true) ∧
        (L x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R x u' v = false)) ↔
    ((∃ u : Word, u.length ≤ c₁ * (n + 1) ^ k₁ ∧
        ∀ x : Word, x.length = n → L x = true →
          ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R x u v' = true) ∧
     (∃ v : Word, v.length ≤ c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n → L x = false →
          ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R x u' v = false)) := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    exact ⟨⟨u, hu, fun x hx hLx => (h x hx).1 hLx⟩, ⟨v, hv, fun x hx hLx => (h x hx).2 hLx⟩⟩
  · rintro ⟨⟨u, hu, h1⟩, ⟨v, hv, h2⟩⟩
    exact ⟨u, v, hu, hv, fun x hx => ⟨h1 x hx, h2 x hx⟩⟩

/-- Fixing the oblivious pair `(u, v)` at length `n` decides `L x = R x u v` uniformly across all
`x` of length `n` (`Classical.choice`-free). -/
theorem inPolyO2P_decided_by_oblivious_pair {L : Word → Bool} {R : Word → Word → Word → Bool}
    {c₁ k₁ c₂ k₂ : Nat}
    (hR : ∀ n : Nat,
      ∃ u v : Word,
        u.length ≤ c₁ * (n + 1) ^ k₁ ∧
        v.length ≤ c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R x u v' = true) ∧
          (L x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R x u' v = false))
    (n : Nat) :
    ∃ u v : Word,
      u.length ≤ c₁ * (n + 1) ^ k₁ ∧
      v.length ≤ c₂ * (n + 1) ^ k₂ ∧
      ∀ x : Word, x.length = n → R x u v = L x := by
  obtain ⟨u, v, hu, hv, hspec⟩ := hR n
  refine ⟨u, v, hu, hv, fun x hx => ?_⟩
  cases hLx : L x with
  | true => exact (hspec x hx).1 hLx v hv
  | false => exact (hspec x hx).2 hLx u hu

/-- Choice-free inclusion `O_2^p ⊆ S_2^p` (`InPolyO2P L → InPolyS2P L`). -/
theorem inPolyO2P_implies_inPolyS2P {L : Word → Bool} (h : InPolyO2P L) :
    InPolyS2P L := by
  rcases h with ⟨R, c₁, k₁, c₂, k₂, hR⟩
  refine ⟨R, c₁, k₁, c₂, k₂, fun x => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hR x.length
  exact ⟨fun hLx => ⟨u, hu, (hspec x rfl).1 hLx⟩,
    fun hLx => ⟨v, hv, (hspec x rfl).2 hLx⟩⟩

/-- Choice-free inclusion `O_2^p ⊆ Σ₂^p ∩ Π₂^p` (`InPolyO2P L → InPolySigma2 L ∧ InPolyPi2 L`). -/
theorem inPolyO2P_implies_inPolySigma2_and_Pi2 {L : Word → Bool} (h : InPolyO2P L) :
    InPolySigma2 L ∧ InPolyPi2 L :=
  inPolyS2P_subset_sigma2_inter_pi2 (inPolyO2P_implies_inPolyS2P h)

/-- Choice-free closure of `InPolyO2P` under Boolean complement. -/
theorem inPolyO2P_complement {L : Word → Bool} (h : InPolyO2P L) :
    InPolyO2P (fun x => !L x) := by
  rcases h with ⟨R, c₁, k₁, c₂, k₂, hR⟩
  refine ⟨fun x u v => !R x v u, c₂, k₂, c₁, k₁, fun n => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hR n
  refine ⟨v, u, hv, hu, fun x hx => ⟨?_, ?_⟩⟩
  · intro hnl u' hu'
    cases hL : L x with
    | false => simp only [(hspec x hx).2 hL u' hu', Bool.not_false]
    | true => simp only [hL, Bool.not_true, Bool.false_eq_true] at hnl
  · intro hnl v' hv'
    cases hL : L x with
    | true => simp only [(hspec x hx).1 hL v' hv', Bool.not_true]
    | false => simp only [hL, Bool.not_false, Bool.true_eq_false] at hnl

/-! ### Circuit Hardwiring (`hardwireTail`, `hardwireFirst`, `liftVarCount`) & Choice-Free `O_2^p ⊆ P/poly` -/

/-- Replace input wires `i ≥ n` with constant gates reading `OracleCircuit.lookup tail (i - n)`. -/
def hardwireTailGate (n : Nat) (tail : Word) : OracleCircuit.Gate → OracleCircuit.Gate
  | .input i =>
      if i < n then .input i
      else if OracleCircuit.lookup tail (i - n) then .verum else .falsum
  | g => g

/-- Hardwire inputs `n .. C.varCount - 1` of `C` to `tail`, shrinking `varCount` to `n`. -/
def hardwireTail (n : Nat) (tail : Word) (C : OracleCircuit.Circuit) : OracleCircuit.Circuit :=
  ⟨n, C.gates.map (hardwireTailGate n tail), C.output⟩

private theorem map_gates_wellFormed {n' : Nat} (f : OracleCircuit.Gate → OracleCircuit.Gate)
    {C : OracleCircuit.Circuit} (hwf : C.WellFormed)
    (hf : ∀ g m, g.valid C.varCount m = true → (f g).valid n' m = true) :
    (⟨n', C.gates.map f, C.output⟩ : OracleCircuit.Circuit).WellFormed := by
  refine ⟨by simp only [List.length_map]; exact hwf.1, fun ⟨i, hi⟩ => ?_⟩
  simp only [List.length_map] at hi ⊢
  simp only [List.getElem_map]
  exact hf C.gates[i] i (hwf.2 ⟨i, hi⟩)

private theorem encodeGates_map_length_le (f : OracleCircuit.Gate → OracleCircuit.Gate)
    (hf : ∀ g, (OracleCircuit.encodeGate (f g)).length ≤ (OracleCircuit.encodeGate g).length) :
    ∀ gs : List OracleCircuit.Gate,
      (OracleCircuit.encodeGates (gs.map f)).length ≤ (OracleCircuit.encodeGates gs).length
  | [] => Nat.le_refl 0
  | g :: tl => by
      simp only [List.map_cons, OracleCircuit.encodeGates, List.flatMap_cons, List.length_append]
      exact Nat.add_le_add (hf g) (encodeGates_map_length_le f hf tl)

private theorem encode_map_length_le {n' : Nat} (f : OracleCircuit.Gate → OracleCircuit.Gate)
    (C : OracleCircuit.Circuit) (hn : n' ≤ C.varCount)
    (hf : ∀ g, (OracleCircuit.encodeGate (f g)).length ≤ (OracleCircuit.encodeGate g).length) :
    (OracleCircuit.encode ⟨n', C.gates.map f, C.output⟩).length ≤ (OracleCircuit.encode C).length := by
  have hgs := encodeGates_map_length_le f hf C.gates
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length, List.length_map]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (Nat.succ_le_succ hn) _) _) hgs

/-- Hardwiring tail inputs preserves circuit well-formedness. -/
theorem hardwireTail_wellFormed {n : Nat} {tail : Word} {C : OracleCircuit.Circuit}
    (hwf : C.WellFormed) : (hardwireTail n tail C).WellFormed :=
  map_gates_wellFormed (hardwireTailGate n tail) hwf fun g m hv => by
    cases g with
    | input u =>
        dsimp only [hardwireTailGate]
        split
        · next hu => exact decide_eq_true hu
        · cases OracleCircuit.lookup tail (u - n) <;> rfl
    | falsum | verum | neg _ | conj _ _ | oracle _ => exact hv

/-- Hardwiring tail inputs (`n ≤ C.varCount`) does not increase the encoded bit-length of `C`. -/
theorem encode_hardwireTail_length_le {n : Nat} (tail : Word) {C : OracleCircuit.Circuit}
    (hn : n ≤ C.varCount) :
    (OracleCircuit.encode (hardwireTail n tail C)).length ≤ (OracleCircuit.encode C).length :=
  encode_map_length_le (hardwireTailGate n tail) C hn fun g => by
    cases g with
    | input u =>
        dsimp only [hardwireTailGate]
        split
        · exact Nat.le_refl _
        · have h3 : (OracleCircuit.encodeGate
              (if OracleCircuit.lookup tail (u - n) then OracleCircuit.Gate.verum else .falsum)).length = 3 := by
            cases OracleCircuit.lookup tail (u - n) <;> rfl
          rw [h3]
          simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil]
          exact Nat.le_add_right 3 _
    | falsum | verum | neg _ | conj _ _ | oracle _ => exact Nat.le_refl _

private theorem evalGates_map_eq (f : OracleCircuit.Gate → OracleCircuit.Gate) (x₁ x₂ : Word)
    (hf : ∀ g acc, (f g).eval emptyOracle x₁ acc = g.eval emptyOracle x₂ acc) :
    ∀ gs acc, OracleCircuit.evalGates emptyOracle x₁ (gs.map f) acc =
      OracleCircuit.evalGates emptyOracle x₂ gs acc
  | [], _ => rfl
  | g :: tl, acc => by
      simp only [List.map_cons, OracleCircuit.evalGates, hf, evalGates_map_eq f x₁ x₂ hf tl]

/-- Pure evaluation of `hardwireTail n tail C` on a length-`n` prefix `x` equals evaluating `C` on `x ++ tail`. -/
theorem evalPure_hardwireTail {n : Nat} (tail : Word) (C : OracleCircuit.Circuit)
    {x : Word} (hx : x.length = n) :
    evalPure (hardwireTail n tail C) x = evalPure C (x ++ tail) := by
  have hgate : ∀ (g : OracleCircuit.Gate) (acc : Word),
      (hardwireTailGate n tail g).eval emptyOracle x acc = g.eval emptyOracle (x ++ tail) acc := by
    intro g acc
    cases g with
    | input u =>
        dsimp only [hardwireTailGate]
        refine if hu : u < n then ?_ else ?_
        · simp only [hu, ↓reduceIte, OracleCircuit.Gate.eval, OracleCircuit.lookup,
            List.getElem?_append_left (by omega : u < x.length)]
        · have hge : x.length ≤ u := by omega
          have hlk : OracleCircuit.lookup (x ++ tail) u = OracleCircuit.lookup tail (u - n) := by
            simp only [OracleCircuit.lookup, List.getElem?_append_right hge, hx]
          simp only [hu, ↓reduceIte]
          cases hbit : OracleCircuit.lookup tail (u - n) <;>
            simp only [hbit, Bool.false_eq_true, ↓reduceIte, OracleCircuit.Gate.eval, hlk]
    | falsum | verum | neg _ | conj _ _ | oracle _ => rfl
  simp only [evalPure, OracleCircuit.evaluate, hardwireTail,
    evalGates_map_eq (hardwireTailGate n tail) x (x ++ tail) hgate]

/-- Hardwire input bit `0` to Boolean `b` and shift inputs `i + 1 ↦ i` (`Classical.choice`-free). -/
def hardwireHeadGate (b : Bool) : OracleCircuit.Gate → OracleCircuit.Gate
  | .input 0 => if b then .verum else .falsum
  | .input (i + 1) => .input i
  | g => g

/-- Hardwire input bit `0` of `C` to Boolean `b`, shifting remaining inputs down by one. -/
def hardwireHead (b : Bool) (C : OracleCircuit.Circuit) : OracleCircuit.Circuit :=
  ⟨C.varCount - 1, C.gates.map (hardwireHeadGate b), C.output⟩

/-- Hardwiring the leading input bit preserves circuit well-formedness. -/
theorem hardwireHead_wellFormed {b : Bool} {C : OracleCircuit.Circuit}
    (hwf : C.WellFormed) : (hardwireHead b C).WellFormed :=
  map_gates_wellFormed (hardwireHeadGate b) hwf fun g m hv => by
    cases g with
    | input u =>
        cases u with
        | zero => cases b <;> rfl
        | succ j =>
            simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv
            exact decide_eq_true (Nat.lt_sub_of_add_lt hv)
    | falsum | verum | neg _ | conj _ _ | oracle _ => exact hv

/-- Hardwiring the leading input bit does not increase the encoded bit-length of `C`. -/
theorem encode_hardwireHead_length_le (b : Bool) (C : OracleCircuit.Circuit) :
    (OracleCircuit.encode (hardwireHead b C)).length ≤ (OracleCircuit.encode C).length :=
  encode_map_length_le (hardwireHeadGate b) C (Nat.sub_le C.varCount 1) fun g => by
    cases g with
    | input u =>
        cases u with
        | zero =>
            have h3 : (OracleCircuit.encodeGate (hardwireHeadGate b (.input 0))).length = 3 := by
              cases b <;> rfl
            rw [h3]
            simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil]
            exact Nat.le_add_right 3 _
        | succ j =>
            simp only [hardwireHeadGate, OracleCircuit.encodeGate, List.length_append,
              List.length_cons, List.length_nil, OracleCircuit.unary_length]
            exact Nat.add_le_add_left (Nat.le_succ _) 3
    | falsum | verum | neg _ | conj _ _ | oracle _ => exact Nat.le_refl _

/-- Pure evaluation of `hardwireHead b C` on `y` equals evaluating `C` on `b :: y`. -/
theorem evalPure_hardwireHead (b : Bool) (C : OracleCircuit.Circuit) (y : Word) :
    evalPure (hardwireHead b C) y = evalPure C (b :: y) := by
  have hgate : ∀ (g : OracleCircuit.Gate) (acc : Word),
      (hardwireHeadGate b g).eval emptyOracle y acc = g.eval emptyOracle (b :: y) acc := by
    intro g acc
    cases g with
    | input u => cases u with | zero => cases b <;> rfl | succ _ => rfl
    | falsum | verum | neg _ | conj _ _ | oracle _ => rfl
  simp only [evalPure, OracleCircuit.evaluate, hardwireHead,
    evalGates_map_eq (hardwireHeadGate b) y (b :: y) hgate]

/-- Choice-free inclusion `O_2^p ⊆ P/poly` for any `InPolyO2P` referee `R` computed by
polynomial-size circuits on `(x, u, v)`. -/
theorem inPolyO2P_of_circuitRef_implies_inPPoly {L : Word → Bool}
    {R : Word → Word → Word → Bool} {c₁ k₁ c₂ k₂ : Nat}
    (hO2P : ∀ n : Nat,
      ∃ u v : Word,
        u.length ≤ c₁ * (n + 1) ^ k₁ ∧
        v.length ≤ c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R x u v' = true) ∧
          (L x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R x u' v = false))
    {cr kr : Nat}
    (hCirc : ∀ n m₁ m₂ : Nat, m₁ ≤ c₁ * (n + 1) ^ k₁ → m₂ ≤ c₂ * (n + 1) ^ k₂ →
      ∃ C : OracleCircuit.Circuit,
        (OracleCircuit.encode C).length ≤ cr * (n + 1) ^ kr ∧
        C.WellFormed ∧ C.varCount = n + m₁ + m₂ ∧
        ∀ x u v : Word, x.length = n → u.length = m₁ → v.length = m₂ →
          evalPure C (x ++ u ++ v) = R x u v) :
    InPPoly L := by
  refine ⟨cr, kr, fun n => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hO2P n
  obtain ⟨C, hC_len, hC_wf, hC_vc, hC_ev⟩ := hCirc n u.length v.length hu hv
  let C' := hardwireTail n (u ++ v) C
  refine ⟨C', Nat.le_trans (encode_hardwireTail_length_le (u ++ v) (hC_vc ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) hC_len,
    hardwireTail_wellFormed hC_wf, rfl, fun x hx => ?_⟩
  rw [evalPure_hardwireTail (u ++ v) C hx, ← List.append_assoc, hC_ev x u v hx rfl rfl]
  cases hLx : L x with
  | true => exact (hspec x hx).1 hLx v hv
  | false => exact (hspec x hx).2 hLx u hu

/-! ### Physical `BinaryMachine` `InBM_O2P` Inclusions (`P ⊆ O_2^p ⊆ S_2^p ∩ P/poly`) -/

/-- Every deterministic polynomial-time language belongs to physical `InBM_O2P`. -/
theorem inP_implies_inBM_O2P {L : Word → Bool} (h : SATCertificate.InP L) :
    InBM_O2P L := by
  rcases h with ⟨p, c, k, hp⟩
  refine ⟨p, 0, 0, 0, 0, c, k, fun n => ⟨[], [], by simp, by simp, fun x hx => ⟨?_, ?_⟩⟩⟩
  · intro hLx v hv
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by simpa only [Nat.zero_mul] using hv)
    subst hv0
    simpa only [List.append_nil, hx, hLx] using hp x
  · intro hLx u hu
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by simpa only [Nat.zero_mul] using hu)
    subst hu0
    simpa only [List.append_nil, hx, hLx] using hp x

/-- Every physical `InBM_O2P` language belongs to `InBM_S2P` (`O_2^p ⊆ S_2^p`). -/
theorem inBM_O2P_implies_inBM_S2P {L : Word → Bool} (h : InBM_O2P L) :
    InBM_S2P L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨p, c₁, k₁, c₂, k₂, ct, kt, fun x => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hp x.length
  exact ⟨fun hLx => ⟨u, hu, (hspec x rfl).1 hLx⟩,
    fun hLx => ⟨v, hv, (hspec x rfl).2 hLx⟩⟩

/-- Physical `BinaryMachine` inclusion `O_2^p ⊆ Σ₂^p ∩ Π₂^p`. -/
theorem inBM_O2P_implies_inBM_Sigma2P_and_Pi2P {L : Word → Bool} (h : InBM_O2P L) :
    InBM_Sigma2P L ∧ InBM_Pi2P L :=
  inBM_S2P_implies_inBM_Sigma2P_and_Pi2P (inBM_O2P_implies_inBM_S2P h)

/-- Shared `InBM_O2P` / `InBM_O2P_Advice1` equality-to-bound padding helper. -/
private theorem inBM_oblivious_to_inPolyO2P_witness {L : Word → Bool}
    (p : BinaryMachine.Program) (c₁ k₁ c₂ k₂ ct kt : Nat)
    (aux : Nat → Word) (n : Nat)
    (hp : ∃ u v : Word, u.length = c₁ * (n + 1) ^ k₁ ∧ v.length = c₂ * (n + 1) ^ k₂ ∧
      ∀ x : Word, x.length = n →
        (L x = true → ∀ v', v'.length = c₂ * (n + 1) ^ k₂ →
          BinaryMachine.evaluate p (x ++ aux n ++ u ++ v') (ct * (n + 1) ^ kt) = some true) ∧
        (L x = false → ∀ u', u'.length = c₁ * (n + 1) ^ k₁ →
          BinaryMachine.evaluate p (x ++ aux n ++ u' ++ v) (ct * (n + 1) ^ kt) = some false)) :
    let R : Word → Word → Word → Bool := fun x u v =>
      let N := x.length + 1
      decide (u.length = c₁ * N ^ k₁) &&
        (!decide (v.length = c₂ * N ^ k₂) ||
          decide (BinaryMachine.evaluate p (x ++ aux x.length ++ u ++ v) (ct * N ^ kt) = some true))
    ∃ u v : Word,
      u.length ≤ (c₁ + 1) * (n + 1) ^ k₁ ∧ v.length ≤ (c₂ + 1) * (n + 1) ^ k₂ ∧
      ∀ x : Word, x.length = n →
        (L x = true → ∀ v', v'.length ≤ (c₂ + 1) * (n + 1) ^ k₂ → R x u v' = true) ∧
        (L x = false → ∀ u', u'.length ≤ (c₁ + 1) * (n + 1) ^ k₁ → R x u' v = false) := by
  obtain ⟨u, v, hu, hv, hspec⟩ := hp
  refine ⟨u, v, hu ▸ Nat.mul_le_mul_right _ (Nat.le_succ c₁),
    hv ▸ Nat.mul_le_mul_right _ (Nat.le_succ c₂), fun x hx => ⟨fun hLx v' _ => ?_, fun hLx u' _ => ?_⟩⟩
  · dsimp only
    simp only [hx, hu, decide_true, Bool.true_and]
    refine if hv' : v'.length = c₂ * (n + 1) ^ k₂ then ?_ else by simp only [decide_eq_false hv', Bool.not_false, Bool.true_or]
    simp only [decide_eq_true hv', Bool.not_true, Bool.false_or, decide_eq_true ((hspec x hx).1 hLx v' hv')]
  · dsimp only
    refine if hu' : u'.length = c₁ * (n + 1) ^ k₁ then ?_ else by simp only [hx, decide_eq_false hu', Bool.false_and]
    have hf := (hspec x hx).2 hLx u' hu'
    simp only [hx, hu', decide_true, Bool.true_and, hv, Bool.not_true, Bool.false_or, hf]; rfl

/-- Every physical `InBM_O2P` language satisfies `InPolyO2P`. -/
theorem inBM_O2P_implies_inPolyO2P {L : Word → Bool} (h : InBM_O2P L) :
    InPolyO2P L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨fun x u v => let N := x.length + 1
      decide (u.length = c₁ * N ^ k₁) && (!decide (v.length = c₂ * N ^ k₂) ||
        decide (BinaryMachine.evaluate p (x ++ [] ++ u ++ v) (ct * N ^ kt) = some true)),
    c₁ + 1, k₁, c₂ + 1, k₂, fun n => ?_⟩
  refine inBM_oblivious_to_inPolyO2P_witness p c₁ k₁ c₂ k₂ ct kt (fun _ => []) n ?_
  obtain ⟨u, v, hu, hv, hspec⟩ := hp n
  exact ⟨u, v, hu, hv, fun x hx => by simp only [List.append_nil]; exact hspec x hx⟩

private theorem encodeGates_pure_length_le {n : Nat} (C : OracleCircuit.Circuit)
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
    | neg u =>
        rw [hg] at hval
        simp only [Gate.valid, decide_eq_true_eq] at hval
        simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
          List.length_nil, OracleCircuit.unary_length]; omega
    | conj u v =>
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

private theorem tableau_hardwire_poly_circuit (p : BinaryMachine.Program)
    (c_tail k_tail ct kt n : Nat) (tail : Word)
    (htail : tail.length ≤ c_tail * (n + 1) ^ k_tail) :
    let K := max k_tail (max kt 1)
    let B := p.length + c_tail + ct + 3
    ∃ C : OracleCircuit.Circuit,
      (OracleCircuit.encode C).length ≤ 8 * (1323 * B ^ 3) ^ 2 * (n + 1) ^ (6 * K) ∧
      C.WellFormed ∧ C.varCount = n ∧
      ∀ x : Word, x.length = n →
        (evalPure C x = true ↔
          BinaryMachine.evaluate p (x ++ tail) (ct * (n + 1) ^ kt) = some true) := by
  intro K B
  let M := n + 1; let m_tot := n + tail.length; let T := ct * M ^ kt
  let dag := SATCertificate.tableauDAG p [] m_tot T
  let C₀ := dagToCircuit m_tot dag.1 dag.2
  let C := hardwireTail n tail C₀
  obtain ⟨hwf_dag, hout_dag, hlen_dag, hev_dag⟩ := SATCertificate.tableauDAG_spec p [] m_tot T
  have hwfC₀ : C₀.WellFormed := dagToCircuit_wellFormed hwf_dag hout_dag
  have hpureC₀ : ∀ g ∈ C₀.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
    intro g hg us
    rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; nofun
    · obtain ⟨⟨op, _, _⟩, _, rfl⟩ := List.mem_map.mp h2
      match op with | 0 | 1 | 2 | _ + 3 => nofun
  have hencC₀ : (OracleCircuit.encode C₀).length ≤ 8 * (m_tot + (m_tot + dag.1.length) + 1) ^ 2 := by
    simpa only [C₀, dagToCircuit, List.length_append, List.length_map, List.length_range,
      List.length_reverse] using encodeGates_pure_length_le C₀ hwfC₀ rfl hpureC₀
  have hencC : (OracleCircuit.encode C).length ≤ (OracleCircuit.encode C₀).length :=
    encode_hardwireTail_length_le tail (Nat.le_add_right n _)
  have hM1 : 1 ≤ M := Nat.succ_pos n
  have h1_pow : 1 ≤ M ^ K := Nat.one_le_pow K M hM1
  have htail_le : tail.length ≤ c_tail * M ^ K :=
    Nat.le_trans htail (Nat.mul_le_mul_left c_tail (Nat.pow_le_pow_right hM1 (Nat.le_max_left _ _)))
  have hT_le : T ≤ ct * M ^ K :=
    Nat.mul_le_mul_left ct (Nat.pow_le_pow_right hM1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
  have hp_le : p.length ≤ p.length * M ^ K := Nat.le_mul_of_pos_right p.length h1_pow
  have hM_pow : M ≤ M ^ K := by
    have h := Nat.pow_le_pow_right hM1 (Nat.le_trans (Nat.le_max_right kt 1) (Nat.le_max_right k_tail _))
    rwa [Nat.pow_one] at h
  have hS : p.length + ([] : Word).length + m_tot + T + 1 ≤ B * M ^ K := by
    have hB_exp : B * M ^ K = p.length * M ^ K + c_tail * M ^ K + ct * M ^ K + 3 * M ^ K := by
      simp only [B, Nat.add_mul]
    rw [hB_exp, List.length_nil, Nat.add_zero]
    have hm1 : m_tot + 1 ≤ M + tail.length + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_succ n) _) 1
    have hm2 : M + tail.length + 1 ≤ (M ^ K + c_tail * M ^ K) + M ^ K :=
      Nat.add_le_add (Nat.add_le_add hM_pow htail_le) h1_pow
    calc p.length + (n + tail.length) + T + 1
        = p.length + (m_tot + 1) + T := by
          rw [Nat.add_right_comm (p.length + m_tot) T 1, Nat.add_assoc p.length m_tot 1]
      _ ≤ p.length * M ^ K + ((M ^ K + c_tail * M ^ K) + M ^ K) + ct * M ^ K :=
          Nat.add_le_add (Nat.add_le_add hp_le (Nat.le_trans hm1 hm2)) hT_le
      _ ≤ p.length * M ^ K + c_tail * M ^ K + ct * M ^ K + 3 * M ^ K := by omega
  have hS_S3 : B * M ^ K ≤ (B * M ^ K) ^ 3 := Nat.le_self_pow (Nat.succ_ne_zero 2) _
  have hdag_le : dag.1.length ≤ 1320 * (B * M ^ K) ^ 3 :=
    Nat.le_trans hlen_dag (Nat.mul_le_mul_left 1320 (Nat.pow_le_pow_left hS 3))
  have hm_le : m_tot + 1 ≤ (B * M ^ K) ^ 3 :=
    Nat.le_trans (by omega : m_tot + 1 ≤ p.length + ([] : Word).length + m_tot + T + 1) (Nat.le_trans hS hS_S3)
  have hN_le : m_tot + (m_tot + dag.1.length) + 1 ≤ 1323 * (B * M ^ K) ^ 3 := by omega
  have hsq : 8 * (m_tot + (m_tot + dag.1.length) + 1) ^ 2 ≤ 8 * (1323 * B ^ 3) ^ 2 * M ^ (6 * K) := by
    calc 8 * (m_tot + (m_tot + dag.1.length) + 1) ^ 2 ≤ 8 * (1323 * (B * M ^ K) ^ 3) ^ 2 :=
          Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hN_le 2)
      _ = 8 * (1323 * B ^ 3) ^ 2 * M ^ (6 * K) := by
          rw [Nat.mul_pow B (M ^ K) 3, ← Nat.pow_mul M K 3, ← Nat.mul_assoc 1323 (B ^ 3),
            Nat.mul_pow (1323 * B ^ 3) _ 2, ← Nat.pow_mul M (K * 3) 2, ← Nat.mul_assoc 8,
            show K * 3 * 2 = 6 * K from by rw [Nat.mul_assoc, Nat.mul_comm K 6]]
  refine ⟨C, Nat.le_trans hencC (Nat.le_trans hencC₀ hsq), hardwireTail_wellFormed hwfC₀, rfl, fun x hx => ?_⟩
  have hx_len : (x ++ tail).length = m_tot := List.length_append.trans (congrArg (· + tail.length) hx)
  rw [evalPure_hardwireTail tail C₀ hx, evalPure_dagToCircuit m_tot dag.1 dag.2 (x ++ tail) hx_len,
    hev_dag (x ++ tail) hx_len, List.nil_append]

private theorem inBM_oblivious_to_inPPoly {L : Word → Bool}
    (p : BinaryMachine.Program) (c_aux c₁ k₁ c₂ k₂ ct kt : Nat) (aux : Nat → Word)
    (haux : ∀ n, (aux n).length ≤ c_aux)
    (hp : ∀ n : Nat, ∃ u v : Word, u.length = c₁ * (n + 1) ^ k₁ ∧ v.length = c₂ * (n + 1) ^ k₂ ∧
      ∀ x : Word, x.length = n →
        (L x = true → ∀ v', v'.length = c₂ * (n + 1) ^ k₂ →
          BinaryMachine.evaluate p (x ++ aux n ++ u ++ v') (ct * (n + 1) ^ kt) = some true) ∧
        (L x = false → ∀ u', u'.length = c₁ * (n + 1) ^ k₁ →
          BinaryMachine.evaluate p (x ++ aux n ++ u' ++ v) (ct * (n + 1) ^ kt) = some false)) :
    InPPoly L := by
  let k_tail := max k₁ k₂
  let c_tail := c_aux + c₁ + c₂
  let K := max k_tail (max kt 1)
  let B := p.length + c_tail + ct + 3
  refine ⟨8 * (1323 * B ^ 3) ^ 2, 6 * K, fun n => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hp n
  have hN1 : 1 ≤ n + 1 := Nat.succ_pos n
  have h1_tail : 1 ≤ (n + 1) ^ k_tail := Nat.one_le_pow k_tail (n + 1) hN1
  have htail_le : (aux n ++ u ++ v).length ≤ c_tail * (n + 1) ^ k_tail := by
    have hax : (aux n).length ≤ c_aux * (n + 1) ^ k_tail :=
      Nat.le_trans (haux n) (Nat.le_mul_of_pos_right c_aux h1_tail)
    have hu_le : u.length ≤ c₁ * (n + 1) ^ k_tail :=
      hu ▸ Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hN1 (Nat.le_max_left _ _))
    have hv_le : v.length ≤ c₂ * (n + 1) ^ k_tail :=
      hv ▸ Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hN1 (Nat.le_max_right _ _))
    rw [List.length_append, List.length_append, show c_tail * (n + 1) ^ k_tail =
        c_aux * (n + 1) ^ k_tail + c₁ * (n + 1) ^ k_tail + c₂ * (n + 1) ^ k_tail by
      simp only [c_tail, Nat.add_mul]]
    exact Nat.add_le_add (Nat.add_le_add hax hu_le) hv_le
  obtain ⟨C, hC_len, hC_wf, hC_vc, hC_ev⟩ :=
    tableau_hardwire_poly_circuit p c_tail k_tail ct kt n (aux n ++ u ++ v) htail_le
  refine ⟨C, hC_len, hC_wf, hC_vc, fun x hx => Bool.eq_iff_iff.mpr ?_⟩
  rw [hC_ev x hx, ← List.append_assoc, ← List.append_assoc]
  cases hLx : L x with
  | true => rw [(hspec x hx).1 hLx v hv]; exact iff_of_true rfl rfl
  | false =>
      rw [(hspec x hx).2 hLx u hu]
      exact ⟨fun h => Bool.noConfusion (Option.some.inj h), fun h => Bool.noConfusion h⟩

/-- **Chakaravarthy–Roy `2006` Inclusion (`O_2^p ⊆ P/poly`):** Every physical `InBM_O2P` language
lies in `InPPoly` via compiling `tableauDAG` and hardwiring the input-independent `(u_n, v_n)` pair. -/
theorem inBM_O2P_implies_inPPoly {L : Word → Bool} (h : InBM_O2P L) :
    InPPoly L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine inBM_oblivious_to_inPPoly p 0 c₁ k₁ c₂ k₂ ct kt (fun _ => []) (fun _ => Nat.le_refl 0)
    fun n => ?_
  obtain ⟨u, v, hu, hv, hspec⟩ := hp n
  exact ⟨u, v, hu, hv, fun x hx => by simp only [List.append_nil]; exact hspec x hx⟩

/-- Combined physical `BinaryMachine` inclusion `O_2^p ⊆ S_2^p ∩ P/poly`. -/
theorem inBM_O2P_implies_inBM_S2P_and_inPPoly {L : Word → Bool} (h : InBM_O2P L) :
    InBM_S2P L ∧ InPPoly L :=
  ⟨inBM_O2P_implies_inBM_S2P h, inBM_O2P_implies_inPPoly h⟩

/-! ## Section 2: Unconditional `O_2^p` Collapse Under Karp–Lipton -/

private theorem wordAssignment_ofFn' {m : Nat} (a : FiniteSearch.Assignment m) :
    ConstructiveKarpLipton.wordAssignment (List.ofFn a) = a := by
  funext i
  simp only [ConstructiveKarpLipton.wordAssignment, OracleCircuit.lookup, List.getElem?_ofFn,
    i.isLt, ↓reduceDIte, Option.getD_some]

/-- Oblivious `O_2^p` referee for `SATCertificate.satWord` via downward self-reduction:
Prover supplies a circuit packet `u` covering formula lengths `≤ |x|`. When `satWord x = true`,
an honest length-indexed packet `pkt_n` (depending ONLY on `n = |x|`) extracts a satisfying
assignment against ALL `v`; when `satWord x = false`, NO `u'` can satisfy `x`. -/
def satSelfReduceO2PRel (x u _v : Word) : Bool :=
  match SATCertificate.decodeFormula x with
  | none => false
  | some ⟨_, f⟩ => f.eval (ConstructiveKarpLipton.wordAssignment (circuitSelfReduce (packetCircuits u) f))

private theorem satSlicePacket {c_s k_s : Nat}
    (h_slices : ∀ r : Nat, ∃ C : OracleCircuit.Circuit,
      (OracleCircuit.encode C).length ≤ c_s * (r + 1) ^ k_s ∧
      ComputesSlice C SATCertificate.satWord r)
    (B : Nat) :
    ∃ pkt : Word, pkt.length ≤ (2 * c_s + 3) * (B + 1) ^ (k_s + 1) ∧
      (∀ w : Word, w.length ≤ B → SATCertificate.satWord w = true →
        ∀ v' : Word, satSelfReduceO2PRel w pkt v' = true) ∧
      (∀ w : Word, SATCertificate.satWord w = false →
        ∀ u' v' : Word, satSelfReduceO2PRel w u' v' = false) ∧
      (∀ l < B + 1, ∃ C, (let pcs := packetCircuits pkt; pcs[l]?) = some C ∧
        ComputesSlice C SATCertificate.satWord l) := by
  obtain ⟨Cs, hCs_len, hCs_prop⟩ :=
    ConstructiveKarpLipton.finite_choice_list (B + 1) fun l _ => h_slices l
  have hwf_all : ∀ C ∈ Cs, C.WellFormed := by
    intro C hC; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC; exact (hCs_prop i hi).2.1
  let pkt := encodeCircuitPacket Cs
  have hpkt_len : pkt.length ≤ (2 * c_s + 3) * (B + 1) ^ (k_s + 1) :=
    encodeCircuitPacket_length_le hCs_len fun l hl => (hCs_prop l hl).1
  have hpkt_cs : packetCircuits pkt = Cs := packetCircuits_encodeCircuitPacket hwf_all
  refine ⟨pkt, hpkt_len, fun w hw hsat v' => ?_, fun w hunsat u' _ => ?_, fun l hl => ?_⟩
  · dsimp only [satSelfReduceO2PRel]
    cases hd : SATCertificate.decodeFormula w with
    | none =>
        have hbad : SATCertificate.satWord w = false := by simp only [SATCertificate.satWord, hd]
        rw [hbad] at hsat; exact Bool.noConfusion hsat
    | some nf =>
        rcases nf with ⟨m, f⟩
        have hsat_f : FiniteSearch.sat f = true := by simpa only [SATCertificate.satWord, hd] using hsat
        have hw_enc : w = SATCertificate.encodeFormula f := SATCertificate.decodeFormula_sound hd
        have hf_len : (SATCertificate.encodeFormula f).length ≤ B := by rw [← hw_enc]; exact hw
        rw [hpkt_cs]
        refine circuitSelfReduce_complete Cs f (fun l hl => ?_) hsat_f
        have hl_lt : l < Cs.length := by rw [hCs_len]; exact Nat.lt_of_lt_of_le hl (Nat.le_trans hf_len (Nat.le_succ B))
        exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, (hCs_prop l hl_lt).2⟩
  · dsimp only [satSelfReduceO2PRel]
    cases hd : SATCertificate.decodeFormula w with
    | none => rfl
    | some nf =>
        rcases nf with ⟨m, f⟩
        have hunsat_f : FiniteSearch.sat f = false := by simpa only [SATCertificate.satWord, hd] using hunsat
        cases hev : f.eval (ConstructiveKarpLipton.wordAssignment (circuitSelfReduce (packetCircuits u') f)) with
        | false => simp only [hev]
        | true =>
            have hsat_f : FiniteSearch.sat f = true := (FiniteSearch.sat_iff_satisfiable f).mpr ⟨_, hev⟩
            rw [hsat_f] at hunsat_f; exact Bool.noConfusion hunsat_f
  · have hl_lt : l < Cs.length := by rw [hCs_len]; exact hl
    exact ⟨Cs[l], by rw [hpkt_cs, List.getElem?_eq_getElem hl_lt], (hCs_prop l hl_lt).2⟩

/-- **Choice-Free `SAT ∈ O_2^p` Under `SAT ∈ P/poly` (`satWord_inPolyO2P_of_inPPoly`):**
If `SATCertificate.satWord ∈ InPPoly`, then `SATCertificate.satWord ∈ InPolyO2P`. -/
theorem satWord_inPolyO2P_of_inPPoly (h_sat : InPPoly SATCertificate.satWord) :
    InPolyO2P SATCertificate.satWord := by
  obtain ⟨c_s, k_s, h_slices⟩ := h_sat
  refine ⟨satSelfReduceO2PRel, 2 * c_s + 3, k_s + 1, 0, 0, fun n => ?_⟩
  obtain ⟨pkt, hpkt_len, hT, hF, _⟩ := satSlicePacket h_slices n
  exact ⟨pkt, [], hpkt_len, Nat.zero_le _, fun x hx =>
    ⟨fun hsat v' _ => hT x (Nat.le_of_eq hx) hsat v', fun hunsat u' _ => hF x hunsat u' []⟩⟩

/-- **Chakaravarthy–Roy `2006` (`NP ⊆ P/poly → NP ⊆ O_2^p`):**
Every `SATCertificate.InNP` language belongs to `InPolyO2P` whenever `satWord ∈ P/poly`,
using `SATCertificate.inNP_polyPrimrecReduces_satWord` and an oblivious packet for length
`C_r * (n + 1) ^ d_r`. -/
theorem inNP_implies_inPolyO2P_of_inPPoly_satWord {L : Word → Bool}
    (hL : SATCertificate.InNP L) (h_sat : InPPoly SATCertificate.satWord) :
    InPolyO2P L := by
  obtain ⟨f, C_r, d_r, _, hf_len, hf_eq⟩ := SATCertificate.inNP_polyPrimrecReduces_satWord hL
  obtain ⟨c_s, k_s, h_slices⟩ := h_sat
  let C_wit := (2 * c_s + 3) * (C_r + 1) ^ (k_s + 1)
  let K_wit := d_r * (k_s + 1)
  refine ⟨fun x u v => satSelfReduceO2PRel (f x) u v, C_wit, K_wit, 0, 0, fun n => ?_⟩
  let M_n := C_r * (n + 1) ^ d_r
  obtain ⟨pkt, hpkt_raw, hT, hF, _⟩ := satSlicePacket h_slices M_n
  have h1_d : 1 ≤ (n + 1) ^ d_r := Nat.one_le_pow d_r (n + 1) (Nat.succ_pos n)
  have hM1 : M_n + 1 ≤ (C_r + 1) * (n + 1) ^ d_r := by
    have hexp : (C_r + 1) * (n + 1) ^ d_r = C_r * (n + 1) ^ d_r + (n + 1) ^ d_r := by
      rw [Nat.add_mul, Nat.one_mul]
    dsimp only [M_n]; omega
  have hpkt_len : pkt.length ≤ C_wit * (n + 1) ^ K_wit := by
    calc
      pkt.length ≤ (2 * c_s + 3) * (M_n + 1) ^ (k_s + 1) := hpkt_raw
      _ ≤ (2 * c_s + 3) * ((C_r + 1) * (n + 1) ^ d_r) ^ (k_s + 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM1 (k_s + 1))
      _ = C_wit * (n + 1) ^ K_wit := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  exact ⟨pkt, [], hpkt_len, Nat.zero_le _, fun x hx =>
    ⟨fun hLx v' _ => hT (f x) (by simpa only [hx] using hf_len x) (by rw [← hf_eq x, hLx]) v',
     fun hLx u' _ => hF (f x) (by rw [← hf_eq x, hLx]) u' []⟩⟩

private theorem packet_complete_of_slices' (S : Nat) (pkt₀ : Word)
    (hCs : ∀ l < synthMaxLen (prefixVarCount S) S,
      ∃ C, (let pcs := packetCircuits pkt₀; pcs[l]?) = some C ∧ ComputesSlice C SATCertificate.satWord l) :
    ∀ T' : Word, T'.length = 2 ^ prefixVarCount S →
      wordLexLt T' (firstHardTable (prefixVarCount S) S) = true →
      (synthFormula (prefixVarCount S) S T').eval
        (ConstructiveKarpLipton.wordAssignment
          (circuitSelfReduce (packetCircuits pkt₀) (synthFormula (prefixVarCount S) S T'))) = true := by
  intro T' hlen hlt
  set m := prefixVarCount S
  obtain ⟨_, _, pre, _, hwords, hcov⟩ := firstHardTable_spec (prefixVarCount_spec S).1
  have hsat : FiniteSearch.sat (synthFormula m S T') = true :=
    (FiniteSearch.sat_iff_satisfiable _).mpr
      ((satisfiable_synthFormula_iff m S T').mpr (hcov T' ((mem_prefix_wordsOfLen_iff_wordLexLt hwords hlen).mpr hlt)))
  have hM := encodeFormula_synthFormula_length_le m S T'
  exact circuitSelfReduce_complete (packetCircuits pkt₀) (synthFormula m S T')
    (fun l hl => hCs l (Nat.lt_of_lt_of_le hl hM)) hsat

private theorem packet_complete_of_certified' (S : Nat) (pkt₀ : Word)
    (hCert : checkPacketCertifiedBool (synthMaxLen (prefixVarCount S) S) pkt₀ = true) :
    ∀ T' : Word, T'.length = 2 ^ prefixVarCount S →
      wordLexLt T' (firstHardTable (prefixVarCount S) S) = true →
      (synthFormula (prefixVarCount S) S T').eval
        (ConstructiveKarpLipton.wordAssignment
          (circuitSelfReduce (packetCircuits pkt₀) (synthFormula (prefixVarCount S) S T'))) = true := by
  intro T' hlen hlt
  set m := prefixVarCount S; set M := synthMaxLen m S
  obtain ⟨_, _, pre, _, hwords, hcov⟩ := firstHardTable_spec (prefixVarCount_spec S).1
  obtain ⟨a, ha⟩ := (satisfiable_synthFormula_iff m S T').mpr
    (hcov T' ((mem_prefix_wordsOfLen_iff_wordLexLt hwords hlen).mpr hlt))
  have hf_len : (SATCertificate.encodeFormula (synthFormula m S T')).length ≤ M :=
    encodeFormula_synthFormula_length_le m S T'
  have hz_lt : synthVarCount m S T' < (SATCertificate.encodeFormula (synthFormula m S T')).length := by
    simp only [SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]; omega
  set z_wit : Word := List.ofFn a
  have hz_len : z_wit.length ≤ M := by
    have hz_eq : z_wit.length = synthVarCount m S T' := List.length_ofFn
    omega
  have hpair := (checkPacketCertifiedBool_eq_true_iff M pkt₀).mp hCert
    (SATCertificate.encodeFormula (synthFormula m S T')) z_wit hf_len hz_len
  unfold checkPacketPair at hpair
  rw [SATCertificate.decodeFormula_encodeFormula] at hpair
  have ha_ev : (synthFormula m S T').eval (ConstructiveKarpLipton.wordAssignment z_wit) = true := by
    simpa [z_wit, wordAssignment_ofFn'] using ha
  simp only [hf_len, decide_true, Bool.not_true, Bool.false_or, ha_ev] at hpair; exact hpair

private theorem synthMaxLen_plus_one_le' (c k n : Nat) :
    let S := c * (n + 1) ^ k; let m := prefixVarCount S
    2 * 2 ^ m + 1 ≤ (4 * c + 3) * (n + 1) ^ k ∧
      synthMaxLen m S + 1 ≤ (13000001 * (3 * c + 2) ^ 6) * (n + 1) ^ (6 * k) := by
  intro S m
  let P := (n + 1) ^ k
  have h1n : 1 ≤ P := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
  have hm2 : 2 ^ m ≤ 2 * S + 1 := (prefixVarCount_spec S).2.1
  have h4c3 : 4 * S + 3 ≤ (4 * c + 3) * P := by
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 h1n) _
  have hm2' : 2 ^ m ≤ (2 * c + 1) * P := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.le_trans hm2 (Nat.add_le_add_left h1n _)
  have hsum : S + 2 ^ m + 1 ≤ (3 * c + 2) * P := by
    rw [show 3 * c + 2 = c + (2 * c + 1) + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add_left hm2' S) h1n
  have hpow6 : (S + 2 ^ m + 1) ^ 6 ≤ (3 * c + 2) ^ 6 * (n + 1) ^ (6 * k) := by
    have hp := Nat.pow_le_pow_left hsum 6
    rwa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 6] at hp
  have h1_3c : 1 ≤ (3 * c + 2) ^ 6 * (n + 1) ^ (6 * k) :=
    Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.one_le_pow (6 * k) (n + 1) (Nat.succ_pos n))
  have hM : synthMaxLen m S + 1 ≤ (13000001 * (3 * c + 2) ^ 6) * (n + 1) ^ (6 * k) := by
    unfold synthMaxLen
    rw [Nat.mul_assoc, show (13000001 : Nat) = 13000000 + 1 from rfl, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left 13000000 hpow6) h1_3c
  refine ⟨Nat.le_trans ?_ h4c3, hM⟩
  calc 2 * 2 ^ m + 1 ≤ 2 * (2 * S + 1) + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 hm2)
    _ = 4 * S + 3 := by omega

private theorem pow_le_kannan_exp' (n k r add1 : Nat) :
    (n + 1) ^ k ≤ (n + 1) ^ (6 * k * (r + 1) + add1) := by
  refine Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_trans ?_ (Nat.le_add_right _ _))
  rw [Nat.mul_right_comm 6 k (r + 1)]
  exact Nat.le_mul_of_pos_left k (Nat.mul_pos (Nat.succ_pos 5) (Nat.succ_pos r))

/-- **Karp–Lipton Collapse for `kannanHardLang` (`[propext, Quot.sound]`):**
Because the winning `tableDuelRel` move `encodePair (firstHardTable m S) pkt₀` depends only on
`n = x.length` (and not on `x`), `InPPoly SATCertificate.satWord` collapses `kannanHardLang c k`
all the way down to oblivious symmetric alternation `InPolyO2P` (`Classical.choice`-free). -/
theorem kannanHardLang_inPolyO2P_of_inPPoly_satWord (c k : Nat)
    (h_sat : InPPoly SATCertificate.satWord) :
    InPolyO2P (kannanHardLang c k) := by
  obtain ⟨c_s, k_s, h_slices⟩ := h_sat
  let A := 13000001 * (3 * c + 2) ^ 6
  let C_wit := (4 * c + 3) + (2 * c_s + 3) * A ^ (k_s + 1)
  let K_wit := 6 * k * (k_s + 1)
  refine ⟨fun x u v => tableDuelRel (c * (x.length + 1) ^ k) x u v, C_wit, K_wit, C_wit, K_wit, ?_⟩
  intro n
  let S := c * (n + 1) ^ k
  let m := prefixVarCount S
  let M := synthMaxLen m S
  obtain ⟨pkt₀, hpkt_len, _, _, hSlices⟩ := satSlicePacket h_slices M
  have hComp := packet_complete_of_slices' S pkt₀ fun l hl => hSlices l (Nat.lt_succ_of_lt hl)
  let T_hard := firstHardTable m S
  have hT_len : T_hard.length = 2 ^ m := (firstHardTable_spec (prefixVarCount_spec S).1).1
  obtain ⟨h2m, hM_le⟩ := synthMaxLen_plus_one_le' c k n
  have h2m' : 2 * 2 ^ m + 1 ≤ (4 * c + 3) * (n + 1) ^ k := h2m
  have hM_le' : M + 1 ≤ A * (n + 1) ^ (6 * k) := hM_le
  have hMk : (M + 1) ^ (k_s + 1) ≤ A ^ (k_s + 1) * (n + 1) ^ K_wit := by
    have hp := Nat.pow_le_pow_left hM_le' (k_s + 1); rwa [Nat.mul_pow, ← Nat.pow_mul] at hp
  have hnk : (n + 1) ^ k ≤ (n + 1) ^ K_wit := pow_le_kannan_exp' n k k_s 0
  have hu_len : (encodePair T_hard pkt₀).length ≤ C_wit * (n + 1) ^ K_wit := by
    have hp1 := Nat.mul_le_mul_left (4 * c + 3) hnk
    have hp2 : (2 * c_s + 3) * (M + 1) ^ (k_s + 1) ≤ ((2 * c_s + 3) * A ^ (k_s + 1)) * (n + 1) ^ K_wit := by
      have hm := Nat.mul_le_mul_left (2 * c_s + 3) hMk; rwa [← Nat.mul_assoc] at hm
    calc (encodePair T_hard pkt₀).length = 2 * T_hard.length + pkt₀.length + 1 := encodePair_length T_hard pkt₀
      _ = (2 * 2 ^ m + 1) + pkt₀.length := by rw [hT_len, Nat.add_right_comm]
      _ ≤ (4 * c + 3) * (n + 1) ^ K_wit + ((2 * c_s + 3) * A ^ (k_s + 1)) * (n + 1) ^ K_wit :=
          Nat.add_le_add (Nat.le_trans h2m' hp1) (Nat.le_trans hpkt_len hp2)
      _ = C_wit * (n + 1) ^ K_wit := by
          dsimp only [C_wit]; rw [Nat.add_mul (4 * c + 3) ((2 * c_s + 3) * A ^ (k_s + 1))]
  refine ⟨encodePair T_hard pkt₀, encodePair T_hard pkt₀, hu_len, hu_len, fun x hx => ?_⟩
  have hspec := tableDuelRel_spec_of_complete S x pkt₀ hComp
  have hlang : kannanHardLang c k x = evalTable m T_hard (x.take m) := by dsimp only [kannanHardLang]; rw [hx]
  dsimp only; rw [hlang, hx]
  exact ⟨fun ht v' _ => hspec.1 ht v', fun hf u' _ => hspec.2 hf u'⟩

/-- **Karp–Lipton Collapse to `O_2^p` (`[propext, Quot.sound]`):**
Under `InPPoly SATCertificate.satWord`, both `satWord` and every `kannanHardLang c k` fall into
oblivious symmetric alternation `InPolyO2P`. -/
theorem o2p_collapse_under_karp_lipton (h_sat : InPPoly SATCertificate.satWord) :
    InPolyO2P SATCertificate.satWord ∧ ∀ c k : Nat, InPolyO2P (kannanHardLang c k) :=
  ⟨satWord_inPolyO2P_of_inPPoly h_sat, fun c k => kannanHardLang_inPolyO2P_of_inPPoly_satWord c k h_sat⟩

/-- **A.e. `O_2^p` Hardness Branch (`[propext, Quot.sound]`):** Whenever `SATCertificate.satWord ∈ P/poly`,
`kannanHardLang c k ∈ InPolyO2P` and fails `SIZE(c * (n + 1)^k)` almost everywhere (`n ≥ 2^(c+k+5)`). -/
theorem o2p_kannan_ae_if_satWord_poly (c k : Nat) (h_sat : InPPoly SATCertificate.satWord) :
    InPolyO2P (kannanHardLang c k) ∧
      ∀ n : Nat, 2 ^ (c + k + 5) ≤ n → ¬HasCircuitOfBitSize (kannanHardLang c k) n (c * (n + 1) ^ k) :=
  ⟨kannanHardLang_inPolyO2P_of_inPPoly_satWord c k h_sat, fun _ hn => kannanHardLang_not_size_ae c k hn⟩

/-- **Double-Negation Constructive Dichotomy (`[propext, Quot.sound]`):** Zero-`LEM` / zero-`choice`
form of the Chakaravarthy–Roy `2006` dichotomy. -/
theorem o2p_kannan_double_neg_dichotomy (c k : Nat) :
    ¬¬((¬InPPoly SATCertificate.satWord) ∨
        (InPolyO2P (kannanHardLang c k) ∧
          ∀ n : Nat, 2 ^ (c + k + 5) ≤ n →
            ¬HasCircuitOfBitSize (kannanHardLang c k) n (c * (n + 1) ^ k))) := by
  intro hnot
  apply hnot
  refine Or.inl fun hsat => hnot (Or.inr (o2p_kannan_ae_if_satWord_poly c k hsat))

/-- Lift `varCount` of a well-formed circuit to `n ≥ C.varCount` without changing gates. -/
def liftVarCount (n : Nat) (C : OracleCircuit.Circuit) : OracleCircuit.Circuit :=
  ⟨n, C.gates, C.output⟩

/-- Lifting a circuit's declared `varCount` to `n ≥ C.varCount` preserves well-formedness. -/
theorem liftVarCount_wellFormed {n : Nat} {C : OracleCircuit.Circuit}
    (hwf : C.WellFormed) (hle : C.varCount ≤ n) : (liftVarCount n C).WellFormed := by
  refine ⟨hwf.1, fun ⟨i, hi⟩ => ?_⟩
  have hv := hwf.2 ⟨i, hi⟩
  change OracleCircuit.Gate.valid C.varCount i C.gates[i] = true at hv
  dsimp only [liftVarCount]
  cases hg : C.gates[i] with
  | input u =>
      rw [hg] at hv
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv ⊢
      exact Nat.lt_of_lt_of_le hv hle
  | falsum | verum | neg _ | conj _ _ | oracle _ =>
      rw [hg] at hv
      exact hv

/-- Lifting `varCount` to `n` increases the encoded bit-length of `C` by at most `n`. -/
theorem encode_liftVarCount_length_le (n : Nat) (C : OracleCircuit.Circuit) :
    (OracleCircuit.encode (liftVarCount n C)).length ≤ (OracleCircuit.encode C).length + n := by
  simp only [OracleCircuit.encode, liftVarCount, List.length_append, OracleCircuit.unary_length]
  omega

/-- Evaluating `liftVarCount n C` on `x` depends only on the prefix `x.take m` where `m = C.varCount`. -/
theorem evalPure_liftVarCount {n m : Nat} {C : OracleCircuit.Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = m) (x : Word) :
    evalPure (liftVarCount n C) x = evalPure C (x.take m) := by
  have hinputs : ∀ g ∈ C.gates, ∀ u, g = OracleCircuit.Gate.input u → u < m := by
    intro g hg u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hv := hwf.2 ⟨i, hi⟩
    rw [hu, hvc] at hv
    simpa only [OracleCircuit.Gate.valid, decide_eq_true_eq] using hv
  have hgs : ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      (∀ g ∈ gs, ∀ u, g = OracleCircuit.Gate.input u → u < m) →
      OracleCircuit.evalGates emptyOracle x gs acc = OracleCircuit.evalGates emptyOracle (x.take m) gs acc := by
    intro gs; induction gs with
    | nil => intro _ _; rfl
    | cons g tl ih =>
        intro acc hg
        have hg0 : g.eval emptyOracle x acc = g.eval emptyOracle (x.take m) acc := by
          cases g with
          | input u =>
              simp only [OracleCircuit.Gate.eval, OracleCircuit.lookup,
                List.getElem?_take_of_lt (hg (.input u) List.mem_cons_self u rfl)]
          | falsum | verum | neg _ | conj _ _ | oracle _ => rfl
        simp only [OracleCircuit.evalGates, hg0]
        exact ih _ fun y hy => hg y (List.mem_cons_of_mem _ hy)
  simp only [evalPure, OracleCircuit.evaluate, liftVarCount, hgs C.gates [] hinputs]

/-- Unconditional upper bound: for every `c, k : Nat`, `kannanHardLang c k` belongs to `InPPoly`
(at a higher polynomial exponent `max (4*k) 1`) while failing `SIZE(c * (n + 1)^k)` almost everywhere,
matching `O_2^p ⊆ P/poly`. -/
theorem kannanHardLang_inPPoly (c k : Nat) : InPPoly (kannanHardLang c k) := by
  let N₀ := 2 ^ (c + k + 5); let C_big := 3200 * (c + 1) ^ 4 + 1; let K_big := max (4 * k) 1
  refine eventually_size_implies_inPPoly (c := C_big) (k := K_big) (N₀ := N₀) fun n hn => ?_
  have hN1 : 1 ≤ n + 1 := Nat.succ_pos n
  let S := c * (n + 1) ^ k; let m := prefixVarCount S
  have hm_le : m ≤ n := prefixVarCount_poly_le_of_ge c k hn
  let T_hard := firstHardTable m S; let targets := (wordsOfLen m).filter (evalTable m T_hard)
  have ht_w : ∀ w ∈ targets, w.length = m := fun w hw => (mem_wordsOfLen_iff m w).mp (List.mem_filter.mp hw).1
  let C₀ := wordListMatchCircuit m targets; let C := liftVarCount n C₀
  have hwf₀ : C₀.WellFormed := wordListMatchCircuit_wellFormed m targets ht_w
  have h2m : 2 ^ m ≤ 2 * S + 1 := (prefixVarCount_spec S).2.1
  have ht_len : targets.length ≤ 2 * S + 1 := by
    have h1 := List.length_filter_le (evalTable m T_hard) (wordsOfLen m)
    rw [wordsOfLen_length] at h1; exact Nat.le_trans h1 h2m
  have hm_b : m ≤ 2 * S + 1 := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h2m
  have hlen₀ : (OracleCircuit.encode C₀).length ≤ 200 * (2 * S + 2) ^ 4 := by
    have hpow4 : (2 * S + 2) ^ 4 = (2 * S + 2) ^ 2 * (2 * S + 2) ^ 2 := by rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]
    calc (OracleCircuit.encode C₀).length ≤ 200 * (targets.length + 1) ^ 2 * (m + 1) ^ 2 := wordListMatchCircuit_length_le m targets ht_w
      _ ≤ 200 * (2 * S + 2) ^ 2 * (2 * S + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left (Nat.succ_le_succ ht_len) 2))
          (Nat.pow_le_pow_left (Nat.succ_le_succ hm_b) 2)
      _ = 200 * (2 * S + 2) ^ 4 := by rw [Nat.mul_assoc, hpow4]
  have h2S2 : 2 * S + 2 ≤ 2 * ((c + 1) * (n + 1) ^ k) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.one_le_pow k (n + 1) hN1)) (2 * S)
  have hS4 : 200 * (2 * S + 2) ^ 4 ≤ 3200 * (c + 1) ^ 4 * (n + 1) ^ (4 * k) := by
    have hp := Nat.pow_le_pow_left h2S2 4
    rw [Nat.mul_pow 2, Nat.mul_pow (c + 1), ← Nat.pow_mul, Nat.mul_comm k 4] at hp
    calc 200 * (2 * S + 2) ^ 4 ≤ 200 * (16 * ((c + 1) ^ 4 * (n + 1) ^ (4 * k))) := Nat.mul_le_mul_left 200 hp
      _ = 3200 * (c + 1) ^ 4 * (n + 1) ^ (4 * k) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hnk4 : (n + 1) ^ (4 * k) ≤ (n + 1) ^ K_big := Nat.pow_le_pow_right hN1 (Nat.le_max_left _ _)
  have hn_le : n ≤ (n + 1) ^ K_big := by
    have h1 := Nat.pow_le_pow_right hN1 (Nat.le_max_right (4 * k) 1)
    rw [Nat.pow_one] at h1; exact Nat.le_trans (Nat.le_succ n) h1
  have hC_len : (OracleCircuit.encode C).length ≤ C_big * (n + 1) ^ K_big := by
    have h1 := Nat.le_trans (encode_liftVarCount_length_le n C₀) (Nat.add_le_add_right (Nat.le_trans hlen₀ hS4) n)
    have h2 := Nat.add_le_add (Nat.mul_le_mul_left (3200 * (c + 1) ^ 4) hnk4) hn_le
    rw [show C_big * (n + 1) ^ K_big = 3200 * (c + 1) ^ 4 * (n + 1) ^ K_big + (n + 1) ^ K_big by
      dsimp only [C_big]; rw [Nat.add_mul, Nat.one_mul]]
    exact Nat.le_trans h1 h2
  refine ⟨C, hC_len, liftVarCount_wellFormed hwf₀ hm_le, rfl, fun x hx => ?_⟩
  rw [evalPure_liftVarCount (m := m) hwf₀ rfl x]
  have htk : (x.take m).length = m := List.length_take.trans (Nat.min_eq_left (hx ▸ hm_le))
  dsimp only [C₀]; rw [wordListMatchCircuit_evalPure m targets ht_w htk]; dsimp only [kannanHardLang]; rw [hx]
  change decide (x.take m ∈ targets) = evalTable m T_hard (x.take m)
  refine if hev : evalTable m T_hard (x.take m) = true then ?_ else ?_
  · rw [hev, decide_eq_true (List.mem_filter.mpr ⟨(mem_wordsOfLen_iff m _).mpr htk, hev⟩)]
  · have hf : evalTable m T_hard (x.take m) = false := Bool.eq_false_iff.mpr hev
    have hnot : x.take m ∉ targets := fun hm => Bool.noConfusion ((List.mem_filter.mp hm).2.symm.trans hf)
    simp only [hnot, decide_false, hf]

/-- **Exact Chakaravarthy–Roy `2006` Dichotomy (`satWord ∉ P/poly` vs. `O_2^p ⊄ SIZE(c(n+1)^k)`):**
Either `SATCertificate.satWord ∉ P/poly`, OR `kannanHardLang c k ∈ InPolyO2P` and fails
`SIZE(c * (n + 1)^k)` almost everywhere (`n ≥ 2^(c+k+5)`). -/
theorem o2p_vs_satWord_dichotomy (c k : Nat) :
    (¬InPPoly SATCertificate.satWord) ∨
      (InPolyO2P (kannanHardLang c k) ∧
        ∀ n : Nat, 2 ^ (c + k + 5) ≤ n →
          ¬HasCircuitOfBitSize (kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  by_cases h_sat : InPPoly SATCertificate.satWord
  · exact Or.inr (o2p_kannan_ae_if_satWord_poly c k h_sat)
  · exact Or.inl h_sat

/-- **Exact Chakaravarthy–Roy `2006` `NP` vs. `O_2^p` Dichotomy (`o2p_vs_np_dichotomy`):**
For every `c, k : Nat`, either `NP ⊄ P/poly` (witnessed by `SATCertificate.satWord`), OR
`kannanHardLang c k ∈ InPolyO2P` and fails `SIZE(c * (n + 1)^k)` almost everywhere. -/
theorem o2p_vs_np_dichotomy (c k : Nat) :
    (∃ L : Word → Bool, SATCertificate.InNP L ∧ ¬InPPoly L) ∨
      (InPolyO2P (kannanHardLang c k) ∧
        ∀ n : Nat, 2 ^ (c + k + 5) ≤ n →
          ¬HasCircuitOfBitSize (kannanHardLang c k) n (c * (n + 1) ^ k)) := by
  rcases o2p_vs_satWord_dichotomy c k with hNotSat | hO2P
  · exact Or.inl ⟨SATCertificate.satWord, OptimalProofSystems.inNP_satWord, hNotSat⟩
  · exact Or.inr hO2P

/-- Under `P = NP` (`InP SATCertificate.satWord`), `InPolyO2P` unconditionally separates from
every fixed polynomial circuit bound `SIZE(c * (n + 1)^k)` almost everywhere. -/
theorem o2p_kannan_conditional_on_p_eq_np (c k : Nat) (hP : SATCertificate.InP SATCertificate.satWord) :
    InPolyO2P (kannanHardLang c k) ∧
      ∀ n : Nat, 2 ^ (c + k + 5) ≤ n →
        ¬HasCircuitOfBitSize (kannanHardLang c k) n (c * (n + 1) ^ k) :=
  o2p_kannan_ae_if_satWord_poly c k (inP_implies_inPPoly hP)

/-! ## Section 3: Constructive Finite-Window `O_2^p` Dichotomy & 1-Bit Advice -/

/-- Upgrading the `fixedTableDuelLang` slice theorem to `InPolyO2P` (`Classical.choice`-free):
because `(firstHardTable m S, pkt₀)` is independent of `x`, `fixedTableDuelLang S ∈ InPolyO2P`. -/
theorem fixedTableDuelLang_inPolyO2P_of_slices (S : Nat) (pkt₀ : Word)
    (hCs : ∀ l < synthMaxLen (prefixVarCount S) S,
      ∃ C, (let pcs := packetCircuits pkt₀; pcs[l]?) = some C ∧ ComputesSlice C SATCertificate.satWord l) :
    InPolyO2P (fixedTableDuelLang S) := by
  have hComp := packet_complete_of_slices' S pkt₀ hCs
  set m := prefixVarCount S
  set T_hard := firstHardTable m S
  set u₀ := encodePair T_hard pkt₀
  set B := u₀.length
  refine ⟨fun x u v => tableDuelRel S x u v, B, 0, B, 0, fun n => ?_⟩
  have hB : u₀.length ≤ B * (n + 1) ^ 0 := by rw [Nat.pow_zero, Nat.mul_one]
  refine ⟨u₀, u₀, hB, hB, fun x _ => ?_⟩
  have hspec := tableDuelRel_spec_of_complete S x pkt₀ hComp
  exact ⟨fun ht v' _ => hspec.1 ht v', fun hf u' _ => hspec.2 hf u'⟩

private def findFailSlice' (P : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | l :: ls => if P l then some l else findFailSlice' P ls

private theorem findFailSlice'_eq_some {P : Nat → Bool} : ∀ {ls : List Nat} {l : Nat},
    findFailSlice' P ls = some l → l ∈ ls ∧ P l = true
  | [], _, h => by cases h
  | a :: ls, l, h => by
      simp only [findFailSlice'] at h
      cases hPa : P a with
      | true =>
          simp only [hPa, ↓reduceIte, Option.some.injEq] at h; subst h
          exact ⟨List.mem_cons.mpr (Or.inl rfl), hPa⟩
      | false =>
          simp only [hPa, Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hm, hPl⟩ := findFailSlice'_eq_some h
          exact ⟨List.mem_cons.mpr (Or.inr hm), hPl⟩

private theorem findFailSlice'_eq_none {P : Nat → Bool} : ∀ {ls : List Nat},
    findFailSlice' P ls = none → ∀ l ∈ ls, P l = false
  | [], _, _ => fun hl => by cases hl
  | a :: ls, h, l => by
      simp only [findFailSlice'] at h
      cases hPa : P a with
      | true => simp only [hPa, ↓reduceIte] at h; cases h
      | false =>
          simp only [hPa, Bool.false_eq_true, ↓reduceIte] at h
          intro hl; rcases List.mem_cons.mp hl with rfl | hl
          · exact hPa
          · exact findFailSlice'_eq_none h l hl

/-- Computable search for a `SATCertificate.satWord` circuit-size counterexample in `[N₀, M₀)`. -/
def o2pWindowCounterexample? (c k N₀ : Nat) : Option Nat :=
  let n₀ := windowTargetLen c k N₀; let S₀ := c * (n₀ + 1) ^ k
  findFailSlice' (fun l => decide (N₀ ≤ l) && !hasCircuitBool SATCertificate.satWord l (c * (l + 1) ^ k))
    (List.range (synthMaxLen (prefixVarCount S₀) S₀))

/-- **Constructive Finite-Window `O_2^p` Dichotomy (100% `Classical.choice`-free & zero-`LEM`):**
Without `Classical.em` or `Classical.choice`, `o2pWindowCounterexample? c k N₀` computably resolves
every finite window `[N₀, M₀)` into either an explicit slice `l ∈ [N₀, M₀)` where `satWord` fails
`SIZE(c * (l + 1)^k)`, OR an explicit circuit packet certifying `InPolyO2P (fixedTableDuelLang S₀)`
with `¬HasCircuitOfBitSize (fixedTableDuelLang S₀) n₀ S₀`. -/
theorem constructive_o2p_finite_window_dichotomy (c k N₀ : Nat) :
    let n₀ := windowTargetLen c k N₀; let S₀ := c * (n₀ + 1) ^ k
    let M₀ := synthMaxLen (prefixVarCount S₀) S₀
    (∃ l : Nat, N₀ ≤ l ∧ l < M₀ ∧ ¬HasCircuitOfBitSize SATCertificate.satWord l (c * (l + 1) ^ k)) ∨
    (InPolyO2P (fixedTableDuelLang S₀) ∧ N₀ ≤ n₀ ∧
      ¬HasCircuitOfBitSize (fixedTableDuelLang S₀) n₀ (c * (n₀ + 1) ^ k)) := by
  let n₀ := windowTargetLen c k N₀; let S₀ := c * (n₀ + 1) ^ k
  let M₀ := synthMaxLen (prefixVarCount S₀) S₀
  cases hce : o2pWindowCounterexample? c k N₀ with
  | some l =>
      obtain ⟨hl_mem, hcond⟩ := findFailSlice'_eq_some hce
      simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl_mem hcond
      refine Or.inl ⟨l, hcond.1, hl_mem, fun hhas => ?_⟩
      rw [(hasCircuitBool_eq_true_iff SATCertificate.satWord l (c * (l + 1) ^ k)).mpr hhas] at hcond
      exact Bool.noConfusion hcond.2
  | none =>
      have hnone := findFailSlice'_eq_none hce
      have h_all : ∀ l < M₀, ∃ C, ComputesSlice C SATCertificate.satWord l := fun l hl => by
        refine if hN : N₀ ≤ l then ?_ else
          ⟨truthTableCircuit SATCertificate.satWord l, truthTableCircuit_computesSlice SATCertificate.satWord l⟩
        have hf := hnone l (List.mem_range.mpr hl)
        simp only [hN, decide_true, Bool.true_and, Bool.not_eq_false'] at hf
        obtain ⟨C, _, hcs⟩ := (hasCircuitBool_eq_true_iff SATCertificate.satWord l (c * (l + 1) ^ k)).mp hf
        exact ⟨C, hcs⟩
      obtain ⟨Cs, hCs_len, hCs_prop⟩ := ConstructiveKarpLipton.finite_choice_list M₀ h_all
      have hwf_all : ∀ C ∈ Cs, C.WellFormed := fun C hC => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC; exact (hCs_prop i hi).1
      let pkt₀ := encodeCircuitPacket Cs
      have hO2P : InPolyO2P (fixedTableDuelLang S₀) :=
        fixedTableDuelLang_inPolyO2P_of_slices S₀ pkt₀ fun l hl => by
          have hlt : l < Cs.length := by rw [hCs_len]; exact hl
          exact ⟨Cs[l], by dsimp only; rw [packetCircuits_encodeCircuitPacket hwf_all, List.getElem?_eq_getElem hlt], hCs_prop l hlt⟩
      exact Or.inr ⟨hO2P, Nat.le_max_left N₀ _, fixedTableDuelLang_not_size c k N₀⟩

/-! ### 1-Bit Advice Hierarchy (`NP / 1`, `O_2^p / 1`, `S_2^p / 1`) & Interpolation -/

/-- Polynomial-witness `NP / 1`: `NP` augmented with 1 bit of length-indexed advice `a : Nat → Bool`. -/
def InPolyNP_Advice1 (L : Word → Bool) : Prop :=
  ∃ (V : Bool → Word → Word → Bool) (a : Nat → Bool) (c k : Nat),
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ k ∧ V (a x.length) x w = true

/-- Polynomial-witness `O_2^p / 1`: oblivious symmetric alternation with 1 bit of advice `a : Nat → Bool`. -/
def InPolyO2P_Advice1 (L : Word → Bool) : Prop :=
  ∃ (R : Bool → Word → Word → Word → Bool) (a : Nat → Bool) (c₁ k₁ c₂ k₂ : Nat),
    ∀ n : Nat,
      ∃ u v : Word,
        u.length ≤ c₁ * (n + 1) ^ k₁ ∧
        v.length ≤ c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R (a n) x u v' = true) ∧
          (L x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R (a n) x u' v = false)

/-- Physical `BinaryMachine` `NP / 1` (`x ++ [a |x|] ++ w`). -/
def InBM_NP_Advice1 (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (a : Nat → Bool) (cw kw ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length = cw * (x.length + 1) ^ kw ∧
        BinaryMachine.evaluate p (x ++ [a x.length] ++ w) (ct * (x.length + 1) ^ kt) = some true

/-- Physical `BinaryMachine` `S_2^p / 1` (`x ++ [a |x|] ++ u ++ v`). -/
def InBM_S2P_Advice1 (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (a : Nat → Bool) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ x : Word,
      (L x = true →
        ∃ u : Word, u.length = c₁ * (x.length + 1) ^ k₁ ∧
          ∀ v : Word, v.length = c₂ * (x.length + 1) ^ k₂ →
            BinaryMachine.evaluate p (x ++ [a x.length] ++ u ++ v) (ct * (x.length + 1) ^ kt) = some true) ∧
      (L x = false →
        ∃ v : Word, v.length = c₂ * (x.length + 1) ^ k₂ ∧
          ∀ u : Word, u.length = c₁ * (x.length + 1) ^ k₁ →
            BinaryMachine.evaluate p (x ++ [a x.length] ++ u ++ v) (ct * (x.length + 1) ^ kt) = some false)

/-- Physical `BinaryMachine` `O_2^p / 1` (`x ++ [a n] ++ u ++ v`). -/
def InBM_O2P_Advice1 (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (a : Nat → Bool) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ n : Nat,
      ∃ u v : Word,
        u.length = c₁ * (n + 1) ^ k₁ ∧
        v.length = c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true →
            ∀ v' : Word, v'.length = c₂ * (n + 1) ^ k₂ →
              BinaryMachine.evaluate p (x ++ [a n] ++ u ++ v') (ct * (n + 1) ^ kt) = some true) ∧
          (L x = false →
            ∀ u' : Word, u'.length = c₁ * (n + 1) ^ k₁ →
              BinaryMachine.evaluate p (x ++ [a n] ++ u' ++ v) (ct * (n + 1) ^ kt) = some false)

/-- Every advice-free `InPolyNP` language lies in `InPolyNP_Advice1` via constant `false` advice. -/
theorem inPolyNP_implies_inPolyNP_Advice1 {L : Word → Bool} (h : InPolyNP L) :
    InPolyNP_Advice1 L := by
  rcases h with ⟨V, c, k, hV⟩
  exact ⟨fun _ => V, fun _ => false, c, k, hV⟩

/-- Every advice-free `InPolyO2P` language lies in `InPolyO2P_Advice1` via constant `false` advice. -/
theorem inPolyO2P_implies_inPolyO2P_Advice1 {L : Word → Bool} (h : InPolyO2P L) :
    InPolyO2P_Advice1 L := by
  rcases h with ⟨R, c₁, k₁, c₂, k₂, hR⟩
  exact ⟨fun _ => R, fun _ => false, c₁, k₁, c₂, k₂, hR⟩

/-- Choice-free inclusion `NP / 1 ⊆ S_2^p / 1`. -/
theorem inPolyNP_Advice1_implies_inPolyS2P_Advice1 {L : Word → Bool} (h : InPolyNP_Advice1 L) :
    InPolyS2P_Advice1 L := by
  rcases h with ⟨V, a, c, k, hV⟩
  refine ⟨fun b x u _ => V b x u, a, c, k, 0, 0, fun x => ⟨?_, ?_⟩⟩
  · intro hLx
    obtain ⟨w, hw, htrue⟩ := (hV x).mp hLx
    exact ⟨w, hw, fun _ _ => htrue⟩
  · intro hLx
    refine ⟨[], Nat.zero_le _, fun u hu => ?_⟩
    cases hval : V (a x.length) x u with
    | false => simp only [hval]
    | true =>
        have hLx_t := (hV x).mpr ⟨u, hu, hval⟩
        rw [hLx] at hLx_t
        exact Bool.noConfusion hLx_t

/-- Choice-free inclusion `O_2^p / 1 ⊆ S_2^p / 1`. -/
theorem inPolyO2P_Advice1_implies_inPolyS2P_Advice1 {L : Word → Bool} (h : InPolyO2P_Advice1 L) :
    InPolyS2P_Advice1 L := by
  rcases h with ⟨R, a, c₁, k₁, c₂, k₂, hR⟩
  refine ⟨R, a, c₁, k₁, c₂, k₂, fun x => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hR x.length
  exact ⟨fun hLx => ⟨u, hu, (hspec x rfl).1 hLx⟩,
    fun hLx => ⟨v, hv, (hspec x rfl).2 hLx⟩⟩

/-- Choice-free `O_2^p / 1 ⊆ P/poly` for any `InPolyO2P_Advice1` referee `R` computed on
`([a n] ++ x ++ u ++ v)` by polynomial-size circuits. -/
theorem inPolyO2P_Advice1_of_circuitRef_implies_inPPoly {L : Word → Bool}
    {R : Bool → Word → Word → Word → Bool} {a : Nat → Bool} {c₁ k₁ c₂ k₂ : Nat}
    (hO2P : ∀ n : Nat,
      ∃ u v : Word,
        u.length ≤ c₁ * (n + 1) ^ k₁ ∧
        v.length ≤ c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R (a n) x u v' = true) ∧
          (L x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R (a n) x u' v = false))
    {cr kr : Nat}
    (hCirc : ∀ n m₁ m₂ : Nat, m₁ ≤ c₁ * (n + 1) ^ k₁ → m₂ ≤ c₂ * (n + 1) ^ k₂ →
      ∃ C : OracleCircuit.Circuit,
        (OracleCircuit.encode C).length ≤ cr * (n + 1) ^ kr ∧
        C.WellFormed ∧ C.varCount = n + 1 + m₁ + m₂ ∧
        ∀ b : Bool, ∀ x u v : Word, x.length = n → u.length = m₁ → v.length = m₂ →
          evalPure C (x ++ [b] ++ u ++ v) = R b x u v) :
    InPPoly L := by
  refine ⟨cr, kr, fun n => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hO2P n
  obtain ⟨C, hC_len, hC_wf, hC_vc, hC_ev⟩ := hCirc n u.length v.length hu hv
  let tail := [a n] ++ u ++ v
  let C' := hardwireTail n tail C
  refine ⟨C', Nat.le_trans (encode_hardwireTail_length_le tail (hC_vc ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))) hC_len,
    hardwireTail_wellFormed hC_wf, rfl, fun x hx => ?_⟩
  rw [evalPure_hardwireTail tail C hx]
  have happ : x ++ tail = x ++ [a n] ++ u ++ v := by
    simp only [tail, List.append_assoc]
  rw [happ, hC_ev (a n) x u v hx rfl rfl]
  cases hLx : L x with
  | true => exact (hspec x hx).1 hLx v hv
  | false => exact (hspec x hx).2 hLx u hu

/-- Paired oblivious referee for `singleKannanLang c k`: packs `(u_sat, u_duel)` into `u` and
`(v_sat, v_duel)` into `v` so one single `(u_n, v_n)` pair serves BOTH `false :: y` (`satWord`)
and `true :: y` (`tableDuelRel`) at length `n = |y| + 1`. -/
def singleKannanO2PRel (c k : Nat) (a : Bool) (x u v : Word) : Bool :=
  match x with
  | [] => false
  | false :: y =>
      match decodePair u with
      | none => false
      | some (u_sat, _) => satSelfReduceO2PRel y u_sat v
  | true :: y =>
      if a then
        match decodePair u with
        | none => false
        | some (_, u_duel) =>
            match decodePair v with
            | none => tableDuelRel (c * (y.length + 1 + 1) ^ k) y u_duel []
            | some (_, v_duel) => tableDuelRel (c * (y.length + 1 + 1) ^ k) y u_duel v_duel
      else false

private theorem encodePair_budget_le {C_sat K_sat C_duel K_duel N : Nat} (hN : 1 ≤ N)
    {pkt u : Word} (hpkt : pkt.length ≤ C_sat * N ^ max K_sat K_duel)
    (hu : u.length ≤ C_duel * N ^ K_duel) :
    (encodePair pkt u).length ≤ (2 * C_sat + C_duel + 1) * N ^ max K_sat K_duel ∧
      (encodePair [] u).length ≤ (C_duel + 1) * N ^ K_duel := by
  have h1M : 1 ≤ N ^ max K_sat K_duel := Nat.one_le_pow _ N hN
  have h1D : 1 ≤ N ^ K_duel := Nat.one_le_pow K_duel N hN
  have huM : u.length ≤ C_duel * N ^ max K_sat K_duel :=
    Nat.le_trans hu (Nat.mul_le_mul_left C_duel (Nat.pow_le_pow_right hN (Nat.le_max_right _ _)))
  refine ⟨?_, ?_⟩
  · rw [encodePair_length, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 C_sat]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hpkt) huM) h1M
  · rw [encodePair_length, List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add hu h1D

/-- **`singleKannanLang c k ∈ O_2^p / 1` under `SAT ∈ P/poly` (`[propext, Quot.sound]`):**
Tightens `singleKannanLang_inPolyS2P_Advice1` from `S_2^p / 1` down to oblivious `O_2^p / 1`
whenever `satWord ∈ P/poly`. -/
theorem singleKannanLang_inPolyO2P_Advice1_of_inPPoly_satWord (c k : Nat)
    (h_sat : InPPoly SATCertificate.satWord) :
    InPolyO2P_Advice1 (singleKannanLang c k) := by
  obtain ⟨c_s, k_s, h_slices⟩ := h_sat
  let A := 13000001 * (3 * c + 2) ^ 6
  let C_duel := (4 * c + 3) + 3 * A ^ (k + 1)
  let K_duel := 6 * k * (k + 1) + 1
  let C_sat := 2 * c_s + 3
  let K_sat := k_s + 1
  let C_tot := 2 * C_sat + C_duel + 1
  let K_tot := max K_sat K_duel
  refine ⟨singleKannanO2PRel c k, singleKannanAdviceBit c k, C_tot, K_tot, C_duel + 1, K_duel, fun n => ?_⟩
  cases n with
  | zero =>
      refine ⟨[], [], Nat.zero_le _, Nat.zero_le _, fun x hx => ?_⟩
      have hx0 := List.eq_nil_of_length_eq_zero hx; subst hx0
      exact ⟨fun h => False.elim (Bool.noConfusion h), fun _ _ _ => rfl⟩
  | succ m_y =>
      have hN1 : 1 ≤ m_y + 1 + 1 := Nat.succ_pos _
      obtain ⟨pkt_sat, hpkt_sat_len, hSatT, hSatF, _⟩ := satSlicePacket h_slices m_y
      have hpkt_sat_tot : pkt_sat.length ≤ C_sat * (m_y + 1 + 1) ^ K_tot :=
        poly_bound_lift hpkt_sat_len (Nat.le_refl _) (Nat.le_max_left K_sat K_duel) (Nat.succ_pos m_y) (Nat.le_succ _)
      have hFalseCase : ∀ (b : Bool) (u_d v_d y : Word), y.length = m_y →
          (singleKannanLang c k (false :: y) = true → ∀ v' : Word,
            singleKannanO2PRel c k b (false :: y) (encodePair pkt_sat u_d) v' = true) ∧
          (singleKannanLang c k (false :: y) = false → ∀ u' : Word,
            singleKannanO2PRel c k b (false :: y) u' (encodePair [] v_d) = false) := by
        intro b u_d v_d y hy_len
        refine ⟨fun hsat v' => ?_, fun hunsat u' => ?_⟩
        · dsimp only [singleKannanO2PRel]; rw [decodePair_encodePair]
          exact hSatT y (Nat.le_of_eq hy_len) hsat v'
        · dsimp only [singleKannanO2PRel]
          cases decodePair u' with
          | none => rfl
          | some p => exact hSatF y hunsat p.1 (encodePair [] v_d)
      cases ha : singleKannanAdviceBit c k (m_y + 1) with
      | false =>
          obtain ⟨hu_len, hv_len⟩ := encodePair_budget_le (C_duel := C_duel) (K_sat := K_sat) (K_duel := K_duel) hN1 hpkt_sat_tot (u := []) (Nat.zero_le _)
          refine ⟨encodePair pkt_sat [], encodePair [] [], hu_len, hv_len, fun x hx => ?_⟩
          cases x with
          | nil => exact False.elim (Nat.noConfusion hx)
          | cons tag y =>
              have hy_len : y.length = m_y := Nat.add_right_cancel hx
              cases tag with
              | false =>
                  exact ⟨fun h v' _ => (hFalseCase false [] [] y hy_len).1 h v',
                    fun h u' _ => (hFalseCase false [] [] y hy_len).2 h u'⟩
              | true =>
                  have hl_f := (singleKannanAdviceBit_threshold_spec c k y).1 (hy_len ▸ ha)
                  exact ⟨fun h => False.elim (Bool.noConfusion (hl_f ▸ h)), fun _ _ _ => rfl⟩
      | true =>
          have ha_spec := (singleKannanAdviceBit_threshold_spec c k (List.replicate m_y false)).2
            (List.length_replicate ▸ ha)
          rw [List.length_replicate] at ha_spec
          obtain ⟨_, ⟨pkt₀, hpkt₀_len, hcert₀⟩, _⟩ := ha_spec
          let n_cur := m_y + 1
          let S := c * (n_cur + 1) ^ k
          let m := prefixVarCount S
          have hComp := packet_complete_of_certified' S pkt₀ hcert₀
          let T_hard := firstHardTable m S
          have hT_len : T_hard.length = 2 ^ m := (firstHardTable_spec (prefixVarCount_spec S).1).1
          obtain ⟨h2m, hM_le⟩ := synthMaxLen_plus_one_le' c k n_cur
          have hMk : (synthMaxLen m S + 1) ^ (k + 1) ≤ A ^ (k + 1) * (n_cur + 1) ^ (6 * k * (k + 1)) := by
            have hp := Nat.pow_le_pow_left hM_le (k + 1); rwa [Nat.mul_pow, ← Nat.pow_mul] at hp
          have hn3 : n_cur + 3 ≤ 3 * (n_cur + 1) := by omega
          have hBpkt : singleKannanPktBudget c k n_cur ≤ 3 * A ^ (k + 1) * (n_cur + 1) ^ K_duel := by
            have hpow : (n_cur + 1) * (n_cur + 1) ^ (6 * k * (k + 1)) = (n_cur + 1) ^ K_duel := by
              rw [Nat.pow_succ, Nat.mul_comm]
            have hrhs : 3 * (n_cur + 1) * (A ^ (k + 1) * (n_cur + 1) ^ (6 * k * (k + 1))) =
                3 * A ^ (k + 1) * (n_cur + 1) ^ K_duel := by
              rw [Nat.mul_assoc 3, Nat.mul_left_comm (n_cur + 1), hpow, ← Nat.mul_assoc 3]
            exact Nat.le_trans (Nat.mul_le_mul hn3 hMk) (Nat.le_of_eq hrhs)
          have hnk : (n_cur + 1) ^ k ≤ (n_cur + 1) ^ K_duel := pow_le_kannan_exp' n_cur k k 1
          let u_duel := encodePair T_hard pkt₀
          have hud_len : u_duel.length ≤ C_duel * (n_cur + 1) ^ K_duel := by
            rw [encodePair_length, hT_len, Nat.add_right_comm _ pkt₀.length 1]
            rw [show C_duel * (n_cur + 1) ^ K_duel = (4 * c + 3) * (n_cur + 1) ^ K_duel + 3 * A ^ (k + 1) * (n_cur + 1) ^ K_duel by
              simp only [C_duel, Nat.add_mul, Nat.mul_assoc]]
            exact Nat.add_le_add (Nat.le_trans h2m (Nat.mul_le_mul_left (4 * c + 3) hnk)) (Nat.le_trans hpkt₀_len hBpkt)
          obtain ⟨hu_len, hv_len⟩ := encodePair_budget_le (K_sat := K_sat) (K_duel := K_duel) hN1 hpkt_sat_tot hud_len
          let u_n := encodePair pkt_sat u_duel
          let v_n := encodePair [] u_duel
          refine ⟨u_n, v_n, hu_len, hv_len, fun x hx => ?_⟩
          cases x with
          | nil => exact False.elim (Nat.noConfusion hx)
          | cons tag y =>
              have hy_len : y.length = m_y := Nat.add_right_cancel hx
              cases tag with
              | false =>
                  exact ⟨fun h v' _ => (hFalseCase true u_duel u_duel y hy_len).1 h v',
                    fun h u' _ => (hFalseCase true u_duel u_duel y hy_len).2 h u'⟩
              | true =>
                  have hl_eq := (singleKannanAdviceBit_threshold_spec c k y).2 (hy_len ▸ ha) |>.2.2
                  have hspec := tableDuelRel_spec_of_complete S y pkt₀ hComp
                  have hS_eq : c * (y.length + 1 + 1) ^ k = S := hy_len ▸ rfl
                  rw [hl_eq]
                  refine ⟨fun ht v' _ => ?_, fun hf u' _ => ?_⟩
                  · rw [hS_eq] at ht; dsimp only [singleKannanO2PRel, u_n]
                    simp only [↓reduceIte, decodePair_encodePair, hS_eq]
                    cases hdv : decodePair v' with
                    | none => exact hspec.1 ht []
                    | some p => exact hspec.1 ht p.2
                  · rw [hS_eq] at hf; dsimp only [singleKannanO2PRel, v_n]
                    simp only [↓reduceIte, decodePair_encodePair, hS_eq]
                    cases hdu : decodePair u' with
                    | none => rfl
                    | some p => exact hspec.2 hf p.2

/-- Advice-bit lifting / interpolation: every 1-bit advised language `L` induces an advice-free
tagged language matching `L y` on `a y.length :: y` (`false` off the advice fiber). -/
def adviceTaggedLang (a : Nat → Bool) (L : Word → Bool) : Word → Bool
  | [] => false
  | b :: y => if b == a y.length then L y else false

/-- Tagged referee guarding length bounds on `y` so advice-bit lifting stays inside `O_2^p` / `S_2^p`. -/
def adviceTaggedRef (R : Bool → Word → Word → Word → Bool) (a : Nat → Bool)
    (c₁ k₁ c₂ k₂ : Nat) (x u v : Word) : Bool :=
  match x with
  | [] => false
  | b :: y =>
      if b == a y.length then
        decide (u.length ≤ c₁ * (y.length + 1) ^ k₁) &&
          (!decide (v.length ≤ c₂ * (y.length + 1) ^ k₂) || R b y u v)
      else false

/-- **1-Bit Advice Interpolation (`O_2^p / 1` Fiber Lifting, `[propext]`):**
Any `InPolyO2P_Advice1` language lifts to advice-free `InPolyO2P` on the tagged fiber `adviceTaggedLang a L`. -/
theorem inPolyO2P_Advice1_tagged_inPolyO2P
    {L : Word → Bool} {R : Bool → Word → Word → Word → Bool} {a : Nat → Bool} {c₁ k₁ c₂ k₂ : Nat}
    (hR : ∀ n : Nat,
      ∃ u v : Word,
        u.length ≤ c₁ * (n + 1) ^ k₁ ∧
        v.length ≤ c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R (a n) x u v' = true) ∧
          (L x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R (a n) x u' v = false)) :
    InPolyO2P (adviceTaggedLang a L) := by
  refine ⟨adviceTaggedRef R a c₁ k₁ c₂ k₂, c₁, k₁, c₂, k₂, fun n => ?_⟩
  cases n with
  | zero =>
      refine ⟨[], [], Nat.zero_le _, Nat.zero_le _, fun x hx => ?_⟩
      have hx0 : x = [] := List.eq_nil_of_length_eq_zero hx
      subst hx0
      exact ⟨fun h => False.elim (Bool.noConfusion h), fun _ _ _ => rfl⟩
  | succ m =>
      obtain ⟨u, v, hu, hv, hspec⟩ := hR m
      have hu' : u.length ≤ c₁ * (m + 1 + 1) ^ k₁ :=
        poly_bound_lift hu (Nat.le_refl _) (Nat.le_refl _) (Nat.succ_pos m) (Nat.le_succ _)
      have hv' : v.length ≤ c₂ * (m + 1 + 1) ^ k₂ :=
        poly_bound_lift hv (Nat.le_refl _) (Nat.le_refl _) (Nat.succ_pos m) (Nat.le_succ _)
      refine ⟨u, v, hu', hv', fun x hx => ?_⟩
      cases x with
      | nil => exact False.elim (Nat.noConfusion hx)
      | cons b y =>
          have hy : y.length = m := Nat.add_right_cancel hx
          dsimp only [adviceTaggedLang, adviceTaggedRef]
          refine if hb : b = a y.length then ?_ else ?_
          · subst hb
            have hbeq : (a y.length == a y.length) = true := beq_self_eq_true _
            simp only [hbeq, ↓reduceIte]
            rw [hy]
            refine ⟨fun hLy v' _ => ?_, fun hLy u' _ => ?_⟩
            · rw [decide_eq_true hu, Bool.true_and]
              refine if hv_le : v'.length ≤ c₂ * (m + 1) ^ k₂ then ?_
                else by rw [decide_eq_false hv_le]; rfl
              rw [decide_eq_true hv_le, Bool.not_true, Bool.false_or]
              exact (hspec y hy).1 hLy v' hv_le
            · refine if hu_le : u'.length ≤ c₁ * (m + 1) ^ k₁ then ?_
                else by rw [decide_eq_false hu_le]; rfl
              rw [decide_eq_true hu_le, Bool.true_and, decide_eq_true hv, Bool.not_true, Bool.false_or]
              exact (hspec y hy).2 hLy u' hu_le
          · have hbf : (b == a y.length) = false := beq_false_of_ne hb
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            exact ⟨False.elim, fun _ _ _ => trivial⟩

/-- **Threshold Advice Elimination (`[propext]`):**
If an `InPolyO2P_Advice1` language has constant advice `a n = b₀` for all `n ≥ N₀`, then the 1 bit
of advice is completely eliminated via the explicit finite table `(wordsUpTo N₀).filter L` below `N₀`. -/
theorem inPolyO2P_Advice1_eventually_const_eliminates_advice {L : Word → Bool}
    {R : Bool → Word → Word → Word → Bool} {a : Nat → Bool} {c₁ k₁ c₂ k₂ : Nat}
    (hR : ∀ n : Nat,
      ∃ u v : Word,
        u.length ≤ c₁ * (n + 1) ^ k₁ ∧
        v.length ≤ c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R (a n) x u v' = true) ∧
          (L x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R (a n) x u' v = false))
    (N₀ : Nat) (b₀ : Bool) (hconst : ∀ n ≥ N₀, a n = b₀) :
    InPolyO2P L := by
  let finTable := (wordsUpTo N₀).filter L
  let R' : Word → Word → Word → Bool := fun x u v =>
    if x.length < N₀ then decide (x ∈ finTable) else R b₀ x u v
  refine ⟨R', c₁, k₁, c₂, k₂, fun n => ?_⟩
  refine if hn : n < N₀ then ?_ else ?_
  · refine ⟨[], [], Nat.zero_le _, Nat.zero_le _, fun x hx => ?_⟩
    have hxn : x.length < N₀ := hx ▸ hn
    have hmem_u : x ∈ wordsUpTo N₀ := (mem_wordsUpTo_iff N₀ x).mpr (Nat.le_of_lt hxn)
    refine ⟨fun hLx _ _ => ?_, fun hLx _ _ => ?_⟩
    · dsimp only [R']
      simp only [hxn, ↓reduceIte, decide_eq_true_eq, finTable, List.mem_filter, hmem_u, hLx, and_self]
    · dsimp only [R']
      simp only [hxn, ↓reduceIte, decide_eq_false_iff_not, finTable, List.mem_filter, not_and]
      intro _; rw [hLx]; exact Bool.noConfusion
  · have hge : N₀ ≤ n := Nat.le_of_not_lt hn
    obtain ⟨u, v, hu, hv, hspec⟩ := hR n
    rw [hconst n hge] at hspec
    have hnot : ∀ x : Word, x.length = n → ¬x.length < N₀ := fun x hx => hx ▸ hn
    refine ⟨u, v, hu, hv, fun x hx => ⟨fun hLx v' hv' => ?_, fun hLx u' hu' => ?_⟩⟩
    · dsimp only [R']; simp only [hnot x hx, ↓reduceIte]; exact (hspec x hx).1 hLx v' hv'
    · dsimp only [R']; simp only [hnot x hx, ↓reduceIte]; exact (hspec x hx).2 hLx u' hu'

/-- Quantitative advice-threshold theorem (`[propext, Quot.sound]`): whenever `satWord` admits
circuits of degree `≤ k` (`≤ c_s * (r + 1)^k`) on slices `r ≤ M` at a sufficiently large length
`n = m_y + 1` (`2 * c_s ≤ n` and `prefixVarCount S ≤ m_y`), the computable advice bit
`singleKannanAdviceBit c k n` stabilizes to `true`. -/
theorem singleKannanAdviceBit_true_of_small_circuits (c k c_s m_y : Nat)
    (hm_le : prefixVarCount (c * (m_y + 1 + 1) ^ k) ≤ m_y)
    (hcn : 2 * c_s ≤ m_y + 1)
    (hSat : ∀ r ≤ synthMaxLen (prefixVarCount (c * (m_y + 1 + 1) ^ k)) (c * (m_y + 1 + 1) ^ k),
      ∃ C : OracleCircuit.Circuit,
        (OracleCircuit.encode C).length ≤ c_s * (r + 1) ^ k ∧
        ComputesSlice C SATCertificate.satWord r) :
    singleKannanAdviceBit c k (m_y + 1) = true := by
  let n := m_y + 1; let S := c * (n + 1) ^ k; let m := prefixVarCount S; let M := synthMaxLen m S
  obtain ⟨Cs, hCs_len, hCs⟩ := ConstructiveKarpLipton.finite_choice_list (M + 1) fun r hr => hSat r (Nat.le_of_lt_succ hr)
  have hwf_all : ∀ C ∈ Cs, C.WellFormed := fun C hC => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC; exact (hCs i hi).2.1
  let pkt₀ := encodeCircuitPacket Cs
  have hpkt_len : pkt₀.length ≤ singleKannanPktBudget c k n :=
    Nat.le_trans (encodeCircuitPacket_length_le hCs_len fun r hr => (hCs r hr).1)
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_trans hcn (Nat.le_refl _)) 3))
  have hcert_pairs : ∀ f_raw z_wit : Word, f_raw.length ≤ M → z_wit.length ≤ M →
      checkPacketPair M pkt₀ f_raw z_wit = true := fun f_raw z_wit _ _ => by
    dsimp only [checkPacketPair]
    cases hd : SATCertificate.decodeFormula f_raw with
    | none => rfl
    | some vψ =>
        rcases vψ with ⟨v, ψ⟩
        refine if hψ_le : (SATCertificate.encodeFormula ψ).length ≤ M then ?_
          else by simp only [decide_eq_false hψ_le, Bool.not_false, Bool.true_or]
        simp only [decide_eq_true hψ_le, Bool.not_true, Bool.false_or]
        refine if hev : ψ.eval (ConstructiveKarpLipton.wordAssignment z_wit) = true then ?_
          else by simp only [Bool.eq_false_iff.mpr hev, Bool.not_false, Bool.true_or]
        simp only [hev, Bool.not_true, Bool.false_or, pkt₀, packetCircuits_encodeCircuitPacket hwf_all]
        refine circuitSelfReduce_complete Cs ψ (fun l hl => ?_)
          ((FiniteSearch.sat_iff_satisfiable ψ).mpr ⟨ConstructiveKarpLipton.wordAssignment z_wit, hev⟩)
        have hl_lt : l < Cs.length := hCs_len ▸ Nat.lt_of_lt_of_le hl (Nat.le_trans hψ_le (Nat.le_succ M))
        exact ⟨Cs[l], List.getElem?_eq_getElem hl_lt, (hCs l hl_lt).2⟩
  have hhas := (hasCertifiedPacketBool_eq_true_iff M (singleKannanPktBudget c k n)).mpr
    ⟨pkt₀, hpkt_len, (checkPacketCertifiedBool_eq_true_iff M pkt₀).mpr hcert_pairs⟩
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm_le, hhas⟩

/-! ## Section 4: `P/poly` Ceiling, `NP/1` Spoofing, and the `MA/1` Interface -/

/-- Physical `BinaryMachine` inclusion `O_2^p / 1 ⊆ S_2^p / 1`. -/
theorem inBM_O2P_Advice1_implies_inBM_S2P_Advice1 {L : Word → Bool} (h : InBM_O2P_Advice1 L) :
    InBM_S2P_Advice1 L := by
  rcases h with ⟨p, a, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨p, a, c₁, k₁, c₂, k₂, ct, kt, fun x => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hp x.length
  exact ⟨fun hLx => ⟨u, hu, (hspec x rfl).1 hLx⟩,
    fun hLx => ⟨v, hv, (hspec x rfl).2 hLx⟩⟩

/-- Every physical `InBM_O2P_Advice1` language satisfies the abstract specification `InPolyO2P_Advice1`. -/
theorem inBM_O2P_Advice1_implies_inPolyO2P_Advice1 {L : Word → Bool} (h : InBM_O2P_Advice1 L) :
    InPolyO2P_Advice1 L := by
  rcases h with ⟨p, a, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨fun _ x u v => let N := x.length + 1
      decide (u.length = c₁ * N ^ k₁) && (!decide (v.length = c₂ * N ^ k₂) ||
        decide (BinaryMachine.evaluate p (x ++ [a x.length] ++ u ++ v) (ct * N ^ kt) = some true)),
    a, c₁ + 1, k₁, c₂ + 1, k₂, fun n =>
      inBM_oblivious_to_inPolyO2P_witness p c₁ k₁ c₂ k₂ ct kt (fun m => [a m]) n (hp n)⟩

/-- **Even with 1 bit of advice, `O_2^p / 1 ⊆ P/poly` (`inBM_O2P_Advice1_implies_inPPoly`):**
Hardwiring `[a n] ++ u ++ v` into `tableauDAG` compiles every `InBM_O2P_Advice1` language to `InPPoly`. -/
theorem inBM_O2P_Advice1_implies_inPPoly {L : Word → Bool} (h : InBM_O2P_Advice1 L) :
    InPPoly L := by
  rcases h with ⟨p, a, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  exact inBM_oblivious_to_inPPoly p 1 c₁ k₁ c₂ k₂ ct kt (fun n => [a n])
    (fun _ => Nat.le_refl 1) hp

/-- **`P/poly` Ceiling for Oblivious Symmetric Alternation:**
Both `InBM_O2P` (`O_2^p`) and `InBM_O2P_Advice1` (`O_2^p / 1`) are contained inside `InPPoly`,
so no oblivious symmetric alternation language can witness separation from `P/poly`. -/
theorem oblivious_witness_implies_ppoly_ceiling :
    (∀ L : Word → Bool, InBM_O2P L → InPPoly L) ∧
    (∀ L : Word → Bool, InBM_O2P_Advice1 L → InPPoly L) ∧
    (¬∃ L : Word → Bool, InBM_O2P L ∧ ¬InPPoly L) ∧
    (¬∃ L : Word → Bool, InBM_O2P_Advice1 L ∧ ¬InPPoly L) :=
  ⟨fun _ => inBM_O2P_implies_inPPoly, fun _ => inBM_O2P_Advice1_implies_inPPoly,
    fun ⟨_, hO, hN⟩ => hN (inBM_O2P_implies_inPPoly hO),
    fun ⟨_, hO, hN⟩ => hN (inBM_O2P_Advice1_implies_inPPoly hO)⟩

/-- Choice-free projection from `singleKannanLang c k` back onto `SATCertificate.satWord`
via `hardwireHead false`. -/
theorem singleKannanLang_inPPoly_implies_satWord_inPPoly {c k : Nat}
    (h : InPPoly (singleKannanLang c k)) :
    InPPoly SATCertificate.satWord := by
  obtain ⟨c₁, k₁, hC⟩ := h
  refine ⟨c₁ * 2 ^ k₁, k₁, fun n => ?_⟩
  obtain ⟨C, hC_len, hC_wf, hC_vc, hC_ev⟩ := hC (n + 1)
  let D := hardwireHead false C
  have hn2 : n + 2 ≤ 2 * (n + 1) := by omega
  have hD_len : (OracleCircuit.encode D).length ≤ (c₁ * 2 ^ k₁) * (n + 1) ^ k₁ := by
    calc
      (OracleCircuit.encode D).length ≤ (OracleCircuit.encode C).length :=
        encode_hardwireHead_length_le false C
      _ ≤ c₁ * (n + 1 + 1) ^ k₁ := hC_len
      _ ≤ c₁ * (2 * (n + 1)) ^ k₁ := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hn2 k₁)
      _ = (c₁ * 2 ^ k₁) * (n + 1) ^ k₁ := by rw [Nat.mul_pow, Nat.mul_assoc]
  refine ⟨D, hD_len, hardwireHead_wellFormed hC_wf,
    by simp only [D, hardwireHead, hC_vc, Nat.add_sub_cancel], fun y hy => ?_⟩
  rw [evalPure_hardwireHead false C y, hC_ev (false :: y) (by simp only [List.length_cons, hy])]
  rfl

/-- **Exact `P/poly` Obstruction on `singleKannanLang`:** While `singleKannanLang c k` lies in
`InPolyS2P_Advice1` unconditionally, pushing it into `InBM_O2P_Advice1` (or `InBM_O2P`) would
immediately collapse `SATCertificate.satWord` into `InPPoly`. -/
theorem singleKannan_o2p_advice1_hits_ppoly_wall (c k : Nat) :
    (InBM_O2P_Advice1 (singleKannanLang c k) → InPPoly SATCertificate.satWord) ∧
    (InBM_O2P (singleKannanLang c k) → InPPoly SATCertificate.satWord) :=
  ⟨fun h => singleKannanLang_inPPoly_implies_satWord_inPPoly (inBM_O2P_Advice1_implies_inPPoly h),
   fun h => singleKannanLang_inPPoly_implies_satWord_inPPoly (inBM_O2P_implies_inPPoly h)⟩

/-! ### Why `S_2^p / 1` Stops Before `NP / 1` & The Arthur–Merlin `MA / 1` Interface -/

/-- All-`true` truth table of length `2 ^ m`. -/
def allTrueTable (m : Nat) : Word := List.replicate (2 ^ m) true

/-- Length of `allTrueTable m` is `2 ^ m`. -/
@[simp] theorem allTrueTable_length (m : Nat) : (allTrueTable m).length = 2 ^ m :=
  List.length_replicate

/-- Evaluating `allTrueTable m` on any length-`m` word returns `true`. -/
theorem evalTable_allTrueTable (m : Nat) {z : Word} (hz : z.length = m) :
    evalTable m (allTrueTable m) z = true := by
  have hmem : z ∈ wordsOfLen m := (mem_wordsOfLen_iff m z).mpr hz
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hi2 : i < (allTrueTable m).length := by
    rw [allTrueTable_length, ← wordsOfLen_length m]; exact hi
  have hmap := map_evalTable_eq_of_length (n := m) (T := allTrueTable m) (allTrueTable_length m)
  have hi_m : i < ((wordsOfLen m).map (evalTable m (allTrueTable m))).length := by
    simp only [List.length_map]; exact hi
  have heq := List.getElem_of_eq hmap hi_m
  simp only [List.getElem_map, allTrueTable, List.getElem_replicate] at heq
  exact heq

/-- Whenever `m + 7 ≤ S`, the constant-`true` circuit `⟨m, [.verum], 0⟩` belongs to `coveredTables m S`,
so `allTrueTable m ∈ coveredTables m S` and `firstHardTable m S` is strictly lexicographically smaller. -/
theorem allTrueTable_mem_coveredTables {m S : Nat} (hm7 : m + 7 ≤ S) :
    allTrueTable m ∈ coveredTables m S := by
  let C : OracleCircuit.Circuit := ⟨m, [.verum], 0⟩
  have hwf : C.WellFormed := ⟨Nat.zero_lt_succ 0, fun ⟨i, hi⟩ => by
    simp only [C, List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    rfl⟩
  have henc : (OracleCircuit.encode C).length ≤ S := by
    simp only [C, OracleCircuit.encode, OracleCircuit.encodeGates, OracleCircuit.encodeGate,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
      List.length_cons, List.length_nil, OracleCircuit.unary_length]
    omega
  have htab : circuitTable m C = allTrueTable m := by
    refine List.ext_getElem (by simp only [circuitTable_length, allTrueTable_length]) fun i hi1 hi2 => ?_
    simp only [circuitTable, List.getElem_map, allTrueTable, List.getElem_replicate]
    rfl
  exact (mem_coveredTables_iff m S (allTrueTable m)).mpr ⟨C, henc, hwf, rfl, htab⟩

private theorem wordLexLt_replicate_true :
    ∀ (k : Nat) (T : Word), T.length = k → wordLexLt (List.replicate k true) T = false
  | 0, [], _ => rfl
  | _ + 1, false :: _, _ => rfl
  | k + 1, true :: tl, hlen =>
      wordLexLt_replicate_true k tl (Nat.succ.inj hlen)

/-- When `S + 1 ≤ 2 ^ m` and `m + 7 ≤ S`, `firstHardTable m S` is strictly lexicographically smaller than `allTrueTable m`. -/
theorem firstHardTable_lt_allTrueTable {m S : Nat} (hS : S + 1 ≤ 2 ^ m) (hm7 : m + 7 ≤ S) :
    wordLexLt (firstHardTable m S) (allTrueTable m) = true := by
  obtain ⟨hlen, hnot, _⟩ := firstHardTable_spec hS
  have hcov := allTrueTable_mem_coveredTables hm7
  have hne : firstHardTable m S ≠ allTrueTable m := fun heq => hnot (heq ▸ hcov)
  rcases wordLexLt_trichotomy_of_length_eq (hlen.trans (allTrueTable_length m).symm) hne with hlt | hgt
  · exact hlt
  · exfalso
    have hfalse : wordLexLt (allTrueTable m) (firstHardTable m S) = false :=
      wordLexLt_replicate_true (2 ^ m) (firstHardTable m S) hlen
    rw [hgt] at hfalse
    exact Bool.noConfusion hfalse

/-- **`NP / 1` Spoofing Obstruction (`[propext, Quot.sound]`):**
Dropping Skeptic (`∀ v`) from `tableDuelRel` lets a cheating Prover win on **every** input `x`
(`|x| ≥ m`) with the trivial `allTrueTable m`, whereas an honest Skeptic `encodePair (firstHardTable m S) pkt₀`
catches and defeats `allTrueTable m` on every `false` slice input (`evalTable m (firstHardTable m S) (x.take m) = false`). -/
theorem tableDuelRel_uncontested_spoofed_by_allTrue (S : Nat) (x pkt_P pkt₀ : Word)
    (hm_le : prefixVarCount S ≤ x.length)
    (hComp : ∀ T' : Word, T'.length = 2 ^ prefixVarCount S →
      wordLexLt T' (firstHardTable (prefixVarCount S) S) = true →
      (synthFormula (prefixVarCount S) S T').eval
        (ConstructiveKarpLipton.wordAssignment
          (circuitSelfReduce (packetCircuits pkt₀) (synthFormula (prefixVarCount S) S T'))) = true) :
    let m := prefixVarCount S
    let T_hard := firstHardTable m S
    -- (1) Without Skeptic (`v = []`), `allTrueTable m` unconditionally accepts ALL `x`:
    tableDuelRel S x (encodePair (allTrueTable m) pkt_P) [] = true ∧
    -- (2) With honest Skeptic (`u₀ = encodePair T_hard pkt₀`), `allTrueTable m` loses on every `false` input:
    (evalTable m T_hard (x.take m) = false →
      tableDuelRel S x (encodePair (allTrueTable m) pkt_P) (encodePair T_hard pkt₀) = false) := by
  intro m T_hard
  have hS : S + 1 ≤ 2 ^ m := (prefixVarCount_spec S).1
  have htk : (x.take m).length = m := List.length_take.trans (Nat.min_eq_left hm_le)
  have hev_all : evalTable m (allTrueTable m) (x.take m) = true :=
    evalTable_allTrueTable m htk
  refine ⟨?_, fun hf => ?_⟩
  · dsimp only [tableDuelRel]
    dsimp only [m] at hev_all ⊢
    simp only [decodePair_encodePair, allTrueTable_length, hev_all, decide_true, Bool.and_self,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl
  · exact (tableDuelRel_spec_of_complete S x pkt₀ hComp).2 hf (encodePair (allTrueTable m) pkt_P)

/-- Polynomial-witness Merlin–Arthur with 1 bit of advice (`MA / 1`):
on `L x = true`, `∃ u` accepted by at least `2/3` of coins `r ∈ {0,1}^{mr}`; on `L x = false`,
every `u` is accepted by at most `1/3` of coins `r` (expressed strictly over `Nat`, choice-free). -/
def InPolyMA_Advice1 (L : Word → Bool) : Prop :=
  ∃ (V : Bool → Word → Word → Word → Bool) (a : Nat → Bool) (c₁ k₁ c₂ k₂ : Nat),
    ∀ x : Word,
      let mr := c₂ * (x.length + 1) ^ k₂
      (L x = true →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter fun r => V (a x.length) x u r).length) ∧
      (L x = false →
        ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
          3 * ((wordsOfLen mr).filter fun r => V (a x.length) x u r).length ≤ 2 ^ mr)

/-- Choice-free inclusion `NP / 1 ⊆ MA / 1` (`mr = 0`). -/
theorem inPolyNP_Advice1_implies_inPolyMA_Advice1 {L : Word → Bool} (h : InPolyNP_Advice1 L) :
    InPolyMA_Advice1 L := by
  rcases h with ⟨V, a, c, k, hV⟩
  refine ⟨fun b x u _ => V b x u, a, c, k, 0, 0, fun x => ?_⟩
  simp only [Nat.zero_mul, wordsOfLen, List.filter_cons, List.filter_nil]
  refine ⟨fun hLx => ?_, fun hLx u hu => ?_⟩
  · obtain ⟨w, hw, htrue⟩ := (hV x).mp hLx
    refine ⟨w, hw, ?_⟩
    simp only [htrue, ↓reduceIte, List.length_singleton, Nat.pow_zero]; decide
  · have hf : V (a x.length) x u = false := by
      cases hv : V (a x.length) x u with
      | false => rfl
      | true =>
          have ht := (hV x).mpr ⟨u, hu, hv⟩
          rw [ht] at hLx
          exact Bool.noConfusion hLx
    simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.pow_zero]; exact Nat.zero_le _

/-- **Arthur–Merlin Instance-Checkable Bridge (`AMSelfCheckSpec`):**
Isolates the randomized slice-verification property needed to replace `S_2^p`'s deterministic
`∀ v` check (`checkPacketCertifiedBool` / `tableDuelRel`) with `MA / 1`: any language `L₁` whose
slice verifier `Check b y u r` accepts at least `2/3` on true inputs with `u` and at most `1/3`
on false inputs for all `u` merges with any `InPolyNP` language `L₀` into `InPolyMA_Advice1`. -/
def AMSelfCheckSpec (L₁ : Word → Bool) (Check : Bool → Word → Word → Word → Bool)
    (a : Nat → Bool) (c₁ k₁ c₂ k₂ : Nat) : Prop :=
  ∀ y : Word,
    let mr := c₂ * (y.length + 1) ^ k₂
    (L₁ y = true →
      ∃ u : Word, u.length ≤ c₁ * (y.length + 1) ^ k₁ ∧
        2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter fun r => Check (a (y.length + 1)) y u r).length) ∧
    (L₁ y = false →
      ∀ u : Word, u.length ≤ c₁ * (y.length + 1) ^ k₁ →
        3 * ((wordsOfLen mr).filter fun r => Check (a (y.length + 1)) y u r).length ≤ 2 ^ mr)

/-- Tagged merge of an `NP` language `L₀` (e.g. `satWord`) on `false :: y` and an `AM`-checkable
language `L₁` (e.g. a `PSPACE`-hard slice verifier) on `true :: y`. -/
def amKannanMerge (L₀ L₁ : Word → Bool) : Word → Bool
  | [] => false
  | false :: y => L₀ y
  | true :: y => L₁ y

private theorem filter_wordsOfLen_drop_add (P : Word → Bool) (a : Nat) :
    ∀ b : Nat,
      ((wordsOfLen (b + a)).filter fun r => P (r.drop b)).length =
        2 ^ b * ((wordsOfLen a).filter P).length
  | 0 => by simp only [Nat.zero_add, List.drop_zero, Nat.pow_zero, Nat.one_mul]
  | b + 1 => by
      rw [Nat.add_right_comm b 1 a, wordsOfLen, List.filter_append,
        List.length_append, List.filter_map, List.filter_map, List.length_map, List.length_map]
      simp only [Function.comp_def, List.drop_succ_cons]
      rw [filter_wordsOfLen_drop_add P a b, ← Nat.two_mul, ← Nat.mul_assoc, ← Nat.pow_succ']

private theorem am_filter_false_le {mr m : Nat} {P : Word → Bool} (hP : ∀ r, P r = false) :
    3 * ((wordsOfLen mr).filter P).length ≤ m := by
  rw [List.filter_eq_nil_iff.mpr fun r _ hr => Bool.noConfusion (hr.symm.trans (hP r))]
  exact Nat.zero_le _

/-- **Choice-Free `AMSelfCheckSpec` Lift to `MA / 1` (`[propext, Quot.sound]`):**
Merging any `InPolyNP` language `L₀` with any `AMSelfCheckSpec`-certified `L₁` places
`amKannanMerge L₀ L₁` directly into `InPolyMA_Advice1` (`MA / 1`). -/
theorem amSelfCheck_lifts_to_MA_Advice1 {L₀ L₁ : Word → Bool}
    (h₀ : InPolyNP L₀)
    {Check : Bool → Word → Word → Word → Bool} {a : Nat → Bool} {c₁ k₁ c₂ k₂ : Nat}
    (h₁ : AMSelfCheckSpec L₁ Check a c₁ k₁ c₂ k₂) :
    InPolyMA_Advice1 (amKannanMerge L₀ L₁) := by
  rcases h₀ with ⟨V₀, c₀, k₀, hV₀⟩
  let C_u := max c₀ c₁
  let K_u := max k₀ k₁
  let V_am : Bool → Word → Word → Word → Bool := fun b x u r =>
    match x with
    | [] => false
    | false :: y => decide (u.length ≤ c₀ * (y.length + 1) ^ k₀) && V₀ y u
    | true :: y =>
        let mr₀ := c₂ * (y.length + 1) ^ k₂
        let mr := c₂ * ((true :: y).length + 1) ^ k₂
        decide (u.length ≤ c₁ * (y.length + 1) ^ k₁) && Check b y u (r.drop (mr - mr₀))
  refine ⟨V_am, a, C_u, K_u, c₂, k₂, fun x => ?_⟩
  cases x with
  | nil => exact ⟨fun h => False.elim (Bool.noConfusion h), fun _ _ _ => am_filter_false_le fun _ => rfl⟩
  | cons tag y =>
      have hy_le : y.length + 1 ≤ (tag :: y).length + 1 := Nat.le_succ _
      have hy1 : 1 ≤ y.length + 1 := Nat.succ_pos _
      cases tag with
      | false =>
          dsimp only [amKannanMerge]
          refine ⟨fun hLy => ?_, fun hLy u _ => ?_⟩
          · obtain ⟨w, hw, htrue⟩ := (hV₀ y).mp hLy
            refine ⟨w, poly_bound_lift hw (Nat.le_max_left _ _) (Nat.le_max_left _ _) hy1 hy_le, ?_⟩
            have hfilt : (wordsOfLen (c₂ * ((false :: y).length + 1) ^ k₂)).filter
                (fun r => V_am (a (false :: y).length) (false :: y) w r) = wordsOfLen _ :=
              List.filter_eq_self.mpr fun _ _ => by simp only [V_am, hw, decide_true, htrue, Bool.and_self]
            rw [hfilt, wordsOfLen_length]
            exact Nat.mul_le_mul_right _ (Nat.le_succ 2)
          · refine am_filter_false_le fun _ => ?_
            dsimp only [V_am]
            cases hv : V₀ y u with
            | false => exact Bool.and_false _
            | true =>
                refine if hu0 : u.length ≤ c₀ * (y.length + 1) ^ k₀ then ?_
                  else by rw [decide_eq_false hu0, Bool.false_and]
                exact Bool.noConfusion (hLy.symm.trans ((hV₀ y).mpr ⟨u, hu0, hv⟩))
      | true =>
          dsimp only [amKannanMerge]
          let mr₀ := c₂ * (y.length + 1) ^ k₂
          let mr := c₂ * ((true :: y).length + 1) ^ k₂
          have hmr_le : mr₀ ≤ mr := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left hy_le k₂)
          let d := mr - mr₀
          have hmr_eq : d + mr₀ = mr := Nat.sub_add_cancel hmr_le
          have h2pow : 2 ^ mr = 2 ^ d * 2 ^ mr₀ := by rw [← hmr_eq, Nat.pow_add]
          have hfilt_eq : ∀ u', u'.length ≤ c₁ * (y.length + 1) ^ k₁ →
              ((wordsOfLen mr).filter fun r => V_am (a (true :: y).length) (true :: y) u' r).length =
                2 ^ d * ((wordsOfLen mr₀).filter fun r => Check (a (y.length + 1)) y u' r).length := by
            intro u' hu'
            have hdrop := filter_wordsOfLen_drop_add (fun r => Check (a (y.length + 1)) y u' r) mr₀ d
            rw [hmr_eq] at hdrop
            have hpred_eq : (fun r => V_am (a (true :: y).length) (true :: y) u' r) =
                (fun r => Check (a (y.length + 1)) y u' (r.drop d)) := by
              funext r; show (decide (u'.length ≤ c₁ * (y.length + 1) ^ k₁) && Check (a (y.length + 1)) y u' (r.drop d)) = _
              rw [decide_eq_true hu']; rfl
            rw [hpred_eq, hdrop]
          refine ⟨fun hLy => ?_, fun hLy u _ => ?_⟩
          · obtain ⟨u, hu, hhits⟩ := (h₁ y).1 hLy
            refine ⟨u, poly_bound_lift hu (Nat.le_max_right _ _) (Nat.le_max_right _ _) hy1 hy_le, ?_⟩
            rw [hfilt_eq u hu, h2pow, Nat.mul_left_comm 2 (2 ^ d), Nat.mul_left_comm 3 (2 ^ d)]
            exact Nat.mul_le_mul_left (2 ^ d) hhits
          · refine if hu1 : u.length ≤ c₁ * (y.length + 1) ^ k₁ then ?_ else ?_
            · rw [hfilt_eq u hu1, h2pow, Nat.mul_left_comm 3 (2 ^ d)]
              exact Nat.mul_le_mul_left (2 ^ d) ((h₁ y).2 hLy u hu1)
            · exact am_filter_false_le fun _ => by simp only [V_am, decide_eq_false hu1, Bool.false_and]

end PNP.ObliviousSymmetricKannan
