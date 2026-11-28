import PNP.ThresholdAndNaturalProofsFrontier
import PNP.WilliamsACC0Bridge

/-!
# Depth-3 `TC^0` Algebraic PRF Frontier vs. Constructive Non-Natural Evasion

This module develops the depth-3 threshold-circuit (`TC^0`) frontier across three parts:

1. **Keyed Algebraic Depth-3 `TC^0` Family Separating Depth-3 from Depth-2 `TC^0`:**
   - Defines `keyedDepth3TC0Family k z` (keyed affine inner product `IP_2(x ⊕ k_x, y ⊕ k_y)`)
     and explicit depth-`≤ 3`, linear-size (`≤ 2 * m + 2`), unit-weight (`maxAbsWeight ≤ 1`)
     `TC0Circuit`s `keyedDepth3Circuit m k`.
   - Proves exactness (`keyedDepth3Circuit_spec`), injectivity across all `2 ^ (2 * n)` keys
     (`keyedDepth3TC0Family_key_inj`), recovery of `IP_2` at the zero/identity key
     (`keyedDepth3TC0Family_recovers_ip2`), and exponential depth-2 `MAJ ∘ LTF` lower bounds
     for every key `k` (`keyedDepth3Family_beats_depth2_tc0`), yielding the strict separation
     `InDepth3TC0 (keyedDepth3TC0Family []) ∧ ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family [])`
     (`depth3_tc0_separates_from_depth2_polyweight_tc0`), completely `Classical.choice`-free.
2. **Sharp Depth-3 `TC^0` Razborov–Rudich Natural-Proofs Barrier:**
   - Compiles arbitrary wire-bounded `TC0Circuit`s into pure `OracleCircuit.Circuit`s
     (`tc0ToOracleCircuit`) with polynomial encoded bit-size (`inTC0Wires_implies_inPPoly`),
     wiring `TC0Depth3PRF` directly into `NaturalProofsBarrier.PRFEnsemble`.
   - Proves `no_natural_proof_against_depth3_tc0_under_prf` (plus the choice-free
     `IsEasy` / `NonUniformPRFSecure` barrier `no_natural_proof_against_depth3_tc0_choice_free`),
     showing that under `TC0Depth3PRF`, no `ConstructiveProperty` + `LargeDensity` property
     can prove lower bounds against depth-3 `TC^0` (nor against `TC^0`, `NC^1`, or `P/poly`).
3. **Two Constructive Non-Natural Evasions (`Classical.choice`-free):**
   - *Anti-Large Hard Slice:* Defines `firstHardDepth3TC0Prop` via self-delimiting
     `encodeTC0` / `parseTC0` over `wordsUpTo S`, proving
     `firstHardDepth3TC0Prop_useful_against_depth3_tc0` and `firstHardDepth3TC0Prop_anti_large`
     (`uniformHits = 1`, violating `LargeDensity` for every `invDenom < 2 ^ (2 ^ m)`).
   - *Syntactic / Non-Extensional Evasion:* Formalizes `ExtensionalCircuitProperty`
     (factoring constructively through `TruthTableProperty` via `truthTableTC0Circuit`) vs.
     `SyntacticCircuitProperty`, proving `syntactic_property_violates_extensionality` across
     `TC0Circuit`, `SymPlusCircuit`, and `OracleCircuit.Circuit`.
   - Bundles all three parts in `g10_chokepoint2b_depth3_tc0_barrier_and_evasion`.
-/

namespace PNP.Depth3TC0AndPRFFrontier

open PNP.BinaryMachine PNP.OracleCircuit PNP.SATCertificate
open PNP.ConstructiveKarpLipton PNP.NaturalProofsBarrier
open PNP.AC0ParityLowerBound PNP.ThresholdAndNaturalProofsFrontier
open PNP.WilliamsACC0Bridge

/-- Alias for binary words (`List Bool`) used throughout the `TC^0` and PRF definitions. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Pure `Nat`/`Int` & `TC0Circuit` Infrastructure Helpers -/

/-- Fan-in wire count of a single `TC0GateOp`. -/
def tc0GateFanIn : TC0GateOp → Nat
  | .const _ | .input _ => 0
  | .neg _ => 1
  | .maj srcs | .ltf srcs _ _ => srcs.length

/-- Total gate-plus-input-wire count of a `TC0Circuit`. -/
def tc0WireCount (C : TC0Circuit) : Nat :=
  C.gates.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0

/-- Full `2 ^ n`-bit truth table computed by a `TC0Circuit`. -/
def tc0Table (n : Nat) (C : TC0Circuit) : Word :=
  (wordsOfLen n).map C.eval

/-- The `n`-variable truth table `tc0Table n C` has length `2 ^ n`. -/
@[simp] theorem tc0Table_length (n : Nat) (C : TC0Circuit) :
    (tc0Table n C).length = 2 ^ n := by
  simp only [tc0Table, List.length_map, wordsOfLen_length]

private theorem two_pow_le_nat {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem two_pow_lt_nat {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := two_pow_le_nat h
  have hpos : 0 < 2 ^ a := Nat.one_le_two_pow
  rw [Nat.pow_succ, Nat.mul_two] at h1
  omega

private theorem lt_two_pow_self : ∀ n : Nat, n < 2 ^ n
  | 0 => by decide
  | n + 1 => by
      have ih := lt_two_pow_self n
      rw [Nat.pow_succ, Nat.mul_two]
      omega

private theorem sq_add_four_le_two_pow : ∀ d : Nat, (d + 4) * (d + 4) ≤ 2 ^ (d + 4)
  | 0 => by decide
  | d + 1 => by
      have ih := sq_add_four_le_two_pow d
      have h3 : 3 * (d + 4) ≤ (d + 4) * (d + 4) := Nat.mul_le_mul_right (d + 4) (by omega)
      have hstep : (d + 1 + 4) * (d + 1 + 4) = (d + 4) * (d + 4) + 2 * (d + 4) + 1 := by
        simp only [Nat.add_mul, Nat.mul_add]
        omega
      rw [Nat.pow_succ, Nat.mul_two]
      omega

private theorem wireCount_shift (gs : List TC0GateOp) (init : Nat) :
    gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) init =
      init + gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 := by
  induction gs generalizing init with
  | nil => simp only [List.foldl_nil, Nat.add_zero]
  | cons g gs ih =>
      simp only [List.foldl_cons, Nat.zero_add] at ih ⊢
      rw [ih (init + 1 + tc0GateFanIn g), ih (1 + tc0GateFanIn g)]
      omega

/-- Every gate contributes at least `1` to `tc0WireCount`, so `C.gates.length ≤ tc0WireCount C`. -/
theorem gates_length_le_wireCount (C : TC0Circuit) : C.gates.length ≤ tc0WireCount C := by
  unfold tc0WireCount
  rcases C with ⟨vc, gs, out⟩
  dsimp only
  induction gs with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
      simp only [List.foldl_cons, Nat.zero_add, wireCount_shift gs (1 + tc0GateFanIn g), List.length_cons]
      omega

/-- The fan-in of any gate `g` in `C.gates` is bounded above by the total wire count `tc0WireCount C`. -/
theorem fanIn_le_wireCount {C : TC0Circuit} {g : TC0GateOp} (hg : g ∈ C.gates) :
    tc0GateFanIn g ≤ tc0WireCount C := by
  unfold tc0WireCount
  rcases C with ⟨vc, gs, out⟩
  dsimp only at hg ⊢
  induction gs with
  | nil => cases hg
  | cons g' gs ih =>
      simp only [List.foldl_cons, Nat.zero_add, wireCount_shift gs (1 + tc0GateFanIn g')]
      rcases List.mem_cons.mp hg with rfl | hmem
      · omega
      · exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)

private theorem wireCount_append (gs₁ gs₂ : List TC0GateOp) :
    (gs₁ ++ gs₂).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 =
      gs₁.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 +
        gs₂.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 := by
  rw [List.foldl_append, wireCount_shift]

private theorem tc0EvalGates_append (x : Word) (gs₁ gs₂ : List TC0GateOp) (prev : List Bool) :
    tc0EvalGates x (gs₁ ++ gs₂) prev = tc0EvalGates x gs₂ (tc0EvalGates x gs₁ prev) :=
  List.foldl_append

private theorem tc0EvalGates_length (x : Word) (gs : List TC0GateOp) (prev : List Bool) :
    (tc0EvalGates x gs prev).length = prev.length + gs.length := by
  unfold tc0EvalGates
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem tc0EvalGates_inputs (x : Word) (n : Nat) :
    tc0EvalGates x ((List.range n).map TC0GateOp.input) [] =
      (List.range n).map (OracleCircuit.lookup x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0EvalGates_append, ih,
        List.map_append]
      rfl

private theorem tc0GateOp_valid_mono {vc p₁ p₂ : Nat} (hp : p₁ ≤ p₂) :
    ∀ g : TC0GateOp, g.valid vc p₁ = true → g.valid vc p₂ = true
  | .const _, h | .input _, h => h
  | .neg _, h => decide_eq_true (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp h) hp)
  | .maj _, h => by
      simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at h ⊢
      exact fun s hs => Nat.lt_of_lt_of_le (h s hs) hp
  | .ltf _ _ _, h => by
      simp only [TC0GateOp.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, fun s hs => Nat.lt_of_lt_of_le (h.2 s hs) hp⟩

private theorem getElem_append3 {α : Type} (a b c : List α) (i : Nat)
    (hi : i < (a ++ b ++ c).length) :
    let abc := a ++ b ++ c
    (i < a.length → ∃ ha : i < a.length, abc[i]'hi = a[i]'ha) ∧
    (a.length ≤ i → i < a.length + b.length →
      ∃ hb : i - a.length < b.length, abc[i]'hi = b[i - a.length]'hb) ∧
    (a.length + b.length ≤ i →
      ∃ hc : i - (a.length + b.length) < c.length, abc[i]'hi = c[i - (a.length + b.length)]'hc) := by
  have hab : (a ++ b).length = a.length + b.length := List.length_append
  refine ⟨fun h => ⟨h, by rw [List.getElem_append_left (by omega), List.getElem_append_left h]⟩,
    fun h1 h2 => ⟨by omega, by rw [List.getElem_append_left (by omega), List.getElem_append_right h1]⟩,
    fun h1 => ⟨by simp only [List.length_append] at hi; omega, by
      rw [List.getElem_append_right (by rw [hab]; exact h1)]
      congr 1; rw [hab]⟩⟩

private theorem tc0Depths_append (gs₁ gs₂ : List TC0GateOp) :
    tc0Depths (gs₁ ++ gs₂) = gs₂.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths gs₁) :=
  List.foldl_append

private theorem tc0Depths_inputs (n : Nat) :
    tc0Depths ((List.range n).map TC0GateOp.input) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0Depths_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, tc0GateDepth, List.replicate_succ']

private theorem foldl_max_fun_le {α : Type} (l : List α) (f : α → Nat) (init d : Nat)
    (hi : init ≤ d) (hl : ∀ x ∈ l, f x ≤ d) :
    l.foldl (fun acc x => max acc (f x)) init ≤ d := by
  induction l generalizing init with
  | nil => exact hi
  | cons a _ ih =>
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
        (fun b hb => hl b (List.mem_cons_of_mem a hb))

private theorem tc0Depths_inputs_ltf_one (n : Nat) (gs : List TC0GateOp)
    (hgs : ∀ g ∈ gs, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧ ∀ s ∈ srcs, s < n) :
    tc0Depths ((List.range n).map TC0GateOp.input ++ gs) =
      List.replicate n 0 ++ List.replicate gs.length 1 := by
  induction gs using List.reverseRecOn with
  | nil => simp only [List.append_nil, List.length_nil, List.replicate_zero, tc0Depths_inputs]
  | append_singleton gs' g ih =>
      have ih' := ih fun g' hg' => hgs g' (List.mem_append_left _ hg')
      obtain ⟨srcs, ws, th, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
      rw [← List.append_assoc, tc0Depths_append, ih']
      simp only [List.foldl_cons, List.foldl_nil, tc0GateDepth, List.length_append,
        List.length_singleton, List.replicate_succ', ← List.append_assoc]
      congr 2
      have hfold : srcs.foldl (fun acc s =>
          max acc ((List.replicate n 0 ++ List.replicate gs'.length 1).getD s 0)) 0 ≤ 0 :=
        foldl_max_fun_le srcs _ 0 0 (Nat.le_refl 0) fun s hs => by
          have hsn := hsrcs s hs
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_replicate]; exact hsn)]
          simp only [List.getElem?_replicate, hsn, ↓reduceIte, Option.getD_some, Nat.le_refl]
      omega

private theorem tc0Depths_ltf_layer_mem_le (pre gs : List TC0GateOp) (D : Nat)
    (hpre : ∀ x ∈ tc0Depths pre, x ≤ D)
    (hgs : ∀ g ∈ gs, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧ ∀ s ∈ srcs, s < (tc0Depths pre).length) :
    ∃ rest : List Nat, rest.length = gs.length ∧ (∀ x ∈ rest, x ≤ D + 1) ∧
      tc0Depths (pre ++ gs) = tc0Depths pre ++ rest := by
  induction gs using List.reverseRecOn with
  | nil => exact ⟨[], rfl, (fun _ h => by cases h), by simp only [List.append_nil]⟩
  | append_singleton gs' g ih =>
      obtain ⟨rest, hlen, hle, heq⟩ := ih fun g' hg' => hgs g' (List.mem_append_left _ hg')
      obtain ⟨srcs, ws, th, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
      have hfold : srcs.foldl (fun acc s => max acc ((tc0Depths pre ++ rest).getD s 0)) 0 ≤ D :=
        foldl_max_fun_le srcs _ 0 D (Nat.zero_le D) fun s hs => by
          have hsl := hsrcs s hs
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hsl, List.getElem?_eq_getElem hsl,
            Option.getD_some]
          exact hpre _ (List.getElem_mem hsl)
      refine ⟨rest ++ [tc0GateDepth (tc0Depths pre ++ rest) (.ltf srcs ws th)],
        by rw [List.length_append, List.length_singleton, hlen, List.length_append, List.length_singleton],
        fun x hx => ?_,
        by rw [← List.append_assoc, tc0Depths_append, heq]; simp only [List.foldl_cons, List.foldl_nil, List.append_assoc]⟩
      rcases List.mem_append.mp hx with hm | hm
      · exact hle x hm
      · simp only [List.mem_singleton] at hm; subst hm
        change 1 + srcs.foldl _ 0 ≤ D + 1; omega

private theorem tc0Depth_append_maj_le (pre : List TC0GateOp) (srcs : List Nat) (D : Nat)
    (hpre : ∀ x ∈ tc0Depths pre, x ≤ D) :
    (tc0Depths (pre ++ [TC0GateOp.maj srcs])).foldl max 0 ≤ D + 1 := by
  rw [tc0Depths_append, List.foldl_cons, List.foldl_nil, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  have h1 : (tc0Depths pre).foldl max 0 ≤ D := foldl_max_fun_le _ id 0 D (Nat.zero_le D) hpre
  have h2 : tc0GateDepth (tc0Depths pre) (.maj srcs) ≤ D + 1 := by
    change 1 + srcs.foldl (fun acc s => max acc ((tc0Depths pre).getD s 0)) 0 ≤ D + 1
    have hfold : srcs.foldl (fun acc s => max acc ((tc0Depths pre).getD s 0)) 0 ≤ D :=
      foldl_max_fun_le srcs _ 0 D (Nat.zero_le D) fun s _ => by
        rw [List.getD_eq_getElem?_getD]
        by_cases hlt : s < (tc0Depths pre).length
        · rw [List.getElem?_eq_getElem hlt, Option.getD_some]; exact hpre _ (List.getElem_mem hlt)
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none]; exact Nat.zero_le D
    omega
  exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_succ D), h2⟩

private theorem tc0MaxAbsWeight_le_one (C : TC0Circuit)
    (hgs : ∀ g ∈ C.gates, ∀ srcs ws th, g = TC0GateOp.ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 1) :
    C.maxAbsWeight ≤ 1 := by
  suffices h : ∀ (gs : List TC0GateOp) (init : Nat), init ≤ 1 →
      (∀ g ∈ gs, ∀ srcs ws th, g = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ 1) →
      gs.foldl (fun acc g => match g with
        | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
        | _ => acc) init ≤ 1 from
    h C.gates 0 (Nat.zero_le 1) hgs
  intro gs; induction gs with
  | nil => intro init hi _; exact hi
  | cons g _ ih =>
      intro init hi hg
      simp only [List.foldl_cons]
      apply ih _ _ (fun g' hg' => hg g' (List.mem_cons_of_mem g hg'))
      cases g with
      | const _ | input _ | neg _ | maj _ => exact hi
      | ltf srcs ws th =>
          exact Nat.max_le.mpr ⟨hi, foldl_max_fun_le ws Int.natAbs 0 1 (Nat.zero_le 1)
            (hg _ List.mem_cons_self srcs ws th rfl)⟩

private theorem tc0EvalGates_ltf_layer (x : Word) (gs₁ gs : List TC0GateOp)
    (hgs : ∀ g ∈ gs, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧
      ∀ s ∈ srcs, s < (tc0EvalGates x gs₁ []).length) :
    tc0EvalGates x (gs₁ ++ gs) [] =
      tc0EvalGates x gs₁ [] ++ gs.map (fun g => g.eval x (tc0EvalGates x gs₁ [])) := by
  induction gs using List.reverseRecOn with
  | nil => simp only [List.append_nil, List.map_nil]
  | append_singleton gs' g ih =>
      have ih' := ih fun g' hg' => hgs g' (List.mem_append_left _ hg')
      obtain ⟨srcs, ws, th, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
      rw [← List.append_assoc, tc0EvalGates_append, ih', List.map_append, List.map_cons,
        List.map_nil]
      have hsum : ltfWireSum (tc0EvalGates x gs₁ [] ++
            List.map (fun g => g.eval x (tc0EvalGates x gs₁ [])) gs') srcs ws =
          ltfWireSum (tc0EvalGates x gs₁ []) srcs ws := by
        unfold ltfWireSum
        apply intSum_congr; intro pr hpr
        simp only [OracleCircuit.lookup, List.getElem?_append_left (hsrcs pr.1 (List.of_mem_zip hpr).1)]
        rfl
      have hev : (TC0GateOp.ltf srcs ws th).eval x (tc0EvalGates x gs₁ [] ++
            List.map (fun g => g.eval x (tc0EvalGates x gs₁ [])) gs') =
          (TC0GateOp.ltf srcs ws th).eval x (tc0EvalGates x gs₁ []) :=
        congrArg (fun z => decide (th ≤ z)) hsum
      change _ ++ [TC0GateOp.eval _ _ _] = _
      rw [hev, List.append_assoc]

private theorem count_true_cons (b : Bool) (l : List Bool) :
    (b :: l).count true = l.count true + if b then 1 else 0 := by
  rw [← List.singleton_append, List.count_append]
  cases b
  · have h0 : [false].count true = 0 := rfl
    rw [h0]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero]
  · have h1 : [true].count true = 1 := rfl
    rw [h1]; simp only [↓reduceIte, Nat.add_comm]

private theorem filter_length_eq_count_map {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map p).count true := by
  induction l with
  | nil => rfl
  | cons a _ ih =>
      simp only [List.filter_cons, List.map_cons, count_true_cons]
      cases p a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ih, Nat.add_zero]

private theorem tc0Eval_ltf_then_maj (x : Word) (pre bot : List TC0GateOp) (pv : List Bool)
    (off : Nat) (hpv : tc0EvalGates x pre [] = pv) (hlen : pv.length = off)
    (hbot : ∀ g ∈ bot, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧ ∀ s ∈ srcs, s < off) :
    OracleCircuit.lookup (tc0EvalGates x (pre ++ bot ++
        [TC0GateOp.maj ((List.range bot.length).map (fun j => off + j))]) []) (off + bot.length) =
      decide (bot.length + 1 ≤ 2 * (bot.filter (fun g => g.eval x pv)).length) := by
  have hpre : tc0EvalGates x (pre ++ bot) [] = pv ++ bot.map (fun g => g.eval x pv) := by
    rw [tc0EvalGates_ltf_layer x pre bot (by rw [hpv, hlen]; exact hbot), hpv]
  let top := TC0GateOp.maj ((List.range bot.length).map (fun j => off + j))
  have htop : OracleCircuit.lookup (tc0EvalGates x (pre ++ bot ++ [top]) []) (off + bot.length) =
      top.eval x (pv ++ bot.map (fun g => g.eval x pv)) := by
    rw [tc0EvalGates_append, hpre]
    simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil, OracleCircuit.lookup]
    have hlen' : (pv ++ bot.map (fun g => g.eval x pv)).length = off + bot.length := by
      simp only [List.length_append, List.length_map, hlen]
    rw [List.getElem?_append_right (by rw [hlen']), hlen', Nat.sub_self, List.getElem?_cons_zero,
      Option.getD_some]
  have hfilt : (((List.range bot.length).map (fun j => off + j)).filter
        (OracleCircuit.lookup (pv ++ bot.map (fun g => g.eval x pv)))).length =
      (bot.filter (fun g => g.eval x pv)).length := by
    rw [filter_length_eq_count_map, filter_length_eq_count_map]
    refine congrArg (fun l : List Bool => l.count true) ?_
    apply List.ext_getElem (by simp only [List.length_map, List.length_range])
    intro i hi1 _
    have hibt : i < bot.length := by simpa only [List.length_map, List.length_range] using hi1
    simp only [List.getElem_map, List.getElem_range, OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_right off i), hlen,
      Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_eq_getElem hibt, Option.map_some,
      Option.getD_some]
  rw [htop]
  dsimp only [top, TC0GateOp.eval]
  rw [List.length_map, List.length_range]
  exact congrArg (fun k => decide (bot.length + 1 ≤ 2 * k)) hfilt

/-! ## Section 2: `G10a` — Keyed Algebraic Depth-3 `TC^0` Family Separating Depth-3 from Depth-2 -/

/-- Formal depth-3 polynomial-size polynomial-weight `TC^0` language class (bounding total
wires `wireCount` as well as gate count and weight magnitude). -/
def InDepth3TC0 (L : Word → Bool) : Prop :=
  ∃ (A k : Nat) (C : Nat → TC0Circuit),
    (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ 3) ∧
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧
    (∀ n, tc0WireCount (C n) ≤ A * (n + 2) ^ k) ∧
    (∀ n, (C n).maxAbsWeight ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Depth-2 polynomial-weight `MAJ ∘ LTF` (`Depth2MAJLTFCircuit`) complexity class over `2 * n` bits. -/
def InDepth2PolyWeightTC0 (L : Word → Bool) : Prop :=
  ∃ (A k : Nat) (C : ∀ n : Nat, Depth2MAJLTFCircuit (2 * n)),
    (∀ n : Nat, ∀ g ∈ (C n).gates, g.weightSum ≤ A * (n + 2) ^ k) ∧
    (∀ n : Nat, (C n).gates.length ≤ A * (n + 2) ^ k) ∧
    (∀ n : Nat, ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, (C n).eval (x ++ y) = L (x ++ y))

/-- Every language in `InDepth3TC0` lies in constant-depth `InTC0` (with depth parameter `d = 3`). -/
theorem inDepth3TC0_implies_inTC0 {L : Word → Bool} (h : InDepth3TC0 L) : InTC0 L :=
  let ⟨A, k, C, hwf, hvc, hd, hsz, _, hw, hev⟩ := h
  ⟨3, A, k, C, hwf, hvc, hd, hsz, hw, hev⟩

/-- **Keyed Algebraic Depth-3 `TC^0` Family (`keyedDepth3TC0Family`):**
Given key `k : Word` and input `z : Word` (splitting `n := z.length / 2`), computes the keyed
bilinear inner product `IP_2(x ⊕ k_x, y ⊕ k_y) = ⨁_{i < n} ((x_i ⊕ k_i) ∧ (y_i ⊕ k_{n + i}))`. -/
def keyedDepth3TC0Family (k z : Word) : Bool :=
  let n := z.length / 2
  parityWord ((List.range n).map fun i =>
    xor (OracleCircuit.lookup z i) (OracleCircuit.lookup k i) &&
    xor (OracleCircuit.lookup z (n + i)) (OracleCircuit.lookup k (n + i)))

/-- Single unit-weight depth-1 `LTF` gate computing `(x_i ⊕ k_i) ∧ (y_i ⊕ k_{n + i})`. -/
def keyedPairGate (n : Nat) (k : Word) (i : Nat) : TC0GateOp :=
  match OracleCircuit.lookup k i, OracleCircuit.lookup k (n + i) with
  | false, false => .ltf [i, n + i] [1, 1] 2
  | true, false => .ltf [i, n + i] [-1, 1] 1
  | false, true => .ltf [i, n + i] [1, -1] 1
  | true, true => .ltf [i, n + i] [-1, -1] 0

/-- First hidden `LTF` layer of `keyedDepth3Circuit`. -/
def keyedAndGates (n : Nat) (k : Word) : List TC0GateOp :=
  (List.range n).map (keyedPairGate n k)

/-- Shifted parity slice detector `[|vals| ≥ j + 1]` (odd `j + 1`) or `[|vals| ≤ j]` (even `j + 1`). -/
def paritySliceFrom (off n j : Nat) : TC0GateOp :=
  if (j + 1) % 2 = 1 then
    .ltf ((List.range n).map (off + ·)) (List.replicate n (1 : Int)) ((j + 1 : Nat) : Int)
  else
    .ltf ((List.range n).map (off + ·)) (List.replicate n (-1 : Int)) (-((j : Nat) : Int))

/-- Second hidden `LTF` layer computing parity slices of the `n` keyed `AND` wires starting at `off`. -/
def parityBottomFrom (off n : Nat) : List TC0GateOp :=
  (List.range n).map (paritySliceFrom off n) ++ (if n % 2 = 0 then [.ltf [] [] 1] else [])

/-- Explicit depth-`≤ 3`, linear-size (`≤ 2 * m + 2`), quadratic-wire, unit-weight `TC0Circuit`
computing `keyedDepth3TC0Family k` on all `m`-bit words. -/
def keyedDepth3Circuit (m : Nat) (k : Word) : TC0Circuit :=
  let n := m / 2
  let bot := parityBottomFrom m n
  { varCount := m
    gates := (List.range m).map TC0GateOp.input ++ keyedAndGates n k ++ bot ++
      [TC0GateOp.maj ((List.range bot.length).map (m + n + ·))]
    output := m + n + bot.length }

private theorem parityBottomFrom_length (off n : Nat) :
    (parityBottomFrom off n).length = 2 * (n / 2) + 1 := by
  unfold parityBottomFrom
  rw [List.length_append, List.length_map, List.length_range]
  split_ifs <;> simp only [List.length_singleton, List.length_nil] <;> omega

private theorem parityBottomFrom_mem_spec (off n : Nat) :
    ∀ g ∈ parityBottomFrom off n, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧
      srcs.length = ws.length ∧ (∀ s ∈ srcs, off ≤ s ∧ s < off + n) ∧ (∀ w ∈ ws, w.natAbs ≤ 1) := by
  intro g hg
  rcases List.mem_append.mp hg with hm | hm
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    unfold paritySliceFrom
    split_ifs <;> refine ⟨_, _, _, rfl,
      by simp only [List.length_map, List.length_range, List.length_replicate],
      (fun s hs => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
        have := List.mem_range.mp hr
        exact ⟨by omega, by omega⟩),
      (fun w hw => by simp only [List.mem_replicate] at hw; rw [hw.2]; decide)⟩
  · split_ifs at hm
    · simp only [List.mem_singleton] at hm
      exact ⟨[], [], 1, hm, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    · cases hm

private theorem keyedPairGate_spec (n : Nat) (k : Word) (i : Nat) :
    ∃ ws th, keyedPairGate n k i = TC0GateOp.ltf [i, n + i] ws th ∧
      ws.length = 2 ∧ (∀ w ∈ ws, w.natAbs ≤ 1) ∧
      ∀ a b : Bool,
        decide (th ≤ (if a then ws[0]! else 0) + (if b then ws[1]! else 0)) =
          (xor a (OracleCircuit.lookup k i) && xor b (OracleCircuit.lookup k (n + i))) := by
  unfold keyedPairGate
  cases hk1 : OracleCircuit.lookup k i <;> cases hk2 : OracleCircuit.lookup k (n + i) <;>
    refine ⟨_, _, rfl, rfl, (fun w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl <;> decide),
      (fun a b => by cases a <;> cases b <;> rfl)⟩

/-- For every input width `m` and key `k`, the explicit depth-3 circuit `keyedDepth3Circuit m k` is well-formed. -/
theorem keyedDepth3Circuit_wellFormed (m : Nat) (k : Word) :
    (keyedDepth3Circuit m k).WellFormed := by
  let n := m / 2
  let inputs := (List.range m).map TC0GateOp.input
  let ands := keyedAndGates n k
  let bot := parityBottomFrom m n
  let top := TC0GateOp.maj ((List.range bot.length).map (m + n + ·))
  have hinp_len : inputs.length = m := by simp only [inputs, List.length_map, List.length_range]
  have hand_len : ands.length = n := by
    simp only [ands, keyedAndGates, List.length_map, List.length_range]
  have hlen2 : (inputs ++ ands).length = m + n := by rw [List.length_append, hinp_len, hand_len]
  refine ⟨by
    simp only [keyedDepth3Circuit, List.length_append, List.length_map, List.length_range,
      keyedAndGates, List.length_singleton]
    clear * -; omega, fun ⟨i, hi⟩ => ?_⟩
  have hi' : i < (inputs ++ ands ++ bot ++ [top]).length := hi
  change TC0GateOp.valid m i (GetElem.getElem (inputs ++ ands ++ bot ++ [top]) i hi') = true
  obtain ⟨h12, h3, h4⟩ := getElem_append3 (inputs ++ ands) bot [top] i hi'
  by_cases hi1 : i < m
  · obtain ⟨_, hget⟩ := h12 (by rw [hlen2]; exact Nat.lt_of_lt_of_le hi1 (Nat.le_add_right _ _))
    rw [hget, List.getElem_append_left (by rw [hinp_len]; exact hi1)]
    simp only [inputs, List.getElem_map, List.getElem_range, TC0GateOp.valid, decide_eq_true hi1]
  · by_cases hi2 : i < m + n
    · obtain ⟨hlt, hget⟩ := h12 (by rw [hlen2]; exact hi2)
      rw [hget, List.getElem_append_right (by rw [hinp_len]; exact Nat.le_of_not_lt hi1)]
      have hlt' : i - inputs.length < n := by rw [hinp_len]; omega
      simp only [ands, keyedAndGates, hinp_len, List.getElem_map, List.getElem_range]
      obtain ⟨ws, th, heq, hwl, _⟩ := keyedPairGate_spec n k (i - m)
      rw [heq]
      simp only [TC0GateOp.valid, List.length_cons, List.length_nil, hwl, decide_true,
        List.all_cons, List.all_nil, Bool.and_true,
        decide_eq_true (by clear * - hi1 hi2; omega : i - m < i),
        decide_eq_true (by clear * - hi1 hi2; omega : n + (i - m) < i)]
    · by_cases hi3 : i < m + n + bot.length
      · obtain ⟨hb, hget⟩ := h3 (by rw [hlen2]; exact Nat.le_of_not_lt hi2)
          (by rw [hlen2]; exact hi3)
        rw [hget]
        obtain ⟨srcs, ws, th, heq, hlen, hsrcs, _⟩ :=
          parityBottomFrom_mem_spec m n _ (List.getElem_mem hb)
        exact tc0GateOp_valid_mono (Nat.le_of_not_lt hi2) _ (heq ▸ by
          simp only [TC0GateOp.valid, decide_eq_true hlen, Bool.true_and, List.all_eq_true,
            decide_eq_true_eq]
          exact fun s hs => (hsrcs s hs).2)
      · obtain ⟨ht, hget⟩ := h4 (by rw [hlen2]; exact Nat.le_of_not_lt hi3)
        rw [hget]
        have hz : i - ((inputs ++ ands).length + bot.length) = 0 := by
          simp only [List.length_singleton] at ht; omega
        simp only [hz, List.getElem_cons_zero, top, TC0GateOp.valid, List.all_eq_true,
          List.mem_map, List.mem_range, decide_eq_true_eq]
        rintro _ ⟨_, _, rfl⟩; omega

/-- The circuit `keyedDepth3Circuit m k` has threshold depth at most `3`. -/
theorem keyedDepth3Circuit_depth_le (m : Nat) (k : Word) :
    (keyedDepth3Circuit m k).depth ≤ 3 := by
  let n := m / 2
  let inputs := (List.range m).map TC0GateOp.input
  let ands := keyedAndGates n k
  let bot := parityBottomFrom m n
  have hand_ds : tc0Depths (inputs ++ ands) = List.replicate m 0 ++ List.replicate n 1 := by
    have hand_spec : ∀ g ∈ ands, ∃ srcs ws th, g = .ltf srcs ws th ∧ ∀ s ∈ srcs, s < m := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      have him := List.mem_range.mp hi
      obtain ⟨ws, th, heq, _, _⟩ := keyedPairGate_spec n k i
      exact ⟨[i, n + i], ws, th, heq, fun s hs => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> omega⟩
    simpa only [ands, keyedAndGates, List.length_map, List.length_range] using
      tc0Depths_inputs_ltf_one m ands hand_spec
  have hpre_ds : ∀ x ∈ tc0Depths (inputs ++ ands), x ≤ 1 := fun x hx => by
    rw [hand_ds] at hx
    rcases List.mem_append.mp hx with hm | hm <;>
      [ (rw [List.eq_of_mem_replicate hm]; decide); rw [List.eq_of_mem_replicate hm] ]
  have hbot_spec : ∀ g ∈ bot,
      ∃ srcs ws th, g = .ltf srcs ws th ∧ ∀ s ∈ srcs, s < (tc0Depths (inputs ++ ands)).length :=
    fun g hg =>
      let ⟨srcs, ws, th, heq, _, hsrcs, _⟩ := parityBottomFrom_mem_spec m n g hg
      ⟨srcs, ws, th, heq, fun s hs => by
        rw [hand_ds, List.length_append, List.length_replicate, List.length_replicate]
        exact (hsrcs s hs).2⟩
  obtain ⟨rest, _, hrest_le, hpre_eq⟩ :=
    tc0Depths_ltf_layer_mem_le (inputs ++ ands) bot 1 hpre_ds hbot_spec
  exact tc0Depth_append_maj_le (inputs ++ ands ++ bot) _ 2 fun x hx => by
    rw [hpre_eq] at hx
    rcases List.mem_append.mp hx with hm | hm
    · exact Nat.le_trans (hpre_ds x hm) (by decide)
    · exact hrest_le x hm

/-- The circuit `keyedDepth3Circuit m k` has at most `2 * m + 2` gates. -/
theorem keyedDepth3Circuit_size_le (m : Nat) (k : Word) :
    (keyedDepth3Circuit m k).gates.length ≤ 2 * m + 2 := by
  simp only [keyedDepth3Circuit, List.length_append, List.length_map, List.length_range,
    keyedAndGates, parityBottomFrom_length, List.length_singleton]
  omega

private theorem foldl_wireCount_le_bound (gs : List TC0GateOp) (B : Nat)
    (hB : ∀ g ∈ gs, tc0GateFanIn g ≤ B) :
    gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 ≤ gs.length * (B + 1) := by
  induction gs with
  | nil => simp only [List.foldl_nil, Nat.zero_le]
  | cons g gs ih =>
      simp only [List.foldl_cons, Nat.zero_add, wireCount_shift gs (1 + tc0GateFanIn g),
        List.length_cons, Nat.succ_mul]
      have hg := hB g List.mem_cons_self
      have hgs := ih fun g' hg' => hB g' (List.mem_cons_of_mem g hg')
      omega

/-- The total wire count of `keyedDepth3Circuit m k` is at most `(m + 2) ^ 2`. -/
theorem keyedDepth3Circuit_wireCount_le (m : Nat) (k : Word) :
    tc0WireCount (keyedDepth3Circuit m k) ≤ (m + 2) ^ 2 := by
  unfold tc0WireCount
  dsimp only [keyedDepth3Circuit]
  rw [wireCount_append, wireCount_append, wireCount_append]
  have h1 : ((List.range m).map TC0GateOp.input).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 = m := by
    have h0 : ∀ g ∈ (List.range m).map TC0GateOp.input, tc0GateFanIn g ≤ 0 := fun g hg => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; exact Nat.le_refl 0
    have hl := foldl_wireCount_le_bound ((List.range m).map TC0GateOp.input) 0 h0
    have hr : m ≤ ((List.range m).map TC0GateOp.input).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 := by
      have hle := gates_length_le_wireCount ⟨0, (List.range m).map TC0GateOp.input, 0⟩
      simpa only [tc0WireCount, List.length_map, List.length_range] using hle
    simp only [List.length_map, List.length_range, Nat.zero_add, Nat.mul_one] at hl
    omega
  have h2 : (keyedAndGates (m / 2) k).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 ≤ 3 * (m / 2) := by
    have h0 : ∀ g ∈ keyedAndGates (m / 2) k, tc0GateFanIn g ≤ 2 := fun g hg => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      obtain ⟨ws, th, heq, _⟩ := keyedPairGate_spec (m / 2) k i
      rw [heq]; rfl
    have hl := foldl_wireCount_le_bound (keyedAndGates (m / 2) k) 2 h0
    simp only [keyedAndGates, List.length_map, List.length_range] at hl
    dsimp only [keyedAndGates]
    omega
  have h3 : (parityBottomFrom m (m / 2)).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 ≤
      (2 * ((m / 2) / 2) + 1) * (m / 2 + 1) := by
    have h0 : ∀ g ∈ parityBottomFrom m (m / 2), tc0GateFanIn g ≤ m / 2 := fun g hg => by
      obtain ⟨srcs, ws, th, heq, _, hsrcs, _⟩ := parityBottomFrom_mem_spec m (m / 2) g hg
      rw [heq]; dsimp only [tc0GateFanIn]
      rcases List.mem_append.mp hg with hm | hm
      · obtain ⟨j, _, heqj⟩ := List.mem_map.mp hm
        rw [← heqj] at heq; unfold paritySliceFrom at heq
        split_ifs at heq <;> cases heq <;> simp only [List.length_map, List.length_range, Nat.le_refl]
      · split_ifs at hm
        · simp only [List.mem_singleton] at hm
          rw [hm] at heq; cases heq; exact Nat.zero_le _
        · cases hm
    have hl := foldl_wireCount_le_bound (parityBottomFrom m (m / 2)) (m / 2) h0
    rwa [parityBottomFrom_length] at hl
  have h4 : ([TC0GateOp.maj ((List.range (parityBottomFrom m (m / 2)).length).map
      (m + m / 2 + ·))]).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 =
      2 * ((m / 2) / 2) + 2 := by
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, tc0GateFanIn, List.length_map,
      List.length_range, parityBottomFrom_length]
    omega
  rw [h1, h4]
  have hdiv2 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
  have hmul : (2 * ((m / 2) / 2) + 1) * (m / 2 + 1) ≤ (m / 2 + 1) * (m / 2 + 1) :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_div_le (m / 2) 2) 1)
  have hhalf : (m / 2 + 1) * (m / 2 + 1) ≤ m * m / 4 + m + 1 := by
    have hm1 : (m / 2) * (m / 2) * 4 ≤ m * m := by
      have h4 : (2 * (m / 2)) * (2 * (m / 2)) = (m / 2) * (m / 2) * 4 := by
        rw [Nat.mul_assoc 2, Nat.mul_left_comm (m / 2) 2, ← Nat.mul_assoc,
          show (2 : Nat) * 2 = 4 from rfl, Nat.mul_comm 4]
      exact h4 ▸ Nat.mul_le_mul hdiv2 hdiv2
    have hdiv : (m / 2) * (m / 2) ≤ m * m / 4 := (Nat.le_div_iff_mul_le (by decide)).mpr hm1
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    generalize (m / 2) * (m / 2) = q2 at hdiv ⊢; generalize m / 2 = h at hdiv2 ⊢; generalize m * m / 4 = q4 at hdiv ⊢
    clear * - hdiv hdiv2; omega
  have hsq : (m + 2) ^ 2 = m * m + 4 * m + 4 := by
    simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]; clear * -; omega
  rw [hsq]
  have hq : m * m / 4 ≤ m * m := Nat.div_le_self _ _
  have hdiv22 : 2 * ((m / 2) / 2) ≤ m / 2 := Nat.mul_div_le (m / 2) 2
  generalize List.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 (keyedAndGates (m / 2) k) = F2 at h2 ⊢
  generalize List.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 (parityBottomFrom m (m / 2)) = F3 at h3 ⊢
  generalize List.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0
      [TC0GateOp.maj (List.map (fun x => m + m / 2 + x) (List.range (parityBottomFrom m (m / 2)).length))] = F4 at h4 ⊢
  generalize (2 * ((m / 2) / 2) + 1) * (m / 2 + 1) = P1 at h3 hmul
  generalize (m / 2 + 1) * (m / 2 + 1) = P2 at hmul hhalf
  generalize (m / 2) / 2 = q at h4 hdiv22
  generalize m / 2 = h at h2 hdiv2 hdiv22
  generalize m * m / 4 = q4 at hhalf hq
  clear * - h1 h2 h3 h4 hmul hhalf hdiv2 hq hdiv22; omega

/-- Every linear-threshold weight in `keyedDepth3Circuit m k` has absolute value at most `1`. -/
theorem keyedDepth3Circuit_maxAbsWeight_le (m : Nat) (k : Word) :
    (keyedDepth3Circuit m k).maxAbsWeight ≤ 1 := by
  apply tc0MaxAbsWeight_le_one
  intro g hg srcs ws th hltf w hw
  dsimp only [keyedDepth3Circuit] at hg
  simp only [List.mem_append, List.mem_singleton] at hg
  rcases hg with ((hm | ha) | hb) | ht
  · obtain ⟨_, _, h⟩ := List.mem_map.mp hm; rw [← h] at hltf; cases hltf
  · obtain ⟨i, _, hi⟩ := List.mem_map.mp ha
    obtain ⟨ws', th', heq, _, hws, _⟩ := keyedPairGate_spec (m / 2) k i
    rw [← hi, heq] at hltf; cases hltf; exact hws w hw
  · obtain ⟨_, _, _, heq, _, _, hws⟩ := parityBottomFrom_mem_spec m (m / 2) g hb
    rw [heq] at hltf; cases hltf; exact hws w hw
  · rw [ht] at hltf; cases hltf

private theorem ltfWireSum_shift_replicate (pre vals : Word) (off k : Nat) (w : Int)
    (hoff : pre.length = off) (hk : k ≤ vals.length) :
    ltfWireSum (pre ++ vals) ((List.range k).map (fun j => off + j)) (List.replicate k w) =
      w * ((vals.take k).count true : Int) := by
  induction k with
  | zero =>
      simp only [List.range_zero, List.map_nil, List.replicate_zero, ltfWireSum,
        List.zip_nil_left, intSum_nil, List.take_zero, List.count_nil, Int.natCast_zero,
        Int.mul_zero]
  | succ k ih =>
      unfold ltfWireSum
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.replicate_succ',
        List.zip_append (by simp only [List.length_map, List.length_range, List.length_replicate]),
        intSum_append, ← ltfWireSum, ih (Nat.le_of_lt hk)]
      have hget : OracleCircuit.lookup (pre ++ vals) (off + k) = vals[k] := by
        unfold OracleCircuit.lookup
        rw [List.getElem?_append_right (by rw [hoff]; exact Nat.le_add_right off k), hoff,
          Nat.add_sub_cancel_left, List.getElem?_eq_getElem hk]
        rfl
      have htail : intSum (List.zip [off + k] [w])
            (fun pr => if OracleCircuit.lookup (pre ++ vals) pr.1 then pr.2 else 0) =
          if vals[k] then w else 0 := by
        simp only [List.zip_cons_cons, List.zip_nil_right, intSum_cons, intSum_nil, Int.add_zero,
          hget]
      rw [htail, List.take_succ_eq_append_getElem hk, List.count_append]
      cases vals[k]
      · have h0 : ([false].count true : Nat) = 0 := rfl
        simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Int.add_zero]
      · have h1 : ([true].count true : Nat) = 1 := rfl
        simp only [h1, ↓reduceIte, Int.natCast_add, Int.natCast_one, Int.mul_add, Int.mul_one]

private theorem parity_filter_odd_count_cf : ∀ t : Nat,
    ((List.range t).filter (fun k => decide ((k + 1) % 2 = 1))).length = (t + 1) / 2
  | 0 => rfl
  | t + 1 => by
      rw [List.range_succ, List.filter_append, List.length_append, parity_filter_odd_count_cf t]
      simp only [List.filter_cons, List.filter_nil]
      by_cases ho : (t + 1) % 2 = 1 <;>
        [ (simp only [decide_eq_true ho, ↓reduceIte, List.length_singleton]; omega);
          (simp only [decide_eq_false ho, Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega) ]

private theorem parity_slice_filter_full_cf : ∀ m : Nat,
    ((List.range m).filter (fun k =>
      if (k + 1) % 2 = 1 then decide (k + 1 ≤ m) else decide (m ≤ k))).length =
    m / 2 + m % 2
  | 0 => rfl
  | m + 1 => by
      have hcongr : (List.range m).filter (fun k =>
            if (k + 1) % 2 = 1 then decide (k + 1 ≤ m + 1) else decide (m + 1 ≤ k)) =
          (List.range m).filter (fun k => decide ((k + 1) % 2 = 1)) := by
        apply List.filter_congr; intro k hk
        have := List.mem_range.mp hk
        by_cases ho : (k + 1) % 2 = 1 <;>
          [ (simp only [ho, ↓reduceIte, decide_eq_true (by omega : k + 1 ≤ m + 1)]; rfl);
            (simp only [ho, ↓reduceIte, decide_eq_false (by omega : ¬ (m + 1 ≤ k))]; rfl) ]
      rw [List.range_succ, List.filter_append, List.length_append, hcongr,
        parity_filter_odd_count_cf m]
      simp only [List.filter_cons, List.filter_nil]
      by_cases ho : (m + 1) % 2 = 1
      · simp only [ho, ↓reduceIte, decide_eq_true (Nat.le_refl (m + 1)), List.length_singleton]
      · simp only [ho, ↓reduceIte, decide_eq_false (by omega : ¬ (m + 1 ≤ m)),
          Bool.false_eq_true, List.length_nil]
        omega

private theorem parity_slice_filter_count_cf (n c : Nat) (hc : c ≤ n) :
    ((List.range n).filter (fun k =>
      if (k + 1) % 2 = 1 then decide (k + 1 ≤ c) else decide (c ≤ k))).length =
    n / 2 + c % 2 := by
  induction n generalizing c with
  | zero =>
      have hc0 : c = 0 := by omega
      subst hc0; rfl
  | succ n ih =>
      by_cases hcn : c ≤ n
      · rw [List.range_succ, List.filter_append, List.length_append, ih c hcn]
        simp only [List.filter_cons, List.filter_nil]
        by_cases ho : (n + 1) % 2 = 1 <;>
          [ (simp only [ho, ↓reduceIte, decide_eq_false (by omega : ¬ (n + 1 ≤ c)),
              Bool.false_eq_true, List.length_nil]; omega);
            (simp only [ho, ↓reduceIte, decide_eq_true hcn, List.length_singleton]; omega) ]
      · have hcn1 : c = n + 1 := by omega
        subst hcn1; exact parity_slice_filter_full_cf (n + 1)

private theorem parityBottomFrom_filter (x pre vals : Word) (off n : Nat)
    (hoff : pre.length = off) (hvals : vals.length = n) :
    ((parityBottomFrom off n).filter (fun g => g.eval x (pre ++ vals))).length =
      n / 2 + vals.count true % 2 := by
  unfold parityBottomFrom
  rw [List.filter_append, List.length_append]
  have hdum : ((if n % 2 = 0 then [TC0GateOp.ltf [] [] 1] else []).filter
      (fun g => g.eval x (pre ++ vals))).length = 0 := by split_ifs <;> rfl
  rw [hdum, Nat.add_zero, List.filter_map, List.length_map]
  have hcongr : (List.range n).filter
        ((fun g => g.eval x (pre ++ vals)) ∘ paritySliceFrom off n) =
      (List.range n).filter (fun k =>
        if (k + 1) % 2 = 1 then decide (k + 1 ≤ vals.count true)
        else decide (vals.count true ≤ k)) := by
    apply List.filter_congr; intro k _
    dsimp only [Function.comp_def]; unfold paritySliceFrom
    split_ifs <;> simp only [TC0GateOp.eval]
    · rw [ltfWireSum_shift_replicate pre vals off n 1 hoff (by omega), ← hvals,
        List.take_length, Int.one_mul]
      exact decide_eq_decide.mpr Int.ofNat_le
    · rw [ltfWireSum_shift_replicate pre vals off n (-1) hoff (by omega), ← hvals,
        List.take_length]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  rw [hcongr]
  exact parity_slice_filter_count_cf n (vals.count true) (by rw [← hvals]; exact List.count_le_length)

private theorem decide_maj_parity_eq (n c : Nat) :
    decide ((2 * (n / 2) + 1) + 1 ≤ 2 * (n / 2 + c % 2)) = decide (c % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro <;> omega

private theorem parityWord_iff_count_odd (x : Word) :
    parityWord x = decide (x.count true % 2 = 1) := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
      rw [parityWord_cons, ih, count_true_cons]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.false_xor]
      · simp only [↓reduceIte, Bool.true_xor]
        rw [Nat.add_mod]
        cases hmod : xs.count true % 2 with
        | zero => rfl
        | succ k =>
            have : xs.count true % 2 < 2 := Nat.mod_lt _ (by decide)
            rcases (by omega : k = 0 ∨ 1 ≤ k) with rfl | _ <;> [rfl; omega]

/-- **`G10a` Exactness Theorem (`keyedDepth3Circuit_spec`, `[propext, Quot.sound]`):**
For every `m : Nat` and every key `k : Word`, `keyedDepth3Circuit m k` is well-formed,
has depth `≤ 3`, gate count `≤ 2 * m + 2`, wire count `≤ (m + 2)^2`, unit weights `≤ 1`,
and evaluates identically to `keyedDepth3TC0Family k` on all `m`-bit inputs. -/
theorem keyedDepth3Circuit_spec (m : Nat) (k : Word) :
    (keyedDepth3Circuit m k).WellFormed ∧ (keyedDepth3Circuit m k).varCount = m ∧
    (keyedDepth3Circuit m k).depth ≤ 3 ∧ (keyedDepth3Circuit m k).gates.length ≤ 2 * m + 2 ∧
    tc0WireCount (keyedDepth3Circuit m k) ≤ (m + 2) ^ 2 ∧ (keyedDepth3Circuit m k).maxAbsWeight ≤ 1 ∧
    (∀ z : Word, z.length = m → (keyedDepth3Circuit m k).eval z = keyedDepth3TC0Family k z) := by
  refine ⟨keyedDepth3Circuit_wellFormed m k, rfl, keyedDepth3Circuit_depth_le m k,
    keyedDepth3Circuit_size_le m k, keyedDepth3Circuit_wireCount_le m k,
    keyedDepth3Circuit_maxAbsWeight_le m k, fun z hz => ?_⟩
  let n := m / 2
  let inputs := (List.range m).map TC0GateOp.input
  let ands := keyedAndGates n k
  let bot := parityBottomFrom m n
  let andVals : Word := (List.range n).map fun i =>
    xor (OracleCircuit.lookup z i) (OracleCircuit.lookup k i) &&
    xor (OracleCircuit.lookup z (n + i)) (OracleCircuit.lookup k (n + i))
  have hinp : tc0EvalGates z inputs [] = z := by
    rw [tc0EvalGates_inputs, ← hz]; exact OracleCircuit.lookup_range z
  have hand_eval : ∀ r ≤ n, tc0EvalGates z (inputs ++ (List.range r).map (keyedPairGate n k)) [] =
      z ++ (List.range r).map (fun i =>
        xor (OracleCircuit.lookup z i) (OracleCircuit.lookup k i) &&
        xor (OracleCircuit.lookup z (n + i)) (OracleCircuit.lookup k (n + i))) := by
    intro r hr; induction r with
    | zero => simp only [List.range_zero, List.map_nil, List.append_nil, hinp]
    | succ r ih =>
        rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc,
          tc0EvalGates_append, ih (Nat.le_of_lt hr)]
        simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons,
          List.map_nil]
        rw [← List.append_assoc]
        congr 1
        congr 1
        have hr_lt : r < z.length := by omega
        have hnr_lt : n + r < z.length := by omega
        obtain ⟨ws, th, heq, hwl, _, hspec⟩ := keyedPairGate_spec n k r
        match ws, hwl with
        | [w0, w1], _ =>
            have hsum : ltfWireSum (z ++ (List.range r).map (fun i =>
                  xor (OracleCircuit.lookup z i) (OracleCircuit.lookup k i) &&
                  xor (OracleCircuit.lookup z (n + i)) (OracleCircuit.lookup k (n + i))))
                [r, n + r] [w0, w1] =
                (if OracleCircuit.lookup z r then w0 else 0) +
                (if OracleCircuit.lookup z (n + r) then w1 else 0) := by
              simp only [ltfWireSum, List.zip_cons_cons, List.zip_nil_right, intSum_cons, intSum_nil,
                Int.add_zero, OracleCircuit.lookup, List.getElem?_append_left hr_lt,
                List.getElem?_append_left hnr_lt]
              rfl
            have hdec : decide (th ≤ (if OracleCircuit.lookup z r then w0 else 0) +
                  (if OracleCircuit.lookup z (n + r) then w1 else 0)) =
                (xor (OracleCircuit.lookup z r) (OracleCircuit.lookup k r) &&
                 xor (OracleCircuit.lookup z (n + r)) (OracleCircuit.lookup k (n + r))) :=
              hspec (OracleCircuit.lookup z r) (OracleCircuit.lookup z (n + r))
            change TC0GateOp.eval _ _ _ = _
            rw [heq]; simp only [TC0GateOp.eval, hsum, hdec]
  have hbot_spec : ∀ g ∈ bot, ∃ srcs ws th, g = .ltf srcs ws th ∧ ∀ s ∈ srcs, s < m + n :=
    fun g hg =>
      let ⟨srcs, ws, th, heq, _, hsrcs, _⟩ := parityBottomFrom_mem_spec m n g hg
      ⟨srcs, ws, th, heq, fun s hs => (hsrcs s hs).2⟩
  have handVals_len : andVals.length = n := by simp only [andVals, List.length_map, List.length_range]
  have hev : (keyedDepth3Circuit m k).eval z =
      decide (bot.length + 1 ≤ 2 * (bot.filter (fun g => g.eval z (z ++ andVals))).length) :=
    tc0Eval_ltf_then_maj z (inputs ++ ands) bot (z ++ andVals) (m + n)
      (hand_eval n (Nat.le_refl n)) (by simp only [List.length_append, hz, handVals_len]) hbot_spec
  rw [parityBottomFrom_filter z z andVals m n hz handVals_len, parityBottomFrom_length] at hev
  rw [hev, keyedDepth3TC0Family, hz, parityWord_iff_count_odd]
  dsimp only [andVals, n]; rw [decide_maj_parity_eq]

private theorem ip2_eq_parityWord_and_local (xs ys : Word) :
    ip2 xs ys = parityWord ((List.range (min xs.length ys.length)).map fun i =>
      OracleCircuit.lookup xs i && OracleCircuit.lookup ys i) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons _ xs ih =>
      cases ys with
      | nil => rfl
      | cons _ ys =>
          rw [ip2, show min (_ :: xs).length (_ :: ys).length = min xs.length ys.length + 1 by
              simp only [List.length_cons]; omega,
            List.range_succ_eq_map, List.map_cons, parityWord_cons, List.map_map, ih ys]
          rfl

private theorem lookup_replicate_false : ∀ (m i : Nat),
    OracleCircuit.lookup (List.replicate m false) i = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, i + 1 => lookup_replicate_false m i

/-- **`G10a` Recovery of `IP_2`:** For the identity/zero key (`[]` or `List.replicate m false`),
`keyedDepth3TC0Family` recovers `ip2Word` identically on every word `z`. -/
theorem keyedDepth3TC0Family_recovers_ip2 (z : Word) :
    keyedDepth3TC0Family [] z = ip2Word z ∧
    ∀ m : Nat, keyedDepth3TC0Family (List.replicate m false) z = ip2Word z := by
  have hrec : ∀ k : Word, (∀ i, OracleCircuit.lookup k i = false) →
      keyedDepth3TC0Family k z = ip2Word z := fun k hk => by
    unfold keyedDepth3TC0Family ip2Word
    dsimp only
    rw [ip2_eq_parityWord_and_local]
    have hmin : min (z.take (z.length / 2)).length (z.drop (z.length / 2)).length = z.length / 2 := by
      rw [List.length_take, List.length_drop]; omega
    rw [hmin]
    congr 1
    apply List.map_congr_left
    intro i hi
    have him := List.mem_range.mp hi
    rw [hk i, hk (z.length / 2 + i), Bool.xor_false, Bool.xor_false]
    simp only [OracleCircuit.lookup, List.getElem?_take, him, ↓reduceIte, List.getElem?_drop]
  exact ⟨hrec [] fun _ => rfl, fun m => hrec _ (lookup_replicate_false m)⟩

/-- `InDepth3TC0` and `InTC0` membership for `keyedDepth3TC0Family []` (`[propext, Quot.sound]`). -/
theorem keyedDepth3TC0Family_in_depth3_tc0 :
    InDepth3TC0 (keyedDepth3TC0Family []) ∧ InTC0 (keyedDepth3TC0Family []) := by
  have h3 : InDepth3TC0 (keyedDepth3TC0Family []) :=
    ⟨2, 2, fun m => keyedDepth3Circuit m [],
      fun m => (keyedDepth3Circuit_spec m []).1,
      fun _ => rfl,
      fun m => (keyedDepth3Circuit_spec m []).2.2.1,
      fun m => by
        dsimp only
        have := (keyedDepth3Circuit_spec m []).2.2.2.1
        have hpow : (m + 2) ^ 2 ≥ m + 2 := Nat.le_self_pow (by decide) (m + 2)
        omega,
      fun m => by
        dsimp only
        have := (keyedDepth3Circuit_spec m []).2.2.2.2.1
        omega,
      fun m => by
        dsimp only
        have := (keyedDepth3Circuit_spec m []).2.2.2.2.2.1
        have hpow : 1 ≤ 2 * (m + 2) ^ 2 := by
          have := Nat.one_le_pow 2 (m + 2) (by omega); omega
        omega,
      fun m x hx => (keyedDepth3Circuit_spec m []).2.2.2.2.2.2 x ((mem_wordsOfLen_iff m x).mp hx)⟩
  exact ⟨h3, inDepth3TC0_implies_inTC0 h3⟩

/-- Key-shift transformation on a single `LTFGate`: negating weights at positions `i` where
`mask i = true` and adjusting `threshold` preserves `weightSum` and shifts inputs by `xor`. -/
def flipLTFGate {m : Nat} (mask : Fin m → Bool) (g : LTFGate m) : LTFGate m where
  weights := fun i => if mask i then -g.weights i else g.weights i
  threshold := g.threshold - intSum (List.finRange m) (fun i => if mask i then g.weights i else 0)

/-- Absorbing an input XOR mask into `g` via `flipLTFGate` preserves the total `L¹` weight sum `weightSum`. -/
theorem flipLTFGate_weightSum {m : Nat} (mask : Fin m → Bool) (g : LTFGate m) :
    (flipLTFGate mask g).weightSum = g.weightSum := by
  unfold LTFGate.weightSum flipLTFGate
  apply natSum_congr; intro i _
  cases h : mask i <;> simp only [h, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg]

/-- Evaluating `flipLTFGate mask g` on `x` equals evaluating `g` on the masked input `x ⊕ mask`. -/
theorem flipLTFGate_eval {m : Nat} (mask : Fin m → Bool) (g : LTFGate m) (x : Fin m → Bool) :
    (flipLTFGate mask g).eval x = g.eval (fun i => xor (x i) (mask i)) := by
  unfold LTFGate.eval LTFGate.weightedSum flipLTFGate
  dsimp only
  have hsum : intSum (List.finRange m) (fun i => if xor (x i) (mask i) then g.weights i else 0) =
      intSum (List.finRange m) (fun i => if mask i then g.weights i else 0) +
      intSum (List.finRange m) (fun i => if x i then (if mask i then -g.weights i else g.weights i) else 0) := by
    rw [← intSum_add]
    apply intSum_congr; intro i _
    cases x i <;> cases mask i <;> simp only [Bool.false_xor, Bool.true_xor, Bool.false_eq_true,
      Bool.not_true, Bool.not_false, ↓reduceIte, Int.add_zero, Int.zero_add]; omega
  rw [hsum]
  exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

/-- Key-shifted depth-2 `MAJ ∘ LTF` circuit obtained by flipping all gates according to `mask`. -/
def flipDepth2Circuit {m : Nat} (mask : Fin m → Bool) (C : Depth2MAJLTFCircuit m) :
    Depth2MAJLTFCircuit m :=
  ⟨C.gates.map (flipLTFGate mask)⟩

private theorem filter_length_map_eq {α : Type} (l : List α) (f : α → α) (p q : α → Bool)
    (hpq : ∀ a ∈ l, p (f a) = q a) :
    ((l.map f).filter p).length = (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, List.filter_cons, hpq a List.mem_cons_self]
      cases q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
        ih fun b hb => hpq b (List.mem_cons_of_mem a hb)]

/-- Evaluating `flipDepth2Circuit mask C` on word `w` equals evaluating `C` on `w` XORed coordinatewise with `mask`. -/
theorem flipDepth2Circuit_eval {m : Nat} (mask : Fin m → Bool) (C : Depth2MAJLTFCircuit m)
    (w : Word) :
    (flipDepth2Circuit mask C).eval w =
      C.eval (List.ofFn fun i : Fin m => xor (wordAssignment (m := m) w i) (mask i)) := by
  unfold Depth2MAJLTFCircuit.eval flipDepth2Circuit
  have hwa : wordAssignment (m := m)
      (List.ofFn fun i : Fin m => xor (wordAssignment (m := m) w i) (mask i)) =
      fun i : Fin m => xor (wordAssignment (m := m) w i) (mask i) := by
    funext i
    simp only [wordAssignment, OracleCircuit.lookup, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
      Option.getD_some]
  rw [hwa, List.length_map, filter_length_map_eq C.gates (flipLTFGate mask) _ _ fun g _ =>
    flipLTFGate_eval mask g _]

/-- **`G10a` Keyed Exponential Lower Bound Against Depth-2 `TC^0` (`keyedDepth3Family_beats_depth2_tc0`,
100% `[propext, Quot.sound]`):**
For **every** key `k : Word` (and in particular the identity key `[]`), every depth-2 `MAJ ∘ LTF`
circuit of `s` gates and max weight sum `≤ W` computing `keyedDepth3TC0Family k` on `2 * n` bits
must satisfy `2 ^ n ≤ (s + 1)^2 * (2 * W + 1)^2` and `2 ^ (n / 2) ≤ (s + 1) * (2 * W + 1)`. -/
theorem keyedDepth3Family_beats_depth2_tc0 (k : Word) (n W : Nat) (C : Depth2MAJLTFCircuit (2 * n))
    (hW : ∀ g ∈ C.gates, g.weightSum ≤ W)
    (hcomp : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
      C.eval (x ++ y) = keyedDepth3TC0Family k (x ++ y)) :
    2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1) := by
  let mask : Fin (2 * n) → Bool := fun i => OracleCircuit.lookup k i.val
  let C' := flipDepth2Circuit mask C
  have hW' : ∀ g' ∈ C'.gates, g'.weightSum ≤ W := by
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    rw [flipLTFGate_weightSum]
    exact hW g hg
  have hcomp' : ∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C'.eval (x ++ y) = ip2 x y := by
    intro x hx y hy
    have hx_len := (mem_wordsOfLen_iff n x).mp hx
    have hy_len := (mem_wordsOfLen_iff n y).mp hy
    let w' := List.ofFn fun i : Fin (2 * n) => xor (wordAssignment (m := 2 * n) (x ++ y) i) (mask i)
    let x' := w'.take n
    let y' := w'.drop n
    have hw'_len : w'.length = 2 * n := by simp only [w', List.length_ofFn]
    have hx'_mem : x' ∈ wordsOfLen n :=
      (mem_wordsOfLen_iff n x').mpr (by simp only [x', List.length_take, hw'_len]; omega)
    have hy'_mem : y' ∈ wordsOfLen n :=
      (mem_wordsOfLen_iff n y').mpr (by simp only [y', List.length_drop, hw'_len]; omega)
    have hsplit : x' ++ y' = w' := List.take_append_drop n w'
    rw [flipDepth2Circuit_eval]
    change C.eval w' = ip2 x y
    rw [← hsplit, hcomp x' hx'_mem y' hy'_mem]
    unfold keyedDepth3TC0Family
    dsimp only
    have hlen_xy' : (x' ++ y').length / 2 = n := by
      rw [hsplit, hw'_len]; exact Nat.mul_div_right n (by decide)
    rw [hlen_xy', hsplit, ip2_eq_parityWord_and_local]
    have hmin : min x.length y.length = n := by rw [hx_len, hy_len, Nat.min_self]
    rw [hmin]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hin := List.mem_range.mp hi
    have hlt1 : i < w'.length := by rw [hw'_len]; omega
    have hlt2 : n + i < w'.length := by rw [hw'_len]; omega
    have hl1 : OracleCircuit.lookup w' i =
        xor (OracleCircuit.lookup (x ++ y) i) (OracleCircuit.lookup k i) := by
      rw [OracleCircuit.lookup, List.getElem?_eq_getElem hlt1, Option.getD_some]
      simp only [w', List.getElem_ofFn, wordAssignment, mask, OracleCircuit.lookup]
    have hl2 : OracleCircuit.lookup w' (n + i) =
        xor (OracleCircuit.lookup (x ++ y) (n + i)) (OracleCircuit.lookup k (n + i)) := by
      rw [OracleCircuit.lookup, List.getElem?_eq_getElem hlt2, Option.getD_some]
      simp only [w', List.getElem_ofFn, wordAssignment, mask, OracleCircuit.lookup]
    have hxi : OracleCircuit.lookup (x ++ y) i = OracleCircuit.lookup x i := by
      simp only [OracleCircuit.lookup, List.getElem?_append_left (by rw [hx_len]; exact hin)]
    have hyi : OracleCircuit.lookup (x ++ y) (n + i) = OracleCircuit.lookup y i := by
      simp only [OracleCircuit.lookup]
      rw [List.getElem?_append_right (by rw [hx_len]; exact Nat.le_add_right n i),
        hx_len, Nat.add_sub_cancel_left]
    rw [hl1, hl2, hxi, hyi]
    cases OracleCircuit.lookup x i <;> cases OracleCircuit.lookup y i <;>
      cases OracleCircuit.lookup k i <;> cases OracleCircuit.lookup k (n + i) <;> rfl
  have hlb := ip2_depth2_tc0_exp_lower_bound n W C' hW' hcomp'
  simpa only [C', flipDepth2Circuit, List.length_map] using hlb

private theorem two_mul_add_two_lt_two_pow (B k : Nat) :
    let m := 2 * B + 4 * k + 8
    (2 * B + 1) * (2 ^ (m + 2)) ^ (2 * k) < 2 ^ (2 ^ m) := by
  intro m
  have hB : 2 * B + 1 < 2 ^ (2 * B + 1) := lt_two_pow_self (2 * B + 1)
  have hm4 : 4 ≤ m := by dsimp only [m]; clear * -; omega
  obtain ⟨d, hd⟩ : ∃ d, m = d + 4 := ⟨m - 4, Nat.sub_add_cancel hm4 |>.symm⟩
  have hsq : m * m ≤ 2 ^ m := hd ▸ sq_add_four_le_two_pow d
  have h1 : 2 * k * (m + 2) ≤ 2 * k * m + m := by
    have hk_le : 4 * k ≤ m := by dsimp only [m]; clear * -; omega
    rw [Nat.mul_add, Nat.mul_comm (2 * k) 2, ← Nat.mul_assoc 2 2 k]
    exact Nat.add_le_add_left hk_le _
  have h2 : (2 * k + 2) * m ≤ m * m := Nat.mul_le_mul_right m (by dsimp only [m]; clear * -; omega)
  have hB_m : 2 * B + 1 ≤ m := by dsimp only [m]; clear * -; omega
  have hkm : 2 * B + 1 + 2 * k * (m + 2) ≤ (2 * k + 2) * m := by
    rw [Nat.add_mul]; clear * - h1 hB_m; omega
  have hexp : 2 * B + 1 + (m + 2) * (2 * k) < 2 ^ m := by
    rw [Nat.mul_comm (m + 2) (2 * k)]
    have hlt_m : 2 * k + 2 < m := by dsimp only [m]; clear * -; omega
    have hstrict : (2 * k + 2) * m < m * m := Nat.mul_lt_mul_of_pos_right hlt_m (Nat.lt_of_lt_of_le (by decide : 0 < 4) hm4)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hkm hstrict) hsq
  calc
    (2 * B + 1) * (2 ^ (m + 2)) ^ (2 * k)
        < 2 ^ (2 * B + 1) * 2 ^ ((m + 2) * (2 * k)) := by
          rw [← Nat.pow_mul]
          exact Nat.mul_lt_mul_of_pos_right hB (Nat.pow_pos (by decide))
    _ = 2 ^ (2 * B + 1 + (m + 2) * (2 * k)) := by rw [← Nat.pow_add]
    _ < 2 ^ (2 ^ m) := two_pow_lt_nat hexp

/-- **`G10a` Asymptotic Separation `Depth-3 TC^0 ⊄ Depth-2 PolyWeight TC^0` (`[propext, Quot.sound]`):**
No key `k` admits a polynomial-size, polynomial-weight depth-2 `MAJ ∘ LTF` circuit family,
while `keyedDepth3TC0Family []` belongs to `InDepth3TC0` (and `InTC0`). -/
theorem keyedDepth3Family_not_in_depth2_polyweight (k : Word) :
    ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family k) := by
  rintro ⟨A, deg, C, hW, hsz, hcomp⟩
  let B := A + 1
  let B' := 2 * B * B + 2 * B
  let m := 2 * B' + 4 * deg + 8
  let n := 2 * 2 ^ m
  have hn2 : n / 2 = 2 ^ m := Nat.mul_div_right _ (by decide)
  have hlb := (keyedDepth3Family_beats_depth2_tc0 k n (A * (n + 2) ^ deg) (C n) (hW n)
    (fun x hx y hy => hcomp n x hx y hy)).2
  have hsz_n := hsz n
  have hprod : ((C n).gates.length + 1) * (2 * (A * (n + 2) ^ deg) + 1) ≤
      (2 * B + 1) ^ 2 * ((n + 2) ^ deg) ^ 2 := by
    have hpow_pos : 1 ≤ (n + 2) ^ deg := Nat.one_le_pow deg (n + 2) (Nat.succ_pos _)
    have h1 : (C n).gates.length + 1 ≤ B * (n + 2) ^ deg :=
      Nat.le_trans (Nat.add_le_add_right hsz_n 1)
        (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hpow_pos _)
    have h2 : 2 * (A * (n + 2) ^ deg) + 1 ≤ (2 * B + 1) * (n + 2) ^ deg := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add 2 A 1, Nat.mul_one, Nat.add_mul, Nat.mul_assoc 2 A]
      clear * - hpow_pos; omega
    have h1' : (C n).gates.length + 1 ≤ (2 * B + 1) * (n + 2) ^ deg :=
      Nat.le_trans h1 (Nat.mul_le_mul_right _ (by dsimp only [B]; clear * -; omega))
    calc ((C n).gates.length + 1) * (2 * (A * (n + 2) ^ deg) + 1)
        ≤ ((2 * B + 1) * (n + 2) ^ deg) * ((2 * B + 1) * (n + 2) ^ deg) := Nat.mul_le_mul h1' h2
      _ = (2 * B + 1) ^ 2 * ((n + 2) ^ deg) ^ 2 := by
        rw [Nat.mul_assoc, Nat.mul_left_comm ((n + 2) ^ deg) (2 * B + 1), ← Nat.mul_assoc (2 * B + 1),
          ← Nat.pow_two (2 * B + 1), ← Nat.pow_two ((n + 2) ^ deg)]
  have hn_le : n + 2 ≤ 2 ^ (m + 2) := by
    dsimp only [n]; rw [Nat.pow_add 2 m 2, show (2 : Nat) ^ 2 = 4 from rfl]
    have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow; generalize 2 ^ m = p at hm1 ⊢; clear * - hm1; omega
  have hpow2 : (2 * B + 1) ^ 2 * ((n + 2) ^ deg) ^ 2 ≤
      (2 * B' + 1) * (2 ^ (m + 2)) ^ (2 * deg) := by
    have hsq_B : (2 * B + 1) ^ 2 = 2 * B' + 1 := by
      dsimp only [B']
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      rw [Nat.mul_assoc 2 B (2 * B), Nat.mul_left_comm B 2 B, Nat.mul_assoc 2 B B]
      generalize 2 * (2 * (B * B)) = X; clear * -; omega
    have hdeg_le : ((n + 2) ^ deg) ^ 2 ≤ (2 ^ (m + 2)) ^ (2 * deg) := by
      rw [← Nat.pow_mul, Nat.mul_comm deg 2]
      exact Nat.pow_le_pow_left hn_le (2 * deg)
    rw [hsq_B]
    exact Nat.mul_le_mul_left _ hdeg_le
  have hlt : (2 * B' + 1) * (2 ^ (m + 2)) ^ (2 * deg) < 2 ^ (2 ^ m) :=
    two_mul_add_two_lt_two_pow B' deg
  rw [hn2] at hlb
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans hlb (Nat.le_trans hprod hpow2)) hlt)

/-- **`G10a` Headline Separation (`depth3_tc0_separates_from_depth2_polyweight_tc0`,
100% `[propext, Quot.sound]`):** `Depth-3 TC^0 ⊄ Depth-2 PolyWeight TC^0`. -/
theorem depth3_tc0_separates_from_depth2_polyweight_tc0 :
    InDepth3TC0 (keyedDepth3TC0Family []) ∧
    InTC0 (keyedDepth3TC0Family []) ∧
    ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family []) ∧
    (∀ k : Word, ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family k)) :=
  ⟨keyedDepth3TC0Family_in_depth3_tc0.1,
   keyedDepth3TC0Family_in_depth3_tc0.2,
   keyedDepth3Family_not_in_depth2_polyweight [],
   keyedDepth3Family_not_in_depth2_polyweight⟩

private theorem xor_parityWord_dist (l₁ l₂ : List Bool) (h : l₁.length = l₂.length) :
    xor (parityWord l₁) (parityWord l₂) =
      parityWord ((List.range l₁.length).map fun r =>
        xor (OracleCircuit.lookup l₁ r) (OracleCircuit.lookup l₂ r)) := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ with | nil => rfl | cons _ _ => cases h
  | cons c cs ih =>
      cases l₂ with
      | nil => cases h
      | cons d ds =>
          rw [List.length_cons, List.range_succ_eq_map, List.map_cons, parityWord_cons,
            parityWord_cons, parityWord_cons, List.map_map]
          have hcon : (List.range cs.length).map
                ((fun r => xor (OracleCircuit.lookup (c :: cs) r) (OracleCircuit.lookup (d :: ds) r)) ∘ Nat.succ) =
              (List.range cs.length).map (fun x =>
                xor (OracleCircuit.lookup cs x) (OracleCircuit.lookup ds x)) := rfl
          rw [hcon, ← ih ds (Nat.succ.inj h)]
          cases c <;> cases d <;> cases parityWord cs <;> cases parityWord ds <;> rfl

private theorem parityWord_map_point (n j : Nat) (hj : j < n) (g : Nat → Bool)
    (hz : ∀ r < n, r ≠ j → g r = false) : parityWord ((List.range n).map g) = g j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, parityWord_append,
        parityWord_cons, parityWord_nil, Bool.xor_false]
      by_cases hjn : j < n
      · rw [ih hjn fun r hr hne => hz r (Nat.lt_succ_of_lt hr) hne,
          hz n (Nat.lt_succ_self n) (Nat.ne_of_gt hjn), Bool.xor_false]
      · obtain rfl : j = n := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hjn)
        have hall : ∀ k ≤ j, parityWord ((List.range k).map g) = false := fun k hk => by
          induction k with
          | zero => rfl
          | succ k ihk =>
              rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, parityWord_append,
                parityWord_cons, parityWord_nil, Bool.xor_false, ihk (Nat.le_of_lt hk),
                hz k (Nat.lt_trans hk hj) (Nat.ne_of_lt hk), Bool.false_xor]
        rw [hall j (Nat.le_refl j), Bool.false_xor]

private theorem keyedDepth3_append_eq {n : Nat} (k x y : Word) (hx : x.length = n) (hy : y.length = n) :
    keyedDepth3TC0Family k (x ++ y) =
      parityWord ((List.range n).map fun r =>
        xor (OracleCircuit.lookup x r) (OracleCircuit.lookup k r) &&
        xor (OracleCircuit.lookup y r) (OracleCircuit.lookup k (n + r))) := by
  unfold keyedDepth3TC0Family
  dsimp only
  rw [show (x ++ y).length / 2 = n by rw [List.length_append, hx, hy]; omega]
  congr 1; apply List.map_congr_left; intro r hr
  have hrn := List.mem_range.mp hr
  have hlx : OracleCircuit.lookup (x ++ y) r = OracleCircuit.lookup x r := by
    simp only [OracleCircuit.lookup, List.getElem?_append_left (by rw [hx]; exact hrn)]
  have hly : OracleCircuit.lookup (x ++ y) (n + r) = OracleCircuit.lookup y r := by
    simp only [OracleCircuit.lookup]
    rw [List.getElem?_append_right (by rw [hx]; exact Nat.le_add_right n r),
      hx, Nat.add_sub_cancel_left]
  rw [hlx, hly]

/-- **`G10a` Key-Space Injectivity (`keyedDepth3TC0Family_key_inj`, `[propext, Quot.sound]`):**
All `2 ^ (2 * n)` keys `k ∈ wordsOfLen (2 * n)` induce **distinct** truth tables under
`keyedDepth3TC0Family`. -/
theorem keyedDepth3TC0Family_key_inj (n : Nat) {k₁ k₂ : Word}
    (hk₁ : k₁ ∈ wordsOfLen (2 * n)) (hk₂ : k₂ ∈ wordsOfLen (2 * n)) (hne : k₁ ≠ k₂) :
    ∃ z ∈ wordsOfLen (2 * n), keyedDepth3TC0Family k₁ z ≠ keyedDepth3TC0Family k₂ z := by
  have hl₁ := (mem_wordsOfLen_iff (2 * n) k₁).mp hk₁
  have hl₂ := (mem_wordsOfLen_iff (2 * n) k₂).mp hk₂
  have hex : ∃ i < 2 * n, OracleCircuit.lookup k₁ i ≠ OracleCircuit.lookup k₂ i := by
    by_contra hall
    apply hne
    apply List.ext_getElem (hl₁.trans hl₂.symm)
    intro i hi1 hi2
    have hnot : ¬(OracleCircuit.lookup k₁ i ≠ OracleCircuit.lookup k₂ i) := fun hc =>
      hall ⟨i, by omega, hc⟩
    have heq : OracleCircuit.lookup k₁ i = OracleCircuit.lookup k₂ i := by
      cases h1 : OracleCircuit.lookup k₁ i <;> cases h2 : OracleCircuit.lookup k₂ i <;>
        first | rfl | exact absurd (by rw [h1, h2]; decide) hnot
    simpa only [OracleCircuit.lookup, List.getElem?_eq_getElem hi1,
      List.getElem?_eq_getElem hi2, Option.getD_some] using heq
  obtain ⟨i, hi, hdiff⟩ := hex
  let zeroN := List.replicate n false
  have hzn : zeroN.length = n := List.length_replicate
  let z0 : Word := zeroN ++ zeroN
  have hz0 : z0 ∈ wordsOfLen (2 * n) :=
    (mem_wordsOfLen_iff (2 * n) z0).mpr (by rw [List.length_append, hzn]; omega)
  by_cases h0 : keyedDepth3TC0Family k₁ z0 ≠ keyedDepth3TC0Family k₂ z0
  · exact ⟨z0, hz0, h0⟩
  · have h0eq : keyedDepth3TC0Family k₁ z0 = keyedDepth3TC0Family k₂ z0 := by
      cases h1 : keyedDepth3TC0Family k₁ z0 <;> cases h2 : keyedDepth3TC0Family k₂ z0 <;>
        first | rfl | exact absurd (by rw [h1, h2]; decide) h0
    let j := if i < n then i else i - n
    have hjn : j < n := by dsimp only [j]; split_ifs <;> omega
    let ej := zeroN.set j true
    have hej : ej.length = n := by simp only [ej, zeroN, List.length_set, List.length_replicate]
    let z1 := if i < n then zeroN ++ ej else ej ++ zeroN
    have hz1 : z1 ∈ wordsOfLen (2 * n) := by
      apply (mem_wordsOfLen_iff (2 * n) z1).mpr
      dsimp only [z1]; split_ifs <;> rw [List.length_append, hzn, hej] <;> omega
    have hlookup_ej : ∀ r < n, OracleCircuit.lookup ej r = decide (r = j) := fun r hr => by
      have hr' : r < ej.length := hej ▸ hr
      simp only [ej, OracleCircuit.lookup, List.getElem?_eq_getElem hr', Option.getD_some,
        List.getElem_set]
      by_cases hjr : j = r
      · subst hjr; simp only [↓reduceIte, decide_true]
      · have hrj : r ≠ j := fun h => hjr h.symm
        simp only [hjr, hrj, ↓reduceIte, decide_false, zeroN, List.getElem_replicate]
    have hflip : ∀ k : Word, xor (keyedDepth3TC0Family k z0) (keyedDepth3TC0Family k z1) =
        OracleCircuit.lookup k i := fun k => by
      dsimp only [z0, z1]
      have hlookup_map : ∀ (f : Nat → Bool) (r : Nat), r < n →
          OracleCircuit.lookup ((List.range n).map f) r = f r := fun f r hr => by
        simp only [OracleCircuit.lookup, List.getElem?_map, List.getElem?_range, hr,
          Option.map_some, Option.getD_some]
      by_cases hin : i < n
      · have hj_eq : j = i := by dsimp only [j]; simp only [hin, ↓reduceIte]
        simp only [hin, ↓reduceIte, keyedDepth3_append_eq k zeroN zeroN hzn hzn,
          keyedDepth3_append_eq k zeroN ej hzn hej]
        rw [xor_parityWord_dist _ _ (by simp only [List.length_map, List.length_range]),
          List.length_map, List.length_range]
        rw [parityWord_map_point n i hin _ fun r hr hne => by
          rw [hlookup_map _ r hr, hlookup_map _ r hr, hlookup_ej r hr, hj_eq, decide_eq_false hne]
          dsimp only [zeroN]; rw [lookup_replicate_false, Bool.false_xor, Bool.xor_self]]
        rw [hlookup_map _ i hin, hlookup_map _ i hin, hlookup_ej i hin, hj_eq, decide_eq_true rfl]
        dsimp only [zeroN]; rw [lookup_replicate_false]
        cases OracleCircuit.lookup k i <;> cases OracleCircuit.lookup k (n + i) <;> rfl
      · have hj_eq : j = i - n := by dsimp only [j]; simp only [hin, ↓reduceIte]
        simp only [hin, ↓reduceIte, keyedDepth3_append_eq k zeroN zeroN hzn hzn,
          keyedDepth3_append_eq k ej zeroN hej hzn]
        rw [xor_parityWord_dist _ _ (by simp only [List.length_map, List.length_range]),
          List.length_map, List.length_range]
        rw [parityWord_map_point n j hjn _ fun r hr hne => by
          rw [hlookup_map _ r hr, hlookup_map _ r hr, hlookup_ej r hr, decide_eq_false hne]
          dsimp only [zeroN]; rw [lookup_replicate_false, Bool.false_xor, Bool.xor_self]]
        rw [hlookup_map _ j hjn, hlookup_map _ j hjn, hlookup_ej j hjn, decide_eq_true rfl,
          show n + j = i by omega]
        dsimp only [zeroN]; rw [lookup_replicate_false]
        cases OracleCircuit.lookup k j <;> cases OracleCircuit.lookup k i <;> rfl
    refine ⟨z1, hz1, fun heq => ?_⟩
    have hf1 := hflip k₁
    have hf2 := hflip k₂
    rw [h0eq, heq] at hf1
    exact hdiff (hf1.symm.trans hf2)

/-! ## Section 3: `G10b` — Sharp Depth-3 `TC^0` Razborov–Rudich Natural-Proofs Barrier -/

/-- Logarithmic bit-width `⌈log₂(n + 1)⌉` such that `n < 2 ^ posBitWidth n`. -/
def posBitWidth (n : Nat) : Nat :=
  if _h : n = 0 then 0 else posBitWidth (n / 2) + 1
decreasing_by omega

/-- Every natural number `n` is strictly less than `2 ^ posBitWidth n`. -/
theorem lt_two_pow_posBitWidth (n : Nat) : n < 2 ^ posBitWidth n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rw [posBitWidth]
      split_ifs with hn
      · subst hn; decide
      · have hdiv : n / 2 < n := by omega
        have hlt := ih (n / 2) hdiv
        rw [Nat.pow_succ, Nat.mul_two]
        omega

/-- Minimality of `posBitWidth`: whenever `n < 2 ^ b`, we have `posBitWidth n ≤ b`. -/
theorem posBitWidth_le_of_lt_two_pow : ∀ {n b : Nat}, n < 2 ^ b → posBitWidth n ≤ b
  | n, 0, h => by
      have hn : n = 0 := by omega
      rw [posBitWidth]
      split_ifs
      exact Nat.le_refl 0
  | n, b + 1, h => by
      rw [posBitWidth]
      split_ifs
      · exact Nat.zero_le _
      · have hdiv : n / 2 < 2 ^ b := by
          rw [Nat.pow_succ, Nat.mul_two] at h
          omega
        exact Nat.succ_le_succ (posBitWidth_le_of_lt_two_pow hdiv)

/-- Binary bit-width `posBitWidth` is monotone in its argument. -/
theorem posBitWidth_mono : ∀ {a b : Nat}, a ≤ b → posBitWidth a ≤ posBitWidth b
  | a, b, h => by
      induction b using Nat.strong_induction_on generalizing a with
      | h b ih =>
          rw [posBitWidth]
          split_ifs with ha
          · exact Nat.zero_le _
          · have hb : b ≠ 0 := by omega
            have hb_eq : posBitWidth b = posBitWidth (b / 2) + 1 := by
              rw [posBitWidth]
              split_ifs with hb0
              · exact absurd hb0 hb
              · rfl
            rw [hb_eq]
            exact Nat.succ_le_succ (ih (b / 2) (by omega) (a / 2) (by omega))

/-- For every `n : Nat`, `posBitWidth n ≤ n`. -/
theorem posBitWidth_le_self (n : Nat) : posBitWidth n ≤ n :=
  posBitWidth_le_of_lt_two_pow (lt_two_pow_self n)

private theorem two_mul_add_two_lt_pow_poly (A k n : Nat) :
    2 * (A * (n + 2) ^ k) * (A * (n + 2) ^ k + 1) + 2 <
      2 ^ (2 * A + 2 * k * (n + 2) + 4) := by
  have hpow : (n + 2) ^ k ≤ 2 ^ (k * (n + 2)) := by
    calc
      (n + 2) ^ k ≤ (2 ^ (n + 2)) ^ k :=
        Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow_self (n + 2))) k
      _ = 2 ^ ((n + 2) * k) := (Nat.pow_mul 2 (n + 2) k).symm
      _ = 2 ^ (k * (n + 2)) := by rw [Nat.mul_comm]
  have hpow2 : (A * (n + 2) ^ k + 1) ≤ (A + 1) * 2 ^ (k * (n + 2)) := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left A hpow) Nat.one_le_two_pow
  have hprod : 2 * (A * (n + 2) ^ k) * (A * (n + 2) ^ k + 1) + 2 ≤
      (2 * A * (A + 1) + 2) * 2 ^ (2 * k * (n + 2)) := by
    have h1 : 2 * (A * (n + 2) ^ k) ≤ (2 * A) * 2 ^ (k * (n + 2)) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left A hpow)
    have hmul := Nat.mul_le_mul h1 hpow2
    rw [Nat.mul_assoc (2 * A), Nat.mul_left_comm (2 ^ (k * (n + 2))) (A + 1), ← Nat.mul_assoc (2 * A),
      ← Nat.pow_add, show k * (n + 2) + k * (n + 2) = 2 * k * (n + 2) by rw [← Nat.two_mul, Nat.mul_assoc]] at hmul
    rw [Nat.add_mul]
    exact Nat.add_le_add hmul (Nat.le_mul_of_pos_right 2 Nat.one_le_two_pow)
  have hA_lt : 2 * A * (A + 1) + 2 < 2 ^ (2 * A + 4) := by
    have hsq : 2 * A * (A + 1) + 2 < (2 * A + 2) * (A + 2) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2 A A]
      rw [Nat.mul_comm (2 * A) 2, ← Nat.mul_assoc 2 2 A]
      generalize A * A = AA; clear * -; omega
    have hA2 : A + 2 < 2 ^ (A + 2) := lt_two_pow_self _
    have hex : (2 * A + 2) * (A + 2) ≤ 2 ^ (2 * A + 4) := by
      have h2A2 : 2 * A + 2 ≤ 2 ^ (A + 2) := by
        have h := lt_two_pow_self (A + 1)
        rw [Nat.pow_succ, Nat.mul_two]; clear * - h; omega
      have hm := Nat.mul_le_mul h2A2 (Nat.le_of_lt hA2)
      rwa [← Nat.pow_add, show A + 2 + (A + 2) = 2 * A + 4 by clear * -; omega] at hm
    exact Nat.lt_of_lt_of_le hsq hex
  calc
    2 * (A * (n + 2) ^ k) * (A * (n + 2) ^ k + 1) + 2
        ≤ (2 * A * (A + 1) + 2) * 2 ^ (2 * k * (n + 2)) := hprod
    _ < 2 ^ (2 * A + 4) * 2 ^ (2 * k * (n + 2)) :=
          Nat.mul_lt_mul_of_pos_right hA_lt Nat.one_le_two_pow
    _ = 2 ^ (2 * A + 2 * k * (n + 2) + 4) := by
          rw [← Nat.pow_add, show 2 * A + 4 + 2 * k * (n + 2) = 2 * A + 2 * k * (n + 2) + 4 by omega]

private def PureGateValid (vc prev : Nat) : OracleCircuit.Gate → Bool
  | .falsum | .verum => true
  | .input i => decide (i < vc)
  | .neg s => decide (s < prev)
  | .conj l r => decide (l < prev ∧ r < prev)
  | .oracle _ => false

private theorem pureGateValid_implies_valid {vc prev : Nat} :
    ∀ g : OracleCircuit.Gate, PureGateValid vc prev g = true → g.valid vc prev = true
  | .falsum, _ | .verum, _ => rfl
  | .input _, h | .neg _, h | .conj _ _, h => h
  | .oracle _, h => by cases h

private theorem pureGateValid_mono {vc p₁ p₂ : Nat} (hp : p₁ ≤ p₂) :
    ∀ g : OracleCircuit.Gate, PureGateValid vc p₁ g = true → PureGateValid vc p₂ g = true
  | .falsum, h | .verum, h | .input _, h => h
  | .neg _, h => decide_eq_true (Nat.lt_of_lt_of_le (decide_eq_true_eq.mp h) hp)
  | .conj _ _, h => by
      have ⟨h1, h2⟩ := decide_eq_true_eq.mp h
      exact decide_eq_true ⟨Nat.lt_of_lt_of_le h1 hp, Nat.lt_of_lt_of_le h2 hp⟩
  | .oracle _, h => by cases h

private theorem pureGateValid_encode_length {vc G : Nat} :
    ∀ g : OracleCircuit.Gate, PureGateValid vc G g = true →
      (OracleCircuit.encodeGate g).length ≤ vc + 2 * G + 5
  | .falsum, _ | .verum, _ => by
      simp only [OracleCircuit.encodeGate, List.length_cons, List.length_nil]
      omega
  | .input i, h => by
      have hi := decide_eq_true_eq.mp h
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]
      omega
  | .neg s, h => by
      have hs := decide_eq_true_eq.mp h
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]
      omega
  | .conj l r, h => by
      have ⟨hl, hr⟩ := decide_eq_true_eq.mp h
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]
      omega
  | .oracle _, h => by cases h

private def ValidGateList (vc : Nat) (gs : List OracleCircuit.Gate) : Prop :=
  ∀ i (hi : i < gs.length), PureGateValid vc i (gs[i]'hi) = true

private theorem validGateList_append_one {vc : Nat} {gs : List OracleCircuit.Gate}
    {g : OracleCircuit.Gate} (hgs : ValidGateList vc gs)
    (hg : PureGateValid vc gs.length g = true) :
    ValidGateList vc (gs ++ [g]) := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hil : i < gs.length
  · rw [List.getElem_append_left hil]
    exact hgs i hil
  · have hieq : i = gs.length := by omega
    subst hieq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact hg

private theorem validGateList_implies_wellFormed {vc out : Nat} {gs : List OracleCircuit.Gate}
    (hout : out < gs.length) (hgs : ValidGateList vc gs) :
    (OracleCircuit.Circuit.mk vc gs out).WellFormed :=
  ⟨hout, fun ⟨i, hi⟩ => pureGateValid_implies_valid _ (hgs i hi)⟩

private theorem validGateList_encodeGates_length {vc : Nat} (gs : List OracleCircuit.Gate)
    (hgs : ValidGateList vc gs) :
    (OracleCircuit.encodeGates gs).length ≤ gs.length * (vc + 2 * gs.length + 5) := by
  suffices h : ∀ sub : List OracleCircuit.Gate,
      (∀ g ∈ sub, PureGateValid vc gs.length g = true) →
      (OracleCircuit.encodeGates sub).length ≤ sub.length * (vc + 2 * gs.length + 5) by
    apply h gs
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    exact pureGateValid_mono (Nat.le_of_lt hi) _ (hgs i hi)
  intro sub hsub
  induction sub with
  | nil => simp only [OracleCircuit.encodeGates, List.flatMap_nil, List.length_nil, Nat.zero_mul,
      Nat.le_refl]
  | cons g gs' ih =>
      have hg := pureGateValid_encode_length g (hsub g List.mem_cons_self)
      have htail := ih fun g' hg' => hsub g' (List.mem_cons_of_mem g hg')
      change (OracleCircuit.encodeGate g ++ OracleCircuit.encodeGates gs').length ≤
        (gs'.length + 1) * (vc + 2 * gs.length + 5)
      rw [List.length_append, Nat.succ_mul]
      omega

private theorem evalGates_pure_length (gs : List OracleCircuit.Gate) (x prev : Word) :
    (OracleCircuit.evalGates emptyOracle x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [OracleCircuit.evalGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem lookup_evalGates_pure_lt :
    ∀ (hs : List OracleCircuit.Gate) (x prev : Word) (k : Nat),
      k < prev.length →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x hs prev) k =
        OracleCircuit.lookup prev k
  | [], _, _, _, _ => rfl
  | g :: hs, x, prev, k, hk => by
      rw [OracleCircuit.evalGates, lookup_evalGates_pure_lt hs x _ k
        (by rw [List.length_append, List.length_singleton]; omega)]
      simp only [OracleCircuit.lookup, List.getElem?_append_left hk]

private theorem lookup_evalGates_append_left (gs hs : List OracleCircuit.Gate) (x : Word)
    (k : Nat) (hk : k < gs.length) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x (gs ++ hs) []) k =
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) k := by
  rw [OracleCircuit.evalGates_append]
  exact lookup_evalGates_pure_lt hs x _ k
    (by rw [evalGates_pure_length, List.length_nil, Nat.zero_add]; exact hk)

private theorem lookup_evalGates_append_one (gs : List OracleCircuit.Gate)
    (g : OracleCircuit.Gate) (x : Word) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x (gs ++ [g]) []) gs.length =
      g.eval emptyOracle x (OracleCircuit.evalGates emptyOracle x gs []) := by
  rw [OracleCircuit.evalGates_append, OracleCircuit.evalGates, OracleCircuit.evalGates,
    OracleCircuit.lookup]
  have hlen : (OracleCircuit.evalGates emptyOracle x gs []).length = gs.length := by
    rw [evalGates_pure_length, List.length_nil, Nat.zero_add]
  rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem?_cons_zero,
    Option.getD_some]

private structure GateExt (vc : Nat) (gs₁ gs₂ : List OracleCircuit.Gate) : Prop where
  exists_suf : ∃ suf : List OracleCircuit.Gate, gs₂ = gs₁ ++ suf
  valid : ValidGateList vc gs₂

private theorem gateExt_refl {vc : Nat} {gs : List OracleCircuit.Gate}
    (h : ValidGateList vc gs) : GateExt vc gs gs :=
  ⟨⟨[], (List.append_nil gs).symm⟩, h⟩

private theorem gateExt_trans {vc : Nat} {gs₁ gs₂ gs₃ : List OracleCircuit.Gate}
    (h12 : GateExt vc gs₁ gs₂) (h23 : GateExt vc gs₂ gs₃) : GateExt vc gs₁ gs₃ := by
  obtain ⟨s1, rfl⟩ := h12.exists_suf
  obtain ⟨s2, rfl⟩ := h23.exists_suf
  exact ⟨⟨s1 ++ s2, List.append_assoc _ _ _⟩, h23.valid⟩

private theorem gateExt_length_le {vc : Nat} {gs₁ gs₂ : List OracleCircuit.Gate}
    (h : GateExt vc gs₁ gs₂) : gs₁.length ≤ gs₂.length := by
  obtain ⟨s, rfl⟩ := h.exists_suf
  rw [List.length_append]
  exact Nat.le_add_right _ _

private theorem gateExt_lookup_eq {vc : Nat} {gs₁ gs₂ : List OracleCircuit.Gate}
    (h : GateExt vc gs₁ gs₂) (x : Word) {w : Nat} (hw : w < gs₁.length) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs₂ []) w =
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs₁ []) w := by
  obtain ⟨s, rfl⟩ := h.exists_suf
  exact lookup_evalGates_append_left gs₁ s x w hw

private theorem gateExt_step {vc : Nat} {gs : List OracleCircuit.Gate} {g : OracleCircuit.Gate}
    (hgs : ValidGateList vc gs) (hg : PureGateValid vc gs.length g = true) :
    GateExt vc gs (gs ++ [g]) :=
  ⟨⟨[g], rfl⟩, validGateList_append_one hgs hg⟩

private theorem gateExt_neg {vc : Nat} {gs : List OracleCircuit.Gate}
    (hgs : ValidGateList vc gs) {a : Nat} (ha : a < gs.length) :
    GateExt vc gs (gs ++ [.neg a]) :=
  gateExt_step hgs (decide_eq_true ha)

private theorem gateExt_conj {vc : Nat} {gs : List OracleCircuit.Gate}
    (hgs : ValidGateList vc gs) {a b : Nat} (ha : a < gs.length) (hb : b < gs.length) :
    GateExt vc gs (gs ++ [.conj a b]) :=
  gateExt_step hgs (decide_eq_true ⟨ha, hb⟩)

private theorem eval_append_neg (gs : List OracleCircuit.Gate) (a : Nat) (x : Word) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x (gs ++ [.neg a]) []) gs.length =
      !(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a) := by
  simpa only [OracleCircuit.Gate.eval] using lookup_evalGates_append_one gs (.neg a) x

private theorem eval_append_conj (gs : List OracleCircuit.Gate) (a b : Nat) (x : Word) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x (gs ++ [.conj a b]) []) gs.length =
      (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a &&
       OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b) := by
  simpa only [OracleCircuit.Gate.eval] using lookup_evalGates_append_one gs (.conj a b) x

private def emitXor (gs : List OracleCircuit.Gate) (a b : Nat) : List OracleCircuit.Gate × Nat :=
  let n := gs.length
  let tail : List OracleCircuit.Gate :=
    [.neg a, .neg b, .conj a (n + 1), .conj n b, .neg (n + 2), .neg (n + 3),
     .conj (n + 4) (n + 5), .neg (n + 6)]
  (gs ++ tail, n + 7)

private theorem xor_nand_eq (a b : Bool) : (!(!(a && !b) && !(!a && b))) = xor a b := by
  cases a <;> cases b <;> rfl

private theorem or_deMorgan_eq (a b : Bool) : (!(!a && !b)) = (a || b) := by
  cases a <;> cases b <;> rfl

private theorem emitXor_spec {vc : Nat} {gs : List OracleCircuit.Gate} {a b : Nat}
    (hgs : ValidGateList vc gs) (ha : a < gs.length) (hb : b < gs.length) :
    let res := emitXor gs a b
    GateExt vc gs res.1 ∧ res.1.length = gs.length + 8 ∧ res.2 < res.1.length ∧
      ∀ x : Word,
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x res.1 []) res.2 =
          xor (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a)
              (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b) := by
  let n := gs.length
  let g0 : List OracleCircuit.Gate := gs ++ [.neg a]
  let g1 : List OracleCircuit.Gate := g0 ++ [.neg b]
  let g2 : List OracleCircuit.Gate := g1 ++ [.conj a (n + 1)]
  let g3 : List OracleCircuit.Gate := g2 ++ [.conj n b]
  let g4 : List OracleCircuit.Gate := g3 ++ [.neg (n + 2)]
  let g5 : List OracleCircuit.Gate := g4 ++ [.neg (n + 3)]
  let g6 : List OracleCircuit.Gate := g5 ++ [.conj (n + 4) (n + 5)]
  let g7 : List OracleCircuit.Gate := g6 ++ [.neg (n + 6)]
  have hg7_eq : g7 = (emitXor gs a b).1 := by
    simp only [emitXor, g7, g6, g5, g4, g3, g2, g1, g0, n, List.append_assoc, List.cons_append, List.nil_append]
  have hl0 : g0.length = n + 1 := by rw [List.length_append, List.length_singleton]
  have hl1 : g1.length = n + 2 := by rw [List.length_append, List.length_singleton, hl0]
  have hl2 : g2.length = n + 3 := by rw [List.length_append, List.length_singleton, hl1]
  have hl3 : g3.length = n + 4 := by rw [List.length_append, List.length_singleton, hl2]
  have hl4 : g4.length = n + 5 := by rw [List.length_append, List.length_singleton, hl3]
  have hl5 : g5.length = n + 6 := by rw [List.length_append, List.length_singleton, hl4]
  have hl6 : g6.length = n + 7 := by rw [List.length_append, List.length_singleton, hl5]
  have e0 : GateExt vc gs g0 := gateExt_neg hgs ha
  have e1 : GateExt vc g0 g1 := gateExt_neg e0.valid (by rw [hl0]; exact Nat.lt_succ_of_lt hb)
  have e2 : GateExt vc g1 g2 := gateExt_conj e1.valid (by rw [hl1]; exact Nat.lt_of_lt_of_le ha (Nat.le_add_right _ 2)) (by rw [hl1]; exact Nat.lt_succ_self _)
  have e3 : GateExt vc g2 g3 := gateExt_conj e2.valid (by rw [hl2]; exact Nat.add_lt_add_left (by decide : 0 < 3) n) (by rw [hl2]; exact Nat.lt_of_lt_of_le hb (Nat.le_add_right _ 3))
  have e4 : GateExt vc g3 g4 := gateExt_neg e3.valid (by rw [hl3]; exact Nat.add_lt_add_left (by decide : 2 < 4) n)
  have e5 : GateExt vc g4 g5 := gateExt_neg e4.valid (by rw [hl4]; exact Nat.add_lt_add_left (by decide : 3 < 5) n)
  have e6 : GateExt vc g5 g6 := gateExt_conj e5.valid (by rw [hl5]; exact Nat.add_lt_add_left (by decide : 4 < 6) n) (by rw [hl5]; exact Nat.lt_succ_self _)
  have e7 : GateExt vc g6 g7 := gateExt_neg e6.valid (by rw [hl6]; exact Nat.lt_succ_self _)
  have ext07 := gateExt_trans e0 (gateExt_trans e1 (gateExt_trans e2 (gateExt_trans e3 (gateExt_trans e4 (gateExt_trans e5 (gateExt_trans e6 e7))))))
  have hlen : (emitXor gs a b).1.length = gs.length + 8 := by
    simp only [emitXor, List.length_append, List.length_cons, List.length_nil]
  refine ⟨hg7_eq ▸ ext07, hlen, by rw [hlen]; exact Nat.lt_succ_self _, fun x => ?_⟩
  rw [← hg7_eq]; change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x g7 []) (n + 7) = _
  have l0 := eval_append_neg gs a x
  have l1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x g1 []) (n + 1) =
      !(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b) := by
    rw [← hl0, eval_append_neg, gateExt_lookup_eq e0 x hb]
  have l2 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x g2 []) (n + 2) =
      (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a &&
       !(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b)) := by
    rw [← hl1, eval_append_conj, gateExt_lookup_eq (gateExt_trans e0 e1) x ha, l1]
  have l3 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x g3 []) (n + 3) =
      (!(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a) &&
       OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b) := by
    have e12 := gateExt_trans e1 e2
    rw [← hl2, eval_append_conj, gateExt_lookup_eq e12 x (by rw [hl0]; exact Nat.lt_succ_self _), l0, gateExt_lookup_eq (gateExt_trans e0 e12) x hb]
  have l4 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x g4 []) (n + 4) =
      !(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a &&
        !(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b)) := by
    rw [← hl3, eval_append_neg, gateExt_lookup_eq e3 x (by rw [hl2]; exact Nat.lt_succ_self _), l2]
  have l5 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x g5 []) (n + 5) =
      !(!(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a) &&
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b) := by
    rw [← hl4, eval_append_neg, gateExt_lookup_eq e4 x (by rw [hl3]; exact Nat.lt_succ_self _), l3]
  have l6 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x g6 []) (n + 6) =
      (!(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a &&
         !(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b)) &&
       !(!(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a) &&
         OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b)) := by
    rw [← hl5, eval_append_conj, gateExt_lookup_eq e5 x (by rw [hl4]; exact Nat.lt_succ_self _), l4, l5]
  rw [← hl6, eval_append_neg, l6]
  exact xor_nand_eq _ _

attribute [local irreducible] emitXor

private def emitOr (gs : List OracleCircuit.Gate) (a b : Nat) : List OracleCircuit.Gate × Nat :=
  let n := gs.length
  let tail : List OracleCircuit.Gate := [.neg a, .neg b, .conj n (n + 1), .neg (n + 2)]
  (gs ++ tail, n + 3)

private theorem emitOr_spec {vc : Nat} {gs : List OracleCircuit.Gate} {a b : Nat}
    (hgs : ValidGateList vc gs) (ha : a < gs.length) (hb : b < gs.length) :
    let res := emitOr gs a b
    GateExt vc gs res.1 ∧ res.1.length = gs.length + 4 ∧ res.2 < res.1.length ∧
      ∀ x : Word,
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x res.1 []) res.2 =
          (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a ||
           OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b) := by
  let n := gs.length
  let g0 : List OracleCircuit.Gate := gs ++ [.neg a]
  let g1 : List OracleCircuit.Gate := g0 ++ [.neg b]
  let g2 : List OracleCircuit.Gate := g1 ++ [.conj n (n + 1)]
  let g3 : List OracleCircuit.Gate := g2 ++ [.neg (n + 2)]
  have hg3_eq : g3 = (emitOr gs a b).1 := by
    simp only [emitOr, g3, g2, g1, g0, n, List.append_assoc, List.cons_append, List.nil_append]
  have hl0 : g0.length = n + 1 := by rw [List.length_append, List.length_singleton]
  have hl1 : g1.length = n + 2 := by rw [List.length_append, List.length_singleton, hl0]
  have hl2 : g2.length = n + 3 := by rw [List.length_append, List.length_singleton, hl1]
  have e0 : GateExt vc gs g0 := gateExt_neg hgs ha
  have e1 : GateExt vc g0 g1 := gateExt_neg e0.valid (by rw [hl0]; exact Nat.lt_succ_of_lt hb)
  have e2 : GateExt vc g1 g2 := gateExt_conj e1.valid (by rw [hl1]; exact Nat.add_lt_add_left (by decide : 0 < 2) n) (by rw [hl1]; exact Nat.lt_succ_self _)
  have e3 : GateExt vc g2 g3 := gateExt_neg e2.valid (by rw [hl2]; exact Nat.lt_succ_self _)
  have ext03 := gateExt_trans e0 (gateExt_trans e1 (gateExt_trans e2 e3))
  have hlen : (emitOr gs a b).1.length = gs.length + 4 := by
    simp only [emitOr, List.length_append, List.length_cons, List.length_nil]
  refine ⟨hg3_eq ▸ ext03, hlen, by rw [hlen]; exact Nat.lt_succ_self _, fun x => ?_⟩
  rw [← hg3_eq]; change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x g3 []) (n + 3) = _
  have l0 := eval_append_neg gs a x
  have l1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x g1 []) (n + 1) =
      !(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b) := by
    rw [← hl0, eval_append_neg, gateExt_lookup_eq e0 x hb]
  have l2 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x g2 []) (n + 2) =
      (!(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a) &&
       !(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b)) := by
    rw [← hl1, eval_append_conj, gateExt_lookup_eq e1 x (by rw [hl0]; exact Nat.lt_succ_self _), l0, l1]
  rw [← hl2, eval_append_neg, l2]
  exact or_deMorgan_eq _ _

attribute [local irreducible] emitOr

private def boolNat (b : Bool) : Nat := if b then 1 else 0

private def bitsVal (v : Word) : List Nat → Nat
  | [] => 0
  | w :: ws => boolNat (OracleCircuit.lookup v w) + 2 * bitsVal v ws

private theorem bitsVal_congr {v₁ v₂ : Word} :
    ∀ {ws : List Nat}, (∀ w ∈ ws, OracleCircuit.lookup v₁ w = OracleCircuit.lookup v₂ w) →
      bitsVal v₁ ws = bitsVal v₂ ws
  | [], _ => rfl
  | w :: ws, h => by
      simp only [bitsVal]
      rw [h w List.mem_cons_self, bitsVal_congr (fun u hu => h u (List.mem_cons_of_mem w hu))]

private theorem bitsVal_lt_two_pow (v : Word) : ∀ ws : List Nat, bitsVal v ws < 2 ^ ws.length
  | [] => Nat.zero_lt_one
  | w :: ws => by
      have ih := bitsVal_lt_two_pow v ws
      have hb : boolNat (OracleCircuit.lookup v w) ≤ 1 := by
        cases OracleCircuit.lookup v w <;> decide
      simp only [bitsVal, List.length_cons, Nat.pow_succ, Nat.mul_two]
      omega

private def emitFullAdder (gs : List OracleCircuit.Gate) (a b cin : Nat) :
    List OracleCircuit.Gate × Nat × Nat :=
  let (gs1, s1) := emitXor gs a b
  let (gs2, sum) := emitXor gs1 s1 cin
  let n2 := gs2.length
  let tail : List OracleCircuit.Gate := [.conj a b, .conj cin s1]
  let gs3 := gs2 ++ tail
  let (gs4, cout) := emitOr gs3 n2 (n2 + 1)
  (gs4, sum, cout)

private theorem gateExt_append2 {vc : Nat} {gs : List OracleCircuit.Gate}
    {g₁ g₂ : OracleCircuit.Gate} (hgs : ValidGateList vc gs)
    (hg₁ : PureGateValid vc gs.length g₁ = true)
    (hg₂ : PureGateValid vc (gs.length + 1) g₂ = true) :
    GateExt vc gs (gs ++ [g₁, g₂]) := by
  have h1 := gateExt_step hgs hg₁
  have hlen1 : (gs ++ [g₁]).length = gs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  have h2 := gateExt_step h1.valid (hlen1 ▸ hg₂)
  simpa only [List.append_assoc, List.singleton_append] using gateExt_trans h1 h2

private theorem lookup_evalGates_append2_zero (gs : List OracleCircuit.Gate)
    (g₁ g₂ : OracleCircuit.Gate) (x : Word) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x (gs ++ [g₁, g₂]) []) gs.length =
      g₁.eval emptyOracle x (OracleCircuit.evalGates emptyOracle x gs []) := by
  have h := lookup_evalGates_append_left (gs ++ [g₁]) [g₂] x gs.length
    (by rw [List.length_append, List.length_singleton]; omega)
  rw [List.append_assoc, List.singleton_append] at h
  rw [h, lookup_evalGates_append_one]

private theorem lookup_evalGates_append2_one (gs : List OracleCircuit.Gate)
    (g₁ g₂ : OracleCircuit.Gate) (x : Word) :
    OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x (gs ++ [g₁, g₂]) []) (gs.length + 1) =
      g₂.eval emptyOracle x (OracleCircuit.evalGates emptyOracle x (gs ++ [g₁]) []) := by
  have hlen : (gs ++ [g₁]).length = gs.length + 1 := by
    rw [List.length_append, List.length_singleton]
  rw [← List.singleton_append, ← List.append_assoc, ← hlen]
  exact lookup_evalGates_append_one (gs ++ [g₁]) g₂ x

private theorem fullAdder_bool_eq (a b c : Bool) :
    boolNat (xor (xor a b) c) + 2 * boolNat ((a && b) || (c && xor a b)) =
      boolNat a + boolNat b + boolNat c := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem emitFullAdder_spec {vc : Nat} {gs : List OracleCircuit.Gate} {a b cin : Nat}
    (hgs : ValidGateList vc gs) (ha : a < gs.length) (hb : b < gs.length)
    (hcin : cin < gs.length) :
    let res := emitFullAdder gs a b cin
    GateExt vc gs res.1 ∧ res.1.length = gs.length + 22 ∧
      res.2.1 < res.1.length ∧ res.2.2 < res.1.length ∧
      ∀ x : Word,
        let v := OracleCircuit.evalGates emptyOracle x gs []
        let v' := OracleCircuit.evalGates emptyOracle x res.1 []
        boolNat (OracleCircuit.lookup v' res.2.1) + 2 * boolNat (OracleCircuit.lookup v' res.2.2) =
          boolNat (OracleCircuit.lookup v a) + boolNat (OracleCircuit.lookup v b) +
            boolNat (OracleCircuit.lookup v cin) := by
  have ⟨e1, hlen1, hs1_lt, hs1_ev⟩ := emitXor_spec hgs ha hb
  let gs1 := (emitXor gs a b).1
  let s1 := (emitXor gs a b).2
  have ha1 : a < gs1.length := Nat.lt_of_lt_of_le ha (gateExt_length_le e1)
  have hb1 : b < gs1.length := Nat.lt_of_lt_of_le hb (gateExt_length_le e1)
  have hcin1 : cin < gs1.length := Nat.lt_of_lt_of_le hcin (gateExt_length_le e1)
  have ⟨e2, hlen2, hsum_lt, hsum_ev⟩ := emitXor_spec e1.valid hs1_lt hcin1
  let gs2 := (emitXor gs1 s1 cin).1
  let sum := (emitXor gs1 s1 cin).2
  have e12 : GateExt vc gs gs2 := gateExt_trans e1 e2
  have ha2 : a < gs2.length := Nat.lt_of_lt_of_le ha (gateExt_length_le e12)
  have hb2 : b < gs2.length := Nat.lt_of_lt_of_le hb (gateExt_length_le e12)
  have hcin2 : cin < gs2.length := Nat.lt_of_lt_of_le hcin (gateExt_length_le e12)
  have hs1_2 : s1 < gs2.length := Nat.lt_of_lt_of_le hs1_lt (gateExt_length_le e2)
  let gs3 : List OracleCircuit.Gate := gs2 ++ [.conj a b, .conj cin s1]
  have e23 : GateExt vc gs2 gs3 := gateExt_append2 e2.valid
    (decide_eq_true ⟨ha2, hb2⟩)
    (decide_eq_true ⟨Nat.lt_succ_of_lt hcin2, Nat.lt_succ_of_lt hs1_2⟩)
  have hlen3 : gs3.length = gs2.length + 2 := by
    simp only [gs3, List.length_append, List.length_cons, List.length_nil]
  have hn2_lt : gs2.length < gs3.length := hlen3.symm ▸ Nat.lt_add_of_pos_right (by decide : 0 < 2)
  have hn2p1_lt : gs2.length + 1 < gs3.length := hlen3.symm ▸ Nat.lt_succ_self _
  have ⟨e4, hlen4, hcout_lt, hcout_ev⟩ := emitOr_spec e23.valid hn2_lt hn2p1_lt
  let gs4 := (emitOr gs3 gs2.length (gs2.length + 1)).1
  have e24 : GateExt vc gs2 gs4 := gateExt_trans e23 e4
  have ext04 : GateExt vc gs gs4 := gateExt_trans e12 e24
  have hlen_tot : gs4.length = gs.length + 22 := by rw [hlen4, hlen3, hlen2, hlen1]
  refine ⟨ext04, hlen_tot, Nat.lt_of_lt_of_le hsum_lt (gateExt_length_le e24), hcout_lt, fun x => ?_⟩
  change boolNat (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs4 []) sum) +
      2 * boolNat (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs4 [])
        (emitOr gs3 gs2.length (gs2.length + 1)).2) = _
  rw [gateExt_lookup_eq e24 x hsum_lt, hsum_ev x, gateExt_lookup_eq e1 x hcin, hs1_ev x, hcout_ev x]
  have lc1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs3 []) gs2.length =
      (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a &&
       OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b) := by
    rw [lookup_evalGates_append2_zero]
    simp only [OracleCircuit.Gate.eval, gateExt_lookup_eq e12 x ha, gateExt_lookup_eq e12 x hb]
  have lc2 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs3 []) (gs2.length + 1) =
      (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) cin &&
       xor (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a)
           (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b)) := by
    rw [lookup_evalGates_append2_one]
    have ea : GateExt vc gs2 (gs2 ++ [OracleCircuit.Gate.conj a b]) := gateExt_step e2.valid (decide_eq_true ⟨ha2, hb2⟩)
    rw [OracleCircuit.Gate.eval, gateExt_lookup_eq (gateExt_trans e12 ea) x hcin,
      gateExt_lookup_eq (gateExt_trans e2 ea) x hs1_lt, hs1_ev x]
  rw [lc1, lc2]
  exact fullAdder_bool_eq _ _ _

attribute [local irreducible] emitFullAdder

private def emitVecAddCarry (gs : List OracleCircuit.Gate) (cin : Nat) :
    List Nat → List Nat → List OracleCircuit.Gate × List Nat × Nat
  | [], _ | _, [] => (gs, [], cin)
  | a :: as, b :: bs =>
      let (gs1, s, c) := emitFullAdder gs a b cin
      let (gs2, ss, cout) := emitVecAddCarry gs1 c as bs
      (gs2, s :: ss, cout)

private theorem emitVecAddCarry_spec {vc : Nat}
    (as bs : List Nat) (gs : List OracleCircuit.Gate) (cin : Nat)
    (hgs : ValidGateList vc gs) (hcin : cin < gs.length) (hlen : as.length = bs.length)
    (has : ∀ w ∈ as, w < gs.length) (hbs : ∀ w ∈ bs, w < gs.length) :
    let res := emitVecAddCarry gs cin as bs
    GateExt vc gs res.1 ∧ res.1.length = gs.length + 22 * as.length ∧
      res.2.1.length = as.length ∧ (∀ w ∈ res.2.1, w < res.1.length) ∧ res.2.2 < res.1.length ∧
      ∀ x : Word,
        let v := OracleCircuit.evalGates emptyOracle x gs []
        let v' := OracleCircuit.evalGates emptyOracle x res.1 []
        bitsVal v' res.2.1 + 2 ^ as.length * boolNat (OracleCircuit.lookup v' res.2.2) =
          bitsVal v as + bitsVal v bs + boolNat (OracleCircuit.lookup v cin) := by
  induction as generalizing bs gs cin with
  | nil =>
      cases bs with
      | nil =>
          exact ⟨gateExt_refl hgs, by simp only [emitVecAddCarry, List.length_nil, Nat.mul_zero, Nat.add_zero],
            rfl, (fun _ h => by cases h), hcin,
            (fun x => by simp only [emitVecAddCarry, bitsVal, List.length_nil, Nat.pow_zero, Nat.one_mul])⟩
      | cons _ _ => cases hlen
  | cons a as ih =>
      cases bs with
      | nil => cases hlen
      | cons b bs =>
          have ha : a < gs.length := has a List.mem_cons_self
          have hb : b < gs.length := hbs b List.mem_cons_self
          have ⟨e1, hlen1, hs_lt, hc_lt, hev1⟩ := emitFullAdder_spec hgs ha hb hcin
          let gs1 := (emitFullAdder gs a b cin).1
          let s := (emitFullAdder gs a b cin).2.1
          let c := (emitFullAdder gs a b cin).2.2
          rcases ih bs gs1 c e1.valid hc_lt (Nat.succ.inj hlen)
            (fun w hw => Nat.lt_of_lt_of_le (has w (List.mem_cons_of_mem a hw)) (gateExt_length_le e1))
            (fun w hw => Nat.lt_of_lt_of_le (hbs w (List.mem_cons_of_mem b hw)) (gateExt_length_le e1))
            with ⟨e2, hlen2, hss_len, hss_lt, hcout_lt, hev2⟩
          refine ⟨gateExt_trans e1 e2, ?_, ?_, ?_, hcout_lt, fun x => ?_⟩
          · change (emitVecAddCarry gs1 c as bs).1.length = gs.length + 22 * (as.length + 1)
            rw [hlen2, hlen1, Nat.mul_succ, Nat.add_right_comm, Nat.add_assoc]
          · change ((emitVecAddCarry gs1 c as bs).2.1.length + 1) = as.length + 1; rw [hss_len]
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact Nat.lt_of_lt_of_le hs_lt (gateExt_length_le e2)
            · exact hss_lt w hw'
          · have hs_eq := gateExt_lookup_eq e2 x hs_lt
            have he2 := hev2 x; have he1 := hev1 x
            have hbv_a := bitsVal_congr fun w hw => gateExt_lookup_eq e1 x (has w (List.mem_cons_of_mem a hw))
            have hbv_b := bitsVal_congr fun w hw => gateExt_lookup_eq e1 x (hbs w (List.mem_cons_of_mem b hw))
            change bitsVal (OracleCircuit.evalGates emptyOracle x (emitVecAddCarry gs1 c as bs).1 [])
                (s :: (emitVecAddCarry gs1 c as bs).2.1) +
                2 ^ (as.length + 1) * boolNat (OracleCircuit.lookup
                  (OracleCircuit.evalGates emptyOracle x (emitVecAddCarry gs1 c as bs).1 [])
                  (emitVecAddCarry gs1 c as bs).2.2) = _
            dsimp only [gs1, s, c] at he1 he2 hs_eq ⊢
            simp only [bitsVal]
            rw [hs_eq, Nat.pow_succ, Nat.mul_comm (2 ^ as.length) 2, Nat.mul_assoc, Nat.add_assoc,
              ← Nat.mul_add 2, he2, hbv_a, hbv_b]
            clear * - he1; omega

attribute [local irreducible] emitVecAddCarry

private def emitVecAdd (fWire : Nat) (gs : List OracleCircuit.Gate) (as bs : List Nat) :
    List OracleCircuit.Gate × List Nat :=
  let res := emitVecAddCarry gs fWire as bs
  (res.1, res.2.1)

private theorem emitVecAdd_spec {vc fWire : Nat}
    {as bs : List Nat} {gs : List OracleCircuit.Gate}
    (hgs : ValidGateList vc gs) (hf : fWire < gs.length) (hlen : as.length = bs.length)
    (has : ∀ w ∈ as, w < gs.length) (hbs : ∀ w ∈ bs, w < gs.length) :
    let res := emitVecAdd fWire gs as bs
    GateExt vc gs res.1 ∧ res.1.length = gs.length + 22 * as.length ∧
      res.2.length = as.length ∧ (∀ w ∈ res.2, w < res.1.length) ∧
      ∀ x : Word,
        let v := OracleCircuit.evalGates emptyOracle x gs []
        OracleCircuit.lookup v fWire = false →
        bitsVal v as + bitsVal v bs < 2 ^ as.length →
        bitsVal (OracleCircuit.evalGates emptyOracle x res.1 []) res.2 =
          bitsVal v as + bitsVal v bs := by
  have ⟨ext, hlen_g, hlen_w, hw_lt, _, hev⟩ := emitVecAddCarry_spec as bs gs fWire hgs hf hlen has hbs
  refine ⟨ext, hlen_g, hlen_w, hw_lt, fun x hff hsum => ?_⟩
  have h := hev x
  dsimp only at h
  rw [hff] at h
  have h0 : boolNat false = 0 := rfl
  have h1 : boolNat true = 1 := rfl
  change bitsVal (OracleCircuit.evalGates emptyOracle x (emitVecAddCarry gs fWire as bs).1 [])
      (emitVecAddCarry gs fWire as bs).2.1 +
      2 ^ as.length * boolNat (OracleCircuit.lookup _ (emitVecAddCarry gs fWire as bs).2.2) =
    bitsVal _ as + bitsVal _ bs + boolNat false at h
  cases hc : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x (emitVecAddCarry gs fWire as bs).1 [])
      (emitVecAddCarry gs fWire as bs).2.2 with
  | false => rw [hc, h0, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at h; exact h
  | true => rw [hc, h1, h0, Nat.mul_one, Nat.add_zero] at h; omega

private def emitBorrowStep (gs : List OracleCircuit.Gate) (a b bin : Nat) :
    List OracleCircuit.Gate × Nat :=
  let na := gs.length
  let tail1 : List OracleCircuit.Gate := [.neg a, .conj na b]
  let gs1 := gs ++ tail1
  let (gs2, orNab) := emitOr gs1 na b
  let c2 := gs2.length
  let tail3 : List OracleCircuit.Gate := [.conj bin orNab]
  let gs3 := gs2 ++ tail3
  emitOr gs3 (na + 1) c2

private theorem emitBorrowStep_spec {vc : Nat} {gs : List OracleCircuit.Gate} {a b bin : Nat}
    (hgs : ValidGateList vc gs) (ha : a < gs.length) (hb : b < gs.length)
    (hbin : bin < gs.length) :
    let res := emitBorrowStep gs a b bin
    GateExt vc gs res.1 ∧ res.1.length = gs.length + 11 ∧ res.2 < res.1.length ∧
      ∀ x : Word,
        let v := OracleCircuit.evalGates emptyOracle x gs []
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x res.1 []) res.2 =
          ((!(OracleCircuit.lookup v a) && OracleCircuit.lookup v b) ||
           (OracleCircuit.lookup v bin && (!(OracleCircuit.lookup v a) || OracleCircuit.lookup v b))) := by
  let na := gs.length
  let gs1 : List OracleCircuit.Gate := gs ++ [.neg a, .conj na b]
  have e01 : GateExt vc gs gs1 := gateExt_append2 hgs (decide_eq_true ha)
    (decide_eq_true ⟨Nat.lt_succ_self na, Nat.lt_succ_of_lt hb⟩)
  have hlen1 : gs1.length = na + 2 := by
    simp only [gs1, na, List.length_append, List.length_cons, List.length_nil]
  have hna1 : na < gs1.length := hlen1.symm ▸ Nat.lt_add_of_pos_right (by decide : 0 < 2)
  have hb1 : b < gs1.length := Nat.lt_of_lt_of_le hb (gateExt_length_le e01)
  have ⟨e2, hlen2, hor_lt, hor_ev⟩ := emitOr_spec e01.valid hna1 hb1
  let gs2 := (emitOr gs1 na b).1
  let orNab := (emitOr gs1 na b).2
  have hbin2 : bin < gs2.length := Nat.lt_of_lt_of_le hbin (gateExt_length_le (gateExt_trans e01 e2))
  let gs3 : List OracleCircuit.Gate := gs2 ++ [.conj bin orNab]
  have e3 : GateExt vc gs2 gs3 := gateExt_step e2.valid (decide_eq_true ⟨hbin2, hor_lt⟩)
  have hlen3 : gs3.length = gs2.length + 1 := by simp only [gs3, List.length_append, List.length_singleton]
  have hna1_3 : na + 1 < gs3.length := by rw [hlen3, hlen2, hlen1]; omega
  have hc2_3 : gs2.length < gs3.length := by rw [hlen3]; omega
  have ⟨e4, hlen4, hout_lt, hout_ev⟩ := emitOr_spec e3.valid hna1_3 hc2_3
  have ext04 : GateExt vc gs (emitOr gs3 (na + 1) gs2.length).1 :=
    gateExt_trans e01 (gateExt_trans e2 (gateExt_trans e3 e4))
  have hlen_tot : (emitOr gs3 (na + 1) gs2.length).1.length = gs.length + 11 := by
    rw [hlen4, hlen3, hlen2, hlen1]
  refine ⟨ext04, hlen_tot, hout_lt, fun x => ?_⟩
  change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x (emitOr gs3 (na + 1) gs2.length).1 [])
      (emitOr gs3 (na + 1) gs2.length).2 = _
  rw [hout_ev x]
  have lna : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 []) na =
      !(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a) := by
    rw [lookup_evalGates_append2_zero]; rfl
  have lconj1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 []) (na + 1) =
      (!(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a) &&
       OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b) := by
    rw [lookup_evalGates_append2_one]
    have ea := gateExt_neg hgs ha
    simp only [OracleCircuit.Gate.eval, show na = gs.length from rfl, eval_append_neg, gateExt_lookup_eq ea x hb]
  have hna1_1 : na + 1 < gs1.length := by rw [hlen1]; omega
  have lconj1_3 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs3 []) (na + 1) =
      (!(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a) &&
       OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b) := by
    rw [gateExt_lookup_eq (gateExt_trans e2 e3) x hna1_1, lconj1]
  have lconj2 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs3 []) gs2.length =
      (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) bin &&
       (!(OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) a) ||
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) b)) := by
    have h2 := lookup_evalGates_append_one gs2 (.conj bin orNab) x
    rw [h2, OracleCircuit.Gate.eval, gateExt_lookup_eq (gateExt_trans e01 e2) x hbin,
      hor_ev x, lna, gateExt_lookup_eq e01 x hb]
  rw [lconj1_3, lconj2]

attribute [local irreducible] emitBorrowStep

private theorem two_mul_borrow_aux (a b A B : Nat) (ha : a ≤ 1) (hb : b ≤ 2) :
    (a + 2 * A < b + 2 * B) ↔ (A < B + if a < b then 1 else 0) := by
  refine if hab : a < b then ?_ else ?_
  · simp only [hab, ↓reduceIte]
    refine ⟨fun h => Nat.lt_of_not_ge fun hge => ?_,
      fun h => Nat.add_lt_add_of_lt_of_le hab (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ h))⟩
    have h1 : b + 2 * B ≤ 2 * (B + 1) := (Nat.mul_succ 2 B).symm ▸ Nat.add_comm (2 * B) 2 ▸ Nat.add_le_add_right hb (2 * B)
    have h2 : 2 * (B + 1) ≤ a + 2 * A := Nat.le_trans (Nat.mul_le_mul_left 2 hge) (Nat.le_add_left _ a)
    exact Nat.not_lt_of_ge (Nat.le_trans h1 h2) h
  · simp only [hab, ↓reduceIte, Nat.add_zero]
    refine ⟨fun h => Nat.lt_of_not_ge fun hge =>
        Nat.not_lt_of_ge (Nat.add_le_add (Nat.le_of_not_gt hab) (Nat.mul_le_mul_left 2 hge)) h,
      fun h => ?_⟩
    have h1 : a + 2 * A < 2 * (A + 1) :=
      (Nat.mul_succ 2 A).symm ▸ Nat.add_comm (2 * A) 2 ▸ Nat.add_lt_add_right (Nat.lt_succ_of_le ha) (2 * A)
    exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.mul_le_mul_left 2 h) (Nat.le_add_left _ b))

private theorem borrow_step_iff (va vb vbin : Bool) (A B : Nat) :
    (boolNat va + 2 * A < boolNat vb + 2 * B + boolNat vbin) ↔
      (A < B + boolNat ((!va && vb) || (vbin && (!va || vb)))) := by
  have hc : (if boolNat va < boolNat vb + boolNat vbin then 1 else 0) =
      boolNat ((!va && vb) || (vbin && (!va || vb))) := by
    cases va <;> cases vb <;> cases vbin <;> rfl
  rw [← hc, Nat.add_right_comm (boolNat vb) (2 * B) (boolNat vbin)]
  exact two_mul_borrow_aux (boolNat va) (boolNat vb + boolNat vbin) A B
    (by cases va <;> decide) (by cases vb <;> cases vbin <;> decide)

private def emitLt (gs : List OracleCircuit.Gate) (bin : Nat) :
    List Nat → List Nat → List OracleCircuit.Gate × Nat
  | [], _ | _, [] => (gs, bin)
  | a :: as, b :: bs =>
      let (gs1, bout) := emitBorrowStep gs a b bin
      emitLt gs1 bout as bs

private theorem emitLt_spec {vc : Nat}
    (as bs : List Nat) (gs : List OracleCircuit.Gate) (bin : Nat)
    (hgs : ValidGateList vc gs) (hbin : bin < gs.length) (hlen : as.length = bs.length)
    (has : ∀ w ∈ as, w < gs.length) (hbs : ∀ w ∈ bs, w < gs.length) :
    let res := emitLt gs bin as bs
    GateExt vc gs res.1 ∧ res.1.length = gs.length + 11 * as.length ∧ res.2 < res.1.length ∧
      ∀ x : Word,
        let v := OracleCircuit.evalGates emptyOracle x gs []
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x res.1 []) res.2 = true ↔
          bitsVal v as < bitsVal v bs + boolNat (OracleCircuit.lookup v bin) := by
  induction as generalizing bs gs bin with
  | nil =>
      cases bs with
      | nil =>
          exact ⟨gateExt_refl hgs, by simp only [emitLt, List.length_nil, Nat.mul_zero, Nat.add_zero], hbin,
            fun x => by
            simp only [emitLt, bitsVal, Nat.zero_add]
            cases OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) bin
            · change false = true ↔ 0 < 0 + boolNat false; decide
            · change true = true ↔ 0 < 0 + boolNat true; decide⟩
      | cons _ _ => cases hlen
  | cons a as ih =>
      cases bs with
      | nil => cases hlen
      | cons b bs =>
          have ha : a < gs.length := has a List.mem_cons_self
          have hb : b < gs.length := hbs b List.mem_cons_self
          have ⟨e1, hlen1, hbout_lt, hbout_ev⟩ := emitBorrowStep_spec hgs ha hb hbin
          let gs1 := (emitBorrowStep gs a b bin).1
          let bout := (emitBorrowStep gs a b bin).2
          rcases ih bs gs1 bout e1.valid hbout_lt (Nat.succ.inj hlen)
            (fun w hw => Nat.lt_of_lt_of_le (has w (List.mem_cons_of_mem a hw)) (gateExt_length_le e1))
            (fun w hw => Nat.lt_of_lt_of_le (hbs w (List.mem_cons_of_mem b hw)) (gateExt_length_le e1))
            with ⟨e2, hlen2, hout_lt, hev2⟩
          refine ⟨gateExt_trans e1 e2, ?_, hout_lt, fun x => ?_⟩
          · change (emitLt gs1 bout as bs).1.length = gs.length + 11 * (as.length + 1)
            rw [hlen2, hlen1, Nat.mul_succ, Nat.add_right_comm, Nat.add_assoc]
          · have h2 := hev2 x; dsimp only at h2; rw [hbout_ev x] at h2
            have hbv_a := bitsVal_congr fun w hw => gateExt_lookup_eq e1 x (has w (List.mem_cons_of_mem a hw))
            have hbv_b := bitsVal_congr fun w hw => gateExt_lookup_eq e1 x (hbs w (List.mem_cons_of_mem b hw))
            rw [hbv_a, hbv_b] at h2
            change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x (emitLt gs1 bout as bs).1 [])
                (emitLt gs1 bout as bs).2 = true ↔ _
            rw [h2]
            exact (borrow_step_iff _ _ _ _ _).symm

attribute [local irreducible] emitLt

private def constVec (fWire tWire : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | B + 1, v => (if v % 2 = 1 then tWire else fWire) :: constVec fWire tWire B (v / 2)

private theorem constVec_length (fWire tWire : Nat) :
    ∀ B v : Nat, (constVec fWire tWire B v).length = B
  | 0, _ => rfl
  | B + 1, v => by simp only [constVec, List.length_cons, constVec_length fWire tWire B (v / 2)]

private theorem constVec_mem_lt {fWire tWire G : Nat} (hf : fWire < G) (ht : tWire < G) :
    ∀ B v w : Nat, w ∈ constVec fWire tWire B v → w < G
  | 0, _, _, h => by cases h
  | B + 1, v, w, h => by
      rcases List.mem_cons.mp h with rfl | hw
      · split_ifs <;> assumption
      · exact constVec_mem_lt hf ht B (v / 2) w hw

private theorem mod_two_pow_succ (v B : Nat) :
    (if v % 2 = 1 then 1 else 0) + 2 * ((v / 2) % 2 ^ B) = v % 2 ^ (B + 1) := by
  have hm : v % 2 = 0 ∨ v % 2 = 1 := Nat.mod_two_eq_zero_or_one v
  have hdiv : v % (2 * 2 ^ B) = v % 2 + 2 * ((v / 2) % 2 ^ B) := by
    have hq := Nat.div_add_mod v 2
    have hmod := Nat.div_add_mod (v / 2) (2 ^ B)
    have hq2' : 2 * (2 ^ B * (v / 2 / 2 ^ B)) + v % (2 * 2 ^ B) = v := by
      have hq2 := Nat.div_add_mod v (2 * 2 ^ B)
      rwa [← Nat.div_div_eq_div_mul, Nat.mul_assoc 2 (2 ^ B)] at hq2
    have heq : 2 * (2 ^ B * (v / 2 / 2 ^ B)) + (v % 2 + 2 * ((v / 2) % 2 ^ B)) = v := by
      rw [Nat.add_comm (v % 2), ← Nat.add_assoc, ← Nat.mul_add 2, hmod, hq]
    clear * - hq2' heq; omega
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ B) 2, hdiv]
  rcases hm with h0 | h1
  · rw [h0]; exact congrArg (· + 2 * ((v / 2) % 2 ^ B)) (by decide)
  · rw [h1]; rfl

private theorem bitsVal_constVec {fWire tWire : Nat} {v : Word}
    (hf : OracleCircuit.lookup v fWire = false) (ht : OracleCircuit.lookup v tWire = true)
    (B val : Nat) : bitsVal v (constVec fWire tWire B val) = val % 2 ^ B := by
  induction B generalizing val with
  | zero => simp only [constVec, bitsVal, Nat.pow_zero, Nat.mod_one]
  | succ B ih =>
      simp only [constVec, bitsVal, ih (val / 2)]
      refine if h1 : val % 2 = 1 then ?_ else ?_
      · simp only [h1, ↓reduceIte, ht, boolNat]; exact (by simpa only [h1, ↓reduceIte] using mod_two_pow_succ val B)
      · simp only [h1, ↓reduceIte, hf, boolNat, Bool.false_eq_true]
        exact (by simpa only [h1, ↓reduceIte] using mod_two_pow_succ val B)

attribute [local irreducible] constVec

private def condConstVec (fWire cond : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | B + 1, w => (if w % 2 = 1 then cond else fWire) :: condConstVec fWire cond B (w / 2)

private theorem condConstVec_length (fWire cond : Nat) :
    ∀ B w : Nat, (condConstVec fWire cond B w).length = B
  | 0, _ => rfl
  | B + 1, w => by simp only [condConstVec, List.length_cons, condConstVec_length fWire cond B (w / 2)]

private theorem condConstVec_mem_lt {fWire cond G : Nat} (hf : fWire < G) (hc : cond < G) :
    ∀ B w u : Nat, u ∈ condConstVec fWire cond B w → u < G
  | 0, _, _, h => by cases h
  | B + 1, w, u, h => by
      rcases List.mem_cons.mp h with rfl | hw
      · refine if h1 : w % 2 = 1 then ?_ else ?_ <;> (simp only [h1, ↓reduceIte]; assumption)
      · exact condConstVec_mem_lt hf hc B (w / 2) u hw

private theorem bitsVal_condConstVec {fWire cond : Nat} {v : Word}
    (hf : OracleCircuit.lookup v fWire = false) (B w : Nat) :
    bitsVal v (condConstVec fWire cond B w) = if OracleCircuit.lookup v cond then w % 2 ^ B else 0 := by
  induction B generalizing w with
  | zero =>
      simp only [condConstVec, bitsVal, Nat.pow_zero, Nat.mod_one]
      cases OracleCircuit.lookup v cond <;> rfl
  | succ B ih =>
      simp only [condConstVec, bitsVal, ih (w / 2)]
      cases hc : OracleCircuit.lookup v cond with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
          refine if h1 : w % 2 = 1 then ?_ else ?_ <;> simp only [h1, ↓reduceIte, hc, hf, boolNat, Bool.false_eq_true]
      | true =>
          simp only [↓reduceIte]
          refine if h1 : w % 2 = 1 then ?_ else ?_
          · simp only [h1, ↓reduceIte, hc, boolNat]; exact (by simpa only [h1, ↓reduceIte] using mod_two_pow_succ w B)
          · simp only [h1, ↓reduceIte, hf, boolNat, Bool.false_eq_true]
            exact (by simpa only [h1, ↓reduceIte] using mod_two_pow_succ w B)

attribute [local irreducible] condConstVec

private def pairValSum (v : Word) : List (Nat × Nat) → Nat
  | [] => 0
  | (w, c) :: rest => (if OracleCircuit.lookup v w then c else 0) + pairValSum v rest

private theorem pairValSum_congr {v₁ v₂ : Word} :
    ∀ {ps : List (Nat × Nat)}, (∀ p ∈ ps, OracleCircuit.lookup v₁ p.1 = OracleCircuit.lookup v₂ p.1) →
      pairValSum v₁ ps = pairValSum v₂ ps
  | [], _ => rfl
  | p :: ps, h => by
      simp only [pairValSum]
      rw [h p List.mem_cons_self, pairValSum_congr fun q hq => h q (List.mem_cons_of_mem p hq)]

private def emitWeightedSum (fWire B : Nat) :
    List OracleCircuit.Gate → List Nat → List (Nat × Nat) → List OracleCircuit.Gate × List Nat
  | gs, acc, [] => (gs, acc)
  | gs, acc, (wire, w) :: rest =>
      let vec := condConstVec fWire wire B w
      let (gs1, nextAcc) := emitVecAdd fWire gs acc vec
      emitWeightedSum fWire B gs1 nextAcc rest

private theorem emitWeightedSum_spec {vc fWire B : Nat}
    (ps : List (Nat × Nat)) (gs : List OracleCircuit.Gate) (acc : List Nat)
    (hgs : ValidGateList vc gs) (hf : fWire < gs.length) (hacc : acc.length = B)
    (hacc_lt : ∀ u ∈ acc, u < gs.length)
    (hps : ∀ p ∈ ps, p.1 < gs.length ∧ p.2 < 2 ^ B) :
    let res := emitWeightedSum fWire B gs acc ps
    GateExt vc gs res.1 ∧ res.1.length = gs.length + 22 * B * ps.length ∧
      res.2.length = B ∧ (∀ u ∈ res.2, u < res.1.length) ∧
      ∀ x : Word,
        let v := OracleCircuit.evalGates emptyOracle x gs []
        OracleCircuit.lookup v fWire = false →
        bitsVal v acc + pairValSum v ps < 2 ^ B →
        bitsVal (OracleCircuit.evalGates emptyOracle x res.1 []) res.2 =
          bitsVal v acc + pairValSum v ps := by
  induction ps generalizing gs acc with
  | nil =>
      exact ⟨gateExt_refl hgs, by simp only [emitWeightedSum, List.length_nil, Nat.mul_zero, Nat.add_zero],
        hacc, hacc_lt, fun _ _ _ => rfl⟩
  | cons p rest ih =>
      rcases p with ⟨wire, w⟩
      have hpw := hps (wire, w) List.mem_cons_self
      let vec := condConstVec fWire wire B w
      have hvec_len : vec.length = B := condConstVec_length fWire wire B w
      have hvec_lt : ∀ u ∈ vec, u < gs.length := condConstVec_mem_lt hf hpw.1 B w
      have ⟨e1, hlen1, hnext_len, hnext_lt, hev1⟩ :=
        emitVecAdd_spec hgs hf (hacc.trans hvec_len.symm) hacc_lt hvec_lt
      let gs1 := (emitVecAdd fWire gs acc vec).1
      let nextAcc := (emitVecAdd fWire gs acc vec).2
      rcases ih gs1 nextAcc e1.valid (Nat.lt_of_lt_of_le hf (gateExt_length_le e1))
        (hnext_len.trans hacc) hnext_lt (fun q hq =>
          let h := hps q (List.mem_cons_of_mem (wire, w) hq)
          ⟨Nat.lt_of_lt_of_le h.1 (gateExt_length_le e1), h.2⟩)
        with ⟨e2, hlen2, hres_len, hres_lt, hev2⟩
      refine ⟨gateExt_trans e1 e2, ?_, hres_len, hres_lt, fun x hff hsum => ?_⟩
      · change (emitWeightedSum fWire B gs1 nextAcc rest).1.length = gs.length + 22 * B * (rest.length + 1)
        rw [hlen2, hlen1, hacc, Nat.mul_succ, Nat.add_right_comm, Nat.add_assoc]
      · have hff1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 []) fWire = false := by
          rw [gateExt_lookup_eq e1 x hf]; exact hff
        have hvec_val : bitsVal (OracleCircuit.evalGates emptyOracle x gs []) vec =
            if OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) wire then w else 0 := by
          rw [bitsVal_condConstVec hff B w, Nat.mod_eq_of_lt hpw.2]
        have hsum1 : bitsVal (OracleCircuit.evalGates emptyOracle x gs []) acc +
            bitsVal (OracleCircuit.evalGates emptyOracle x gs []) vec < 2 ^ acc.length := by
          rw [hacc, hvec_val]; simp only [pairValSum] at hsum
          exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.add_assoc _ _ _ ▸ hsum)
        have hacc1 := hev1 x hff hsum1; rw [hvec_val] at hacc1
        have hps1 := pairValSum_congr fun q hq =>
          gateExt_lookup_eq e1 x (hps q (List.mem_cons_of_mem (wire, w) hq)).1
        have hsum2 : bitsVal (OracleCircuit.evalGates emptyOracle x gs1 []) nextAcc +
            pairValSum (OracleCircuit.evalGates emptyOracle x gs1 []) rest < 2 ^ B := by
          rw [hacc1, hps1]; simp only [pairValSum] at hsum; rwa [Nat.add_assoc]
        have hfin := hev2 x hff1 hsum2
        rw [hacc1, hps1] at hfin
        simpa only [emitWeightedSum, pairValSum, Nat.add_assoc] using hfin

attribute [local irreducible] emitVecAdd emitWeightedSum

private def ltfPosSum (prev : List Bool) : List (Nat × Int) → Nat
  | [] => 0
  | (s, w) :: rest =>
      (if OracleCircuit.lookup prev s && decide (0 ≤ w) then w.natAbs else 0) + ltfPosSum prev rest

private def ltfNegSum (prev : List Bool) : List (Nat × Int) → Nat
  | [] => 0
  | (s, w) :: rest =>
      (if OracleCircuit.lookup prev s && decide (w < 0) then w.natAbs else 0) + ltfNegSum prev rest

private theorem ltfPosSum_le (prev : List Bool) (W : Nat)
    (ps : List (Nat × Int)) (hps : ∀ p ∈ ps, p.2.natAbs ≤ W) :
    ltfPosSum prev ps ≤ ps.length * W := by
  induction ps with
  | nil => simp only [ltfPosSum, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons p ps ih =>
      have ih_r := ih fun q hq => hps q (List.mem_cons_of_mem p hq)
      have hp := hps p List.mem_cons_self
      simp only [ltfPosSum, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm _ W]
      exact Nat.add_le_add (by split_ifs; exact hp; exact Nat.zero_le W) ih_r

private theorem ltfNegSum_le (prev : List Bool) (W : Nat)
    (ps : List (Nat × Int)) (hps : ∀ p ∈ ps, p.2.natAbs ≤ W) :
    ltfNegSum prev ps ≤ ps.length * W := by
  induction ps with
  | nil => simp only [ltfNegSum, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons p ps ih =>
      have ih_r := ih fun q hq => hps q (List.mem_cons_of_mem p hq)
      have hp := hps p List.mem_cons_self
      simp only [ltfNegSum, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm _ W]
      exact Nat.add_le_add (by split_ifs; exact hp; exact Nat.zero_le W) ih_r

private theorem ltfWireSum_eq_pos_sub_neg (prev : List Bool) (srcs : List Nat) (ws : List Int) :
    ltfWireSum prev srcs ws =
      (ltfPosSum prev (srcs.zip ws) : Int) - (ltfNegSum prev (srcs.zip ws) : Int) := by
  unfold ltfWireSum
  induction (srcs.zip ws) with
  | nil => rfl
  | cons pr ps ih =>
      simp only [intSum_cons, ih, ltfPosSum, ltfNegSum, Nat.cast_add]
      cases OracleCircuit.lookup prev pr.1 with
      | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.natCast_zero, Int.zero_add]
      | true =>
          simp only [Bool.true_and, ↓reduceIte]
          by_cases hw : 0 ≤ pr.2
          · have hnat : (pr.2.natAbs : Int) = pr.2 := Int.ofNat_natAbs_of_nonneg hw
            have hnot : decide (pr.2 < 0) = false := decide_eq_false (by omega)
            simp only [decide_eq_true hw, hnot, Bool.false_eq_true, ↓reduceIte, hnat,
              Int.natCast_zero, Int.zero_add]
            omega
          · have hw_neg : pr.2 < 0 := by omega
            have hnat : (pr.2.natAbs : Int) = -pr.2 :=
              Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hw_neg)
            have hnot : decide (0 ≤ pr.2) = false := decide_eq_false hw
            simp only [hnot, Bool.false_eq_true, ↓reduceIte, decide_eq_true hw_neg, hnat,
              Int.natCast_zero, Int.zero_add]
            omega

private def splitPosPairs (fWire : Nat) (wireMap : List Nat) : List (Nat × Int) → List (Nat × Nat)
  | [] => []
  | (s, w) :: rest =>
      if 0 ≤ w then (wireMap.getD s fWire, w.natAbs) :: splitPosPairs fWire wireMap rest
      else splitPosPairs fWire wireMap rest

private def splitNegPairs (fWire : Nat) (wireMap : List Nat) : List (Nat × Int) → List (Nat × Nat)
  | [] => []
  | (s, w) :: rest =>
      if w < 0 then (wireMap.getD s fWire, w.natAbs) :: splitNegPairs fWire wireMap rest
      else splitNegPairs fWire wireMap rest

private theorem splitPairs_length_sum (fWire : Nat) (wireMap : List Nat)
    (ps : List (Nat × Int)) :
    (splitPosPairs fWire wireMap ps).length + (splitNegPairs fWire wireMap ps).length = ps.length := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      simp only [splitPosPairs, splitNegPairs, List.length_cons]
      refine if hw : 0 ≤ p.2 then ?_ else ?_
      · have hnot : ¬ (p.2 < 0) := Int.not_lt.mpr hw
        simp only [hw, hnot, ↓reduceIte, List.length_cons]
        rw [Nat.add_right_comm, ih]
      · have hw' : p.2 < 0 := Int.lt_of_not_ge hw
        simp only [hw, hw', ↓reduceIte, List.length_cons]
        rw [← Nat.add_assoc, ih]

private theorem pairValSum_splitPosPairs {fWire G : Nat} {wireMap : List Nat}
    {v : Word} {pv : List Bool} (_hm : wireMap.length = pv.length)
    (hagree : ∀ k < pv.length, wireMap.getD k fWire < G ∧
      OracleCircuit.lookup v (wireMap.getD k fWire) = OracleCircuit.lookup pv k)
    (ps : List (Nat × Int)) (hps : ∀ p ∈ ps, p.1 < pv.length) :
    pairValSum v (splitPosPairs fWire wireMap ps) = ltfPosSum pv ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨s, w⟩
      have hs0 := hps (s, w) List.mem_cons_self
      have ihr := ih fun q hq => hps q (List.mem_cons_of_mem (s, w) hq)
      simp only [splitPosPairs, ltfPosSum]
      refine if hw : 0 ≤ w then ?_ else ?_
      · simp only [hw, decide_true, Bool.and_true, ↓reduceIte, pairValSum, ihr, (hagree s hs0).2]
      · simp only [hw, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ihr]

private theorem pairValSum_splitNegPairs {fWire G : Nat} {wireMap : List Nat}
    {v : Word} {pv : List Bool} (_hm : wireMap.length = pv.length)
    (hagree : ∀ k < pv.length, wireMap.getD k fWire < G ∧
      OracleCircuit.lookup v (wireMap.getD k fWire) = OracleCircuit.lookup pv k)
    (ps : List (Nat × Int)) (hps : ∀ p ∈ ps, p.1 < pv.length) :
    pairValSum v (splitNegPairs fWire wireMap ps) = ltfNegSum pv ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨s, w⟩
      have hs0 := hps (s, w) List.mem_cons_self
      have ihr := ih fun q hq => hps q (List.mem_cons_of_mem (s, w) hq)
      simp only [splitNegPairs, ltfNegSum]
      refine if hw : w < 0 then ?_ else ?_
      · simp only [hw, decide_true, Bool.and_true, ↓reduceIte, pairValSum, ihr, (hagree s hs0).2]
      · simp only [hw, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ihr]

private theorem splitPosPairs_mem {fWire G : Nat} {wireMap : List Nat} {pv_len W : Nat}
    (hagree : ∀ k < pv_len, wireMap.getD k fWire < G)
    (ps : List (Nat × Int)) (hs : ∀ p ∈ ps, p.1 < pv_len) (hw : ∀ p ∈ ps, p.2.natAbs ≤ W) :
    ∀ q ∈ splitPosPairs fWire wireMap ps, q.1 < G ∧ q.2 ≤ W := by
  induction ps with
  | nil => intro _ hq; cases hq
  | cons p rest ih =>
      rcases p with ⟨s, w⟩
      intro q hq; simp only [splitPosPairs] at hq
      have ihr := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr)) (fun r hr => hw r (List.mem_cons_of_mem _ hr)) q
      refine if h0 : 0 ≤ w then ?_ else ?_
      · simp only [h0, ↓reduceIte, List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact ⟨hagree s (hs (s, w) List.mem_cons_self), hw (s, w) List.mem_cons_self⟩
        · exact ihr hq'
      · simp only [h0, ↓reduceIte] at hq; exact ihr hq

private theorem splitNegPairs_mem {fWire G : Nat} {wireMap : List Nat} {pv_len W : Nat}
    (hagree : ∀ k < pv_len, wireMap.getD k fWire < G)
    (ps : List (Nat × Int)) (hs : ∀ p ∈ ps, p.1 < pv_len) (hw : ∀ p ∈ ps, p.2.natAbs ≤ W) :
    ∀ q ∈ splitNegPairs fWire wireMap ps, q.1 < G ∧ q.2 ≤ W := by
  induction ps with
  | nil => intro _ hq; cases hq
  | cons p rest ih =>
      rcases p with ⟨s, w⟩
      intro q hq; simp only [splitNegPairs] at hq
      have ihr := ih (fun r hr => hs r (List.mem_cons_of_mem _ hr)) (fun r hr => hw r (List.mem_cons_of_mem _ hr)) q
      refine if h0 : w < 0 then ?_ else ?_
      · simp only [h0, ↓reduceIte, List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact ⟨hagree s (hs (s, w) List.mem_cons_self), hw (s, w) List.mem_cons_self⟩
        · exact ihr hq'
      · simp only [h0, ↓reduceIte] at hq; exact ihr hq

attribute [local irreducible] splitPosPairs splitNegPairs

private def compileTC0Gate (M W B fWire tWire : Nat) (gs : List OracleCircuit.Gate)
    (wireMap : List Nat) : TC0GateOp → List OracleCircuit.Gate × Nat
  | .const b => (gs ++ [if b then .verum else .falsum], gs.length)
  | .input idx => (gs ++ [.input idx], gs.length)
  | .neg s => (gs ++ [.neg (wireMap.getD s fWire)], gs.length)
  | .maj srcs =>
      let lhs := constVec fWire tWire B (srcs.length / 2 + 1)
      let init0 := constVec fWire tWire B 0
      let pairs := srcs.map (fun s => (wireMap.getD s fWire, 1))
      let (gs1, rhs) := emitWeightedSum fWire B gs init0 pairs
      emitLt gs1 tWire lhs rhs
  | .ltf srcs ws th =>
      if ((M * W : Nat) : Int) < th then (gs ++ [.falsum], gs.length)
      else if th < -((M * W : Nat) : Int) then (gs ++ [.verum], gs.length)
      else
        let ps := srcs.zip ws
        let posPs := splitPosPairs fWire wireMap ps
        let negPs := splitNegPairs fWire wireMap ps
        let initPos := constVec fWire tWire B (if 0 ≤ th then 0 else th.natAbs)
        let initNeg := constVec fWire tWire B (if 0 ≤ th then th.natAbs else 0)
        let (gs1, posVec) := emitWeightedSum fWire B gs initPos posPs
        let (gs2, negVec) := emitWeightedSum fWire B gs1 initNeg negPs
        emitLt gs2 tWire negVec posVec

private theorem pairValSum_map_one {v : Word} {fWire : Nat} {wireMap : List Nat} {pv : List Bool}
    (hagree : ∀ k < pv.length, OracleCircuit.lookup v (wireMap.getD k fWire) = OracleCircuit.lookup pv k)
    (srcs : List Nat) (hs : ∀ s ∈ srcs, s < pv.length) :
    pairValSum v (srcs.map fun s => (wireMap.getD s fWire, 1)) =
      (srcs.filter (OracleCircuit.lookup pv)).length := by
  induction srcs with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons, pairValSum, List.filter_cons, hagree s (hs s List.mem_cons_self)]
      have ihr := ih fun r hr => hs r (List.mem_cons_of_mem s hr)
      cases OracleCircuit.lookup pv s <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
        Nat.zero_add, ihr, Nat.add_comm 1]

private theorem div2_add1_lt_iff (a b : Nat) : a / 2 + 1 < b + 1 ↔ a + 1 ≤ 2 * b := by
  constructor <;> (intro h; omega)

private theorem int_natAbs_le_of_bounds (th : Int) (K : Nat)
    (h1 : ¬ (K : Int) < th) (h2 : ¬ th < -(K : Int)) : th.natAbs ≤ K := by omega

private theorem ltf_sub_cmp_iff (cPos cNeg p n : Nat) (th : Int) (hth : (cNeg : Int) - cPos = th) :
    cNeg + n < cPos + p + 1 ↔ th ≤ (p : Int) - n := by constructor <;> (intro h; omega)

private theorem tc0_gate_cost_le (gLen B n : Nat) :
    gLen + 22 * B * n + 11 * B ≤ gLen + (1 + n) * (22 * B + 1) := by
  have h1 : 11 * B ≤ 22 * B + 1 :=
    Nat.le_trans (Nat.mul_le_mul_right B (by decide : 11 ≤ 22)) (Nat.le_add_right _ 1)
  have h2 : 22 * B * n ≤ n * (22 * B + 1) :=
    Nat.le_trans (Nat.mul_comm (22 * B) n).le (Nat.mul_le_mul_left n (Nat.le_add_right _ 1))
  rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc gLen (22 * B * n) (11 * B),
    Nat.add_comm (22 * B * n) (11 * B)]
  exact Nat.add_le_add_left (Nat.add_le_add h1 h2) gLen

private theorem compileTC0Gate_spec {vc M W fWire tWire : Nat}
    {gs : List OracleCircuit.Gate} {wireMap : List Nat} (g : TC0GateOp)
    (hgs : ValidGateList vc gs) (hf : fWire < gs.length) (ht : tWire < gs.length)
    (hmap_lt : ∀ k < wireMap.length, wireMap.getD k fWire < gs.length)
    (hg_val : g.valid vc wireMap.length = true)
    (hg_fan : tc0GateFanIn g ≤ M)
    (hg_wt : ∀ srcs ws th, g = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ W) :
    let B := posBitWidth (2 * M * (W + 1) + 2)
    let res := compileTC0Gate M W B fWire tWire gs wireMap g
    GateExt vc gs res.1 ∧ res.1.length ≤ gs.length + (1 + tc0GateFanIn g) * (22 * B + 1) ∧
      res.2 < res.1.length ∧
      ∀ (x : Word) (pv : List Bool),
        let v := OracleCircuit.evalGates emptyOracle x gs []
        OracleCircuit.lookup v fWire = false →
        OracleCircuit.lookup v tWire = true →
        wireMap.length = pv.length →
        (∀ k < pv.length, OracleCircuit.lookup v (wireMap.getD k fWire) = OracleCircuit.lookup pv k) →
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x res.1 []) res.2 = g.eval x pv := by
  intro B
  have hpow : 2 * M * (W + 1) + 2 < 2 ^ B := lt_two_pow_posBitWidth _
  have hBM : M + 1 < 2 ^ B := by
    have hm : M ≤ 2 * (M * (W + 1)) :=
      Nat.le_trans (Nat.le_mul_of_pos_right M (Nat.succ_pos W))
        (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
    rw [← Nat.mul_assoc 2 M (W + 1)] at hm
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_right hm 1) (Nat.lt_trans (Nat.lt_succ_self _) hpow)
  have hBMW : 2 * M * W < 2 ^ B :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_left (2 * M) (Nat.le_succ W))
      (Nat.le_add_right _ 2)) hpow
  have hB1 : 1 ≤ B :=
    Nat.pos_of_ne_zero fun h0 =>
      absurd (h0 ▸ hpow) (Nat.not_lt_of_ge (Nat.le_trans (by decide : 2 ^ 0 ≤ 2) (Nat.le_add_left 2 _)))
  have h1_lt_pow : 1 < 2 ^ B :=
    Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (two_pow_le_nat hB1)
  have hOneTail : ∀ (gate : OracleCircuit.Gate), PureGateValid vc gs.length gate = true →
      (∀ (x : Word) (pv : List Bool),
        let v := OracleCircuit.evalGates emptyOracle x gs []
        OracleCircuit.lookup v fWire = false → OracleCircuit.lookup v tWire = true →
        wireMap.length = pv.length →
        (∀ k < pv.length, OracleCircuit.lookup v (wireMap.getD k fWire) = OracleCircuit.lookup pv k) →
        gate.eval emptyOracle x v = g.eval x pv) →
      GateExt vc gs (gs ++ [gate]) ∧
        (gs ++ [gate]).length ≤ gs.length + (1 + tc0GateFanIn g) * (22 * B + 1) ∧
        gs.length < (gs ++ [gate]).length ∧
        ∀ (x : Word) (pv : List Bool),
          let v := OracleCircuit.evalGates emptyOracle x gs []
          OracleCircuit.lookup v fWire = false → OracleCircuit.lookup v tWire = true →
          wireMap.length = pv.length →
          (∀ k < pv.length, OracleCircuit.lookup v (wireMap.getD k fWire) = OracleCircuit.lookup pv k) →
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x (gs ++ [gate]) []) gs.length = g.eval x pv :=
    fun gate hg hev =>
      ⟨gateExt_step hgs hg,
       by rw [List.length_append, List.length_singleton]
          exact Nat.add_le_add_left (Nat.one_mul 1 ▸ Nat.mul_le_mul (Nat.le_add_right 1 _) (Nat.le_add_left 1 _)) gs.length,
       by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
       fun x pv hff htt hlen hagree => by rw [lookup_evalGates_append_one]; exact hev x pv hff htt hlen hagree⟩
  cases g with
  | const b =>
      exact hOneTail (if b then .verum else .falsum) (by cases b <;> rfl) fun _ _ _ _ _ _ => by cases b <;> rfl
  | input idx =>
      exact hOneTail (.input idx) hg_val fun _ _ _ _ _ _ => rfl
  | neg s =>
      have hs : s < wireMap.length := decide_eq_true_eq.mp hg_val
      exact hOneTail (.neg (wireMap.getD s fWire)) (decide_eq_true (hmap_lt s hs))
        fun x pv _ _ hlen hagree => by simp only [OracleCircuit.Gate.eval, TC0GateOp.eval, hagree s (hlen ▸ hs)]
  | maj srcs =>
      have hsrcs : ∀ s ∈ srcs, s < wireMap.length := fun s hs => by
        rw [TC0GateOp.valid, List.all_eq_true] at hg_val
        exact decide_eq_true_eq.mp (hg_val s hs)
      let lhs := constVec fWire tWire B (srcs.length / 2 + 1)
      let init0 := constVec fWire tWire B 0
      let pairs := srcs.map (fun s => (wireMap.getD s fWire, 1))
      have hp_lt : ∀ p ∈ pairs, p.1 < gs.length ∧ p.2 < 2 ^ B := by
        intro p hp
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hp
        exact ⟨hmap_lt s (hsrcs s hs), h1_lt_pow⟩
      have hinit_len : init0.length = B := constVec_length fWire tWire B 0
      have hinit_lt : ∀ u ∈ init0, u < gs.length := constVec_mem_lt hf ht B 0
      have ⟨e1, hlen1, hrhs_len, hrhs_lt, hev1⟩ :=
        emitWeightedSum_spec pairs gs init0 hgs hf hinit_len hinit_lt hp_lt
      let gs1 := (emitWeightedSum fWire B gs init0 pairs).1
      let rhs := (emitWeightedSum fWire B gs init0 pairs).2
      have hlhs_len : lhs.length = B := constVec_length fWire tWire B (srcs.length / 2 + 1)
      have hlhs_lt : ∀ u ∈ lhs, u < gs1.length := fun u hu =>
        Nat.lt_of_lt_of_le (constVec_mem_lt hf ht B (srcs.length / 2 + 1) u hu) (gateExt_length_le e1)
      have ht1 : tWire < gs1.length := Nat.lt_of_lt_of_le ht (gateExt_length_le e1)
      have ⟨e2, hlen2, hout_lt, hev2⟩ :=
        emitLt_spec lhs rhs gs1 tWire e1.valid ht1 (hlhs_len.trans hrhs_len.symm) hlhs_lt hrhs_lt
      have hcost : (emitLt gs1 tWire lhs rhs).1.length ≤
          gs.length + (1 + srcs.length) * (22 * B + 1) := by
        rw [hlen2, hlen1, hlhs_len, List.length_map]
        exact tc0_gate_cost_le gs.length B srcs.length
      refine ⟨gateExt_trans e1 e2, hcost, hout_lt, fun x pv hff htt hlen hagree => ?_⟩
      have hsum_bound : bitsVal (OracleCircuit.evalGates emptyOracle x gs []) init0 +
          pairValSum (OracleCircuit.evalGates emptyOracle x gs []) pairs < 2 ^ B := by
        rw [bitsVal_constVec hff htt B 0, Nat.zero_mod, Nat.zero_add,
          pairValSum_map_one hagree srcs (fun s hs => hlen ▸ hsrcs s hs)]
        exact Nat.lt_of_le_of_lt (Nat.le_trans (List.length_filter_le _ _) hg_fan)
          (Nat.lt_trans (Nat.lt_succ_self M) hBM)
      have hrhs_val : bitsVal (OracleCircuit.evalGates emptyOracle x gs1 []) rhs =
          (srcs.filter (OracleCircuit.lookup pv)).length := by
        have hv := hev1 x hff hsum_bound
        rw [bitsVal_constVec hff htt B 0, Nat.zero_mod, Nat.zero_add,
          pairValSum_map_one hagree srcs (fun s hs => hlen ▸ hsrcs s hs)] at hv
        exact hv
      have hlhs_val : bitsVal (OracleCircuit.evalGates emptyOracle x gs1 []) lhs =
          srcs.length / 2 + 1 := by
        have hff1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 []) fWire = false := by
          rw [gateExt_lookup_eq e1 x hf]; exact hff
        have htt1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 []) tWire = true := by
          rw [gateExt_lookup_eq e1 x ht]; exact htt
        rw [bitsVal_constVec hff1 htt1 B (srcs.length / 2 + 1)]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
          (Nat.add_le_add_right (Nat.le_trans (Nat.div_le_self _ 2) hg_fan) 1) hBM)
      have ht1_val : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 []) tWire = true := by
        rw [gateExt_lookup_eq e1 x ht]; exact htt
      have hiff := hev2 x
      dsimp only at hiff
      rw [hlhs_val, hrhs_val, ht1_val] at hiff
      change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x (emitLt gs1 tWire lhs rhs).1 [])
          (emitLt gs1 tWire lhs rhs).2 =
        decide (srcs.length + 1 ≤ 2 * (srcs.filter (OracleCircuit.lookup pv)).length)
      apply Bool.eq_iff_iff.mpr
      have h1 : boolNat true = 1 := rfl
      rw [hiff, decide_eq_true_eq, h1]
      exact div2_add1_lt_iff _ _
  | ltf srcs ws th =>
      rw [TC0GateOp.valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg_val
      have hsw : srcs.length = ws.length := hg_val.1
      have hsrcs : ∀ s ∈ srcs, s < wireMap.length := fun s hs => decide_eq_true_eq.mp (hg_val.2 s hs)
      have hwts : ∀ w ∈ ws, w.natAbs ≤ W := hg_wt srcs ws th rfl
      have hps_len : (srcs.zip ws).length = srcs.length := by
        rw [List.length_zip, hsw, Nat.min_self]
      have hps_mem : ∀ p ∈ srcs.zip ws, p.1 < wireMap.length ∧ p.2.natAbs ≤ W := fun p hp =>
        let hmem := List.of_mem_zip hp
        ⟨hsrcs p.1 hmem.1, hwts p.2 hmem.2⟩
      have hP_le : ∀ pv : List Bool, ltfPosSum pv (srcs.zip ws) ≤ M * W := fun pv => by
        have h1 := ltfPosSum_le pv W (srcs.zip ws) (fun p hp => (hps_mem p hp).2)
        rw [hps_len] at h1; exact Nat.le_trans h1 (Nat.mul_le_mul_right W hg_fan)
      have hN_le : ∀ pv : List Bool, ltfNegSum pv (srcs.zip ws) ≤ M * W := fun pv => by
        have h1 := ltfNegSum_le pv W (srcs.zip ws) (fun p hp => (hps_mem p hp).2)
        rw [hps_len] at h1; exact Nat.le_trans h1 (Nat.mul_le_mul_right W hg_fan)
      by_cases hhi : ((M * W : Nat) : Int) < th
      · have hcomp : compileTC0Gate M W B fWire tWire gs wireMap (.ltf srcs ws th) = (gs ++ [.falsum], gs.length) := by
          simp only [compileTC0Gate, hhi, ↓reduceIte]
        rw [hcomp]
        exact hOneTail .falsum rfl fun x pv _ _ _ _ => by
          change false = decide (th ≤ ltfWireSum pv srcs ws)
          rw [ltfWireSum_eq_pos_sub_neg]
          exact (decide_eq_false (Int.not_le.mpr (Int.lt_of_le_of_lt
            (Int.sub_le_self _ (Int.natCast_nonneg _))
            (Int.lt_of_le_of_lt (Int.ofNat_le.mpr (hP_le pv)) hhi)))).symm
      · by_cases hlo : th < -((M * W : Nat) : Int)
        · have hcomp : compileTC0Gate M W B fWire tWire gs wireMap (.ltf srcs ws th) = (gs ++ [.verum], gs.length) := by
            simp only [compileTC0Gate, hhi, hlo, ↓reduceIte]
          rw [hcomp]
          exact hOneTail .verum rfl fun x pv _ _ _ _ => by
            change true = decide (th ≤ ltfWireSum pv srcs ws)
            rw [ltfWireSum_eq_pos_sub_neg, Int.sub_eq_add_neg]
            exact (decide_eq_true (Int.le_trans (Int.le_of_lt hlo)
              (Int.le_trans (Int.neg_le_neg (Int.ofNat_le.mpr (hN_le pv)))
                (Int.le_add_of_nonneg_left (Int.natCast_nonneg _))))).symm
        · have hth_abs : th.natAbs ≤ M * W := int_natAbs_le_of_bounds th (M * W) hhi hlo
          let ps := srcs.zip ws
          let posPs := splitPosPairs fWire wireMap ps
          let negPs := splitNegPairs fWire wireMap ps
          let cPos := if 0 ≤ th then 0 else th.natAbs
          let cNeg := if 0 ≤ th then th.natAbs else 0
          let initPos := constVec fWire tWire B cPos
          let initNeg := constVec fWire tWire B cNeg
          have hW_lt_pow : W < 2 ^ B ∨ srcs = [] := by
            cases srcs with
            | nil => exact Or.inr rfl
            | cons _ _ =>
                have hM1 : 0 < M := Nat.lt_of_lt_of_le (Nat.succ_pos _)
                  (Nat.lt_of_lt_of_le (Nat.succ_pos _) hg_fan)
                exact Or.inl (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left W (Nat.mul_pos (by decide : 0 < 2) hM1)) hBMW)
          have hpos_mem : ∀ q ∈ posPs, q.1 < gs.length ∧ q.2 < 2 ^ B := fun q hq => by
            rcases hW_lt_pow with hW_lt | hnil
            · have h := splitPosPairs_mem hmap_lt ps (fun p hp => (hps_mem p hp).1)
                (fun p hp => (hps_mem p hp).2) q hq
              exact ⟨h.1, Nat.lt_of_le_of_lt h.2 hW_lt⟩
            · simp only [posPs, ps, hnil, List.zip_nil_left, splitPosPairs,
                List.not_mem_nil] at hq
          have hinitPos_len : initPos.length = B := constVec_length fWire tWire B cPos
          have hinitPos_lt : ∀ u ∈ initPos, u < gs.length := constVec_mem_lt hf ht B cPos
          have ⟨e1, hlen1, hposVec_len, hposVec_lt, hev1⟩ :=
            emitWeightedSum_spec posPs gs initPos hgs hf hinitPos_len hinitPos_lt hpos_mem
          let gs1 := (emitWeightedSum fWire B gs initPos posPs).1
          let posVec := (emitWeightedSum fWire B gs initPos posPs).2
          have hneg_mem : ∀ q ∈ negPs, q.1 < gs1.length ∧ q.2 < 2 ^ B := fun q hq => by
            rcases hW_lt_pow with hW_lt | hnil
            · have h := splitNegPairs_mem (fun k hk => Nat.lt_of_lt_of_le (hmap_lt k hk) (gateExt_length_le e1))
                ps (fun p hp => (hps_mem p hp).1) (fun p hp => (hps_mem p hp).2) q hq
              exact ⟨h.1, Nat.lt_of_le_of_lt h.2 hW_lt⟩
            · simp only [negPs, ps, hnil, List.zip_nil_left, splitNegPairs,
                List.not_mem_nil] at hq
          have hf1 : fWire < gs1.length := Nat.lt_of_lt_of_le hf (gateExt_length_le e1)
          have ht1 : tWire < gs1.length := Nat.lt_of_lt_of_le ht (gateExt_length_le e1)
          have hinitNeg_len : initNeg.length = B := constVec_length fWire tWire B cNeg
          have hinitNeg_lt : ∀ u ∈ initNeg, u < gs1.length := constVec_mem_lt hf1 ht1 B cNeg
          have ⟨e2, hlen2, hnegVec_len, hnegVec_lt, hev2⟩ :=
            emitWeightedSum_spec negPs gs1 initNeg e1.valid hf1 hinitNeg_len hinitNeg_lt hneg_mem
          let gs2 := (emitWeightedSum fWire B gs1 initNeg negPs).1
          let negVec := (emitWeightedSum fWire B gs1 initNeg negPs).2
          have hposVec_lt2 : ∀ u ∈ posVec, u < gs2.length := fun u hu =>
            Nat.lt_of_lt_of_le (hposVec_lt u hu) (gateExt_length_le e2)
          have ht2 : tWire < gs2.length := Nat.lt_of_lt_of_le ht1 (gateExt_length_le e2)
          have ⟨e3, hlen3, hout_lt, hev3⟩ :=
            emitLt_spec negVec posVec gs2 tWire e2.valid ht2 (hnegVec_len.trans hposVec_len.symm)
              hnegVec_lt hposVec_lt2
          have hpair_sum : posPs.length + negPs.length = srcs.length := by
            rw [← hps_len]; exact splitPairs_length_sum fWire wireMap ps
          have hcomp : compileTC0Gate M W B fWire tWire gs wireMap (.ltf srcs ws th) = emitLt gs2 tWire negVec posVec := by
            unfold compileTC0Gate; simp only [hhi, hlo, ↓reduceIte]; rfl
          have hcost : (emitLt gs2 tWire negVec posVec).1.length ≤ gs.length + (1 + srcs.length) * (22 * B + 1) := by
            rw [hlen3, hlen2, hlen1, hnegVec_len, Nat.add_assoc gs.length, ← Nat.mul_add, hpair_sum]
            exact tc0_gate_cost_le gs.length B srcs.length
          rw [hcomp]
          refine ⟨gateExt_trans e1 (gateExt_trans e2 e3), hcost, hout_lt, fun x pv hff htt hlen hagree => ?_⟩
          have hagree1 : ∀ k < pv.length, wireMap.getD k fWire < gs.length ∧
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) (wireMap.getD k fWire) =
                OracleCircuit.lookup pv k :=
            fun k hk => ⟨hmap_lt k (hlen ▸ hk), hagree k hk⟩
          have hagree2 : ∀ k < pv.length, wireMap.getD k fWire < gs1.length ∧
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 []) (wireMap.getD k fWire) =
                OracleCircuit.lookup pv k :=
            fun k hk => ⟨Nat.lt_of_lt_of_le (hmap_lt k (hlen ▸ hk)) (gateExt_length_le e1),
              by rw [gateExt_lookup_eq e1 x (hmap_lt k (hlen ▸ hk))]; exact hagree k hk⟩
          have hP_le' : ltfPosSum pv ps ≤ M * W := hP_le pv
          have hN_le' : ltfNegSum pv ps ≤ M * W := hN_le pv
          have hth_bounds : cPos ≤ M * W ∧ cNeg ≤ M * W ∧ (cNeg : Int) - (cPos : Int) = th := by
            dsimp only [cPos, cNeg]
            refine if h0 : 0 ≤ th then ?_ else ?_
            · simp only [h0, ↓reduceIte, Int.ofNat_zero, Int.sub_zero]
              exact ⟨Nat.zero_le _, hth_abs, Int.ofNat_natAbs_of_nonneg h0⟩
            · simp only [h0, ↓reduceIte, Int.ofNat_zero, Int.zero_sub]
              exact ⟨hth_abs, Nat.zero_le _, by rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt (Int.not_le.mp h0)), Int.neg_neg]⟩
          have hMW2 : 2 * (M * W) < 2 ^ B := by rw [← Nat.mul_assoc]; exact hBMW
          have hpos_sum_lt : cPos + ltfPosSum pv ps < 2 ^ B :=
            Nat.lt_of_le_of_lt (Nat.add_le_add hth_bounds.1 hP_le') (by rw [← Nat.two_mul]; exact hMW2)
          have hneg_sum_lt : cNeg + ltfNegSum pv ps < 2 ^ B :=
            Nat.lt_of_le_of_lt (Nat.add_le_add hth_bounds.2.1 hN_le') (by rw [← Nat.two_mul]; exact hMW2)
          have hpos_eq : bitsVal (OracleCircuit.evalGates emptyOracle x gs []) initPos +
              pairValSum (OracleCircuit.evalGates emptyOracle x gs []) posPs = cPos + ltfPosSum pv ps := by
            rw [bitsVal_constVec hff htt B cPos, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hpos_sum_lt),
              pairValSum_splitPosPairs hlen hagree1 ps (fun p hp => hlen ▸ (hps_mem p hp).1)]
          have hpos_val : bitsVal (OracleCircuit.evalGates emptyOracle x gs2 []) posVec = cPos + ltfPosSum pv ps := by
            rw [bitsVal_congr fun u hu => gateExt_lookup_eq e2 x (hposVec_lt u hu),
              hev1 x hff (hpos_eq.symm ▸ hpos_sum_lt), hpos_eq]
          have hff1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 []) fWire = false :=
            (gateExt_lookup_eq e1 x hf).symm ▸ hff
          have htt1 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 []) tWire = true :=
            (gateExt_lookup_eq e1 x ht).symm ▸ htt
          have hneg_eq : bitsVal (OracleCircuit.evalGates emptyOracle x gs1 []) initNeg +
              pairValSum (OracleCircuit.evalGates emptyOracle x gs1 []) negPs = cNeg + ltfNegSum pv ps := by
            rw [bitsVal_constVec hff1 htt1 B cNeg, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hneg_sum_lt),
              pairValSum_splitNegPairs hlen hagree2 ps (fun p hp => hlen ▸ (hps_mem p hp).1)]
          have hneg_val : bitsVal (OracleCircuit.evalGates emptyOracle x gs2 []) negVec = cNeg + ltfNegSum pv ps :=
            (hev2 x hff1 (hneg_eq.symm ▸ hneg_sum_lt)).trans hneg_eq
          have htt2 : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs2 []) tWire = true :=
            (gateExt_lookup_eq e2 x ht1).symm ▸ htt1
          have hiff := hev3 x
          dsimp only at hiff
          rw [hneg_val, hpos_val, htt2] at hiff
          change OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x
              (emitLt gs2 tWire negVec posVec).1 []) (emitLt gs2 tWire negVec posVec).2 =
            decide (th ≤ ltfWireSum pv srcs ws)
          apply Bool.eq_iff_iff.mpr
          have hbt : boolNat true = 1 := rfl
          rw [hiff, decide_eq_true_eq, ltfWireSum_eq_pos_sub_neg, hbt]
          exact ltf_sub_cmp_iff cPos cNeg _ _ th hth_bounds.2.2

attribute [local irreducible] compileTC0Gate

private def compileTC0Loop (M W B fWire tWire : Nat) (gs : List OracleCircuit.Gate)
    (wireMap : List Nat) : List TC0GateOp → List OracleCircuit.Gate × List Nat
  | [] => (gs, wireMap)
  | g :: rest =>
      let (gs1, w) := compileTC0Gate M W B fWire tWire gs wireMap g
      compileTC0Loop M W B fWire tWire gs1 (wireMap ++ [w]) rest

private theorem maxAbsWeight_foldl_le (gs : List TC0GateOp) (init : Nat) :
    ∀ g ∈ gs, ∀ srcs ws th, g = TC0GateOp.ltf srcs ws th → ∀ w ∈ ws,
      w.natAbs ≤ gs.foldl (fun acc g => match g with
        | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0)
        | _ => acc) init := by
  induction gs generalizing init with
  | nil => intro g hg; cases hg
  | cons g' gs ih =>
      intro g hg srcs ws th heq w hw
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hg with rfl | hg'
      · subst heq
        have hmem_fold : ∀ (l : List Int) (m0 : Nat), ∀ u ∈ l, u.natAbs ≤ l.foldl (fun m u => max m u.natAbs) m0 := by
          intro l m0 u hu
          induction l generalizing m0 with
          | nil => cases hu
          | cons a as iha =>
              simp only [List.foldl_cons]
              rcases List.mem_cons.mp hu with rfl | hua
              · have hle : ∀ x (xs : List Int), x ≤ xs.foldl (fun m u => max m u.natAbs) x := fun x xs => by
                  induction xs generalizing x with
                  | nil => exact Nat.le_refl _
                  | cons y ys ihy =>
                      simp only [List.foldl_cons]
                      exact Nat.le_trans (Nat.le_max_left x y.natAbs) (ihy _)
                exact Nat.le_trans (Nat.le_max_right m0 u.natAbs) (hle _ as)
              · exact iha _ hua
        have hstep : w.natAbs ≤ max init (ws.foldl (fun m u => max m u.natAbs) 0) :=
          Nat.le_trans (hmem_fold ws 0 w hw) (Nat.le_max_right _ _)
        have hmono : ∀ (l : List TC0GateOp) (x : Nat),
            x ≤ l.foldl (fun acc g => match g with
              | .ltf _ ws _ => max acc (ws.foldl (fun m u => max m u.natAbs) 0)
              | _ => acc) x := fun l x => by
          induction l generalizing x with
          | nil => exact Nat.le_refl _
          | cons a as iha =>
              simp only [List.foldl_cons]
              cases a with
              | const _ | input _ | neg _ | maj _ => exact iha x
              | ltf _ aws _ => exact Nat.le_trans (Nat.le_max_left x _) (iha _)
        exact Nat.le_trans hstep (hmono gs _)
      · exact ih _ g hg' srcs ws th heq w hw

private theorem compileTC0Loop_spec (vc M W fWire tWire : Nat)
    (allGates : List TC0GateOp)
    (hvalid_all : ∀ i : Fin allGates.length, (allGates[i.val]'i.isLt).valid vc i.val = true)
    (hfan_all : ∀ g ∈ allGates, tc0GateFanIn g ≤ M)
    (hwt_all : ∀ g ∈ allGates, ∀ srcs ws th, g = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ W) :
    ∀ (rest prevTC0 : List TC0GateOp) (gs : List OracleCircuit.Gate) (wireMap : List Nat),
      prevTC0 ++ rest = allGates →
      ValidGateList vc gs → fWire < gs.length → tWire < gs.length →
      wireMap.length = prevTC0.length →
      (∀ k < wireMap.length, wireMap.getD k fWire < gs.length) →
      (∀ (x : Word),
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) fWire = false →
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) tWire = true →
        ∀ k < prevTC0.length,
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) (wireMap.getD k fWire) =
            OracleCircuit.lookup (tc0EvalGates x prevTC0 []) k) →
      let B := posBitWidth (2 * M * (W + 1) + 2)
      let res := compileTC0Loop M W B fWire tWire gs wireMap rest
      GateExt vc gs res.1 ∧
        res.1.length ≤ gs.length +
          (rest.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0) * (22 * B + 1) ∧
        res.2.length = allGates.length ∧
        (∀ k < res.2.length, res.2.getD k fWire < res.1.length) ∧
        (∀ (x : Word),
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) fWire = false →
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) tWire = true →
          ∀ k < allGates.length,
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x res.1 []) (res.2.getD k fWire) =
              OracleCircuit.lookup (tc0EvalGates x allGates []) k) := by
  intro rest
  induction rest with
  | nil =>
      intro prevTC0 gs wireMap happ hgs hf ht hwm_len hmap_lt hagree
      rw [List.append_nil] at happ
      subst happ
      refine ⟨gateExt_refl hgs, by simp only [compileTC0Loop, List.foldl_nil, Nat.zero_mul,
        Nat.add_zero, Nat.le_refl], hwm_len, hmap_lt, hagree⟩
  | cons g rest ih =>
      intro prevTC0 gs wireMap happ hgs hf ht hwm_len hmap_lt hagree B
      have hidx_lt : prevTC0.length < allGates.length := by
        rw [← happ, List.length_append, List.length_cons]; omega
      have hg_at : allGates[prevTC0.length]'hidx_lt = g := by
        let lhs := prevTC0 ++ g :: rest
        have hlen_l : prevTC0.length < lhs.length := by rw [show lhs = allGates from happ]; exact hidx_lt
        have h1 : lhs[prevTC0.length]'hlen_l = g := by
          simp only [lhs, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_cons_zero]
        simpa only [lhs, ← happ] using h1
      have hg_val : g.valid vc wireMap.length = true := by
        rw [hwm_len, ← hg_at]
        exact hvalid_all ⟨prevTC0.length, hidx_lt⟩
      have hg_mem : g ∈ allGates := by
        rw [← happ]; exact List.mem_append_right _ List.mem_cons_self
      have ⟨e1, hlen1, hw_lt, hev1⟩ :=
        compileTC0Gate_spec g hgs hf ht hmap_lt hg_val (hfan_all g hg_mem)
          (hwt_all g hg_mem)
      let gs1 := (compileTC0Gate M W B fWire tWire gs wireMap g).1
      let w := (compileTC0Gate M W B fWire tWire gs wireMap g).2
      have hwm1_len : (wireMap ++ [w]).length = (prevTC0 ++ [g]).length := by
        rw [List.length_append, List.length_append, List.length_singleton, List.length_singleton, hwm_len]
      have hmap1_lt : ∀ k < (wireMap ++ [w]).length, (wireMap ++ [w]).getD k fWire < gs1.length := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hkw : k < wireMap.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hkw, ← List.getD_eq_getElem?_getD]
          exact Nat.lt_of_lt_of_le (hmap_lt k hkw) (gateExt_length_le e1)
        · have hkeq : k = wireMap.length := by omega
          subst hkeq
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact hw_lt
      have hf1 : fWire < gs1.length := Nat.lt_of_lt_of_le hf (gateExt_length_le e1)
      have ht1 : tWire < gs1.length := Nat.lt_of_lt_of_le ht (gateExt_length_le e1)
      have hagree1 : ∀ x : Word,
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 []) fWire = false →
          OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 []) tWire = true →
          ∀ k < (prevTC0 ++ [g]).length,
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs1 [])
              ((wireMap ++ [w]).getD k fWire) =
            OracleCircuit.lookup (tc0EvalGates x (prevTC0 ++ [g]) []) k := by
        intro x hff1 htt1 k hk
        have hff : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) fWire = false := by
          rw [← gateExt_lookup_eq e1 x hf]; exact hff1
        have htt : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs []) tWire = true := by
          rw [← gateExt_lookup_eq e1 x ht]; exact htt1
        rw [List.length_append, List.length_singleton] at hk
        rw [tc0EvalGates_append, tc0EvalGates]
        simp only [List.foldl_cons, List.foldl_nil]
        by_cases hkp : k < prevTC0.length
        · have hkw : k < wireMap.length := hwm_len ▸ hkp
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hkw, ← List.getD_eq_getElem?_getD]
          rw [gateExt_lookup_eq e1 x (hmap_lt k hkw), hagree x hff htt k hkp]
          have hpv_len : (tc0EvalGates x prevTC0 []).length = prevTC0.length := by
            rw [tc0EvalGates_length, List.length_nil, Nat.zero_add]
          simp only [OracleCircuit.lookup, List.getElem?_append_left (hpv_len ▸ hkp)]
        · have hkeq : k = prevTC0.length := by omega
          subst hkeq
          have hkw : wireMap.length = prevTC0.length := hwm_len
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hkw]), hkw, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          have hpv_len : (tc0EvalGates x prevTC0 []).length = prevTC0.length := by
            rw [tc0EvalGates_length, List.length_nil, Nat.zero_add]
          simp only [OracleCircuit.lookup, List.getElem?_append_right (by rw [hpv_len]), hpv_len,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hev1 x (tc0EvalGates x prevTC0 []) hff htt (hwm_len.trans hpv_len.symm) (fun r hr =>
            hagree x hff htt r (by rw [tc0EvalGates_length, List.length_nil, Nat.zero_add] at hr; exact hr))
      have happ1 : (prevTC0 ++ [g]) ++ rest = allGates := by
        rw [List.append_assoc, List.singleton_append]; exact happ
      have ⟨e2, hlen2, hwm2_len, hmap2_lt, hagree2⟩ :=
        ih (prevTC0 ++ [g]) gs1 (wireMap ++ [w]) happ1 e1.valid hf1 ht1 hwm1_len hmap1_lt hagree1
      refine ⟨gateExt_trans e1 e2, ?_, hwm2_len, hmap2_lt, fun x hff htt k hk => ?_⟩
      · have hfold : (g :: rest).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 =
            (1 + tc0GateFanIn g) + rest.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 := by
          simp only [List.foldl_cons, Nat.zero_add, wireCount_shift rest (1 + tc0GateFanIn g)]
        change (compileTC0Loop M W B fWire tWire gs1 (wireMap ++ [w]) rest).1.length ≤ _
        rw [hfold, Nat.add_mul]
        exact Nat.le_trans hlen2 (Nat.le_trans (Nat.add_le_add_right hlen1 _)
          (Nat.le_of_eq (Nat.add_assoc _ _ _)))
      · exact hagree2 x (by rw [gateExt_lookup_eq e1 x hf]; exact hff)
          (by rw [gateExt_lookup_eq e1 x ht]; exact htt) k hk

attribute [local irreducible] compileTC0Loop

/-- Compile an arbitrary `TC0Circuit` into a pure Boolean `OracleCircuit.Circuit`
using ripple-carry bit arithmetic with logarithmic bit-width `posBitWidth`. -/
def tc0ToOracleCircuit (C : TC0Circuit) : OracleCircuit.Circuit :=
  let M := tc0WireCount C
  let W := C.maxAbsWeight
  let B := posBitWidth (2 * M * (W + 1) + 2)
  let initGs : List OracleCircuit.Gate := [.falsum, .verum]
  let (gs, wireMap) := compileTC0Loop M W B 0 1 initGs [] C.gates
  ⟨C.varCount, gs, wireMap.getD C.output 0⟩

/-- Gate-count upper bound for `tc0ToOracleCircuit`. -/
def tc0CompiledGateBound (M W : Nat) : Nat :=
  2 + M * (22 * posBitWidth (2 * M * (W + 1) + 2) + 1)

/-- Encoded bit-length upper bound for `tc0ToOracleCircuit`. -/
def tc0CompiledBitBound (n M W : Nat) : Nat :=
  let G := tc0CompiledGateBound M W
  n + 1 + 2 * (G + 1) + G * (n + 2 * G + 5)

/-- The compiled Boolean gate-count bound `tc0CompiledGateBound` is monotone in both wire count and weight bound. -/
theorem tc0CompiledGateBound_mono {M₁ M₂ W₁ W₂ : Nat} (hM : M₁ ≤ M₂) (hW : W₁ ≤ W₂) :
    tc0CompiledGateBound M₁ W₁ ≤ tc0CompiledGateBound M₂ W₂ := by
  unfold tc0CompiledGateBound
  have hB : posBitWidth (2 * M₁ * (W₁ + 1) + 2) ≤ posBitWidth (2 * M₂ * (W₂ + 1) + 2) := by
    apply posBitWidth_mono
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM) (Nat.add_le_add_right hW 1)
    omega
  exact Nat.add_le_add_left (Nat.mul_le_mul hM (Nat.add_le_add_right (Nat.mul_le_mul_left 22 hB) 1)) 2

/-- The compiled `OracleCircuit` bit-size bound `tc0CompiledBitBound` is monotone in input width, wire count, and weight bound. -/
theorem tc0CompiledBitBound_mono {n₁ n₂ M₁ M₂ W₁ W₂ : Nat}
    (hn : n₁ ≤ n₂) (hM : M₁ ≤ M₂) (hW : W₁ ≤ W₂) :
    tc0CompiledBitBound n₁ M₁ W₁ ≤ tc0CompiledBitBound n₂ M₂ W₂ := by
  unfold tc0CompiledBitBound
  dsimp only
  have hG := tc0CompiledGateBound_mono hM hW
  have hm := Nat.mul_le_mul hG (by omega : n₁ + 2 * tc0CompiledGateBound M₁ W₁ + 5 ≤
    n₂ + 2 * tc0CompiledGateBound M₂ W₂ + 5)
  omega

/-- Compilation correctness for `tc0ToOracleCircuit`: preserves well-formedness, `varCount`, and semantics on all inputs, with encoded bit-length bounded by `tc0CompiledBitBound`. -/
theorem tc0ToOracleCircuit_spec (C : TC0Circuit) (hC : C.WellFormed) :
    (tc0ToOracleCircuit C).WellFormed ∧
    (tc0ToOracleCircuit C).varCount = C.varCount ∧
    (OracleCircuit.encode (tc0ToOracleCircuit C)).length ≤
      tc0CompiledBitBound C.varCount (tc0WireCount C) C.maxAbsWeight ∧
    (∀ x : Word, evalPure (tc0ToOracleCircuit C) x = C.eval x) := by
  let M := tc0WireCount C
  let W := C.maxAbsWeight
  let B := posBitWidth (2 * M * (W + 1) + 2)
  let initGs : List OracleCircuit.Gate := [.falsum, .verum]
  have hinit_val : ValidGateList C.varCount initGs := fun i hi => by
    have : i = 0 ∨ i = 1 := by simp only [initGs, List.length_cons, List.length_nil] at hi; omega
    rcases this with rfl | rfl <;> rfl
  have hspec := compileTC0Loop_spec C.varCount M W 0 1 C.gates hC.2
    (fun g hg => fanIn_le_wireCount hg)
    (fun g hg => maxAbsWeight_foldl_le C.gates 0 g hg)
    C.gates [] initGs [] rfl hinit_val (by decide) (by decide) rfl
    (fun _ hk => by simp only [List.length_nil] at hk; omega)
    (fun _ _ _ _ hk => by simp only [List.length_nil] at hk; omega)
  rcases hspec with ⟨ext, hlen_g, hwm_len, hmap_lt, hagree⟩
  let gs := (compileTC0Loop M W B 0 1 initGs [] C.gates).1
  let wireMap := (compileTC0Loop M W B 0 1 initGs [] C.gates).2
  have hout_lt : wireMap.getD C.output 0 < gs.length :=
    hmap_lt C.output (hwm_len ▸ hC.1)
  have hwf : (tc0ToOracleCircuit C).WellFormed :=
    validGateList_implies_wellFormed hout_lt ext.valid
  have hG_le : gs.length ≤ tc0CompiledGateBound M W := by
    change gs.length ≤ 2 + M * (22 * B + 1)
    exact hlen_g
  have henc_le : (OracleCircuit.encode (tc0ToOracleCircuit C)).length ≤
      tc0CompiledBitBound C.varCount M W := by
    have henc_gates := validGateList_encodeGates_length gs ext.valid
    have hvar : (OracleCircuit.encode (tc0ToOracleCircuit C)).length =
        (C.varCount + 1) + (gs.length + 1) + (wireMap.getD C.output 0 + 1) +
          (OracleCircuit.encodeGates gs).length := by
      simp only [tc0ToOracleCircuit, OracleCircuit.encode, List.length_append,
        OracleCircuit.unary_length]
      rfl
    have hprod : gs.length * (C.varCount + 2 * gs.length + 5) ≤
        tc0CompiledGateBound M W * (C.varCount + 2 * tc0CompiledGateBound M W + 5) :=
      Nat.mul_le_mul hG_le (by omega)
    unfold tc0CompiledBitBound
    dsimp only
    omega
  refine ⟨hwf, rfl, henc_le, fun x => ?_⟩
  have hinit_f : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x initGs []) 0 = false := rfl
  have hinit_t : OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x initGs []) 1 = true := rfl
  exact hagree x hinit_f hinit_t C.output hC.1

/-- The `n`-variable truth table of the compiled Boolean circuit `tc0ToOracleCircuit C` equals `tc0Table n C`. -/
theorem tc0ToOracleCircuit_circuitTable (n : Nat) (C : TC0Circuit) (hC : C.WellFormed) :
    circuitTable n (tc0ToOracleCircuit C) = tc0Table n C := by
  unfold circuitTable tc0Table
  apply List.map_congr_left
  intro x _
  exact (tc0ToOracleCircuit_spec C hC).2.2.2 x

/-- Explicit polynomial upper bound `C_poly * (n + 2) ^ (2 * k + 2)` on compiled `TC^0` size. -/
def tc0CompiledPolyBound (A k n : Nat) : Nat :=
  let cB := 2 * A + 2 * k + 4
  let cG := 2 + A * (22 * cB + 1)
  (3 + cG * (2 * cG + 6) + 3 * cG) * (n + 2) ^ (2 * k + 2)

private theorem tc0_poly_sum_step (n P G cG : Nat)
    (hn3 : n + 3 ≤ 3 * P) (hGn : G * n ≤ cG * P) (hGG : G * (2 * G) ≤ cG * (2 * cG) * P)
    (hG5 : 5 * G ≤ 5 * (cG * P)) :
    n + 1 + 2 * (G + 1) + (G * n + G * (2 * G) + 5 * G) ≤ (3 + cG * (2 * cG + 6) + 3 * cG) * P := by
  rw [Nat.mul_add cG, Nat.mul_comm cG 6, Nat.add_mul, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc 6 cG P, Nat.mul_assoc 3 cG P]
  omega

private theorem encodeTC0_poly_combine (n M A A2 A3 Q : Nat)
    (hn3 : n + 3 ≤ 5 * Q) (hM : M ≤ A * Q) (hMn : M * n ≤ A * Q)
    (hMM : M * M ≤ A2 * Q) (hMMM : M * (M * M) ≤ A3 * Q) :
    (n + 3 + 2 * M) + M * (n + 2 * M + 6) + M * (M * M + 8) ≤
      (A3 + 2 * A2 + 18 * A + 5) * Q := by
  have hm2 : M * (2 * M) = 2 * (M * M) := by rw [← Nat.mul_assoc, Nat.mul_comm M 2, Nat.mul_assoc]
  rw [Nat.mul_add M (n + 2 * M) 6, Nat.mul_add M n (2 * M), Nat.mul_add M (M * M) 8, hm2,
    Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 18 A Q, Nat.mul_assoc 2 A2 Q]
  omega

/-- Upper-bounds `tc0CompiledBitBound` at polynomial wire/weight parameter `A * (n + 2) ^ k` by the closed-form polynomial `tc0CompiledPolyBound A k n`. -/
theorem tc0CompiledBitBound_le_poly (A k n : Nat) :
    tc0CompiledBitBound n (A * (n + 2) ^ k) (A * (n + 2) ^ k) ≤ tc0CompiledPolyBound A k n := by
  let M := A * (n + 2) ^ k
  let cB := 2 * A + 2 * k + 4
  let cG := 2 + A * (22 * cB + 1)
  have hn2p0 : 0 < n + 2 := Nat.succ_pos _
  have hB : posBitWidth (2 * M * (M + 1) + 2) ≤ cB * (n + 2) := by
    have h1 := posBitWidth_le_of_lt_two_pow (two_mul_add_two_lt_pow_poly A k n)
    have hlin : 2 * A + 2 * k * (n + 2) + 4 ≤ (2 * A + 2 * k + 4) * (n + 2) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc 2 k]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hn2p0) _)
        (Nat.le_mul_of_pos_right 4 hn2p0)
    exact Nat.le_trans h1 hlin
  have hnk1 : 1 ≤ (n + 2) ^ (k + 1) := Nat.one_le_pow (k + 1) (n + 2) hn2p0
  have hG : tc0CompiledGateBound M M ≤ cG * (n + 2) ^ (k + 1) := by
    unfold tc0CompiledGateBound
    have h22 : 22 * posBitWidth (2 * M * (M + 1) + 2) + 1 ≤ (22 * cB + 1) * (n + 2) := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add (Nat.mul_assoc 22 cB (n + 2) ▸ Nat.mul_le_mul_left 22 hB) (Nat.le_add_left 1 _)
    have hmul := Nat.mul_le_mul_left (A * (n + 2) ^ k) h22
    rw [Nat.mul_assoc A ((n + 2) ^ k) ((22 * cB + 1) * (n + 2)),
      Nat.mul_left_comm ((n + 2) ^ k) (22 * cB + 1) (n + 2), ← Nat.pow_succ, ← Nat.mul_assoc A] at hmul
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_mul_of_pos_right 2 hnk1) hmul
  let G := tc0CompiledGateBound M M
  have hpow2 : (n + 2) ^ (k + 1) * (n + 2) ^ (k + 1) = (n + 2) ^ (2 * k + 2) := by
    rw [← Nat.pow_add, show (k + 1) + (k + 1) = 2 * k + 2 by clear * -; omega]
  have h1_pow2 : 1 ≤ (n + 2) ^ (2 * k + 2) := Nat.one_le_pow (2 * k + 2) (n + 2) hn2p0
  have hk1_pow2 : (n + 2) ^ (k + 1) ≤ (n + 2) ^ (2 * k + 2) :=
    Nat.pow_le_pow_right hn2p0 (show k + 1 ≤ 2 * k + 2 by clear * -; omega)
  have hn2p : n + 2 ≤ (n + 2) ^ (2 * k + 2) :=
    (Nat.pow_one (n + 2)).symm.le.trans (Nat.pow_le_pow_right hn2p0 (Nat.le_add_left 1 (2 * k + 1)))
  have hG_n : G * n ≤ cG * (n + 2) ^ (2 * k + 2) := by
    have h := Nat.mul_le_mul hG (Nat.le_add_right n 2)
    rw [Nat.mul_assoc cG] at h
    have h2 : (n + 2) ^ (k + 1) * (n + 2) ≤ (n + 2) ^ (2 * k + 2) :=
      hpow2 ▸ Nat.mul_le_mul_left _ ((Nat.pow_one (n + 2)).symm.le.trans
        (Nat.pow_le_pow_right hn2p0 (Nat.le_add_left 1 k)))
    exact Nat.le_trans h (Nat.mul_le_mul_left cG h2)
  have hGG : G * (2 * G) ≤ (cG * (2 * cG)) * (n + 2) ^ (2 * k + 2) := by
    have h := Nat.mul_le_mul hG (Nat.mul_le_mul_left 2 hG)
    rw [Nat.mul_assoc cG, ← Nat.mul_assoc 2 cG, Nat.mul_left_comm ((n + 2) ^ (k + 1)) (2 * cG),
      ← Nat.mul_assoc cG, hpow2] at h
    exact h
  have hG5 : 5 * G ≤ 5 * (cG * (n + 2) ^ (2 * k + 2)) := by
    calc
      5 * G ≤ 5 * (cG * (n + 2) ^ (k + 1)) := Nat.mul_le_mul_left 5 hG
      _ ≤ 5 * (cG * (n + 2) ^ (2 * k + 2)) :=
            Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left cG hk1_pow2)
  unfold tc0CompiledBitBound tc0CompiledPolyBound
  dsimp only
  have hexp : G * (n + 2 * G + 5) = G * n + G * (2 * G) + 5 * G := by
    simp only [Nat.mul_add, Nat.mul_comm G 5]
  rw [hexp]

  have h3 : n + 3 ≤ 3 * (n + 2) ^ (2 * k + 2) :=
    Nat.le_trans (Nat.le_of_eq (Nat.add_assoc n 2 1).symm)
      (Nat.le_trans (Nat.add_le_add hn2p h1_pow2)
        (Nat.le_trans (Nat.two_mul _).symm.le (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3))))
  exact tc0_poly_sum_step n ((n + 2) ^ (2 * k + 2)) G cG h3 hG_n hGG hG5

/-- Wire-bounded constant-depth `TC^0` language class (`tc0WireCount` and `maxAbsWeight` poly-bounded). -/
def InTC0Wires (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (C : Nat → TC0Circuit),
    (∀ n, (C n).WellFormed) ∧ (∀ n, (C n).varCount = n) ∧ (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) ∧
    (∀ n, tc0WireCount (C n) ≤ A * (n + 2) ^ k) ∧
    (∀ n, (C n).maxAbsWeight ≤ A * (n + 2) ^ k) ∧
    (∀ n, ∀ x ∈ wordsOfLen n, (C n).eval x = L x)

/-- Every language computable by polynomial-wire, polynomial-weight `TC^0` circuits (`InTC0Wires`) belongs to `InPPoly`. -/
theorem inTC0Wires_implies_inPPoly {L : Word → Bool} (h : InTC0Wires L) : InPPoly L := by
  obtain ⟨_, A, k, C, hwf, hvc, _, _, hwire, hwt, hev⟩ := h
  let cB := 2 * A + 2 * k + 4
  let cG := 2 + A * (22 * cB + 1)
  let cP := 3 + cG * (2 * cG + 6) + 3 * cG
  refine ⟨2 ^ (2 * k + 2) * cP, 2 * k + 2, fun n => ?_⟩
  refine ⟨tc0ToOracleCircuit (C n), ?_, ?_⟩
  · have hspec := (tc0ToOracleCircuit_spec (C n) (hwf n)).2.2.1
    have hmono : tc0CompiledBitBound (C n).varCount (tc0WireCount (C n)) (C n).maxAbsWeight ≤
        tc0CompiledBitBound n (A * (n + 2) ^ k) (A * (n + 2) ^ k) :=
      tc0CompiledBitBound_mono (Nat.le_of_eq (hvc n)) (hwire n) (hwt n)
    have hpoly := tc0CompiledBitBound_le_poly A k n
    have hshift : tc0CompiledPolyBound A k n ≤ (2 ^ (2 * k + 2) * cP) * (n + 1) ^ (2 * k + 2) := by
      change cP * (n + 2) ^ (2 * k + 2) ≤ (2 ^ (2 * k + 2) * cP) * (n + 1) ^ (2 * k + 2)
      have hpow : (n + 2) ^ (2 * k + 2) ≤ (2 * (n + 1)) ^ (2 * k + 2) :=
        Nat.pow_le_pow_left (by omega) _
      calc
        cP * (n + 2) ^ (2 * k + 2) ≤ cP * (2 * (n + 1)) ^ (2 * k + 2) :=
          Nat.mul_le_mul_left cP hpow
        _ = cP * (2 ^ (2 * k + 2) * (n + 1) ^ (2 * k + 2)) := by rw [Nat.mul_pow]
        _ = (2 ^ (2 * k + 2) * cP) * (n + 1) ^ (2 * k + 2) := by ac_rfl
    exact Nat.le_trans hspec (Nat.le_trans hmono (Nat.le_trans hpoly hshift))
  · have ⟨hwf', hvc', _, hev'⟩ := tc0ToOracleCircuit_spec (C n) (hwf n)
    refine ⟨hwf', hvc'.trans (hvc n), fun z hz => ?_⟩
    rw [hev' z]
    exact hev n z ((mem_wordsOfLen_iff n z).mpr hz)

/-- Every language in `InDepth3TC0` belongs to `InPPoly`. -/
theorem inDepth3TC0_implies_inPPoly {L : Word → Bool} (h : InDepth3TC0 L) : InPPoly L :=
  let ⟨A, k, C, hwf, hvc, hd, hsz, hwire, hw, hev⟩ := h
  inTC0Wires_implies_inPPoly ⟨3, A, k, C, hwf, hvc, hd, hsz, hwire, hw, hev⟩

/-- **Usefulness Against Depth-`d` Bounded-Wire `TC^0` (`UsefulAgainstTC0`):**
from threshold `n₀` onward, `P` rejects every truth table computed by a well-formed
depth-`≤ d` `TC0Circuit` of gate count, wire count, and weight magnitude `≤ A * (n + 2) ^ k`. -/
def UsefulAgainstTC0 (P : TruthTableProperty) (d A k : Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : TC0Circuit,
    C.WellFormed → C.varCount = n → C.depth ≤ d →
    C.gates.length ≤ A * (n + 2) ^ k →
    tc0WireCount C ≤ A * (n + 2) ^ k →
    C.maxAbsWeight ≤ A * (n + 2) ^ k →
    P n (tc0Table n C) = false

/-- Sharpest depth-3 `TC^0` usefulness (`UsefulAgainstDepth3TC0`). -/
def UsefulAgainstDepth3TC0 (P : TruthTableProperty) (A k : Nat) : Prop :=
  UsefulAgainstTC0 P 3 A k

/-- Usefulness against depth-`d₂` `TC^0` implies usefulness against any smaller depth `d₁ ≤ d₂`. -/
theorem usefulAgainstTC0_anti_mono_depth {P : TruthTableProperty} {d₁ d₂ A k : Nat}
    (hd : d₁ ≤ d₂) (h : UsefulAgainstTC0 P d₂ A k) : UsefulAgainstTC0 P d₁ A k :=
  let ⟨n₀, hn₀⟩ := h
  ⟨n₀, fun n hn C hwf hvc hdc hsz hwire hwt =>
    hn₀ n hn C hwf hvc (Nat.le_trans hdc hd) hsz hwire hwt⟩

/-- Any property useful against general Boolean circuits of bit-size `S n ≥ tc0CompiledPolyBound A k n` is useful against depth-3 `TC^0` at `(A, k)`. -/
theorem usefulAgainstBitSize_implies_usefulAgainstDepth3TC0 {P : TruthTableProperty}
    {S : Nat → Nat} {A k : Nat}
    (hS : ∀ n : Nat, tc0CompiledPolyBound A k n ≤ S n)
    (h : UsefulAgainstBitSize P S) : UsefulAgainstDepth3TC0 P A k := by
  obtain ⟨n₀, hn₀⟩ := h
  refine ⟨n₀, fun n hn C hwf hvc _ _ hwire hwt => ?_⟩
  have ⟨hwf', hvc', henc, _⟩ := tc0ToOracleCircuit_spec C hwf
  have henc' : (OracleCircuit.encode (tc0ToOracleCircuit C)).length ≤ S n :=
    Nat.le_trans henc (Nat.le_trans (tc0CompiledBitBound_mono (Nat.le_of_eq hvc) hwire hwt)
      (Nat.le_trans (tc0CompiledBitBound_le_poly A k n) (hS n)))
  have hres := hn₀ n hn (tc0ToOracleCircuit C) hwf' (hvc'.trans hvc) henc'
  rwa [tc0ToOracleCircuit_circuitTable n C hwf] at hres

/-- Compile a `TC0PRFEnsemble 3 A k` (with wire bound) directly into a `NaturalProofsBarrier.PRFEnsemble`
with exact polynomial bit-size `tc0CompiledPolyBound A k`. -/
def tc0PRFToPRFEnsemble {A k : Nat} (F : TC0PRFEnsemble 3 A k)
    (hWire : ∀ (n : Nat) (s : Fin (F.seedCount n)), tc0WireCount (F.fn n s) ≤ A * (n + 2) ^ k) :
    PRFEnsemble (tc0CompiledPolyBound A k) where
  seedCount := F.seedCount
  seedCount_pos := F.seedCount_pos
  fn := fun n s => tc0ToOracleCircuit (F.fn n s)
  wellFormed := fun n s => (tc0ToOracleCircuit_spec (F.fn n s) (F.wellFormed n s)).1
  varCount_eq := fun n s => (tc0ToOracleCircuit_spec (F.fn n s) (F.wellFormed n s)).2.1.trans (F.varCount_eq n s)
  size_le := fun n s => by
    have hs := (tc0ToOracleCircuit_spec (F.fn n s) (F.wellFormed n s)).2.2.1
    have hm := tc0CompiledBitBound_mono (Nat.le_of_eq (F.varCount_eq n s)) (hWire n s) (F.maxAbsWeight_le n s)
    exact Nat.le_trans hs (Nat.le_trans hm (tc0CompiledBitBound_le_poly A k n))

/-- A property useful against depth-3 `TC^0` hits zero outputs (`prfHits = 0`) of any compiled depth-3 `TC^0` PRF ensemble from its usefulness threshold onward. -/
theorem tc0PRFToPRFEnsemble_prfHits_eq_zero {A k : Nat} (F : TC0PRFEnsemble 3 A k)
    (hWire : ∀ (n : Nat) (s : Fin (F.seedCount n)), tc0WireCount (F.fn n s) ≤ A * (n + 2) ^ k)
    {P : TruthTableProperty} (hUse : UsefulAgainstDepth3TC0 P A k) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, prfHits (tc0PRFToPRFEnsemble F hWire) P n = 0 := by
  obtain ⟨n₀, hn₀⟩ := hUse
  refine ⟨n₀, fun n hn => ?_⟩
  unfold prfHits
  have hnil : (List.finRange ((tc0PRFToPRFEnsemble F hWire).seedCount n)).filter
      (fun s => P n (circuitTable n ((tc0PRFToPRFEnsemble F hWire).fn n s))) = [] := by
    have hall : ∀ s ∈ List.finRange ((tc0PRFToPRFEnsemble F hWire).seedCount n),
        P n (circuitTable n ((tc0PRFToPRFEnsemble F hWire).fn n s)) = false := fun s _ => by
      change P n (circuitTable n (tc0ToOracleCircuit (F.fn n s))) = false
      rw [tc0ToOracleCircuit_circuitTable n (F.fn n s) (F.wellFormed n s)]
      exact hn₀ n hn (F.fn n s) (F.wellFormed n s) (F.varCount_eq n s) (F.depth_le n s)
        (F.size_le n s) (hWire n s) (F.maxAbsWeight_le n s)
    suffices hgen : ∀ xs : List (Fin ((tc0PRFToPRFEnsemble F hWire).seedCount n)),
        (∀ s ∈ xs, P n (circuitTable n ((tc0PRFToPRFEnsemble F hWire).fn n s)) = false) →
        xs.filter (fun s => P n (circuitTable n ((tc0PRFToPRFEnsemble F hWire).fn n s))) = [] from
      hgen _ hall
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a as ih =>
        have ha := hxs a List.mem_cons_self
        simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
        exact ih fun b hb => hxs b (List.mem_cons_of_mem a hb)
  change ((List.finRange ((tc0PRFToPRFEnsemble F hWire).seedCount n)).filter
    (fun s => P n (circuitTable n ((tc0PRFToPRFEnsemble F hWire).fn n s)))).length = 0
  rw [hnil]
  rfl

/-- Any truth-table property that is both useful against depth-3 `TC^0` and large distinguishes every depth-3 `TC^0` PRF ensemble with inverse advantage `invDenom`. -/
theorem usefulDepth3_and_large_distinguishes_prf {A k : Nat} (F : TC0PRFEnsemble 3 A k)
    (hWire : ∀ (n : Nat) (s : Fin (F.seedCount n)), tc0WireCount (F.fn n s) ≤ A * (n + 2) ^ k)
    {P : TruthTableProperty} {invDenom : Nat → Nat}
    (hUse : UsefulAgainstDepth3TC0 P A k) (hLarge : LargeDensity P invDenom) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      DistinguishesPRFWithInvAdvantage (tc0PRFToPRFEnsemble F hWire) P invDenom n := by
  obtain ⟨n₀, hn₀⟩ := tc0PRFToPRFEnsemble_prfHits_eq_zero F hWire hUse
  refine ⟨n₀, fun n hn => ?_⟩
  have hf : prfHits (tc0PRFToPRFEnsemble F hWire) P n = 0 := hn₀ n hn
  have hL := hLarge n
  have hmul : 2 ^ (2 ^ n) * (tc0PRFToPRFEnsemble F hWire).seedCount n ≤
      invDenom n * (uniformHits P n * (tc0PRFToPRFEnsemble F hWire).seedCount n) := by
    calc
      2 ^ (2 ^ n) * (tc0PRFToPRFEnsemble F hWire).seedCount n
          ≤ (invDenom n * uniformHits P n) * (tc0PRFToPRFEnsemble F hWire).seedCount n :=
            Nat.mul_le_mul_right _ hL
      _ = invDenom n * (uniformHits P n * (tc0PRFToPRFEnsemble F hWire).seedCount n) := Nat.mul_assoc _ _ _
  unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap
  dsimp only
  rw [hf, Nat.zero_mul]
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  rw [Nat.mul_comm ((tc0PRFToPRFEnsemble F hWire).seedCount n) (2 ^ (2 ^ n))]
  exact hmul

/-- **Depth-3 `TC^0` Pseudorandom Function Family (`TC0Depth3PRF`, abstracting Naor–Reingold / Krause–Lucks):**
a keyed ensemble of depth-`≤ 3`, polynomial-wire, polynomial-weight `TC^0` circuits whose
compiled circuit realizations satisfy `PRFSecure` against `BinaryMachine` distinguishers. -/
structure TC0Depth3PRF (A k : Nat) (invDenom : Nat → Nat) where
  ens : TC0PRFEnsemble 3 A k
  wireCount_le : ∀ (n : Nat) (s : Fin (ens.seedCount n)),
    tc0WireCount (ens.fn n s) ≤ A * (n + 2) ^ k
  secure : PRFSecure (tc0PRFToPRFEnsemble ens wireCount_le) invDenom

/-- Non-uniform `OracleCircuit` distinguisher model (`P/poly` in `N = 2 ^ n`). -/
def CircuitConstructiveProperty (P : TruthTableProperty) (D : Nat → Nat) : Prop :=
  ∃ C : Nat → OracleCircuit.Circuit,
    ∀ n : Nat, (C n).WellFormed ∧ (C n).varCount = 2 ^ n ∧
      (OracleCircuit.encode (C n)).length ≤ D (2 ^ n) ∧
      ∀ T : Word, T.length = 2 ^ n → evalPure (C n) T = P n T

/-- Security of an ensemble against non-uniform `OracleCircuit` distinguishers of bit-size `≤ D (2 ^ n)`. -/
def CircuitPRFSecure {S : Nat → Nat} (F : PRFEnsemble S) (D invDenom : Nat → Nat) : Prop :=
  ∀ (C_dist : Nat → OracleCircuit.Circuit),
    (∀ n, (C_dist n).WellFormed ∧ (C_dist n).varCount = 2 ^ n ∧
      (OracleCircuit.encode (C_dist n)).length ≤ D (2 ^ n)) →
    ¬ ∃ n₀ : Nat, ∀ n ≥ n₀,
      DistinguishesPRFWithInvAdvantage F (fun n T => evalPure (C_dist n) T) invDenom n

private theorem prfDistinguishGap_agree {S : Nat → Nat} (F : PRFEnsemble S) (P Q : TruthTableProperty)
    (n : Nat) (hagree : ∀ T : Word, T.length = 2 ^ n → Q n T = P n T) :
    prfDistinguishGap F Q n = prfDistinguishGap F P n := by
  have hu : uniformHits Q n = uniformHits P n := by
    unfold uniformHits
    congr 1
    exact List.filter_congr fun T hT => hagree T ((mem_allTruthTables_iff n T).mp hT)
  have hf : prfHits F Q n = prfHits F P n := by
    unfold prfHits
    congr 1
    exact List.filter_congr fun s _ => hagree _ (circuitTable_length n (F.fn n s))
  unfold prfDistinguishGap
  rw [hu, hf]

private theorem distinguishes_agree {S : Nat → Nat} {F : PRFEnsemble S} {P Q : TruthTableProperty}
    {invDenom : Nat → Nat} {n : Nat} (hagree : ∀ T : Word, T.length = 2 ^ n → Q n T = P n T) :
    DistinguishesPRFWithInvAdvantage F P invDenom n →
      DistinguishesPRFWithInvAdvantage F Q invDenom n := by
  intro h
  unfold DistinguishesPRFWithInvAdvantage at h ⊢
  rwa [prfDistinguishGap_agree F P Q n hagree]

/-- **`G10b` Choice-Free `IsEasy` Barrier (`no_natural_proof_against_depth3_tc0_choice_free`):**
For ANY property class `IsEasy` against which a depth-3 `TC^0` PRF is secure, NO `IsEasy` +
`LargeDensity` property can be useful against depth-3 `TC^0` (or against `TC^0` of depth `d ≥ 3`). -/
theorem no_natural_proof_against_depth3_tc0_choice_free {A k : Nat} {invDenom : Nat → Nat}
    (F : TC0PRFEnsemble 3 A k)
    (hWire : ∀ (n : Nat) (s : Fin (F.seedCount n)), tc0WireCount (F.fn n s) ≤ A * (n + 2) ^ k)
    (IsEasy : TruthTableProperty → Prop)
    (hSec : ∀ D : TruthTableProperty, IsEasy D →
      ¬ ∃ n₀ : Nat, ∀ n ≥ n₀,
        DistinguishesPRFWithInvAdvantage (tc0PRFToPRFEnsemble F hWire) D invDenom n)
    (P : TruthTableProperty) :
    ¬ (IsEasy P ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k) := by
  rintro ⟨hEasy, hLarge, hUse⟩
  obtain ⟨n₀, hn₀⟩ := usefulDepth3_and_large_distinguishes_prf F hWire hUse hLarge
  exact hSec P hEasy ⟨n₀, hn₀⟩

/-- **`G10b` Sharp Depth-3 `TC^0` Razborov–Rudich Natural-Proofs Barrier (`no_natural_proof_against_depth3_tc0_under_prf`,
100% `[propext, Quot.sound]`):**
Under `F : TC0Depth3PRF A k invDenom`:
1. No natural (`ConstructiveProperty` + `LargeDensity`) property proves lower bounds against
   depth-3 `TC^0` (`UsefulAgainstDepth3TC0 P A k`);
2. By anti-monotonicity in depth, none proves lower bounds against depth-`d` `TC^0` (`d ≥ 3`);
3. Direct wiring into `NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` rules out any
   natural lower bound against `tc0CompiledPolyBound A k` (`P/poly`);
4. Under non-uniform `CircuitPRFSecure`, even non-uniform `OracleCircuit` distinguishers
   (`CircuitConstructiveProperty`) cannot naturalize against depth-3 `TC^0`. -/
theorem no_natural_proof_against_depth3_tc0_under_prf {A k : Nat} {invDenom : Nat → Nat}
    (F : TC0Depth3PRF A k invDenom) (P : TruthTableProperty) :
    (¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k)) ∧
    (∀ d : Nat, 3 ≤ d →
      ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstTC0 P d A k)) ∧
    (¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧
      UsefulAgainstBitSize P (tc0CompiledPolyBound A k))) ∧
    (∀ D : Nat → Nat, CircuitPRFSecure (tc0PRFToPRFEnsemble F.ens F.wireCount_le) D invDenom →
      ¬ (CircuitConstructiveProperty P D ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨p_dist, c_d, k_d, hCons⟩, hLarge, hUse⟩
    obtain ⟨n₀, hn₀⟩ := usefulDepth3_and_large_distinguishes_prf F.ens F.wireCount_le hUse hLarge
    apply F.secure p_dist c_d k_d
    exact ⟨n₀, fun n hn => distinguishes_agree (fun T hT => by
      unfold evalMachineProp; rw [hCons n T hT]; rfl) (hn₀ n hn)⟩
  · intro d hd ⟨hCons, hLarge, hUse⟩
    have hUse3 : UsefulAgainstDepth3TC0 P A k := usefulAgainstTC0_anti_mono_depth hd hUse
    obtain ⟨p_dist, c_d, k_d, hEval⟩ := hCons
    obtain ⟨n₀, hn₀⟩ := usefulDepth3_and_large_distinguishes_prf F.ens F.wireCount_le hUse3 hLarge
    apply F.secure p_dist c_d k_d
    exact ⟨n₀, fun n hn => distinguishes_agree (fun T hT => by
      unfold evalMachineProp; rw [hEval n T hT]; rfl) (hn₀ n hn)⟩
  · exact razborov_rudich_natural_proofs_barrier (tc0PRFToPRFEnsemble F.ens F.wireCount_le) F.secure P
  · intro D hCircSec ⟨⟨C_dist, hCD⟩, hLarge, hUse⟩
    obtain ⟨n₀, hn₀⟩ := usefulDepth3_and_large_distinguishes_prf F.ens F.wireCount_le hUse hLarge
    apply hCircSec C_dist (fun n => ⟨(hCD n).1, (hCD n).2.1, (hCD n).2.2.1⟩)
    exact ⟨n₀, fun n hn => distinguishes_agree (fun T hT => (hCD n).2.2.2 T hT) (hn₀ n hn)⟩

private def keyedSeedWord (n : Nat) (s : Fin (2 ^ n)) : Word :=
  let ws := wordsOfLen n
  ws[s.val]'(by rw [wordsOfLen_length]; exact s.isLt)

/-- Explicit unconditional `TC0PRFEnsemble 3 6 2` circuit instantiation via `keyedDepth3Circuit`
(witnessing non-vacuity of the depth-3 `TC^0` family syntax without claiming cryptographic security). -/
def keyedDepth3TC0PRFEnsemble : TC0PRFEnsemble 3 6 2 where
  seedCount := fun n => 2 ^ n
  seedCount_pos := fun _ => Nat.one_le_two_pow
  fn := fun n s => keyedDepth3Circuit n (keyedSeedWord n s)
  wellFormed := fun n s => keyedDepth3Circuit_wellFormed n (keyedSeedWord n s)
  varCount_eq := fun _ _ => rfl
  depth_le := fun n s => keyedDepth3Circuit_depth_le n (keyedSeedWord n s)
  size_le := fun n s => by
    have h := keyedDepth3Circuit_size_le n (keyedSeedWord n s)
    have hn : 2 * n + 2 ≤ 6 * (n + 2) ^ 2 := by
      have hn2 : n + 2 ≤ (n + 2) ^ 2 := by
        calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + 2) ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    exact Nat.le_trans h hn
  maxAbsWeight_le := fun n s => by
    have h := keyedDepth3Circuit_maxAbsWeight_le n (keyedSeedWord n s)
    have hp : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow 2 (n + 2) (by omega)
    omega

/-- Every circuit in `keyedDepth3TC0PRFEnsemble` has wire count at most `6 * (n + 2) ^ 2`. -/
theorem keyedDepth3TC0PRFEnsemble_wireCount_le (n : Nat) (s : Fin (keyedDepth3TC0PRFEnsemble.seedCount n)) :
    tc0WireCount (keyedDepth3TC0PRFEnsemble.fn n s) ≤ 6 * (n + 2) ^ 2 := by
  have h := keyedDepth3Circuit_wireCount_le n (keyedSeedWord n s)
  have hm : n + 2 ≤ (n + 2) ^ 2 := by
    calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (n + 2) ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
  have hsq : (n + 2) * (n + 2) = (n + 2) ^ 2 := (Nat.pow_two _).symm
  have h6 : (n + 2) * (n + 2) ≤ 6 * (n + 2) ^ 2 := by rw [hsq]; omega
  change tc0WireCount (keyedDepth3Circuit n (keyedSeedWord n s)) ≤ 6 * (n + 2) ^ 2
  omega

/-- **`G10b` Depth-2 vs Depth-3 Sharpness Witness (`depth2_vs_depth3_prf_sharpness`, `[propext, Quot.sound]`):**
- At **depth 2**, `highDiscrepancyProp` (`LargeDensity` with `invDenom = 2`) proves exponential size/weight
  lower bounds against `Depth2MAJLTFCircuit`, yet **fails** at depth 3 (`ip2TC0Depth3Circuit`);
- At **depth 3**, any `TC0Depth3PRF` defeats every `ConstructiveProperty` + `LargeDensity` lower bound. -/
theorem depth2_vs_depth3_prf_sharpness :
    (LargeDensity highDiscrepancyProp (fun _ => 2) ∧
      (∀ n W T (C : Depth2MAJLTFCircuit (2 * n)), T.length = 2 ^ (2 * n) →
        highDiscrepancyProp (2 * n) T = true → (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n, C.eval (x ++ y) = evalTable (2 * n) T (x ++ y)) →
        2 ^ (2 * n) ≤ (1 + C.gates.length * (4 * W + 3)) *
          ThresholdAndNaturalProofsFrontier.rectThresh (2 * n)) ∧
      (∀ n, (ip2TC0Depth3Circuit (2 * n)).WellFormed ∧ (ip2TC0Depth3Circuit (2 * n)).depth ≤ 3 ∧
        highDiscrepancyProp (2 * n) (ip2Table n) = true)) ∧
    (∀ A k invDenom, TC0Depth3PRF A k invDenom → ∀ P : TruthTableProperty,
      ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k)) :=
  ⟨⟨highDiscrepancyProp_largeDensity,
    fun n W T C hT hP => highDiscrepancyProp_useful_against_depth2_tc0 n W T hT hP C,
    fun n => let h := highDiscrepancyProp_fails_at_depth3_TC0 n
      ⟨h.1, h.2.1, h.2.2.2.2.2⟩⟩,
   fun _ _ _ F P => (no_natural_proof_against_depth3_tc0_under_prf F P).1⟩

/-! ## Section 4 (`G10c`): Two Constructive Non-Natural Evasions of `G10b` (`[propext, Quot.sound]`)

`G10b` rules out lower bounds against depth-3 `TC^0` only when the separating property is
simultaneously **extensional** (a `TruthTableProperty`), **`LargeDensity`**, and **`ConstructiveProperty`**.
Here we formalize two explicit `[propext, Quot.sound]` evasions already used by `PNP` lower-bound trunks:
1. **Evasion 1 — Anti-Large Canonical Hard Slice (`D5a` for depth-3 `TC^0`):** `firstHardDepth3TC0Prop`
   picks the lexicographically first truth table escaping depth-`≤ 3` `TC^0` circuits of encoded
   description length `≤ S n`. For `subexpDepth3Size n = 2 ^ (n / 2)` (at `n ≥ 1`), it is useful against
   **every** polynomial depth-3 `TC^0` size `(A, k)` (`firstHardDepth3TC0Prop_useful_against_depth3_tc0`)
   yet hits **exactly `1`** out of `2 ^ (2 ^ n)` truth tables (`firstHardDepth3TC0Prop_anti_large`),
   violating `LargeDensity` against every `invDenom < 2 ^ (2 ^ n)` (and every quasipolynomial `2 ^ (n ^ d)`).
2. **Evasion 2 — Syntactic / Non-Extensional Evasion (`Trunks A, E, F` unified):** any extensional
   `TC^0` property factors constructively through `truthTableTC0Circuit` (`extensional_tc0_factors_through_truthTable`)
   and therefore falls back under `G10b`; conversely, syntactic properties across `TC0Circuit` (depth/size),
   `SymPlusCircuit` (degree/weight/monomial count), `OracleCircuit.Circuit`, and `BinaryMachine.Program`
   violate extensionality on explicit functionally equivalent pairs (`syntactic_property_violates_extensionality`).
-/

/-! ### Part 4A — Evasion 1: Canonical Depth-3 `TC^0` Hard Slice (`firstHardDepth3TC0Prop`) -/

private def encodeInt (z : Int) : Word :=
  decide (z < 0) :: OracleCircuit.unary z.natAbs

private def parseInt : Word → Option (Int × Word)
  | [] => none
  | neg :: rest => (OracleCircuit.parseUnary rest).map fun p =>
      (if neg then -(p.1 : Int) else (p.1 : Int), p.2)

private theorem encodeInt_length (z : Int) : (encodeInt z).length = z.natAbs + 2 := by
  simp only [encodeInt, List.length_cons, OracleCircuit.unary_length]

private theorem parseInt_append (z : Int) (rest : Word) :
    parseInt (encodeInt z ++ rest) = some (z, rest) := by
  simp only [encodeInt, List.cons_append, parseInt, OracleCircuit.parseUnary_append, Option.map_some]
  by_cases hz : z < 0
  · have hnat : (z.natAbs : Int) = -z := Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hz)
    simp only [decide_eq_true hz, ↓reduceIte, hnat, Int.neg_neg]
  · have hnat : (z.natAbs : Int) = z := Int.ofNat_natAbs_of_nonneg (by omega)
    simp only [decide_eq_false hz, Bool.false_eq_true, ↓reduceIte, hnat]

private def encodeIntList (zs : List Int) : Word :=
  zs.flatMap encodeInt

private def parseIntList : Nat → Word → Option (List Int × Word)
  | 0, xs => some ([], xs)
  | k + 1, xs => do
      let (v, tail) ← parseInt xs
      let (vs, rest) ← parseIntList k tail
      some (v :: vs, rest)

private theorem parseIntList_append (zs : List Int) (rest : Word) :
    parseIntList zs.length (encodeIntList zs ++ rest) = some (zs, rest) := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
      have heq : encodeIntList (z :: zs) = encodeInt z ++ encodeIntList zs := rfl
      rw [heq, List.length_cons, List.append_assoc]
      simp only [parseIntList, Option.bind_eq_bind, parseInt_append, Option.bind_some, ih]

private theorem encodeIntList_length_le (W : Nat)
    (zs : List Int) (hz : ∀ z ∈ zs, z.natAbs ≤ W) :
    (encodeIntList zs).length ≤ zs.length * (W + 2) := by
  induction zs with
  | nil => simp only [encodeIntList, List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons z zs ih =>
      have hz0 : z.natAbs ≤ W := hz z List.mem_cons_self
      have ihr := ih fun u hu => hz u (List.mem_cons_of_mem z hu)
      have heq : encodeIntList (z :: zs) = encodeInt z ++ encodeIntList zs := rfl
      rw [heq, List.length_append, encodeInt_length, List.length_cons, Nat.succ_mul]
      clear * - hz0 ihr; omega

private theorem fields_length_le (B : Nat)
    (xs : List Nat) (hx : ∀ x ∈ xs, x ≤ B) :
    (OracleCircuit.fields xs).length ≤ xs.length * (B + 1) := by
  induction xs with
  | nil => simp only [OracleCircuit.fields, List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons x xs ih =>
      have hx0 : x ≤ B := hx x List.mem_cons_self
      have ihr := ih fun u hu => hx u (List.mem_cons_of_mem x hu)
      have heq : OracleCircuit.fields (x :: xs) = OracleCircuit.unary x ++ OracleCircuit.fields xs := rfl
      rw [heq, List.length_append, OracleCircuit.unary_length, List.length_cons, Nat.succ_mul]
      clear * - hx0 ihr; omega

private def encodeTC0Gate : TC0GateOp → Word
  | .const b => [false, false, false, b]
  | .input idx => [false, false, true] ++ OracleCircuit.unary idx
  | .neg s => [false, true, false] ++ OracleCircuit.unary s
  | .maj srcs => [false, true, true] ++ OracleCircuit.unary srcs.length ++ OracleCircuit.fields srcs
  | .ltf srcs ws th =>
      [true, false, false] ++ OracleCircuit.unary srcs.length ++ OracleCircuit.fields srcs ++
        OracleCircuit.unary ws.length ++ encodeIntList ws ++ encodeInt th

private def parseTC0Gate : Word → Option (TC0GateOp × Word)
  | false :: false :: false :: b :: rest => some (.const b, rest)
  | false :: false :: true :: xs => (OracleCircuit.parseUnary xs).map fun p => (.input p.1, p.2)
  | false :: true :: false :: xs => (OracleCircuit.parseUnary xs).map fun p => (.neg p.1, p.2)
  | false :: true :: true :: xs => do
      let (k, tail) ← OracleCircuit.parseUnary xs
      let (srcs, rest) ← OracleCircuit.parseFields k tail
      some (.maj srcs, rest)
  | true :: false :: false :: xs => do
      let (k1, t1) ← OracleCircuit.parseUnary xs
      let (srcs, t2) ← OracleCircuit.parseFields k1 t1
      let (k2, t3) ← OracleCircuit.parseUnary t2
      let (ws, t4) ← parseIntList k2 t3
      let (th, rest) ← parseInt t4
      some (.ltf srcs ws th, rest)
  | _ => none

private theorem parseTC0Gate_append (g : TC0GateOp) (rest : Word) :
    parseTC0Gate (encodeTC0Gate g ++ rest) = some (g, rest) := by
  cases g with
  | const b => rfl
  | input idx =>
      simp only [encodeTC0Gate, List.cons_append, List.nil_append, parseTC0Gate,
        OracleCircuit.parseUnary_append, Option.map_some]
  | neg s =>
      simp only [encodeTC0Gate, List.cons_append, List.nil_append, parseTC0Gate,
        OracleCircuit.parseUnary_append, Option.map_some]
  | maj srcs =>
      simp only [encodeTC0Gate, List.cons_append, List.nil_append, List.append_assoc, parseTC0Gate,
        Option.bind_eq_bind, OracleCircuit.parseUnary_append, Option.bind_some,
        OracleCircuit.parseFields_append]
  | ltf srcs ws th =>
      simp only [encodeTC0Gate, List.cons_append, List.nil_append, List.append_assoc, parseTC0Gate,
        Option.bind_eq_bind, OracleCircuit.parseUnary_append, Option.bind_some,
        OracleCircuit.parseFields_append, parseIntList_append, parseInt_append]

private theorem encodeTC0Gate_length_le {n M W T : Nat} (g : TC0GateOp)
    (hg_val : g.valid n M = true)
    (hg_wt : ∀ srcs ws th, g = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ W)
    (hg_th : ∀ srcs ws th, g = .ltf srcs ws th → th.natAbs ≤ T) :
    (encodeTC0Gate g).length ≤ (1 + tc0GateFanIn g) * (n + M + W + 6) + (T + 7) := by
  cases g with
  | const b =>
      simp only [encodeTC0Gate, tc0GateFanIn, List.length_cons, List.length_nil]
      clear * -; omega
  | input idx =>
      have hidx : idx < n := decide_eq_true_eq.mp hg_val
      simp only [encodeTC0Gate, tc0GateFanIn, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]
      clear * - hidx; omega
  | neg s =>
      have hs : s < M := decide_eq_true_eq.mp hg_val
      simp only [encodeTC0Gate, tc0GateFanIn, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]
      clear * - hs; omega
  | maj srcs =>
      have hsrcs : ∀ s ∈ srcs, s ≤ M := by
        simp only [TC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg_val
        exact fun s hs => Nat.le_of_lt (hg_val s hs)
      have hf := fields_length_le M srcs hsrcs
      simp only [encodeTC0Gate, tc0GateFanIn, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]
      have hjoin : srcs.length * (M + 1) + srcs.length = srcs.length * (M + 2) := by
        rw [Nat.mul_add srcs.length M 1, Nat.mul_add srcs.length M 2, Nat.mul_one]; clear * -; omega
      have hm : srcs.length * (M + 2) ≤ srcs.length * (n + M + W + 6) :=
        Nat.mul_le_mul_left _ (by clear * -; omega)
      rw [Nat.add_mul, Nat.one_mul]
      clear * - hf hjoin hm; omega
  | ltf srcs ws th =>
      have hg_and := (Bool.and_eq_true _ _).mp hg_val
      have hsw : srcs.length = ws.length := decide_eq_true_eq.mp hg_and.1
      have hsrcs : ∀ s ∈ srcs, s ≤ M := by
        simp only [List.all_eq_true, decide_eq_true_eq] at hg_and
        exact fun s hs => Nat.le_of_lt (hg_and.2 s hs)
      have hfl := fields_length_le M srcs hsrcs
      have hwl := encodeIntList_length_le W ws (hg_wt srcs ws th rfl)
      have htl := hg_th srcs ws th rfl
      simp only [encodeTC0Gate, tc0GateFanIn, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length, encodeInt_length]
      rw [← hsw] at hwl ⊢
      have hm_sum : srcs.length * (M + 1) + srcs.length * (W + 2) + 2 * srcs.length =
          srcs.length * (M + W + 5) := by
        rw [Nat.mul_comm 2 srcs.length, ← Nat.mul_add, ← Nat.mul_add]
        exact congrArg (srcs.length * ·) (by clear * -; omega)
      have hm2 : srcs.length * (M + W + 5) ≤ srcs.length * (n + M + W + 6) :=
        Nat.mul_le_mul_left _ (by clear * -; omega)
      rw [Nat.add_mul, Nat.one_mul]
      clear * - hfl hwl htl hm_sum hm2; omega

private def encodeTC0Gates (gs : List TC0GateOp) : Word :=
  gs.flatMap encodeTC0Gate

private def parseTC0Gates : Nat → Word → Option (List TC0GateOp × Word)
  | 0, xs => some ([], xs)
  | k + 1, xs => do
      let (g, tail) ← parseTC0Gate xs
      let (gs, rest) ← parseTC0Gates k tail
      some (g :: gs, rest)

private theorem parseTC0Gates_append (gs : List TC0GateOp) (rest : Word) :
    parseTC0Gates gs.length (encodeTC0Gates gs ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      have heq : encodeTC0Gates (g :: gs) = encodeTC0Gate g ++ encodeTC0Gates gs := rfl
      rw [heq, List.length_cons, List.append_assoc]
      simp only [parseTC0Gates, Option.bind_eq_bind, parseTC0Gate_append, Option.bind_some, ih]

private theorem encodeTC0Gates_length_le {n M W T : Nat} (gs : List TC0GateOp)
    (hg : ∀ g ∈ gs, g.valid n M = true ∧ (∀ srcs ws th, g = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ W) ∧
      (∀ srcs ws th, g = .ltf srcs ws th → th.natAbs ≤ T)) :
    (encodeTC0Gates gs).length ≤
      gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 * (n + M + W + 6) + gs.length * (T + 7) := by
  induction gs with
  | nil => simp only [encodeTC0Gates, List.flatMap_nil, List.length_nil, List.foldl_nil,
      Nat.zero_mul, Nat.add_zero, Nat.le_refl]
  | cons g gs ih =>
      have hg0 := hg g List.mem_cons_self
      have hgate := encodeTC0Gate_length_le g hg0.1 hg0.2.1 hg0.2.2
      have ih_r := ih fun g' hg' => hg g' (List.mem_cons_of_mem g hg')
      have hshift : (g :: gs).foldl (fun acc x => acc + 1 + tc0GateFanIn x) 0 =
          (1 + tc0GateFanIn g) + gs.foldl (fun acc x => acc + 1 + tc0GateFanIn x) 0 := by
        simp only [List.foldl_cons, Nat.zero_add]; rw [wireCount_shift gs (1 + tc0GateFanIn g)]
      have heq : encodeTC0Gates (g :: gs) = encodeTC0Gate g ++ encodeTC0Gates gs := rfl
      rw [heq, List.length_append, List.length_cons, hshift, Nat.add_mul, Nat.succ_mul]
      generalize gs.foldl (fun acc x => acc + 1 + tc0GateFanIn x) 0 * (n + M + W + 6) = A at ih_r ⊢
      generalize gs.length * (T + 7) = B at ih_r ⊢
      generalize (1 + tc0GateFanIn g) * (n + M + W + 6) = C at hgate ⊢
      clear * - hgate ih_r; omega

/-- Self-delimiting binary encoding of a `TC0Circuit`. -/
def encodeTC0 (C : TC0Circuit) : Word :=
  OracleCircuit.unary C.varCount ++ OracleCircuit.unary C.gates.length ++
    encodeTC0Gates C.gates ++ OracleCircuit.unary C.output

/-- Inverse parser for `encodeTC0`. -/
def parseTC0 (xs : Word) : Option TC0Circuit := do
  let (vc, t1) ← OracleCircuit.parseUnary xs
  let (len, t2) ← OracleCircuit.parseUnary t1
  let (gs, t3) ← parseTC0Gates len t2
  let (out, rest) ← OracleCircuit.parseUnary t3
  if rest.isEmpty then some ⟨vc, gs, out⟩ else none

/-- Round-trip law: `parseTC0` recovers every `TC0Circuit` verbatim from its self-delimiting bit encoding `encodeTC0`. -/
theorem parseTC0_encodeTC0 (C : TC0Circuit) : parseTC0 (encodeTC0 C) = some C := by
  have heq : encodeTC0 C = OracleCircuit.unary C.varCount ++
      (OracleCircuit.unary C.gates.length ++ (encodeTC0Gates C.gates ++ (OracleCircuit.unary C.output ++ []))) := by
    simp only [encodeTC0, List.append_assoc, List.append_nil]
  rw [heq, parseTC0]
  simp only [Option.bind_eq_bind, OracleCircuit.parseUnary_append, Option.bind_some,
    parseTC0Gates_append, List.isEmpty_nil, ↓reduceIte]

private def tc0GatesValidFrom : Nat → Nat → List TC0GateOp → Bool
  | _, _, [] => true
  | vc, idx, g :: gs => g.valid vc idx && tc0GatesValidFrom vc (idx + 1) gs

private theorem tc0GatesValidFrom_iff (vc idx : Nat) (gs : List TC0GateOp) :
    tc0GatesValidFrom vc idx gs = true ↔
      ∀ (j : Nat) (hj : j < gs.length), (gs[j]'hj).valid vc (idx + j) = true := by
  induction gs generalizing idx with
  | nil => exact ⟨fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  | cons g gs ih =>
      simp only [tc0GatesValidFrom, Bool.and_eq_true, ih (idx + 1)]
      constructor
      · rintro ⟨hg, hgs⟩ j hj
        cases j with
        | zero => exact hg
        | succ k =>
            simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using
              hgs k (Nat.lt_of_succ_lt_succ hj)
      · intro h
        refine ⟨h 0 (Nat.succ_pos _), fun k hk => ?_⟩
        simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using
          h (k + 1) (Nat.succ_lt_succ hk)

attribute [local irreducible] parseInt parseIntList encodeTC0Gate parseTC0Gate
  encodeTC0Gates parseTC0Gates tc0GatesValidFrom

/-- Computable Boolean verifier matching `TC0Circuit.WellFormed`. -/
def tc0IsWellFormed (C : TC0Circuit) : Bool :=
  decide (C.output < C.gates.length) && tc0GatesValidFrom C.varCount 0 C.gates

/-- The computable Boolean checker `tc0IsWellFormed` decides `TC0Circuit.WellFormed`. -/
theorem tc0IsWellFormed_iff (C : TC0Circuit) : tc0IsWellFormed C = true ↔ C.WellFormed := by
  simp only [tc0IsWellFormed, Bool.and_eq_true, decide_eq_true_eq, tc0GatesValidFrom_iff,
    Nat.zero_add, TC0Circuit.WellFormed]
  exact ⟨fun h => ⟨h.1, fun ⟨j, hj⟩ => h.2 j hj⟩, fun h => ⟨h.1, fun j hj => h.2 ⟨j, hj⟩⟩⟩

private def clampThreshold (B : Nat) (th : Int) : Int :=
  if (B : Int) < th then (B : Int) + 1
  else if th < -(B : Int) then -((B : Int) + 1)
  else th

private theorem clampThreshold_natAbs_le (B : Nat) (th : Int) :
    (clampThreshold B th).natAbs ≤ B + 1 := by
  unfold clampThreshold
  split_ifs <;> omega

private def clampTC0Gate (B : Nat) : TC0GateOp → TC0GateOp
  | .ltf srcs ws th => .ltf srcs ws (clampThreshold B th)
  | g => g

/-- Threshold-clamped equivalent of `C` keeping all LTF thresholds bounded by `M * W + 1`. -/
def clampTC0 (C : TC0Circuit) : TC0Circuit :=
  ⟨C.varCount, C.gates.map (clampTC0Gate (tc0WireCount C * C.maxAbsWeight)), C.output⟩

private theorem clampTC0Gate_valid (vc idx B : Nat) :
    ∀ g : TC0GateOp, (clampTC0Gate B g).valid vc idx = g.valid vc idx
  | .const _ | .input _ | .neg _ | .maj _ | .ltf _ _ _ => rfl

private theorem clampTC0_wellFormed {C : TC0Circuit} (hC : C.WellFormed) :
    (clampTC0 C).WellFormed := by
  refine ⟨by simp only [clampTC0, List.length_map]; exact hC.1, fun ⟨i, hi⟩ => ?_⟩
  simp only [clampTC0, List.length_map] at hi
  simp only [clampTC0, List.getElem_map, clampTC0Gate_valid]
  exact hC.2 ⟨i, hi⟩

private theorem tc0Depths_clampTC0_gates (B : Nat)
    (gs : List TC0GateOp) (init : List Nat) :
    (gs.map (clampTC0Gate B)).foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init =
      gs.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) init := by
  induction gs generalizing init with
  | nil => rfl
  | cons g gs ih =>
      have hg : tc0GateDepth init (clampTC0Gate B g) = tc0GateDepth init g := by cases g <;> rfl
      simp only [List.map_cons, List.foldl_cons, hg]
      exact ih (init ++ [tc0GateDepth init g])

private theorem clampTC0_depth (C : TC0Circuit) : (clampTC0 C).depth = C.depth := by
  simp only [TC0Circuit.depth, clampTC0, tc0Depths,
    tc0Depths_clampTC0_gates (tc0WireCount C * C.maxAbsWeight) C.gates []]

private theorem foldl_max_ge_init {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_mem_le {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    ∀ a ∈ l, f a ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => intro _ h; cases h
  | cons x l ih =>
      intro a ha
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp ha with rfl | hm
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init l f (max init (f a)))
      · exact ih (max init (f x)) a hm

private theorem maxAbsWeight_foldl_ge_init (gs : List TC0GateOp) (init : Nat) :
    init ≤ gs.foldl (fun acc g => match g with | .ltf _ ws _ => max acc (ws.foldl (fun m w => max m w.natAbs) 0) | _ => acc) init := by
  induction gs generalizing init with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
      simp only [List.foldl_cons]
      cases g with
      | const _ | input _ | neg _ | maj _ => exact ih init
      | ltf _ ws _ => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem maxAbsWeight_mem_le (gs : List TC0GateOp) (init : Nat) :
    ∀ srcs ws th, TC0GateOp.ltf srcs ws th ∈ gs → ∀ w ∈ ws,
      w.natAbs ≤ gs.foldl (fun acc g => match g with | .ltf _ ws' _ => max acc (ws'.foldl (fun m w => max m w.natAbs) 0) | _ => acc) init := by
  induction gs generalizing init with
  | nil => intro _ _ _ h; cases h
  | cons g gs ih =>
      intro srcs ws th hg w hw
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hg with rfl | hm
      · exact Nat.le_trans (Nat.le_trans (foldl_max_mem_le ws Int.natAbs 0 w hw) (Nat.le_max_right _ _))
          (maxAbsWeight_foldl_ge_init gs _)
      · cases g with
        | const _ | input _ | neg _ | maj _ => exact ih init srcs ws th hm w hw
        | ltf _ _ _ => exact ih _ srcs ws th hm w hw

private theorem ltf_clampThreshold_eval (pv : List Bool) (x : Word) (M W : Nat)
    (srcs : List Nat) (ws : List Int) (th : Int)
    (hsw : srcs.length = ws.length) (hfan : srcs.length ≤ M) (hwt : ∀ w ∈ ws, w.natAbs ≤ W) :
    (TC0GateOp.ltf srcs ws (clampThreshold (M * W) th)).eval x pv =
      (TC0GateOp.ltf srcs ws th).eval x pv := by
  simp only [TC0GateOp.eval]
  rw [ltfWireSum_eq_pos_sub_neg]
  have hps_len : (srcs.zip ws).length = srcs.length := by rw [List.length_zip, hsw, Nat.min_self]
  have hps_mem : ∀ p ∈ srcs.zip ws, p.2.natAbs ≤ W := fun p hp => hwt p.2 (List.of_mem_zip hp).2
  have hpos_le : ltfPosSum pv (srcs.zip ws) ≤ M * W := by
    have h1 := ltfPosSum_le pv W (srcs.zip ws) hps_mem
    rw [hps_len] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right W hfan)
  have hneg_le : ltfNegSum pv (srcs.zip ws) ≤ M * W := by
    have h1 := ltfNegSum_le pv W (srcs.zip ws) hps_mem
    rw [hps_len] at h1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right W hfan)
  unfold clampThreshold
  split_ifs with hhi hlo
  · have h1 : ¬ (th ≤ (ltfPosSum pv (srcs.zip ws) : Int) - (ltfNegSum pv (srcs.zip ws) : Int)) := by omega
    have h2 : ¬ (((M * W : Nat) : Int) + 1 ≤ (ltfPosSum pv (srcs.zip ws) : Int) - (ltfNegSum pv (srcs.zip ws) : Int)) := by omega
    rw [decide_eq_false h1, decide_eq_false h2]
  · have h1 : th ≤ (ltfPosSum pv (srcs.zip ws) : Int) - (ltfNegSum pv (srcs.zip ws) : Int) := by omega
    have h2 : -(((M * W : Nat) : Int) + 1) ≤ (ltfPosSum pv (srcs.zip ws) : Int) - (ltfNegSum pv (srcs.zip ws) : Int) := by omega
    rw [decide_eq_true h1, decide_eq_true h2]
  · rfl

private theorem tc0EvalGates_clamp_eq (x : Word) (M W : Nat)
    (gs : List TC0GateOp) (prev : List Bool)
    (hgs : ∀ srcs ws th, TC0GateOp.ltf srcs ws th ∈ gs →
      srcs.length = ws.length ∧ srcs.length ≤ M ∧ (∀ w ∈ ws, w.natAbs ≤ W)) :
    tc0EvalGates x (gs.map (clampTC0Gate (M * W))) prev = tc0EvalGates x gs prev := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      have hg_eval : (clampTC0Gate (M * W) g).eval x prev = g.eval x prev := by
        cases g with
        | const _ | input _ | neg _ | maj _ => rfl
        | ltf srcs ws th =>
            have h := hgs srcs ws th List.mem_cons_self
            exact ltf_clampThreshold_eval prev x M W srcs ws th h.1 h.2.1 h.2.2
      simp only [List.map_cons, tc0EvalGates, List.foldl_cons, hg_eval]
      exact ih (prev ++ [g.eval x prev]) fun srcs ws th hm => hgs srcs ws th (List.mem_cons_of_mem g hm)

/-- Clamping oversized LTF thresholds via `clampTC0` preserves exact circuit evaluation on every input `x`. -/
theorem clampTC0_eval {C : TC0Circuit} (hC : C.WellFormed) (x : Word) :
    (clampTC0 C).eval x = C.eval x := by
  simp only [TC0Circuit.eval, clampTC0]
  congr 1
  apply tc0EvalGates_clamp_eq
  intro srcs ws th hm
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hm
  have hval := hC.2 ⟨i, hi⟩
  rw [hget] at hval
  have hsw : srcs.length = ws.length := decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hval).1
  have hfan : srcs.length ≤ tc0WireCount C := by
    simpa only [tc0GateFanIn] using fanIn_le_wireCount hm
  have hwt : ∀ w ∈ ws, w.natAbs ≤ C.maxAbsWeight :=
    maxAbsWeight_mem_le C.gates 0 srcs ws th hm
  exact ⟨hsw, hfan, hwt⟩

/-- Clamping oversized LTF thresholds via `clampTC0` preserves the full `C.varCount`-variable truth table. -/
theorem clampTC0_table {C : TC0Circuit} (hC : C.WellFormed) :
    tc0Table C.varCount (clampTC0 C) = tc0Table C.varCount C := by
  simp only [tc0Table]
  exact List.map_congr_left fun x _ => clampTC0_eval hC x

/-- Explicit polynomial upper bound on the `encodeTC0` bit-length of any clamped depth-`≤ 3` `TC^0` circuit. -/
def depth3CodePolyBound (A k n : Nat) : Nat :=
  (A ^ 3 + 2 * A ^ 2 + 18 * A + 5) * (n + 2) ^ (3 * k + 1)

/-- Any well-formed `n`-variable `TC0Circuit` with size, wire count, and `maxAbsWeight` bounded by `A * (n + 2) ^ k` has clamped encoding length at most `depth3CodePolyBound A k n`. -/
theorem encodeTC0_clampTC0_poly_le {A k n : Nat} (C : TC0Circuit)
    (hC : C.WellFormed) (hvc : C.varCount = n)
    (hsz : C.gates.length ≤ A * (n + 2) ^ k)
    (hwire : tc0WireCount C ≤ A * (n + 2) ^ k)
    (hwt : C.maxAbsWeight ≤ A * (n + 2) ^ k) :
    (encodeTC0 (clampTC0 C)).length ≤ depth3CodePolyBound A k n := by
  let P := (n + 2) ^ k
  let M := A * P
  let B := tc0WireCount C * C.maxAbsWeight
  have hP1 : 1 ≤ P := Nat.one_le_pow k (n + 2) (by omega)
  have hB_le : B ≤ M * M := Nat.mul_le_mul hwire hwt
  have hfold_eq : (C.gates.map (clampTC0Gate B)).foldl (fun acc g => acc + 1 + tc0GateFanIn g) 0 =
      tc0WireCount C := by
    have haux : ∀ (gs : List TC0GateOp) (init : Nat),
        (gs.map (clampTC0Gate B)).foldl (fun acc g => acc + 1 + tc0GateFanIn g) init =
          gs.foldl (fun acc g => acc + 1 + tc0GateFanIn g) init := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro init
          have hfi : tc0GateFanIn (clampTC0Gate B g) = tc0GateFanIn g := by cases g <;> rfl
          simp only [List.map_cons, List.foldl_cons, hfi]
          exact ih _
    exact haux C.gates 0
  have hgates_ok : ∀ g' ∈ C.gates.map (clampTC0Gate B),
      g'.valid n M = true ∧
      (∀ srcs ws th, g' = .ltf srcs ws th → ∀ w ∈ ws, w.natAbs ≤ M) ∧
      (∀ srcs ws th, g' = .ltf srcs ws th → th.natAbs ≤ B + 1) := by
    intro g' hg'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hg
    have hval0 := hC.2 ⟨i, hi⟩
    rw [hget, hvc] at hval0
    have hi_M : i ≤ M := Nat.le_trans (Nat.le_of_lt hi) hsz
    have hval : (clampTC0Gate B g).valid n M = true := by
      rw [clampTC0Gate_valid]
      exact tc0GateOp_valid_mono hi_M g hval0
    refine ⟨hval, fun srcs ws th hltf w hw => ?_, fun srcs ws th hltf => ?_⟩
    · cases g with
      | const _ | input _ | neg _ | maj _ => cases hltf
      | ltf s' w' t' =>
          cases hltf
          exact Nat.le_trans (maxAbsWeight_mem_le C.gates 0 srcs ws t' hg w hw) hwt
    · cases g with
      | const _ | input _ | neg _ | maj _ => cases hltf
      | ltf s' w' t' =>
          cases hltf
          exact clampThreshold_natAbs_le B t'
  have hfg := encodeTC0Gates_length_le (C.gates.map (clampTC0Gate B)) hgates_ok
  rw [hfold_eq, List.length_map] at hfg
  have hlen_raw : (encodeTC0 (clampTC0 C)).length ≤
      (n + 3 + 2 * M) + M * (n + 2 * M + 6) + M * (M * M + 8) := by
    have hszM : C.gates.length ≤ M := hsz
    have hout : C.output ≤ M := Nat.le_trans (Nat.le_of_lt hC.1) hszM
    have h1 : tc0WireCount C * (n + M + M + 6) ≤ M * (n + 2 * M + 6) :=
      Nat.mul_le_mul hwire (by clear * -; omega)
    have h2 : C.gates.length * (B + 1 + 7) ≤ M * (M * M + 8) :=
      Nat.mul_le_mul hszM (by clear * - hB_le; omega)
    have h3 : (encodeTC0 (clampTC0 C)).length =
        (n + 1) + (C.gates.length + 1) +
          (encodeTC0Gates (C.gates.map (clampTC0Gate B))).length + (C.output + 1) := by
      simp only [encodeTC0, clampTC0, hvc, List.length_append, OracleCircuit.unary_length,
        List.length_map]
      rfl
    have h4 : (encodeTC0Gates (C.gates.map (clampTC0Gate B))).length ≤
        M * (n + 2 * M + 6) + M * (M * M + 8) :=
      Nat.le_trans hfg (Nat.add_le_add h1 h2)
    rw [h3, Nat.add_right_comm _ _ (C.output + 1)]
    have hlin : (n + 1) + (C.gates.length + 1) + (C.output + 1) ≤ n + 3 + 2 * M := by
      clear * - hszM hout; omega
    exact Nat.le_trans (Nat.add_le_add hlin h4) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
  let Q := (n + 2) ^ (3 * k + 1)
  have hn2_pos : 0 < n + 2 := Nat.succ_pos _
  have hQ_eq : Q = (n + 2) ^ (3 * k) * (n + 2) := Nat.pow_succ _ _
  have hP_le_3k : P ≤ (n + 2) ^ (3 * k) :=
    Nat.pow_le_pow_right hn2_pos (Nat.le_mul_of_pos_left k (by decide : 0 < 3))
  have hPP_le_3k : P * P ≤ (n + 2) ^ (3 * k) := by
    rw [← Nat.pow_add, ← Nat.two_mul]
    exact Nat.pow_le_pow_right hn2_pos (Nat.mul_le_mul_right k (by decide : 2 ≤ 3))
  have hPPP_eq : P * (P * P) = (n + 2) ^ (3 * k) := by
    rw [← Nat.pow_add, ← Nat.pow_add, show k + (k + k) = 3 * k by clear * -; omega]
  have hP_le_Q : P ≤ Q := hQ_eq.symm ▸ Nat.le_trans hP_le_3k (Nat.le_mul_of_pos_right _ hn2_pos)
  have hPP_le_Q : P * P ≤ Q := hQ_eq.symm ▸ Nat.le_trans hPP_le_3k (Nat.le_mul_of_pos_right _ hn2_pos)
  have hPPP_le_Q : P * (P * P) ≤ Q := hQ_eq.symm ▸ hPPP_eq.symm ▸ Nat.le_mul_of_pos_right _ hn2_pos
  have hPn_le_Q : P * (n + 2) ≤ Q := hQ_eq.symm ▸ Nat.mul_le_mul_right (n + 2) hP_le_3k
  have hn2_le_Q : n + 2 ≤ Q := hQ_eq.symm ▸ Nat.le_mul_of_pos_left (n + 2) (Nat.one_le_pow _ _ hn2_pos)
  have h1_le_Q : 1 ≤ Q := Nat.one_le_pow _ _ hn2_pos
  have hM_le : M ≤ A * Q := Nat.mul_le_mul_left A hP_le_Q
  have hMn_le : M * n ≤ A * Q :=
    Nat.le_trans (Nat.mul_le_mul_left M (Nat.le_add_right n 2))
      (Nat.mul_assoc A P (n + 2) ▸ Nat.mul_le_mul_left A hPn_le_Q)
  have hMM_le : M * M ≤ A ^ 2 * Q := by
    have h : M * M = A ^ 2 * (P * P) := by
      dsimp only [M]; rw [Nat.pow_two, Nat.mul_assoc A, Nat.mul_left_comm P A P, ← Nat.mul_assoc A A]
    exact h ▸ Nat.mul_le_mul_left (A ^ 2) hPP_le_Q
  have hMMM_le : M * (M * M) ≤ A ^ 3 * Q := by
    have h : M * (M * M) = A ^ 3 * (P * (P * P)) := by
      dsimp only [M]; rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm (A * A) A]
      rw [Nat.mul_assoc A P (A * P), Nat.mul_left_comm P A P, ← Nat.mul_assoc A A (P * P),
        Nat.mul_assoc A P ((A * A) * (P * P)), Nat.mul_left_comm P (A * A), ← Nat.mul_assoc A (A * A)]
    exact h ▸ Nat.mul_le_mul_left (A ^ 3) hPPP_le_Q
  have hn3_le : n + 3 ≤ 5 * Q :=
    Nat.le_trans (Nat.le_of_eq (Nat.add_assoc n 2 1).symm)
      (Nat.le_trans (Nat.add_le_add hn2_le_Q h1_le_Q)
        (Nat.le_trans (Nat.two_mul Q).symm.le (Nat.mul_le_mul_right Q (by decide : 2 ≤ 5))))
  unfold depth3CodePolyBound
  exact Nat.le_trans hlen_raw
    (encodeTC0_poly_combine n M A (A ^ 2) (A ^ 3) Q hn3_le hM_le hMn_le hMM_le hMMM_le)

/-- All `2 ^ n`-bit truth tables realized by well-formed depth-`≤ 3` `TC^0` circuits whose
encoded description length is at most `S`. -/
def coveredDepth3TC0Tables (n S : Nat) : List Word :=
  (wordsUpTo S).filterMap fun w =>
    match parseTC0 w with
    | some C =>
        if tc0IsWellFormed C && (C.varCount == n) && decide (C.depth ≤ 3) then
          some (tc0Table n C)
        else none
    | none => none

private theorem coveredDepth3TC0Tables_length_lt (n S : Nat) :
    (coveredDepth3TC0Tables n S).length < 2 ^ (S + 1) :=
  Nat.lt_of_le_of_lt (List.length_filterMap_le _ _) (wordsUpTo_length_lt S)

/-- Lexicographically first `2 ^ n`-bit truth table escaping all well-formed depth-`≤ 3` `TC^0`
circuits of `encodeTC0` length `≤ S`. -/
def firstHardDepth3TC0Table (n S : Nat) : Word :=
  ((allTruthTables n).find? fun T => !(coveredDepth3TC0Tables n S).contains T).getD
    (List.replicate (2 ^ n) false)

/-- Characteristic truth-table property isolating `firstHardDepth3TC0Table n (S n)`. -/
def firstHardDepth3TC0Prop (S : Nat → Nat) : TruthTableProperty :=
  fun n T => T == firstHardDepth3TC0Table n (S n)

/-- Specification of `firstHardDepth3TC0Table n S`: it is a length-`2 ^ n` truth table not computed by any well-formed depth-`≤ 3` `TC0Circuit` whose clamped encoding has length `≤ S`. -/
theorem firstHardDepth3TC0Table_spec {n S : Nat} (hn : S + 1 ≤ 2 ^ n) :
    (firstHardDepth3TC0Table n S).length = 2 ^ n ∧
    firstHardDepth3TC0Table n S ∈ allTruthTables n ∧
    firstHardDepth3TC0Table n S ∉ coveredDepth3TC0Tables n S ∧
    ∀ C : TC0Circuit, C.WellFormed → C.varCount = n → C.depth ≤ 3 →
      (encodeTC0 (clampTC0 C)).length ≤ S →
      tc0Table n C ≠ firstHardDepth3TC0Table n S := by
  have hlt : (coveredDepth3TC0Tables n S).length < (allTruthTables n).length := by
    rw [allTruthTables_length]
    exact Nat.lt_of_lt_of_le (coveredDepth3TC0Tables_length_lt n S) (two_pow_le_nat hn)
  obtain ⟨b, hb_mem, hb_not⟩ :=
    exists_not_mem_of_nodup_length_lt (allTruthTables_nodup n) hlt
  have hex : ∃ x ∈ allTruthTables n, (!(coveredDepth3TC0Tables n S).contains x) = true :=
    ⟨b, hb_mem, by simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false hb_not]⟩
  obtain ⟨T, hfind⟩ := find?_isSome_of_exists hex
  have hT_eq : firstHardDepth3TC0Table n S = T := by
    simp only [firstHardDepth3TC0Table, hfind, Option.getD_some]
  have hT_mem : T ∈ allTruthTables n := List.mem_of_find?_eq_some hfind
  have hT_prop : (!(coveredDepth3TC0Tables n S).contains T) = true :=
    List.find?_some (p := fun b => !(coveredDepth3TC0Tables n S).contains b) hfind
  have hT_not : T ∉ coveredDepth3TC0Tables n S := by
    simpa only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] using hT_prop
  rw [hT_eq]
  refine ⟨(mem_allTruthTables_iff n T).mp hT_mem, hT_mem, hT_not, fun C hwf hvc hdc hlen hEq => ?_⟩
  apply hT_not
  rw [← hEq, ← hvc, ← clampTC0_table hwf, hvc]
  refine List.mem_filterMap.mpr ⟨encodeTC0 (clampTC0 C),
    (mem_wordsUpTo_iff S _).mpr hlen, ?_⟩
  rw [parseTC0_encodeTC0 (clampTC0 C)]
  have hwf' : tc0IsWellFormed (clampTC0 C) = true :=
    (tc0IsWellFormed_iff _).mpr (clampTC0_wellFormed hwf)
  have hdc' : decide ((clampTC0 C).depth ≤ 3) = true := by
    rw [clampTC0_depth]; exact decide_eq_true hdc
  have hvc' : ((clampTC0 C).varCount == n) = true := by
    simp only [clampTC0, hvc]
    change (if n = n then true else false) = true
    split_ifs with hnn
    · rfl
    · exact absurd rfl hnn
  simp only [hwf', hvc', hdc', Bool.and_self, ↓reduceIte]

private theorem filter_beq_eq_nil_of_not_mem {α : Type} [BEq α] [LawfulBEq α] (a : α)
    (xs : List α) (ha : a ∉ xs) : xs.filter (fun x => x == a) = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hne : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
      simp only [List.filter_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
        ih fun h => ha (List.mem_cons_of_mem x h)]

private theorem filter_beq_eq_singleton_of_nodup_mem {α : Type} [BEq α] [LawfulBEq α] (a : α)
    (xs : List α) (hnd : xs.Nodup) (ha : a ∈ xs) : xs.filter (fun x => x == a) = [a] := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hm
      · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte,
          filter_beq_eq_nil_of_not_mem a xs hx_not]
      · have hne : x ≠ a := fun h => hx_not (h ▸ hm)
        simp only [List.filter_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
          ih hxs_nd hm]

/-- Because `firstHardDepth3TC0Prop S` accepts only the single canonical hard table at length `n`, its `uniformHits` count is exactly `1`. -/
theorem uniformHits_firstHardDepth3TC0Prop {S : Nat → Nat} {n : Nat} (hn : S n + 1 ≤ 2 ^ n) :
    uniformHits (firstHardDepth3TC0Prop S) n = 1 := by
  unfold uniformHits firstHardDepth3TC0Prop
  rw [filter_beq_eq_singleton_of_nodup_mem (firstHardDepth3TC0Table n (S n))
    (allTruthTables n) (allTruthTables_nodup n) (firstHardDepth3TC0Table_spec hn).2.1]
  rfl

/-- **`G10c` Evasion 1a (`firstHardDepth3TC0Prop_anti_large`, `[propext, Quot.sound]`):**
`firstHardDepth3TC0Prop S` matches exactly `1` truth table out of `2 ^ (2 ^ n)` whenever
`S n + 1 ≤ 2 ^ n`, thereby violating `LargeDensity` for every `invDenom n < 2 ^ (2 ^ n)`. -/
theorem firstHardDepth3TC0Prop_anti_large (S : Nat → Nat) :
    (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (firstHardDepth3TC0Prop S) n = 1) ∧
    (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
      ¬ LargeDensity (firstHardDepth3TC0Prop S) invDenom) := by
  refine ⟨fun _ hn => uniformHits_firstHardDepth3TC0Prop hn, ?_⟩
  rintro invDenom ⟨n, hSn, hlt⟩ hLarge
  have h2 := hLarge n
  rw [uniformHits_firstHardDepth3TC0Prop hSn, Nat.mul_one] at h2
  omega

private theorem two_mul_add_four_le_pow_g10c : ∀ d : Nat, 2 * d + 4 ≤ 2 ^ (d + 2)
  | 0 => by decide
  | d + 1 => by
      have ih := two_mul_add_four_le_pow_g10c d
      rw [Nat.add_right_comm d 1 2, Nat.pow_succ, Nat.mul_two]
      omega

private theorem mul_lt_two_pow_of_ge_g10c (d : Nat) :
    ∀ t : Nat, (2 * d + 4 + t) * d < 2 ^ (2 * d + 4 + t)
  | 0 => by
      have h1 : 2 * d + 4 ≤ 2 ^ (d + 2) := two_mul_add_four_le_pow_g10c d
      have h2' : d < 2 ^ (d + 2) :=
        Nat.lt_of_lt_of_le (lt_two_pow_self d) (two_pow_le_nat (by omega))
      have hm1 : (2 * d + 4) * d ≤ 2 ^ (d + 2) * d := Nat.mul_le_mul_right d h1
      have hm2 : 2 ^ (d + 2) * d < 2 ^ (d + 2) * 2 ^ (d + 2) :=
        Nat.mul_lt_mul_of_pos_left h2' Nat.one_le_two_pow
      rw [← Nat.pow_add, show d + 2 + (d + 2) = 2 * d + 4 by omega] at hm2
      rw [Nat.add_zero]
      exact Nat.lt_of_le_of_lt hm1 hm2
  | t + 1 => by
      have ih := mul_lt_two_pow_of_ge_g10c d t
      have hd1 : d < 2 ^ (2 * d + 4 + t) :=
        Nat.lt_of_lt_of_le (lt_two_pow_self d) (two_pow_le_nat (by omega))
      rw [← Nat.add_assoc (2 * d + 4) t 1, Nat.add_mul, Nat.one_mul,
        Nat.pow_succ, Nat.mul_two]
      omega

/-- `firstHardDepth3TC0Prop S` violates `LargeDensity` even against quasipolynomial inverse-density bounds `2 ^ (n ^ d)`. -/
theorem firstHardDepth3TC0Prop_anti_large_quasipoly (S : Nat → Nat)
    (hS : ∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) (d : Nat) :
    ¬ LargeDensity (firstHardDepth3TC0Prop S) (fun n => 2 ^ (n ^ d)) := by
  obtain ⟨n₀, hn₀⟩ := hS
  let m := 2 * d + 4 + n₀
  let n := 2 ^ m
  have hn_ge : n₀ ≤ n :=
    Nat.le_trans (Nat.le_add_left n₀ _) (Nat.le_of_lt (lt_two_pow_self m))
  have hnd_lt : n ^ d < 2 ^ n := by
    change (2 ^ m) ^ d < 2 ^ (2 ^ m)
    rw [← Nat.pow_mul]
    exact two_pow_lt_nat (mul_lt_two_pow_of_ge_g10c d n₀)
  exact (firstHardDepth3TC0Prop_anti_large S).2 (fun k => 2 ^ (k ^ d))
    ⟨n, hn₀ n hn_ge, two_pow_lt_nat hnd_lt⟩

/-- Canonical subexponential description-size threshold `0` at `n = 0` and `2 ^ (n / 2)` for `n ≥ 1`. -/
def subexpDepth3Size (n : Nat) : Nat :=
  if n = 0 then 0 else 2 ^ (n / 2)

/-- The subexponential encoding-size threshold `subexpDepth3Size n` satisfies `subexpDepth3Size n + 1 ≤ 2 ^ n` for every `n`. -/
theorem subexpDepth3Size_add_one_le : ∀ n : Nat, subexpDepth3Size n + 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
      simp only [subexpDepth3Size, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      have hdiv : (n + 1) / 2 < n + 1 := by omega
      exact two_pow_lt_nat hdiv

private theorem poly_le_two_pow_half (C E : Nat) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, C * (n + 2) ^ E ≤ 2 ^ (n / 2) := by
  let S := E + 2
  let K := 4 * S + 6
  let r₀ := max C (2 * K + 4)
  refine ⟨2 * (S * r₀), fun n hn => ?_⟩
  let m := n / 2
  have hm_ge : S * r₀ ≤ m := by dsimp only [m]; clear * - hn; omega
  let r := m / S
  have hr_ge : r₀ ≤ r := (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr (Nat.mul_comm S r₀ ▸ hm_ge)
  have hrC : C ≤ r := Nat.le_trans (Nat.le_max_left _ _) hr_ge
  have hrK : 2 * K + 4 ≤ r := Nat.le_trans (Nat.le_max_right _ _) hr_ge
  have hC_lt : C < 2 ^ r := Nat.lt_of_lt_of_le (lt_two_pow_self C) (two_pow_le_nat hrC)
  have hr_lt_pow : r * K < 2 ^ r := by
    have h := mul_lt_two_pow_of_ge_g10c K (r - (2 * K + 4))
    rwa [Nat.add_sub_of_le hrK] at h
  have hm_lt : m < S * r + S := by
    have hdm := Nat.div_add_mod m S; have hmod : m % S < S := Nat.mod_lt m (Nat.succ_pos (E + 1))
    dsimp only [r]; clear * - hdm hmod; omega
  have hn_le_2m1 : n + 2 ≤ 2 * m + 3 := by dsimp only [m]; clear * -; omega
  have h2m3_le : 2 * m + 3 ≤ r * K := by
    have hr1 : r + 1 ≤ 2 * r := by clear * - hrK; omega
    have h1 : 2 * m + 3 ≤ (2 * S + 3) * (r + 1) := by
      rw [Nat.add_mul, Nat.mul_add (2 * S), Nat.mul_one, Nat.mul_add 3 r 1, Nat.mul_one, Nat.mul_assoc 2 S r]
      clear * - hm_lt; omega
    have h2 : (2 * S + 3) * (r + 1) ≤ K * r := by
      have hK_eq : K = (2 * S + 3) * 2 := by dsimp only [K]; clear * -; omega
      rw [hK_eq, Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * S + 3) hr1
    rw [Nat.mul_comm r K]; exact Nat.le_trans h1 h2
  have hn2_le_pow : n + 2 ≤ 2 ^ r := Nat.le_trans hn_le_2m1 (Nat.le_of_lt (Nat.lt_of_le_of_lt h2m3_le hr_lt_pow))
  have hprod : C * (n + 2) ^ E ≤ 2 ^ (r + r * E) :=
    Nat.pow_add 2 r (r * E) ▸ Nat.mul_le_mul (Nat.le_of_lt hC_lt)
      (Nat.pow_mul 2 r E ▸ Nat.pow_le_pow_left hn2_le_pow E)
  have hexp_le : r + r * E ≤ m := by
    have heq : r + r * E = r * (E + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    exact Nat.le_trans (heq ▸ Nat.mul_le_mul_left r (Nat.le_succ (E + 1))) (Nat.div_mul_le_self m S)
  exact Nat.le_trans hprod (two_pow_le_nat hexp_le)

private theorem word_beq_self : ∀ w : Word, (w == w) = true
  | [] => rfl
  | b :: bs => by change (b == b && bs == bs) = true; cases b <;> exact word_beq_self bs

/-- Whenever `S n` eventually lies in `[depth3CodePolyBound A k n, 2 ^ n - 1]`, `firstHardDepth3TC0Prop S` is both non-empty and useful against depth-3 `TC^0` at `(A, k)`. -/
theorem firstHardDepth3TC0Prop_useful_of_dominates (S : Nat → Nat) (A k : Nat)
    (hS : ∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n ∧ depth3CodePolyBound A k n ≤ S n) :
    UsefulAgainstDepth3TC0 (firstHardDepth3TC0Prop S) A k ∧
    (∃ n₀ : Nat, ∀ n ≥ n₀, ∃ T : Word, T.length = 2 ^ n ∧ firstHardDepth3TC0Prop S n T = true) := by
  obtain ⟨n₀, hn₀⟩ := hS
  refine ⟨⟨n₀, fun n hn C hwf hvc hdc hsz hwire hwt => ?_⟩,
    ⟨n₀, fun n hn => ⟨firstHardDepth3TC0Table n (S n),
      (firstHardDepth3TC0Table_spec (hn₀ n hn).1).1,
      word_beq_self _⟩⟩⟩
  have hbound : (encodeTC0 (clampTC0 C)).length ≤ S n :=
    Nat.le_trans (encodeTC0_clampTC0_poly_le C hwf hvc hsz hwire hwt) (hn₀ n hn).2
  have hne : tc0Table n C ≠ firstHardDepth3TC0Table n (S n) :=
    (firstHardDepth3TC0Table_spec (hn₀ n hn).1).2.2.2 C hwf hvc hdc hbound
  exact beq_false_of_ne hne

/-- **`G10c` Evasion 1b (`firstHardDepth3TC0Prop_useful_against_depth3_tc0`, `[propext, Quot.sound]`):**
The single canonical subexponential slice `firstHardDepth3TC0Prop subexpDepth3Size` satisfies
`UsefulAgainstDepth3TC0` against **every** polynomial size `(A, k)` simultaneously (and witnesses
non-empty hard tables at every input length `n`), cleanly evading `G10b` by violating `LargeDensity`. -/
theorem firstHardDepth3TC0Prop_useful_against_depth3_tc0 (A k : Nat) :
    UsefulAgainstDepth3TC0 (firstHardDepth3TC0Prop subexpDepth3Size) A k ∧
    (∀ n : Nat, ∃ T : Word, T.length = 2 ^ n ∧ firstHardDepth3TC0Prop subexpDepth3Size n T = true) := by
  obtain ⟨n₀, hn₀⟩ := poly_le_two_pow_half (A ^ 3 + 2 * A ^ 2 + 18 * A + 5) (3 * k + 1)
  have hdom : ∀ n ≥ n₀ + 1,
      subexpDepth3Size n + 1 ≤ 2 ^ n ∧ depth3CodePolyBound A k n ≤ subexpDepth3Size n := by
    intro n hn
    refine ⟨subexpDepth3Size_add_one_le n, ?_⟩
    have hn_ne : n ≠ 0 := by omega
    simp only [subexpDepth3Size, hn_ne, ↓reduceIte]
    exact hn₀ n (by omega)
  have hres := (firstHardDepth3TC0Prop_useful_of_dominates subexpDepth3Size A k ⟨n₀ + 1, hdom⟩).1
  refine ⟨hres, fun n => ⟨firstHardDepth3TC0Table n (subexpDepth3Size n),
    (firstHardDepth3TC0Table_spec (subexpDepth3Size_add_one_le n)).1, word_beq_self _⟩⟩

/-- Combined Evasion 1 certificate showing `firstHardDepth3TC0Prop subexpDepth3Size` beats all
polynomial-size depth-3 `TC^0` circuits while having `uniformHits = 1` and failing `LargeDensity`
for every `invDenom n < 2 ^ (2 ^ n)` (including every quasipolynomial `2 ^ (n ^ d)`). -/
theorem firstHardDepth3TC0Prop_evades_g10b :
    (∀ A k : Nat, UsefulAgainstDepth3TC0 (firstHardDepth3TC0Prop subexpDepth3Size) A k) ∧
    (∀ n : Nat, uniformHits (firstHardDepth3TC0Prop subexpDepth3Size) n = 1) ∧
    (∀ invDenom : Nat → Nat, (∃ n : Nat, invDenom n < 2 ^ (2 ^ n)) →
      ¬ LargeDensity (firstHardDepth3TC0Prop subexpDepth3Size) invDenom) ∧
    (∀ d : Nat, ¬ LargeDensity (firstHardDepth3TC0Prop subexpDepth3Size) (fun n => 2 ^ (n ^ d))) :=
  ⟨fun A k => (firstHardDepth3TC0Prop_useful_against_depth3_tc0 A k).1,
   fun n => uniformHits_firstHardDepth3TC0Prop (subexpDepth3Size_add_one_le n),
   fun invDenom ⟨n, hlt⟩ =>
     (firstHardDepth3TC0Prop_anti_large subexpDepth3Size).2 invDenom
       ⟨n, subexpDepth3Size_add_one_le n, hlt⟩,
   fun d => firstHardDepth3TC0Prop_anti_large_quasipoly subexpDepth3Size
     ⟨0, fun n _ => subexpDepth3Size_add_one_le n⟩ d⟩

/-! ### Part 4B — Evasion 2: Extensional vs. Syntactic Properties (`Trunks A, E, F` Unified) -/

/-- Truth-table extensionality for Boolean circuit properties over `TC0Circuit`. -/
def ExtensionalTC0Property (P : Nat → TC0Circuit → Prop) : Prop :=
  ∀ (n : Nat) (C₁ C₂ : TC0Circuit),
    C₁.WellFormed → C₂.WellFormed → C₁.varCount = n → C₂.varCount = n →
    tc0Table n C₁ = tc0Table n C₂ → (P n C₁ ↔ P n C₂)

/-- Truth-table extensionality for `Bool`-valued circuit properties over `TC0Circuit`. -/
def ExtensionalTC0BoolProperty (P : Nat → TC0Circuit → Bool) : Prop :=
  ∀ (n : Nat) (C₁ C₂ : TC0Circuit),
    C₁.WellFormed → C₂.WellFormed → C₁.varCount = n → C₂.varCount = n →
    tc0Table n C₁ = tc0Table n C₂ → P n C₁ = P n C₂

/-- Truth-table extensionality over `OracleCircuit.Circuit`. -/
def ExtensionalCircuitProperty (P : Nat → OracleCircuit.Circuit → Prop) : Prop :=
  ∀ (n : Nat) (C₁ C₂ : OracleCircuit.Circuit),
    C₁.WellFormed → C₂.WellFormed → C₁.varCount = n → C₂.varCount = n →
    circuitTable n C₁ = circuitTable n C₂ → (P n C₁ ↔ P n C₂)

/-- Truth-table extensionality over Williams `SymPlusCircuit` (`SYM⁺`, `Trunk E`). -/
def ExtensionalSymPlusProperty (P : ∀ n : Nat, WilliamsACC0Bridge.SymPlusCircuit n → Prop) : Prop :=
  ∀ (n : Nat) (C₁ C₂ : WilliamsACC0Bridge.SymPlusCircuit n),
    (∀ x : Word, x.length = n → C₁.evalWord x = C₂.evalWord x) → (P n C₁ ↔ P n C₂)

/-- Syntactic (non-extensional) property over `TC0Circuit`: distinguishes two functionally
equivalent well-formed circuits. -/
def SyntacticTC0Property (P : Nat → TC0Circuit → Prop) : Prop :=
  ∃ (n : Nat) (C₁ C₂ : TC0Circuit),
    C₁.WellFormed ∧ C₂.WellFormed ∧ C₁.varCount = n ∧ C₂.varCount = n ∧
    tc0Table n C₁ = tc0Table n C₂ ∧ P n C₁ ∧ ¬ P n C₂

/-- Syntactic (non-extensional) property over `OracleCircuit.Circuit`. -/
def SyntacticCircuitProperty (P : Nat → OracleCircuit.Circuit → Prop) : Prop :=
  ∃ (n : Nat) (C₁ C₂ : OracleCircuit.Circuit),
    C₁.WellFormed ∧ C₂.WellFormed ∧ C₁.varCount = n ∧ C₂.varCount = n ∧
    circuitTable n C₁ = circuitTable n C₂ ∧ P n C₁ ∧ ¬ P n C₂

/-- Syntactic (non-extensional) property over `SymPlusCircuit` (`Trunk E`). -/
def SyntacticSymPlusProperty (P : ∀ n : Nat, WilliamsACC0Bridge.SymPlusCircuit n → Prop) : Prop :=
  ∃ (n : Nat) (C₁ C₂ : WilliamsACC0Bridge.SymPlusCircuit n),
    (∀ x : Word, x.length = n → C₁.evalWord x = C₂.evalWord x) ∧ P n C₁ ∧ ¬ P n C₂

/-- No `SyntacticTC0Property` (one distinguishing two semantically equivalent `TC0Circuit`s) can be extensional. -/
theorem syntacticTC0_not_extensional {P : Nat → TC0Circuit → Prop}
    (hSyn : SyntacticTC0Property P) : ¬ ExtensionalTC0Property P := by
  intro hExt
  obtain ⟨n, C₁, C₂, hw1, hw2, hv1, hv2, htab, h1, h2⟩ := hSyn
  exact h2 ((hExt n C₁ C₂ hw1 hw2 hv1 hv2 htab).mp h1)

/-- No `SyntacticCircuitProperty` (one distinguishing two semantically equivalent Boolean circuits) can be extensional. -/
theorem syntacticCircuit_not_extensional {P : Nat → OracleCircuit.Circuit → Prop}
    (hSyn : SyntacticCircuitProperty P) : ¬ ExtensionalCircuitProperty P := by
  intro hExt
  obtain ⟨n, C₁, C₂, hw1, hw2, hv1, hv2, htab, h1, h2⟩ := hSyn
  exact h2 ((hExt n C₁ C₂ hw1 hw2 hv1 hv2 htab).mp h1)

/-- No `SyntacticSymPlusProperty` (one distinguishing two semantically equivalent `SymPlusCircuit`s) can be extensional. -/
theorem syntacticSymPlus_not_extensional
    {P : ∀ n : Nat, WilliamsACC0Bridge.SymPlusCircuit n → Prop}
    (hSyn : SyntacticSymPlusProperty P) : ¬ ExtensionalSymPlusProperty P := by
  intro hExt
  obtain ⟨n, C₁, C₂, hev, h1, h2⟩ := hSyn
  exact h2 ((hExt n C₁ C₂ hev).mp h1)

private def mintermWeights (w : Word) : List Int :=
  w.map fun b => if b then (1 : Int) else -1

private def mintermGate (m : Nat) (w : Word) : TC0GateOp :=
  .ltf (List.range m) (mintermWeights w) (w.count true : Int)

private def acceptedMinterms (m : Nat) (T : Word) : List Word :=
  ((wordsOfLen m).zip T).filterMap fun p => if p.2 then some p.1 else none

/-- Canonical depth-`≤ 2` (`≤ 3`) `TC^0` DNF-like threshold realization of an arbitrary `2 ^ m`-bit truth table `T`. -/
def truthTableTC0Circuit (m : Nat) (T : Word) : TC0Circuit :=
  let inputs := (List.range m).map TC0GateOp.input
  let acc := acceptedMinterms m T
  let bot := acc.map (mintermGate m)
  if acc.isEmpty then
    { varCount := m, gates := inputs ++ [.const false], output := m }
  else
    { varCount := m
      gates := inputs ++ bot ++ [.ltf ((List.range bot.length).map fun j => m + j)
        (List.replicate bot.length (1 : Int)) 1]
      output := m + bot.length }

/-- The canonical depth-3 DNF `TC0Circuit` synthesized for truth table `T` has `varCount = m`. -/
theorem truthTableTC0Circuit_varCount (m : Nat) (T : Word) :
    (truthTableTC0Circuit m T).varCount = m := by
  unfold truthTableTC0Circuit
  dsimp only
  split_ifs <;> rfl

/-- The canonical depth-3 `TC0Circuit` `truthTableTC0Circuit m T` is always well-formed. -/
theorem truthTableTC0Circuit_wellFormed (m : Nat) (T : Word) :
    (truthTableTC0Circuit m T).WellFormed := by
  unfold truthTableTC0Circuit
  dsimp only
  split_ifs with hem
  · refine ⟨by simp only [List.length_append, List.length_map, List.length_range,
        List.length_singleton]; omega, fun ⟨i, hi⟩ => ?_⟩
    simp only [List.length_append, List.length_map, List.length_range, List.length_singleton] at hi
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact him)]
      simp only [List.getElem_map, List.getElem_range, TC0GateOp.valid, decide_eq_true him]
    · have him_eq : i = m := by omega
      subst him_eq
      rw [List.getElem_append_right (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_cons_zero,
        TC0GateOp.valid]
  · refine ⟨by simp only [List.length_append, List.length_map, List.length_range,
        List.length_singleton]; omega, fun ⟨i, hi⟩ => ?_⟩
    let inputs := (List.range m).map TC0GateOp.input
    let bot := (acceptedMinterms m T).map (mintermGate m)
    let top := TC0GateOp.ltf ((List.range bot.length).map fun j => m + j)
      (List.replicate bot.length (1 : Int)) 1
    let gs := inputs ++ bot ++ [top]
    have hinp : inputs.length = m := by simp only [inputs, List.length_map, List.length_range]
    have hi' : i < gs.length := hi
    change (gs[i]'hi').valid m i = true
    simp only [gs] at hi' ⊢
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp only [List.length_append, hinp]; omega),
        List.getElem_append_left (by rw [hinp]; exact him)]
      simp only [inputs, List.getElem_map, List.getElem_range, TC0GateOp.valid, decide_eq_true him]
    · by_cases hib : i < m + bot.length
      · rw [List.getElem_append_left (by simp only [List.length_append, hinp]; exact hib),
          List.getElem_append_right (by rw [hinp]; omega)]
        have hb_lt : i - inputs.length < bot.length := by rw [hinp]; omega
        have hb_mem : bot[i - inputs.length]'hb_lt ∈ bot := List.getElem_mem hb_lt
        obtain ⟨w, hw, heq⟩ := List.mem_map.mp hb_mem
        rw [← heq]
        have hwm : w.length = m := by
          obtain ⟨⟨u, b⟩, hub, hif⟩ := List.mem_filterMap.mp hw
          cases b with
          | false => cases hif
          | true =>
              simp only [↓reduceIte, Option.some.injEq] at hif
              rw [← hif]
              exact (mem_wordsOfLen_iff m u).mp (List.of_mem_zip hub).1
        simp only [mintermGate, TC0GateOp.valid, List.length_range,
          mintermWeights, List.length_map, hwm, decide_true, Bool.true_and,
          List.all_eq_true, List.mem_range, decide_eq_true_eq]
        exact fun s hs => Nat.lt_of_lt_of_le hs (Nat.le_of_not_lt him)
      · simp only [List.length_append, hinp, List.length_singleton] at hi'
        have hic : i = m + bot.length := by omega
        subst hic
        rw [List.getElem_append_right (by simp only [List.length_append, hinp]; exact Nat.le_refl _)]
        simp only [top, List.length_append, hinp, Nat.sub_self, List.getElem_cons_zero,
          TC0GateOp.valid, List.length_map, List.length_range,
          List.length_replicate, decide_true, Bool.true_and, List.all_eq_true, List.mem_map,
          List.mem_range, decide_eq_true_eq]
        rintro _ ⟨j, hj, rfl⟩
        exact Nat.add_lt_add_left hj m

private theorem tc0Depths_append_eq (gs₁ gs₂ : List TC0GateOp) :
    tc0Depths (gs₁ ++ gs₂) = gs₂.foldl (fun ds g => ds ++ [tc0GateDepth ds g]) (tc0Depths gs₁) :=
  List.foldl_append

private theorem tc0Depths_inputs_zero :
    ∀ n : Nat, tc0Depths ((List.range n).map TC0GateOp.input) = List.replicate n 0
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, tc0Depths_append_eq,
        tc0Depths_inputs_zero n]
      simp only [List.foldl_cons, List.foldl_nil, tc0GateDepth, List.replicate_succ']

private theorem foldl_max_fun_le_val (l : List Nat) (f : Nat → Nat) (init d : Nat) (hi : init ≤ d)
    (hl : ∀ x ∈ l, f x ≤ d) : l.foldl (fun acc x => max acc (f x)) init ≤ d := by
  induction l generalizing init with
  | nil => exact hi
  | cons a _ ih =>
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
        fun b hb => hl b (List.mem_cons_of_mem a hb)

private theorem tc0Depths_ltf_layer_le (pre gs : List TC0GateOp) (D : Nat)
    (hpre : ∀ d ∈ tc0Depths pre, d ≤ D)
    (hgs : ∀ g ∈ gs, ∃ srcs ws th, g = TC0GateOp.ltf srcs ws th ∧
      ∀ s ∈ srcs, s < (tc0Depths pre).length) :
    ∀ d ∈ tc0Depths (pre ++ gs), d ≤ D + 1 := by
  induction gs using List.reverseRecOn with
  | nil =>
      rw [List.append_nil]
      exact fun d hd => Nat.le_trans (hpre d hd) (Nat.le_succ D)
  | append_singleton gs' g ih =>
      have hpre' : ∀ d ∈ tc0Depths (pre ++ gs'), d ≤ D + 1 :=
        ih fun g' hg' => hgs g' (List.mem_append_left _ hg')
      obtain ⟨srcs, ws, th, rfl, hsrcs⟩ := hgs g (List.mem_append_right _ List.mem_cons_self)
      rw [← List.append_assoc, tc0Depths_append_eq]
      simp only [List.foldl_cons, List.foldl_nil, tc0GateDepth]
      have hlen_eq : ∀ xs : List TC0GateOp, (tc0Depths xs).length = xs.length := by
        intro xs
        induction xs using List.reverseRecOn with
        | nil => rfl
        | append_singleton ys y ihy =>
            rw [tc0Depths_append_eq]
            simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ihy]
      have hfold : srcs.foldl (fun acc s => max acc ((tc0Depths (pre ++ gs')).getD s 0)) 0 ≤ D :=
        foldl_max_fun_le_val srcs (fun s => (tc0Depths (pre ++ gs')).getD s 0) 0 D
          (Nat.zero_le D) fun s hs => by
            have hlt : s < (tc0Depths pre).length := hsrcs s hs
            have hmem : ∀ xs ys : List TC0GateOp, s < (tc0Depths xs).length →
                (tc0Depths (xs ++ ys)).getD s 0 = (tc0Depths xs).getD s 0 := by
              intro xs ys
              induction ys using List.reverseRecOn with
              | nil => intro _; simp only [List.append_nil]
              | append_singleton ys' y ihy =>
                  intro hs0
                  rw [← List.append_assoc, tc0Depths_append_eq]
                  simp only [List.foldl_cons, List.foldl_nil]
                  have hlt_left : s < (tc0Depths (xs ++ ys')).length := by
                    rw [hlen_eq, List.length_append]
                    rw [hlen_eq] at hs0
                    omega
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt_left,
                    ← List.getD_eq_getElem?_getD, ihy hs0]
            rw [hmem pre gs' hlt]
            let dsPre := tc0Depths pre
            change dsPre.getD s 0 ≤ D
            have hget : dsPre.getD s 0 = dsPre[s]'hlt := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlt : s < dsPre.length)]
              rfl
            rw [hget]
            exact hpre _ (List.getElem_mem hlt)
      intro d hd
      rcases List.mem_append.mp hd with hm | hm
      · exact hpre' d hm
      · simp only [List.mem_singleton] at hm
        rw [hm]
        omega

private theorem tc0Depths_length_eq : ∀ gs : List TC0GateOp, (tc0Depths gs).length = gs.length := by
  intro gs
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys y ihy =>
      rw [tc0Depths_append_eq]
      simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ihy]

/-- The canonical truth-table circuit `truthTableTC0Circuit m T` has threshold depth at most `3`. -/
theorem truthTableTC0Circuit_depth_le (m : Nat) (T : Word) :
    (truthTableTC0Circuit m T).depth ≤ 3 := by
  unfold truthTableTC0Circuit TC0Circuit.depth
  dsimp only
  split_ifs
  · rw [tc0Depths_append_eq, tc0Depths_inputs_zero]
    simp only [List.foldl_cons, List.foldl_nil, tc0GateDepth]
    exact foldl_max_mem_bounded (List.replicate m 0 ++ [0]) 0 3 (by decide) fun d hd => by
      rcases List.mem_append.mp hd with hm | hm
      · rw [List.eq_of_mem_replicate hm]; omega
      · simp only [List.mem_singleton] at hm; omega
  · let inputs := (List.range m).map TC0GateOp.input
    let bot := (acceptedMinterms m T).map (mintermGate m)
    have h0 : ∀ d ∈ tc0Depths inputs, d ≤ 0 := fun d hd => by
      rw [tc0Depths_inputs_zero] at hd
      rw [List.eq_of_mem_replicate hd]
    have h1 : ∀ d ∈ tc0Depths (inputs ++ bot), d ≤ 1 := by
      apply tc0Depths_ltf_layer_le inputs bot 0 h0
      intro g hg
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hg
      refine ⟨List.range m, mintermWeights w, (w.count true : Int), rfl, fun s hs => ?_⟩
      rw [tc0Depths_length_eq, List.length_map, List.length_range]
      exact List.mem_range.mp hs
    have h2 : ∀ d ∈ tc0Depths (inputs ++ bot ++
        [.ltf ((List.range bot.length).map fun j => m + j) (List.replicate bot.length (1 : Int)) 1]),
        d ≤ 2 := by
      apply tc0Depths_ltf_layer_le (inputs ++ bot)
        [.ltf ((List.range bot.length).map fun j => m + j) (List.replicate bot.length (1 : Int)) 1] 1 h1
      intro g hg
      simp only [List.mem_singleton] at hg
      subst hg
      refine ⟨_, _, _, rfl, fun s hs => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
      rw [tc0Depths_length_eq, List.length_append, List.length_map, List.length_range]
      exact Nat.add_lt_add_left (List.mem_range.mp hj) m
    exact foldl_max_mem_bounded _ 0 3 (by decide) fun d hd => Nat.le_trans (h2 d hd) (by decide)
where
  foldl_max_mem_bounded (l : List Nat) (init B : Nat) (hi : init ≤ B) (hl : ∀ d ∈ l, d ≤ B) :
      l.foldl max init ≤ B := by
    induction l generalizing init with
    | nil => exact hi
    | cons a l ih =>
        simp only [List.foldl_cons]
        exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
          fun b hb => hl b (List.mem_cons_of_mem a hb)

private theorem ltfWireSum_minterm_tail (pv : List Bool)
    (k : Nat) (x w : Word) (hlen : x.length = w.length)
    (hagree : ∀ j < w.length, OracleCircuit.lookup pv (k + j) = OracleCircuit.lookup x j) :
    ltfWireSum pv (List.range' k w.length) (mintermWeights w) ≤ (w.count true : Int) ∧
    ((w.count true : Int) ≤ ltfWireSum pv (List.range' k w.length) (mintermWeights w) ↔ x = w) := by
  induction x generalizing k w with
  | nil =>
      cases w with
      | nil =>
          simp only [List.length_nil, List.range'_zero, mintermWeights, List.zip_nil_left,
            ltfWireSum, intSum, List.count_nil, Int.natCast_zero]
          exact ⟨Int.le_refl 0, ⟨fun _ => trivial, fun _ => Int.le_refl 0⟩⟩
      | cons _ _ => cases hlen
  | cons xb xs ih =>
      cases w with
      | nil => cases hlen
      | cons wb ws =>
          have ihr := ih (k + 1) ws (Nat.succ.inj hlen) fun j hj => by
            rw [Nat.add_assoc, Nat.add_comm 1 j]; exact hagree (j + 1) (Nat.succ_lt_succ hj)
          have hk0 : OracleCircuit.lookup pv k = xb := hagree 0 (Nat.succ_pos _)
          have hsum_step : ltfWireSum pv (List.range' k (ws.length + 1)) (mintermWeights (wb :: ws)) =
              (if xb then (if wb then (1 : Int) else -1) else 0) +
                ltfWireSum pv (List.range' (k + 1) ws.length) (mintermWeights ws) := by
            rw [ltfWireSum, List.range'_succ, mintermWeights, List.map_cons, List.zip_cons_cons, intSum_cons, hk0]
            cases xb <;> cases wb <;> rfl
          have hcnt_step : ((wb :: ws).count true : Int) =
              (if wb then (1 : Int) else 0) + (ws.count true : Int) := by
            cases wb
            · simp only [List.count_cons_of_ne (by decide : false ≠ true), Bool.false_eq_true, ↓reduceIte, Int.zero_add]
            · simp only [List.count_cons_self, ↓reduceIte, Int.natCast_add, Int.natCast_one, Int.add_comm]
          simp only [List.length_cons]
          rw [hsum_step, hcnt_step]
          have ih_le := ihr.1; have ih_iff := ihr.2
          cases xb <;> cases wb
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, List.cons.injEq, true_and]; exact ⟨ih_le, ih_iff⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq, false_and, iff_false]
            exact ⟨by clear * - ih_le; omega, by clear * - ih_le; omega⟩
          · simp only [↓reduceIte, Bool.false_eq_true, Int.zero_add, List.cons.injEq]
            exact ⟨by clear * - ih_le; omega, ⟨fun h => by clear * - ih_le h; omega, fun h => Bool.noConfusion h.1⟩⟩
          · simp only [↓reduceIte, List.cons.injEq, true_and]
            exact ⟨Int.add_le_add_left ih_le 1,
              ⟨fun h => ih_iff.mp (Int.le_of_add_le_add_left h), fun h => Int.add_le_add_left (ih_iff.mpr h) 1⟩⟩

private theorem mintermGate_eval_on_word {m : Nat} {x w : Word} {pv : List Bool}
    (hx : x.length = m) (hw : w.length = m)
    (hagree : ∀ i < m, OracleCircuit.lookup pv i = OracleCircuit.lookup x i) :
    (mintermGate m w).eval x pv = decide (x = w) := by
  simp only [mintermGate, TC0GateOp.eval]
  have h := (ltfWireSum_minterm_tail pv 0 x w (hx.trans hw.symm) fun j hj => by
    rw [Nat.zero_add]; exact hagree j (hw ▸ hj)).2
  rw [← List.range_eq_range', hw] at h
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, decide_eq_true_eq]; exact h)

private theorem ltfWireSum_or_mid (base pre bs : List Bool) :
    ltfWireSum (base ++ pre ++ bs)
      ((List.range bs.length).map fun j => base.length + pre.length + j)
      (List.replicate bs.length (1 : Int)) = ((bs.count true : Nat) : Int) := by
  induction bs generalizing pre with
  | nil => rfl
  | cons b bs ih =>
      have ihr := ih (pre ++ [b])
      have heq_list : base ++ (pre ++ [b]) ++ bs = base ++ pre ++ (b :: bs) := by
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have hlen_pre : (pre ++ [b]).length = pre.length + 1 := by
        simp only [List.length_append, List.length_singleton]
      have hmap : ((List.range (bs.length + 1)).map fun j => base.length + pre.length + j) =
          (base.length + pre.length) ::
            ((List.range bs.length).map fun j => base.length + (pre.length + 1) + j) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Nat.add_zero]
        congr 1; apply List.map_congr_left; intro j _
        simp only [Function.comp_apply, Nat.add_assoc, Nat.add_comm 1 j]
      have hlkb : OracleCircuit.lookup (base ++ pre ++ (b :: bs)) (base.length + pre.length) = b := by
        have hp : (base ++ pre).length = base.length + pre.length := List.length_append
        rw [OracleCircuit.lookup, ← hp, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      rw [List.length_cons, hmap, List.replicate_succ, ltfWireSum, List.zip_cons_cons, intSum_cons, hlkb]
      rw [heq_list, hlen_pre, ltfWireSum] at ihr; rw [ihr]
      cases b
      · simp only [List.count_cons_of_ne (by decide : false ≠ true), Bool.false_eq_true, ↓reduceIte, Int.zero_add]
      · simp only [List.count_cons_self, ↓reduceIte, Int.natCast_add, Int.natCast_one, Int.add_comm]

private theorem one_le_count_true_iff (bs : List Bool) :
    (1 : Int) ≤ ((bs.count true : Nat) : Int) ↔ true ∈ bs := by
  induction bs with
  | nil => simp only [List.count_nil, Int.natCast_zero, List.not_mem_nil, iff_false]; omega
  | cons b bs ih =>
      cases b
      · rw [List.count_cons_of_ne (by decide), List.mem_cons]
        exact ih.trans ⟨fun h => Or.inr h, fun h => h.elim (fun he => by cases he) id⟩
      · rw [List.count_cons_self, Int.natCast_add, Int.natCast_one, List.mem_cons]
        constructor
        · intro _; exact Or.inl rfl
        · intro _; omega

private theorem tc0EvalGates_minterms_eq (m : Nat) (x : Word) (hx : x.length = m)
    (ws : List Word) (pv : List Bool)
    (hws : ∀ w ∈ ws, w.length = m) (hpv : m ≤ pv.length)
    (hagree : ∀ i < m, OracleCircuit.lookup pv i = OracleCircuit.lookup x i) :
    tc0EvalGates x (ws.map (mintermGate m)) pv = pv ++ ws.map (fun w => decide (x = w)) := by
  induction ws generalizing pv with
  | nil => simp only [List.map_nil, tc0EvalGates, List.foldl_nil, List.append_nil]
  | cons w ws ih =>
      have hw : w.length = m := hws w List.mem_cons_self
      have hev := mintermGate_eval_on_word hx hw hagree
      have hagree' : ∀ i < m, OracleCircuit.lookup (pv ++ [decide (x = w)]) i = OracleCircuit.lookup x i := fun i hi => by
        rw [OracleCircuit.lookup, List.getElem?_append_left (Nat.lt_of_lt_of_le hi hpv)]; exact hagree i hi
      have ihr := ih (pv ++ [decide (x = w)]) (fun u hu => hws u (List.mem_cons_of_mem w hu))
        (by simp only [List.length_append, List.length_singleton]; exact Nat.le_add_right_of_le hpv) hagree'
      have hstep : tc0EvalGates x (mintermGate m w :: ws.map (mintermGate m)) pv =
          tc0EvalGates x (ws.map (mintermGate m)) (pv ++ [(mintermGate m w).eval x pv]) := rfl
      rw [List.map_cons, hstep, hev, ihr, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem map_decide_mem_accepted_eq (ws : List Word) (T : Word)
    (hnd : ws.Nodup) (hl : ws.length = T.length) :
    ws.map (fun x => decide (x ∈ (ws.zip T).filterMap fun p => if p.2 then some p.1 else none)) = T := by
  induction ws generalizing T with
  | nil => cases T with | nil => rfl | cons _ _ => cases hl
  | cons w ws ih =>
      cases T with
      | nil => cases hl
      | cons b ts =>
          obtain ⟨hw_not, hws_nd⟩ := List.nodup_cons.mp hnd
          have ihr := ih ts hws_nd (Nat.succ.inj hl)
          have hnot_sub : w ∉ (ws.zip ts).filterMap fun p => if p.2 then some p.1 else none := by
            intro hm; obtain ⟨⟨u, c⟩, huc, hif⟩ := List.mem_filterMap.mp hm
            cases c with
            | false => cases hif
            | true => simp only [↓reduceIte, Option.some.injEq] at hif; subst hif; exact hw_not (List.of_mem_zip huc).1
          cases b with
          | false =>
              have heq : ((w :: ws).zip (false :: ts)).filterMap (fun p => if p.2 then some p.1 else none) =
                  (ws.zip ts).filterMap (fun p => if p.2 then some p.1 else none) := rfl
              rw [heq, List.map_cons, decide_eq_false hnot_sub]; exact congrArg (false :: ·) ihr
          | true =>
              have heq : ((w :: ws).zip (true :: ts)).filterMap (fun p => if p.2 then some p.1 else none) =
                  w :: (ws.zip ts).filterMap (fun p => if p.2 then some p.1 else none) := rfl
              rw [heq, List.map_cons, decide_eq_true List.mem_cons_self]
              refine congrArg (true :: ·) (Eq.trans (List.map_congr_left fun x hx => ?_) ihr)
              have hne : x ≠ w := fun h => hw_not (h ▸ hx)
              exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, decide_eq_true_eq, List.mem_cons, or_iff_right hne])

/-- For every length-`2 ^ m` truth table `T`, `truthTableTC0Circuit m T` computes `T` exactly. -/
theorem truthTableTC0Circuit_table {m : Nat} {T : Word} (hT : T.length = 2 ^ m) :
    tc0Table m (truthTableTC0Circuit m T) = T := by
  have heval : ∀ x ∈ wordsOfLen m,
      (truthTableTC0Circuit m T).eval x = decide (x ∈ acceptedMinterms m T) := by
    intro x hx_mem
    have hx : x.length = m := (mem_wordsOfLen_iff m x).mp hx_mem
    unfold truthTableTC0Circuit TC0Circuit.eval
    dsimp only
    split_ifs with hem
    · have hacc_nil : acceptedMinterms m T = [] := by
        cases hacc : acceptedMinterms m T with
        | nil => rfl
        | cons _ _ =>
            rw [hacc] at hem
            simp only [List.isEmpty_cons, Bool.false_eq_true] at hem
      rw [hacc_nil]
      simp only [List.not_mem_nil, decide_false]
      rw [tc0EvalGates_append, tc0EvalGates_inputs]
      simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil]
      have hlen : ((List.range m).map (OracleCircuit.lookup x)).length = m := by
        simp only [List.length_map, List.length_range]
      rw [OracleCircuit.lookup, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]
      rfl
    · let inputs := (List.range m).map TC0GateOp.input
      let acc := acceptedMinterms m T
      let bot := acc.map (mintermGate m)
      let pv0 := (List.range m).map (OracleCircuit.lookup x)
      change OracleCircuit.lookup (tc0EvalGates x (inputs ++ bot ++
          [.ltf ((List.range bot.length).map fun j => m + j)
            (List.replicate bot.length (1 : Int)) 1]) []) (m + bot.length) = decide (x ∈ acc)
      have hpv0_len : pv0.length = m := by simp only [pv0, List.length_map, List.length_range]
      have hagree0 : ∀ i < m, OracleCircuit.lookup pv0 i = OracleCircuit.lookup x i := by
        intro i hi
        simp only [pv0, OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hi]
        rfl
      have hacc_len : ∀ w ∈ acc, w.length = m := by
        intro w hw
        obtain ⟨⟨u, b⟩, hub, hif⟩ := List.mem_filterMap.mp hw
        cases b with
        | false => cases hif
        | true =>
            simp only [↓reduceIte, Option.some.injEq] at hif
            rw [← hif]
            exact (mem_wordsOfLen_iff m u).mp (List.of_mem_zip hub).1
      have hbot_ev : tc0EvalGates x (inputs ++ bot) [] = pv0 ++ acc.map (fun w => decide (x = w)) := by
        rw [tc0EvalGates_append, tc0EvalGates_inputs]
        exact tc0EvalGates_minterms_eq m x hx acc pv0 hacc_len (Nat.le_of_eq hpv0_len.symm) hagree0
      rw [tc0EvalGates_append, hbot_ev]
      simp only [tc0EvalGates, List.foldl_cons, List.foldl_nil]
      have hlen_pre : (pv0 ++ acc.map (fun w => decide (x = w))).length = m + bot.length := by
        simp only [List.length_append, hpv0_len, bot, List.length_map]
      rw [OracleCircuit.lookup, ← hlen_pre, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some, TC0GateOp.eval]
      have hsum_eq := ltfWireSum_or_mid pv0 [] (acc.map (fun w => decide (x = w)))
      simp only [List.append_nil, hpv0_len, List.length_nil, Nat.add_zero] at hsum_eq
      change decide ((1 : Int) ≤ ltfWireSum (pv0 ++ acc.map (fun w => decide (x = w)))
          ((List.range bot.length).map fun j => m + j) (List.replicate bot.length (1 : Int))) =
        decide (x ∈ acc)
      have hbot_len : bot.length = (acc.map (fun w => decide (x = w))).length := by
        simp only [bot, List.length_map]
      rw [hbot_len, hsum_eq]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, decide_eq_true_eq, one_le_count_true_iff]
      simp only [List.mem_map, decide_eq_true_eq]
      exact ⟨fun ⟨w, hw, heq⟩ => heq ▸ hw, fun hx_acc => ⟨x, hx_acc, rfl⟩⟩
  rw [tc0Table, List.map_congr_left heval]
  exact map_decide_mem_accepted_eq (wordsOfLen m) T (wordsOfLen_nodup m)
    (by rw [wordsOfLen_length, hT])

/-- **Evasion 2 Factorization (`extensional_tc0_factors_through_truthTable_eval`, `[propext, Quot.sound]`):**
Any truth-table-extensional `Bool` property `P` over `TC0Circuit` constructively factors through the
concrete truth-table property `Q m T := P m (truthTableTC0Circuit m T)`. -/
theorem extensional_tc0_factors_through_truthTable_eval (P : Nat → TC0Circuit → Bool)
    (hExt : ExtensionalTC0BoolProperty P) :
    ∃ Q : TruthTableProperty,
      ∀ (n : Nat) (C : TC0Circuit), C.WellFormed → C.varCount = n →
        P n C = Q n (tc0Table n C) := by
  let Q : TruthTableProperty := fun n T => P n (truthTableTC0Circuit n T)
  refine ⟨Q, fun n C hwf hvc => ?_⟩
  have htb : tc0Table n (truthTableTC0Circuit n (tc0Table n C)) = tc0Table n C :=
    truthTableTC0Circuit_table (tc0Table_length n C)
  exact hExt n C (truthTableTC0Circuit n (tc0Table n C)) hwf
    (truthTableTC0Circuit_wellFormed n _) hvc (truthTableTC0Circuit_varCount n _) htb.symm

/-- **Evasion 2 Barrier Collapse (`extensional_tc0_factors_through_truthTable`):**
If a truth-table-extensional `Bool` property `P` over `TC0Circuit` induces a `ConstructiveProperty`
and `LargeDensity` truth-table factor `Q` rejecting polynomial-size depth-3 `TC^0` circuits,
`G10b` immediately rules out `P`. -/
theorem extensional_tc0_factors_through_truthTable (P : Nat → TC0Circuit → Bool)
    (hExt : ExtensionalTC0BoolProperty P) :
    ∃ Q : TruthTableProperty,
      (∀ (n : Nat) (C : TC0Circuit), C.WellFormed → C.varCount = n →
        P n C = Q n (tc0Table n C)) ∧
      (∀ (A k : Nat) (invDenom : Nat → Nat),
        TC0Depth3PRF A k invDenom →
        ConstructiveProperty Q → LargeDensity Q invDenom →
        ¬ (∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : TC0Circuit,
          C.WellFormed → C.varCount = n → C.depth ≤ 3 →
          C.gates.length ≤ A * (n + 2) ^ k →
          tc0WireCount C ≤ A * (n + 2) ^ k →
          C.maxAbsWeight ≤ A * (n + 2) ^ k →
          P n C = false)) := by
  let Q : TruthTableProperty := fun n T => P n (truthTableTC0Circuit n T)
  refine ⟨Q, fun n C hwf hvc => ?_, fun A k invDenom F hCons hLarge hRej => ?_⟩
  · have htb : tc0Table n (truthTableTC0Circuit n (tc0Table n C)) = tc0Table n C :=
      truthTableTC0Circuit_table (tc0Table_length n C)
    exact hExt n C (truthTableTC0Circuit n (tc0Table n C)) hwf
      (truthTableTC0Circuit_wellFormed n _) hvc (truthTableTC0Circuit_varCount n _) htb.symm
  · obtain ⟨n₀, hn₀⟩ := hRej
    have hUse : UsefulAgainstDepth3TC0 Q A k :=
      ⟨n₀, fun n hn C hwf hvc hdc hsz hwire hwt => by
        have hP := hn₀ n hn C hwf hvc hdc hsz hwire hwt
        have htb : tc0Table n (truthTableTC0Circuit n (tc0Table n C)) = tc0Table n C :=
          truthTableTC0Circuit_table (tc0Table_length n C)
        have hEQ := hExt n C (truthTableTC0Circuit n (tc0Table n C)) hwf
          (truthTableTC0Circuit_wellFormed n _) hvc (truthTableTC0Circuit_varCount n _) htb.symm
        change P n (truthTableTC0Circuit n (tc0Table n C)) = false
        rw [← hEQ]
        exact hP⟩
    exact (no_natural_proof_against_depth3_tc0_under_prf F Q).1 ⟨hCons, hLarge, hUse⟩

private def compactTC0Witness (n : Nat) : TC0Circuit :=
  keyedDepth3Circuit n (List.replicate n true)

private def bloatedTC0Witness (n : Nat) : TC0Circuit :=
  let C := compactTC0Witness n
  let out := C.output
  let len := C.gates.length
  { varCount := n
    gates := C.gates ++ [.maj [out], .maj [len], .maj [len + 1], .maj [len + 2]]
    output := len + 3 }

private theorem tc0EvalGates_append_maj_id (x : Word) (gs : List TC0GateOp) (s : Nat)
    (prev : List Bool) (_hs : s < prev.length + gs.length) :
    tc0EvalGates x (gs ++ [TC0GateOp.maj [s]]) prev =
      tc0EvalGates x gs prev ++ [OracleCircuit.lookup (tc0EvalGates x gs prev) s] := by
  rw [tc0EvalGates_append]
  change tc0EvalGates x gs prev ++ [(TC0GateOp.maj [s]).eval x (tc0EvalGates x gs prev)] = _
  congr 2
  simp only [TC0GateOp.eval]
  cases hb : OracleCircuit.lookup (tc0EvalGates x gs prev) s
  · simp only [List.filter_cons, hb, Bool.false_eq_true, ↓reduceIte, List.filter_nil]; rfl
  · simp only [List.filter_cons, hb, ↓reduceIte, List.filter_nil]; rfl

private theorem bloatedTC0Witness_wellFormed (n : Nat) :
    (bloatedTC0Witness n).WellFormed := by
  have hwf := keyedDepth3Circuit_wellFormed n (List.replicate n true)
  let C := compactTC0Witness n
  let out := C.output
  let len := C.gates.length
  refine ⟨by simp only [bloatedTC0Witness, List.length_append, List.length_cons,
      List.length_nil]; omega, fun ⟨i, hi⟩ => ?_⟩
  let gs := C.gates ++ [TC0GateOp.maj [out], TC0GateOp.maj [len],
      TC0GateOp.maj [len + 1], TC0GateOp.maj [len + 2]]
  have hi' : i < gs.length := hi
  change (gs[i]'hi').valid n i = true
  simp only [gs, List.length_append, List.length_cons, List.length_nil] at hi' ⊢
  by_cases hil : i < len
  · rw [List.getElem_append_left hil]
    exact hwf.2 ⟨i, hil⟩
  · rw [List.getElem_append_right (Nat.le_of_not_lt hil)]
    have hidx : i = len ∨ i = len + 1 ∨ i = len + 2 ∨ i = len + 3 := by omega
    have hmaj : ∀ s k, s < k → (TC0GateOp.maj [s]).valid n k = true := fun s k hsk => by
      simp only [TC0GateOp.valid, List.all_eq_true, List.mem_singleton, decide_eq_true_eq]
      rintro _ rfl; exact hsk
    rcases hidx with rfl | rfl | rfl | rfl
    · simp only [len, Nat.sub_self]; exact hmaj out len (Nat.lt_of_lt_of_le hwf.1 (Nat.le_of_not_lt hil))
    · simp only [len, Nat.add_sub_cancel_left]; exact hmaj len (len + 1) (Nat.lt_succ_self _)
    · simp only [len, Nat.add_sub_cancel_left]; exact hmaj (len + 1) (len + 2) (Nat.lt_succ_self _)
    · simp only [len, Nat.add_sub_cancel_left]; exact hmaj (len + 2) (len + 3) (Nat.lt_succ_self _)

private theorem lookup_append_elem (xs ys : List Bool) (i : Nat) (hi : i < ys.length) :
    OracleCircuit.lookup (xs ++ ys) (xs.length + i) = ys[i]'hi := by
  rw [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hi]
  rfl

private theorem tc0EvalGates_bloat4_eq (x : Word) (gs : List TC0GateOp) (out : Nat)
    (hout : out < gs.length) :
    let len := gs.length
    let val := OracleCircuit.lookup (tc0EvalGates x gs []) out
    tc0EvalGates x (gs ++ [TC0GateOp.maj [out], TC0GateOp.maj [len], TC0GateOp.maj [len + 1], TC0GateOp.maj [len + 2]]) [] =
      tc0EvalGates x gs [] ++ [val, val, val, val] := by
  intro len val
  have hl0 : (tc0EvalGates x gs []).length = len := by
    rw [tc0EvalGates_length, List.length_nil, Nat.zero_add]
  have h1 := tc0EvalGates_append_maj_id x gs out [] (by rw [List.length_nil, Nat.zero_add]; exact hout)
  have hlen1 : (gs ++ [TC0GateOp.maj [out]]).length = len + 1 := by rw [List.length_append, List.length_singleton]
  have h2 := tc0EvalGates_append_maj_id x (gs ++ [TC0GateOp.maj [out]]) len [] (by rw [List.length_nil, Nat.zero_add, hlen1]; exact Nat.lt_succ_self _)
  have hlen2 : (gs ++ [TC0GateOp.maj [out]] ++ [TC0GateOp.maj [len]]).length = len + 2 := by rw [List.length_append, List.length_singleton, hlen1]
  have h3 := tc0EvalGates_append_maj_id x (gs ++ [TC0GateOp.maj [out]] ++ [TC0GateOp.maj [len]]) (len + 1) [] (by rw [List.length_nil, Nat.zero_add, hlen2]; exact Nat.lt_succ_self _)
  have hlen3 : (gs ++ [TC0GateOp.maj [out]] ++ [TC0GateOp.maj [len]] ++ [TC0GateOp.maj [len + 1]]).length = len + 3 := by rw [List.length_append, List.length_singleton, hlen2]
  have h4 := tc0EvalGates_append_maj_id x (gs ++ [TC0GateOp.maj [out]] ++ [TC0GateOp.maj [len]] ++ [TC0GateOp.maj [len + 1]]) (len + 2) [] (by rw [List.length_nil, Nat.zero_add, hlen3]; exact Nat.lt_succ_self _)
  have hassoc : gs ++ [TC0GateOp.maj [out], TC0GateOp.maj [len], TC0GateOp.maj [len + 1], TC0GateOp.maj [len + 2]] =
      gs ++ [TC0GateOp.maj [out]] ++ [TC0GateOp.maj [len]] ++ [TC0GateOp.maj [len + 1]] ++ [TC0GateOp.maj [len + 2]] := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hassoc, h4, h3, h2, h1]
  have hval_eq : OracleCircuit.lookup (tc0EvalGates x gs []) out = val := rfl
  rw [hval_eq]
  have lk1 : OracleCircuit.lookup (tc0EvalGates x gs [] ++ [val]) len = val := by
    rw [← hl0]; exact lookup_append_elem (tc0EvalGates x gs []) [val] 0 (by simp only [List.length_cons, List.length_nil]; decide)
  rw [lk1]
  have lk2 : OracleCircuit.lookup (tc0EvalGates x gs [] ++ [val] ++ [val]) (len + 1) = val := by
    rw [List.append_assoc, List.cons_append, List.nil_append, ← hl0]
    exact lookup_append_elem (tc0EvalGates x gs []) [val, val] 1 (by simp only [List.length_cons, List.length_nil]; decide)
  rw [lk2]
  have lk3 : OracleCircuit.lookup (tc0EvalGates x gs [] ++ [val] ++ [val] ++ [val]) (len + 2) = val := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]; rw [← hl0]
    exact lookup_append_elem (tc0EvalGates x gs []) [val, val, val] 2 (by simp only [List.length_cons, List.length_nil]; decide)
  rw [lk3]; simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem bloatedTC0Witness_table (n : Nat) :
    tc0Table n (bloatedTC0Witness n) = tc0Table n (compactTC0Witness n) := by
  have hwf := keyedDepth3Circuit_wellFormed n (List.replicate n true)
  simp only [tc0Table]
  apply List.map_congr_left
  intro x _
  have hev := tc0EvalGates_bloat4_eq x (compactTC0Witness n).gates (compactTC0Witness n).output hwf.1
  have hl0 : (tc0EvalGates x (compactTC0Witness n).gates []).length = (compactTC0Witness n).gates.length := by
    rw [tc0EvalGates_length, List.length_nil, Nat.zero_add]
  simp only [TC0Circuit.eval, bloatedTC0Witness]
  rw [hev, ← hl0]
  exact lookup_append_elem (tc0EvalGates x (compactTC0Witness n).gates []) _ 3 (by simp only [List.length_cons, List.length_nil]; decide)

private theorem getD_append_self_len (xs : List Nat) (v : Nat) :
    (xs ++ [v]).getD xs.length 0 = v := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem tc0Depths_append_maj_single (gs : List TC0GateOp) (s : Nat) :
    tc0Depths (gs ++ [.maj [s]]) = tc0Depths gs ++ [1 + (tc0Depths gs).getD s 0] := by
  rw [tc0Depths_append_eq]
  simp only [List.foldl_cons, List.foldl_nil, tc0GateDepth, Nat.zero_le, max_eq_right]

private theorem tc0Depths_append_maj_step (gs : List TC0GateOp) (s k : Nat)
    (h : k ≤ (tc0Depths gs).getD s 0) :
    k + 1 ≤ (tc0Depths (gs ++ [TC0GateOp.maj [s]])).getD gs.length 0 := by
  rw [tc0Depths_append_maj_single, ← tc0Depths_length_eq gs, getD_append_self_len, Nat.add_comm 1]
  exact Nat.add_le_add_right h 1

private theorem tc0Depths_bloat4_ge_four (gs : List TC0GateOp) (out : Nat) :
    ∃ d ∈ tc0Depths (gs ++ [TC0GateOp.maj [out], TC0GateOp.maj [gs.length],
      TC0GateOp.maj [gs.length + 1], TC0GateOp.maj [gs.length + 2]]), 4 ≤ d := by
  let g1 := gs ++ [TC0GateOp.maj [out]]
  let g2 := g1 ++ [TC0GateOp.maj [gs.length]]
  let g3 := g2 ++ [TC0GateOp.maj [gs.length + 1]]
  let g4 := g3 ++ [TC0GateOp.maj [gs.length + 2]]
  have hl1 : g1.length = gs.length + 1 := by rw [List.length_append (as := gs), List.length_singleton]
  have hl2 : g2.length = gs.length + 2 := by rw [List.length_append (as := g1), List.length_singleton, hl1]
  have h1 : 1 ≤ (tc0Depths g1).getD gs.length 0 := tc0Depths_append_maj_step gs out 0 (Nat.zero_le _)
  have h2 : 2 ≤ (tc0Depths g2).getD g1.length 0 := tc0Depths_append_maj_step g1 gs.length 1 h1
  have h3 : 3 ≤ (tc0Depths g3).getD g2.length 0 :=
    tc0Depths_append_maj_step g2 (gs.length + 1) 2 (by rw [← hl1]; exact h2)
  have h4 : 4 ≤ (tc0Depths g4).getD g3.length 0 :=
    tc0Depths_append_maj_step g3 (gs.length + 2) 3 (by rw [← hl2]; exact h3)
  have hassoc : gs ++ [TC0GateOp.maj [out], TC0GateOp.maj [gs.length],
      TC0GateOp.maj [gs.length + 1], TC0GateOp.maj [gs.length + 2]] = g4 := by
    simp only [g4, g3, g2, g1, List.append_assoc, List.cons_append, List.nil_append]
  have hlt : g3.length < (tc0Depths g4).length := by
    rw [tc0Depths_length_eq, List.length_append (as := g3), List.length_singleton]
    exact Nat.lt_succ_self _
  have hmem : (tc0Depths g4).getD g3.length 0 ∈ tc0Depths g4 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt
  exact ⟨_, hassoc ▸ hmem, h4⟩

private theorem bloatedTC0Witness_depth_ge_four (n : Nat) :
    4 ≤ (bloatedTC0Witness n).depth := by
  obtain ⟨d, hmem, h4⟩ := tc0Depths_bloat4_ge_four (compactTC0Witness n).gates (compactTC0Witness n).output
  exact Nat.le_trans h4 (foldl_max_mem_le (tc0Depths (bloatedTC0Witness n).gates) id 0 d hmem)

private theorem monomialMask_zero : ∀ k m : Nat, WilliamsPolynomialMethod.monomialMask k 0 m = true
  | 0, _ => rfl
  | k + 1, m => by
      have hpos : ¬ (2 ^ k ≤ 0) := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      simp only [WilliamsPolynomialMethod.monomialMask, decide_eq_false hpos, Bool.not_false,
        Bool.true_or, Bool.true_and, Nat.zero_mod]
      exact monomialMask_zero k (m % 2 ^ k)

private theorem popcount_zero : ∀ k : Nat, WilliamsPolynomialMethod.popcount k 0 = 0
  | 0 => rfl
  | k + 1 => by
      have hpos : ¬ (2 ^ k ≤ 0) := by
        have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
      simp only [WilliamsPolynomialMethod.popcount, hpos, ↓reduceIte, Nat.zero_mod, Nat.zero_add]
      exact popcount_zero k

private theorem popcount_one : ∀ k : Nat, WilliamsPolynomialMethod.popcount (k + 1) 1 = 1
  | 0 => rfl
  | k + 1 => by
      have h2 : ¬ (2 ^ (k + 1) ≤ 1) := by
        have h1 : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right 2 Nat.one_le_two_pow
        omega
      have hmod : 1 % 2 ^ (k + 1) = 1 := Nat.mod_eq_of_lt (by
        have h1 : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right 2 Nat.one_le_two_pow
        omega)
      simp only [WilliamsPolynomialMethod.popcount, h2, ↓reduceIte, hmod, Nat.zero_add]
      exact popcount_one k

private def symCompactWitness (n : Nat) : WilliamsACC0Bridge.SymPlusCircuit (n + 1) :=
  { symGate := fun v => decide (0 < v)
    terms := [⟨1, 0⟩]
    deg := 0
    weightBound := 1
    terms_wf := fun t ht => by
      simp only [List.mem_singleton] at ht
      subst ht
      refine ⟨Nat.one_le_two_pow, ?_, Nat.le_refl _⟩
      rw [popcount_zero] }

private def symBloatedWitness (n : Nat) : WilliamsACC0Bridge.SymPlusCircuit (n + 1) :=
  { symGate := fun v => decide (0 < v)
    terms := [⟨1, 0⟩, ⟨2, 1⟩]
    deg := 1
    weightBound := 2
    terms_wf := fun t ht => by
      rcases List.mem_cons.mp ht with rfl | hm
      · refine ⟨Nat.one_le_two_pow, ?_, by decide⟩
        rw [popcount_zero]; omega
      · simp only [List.mem_singleton] at hm
        subst hm
        have hp : 2 ≤ 2 ^ (n + 1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right 2 Nat.one_le_two_pow
        refine ⟨by dsimp only; omega, ?_, Nat.le_refl _⟩
        rw [popcount_one] }

private def oracleCompactWitness : OracleCircuit.Circuit :=
  ⟨1, [.falsum], 0⟩

private def oracleBloatedWitness : OracleCircuit.Circuit :=
  ⟨1, [.falsum, .neg 0, .neg 1], 2⟩

/-- **Choice-Free Circuit Non-Extensionality (`syntactic_circuit_properties_violate_extensionality`,
100% `[propext, Quot.sound]`):** Explicit pairs of functionally identical representations with
opposite syntactic properties across `TC0Circuit` (depth/size), `SymPlusCircuit` (`Trunk E`), and
`OracleCircuit.Circuit` (`Trunk F`). -/
theorem syntactic_circuit_properties_violate_extensionality :
    (SyntacticTC0Property (fun _ C => C.depth ≤ 3) ∧
      ¬ ExtensionalTC0Property (fun _ C => C.depth ≤ 3)) ∧
    (SyntacticTC0Property (fun n C => C.gates.length ≤ 2 * n + 2) ∧
      ¬ ExtensionalTC0Property (fun n C => C.gates.length ≤ 2 * n + 2)) ∧
    (SyntacticSymPlusProperty (fun _ C => C.deg = 0 ∧ C.weightBound ≤ 1 ∧ C.terms.length = 1) ∧
      ¬ ExtensionalSymPlusProperty (fun _ C => C.deg = 0 ∧ C.weightBound ≤ 1 ∧ C.terms.length = 1)) ∧
    (SyntacticCircuitProperty (fun _ C => C.gates.length ≤ 1) ∧
      ¬ ExtensionalCircuitProperty (fun _ C => C.gates.length ≤ 1)) := by
  have htc0_depth : SyntacticTC0Property (fun _ C => C.depth ≤ 3) :=
    ⟨4, compactTC0Witness 4, bloatedTC0Witness 4,
      keyedDepth3Circuit_wellFormed 4 _, bloatedTC0Witness_wellFormed 4, rfl, rfl,
      (bloatedTC0Witness_table 4).symm, keyedDepth3Circuit_depth_le 4 _,
      by have h4 := bloatedTC0Witness_depth_ge_four 4; omega⟩
  have htc0_size : SyntacticTC0Property (fun n C => C.gates.length ≤ 2 * n + 2) := by
    have h4 := keyedDepth3Circuit_size_le 4 (List.replicate 4 true)
    have hsz : (bloatedTC0Witness 4).gates.length = (compactTC0Witness 4).gates.length + 4 := by
      simp only [bloatedTC0Witness, List.length_append, List.length_cons, List.length_nil]
    have hexact : (compactTC0Witness 4).gates.length = 2 * 4 + 2 := by
      decide
    exact ⟨4, compactTC0Witness 4, bloatedTC0Witness 4,
      keyedDepth3Circuit_wellFormed 4 _, bloatedTC0Witness_wellFormed 4, rfl, rfl,
      (bloatedTC0Witness_table 4).symm, h4, by omega⟩
  have hsym : SyntacticSymPlusProperty
      (fun _ C => C.deg = 0 ∧ C.weightBound ≤ 1 ∧ C.terms.length = 1) := by
    refine ⟨1, symCompactWitness 0, symBloatedWitness 0, fun x _ => ?_, ⟨rfl, Nat.le_refl _, rfl⟩,
      fun h => by simp only [symBloatedWitness, Nat.one_ne_zero, false_and] at h⟩
    simp only [WilliamsACC0Bridge.SymPlusCircuit.evalWord,
      WilliamsACC0Bridge.SymPlusCircuit.evalMask,
      WilliamsACC0Bridge.SymPlusCircuit.evalPolyMask, symCompactWitness, symBloatedWitness,
      WilliamsACC0Bridge.evalTermSumMask_cons, WilliamsACC0Bridge.evalTermSumMask_nil,
      Nat.add_zero, monomialMask_zero, ↓reduceIte]
    have hp1 : 0 < 1 := by omega
    have hp2 : 0 < 1 + if WilliamsPolynomialMethod.monomialMask 1 1 (WilliamsPolynomialMethod.wordToMask x) then 2 else 0 := by
      omega
    rw [decide_eq_true hp1, decide_eq_true hp2]
  have horacle : SyntacticCircuitProperty (fun _ C => C.gates.length ≤ 1) := by
    have hw1 : oracleCompactWitness.WellFormed := by decide
    have hw2 : oracleBloatedWitness.WellFormed := by decide
    have htab : circuitTable 1 oracleCompactWitness = circuitTable 1 oracleBloatedWitness := by
      decide
    exact ⟨1, oracleCompactWitness, oracleBloatedWitness, hw1, hw2, rfl, rfl, htab,
      by decide, by decide⟩
  exact ⟨⟨htc0_depth, syntacticTC0_not_extensional htc0_depth⟩,
    ⟨htc0_size, syntacticTC0_not_extensional htc0_size⟩,
    ⟨hsym, syntacticSymPlus_not_extensional hsym⟩,
    ⟨horacle, syntacticCircuit_not_extensional horacle⟩⟩

/-- **`G10c` Evasion 2 (`syntactic_property_violates_extensionality`):**
Combines `syntactic_circuit_properties_violate_extensionality` (100% `[propext, Quot.sound]`) with
`BinaryMachine.Program` tableau non-extensionality (`NaturalProofsBarrier.compileTableauWord_non_extensional`). -/
theorem syntactic_property_violates_extensionality :
    (SyntacticTC0Property (fun _ C => C.depth ≤ 3) ∧
      ¬ ExtensionalTC0Property (fun _ C => C.depth ≤ 3)) ∧
    (SyntacticTC0Property (fun n C => C.gates.length ≤ 2 * n + 2) ∧
      ¬ ExtensionalTC0Property (fun n C => C.gates.length ≤ 2 * n + 2)) ∧
    (SyntacticSymPlusProperty (fun _ C => C.deg = 0 ∧ C.weightBound ≤ 1 ∧ C.terms.length = 1) ∧
      ¬ ExtensionalSymPlusProperty (fun _ C => C.deg = 0 ∧ C.weightBound ≤ 1 ∧ C.terms.length = 1)) ∧
    (SyntacticCircuitProperty (fun _ C => C.gates.length ≤ 1) ∧
      ¬ ExtensionalCircuitProperty (fun _ C => C.gates.length ≤ 1)) ∧
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ m : Nat, 1 ≤ m → ∀ T : Nat,
        ∃ w : Word, w.length = m ∧ BinaryMachine.evaluate p₁ w T = some true) ∧
      (∀ (x : Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) :=
  let h := syntactic_circuit_properties_violate_extensionality
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, compileTableauWord_non_extensional⟩

/-! ## Section 5: Combined Depth-3 `TC^0` Barrier & Non-Natural Evasion Bundle -/

/-- **Combined Depth-3 `TC^0` Barrier & Non-Natural Evasions (`g10_chokepoint2b_depth3_tc0_barrier_and_evasion`):**
Unifies `G10a` (keyed depth-3 `TC^0` family beating every bounded-weight depth-2 `TC^0` circuit
exponentially), `G10b` (sharp Razborov–Rudich natural-proofs barrier firing precisely at depth-3
`TC^0`), and `G10c` (two constructive `[propext, Quot.sound]` evasions: canonical anti-large hard
slice `firstHardDepth3TC0Prop` and syntactic non-extensionality across `TC0Circuit`, `SymPlusCircuit`,
`OracleCircuit.Circuit`, and `BinaryMachine.Program`). -/
theorem g10_chokepoint2b_depth3_tc0_barrier_and_evasion :
    -- `G10a`: Concrete keyed depth-3 TC^0 family defeating all bounded-weight depth-2 TC^0 circuits
    ((∀ (n : Nat) (k : Word), (keyedDepth3Circuit (2 * n) k).WellFormed ∧
        (keyedDepth3Circuit (2 * n) k).depth ≤ 3 ∧
        (keyedDepth3Circuit (2 * n) k).gates.length ≤ 2 * (2 * n) + 2 ∧
        (keyedDepth3Circuit (2 * n) k).maxAbsWeight ≤ 1 ∧
        (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
          (keyedDepth3Circuit (2 * n) k).eval (x ++ y) = keyedDepth3TC0Family k (x ++ y))) ∧
      (∀ (n W : Nat) (k : Word) (C : Depth2MAJLTFCircuit (2 * n)),
        (∀ g ∈ C.gates, g.weightSum ≤ W) →
        (∀ x ∈ wordsOfLen n, ∀ y ∈ wordsOfLen n,
          C.eval (x ++ y) = keyedDepth3TC0Family k (x ++ y)) →
        2 ^ n ≤ (C.gates.length + 1) ^ 2 * (2 * W + 1) ^ 2 ∧
          2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
      (InDepth3TC0 (keyedDepth3TC0Family []) ∧
        ¬ InDepth2PolyWeightTC0 (keyedDepth3TC0Family []))) ∧
    -- `G10b`: Depth-3 TC^0 embeds in P/poly and triggers the sharp Razborov–Rudich barrier
    ((∀ L : Word → Bool, InDepth3TC0 L → InPPoly L) ∧
      (∀ A k invDenom, TC0Depth3PRF A k invDenom → ∀ P : TruthTableProperty,
        ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k))) ∧
    -- `G10c`: Two constructive `[propext, Quot.sound]` evasions (anti-large slice + syntactic evasion)
    (((∀ A k : Nat, UsefulAgainstDepth3TC0 (firstHardDepth3TC0Prop subexpDepth3Size) A k) ∧
        (∀ n : Nat, uniformHits (firstHardDepth3TC0Prop subexpDepth3Size) n = 1) ∧
        (∀ invDenom : Nat → Nat, (∃ n : Nat, invDenom n < 2 ^ (2 ^ n)) →
          ¬ LargeDensity (firstHardDepth3TC0Prop subexpDepth3Size) invDenom) ∧
        (∀ d : Nat, ¬ LargeDensity (firstHardDepth3TC0Prop subexpDepth3Size) (fun n => 2 ^ (n ^ d)))) ∧
      (SyntacticTC0Property (fun _ C => C.depth ≤ 3) ∧
        SyntacticSymPlusProperty (fun _ C => C.deg = 0 ∧ C.weightBound ≤ 1 ∧ C.terms.length = 1) ∧
        SyntacticCircuitProperty (fun _ C => C.gates.length ≤ 1) ∧
        (∀ P : Nat → TC0Circuit → Bool, ExtensionalTC0BoolProperty P →
          ∃ Q : TruthTableProperty, ∀ n C, C.WellFormed → C.varCount = n → P n C = Q n (tc0Table n C)))) := by
  refine ⟨⟨fun n k => ⟨keyedDepth3Circuit_wellFormed (2 * n) k,
      keyedDepth3Circuit_depth_le (2 * n) k,
      keyedDepth3Circuit_size_le (2 * n) k,
      keyedDepth3Circuit_maxAbsWeight_le (2 * n) k,
      fun x hx y hy => (keyedDepth3Circuit_spec (2 * n) k).2.2.2.2.2.2 (x ++ y)
        (by rw [List.length_append, (mem_wordsOfLen_iff n x).mp hx, (mem_wordsOfLen_iff n y).mp hy]; omega)⟩,
    fun n W k C hW hev => keyedDepth3Family_beats_depth2_tc0 k n W C hW hev,
    ⟨depth3_tc0_separates_from_depth2_polyweight_tc0.1,
     depth3_tc0_separates_from_depth2_polyweight_tc0.2.2.1⟩⟩,
    ⟨fun L hL => inDepth3TC0_implies_inPPoly hL,
     fun _ _ _ F P => (no_natural_proof_against_depth3_tc0_under_prf F P).1⟩,
    ⟨firstHardDepth3TC0Prop_evades_g10b,
     ⟨syntactic_property_violates_extensionality.1.1,
      syntactic_property_violates_extensionality.2.2.1.1,
      syntactic_property_violates_extensionality.2.2.2.1.1,
      fun P hExt => let ⟨Q, hQ, _⟩ := extensional_tc0_factors_through_truthTable P hExt; ⟨Q, hQ⟩⟩⟩⟩

end PNP.Depth3TC0AndPRFFrontier

