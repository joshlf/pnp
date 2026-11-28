import PNP.UniformOMLattice

/-!
# Uniform Clocked `BinaryMachine` Ultimate Karp–Lipton Collapse, `P/poly` Ceiling, and Constructive Window Dichotomy

This module completes the uniform clocked `BinaryMachine` formalization of the
Hirsch–Volkovich (`ECCC TR26-328`) and Hirsch–Volkovich–Williams (`ECCC TR26-250`)
input-oblivious collapse theorem, completely decoupled from unconstrained advice classes:

1. **Section 4 — Uniform `BinaryMachine` Ultimate Karp–Lipton Collapse to `InBM_OM`:**
   Proves `InPPoly satWord → InBM_ONP satWord`, `InNP ⊆ InBM_ONP`, `InBM_Sigma2P ⊆ InBM_OM`,
   `InBM_Pi2P ⊆ InBM_OM`, and by induction on alternation depth `InBM_PH ⊆ InBM_OM`
   (`uniform_bm_ultimate_karp_lipton_collapse_to_OM`).
2. **Section 5 — Uniform `P/poly` Ceiling, Constructive Finite-Window Dichotomy, and Synthesis:**
   Proves the unconditional `P/poly` ceiling across all six uniform input-oblivious classes
   (`uniform_bm_om_ppoly_ceiling`, including choice-free fixed-width DP majority circuits
   and weight-2/1 Adleman derandomization `InBM_OMA ⊆ InPPoly`), the unified inclusion
   lattice (`uniform_bm_om_inclusion_lattice`), the zero-LEM computable finite-window
   dichotomy (`constructive_uniform_bm_om_window_dichotomy`), and the bundled synthesis
   theorem (`uniform_bm_om_synthesis`).

## Scope

Ordinary `P = NP`, `NP ⊆ P/poly`, and unconditional super-polynomial circuit lower bounds
remain open problems and are not asserted unconditionally.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UniformOMCollapse

open PNP.OracleCircuit
open PNP.FiniteSearch
open PNP.BinaryMachine
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.ConstructiveKarpLipton
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.KannanTheorem
open PNP.SymmetricAlternationKannan

/-! ## Section 4: Uniform `BinaryMachine` Ultimate Karp–Lipton Collapse to `InBM_OM` -/

section UltimateKarpLiptonCollapse

/-! ## Section 4: Uniform `BinaryMachine` Ultimate Karp–Lipton Collapse to `InBM_OM` & `InBM_PH` -/

section UniformCollapse

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FramedCallLayout
open PNP.SATCertificate
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems

/-- Polynomial length bound for `encodeWordList` when all words have length `≤ c * M ^ k`. -/
private theorem encodeWordList_poly_le (ws : List Word) (c M k : Nat) (hM : 1 ≤ M)
    (hlen : ws.length ≤ M) (hB : ∀ w ∈ ws, w.length ≤ c * M ^ k) :
    (encodeWordList ws).length ≤ (2 * c + 3) * M ^ (k + 1) := by
  have he := encodeWordList_length_le (c * M ^ k) ws hB
  have h1 : 1 ≤ M ^ k := Nat.one_le_pow k M hM
  have h2 : M * (2 * (c * M ^ k) + 2) + M ≤ M * ((2 * c + 3) * M ^ k) := by
    rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left M (by rw [Nat.add_mul, Nat.mul_assoc]; omega)
  have h3 : M * ((2 * c + 3) * M ^ k) = (2 * c + 3) * M ^ (k + 1) := by
    rw [Nat.mul_left_comm, Nat.pow_succ, Nat.mul_comm (M ^ k)]
  have h4 := Nat.mul_le_mul_right (2 * (c * M ^ k) + 2) hlen
  omega

set_option maxHeartbeats 2400000 in
/-- **Uniform `BinaryMachine` `SAT ∈ ONP` under `SAT ∈ P/poly` (choice-free)**:
if `SATCertificate.satWord ∈ InPPoly`, then `SATCertificate.satWord ∈ InBM_ONP` via the single
explicit clocked self-reduction verifier `satSelfReduceProg`. -/
theorem satWord_inBM_ONP_of_inPPoly (h_sat : InPPoly SATCertificate.satWord) :
    InBM_ONP SATCertificate.satWord := by
  obtain ⟨c_s, k_s, h_slices⟩ := h_sat
  refine ⟨satSelfReduceProg, 2 * c_s + 3, k_s + 1, 60000000000000 * 5 ^ 5 + 3, 5, fun n => ?_⟩
  obtain ⟨Cs, hCs_len, hCs⟩ := list_exists_of_forall
    (P := fun l (C : OracleCircuit.Circuit) => (OracleCircuit.encode C).length ≤ c_s * (l + 1) ^ k_s ∧
      ComputesSlice C SATCertificate.satWord l)
    n (fun l _ => h_slices l)
  have hlen : (encodePureCircuitList Cs).length ≤ (2 * c_s + 3) * (n + 1) ^ (k_s + 1) := by
    refine encodeWordList_poly_le _ c_s (n + 1) k_s (by omega) (by simp [hCs_len]) fun w hw => ?_
    simp only [List.mem_map] at hw; rcases hw with ⟨C, hC, rfl⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hC
    exact Nat.le_trans (encode_purifyCircuit_length_le _)
      (Nat.le_trans (hCs l (by omega)).1 (Nat.mul_le_mul_left c_s (Nat.pow_le_pow_left (by omega) k_s)))
  refine ⟨encodePureCircuitList Cs, hlen, fun x hx => ?_⟩
  have hsc := satSelfReduceProg_sound_and_complete x
  exact ⟨fun hsat => hsc.2 Cs (fun l hl => by
      have hlt : l < Cs.length := by omega
      exact ⟨Cs[l], List.getElem?_eq_getElem hlt, (hCs l (by omega)).2⟩) hsat,
    fun hunsat w' _ => by
      rw [satSelfReduceProg_spec]
      cases h : satSelfReduceSpecFn (pairPacket x w') with
      | false => rfl
      | true =>
          exfalso
          have htr : BinaryMachine.evaluate satSelfReduceProg (pairPacket x w')
              (bmClock (60000000000000 * 5 ^ 5 + 3) 5 (pairPacket x w')) = some true := by
            rw [satSelfReduceProg_spec, h]
          exact Bool.noConfusion (hunsat.symm.trans (hsc.1 w' htr))⟩

/-- Length invariant for `selfReduceLoopFn`: `(selfReduceLoopFn clist m phi).1.length = m`. -/
private theorem selfReduceLoopFn_length (clist : Word) :
    ∀ (m : Nat) (acc phi : Word),
      ((fun p : Word × Word => selfReduceStepFn clist p.1 p.2)^[m] (acc, phi)).1.length = acc.length + m
  | 0, acc, _ => by simp
  | m + 1, acc, phi => by
      rw [Function.iterate_succ_apply]
      exact (selfReduceLoopFn_length clist m _ _).trans (by simp [selfReduceStepFn]; omega)

/-- Prefix agreement between `m` steps of `selfReduceLoopFn` on `encodePureCircuitList Cs` and the
first `m` bits of `ConstructiveKarpLipton.circuitSelfReduce Cs f` on `f : Formula (m + r)`. -/
private theorem selfReduceLoopFn_take_encodeFormula (Cs : List OracleCircuit.Circuit) :
    ∀ {m r : Nat} (f : FiniteSearch.Formula (m + r)) (acc : Word),
      ((fun p : Word × Word => selfReduceStepFn (encodePureCircuitList Cs) p.1 p.2)^[m]
        (acc, SATCertificate.encodeFormula f)).1 =
        acc ++ (ConstructiveKarpLipton.circuitSelfReduce Cs f).take m
  | 0, _, _, acc => by simp
  | m + 1, r, f, acc => by
      rw [Function.iterate_succ_apply]
      have hcast_enc : ∀ {a b : Nat} (h : a = b) (g : FiniteSearch.Formula a),
          SATCertificate.encodeFormula (h ▸ g) = SATCertificate.encodeFormula g := fun h g => by subst h; rfl
      have hcast_sr : ∀ {a b : Nat} (h : a = b) (g : FiniteSearch.Formula a),
          ConstructiveKarpLipton.circuitSelfReduce Cs (h ▸ g) = ConstructiveKarpLipton.circuitSelfReduce Cs g :=
        fun h g => by subst h; rfl
      have h_eq : m + 1 + r = (m + r) + 1 := by omega
      let f' : FiniteSearch.Formula ((m + r) + 1) := h_eq ▸ f
      have hf'_enc : SATCertificate.encodeFormula f' = SATCertificate.encodeFormula f := hcast_enc h_eq f
      have hf'_sr : ConstructiveKarpLipton.circuitSelfReduce Cs f' = ConstructiveKarpLipton.circuitSelfReduce Cs f :=
        hcast_sr h_eq f
      rw [← hf'_enc, ← hf'_sr]
      set phi0 := SATCertificate.encodeFormula (f'.restrict false)
      have hr0 : restrictWord false (SATCertificate.encodeFormula f') = phi0 := SATUniversalSearch.restrictWord_encodeFormula f' false
      have hq : (match nthWordList phi0.length (encodePureCircuitList Cs) with
          | some c_enc => evalCircuitFn c_enc phi0
          | none => false) = ConstructiveKarpLipton.queryCircuitTable Cs phi0 := by
        simp only [encodePureCircuitList, nthWordList_encodeWordList, List.getElem?_map, ConstructiveKarpLipton.queryCircuitTable]
        cases Cs[phi0.length]? with
        | none => rfl
        | some C => simp only [Option.map_some, evalCircuitFn_encode (purifyCircuit_isPure C), evalPure_purifyCircuit]
      have hbit : (match nthWordList phi0.length (encodePureCircuitList Cs) with
          | some c_enc => !evalCircuitFn c_enc phi0
          | none => true) = !ConstructiveKarpLipton.queryCircuitTable Cs phi0 := by
        rw [← hq]; cases nthWordList phi0.length (encodePureCircuitList Cs) <;> rfl
      have hstep : selfReduceStepFn (encodePureCircuitList Cs) acc (SATCertificate.encodeFormula f') =
          (acc ++ [!ConstructiveKarpLipton.queryCircuitTable Cs phi0],
            SATCertificate.encodeFormula (f'.restrict (!ConstructiveKarpLipton.queryCircuitTable Cs phi0))) := by
        unfold selfReduceStepFn; dsimp only; rw [hr0]
        cases hnth : nthWordList phi0.length (encodePureCircuitList Cs) with
        | none =>
            simp only [hnth] at hbit ⊢; rw [hbit, SATUniversalSearch.restrictWord_encodeFormula]
        | some c_enc =>
            simp only [hnth] at hbit ⊢; rw [hbit, SATUniversalSearch.restrictWord_encodeFormula]
      dsimp only; rw [hstep]
      cases hqt : ConstructiveKarpLipton.queryCircuitTable Cs phi0
      · simp only [Bool.not_false, ConstructiveKarpLipton.circuitSelfReduce]
        change ((fun p : Word × Word => selfReduceStepFn (encodePureCircuitList Cs) p.1 p.2)^[m] (acc ++ [true], SATCertificate.encodeFormula (f'.restrict true))).1 =
          acc ++ (if ConstructiveKarpLipton.queryCircuitTable Cs phi0 then false :: ConstructiveKarpLipton.circuitSelfReduce Cs (f'.restrict false) else true :: ConstructiveKarpLipton.circuitSelfReduce Cs (f'.restrict true)).take (m + 1)
        rw [hqt]; simp only [Bool.false_eq_true, ↓reduceIte, List.take_succ_cons]
        simpa [List.append_assoc] using selfReduceLoopFn_take_encodeFormula Cs (f'.restrict true) (acc ++ [true])
      · simp only [Bool.not_true, ConstructiveKarpLipton.circuitSelfReduce]
        change ((fun p : Word × Word => selfReduceStepFn (encodePureCircuitList Cs) p.1 p.2)^[m] (acc ++ [false], SATCertificate.encodeFormula (f'.restrict false))).1 =
          acc ++ (if ConstructiveKarpLipton.queryCircuitTable Cs phi0 then false :: ConstructiveKarpLipton.circuitSelfReduce Cs (f'.restrict false) else true :: ConstructiveKarpLipton.circuitSelfReduce Cs (f'.restrict true)).take (m + 1)
        rw [hqt]; simp only [↓reduceIte, List.take_succ_cons]
        simpa [List.append_assoc] using selfReduceLoopFn_take_encodeFormula Cs (f'.restrict false) (acc ++ [false])

private theorem foldl_restrictWord_encodeFormula :
    ∀ {k m : Nat} (φ : FiniteSearch.Formula (k + m)) (x : Word) (hx : x.length = k),
      x.foldl (fun u b => restrictWord b u) (encodeFormula φ) = encodeFormula (restrictMany φ x hx)
  | 0, m, φ, [], _ => by
      simp only [List.foldl_nil, restrictMany]
      have : ∀ {a b : Nat} (h : a = b) (f : FiniteSearch.Formula a), encodeFormula (h ▸ f) = encodeFormula f := fun h f => by subst h; rfl
      exact (this (Nat.zero_add m) φ).symm
  | k + 1, m, φ, b :: x, hx => by
      simp only [List.foldl_cons, restrictMany]
      have hcast : encodeFormula ((Nat.succ_add k m) ▸ φ) = encodeFormula φ := by
        have : ∀ {a b : Nat} (h : a = b) (f : FiniteSearch.Formula a), encodeFormula (h ▸ f) = encodeFormula f := fun h f => by subst h; rfl
        exact this _ _
      rw [← hcast, SATUniversalSearch.restrictWord_encodeFormula]
      exact foldl_restrictWord_encodeFormula _ x (Nat.succ.inj hx)

private theorem wireVal_of_lt' {vals : Word} {u : Nat} (hu : u < vals.length) : wireVal vals u = vals[u] := by simp [wireVal, hu]
private theorem wireVal_append_left' {xs ys : Word} {u : Nat} (hu : u < xs.length) : wireVal (xs ++ ys) u = wireVal xs u := by
  simp [wireVal, List.getElem?_append_left hu]
private theorem wireVal_snoc_self' (xs : Word) (b : Bool) : wireVal (xs ++ [b]) xs.length = b := by simp [wireVal]
private theorem eval_wireVar' {N u : Nat} (hu : u < N + 1) (σ : FiniteSearch.Assignment (N + 1)) :
    (wireVar N u).eval σ = σ ⟨u, hu⟩ := by have hm : min u N = u := Nat.min_eq_left (by omega); simp [wireVar, Formula.eval, hm]
private theorem eval_gateRhs' {N : Nat} {vals : Word} {g : BGate} (σ : FiniteSearch.Assignment (N + 1))
    (hbound : vals.length ≤ N) (hg : wfGate vals.length g)
    (hagree : ∀ (i : Nat) (hi : i < vals.length), σ ⟨i, by omega⟩ = wireVal vals i) : (gateRhs N g).eval σ = evalGate vals g := by
  rcases g with ⟨op, u, v⟩
  match op with
  | 0 | 1 => simp [gateRhs, evalGate, Formula.eval]
  | 2 => have hu : u < vals.length := hg; simp [gateRhs, evalGate, Formula.eval, eval_wireVar' (by omega : u < N + 1), hagree u hu]
  | _ + 3 =>
      obtain ⟨hu, hv⟩ : u < vals.length ∧ v < vals.length := hg
      simp [gateRhs, evalGate, Formula.eval, eval_wireVar' (by omega : u < N + 1), eval_wireVar' (by omega : v < N + 1), hagree u hu, hagree v hv]
private def extractWitness' (m : Nat) {K : Nat} (σ : FiniteSearch.Assignment K) : Word :=
  (List.range m).map fun j => if h : j < K then σ ⟨j, h⟩ else false

private theorem compileDAGConstraints_iff' {N m : Nat} {gs : List BGate}
    (σ : FiniteSearch.Assignment (N + 1)) (hwf : wfDAG m gs) (hN : m + gs.length ≤ N) :
    (compileDAGConstraints N m gs).eval σ = true ↔
      ∀ (i : Nat) (hi : i < m + gs.length),
        σ ⟨i, by omega⟩ = wireVal (evalDAG (extractWitness' m σ) gs) i := by
  set w := extractWitness' m σ
  have hw_len : w.length = m := by simp [w, extractWitness']
  induction gs with
  | nil =>
      simp only [compileDAGConstraints, Formula.eval, Bool.not_false, true_iff, List.length_nil, Nat.add_zero]
      intro i hi; have hiN : i ≤ N := by omega
      simp [evalDAG, wireVal_of_lt' (by omega : i < w.length), w, extractWitness', hi, hiN]
  | cons g gs ih =>
      obtain ⟨hwf_gs, hwf_g⟩ := hwf
      simp only [List.length_cons] at hN
      simp only [compileDAGConstraints, Formula.eval, Bool.and_eq_true, ih hwf_gs (by omega), List.length_cons]
      have hlen_vals : (evalDAG w gs).length = m + gs.length := by simp [hw_len]
      have hsnoc : wireVal (evalDAG w gs ++ [evalGate (evalDAG w gs) g]) (m + gs.length) =
          evalGate (evalDAG w gs) g := by rw [← hlen_vals]; exact wireVal_snoc_self' ..
      constructor
      · rintro ⟨hprev, hgate⟩ i hi; simp only [evalDAG]
        by_cases hlt : i < m + gs.length
        · rw [wireVal_append_left' (by omega)]; exact hprev i hlt
        · obtain rfl : i = m + gs.length := by omega
          have hrhs := eval_gateRhs' σ (vals := evalDAG w gs) (by omega)
            (by simpa [hlen_vals] using hwf_g) (fun j hj => hprev j (by omega))
          simp only [gateConstraint, eval_formulaIff, beq_iff_eq,
            eval_wireVar' (by omega : m + gs.length < N + 1), hrhs] at hgate
          exact hgate.trans hsnoc.symm
      · intro hall
        have hprev : ∀ (i : Nat) (hi : i < m + gs.length), σ ⟨i, by omega⟩ = wireVal (evalDAG w gs) i := fun i hi => by
          simpa only [evalDAG, wireVal_append_left' (by omega : i < (evalDAG w gs).length)] using hall i (by omega)
        refine ⟨hprev, ?_⟩
        have hrhs := eval_gateRhs' σ (vals := evalDAG w gs) (by omega)
          (by simpa [hlen_vals] using hwf_g) (fun j hj => hprev j (by omega))
        have hlast := hall (m + gs.length) (by omega); simp only [evalDAG, hsnoc] at hlast
        simp only [gateConstraint, eval_formulaIff, beq_iff_eq,
          eval_wireVar' (by omega : m + gs.length < N + 1), hrhs]; exact hlast

private theorem compileDAG_restrictMany_extract {n m : Nat} {gs : List BGate} {out : Nat}
    (hwf : wfDAG (n + m) gs) (hout : out < (n + m) + gs.length)
    (x : Word) (hx : x.length = n) :
    let φ : FiniteSearch.Formula (n + (m + gs.length + 1)) :=
      (by omega : n + m + gs.length + 1 = n + (m + gs.length + 1)) ▸ compileDAG (n + m) gs out
    (∀ v : Word, v.length = m + gs.length + 1 →
      (restrictMany φ x hx).eval (wordAssignment v) = true →
        wireVal (evalDAG (x ++ v.take m) gs) out = true) ∧
    (∀ u : Word, u.length = m → wireVal (evalDAG (x ++ u) gs) out = true →
      FiniteSearch.sat (restrictMany φ x hx) = true) := by
  intro φ
  have hev_cast : ∀ (v : Word), (restrictMany φ x hx).eval (wordAssignment v) =
      (compileDAG (n + m) gs out).eval (wordAssignment (x ++ v)) := fun v => by
    rw [eval_restrictMany]
    have : ∀ {a b : Nat} (h : a = b) (f : FiniteSearch.Formula a) (w : Word),
        (h ▸ f).eval (wordAssignment w) = f.eval (wordAssignment w) := fun h f w => by subst h; rfl
    exact this _ _ _
  refine ⟨fun v hv ha => ?_, fun u hu hout_true => ?_⟩
  · rw [hev_cast] at ha
    simp only [compileDAG, Formula.eval, Bool.and_eq_true, eval_formulaIff, beq_iff_eq,
      eval_wireVar' (Nat.lt_succ_self ((n + m) + gs.length)),
      eval_wireVar' (by omega : out < (n + m) + gs.length + 1)] at ha
    obtain ⟨⟨hc, hout_eq⟩, htrue⟩ := ha
    have hall := (compileDAGConstraints_iff' (wordAssignment (m := n + m + gs.length + 1) (x ++ v)) hwf (Nat.le_refl _)).mp hc
    have hew : extractWitness' (n + m) (wordAssignment (m := n + m + gs.length + 1) (x ++ v)) = x ++ v.take m := by
      refine List.ext_getElem (by simp [extractWitness', hx, hv]; omega) fun j hj1 hj2 => ?_
      simp only [extractWitness', List.getElem_map, List.getElem_range]
      have hjK : j < n + m + gs.length + 1 := by simp [extractWitness'] at hj1; omega
      simp only [hjK, ↓reduceDIte, wordAssignment, OracleCircuit.lookup]
      have hj_lt : j < (x ++ v).length := by simp [hx, hv]; omega
      rw [List.getElem?_eq_getElem hj_lt, Option.getD_some]
      by_cases hjn : j < n
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega), List.getElem_take]
    rw [← hew, ← hall out hout, ← hout_eq, htrue]
  · rw [FiniteSearch.sat_iff_satisfiable]
    let w := x ++ u
    have hw : w.length = n + m := by simp [w, hx, hu]
    let σ : FiniteSearch.Assignment (n + m + gs.length + 1) := fun i =>
      if i.val < n + m + gs.length then wireVal (evalDAG w gs) i.val else true
    have hσ_sat : (compileDAG (n + m) gs out).eval σ = true := by
      have hw_eq : extractWitness' (n + m) σ = w := by
        refine List.ext_getElem (by simp [extractWitness', hw]) fun j hj1 hj2 => ?_
        have hjN : j < n + m + gs.length := by omega
        have hjK : j < n + m + gs.length + 1 := by omega
        simp only [extractWitness', List.getElem_map, List.getElem_range, hjK, ↓reduceDIte,
          σ, hjN, ↓reduceIte, evalDAG_prefix w gs hj2, wireVal_of_lt' hj2]
      simp only [compileDAG, Formula.eval, Bool.and_eq_true, eval_formulaIff, beq_iff_eq,
        eval_wireVar' (Nat.lt_succ_self (n + m + gs.length)),
        eval_wireVar' (by omega : out < n + m + gs.length + 1)]
      have hc : (compileDAGConstraints (n + m + gs.length) (n + m) gs).eval σ = true := by
        apply (compileDAGConstraints_iff' σ hwf (Nat.le_refl _)).mpr
        intro i hi; simp only [hw_eq, σ, hi, ↓reduceIte]
      exact ⟨⟨hc, by simp [σ, hout, w, hout_true]⟩, by simp [σ]⟩
    let v : Word := List.ofFn fun j : Fin (m + gs.length + 1) => σ ⟨n + j.val, by omega⟩
    have hv_len : v.length = m + gs.length + 1 := by simp [v]
    have hxv : wordAssignment (x ++ v) = σ := by
      funext ⟨j, hj⟩
      simp only [wordAssignment, OracleCircuit.lookup]
      have hj_lt : j < (x ++ v).length := by simp [hx, hv_len]; omega
      rw [List.getElem?_eq_getElem hj_lt, Option.getD_some]
      by_cases hjn : j < n
      · have hjn_x : j < x.length := by omega
        rw [List.getElem_append_left hjn_x]
        have hjw : j < w.length := by omega
        have hjN : j < n + m + gs.length := by omega
        simp only [σ, hjN, ↓reduceIte, evalDAG_prefix w gs hjw, wireVal_of_lt' hjw, w]
        exact (List.getElem_append_left hjn_x).symm
      · rw [List.getElem_append_right (by omega)]
        simp only [v, List.getElem_ofFn]
        congr 1; apply Fin.ext; dsimp only; omega
    exact ⟨wordAssignment v, by rw [hev_cast, hxv]; exact hσ_sat⟩

private theorem compileTableauWord_poly_le (p : BinaryMachine.Program) (cw kw ct kt n : Nat) :
    let A_phi := p.length + cw + ct + 4
    let K_phi := max (max 1 kw) kt
    (compileTableauWord p [] (n + cw * (n + 1) ^ kw) (ct * (n + 1) ^ kt)).length ≤
      (91000000 * A_phi ^ 6) * (n + 1) ^ (6 * K_phi) := by
  intro A_phi K_phi
  have h1 : p.length + ([] : Word).length + (n + cw * (n + 1) ^ kw) + ct * (n + 1) ^ kt + 1 ≤ A_phi * (n + 1) ^ K_phi := by
    have h1p : 1 ≤ (n + 1) ^ K_phi := Nat.one_le_pow _ _ (by omega)
    have hnp : n + 1 ≤ (n + 1) ^ K_phi := self_le_pow (by omega) (by dsimp only [K_phi]; omega)
    have hkwp : (n + 1) ^ kw ≤ (n + 1) ^ K_phi := pow_le_pow_mono (by omega) (by dsimp only [K_phi]; omega)
    have hktp : (n + 1) ^ kt ≤ (n + 1) ^ K_phi := pow_le_pow_mono (by omega) (by dsimp only [K_phi]; omega)
    have hpl := Nat.le_mul_of_pos_right p.length h1p
    have hm_p := Nat.mul_le_mul_left cw hkwp; have hT_p := Nat.mul_le_mul_left ct hktp
    have hA : A_phi * (n + 1) ^ K_phi = p.length * (n + 1) ^ K_phi + cw * (n + 1) ^ K_phi + ct * (n + 1) ^ K_phi + 4 * (n + 1) ^ K_phi := by
      dsimp only [A_phi]; ring
    simp only [List.length_nil]; omega
  have h6 := Nat.pow_le_pow_left h1 6; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K_phi 6] at h6
  exact Nat.le_trans (compileTableauWord_length_le ..) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h6)

/-- **Uniform `BinaryMachine` `NP → ONP` Bridge from Bounded `SAT` Circuit Slices (choice-free)**:
given any clocked `BinaryMachine.Program` NP verifier `p` for `L` and slice circuits for `satWord`
up to the Cook–Levin formula length `M(n)` for every `n`, we construct a single uniform clocked
`BinaryMachine.Program` witnessing `InBM_ONP L`. -/
theorem inNP_implies_inBM_ONP_of_slices {L : Word → Bool}
    (p : BinaryMachine.Program) (cw kw ct kt : Nat)
    (hNP : ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length = cw * (x.length + 1) ^ kw ∧
        BinaryMachine.evaluate p (x ++ u) (ct * (x.length + 1) ^ kt) = some true)
    (c_s k_s : Nat)
    (h_slices : ∀ n : Nat,
      let m := cw * (n + 1) ^ kw
      let T := ct * (n + 1) ^ kt
      let M := (compileTableauWord p [] (n + m) T).length
      ∀ l < M, ∃ C : OracleCircuit.Circuit,
        (OracleCircuit.encode C).length ≤ c_s * (n + 1) ^ k_s ∧
        ComputesSlice C SATCertificate.satWord l) :
    InBM_ONP L := by
  let e := Encodable.encode p
  -- Tape layout inside `pairEvalProg`:
  --   0: pk, 1: x, 2: w, 3: w_copy, 4: phi, 5: clist, 6: x_copy, 7: psi, 8: clist_copy,
  --   9: m_u, 10: u (after selfReduceLoop), 11: psi', 12: x ++ u
  let body : Block 2 :=
    (copyMapFieldBlock 3 2 (fun b => [b])).seq
      ((unpackPairRelocBlock 3).seq2 (passJump (k := 2) 0)
        ((copyMapFieldBlock 6 1 (fun b => [b])).seq
          ((copyMapFieldBlock 7 4 (fun b => [b])).seq
            ((acrossFields1_irred 6 applyRestrictListBlock).seq
              ((copyMapFieldBlock 8 5 (fun b => [b])).seq
                ((pushPolyUnaryBlock cw kw 1 7).seq
                  ((pushConstBlock 10 []).seq
                    ((copyMapFieldBlock 11 7 (fun b => [b])).seq
                      ((satSelfReduceLoopAtBlock 8).seq
                        ((concat2Block 12 1 10).seq
                          ((callProgWithLenBlock e ct kt 1 10 12).seq2
                            (passJump (k := 2) 0) (passJump (k := 2) 1))))))))))))
  let p_onp := pairEvalProg body
  let K_in := max (max (2 * kw + 4) (5 * kw + 6)) ((kw + 1) * (10 * kt + 14) + 2)
  let C_sim := callProgCost e ct kt
  let C_in := (pushPolyUnaryCost cw kw + 40000000000 * (cw + 20) ^ 5 +
    C_sim * (8 * cw + 40) ^ (10 * kt + 14) + 500000 * (8 * cw + 40) ^ 2 + 100000000) * 30 ^ K_in
  let C_onp := (C_in + 30000) * 5 ^ K_in + 3
  have honp_spec : ∀ x w : Word,
      let pkt := pairPacket x w
      BinaryMachine.evaluate p_onp pkt (bmClock C_onp K_in pkt) =
        some (match unpackPairProof w with
          | some (phi, clist) =>
              let m := cw * (x.length + 1) ^ kw
              let T := ct * (x.length + 1) ^ kt
              let psi := x.foldl (fun u b => restrictWord b u) phi
              let u := (selfReduceLoopFn clist m psi).1
              decide (BinaryMachine.evaluate p (x ++ u) T = some true)
          | none => false) := by
    intro x w pkt
    refine pairEvalProg_bmClock body (by simp [body, copyMapFieldBlock_len_pos])
      (fun a b => match unpackPairProof b with
        | some (phi, clist) =>
            let m := cw * (a.length + 1) ^ kw
            let T := ct * (a.length + 1) ^ kt
            let psi := a.foldl (fun u bit => restrictWord bit u) phi
            let u := (selfReduceLoopFn clist m psi).1
            decide (BinaryMachine.evaluate p (a ++ u) T = some true)
        | none => false) C_in K_in (by dsimp only [K_in]; omega) ?_ x w
    intro prog base exits hInst pk a b M h1
    set S := pk.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hSp : ∀ d ≤ K_in, S ^ d ≤ S ^ K_in := fun d hd => pow_le_pow_mono (by omega) hd
    have hS1 : S ≤ S ^ K_in := self_le_pow (by omega) (by dsimp only [K_in]; omega)
    have hS2 : S ^ 2 ≤ S ^ K_in := hSp 2 (by dsimp only [K_in]; omega)
    have hS3 : S ^ 3 ≤ S ^ K_in := hSp 3 (by dsimp only [K_in]; omega)
    have h1K : 1 ≤ S ^ K_in := Nat.one_le_pow K_in _ (by omega)
    have h1_30K : 1 ≤ 30 ^ K_in := Nat.one_le_pow K_in 30 (by omega)
    have hab : a.length + b.length ≤ S := by simp only [h1, pairPacket, pairProof_length, S]; omega
    dsimp only [body] at hInst
    have i1 := hInst.seq_left (Or.inl (by decide))
    obtain ⟨iU, iN0, iR⟩ := hInst.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec [pk, a, b] rfl (by simp) (fun z => [z]) (fun _ => rfl) i1 M
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e1
    rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e1
    have hfc3 : fieldsCost [pk, a, b] ≤ 3 * S := by simp only [fieldsCost, Nat.add_zero]; omega
    have ht1_b : t1 ≤ 1000 * S ^ 2 := by
      have h4 : (fieldsCost [pk, a, b] + 10) ^ 2 ≤ (4 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [Nat.mul_pow] at h4; omega
    have hu := unpackPairRelocBlock_exec [pk, a, b] rfl iU b M1
    have hSu : (fieldsCost [pk, a, b] + b.length + 10) ^ 3 ≤ (5 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [Nat.mul_pow] at hSu
    cases hup : unpackPairProof b with
    | none =>
        rw [hup] at hu; obtain ⟨t2, M2, ht2, e2⟩ := hu
        rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e2
        have h1 : 100000000 ≤ C_in := by
          dsimp only [C_in]; exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ h1_30K)
        have hC_ge := Nat.mul_le_mul_right (S ^ K_in) h1
        simp only [hup, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, [], _, by omega, execComp e1 (execComp e2 (passJump_exec iN0 _))⟩
    | some pc =>
        rcases pc with ⟨phi, clist⟩; rw [hup] at hu
        obtain ⟨hb_eq, t2, M2, ht2, e2⟩ := hu
        have hpc_le : phi.length + clist.length ≤ b.length := by rw [hb_eq]; simp; omega
        rw [exits2_one, entry_of_pos (by simp [Block.seq_len, copyMapFieldBlock_len_pos])] at e2
        have j1 := iR.seq_left (Or.inl (by decide)); have j2 := iR.seq_right.seq_left (Or.inl (by decide))
        have j3 := iR.seq_right.seq_right.seq_left (Or.inl (by decide))
        have j4 := iR.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
        have j5 := iR.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
        have j6 := iR.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
        have j7 := iR.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
        have j8 := iR.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
        have j9 := iR.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
        obtain ⟨iCall, iC0, iC1⟩ := iR.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        set ws6 := [pk, a, b, b, phi, clist]
        have hfc6 : fieldsCost ws6 ≤ 6 * S := by simp only [ws6, fieldsCost, Nat.add_zero]; omega
        obtain ⟨t3, M3, ht3, e3⟩ := copyMapFieldBlock_exec ws6 rfl (by simp [ws6]) (fun z => [z]) (fun _ => rfl) j1 M2
        simp only [ws6, List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e3
        set ws7 := ws6 ++ [a]
        obtain ⟨t4, M4, ht4, e4⟩ := copyMapFieldBlock_exec ws7 (by simp [ws7, ws6]) (by simp [ws7, ws6]) (fun z => [z]) (fun _ => rfl) j2 M3
        have hg4 : ws7[4]'(by simp [ws7, ws6]) = phi := rfl; rw [hg4, flatMap_id_word] at e4
        set psi := a.foldl (fun u bit => restrictWord bit u) phi
        have hpsi_le : psi.length ≤ phi.length + 2 * a.length := SATUniversalSearch.foldl_restrictWord_length_le a phi
        obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields1_irred_exec ws6 j3
          (L := []) (R := encodeFields [a, phi] ++ blanks M4) (P := fun R => ∃ M5, R = encodeFields [a, psi] ++ blanks M5)
          (Bnd := 800 * (a.length + phi.length + 10) ^ 3)
          (fun hi => by obtain ⟨tr, Mr, htr, exr⟩ := SATUniversalSearch.applyRestrictListBlock_exec hi a phi _ M4; exact ⟨tr, _, htr, ⟨Mr, rfl⟩, by rwa [entry_of_pos SATUniversalSearch.applyRestrictListBlock_len_pos]⟩)
        set ws8 := ws6 ++ [a, psi]
        have hfc8 : fieldsCost ws8 ≤ 11 * S := by simp only [ws8, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
        obtain ⟨t6, M6, ht6, e6⟩ := copyMapFieldBlock_exec ws8 (by simp [ws8, ws6]) (by simp [ws8, ws6]) (fun z => [z]) (fun _ => rfl) j4 M5
        have hg5 : ws8[5]'(by simp [ws8, ws6]) = clist := rfl; rw [hg5, flatMap_id_word] at e6
        set m := cw * (a.length + 1) ^ kw; set um := List.replicate m true
        have hm_le : m ≤ cw * S ^ kw := Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) kw)
        have hSkw_le : S ^ kw ≤ S ^ (kw + 1) := pow_le_pow_mono (by omega) (by omega)
        have hS1_kw1 : S ≤ S ^ (kw + 1) := self_le_pow (by omega) (by omega)
        have hm1 : m ≤ cw * S ^ (kw + 1) := Nat.le_trans hm_le (Nat.mul_le_mul_left _ hSkw_le)
        obtain ⟨t7, M7, ht7, e7⟩ := pushPolyUnaryBlock_exec cw kw [pk] [b, b, phi, clist, a, psi, clist] a rfl rfl j5 M6
        obtain ⟨t8, M8, ht8, e8⟩ := pushConstBlock_exec (ws8 ++ [clist, um]) (by simp [ws8, ws6]) [] j6 M7
        set ws11 := ws8 ++ [clist, um, []]
        obtain ⟨t9, M9, ht9, e9⟩ := copyMapFieldBlock_exec ws11 (by simp [ws11, ws8, ws6]) (by simp [ws11, ws8, ws6]) (fun z => [z]) (fun _ => rfl) j7 M8
        have hg7 : ws11[7]'(by simp [ws11, ws8, ws6]) = psi := rfl; rw [hg7, flatMap_id_word] at e9
        set res := selfReduceLoopFn clist m psi
        have hres1_len : res.1.length = m := by simpa [res, selfReduceLoopFn] using selfReduceLoopFn_length clist m [] psi
        have hres2_le : res.2.length ≤ psi.length + 2 * m := by
          have hstep_len : ∀ q : Word × Word, (selfReduceStepFn clist q.1 q.2).2.length ≤ q.2.length + 2 :=
            fun q => SATUniversalSearch.restrictWord_length_le _ q.2
          have hstep : ∀ j, ((fun p : Word × Word => selfReduceStepFn clist p.1 p.2)^[j] ([], psi)).2.length ≤ psi.length + 2 * j := fun j => by
            induction j with
            | zero => simp
            | succ j ih => rw [Function.iterate_succ_apply']; exact Nat.le_trans (hstep_len _) (by omega)
          exact hstep m
        obtain ⟨t10, M10, ht10, e10⟩ := satSelfReduceLoopAtBlock_exec ws8 (by simp [ws8, ws6]) j8 clist m psi M9
        set ws12 := ws8 ++ [clist, um, res.1, res.2]
        obtain ⟨t11, M11, ht11, e11⟩ := concat2Block_exec ws12 (by simp [ws12, ws8, ws6]) (by simp [ws12, ws8, ws6]) (by simp [ws12, ws8, ws6]) j9 M10
        have hg1_12 : ws12[1]'(by simp [ws12, ws8, ws6]) = a := rfl
        have hg10_12 : ws12[10]'(by simp [ws12, ws8, ws6]) = res.1 := rfl
        rw [hg1_12, hg10_12] at e11
        obtain ⟨t12, M12, ht12, e12⟩ := callProgWithLenBlock_exec e ct kt [pk] [b, b, phi, clist, a, psi, clist, um, res.1, res.2] a (a ++ res.1) rfl rfl rfl iCall M11
        rw [BinaryMachine.evalCode_encode] at e12
        rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e3
        rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e4
        rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e5
        rw [exits1_app, entry_seq, entry_of_pos (pushPolyUnaryBlock_len_pos _ _ _ _)] at e6
        rw [exits1_app, entry_seq, entry_of_pos (pushConstBlock_len_pos _ _)] at e7
        rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e8
        rw [exits1_app, entry_seq, entry_of_pos (satSelfReduceLoopAtBlock_len_pos _)] at e9
        rw [exits1_app, entry_seq, entry_of_pos (concat2Block_len_pos _ _ _)] at e10
        rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, callProgWithLenBlock_len_pos])] at e11
        -- Bound every step cleanly in terms of `C_in * S ^ K_in`
        have hfc12_le : fieldsCost ws12 + (a ++ res.1).length + 10 ≤ (8 * cw + 40) * S ^ (kw + 1) := by
          have h1 : (8 * cw + 40) * S ^ (kw + 1) = 8 * (cw * S ^ (kw + 1)) + 40 * S ^ (kw + 1) := by ring
          simp only [ws12, fieldsCost_append, fieldsCost, um, List.length_replicate, List.length_append, hres1_len, Nat.add_zero]; omega
        have ht3456 : t3 + t4 + t5 + t6 ≤ 5000000 * S ^ 3 := by
          have h7 : (fieldsCost ws6 + 10) ^ 2 ≤ (8 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h8 : (fieldsCost ws7 + 10) ^ 2 ≤ (10 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [ws7, fieldsCost_append, fieldsCost, Nat.add_zero]; omega) 2
          have h9 : (a.length + phi.length + 10) ^ 3 ≤ (3 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h10 : (fieldsCost ws8 + 10) ^ 2 ≤ (13 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          rw [Nat.mul_pow] at h7 h8 h9 h10; have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide)
          have hS23 : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide); omega
        have ht7_b : t7 ≤ pushPolyUnaryCost cw kw * 30 ^ K_in * S ^ K_in := by
          have h30 : (fieldsCost ([pk] ++ a :: [b, b, phi, clist, a, psi, clist]) + (a.length + 1) + 10) ^ (2 * kw + 4) ≤ (30 * S) ^ K_in :=
            Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at hfc8 ⊢; omega) _)
              (pow_le_pow_mono (by omega) (by dsimp only [K_in]; omega))
          rw [Nat.mul_pow] at h30; rw [Nat.mul_assoc]; exact Nat.le_trans ht7 (Nat.mul_le_mul_left _ h30)
        have ht8911 : t8 + t9 + t11 ≤ 500000 * (8 * cw + 40) ^ 2 * S ^ K_in := by
          have h1 : (8 * cw + 40) * S ^ (kw + 1) = 8 * (cw * S ^ (kw + 1)) + 40 * S ^ (kw + 1) := by ring
          have hfc11 : fieldsCost ws11 + 10 ≤ (8 * cw + 40) * S ^ (kw + 1) := by
            simp only [ws11, fieldsCost_append, fieldsCost, um, List.length_replicate, List.length_nil, Nat.add_zero]; omega
          have hsq11 : (fieldsCost ws11 + 10) ^ 2 ≤ (8 * cw + 40) ^ 2 * S ^ K_in := by
            have := Nat.pow_le_pow_left hfc11 2; rw [Nat.mul_pow, ← Nat.pow_mul] at this
            exact Nat.le_trans this (Nat.mul_le_mul_left _ (hSp ((kw + 1) * 2) (by dsimp only [K_in]; omega)))
          have hsq12 : (fieldsCost ws12 + 10) ^ 2 ≤ (8 * cw + 40) ^ 2 * S ^ K_in := by
            have := Nat.pow_le_pow_left (by omega : fieldsCost ws12 + 10 ≤ (8 * cw + 40) * S ^ (kw + 1)) 2
            rw [Nat.mul_pow, ← Nat.pow_mul] at this
            exact Nat.le_trans this (Nat.mul_le_mul_left _ (hSp ((kw + 1) * 2) (by dsimp only [K_in]; omega)))
          have hlin8 : t8 ≤ 100 * (8 * cw + 40) ^ 2 * S ^ K_in := by
            have h8s : fieldsCost (ws8 ++ [clist, um]) ≤ (8 * cw + 40) * S ^ (kw + 1) := by
              simp only [fieldsCost_append, fieldsCost, um, List.length_replicate, Nat.add_zero]; omega
            have h1_c : 1 ≤ (8 * cw + 40) ^ 2 := Nat.one_le_pow 2 _ (by omega)
            have h1_cs : 1 ≤ (8 * cw + 40) ^ 2 * S ^ K_in := Nat.mul_pos h1_c h1K
            have h8sq : (8 * cw + 40) * S ^ (kw + 1) ≤ (8 * cw + 40) ^ 2 * S ^ K_in := by
              have ha : S ^ (kw + 1) ≤ S ^ K_in := hSp (kw + 1) (by dsimp only [K_in]; omega)
              have hb : (8 * cw + 40) ≤ (8 * cw + 40) ^ 2 := self_le_pow (by omega) (by decide)
              exact Nat.mul_le_mul hb ha
            have h100 : 100 * (8 * cw + 40) ^ 2 * S ^ K_in = 100 * ((8 * cw + 40) ^ 2 * S ^ K_in) := Nat.mul_assoc ..
            simp only [List.length_nil] at ht8; omega
          have h500 : 500000 * (8 * cw + 40) ^ 2 * S ^ K_in = 500000 * ((8 * cw + 40) ^ 2 * S ^ K_in) := Nat.mul_assoc ..
          have h100' : 100 * (8 * cw + 40) ^ 2 * S ^ K_in = 100 * ((8 * cw + 40) ^ 2 * S ^ K_in) := Nat.mul_assoc ..
          omega
        have ht10_b : t10 ≤ 40000000000 * (cw + 20) ^ 5 * S ^ K_in := by
          have hS_sr : fieldsCost ws8 + clist.length + m + psi.length + 10 ≤ (cw + 20) * S ^ (kw + 1) := by
            have h1 : (cw + 20) * S ^ (kw + 1) = cw * S ^ (kw + 1) + 20 * S ^ (kw + 1) := Nat.add_mul ..
            omega
          have hp := Nat.pow_le_pow_left hS_sr 5; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
          have hle := Nat.le_trans hp (Nat.mul_le_mul_left _ (hSp ((kw + 1) * 5) (by dsimp only [K_in]; omega)))
          rw [Nat.mul_assoc]; exact Nat.le_trans ht10 (Nat.mul_le_mul_left _ hle)
        have ht12_b : t12 ≤ C_sim * (8 * cw + 40) ^ (10 * kt + 14) * S ^ K_in := by
          have hfc_eq : fieldsCost ([pk] ++ a :: [b, b, phi, clist, a, psi, clist, um, res.1, res.2]) = fieldsCost ws12 := by
            simp [ws12, ws8, ws6, fieldsCost_append, fieldsCost]
          rw [hfc_eq] at ht12
          have hp := Nat.pow_le_pow_left hfc12_le (10 * kt + 14)
          rw [Nat.mul_pow, ← Nat.pow_mul] at hp
          have hle := Nat.le_trans hp (Nat.mul_le_mul_left _ (hSp ((kw + 1) * (10 * kt + 14)) (by dsimp only [K_in]; omega)))
          rw [Nat.mul_assoc]; exact Nat.le_trans ht12 (Nat.mul_le_mul_left _ hle)
        have htot : t1 + t2 + (t3 + t4 + t5 + t6) + t7 + (t8 + t9 + t11) + t10 + t12 + 1 ≤ C_in * S ^ K_in := by
          have hC_exp : C_in * S ^ K_in =
              pushPolyUnaryCost cw kw * 30 ^ K_in * S ^ K_in +
              40000000000 * (cw + 20) ^ 5 * 30 ^ K_in * S ^ K_in +
              C_sim * (8 * cw + 40) ^ (10 * kt + 14) * 30 ^ K_in * S ^ K_in +
              500000 * (8 * cw + 40) ^ 2 * 30 ^ K_in * S ^ K_in +
              100000000 * 30 ^ K_in * S ^ K_in := by dsimp only [C_in]; simp only [Nat.add_mul]
          have g2 := Nat.mul_le_mul_right (S ^ K_in) (Nat.le_mul_of_pos_right (40000000000 * (cw + 20) ^ 5) h1_30K)
          have g3 := Nat.mul_le_mul_right (S ^ K_in) (Nat.le_mul_of_pos_right (C_sim * (8 * cw + 40) ^ (10 * kt + 14)) h1_30K)
          have g4 := Nat.mul_le_mul_right (S ^ K_in) (Nat.le_mul_of_pos_right (500000 * (8 * cw + 40) ^ 2) h1_30K)
          have g5 := Nat.mul_le_mul_right (S ^ K_in) (Nat.le_mul_of_pos_right 100000000 h1_30K)
          omega
        have h5a : encodeFields ws6 ++ (encodeFields [a, phi] ++ blanks M4) = encodeFields (ws7 ++ [phi]) ++ blanks M4 := by
          rw [show ([a, phi] : List Word) = [a] ++ [phi] from rfl, ef_app]; simp only [ws7, ef_app, List.append_assoc]
        have h5b : encodeFields ws6 ++ (encodeFields [a, psi] ++ blanks M5) = encodeFields ws8 ++ blanks M5 := by
          dsimp only [ws8]; rw [ef_app]
        rw [h5a, h5b] at e5
        have eA := execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))
        have eB := execComp (by simpa only [ws8, ws6, List.append_assoc, List.cons_append, List.nil_append] using e7)
          (execComp e8 (execComp (by simpa only [ws11, List.append_assoc, List.cons_append, List.nil_append] using e9)
            (execComp (by simpa only [ws11, List.append_assoc, List.cons_append, List.nil_append] using e10)
              (execComp (by simpa only [ws12, List.append_assoc, List.cons_append, List.nil_append] using e11)
                (by simpa only [ws12, ws8, ws6, List.append_assoc, List.cons_append, List.nil_append] using e12)))))
        have eAB := execComp eA eB
        by_cases hd : BinaryMachine.evaluate p (a ++ res.1) (ct * (a.length + 1) ^ kt) = some true
        · have hd' : BinaryMachine.evaluate p (a ++ (selfReduceLoopFn clist m (a.foldl (fun u bit => restrictWord bit u) phi)).1) (ct * (a.length + 1) ^ kt) = some true := hd
          simp only [hd, hd', decide_true, ↓reduceIte, exits2_one] at eAB ⊢
          rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at eAB
          refine ⟨_, [], _, ?_, execComp eAB (passJump_exec iC1 _)⟩; omega
        · have hd' : ¬ BinaryMachine.evaluate p (a ++ (selfReduceLoopFn clist m (a.foldl (fun u bit => restrictWord bit u) phi)).1) (ct * (a.length + 1) ^ kt) = some true := hd
          simp only [decide_eq_false hd, decide_eq_false hd', Bool.false_eq_true, ↓reduceIte, exits2_zero] at eAB ⊢
          rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at eAB
          refine ⟨_, [], _, ?_, execComp eAB (passJump_exec iC0 _)⟩; omega
  -- Construct oblivious witness `w_n := pairPacket phi_n clist_n` for each `n`!
  let A_phi := p.length + cw + ct + 4; let K_phi := max (max 1 kw) kt
  let B_M := 91000000 * A_phi ^ 6; let K_M := 6 * K_phi
  let C_w := 2 * B_M + (2 * c_s + 3) * (B_M + 1) + 4; let K_w := K_M + k_s
  refine ⟨p_onp, C_w, K_w, C_onp, K_in, fun n => ?_⟩
  set m := cw * (n + 1) ^ kw; set T := ct * (n + 1) ^ kt
  set phi_n := compileTableauWord p [] (n + m) T
  have hM_le : phi_n.length ≤ B_M * (n + 1) ^ K_M := compileTableauWord_poly_le p cw kw ct kt n
  obtain ⟨Cs, hCs_len, hCs⟩ := list_exists_of_forall
    (P := fun l (C : OracleCircuit.Circuit) => (OracleCircuit.encode C).length ≤ c_s * (n + 1) ^ k_s ∧
      ComputesSlice C SATCertificate.satWord l)
    phi_n.length (fun l hl => h_slices n l hl)
  set clist_n := encodePureCircuitList Cs
  have hcl_len : clist_n.length ≤ (2 * c_s + 3) * (B_M + 1) * (n + 1) ^ K_w := by
    have hB : ∀ w ∈ Cs.map (fun C => OracleCircuit.encode (purifyCircuit C)), w.length ≤ c_s * (n + 1) ^ k_s := by
      intro w hw; simp only [List.mem_map] at hw; rcases hw with ⟨C, hC, rfl⟩
      obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hC
      exact Nat.le_trans (encode_purifyCircuit_length_le _) (hCs l (by omega)).1
    have he := encodeWordList_length_le (c_s * (n + 1) ^ k_s) (Cs.map (fun C => OracleCircuit.encode (purifyCircuit C))) hB
    simp only [List.length_map, hCs_len] at he
    have h1ks : 1 ≤ (n + 1) ^ k_s := Nat.one_le_pow _ _ (by omega)
    have h1KM : 1 ≤ (n + 1) ^ K_M := Nat.one_le_pow _ _ (by omega)
    have hstep1 : 2 * (c_s * (n + 1) ^ k_s) + 2 ≤ (2 * c_s + 2) * (n + 1) ^ k_s := by rw [Nat.add_mul, Nat.mul_assoc]; omega
    have hstep2 : phi_n.length ≤ (B_M + 1) * (n + 1) ^ K_M := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hmul := Nat.mul_le_mul hstep2 hstep1
    have hprod : (B_M + 1) * (n + 1) ^ K_M * ((2 * c_s + 2) * (n + 1) ^ k_s) =
        (2 * c_s + 2) * (B_M + 1) * (n + 1) ^ K_w := by dsimp only [K_w]; rw [Nat.pow_add]; ring
    rw [hprod] at hmul
    have h1w : 1 ≤ (B_M + 1) * (n + 1) ^ K_w := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by omega))
    have hfin : (2 * c_s + 2) * (B_M + 1) * (n + 1) ^ K_w + 1 ≤ (2 * c_s + 3) * (B_M + 1) * (n + 1) ^ K_w := by
      have : (2 * c_s + 3) * (B_M + 1) * (n + 1) ^ K_w = (2 * c_s + 2) * (B_M + 1) * (n + 1) ^ K_w + (B_M + 1) * (n + 1) ^ K_w := by ring
      omega
    exact Nat.le_trans he (Nat.le_trans (Nat.add_le_add_right hmul 1) hfin)
  have hw_len : (pairPacket phi_n clist_n).length ≤ C_w * (n + 1) ^ K_w := by
    have hM_w : (n + 1) ^ K_M ≤ (n + 1) ^ K_w := pow_le_pow_mono (by omega) (by dsimp only [K_w]; omega)
    have h1w : 1 ≤ (n + 1) ^ K_w := Nat.one_le_pow _ _ (by omega)
    have hCw_exp : C_w * (n + 1) ^ K_w = 2 * (B_M * (n + 1) ^ K_w) + (2 * c_s + 3) * (B_M + 1) * (n + 1) ^ K_w + 4 * (n + 1) ^ K_w := by
      dsimp only [C_w]; ring
    have hM2 : B_M * (n + 1) ^ K_M ≤ B_M * (n + 1) ^ K_w := Nat.mul_le_mul_left _ hM_w
    simp only [pairPacket, pairProof_length]; omega
  refine ⟨pairPacket phi_n clist_n, hw_len, fun x hx => ⟨fun hLx => ?_, fun hLf w' _ => ?_⟩⟩
  · -- Completeness: `L x = true` → `circuitSelfReduce` finds valid `u` → `p (x ++ u)` returns `some true`!
    obtain ⟨u, hu, hev_u⟩ := (hNP x).mp hLx
    rw [hx] at hu hev_u
    set dag := tableauDAG p [] (n + m) T
    obtain ⟨hwf, hout, _, hdag_ev⟩ := tableauDAG_spec p [] (n + m) T
    have hwire : wireVal (evalDAG (x ++ u) dag.1) dag.2 = true :=
      (hdag_ev (x ++ u) (by simp [hx, hu, m])).mpr (by rw [List.nil_append]; exact hev_u)
    let φ : FiniteSearch.Formula (n + (m + dag.1.length + 1)) :=
      (by omega : n + m + dag.1.length + 1 = n + (m + dag.1.length + 1)) ▸ compileDAG (n + m) dag.1 dag.2
    have hφ_enc : encodeFormula φ = phi_n := by
      have : ∀ {a b : Nat} (h : a = b) (f : FiniteSearch.Formula a), encodeFormula (h ▸ f) = encodeFormula f := fun h f => by subst h; rfl
      exact (this _ _).trans (encodeDAGWord_eq (n + m) dag.1 dag.2).symm
    obtain ⟨hextr, hsat_r⟩ := compileDAG_restrictMany_extract hwf hout x hx
    have hsat_ψ : FiniteSearch.sat (restrictMany φ x hx) = true := hsat_r u hu hwire
    have hψ_len : (encodeFormula (restrictMany φ x hx)).length ≤ phi_n.length := by
      rw [← hφ_enc]; exact encodeFormula_restrictMany_length_le φ x hx
    have hsr_sat : (restrictMany φ x hx).eval (wordAssignment (ConstructiveKarpLipton.circuitSelfReduce Cs (restrictMany φ x hx))) = true :=
      ConstructiveKarpLipton.circuitSelfReduce_complete Cs (restrictMany φ x hx) (fun l hl => by
        have hlt : l < Cs.length := by omega
        exact ⟨Cs[l], List.getElem?_eq_getElem hlt, (hCs l (by omega)).2⟩) hsat_ψ
    have hu_sr := hextr (ConstructiveKarpLipton.circuitSelfReduce Cs (restrictMany φ x hx))
      (ConstructiveKarpLipton.circuitSelfReduce_length Cs _) hsr_sat
    have hu_eval : BinaryMachine.evaluate p (x ++ (ConstructiveKarpLipton.circuitSelfReduce Cs (restrictMany φ x hx)).take m) T = some true := by
      have hlen_tk : ((ConstructiveKarpLipton.circuitSelfReduce Cs (restrictMany φ x hx)).take m).length = m := by
        simp [ConstructiveKarpLipton.circuitSelfReduce_length]; omega
      have h0 := (hdag_ev (x ++ (ConstructiveKarpLipton.circuitSelfReduce Cs (restrictMany φ x hx)).take m) (by simp [hx, hlen_tk])).mp hu_sr
      rwa [List.nil_append] at h0
    rw [honp_spec, unpackPairProof_pairProof]; dsimp only
    rw [hx, ← hφ_enc, foldl_restrictWord_encodeFormula φ x hx]
    have hloop_eq : (selfReduceLoopFn clist_n m (encodeFormula (restrictMany φ x hx))).1 =
        (ConstructiveKarpLipton.circuitSelfReduce Cs (restrictMany φ x hx)).take m := by
      have hmr : m + dag.1.length + 1 = m + (dag.1.length + 1) := by omega
      have h := selfReduceLoopFn_take_encodeFormula Cs (m := m) (r := dag.1.length + 1)
        (hmr ▸ restrictMany φ x hx) []
      have hcast_e : ∀ {a b : Nat} (h : a = b) (f : FiniteSearch.Formula a), encodeFormula (h ▸ f) = encodeFormula f := fun h f => by subst h; rfl
      have hcast_s : ∀ {a b : Nat} (h : a = b) (f : FiniteSearch.Formula a),
          ConstructiveKarpLipton.circuitSelfReduce Cs (h ▸ f) = ConstructiveKarpLipton.circuitSelfReduce Cs f := fun h f => by subst h; rfl
      rw [hcast_e hmr, hcast_s hmr, List.nil_append] at h; exact h
    rw [hloop_eq, hu_eval]; rfl
  · -- Soundness: UNCONDITIONAL against EVERY `w'`!
    rw [honp_spec]; dsimp only
    cases unpackPairProof w' with
    | none => rfl
    | some pc =>
        rcases pc with ⟨phi', clist'⟩; dsimp only
        have hu_len : (selfReduceLoopFn clist' (cw * (x.length + 1) ^ kw) (x.foldl (fun u bit => restrictWord bit u) phi')).1.length = cw * (x.length + 1) ^ kw := by
          simpa [selfReduceLoopFn] using selfReduceLoopFn_length clist' (cw * (x.length + 1) ^ kw) [] _
        have hnot : BinaryMachine.evaluate p (x ++ (selfReduceLoopFn clist' (cw * (x.length + 1) ^ kw) (x.foldl (fun u bit => restrictWord bit u) phi')).1)
            (ct * (x.length + 1) ^ kt) ≠ some true := fun htrue => by
          have hLx := (hNP x).mpr ⟨_, hu_len, htrue⟩
          rw [hLf] at hLx; exact Bool.noConfusion hLx
        simp [hnot]

/-- **Uniform `BinaryMachine` `NP ⊆ ONP` under `SAT ∈ P/poly` (choice-free)**:
if `SATCertificate.satWord ∈ InPPoly`, then every `SATCertificate.InNP` language belongs to `InBM_ONP`. -/
theorem inNP_implies_inBM_ONP_of_inPPoly_satWord {L : Word → Bool}
    (hNP : SATCertificate.InNP L) (h_sat : InPPoly SATCertificate.satWord) :
    InBM_ONP L := by
  rcases hNP with ⟨p, cw, kw, ct, kt, hp⟩
  rcases h_sat with ⟨c_s, k_s, h_slices⟩
  let A_phi := p.length + cw + ct + 4; let K_phi := max (max 1 kw) kt
  let B_M := 91000000 * A_phi ^ 6; let K_M := 6 * K_phi
  refine inNP_implies_inBM_ONP_of_slices p cw kw ct kt hp (c_s * (B_M + 1) ^ k_s) (K_M * k_s) (fun n l hl => ?_)
  obtain ⟨C, hC_len, hC_cs⟩ := h_slices l
  refine ⟨C, ?_, hC_cs⟩
  have hM_le : (compileTableauWord p [] (n + cw * (n + 1) ^ kw) (ct * (n + 1) ^ kt)).length ≤ B_M * (n + 1) ^ K_M :=
    compileTableauWord_poly_le p cw kw ct kt n
  have hl1 : l + 1 ≤ (B_M + 1) * (n + 1) ^ K_M := by
    have h1KM : 1 ≤ (n + 1) ^ K_M := Nat.one_le_pow _ _ (by omega); rw [Nat.add_mul, Nat.one_mul]; omega
  have hp := Nat.pow_le_pow_left hl1 k_s; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
  exact Nat.le_trans hC_len (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c_s hp)

/-- Check `w.length = c * (lenSrc.length + 1) ^ k` on `preL ++ [lenSrc] ++ preR ++ [w]`,
preserving all fields and exiting `1` if `=` and `0` otherwise. -/
private def checkExactPolyLenBlock (c k idx_len k_mid k_pre : Nat) : Block 2 :=
  (copyMapFieldBlock (k_pre + 1) k_pre (fun _ => [true])).seq
    ((pushPolyUnaryBlock c k idx_len (k_mid + 1)).seq
      (seq3 (acrossFields3_irred (k_pre + 1) unaryCompareBlock)
        ((wipeFieldsIrred (k_pre + 1) 2).retarget (fun _ => (0 : Fin 2)))
        ((wipeFieldsIrred (k_pre + 1) 2).retarget (fun _ => (1 : Fin 2)))
        ((wipeFieldsIrred (k_pre + 1) 2).retarget (fun _ => (0 : Fin 2)))))

private theorem checkExactPolyLenBlock_len_pos (c k idx_len k_mid k_pre : Nat) :
    0 < (checkExactPolyLenBlock c k idx_len k_mid k_pre).len := by
  simp [checkExactPolyLenBlock, copyMapFieldBlock_len_pos]

private theorem checkExactPolyLenBlock_exec {p : Program} (c k : Nat) (preL preR : List Word)
    (lenSrc w : Word) {idx_len k_mid k_pre : Nat}
    (h1 : preL.length = idx_len) (h2 : preR.length + 1 = k_mid)
    (h3 : preL.length + 1 + preR.length = k_pre)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (checkExactPolyLenBlock c k idx_len k_mid k_pre) p base exits) (M : Nat) :
    let pre := preL ++ [lenSrc] ++ preR
    let S := fieldsCost pre + w.length + 10
    ∃ t M', t ≤ checkPolyLenCost c k * S ^ (2 * k + 4) ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [w]) ++ blanks M)
        t (exits (if w.length = c * (lenSrc.length + 1) ^ k then 1 else 0), [], none,
          encodeFields (pre ++ [w]) ++ blanks M') := by
  subst h1 h2 h3; dsimp only
  set pre := preL ++ [lenSrc] ++ preR; set B := c * (lenSrc.length + 1) ^ k
  set uw := List.replicate w.length true; set uB := List.replicate B true
  set S := fieldsCost pre + w.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_pow : ∀ d ≤ 2 * k + 4, S ^ d ≤ S ^ (2 * k + 4) := fun d hd => pow_le_pow_mono (by omega) hd
  have hprew_len : (pre ++ [w]).length = preL.length + 1 + preR.length + 1 := by simp [pre]; omega
  have hls : lenSrc.length + 1 ≤ S := by simp only [S, pre, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
  have hB_le : B ≤ (c + 1) * S ^ k := Nat.le_trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left hls k)) (Nat.mul_le_mul_right _ (by omega))
  unfold checkExactPolyLenBlock at h
  have i1 := h.seq_left (Or.inl (by decide)); have i2 := h.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨iCmp, iC0, iC1, iC2⟩ := SATUniversalSearch.seq3_parts h.seq_right.seq_right (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec (pre ++ [w]) hprew_len (by omega) (fun _ => [true]) (fun _ => rfl) i1 M
  set pw := pre ++ [w]
  have hgw : pw[preL.length + 1 + preR.length]'(by simp [pw, pre]; omega) = w := by
    have hidx : preL.length + 1 + preR.length = pre.length := by simp [pre]; omega
    simp only [hidx, pw]; exact (List.getElem_append_right (Nat.le_refl _)).trans (by simp)
  rw [hgw, flatMap_const_true_word] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushPolyUnaryBlock_exec c k preL (preR ++ [w, uw]) lenSrc rfl (by simp) i2 M1
  have hpre_wu : preL ++ lenSrc :: (preR ++ [w, uw]) = pre ++ [w, uw] := by simp [pre, List.append_assoc]
  rw [hpre_wu] at e2 ht2
  obtain ⟨t3, R3, ht3, hR3, e3⟩ := acrossFields3_irred_exec_P (pre ++ [w]) (hprew_len.symm ▸ iCmp)
    (L := []) (R := encodeFields [uw, uB] ++ blanks M2) (P := fun R => R = encodeFields [uw, uB] ++ blanks M2)
    (Bnd := 4 * (w.length + B + 2) ^ 2 + 1) (ei := cmpExit w.length B)
    (fun hi => by obtain ⟨tc, htc, exc⟩ := unaryCompareBlock_exec hi w.length B _ (blanks M2); exact ⟨tc, _, htc, rfl, exc⟩)
  rw [hR3] at e3; rw [hprew_len] at e3
  rw [exits1_app, entry_seq, entry_of_pos (pushPolyUnaryBlock_len_pos _ _ _ _)] at e1
  rw [exits1_app, entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e2
  have e13 := execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e1)
    (execComp (by simpa only [ef_app, List.append_assoc, List.cons_append, List.nil_append] using e2) e3)
  have hSk_le : S ^ k ≤ S ^ (2 * k + 4) := hS_pow k (by omega)
  have hS2_le : S ^ 2 ≤ S ^ (2 * k + 4) := hS_pow 2 (by omega)
  have hS1_le : S ≤ S ^ (2 * k + 4) := self_le_pow (by omega) (by omega)
  have hB_sq : (w.length + B + 2) ^ 2 ≤ 4 * (c + 1) ^ 2 * S ^ (2 * k + 4) := by
    have h1 : w.length + B + 2 ≤ 2 * (c + 1) * S ^ (k + 1) := by
      have hw : w.length + 2 ≤ S := by dsimp only [S]; omega
      have hSk1 : S ≤ S ^ (k + 1) := self_le_pow (by omega) (by omega)
      have hSk2 : S ^ k ≤ S ^ (k + 1) := pow_le_pow_mono (by omega) (by omega)
      have hmul := Nat.mul_le_mul_left (c + 1) hSk2
      have h2m : 2 * (c + 1) * S ^ (k + 1) = (c + 1) * S ^ (k + 1) + (c + 1) * S ^ (k + 1) := by ring
      have hc1 : S ^ (k + 1) ≤ (c + 1) * S ^ (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hp := Nat.pow_le_pow_left h1 2
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at hp
    exact Nat.le_trans hp (Nat.mul_le_mul_left _ (hS_pow ((k + 1) * 2) (by omega)))
  have ht2_b : t2 ≤ pushPolyUnaryCost c k * 3 ^ (2 * k + 4) * S ^ (2 * k + 4) := by
    have h3 : (fieldsCost (pre ++ [w, uw]) + (lenSrc.length + 1) + 10) ^ (2 * k + 4) ≤ (3 * S) ^ (2 * k + 4) :=
      Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, uw, List.length_replicate, Nat.add_zero]; dsimp only [S]; omega) _
    rw [Nat.mul_pow] at h3; rw [Nat.mul_assoc]; exact Nat.le_trans ht2 (Nat.mul_le_mul_left _ h3)
  have ht1_b : t1 ≤ 160 * S ^ 2 := by
    dsimp only [pw] at ht1
    have h2 : (fieldsCost (pre ++ [w]) + 10) ^ 2 ≤ (2 * S) ^ 2 :=
      Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) 2
    rw [Nat.mul_pow] at h2; omega
  have ht3_b : t3 ≤ 20 * S + 16 * (c + 1) ^ 2 * S ^ (2 * k + 4) := by
    have h4s : 4 * (4 * (c + 1) ^ 2 * S ^ (2 * k + 4)) = 16 * (c + 1) ^ 2 * S ^ (2 * k + 4) := by ring
    simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at ht3; dsimp only [S] at *; omega
  have hcc : (c + 1) ≤ (c + 1) ^ 2 := self_le_pow (by omega) (by decide)
  have hcs : (c + 1) * S ^ (2 * k + 4) ≤ (c + 1) ^ 2 * S ^ (2 * k + 4) := Nat.mul_le_mul_right _ hcc
  have hfin : ∀ {dst : Fin 2} {bW : Nat} {eW : Fin 2 → Nat},
      Installed ((wipeFieldsIrred (preL.length + 1 + preR.length + 1) 2).retarget (fun _ => dst)) p bW eW →
      ∃ tw Mw, tw ≤ 20 * S + 3 * ((c + 1) * S ^ (2 * k + 4)) ∧
        Executes (step p) (bW, [], none, encodeFields (pre ++ [w]) ++ (encodeFields [uw, uB] ++ blanks M2))
          tw (eW dst, [], none, encodeFields (pre ++ [w]) ++ blanks Mw) := by
    intro dst bW eW hiW
    obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec (pre ++ [w]) [uw, uB] hprew_len rfl hiW.retarget [] M2
    have hB_s : B ≤ (c + 1) * S ^ (2 * k + 4) := Nat.le_trans hB_le (Nat.mul_le_mul_left _ hSk_le)
    simp only [fieldsCost_append, fieldsCost, uw, uB, List.length_replicate, Nat.add_zero] at htw
    exact ⟨tw, Mw, by dsimp only [S] at *; omega, by simpa only [ef_app] using ew⟩
  have hbound : ∀ tw, tw ≤ 20 * S + 3 * ((c + 1) * S ^ (2 * k + 4)) →
      t1 + (t2 + t3) + tw ≤ checkPolyLenCost c k * S ^ (2 * k + 4) := fun tw htw => by
    have h20c : 20 * (c + 1) ^ 2 * S ^ (2 * k + 4) =
        16 * (c + 1) ^ 2 * S ^ (2 * k + 4) + 4 * ((c + 1) ^ 2 * S ^ (2 * k + 4)) := by ring
    dsimp only [checkPolyLenCost]; rw [Nat.add_mul, Nat.add_mul]; omega
  unfold cmpExit at e13
  split_ifs at e13 with hlt heq
  · have hne : ¬ (w.length = B) := by omega
    simp only [exits3_zero, hne, ↓reduceIte] at e13 ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e13
    obtain ⟨tw, Mw, htw, ew⟩ := hfin iC0
    exact ⟨_, Mw, hbound tw htw, execComp e13 ew⟩
  · simp only [exits3_one, heq, ↓reduceIte] at e13 ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e13
    obtain ⟨tw, Mw, htw, ew⟩ := hfin iC1
    exact ⟨_, Mw, hbound tw htw, execComp e13 ew⟩
  · simp only [exits3_two, heq, ↓reduceIte] at e13 ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e13
    obtain ⟨tw, Mw, htw, ew⟩ := hfin iC2
    exact ⟨_, Mw, hbound tw htw, execComp e13 ew⟩

attribute [irreducible] checkExactPolyLenBlock

/-- Monotonicity of `BinaryMachine.evaluate`: once a program halts with `some b` within `t₁` steps,
it produces `some b` for every fuel `t₂ ≥ t₁`. -/
private theorem bm_evaluate_mono (p : BinaryMachine.Program) (xs : Word) {t₁ t₂ : Nat} {b : Bool}
    (hle : t₁ ≤ t₂) (h : BinaryMachine.evaluate p xs t₁ = some b) :
    BinaryMachine.evaluate p xs t₂ = some b := by
  obtain ⟨t, ht, final, he, ho⟩ := (BinaryMachine.evaluate_spec p xs t₁ b).mp h
  exact (BinaryMachine.evaluate_spec p xs t₂ b).mpr ⟨t, Nat.le_trans ht hle, final, he, ho⟩

/-- Packet-separated uniform `Σ₂^p` interface used uniformly for `InBM_Sigma2P`, `InBM_Pi2P`, and
the inductive step of `InBM_PH`. -/
private def InBM_Sigma2Packet (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
          BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) = some true

/-- Helper: `triplePacket x u [] ++ w = triplePacket x u w`. -/
private theorem triplePacket_nil_append (x u w : Word) :
    triplePacket x u [] ++ w = triplePacket x u w := by
  simp [triplePacket, pairPacket, OptimalProofSystems.pairProof, List.append_assoc]

/-- Polynomial clock monotonicity for `z ++ w` when `|w| = cw * (|z| + 1)^k`. -/
private theorem bmClock_append_poly_le (C K cw k : Nat) (z w : Word) (hw : w.length = cw * (z.length + 1) ^ k) :
    bmClock C K (z ++ w) ≤ (C * (cw + 3) ^ K) * (z.length + 1) ^ ((k + 1) * K) := by
  have h1 : (z ++ w).length + 2 ≤ (cw + 3) * (z.length + 1) ^ (k + 1) := by
    have hzk : (z.length + 1) ^ k ≤ (z.length + 1) ^ (k + 1) := pow_le_pow_mono (by omega) (by omega)
    have hz1 : z.length + 1 ≤ (z.length + 1) ^ (k + 1) := self_le_pow (by omega) (by omega)
    have h1k : 1 ≤ (z.length + 1) ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have hcw : cw * (z.length + 1) ^ k ≤ cw * (z.length + 1) ^ (k + 1) := Nat.mul_le_mul_left _ hzk
    have hexp : (cw + 3) * (z.length + 1) ^ (k + 1) = cw * (z.length + 1) ^ (k + 1) + 3 * (z.length + 1) ^ (k + 1) := Nat.add_mul ..
    simp only [List.length_append, hw]; omega
  have hp := Nat.pow_le_pow_left h1 K; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
  have := Nat.mul_le_mul_left C hp; rwa [← Nat.mul_assoc] at this

private theorem pad_poly_le (c k : Nat) (x y u : Word) (hxy : x.length ≤ y.length)
    (hu : u.length ≤ c * (x.length + 1) ^ k) : 2 * u.length + 1 ≤ (2 * c + 2) * (y.length + 1) ^ k := by
  have h1 := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega : x.length + 1 ≤ y.length + 1) k)
  have h2 : 1 ≤ (y.length + 1) ^ k := Nat.one_le_pow _ _ (by omega)
  have h3 : (2 * c + 2) * (y.length + 1) ^ k = 2 * (c * (y.length + 1) ^ k) + 2 * (y.length + 1) ^ k := by ring
  omega

set_option maxHeartbeats 2400000 in
/-- **Core Collapse (`InBM_Sigma2Packet → InBM_OM`, choice-free)**:
if `SATCertificate.satWord ∈ InPPoly`, every packet-separated uniform `Σ₂^p` language belongs to
`InBM_OM` via two applications of `inNP_implies_inBM_ONP_of_inPPoly_satWord` (Stage 1 refuter
`L_ref` and Stage 2 generator `L_gen`). -/
private theorem inBM_Sigma2Packet_implies_inBM_OM_of_inPPoly_satWord {L : Word → Bool}
    (hS2 : InBM_Sigma2Packet L) (h_sat : InPPoly SATCertificate.satWord) :
    InBM_OM L := by
  rcases hS2 with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  -- Stage 1: Refuter program `p_ref` on `z ++ w_pad` (when `z = triplePacket x u []`, `z ++ w_pad = triplePacket x u w_pad`).
  -- Unpack `(x, u, w_pad)`, unpack `w_pad = (v, _)`, check `|v| ≤ c₂ * (|x| + 1)^k₂`, call `p (triplePacket x u v)` and negate!
  let body_ref : Block 2 :=
    (unpackPairRelocBlock 0).seq2 (passJump (k := 2) 0)
      ((copyMapFieldBlock 3 2 (fun z => [z])).seq
        ((unpackPairRelocBlock 3).seq2 (passJump (k := 2) 0)
          ((copyMapFieldBlock 6 5 (fun z => [z])).seq
            ((unpackPairRelocBlock 6).seq2 (passJump (k := 2) 0)
              ((copyMapFieldBlock 9 7 (fun z => [z])).seq
                ((checkPolyLenBlock c₂ k₂ 1 8 9).seq2 (passJump (k := 2) 0)
                  ((packTripleCallBlock p ct kt false 10 1 4 7).seq2
                    (passJump (k := 2) 1) (passJump (k := 2) 0))))))))
  let p_ref := blockToProg body_ref false
  let K_r := max (max 3 (2 * k₂ + 4)) (10 * kt + 14)
  let C_r_in := checkPolyLenCost c₂ k₂ * 20 ^ K_r + packTripleCallCost p ct kt * 20 ^ K_r + 100000000
  let C_r := C_r_in * 5 ^ K_r + 3
  have href_fn : ∀ xs : Word,
      BinaryMachine.evaluate p_ref xs (bmClock C_r K_r xs) =
        some (match unpackPairProof xs with
          | some (x, uw) =>
              match unpackPairProof uw with
              | some (u, w_pad) =>
                  match unpackPairProof w_pad with
                  | some (v, _) =>
                      if v.length ≤ c₂ * (x.length + 1) ^ k₂ then
                        !decide (BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) = some true)
                      else false
                  | none => false
              | none => false
          | none => false) := by
    intro xs
    refine blockToProg_bmClock body_ref (by simp [body_ref, unpackPairRelocBlock_len_pos])
      (fun w => match unpackPairProof w with
        | some (x, uw) => match unpackPairProof uw with
            | some (u, w_pad) => match unpackPairProof w_pad with
                | some (v, _) => if v.length ≤ c₂ * (x.length + 1) ^ k₂ then
                    !decide (BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) = some true)
                  else false
                | none => false
            | none => false
        | none => false) C_r_in K_r ?_ xs
    intro prog base exits hInst w _
    set S := w.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hSp : ∀ d ≤ K_r, S ^ d ≤ S ^ K_r := fun d hd => pow_le_pow_mono (by omega) hd
    have hS2 : S ^ 2 ≤ S ^ K_r := hSp 2 (by dsimp only [K_r]; omega)
    have hS3 : S ^ 3 ≤ S ^ K_r := hSp 3 (by dsimp only [K_r]; omega)
    have h1K : 1 ≤ S ^ K_r := Nat.one_le_pow K_r _ (by omega)
    dsimp only [body_ref] at hInst
    obtain ⟨iU1, iN0, iR1⟩ := hInst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    have hu1 := unpackPairRelocBlock_exec [] rfl iU1 w 0
    cases hup1 : unpackPairProof w with
    | none =>
        rw [hup1] at hu1; obtain ⟨t1, M1, ht1, e1⟩ := hu1
        rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e1
        simp only [fieldsCost, Nat.zero_add] at ht1; change t1 ≤ 20000 * S ^ 3 at ht1
        simp only [hup1, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, [], _, ?_, execComp e1 (passJump_exec iN0 _)⟩
        dsimp only [C_r_in]; rw [Nat.add_mul, Nat.add_mul]; omega
    | some xuw =>
        rcases xuw with ⟨x, uw⟩; rw [hup1] at hu1; obtain ⟨hw_eq, t1, M1, ht1, e1⟩ := hu1
        have hlen1 : x.length + uw.length ≤ w.length := by rw [hw_eq, pairProof_length]; omega
        rw [exits2_one, entry_of_pos (by simp [Block.seq_len, copyMapFieldBlock_len_pos])] at e1
        have iC1 := iR1.seq_left (Or.inl (by decide))
        obtain ⟨iU2, iN1, iR2⟩ := iR1.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        obtain ⟨t2, M2, ht2, e2⟩ := copyMapFieldBlock_exec [w, x, uw] rfl (by simp) (fun z => [z]) (fun _ => rfl) iC1 M1
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e2
        rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e2
        have hu2 := unpackPairRelocBlock_exec [w, x, uw] rfl iU2 uw M2
        have hfc3 : fieldsCost [w, x, uw] ≤ 3 * S := by simp only [fieldsCost, Nat.add_zero]; omega
        have hSu2 : (fieldsCost [w, x, uw] + uw.length + 10) ^ 3 ≤ (5 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have hSc2 : (fieldsCost [w, x, uw] + 10) ^ 2 ≤ (4 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        rw [Nat.mul_pow] at hSu2 hSc2
        have e12 := execComp (by simpa only [List.nil_append, List.cons_append] using e1) e2
        cases hup2 : unpackPairProof uw with
        | none =>
            rw [hup2] at hu2; obtain ⟨t3, M3, ht3, e3⟩ := hu2
            rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e3
            simp only [fieldsCost, Nat.zero_add] at ht1; change t1 ≤ 20000 * S ^ 3 at ht1
            simp only [hup1, hup2, Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, [], _, ?_, execComp e12 (execComp e3 (passJump_exec iN1 _))⟩
            dsimp only [C_r_in]; rw [Nat.add_mul, Nat.add_mul]; omega
        | some uwp =>
            rcases uwp with ⟨u, w_pad⟩; rw [hup2] at hu2; obtain ⟨huw_eq, t3, M3, ht3, e3⟩ := hu2
            have hlen2 : u.length + w_pad.length ≤ uw.length := by rw [huw_eq, pairProof_length]; omega
            rw [exits2_one, entry_of_pos (by simp [Block.seq_len, copyMapFieldBlock_len_pos])] at e3
            have iC2 := iR2.seq_left (Or.inl (by decide))
            obtain ⟨iU3, iN2, iR3⟩ := iR2.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
            set ws6 := [w, x, uw, uw, u, w_pad]
            have hfc6 : fieldsCost ws6 ≤ 6 * S := by simp only [ws6, fieldsCost, Nat.add_zero]; omega
            obtain ⟨t4, M4, ht4, e4⟩ := copyMapFieldBlock_exec ws6 rfl (by simp [ws6]) (fun z => [z]) (fun _ => rfl) iC2 M3
            simp only [ws6, List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e4
            rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e4
            have hu3 := unpackPairRelocBlock_exec ws6 rfl iU3 w_pad M4
            have hSu3 : (fieldsCost ws6 + w_pad.length + 10) ^ 3 ≤ (8 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            have hSc4 : (fieldsCost ws6 + 10) ^ 2 ≤ (7 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            rw [Nat.mul_pow] at hSu3 hSc4
            have e14 := execComp e12 (execComp (by simpa only [ws6, List.append_assoc, List.cons_append, List.nil_append] using e3) e4)
            cases hup3 : unpackPairProof w_pad with
            | none =>
                rw [hup3] at hu3; obtain ⟨t5, M5, ht5, e5⟩ := hu3
                rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e5
                simp only [fieldsCost, Nat.zero_add] at ht1; change t1 ≤ 20000 * S ^ 3 at ht1
                simp only [hup1, hup2, hup3, Bool.false_eq_true, ↓reduceIte]
                refine ⟨_, [], _, ?_, execComp e14 (execComp e5 (passJump_exec iN2 _))⟩
                dsimp only [C_r_in]; rw [Nat.add_mul, Nat.add_mul]; omega
            | some vr =>
                rcases vr with ⟨v, r⟩; rw [hup3] at hu3; obtain ⟨hwp_eq, t5, M5, ht5, e5⟩ := hu3
                simp only [hup1, hup2, hup3]
                have hlen3 : v.length + r.length ≤ w_pad.length := by rw [hwp_eq, pairProof_length]; omega
                rw [exits2_one, entry_of_pos (by simp [Block.seq_len, copyMapFieldBlock_len_pos])] at e5
                have iC3 := iR3.seq_left (Or.inl (by decide))
                obtain ⟨iChk, iN3, iCall⟩ := iR3.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
                set ws9 := ws6 ++ [w_pad, v, r]
                have hfc9 : fieldsCost ws9 ≤ 10 * S := by simp only [ws9, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
                obtain ⟨t6, M6, ht6, e6⟩ := copyMapFieldBlock_exec ws9 (by simp [ws9, ws6]) (by simp [ws9, ws6]) (fun z => [z]) (fun _ => rfl) iC3 M5
                have hg7 : ws9[7]'(by simp [ws9, ws6]) = v := rfl
                rw [hg7, flatMap_id_word, exits1_app, entry_of_pos (by simp [Block.seq2_len, checkPolyLenBlock_len_pos])] at e6
                have hSc6 : (fieldsCost ws9 + 10) ^ 2 ≤ (11 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                rw [Nat.mul_pow] at hSc6
                obtain ⟨t7, M7, ht7, e7⟩ := checkPolyLenBlock_exec c₂ k₂ [w] [uw, uw, u, w_pad, w_pad, v, r] x v rfl rfl rfl iChk M6
                have ht7_b : t7 ≤ checkPolyLenCost c₂ k₂ * 20 ^ K_r * S ^ K_r := by
                  have h20 : (fieldsCost ([w] ++ [x] ++ [uw, uw, u, w_pad, w_pad, v, r]) + v.length + 10) ^ (2 * k₂ + 4) ≤ (20 * S) ^ K_r :=
                    Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at hfc9 ⊢; omega) _)
                      (pow_le_pow_mono (by omega) (by dsimp only [K_r]; omega))
                  rw [Nat.mul_pow] at h20; rw [Nat.mul_assoc]; exact Nat.le_trans ht7 (Nat.mul_le_mul_left _ h20)
                have e17 := execComp e14 (execComp (by simpa only [ws9, List.append_assoc] using e5) (execComp e6 (by simpa only [ws9, ws6, List.append_assoc, List.cons_append, List.nil_append] using e7)))
                by_cases hvle : v.length ≤ c₂ * (x.length + 1) ^ k₂
                · simp only [hvle, ↓reduceIte, exits2_one] at e17 ⊢
                  rw [entry_of_pos (by simp [Block.seq2_len, packTripleCallBlock_len_pos])] at e17
                  obtain ⟨iTr, iNeg0, iNeg1⟩ := iCall.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
                  set ws10 := ws9 ++ [v]
                  obtain ⟨t8, M8, ht8, e8⟩ := packTripleCallBlock_exec p ct kt false ws10 (by simp [ws10, ws9, ws6]) (by simp [ws10, ws9, ws6]) (by simp [ws10, ws9, ws6]) (by simp [ws10, ws9, ws6]) iTr M7
                  have hg1_10 : ws10[1]'(by simp [ws10, ws9, ws6]) = x := rfl
                  have hg4_10 : ws10[4]'(by simp [ws10, ws9, ws6]) = u := rfl
                  have hg7_10 : ws10[7]'(by simp [ws10, ws9, ws6]) = v := rfl
                  rw [hg1_10, hg4_10, hg7_10] at e8; simp only [Bool.false_eq_true, ↓reduceIte] at e8
                  have ht8_b : t8 ≤ packTripleCallCost p ct kt * 20 ^ K_r * S ^ K_r := by
                    have h20 : (fieldsCost ws10 + 10) ^ (10 * kt + 14) ≤ (20 * S) ^ K_r :=
                      Nat.le_trans (Nat.pow_le_pow_left (by simp only [ws10, fieldsCost_append, fieldsCost, Nat.add_zero]; omega) _)
                        (pow_le_pow_mono (by omega) (by dsimp only [K_r]; omega))
                    rw [Nat.mul_pow] at h20; rw [Nat.mul_assoc]; exact Nat.le_trans ht8 (Nat.mul_le_mul_left _ h20)
                  have e_pre := execComp e17 (by simpa only [ws10, ws9, ws6, List.append_assoc, List.cons_append, List.nil_append] using e8)
                  simp only [fieldsCost, Nat.zero_add] at ht1; change t1 ≤ 20000 * S ^ 3 at ht1
                  by_cases hev : BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) = some true
                  · simp only [hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, exits2_one] at e_pre ⊢
                    rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e_pre
                    refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iNeg1 _)⟩
                    dsimp only [C_r_in]; rw [Nat.add_mul, Nat.add_mul]; omega
                  · simp only [hev, ↓reduceIte, exits2_zero] at e_pre
                    simp only [decide_eq_false hev, Bool.not_false, ↓reduceIte]
                    rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e_pre
                    refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iNeg0 _)⟩
                    dsimp only [C_r_in]; rw [Nat.add_mul, Nat.add_mul]; omega
                · simp only [hvle, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e17 ⊢
                  rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e17
                  simp only [fieldsCost, Nat.zero_add] at ht1; change t1 ≤ 20000 * S ^ 3 at ht1
                  refine ⟨_, [], _, ?_, execComp e17 (passJump_exec iN3 _)⟩
                  dsimp only [C_r_in]; rw [Nat.add_mul, Nat.add_mul]; omega
  -- Define NP refuter language `L_ref` with witness length `cw_r * (|z| + 1)^k₂` and time `ct_r * (|z| + 1)^kt_r`!
  let cw_r := 2 * c₂ + 2
  let ct_r := C_r * (cw_r + 3) ^ K_r
  let kt_r := (k₂ + 1) * K_r
  let L_ref : Word → Bool := fun z =>
    (wordsOfLen (cw_r * (z.length + 1) ^ k₂)).any fun w =>
      decide (BinaryMachine.evaluate p_ref (z ++ w) (ct_r * (z.length + 1) ^ kt_r) = some true)
  have hLref_NP : SATCertificate.InNP L_ref := by
    refine ⟨p_ref, cw_r, k₂, ct_r, kt_r, fun z => ?_⟩
    simp only [L_ref, List.any_eq_true, mem_wordsOfLen_iff, decide_eq_true_eq]
  have hLref_spec : ∀ x u : Word,
      L_ref (triplePacket x u []) = true ↔
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
          BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) ≠ some true := by
    intro x u
    set z := triplePacket x u []
    have hclk_r : ∀ w : Word, w.length = cw_r * (z.length + 1) ^ k₂ →
        bmClock C_r K_r (z ++ w) ≤ ct_r * (z.length + 1) ^ kt_r :=
      bmClock_append_poly_le C_r K_r cw_r k₂ z
    simp only [L_ref, List.any_eq_true, mem_wordsOfLen_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hev⟩
      have hev' := bm_evaluate_mono p_ref (z ++ w) (hclk_r w hw) (href_fn (z ++ w))
      rw [hev'] at hev
      rw [triplePacket_nil_append] at hev
      simp only [triplePacket, unpackPairProof_pairProof, Option.some.injEq] at hev
      cases hup : unpackPairProof w with
      | none => simp [hup] at hev
      | some vr =>
          rcases vr with ⟨v, r⟩; rw [hup] at hev; dsimp only at hev
          by_cases hvle : v.length ≤ c₂ * (x.length + 1) ^ k₂
          · simp only [hvle, ↓reduceIte, Bool.not_eq_true'] at hev
            exact ⟨v, hvle, by simpa only [triplePacket] using decide_eq_false_iff_not.mp hev⟩
          · simp [hvle] at hev
    · rintro ⟨v, hvle, hne⟩
      have h2v : 2 * v.length + 1 ≤ cw_r * (z.length + 1) ^ k₂ :=
        pad_poly_le c₂ k₂ x z v (by simp only [z, triplePacket_length]; omega) hvle
      let pad := List.replicate (cw_r * (z.length + 1) ^ k₂ - (2 * v.length + 1)) false
      let w := pairPacket v pad
      have hw : w.length = cw_r * (z.length + 1) ^ k₂ := by
        simp only [w, pad, pairPacket, pairProof_length, List.length_replicate]; omega
      refine ⟨w, hw, ?_⟩
      have hev' := bm_evaluate_mono p_ref (z ++ w) (hclk_r w hw) (href_fn (z ++ w))
      rw [hev', triplePacket_nil_append]
      simp only [triplePacket] at hne; simp [triplePacket, w, hvle, hne]
  -- Apply `inNP_implies_inBM_ONP_of_inPPoly_satWord` to `L_ref`!
  obtain ⟨p_V, cw_V, kw_V, ct_V, kt_V, hV⟩ := inNP_implies_inBM_ONP_of_inPPoly_satWord hLref_NP h_sat
  -- Stage 2: Generator program `p_gen` on `y ++ w_pad` (when `y = triplePacket x W_V []`, `y ++ w_pad = triplePacket x W_V w_pad`).
  -- Unpack `(x, W_V, w_pad)`, unpack `w_pad = (u, _)`, check `|u| ≤ c₁ * (|x| + 1)^k₁`,
  -- build `z = triplePacket x u []`, look up `w_V := nthWordList z.length W_V`:
  -- if `none` or `|w_V| > cw_V * (|z| + 1)^kw_V` -> ACCEPT (`true`), else call `p_V (pairPacket z w_V)` and NEGATE!
  -- Tape layout inside `blockToProg`:
  --   0: w, 1: x, 2: W_V_wpad, 3: W_V_wpad_c, 4: W_V, 5: w_pad, 6: w_pad_c, 7: u, 8: r,
  --   9: u_c (for checkPolyLen), 10: [] (nil), 11: pairPacket u [], 12: z = triplePacket x u [],
  --   13: W_V_c, 14: 1^{|z|}, 15: w_V (from nthWordListAtBlock 13)!
  let body_gen : Block 2 :=
    (unpackPairRelocBlock 0).seq2 (passJump (k := 2) 0)
      ((copyMapFieldBlock 3 2 (fun b => [b])).seq
        ((unpackPairRelocBlock 3).seq2 (passJump (k := 2) 0)
          ((copyMapFieldBlock 6 5 (fun b => [b])).seq
            ((unpackPairRelocBlock 6).seq2 (passJump (k := 2) 0)
              ((copyMapFieldBlock 9 7 (fun b => [b])).seq
                ((checkPolyLenBlock c₁ k₁ 1 8 9).seq2 (passJump (k := 2) 0)
                  ((pushConstBlock 10 []).seq
                    ((buildPairFieldBlock 11 7 10).seq
                      ((buildPairFieldBlock 12 1 11).seq
                        ((copyMapFieldBlock 13 4 (fun b => [b])).seq
                          ((copyMapFieldBlock 14 12 (fun _ => [true])).seq
                            ((nthWordListAtBlock 13).seq2 (passJump (k := 2) 1)
                              ((checkPolyLenBlock cw_V kw_V 12 3 15).seq2 (passJump (k := 2) 1)
                                ((packPairCallBlock p_V ct_V kt_V 16 12 15).seq2
                                  (passJump (k := 2) 1) (passJump (k := 2) 0)))))))))))))))
  let p_gen := blockToProg body_gen false
  let K_g := max (max (max 4 (2 * k₁ + 4)) (2 * kw_V + 4)) (10 * kt_V + 14)
  let C_g_in := checkPolyLenCost c₁ k₁ * 40 ^ K_g + checkPolyLenCost cw_V kw_V * 40 ^ K_g +
    packPairCallCost p_V ct_V kt_V * 40 ^ K_g + 2000000000000
  let C_g := C_g_in * 5 ^ K_g + 3
  have hgen_fn : ∀ xs : Word,
      BinaryMachine.evaluate p_gen xs (bmClock C_g K_g xs) =
        some (match unpackPairProof xs with
          | some (x, Ww) =>
              match unpackPairProof Ww with
              | some (W_V, w_pad) =>
                  match unpackPairProof w_pad with
                  | some (u, _) =>
                      if u.length ≤ c₁ * (x.length + 1) ^ k₁ then
                        let z := triplePacket x u []
                        match nthWordList z.length W_V with
                        | some w_V =>
                            if w_V.length ≤ cw_V * (z.length + 1) ^ kw_V then
                              !decide (BinaryMachine.evaluate p_V (pairPacket z w_V) (bmClock ct_V kt_V (pairPacket z w_V)) = some true)
                            else true
                        | none => true
                      else false
                  | none => false
              | none => false
          | none => false) := by
    intro xs
    refine blockToProg_bmClock body_gen (by simp [body_gen, unpackPairRelocBlock_len_pos])
      (fun w => match unpackPairProof w with
        | some (x, Ww) => match unpackPairProof Ww with
            | some (W_V, w_pad) => match unpackPairProof w_pad with
                | some (u, _) => if u.length ≤ c₁ * (x.length + 1) ^ k₁ then
                    let z := triplePacket x u []
                    match nthWordList z.length W_V with
                    | some w_V => if w_V.length ≤ cw_V * (z.length + 1) ^ kw_V then
                        !decide (BinaryMachine.evaluate p_V (pairPacket z w_V) (bmClock ct_V kt_V (pairPacket z w_V)) = some true)
                      else true
                    | none => true
                  else false
                | none => false
            | none => false
        | none => false) C_g_in K_g ?_ xs
    intro prog base exits hInst w _
    set S := w.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hSp : ∀ d ≤ K_g, S ^ d ≤ S ^ K_g := fun d hd => pow_le_pow_mono (by omega) hd
    have hS1 : S ≤ S ^ K_g := self_le_pow (by omega) (by dsimp only [K_g]; omega)
    have hS2 : S ^ 2 ≤ S ^ K_g := hSp 2 (by dsimp only [K_g]; omega)
    have hS3 : S ^ 3 ≤ S ^ K_g := hSp 3 (by dsimp only [K_g]; omega)
    have hS4 : S ^ 4 ≤ S ^ K_g := hSp 4 (by dsimp only [K_g]; omega)
    have h1K : 1 ≤ S ^ K_g := Nat.one_le_pow K_g _ (by omega)
    dsimp only [body_gen] at hInst
    obtain ⟨iU1, iN0, iR1⟩ := hInst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    have hu1 := unpackPairRelocBlock_exec [] rfl iU1 w 0
    cases hup1 : unpackPairProof w with
    | none =>
        rw [hup1] at hu1; obtain ⟨t1, M1, ht1, e1⟩ := hu1
        rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e1
        simp only [fieldsCost, Nat.zero_add] at ht1; change t1 ≤ 20000 * S ^ 3 at ht1
        simp only [hup1, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, [], _, ?_, execComp e1 (passJump_exec iN0 _)⟩
        dsimp only [C_g_in]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
    | some xWw =>
        rcases xWw with ⟨x, Ww⟩; rw [hup1] at hu1; obtain ⟨hw_eq, t1, M1, ht1, e1⟩ := hu1
        have hlen1 : x.length + Ww.length ≤ w.length := by rw [hw_eq, pairProof_length]; omega
        rw [exits2_one, entry_of_pos (by simp [Block.seq_len, copyMapFieldBlock_len_pos])] at e1
        have iC1 := iR1.seq_left (Or.inl (by decide))
        obtain ⟨iU2, iN1, iR2⟩ := iR1.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        obtain ⟨t2, M2, ht2, e2⟩ := copyMapFieldBlock_exec [w, x, Ww] rfl (by simp) (fun b => [b]) (fun _ => rfl) iC1 M1
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e2
        rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e2
        have hu2 := unpackPairRelocBlock_exec [w, x, Ww] rfl iU2 Ww M2
        have hfc3 : fieldsCost [w, x, Ww] ≤ 3 * S := by simp only [fieldsCost, Nat.add_zero]; omega
        have hSu2 : (fieldsCost [w, x, Ww] + Ww.length + 10) ^ 3 ≤ (5 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        have hSc2 : (fieldsCost [w, x, Ww] + 10) ^ 2 ≤ (4 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        rw [Nat.mul_pow] at hSu2 hSc2
        have e12 := execComp (by simpa only [List.nil_append, List.cons_append] using e1) e2
        cases hup2 : unpackPairProof Ww with
        | none =>
            rw [hup2] at hu2; obtain ⟨t3, M3, ht3, e3⟩ := hu2
            rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e3
            simp only [fieldsCost, Nat.zero_add] at ht1; change t1 ≤ 20000 * S ^ 3 at ht1
            simp only [hup1, hup2, Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, [], _, ?_, execComp e12 (execComp e3 (passJump_exec iN1 _))⟩
            dsimp only [C_g_in]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
        | some Wwp =>
            rcases Wwp with ⟨W_V, w_pad⟩; rw [hup2] at hu2; obtain ⟨hWw_eq, t3, M3, ht3, e3⟩ := hu2
            have hlen2 : W_V.length + w_pad.length ≤ Ww.length := by rw [hWw_eq, pairProof_length]; omega
            rw [exits2_one, entry_of_pos (by simp [Block.seq_len, copyMapFieldBlock_len_pos])] at e3
            have iC2 := iR2.seq_left (Or.inl (by decide))
            obtain ⟨iU3, iN2, iR3⟩ := iR2.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
            set ws6 := [w, x, Ww, Ww, W_V, w_pad]
            have hfc6 : fieldsCost ws6 ≤ 6 * S := by simp only [ws6, fieldsCost, Nat.add_zero]; omega
            obtain ⟨t4, M4, ht4, e4⟩ := copyMapFieldBlock_exec ws6 rfl (by simp [ws6]) (fun b => [b]) (fun _ => rfl) iC2 M3
            simp only [ws6, List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e4
            rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e4
            have hu3 := unpackPairRelocBlock_exec ws6 rfl iU3 w_pad M4
            have hSu3 : (fieldsCost ws6 + w_pad.length + 10) ^ 3 ≤ (8 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            have hSc4 : (fieldsCost ws6 + 10) ^ 2 ≤ (7 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            rw [Nat.mul_pow] at hSu3 hSc4
            have e14 := execComp e12 (execComp (by simpa only [ws6, List.append_assoc, List.cons_append, List.nil_append] using e3) e4)
            cases hup3 : unpackPairProof w_pad with
            | none =>
                rw [hup3] at hu3; obtain ⟨t5, M5, ht5, e5⟩ := hu3
                rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e5
                simp only [fieldsCost, Nat.zero_add] at ht1; change t1 ≤ 20000 * S ^ 3 at ht1
                simp only [hup1, hup2, hup3, Bool.false_eq_true, ↓reduceIte]
                refine ⟨_, [], _, ?_, execComp e14 (execComp e5 (passJump_exec iN2 _))⟩
                dsimp only [C_g_in]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
            | some ur =>
                rcases ur with ⟨u, r⟩; rw [hup3] at hu3; obtain ⟨hwp_eq, t5, M5, ht5, e5⟩ := hu3
                simp only [hup1, hup2, hup3]
                have hlen3 : u.length + r.length ≤ w_pad.length := by rw [hwp_eq, pairProof_length]; omega
                rw [exits2_one, entry_of_pos (by simp [Block.seq_len, copyMapFieldBlock_len_pos])] at e5
                have iC3 := iR3.seq_left (Or.inl (by decide))
                obtain ⟨iChk1, iN3, iR4⟩ := iR3.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
                set ws9 := ws6 ++ [w_pad, u, r]
                have hfc9 : fieldsCost ws9 ≤ 10 * S := by simp only [ws9, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
                obtain ⟨t6, M6, ht6, e6⟩ := copyMapFieldBlock_exec ws9 (by simp [ws9, ws6]) (by simp [ws9, ws6]) (fun b => [b]) (fun _ => rfl) iC3 M5
                have hg7 : ws9[7]'(by simp [ws9, ws6]) = u := rfl
                rw [hg7, flatMap_id_word, exits1_app, entry_of_pos (by simp [Block.seq2_len, checkPolyLenBlock_len_pos])] at e6
                have hSc6 : (fieldsCost ws9 + 10) ^ 2 ≤ (11 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                rw [Nat.mul_pow] at hSc6
                obtain ⟨t7, M7, ht7, e7⟩ := checkPolyLenBlock_exec c₁ k₁ [w] [Ww, Ww, W_V, w_pad, w_pad, u, r] x u rfl rfl rfl iChk1 M6
                have ht7_b : t7 ≤ checkPolyLenCost c₁ k₁ * 40 ^ K_g * S ^ K_g := by
                  have h40 : (fieldsCost ([w] ++ [x] ++ [Ww, Ww, W_V, w_pad, w_pad, u, r]) + u.length + 10) ^ (2 * k₁ + 4) ≤ (40 * S) ^ K_g :=
                    Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at hfc9 ⊢; omega) _)
                      (pow_le_pow_mono (by omega) (by dsimp only [K_g]; omega))
                  rw [Nat.mul_pow] at h40; rw [Nat.mul_assoc]; exact Nat.le_trans ht7 (Nat.mul_le_mul_left _ h40)
                have e17 := execComp e14 (execComp (by simpa only [ws9, List.append_assoc] using e5) (execComp e6 (by simpa only [ws9, ws6, List.append_assoc, List.cons_append, List.nil_append] using e7)))
                by_cases hule : u.length ≤ c₁ * (x.length + 1) ^ k₁
                · simp only [hule, ↓reduceIte, exits2_one] at e17 ⊢
                  rw [entry_of_pos (by simp [Block.seq_len, pushConstBlock_len_pos])] at e17
                  have k1b := iR4.seq_left (Or.inl (by decide)); have k2b := iR4.seq_right.seq_left (Or.inl (by decide))
                  have k3b := iR4.seq_right.seq_right.seq_left (Or.inl (by decide))
                  have k4b := iR4.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
                  have k5b := iR4.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
                  obtain ⟨iNth, iAccept1, iR5⟩ := iR4.seq_right.seq_right.seq_right.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
                  set ws10 := ws9 ++ [u]
                  obtain ⟨t8, M8, ht8, e8⟩ := pushConstBlock_exec ws10 (by simp [ws10, ws9, ws6]) [] k1b M7
                  set ws11 := ws10 ++ [[]]
                  obtain ⟨t9, M9, ht9, e9⟩ := buildPairFieldBlock_exec ws11 (by simp [ws11, ws10, ws9, ws6]) (by simp [ws11, ws10, ws9, ws6]) (by simp [ws11, ws10, ws9, ws6]) k2b M8
                  have hg7_11 : ws11[7]'(by simp [ws11, ws10, ws9, ws6]) = u := rfl
                  have hg10_11 : ws11[10]'(by simp [ws11, ws10, ws9, ws6]) = [] := rfl
                  rw [hg7_11, hg10_11] at e9
                  set ws12 := ws11 ++ [pairPacket u []]
                  obtain ⟨t10, M10, ht10, e10⟩ := buildPairFieldBlock_exec ws12 (by simp [ws12, ws11, ws10, ws9, ws6]) (by simp [ws12, ws11, ws10, ws9, ws6]) (by simp [ws12, ws11, ws10, ws9, ws6]) k3b M9
                  have hg1_12 : ws12[1]'(by simp [ws12, ws11, ws10, ws9, ws6]) = x := rfl
                  have hg11_12 : ws12[11]'(by simp [ws12, ws11, ws10, ws9, ws6]) = pairPacket u [] := rfl
                  rw [hg1_12, hg11_12] at e10
                  set z := triplePacket x u []
                  have hz_eq : pairPacket x (pairPacket u []) = z := rfl; rw [hz_eq] at e10
                  have hz_len : z.length ≤ 3 * S := by simp only [z, triplePacket_length, List.length_nil]; omega
                  set ws13 := ws12 ++ [z]
                  have hfc13 : fieldsCost ws13 ≤ 20 * S := by
                    simp only [ws13, ws12, ws11, ws10, pairPacket, pairProof_length, fieldsCost_append, fieldsCost, List.length_nil, Nat.add_zero]; omega
                  obtain ⟨t11, M11, ht11, e11⟩ := copyMapFieldBlock_exec ws13 (by simp [ws13, ws12, ws11, ws10, ws9, ws6]) (by simp [ws13, ws12, ws11, ws10, ws9, ws6]) (fun b => [b]) (fun _ => rfl) k4b M10
                  have hg4_13 : ws13[4]'(by simp [ws13, ws12, ws11, ws10, ws9, ws6]) = W_V := rfl
                  rw [hg4_13, flatMap_id_word] at e11
                  set ws14 := ws13 ++ [W_V]
                  obtain ⟨t12, M12, ht12, e12⟩ := copyMapFieldBlock_exec ws14 (by simp [ws14, ws13, ws12, ws11, ws10, ws9, ws6]) (by simp [ws14, ws13, ws12, ws11, ws10, ws9, ws6]) (fun _ => [true]) (fun _ => rfl) k5b M11
                  have hg12_14 : ws14[12]'(by simp [ws14, ws13, ws12, ws11, ws10, ws9, ws6]) = z := rfl
                  rw [hg12_14, flatMap_const_true_word] at e12
                  rw [exits1_app, entry_seq, entry_of_pos (buildPairFieldBlock_len_pos _ _ _)] at e8
                  rw [exits1_app, entry_seq, entry_of_pos (buildPairFieldBlock_len_pos _ _ _)] at e9
                  rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e10
                  rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e11
                  rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, nthWordListAtBlock_len_pos])] at e12
                  have hmid : t8 + t9 + t10 + t11 + t12 ≤ 50000000 * S ^ 2 := by
                    have h9sq : (fieldsCost ws11 + 10) ^ 2 ≤ (25 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [ws11, ws10, fieldsCost_append, fieldsCost, List.length_nil, Nat.add_zero]; omega) 2
                    have h10sq : (fieldsCost ws12 + 10) ^ 2 ≤ (25 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [ws12, ws11, ws10, pairPacket, pairProof_length, fieldsCost_append, fieldsCost, List.length_nil, Nat.add_zero]; omega) 2
                    have h11sq : (fieldsCost ws13 + 10) ^ 2 ≤ (25 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                    have h12sq : (fieldsCost ws14 + 10) ^ 2 ≤ (25 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [ws14, fieldsCost_append, fieldsCost, Nat.add_zero]; omega) 2
                    rw [Nat.mul_pow] at h9sq h10sq h11sq h12sq
                    have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide)
                    simp only [ws10, fieldsCost_append, fieldsCost, List.length_nil, Nat.add_zero] at ht8; omega
                  have e112 := execComp e17 (execComp (by simpa only [ws10, ws9, ws6, List.append_assoc, List.cons_append, List.nil_append] using e8)
                    (execComp e9 (execComp e10 (execComp e11 (by simpa only [ws14, List.append_assoc] using e12)))))
                  have hnth := nthWordListAtBlock_exec ws13 (by simp [ws13, ws12, ws11, ws10, ws9, ws6]) iNth W_V z.length M12
                  have hSn : (fieldsCost ws13 + W_V.length + z.length + 10) ^ 4 ≤ (25 * S) ^ 4 := Nat.pow_le_pow_left (by omega) 4
                  rw [Nat.mul_pow] at hSn
                  simp only [fieldsCost, Nat.zero_add] at ht1; change t1 ≤ 20000 * S ^ 3 at ht1
                  cases hn : nthWordList z.length W_V with
                  | none =>
                      rw [hn] at hnth; obtain ⟨t13, M13, ht13, e13⟩ := hnth
                      rw [exits2_zero, entry_of_pos (passJump_len_pos (1 : Fin 2))] at e13
                      dsimp only [z] at hn; simp only [hn, ↓reduceIte]
                      refine ⟨_, [], _, ?_, execComp e112 (execComp e13 (passJump_exec iAccept1 _))⟩
                      dsimp only [C_g_in]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
                  | some w_V =>
                      rw [hn] at hnth; obtain ⟨hwV_le, t13, M13, ht13, e13⟩ := hnth
                      rw [exits2_one, entry_of_pos (by simp [Block.seq2_len, checkPolyLenBlock_len_pos])] at e13
                      obtain ⟨iChkV, iAccept2, iCallV⟩ := iR5.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
                      obtain ⟨t14, M14, ht14, e14⟩ := checkPolyLenBlock_exec cw_V kw_V ws12 [W_V, List.replicate z.length true] z w_V (by simp [ws12, ws11, ws10, ws9, ws6]) rfl (by simp [ws12, ws11, ws10, ws9, ws6]) iChkV M13
                      have ht14_b : t14 ≤ checkPolyLenCost cw_V kw_V * 40 ^ K_g * S ^ K_g := by
                        have h40 : (fieldsCost (ws12 ++ [z] ++ [W_V, List.replicate z.length true]) + w_V.length + 10) ^ (2 * kw_V + 4) ≤ (40 * S) ^ K_g :=
                          Nat.le_trans (Nat.pow_le_pow_left (by simp only [ws13, fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero] at hfc13 ⊢; omega) _)
                            (pow_le_pow_mono (by omega) (by dsimp only [K_g]; omega))
                        rw [Nat.mul_pow] at h40; rw [Nat.mul_assoc]; exact Nat.le_trans ht14 (Nat.mul_le_mul_left _ h40)
                      have e114 := execComp e112 (execComp e13 (by simpa only [ws13, List.append_assoc, List.cons_append, List.nil_append] using e14))
                      dsimp only [z] at hn; simp only [hn]
                      by_cases hwVle : w_V.length ≤ cw_V * (z.length + 1) ^ kw_V
                      · simp only [hwVle, ↓reduceIte, exits2_one] at e114 ⊢
                        rw [entry_of_pos (by simp [Block.seq2_len, packPairCallBlock_len_pos])] at e114
                        obtain ⟨iPr, iNeg0, iNeg1⟩ := iCallV.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
                        set ws16 := ws13 ++ [W_V, List.replicate z.length true, w_V]
                        obtain ⟨t15, M15, ht15, e15⟩ := packPairCallBlock_exec p_V ct_V kt_V ws16
                          (by simp [ws16, ws13, ws12, ws11, ws10, ws9, ws6])
                          (by simp [ws16, ws13, ws12, ws11, ws10, ws9, ws6])
                          (by simp [ws16, ws13, ws12, ws11, ws10, ws9, ws6]) iPr M14
                        have hg12_16 : ws16[12]'(by simp [ws16, ws13, ws12, ws11, ws10, ws9, ws6]) = z := rfl
                        have hg15_16 : ws16[15]'(by simp [ws16, ws13, ws12, ws11, ws10, ws9, ws6]) = w_V := rfl
                        rw [hg12_16, hg15_16] at e15
                        have ht15_b : t15 ≤ packPairCallCost p_V ct_V kt_V * 40 ^ K_g * S ^ K_g := by
                          have h40 : (fieldsCost ws16 + 10) ^ (10 * kt_V + 14) ≤ (40 * S) ^ K_g :=
                            Nat.le_trans (Nat.pow_le_pow_left (by simp only [ws16, fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero]; omega) _)
                              (pow_le_pow_mono (by omega) (by dsimp only [K_g]; omega))
                          rw [Nat.mul_pow] at h40; rw [Nat.mul_assoc]; exact Nat.le_trans ht15 (Nat.mul_le_mul_left _ h40)
                        have e_pre := execComp e114 (by simpa only [ws16, ws13, List.append_assoc, List.cons_append, List.nil_append] using e15)
                        by_cases hev : BinaryMachine.evaluate p_V (pairPacket z w_V) (bmClock ct_V kt_V (pairPacket z w_V)) = some true
                        · simp only [hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, exits2_one] at e_pre ⊢
                          rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e_pre
                          refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iNeg1 _)⟩
                          dsimp only [C_g_in]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
                        · simp only [hev, ↓reduceIte, exits2_zero] at e_pre
                          simp only [decide_eq_false hev, Bool.not_false, ↓reduceIte]
                          rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e_pre
                          refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iNeg0 _)⟩
                          dsimp only [C_g_in]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
                      · simp only [hwVle, ↓reduceIte, exits2_zero] at e114 ⊢
                        rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e114
                        refine ⟨_, [], _, ?_, execComp e114 (passJump_exec iAccept2 _)⟩
                        dsimp only [C_g_in]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
                · simp only [hule, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e17 ⊢
                  rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e17
                  simp only [fieldsCost, Nat.zero_add] at ht1; change t1 ≤ 20000 * S ^ 3 at ht1
                  refine ⟨_, [], _, ?_, execComp e17 (passJump_exec iN3 _)⟩
                  dsimp only [C_g_in]; rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
  -- Define NP generator language `L_gen`!
  let cw_g := 2 * c₁ + 2
  let ct_g := C_g * (cw_g + 3) ^ K_g
  let kt_g := (k₁ + 1) * K_g
  let L_gen : Word → Bool := fun y =>
    (wordsOfLen (cw_g * (y.length + 1) ^ k₁)).any fun w =>
      decide (BinaryMachine.evaluate p_gen (y ++ w) (ct_g * (y.length + 1) ^ kt_g) = some true)
  have hLgen_NP : SATCertificate.InNP L_gen := by
    refine ⟨p_gen, cw_g, k₁, ct_g, kt_g, fun y => ?_⟩
    simp only [L_gen, List.any_eq_true, mem_wordsOfLen_iff, decide_eq_true_eq]
  have hLgen_spec : ∀ x W_V : Word,
      L_gen (triplePacket x W_V []) = true ↔
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          let z := triplePacket x u []
          match nthWordList z.length W_V with
          | some w_V => w_V.length ≤ cw_V * (z.length + 1) ^ kw_V →
              BinaryMachine.evaluate p_V (pairPacket z w_V) (bmClock ct_V kt_V (pairPacket z w_V)) ≠ some true
          | none => True := by
    intro x W_V
    set y := triplePacket x W_V []
    have hclk_g : ∀ w : Word, w.length = cw_g * (y.length + 1) ^ k₁ →
        bmClock C_g K_g (y ++ w) ≤ ct_g * (y.length + 1) ^ kt_g :=
      bmClock_append_poly_le C_g K_g cw_g k₁ y
    simp only [L_gen, List.any_eq_true, mem_wordsOfLen_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨w, hw, hev⟩
      have hev' := bm_evaluate_mono p_gen (y ++ w) (hclk_g w hw) (hgen_fn (y ++ w))
      rw [hev', triplePacket_nil_append] at hev
      rw [triplePacket, unpackPairProof_pairProof] at hev; dsimp only at hev
      rw [unpackPairProof_pairProof] at hev; dsimp only at hev
      rw [Option.some.injEq] at hev
      cases hup : unpackPairProof w with
      | none => simp [hup] at hev
      | some ur =>
          rcases ur with ⟨u, r⟩; rw [hup] at hev; dsimp only at hev
          by_cases hule : u.length ≤ c₁ * (x.length + 1) ^ k₁
          · simp only [hule, ↓reduceIte] at hev
            refine ⟨u, hule, ?_⟩
            cases hn : nthWordList (triplePacket x u []).length W_V with
            | none => trivial
            | some w_V =>
                rw [hn] at hev; intro hwVle
                simp only [hwVle, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not] at hev; exact hev
          · simp [hule] at hev
    · rintro ⟨u, hule, hcond⟩
      have h2u : 2 * u.length + 1 ≤ cw_g * (y.length + 1) ^ k₁ :=
        pad_poly_le c₁ k₁ x y u (by simp only [y, triplePacket_length]; omega) hule
      let pad := List.replicate (cw_g * (y.length + 1) ^ k₁ - (2 * u.length + 1)) false
      let w := pairPacket u pad
      have hw : w.length = cw_g * (y.length + 1) ^ k₁ := by simp only [w, pad, pairPacket, pairProof_length, List.length_replicate]; omega
      refine ⟨w, hw, ?_⟩
      have hev' := bm_evaluate_mono p_gen (y ++ w) (hclk_g w hw) (hgen_fn (y ++ w))
      rw [hev', triplePacket_nil_append, triplePacket, unpackPairProof_pairProof]; dsimp only
      rw [unpackPairProof_pairProof]; dsimp only
      rw [show w = pairPacket u pad from rfl, unpackPairProof_pairProof]; dsimp only
      simp only [hule, ↓reduceIte]
      cases hn : nthWordList (triplePacket x u []).length W_V with
      | none => rfl
      | some w_V =>
          rw [hn] at hcond
          by_cases hwVle : w_V.length ≤ cw_V * ((triplePacket x u []).length + 1) ^ kw_V
          · simp [hwVle, hcond hwVle]
          · simp only [hwVle, ↓reduceIte]
  -- Apply `inNP_implies_inBM_ONP_of_inPPoly_satWord` to `L_gen`!
  obtain ⟨p_U, cw_U, kw_U, ct_U, kt_U, hU⟩ := inNP_implies_inBM_ONP_of_inPPoly_satWord hLgen_NP h_sat
  -- Build OM tester `p_T` on `triplePacket x g' v'`:
  --   0: pk, 1: x, 2: gv, 3: g', 4: v', 5: g'_c, 6: W'_U, 7: _, 8: [], 9: pairPacket v' [],
  --   10: y = triplePacket x v' [], 11: W'_U_c, 12: 1^{|y|}, 13: w'_U (from nthWordListAtBlock 11)
  let body_T : Block 2 :=
    (copyMapFieldBlock 5 3 (fun b => [b])).seq
      ((unpackPairRelocBlock 5).seq2 (passJump (k := 2) 0)
        ((pushConstBlock 8 []).seq
          ((buildPairFieldBlock 9 4 8).seq
            ((buildPairFieldBlock 10 1 9).seq
              ((copyMapFieldBlock 11 6 (fun b => [b])).seq
                ((copyMapFieldBlock 12 10 (fun _ => [true])).seq
                  ((nthWordListAtBlock 11).seq2 (passJump (k := 2) 0)
                    ((checkPolyLenBlock cw_U kw_U 10 3 13).seq2 (passJump (k := 2) 0)
                      ((packPairCallBlock p_U ct_U kt_U 14 10 13).seq2
                        (passJump (k := 2) 0) (passJump (k := 2) 1))))))))))
  let p_T := tripleEvalProg body_T
  let K_T := max (max 4 (2 * kw_U + 4)) (10 * kt_U + 14)
  let C_T_in := checkPolyLenCost cw_U kw_U * 40 ^ K_T + packPairCallCost p_U ct_U kt_U * 40 ^ K_T + 2000000000000
  let C_T := (C_T_in + 200000) * 5 ^ K_T + 3
  have hpT_spec : ∀ x g' v' : Word,
      let pkt := triplePacket x g' v'
      BinaryMachine.evaluate p_T pkt (bmClock C_T K_T pkt) =
        some (match unpackPairProof g' with
          | some (W_U, _) =>
              let y := triplePacket x v' []
              match nthWordList y.length W_U with
              | some w_U =>
                  if w_U.length ≤ cw_U * (y.length + 1) ^ kw_U then
                    decide (BinaryMachine.evaluate p_U (pairPacket y w_U) (bmClock ct_U kt_U (pairPacket y w_U)) = some true)
                  else false
              | none => false
          | none => false) := by
    intro x g' v' pkt
    refine tripleEvalProg_bmClock body_T (by simp [body_T, copyMapFieldBlock_len_pos])
      (fun a b c => match unpackPairProof b with
        | some (W_U, _) =>
            let y := triplePacket a c []
            match nthWordList y.length W_U with
            | some w_U => if w_U.length ≤ cw_U * (y.length + 1) ^ kw_U then
                decide (BinaryMachine.evaluate p_U (pairPacket y w_U) (bmClock ct_U kt_U (pairPacket y w_U)) = some true)
              else false
            | none => false
        | none => false) C_T_in K_T (by dsimp only [K_T]; omega) ?_ x g' v'
    intro prog base exits hInst pk a gv b c M h1 h2
    set S := pk.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hSp : ∀ d ≤ K_T, S ^ d ≤ S ^ K_T := fun d hd => pow_le_pow_mono (by omega) hd
    have hS1 : S ≤ S ^ K_T := self_le_pow (by omega) (by dsimp only [K_T]; omega)
    have hS2 : S ^ 2 ≤ S ^ K_T := hSp 2 (by dsimp only [K_T]; omega); have hS3 : S ^ 3 ≤ S ^ K_T := hSp 3 (by dsimp only [K_T]; omega)
    have hS4 : S ^ 4 ≤ S ^ K_T := hSp 4 (by dsimp only [K_T]; omega); have h1K : 1 ≤ S ^ K_T := Nat.one_le_pow K_T _ (by omega)
    dsimp only [body_T] at hInst
    have i1 := hInst.seq_left (Or.inl (by decide))
    obtain ⟨iU, iN0, iR⟩ := hInst.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    set ws0 := [pk, a, gv, b, c]
    have hfc0 : fieldsCost ws0 ≤ 4 * S := by simp only [ws0, fieldsCost, S, Nat.add_zero]; omega
    obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws0 rfl (by simp [ws0]) (fun z => [z]) (fun _ => rfl) i1 M
    simp only [ws0, List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e1
    rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e1
    have ht1_b : t1 ≤ 1000 * S ^ 2 := by
      have h5 : (fieldsCost ws0 + 10) ^ 2 ≤ (5 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [Nat.mul_pow] at h5; omega
    have hu := unpackPairRelocBlock_exec ws0 rfl iU b M1
    have hSu : (fieldsCost ws0 + b.length + 10) ^ 3 ≤ (6 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [Nat.mul_pow] at hSu
    cases hup : unpackPairProof b with
    | none =>
        rw [hup] at hu; obtain ⟨t2, M2, ht2, e2⟩ := hu
        rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e2
        refine ⟨_, [], _, ?_, execComp e1 (execComp e2 (passJump_exec iN0 _))⟩
        dsimp only [C_T_in]; rw [Nat.add_mul, Nat.add_mul]; omega
    | some Wr =>
        rcases Wr with ⟨W_U, r⟩; rw [hup] at hu; obtain ⟨hb_eq, t2, M2, ht2, e2⟩ := hu
        have hW_le : W_U.length + r.length ≤ b.length := by rw [hb_eq, pairProof_length]; omega
        rw [exits2_one, entry_of_pos (by simp [Block.seq_len, pushConstBlock_len_pos])] at e2
        have k1b := iR.seq_left (Or.inl (by decide)); have k2b := iR.seq_right.seq_left (Or.inl (by decide))
        have k3b := iR.seq_right.seq_right.seq_left (Or.inl (by decide))
        have k4b := iR.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
        have k5b := iR.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
        obtain ⟨iNth, iN1, iR2⟩ := iR.seq_right.seq_right.seq_right.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        set ws8 := ws0 ++ [b, W_U, r]
        obtain ⟨t3, M3, ht3, e3⟩ := pushConstBlock_exec ws8 (by simp [ws8, ws0]) [] k1b M2
        set ws9 := ws8 ++ [[]]
        obtain ⟨t4, M4, ht4, e4⟩ := buildPairFieldBlock_exec ws9 (by simp [ws9, ws8, ws0]) (by simp [ws9, ws8, ws0]) (by simp [ws9, ws8, ws0]) k2b M3
        have hg4_9 : ws9[4]'(by simp [ws9, ws8, ws0]) = c := rfl; have hg8_9 : ws9[8]'(by simp [ws9, ws8, ws0]) = [] := rfl
        rw [hg4_9, hg8_9] at e4
        set ws10 := ws9 ++ [pairPacket c []]
        obtain ⟨t5, M5, ht5, e5⟩ := buildPairFieldBlock_exec ws10 (by simp [ws10, ws9, ws8, ws0]) (by simp [ws10, ws9, ws8, ws0]) (by simp [ws10, ws9, ws8, ws0]) k3b M4
        have hg1_10 : ws10[1]'(by simp [ws10, ws9, ws8, ws0]) = a := rfl
        have hg9_10 : ws10[9]'(by simp [ws10, ws9, ws8, ws0]) = pairPacket c [] := rfl
        rw [hg1_10, hg9_10] at e5
        set y := triplePacket a c []; have hy_eq : pairPacket a (pairPacket c []) = y := rfl; rw [hy_eq] at e5
        have hy_len : y.length ≤ 3 * S := by simp only [y, triplePacket_length, List.length_nil]; omega
        set ws11 := ws10 ++ [y]
        have hfc11 : fieldsCost ws11 ≤ 18 * S := by
          simp only [ws11, ws10, ws9, ws8, pairPacket, pairProof_length, fieldsCost_append, fieldsCost, List.length_nil, Nat.add_zero]; omega
        obtain ⟨t6, M6, ht6, e6⟩ := copyMapFieldBlock_exec ws11 (by simp [ws11, ws10, ws9, ws8, ws0]) (by simp [ws11, ws10, ws9, ws8, ws0]) (fun z => [z]) (fun _ => rfl) k4b M5
        have hg6_11 : ws11[6]'(by simp [ws11, ws10, ws9, ws8, ws0]) = W_U := rfl; rw [hg6_11, flatMap_id_word] at e6
        set ws12 := ws11 ++ [W_U]
        obtain ⟨t7, M7, ht7, e7⟩ := copyMapFieldBlock_exec ws12 (by simp [ws12, ws11, ws10, ws9, ws8, ws0]) (by simp [ws12, ws11, ws10, ws9, ws8, ws0]) (fun _ => [true]) (fun _ => rfl) k5b M6
        have hg10_12 : ws12[10]'(by simp [ws12, ws11, ws10, ws9, ws8, ws0]) = y := rfl; rw [hg10_12, flatMap_const_true_word] at e7
        rw [exits1_app, entry_seq, entry_of_pos (buildPairFieldBlock_len_pos _ _ _)] at e3
        rw [exits1_app, entry_seq, entry_of_pos (buildPairFieldBlock_len_pos _ _ _)] at e4
        rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e5
        rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e6
        rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, nthWordListAtBlock_len_pos])] at e7
        have hmid : t3 + t4 + t5 + t6 + t7 ≤ 500000000 * S ^ 2 := by
          have h4sq : (fieldsCost ws9 + 10) ^ 2 ≤ (22 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [ws9, ws8, fieldsCost_append, fieldsCost, List.length_nil, Nat.add_zero]; omega) 2
          have h5sq : (fieldsCost ws10 + 10) ^ 2 ≤ (22 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [ws10, ws9, ws8, pairPacket, pairProof_length, fieldsCost_append, fieldsCost, List.length_nil, Nat.add_zero]; omega) 2
          have h6sq : (fieldsCost ws11 + 10) ^ 2 ≤ (22 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h7sq : (fieldsCost ws12 + 10) ^ 2 ≤ (22 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [ws12, fieldsCost_append, fieldsCost, Nat.add_zero]; omega) 2
          rw [Nat.mul_pow] at h4sq h5sq h6sq h7sq; have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide)
          simp only [ws8, fieldsCost_append, fieldsCost, List.length_nil, Nat.add_zero] at ht3; omega
        have e17 := execComp e1 (execComp (by simpa only [ws8, List.append_assoc] using e2)
          (execComp e3 (execComp e4 (execComp e5 (execComp e6 (by simpa only [ws12, List.append_assoc] using e7))))))
        have hnth := nthWordListAtBlock_exec ws11 (by simp [ws11, ws10, ws9, ws8, ws0]) iNth W_U y.length M7
        have hSn : (fieldsCost ws11 + W_U.length + y.length + 10) ^ 4 ≤ (25 * S) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        rw [Nat.mul_pow] at hSn
        cases hn : nthWordList y.length W_U with
        | none =>
            rw [hn] at hnth; obtain ⟨t8, M8, ht8, e8⟩ := hnth
            rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e8
            simp only [hup, hn, Bool.false_eq_true, ↓reduceIte]
            refine ⟨_, [], _, ?_, execComp e17 (execComp e8 (passJump_exec iN1 _))⟩
            dsimp only [C_T_in]; rw [Nat.add_mul, Nat.add_mul]; omega
        | some w_U =>
            rw [hn] at hnth; obtain ⟨hwU_le, t8, M8, ht8, e8⟩ := hnth
            rw [exits2_one, entry_of_pos (by simp [Block.seq2_len, checkPolyLenBlock_len_pos])] at e8
            obtain ⟨iChk, iN2, iCall⟩ := iR2.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
            obtain ⟨t9, M9, ht9, e9⟩ := checkPolyLenBlock_exec cw_U kw_U ws10 [W_U, List.replicate y.length true] y w_U (by simp [ws10, ws9, ws8, ws0]) rfl (by simp [ws10, ws9, ws8, ws0]) iChk M8
            have ht9_b : t9 ≤ checkPolyLenCost cw_U kw_U * 40 ^ K_T * S ^ K_T := by
              have h40 : (fieldsCost (ws10 ++ [y] ++ [W_U, List.replicate y.length true]) + w_U.length + 10) ^ (2 * kw_U + 4) ≤ (40 * S) ^ K_T :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [ws11, fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero] at hfc11 ⊢; omega) _)
                  (pow_le_pow_mono (by omega) (by dsimp only [K_T]; omega))
              rw [Nat.mul_pow] at h40; rw [Nat.mul_assoc]; exact Nat.le_trans ht9 (Nat.mul_le_mul_left _ h40)
            have e19 := execComp e17 (execComp e8 (by simpa only [ws11, List.append_assoc, List.cons_append, List.nil_append] using e9))
            simp only [hup, hn]
            by_cases hwUle : w_U.length ≤ cw_U * (y.length + 1) ^ kw_U
            · simp only [hwUle, ↓reduceIte, exits2_one] at e19 ⊢
              rw [entry_of_pos (by simp [Block.seq2_len, packPairCallBlock_len_pos])] at e19
              obtain ⟨iPr, iC0, iC1⟩ := iCall.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
              set ws14 := ws11 ++ [W_U, List.replicate y.length true, w_U]
              obtain ⟨t10, M10, ht10, e10⟩ := packPairCallBlock_exec p_U ct_U kt_U ws14 (by simp [ws14, ws11, ws10, ws9, ws8, ws0]) (by simp [ws14, ws11, ws10, ws9, ws8, ws0]) (by simp [ws14, ws11, ws10, ws9, ws8, ws0]) iPr M9
              have hg10_14 : ws14[10]'(by simp [ws14, ws11, ws10, ws9, ws8, ws0]) = y := rfl
              have hg13_14 : ws14[13]'(by simp [ws14, ws11, ws10, ws9, ws8, ws0]) = w_U := rfl
              rw [hg10_14, hg13_14] at e10
              have ht10_b : t10 ≤ packPairCallCost p_U ct_U kt_U * 40 ^ K_T * S ^ K_T := by
                have h40 : (fieldsCost ws14 + 10) ^ (10 * kt_U + 14) ≤ (40 * S) ^ K_T :=
                  Nat.le_trans (Nat.pow_le_pow_left (by simp only [ws14, fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero]; omega) _)
                    (pow_le_pow_mono (by omega) (by dsimp only [K_T]; omega))
                rw [Nat.mul_pow] at h40; rw [Nat.mul_assoc]; exact Nat.le_trans ht10 (Nat.mul_le_mul_left _ h40)
              have e_pre := execComp e19 (by simpa only [ws14, ws11, List.append_assoc, List.cons_append, List.nil_append] using e10)
              by_cases hd : BinaryMachine.evaluate p_U (pairPacket y w_U) (bmClock ct_U kt_U (pairPacket y w_U)) = some true
              · simp only [hd, decide_true, ↓reduceIte, exits2_one] at e_pre ⊢
                rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e_pre
                refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iC1 _)⟩
                dsimp only [C_T_in]; rw [Nat.add_mul, Nat.add_mul]; omega
              · simp only [hd, decide_eq_false hd, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e_pre ⊢
                rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e_pre
                refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iC0 _)⟩
                dsimp only [C_T_in]; rw [Nat.add_mul, Nat.add_mul]; omega
            · simp only [hwUle, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e19 ⊢
              rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e19
              refine ⟨_, [], _, ?_, execComp e19 (passJump_exec iN2 _)⟩
              dsimp only [C_T_in]; rw [Nat.add_mul, Nat.add_mul]; omega
  -- Build OM decoder `p_D` on `pairPacket x g`: unpack `g = pairPacket W_U W_V`, call `p_T (triplePacket x g W_V)`!
  let body_D : Block 2 :=
    (copyMapFieldBlock 3 2 (fun b => [b])).seq
      ((unpackPairRelocBlock 3).seq2 (passJump (k := 2) 0)
        ((packTripleCallBlock p_T C_T K_T false 6 1 2 5).seq2
          (passJump (k := 2) 0) (passJump (k := 2) 1)))
  let p_D := pairEvalProg body_D
  let K_D := 10 * K_T + 14
  let C_D_in := packTripleCallCost p_T C_T K_T * 10 ^ K_D + 10000000
  let C_D := (C_D_in + 30000) * 5 ^ K_D + 3
  have hpD_spec : ∀ x g : Word,
      let pkt := pairPacket x g
      BinaryMachine.evaluate p_D pkt (bmClock C_D K_D pkt) =
        some (match unpackPairProof g with
          | some (_, W_V) =>
              decide (BinaryMachine.evaluate p_T (triplePacket x g W_V) (bmClock C_T K_T (triplePacket x g W_V)) = some true)
          | none => false) := by
    intro x g pkt
    refine pairEvalProg_bmClock body_D (by simp [body_D, copyMapFieldBlock_len_pos])
      (fun a b => match unpackPairProof b with
        | some (_, W_V) => decide (BinaryMachine.evaluate p_T (triplePacket a b W_V) (bmClock C_T K_T (triplePacket a b W_V)) = some true)
        | none => false) C_D_in K_D (by dsimp only [K_D]; omega) ?_ x g
    intro prog base exits hInst pk a b M h1
    set S := pk.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hS2 : S ^ 2 ≤ S ^ K_D := pow_le_pow_mono (by omega) (by dsimp only [K_D]; omega)
    have hS3 : S ^ 3 ≤ S ^ K_D := pow_le_pow_mono (by omega) (by dsimp only [K_D]; omega)
    have h1K : 1 ≤ S ^ K_D := Nat.one_le_pow K_D _ (by omega)
    dsimp only [body_D] at hInst
    have i1 := hInst.seq_left (Or.inl (by decide))
    obtain ⟨iU, iN0, iCall⟩ := hInst.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec [pk, a, b] rfl (by simp) (fun z => [z]) (fun _ => rfl) i1 M
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e1
    rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e1
    have hu := unpackPairRelocBlock_exec [pk, a, b] rfl iU b M1
    have hfc3 : fieldsCost [pk, a, b] ≤ 3 * S := by simp only [fieldsCost, Nat.add_zero]; omega
    have hS1 : (fieldsCost [pk, a, b] + 10) ^ 2 ≤ (4 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hSu : (fieldsCost [pk, a, b] + b.length + 10) ^ 3 ≤ (5 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [Nat.mul_pow] at hS1 hSu
    cases hup : unpackPairProof b with
    | none =>
        rw [hup] at hu; obtain ⟨t2, M2, ht2, e2⟩ := hu
        rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e2
        refine ⟨_, [], _, ?_, execComp e1 (execComp e2 (passJump_exec iN0 _))⟩
        dsimp only [C_D_in]; rw [Nat.add_mul]; omega
    | some WUV =>
        rcases WUV with ⟨W_U, W_V⟩; rw [hup] at hu; obtain ⟨hb_eq, t2, M2, ht2, e2⟩ := hu
        have hW : W_U.length + W_V.length ≤ b.length := by rw [hb_eq, pairProof_length]; omega
        rw [exits2_one, entry_of_pos (by simp [Block.seq2_len, packTripleCallBlock_len_pos])] at e2
        obtain ⟨iTr, iC0, iC1⟩ := iCall.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        obtain ⟨t3, M3, ht3, e3⟩ := packTripleCallBlock_exec p_T C_T K_T false [pk, a, b, b, W_U, W_V] rfl (by simp) (by simp) (by simp) iTr M2
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true, ↓reduceIte] at e3
        have ht3_b : t3 ≤ packTripleCallCost p_T C_T K_T * 10 ^ K_D * S ^ K_D := by
          have h10 : (fieldsCost [pk, a, b, b, W_U, W_V] + 10) ^ K_D ≤ (10 * S) ^ K_D :=
            Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) _
          rw [Nat.mul_pow] at h10; rw [Nat.mul_assoc]; exact Nat.le_trans ht3 (Nat.mul_le_mul_left _ h10)
        have e_pre := execComp e1 (execComp e2 e3)
        by_cases hev : BinaryMachine.evaluate p_T (triplePacket a b W_V) (bmClock C_T K_T (triplePacket a b W_V)) = some true
        · simp only [hev, decide_true, ↓reduceIte, exits2_one] at e_pre ⊢
          rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e_pre
          refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iC1 _)⟩
          dsimp only [C_D_in]; rw [Nat.add_mul]; omega
        · simp only [hev, ↓reduceIte, exits2_zero] at e_pre
          simp only [decide_eq_false hev, Bool.false_eq_true, ↓reduceIte]
          rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e_pre
          refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iC0 _)⟩
          dsimp only [C_D_in]; rw [Nat.add_mul]; omega
  -- Assemble the oblivious witnesses `g_n = pairPacket W_U_n W_V_n`, `v_n = W_V_n`!
  let B_z := 2 * c₁ + 6
  let K_z := k₁ + 1
  let C_V := (2 * cw_V + 3) * B_z ^ (kw_V + 1)
  let K_V := K_z * (kw_V + 1)
  let B_y := 2 * C_V + 6
  let K_y := K_V + 1
  let C_U := (2 * cw_U + 3) * B_y ^ (kw_U + 1)
  let K_U := K_y * (kw_U + 1)
  let C_G := 2 * C_U + C_V + 2
  let K_G := max K_U K_V
  refine ⟨p_D, p_T, C_G, K_G, C_V, K_V, C_D, K_D, C_T, K_T, fun n => ?_⟩
  set M_z := B_z * (n + 1) ^ K_z
  have hMz_pos : 1 ≤ M_z := Nat.mul_pos (by dsimp only [B_z]; omega) (Nat.one_le_pow _ _ (by omega))
  obtain ⟨wsV, hwsV_len, hwsV⟩ := list_exists_of_forall
    (P := fun m (w : Word) => w.length ≤ cw_V * (m + 1) ^ kw_V ∧
      ∀ z : Word, z.length = m →
        (L_ref z = true → BinaryMachine.evaluate p_V (pairPacket z w) (bmClock ct_V kt_V (pairPacket z w)) = some true) ∧
        (L_ref z = false → ∀ w' : Word, w'.length ≤ cw_V * (m + 1) ^ kw_V →
          BinaryMachine.evaluate p_V (pairPacket z w') (bmClock ct_V kt_V (pairPacket z w')) = some false))
    M_z (fun m _ => hV m)
  set W_V := encodeWordList wsV
  have hWV_len : W_V.length ≤ C_V * (n + 1) ^ K_V := by
    have h4 : M_z ^ (kw_V + 1) = B_z ^ (kw_V + 1) * (n + 1) ^ K_V := by dsimp only [M_z, K_V]; rw [Nat.mul_pow, ← Nat.pow_mul]
    have hwl : W_V.length ≤ (2 * cw_V + 3) * M_z ^ (kw_V + 1) :=
      encodeWordList_poly_le wsV cw_V M_z kw_V hMz_pos (by omega) fun w hw => by
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hw
        exact Nat.le_trans (hwsV m (by omega)).1 (Nat.mul_le_mul_left cw_V (Nat.pow_le_pow_left (by omega) kw_V))
    calc W_V.length ≤ (2 * cw_V + 3) * M_z ^ (kw_V + 1) := hwl
      _ = C_V * (n + 1) ^ K_V := by rw [h4, ← Nat.mul_assoc]
  set M_y := B_y * (n + 1) ^ K_y
  have hMy_pos : 1 ≤ M_y := Nat.mul_pos (by dsimp only [B_y]; omega) (Nat.one_le_pow _ _ (by omega))
  obtain ⟨wsU, hwsU_len, hwsU⟩ := list_exists_of_forall
    (P := fun m (w : Word) => w.length ≤ cw_U * (m + 1) ^ kw_U ∧
      ∀ y : Word, y.length = m →
        (L_gen y = true → BinaryMachine.evaluate p_U (pairPacket y w) (bmClock ct_U kt_U (pairPacket y w)) = some true) ∧
        (L_gen y = false → ∀ w' : Word, w'.length ≤ cw_U * (m + 1) ^ kw_U →
          BinaryMachine.evaluate p_U (pairPacket y w') (bmClock ct_U kt_U (pairPacket y w')) = some false))
    M_y (fun m _ => hU m)
  set W_U := encodeWordList wsU
  have hWU_len : W_U.length ≤ C_U * (n + 1) ^ K_U := by
    have h4 : M_y ^ (kw_U + 1) = B_y ^ (kw_U + 1) * (n + 1) ^ K_U := by dsimp only [M_y, K_U]; rw [Nat.mul_pow, ← Nat.pow_mul]
    have hwl : W_U.length ≤ (2 * cw_U + 3) * M_y ^ (kw_U + 1) :=
      encodeWordList_poly_le wsU cw_U M_y kw_U hMy_pos (by omega) fun w hw => by
        obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hw
        exact Nat.le_trans (hwsU m (by omega)).1 (Nat.mul_le_mul_left cw_U (Nat.pow_le_pow_left (by omega) kw_U))
    calc W_U.length ≤ (2 * cw_U + 3) * M_y ^ (kw_U + 1) := hwl
      _ = C_U * (n + 1) ^ K_U := by rw [h4, ← Nat.mul_assoc]
  set g_n := pairPacket W_U W_V
  have hg_len : g_n.length ≤ C_G * (n + 1) ^ K_G := by
    have h1 : (n + 1) ^ K_U ≤ (n + 1) ^ K_G := pow_le_pow_mono (by omega) (Nat.le_max_left _ _)
    have h2 : (n + 1) ^ K_V ≤ (n + 1) ^ K_G := pow_le_pow_mono (by omega) (Nat.le_max_right _ _)
    have h3 : 1 ≤ (n + 1) ^ K_G := Nat.one_le_pow _ _ (by omega)
    have hGexp : C_G * (n + 1) ^ K_G = 2 * (C_U * (n + 1) ^ K_G) + C_V * (n + 1) ^ K_G + 2 * (n + 1) ^ K_G := by dsimp only [C_G]; ring
    have hcu := Nat.mul_le_mul_left C_U h1; have hcv := Nat.mul_le_mul_left C_V h2
    simp only [g_n, pairPacket, pairProof_length]; omega
  have hz_lt : ∀ (x u : Word), x.length = n → u.length ≤ c₁ * (n + 1) ^ k₁ → (triplePacket x u []).length < M_z := by
    intro x u hx hu
    have h1 : (n + 1) ^ k₁ ≤ (n + 1) ^ K_z := pow_le_pow_mono (by omega) (by dsimp only [K_z]; omega)
    have h2 : n + 1 ≤ (n + 1) ^ K_z := self_le_pow (by omega) (by dsimp only [K_z]; omega)
    have h3 : 1 ≤ (n + 1) ^ K_z := Nat.one_le_pow _ _ (by omega)
    have hMexp : M_z = 2 * (c₁ * (n + 1) ^ K_z) + 6 * (n + 1) ^ K_z := by dsimp only [M_z, B_z]; ring
    have hcu := Nat.mul_le_mul_left c₁ h1
    simp only [triplePacket_length, List.length_nil, hx]; omega
  have hy_lt : ∀ (x v' : Word), x.length = n → v'.length ≤ C_V * (n + 1) ^ K_V → (triplePacket x v' []).length < M_y := by
    intro x v' hx hv'
    have h1 : (n + 1) ^ K_V ≤ (n + 1) ^ K_y := pow_le_pow_mono (by omega) (by dsimp only [K_y]; omega)
    have h2 : n + 1 ≤ (n + 1) ^ K_y := self_le_pow (by omega) (by dsimp only [K_y]; omega)
    have h3 : 1 ≤ (n + 1) ^ K_y := Nat.one_le_pow _ _ (by omega)
    have hMexp : M_y = 2 * (C_V * (n + 1) ^ K_y) + 6 * (n + 1) ^ K_y := by dsimp only [M_y, B_y]; ring
    have hcv := Nat.mul_le_mul_left C_V h1
    simp only [triplePacket_length, List.length_nil, hx]; omega
  refine ⟨g_n, W_V, hg_len, hWV_len, fun x hx => ?_⟩
  have hT_yes : L x = true → ∀ v' : Word, v'.length ≤ C_V * (n + 1) ^ K_V →
      BinaryMachine.evaluate p_T (triplePacket x g_n v') (bmClock C_T K_T (triplePacket x g_n v')) = some true := by
    intro hLx v' hv'
    obtain ⟨u, hu, hall⟩ := (hp x).mp hLx
    have hz_f : L_ref (triplePacket x u []) = false := by
      cases hlr : L_ref (triplePacket x u []) with
      | false => rfl
      | true =>
          obtain ⟨v, hvle, hne⟩ := (hLref_spec x u).mp hlr
          exact absurd (hall v hvle) hne
    have hy_t : L_gen (triplePacket x v' []) = true := by
      refine (hLgen_spec x v').mpr ⟨u, hu, ?_⟩
      dsimp only
      cases nthWordList (triplePacket x u []).length v' with
      | none => trivial
      | some w_V =>
          intro hwVle
          have hzm := hz_lt x u hx (hx ▸ hu)
          have hvf := ((hwsV (triplePacket x u []).length hzm).2 (triplePacket x u []) rfl).2 hz_f w_V hwVle
          rw [hvf]; decide
    have hym := hy_lt x v' hx hv'
    rw [hpT_spec]; dsimp only [g_n]; rw [unpackPairProof_pairProof]; dsimp only
    rw [show W_U = encodeWordList wsU from rfl, nthWordList_encodeWordList, List.getElem?_eq_getElem (hwsU_len.symm ▸ hym)]
    dsimp only
    have hUs := hwsU (triplePacket x v' []).length hym
    rw [ite_eq_left_iff.mpr (fun h => absurd hUs.1 h), (hUs.2 (triplePacket x v' []) rfl).1 hy_t]; rfl
  have hT_no : L x = false → ∀ g' : Word, g'.length ≤ C_G * (n + 1) ^ K_G →
      BinaryMachine.evaluate p_T (triplePacket x g' W_V) (bmClock C_T K_T (triplePacket x g' W_V)) = some false := by
    intro hLf g' _
    have hy_f : L_gen (triplePacket x W_V []) = false := by
      cases hlg : L_gen (triplePacket x W_V []) with
      | false => rfl
      | true =>
          obtain ⟨u, hu, hcond⟩ := (hLgen_spec x W_V).mp hlg
          have hz_t : L_ref (triplePacket x u []) = true := by
            cases hlr : L_ref (triplePacket x u []) with
            | true => rfl
            | false =>
                have hall : ∀ v, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
                    BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) = some true := fun v hvle => by
                  cases hev : BinaryMachine.evaluate p (triplePacket x u v) (bmClock ct kt (triplePacket x u v)) with
                  | none =>
                      have ht := (hLref_spec x u).mpr ⟨v, hvle, by rw [hev]; decide⟩
                      rw [ht] at hlr; exact Bool.noConfusion hlr
                  | some b =>
                      cases b
                      · have ht := (hLref_spec x u).mpr ⟨v, hvle, by rw [hev]; decide⟩
                        rw [ht] at hlr; exact Bool.noConfusion hlr
                      · rfl
                have hLx := (hp x).mpr ⟨u, hu, hall⟩
                rw [hLf] at hLx; exact Bool.noConfusion hLx
          have hzm := hz_lt x u hx (hx ▸ hu)
          have hget : nthWordList (triplePacket x u []).length W_V = some (wsV[(triplePacket x u []).length]'(hwsV_len.symm ▸ hzm)) := by
            simp only [W_V, nthWordList_encodeWordList, List.getElem?_eq_getElem (hwsV_len.symm ▸ hzm)]
          dsimp only at hcond; rw [hget] at hcond
          have hVs := hwsV (triplePacket x u []).length hzm
          exact absurd ((hVs.2 (triplePacket x u []) rfl).1 hz_t) (hcond hVs.1)
    have hym := hy_lt x W_V hx hWV_len
    rw [hpT_spec]; dsimp only
    cases unpackPairProof g' with
    | none => rfl
    | some Wr =>
        rcases Wr with ⟨W'_U, _⟩; dsimp only
        cases nthWordList (triplePacket x W_V []).length W'_U with
        | none => rfl
        | some w'_U =>
            dsimp only
            by_cases hwUle : w'_U.length ≤ cw_U * ((triplePacket x W_V []).length + 1) ^ kw_U
            · simp only [hwUle, ↓reduceIte]
              have hUs := ((hwsU (triplePacket x W_V []).length hym).2 (triplePacket x W_V []) rfl).2 hy_f w'_U hwUle
              rw [hUs]; rfl
            · simp only [hwUle, ↓reduceIte]
  refine ⟨?_, hT_yes, hT_no⟩
  rw [hpD_spec]; dsimp only [g_n]; rw [unpackPairProof_pairProof]; dsimp only
  cases hLx : L x with
  | true => rw [hT_yes hLx W_V hWV_len]; rfl
  | false => rw [hT_no hLx g_n hg_len]; rfl

set_option maxHeartbeats 1600000 in
/-- Helper: lift a `BinaryMachine.Program` over `x ++ u ++ v` (`InBM_Sigma2P` / `InBM_Pi2P`) into
`InBM_Sigma2Packet` (optionally negating the result for `InBM_Pi2P` complement). -/
private theorem inBM_Sigma2Packet_of_raw_quant {L : Word → Bool}
    (p : BinaryMachine.Program) (c₁ k₁ c₂ k₂ ct kt : Nat) (negate : Bool)
    (hQ : ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length = c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length = c₂ * (x.length + 1) ^ k₂ →
          (if negate then BinaryMachine.evaluate p (x ++ u ++ v) (ct * (x.length + 1) ^ kt) ≠ some true
           else BinaryMachine.evaluate p (x ++ u ++ v) (ct * (x.length + 1) ^ kt) = some true)) :
    InBM_Sigma2Packet L := by
  let e := Encodable.encode p
  let callEnd : Block 2 :=
    if negate then (callProgWithLenBlock e ct kt 1 4 6).seq2 (passJump (k := 2) 1) (passJump (k := 2) 0)
    else (callProgWithLenBlock e ct kt 1 4 6).seq2 (passJump (k := 2) 0) (passJump (k := 2) 1)
  let body : Block 2 :=
    (copyMapFieldBlock 5 3 (fun b => [b])).seq
      ((checkExactPolyLenBlock c₁ k₁ 1 4 5).seq2 (passJump (k := 2) 0)
        ((wipeFieldsIrred 5 1).seq
          ((checkExactPolyLenBlock c₂ k₂ 1 3 4).seq2 (passJump (k := 2) 1)
            ((concat2Block 5 1 3).seq
              ((concat2Block 6 5 4).seq callEnd)))))
  let p_pkt := tripleEvalProg body
  let K_p := max (max (2 * k₁ + 4) (2 * k₂ + 4)) (10 * kt + 14)
  let C_in := (checkPolyLenCost c₁ k₁ + checkPolyLenCost c₂ k₂ + callProgCost e ct kt + 1000000) * 20 ^ K_p
  let C_p := (C_in + 200000) * 5 ^ K_p + 3
  have hp_spec : ∀ x u v : Word,
      let pkt := triplePacket x u v
      BinaryMachine.evaluate p_pkt pkt (bmClock C_p K_p pkt) =
        some (if u.length = c₁ * (x.length + 1) ^ k₁ then
          if v.length = c₂ * (x.length + 1) ^ k₂ then
            let ans := decide (BinaryMachine.evaluate p (x ++ u ++ v) (ct * (x.length + 1) ^ kt) = some true)
            if negate then !ans else ans
          else true
        else false) := by
    intro x u v pkt
    refine tripleEvalProg_bmClock body (by simp [body, copyMapFieldBlock_len_pos])
      (fun a b c => if b.length = c₁ * (a.length + 1) ^ k₁ then
        if c.length = c₂ * (a.length + 1) ^ k₂ then
          let ans := decide (BinaryMachine.evaluate p (a ++ b ++ c) (ct * (a.length + 1) ^ kt) = some true)
          if negate then !ans else ans
        else true
      else false) C_in K_p (by dsimp only [K_p]; omega) ?_ x u v
    intro prog base exits hInst pk a gv b c M h1 h2
    set S := pk.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hSp : ∀ d ≤ K_p, S ^ d ≤ S ^ K_p := fun d hd => pow_le_pow_mono (by omega) hd
    have hS1 : S ≤ S ^ K_p := self_le_pow (by omega) (by dsimp only [K_p]; omega)
    have hS2 : S ^ 2 ≤ S ^ K_p := hSp 2 (by dsimp only [K_p]; omega)
    have h1K : 1 ≤ S ^ K_p := Nat.one_le_pow K_p _ (by omega)
    have h1_20 : 1 ≤ 20 ^ K_p := Nat.one_le_pow K_p 20 (by omega)
    set ws0 := [pk, a, gv, b, c]
    have hfc0 : fieldsCost ws0 ≤ 4 * S := by simp only [ws0, fieldsCost, S, Nat.add_zero]; omega
    dsimp only [body] at hInst
    have i1 := hInst.seq_left (Or.inl (by decide))
    obtain ⟨iChk1, iN0, iR1⟩ := hInst.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws0 rfl (by simp [ws0]) (fun z => [z]) (fun _ => rfl) i1 M
    simp only [ws0, List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e1
    rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, checkExactPolyLenBlock_len_pos])] at e1
    have ht1_b : t1 ≤ 1000 * S ^ 2 := by
      have h5 : (fieldsCost ws0 + 10) ^ 2 ≤ (5 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [Nat.mul_pow] at h5; omega
    obtain ⟨t2, M2, ht2, e2⟩ := checkExactPolyLenBlock_exec c₁ k₁ [pk] [gv, b, c] a b rfl rfl rfl iChk1 M1
    have ht2_b : t2 ≤ checkPolyLenCost c₁ k₁ * 20 ^ K_p * S ^ K_p := by
      have h20 : (fieldsCost ([pk] ++ [a] ++ [gv, b, c]) + b.length + 10) ^ (2 * k₁ + 4) ≤ (20 * S) ^ K_p :=
        Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at hfc0 ⊢; omega) _)
          (pow_le_pow_mono (by omega) (by dsimp only [K_p]; omega))
      rw [Nat.mul_pow] at h20; rw [Nat.mul_assoc]; exact Nat.le_trans ht2 (Nat.mul_le_mul_left _ h20)
    have e12 := execComp e1 (by simpa only [ws0, List.append_assoc, List.cons_append, List.nil_append] using e2)
    have hC_exp : C_in * S ^ K_p = checkPolyLenCost c₁ k₁ * 20 ^ K_p * S ^ K_p +
        checkPolyLenCost c₂ k₂ * 20 ^ K_p * S ^ K_p + callProgCost e ct kt * 20 ^ K_p * S ^ K_p +
        1000000 * 20 ^ K_p * S ^ K_p := by dsimp only [C_in]; ring
    have h1M : 1000000 * S ^ K_p ≤ 1000000 * 20 ^ K_p * S ^ K_p := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1_20)
    by_cases hbu : b.length = c₁ * (a.length + 1) ^ k₁
    · simp only [hbu, ↓reduceIte, exits2_one] at e12 ⊢
      rw [entry_of_pos (by simp [wipeFieldsIrred_len_pos])] at e12
      have iW := iR1.seq_left (Or.inl (by decide))
      obtain ⟨iChk2, iAcc1, iR2⟩ := iR1.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
      obtain ⟨t3, M3, ht3, e3⟩ := wipeFieldsIrred_exec ws0 [b] rfl rfl iW [] M2
      rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, checkExactPolyLenBlock_len_pos])] at e3
      obtain ⟨t4, M4, ht4, e4⟩ := checkExactPolyLenBlock_exec c₂ k₂ [pk] [gv, b] a c rfl rfl rfl iChk2 M3
      have ht3_b : t3 ≤ 60 * S := by simp only [fieldsCost, Nat.add_zero] at ht3; omega
      have ht4_b : t4 ≤ checkPolyLenCost c₂ k₂ * 20 ^ K_p * S ^ K_p := by
        have h20 : (fieldsCost ([pk] ++ [a] ++ [gv, b]) + c.length + 10) ^ (2 * k₂ + 4) ≤ (20 * S) ^ K_p :=
          Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at hfc0 ⊢; omega) _)
            (pow_le_pow_mono (by omega) (by dsimp only [K_p]; omega))
        rw [Nat.mul_pow] at h20; rw [Nat.mul_assoc]; exact Nat.le_trans ht4 (Nat.mul_le_mul_left _ h20)
      have e14 := execComp e12 (execComp (by simpa only [ws0, List.append_assoc, List.cons_append, List.nil_append] using e3)
        (by simpa only [ws0, List.append_assoc, List.cons_append, List.nil_append] using e4))
      by_cases hcv : c.length = c₂ * (a.length + 1) ^ k₂
      · simp only [hcv, ↓reduceIte, exits2_one] at e14 ⊢
        rw [entry_of_pos (by simp [concat2Block_len_pos])] at e14
        have iCat1 := iR2.seq_left (Or.inl (by decide))
        have iCat2 := iR2.seq_right.seq_left (Or.inl (by decide))
        have iCE := iR2.seq_right.seq_right
        obtain ⟨t5, M5, ht5, e5⟩ := concat2Block_exec ws0 rfl (by simp [ws0]) (by simp [ws0]) iCat1 M4
        simp only [ws0, List.getElem_cons_succ, List.getElem_cons_zero] at e5
        set ws6 := ws0 ++ [a ++ b]
        obtain ⟨t6, M6, ht6, e6⟩ := concat2Block_exec ws6 (by simp [ws6, ws0]) (by simp [ws6, ws0]) (by simp [ws6, ws0]) iCat2 M5
        have hg5_6 : ws6[5]'(by simp [ws6, ws0]) = a ++ b := rfl
        have hg4_6 : ws6[4]'(by simp [ws6, ws0]) = c := rfl
        rw [hg5_6, hg4_6] at e6
        rw [exits1_app, entry_seq, entry_of_pos (concat2Block_len_pos _ _ _)] at e5
        have hposCE : 0 < callEnd.len := by dsimp only [callEnd]; split_ifs <;> simp [Block.seq2_len, callProgWithLenBlock_len_pos]
        rw [exits1_app, entry_of_pos hposCE] at e6
        have ht56 : t5 + t6 ≤ 50000 * S ^ 2 := by
          have h5sq : (fieldsCost ws0 + 10) ^ 2 ≤ (5 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h6sq : (fieldsCost ws6 + 10) ^ 2 ≤ (7 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [ws6, fieldsCost_append, fieldsCost, List.length_append, Nat.add_zero]; omega) 2
          rw [Nat.mul_pow] at h5sq h6sq; omega
        have e16 := execComp e14 (execComp (by simpa only [ws0, List.append_assoc, List.cons_append, List.nil_append] using e5)
          (by simpa only [ws6, ws0, List.append_assoc, List.cons_append, List.nil_append] using e6))
        have h20c : (fieldsCost ([pk] ++ a :: [gv, b, c, a ++ b]) + (a ++ b ++ c).length + 10) ^ (10 * kt + 14) ≤ (20 * S) ^ K_p :=
          Nat.le_trans (Nat.pow_le_pow_left (by simp only [ws0, fieldsCost, List.cons_append, List.nil_append, List.singleton_append, List.length_append, Nat.add_zero] at hfc0 ⊢; omega) _)
            (pow_le_pow_mono (by omega) (by dsimp only [K_p]; omega))
        rw [Nat.mul_pow] at h20c
        cases negate
        · dsimp only [callEnd] at iCE; simp only [Bool.false_eq_true, ↓reduceIte] at iCE ⊢
          obtain ⟨iC, iJ0, iJ1⟩ := iCE.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
          obtain ⟨t7, M7, ht7, e7⟩ := callProgWithLenBlock_exec e ct kt [pk] [gv, b, c, a ++ b] a (a ++ b ++ c) rfl rfl rfl iC M6
          rw [BinaryMachine.evalCode_encode] at e7
          have ht7_b : t7 ≤ callProgCost e ct kt * 20 ^ K_p * S ^ K_p := by rw [Nat.mul_assoc]; exact Nat.le_trans ht7 (Nat.mul_le_mul_left _ h20c)
          have e_pre := execComp e16 (by simpa only [ws0, List.cons_append, List.nil_append, List.append_assoc] using e7)
          rw [← List.append_assoc a b c] at e_pre
          by_cases hd : BinaryMachine.evaluate p (a ++ b ++ c) (ct * (a.length + 1) ^ kt) = some true
          · simp only [hd, decide_true, ↓reduceIte, exits2_one] at e_pre ⊢
            rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e_pre
            refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iJ1 _)⟩; omega
          · simp only [hd, decide_eq_false hd, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e_pre ⊢
            rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e_pre
            refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iJ0 _)⟩; omega
        · dsimp only [callEnd] at iCE; simp only [↓reduceIte] at iCE ⊢
          obtain ⟨iC, iJ0, iJ1⟩ := iCE.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
          obtain ⟨t7, M7, ht7, e7⟩ := callProgWithLenBlock_exec e ct kt [pk] [gv, b, c, a ++ b] a (a ++ b ++ c) rfl rfl rfl iC M6
          rw [BinaryMachine.evalCode_encode] at e7
          have ht7_b : t7 ≤ callProgCost e ct kt * 20 ^ K_p * S ^ K_p := by rw [Nat.mul_assoc]; exact Nat.le_trans ht7 (Nat.mul_le_mul_left _ h20c)
          have e_pre := execComp e16 (by simpa only [ws0, List.cons_append, List.nil_append, List.append_assoc] using e7)
          rw [← List.append_assoc a b c] at e_pre
          by_cases hd : BinaryMachine.evaluate p (a ++ b ++ c) (ct * (a.length + 1) ^ kt) = some true
          · simp only [hd, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, exits2_one] at e_pre ⊢
            rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e_pre
            refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iJ1 _)⟩; omega
          · simp only [hd, decide_eq_false hd, Bool.not_false, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e_pre ⊢
            rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e_pre
            refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iJ0 _)⟩; omega
      · simp only [hcv, ↓reduceIte, exits2_zero] at e14 ⊢
        rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e14
        refine ⟨_, [], _, ?_, execComp e14 (passJump_exec iAcc1 _)⟩; omega
    · simp only [hbu, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e12 ⊢
      rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e12
      refine ⟨_, [], _, ?_, execComp e12 (passJump_exec iN0 _)⟩; omega
  refine ⟨p_pkt, c₁, k₁, c₂, k₂, C_p, K_p, fun x => ?_⟩
  rw [hQ x]; constructor
  · rintro ⟨u, hu, hall⟩
    refine ⟨u, by omega, fun v _ => ?_⟩
    rw [hp_spec]; simp only [hu, ↓reduceIte]
    by_cases hv : v.length = c₂ * (x.length + 1) ^ k₂
    · simp only [hv, ↓reduceIte]; have h := hall v hv
      cases negate <;> simp_all
    · simp only [hv, ↓reduceIte]
  · rintro ⟨u, _, hall⟩
    have hu : u.length = c₁ * (x.length + 1) ^ k₁ := by
      by_contra hne
      have h0 := hall [] (Nat.zero_le _)
      rw [hp_spec] at h0; simp only [hne, ↓reduceIte] at h0; cases h0
    refine ⟨u, hu, fun v hv => ?_⟩
    have h0 := hall v (by omega)
    rw [hp_spec] at h0; simp only [hu, hv, ↓reduceIte] at h0
    cases negate <;> simp_all

set_option maxHeartbeats 2400000 in
/-- **Uniform `BinaryMachine` Ultimate Karp–Lipton Collapse `Σ₂^p ⊆ OM` (choice-free)**:
if `SATCertificate.satWord ∈ InPPoly`, then every physical `KannanTheorem.InBM_Sigma2P` language
belongs to `InBM_OM` over strictly uniform clocked `BinaryMachine.Program`s. -/
theorem inBM_Sigma2P_implies_inBM_OM_of_inPPoly_satWord {L : Word → Bool}
    (hS2 : KannanTheorem.InBM_Sigma2P L) (h_sat : InPPoly SATCertificate.satWord) :
    InBM_OM L := by
  rcases hS2 with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  exact inBM_Sigma2Packet_implies_inBM_OM_of_inPPoly_satWord
    (inBM_Sigma2Packet_of_raw_quant p c₁ k₁ c₂ k₂ ct kt false (fun x => by simpa using hp x)) h_sat

/-- **Uniform `BinaryMachine` Ultimate Karp–Lipton Collapse `Π₂^p ⊆ OM` (choice-free)**:
if `SATCertificate.satWord ∈ InPPoly`, then every physical `KannanTheorem.InBM_Pi2P` language
belongs to `InBM_OM`. -/
theorem inBM_Pi2P_implies_inBM_OM_of_inPPoly_satWord {L : Word → Bool}
    (hP2 : KannanTheorem.InBM_Pi2P L) (h_sat : InPPoly SATCertificate.satWord) :
    InBM_OM L := by
  rcases hP2 with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  have hcompl_S2 : InBM_Sigma2Packet (fun x => !L x) := by
    refine inBM_Sigma2Packet_of_raw_quant p c₁ k₁ c₂ k₂ ct kt true (fun x => ?_)
    simp only [Bool.not_eq_true', ↓reduceIte]
    constructor
    · intro hLf
      -- Choice-free finite search over `wordsOfLen (c₁ * (x.length + 1) ^ k₁)`!
      let bad (u : Word) : Bool :=
        (wordsOfLen (c₂ * (x.length + 1) ^ k₂)).all fun v =>
          !decide (BinaryMachine.evaluate p (x ++ u ++ v) (ct * (x.length + 1) ^ kt) = some true)
      cases hany : (wordsOfLen (c₁ * (x.length + 1) ^ k₁)).any bad with
      | true =>
          obtain ⟨u, hu_mem, hbad⟩ := List.any_eq_true.mp hany
          have hu := (mem_wordsOfLen_iff _ u).mp hu_mem
          refine ⟨u, hu, fun v hv => ?_⟩
          have hv_b := List.all_eq_true.mp hbad v ((mem_wordsOfLen_iff _ v).mpr hv)
          simpa using hv_b
      | false =>
          have hall : ∀ u, u.length = c₁ * (x.length + 1) ^ k₁ →
              ∃ v, v.length = c₂ * (x.length + 1) ^ k₂ ∧
                BinaryMachine.evaluate p (x ++ u ++ v) (ct * (x.length + 1) ^ kt) = some true := fun u hu => by
            have hnf : bad u = false := by
              cases hb : bad u with
              | false => rfl
              | true =>
                  have ht : (wordsOfLen (c₁ * (x.length + 1) ^ k₁)).any bad = true :=
                    List.any_eq_true.mpr ⟨u, (mem_wordsOfLen_iff _ u).mpr hu, hb⟩
                  rw [ht] at hany; cases hany
            simp only [bad, List.all_eq_false] at hnf
            obtain ⟨v, hv_mem, hnt⟩ := hnf
            exact ⟨v, (mem_wordsOfLen_iff _ v).mp hv_mem, by simpa using hnt⟩
          have hLx := (hp x).mpr hall
          rw [hLf] at hLx; exact Bool.noConfusion hLx
    · rintro ⟨u, hu, hall⟩
      cases hLx : L x with
      | false => rfl
      | true =>
          obtain ⟨v, hv, hev⟩ := (hp x).mp hLx u hu
          exact absurd hev (hall v hv)
  have hOM_compl := inBM_Sigma2Packet_implies_inBM_OM_of_inPPoly_satWord hcompl_S2 h_sat
  have hOM := inBM_OM_compl hOM_compl
  simpa only [Bool.not_not] using hOM

/-- **Inductive `PH` Collapse Step (`∃ u, L'(x, u) = false` with `L' ∈ InBM_OM` → `L ∈ InBM_OM`, choice-free)**:
collapses one existential quantifier over the complement of any `InBM_OM` language back into `InBM_OM`
under `InPPoly satWord`. -/
private theorem inBM_exists_compl_OM_implies_inBM_OM {L L' : Word → Bool} {c d : Nat}
    (hOM : InBM_OM L')
    (hL : ∀ x : Word, L x = true ↔ ∃ u : Word, u.length = c * (x.length + 1) ^ d ∧ L' (pairPacket x u) = false)
    (h_sat : InPPoly SATCertificate.satWord) :
    InBM_OM L := by
  rcases hOM with ⟨_, p_T, cg, kg, cv, kv, _, _, ct, kt, hOM'⟩
  -- Express `L` in `InBM_Sigma2Packet` via `U = pairPacket u v` and `g'`!
  -- Tape inside `tripleEvalProg`: `[pk, x, Ug, U, g']`
  -- Unpack `U = pairPacket u v`, check `|u| = c * (|x| + 1)^d`, build `y = pairPacket x u`,
  -- check `|v| ≤ cv * (|y| + 1)^kv`, check `|g'| ≤ cg * (|y| + 1)^kg` (if not, return `true`!),
  -- call `p_T (triplePacket y g' v)` and NEGATE!
  -- Fields: 0:pk, 1:x, 2:Ug, 3:U, 4:g', 5:U_c, 6:u, 7:v, 8:u_c, 9:y=pairPacket x u, 10:v_c, 11:g'_c
  let body : Block 2 :=
    (copyMapFieldBlock 5 3 (fun b => [b])).seq
      ((unpackPairRelocBlock 5).seq2 (passJump (k := 2) 0)
        ((copyMapFieldBlock 8 6 (fun b => [b])).seq
          ((checkExactPolyLenBlock c d 1 7 8).seq2 (passJump (k := 2) 0)
            ((buildPairFieldBlock 9 1 6).seq
              ((copyMapFieldBlock 10 7 (fun b => [b])).seq
                ((checkPolyLenBlock cv kv 9 1 10).seq2 (passJump (k := 2) 0)
                  ((copyMapFieldBlock 11 4 (fun b => [b])).seq
                    ((checkPolyLenBlock cg kg 9 2 11).seq2 (passJump (k := 2) 1)
                      ((packTripleCallBlock p_T ct kt false 12 9 4 7).seq2
                        (passJump (k := 2) 1) (passJump (k := 2) 0))))))))))
  let p_step := tripleEvalProg body
  let K_s := max (max (max 3 (2 * d + 4)) (max (2 * kv + 4) (2 * kg + 4))) (10 * kt + 14)
  let C_in := (checkPolyLenCost c d + checkPolyLenCost cv kv + checkPolyLenCost cg kg +
    packTripleCallCost p_T ct kt + 20000000) * 30 ^ K_s
  let C_s := (C_in + 200000) * 5 ^ K_s + 3
  have hp_spec : ∀ x U g' : Word,
      let pkt := triplePacket x U g'
      BinaryMachine.evaluate p_step pkt (bmClock C_s K_s pkt) =
        some (match unpackPairProof U with
          | some (u, v) =>
              if u.length = c * (x.length + 1) ^ d then
                let y := pairPacket x u
                if v.length ≤ cv * (y.length + 1) ^ kv then
                  if g'.length ≤ cg * (y.length + 1) ^ kg then
                    !decide (BinaryMachine.evaluate p_T (triplePacket y g' v) (bmClock ct kt (triplePacket y g' v)) = some true)
                  else true
                else false
              else false
          | none => false) := by
    intro x U g' pkt
    refine tripleEvalProg_bmClock body (by simp [body, copyMapFieldBlock_len_pos])
      (fun a b c' => match unpackPairProof b with
        | some (u, v) =>
            if u.length = c * (a.length + 1) ^ d then
              let y := pairPacket a u
              if v.length ≤ cv * (y.length + 1) ^ kv then
                if c'.length ≤ cg * (y.length + 1) ^ kg then
                  !decide (BinaryMachine.evaluate p_T (triplePacket y c' v) (bmClock ct kt (triplePacket y c' v)) = some true)
                else true
              else false
            else false
        | none => false) C_in K_s (by dsimp only [K_s]; omega) ?_ x U g'
    intro prog base exits hInst pk a gv b c' M h1 h2
    set S := pk.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hSp : ∀ r ≤ K_s, S ^ r ≤ S ^ K_s := fun r hr => pow_le_pow_mono (by omega) hr
    have hS2 : S ^ 2 ≤ S ^ K_s := hSp 2 (by dsimp only [K_s]; omega)
    have hS3 : S ^ 3 ≤ S ^ K_s := hSp 3 (by dsimp only [K_s]; omega)
    have h1K : 1 ≤ S ^ K_s := Nat.one_le_pow K_s _ (by omega)
    have h1_30 : 1 ≤ 30 ^ K_s := Nat.one_le_pow K_s 30 (by omega)
    set ws0 := [pk, a, gv, b, c']
    have hfc0 : fieldsCost ws0 ≤ 4 * S := by simp only [ws0, fieldsCost, S, Nat.add_zero]; omega
    have hC_exp : C_in * S ^ K_s = checkPolyLenCost c d * 30 ^ K_s * S ^ K_s +
        checkPolyLenCost cv kv * 30 ^ K_s * S ^ K_s + checkPolyLenCost cg kg * 30 ^ K_s * S ^ K_s +
        packTripleCallCost p_T ct kt * 30 ^ K_s * S ^ K_s + 20000000 * 30 ^ K_s * S ^ K_s := by
      dsimp only [C_in]; simp only [Nat.add_mul]
    have h10M : 20000000 * S ^ K_s ≤ 20000000 * 30 ^ K_s * S ^ K_s := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1_30)
    dsimp only [body] at hInst
    have i1 := hInst.seq_left (Or.inl (by decide))
    obtain ⟨iU, iN0, iR1⟩ := hInst.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    obtain ⟨t1, M1, ht1, e1⟩ := copyMapFieldBlock_exec ws0 rfl (by simp [ws0]) (fun z => [z]) (fun _ => rfl) i1 M
    simp only [ws0, List.getElem_cons_succ, List.getElem_cons_zero, flatMap_id_word] at e1
    rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e1
    have ht1_b : t1 ≤ 1000 * S ^ 2 := by
      have h5 : (fieldsCost ws0 + 10) ^ 2 ≤ (5 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [Nat.mul_pow] at h5; omega
    have hu := unpackPairRelocBlock_exec ws0 rfl iU b M1
    have hSu : (fieldsCost ws0 + b.length + 10) ^ 3 ≤ (6 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    rw [Nat.mul_pow] at hSu
    cases hup : unpackPairProof b with
    | none =>
        rw [hup] at hu; obtain ⟨t2, M2, ht2, e2⟩ := hu
        rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e2
        refine ⟨_, [], _, ?_, execComp e1 (execComp e2 (passJump_exec iN0 _))⟩; omega
    | some uv =>
        rcases uv with ⟨u, v⟩; rw [hup] at hu; obtain ⟨hb_eq, t2, M2, ht2, e2⟩ := hu
        have huv : u.length + v.length ≤ b.length := by rw [hb_eq, pairProof_length]; omega
        rw [exits2_one, entry_of_pos (by simp [Block.seq_len, copyMapFieldBlock_len_pos])] at e2
        have iCu := iR1.seq_left (Or.inl (by decide))
        obtain ⟨iChku, iN1, iR2⟩ := iR1.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        set ws8 := ws0 ++ [b, u, v]
        have hfc8 : fieldsCost ws8 ≤ 8 * S := by simp only [ws8, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
        obtain ⟨t3, M3, ht3, e3⟩ := copyMapFieldBlock_exec ws8 (by simp [ws8, ws0]) (by simp [ws8, ws0]) (fun z => [z]) (fun _ => rfl) iCu M2
        have hg6 : ws8[6]'(by simp [ws8, ws0]) = u := rfl
        rw [hg6, flatMap_id_word, exits1_app, entry_of_pos (by simp [Block.seq2_len, checkExactPolyLenBlock_len_pos])] at e3
        have ht3_b : t3 ≤ 4000 * S ^ 2 := by
          have h9 : (fieldsCost ws8 + 10) ^ 2 ≤ (9 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          rw [Nat.mul_pow] at h9; omega
        obtain ⟨t4, M4, ht4, e4⟩ := checkExactPolyLenBlock_exec c d [pk] [gv, b, c', b, u, v] a u rfl rfl rfl iChku M3
        have ht4_b : t4 ≤ checkPolyLenCost c d * 30 ^ K_s * S ^ K_s := by
          have h30 : (fieldsCost ([pk] ++ [a] ++ [gv, b, c', b, u, v]) + u.length + 10) ^ (2 * d + 4) ≤ (30 * S) ^ K_s :=
            Nat.le_trans (Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at hfc8 ⊢; omega) _)
              (pow_le_pow_mono (by omega) (by dsimp only [K_s]; omega))
          rw [Nat.mul_pow] at h30; rw [Nat.mul_assoc]; exact Nat.le_trans ht4 (Nat.mul_le_mul_left _ h30)
        have e14 := execComp e1 (execComp (by simpa only [ws8, List.append_assoc] using e2)
          (execComp e3 (by simpa only [ws8, ws0, List.append_assoc, List.cons_append, List.nil_append] using e4)))
        by_cases hule : u.length = c * (a.length + 1) ^ d
        · simp only [hule, ↓reduceIte, exits2_one] at e14 ⊢
          rw [entry_of_pos (by simp [Block.seq_len, buildPairFieldBlock_len_pos])] at e14
          have iY := iR2.seq_left (Or.inl (by decide)); have iCv := iR2.seq_right.seq_left (Or.inl (by decide))
          obtain ⟨iChkv, iN2, iR3⟩ := iR2.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
          set ws9 := ws8 ++ [u]
          obtain ⟨t5, M5, ht5, e5⟩ := buildPairFieldBlock_exec ws9 (by simp [ws9, ws8, ws0]) (by simp [ws9, ws8, ws0]) (by simp [ws9, ws8, ws0]) iY M4
          have hg1_9 : ws9[1]'(by simp [ws9, ws8, ws0]) = a := rfl; have hg6_9 : ws9[6]'(by simp [ws9, ws8, ws0]) = u := rfl
          rw [hg1_9, hg6_9] at e5
          set y := pairPacket a u; have hy_len : y.length ≤ 3 * S := by simp only [y, pairPacket, pairProof_length]; omega
          set ws10 := ws9 ++ [y]
          have hfc10 : fieldsCost ws10 ≤ 15 * S := by simp only [ws10, ws9, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
          obtain ⟨t6, M6, ht6, e6⟩ := copyMapFieldBlock_exec ws10 (by simp [ws10, ws9, ws8, ws0]) (by simp [ws10, ws9, ws8, ws0]) (fun z => [z]) (fun _ => rfl) iCv M5
          have hg7_10 : ws10[7]'(by simp [ws10, ws9, ws8, ws0]) = v := rfl; rw [hg7_10, flatMap_id_word] at e6
          rw [exits1_app, entry_seq, entry_of_pos (copyMapFieldBlock_len_pos _ _ _)] at e5
          rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, checkPolyLenBlock_len_pos])] at e6
          have ht56 : t5 + t6 ≤ 6000000 * S ^ 2 := by
            have h9sq : (fieldsCost ws9 + 10) ^ 2 ≤ (12 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [ws9, fieldsCost_append, fieldsCost, Nat.add_zero]; omega) 2
            have h10sq : (fieldsCost ws10 + 10) ^ 2 ≤ (16 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            rw [Nat.mul_pow] at h9sq h10sq; omega
          obtain ⟨t7, M7, ht7, e7⟩ := checkPolyLenBlock_exec cv kv ws9 [] y v (by simp [ws9, ws8, ws0]) rfl (by simp [ws9, ws8, ws0]) iChkv M6
          have ht7_b : t7 ≤ checkPolyLenCost cv kv * 30 ^ K_s * S ^ K_s := by
            have h30 : (fieldsCost (ws9 ++ [y] ++ []) + v.length + 10) ^ (2 * kv + 4) ≤ (30 * S) ^ K_s :=
              Nat.le_trans (Nat.pow_le_pow_left (by simp only [ws10, fieldsCost_append, fieldsCost, Nat.add_zero] at hfc10 ⊢; omega) _)
                (pow_le_pow_mono (by omega) (by dsimp only [K_s]; omega))
            rw [Nat.mul_pow] at h30; rw [Nat.mul_assoc]; exact Nat.le_trans ht7 (Nat.mul_le_mul_left _ h30)
          have e17 := execComp e14 (execComp (by simpa only [ws9, ws8, ws0, List.append_assoc, List.cons_append, List.nil_append] using e5)
            (execComp e6 (by simpa only [ws10, ws9, ws8, ws0, List.append_assoc, List.cons_append, List.nil_append] using e7)))
          by_cases hvle : v.length ≤ cv * (y.length + 1) ^ kv
          · simp only [hvle, ↓reduceIte, exits2_one] at e17 ⊢
            rw [entry_of_pos (by simp [Block.seq_len, copyMapFieldBlock_len_pos])] at e17
            have iCg := iR3.seq_left (Or.inl (by decide))
            obtain ⟨iChkg, iAcc1, iCall⟩ := iR3.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
            set ws11 := ws10 ++ [v]
            obtain ⟨t8, M8, ht8, e8⟩ := copyMapFieldBlock_exec ws11 (by simp [ws11, ws10, ws9, ws8, ws0]) (by simp [ws11, ws10, ws9, ws8, ws0]) (fun z => [z]) (fun _ => rfl) iCg M7
            have hg4_11 : ws11[4]'(by simp [ws11, ws10, ws9, ws8, ws0]) = c' := rfl
            rw [hg4_11, flatMap_id_word, exits1_app, entry_of_pos (by simp [Block.seq2_len, checkPolyLenBlock_len_pos])] at e8
            have ht8_b : t8 ≤ 20000 * S ^ 2 := by
              have h18 : (fieldsCost ws11 + 10) ^ 2 ≤ (18 * S) ^ 2 := Nat.pow_le_pow_left (by simp only [ws11, fieldsCost_append, fieldsCost, Nat.add_zero]; omega) 2
              rw [Nat.mul_pow] at h18; omega
            obtain ⟨t9, M9, ht9, e9⟩ := checkPolyLenBlock_exec cg kg ws9 [v] y c' (by simp [ws9, ws8, ws0]) rfl (by simp [ws9, ws8, ws0]) iChkg M8
            have ht9_b : t9 ≤ checkPolyLenCost cg kg * 30 ^ K_s * S ^ K_s := by
              have h30 : (fieldsCost (ws9 ++ [y] ++ [v]) + c'.length + 10) ^ (2 * kg + 4) ≤ (30 * S) ^ K_s :=
                Nat.le_trans (Nat.pow_le_pow_left (by simp only [ws10, fieldsCost_append, fieldsCost, Nat.add_zero] at hfc10 ⊢; omega) _)
                  (pow_le_pow_mono (by omega) (by dsimp only [K_s]; omega))
              rw [Nat.mul_pow] at h30; rw [Nat.mul_assoc]; exact Nat.le_trans ht9 (Nat.mul_le_mul_left _ h30)
            have e19 := execComp e17 (execComp (by simpa only [ws11, ws10, ws9, ws8, ws0, List.append_assoc, List.cons_append, List.nil_append] using e8)
              (by simpa only [ws11, ws10, ws9, ws8, ws0, List.append_assoc, List.cons_append, List.nil_append] using e9))
            by_cases hgle : c'.length ≤ cg * (y.length + 1) ^ kg
            · simp only [hgle, ↓reduceIte, exits2_one] at e19 ⊢
              rw [entry_of_pos (by simp [Block.seq2_len, packTripleCallBlock_len_pos])] at e19
              obtain ⟨iTr, iNeg0, iNeg1⟩ := iCall.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
              set ws12 := ws11 ++ [c']
              obtain ⟨t10, M10, ht10, e10⟩ := packTripleCallBlock_exec p_T ct kt false ws12
                (by simp [ws12, ws11, ws10, ws9, ws8, ws0]) (by simp [ws12, ws11, ws10, ws9, ws8, ws0])
                (by simp [ws12, ws11, ws10, ws9, ws8, ws0]) (by simp [ws12, ws11, ws10, ws9, ws8, ws0]) iTr M9
              have hg9_12 : ws12[9]'(by simp [ws12, ws11, ws10, ws9, ws8, ws0]) = y := rfl
              have hg4_12 : ws12[4]'(by simp [ws12, ws11, ws10, ws9, ws8, ws0]) = c' := rfl
              have hg7_12 : ws12[7]'(by simp [ws12, ws11, ws10, ws9, ws8, ws0]) = v := rfl
              rw [hg9_12, hg4_12, hg7_12] at e10; simp only [Bool.false_eq_true, ↓reduceIte] at e10
              have ht10_b : t10 ≤ packTripleCallCost p_T ct kt * 30 ^ K_s * S ^ K_s := by
                have h30 : (fieldsCost ws12 + 10) ^ (10 * kt + 14) ≤ (30 * S) ^ K_s :=
                  Nat.le_trans (Nat.pow_le_pow_left (by simp only [ws12, ws11, fieldsCost_append, fieldsCost, Nat.add_zero]; omega) _)
                    (pow_le_pow_mono (by omega) (by dsimp only [K_s]; omega))
                rw [Nat.mul_pow] at h30; rw [Nat.mul_assoc]; exact Nat.le_trans ht10 (Nat.mul_le_mul_left _ h30)
              have e_pre := execComp e19 (by simpa only [ws12, ws11, ws10, ws9, ws8, ws0, List.append_assoc, List.cons_append, List.nil_append] using e10)
              by_cases hev : BinaryMachine.evaluate p_T (triplePacket y c' v) (bmClock ct kt (triplePacket y c' v)) = some true
              · simp only [hev, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, exits2_one] at e_pre ⊢
                rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e_pre
                refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iNeg1 _)⟩; omega
              · simp only [hev, ↓reduceIte, exits2_zero] at e_pre
                simp only [decide_eq_false hev, Bool.not_false, ↓reduceIte]
                rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e_pre
                refine ⟨_, [], _, ?_, execComp e_pre (passJump_exec iNeg0 _)⟩; omega
            · simp only [hgle, ↓reduceIte, exits2_zero] at e19 ⊢
              rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e19
              refine ⟨_, [], _, ?_, execComp e19 (passJump_exec iAcc1 _)⟩; omega
          · simp only [hvle, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e17 ⊢
            rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e17
            refine ⟨_, [], _, ?_, execComp e17 (passJump_exec iN2 _)⟩; omega
        · simp only [hule, ↓reduceIte, exits2_zero, Bool.false_eq_true] at e14 ⊢
          rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e14
          refine ⟨_, [], _, ?_, execComp e14 (passJump_exec iN1 _)⟩; omega
  -- Show `InBM_Sigma2Packet L` and apply `inBM_Sigma2Packet_implies_inBM_OM_of_inPPoly_satWord`!
  let B_y := 2 + c + 3
  let K_y := d + 1
  let C_U := 2 * c + cv * B_y ^ kv + 2
  let K_U := max d (K_y * kv)
  let C_G := cg * B_y ^ kg
  let K_G := K_y * kg
  have hS2Pkt : InBM_Sigma2Packet L := by
    refine ⟨p_step, C_U, K_U, C_G, K_G, C_s, K_s, fun x => ?_⟩
    rw [hL x]
    have hy_bnd : ∀ u : Word, u.length = c * (x.length + 1) ^ d → (pairPacket x u).length + 1 ≤ B_y * (x.length + 1) ^ K_y := by
      intro u hu
      have h1 : (x.length + 1) ^ d ≤ (x.length + 1) ^ K_y := pow_le_pow_mono (by omega) (by dsimp only [K_y]; omega)
      have h2 : x.length + 1 ≤ (x.length + 1) ^ K_y := self_le_pow (by omega) (by dsimp only [K_y]; omega)
      have h3 : 1 ≤ (x.length + 1) ^ K_y := Nat.one_le_pow _ _ (by omega)
      have hB : B_y * (x.length + 1) ^ K_y = 2 * (x.length + 1) ^ K_y + c * (x.length + 1) ^ K_y + 3 * (x.length + 1) ^ K_y := by dsimp only [B_y]; ring
      have hc := Nat.mul_le_mul_left c h1
      simp only [pairPacket, pairProof_length, hu]; omega
    constructor
    · rintro ⟨u, hu, hL'f⟩
      set y := pairPacket x u
      obtain ⟨_, v, _, hv, hsp⟩ := hOM' y.length
      have hv_bnd : v.length ≤ cv * B_y ^ kv * (x.length + 1) ^ (K_y * kv) := by
        have hp := Nat.pow_le_pow_left (hy_bnd u hu) kv; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
        exact Nat.le_trans hv (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cv hp)
      have hU_len : (pairPacket u v).length ≤ C_U * (x.length + 1) ^ K_U := by
        have h1 : (x.length + 1) ^ d ≤ (x.length + 1) ^ K_U := pow_le_pow_mono (by omega) (Nat.le_max_left _ _)
        have h2 : (x.length + 1) ^ (K_y * kv) ≤ (x.length + 1) ^ K_U := pow_le_pow_mono (by omega) (Nat.le_max_right _ _)
        have h3 : 1 ≤ (x.length + 1) ^ K_U := Nat.one_le_pow _ _ (by omega)
        have hU : C_U * (x.length + 1) ^ K_U = 2 * (c * (x.length + 1) ^ K_U) + (cv * B_y ^ kv) * (x.length + 1) ^ K_U + 2 * (x.length + 1) ^ K_U := by dsimp only [C_U]; ring
        have hc := Nat.mul_le_mul_left c h1; have hcv := Nat.mul_le_mul_left (cv * B_y ^ kv) h2
        simp only [pairPacket, pairProof_length, hu]; omega
      refine ⟨pairPacket u v, hU_len, fun g' _ => ?_⟩
      rw [hp_spec, unpackPairProof_pairProof]; dsimp only
      simp only [y] at hv
      simp only [hu, hv, ↓reduceIte]
      by_cases hgle : g'.length ≤ cg * ((pairPacket x u).length + 1) ^ kg
      · simp only [hgle, ↓reduceIte]; rw [(hsp y rfl).2.2 hL'f g' hgle]; rfl
      · simp only [hgle, ↓reduceIte]
    · rintro ⟨U, _, hall⟩
      have h0 := hall [] (Nat.zero_le _)
      rw [hp_spec] at h0
      cases hup : unpackPairProof U with
      | none => rw [hup] at h0; cases h0
      | some uv =>
          rcases uv with ⟨u, v⟩; rw [hup] at h0; dsimp only at h0
          by_cases hu : u.length = c * (x.length + 1) ^ d
          · simp only [hu, ↓reduceIte] at h0
            by_cases hv : v.length ≤ cv * ((pairPacket x u).length + 1) ^ kv
            · refine ⟨u, hu, ?_⟩
              cases hLy : L' (pairPacket x u) with
              | false => rfl
              | true =>
                  obtain ⟨g, _, hg, _, hsp⟩ := hOM' (pairPacket x u).length
                  have hg_bnd : g.length ≤ C_G * (x.length + 1) ^ K_G := by
                    have hp := Nat.pow_le_pow_left (hy_bnd u hu) kg; rw [Nat.mul_pow, ← Nat.pow_mul] at hp
                    exact Nat.le_trans hg (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cg hp)
                  have hgg := hall g hg_bnd
                  rw [hp_spec, hup] at hgg; dsimp only at hgg
                  simp only [hu, hv, hg, ↓reduceIte, (hsp (pairPacket x u) rfl).2.1 hLy v hv] at hgg
                  cases hgg
            · simp only [hv, ↓reduceIte] at h0; cases h0
          · simp only [hu, ↓reduceIte] at h0; cases h0
  exact inBM_Sigma2Packet_implies_inBM_OM_of_inPPoly_satWord hS2Pkt h_sat

/-- **Uniform `BinaryMachine` Full Polynomial Hierarchy Collapse `PH ⊆ OM` (choice-free)**:
if `SATCertificate.satWord ∈ InPPoly`, then every level `InBM_SigmaK k L` (and therefore the
entire uniform polynomial hierarchy `InBM_PH`) collapses into `InBM_OM`. -/
theorem inBM_PH_implies_inBM_OM_of_inPPoly_satWord {L : Word → Bool}
    (hPH : InBM_PH L) (h_sat : InPPoly SATCertificate.satWord) :
    InBM_OM L := by
  obtain ⟨k, hk⟩ := hPH
  induction k generalizing L with
  | zero => exact inBM_ONP_implies_inBM_OM (inP_implies_inBM_ONP hk)
  | succ k ih =>
      cases k with
      | zero => exact inBM_ONP_implies_inBM_OM (inNP_implies_inBM_ONP_of_inPPoly_satWord hk h_sat)
      | succ k =>
          cases k with
          | zero => exact inBM_Sigma2P_implies_inBM_OM_of_inPPoly_satWord hk h_sat
          | succ k =>
              rcases hk with ⟨L', c, d, hL', hiff⟩
              exact inBM_exists_compl_OM_implies_inBM_OM (ih hL') hiff h_sat

/-- **Master Theorem — Uniform `BinaryMachine` Ultimate Karp–Lipton Collapse to `InBM_OM` (choice-free)**:
if `SATCertificate.satWord ∈ InPPoly`, then:
1. `SATCertificate.satWord ∈ InBM_ONP` and `SATCertificate.satWord ∈ InBM_OM`,
2. `SATCertificate.InNP ⊆ InBM_ONP`,
3. `KannanTheorem.InBM_Sigma2P ⊆ InBM_OM` and `KannanTheorem.InBM_Pi2P ⊆ InBM_OM`, and
4. `InBM_PH ⊆ InBM_OM` (full polynomial hierarchy collapse into uniform clocked `BinaryMachine` `OM`). -/
theorem uniform_bm_ultimate_karp_lipton_collapse_to_OM (h_sat : InPPoly SATCertificate.satWord) :
    InBM_ONP SATCertificate.satWord ∧
    InBM_OM SATCertificate.satWord ∧
    (∀ L : Word → Bool, SATCertificate.InNP L → InBM_ONP L) ∧
    (∀ L : Word → Bool, KannanTheorem.InBM_Sigma2P L → InBM_OM L) ∧
    (∀ L : Word → Bool, KannanTheorem.InBM_Pi2P L → InBM_OM L) ∧
    (∀ L : Word → Bool, InBM_PH L → InBM_OM L) :=
  ⟨satWord_inBM_ONP_of_inPPoly h_sat,
   inBM_ONP_implies_inBM_OM (satWord_inBM_ONP_of_inPPoly h_sat),
   fun _ h => inNP_implies_inBM_ONP_of_inPPoly_satWord h h_sat,
   fun _ h => inBM_Sigma2P_implies_inBM_OM_of_inPPoly_satWord h h_sat,
   fun _ h => inBM_Pi2P_implies_inBM_OM_of_inPPoly_satWord h h_sat,
   fun _ h => inBM_PH_implies_inBM_OM_of_inPPoly_satWord h h_sat⟩

end UniformCollapse

end UltimateKarpLiptonCollapse

/-! ## Section 5: Uniform `P/poly` Ceiling, Constructive Finite-Window Dichotomy, and Synthesis -/

section PPolyCeilingAndDichotomy

/-! ## Section 5: Constructive Zero-`LEM` Finite-Window Dichotomy, Uniform `P/poly` Ceiling, and Synthesis -/

section DichotomyAndCeiling

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FramedCallLayout
open PNP.SATCertificate
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems

/-! ### Hardwired `BinaryMachine` Tableau Circuits & Uniform `P/poly` Ceiling -/

/-- Hardwire a fixed trailing bitstring `tail` into an `(n + |tail|)`-input `SATCertificate` DAG,
yielding a pure well-formed `n`-input `OracleCircuit.Circuit`. -/
def hardwireDagCircuit (n : Nat) (tail : Word) (gs : List BGate) (out : Nat) : OracleCircuit.Circuit :=
  ⟨n, (List.range n).map OracleCircuit.Gate.input ++
      tail.map (fun b => if b then OracleCircuit.Gate.verum else OracleCircuit.Gate.falsum) ++
      gs.reverse.map bGateToGate, out⟩

private theorem evalGates_const_bits (z acc : Word) :
    ∀ bs : Word,
      OracleCircuit.evalGates emptyOracle z
        (bs.map fun b => if b then OracleCircuit.Gate.verum else OracleCircuit.Gate.falsum) acc =
        acc ++ bs
  | [] => by simp [OracleCircuit.evalGates]
  | b :: bs => by
      cases b <;> simp [OracleCircuit.evalGates, OracleCircuit.Gate.eval, evalGates_const_bits, List.append_assoc]

private theorem evalGates_dagRev_any (z init : Word) :
    ∀ gs : List BGate,
      OracleCircuit.evalGates emptyOracle z (gs.reverse.map bGateToGate) init =
        SATCertificate.evalDAG init gs
  | [] => rfl
  | g :: gs => by
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        OracleCircuit.evalGates_append, evalGates_dagRev_any z init gs,
        OracleCircuit.evalGates, SATCertificate.evalDAG]
      rcases g with ⟨op, _, _⟩; rcases op with _ | _ | _ | _ <;> rfl

private theorem hardwireDagCircuit_evalPure (n : Nat) (tail : Word) (gs : List BGate) (out : Nat)
    (z : Word) (hz : z.length = n) :
    evalPure (hardwireDagCircuit n tail gs out) z =
      SATCertificate.wireVal (SATCertificate.evalDAG (z ++ tail) gs) out := by
  have hinp : OracleCircuit.evalGates emptyOracle z ((List.range n).map OracleCircuit.Gate.input) [] = z := by
    rw [OracleCircuit.evalGates_inputs, ← hz]; exact OracleCircuit.lookup_range z
  simp only [evalPure, OracleCircuit.evaluate, hardwireDagCircuit, OracleCircuit.evalGates_append,
    hinp, evalGates_const_bits, evalGates_dagRev_any]; rfl

private theorem hardwireDagCircuit_wellFormed {n : Nat} {tail : Word} {gs : List BGate} {out : Nat}
    (hwf : SATCertificate.wfDAG (n + tail.length) gs) (hout : out < n + tail.length + gs.length) :
    (hardwireDagCircuit n tail gs out).WellFormed := by
  have hwf_rev : ∀ (gs' : List BGate), SATCertificate.wfDAG (n + tail.length) gs' →
      ∀ (j : Nat) (hj : j < gs'.length),
        (bGateToGate (gs'.reverse[j]'(by simp; exact hj))).valid n (n + tail.length + j) = true := by
    intro gs'; induction gs' with
    | nil => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | cons g tl ih =>
        rintro ⟨hwf_tl, hwf_g⟩ j hj
        simp only [List.reverse_cons]
        by_cases hlt : j < tl.length
        · rw [List.getElem_append_left (by simp; exact hlt)]; exact ih hwf_tl j hlt
        · obtain rfl : j = tl.length := by simp at hj; omega
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_reverse, Nat.sub_self, List.getElem_singleton]
          rcases g with ⟨op, u, v⟩; rcases op with _ | _ | _ | _
          · rfl
          · rfl
          · exact decide_eq_true hwf_g
          · exact decide_eq_true hwf_g
  refine ⟨by simp [hardwireDagCircuit]; omega, fun ⟨i, hi⟩ => ?_⟩
  simp only [hardwireDagCircuit, List.length_append, List.length_map, List.length_range, List.length_reverse] at hi ⊢
  by_cases h1 : i < n
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; exact h1)]
    simp [OracleCircuit.Gate.valid, h1]
  · by_cases h2 : i < n + tail.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map]
      cases tail[i - n]'(by omega) <;> rfl
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_map, List.length_range, List.getElem_map]
      have hsub : i - (n + tail.length) < gs.length := by omega
      have hvalid := hwf_rev gs hwf (i - (n + tail.length)) hsub
      simpa only [Nat.add_sub_of_le (Nat.not_lt.mp h2)] using hvalid

private theorem pure_circuit_encode_le (C : OracleCircuit.Circuit) (hwfC : C.WellFormed)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) :
    (OracleCircuit.encode C).length ≤ 8 * (C.varCount + C.gates.length + 1) ^ 2 := by
  set n := C.varCount; set N := n + C.gates.length
  have hgb : ∀ g ∈ C.gates, (OracleCircuit.encodeGate g).length ≤ 5 * (N + 1) := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hval := hwfC.2 ⟨i, hi⟩; have hno := hpure C.gates[i] (List.getElem_mem hi)
    cases hgi : C.gates[i] with
    | falsum | verum => simp [OracleCircuit.encodeGate]; omega
    | input u | neg u | conj u v =>
        rw [hgi] at hval; simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hval
        simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil, OracleCircuit.unary_length]
        omega
    | oracle us => exact absurd hgi (hno us)
  have hfm : ∀ xs : List OracleCircuit.Gate, (∀ g ∈ xs, (OracleCircuit.encodeGate g).length ≤ 5 * (N + 1)) →
      (OracleCircuit.encodeGates xs).length ≤ xs.length * (5 * (N + 1)) := fun xs => by
    induction xs with
    | nil => intro _; exact Nat.zero_le _
    | cons a tl ih =>
        intro h; rw [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
        rw [OracleCircuit.encodeGates] at h1
        have h2 := h a (List.mem_cons_self ..)
        omega
  have henc := hfm C.gates hgb
  have hsq : C.gates.length * (5 * (N + 1)) ≤ 5 * (N + 1) ^ 2 := by
    simpa only [Nat.pow_two, Nat.mul_left_comm] using Nat.mul_le_mul_right (5 * (N + 1)) (Nat.le_succ_of_le (Nat.le_add_left C.gates.length n))
  have h1sq : N + 1 ≤ (N + 1) ^ 2 := self_le_pow (by omega) (by decide)
  have hout' := hwfC.1
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length]; omega

private theorem hardwireDagCircuit_pure (n : Nat) (tail : Word) (gs : List BGate) (out : Nat) :
    ∀ g ∈ (hardwireDagCircuit n tail gs out).gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
  intro g hg us heq; simp only [hardwireDagCircuit, List.mem_append, List.mem_map] at hg
  rcases hg with (⟨_, _, h⟩ | ⟨b, _, h⟩) | ⟨⟨op, _, _⟩, _, h⟩
  · rw [heq] at h; cases h
  · cases b <;> (rw [heq] at h; cases h)
  · rcases op with _ | _ | _ | _ <;> (rw [heq] at h; cases h)

/-- Uniform-to-nonuniform compilation of any clocked `BinaryMachine.Program` with an oblivious
tail `tail` on `pairPacket x tail` into a polynomial-size pure well-formed circuit slice. -/
private theorem bm_pairPacket_slice_circuit (p : BinaryMachine.Program) (c_w k_w c_t k_t : Nat) :
    ∃ C_g K_g : Nat, ∀ (n : Nat) (tail : Word), tail.length ≤ c_w * (n + 1) ^ k_w →
      ∃ C : OracleCircuit.Circuit, C.gates.length ≤ C_g * (n + 1) ^ K_g ∧
        C.WellFormed ∧ C.varCount = n ∧ (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
        ∀ x : Word, x.length = n →
          evalPure C x = decide (BinaryMachine.evaluate p (pairPacket x tail) (bmClock c_t k_t (pairPacket x tail)) = some true) := by
  let A_q := 2 + c_w + 3
  let K_q := k_w + 1
  let B_T := c_t * A_q ^ k_t
  let K_T := k_t * K_q
  let B_S := p.length + 2 + c_w + B_T + 4
  let K_S := max (max 1 k_w) K_T
  refine ⟨1323 * B_S ^ 3 + c_w + 2, 3 * K_S, fun n tail htail => ?_⟩
  set T := c_t * (2 * n + tail.length + 3) ^ k_t
  set dag := SATCertificate.tableauDAG p (SATCertificate.unary n) (n + tail.length) T
  obtain ⟨hwf, hout, hdag_len, hdag_ev⟩ := SATCertificate.tableauDAG_spec p (SATCertificate.unary n) (n + tail.length) T
  let C := hardwireDagCircuit n tail dag.1 dag.2
  have hwfC : C.WellFormed := hardwireDagCircuit_wellFormed hwf hout
  have hT_le : T ≤ B_T * (n + 1) ^ K_T := by
    have h1 : 2 * n + tail.length + 3 ≤ A_q * (n + 1) ^ K_q := by
      have hnq : n + 1 ≤ (n + 1) ^ K_q := self_le_pow (by omega) (by dsimp only [K_q]; omega)
      have hkq : (n + 1) ^ k_w ≤ (n + 1) ^ K_q := pow_le_pow_mono (by omega) (by dsimp only [K_q]; omega)
      have h1q : 1 ≤ (n + 1) ^ K_q := Nat.one_le_pow _ _ (by omega)
      have hA : A_q * (n + 1) ^ K_q = 2 * (n + 1) ^ K_q + c_w * (n + 1) ^ K_q + 3 * (n + 1) ^ K_q := by dsimp only [A_q]; ring
      have hcw := Nat.mul_le_mul_left c_w hkq; omega
    have hp := Nat.pow_le_pow_left h1 k_t; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K_q k_t] at hp
    have := Nat.mul_le_mul_left c_t hp; rwa [← Nat.mul_assoc] at this
  have hS_le : p.length + (SATCertificate.unary n).length + (n + tail.length) + T + 1 ≤ B_S * (n + 1) ^ K_S := by
    have h1S : 1 ≤ (n + 1) ^ K_S := Nat.one_le_pow _ _ (by omega)
    have hnS : n + 1 ≤ (n + 1) ^ K_S := self_le_pow (by omega) (by dsimp only [K_S]; omega)
    have hkwS : (n + 1) ^ k_w ≤ (n + 1) ^ K_S := pow_le_pow_mono (by omega) (by dsimp only [K_S]; omega)
    have hKTS : (n + 1) ^ K_T ≤ (n + 1) ^ K_S := pow_le_pow_mono (by omega) (by dsimp only [K_S]; omega)
    have hpS := Nat.le_mul_of_pos_right p.length h1S
    have hcwS := Nat.mul_le_mul_left c_w hkwS; have hBTS := Nat.mul_le_mul_left B_T hKTS
    have hB : B_S * (n + 1) ^ K_S = p.length * (n + 1) ^ K_S + 2 * (n + 1) ^ K_S + c_w * (n + 1) ^ K_S + B_T * (n + 1) ^ K_S + 4 * (n + 1) ^ K_S := by dsimp only [B_S]; ring
    simp only [SATCertificate.unary_length]; omega
  have hdag_b : dag.1.length ≤ 1320 * (B_S * (n + 1) ^ K_S) ^ 3 :=
    Nat.le_trans hdag_len (Nat.mul_le_mul_left 1320 (Nat.pow_le_pow_left hS_le 3))
  have hgl : C.gates.length ≤ (1323 * B_S ^ 3 + c_w + 2) * (n + 1) ^ (3 * K_S) := by
    have h1S : 1 ≤ (n + 1) ^ (3 * K_S) := Nat.one_le_pow _ _ (by omega)
    have hnS : n + 1 ≤ (n + 1) ^ (3 * K_S) := self_le_pow (by omega) (by dsimp only [K_S]; omega)
    have hkwS : (n + 1) ^ k_w ≤ (n + 1) ^ (3 * K_S) := pow_le_pow_mono (by omega) (by dsimp only [K_S]; omega)
    have hcwS := Nat.mul_le_mul_left c_w hkwS
    have hBS3 : (B_S * (n + 1) ^ K_S) ^ 3 = B_S ^ 3 * (n + 1) ^ (3 * K_S) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K_S 3]
    rw [hBS3] at hdag_b
    have hR : (1323 * B_S ^ 3 + c_w + 2) * (n + 1) ^ (3 * K_S) =
        1323 * (B_S ^ 3 * (n + 1) ^ (3 * K_S)) + c_w * (n + 1) ^ (3 * K_S) + 2 * (n + 1) ^ (3 * K_S) := by ring
    simp only [C, hardwireDagCircuit, List.length_append, List.length_map, List.length_range, List.length_reverse]; omega
  refine ⟨C, hgl, hwfC, rfl, hardwireDagCircuit_pure n tail dag.1 dag.2, fun x hx => ?_⟩
  rw [Bool.eq_iff_iff, hardwireDagCircuit_evalPure n tail dag.1 dag.2 x hx, hdag_ev (x ++ tail) (by simp [hx])]
  have hpp : SATCertificate.unary n ++ (x ++ tail) = pairPacket x tail := by
    simp [pairPacket, OptimalProofSystems.pairProof, hx, List.append_assoc]
  have hT_eq : T = bmClock c_t k_t (pairPacket x tail) := by
    have harg : 2 * n + tail.length + 3 = (2 * n + 1 + tail.length) + 2 := by omega
    simp only [T, bmClock, pairPacket, pairProof_length, hx, harg]
  rw [hpp, hT_eq, decide_eq_true_eq]

private theorem pure_circuit_poly_encode_le (C : OracleCircuit.Circuit) (C_g K_g n : Nat)
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us)
    (hgl : C.gates.length ≤ C_g * (n + 1) ^ K_g) :
    (OracleCircuit.encode C).length ≤ 8 * (C_g + 2) ^ 2 * (n + 1) ^ (2 * (K_g + 1)) := by
  have henc := pure_circuit_encode_le C hwf hpure
  have hN : C.varCount + C.gates.length + 1 ≤ (C_g + 2) * (n + 1) ^ (K_g + 1) := by
    have h1 : (n + 1) ^ K_g ≤ (n + 1) ^ (K_g + 1) := pow_le_pow_mono (by omega) (by omega)
    have h2 : n + 1 ≤ (n + 1) ^ (K_g + 1) := self_le_pow (by omega) (by omega)
    have h3 : (C_g + 2) * (n + 1) ^ (K_g + 1) = C_g * (n + 1) ^ (K_g + 1) + 2 * (n + 1) ^ (K_g + 1) := Nat.add_mul ..
    have h4 := Nat.mul_le_mul_left C_g h1; rw [hvc]; omega
  have hp := Nat.pow_le_pow_left hN 2; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (K_g + 1) 2] at hp
  exact Nat.le_trans henc (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8 hp)

/-- Uniform inclusion `InBM_OMIN ⊆ InPPoly` (choice-free): hardwiring the oblivious generator `g_n`
into the tableau DAG of `p_D` yields polynomial-size pure circuits for every slice. -/
theorem inBM_OMIN_implies_inPPoly {L : Word → Bool} (h : InBM_OMIN L) : InPPoly L := by
  rcases h with ⟨p_D, _, cg, kg, _, _, cd, kd, _, _, hOM⟩
  obtain ⟨C_g, K_g, hC⟩ := bm_pairPacket_slice_circuit p_D cg kg cd kd
  refine ⟨8 * (C_g + 2) ^ 2, 2 * (K_g + 1), fun n => ?_⟩
  obtain ⟨g, hg, hspec⟩ := hOM n
  obtain ⟨C, hgl, hwf, hvc, hpure, hev⟩ := hC n g hg
  refine ⟨C, pure_circuit_poly_encode_le C C_g K_g n hwf hvc hpure hgl, hwf, hvc, fun x hx => ?_⟩
  rw [hev x hx, (hspec x hx).1]; cases L x <;> rfl

/-- Uniform inclusion `InBM_O2P_Uniform ⊆ InPPoly` (choice-free): hardwiring `pairPacket u_n v_n`
into the referee's tableau DAG yields polynomial-size pure circuits. -/
theorem inBM_O2P_Uniform_implies_inPPoly {L : Word → Bool} (h : InBM_O2P_Uniform L) : InPPoly L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hO2P⟩
  let C_uv := 2 * c₁ + c₂ + 2; let K_uv := max k₁ k₂
  obtain ⟨C_g, K_g, hC⟩ := bm_pairPacket_slice_circuit p C_uv K_uv ct kt
  refine ⟨8 * (C_g + 2) ^ 2, 2 * (K_g + 1), fun n => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hO2P n
  have huv : (pairPacket u v).length ≤ C_uv * (n + 1) ^ K_uv := by
    have h1 : (n + 1) ^ k₁ ≤ (n + 1) ^ K_uv := pow_le_pow_mono (by omega) (Nat.le_max_left _ _)
    have h2 : (n + 1) ^ k₂ ≤ (n + 1) ^ K_uv := pow_le_pow_mono (by omega) (Nat.le_max_right _ _)
    have h3 : 1 ≤ (n + 1) ^ K_uv := Nat.one_le_pow _ _ (by omega)
    have h4 : C_uv * (n + 1) ^ K_uv = 2 * (c₁ * (n + 1) ^ K_uv) + c₂ * (n + 1) ^ K_uv + 2 * (n + 1) ^ K_uv := by dsimp only [C_uv]; ring
    have hc1 := Nat.mul_le_mul_left c₁ h1; have hc2 := Nat.mul_le_mul_left c₂ h2
    simp only [pairPacket, pairProof_length]; omega
  obtain ⟨C, hgl, hwf, hvc, hpure, hev⟩ := hC n (pairPacket u v) huv
  refine ⟨C, pure_circuit_poly_encode_le C C_g K_g n hwf hvc hpure hgl, hwf, hvc, fun x hx => ?_⟩
  rw [hev x hx]
  cases hLx : L x with
  | true => rw [show pairPacket x (pairPacket u v) = triplePacket x u v from rfl, (hspec x hx).1 hLx v hv]; rfl
  | false => rw [show pairPacket x (pairPacket u v) = triplePacket x u v from rfl, (hspec x hx).2 hLx u hu]; rfl

/-- Uniform inclusion `InBM_OM ⊆ InPPoly` (choice-free). -/
theorem inBM_OM_implies_inPPoly {L : Word → Bool} (h : InBM_OM L) : InPPoly L :=
  inBM_OMIN_implies_inPPoly (inBM_OM_implies_inBM_OMIN h)

/-- Uniform inclusion `InBM_ONP ⊆ InPPoly` (choice-free). -/
theorem inBM_ONP_implies_inPPoly {L : Word → Bool} (h : InBM_ONP L) : InPPoly L :=
  inBM_OM_implies_inPPoly (inBM_ONP_implies_inBM_OM h)

/-- Uniform inclusion `InBM_OM_OGTD ⊆ InPPoly` (choice-free). -/
theorem inBM_OM_OGTD_implies_inPPoly {L : Word → Bool} (h : InBM_OM_OGTD L) : InPPoly L :=
  inBM_OM_implies_inPPoly (inBM_OM_OGTD_implies_inBM_OM h)

/-! #### Constructive Weight-2/1 Adleman Derandomization (`InBM_OMA ⊆ InPPoly`, choice-free) -/

/-- Shift internal gate wire indices by `off` for parallel composition of pure `n`-input circuits. -/
private def shiftGate (off : Nat) : OracleCircuit.Gate → OracleCircuit.Gate
  | .falsum => .falsum
  | .verum => .verum
  | .input u => .input u
  | .neg u => .neg (u + off)
  | .conj u v => .conj (u + off) (v + off)
  | .oracle _ => .falsum

private theorem evalGates_length (o : Word → Bool) (z : Word) (gs : List OracleCircuit.Gate) (acc : Word) :
    (OracleCircuit.evalGates o z gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [OracleCircuit.evalGates]
  | cons _ _ ih => simp [OracleCircuit.evalGates, ih]; omega

private theorem evalGates_shiftGate (z pre : Word) :
    ∀ (gs : List OracleCircuit.Gate) (acc : Word),
      (∀ g ∈ gs, ∀ us, g ≠ OracleCircuit.Gate.oracle us) →
      OracleCircuit.evalGates emptyOracle z (gs.map (shiftGate pre.length)) (pre ++ acc) =
        pre ++ OracleCircuit.evalGates emptyOracle z gs acc
  | [], acc, _ => rfl
  | g :: gs, acc, hpure => by
      have hg := hpure g (List.mem_cons_self ..)
      have htl := evalGates_shiftGate z pre gs
      have hev : (shiftGate pre.length g).eval emptyOracle z (pre ++ acc) = g.eval emptyOracle z acc := by
        cases g with
        | falsum | verum | input _ => rfl
        | neg u =>
            simp only [shiftGate, OracleCircuit.Gate.eval, OracleCircuit.lookup]
            set pa := pre ++ acc
            have h1 : pa[pre.length + u]? = acc[u]? := List.getElem?_append_right (Nat.le_add_right _ _) |>.trans (by simp)
            rw [Nat.add_comm u pre.length, h1]
        | conj u v =>
            simp only [shiftGate, OracleCircuit.Gate.eval, OracleCircuit.lookup]
            set pa := pre ++ acc
            have h1 : pa[pre.length + u]? = acc[u]? := List.getElem?_append_right (Nat.le_add_right _ _) |>.trans (by simp)
            have h2 : pa[pre.length + v]? = acc[v]? := List.getElem?_append_right (Nat.le_add_right _ _) |>.trans (by simp)
            rw [Nat.add_comm u pre.length, Nat.add_comm v pre.length, h1, h2]
        | oracle us => exact absurd rfl (hg us)
      simp only [List.map_cons, OracleCircuit.evalGates, hev]
      have happ : pre ++ acc ++ [g.eval emptyOracle z acc] = pre ++ (acc ++ [g.eval emptyOracle z acc]) := List.append_assoc ..
      rw [happ, htl _ (fun g' hg' => hpure g' (List.mem_cons_of_mem _ hg'))]

/-- Pure DP threshold gate layer of fixed width `maxJ + 1`: appends `1 + 5 * maxJ` pure gates
computing `dp'[j] = (j = 0) ∨ dp[j] ∨ (dp[j-1] ∧ w)` for `0 ≤ j ≤ maxJ`. -/
private def dpThresholdStep (maxJ : Nat) (prev : List Nat) (w : Nat) (base : Nat) : List OracleCircuit.Gate × List Nat :=
  let rec go (j : Nat) (curBase : Nat) (gs : List OracleCircuit.Gate) (row : List Nat) : List OracleCircuit.Gate × List Nat :=
    match j with
    | 0 => (gs ++ [.verum], row ++ [curBase])
    | j' + 1 =>
        let (gs1, row1) := go j' curBase gs row
        let b := curBase + gs1.length
        let a := prev[j' + 1]?.getD 0
        let p := prev[j']?.getD 0
        let newG : List OracleCircuit.Gate := [.conj p w, .neg a, .neg b, .conj (b + 1) (b + 2), .neg (b + 3)]
        (gs1 ++ newG, row1 ++ [b + 4])
  go maxJ base [] []

private def combineMajorityCircuit (n : Nat) (Cs : List OracleCircuit.Circuit) (thresh : Nat) : OracleCircuit.Circuit :=
  let rec stack (gs : List OracleCircuit.Gate) (outs : List Nat) : List OracleCircuit.Circuit → List OracleCircuit.Gate × List Nat
    | [] => (gs, outs)
    | C :: rest =>
        let off := gs.length
        stack (gs ++ C.gates.map (shiftGate off)) (outs ++ [C.output + off]) rest
  let (gs0, outs) := stack [] [] Cs
  let initG : List OracleCircuit.Gate := [.verum] ++ List.replicate Cs.length .falsum
  let initRow : List Nat := (List.range (Cs.length + 1)).map (fun j => gs0.length + j)
  let rec runDP (gs : List OracleCircuit.Gate) (row : List Nat) : List Nat → List OracleCircuit.Gate × List Nat
    | [] => (gs, row)
    | w :: ws =>
        let (addG, row') := dpThresholdStep Cs.length row w gs.length
        runDP (gs ++ addG) row' ws
  let (gsFinal, rowFinal) := runDP (gs0 ++ initG) initRow outs
  ⟨n, gsFinal, rowFinal[thresh]?.getD 0⟩

private theorem dpThresholdStep_spec (z acc : Word) (maxJ : Nat) (prev : List Nat) (w : Nat)
    (hprev_len : prev.length = maxJ + 1) (hprev : ∀ u ∈ prev, u < acc.length) (hw : w < acc.length) (n : Nat) :
    let res := dpThresholdStep maxJ prev w acc.length
    res.1.length = 1 + 5 * maxJ ∧ res.2.length = maxJ + 1 ∧
    (∀ g ∈ res.1, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
    (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid n (acc.length + i) = true) ∧
    (∀ u ∈ res.2, u < acc.length + res.1.length) ∧
    ∀ j (hj : j < res.2.length),
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z res.1 acc) res.2[j] =
        if j = 0 then true else OracleCircuit.lookup acc (prev[j]?.getD 0) ||
          (OracleCircuit.lookup acc (prev[j - 1]?.getD 0) && OracleCircuit.lookup acc w) := by
  have hgo : ∀ k, k ≤ maxJ →
      let res := dpThresholdStep.go prev w k acc.length [] []
      res.1.length = 1 + 5 * k ∧ res.2.length = k + 1 ∧
      (∀ g ∈ res.1, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid n (acc.length + i) = true) ∧
      (∀ u ∈ res.2, u < acc.length + res.1.length) ∧
      ∀ (j : Nat) (hj : j < res.2.length),
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z res.1 acc) res.2[j] =
          if j = 0 then true else OracleCircuit.lookup acc (prev[j]?.getD 0) ||
            (OracleCircuit.lookup acc (prev[j - 1]?.getD 0) && OracleCircuit.lookup acc w) := by
    intro k; induction k with
    | zero =>
        intro _; dsimp only [dpThresholdStep.go]
        refine ⟨rfl, rfl, fun g hg us h => by (simp at hg; subst hg; cases h),
          fun i hi => by (simp at hi; subst hi; rfl),
          fun u hu => by (simp at hu; subst hu; simp), fun j hj => ?_⟩
        simp at hj; subst hj; simp [OracleCircuit.evalGates, OracleCircuit.Gate.eval, OracleCircuit.lookup]
    | succ k ih =>
        intro hk; obtain ⟨hl1, hl2, hp1, hv1, hu1, hev1⟩ := ih (by omega)
        dsimp only [dpThresholdStep.go]
        set r1 := dpThresholdStep.go prev w k acc.length [] []
        set b := acc.length + r1.1.length; set a := prev[k + 1]?.getD 0; set p := prev[k]?.getD 0
        have ha_lt : a < acc.length := by dsimp only [a]; rw [List.getElem?_eq_getElem (by omega)]; exact hprev prev[k + 1] (List.getElem_mem _)
        have hp_lt : p < acc.length := by dsimp only [p]; rw [List.getElem?_eq_getElem (by omega)]; exact hprev prev[k] (List.getElem_mem _)
        set newG : List OracleCircuit.Gate := [.conj p w, .neg a, .neg b, .conj (b + 1) (b + 2), .neg (b + 3)]
        refine ⟨by simp [newG, hl1]; omega, by simp [hl2], fun g hg us h => ?_, fun i hi => ?_, fun u hu => ?_, fun j hj => ?_⟩
        · simp only [List.mem_append, newG, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with hg | rfl | rfl | rfl | rfl | rfl
          · exact hp1 g hg us h
          all_goals cases h
        · by_cases hi1 : i < r1.1.length
          · rw [List.getElem_append_left hi1]; exact hv1 i hi1
          · rw [List.getElem_append_right (Nat.not_lt.mp hi1)]
            have hidx : i - r1.1.length < 5 := by simp [newG] at hi; omega
            have hrel : ∀ (q : Nat) (hq : q < 5), newG[q].valid n (acc.length + (r1.1.length + q)) = true := by
              intro q hq; match q with | 0 | 1 | 2 | 3 | 4 => simp [newG, b, OracleCircuit.Gate.valid]; try omega
            simpa only [Nat.add_sub_of_le (Nat.not_lt.mp hi1)] using hrel (i - r1.1.length) hidx
        · simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · have := hu1 u hu; simp [newG]; omega
          · simp [newG, b]; omega
        · set acc1 := OracleCircuit.evalGates emptyOracle z r1.1 acc
          have hacc1_len : acc1.length = b := by simp [acc1, b, evalGates_length]
          have hpre_lkp : ∀ (gs' : List OracleCircuit.Gate) (a0 : Word) (u : Nat), u < a0.length →
              OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs' a0) u = OracleCircuit.lookup a0 u := fun gs' => by
            induction gs' with
            | nil => intro _ _ _; rfl
            | cons g tl iht => intro a0 u hu; rw [OracleCircuit.evalGates, iht (a0 ++ [_]) u (by simp; omega)]; simp [OracleCircuit.lookup, List.getElem?_append_left hu]
          have hlkp_add : ∀ (xs : Word) (v : Bool) (u : Nat), u < xs.length →
              OracleCircuit.lookup (xs ++ [v]) u = OracleCircuit.lookup xs u := fun xs v u hu => by simp [OracleCircuit.lookup, List.getElem?_append_left hu]
          have hlkp_end : ∀ (xs : Word) (v : Bool), OracleCircuit.lookup (xs ++ [v]) xs.length = v := fun xs v => by simp [OracleCircuit.lookup]
          by_cases hjk : j < r1.2.length
          · rw [List.getElem_append_left hjk, OracleCircuit.evalGates_append]
            rw [hpre_lkp newG acc1 r1.2[j] (by rw [hacc1_len]; exact hu1 _ (List.getElem_mem hjk))]; exact hev1 j hjk
          · obtain rfl : j = k + 1 := by simp [hl2] at hj hjk; omega
            have h0 : k + 1 - r1.2.length = 0 := by omega
            simp only [List.getElem_append_right (by omega : r1.2.length ≤ k + 1), h0, List.getElem_singleton,
              OracleCircuit.evalGates_append, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            dsimp only [newG, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
            rw [hpre_lkp r1.1 acc p hp_lt, hpre_lkp r1.1 acc w hw]
            set v0 := OracleCircuit.lookup acc p && OracleCircuit.lookup acc w
            rw [hlkp_add acc1 v0 a (by omega), hpre_lkp r1.1 acc a ha_lt]
            set v1 := !OracleCircuit.lookup acc a
            rw [hlkp_add (acc1 ++ [v0]) v1 b (by simp [hacc1_len]), show b = acc1.length from hacc1_len.symm, hlkp_end acc1 v0]
            set v2 := !v0
            have hlen1 : (acc1 ++ [v0]).length = acc1.length + 1 := by simp
            have hlen2 : (acc1 ++ [v0] ++ [v1]).length = acc1.length + 2 := by simp
            rw [hlkp_add (acc1 ++ [v0] ++ [v1]) v2 (acc1.length + 1) (by omega),
              ← hlen1, hlkp_end (acc1 ++ [v0]) v1, ← hlen2, hlkp_end (acc1 ++ [v0] ++ [v1]) v2]
            set v3 := v1 && v2
            have hlen3 : (acc1 ++ [v0] ++ [v1] ++ [v2]).length = acc1.length + 3 := by simp
            rw [← hlen3, hlkp_end (acc1 ++ [v0] ++ [v1] ++ [v2]) v3]
            have hlen4 : (acc1 ++ [v0] ++ [v1] ++ [v2] ++ [v3]).length = acc1.length + 4 := by simp
            rw [← hlen4, hlkp_end (acc1 ++ [v0] ++ [v1] ++ [v2] ++ [v3]) (!v3)]
            dsimp only [v3, v2, v1, v0]; cases OracleCircuit.lookup acc a <;> cases OracleCircuit.lookup acc p <;> cases OracleCircuit.lookup acc w <;> rfl
  exact hgo maxJ (Nat.le_refl _)

private theorem combineMajorityCircuit_spec (n : Nat) (Cs : List OracleCircuit.Circuit) (thresh : Nat)
    (hthr : thresh ≤ Cs.length)
    (hCs : ∀ C ∈ Cs, C.WellFormed ∧ C.varCount = n ∧ ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) :
    let M := combineMajorityCircuit n Cs thresh
    M.WellFormed ∧ M.varCount = n ∧
    (∀ g ∈ M.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
    M.gates.length ≤ (Cs.map (fun C => C.gates.length)).sum + 6 * (Cs.length + 1) ^ 2 ∧
    ∀ z : Word, z.length = n →
      evalPure M z = decide (thresh ≤ (Cs.filter fun C => evalPure C z).length) := by
  have hpre_lkp : ∀ (z : Word) (gs' : List OracleCircuit.Gate) (a0 : Word) (u : Nat), u < a0.length →
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs' a0) u = OracleCircuit.lookup a0 u := fun z gs' => by
    induction gs' with
    | nil => intro _ _ _; rfl
    | cons g tl iht => intro a0 u hu; rw [OracleCircuit.evalGates, iht (a0 ++ [_]) u (by simp; omega)]; simp [OracleCircuit.lookup, List.getElem?_append_left hu]
  have hstack : ∀ (xs : List OracleCircuit.Circuit) (gs0 : List OracleCircuit.Gate) (outs0 : List Nat),
      (∀ C ∈ xs, C.WellFormed ∧ C.varCount = n ∧ ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) →
      (∀ g ∈ gs0, ∀ us, g ≠ OracleCircuit.Gate.oracle us) →
      (∀ (i : Nat) (hi : i < gs0.length), gs0[i].valid n i = true) →
      (∀ u ∈ outs0, u < gs0.length) →
      let res := combineMajorityCircuit.stack gs0 outs0 xs
      res.1.length = gs0.length + (xs.map (fun C => C.gates.length)).sum ∧
      res.2.length = outs0.length + xs.length ∧
      (∀ g ∈ res.1, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid n i = true) ∧
      (∀ u ∈ res.2, u < res.1.length) ∧
      ∀ (z : Word), z.length = n →
        (res.2.drop outs0.length).map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z res.1 [])) =
          xs.map (fun C => evalPure C z) := by
    intro xs; induction xs with
    | nil =>
        intro gs0 outs0 _ hp0 hv0 ho0
        exact ⟨by simp [combineMajorityCircuit.stack], by simp [combineMajorityCircuit.stack], hp0, hv0, ho0, fun _ _ => by simp [combineMajorityCircuit.stack]⟩
    | cons C rest ih =>
        intro gs0 outs0 hxs hp0 hv0 ho0; dsimp only [combineMajorityCircuit.stack]
        obtain ⟨hwfC, hvcC, hpC⟩ := hxs C (List.mem_cons_self ..)
        set gs1 := gs0 ++ C.gates.map (shiftGate gs0.length)
        have hp1 : ∀ g ∈ gs1, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
          intro g hg us h; simp only [gs1, List.mem_append, List.mem_map] at hg
          rcases hg with hg | ⟨g', _, rfl⟩
          · exact hp0 g hg us h
          · cases g' <;> cases h
        have hv1 : ∀ (i : Nat) (hi : i < gs1.length), gs1[i].valid n i = true := by
          intro i hi; by_cases hlt : i < gs0.length
          · dsimp only [gs1]; rw [List.getElem_append_left hlt]; exact hv0 i hlt
          · dsimp only [gs1]; rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
            simp only [gs1, List.length_append, List.length_map] at hi
            have hj : i - gs0.length < C.gates.length := by omega
            simp only [List.getElem_map]; have hvg := hwfC.2 ⟨i - gs0.length, hj⟩
            have hno := hpC C.gates[i - gs0.length] (List.getElem_mem hj)
            cases hcg : C.gates[i - gs0.length] with
            | falsum | verum => rfl
            | input u => rw [hcg] at hvg; simp [shiftGate, OracleCircuit.Gate.valid, hvcC] at hvg ⊢; exact hvg
            | neg u => rw [hcg] at hvg; simp [shiftGate, OracleCircuit.Gate.valid] at hvg ⊢; omega
            | conj u v => rw [hcg] at hvg; simp [shiftGate, OracleCircuit.Gate.valid] at hvg ⊢; omega
            | oracle us => exact absurd hcg (hno us)
        have ho1 : ∀ u ∈ outs0 ++ [C.output + gs0.length], u < (gs0 ++ C.gates.map (shiftGate gs0.length)).length := by
          intro u hu; simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · have := ho0 u hu; simp; omega
          · have := hwfC.1; simp; omega
        obtain ⟨hl1, hl2, hp', hv', ho', hmap⟩ := ih (gs0 ++ C.gates.map (shiftGate gs0.length))
          (outs0 ++ [C.output + gs0.length]) (fun D hD => hxs D (List.mem_cons_of_mem _ hD)) hp1 hv1 ho1
        refine ⟨by rw [hl1, List.length_append, List.length_map, List.map_cons, List.sum_cons]; omega,
          by rw [hl2, List.length_append, List.length_singleton, List.length_cons]; omega, hp', hv', ho', fun z hz => ?_⟩
        have hpref : ∀ (xs' : List OracleCircuit.Circuit) (gs' : List OracleCircuit.Gate) (o' : List Nat),
            ∃ suf, (combineMajorityCircuit.stack gs' o' xs').2 = o' ++ suf := fun xs' => by
          induction xs' with
          | nil => intro _ _; exact ⟨[], by simp [combineMajorityCircuit.stack]⟩
          | cons C' _ ih' => intro gs' o'; obtain ⟨s, hs⟩ := ih' (gs' ++ C'.gates.map (shiftGate gs'.length)) (o' ++ [C'.output + gs'.length]); exact ⟨(C'.output + gs'.length) :: s, by simpa [combineMajorityCircuit.stack, List.append_assoc] using hs⟩
        obtain ⟨suf, hsuf⟩ := hpref rest (gs0 ++ C.gates.map (shiftGate gs0.length)) (outs0 ++ [C.output + gs0.length])
        have hdrop : (combineMajorityCircuit.stack (gs0 ++ C.gates.map (shiftGate gs0.length)) (outs0 ++ [C.output + gs0.length]) rest).2.drop outs0.length =
            (C.output + gs0.length) :: (combineMajorityCircuit.stack (gs0 ++ C.gates.map (shiftGate gs0.length)) (outs0 ++ [C.output + gs0.length]) rest).2.drop (outs0.length + 1) := by
          rw [hsuf]
          have h1 : ((outs0 ++ [C.output + gs0.length]) ++ suf).drop outs0.length = (C.output + gs0.length) :: suf := by
            rw [List.append_assoc, List.drop_left]; rfl
          have h2 : ((outs0 ++ [C.output + gs0.length]) ++ suf).drop (outs0.length + 1) = suf := by
            rw [show outs0.length + 1 = (outs0 ++ [C.output + gs0.length]).length by simp, List.drop_left]
          rw [h1, h2]
        rw [hdrop, List.map_cons, List.map_cons]
        have htail := hmap z hz; rw [List.length_append, List.length_singleton] at htail; rw [htail]; congr 1
        have hprefG : ∀ (xs' : List OracleCircuit.Circuit) (gs' : List OracleCircuit.Gate) (o' : List Nat),
            ∃ suf, (combineMajorityCircuit.stack gs' o' xs').1 = gs' ++ suf := fun xs' => by
          induction xs' with
          | nil => intro _ _; exact ⟨[], by simp [combineMajorityCircuit.stack]⟩
          | cons C' _ ih' =>
              intro gs' o'
              obtain ⟨s, hs⟩ := ih' (gs' ++ C'.gates.map (shiftGate gs'.length)) (o' ++ [C'.output + gs'.length])
              exact ⟨C'.gates.map (shiftGate gs'.length) ++ s, by simpa [combineMajorityCircuit.stack, List.append_assoc] using hs⟩
        obtain ⟨sufG, hsufG⟩ := hprefG rest (gs0 ++ C.gates.map (shiftGate gs0.length)) (outs0 ++ [C.output + gs0.length])
        rw [hsufG, OracleCircuit.evalGates_append, OracleCircuit.evalGates_append]
        set pre := OracleCircuit.evalGates emptyOracle z gs0 []
        have hpre_len : pre.length = gs0.length := by simp [pre, evalGates_length]
        rw [hpre_lkp z sufG _ (C.output + gs0.length) (by simp [evalGates_length, hpre_len]; have := hwfC.1; omega)]
        have hsh := evalGates_shiftGate z pre C.gates [] hpC; rw [List.append_nil, hpre_len] at hsh; rw [hsh]
        simp only [OracleCircuit.lookup, evalPure, OracleCircuit.evaluate]
        rw [Nat.add_comm C.output gs0.length, ← hpre_len, List.getElem?_append_right (Nat.le_add_right _ _)]; simp
  have hdp_struct : ∀ (ws : List Nat) (gs : List OracleCircuit.Gate) (row : List Nat),
      row.length = Cs.length + 1 →
      (∀ g ∈ gs, ∀ us, g ≠ OracleCircuit.Gate.oracle us) →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid n i = true) →
      (∀ u ∈ row, u < gs.length) →
      (∀ w ∈ ws, w < gs.length) →
      let res := combineMajorityCircuit.runDP Cs gs row ws
      res.1.length = gs.length + ws.length * (1 + 5 * Cs.length) ∧
      res.2.length = Cs.length + 1 ∧
      (∀ g ∈ res.1, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid n i = true) ∧
      (∀ u ∈ res.2, u < res.1.length) := by
    intro ws; induction ws with
    | nil => intro gs row hr hp hv hu _; exact ⟨by simp [combineMajorityCircuit.runDP], hr, hp, hv, hu⟩
    | cons w ws ih =>
        intro gs row hr hp hv hu hws; dsimp only [combineMajorityCircuit.runDP]
        have hw_lt := hws w (List.mem_cons_self ..)
        set step := dpThresholdStep Cs.length row w gs.length
        have hstep0 := dpThresholdStep_spec [] (List.replicate gs.length false) Cs.length row w hr (by simp; exact hu) (by simp; exact hw_lt) n
        simp only [List.length_replicate] at hstep0
        obtain ⟨hsl1, hsl2, hsp, hsv, hsu, _⟩ := hstep0
        set gs' := gs ++ step.1
        have hp' : ∀ g ∈ gs', ∀ us, g ≠ OracleCircuit.Gate.oracle us := fun g hg us h => by
          dsimp only [gs'] at hg; rcases List.mem_append.mp hg with hg | hg
          · exact hp g hg us h
          · exact hsp g hg us h
        have hv' : ∀ (i : Nat) (hi : i < gs'.length), gs'[i].valid n i = true := fun i hi => by
          by_cases hlt : i < gs.length
          · dsimp only [gs']; rw [List.getElem_append_left hlt]; exact hv i hlt
          · dsimp only [gs']; rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
            dsimp only [gs'] at hi; rw [List.length_append] at hi; dsimp only [step] at hi ⊢
            simpa only [Nat.add_sub_of_le (Nat.not_lt.mp hlt)] using hsv (i - gs.length) (by omega)
        have hws' : ∀ w' ∈ ws, w' < (gs ++ step.1).length := fun w' hw' => by
          have := hws w' (List.mem_cons_of_mem _ hw'); rw [List.length_append]; omega
        obtain ⟨hl1, hl2, hp2, hv2, hu2⟩ := ih (gs ++ step.1) step.2 hsl2 hp' hv' (by simpa [List.length_append] using hsu) hws'
        refine ⟨by rw [hl1, List.length_append, hsl1, List.length_cons]; ring, hl2, hp2, hv2, hu2⟩
  have hdp_eval : ∀ (z : Word) (ws : List Nat) (gs : List OracleCircuit.Gate) (row : List Nat) (cnt : Nat),
      row.length = Cs.length + 1 → (∀ u ∈ row, u < gs.length) → (∀ w ∈ ws, w < gs.length) →
      (∀ (j : Nat) (hj : j < row.length), OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []) row[j] = decide (j ≤ cnt)) →
      ∀ (j : Nat) (hj : j < (combineMajorityCircuit.runDP Cs gs row ws).2.length),
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (combineMajorityCircuit.runDP Cs gs row ws).1 []) (combineMajorityCircuit.runDP Cs gs row ws).2[j] =
          decide (j ≤ cnt + ((ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z gs []))).filter id).length) := by
    intro z ws; induction ws with
    | nil =>
        intro gs row cnt _ _ _ hev j hj
        simp only [combineMajorityCircuit.runDP, List.map_nil, List.filter_nil, List.length_nil, Nat.add_zero]
        exact hev j hj
    | cons w ws ih =>
        intro gs row cnt hr hu hws hev j hj; dsimp only [combineMajorityCircuit.runDP] at hj ⊢
        have hw_lt := hws w (List.mem_cons_self ..)
        set acc := OracleCircuit.evalGates emptyOracle z gs []
        have hacc_len : acc.length = gs.length := by simp [acc, evalGates_length]
        set step := dpThresholdStep Cs.length row w gs.length
        have hst := dpThresholdStep_spec z acc Cs.length row w hr (by rw [hacc_len]; exact hu) (by rw [hacc_len]; exact hw_lt) n
        simp only [hacc_len] at hst
        obtain ⟨hsl1, hsl2, _, _, hsu, hev_step⟩ := hst
        have hcnt' : ∀ (j' : Nat) (hj' : j' < step.2.length),
            OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (gs ++ step.1) []) step.2[j'] =
              decide (j' ≤ cnt + if OracleCircuit.lookup acc w then 1 else 0) := by
          intro j' hj'; rw [OracleCircuit.evalGates_append, hev_step j' hj']
          cases j' with
          | zero => simp
          | succ k =>
              dsimp only [step] at hj' hsl2
              have hk1 : k + 1 < row.length := by omega
              have hk0 : k < row.length := by omega
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
              rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk0, Option.getD_some, Option.getD_some,
                hev (k + 1) hk1, hev k hk0]
              cases OracleCircuit.lookup acc w <;> simp
              by_cases h1 : k + 1 ≤ cnt <;> by_cases h2 : k ≤ cnt <;> simp [h1, h2] <;> omega
        have hmap_eq : ws.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (gs ++ step.1) [])) =
            ws.map (OracleCircuit.lookup acc) := by
          refine List.map_congr_left fun w' hw' => ?_
          rw [OracleCircuit.evalGates_append]
          exact hpre_lkp z step.1 acc w' (by rw [hacc_len]; exact hws w' (List.mem_cons_of_mem _ hw'))
        have hrec := ih (gs ++ step.1) step.2 (cnt + if OracleCircuit.lookup acc w then 1 else 0) hsl2
          (by simpa [List.length_append] using hsu) (fun w' hw' => by have := hws w' (List.mem_cons_of_mem _ hw'); simp; omega) hcnt' j hj
        rw [hrec, hmap_eq]; simp only [List.map_cons, List.filter]
        cases OracleCircuit.lookup acc w <;> simp; omega
  -- Put stack + init + DP together!
  obtain ⟨hs1, hs2, hsp, hsv, hso, hsmap⟩ := hstack Cs [] [] hCs (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  simp only [List.length_nil, Nat.zero_add, List.drop_zero] at hs1 hs2 hsmap
  set st := combineMajorityCircuit.stack [] [] Cs
  set initG : List OracleCircuit.Gate := [.verum] ++ List.replicate Cs.length .falsum
  set initRow : List Nat := (List.range (Cs.length + 1)).map (fun j => st.1.length + j)
  set gs_init := st.1 ++ initG
  have hp_init : ∀ g ∈ gs_init, ∀ us, g ≠ OracleCircuit.Gate.oracle us := fun g hg us h => by
    rcases List.mem_append.mp hg with hg | hg
    · exact hsp g hg us h
    · simp only [initG, List.mem_append, List.mem_singleton, List.mem_replicate] at hg
      rcases hg with rfl | ⟨_, rfl⟩ <;> cases h
  have hv_init : ∀ (i : Nat) (hi : i < gs_init.length), gs_init[i].valid n i = true := fun i hi => by
    by_cases hlt : i < st.1.length
    · dsimp only [gs_init]; rw [List.getElem_append_left hlt]; exact hsv i hlt
    · dsimp only [gs_init]; rw [List.getElem_append_right (Nat.not_lt.mp hlt)]
      have hsub_lt : i - st.1.length < initG.length := by simp only [gs_init, List.length_append] at hi; omega
      have hinit_v : ∀ (q : Nat) (hq : q < initG.length), initG[q].valid n i = true := fun q hq => by
        match q with | 0 => rfl | _ + 1 => simp [initG, List.getElem_replicate, OracleCircuit.Gate.valid]
      exact hinit_v (i - st.1.length) hsub_lt
  have hu_init : ∀ u ∈ initRow, u < (st.1 ++ initG).length := fun u hu => by
    simp only [initRow, List.mem_map, List.mem_range] at hu; rcases hu with ⟨j, hj, rfl⟩; simp [initG]; omega
  have ho_init : ∀ w ∈ st.2, w < (st.1 ++ initG).length := fun w hw => by have := hso w hw; simp; omega
  obtain ⟨hd1, hd2, hdp, hdv, hdu⟩ := hdp_struct st.2 (st.1 ++ initG) initRow (by simp [initRow]) hp_init hv_init hu_init ho_init
  set res := combineMajorityCircuit.runDP Cs (st.1 ++ initG) initRow st.2
  have hM_out : (combineMajorityCircuit n Cs thresh).output < res.1.length := by
    dsimp only [combineMajorityCircuit]; rw [List.getElem?_eq_getElem (by omega : thresh < res.2.length), Option.getD_some]
    exact hdu res.2[thresh] (List.getElem_mem _)
  refine ⟨⟨hM_out, fun ⟨i, hi⟩ => hdv i hi⟩, rfl, hdp, ?_, fun z hz => ?_⟩
  · change res.1.length ≤ _
    rw [hd1, List.length_append, hs1, hs2]
    have hinit_len : initG.length = Cs.length + 1 := by simp [initG]
    rw [hinit_len]
    have hq : Cs.length + 1 + Cs.length * (1 + 5 * Cs.length) ≤ 6 * (Cs.length + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
    omega
  · dsimp only [evalPure, OracleCircuit.evaluate, combineMajorityCircuit]
    rw [List.getElem?_eq_getElem (by omega : thresh < res.2.length), Option.getD_some]
    have hev0 : ∀ (j : Nat) (hj : j < initRow.length),
        OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (st.1 ++ initG) []) initRow[j] = decide (j ≤ 0) := by
      intro j hj; simp only [initRow, List.length_map, List.length_range] at hj
      simp only [initRow, List.getElem_map, List.getElem_range]
      rw [OracleCircuit.evalGates_append]
      set a0 := OracleCircuit.evalGates emptyOracle z st.1 []
      have ha0 : a0.length = st.1.length := by simp [a0, evalGates_length]
      have hev_rep : ∀ (k : Nat) (acc : Word),
          OracleCircuit.evalGates emptyOracle z (List.replicate k .falsum) acc = acc ++ List.replicate k false := fun k => by
        induction k with
        | zero => intro acc; simp [OracleCircuit.evalGates]
        | succ k ih => intro acc; rw [List.replicate_succ, OracleCircuit.evalGates, ih, List.append_assoc]; simp [OracleCircuit.Gate.eval, List.replicate_succ]
      simp only [initG, List.singleton_append, OracleCircuit.evalGates, OracleCircuit.Gate.eval, hev_rep]
      rw [OracleCircuit.lookup, List.append_assoc, ← ha0, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      cases j with
      | zero => simp
      | succ j' =>
          simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
            List.getElem?_eq_getElem (by simp; omega : j' < (List.replicate Cs.length false).length),
            List.getElem_replicate, Option.getD_some]; rfl
    have hevF := hdp_eval z st.2 (st.1 ++ initG) initRow 0 (by simp [initRow]) hu_init ho_init hev0 thresh (by rw [hd2]; omega)
    rw [hevF, Nat.zero_add]
    have hmap_st : st.2.map (OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle z (st.1 ++ initG) [])) =
        Cs.map (fun C => evalPure C z) := by
      rw [← hsmap z hz]; refine List.map_congr_left fun w hw => ?_
      rw [OracleCircuit.evalGates_append]
      exact hpre_lkp z initG _ w (by simp [evalGates_length]; exact hso w hw)
    rw [hmap_st]
    have hfilt : ∀ xs : List OracleCircuit.Circuit, ((xs.map fun C => evalPure C z).filter id).length = (xs.filter fun C => evalPure C z).length := fun xs => by
      induction xs with
      | nil => rfl
      | cons C tl ih => simp only [List.map_cons, List.filter_cons, id_eq]; cases evalPure C z <;> simp [ih]
    rw [hfilt Cs]; rfl

private theorem filter_compl_length {α : Type*} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter fun a => !p a).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a tl ih =>
      rw [List.filter_cons, List.filter_cons, List.length_cons]
      cases p a <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- All `k`-tuples of `mr`-bit words, enumerated explicitly for choice-free Adleman averaging. -/
private def wordTuples (mr : Nat) : Nat → List (List Word)
  | 0 => [[]]
  | k + 1 => (wordsOfLen mr).flatMap fun r => (wordTuples mr k).map (r :: ·)

/-- Constructive weight-2/1 Adleman majority derandomization (choice-free):
if for every `x ∈ {0,1}^n`, at most `1/3` of coin strings `r ∈ {0,1}^mr` err on `x`, then
there exists a tuple `rs` of `12 * n + 1` coin strings in `{0,1}^mr` whose strict majority
(`≥ 6 * n + 1`) agrees with `L x` on EVERY `x ∈ {0,1}^n`. -/
private theorem adleman_good_coin_tuple (L : Word → Bool) (f : Word → Word → Bool) (n mr : Nat)
    (herr : ∀ x : Word, x.length = n →
      3 * ((wordsOfLen mr).filter fun r => decide (f x r ≠ L x)).length ≤ 2 ^ mr) :
    ∃ rs : List Word, rs.length = 12 * n + 1 ∧ (∀ r ∈ rs, r.length = mr) ∧
      ∀ x : Word, x.length = n →
        6 * n + 1 ≤ (rs.filter fun r => decide (f x r = L x)).length := by
  let m := 6 * n; let t := 2 * m + 1
  let bad (x r : Word) : Bool := decide (f x r ≠ L x)
  let wt (x r : Word) : Nat := if bad x r then 2 else 1
  have htuples_len : ∀ k, (wordTuples mr k).length = (2 ^ mr) ^ k := fun k => by
    induction k with
    | zero => simp [wordTuples]
    | succ k ih =>
        dsimp only [wordTuples]
        have hfm : ∀ xs : List Word, (xs.flatMap fun r => (wordTuples mr k).map (r :: ·)).length = xs.length * (wordTuples mr k).length := fun xs => by
          induction xs with | nil => simp | cons _ _ ihx => simp [ihx, Nat.succ_mul]; omega
        rw [hfm, wordsOfLen_length, ih, Nat.pow_succ, Nat.mul_comm]
  have htuples_mem : ∀ k (rs : List Word), rs ∈ wordTuples mr k → rs.length = k ∧ ∀ r ∈ rs, r.length = mr := fun k => by
    induction k with
    | zero => intro rs hrs; simp [wordTuples] at hrs; subst hrs; exact ⟨rfl, fun _ h => by cases h⟩
    | succ k ih =>
        intro rs hrs; simp only [wordTuples, List.mem_flatMap, List.mem_map] at hrs
        rcases hrs with ⟨r, hr, rs', hrs', rfl⟩
        obtain ⟨hl, hm⟩ := ih rs' hrs'
        exact ⟨by simp [hl], fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact (mem_wordsOfLen_iff mr u).mp hr
          · exact hm u hu⟩
  -- Weight of a tuple on `x`
  let prodWt (x : Word) (rs : List Word) : Nat := rs.foldl (fun acc r => acc * wt x r) 1
  have hprod_cons : ∀ x r rs, prodWt x (r :: rs) = wt x r * prodWt x rs := fun x r rs => by
    have hmul : ∀ (xs : List Word) (a : Nat), xs.foldl (fun acc u => acc * wt x u) a = a * xs.foldl (fun acc u => acc * wt x u) 1 := fun xs => by
      induction xs with | nil => intro a; simp | cons u tl ih => intro a; simp only [List.foldl_cons, Nat.one_mul]; rw [ih (a * wt x u), ih (wt x u), Nat.mul_assoc]
    simpa [prodWt] using hmul rs (wt x r)
  have hsum_single : ∀ x : Word, x.length = n → 3 * ((wordsOfLen mr).map (wt x)).sum ≤ 4 * 2 ^ mr := by
    intro x hx
    have hsplit : ∀ xs : List Word, (xs.map (wt x)).sum = xs.length + (xs.filter (bad x)).length := fun xs => by
      induction xs with
      | nil => simp
      | cons r tl ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons, ih]
          show (if bad x r = true then 2 else 1) + _ = _
          cases bad x r <;> simp <;> omega
    rw [hsplit, wordsOfLen_length]; have hbx := herr x hx; dsimp only [bad]; omega
  have hsum_tuples : ∀ (k : Nat) (x : Word), x.length = n →
      3 ^ k * ((wordTuples mr k).map (prodWt x)).sum ≤ (4 * 2 ^ mr) ^ k := fun k x hx => by
    induction k with
    | zero => simp [wordTuples, prodWt]
    | succ k ih =>
        have hfm : ∀ xs : List Word, ((xs.flatMap fun r => (wordTuples mr k).map (r :: ·)).map (prodWt x)).sum =
            (xs.map (wt x)).sum * ((wordTuples mr k).map (prodWt x)).sum := fun xs => by
          induction xs with
          | nil => simp
          | cons r tl iht =>
              have hm1 : (((wordTuples mr k).map (r :: ·)).map (prodWt x)).sum = wt x r * ((wordTuples mr k).map (prodWt x)).sum := by
                have hsc : ∀ (ys : List (List Word)), (ys.map fun rs => wt x r * prodWt x rs).sum = wt x r * (ys.map (prodWt x)).sum := fun ys => by
                  induction ys with | nil => simp | cons _ _ ihy => simp [ihy, Nat.mul_add]
                rw [List.map_map, ← hsc (wordTuples mr k)]
                congr 1; exact List.map_congr_left fun rs _ => hprod_cons x r rs
              simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, hm1, iht, Nat.add_mul]
        dsimp only [wordTuples]; rw [hfm]
        calc 3 ^ (k + 1) * (((wordsOfLen mr).map (wt x)).sum * ((wordTuples mr k).map (prodWt x)).sum)
            = (3 * ((wordsOfLen mr).map (wt x)).sum) * (3 ^ k * ((wordTuples mr k).map (prodWt x)).sum) := by rw [Nat.pow_succ]; ring
          _ ≤ (4 * 2 ^ mr) * (4 * 2 ^ mr) ^ k := Nat.mul_le_mul (hsum_single x hx) ih
          _ = (4 * 2 ^ mr) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hprod_ge : ∀ (x : Word) (rs : List Word), 2 ^ (rs.filter (bad x)).length ≤ prodWt x rs := fun x rs => by
    induction rs with
    | nil => simp [prodWt]
    | cons r tl ih =>
        rw [hprod_cons, List.filter_cons]; dsimp only [wt]
        cases bad x r
        · simp; exact ih
        · simp only [↓reduceIte, List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2]; exact Nat.mul_le_mul_left 2 ih
  -- Sum over all `(x, rs)` of `isBadTuple x rs`
  let isBadTuple (x : Word) (rs : List Word) : Nat := if m + 1 ≤ (rs.filter (bad x)).length then 1 else 0
  have hbad_x : ∀ x : Word, x.length = n →
      3 ^ t * 2 ^ (m + 1) * ((wordTuples mr t).map (isBadTuple x)).sum ≤ 4 ^ t * (2 ^ mr) ^ t := by
    intro x hx
    have hpt : ∀ rs : List Word, 2 ^ (m + 1) * isBadTuple x rs ≤ prodWt x rs := fun rs => by
      dsimp only [isBadTuple]; split_ifs with hle
      · rw [Nat.mul_one]; exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hle) (hprod_ge x rs)
      · exact Nat.zero_le _
    have hsum_le : 2 ^ (m + 1) * ((wordTuples mr t).map (isBadTuple x)).sum ≤ ((wordTuples mr t).map (prodWt x)).sum := by
      have : ∀ ys : List (List Word), 2 ^ (m + 1) * (ys.map (isBadTuple x)).sum ≤ (ys.map (prodWt x)).sum := fun ys => by
        induction ys with | nil => simp | cons a tl ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add]; exact Nat.add_le_add (hpt a) ih
      exact this (wordTuples mr t)
    have hmul := Nat.mul_le_mul_left (3 ^ t) hsum_le
    rw [← Nat.mul_assoc] at hmul
    have ht_b := hsum_tuples t x hx; rw [Nat.mul_pow] at ht_b
    exact Nat.le_trans hmul ht_b
  -- Total sum of `isBadTuple` over all `x ∈ wordsOfLen n` and `rs ∈ wordTuples mr t` is strictly `< (wordTuples mr t).length`!
  let badCount (rs : List Word) : Nat := ((wordsOfLen n).map fun x => isBadTuple x rs).sum
  have hswap : ((wordTuples mr t).map badCount).sum = ((wordsOfLen n).map fun x => ((wordTuples mr t).map (isBadTuple x)).sum).sum := by
    have hgen : ∀ (xs : List Word) (ys : List (List Word)),
        (ys.map fun rs => (xs.map fun x => isBadTuple x rs).sum).sum =
        (xs.map fun x => (ys.map fun rs => isBadTuple x rs).sum).sum := fun xs => by
      induction xs with
      | nil => intro ys; induction ys with | nil => rfl | cons _ _ ihy => simp [ihy]
      | cons x tl ihx =>
          intro ys; simp only [List.map_cons, List.sum_cons]; rw [← ihx ys]
          induction ys with | nil => simp | cons y tly ihy => simp only [List.map_cons, List.sum_cons]; omega
    exact hgen (wordsOfLen n) (wordTuples mr t)
  have htot_lt : ((wordTuples mr t).map badCount).sum < (wordTuples mr t).length := by
    rw [hswap, htuples_len]
    have hsum_x : 3 ^ t * 2 ^ (m + 1) * ((wordsOfLen n).map fun x => ((wordTuples mr t).map (isBadTuple x)).sum).sum ≤
        2 ^ n * (4 ^ t * (2 ^ mr) ^ t) := by
      have hgen : ∀ xs : List Word, (∀ x ∈ xs, x.length = n) →
          3 ^ t * 2 ^ (m + 1) * (xs.map fun x => ((wordTuples mr t).map (isBadTuple x)).sum).sum ≤ xs.length * (4 ^ t * (2 ^ mr) ^ t) := fun xs => by
        induction xs with
        | nil => intro _; simp
        | cons x tl ih =>
            intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
            rw [Nat.add_comm (tl.length * _)]
            exact Nat.add_le_add (hbad_x x (h x (List.mem_cons_self ..))) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
      simpa [wordsOfLen_length] using hgen (wordsOfLen n) (fun x hx => (mem_wordsOfLen_iff n x).mp hx)
    have hcoef_lt : 2 ^ n * 4 ^ t < 3 ^ t * 2 ^ (m + 1) := by
      -- `2^n * 4^(12n+1) = 2^(25n+2)` and `3^(12n+1) * 2^(6n+1)` → divide out `2^(6n+1)`: `2^(19n+1) < 3^(12n+1)` since `2^19 = 524288 < 531441 = 3^12`!
      have hpow : 2 ^ (19 * n + 1) < 3 ^ (12 * n + 1) := by
        have hstep : (2 ^ 19) ^ n ≤ (3 ^ 12) ^ n := Nat.pow_le_pow_left (by decide : 2 ^ 19 ≤ 3 ^ 12) n
        rw [← Nat.pow_mul, ← Nat.pow_mul] at hstep
        have h1 : 2 ^ (19 * n + 1) = 2 ^ (19 * n) * 2 := Nat.pow_succ _ _
        have h2 : 3 ^ (12 * n + 1) = 3 ^ (12 * n) * 3 := Nat.pow_succ _ _
        have hpos : 0 < 3 ^ (12 * n) := Nat.pow_pos (by decide)
        omega
      have hl : 2 ^ n * 4 ^ t = 2 ^ (19 * n + 1) * 2 ^ (m + 1) := by
        have h4 : 4 ^ t = 2 ^ (2 * t) := by rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
        rw [h4, ← Nat.pow_add, ← Nat.pow_add]; congr 1; dsimp only [t, m]; omega
      have ht_eq : t = 12 * n + 1 := by dsimp only [t, m]; omega
      rw [hl, ht_eq]
      exact Nat.mul_lt_mul_of_pos_right hpow (Nat.pow_pos (by decide))
    have hpos_mr : 0 < (2 ^ mr) ^ t := Nat.pow_pos (Nat.pow_pos (by decide))
    have hstrict : 2 ^ n * (4 ^ t * (2 ^ mr) ^ t) < (3 ^ t * 2 ^ (m + 1)) * (2 ^ mr) ^ t := by
      rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hcoef_lt hpos_mr
    have hlt2 := Nat.lt_of_le_of_lt hsum_x hstrict
    exact Nat.lt_of_mul_lt_mul_left hlt2
  -- Pigeonhole on `(wordTuples mr t)`: some `rs ∈ wordTuples mr t` has `badCount rs = 0`!
  have hpig : ∀ ys : List (List Word), (ys.map badCount).sum < ys.length → ∃ rs ∈ ys, badCount rs = 0 := fun ys => by
    induction ys with
    | nil => intro h; simp at h
    | cons y tl ih =>
        intro h; simp only [List.map_cons, List.sum_cons, List.length_cons] at h
        by_cases hy : badCount y = 0
        · exact ⟨y, List.mem_cons_self .., hy⟩
        · obtain ⟨rs, hrs, h0⟩ := ih (by omega); exact ⟨rs, List.mem_cons_of_mem _ hrs, h0⟩
  obtain ⟨rs, hrs_mem, hbc0⟩ := hpig (wordTuples mr t) htot_lt
  obtain ⟨hrs_len, hrs_el⟩ := htuples_mem t rs hrs_mem
  have hrs_len' : rs.length = 12 * n + 1 := by dsimp only [t, m] at hrs_len; omega
  refine ⟨rs, hrs_len', hrs_el, fun x hx => ?_⟩
  have hx_mem : x ∈ wordsOfLen n := (mem_wordsOfLen_iff n x).mpr hx
  have hzero : isBadTuple x rs = 0 := by
    have hle : isBadTuple x rs ≤ badCount rs := by
      have : ∀ xs : List Word, x ∈ xs → isBadTuple x rs ≤ (xs.map fun y => isBadTuple y rs).sum := fun xs => by
        induction xs with
        | nil => intro h; cases h
        | cons a tl ih =>
            intro h; rcases List.mem_cons.mp h with rfl | h
            · simp
            · simp only [List.map_cons, List.sum_cons]; have := ih h; omega
      exact this (wordsOfLen n) hx_mem
    omega
  have hnot_bad : ¬ (m + 1 ≤ (rs.filter (bad x)).length) := by
    intro hle; simp only [isBadTuple, hle, ↓reduceIte] at hzero; omega
  have hsum_part : (rs.filter fun r => decide (f x r = L x)).length + (rs.filter (bad x)).length = rs.length := by
    have heq : rs.filter (bad x) = rs.filter fun r => !decide (f x r = L x) := by
      congr 1; funext r; dsimp only [bad]; by_cases h : f x r = L x <;> simp [h]
    rw [heq]; exact filter_compl_length (fun r => decide (f x r = L x)) rs
  dsimp only [m] at hnot_bad; omega

/-- **Uniform `BinaryMachine` `OMA ⊆ P/poly` (choice-free)**:
every uniform `InBM_OMA` language belongs to `InPPoly` via weight-2/1 Adleman derandomization
combined with `combineMajorityCircuit` and `bm_pairPacket_slice_circuit`. -/
theorem inBM_OMA_implies_inPPoly {L : Word → Bool} (h : InBM_OMA L) : InPPoly L := by
  rcases h with ⟨_, p, cw, kw, cr, kr, ct, kt, hOMA⟩
  let C_wr := 2 * cw + cr + 2; let K_wr := max kw kr
  obtain ⟨C_g, K_g, hC⟩ := bm_pairPacket_slice_circuit p C_wr K_wr ct kt
  let C_M := 13 * C_g + 1200; let K_M := K_g + 2
  refine ⟨8 * (C_M + 2) ^ 2, 2 * (K_M + 1), fun n => ?_⟩
  set mr := cr * (n + 1) ^ kr
  obtain ⟨w, hw, hspec⟩ := hOMA n
  let f (x r : Word) : Bool := decide (BinaryMachine.evaluate p (triplePacket x w r) (bmClock ct kt (triplePacket x w r)) = some true)
  have herr : ∀ x : Word, x.length = n → 3 * ((wordsOfLen mr).filter fun r => decide (f x r ≠ L x)).length ≤ 2 ^ mr := by
    intro x hx
    have hsum : ((wordsOfLen mr).filter fun r => decide (f x r = true)).length +
        ((wordsOfLen mr).filter fun r => decide (f x r = false)).length = 2 ^ mr := by
      have heq : (wordsOfLen mr).filter (fun r => decide (f x r = false)) =
          (wordsOfLen mr).filter (fun r => !decide (f x r = true)) := by
        congr 1; funext r; cases f x r <;> rfl
      rw [heq]; simpa [wordsOfLen_length] using filter_compl_length (fun r => decide (f x r = true)) (wordsOfLen mr)
    cases hLx : L x with
    | true =>
        have hgood := (hspec x hx).1 hLx
        have heq1 : ((wordsOfLen mr).filter fun r => decide (f x r ≠ true)) = ((wordsOfLen mr).filter fun r => decide (f x r = false)) := by
          congr 1; ext r; cases f x r <;> rfl
        have heq2 : ((wordsOfLen mr).filter fun r => decide (f x r = true)) = ((wordsOfLen mr).filter fun r => decide (BinaryMachine.evaluate p (triplePacket x w r) (bmClock ct kt (triplePacket x w r)) = some true)) := by
          congr 1; ext r; simp [f]
        rw [heq1]; rw [heq2] at hsum; dsimp only [mr] at hsum ⊢; omega
    | false =>
        have hbad := (hspec x hx).2 (by simp [hLx]) w hw
        have heq1 : ((wordsOfLen mr).filter fun r => decide (f x r ≠ false)) = ((wordsOfLen mr).filter fun r => decide (BinaryMachine.evaluate p (triplePacket x w r) (bmClock ct kt (triplePacket x w r)) = some true)) := by
          congr 1; ext r; simp [f]
        rw [heq1]; exact hbad
  obtain ⟨rs, hrs_len, hrs_el, hmaj⟩ := adleman_good_coin_tuple L f n mr herr
  have hwr_bnd : ∀ r : Word, r.length = mr → (pairPacket w r).length ≤ C_wr * (n + 1) ^ K_wr := fun r hr => by
    have h1 : (n + 1) ^ kw ≤ (n + 1) ^ K_wr := pow_le_pow_mono (by omega) (Nat.le_max_left _ _)
    have h2 : (n + 1) ^ kr ≤ (n + 1) ^ K_wr := pow_le_pow_mono (by omega) (Nat.le_max_right _ _)
    have h3 : 1 ≤ (n + 1) ^ K_wr := Nat.one_le_pow _ _ (by omega)
    have h4 : C_wr * (n + 1) ^ K_wr = 2 * (cw * (n + 1) ^ K_wr) + cr * (n + 1) ^ K_wr + 2 * (n + 1) ^ K_wr := by dsimp only [C_wr]; ring
    have hcw := Nat.mul_le_mul_left cw h1; have hcr := Nat.mul_le_mul_left cr h2
    simp only [pairPacket, pairProof_length, hr]; omega
  obtain ⟨Cs, hCs_len, hCs⟩ := list_exists_of_forall
    (P := fun i (C : OracleCircuit.Circuit) => C.gates.length ≤ C_g * (n + 1) ^ K_g ∧
      C.WellFormed ∧ C.varCount = n ∧ (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
      ∀ x : Word, x.length = n → evalPure C x = f x (rs[i]?.getD []))
    (12 * n + 1) (fun i hi => by
      have hi_rs : i < rs.length := by omega
      obtain ⟨C, hgl, hwf, hvc, hp, hev⟩ := hC n (pairPacket w rs[i]) (hwr_bnd rs[i] (hrs_el rs[i] (List.getElem_mem hi_rs)))
      exact ⟨C, hgl, hwf, hvc, hp, fun x hx => by
        rw [List.getElem?_eq_getElem hi_rs, Option.getD_some]; exact hev x hx⟩)
  set M := combineMajorityCircuit n Cs (6 * n + 1)
  obtain ⟨hwfM, hvcM, hpM, hglM, hevM⟩ := combineMajorityCircuit_spec n Cs (6 * n + 1) (by omega)
    (fun C hC => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC; exact ⟨(hCs i (by omega)).2.1, (hCs i (by omega)).2.2.1, (hCs i (by omega)).2.2.2.1⟩)
  have hsum_g : (Cs.map fun C => C.gates.length).sum ≤ (12 * n + 1) * (C_g * (n + 1) ^ K_g) := by
    have : ∀ xs : List OracleCircuit.Circuit, (∀ C ∈ xs, C.gates.length ≤ C_g * (n + 1) ^ K_g) →
        (xs.map fun C => C.gates.length).sum ≤ xs.length * (C_g * (n + 1) ^ K_g) := fun xs => by
      induction xs with
      | nil => intro _; simp
      | cons a tl ih =>
          intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
          have h1 := h a (List.mem_cons_self ..); have h2 := ih (fun C hC => h C (List.mem_cons_of_mem _ hC)); omega
    simpa [hCs_len] using this Cs (fun C hC => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC; exact (hCs i (by omega)).1)
  have hM_gates : M.gates.length ≤ C_M * (n + 1) ^ K_M := by
    have h12 : 12 * n + 1 ≤ 13 * (n + 1) := by omega
    have h12s : (12 * n + 1 + 1) ^ 2 ≤ 200 * (n + 1) ^ 2 := by
      have : 12 * n + 1 + 1 ≤ 14 * (n + 1) := by omega
      have hp := Nat.pow_le_pow_left this 2; rw [Nat.mul_pow] at hp; omega
    have h2K : (n + 1) ^ 2 ≤ (n + 1) ^ K_M := pow_le_pow_mono (by omega) (by dsimp only [K_M]; omega)
    have h1K : (n + 1) * (n + 1) ^ K_g ≤ (n + 1) ^ K_M := by
      rw [show (n + 1) * (n + 1) ^ K_g = (n + 1) ^ (K_g + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
      exact pow_le_pow_mono (by omega) (by dsimp only [K_M]; omega)
    have ht1 : (12 * n + 1) * (C_g * (n + 1) ^ K_g) ≤ 13 * C_g * (n + 1) ^ K_M := by
      calc (12 * n + 1) * (C_g * (n + 1) ^ K_g) ≤ (13 * (n + 1)) * (C_g * (n + 1) ^ K_g) := Nat.mul_le_mul_right _ h12
        _ = 13 * C_g * ((n + 1) * (n + 1) ^ K_g) := by ring
        _ ≤ 13 * C_g * (n + 1) ^ K_M := Nat.mul_le_mul_left _ h1K
    have ht2 : 6 * (Cs.length + 1) ^ 2 ≤ 1200 * (n + 1) ^ K_M := by
      have h6 := Nat.mul_le_mul_left 6 h12s
      have h1200 := Nat.mul_le_mul_left 1200 h2K
      rw [hCs_len]; omega
    have hCM : C_M * (n + 1) ^ K_M = 13 * C_g * (n + 1) ^ K_M + 1200 * (n + 1) ^ K_M := Nat.add_mul ..
    dsimp only [M] at hglM ⊢; omega
  refine ⟨M, pure_circuit_poly_encode_le M C_M K_M n hwfM hvcM hpM hM_gates, hwfM, hvcM, fun x hx => ?_⟩
  rw [hevM x hx]
  have hcnt_eq : (Cs.filter fun C => evalPure C x).length = (rs.filter fun r => f x r).length := by
    have hgen : ∀ (k : Nat) (hk : k ≤ 12 * n + 1),
        ((Cs.take k).filter fun C => evalPure C x).length = ((rs.take k).filter fun r => f x r).length := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
          intro hk
          have h1 : Cs.take (k + 1) = Cs.take k ++ [Cs[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
          have h2 : rs.take (k + 1) = rs.take k ++ [rs[k]'(by omega)] := List.take_succ_eq_append_getElem (by omega)
          rw [h1, h2, List.filter_append, List.filter_append, List.length_append, List.length_append, ih (by omega)]
          have hev_k := (hCs k (by omega)).2.2.2.2 x hx
          rw [List.getElem?_eq_getElem (by omega : k < rs.length), Option.getD_some] at hev_k
          cases hfk : f x rs[k] <;> simp [hev_k, hfk]
    have h := hgen (12 * n + 1) (Nat.le_refl _)
    rw [List.take_of_length_le (by omega : Cs.length ≤ 12 * n + 1), List.take_of_length_le (by omega : rs.length ≤ 12 * n + 1)] at h
    exact h
  rw [hcnt_eq]
  have hmaj_x := hmaj x hx
  cases hLx : L x with
  | true =>
      have hge : 6 * n + 1 ≤ (rs.filter fun r => f x r).length := by
        simpa [hLx] using hmaj_x
      simp [hge]
  | false =>
      have hsum : (rs.filter fun r => f x r).length + (rs.filter fun r => decide (f x r = false)).length = rs.length := by
        have heq : rs.filter (fun r => decide (f x r = false)) = rs.filter (fun r => !f x r) := by
          congr 1; funext r; cases f x r <;> rfl
        rw [heq]; exact filter_compl_length (fun r => f x r) rs
      have hge : 6 * n + 1 ≤ (rs.filter fun r => decide (f x r = false)).length := by simpa [hLx] using hmaj_x
      have hlt : ¬ (6 * n + 1 ≤ (rs.filter fun r => f x r).length) := by omega
      simp [hlt]

/-- **Unconditional Uniform `BinaryMachine` `P/poly` Ceiling (choice-free)**:
every uniform input-oblivious class in the Hirsch–Volkovich lattice (`InBM_ONP`, `InBM_OMA`,
`InBM_OM`, `InBM_OM_OGTD`, `InBM_OMIN`, `InBM_O2P_Uniform`) is unconditionally contained in `InPPoly`. -/
theorem uniform_bm_om_ppoly_ceiling (L : Word → Bool) :
    (InBM_ONP L → InPPoly L) ∧
    (InBM_OMA L → InPPoly L) ∧
    (InBM_OM L → InPPoly L) ∧
    (InBM_OM_OGTD L → InPPoly L) ∧
    (InBM_OMIN L → InPPoly L) ∧
    (InBM_O2P_Uniform L → InPPoly L) :=
  ⟨inBM_ONP_implies_inPPoly, inBM_OMA_implies_inPPoly, inBM_OM_implies_inPPoly,
   inBM_OM_OGTD_implies_inPPoly, inBM_OMIN_implies_inPPoly, inBM_O2P_Uniform_implies_inPPoly⟩

/-- **Ceiling Barrier Corollary**: no language outside `InPPoly` (such as
`ConstructiveKarpLipton.diagonalHardLang`) can belong to any class in the uniform
`BinaryMachine` oblivious lattice. -/
theorem uniform_bm_om_ppoly_ceiling_blocks_superpoly {L : Word → Bool} (hnot : ¬InPPoly L) :
    ¬InBM_ONP L ∧ ¬InBM_OMA L ∧ ¬InBM_OM L ∧ ¬InBM_OM_OGTD L ∧ ¬InBM_OMIN L ∧ ¬InBM_O2P_Uniform L :=
  let c := uniform_bm_om_ppoly_ceiling L
  ⟨fun h => hnot (c.1 h), fun h => hnot (c.2.1 h), fun h => hnot (c.2.2.1 h),
   fun h => hnot (c.2.2.2.1 h), fun h => hnot (c.2.2.2.2.1 h), fun h => hnot (c.2.2.2.2.2 h)⟩

/-- **Complete Uniform `BinaryMachine` Hirsch–Volkovich Inclusion Lattice (choice-free)**:
summarizes all uniform clocked-`BinaryMachine` inclusions, complement closure of `InBM_OM`,
exact equivalence `InBM_O2P_Uniform ↔ InBM_ONP_prONP`, and the `InPPoly` ceiling. -/
theorem uniform_bm_om_inclusion_lattice (L : Word → Bool) :
    (SATCertificate.InP L → InBM_ONP L) ∧
    (InBM_ONP L → InBM_OM L) ∧
    (InBM_ONP L → InBM_OMA L) ∧
    (InBM_OM L → InBM_OMIN L ∧ InBM_O2P_Uniform L ∧ InPPoly L) ∧
    (InBM_OM L → InBM_OM (fun x => !L x)) ∧
    (InBM_OM_OGTD L → InBM_OM L ∧ InBM_OMA L) ∧
    (InBM_O2P_Uniform L ↔ InBM_ONP_prONP L) :=
  ⟨inP_implies_inBM_ONP, inBM_ONP_implies_inBM_OM, inBM_ONP_implies_inBM_OMA,
   fun h => ⟨inBM_OM_implies_inBM_OMIN h, inBM_OM_implies_inBM_O2P_Uniform h, inBM_OM_implies_inPPoly h⟩,
   inBM_OM_compl,
   fun h => ⟨inBM_OM_OGTD_implies_inBM_OM h, inBM_OM_OGTD_implies_inBM_OMA h⟩,
   inBM_O2P_Uniform_iff_inBM_ONP_prONP L⟩

/-! ### Constructive Zero-`LEM` Finite-Window Dichotomy -/

/-- Exact `BinaryMachine.Block` prefix decision tree reading the first `d` input bits of `x`
to compute `evalTable m T (x.take m)` for any fixed `(m, T)`. -/
private def prefixTreeBlock (m : Nat) (T : Word) : Nat → Word → Block 2
  | 0, acc => passJump (k := 2) (if evalTable m T acc.reverse then 1 else 0)
  | d + 1, acc =>
      let b0 := prefixTreeBlock m T d (false :: acc)
      let b1 := prefixTreeBlock m T d (true :: acc)
      let bNil := passJump (k := 2) (if evalTable m T acc.reverse then 1 else 0)
      seq3 (Block.branch3 (0, 2) (1, 2) (2, 2)) bNil b0 b1

private theorem prefixTreeBlock_len_pos (m : Nat) (T : Word) (d : Nat) (acc : Word) :
    0 < (prefixTreeBlock m T d acc).len := by
  cases d with
  | zero => exact passJump_len_pos _
  | succ _ => simp [prefixTreeBlock, seq3_len, Block.branch3]

private theorem prefixTreeBlock_exec {p : Program} (m : Nat) (T : Word) :
    ∀ (d : Nat) (acc xs : Word) (L : List Symbol) (M : Nat) {base : Nat} {exits : Fin 2 → Nat},
      Installed (prefixTreeBlock m T d acc) p base exits →
      ∃ t td, t ≤ 2 * d + 2 ∧
        Executes (step p) (base, L, (xs.map some ++ blanks M).head?.getD none, (xs.map some ++ blanks M).tail) t
          (exits (if evalTable m T (acc.reverse ++ xs.take d) then 1 else 0), td)
  | 0, acc, xs, L, M, _, _, h => by
      simp only [List.take_zero, List.append_nil]; exact ⟨1, _, by omega, passJump_exec h _⟩
  | d + 1, acc, xs, L, M, base, exits, h => by
      unfold prefixTreeBlock at h
      obtain ⟨iBr, iNil, i0, i1⟩ := SATUniversalSearch.seq3_parts h (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      cases xs with
      | nil =>
          have hhd : (([] : Word).map some ++ blanks M).head?.getD none = none := by cases M <;> rfl
          rw [hhd]
          have eb := Block.branch3_exec iBr (t := (L, none, (([] : Word).map some ++ blanks M).tail))
            (t' := BinaryMachine.right (L, none, (([] : Word).map some ++ blanks M).tail)) rfl
          simp only [exits3_zero, entry_of_pos (passJump_len_pos _)] at eb
          simp only [List.take_nil, List.append_nil]
          exact ⟨2, _, by omega, execComp eb (passJump_exec iNil _)⟩
      | cons b tl =>
          have hhd : ((b :: tl).map some ++ blanks M).head?.getD none = some b := rfl
          have htl : ((b :: tl).map some ++ blanks M).tail = tl.map some ++ blanks M := rfl
          rw [hhd, htl]
          cases b
          · have eb := Block.branch3_exec iBr (t := (L, some false, tl.map some ++ blanks M))
              (t' := BinaryMachine.right (L, some false, tl.map some ++ blanks M)) rfl
            simp only [exits3_one, entry_of_pos (prefixTreeBlock_len_pos m T d _)] at eb
            have hstep_r : BinaryMachine.right (L, some false, tl.map some ++ blanks M) =
                (some false :: L, (tl.map some ++ blanks M).head?.getD none, (tl.map some ++ blanks M).tail) := by
              cases tl with | nil => cases M <;> rfl | cons _ _ => rfl
            rw [hstep_r] at eb
            obtain ⟨t1, td1, ht1, e1⟩ := prefixTreeBlock_exec m T d (false :: acc) tl (some false :: L) M i0
            have hrev : (false :: acc).reverse ++ tl.take d = acc.reverse ++ (false :: tl).take (d + 1) := by
              simp [List.reverse_cons, List.take_succ_cons, List.append_assoc]
            rw [hrev] at e1; exact ⟨1 + t1, td1, by omega, execComp eb e1⟩
          · have eb := Block.branch3_exec iBr (t := (L, some true, tl.map some ++ blanks M))
              (t' := BinaryMachine.right (L, some true, tl.map some ++ blanks M)) rfl
            simp only [exits3_two, entry_of_pos (prefixTreeBlock_len_pos m T d _)] at eb
            have hstep_r : BinaryMachine.right (L, some true, tl.map some ++ blanks M) =
                (some true :: L, (tl.map some ++ blanks M).head?.getD none, (tl.map some ++ blanks M).tail) := by
              cases tl with | nil => cases M <;> rfl | cons _ _ => rfl
            rw [hstep_r] at eb
            obtain ⟨t1, td1, ht1, e1⟩ := prefixTreeBlock_exec m T d (true :: acc) tl (some true :: L) M i1
            have hrev : (true :: acc).reverse ++ tl.take d = acc.reverse ++ (true :: tl).take (d + 1) := by
              simp [List.reverse_cons, List.take_succ_cons, List.append_assoc]
            rw [hrev] at e1; exact ⟨1 + t1, td1, by omega, execComp eb e1⟩

private theorem fixedTableDuelLang_inP (S : Nat) :
    SATCertificate.InP (SymmetricAlternationKannan.fixedTableDuelLang S) := by
  let m := prefixVarCount S; let T := firstHardTable m S
  let B : Block 2 := (Block.branch3 (0, 2) (0, 2) (0, 2)).seq (prefixTreeBlock m T m [])
  let p := runBoolBlock B
  refine ⟨p, 2 * m + 5, 0, fun x => ?_⟩
  have h1 : 1 + ((2 * m + 3) + 1) = (2 * m + 5) * (x.length + 1) ^ 0 := by simp; omega
  rw [← h1]
  refine OptimalProofSystems.runBoolBlock_eval (B := B) (by simp [B, Block.seq_len, Block.branch3])
    (x := x) (fuel := 2 * m + 3) (ans := SymmetricAlternationKannan.fixedTableDuelLang S x) ?_
  intro exB hInst
  have iStep := hInst.seq_left (Or.inl (by decide))
  have iTree := hInst.seq_right
  have henc : encodeFields [x] ++ blanks 0 = x.map some ++ blanks 1 := by
    simp [encodeFields, blanks]
  rw [henc]
  have e0 := Block.branch3_exec iStep (t := ([], none, x.map some ++ blanks 1))
    (t' := BinaryMachine.right ([], none, x.map some ++ blanks 1)) rfl
  simp only [exits1_app, entry_of_pos (prefixTreeBlock_len_pos m T m [])] at e0
  have hstep0 : BinaryMachine.right ([], none, x.map some ++ blanks 1) =
      ([none], (x.map some ++ blanks 1).head?.getD none, (x.map some ++ blanks 1).tail) := by
    cases x <;> rfl
  rw [hstep0] at e0
  obtain ⟨t, td, ht, ex0⟩ := prefixTreeBlock_exec m T m [] x [none] 1 iTree
  simp only [List.reverse_nil, List.nil_append] at ex0
  exact ⟨1 + t, td, by omega, execComp e0 ex0⟩

/-- Computable finite-window counterexample search for `SATCertificate.satWord` over
`[N₀, synthMaxLen (prefixVarCount S₀) S₀)`. -/
def uniformOMWindowCounterexample? (c k N₀ : Nat) : Option Nat :=
  let n₀ := SymmetricAlternationKannan.windowTargetLen c k N₀
  let S₀ := c * (n₀ + 1) ^ k
  let M₀ := KannanTheorem.synthMaxLen (prefixVarCount S₀) S₀
  (List.range M₀).find? fun l =>
    decide (N₀ ≤ l) && !KannanTheorem.hasCircuitBool SATCertificate.satWord l (c * (l + 1) ^ k)

/-- **Constructive Zero-`LEM` Uniform `BinaryMachine` `OM` Finite-Window Dichotomy (`[propext, Quot.sound]`)**:
for every `(c, k, N₀)`, without `Classical.em`, `uniformOMWindowCounterexample?` computably produces either:
1. an explicit slice `l ∈ [N₀, M₀)` witnessing `¬HasCircuitOfBitSize SATCertificate.satWord l (c * (l + 1)^k)`, or
2. BOTH an explicit pure circuit-list witness `clist₀` certifying `satSelfReduceProg` on every formula of
   length `< M₀` AND `InBM_OM (fixedTableDuelLang S₀)` with `N₀ ≤ n₀` and `¬HasCircuitOfBitSize (fixedTableDuelLang S₀) n₀ S₀`. -/
theorem constructive_uniform_bm_om_window_dichotomy (c k N₀ : Nat) :
    let n₀ := SymmetricAlternationKannan.windowTargetLen c k N₀
    let S₀ := c * (n₀ + 1) ^ k
    let M₀ := KannanTheorem.synthMaxLen (prefixVarCount S₀) S₀
    (∃ l : Nat, N₀ ≤ l ∧ l < M₀ ∧
      ¬HasCircuitOfBitSize SATCertificate.satWord l (c * (l + 1) ^ k)) ∨
    ((∃ clist₀ : Word, ∀ x : Word, x.length < M₀ →
        (SATCertificate.satWord x = true →
          BinaryMachine.evaluate satSelfReduceProg (pairPacket x clist₀)
            (bmClock (60000000000000 * 5 ^ 5 + 3) 5 (pairPacket x clist₀)) = some true) ∧
        (SATCertificate.satWord x = false → ∀ cl' : Word,
          BinaryMachine.evaluate satSelfReduceProg (pairPacket x cl')
            (bmClock (60000000000000 * 5 ^ 5 + 3) 5 (pairPacket x cl')) = some false)) ∧
      InBM_OM (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧ N₀ ≤ n₀ ∧
      ¬HasCircuitOfBitSize (SymmetricAlternationKannan.fixedTableDuelLang S₀) n₀ S₀) := by
  let n₀ := SymmetricAlternationKannan.windowTargetLen c k N₀
  let S₀ := c * (n₀ + 1) ^ k
  let M₀ := KannanTheorem.synthMaxLen (prefixVarCount S₀) S₀
  cases hce : uniformOMWindowCounterexample? c k N₀ with
  | some l =>
      have hl_mem := List.mem_of_find?_eq_some hce
      have hcond := List.find?_some hce
      simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl_mem hcond
      refine Or.inl ⟨l, hcond.1, hl_mem, fun hhas => ?_⟩
      rw [(KannanTheorem.hasCircuitBool_eq_true_iff SATCertificate.satWord l (c * (l + 1) ^ k)).mpr hhas] at hcond
      exact Bool.noConfusion hcond.2
  | none =>
      have hnone := List.find?_eq_none.mp hce
      have h_all : ∀ l < M₀, ∃ C : OracleCircuit.Circuit, ComputesSlice C SATCertificate.satWord l := fun l hl => by
        by_cases hN : N₀ ≤ l
        · have hf := hnone l (List.mem_range.mpr hl)
          have htr : KannanTheorem.hasCircuitBool SATCertificate.satWord l (c * (l + 1) ^ k) = true := by
            cases h : KannanTheorem.hasCircuitBool SATCertificate.satWord l (c * (l + 1) ^ k)
            · exfalso; simp [hN, h] at hf
            · rfl
          obtain ⟨C, _, hcs⟩ := (KannanTheorem.hasCircuitBool_eq_true_iff SATCertificate.satWord l (c * (l + 1) ^ k)).mp htr
          exact ⟨C, hcs⟩
        · exact ⟨KannanTheorem.truthTableCircuit SATCertificate.satWord l,
            KannanTheorem.truthTableCircuit_computesSlice SATCertificate.satWord l⟩
      obtain ⟨Cs, hCs_len, hCs⟩ := list_exists_of_forall (P := fun l C => ComputesSlice C SATCertificate.satWord l) M₀ h_all
      refine Or.inr ⟨⟨encodePureCircuitList Cs, fun x hx => ?_⟩,
        inBM_ONP_implies_inBM_OM (inP_implies_inBM_ONP (fixedTableDuelLang_inP S₀)),
        Nat.le_max_left N₀ _, SymmetricAlternationKannan.fixedTableDuelLang_not_size c k N₀⟩
      have hsc := satSelfReduceProg_sound_and_complete x
      exact ⟨fun hsat => hsc.2 Cs (fun l hl => by
          have hlt : l < Cs.length := by dsimp only [M₀, S₀, n₀] at hCs_len; omega
          exact ⟨Cs[l], List.getElem?_eq_getElem hlt, hCs l (by omega)⟩) hsat,
        fun hunsat cl' => by
          rw [satSelfReduceProg_spec]
          cases h : satSelfReduceSpecFn (pairPacket x cl') with
          | false => rfl
          | true =>
              exfalso
              have htr : BinaryMachine.evaluate satSelfReduceProg (pairPacket x cl')
                  (bmClock (60000000000000 * 5 ^ 5 + 3) 5 (pairPacket x cl')) = some true := by
                rw [satSelfReduceProg_spec, h]
              exact Bool.noConfusion (hunsat.symm.trans (hsc.1 cl' htr))⟩

/-- **Unified Synthesis Theorem**: bundles the complete uniform clocked-`BinaryMachine`
Hirsch–Volkovich inclusion lattice, unconditional `InPPoly` ceiling, ultimate Karp–Lipton
collapse (`InPPoly satWord → PH ⊆ OM`), and computable zero-`LEM` finite-window dichotomy. -/
theorem uniform_bm_om_synthesis :
    (∀ L : Word → Bool,
      (SATCertificate.InP L → InBM_ONP L) ∧
      (InBM_ONP L → InBM_OM L) ∧
      (InBM_OM L → InBM_OMIN L ∧ InBM_O2P_Uniform L ∧ InPPoly L) ∧
      (InBM_OM L → InBM_OM (fun x => !L x)) ∧
      (InBM_OM_OGTD L → InBM_OM L ∧ InBM_OMA L) ∧
      (InBM_O2P_Uniform L ↔ InBM_ONP_prONP L)) ∧
    (∀ L : Word → Bool, InBM_OMA L → InPPoly L) ∧
    (InPPoly SATCertificate.satWord →
      (∀ L : Word → Bool, SATCertificate.InNP L → InBM_ONP L) ∧
      (∀ L : Word → Bool, KannanTheorem.InBM_Sigma2P L → InBM_OM L) ∧
      (∀ L : Word → Bool, KannanTheorem.InBM_Pi2P L → InBM_OM L) ∧
      (∀ L : Word → Bool, InBM_PH L → InBM_OM L)) :=
  ⟨fun L => let u := uniform_bm_om_inclusion_lattice L
     ⟨u.1, u.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, u.2.2.2.2.2.2⟩,
   fun _ => inBM_OMA_implies_inPPoly,
   fun h => let u := uniform_bm_ultimate_karp_lipton_collapse_to_OM h
     ⟨u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2⟩⟩

end DichotomyAndCeiling

end PPolyCeilingAndDichotomy

end PNP.UniformOMCollapse
