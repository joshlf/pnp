import PNP.PV1ToExtendedFregeEqAxioms

/-!
# Cook's Propositional Translation from `PV₁` to Polynomial-Size Extended Frege

This module establishes Stephen Cook's (STOC 1975) fundamental propositional correspondence
between Cobham's bounded-arithmetic sequent calculus `PV₁` (`PNP.PV1BoundedArithmetic`) and
Extended Frege (`EFDeriv`, `EFProof`, and `efSystem` in `PNP.ExtendedFregeTFNPWitnessing`):

1. **Bit-Blasted Quantifier-Free Sequent Translation (`seqCircuit`, `translateSeq`,
   `pv1EqTautology`):**
   Every quantifier-free `PV₁` sequent `Γ ⇒ Δ` in `ctx` free variables and bit-length parameter
   `n : ℕ` compiles into a uniform polynomial-size Boolean circuit (`seqCircuit n Γ Δ`) whose
   extension-defined propositional output `translateSeq n Γ Δ` (`seqOutFormula n Γ Δ` under
   `gateEquivHyps (seqCircuit n Γ Δ).gates`) holds if and only if `evalQF` validates `Γ ⇒ Δ` on
   all `n`-bit inputs. For equations `t₁ = t₂`, `evalPV1Circuit_eq_natBits` certifies exact
   bit-for-bit agreement with `evalTerm`.

2. **Cook's Simulation Theorem (`pv1_proof_translates_to_poly_ef`):**
   Every `PV₁` open-sequent proof `PV1SeqProof false Γ Δ .bot` translates by structural
   induction into a family of `EFDeriv` derivations of `translateSeq n Γ Δ` of explicit
   polynomial size `≤ c * (n + 1) ^ k`. The binary-halving induction rule `pind` is simulated
   in `O(W_t(n) · poly(n))` Extended Frege steps by chaining `W_t(n)` binary-halving copies via
   shared extension definitions (`efDeriv_elimExtHyps` and additive `efDeriv_mp`), avoiding any
   exponential formula blowup.

3. **Tseitin `EFProof` Compilation & Superpolynomial Unprovability Barriers:**
   Converting gate extension hypotheses into Tseitin failure CNFs (`pv1FailureCNF n Γ Δ`)
   produces closed Extended Frege refutations (`efProof_of_pv1SeqProof`) of polynomial size.
   Consequently, any family of tautologies or unsatisfiable CNFs (`efSystem`, including
   weak-Ramsey / witness-reduction families such as `wrpCNFFamily`) requiring superpolynomial
   Extended Frege proofs cannot be proved universally in `PV₁`
   (`ef_superpoly_lower_bound_implies_pv1_unprovable`, `pv1_unprovability_of_ef_hard_tautologies`,
   and `cook_pv1_ef_correspondence_synthesis`).

All constructions and theorems in this module are strictly choice-free (`[propext, Quot.sound]`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PV1ToExtendedFregeTranslation

open PNP.PV1BoundedArithmetic
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing
open PNP.PV1ToExtendedFregeCore
open PNP.PV1ToExtendedFregeAxioms
open PNP.PV1ToExtendedFregeVectorAlgebra
open PNP.PV1ToExtendedFregeCongruence
open PNP.PV1ToExtendedFregeEqAxioms

/-! ## Section 1: Propositional Translation of `PV₁` Equations and Open Sequents -/

section SequentTranslation

/-- Encode an antecedent list `Γ : List (PV1QFFormula b ctx)` as a right-nested conjunction
terminated by `.top`. -/
def conjQF {b : Bool} {ctx : ℕ} : List (PV1QFFormula b ctx) → PV1QFFormula b ctx
  | [] => .top
  | φ :: rest => .conj φ (conjQF rest)

/-- Encode a succedent list `Δ : List (PV1QFFormula b ctx)` as a right-nested disjunction
terminated by `.bot`. -/
def disjQF {b : Bool} {ctx : ℕ} : List (PV1QFFormula b ctx) → PV1QFFormula b ctx
  | [] => .bot
  | φ :: rest => .disj φ (disjQF rest)

/-- Encode a quantifier-free `PV₁` sequent `Γ ⇒ Δ` as the single implication
`conjQF Γ → disjQF Δ`. -/
def seqQFFormula {b : Bool} {ctx : ℕ} (Γ Δ : List (PV1QFFormula b ctx)) : PV1QFFormula b ctx :=
  .impl (conjQF Γ) (disjQF Δ)

/-- Semantic evaluation of `conjQF Γ`: true iff every formula in `Γ` evaluates to `true`. -/
theorem evalQF_conjQF (α : OracleFamily) {b : Bool} {ctx : ℕ} (ρ : Fin ctx → ℕ) (Γ : List (PV1QFFormula b ctx)) :
    evalQF α ρ (conjQF Γ) = true ↔ ∀ γ ∈ Γ, evalQF α ρ γ = true := by
  induction Γ with
  | nil => simp [conjQF, evalQF]
  | cons φ rest ih =>
      simp only [conjQF, evalQF, Bool.and_eq_true, List.mem_cons]; constructor
      · intro ⟨hφ, hrest⟩ γ hmem
        rcases hmem with rfl | hmem'
        · exact hφ
        · exact (ih.mp hrest) γ hmem'
      · intro hall; exact ⟨hall φ (Or.inl rfl), ih.mpr (fun γ hmem => hall γ (Or.inr hmem))⟩

/-- Semantic evaluation of `disjQF Δ`: true iff some formula in `Δ` evaluates to `true`. -/
theorem evalQF_disjQF (α : OracleFamily) {b : Bool} {ctx : ℕ} (ρ : Fin ctx → ℕ) (Δ : List (PV1QFFormula b ctx)) :
    evalQF α ρ (disjQF Δ) = true ↔ ∃ δ ∈ Δ, evalQF α ρ δ = true := by
  induction Δ with
  | nil => simp [disjQF, evalQF]
  | cons φ rest ih =>
      simp only [disjQF, evalQF, Bool.or_eq_true, List.mem_cons]; constructor
      · intro h
        rcases h with hφ | hrest
        · exact ⟨φ, Or.inl rfl, hφ⟩
        · obtain ⟨δ, hmem, hδ⟩ := ih.mp hrest; exact ⟨δ, Or.inr hmem, hδ⟩
      · rintro ⟨δ, rfl | hmem, hδ⟩
        · exact Or.inl hδ
        · exact Or.inr (ih.mpr ⟨δ, hmem, hδ⟩)

/-- Semantic evaluation of `seqQFFormula Γ Δ`: true iff whenever all antecedents in `Γ` hold,
at least one succedent in `Δ` holds. -/
theorem evalQF_seqQFFormula (α : OracleFamily) {b : Bool} {ctx : ℕ} (ρ : Fin ctx → ℕ)
    (Γ Δ : List (PV1QFFormula b ctx)) :
    evalQF α ρ (seqQFFormula Γ Δ) = true ↔ ((∀ γ ∈ Γ, evalQF α ρ γ = true) → ∃ δ ∈ Δ, evalQF α ρ δ = true) := by
  simp only [seqQFFormula, evalQF, Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    Bool.eq_false_iff, ne_eq, evalQF_conjQF, evalQF_disjQF]
  exact imp_iff_not_or.symm

/-- Uniform Boolean circuit compiling the open `PV₁` sequent `Γ ⇒ Δ` on `n`-bit inputs. -/
def seqCircuit {ctx : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx)) : MultiCircuit (ctx * n) 1 :=
  qfCircuit n (seqQFFormula Γ Δ)

/-- Well-formedness, polynomial gate count, and exact semantic agreement for `seqCircuit`. -/
theorem seqCircuit_spec {ctx : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx)) : (seqCircuit n Γ Δ).WellFormed ∧
    (seqCircuit n Γ Δ).gates.length ≤ (qfSizePoly (seqQFFormula Γ Δ)).eval n ∧
    ∀ a : Assignment (ctx * n), (seqCircuit n Γ Δ).evalAssign a ⟨0, Nat.one_pos⟩ = true ↔
      ((∀ γ ∈ Γ, evalQF defaultOracleFamily (decodeEnv n a) γ = true) →
        ∃ δ ∈ Δ, evalQF defaultOracleFamily (decodeEnv n a) δ = true) := by
  obtain ⟨hwf, hsz, hev⟩ := qfCircuit_spec n (seqQFFormula Γ Δ)
  refine ⟨hwf, hsz, fun a => ?_⟩
  dsimp only [seqCircuit]; rw [hev a, evalQF_seqQFFormula]

/-- Propositional output formula `⟦Γ ⇒ Δ⟧_n` of `seqCircuit n Γ Δ` over input variables
`0 .. ctx * n - 1` and extension gate variables `ctx * n .. ctx * n + G - 1`. -/
def seqOutFormula {ctx : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx)) :
    FregeFormula (ctx * n + (seqCircuit n Γ Δ).gates.length) :=
  let mc := seqCircuit n Γ Δ
  wireToFrege mc.gates.length (mc.outputs.get ⟨0, by rw [mc.outputs_len]; omega⟩)

/-- Alias for `seqOutFormula n Γ Δ`, the Cook propositional translation `⟦Γ ⇒ Δ⟧_n` evaluated
under the Extended Frege extension definitions `gateEquivHyps (seqCircuit n Γ Δ).gates`. -/
abbrev translateSeq {ctx : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx)) :
    FregeFormula (ctx * n + (seqCircuit n Γ Δ).gates.length) :=
  seqOutFormula n Γ Δ

/-- Propositional equation formula `⟦t₁ = t₂⟧_n` translating `t₁ = t₂` at bit-length `n`. -/
abbrev pv1EqTautology {ctx : ℕ} (n : ℕ) (t₁ t₂ : PV1Term false ctx) :
    FregeFormula (ctx * n + (seqCircuit n [] [.eq t₁ t₂]).gates.length) :=
  translateSeq n [] [.eq t₁ t₂]

/-- Evaluating `translateSeq n Γ Δ` under the extension assignment induced by
`compileMultiCircuitToExt (seqCircuit n Γ Δ)` matches `evalQF` on `decodeEnv n a`. -/
theorem translateSeq_eval_iff {ctx : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx)) (a : Assignment (ctx * n)) :
    let mc := seqCircuit n Γ Δ
    extDefsValid (ctx * n) mc.gates.length 0 (compileMultiCircuitToExt mc) = true ∧
    ((translateSeq n Γ Δ).eval (extendAssign a (compileMultiCircuitToExt mc)) = true ↔
      ((∀ γ ∈ Γ, evalQF defaultOracleFamily (decodeEnv n a) γ = true) →
        ∃ δ ∈ Δ, evalQF defaultOracleFamily (decodeEnv n a) δ = true)) := by
  let mc := seqCircuit n Γ Δ
  obtain ⟨hwf, _, hsem⟩ := seqCircuit_spec n Γ Δ
  have hExt : extDefsValid (ctx * n) mc.gates.length 0 (compileMultiCircuitToExt mc) = true :=
    compileMultiCircuitToExt_valid mc hwf.2
  refine ⟨hExt, ?_⟩
  have hwValid :
      (mc.outputs.get ⟨0, by rw [mc.outputs_len]; exact Nat.one_pos⟩).valid mc.gates.length = true :=
    hwf.1 _ (List.get_mem _ _)
  have hwire := wireToFrege_eval_compileMultiCircuit mc hwf.2 a hwValid
  dsimp only [translateSeq, seqOutFormula]; rw [hwire]
  exact hsem a

/-- **Tautology Equivalence for `translateSeq`:** `translateSeq n Γ Δ` evaluates to `true` under
every input assignment `a` extended by `compileMultiCircuitToExt (seqCircuit n Γ Δ)` if and only
if the open sequent `Γ ⇒ Δ` holds for every decoded `n`-bit tuple `ρ` (`∀ i, ρ i < 2 ^ n`). -/
theorem translateSeq_tautology_iff {ctx : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx)) :
    (∀ a : Assignment (ctx * n),
      (translateSeq n Γ Δ).eval (extendAssign a (compileMultiCircuitToExt (seqCircuit n Γ Δ))) = true) ↔
    (∀ ρ : Fin ctx → ℕ, (∀ i, ρ i < 2 ^ n) →
      (∀ γ ∈ Γ, evalQF defaultOracleFamily ρ γ = true) →
      ∃ δ ∈ Δ, evalQF defaultOracleFamily ρ δ = true) := by
  constructor
  · intro hall ρ hlt hΓ
    let a : Assignment (ctx * n) := fun v => let i : Fin ctx := ⟨v.val / n, by
        have hv := v.isLt
        exact Nat.div_lt_of_lt_mul (Nat.mul_comm ctx n ▸ hv)⟩
      let j : Fin n := ⟨v.val % n, Nat.mod_lt _ (by
        have hv := v.isLt
        exact Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hv))⟩
      encodeNatBits n (ρ i) j
    have hdec : decodeEnv n a = ρ := by
      funext i
      have heq : (fun j : Fin n => a ⟨i.val * n + j.val, by
          have hi : i.val + 1 ≤ ctx := i.isLt
          have hm : i.val * n + n ≤ ctx * n := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hi
          omega⟩) = encodeNatBits n (ρ i) := by
        funext j
        dsimp only [a]
        have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
        have hdiv : (i.val * n + j.val) / n = i.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
        have hmod : (i.val * n + j.val) % n = j.val := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
        congr 1
        · exact congrArg ρ (Fin.ext hdiv)
        · exact Fin.ext hmod
      dsimp only [decodeEnv]; rw [heq]
      exact decodeBits_encodeNatBits n (ρ i) (hlt i)
    have hspec := (translateSeq_eval_iff n Γ Δ a).2.mp (hall a)
    rw [hdec] at hspec; exact hspec hΓ
  · intro hρ a
    refine (translateSeq_eval_iff n Γ Δ a).2.mpr ?_
    exact hρ (decodeEnv n a) (fun i => decodeBits_lt _)

/-- **Equation Bit-Blasting & Semantic Agreement:** `pv1EqTautology n t₁ t₂` evaluates to
`true` under the extension assignment of `seqCircuit n [] [.eq t₁ t₂]` if and only if
`evalTerm defaultOracleFamily (decodeEnv n a) t₁ = evalTerm defaultOracleFamily (decodeEnv n a) t₂`,
while `pv1BitCircuit n t₁` and `pv1BitCircuit n t₂` compute the exact binary bits of `t₁` and
`t₂` (`evalPV1Circuit_eq_natBits`). -/
theorem pv1EqTautology_eq_evalTerm {ctx : ℕ} (n : ℕ) (t₁ t₂ : PV1Term false ctx) (a : Assignment (ctx * n)) :
    ((pv1EqTautology n t₁ t₂).eval
      (extendAssign a (compileMultiCircuitToExt (seqCircuit n [] [.eq t₁ t₂]))) = true ↔
      evalTerm defaultOracleFamily (decodeEnv n a) t₁ = evalTerm defaultOracleFamily (decodeEnv n a) t₂) ∧
    (∀ j : Fin ((lenPoly t₁.toFunc).eval n), let mc₁ := pv1BitCircuit n t₁
      (wireToFrege mc₁.gates.length (mc₁.outputs.get (j.cast mc₁.outputs_len.symm))).eval
        (extendAssign a (compileMultiCircuitToExt mc₁)) =
        natBit (evalTerm defaultOracleFamily (decodeEnv n a) t₁) j.val) ∧
    (∀ j : Fin ((lenPoly t₂.toFunc).eval n), let mc₂ := pv1BitCircuit n t₂
      (wireToFrege mc₂.gates.length (mc₂.outputs.get (j.cast mc₂.outputs_len.symm))).eval
        (extendAssign a (compileMultiCircuitToExt mc₂)) =
        natBit (evalTerm defaultOracleFamily (decodeEnv n a) t₂) j.val) := by
  refine ⟨?_, fun j => (evalPV1Circuit_eq_natBits n t₁ a j).2, fun j => (evalPV1Circuit_eq_natBits n t₂ a j).2⟩
  rw [(translateSeq_eval_iff n [] [.eq t₁ t₂] a).2]
  simp only [List.not_mem_nil, IsEmpty.forall_iff, forall_const, List.mem_singleton,
    exists_eq_left, evalQF, decide_eq_true_eq]

end SequentTranslation

/-! ## Section 2: Cook's Theorem — `PV₁` Proofs Translate to Polynomial-Size Extended Frege -/

section CookSimulation

/-! ### Embedding `EFDeriv` Sub-Proofs into Arbitrary `HasGates` Contexts -/

private theorem elimExtHyps_const_bound : ∃ c : ℕ, ∀ {N : ℕ} {gs : List (InterpGate N)} (hwf : GateListWF gs)
      {hyps : List (FregeFormula N)} {goal : FregeFormula N}
      (π : EFDeriv (gateEquivHyps gs ++ hyps.map (liftFormula gs.length)) (liftFormula gs.length goal)),
      (efDeriv_elimExtHyps hwf π).size ≤ gs.length * c + π.size + 6 :=
  ⟨_, fun {_ _} hwf {_ _} π => efDeriv_elimExtHyps_size_le hwf π⟩

private theorem liftFormula_neg {n k : ℕ} (φ : FregeFormula n) : liftFormula k φ.neg = (liftFormula k φ).neg := rfl

private theorem liftFormula_and {n k : ℕ} (φ ψ : FregeFormula n) :
    liftFormula k (fregeAnd φ ψ) = fregeAnd (liftFormula k φ) (liftFormula k ψ) := rfl

private theorem liftFormula_or {n k : ℕ} (φ ψ : FregeFormula n) :
    liftFormula k (fregeOr φ ψ) = fregeOr (liftFormula k φ) (liftFormula k ψ) := rfl

private theorem liftFormula_iff {n k : ℕ} (φ ψ : FregeFormula n) :
    liftFormula k (fregeIff φ ψ) = fregeIff (liftFormula k φ) (liftFormula k ψ) := rfl

private theorem liftFormula_wireToFrege {N G k : ℕ} (w : InterpWire N) : liftFormula k (wireToFrege (n := N) G w) =
      wireFormula (fun v => .var (Fin.castAdd k ⟨v.val, by omega⟩))
        (fun v => (FregeFormula.var (Fin.castAdd k ⟨v.val, by omega⟩)).neg)
        (fun idx => if h : idx < G then
          .var (Fin.castAdd k ⟨N + idx, by omega⟩) else .falsum) w := by
  rcases w with b | ⟨v, s⟩ | idx
  · cases b <;> rfl
  · cases s <;> rfl
  · by_cases h : idx < G <;> simp [wireToFrege, wireFormula, liftFormula, h]

private theorem liftFormula_gateToFrege {N G k : ℕ} (gt : InterpGate N) :
    liftFormula k (gateToFrege (n := N) G gt) =
      gateFormula (fun v => .var (Fin.castAdd k ⟨v.val, by omega⟩))
        (fun v => (FregeFormula.var (Fin.castAdd k ⟨v.val, by omega⟩)).neg)
        (fun idx => if h : idx < G then
          .var (Fin.castAdd k ⟨N + idx, by omega⟩) else .falsum) gt := by
  cases gt with
  | not w => simp only [gateToFrege, gateFormula, liftFormula_neg, liftFormula_wireToFrege]
  | and l r =>
  simp only [gateToFrege, gateFormula, liftFormula_and, liftFormula_wireToFrege]
  | or l r =>
      simp only [gateToFrege, gateFormula, liftFormula_or, liftFormula_wireToFrege]

private theorem hasGates_liftGateEquivHyps {N : ℕ} (gs₁ : List (InterpGate N))
    (gs₂ : List (InterpGate (N + gs₁.length))) :
    HasGates (gateEquivHyps gs₂ ++ (gateEquivHyps gs₁).map (liftFormula gs₂.length)) gs₁
      (fun v => .var (Fin.castAdd gs₂.length ⟨v.val, by omega⟩))
      (fun v => (FregeFormula.var (Fin.castAdd gs₂.length ⟨v.val, by omega⟩)).neg)
      (fun idx => if h : idx < gs₁.length then
        .var (Fin.castAdd gs₂.length ⟨N + idx, by omega⟩) else .falsum) := by
  refine ⟨fun _ => Or.inl rfl, fun i hi => List.mem_append_right _ ?_⟩
  have hmem : fregeIff (.var ⟨N + i, by omega⟩) (gateToFrege gs₁.length gs₁[i]) ∈ gateEquivHyps gs₁ := by
    dsimp only [gateEquivHyps]; exact List.mem_map.mpr ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩
  have hmap := List.mem_map_of_mem (f := liftFormula gs₂.length) hmem
  simpa only [liftFormula_iff, liftFormula_gateToFrege, hi, ↓reduceDIte, liftFormula] using hmap

private theorem substFormula_iff {n₁ n₂ : ℕ} (σ : Fin n₁ → FregeFormula n₂) (φ ψ : FregeFormula n₁) :
    substFormula σ (fregeIff φ ψ) = fregeIff (substFormula σ φ) (substFormula σ ψ) := rfl

private theorem interpWire_valid_mono {N b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    ∀ w : InterpWire N, w.valid b₁ = true → w.valid b₂ = true
  | .const _, h => h
  | .lit _ _, h => h
  | .gate idx, h => by simp only [InterpWire.valid, decide_eq_true_eq] at h ⊢; omega

private theorem interpGate_valid_mono {N b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) :
    ∀ gt : InterpGate N, gt.valid b₁ = true → gt.valid b₂ = true
  | .not w, h => interpWire_valid_mono hb w h
  | .and l r, h => by
      simp only [InterpGate.valid, Bool.and_eq_true] at h ⊢
      exact ⟨interpWire_valid_mono hb l h.1, interpWire_valid_mono hb r h.2⟩
  | .or l r, h => by
      simp only [InterpGate.valid, Bool.and_eq_true] at h ⊢
      exact ⟨interpWire_valid_mono hb l h.1, interpWire_valid_mono hb r h.2⟩

private def substWireIff {N M : ℕ} {hyps : List (FregeFormula M)} {gs : List (InterpGate N)}
    {inF inNeg : Fin N → FregeFormula M} {g : Nat → FregeFormula M}
    (hG : HasGates hyps gs inF inNeg g) (w : InterpWire N) (hw : w.valid gs.length = true) :
    let σ : Fin (N + gs.length) → FregeFormula M := fun v =>
      if hv : v.val < N then inF ⟨v.val, hv⟩ else g (v.val - N)
    EF0 hyps (fregeIff (substFormula σ (wireToFrege gs.length w)) (wireFormula inF inNeg g w)) (2 * coreC + 1) := by
  intro σ
  have hc := coreC_ge
  rcases w with b | ⟨v, s⟩ | idx
  · cases b
    · exact (EF0.iffRefl hyps .falsum).le (by omega)
    · exact (EF0.iffRefl hyps fregeTop).le (by omega)
  · cases s
    · have hin : EF0 hyps (fregeIff (inF v).neg (inNeg v)) (2 * coreC + 1) :=
        (EF0.iffSymm (HasGates.inNeg_iff hG v)).le (by omega)
      have hσ : substFormula σ (wireToFrege gs.length (.lit v false)) = (inF v).neg := by
        dsimp only [wireToFrege, FregeFormula.neg, substFormula, σ]
        simp only [Fin.val_castAdd, v.isLt, ↓reduceDIte]
      exact hin.retype _ (by rw [hσ]; rfl)
    · have hσ : substFormula σ (wireToFrege gs.length (.lit v true)) = inF v := by
        dsimp only [wireToFrege, substFormula, σ]; simp only [Fin.val_castAdd, v.isLt, ↓reduceDIte]
      exact ((EF0.iffRefl hyps (inF v)).retype _ (by rw [hσ]; rfl)).le (by omega)
  · have hi : idx < gs.length := by simpa [InterpWire.valid] using hw
    have hσ : substFormula σ (wireToFrege gs.length (.gate idx)) = g idx := by
      simp only [wireToFrege, hi, ↓reduceDIte, substFormula, σ]
      have hlt : ¬ (N + idx < N) := by omega
      simp only [hlt, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hwf : wireFormula inF inNeg g (.gate idx) = g idx := by simp only [wireFormula, hi, ↓reduceDIte]
    exact ((EF0.iffRefl hyps (g idx)).retype _ (by rw [hσ, hwf])).le (by omega)

private def substGateIff {N M : ℕ} {hyps : List (FregeFormula M)} {gs : List (InterpGate N)}
    {inF inNeg : Fin N → FregeFormula M} {g : Nat → FregeFormula M}
    (hG : HasGates hyps gs inF inNeg g) (gt : InterpGate N) (hg : gt.valid gs.length = true) :
    let σ : Fin (N + gs.length) → FregeFormula M := fun v =>
      if hv : v.val < N then inF ⟨v.val, hv⟩ else g (v.val - N)
    EF0 hyps (fregeIff (substFormula σ (gateToFrege gs.length gt)) (gateFormula inF inNeg g gt)) (27 * coreC) := by
  intro σ
  have hc := coreC_ge
  cases gt with
  | not w => exact (EF0.iffNot (substWireIff hG w hg)).le (by omega)
  | and l r =>
      simp only [InterpGate.valid, Bool.and_eq_true] at hg
      exact (EF0.iffAnd (substWireIff hG l hg.1) (substWireIff hG r hg.2)).le (by omega)
  | or l r =>
      simp only [InterpGate.valid, Bool.and_eq_true] at hg
      exact (EF0.iffOr (substWireIff hG l hg.1) (substWireIff hG r hg.2)).le (by omega)

private def findMappedIdx {α β : Type} [DecidableEq β] :
    (l : List α) → (f : α → β) → (b : β) → b ∈ l.map f → {a : α // a ∈ l ∧ f a = b}
  | [], _, _, h => False.elim (by simp at h)
  | x :: xs, f, b, h =>
      if hfx : f x = b then ⟨x, List.mem_cons_self, hfx⟩
      else
        let r := findMappedIdx xs f b (by
          simp only [List.map_cons, List.mem_cons] at h
          exact h.resolve_left (fun he => hfx he.symm))
        ⟨r.1, List.mem_cons_of_mem _ r.2.1, r.2.2⟩

private theorem efDeriv_embedByHasGates {N M : ℕ} {hyps : List (FregeFormula M)}
    (mc : MultiCircuit N 1) (hwf : mc.WellFormed) {inF inNeg : Fin N → FregeFormula M} {g : ℕ → FregeFormula M}
    (hG : HasGates hyps mc.gates inF inNeg g) (d : EFDeriv (gateEquivHyps mc.gates)
      (wireToFrege mc.gates.length (mc.outputs.get ⟨0, by rw [mc.outputs_len]; omega⟩))) :
    Nonempty (Σ' d' : EFDeriv hyps (outVecF mc inF inNeg g ⟨0, by omega⟩),
      d'.size ≤ mc.gates.length * (35 * coreC + 20) + d.size + 20 * coreC + 25) :=
  let σ : Fin (N + mc.gates.length) → FregeFormula M := fun v =>
    if hv : v.val < N then inF ⟨v.val, hv⟩ else g (v.val - N)
  let dSub := substEFDeriv σ d
  let B_h := 35 * coreC + 20
  let gHyp : Fin mc.gates.length → FregeFormula M := fun i =>
    substFormula σ (fregeIff (.var ⟨N + i.val, by omega⟩) (gateToFrege mc.gates.length mc.gates[i.val]))
  let hmapEq : (gateEquivHyps mc.gates).map (substFormula σ) = (List.finRange mc.gates.length).map gHyp := by
    dsimp only [gateEquivHyps, gHyp]; rw [List.map_map]; rfl
  let πs : ∀ ψ ∈ (gateEquivHyps mc.gates).map (substFormula σ), EF0 hyps ψ B_h := fun ψ hψ =>
    let r := findMappedIdx (List.finRange mc.gates.length) gHyp ψ (hmapEq ▸ hψ)
    let i := r.1
    have hσi : substFormula σ (.var ⟨N + i.val, by omega⟩) = g i.val := by
      dsimp only [substFormula, σ]; have hlt : ¬ (N + i.val < N) := by omega
      simp only [hlt, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hgi : EF0 hyps (fregeIff (g i.val) (gateFormula inF inNeg g mc.gates[i.val])) coreC :=
      (EF0.hyp hyps _ (hG.2 i.val i.isLt)).le (by have := coreC_ge; omega)
    let hs := substGateIff hG mc.gates[i.val] (interpGate_valid_mono i.isLt.le _ (hwf.2 i.val i.isLt))
    have heq : fregeIff (g i.val) (substFormula σ (gateToFrege mc.gates.length mc.gates[i.val])) = ψ := by
      have hr := r.2.2; dsimp only [gHyp] at hr; rw [substFormula_iff, hσi] at hr; exact hr
    ((EF0.iffTrans hgi (EF0.iffSymm hs)).retype _ heq).le (by have := coreC_ge; omega)
  let rc := efCut0Uniform dSub B_h πs
  let out₀ := substFormula σ
    (wireToFrege mc.gates.length (mc.outputs.get ⟨0, by rw [mc.outputs_len]; omega⟩))
  let dOut := substWireIff hG (mc.outputs.get ⟨0, by rw [mc.outputs_len]; omega⟩) (hwf.1 _ (List.get_mem _ _))
  let dImp := EF0.deduct (EF0.iffMP
    (EF0.weaken (hyps₂ := out₀ :: hyps) (fun _ hφ => List.mem_cons_of_mem _ hφ) dOut)
    (EF0.hyp (out₀ :: hyps) out₀ List.mem_cons_self))
  ⟨⟨efDeriv_mp rc.1 dImp.deriv, by
    have hrc := Nat.le_trans rc.2.2 (by
      have hsz : dSub.size = d.size := substEFDeriv_size σ d
      have hmap : ((gateEquivHyps mc.gates).map (substFormula σ)).length = mc.gates.length := by
        dsimp only [gateEquivHyps]; simp
      rw [hmap, hsz])
    dsimp only [B_h] at hrc
    have hdImp := dImp.size_le
    have hc := coreC_ge
    calc (efDeriv_mp rc.1 dImp.deriv).size
        = rc.1.size + dImp.deriv.size + 1 := efDeriv_mp_size rc.1 dImp.deriv
      _ ≤ mc.gates.length * (35 * coreC + 20) + d.size + 20 * coreC + 25 := by omega⟩⟩

private theorem efDeriv_mp_bnd {M : ℕ} {hyps : List (FregeFormula M)} {φ ψ : FregeFormula M}
    (d₁ : EFDeriv hyps φ) (d₂ : EFDeriv hyps (φ.imp ψ)) :
    Nonempty (Σ' d : EFDeriv hyps ψ, d.size ≤ d₁.size + d₂.size + 1) :=
  ⟨⟨efDeriv_mp d₁ d₂, (efDeriv_mp_size d₁ d₂).le⟩⟩

private theorem ef_deduction_bnd {M : ℕ} {hyps : List (FregeFormula M)} {φ ψ : FregeFormula M}
    (d : EFDeriv (φ :: hyps) ψ) : Nonempty (Σ' d' : EFDeriv hyps (φ.imp ψ), d'.size ≤ 5 * d.size) :=
  ⟨⟨ef_deduction d, by have h := ef_deduction_size d; dsimp only [EFDeriv.size] at h ⊢; omega⟩⟩

private theorem efDeriv_weaken_bnd {M : ℕ} {hyps₁ hyps₂ : List (FregeFormula M)} {φ : FregeFormula M}
    (hSub : ∀ ψ ∈ hyps₁, ψ ∈ hyps₂) (d : EFDeriv hyps₁ φ) : Nonempty (Σ' d' : EFDeriv hyps₂ φ, d'.size ≤ d.size) :=
  ⟨⟨efDeriv_weaken hSub d, le_refl _⟩⟩

/-! ### Structural `conjQF` / `disjQF` and Sequent-Transfer Combinators -/

private def schOrTrans : EF0 ([] : List (FregeFormula 4))
      ((fregeIff (FregeFormula.var 0)
          (fregeOr (FregeFormula.var 1) (FregeFormula.var 2))).imp
        (((FregeFormula.var 1).imp (FregeFormula.var 3)).imp
          (((FregeFormula.var 2).imp (FregeFormula.var 3)).imp ((FregeFormula.var 0).imp (FregeFormula.var 3)))))
      (4 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [fregeIff, fregeOr, fregeAnd, FregeFormula.neg, FregeFormula.eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl)).le
    (by dsimp only [ttBound, ttElimBound, formulaSize, fregeIff, fregeOr, fregeAnd, FregeFormula.neg, coreC]; omega)

attribute [irreducible] schOrTrans

private def efOrTransIff {M : ℕ} {hyps : List (FregeFormula M)}
    {c a b g : FregeFormula M} {b₀ b₁ b₂ : ℕ} (d₀ : EF0 hyps (fregeIff c (fregeOr a b)) b₀)
    (d₁ : EF0 hyps (a.imp g) b₁) (d₂ : EF0 hyps (b.imp g) b₂) :
    EF0 hyps (c.imp g) (b₀ + b₁ + b₂ + 4 * coreC + 3) :=
  let σ : Fin 4 → FregeFormula M := fun i => match i.val with
    | 0 => c
    | 1 => a
    | 2 => b
    | _ => g
  let sch := EF0.inst hyps ((fregeIff c (fregeOr a b)).imp ((a.imp g).imp ((b.imp g).imp (c.imp g)))) schOrTrans σ rfl
  (EF0.mp d₂ (EF0.mp d₁ (EF0.mp d₀ sch))).le (by omega)

private def schImpTransOut : EF0 ([] : List (FregeFormula 3))
      ((fregeIff (FregeFormula.var 0) ((FregeFormula.var 1).imp (FregeFormula.var 2))).imp
        (((FregeFormula.var 1).imp (FregeFormula.var 2)).imp (FregeFormula.var 0)))
      (2 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [fregeIff, fregeOr, fregeAnd, FregeFormula.neg, FregeFormula.eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)).le
    (by dsimp only [ttBound, ttElimBound, formulaSize, fregeIff, fregeOr, fregeAnd, FregeFormula.neg, coreC]; omega)

attribute [irreducible] schImpTransOut

private abbrev subNeg {M : ℕ} (N : ℕ) (g : ℕ → FregeFormula M) (off : ℕ) : Fin N → FregeFormula M :=
  fun v => g (off + v.val)

private abbrev subG {M : ℕ} (N : ℕ) (g : ℕ → FregeFormula M) (off : ℕ) : ℕ → FregeFormula M :=
  fun idx => g (off + N + idx)

private abbrev qfOutOf {ctx M n : ℕ} {hyps : List (FregeFormula M)} {φ : PV1QFFormula false ctx}
    {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (_ : HasGates hyps (qfCircuit n φ).gates inF inNeg g) : FregeFormula M :=
  qfOutF n φ inF inNeg g

private def EF0.iffToImp {M : ℕ} {hyps : List (FregeFormula M)}
    {a b : FregeFormula M} {B : ℕ} (d : EF0 hyps (fregeIff a b) B) :
    EF0 hyps (a.imp b) (B + coreC + 1) :=
  (EF0.andElimL d).le (by have := coreC_ge; omega)

private theorem hasGates_conjQF_cons {ctx M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
    (φ : PV1QFFormula false ctx) (rest : List (PV1QFFormula false ctx))
    {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (h : HasGates hyps (qfCircuit n (conjQF (φ :: rest))).gates inF inNeg g) :
    HasGates hyps (qfCircuit n (.conj φ (conjQF rest))).gates inF inNeg g := h

private theorem hasGates_disjQF_cons {ctx M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
    (φ : PV1QFFormula false ctx) (rest : List (PV1QFFormula false ctx))
    {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (h : HasGates hyps (qfCircuit n (disjQF (φ :: rest))).gates inF inNeg g) :
    HasGates hyps (qfCircuit n (.disj φ (disjQF rest))).gates inF inNeg g := h

private theorem efConjQFExtract {ctx M : ℕ} (n : ℕ) : (Γ : List (PV1QFFormula false ctx)) →
    {hyps : List (FregeFormula M)} → {inF inNeg : Fin (ctx * n) → FregeFormula M} → {g : ℕ → FregeFormula M} →
    HasGates hyps (qfCircuit n (conjQF Γ)).gates inF inNeg g →
    ∀ {γ : PV1QFFormula false ctx}, γ ∈ Γ →
      Nonempty (Σ' (inNeg' : Fin (ctx * n) → FregeFormula M) (g' : ℕ → FregeFormula M)
        (_ : HasGates hyps (qfCircuit n γ).gates inF inNeg' g'),
        EF0 hyps ((qfOutF n (conjQF Γ) inF inNeg g).imp (qfOutF n γ inF inNeg' g')) (Γ.length * (20 * coreC + 25) + 10))
  | [], _, _, _, _, _, _, hmem => False.elim (List.not_mem_nil hmem)
  | φ :: rest, hyps, inF, inNeg, g, hG, γ, hmem => by
      let sp := qfCircuit_hasGates n (.conj φ (conjQF rest)) hG
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · let hyps' := qfOutF n (conjQF (γ :: rest)) inF inNeg g :: hyps
        let hSub : ∀ χ ∈ hyps, χ ∈ hyps' := fun _ hχ => List.mem_cons_of_mem _ hχ
        let dHead := EF0.deduct (EF0.andElimL (EF0.iffMP (EF0.weaken hSub sp.2.2.2.2)
          (EF0.hyp hyps' _ List.mem_cons_self)))
        refine ⟨⟨_, _, sp.2.2.1, dHead.le ?_⟩⟩
        have hc := coreC_ge; simp only [List.length_cons, Nat.succ_mul]; omega
      · obtain ⟨inNeg', g', h', dRest⟩ := efConjQFExtract n rest sp.2.2.2.1 hmem'
        let hyps' := qfOutF n (conjQF (φ :: rest)) inF inNeg g :: hyps
        let hSub : ∀ χ ∈ hyps, χ ∈ hyps' := fun _ hχ => List.mem_cons_of_mem _ hχ
        let dToRest := EF0.deduct (EF0.andElimR (EF0.iffMP (EF0.weaken hSub sp.2.2.2.2)
          (EF0.hyp hyps' _ List.mem_cons_self)))
        refine ⟨⟨inNeg', g', h', (EF0.impTrans dToRest dRest).le ?_⟩⟩
        have hc := coreC_ge; simp only [List.length_cons, Nat.succ_mul]; omega

private theorem efConjQFIntro {ctx M : ℕ} (n : ℕ) : (Γ : List (PV1QFFormula false ctx)) →
    {hyps : List (FregeFormula M)} → {inF inNeg : Fin (ctx * n) → FregeFormula M} → {g : ℕ → FregeFormula M} →
    HasGates hyps (qfCircuit n (conjQF Γ)).gates inF inNeg g →
    {B : ℕ} →
    (∀ {γ : PV1QFFormula false ctx}, γ ∈ Γ →
      ∀ {inNeg' : Fin (ctx * n) → FregeFormula M} {g' : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n γ).gates inF inNeg' g' →
      Nonempty (EF0 hyps (qfOutF n γ inF inNeg' g') B)) →
    Nonempty (EF0 hyps (qfOutF n (conjQF Γ) inF inNeg g) (Γ.length * (B + 10 * coreC + 10) + 5 * coreC))
  | [], hyps, inF, inNeg, g, hG, B, _ => by
      have spTop := qfCircuit_hasGates n .top hG
      have h5 : 5 ≤ ([] : List (PV1QFFormula false ctx)).length * (B + 10 * coreC + 10) + 5 * coreC := by
        have hc := coreC_ge; omega
      exact ⟨((EF0.id hyps .falsum).retype (qfOutF n (conjQF []) inF inNeg g) spTop.down.symm).le h5⟩
  | φ :: rest, hyps, inF, inNeg, g, hG, B, hAll => by
      let sp := qfCircuit_hasGates n (.conj φ (conjQF rest)) hG
      obtain ⟨dφ⟩ := hAll List.mem_cons_self sp.2.2.1
      obtain ⟨dRest⟩ := efConjQFIntro n rest sp.2.2.2.1
        (fun {γ} hm {inNeg'} {g'} hγ => hAll (List.mem_cons_of_mem _ hm) hγ)
      refine ⟨(EF0.iffMPR sp.2.2.2.2 (EF0.andIntro dφ dRest)).le ?_⟩
      have hc := coreC_ge; simp only [List.length_cons, Nat.succ_mul]; omega

private theorem efDisjQFIntro {ctx M : ℕ} (n : ℕ) : (Δ : List (PV1QFFormula false ctx)) →
    {hyps : List (FregeFormula M)} → {inF inNeg : Fin (ctx * n) → FregeFormula M} → {g : ℕ → FregeFormula M} →
    HasGates hyps (qfCircuit n (disjQF Δ)).gates inF inNeg g →
    ∀ {δ : PV1QFFormula false ctx}, δ ∈ Δ →
      Nonempty (Σ' (inNeg' : Fin (ctx * n) → FregeFormula M) (g' : ℕ → FregeFormula M)
        (_ : HasGates hyps (qfCircuit n δ).gates inF inNeg' g'),
        EF0 hyps ((qfOutF n δ inF inNeg' g').imp (qfOutF n (disjQF Δ) inF inNeg g)) (Δ.length * (20 * coreC + 25) + 10))
  | [], _, _, _, _, _, _, hmem => False.elim (List.not_mem_nil hmem)
  | φ :: rest, hyps, inF, inNeg, g, hG, δ, hmem => by
      let sp := qfCircuit_hasGates n (.disj φ (disjQF rest)) hG
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · let hyps' := qfOutF n δ inF (subNeg (ctx * n) g sp.1) (subG (ctx * n) g sp.1) :: hyps
        let hSub : ∀ χ ∈ hyps, χ ∈ hyps' := fun _ hχ => List.mem_cons_of_mem _ hχ
        let dHead := EF0.deduct (EF0.iffMPR (EF0.weaken hSub sp.2.2.2.2)
          (EF0.orIntroL _ (EF0.hyp hyps' _ List.mem_cons_self)))
        refine ⟨⟨_, _, sp.2.2.1, dHead.le ?_⟩⟩
        have hc := coreC_ge; simp only [List.length_cons, Nat.succ_mul]; omega
      · obtain ⟨inNeg', g', h', dRest0⟩ := efDisjQFIntro n rest sp.2.2.2.1 hmem'
        let hyps' := qfOutF n (disjQF rest) inF (subNeg (ctx * n) g sp.2.1) (subG (ctx * n) g sp.2.1) :: hyps
        let hSub : ∀ χ ∈ hyps, χ ∈ hyps' := fun _ hχ => List.mem_cons_of_mem _ hχ
        let dRest := EF0.deduct (EF0.iffMPR (EF0.weaken hSub sp.2.2.2.2)
          (EF0.orIntroR _ (EF0.hyp hyps' _ List.mem_cons_self)))
        refine ⟨⟨inNeg', g', h', (EF0.impTrans dRest0 dRest).le ?_⟩⟩
        have hc := coreC_ge; simp only [List.length_cons, Nat.succ_mul]
        omega

private theorem efDisjQFElimImp {ctx M : ℕ} (n : ℕ) : (Δ : List (PV1QFFormula false ctx)) →
    {hyps : List (FregeFormula M)} → {inF inNeg : Fin (ctx * n) → FregeFormula M} →
    {g : ℕ → FregeFormula M} →
    HasGates hyps (qfCircuit n (disjQF Δ)).gates inF inNeg g →
    (goal : FregeFormula M) → {B : ℕ} →
    (∀ {δ : PV1QFFormula false ctx}, δ ∈ Δ → ∀ {inNeg' : Fin (ctx * n) → FregeFormula M} {g' : ℕ → FregeFormula M},
      HasGates hyps (qfCircuit n δ).gates inF inNeg' g' →
      Nonempty (EF0 hyps ((qfOutF n δ inF inNeg' g').imp goal) B)) →
    Nonempty (EF0 hyps ((qfOutF n (disjQF Δ) inF inNeg g).imp goal) (Δ.length * (B + 5 * coreC + 5) + 5 * coreC))
  | [], hyps, inF, inNeg, g, hG, goal, B, _ => by
      have spBot := qfCircuit_hasGates n .bot hG
      have h25 : 25 ≤ ([] : List (PV1QFFormula false ctx)).length * (B + 5 * coreC + 5) + 5 * coreC := by
        have hc := coreC_ge; omega
      exact ⟨((EF0.exFalso hyps goal).retype ((qfOutF n (disjQF []) inF inNeg g).imp goal)
        (by dsimp only [disjQF, qfOutF]; rw [spBot.down])).le h25⟩
  | δ :: rest, hyps, inF, inNeg, g, hG, goal, B, hAll => by
      let sp := qfCircuit_hasGates n (.disj δ (disjQF rest)) hG
      obtain ⟨dHead⟩ := hAll List.mem_cons_self sp.2.2.1
      obtain ⟨dRest⟩ := efDisjQFElimImp n rest sp.2.2.2.1 goal
        (fun {δ'} hm {inNeg'} {g'} hδ => hAll (List.mem_cons_of_mem _ hm) hδ)
      refine ⟨(efOrTransIff sp.2.2.2.2 dHead dRest).le ?_⟩
      have hc := coreC_ge; simp only [List.length_cons, Nat.succ_mul]
      omega

private theorem qfSubstPoly_same_inputs_bound {ctx : ℕ} (φ : PV1QFFormula false ctx) (n : ℕ) :
    (qfSubstPoly (fun i => .var i) φ).1.eval (max n n) *
        ((max n n + 1) * (n * (4 * coreC) + coreC + max n n * (5 * coreC) + 5 * coreC + 5) + coreC) +
      (qfSubstPoly (fun i => .var i) φ).2.eval (max n n) ≤
    (((qfSubstPoly (fun i => .var i) φ).1.mul
      (((PolyBound.id.add (PolyBound.const 1)).mul
        ((PolyBound.id.mul (PolyBound.const (9 * coreC))).add
          (PolyBound.const (6 * coreC + 5)))).add (PolyBound.const coreC))).add
      (qfSubstPoly (fun i => .var i) φ).2).eval n := by
  rw [Nat.max_self]
  let pS := (qfSubstPoly (fun i => .var i) φ).1
  let pK := (qfSubstPoly (fun i => .var i) φ).2
  have h1 : n * (4 * coreC) + coreC + n * (5 * coreC) + 5 * coreC + 5 ≤
      ((PolyBound.id.mul (PolyBound.const (9 * coreC))).add (PolyBound.const (6 * coreC + 5))).eval n := by
    have h9 : n * (4 * coreC) + n * (5 * coreC) = n * (9 * coreC) := by
      rw [← Nat.mul_add, show 4 * coreC + 5 * coreC = 9 * coreC by omega]
    have ha := PolyBound.le_eval_add (PolyBound.id.mul (PolyBound.const (9 * coreC)))
      (PolyBound.const (6 * coreC + 5)) n
    rw [PolyBound.eval_mul, PolyBound.eval_id, PolyBound.eval_const, PolyBound.eval_const] at ha
    have hmul : n * (9 * coreC) ≤ (n + 1) * (9 * coreC + 1) := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ _)
    omega
  have h2 : (n + 1) * (n * (4 * coreC) + coreC + n * (5 * coreC) + 5 * coreC + 5) ≤
      ((PolyBound.id.add (PolyBound.const 1)).mul
        ((PolyBound.id.mul (PolyBound.const (9 * coreC))).add (PolyBound.const (6 * coreC + 5)))).eval n := by
    have ha := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) n
    rw [PolyBound.eval_id, PolyBound.eval_const] at ha
    rw [PolyBound.eval_mul]; exact Nat.mul_le_mul (by omega) h1
  have h3 := PolyBound.le_eval_add ((PolyBound.id.add (PolyBound.const 1)).mul
    ((PolyBound.id.mul (PolyBound.const (9 * coreC))).add (PolyBound.const (6 * coreC + 5)))) (PolyBound.const coreC) n
  rw [PolyBound.eval_const] at h3
  have h5 := Nat.mul_le_mul_left (pS.eval n) (Nat.le_trans (Nat.add_le_add_right h2 coreC)
    (Nat.le_trans (Nat.le_add_right _ 1) h3))
  have h6 := PolyBound.le_eval_add (pS.mul (((PolyBound.id.add (PolyBound.const 1)).mul
    ((PolyBound.id.mul (PolyBound.const (9 * coreC))).add (PolyBound.const (6 * coreC + 5)))).add
    (PolyBound.const coreC))) pK n
  rw [PolyBound.eval_mul] at h6; exact Nat.le_trans (Nat.add_le_add_right h5 (pK.eval n)) h6

private abbrev efQFCongrPoly {ctx : ℕ} (φ : PV1QFFormula false ctx) : PolyBound :=
  ((qfSubstPoly (fun i => .var i) φ).1.mul
    (((PolyBound.id.add (PolyBound.const 1)).mul
      ((PolyBound.id.mul (PolyBound.const (9 * coreC))).add (PolyBound.const (6 * coreC + 5)))).add
      (PolyBound.const coreC))).add
    (qfSubstPoly (fun i => .var i) φ).2

private def efQFSameInputs {ctx M : ℕ} (φ : PV1QFFormula false ctx) (n : ℕ)
    {hyps : List (FregeFormula M)} {inF inNeg₁ inNeg₂ : Fin (ctx * n) → FregeFormula M} {g₁ g₂ : ℕ → FregeFormula M}
    (h₁ : HasGates hyps (qfCircuit n φ).gates inF inNeg₁ g₁) (h₂ : HasGates hyps (qfCircuit n φ).gates inF inNeg₂ g₂) :
    EF0 hyps (fregeIff (qfOutF n φ inF inNeg₁ g₁) (qfOutF n φ inF inNeg₂ g₂)) ((efQFCongrPoly φ).eval n) :=
  (ef_qf_congr φ n n h₁ h₂ (fun i => EF0.vecEqFormula_refl hyps (argVecF inF i))).le
    (qfSubstPoly_same_inputs_bound φ n)

private theorem wireFormula_eq_wireToFrege {N G : ℕ} (w : InterpWire N) : wireFormula (N := N) (M := N + G)
      (fun v => .var (Fin.castAdd G v))
      (fun v => (FregeFormula.var (Fin.castAdd G v)).neg)
      (fun idx => if h : idx < G then .var ⟨N + idx, by omega⟩ else .falsum) w =
    wireToFrege G w := by
  rcases w with b | ⟨v, s⟩ | idx
  · cases b <;> rfl
  · cases s <;> rfl
  · by_cases h : idx < G <;> simp [wireFormula, wireToFrege, h]

private theorem efSeqStep0 {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx)) (P : PolyBound)
    (h0 : ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M},
      HasGates hyps (seqCircuit n Γ Δ).gates inF inNeg g →
      Nonempty (EF0 hyps (outVecF (seqCircuit n Γ Δ) inF inNeg g ⟨0, Nat.one_pos⟩) (P.eval n))) :
    ∀ (n : ℕ), let mc := seqCircuit n Γ Δ
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mc.gates) (seqOutFormula n Γ Δ), d.size ≤ P.eval n) := fun n => by
  let mc := seqCircuit n Γ Δ
  obtain ⟨d0⟩ := h0 n (HasGates.ofGateEquivHyps mc.gates)
  have hgoal : outVecF mc (fun v => .var (Fin.castAdd mc.gates.length v))
      (fun v => (FregeFormula.var (Fin.castAdd mc.gates.length v)).neg)
      (fun idx => if h : idx < mc.gates.length then .var ⟨ctx * n + idx, by omega⟩ else .falsum) ⟨0, Nat.one_pos⟩ =
      seqOutFormula n Γ Δ := by
    dsimp only [outVecF, seqOutFormula]; exact wireFormula_eq_wireToFrege _
  exact ⟨⟨(d0.retype _ hgoal).deriv, d0.size_le⟩⟩

private def efSeqPremDisj {ctx M : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx))
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (ctx * n) → FregeFormula M}
    {g : ℕ → FregeFormula M} (hSeq : HasGates hyps (seqCircuit n Γ Δ).gates inF inNeg g) {B_out B_g : ℕ}
    (dOut : EF0 hyps (outVecF (seqCircuit n Γ Δ) inF inNeg g ⟨0, Nat.one_pos⟩) B_out)
    (dGamma : let sp := qfCircuit_hasGates n (seqQFFormula Γ Δ) hSeq
      EF0 hyps (qfOutF n (conjQF Γ) inF (subNeg (ctx * n) g sp.1) (subG (ctx * n) g sp.1)) B_g) :
    let sp := qfCircuit_hasGates n (seqQFFormula Γ Δ) hSeq
    EF0 hyps (qfOutF n (disjQF Δ) inF (subNeg (ctx * n) g sp.2.1) (subG (ctx * n) g sp.2.1))
      (B_out + B_g + 50 * coreC + coreC + 3) :=
  let sp := qfCircuit_hasGates n (seqQFFormula Γ Δ) hSeq
  (EF0.mp dGamma (EF0.iffMP sp.2.2.2.2 dOut)).le (by omega)

private def efSeqWrap {ctx M : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx))
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (ctx * n) → FregeFormula M}
    {g : ℕ → FregeFormula M} (hSeq : HasGates hyps (seqCircuit n Γ Δ).gates inF inNeg g) {B : ℕ}
    (hBody : let sp := qfCircuit_hasGates n (seqQFFormula Γ Δ) hSeq
      EF0 (qfOutF n (conjQF Γ) inF (subNeg (ctx * n) g sp.1) (subG (ctx * n) g sp.1) :: hyps)
        (qfOutF n (disjQF Δ) inF (subNeg (ctx * n) g sp.2.1) (subG (ctx * n) g sp.2.1)) B) :
    EF0 hyps (outVecF (seqCircuit n Γ Δ) inF inNeg g ⟨0, Nat.one_pos⟩) (5 * B + 50 * coreC + coreC + 2) :=
  let sp := qfCircuit_hasGates n (seqQFFormula Γ Δ) hSeq
  let dImp := EF0.deduct hBody
  (EF0.iffMPR sp.2.2.2.2 dImp).le (by omega)

private theorem efSeqStep1 {ctx : ℕ} (Γ Δ Γ₁ Δ₁ : List (PV1QFFormula false ctx)) (P₁ P_step : PolyBound)
    (ih₁ : ∀ (n : ℕ), let mc₁ := seqCircuit n Γ₁ Δ₁
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mc₁.gates) (seqOutFormula n Γ₁ Δ₁), d.size ≤ P₁.eval n))
    (hComb : ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg inNeg₁ : Fin (ctx * n) → FregeFormula M} {g g₁ : ℕ → FregeFormula M},
      HasGates hyps (seqCircuit n Γ Δ).gates inF inNeg g →
      HasGates hyps (seqCircuit n Γ₁ Δ₁).gates inF inNeg₁ g₁ →
      Nonempty (EF0 hyps ((outVecF (seqCircuit n Γ₁ Δ₁) inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩).imp
        (outVecF (seqCircuit n Γ Δ) inF inNeg g ⟨0, Nat.one_pos⟩)) (P_step.eval n))) :
    ∃ P : PolyBound, ∀ (n : ℕ), let mc := seqCircuit n Γ Δ
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mc.gates) (seqOutFormula n Γ Δ), d.size ≤ P.eval n) := by
  obtain ⟨c_elim, hElim⟩ := elimExtHyps_const_bound
  let pIn : PolyBound := (PolyBound.const ctx).mul PolyBound.id
  let pG₁ : PolyBound := qfSizePoly (seqQFFormula Γ₁ Δ₁)
  let pGs : PolyBound := pIn.add pG₁
  let pP₁ : PolyBound := ((pG₁.mul (PolyBound.const (35 * coreC + 20))).add P₁).add (PolyBound.const (20 * coreC + 25))
  let pTot : PolyBound := ((pGs.mul (PolyBound.const c_elim)).add (pP₁.add (P_step.add (PolyBound.const 1)))).add
      (PolyBound.const 6)
  refine ⟨pTot, fun n => ?_⟩
  let mc := seqCircuit n Γ Δ
  let mc₁ := seqCircuit n Γ₁ Δ₁
  let b0 := CircuitBuilder.empty (ctx * n + mc.gates.length)
  let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 ⟨v.val, by omega⟩ true
  let s1 := mkSub b0 inW mc₁ (seqCircuit_spec n Γ₁ Δ₁).1
  let gs := s1.builder.gates
  let hyps_all := gateEquivHyps gs ++ (gateEquivHyps mc.gates).map (liftFormula gs.length)
  let inF_mc : Fin (ctx * n) → FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun v => .var (Fin.castAdd gs.length ⟨v.val, by omega⟩)
  let hMC : HasGates hyps_all mc.gates inF_mc
      (fun v => (FregeFormula.var (Fin.castAdd gs.length ⟨v.val, by omega⟩)).neg)
      (fun idx => if h : idx < mc.gates.length then
        .var (Fin.castAdd gs.length ⟨ctx * n + idx, by omega⟩) else .falsum) :=
    hasGates_liftGateEquivHyps mc.gates gs
  let hB : HasGates hyps_all gs (fun w => .var (Fin.castAdd gs.length w))
      (fun w => (FregeFormula.var (Fin.castAdd gs.length w)).neg)
      (fun idx => if h : idx < gs.length then
        .var ⟨ctx * n + mc.gates.length + idx, by omega⟩ else .falsum) :=
    HasGates.weaken (fun _ => List.mem_append_left _) (HasGates.ofGateEquivHyps gs)
  have hs1 := hB.ofMkSub (seqCircuit_spec n Γ₁ Δ₁).1
  obtain ⟨d₁, hd₁⟩ := ih₁ n
  obtain ⟨d₁_emb, hd1_emb⟩ := efDeriv_embedByHasGates mc₁ (seqCircuit_spec n Γ₁ Δ₁).1 hs1.1 d₁
  obtain ⟨dComb⟩ := hComb n hMC hs1.1
  let dGoal := efDeriv_mp d₁_emb dComb.deriv
  have hgoal : outVecF mc inF_mc (fun v => (FregeFormula.var (Fin.castAdd gs.length ⟨v.val, by omega⟩)).neg)
      (fun idx => if h : idx < mc.gates.length then
        .var (Fin.castAdd gs.length ⟨ctx * n + idx, by omega⟩) else .falsum) ⟨0, Nat.one_pos⟩ =
      liftFormula gs.length (seqOutFormula n Γ Δ) := by
    dsimp only [outVecF, seqOutFormula]; rw [liftFormula_wireToFrege]; rfl
  let dElim := efDeriv_elimExtHyps s1.builder.wf (efRetype _ _ dGoal hgoal)
  refine ⟨⟨dElim, ?_⟩⟩
  have hgs_len : gs.length = ctx * n + mc₁.gates.length := by
    have h1 := s1.len_eq; have h0 : b0.gates.length = 0 := rfl
    change s1.builder.gates.length = _; rw [h1, h0, Nat.zero_add]
  have hcn : ctx * n ≤ pIn.eval n := by
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
    exact Nat.mul_le_mul (Nat.le_add_right ctx 1) (Nat.le_add_right n 1)
  have hmc1 : mc₁.gates.length ≤ pG₁.eval n := (seqCircuit_spec n Γ₁ Δ₁).2.1
  have hgs_le : gs.length ≤ pGs.eval n := by
    rw [hgs_len]; exact Nat.le_trans (Nat.add_le_add hcn hmc1) (PolyBound.le_eval_add _ _ n)
  have hd1_le : d₁_emb.size ≤ pP₁.eval n := by
    dsimp only [EFDeriv.size] at hd₁ hd1_emb
    have h1 := Nat.mul_le_mul hmc1 (Nat.le_add_right (35 * coreC + 20) 1)
    have h2 := PolyBound.le_eval_add (pG₁.mul (PolyBound.const (35 * coreC + 20))) P₁ n
    have h3 := PolyBound.le_eval_add ((pG₁.mul (PolyBound.const (35 * coreC + 20))).add P₁)
      (PolyBound.const (20 * coreC + 25)) n
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h2; rw [PolyBound.eval_const] at h3
    dsimp only [EFDeriv.size, pP₁] at h3 ⊢; omega
  have hmp : dGoal.size = d₁_emb.size + dComb.deriv.size + 1 := efDeriv_mp_size d₁_emb dComb.deriv
  have hstep : dComb.deriv.size ≤ P_step.eval n := dComb.size_le
  have hel : dElim.size ≤ gs.length * c_elim + dGoal.size + 6 := hElim s1.builder.wf _
  have h4 := PolyBound.le_eval_add P_step (PolyBound.const 1) n
  have h5 := PolyBound.le_eval_add pP₁ (P_step.add (PolyBound.const 1)) n
  have h6 := PolyBound.le_eval_add (pGs.mul (PolyBound.const c_elim)) (pP₁.add (P_step.add (PolyBound.const 1))) n
  have h7 := PolyBound.le_eval_add ((pGs.mul (PolyBound.const c_elim)).add (pP₁.add (P_step.add (PolyBound.const 1))))
    (PolyBound.const 6) n
  rw [PolyBound.eval_const] at h4 h7; rw [PolyBound.eval_mul, PolyBound.eval_const] at h6
  have hmul := Nat.mul_le_mul hgs_le (Nat.le_add_right c_elim 1)
  dsimp only [pTot]; omega

private theorem efSeqStep2 {ctx : ℕ} (Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ : List (PV1QFFormula false ctx)) (P₁ P₂ P_step : PolyBound)
    (ih₁ : ∀ (n : ℕ), let mc₁ := seqCircuit n Γ₁ Δ₁
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mc₁.gates) (seqOutFormula n Γ₁ Δ₁), d.size ≤ P₁.eval n))
    (ih₂ : ∀ (n : ℕ), let mc₂ := seqCircuit n Γ₂ Δ₂
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mc₂.gates) (seqOutFormula n Γ₂ Δ₂), d.size ≤ P₂.eval n))
    (hComb : ∀ {M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
      {inF inNeg inNeg₁ inNeg₂ : Fin (ctx * n) → FregeFormula M} {g g₁ g₂ : ℕ → FregeFormula M},
      HasGates hyps (seqCircuit n Γ Δ).gates inF inNeg g →
      HasGates hyps (seqCircuit n Γ₁ Δ₁).gates inF inNeg₁ g₁ →
      HasGates hyps (seqCircuit n Γ₂ Δ₂).gates inF inNeg₂ g₂ →
      Nonempty (EF0 hyps ((outVecF (seqCircuit n Γ₁ Δ₁) inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩).imp
        ((outVecF (seqCircuit n Γ₂ Δ₂) inF inNeg₂ g₂ ⟨0, Nat.one_pos⟩).imp
          (outVecF (seqCircuit n Γ Δ) inF inNeg g ⟨0, Nat.one_pos⟩))) (P_step.eval n))) :
    ∃ P : PolyBound, ∀ (n : ℕ), let mc := seqCircuit n Γ Δ
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mc.gates) (seqOutFormula n Γ Δ), d.size ≤ P.eval n) := by
  obtain ⟨c_elim, hElim⟩ := elimExtHyps_const_bound
  let pIn : PolyBound := (PolyBound.const ctx).mul PolyBound.id
  let pG₁ : PolyBound := qfSizePoly (seqQFFormula Γ₁ Δ₁)
  let pG₂ : PolyBound := qfSizePoly (seqQFFormula Γ₂ Δ₂)
  let pGs : PolyBound := (pIn.add pG₁).add (pIn.add pG₂)
  let pP₁ : PolyBound := ((pG₁.mul (PolyBound.const (35 * coreC + 20))).add P₁).add (PolyBound.const (20 * coreC + 25))
  let pP₂ : PolyBound := ((pG₂.mul (PolyBound.const (35 * coreC + 20))).add P₂).add (PolyBound.const (20 * coreC + 25))
  let pTot : PolyBound := ((pGs.mul (PolyBound.const c_elim)).add
      ((pP₁.add pP₂).add (P_step.add (PolyBound.const 2)))).add (PolyBound.const 6)
  refine ⟨pTot, fun n => ?_⟩
  let mc := seqCircuit n Γ Δ
  let mc₁ := seqCircuit n Γ₁ Δ₁
  let mc₂ := seqCircuit n Γ₂ Δ₂
  let b0 := CircuitBuilder.empty (ctx * n + mc.gates.length)
  let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 ⟨v.val, by omega⟩ true
  let s1 := mkSub b0 inW mc₁ (seqCircuit_spec n Γ₁ Δ₁).1
  let s2 := mkSub s1.builder (fun v => (inW v).lift s1.pref) mc₂ (seqCircuit_spec n Γ₂ Δ₂).1
  let gs := s2.builder.gates
  let hyps_all := gateEquivHyps gs ++ (gateEquivHyps mc.gates).map (liftFormula gs.length)
  let inF_mc : Fin (ctx * n) → FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun v => .var (Fin.castAdd gs.length ⟨v.val, by omega⟩)
  let hMC : HasGates hyps_all mc.gates inF_mc
      (fun v => (FregeFormula.var (Fin.castAdd gs.length ⟨v.val, by omega⟩)).neg)
      (fun idx => if h : idx < mc.gates.length then
        .var (Fin.castAdd gs.length ⟨ctx * n + idx, by omega⟩) else .falsum) :=
    hasGates_liftGateEquivHyps mc.gates gs
  let hB : HasGates hyps_all gs (fun w => .var (Fin.castAdd gs.length w))
      (fun w => (FregeFormula.var (Fin.castAdd gs.length w)).neg)
      (fun idx => if h : idx < gs.length then
        .var ⟨ctx * n + mc.gates.length + idx, by omega⟩ else .falsum) :=
    HasGates.weaken (fun _ => List.mem_append_left _) (HasGates.ofGateEquivHyps gs)
  have hs1 := (hB.ofPrefix s2.pref).ofMkSub (seqCircuit_spec n Γ₁ Δ₁).1
  have hs2 := hB.ofMkSub (seqCircuit_spec n Γ₂ Δ₂).1
  obtain ⟨d₁, hd₁⟩ := ih₁ n
  obtain ⟨d₂, hd₂⟩ := ih₂ n
  obtain ⟨d₁_emb, hd1_emb⟩ := efDeriv_embedByHasGates mc₁ (seqCircuit_spec n Γ₁ Δ₁).1 hs1.1 d₁
  obtain ⟨d₂_emb, hd2_emb⟩ := efDeriv_embedByHasGates mc₂ (seqCircuit_spec n Γ₂ Δ₂).1 hs2.1 d₂
  obtain ⟨dComb⟩ := hComb n hMC hs1.1 hs2.1
  let dMid := efDeriv_mp d₁_emb dComb.deriv
  let dGoal := efDeriv_mp d₂_emb dMid
  have hgoal : outVecF mc inF_mc (fun v => (FregeFormula.var (Fin.castAdd gs.length ⟨v.val, by omega⟩)).neg)
      (fun idx => if h : idx < mc.gates.length then
        .var (Fin.castAdd gs.length ⟨ctx * n + idx, by omega⟩) else .falsum) ⟨0, Nat.one_pos⟩ =
      liftFormula gs.length (seqOutFormula n Γ Δ) := by
    dsimp only [outVecF, seqOutFormula]; rw [liftFormula_wireToFrege]; rfl
  let dElim := efDeriv_elimExtHyps s2.builder.wf (efRetype _ _ dGoal hgoal)
  refine ⟨⟨dElim, ?_⟩⟩
  have hgs_len : gs.length = ctx * n + mc₁.gates.length + (ctx * n + mc₂.gates.length) := by
    have h1 := s1.len_eq; have h2 := s2.len_eq; have h0 : b0.gates.length = 0 := rfl
    change s2.builder.gates.length = _; rw [h2, h1, h0, Nat.zero_add, Nat.add_assoc]
  have hcn : ctx * n ≤ pIn.eval n := by
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
    exact Nat.mul_le_mul (Nat.le_add_right ctx 1) (Nat.le_add_right n 1)
  have hmc1 : mc₁.gates.length ≤ pG₁.eval n := (seqCircuit_spec n Γ₁ Δ₁).2.1
  have hmc2 : mc₂.gates.length ≤ pG₂.eval n := (seqCircuit_spec n Γ₂ Δ₂).2.1
  have hgs_le : gs.length ≤ pGs.eval n := by
    have hb1 := Nat.le_trans (Nat.add_le_add hcn hmc1) (PolyBound.le_eval_add pIn pG₁ n)
    have hb2 := Nat.le_trans (Nat.add_le_add hcn hmc2) (PolyBound.le_eval_add pIn pG₂ n)
    have hb := Nat.le_trans (Nat.add_le_add hb1 hb2) (PolyBound.le_eval_add (pIn.add pG₁) (pIn.add pG₂) n)
    rw [hgs_len]; omega
  have hd1_le : d₁_emb.size ≤ pP₁.eval n := by
    dsimp only [EFDeriv.size] at hd₁ hd1_emb
    have h1 := Nat.mul_le_mul hmc1 (Nat.le_add_right (35 * coreC + 20) 1)
    have h2 := PolyBound.le_eval_add (pG₁.mul (PolyBound.const (35 * coreC + 20))) P₁ n
    have h3 := PolyBound.le_eval_add ((pG₁.mul (PolyBound.const (35 * coreC + 20))).add P₁)
      (PolyBound.const (20 * coreC + 25)) n
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h2; rw [PolyBound.eval_const] at h3
    dsimp only [EFDeriv.size, pP₁] at h3 ⊢; omega
  have hd2_le : d₂_emb.size ≤ pP₂.eval n := by
    dsimp only [EFDeriv.size] at hd₂ hd2_emb
    have h1 := Nat.mul_le_mul hmc2 (Nat.le_add_right (35 * coreC + 20) 1)
    have h2 := PolyBound.le_eval_add (pG₂.mul (PolyBound.const (35 * coreC + 20))) P₂ n
    have h3 := PolyBound.le_eval_add ((pG₂.mul (PolyBound.const (35 * coreC + 20))).add P₂)
      (PolyBound.const (20 * coreC + 25)) n
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h2; rw [PolyBound.eval_const] at h3
    dsimp only [EFDeriv.size, pP₂] at h3 ⊢; omega
  have hmp1 : dMid.size = d₁_emb.size + dComb.deriv.size + 1 := efDeriv_mp_size d₁_emb dComb.deriv
  have hmp2 : dGoal.size = d₂_emb.size + dMid.size + 1 := efDeriv_mp_size d₂_emb dMid
  have hstep : dComb.deriv.size ≤ P_step.eval n := dComb.size_le
  have hel : dElim.size ≤ gs.length * c_elim + dGoal.size + 6 := hElim s2.builder.wf _
  have h4 := PolyBound.le_eval_add P_step (PolyBound.const 2) n
  have h5 := PolyBound.le_eval_add pP₁ pP₂ n
  have h6 := PolyBound.le_eval_add (pP₁.add pP₂) (P_step.add (PolyBound.const 2)) n
  have h7 := PolyBound.le_eval_add (pGs.mul (PolyBound.const c_elim))
    ((pP₁.add pP₂).add (P_step.add (PolyBound.const 2))) n
  have h8 := PolyBound.le_eval_add
    ((pGs.mul (PolyBound.const c_elim)).add ((pP₁.add pP₂).add (P_step.add (PolyBound.const 2)))) (PolyBound.const 6) n
  rw [PolyBound.eval_const] at h4 h8; rw [PolyBound.eval_mul, PolyBound.eval_const] at h7
  have hmul := Nat.mul_le_mul hgs_le (Nat.le_add_right c_elim 1)
  dsimp only [pTot]; omega

private def efExFalsoImp {M : ℕ} {hyps : List (FregeFormula M)} {φ ψ : FregeFormula M} {B : ℕ}
    (dNeg : EF0 hyps φ.neg B) : EF0 hyps (φ.imp ψ) (5 * (B + coreC + 3)) :=
  (EF0.deduct (EF0.contra ψ (EF0.hyp (φ :: hyps) φ List.mem_cons_self)
    (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dNeg))).le (by omega)

private def efImpOfPos {M : ℕ} {hyps : List (FregeFormula M)} (φ : FregeFormula M)
    {ψ : FregeFormula M} {B : ℕ} (dPos : EF0 hyps ψ B) : EF0 hyps (φ.imp ψ) (5 * B + 5) :=
  (EF0.deduct (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dPos)).le (by omega)

private theorem proj_pad_eq {ctx M : ℕ} (j : Fin ctx) (n : ℕ) {hyps : List (FregeFormula M)}
    {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (hS : HasGates hyps (pv1FuncCircuit (.proj j) n).gates inF inNeg g) (r : ℕ) :
    vecPadF (outVecF (pv1FuncCircuit (.proj j) n) inF inNeg g) r = vecPadF (argVecF inF j) r := by
  have hsp := (pv1FuncCircuit_hasGates (.proj j) n hS).down
  have hlen : (lenPoly (.proj j : PV1Func false ctx)).eval n = n + 1 := PolyBound.eval_id n
  by_cases hr : r < n + 1
  · have hr' : r < (lenPoly (.proj j : PV1Func false ctx)).eval n := hlen.symm ▸ hr
    rw [vecPadF, dite_eq_left hr', hsp ⟨r, hr'⟩]
  · rw [vecPadF_eq_falsum _ (by rw [hlen]; omega), vecPadF_eq_falsum _ (by omega)]

private theorem seqGate_eqSubst {ctx : ℕ} (t₁ t₂ : PV1Term false ctx) (φ : PV1QFFormula false (ctx + 1))
    (Γ Δ : List (PV1QFFormula false ctx)) :
    ∃ P : PolyBound, ∀ (n : ℕ), let Γ' := .eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ
      let Δ' := φ.subst (substOne t₂) :: Δ
      let mc := seqCircuit n Γ' Δ'
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mc.gates) (seqOutFormula n Γ' Δ'), d.size ≤ P.eval n) := by
  let Γ' := .eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ
  let Δ' := φ.subst (substOne t₂) :: Δ
  obtain ⟨c_elim, hElim⟩ := elimExtHyps_const_bound
  let pL₁ := lenPoly t₁.toFunc; let pL₂ := lenPoly t₂.toFunc
  let pW := PolyBound.id.max (pL₁.max pL₂)
  let pIn : PolyBound := (PolyBound.const ctx).mul PolyBound.id
  let pInPhi : PolyBound := (PolyBound.const (ctx + 1)).mul pW
  let pGs := ((pIn.add (pv1FuncSizePoly t₁.toFunc)).add pInPhi).add ((qfSizePoly φ).comp pW)
  let pSameT := ((funcSamePoly t₁.toFunc).add (funcSamePoly t₂.toFunc)).add (PolyBound.const (coreC + 5))
  let pSub1 := qfSubstPoly (substOne t₁) φ; let pSub2 := qfSubstPoly (substOne t₂) φ
  let pB₁_in := (pSameT.add (pW.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (5 * coreC + 5))
  let pB₁ := (pW.mul pB₁_in).add (PolyBound.const (coreC + 5))
  let pB₂_pre := (pSameT.add (pW.mul (PolyBound.const (3000 * coreC)))).add (PolyBound.const (1000 * coreC + 100))
  let pB₂_in := (pB₂_pre.add (pW.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (5 * coreC + 5))
  let pB₂ := (pW.mul pB₂_in).add (PolyBound.const (coreC + 5))
  let pΦ := (((pSub1.1.comp pW).mul pB₁).add (pSub1.2.comp pW)).add
    ((((pSub2.1.comp pW).mul pB₂).add (pSub2.2.comp pW)).add (PolyBound.const (120 * coreC + 50)))
  let pBody := pΦ.add (PolyBound.const (10 * coreC + 20))
  let pOut := ((PolyBound.const 5).mul pBody).add (PolyBound.const (51 * coreC + 2))
  let pTot := ((pGs.mul (PolyBound.const c_elim)).add pOut).add (PolyBound.const 6)
  refine ⟨pTot, fun n => ?_⟩
  let mc := seqCircuit n Γ' Δ'
  let b0 := CircuitBuilder.empty (ctx * n + mc.gates.length)
  let inW : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 ⟨v.val, by omega⟩ true
  let sT1 := mkSub b0 inW (pv1FuncCircuit t₁.toFunc n) (pv1FuncCircuit_spec t₁.toFunc n).1
  let w_max := pW.eval n
  have hw_pos : 0 < w_max := by
    have h1 := pL₁.eval_pos n; have h2 := PolyBound.le_eval_max_left pL₁ pL₂ n
    have h3 := PolyBound.le_eval_max_right PolyBound.id (pL₁.max pL₂) n
    dsimp only [w_max, pW]; omega
  have hnw1 : n + 1 ≤ w_max := Nat.le_trans (Nat.le_refl _)
    (by have h := PolyBound.le_eval_max_left PolyBound.id (pL₁.max pL₂) n; rw [PolyBound.eval_id] at h; exact h)
  have hnw : n ≤ w_max := Nat.le_trans (Nat.le_succ n) hnw1
  have h1w : (lenPoly t₁.toFunc).eval n ≤ w_max :=
    Nat.le_trans (PolyBound.le_eval_max_left pL₁ pL₂ n) (PolyBound.le_eval_max_right PolyBound.id (pL₁.max pL₂) n)
  have h2w : (lenPoly t₂.toFunc).eval n ≤ w_max :=
    Nat.le_trans (PolyBound.le_eval_max_right pL₁ pL₂ n) (PolyBound.le_eval_max_right PolyBound.id (pL₁.max pL₂) n)
  let inWPhi : Fin ((ctx + 1) * w_max) → SemWire sT1.builder := fun idx => let q := idx.val / w_max
    let r := idx.val % w_max
    if hq : q = 0 then
      if hr : r < (lenPoly t₁.toFunc).eval n then sT1.outs ⟨r, hr⟩
      else SemWire.const sT1.builder false
    else
      if hr : r < n then
        (inW ⟨(q - 1) * n + r, by
          have hqlt : q < ctx + 1 := Nat.div_lt_of_lt_mul (Nat.mul_comm (ctx + 1) w_max ▸ idx.isLt)
          have hqpos : 0 < q := Nat.pos_of_ne_zero hq
          have h1 : q - 1 + 1 ≤ ctx := by omega
          have hmul : (q - 1) * n + n ≤ ctx * n := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n h1
          omega⟩).lift sT1.pref
      else SemWire.const sT1.builder false
  let sPhi := mkSub sT1.builder inWPhi (qfCircuit w_max φ) (qfCircuit_spec w_max φ).1
  let gs := sPhi.builder.gates
  let hyps_all := gateEquivHyps gs ++ (gateEquivHyps mc.gates).map (liftFormula gs.length)
  let inF_mc : Fin (ctx * n) → FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun v => .var (Fin.castAdd gs.length ⟨v.val, by omega⟩)
  let inNeg_mc : Fin (ctx * n) → FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun v => (FregeFormula.var (Fin.castAdd gs.length ⟨v.val, by omega⟩)).neg
  let g_mc : ℕ → FregeFormula (ctx * n + mc.gates.length + gs.length) := fun idx =>
    if h : idx < mc.gates.length then .var (Fin.castAdd gs.length ⟨ctx * n + idx, by omega⟩) else .falsum
  have hMC : HasGates hyps_all mc.gates inF_mc inNeg_mc g_mc := hasGates_liftGateEquivHyps mc.gates gs
  let inF_b : Fin (ctx * n + mc.gates.length) → FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun w => .var (Fin.castAdd gs.length w)
  let inNeg_b : Fin (ctx * n + mc.gates.length) → FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun w => (FregeFormula.var (Fin.castAdd gs.length w)).neg
  let g_b : ℕ → FregeFormula (ctx * n + mc.gates.length + gs.length) := fun idx =>
    if h : idx < gs.length then .var ⟨ctx * n + mc.gates.length + idx, by omega⟩ else .falsum
  have hB : HasGates hyps_all gs inF_b inNeg_b g_b :=
    HasGates.weaken (fun _ => List.mem_append_left _) (HasGates.ofGateEquivHyps gs)
  have hsT1 := (hB.ofPrefix sPhi.pref).ofMkSub (pv1FuncCircuit_spec t₁.toFunc n).1
  have hsPhi := hB.ofMkSub (qfCircuit_spec w_max φ).1
  let inF_phi : Fin ((ctx + 1) * w_max) → FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun v => wireFormula inF_b inNeg_b g_b (inWPhi v).wire
  let sp := qfCircuit_hasGates n (seqQFFormula Γ' Δ') hMC
  let hyps' := qfOutF n (conjQF Γ') inF_mc (subNeg (ctx * n) g_mc sp.1) (subG (ctx * n) g_mc sp.1) :: hyps_all
  let hSub : ∀ ψ ∈ hyps_all, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
  let hΓ_eq := qfCircuit_hasGates n (.conj (.eq t₁ t₂) (conjQF (φ.subst (substOne t₁) :: Γ)))
    (hasGates_conjQF_cons n _ _ (HasGates.weaken hSub sp.2.2.1))
  have dHeadAll := EF0.iffMP hΓ_eq.2.2.2.2 (EF0.hyp hyps' _ List.mem_cons_self)
  have dEqRaw := EF0.andElimL dHeadAll
  let spEq := qfCircuit_hasGates n (.eq t₁ t₂) hΓ_eq.2.2.1
  have dVecEq := EF0.iffMP spEq.2.2.2.2 dEqRaw
  let hRest := qfCircuit_hasGates n (.conj (φ.subst (substOne t₁)) (conjQF Γ))
    (hasGates_conjQF_cons n _ _ hΓ_eq.2.2.2.1)
  have dPhi1Raw := EF0.andElimL (EF0.iffMP hRest.2.2.2.2 (EF0.andElimR dHeadAll))
  have hsT1' := HasGates.weaken hSub hsT1.1; have hsPhi' := HasGates.weaken hSub hsPhi.1
  have hPhi_slot0 : ∀ r : ℕ, vecPadF (argVecF inF_phi ⟨0, Nat.succ_pos ctx⟩) r =
      vecPadF (termOutF t₁ n inF_mc _ _) r := fun r => by
    by_cases hrw : r < w_max
    · rw [vecPadF, dite_eq_left hrw]
      dsimp only [argVecF, inF_phi, inWPhi]
      have hdiv : (0 * w_max + r) / w_max = 0 := by rw [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hrw]
      have hmod : (0 * w_max + r) % w_max = r := by rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hrw]
      simp only [hdiv, hmod, ↓reduceDIte]
      by_cases hrt : r < (lenPoly t₁.toFunc).eval n
      · rw [dite_eq_left hrt, vecPadF, dite_eq_left hrt]; exact hsT1.2 ⟨r, hrt⟩
      · rw [dite_eq_right hrt, vecPadF, dite_eq_right hrt]; rfl
    · have hrt : ¬ (r < (lenPoly t₁.toFunc).eval n) := by omega
      rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hrw), vecPadF_eq_falsum _ (Nat.le_of_not_lt hrt)]
  have hPhi_slotSucc : ∀ (j : Fin ctx) (r : ℕ),
      vecPadF (argVecF inF_phi j.succ) r = vecPadF (argVecF inF_mc j) r := fun j r => by
    by_cases hrw : r < w_max
    · rw [vecPadF, dite_eq_left hrw]
      dsimp only [argVecF, inF_phi, inWPhi]
      have hdiv : (j.succ.val * w_max + r) / w_max = j.succ.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hw_pos, Nat.div_eq_of_lt hrw, Nat.zero_add]
      have hmod : (j.succ.val * w_max + r) % w_max = r := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrw]
      have hne0 : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
      simp only [hdiv, hmod, hne0, ↓reduceDIte]
      by_cases hrn : r < n
      · rw [dite_eq_left hrn, vecPadF, dite_eq_left hrn]; rfl
      · rw [dite_eq_right hrn, vecPadF, dite_eq_right hrn]; rfl
    · have hrn : ¬ (r < n) := by omega
      rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hrw), vecPadF_eq_falsum _ (Nat.le_of_not_lt hrn)]
  let dSub1 := ef_qf_subst (substOne t₁) φ n w_max hRest.2.2.1 hsPhi'
    (B_in := pB₁.eval n) (fun i {inNegS gS} hS => by
      cases i using Fin.cases with
      | zero =>
          let dSame := ef_func_same_inputs t₁.toFunc n hS hsT1'
          refine EF0.le (by
            have hs1 : (funcSamePoly t₁.toFunc).eval n ≤ pSameT.eval n :=
              Nat.le_trans (PolyBound.le_eval_add_left _ _ n) (PolyBound.le_eval_add_left _ _ n)
            have hi1 := PolyBound.le_eval_add pSameT (pW.mul (PolyBound.const (5 * coreC))) n
            have hi2 := PolyBound.le_eval_add (pSameT.add (pW.mul (PolyBound.const (5 * coreC))))
              (PolyBound.const (5 * coreC + 5)) n
            have hAdd := PolyBound.le_eval_add (pW.mul pB₁_in) (PolyBound.const (coreC + 5)) n
            rw [PolyBound.eval_mul, PolyBound.eval_const] at hi1 hAdd; rw [PolyBound.eval_const] at hi2
            have h0fn : (substOne t₁ 0).toFunc = t₁.toFunc := by simp only [substOne, Fin.cases_zero]
            have hds := dSame.size_le
            have hmw1 : max ((lenPoly t₁.toFunc).eval n) ((lenPoly t₁.toFunc).eval n) * (5 * coreC) ≤
                w_max * (5 * coreC + 1) := by rw [Nat.max_self]; exact Nat.mul_le_mul h1w (Nat.le_succ _)
            have hmOut := Nat.mul_le_mul (Nat.max_le.2 ⟨h1w, le_refl w_max⟩)
              (show (funcSamePoly t₁.toFunc).eval n + max ((lenPoly t₁.toFunc).eval n)
                ((lenPoly t₁.toFunc).eval n) * (5 * coreC) + 5 * coreC + 5 ≤ pB₁_in.eval n by
                dsimp only [pB₁_in, w_max] at hmw1 ⊢; omega)
            rw [h0fn, Nat.max_eq_right h1w]
            have hAdd' := PolyBound.le_eval_add (pW.mul pB₁_in) (PolyBound.const (coreC + 5)) n
            rw [PolyBound.eval_mul, PolyBound.eval_const] at hAdd'
            have hLeIn : max ((lenPoly t₁.toFunc).eval n) w_max * (dSame.deriv.size +
                max ((lenPoly t₁.toFunc).eval n) ((lenPoly t₁.toFunc).eval n) * (5 * coreC) +
                5 * coreC + 5) ≤ max ((lenPoly t₁.toFunc).eval n) w_max * ((funcSamePoly t₁.toFunc).eval n +
                max ((lenPoly t₁.toFunc).eval n) ((lenPoly t₁.toFunc).eval n) * (5 * coreC) +
                5 * coreC + 5) := Nat.mul_le_mul_left _ (by omega)
            rw [Nat.max_eq_right h1w] at hLeIn hmOut
            dsimp only [pB₁, w_max] at hmOut hAdd' ⊢; omega)
            (efAlignedVecEqCongr dSame (fun _ => rfl) hPhi_slot0)
      | succ j =>
          refine EF0.le (by
            have hjlen : (lenPoly (substOne t₁ j.succ).toFunc).eval n = n + 1 := PolyBound.eval_id n
            have hmw : max ((lenPoly (substOne t₁ j.succ).toFunc).eval n) w_max = w_max :=
              Nat.max_eq_right (hjlen ▸ hnw1)
            have hi1 := PolyBound.le_eval_add pSameT (pW.mul (PolyBound.const (5 * coreC))) n
            have hi2 := PolyBound.le_eval_add (pSameT.add (pW.mul (PolyBound.const (5 * coreC))))
              (PolyBound.const (5 * coreC + 5)) n
            have hAdd := PolyBound.le_eval_add (pW.mul pB₁_in) (PolyBound.const (coreC + 5)) n
            rw [PolyBound.eval_const] at hi2; rw [PolyBound.eval_mul, PolyBound.eval_const] at hAdd
            have hc := coreC_ge
            have hmW : w_max * (coreC + 4 * coreC) ≤ w_max * pB₁_in.eval n :=
              Nat.mul_le_mul_left w_max (by dsimp only [pB₁_in]; omega)
            rw [hmw]; dsimp only [pB₁, pB₁_in, w_max] at hmW hAdd ⊢; omega)
            (EF0.vecEqFormula_of_padEq (B := coreC) (fun r _ =>
              EF0.retype _ (EF0.iffRefl hyps' (vecPadF (argVecF inF_mc j) r)) (by
                have hS' : HasGates hyps' (pv1FuncCircuit (.proj j) n).gates inF_mc inNegS gS := hS
                simp only [termOutF, substOne, PV1Term.toFunc, Fin.cases_succ]
                rw [proj_pad_eq j n hS' r, hPhi_slotSucc j r]))))
  let hΔ_disj := qfCircuit_hasGates n (.disj (φ.subst (substOne t₂)) (disjQF Δ))
    (hasGates_disjQF_cons n _ _ (HasGates.weaken hSub sp.2.2.2.1))
  let dSub2 := ef_qf_subst (substOne t₂) φ n w_max hΔ_disj.2.2.1 hsPhi'
    (B_in := pB₂.eval n) (fun i {inNegS gS} hS => by
      cases i using Fin.cases with
      | zero =>
          have dSame := ef_func_same_inputs t₂.toFunc n hS spEq.2.2.2.1
          have dEq1 := ef_func_same_inputs t₁.toFunc n spEq.2.2.1 hsT1'
          have dSym := EF0.mp dVecEq (EF0.vecEqFormula_symm hyps' _ _)
          have dEq21 := EF0.mp dSym (EF0.mp dSame (EF0.vecEqFormula_trans hyps' _ _ _))
          have dEqT := EF0.mp dEq1 (EF0.mp dEq21 (EF0.vecEqFormula_trans hyps' _ _ _))
          have hm12 : max ((lenPoly t₁.toFunc).eval n) ((lenPoly t₂.toFunc).eval n) ≤ w_max := Nat.max_le.2 ⟨h1w, h2w⟩
          have hSame12 := PolyBound.le_eval_add (funcSamePoly t₁.toFunc) (funcSamePoly t₂.toFunc) n
          have hSameT := PolyBound.le_eval_add
            ((funcSamePoly t₁.toFunc).add (funcSamePoly t₂.toFunc)) (PolyBound.const (coreC + 5)) n
          rw [PolyBound.eval_const] at hSameT
          have h1 := PolyBound.le_eval_add pSameT (pW.mul (PolyBound.const (3000 * coreC))) n
          have h2 := PolyBound.le_eval_add
            (pSameT.add (pW.mul (PolyBound.const (3000 * coreC)))) (PolyBound.const (1000 * coreC + 100)) n
          have hi3 := PolyBound.le_eval_add pB₂_pre (pW.mul (PolyBound.const (5 * coreC))) n
          have hi4 := PolyBound.le_eval_add
            (pB₂_pre.add (pW.mul (PolyBound.const (5 * coreC)))) (PolyBound.const (5 * coreC + 5)) n
          have hAdd := PolyBound.le_eval_add (pW.mul pB₂_in) (PolyBound.const (coreC + 5)) n
          rw [PolyBound.eval_mul, PolyBound.eval_const] at h1 hi3 hAdd; rw [PolyBound.eval_const] at h2 hi4
          have hc := coreC_ge
          have htr1 : ((lenPoly t₂.toFunc).eval n + (lenPoly t₂.toFunc).eval n +
              (lenPoly t₁.toFunc).eval n + 1) * (420 * coreC) ≤ w_max * (1260 * coreC) + 420 * coreC := by
            have hm := Nat.mul_le_mul_right (420 * coreC) (show (lenPoly t₂.toFunc).eval n +
              (lenPoly t₂.toFunc).eval n + (lenPoly t₁.toFunc).eval n + 1 ≤ 3 * w_max + 1 by omega)
            have hex : (3 * w_max + 1) * (420 * coreC) = w_max * (1260 * coreC) + 420 * coreC := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 3 w_max, Nat.mul_assoc,
                show 3 * (420 * coreC) = 1260 * coreC by omega]
            exact hex ▸ hm
          have htr2 : ((lenPoly t₂.toFunc).eval n + (lenPoly t₁.toFunc).eval n +
              (lenPoly t₁.toFunc).eval n + 1) * (420 * coreC) ≤ w_max * (1260 * coreC) + 420 * coreC := by
            have hm := Nat.mul_le_mul_right (420 * coreC) (show (lenPoly t₂.toFunc).eval n +
              (lenPoly t₁.toFunc).eval n + (lenPoly t₁.toFunc).eval n + 1 ≤ 3 * w_max + 1 by omega)
            have hex : (3 * w_max + 1) * (420 * coreC) = w_max * (1260 * coreC) + 420 * coreC := by
              rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm 3 w_max, Nat.mul_assoc,
                show 3 * (420 * coreC) = 1260 * coreC by omega]
            exact hex ▸ hm
          have hsy : max ((lenPoly t₁.toFunc).eval n) ((lenPoly t₂.toFunc).eval n) * (24 * coreC) ≤
              w_max * (24 * coreC) := Nat.mul_le_mul_right _ hm12
          have heq : (max ((lenPoly t₁.toFunc).eval n) ((lenPoly t₂.toFunc).eval n) + 1) * (130 * coreC) ≤
              w_max * (130 * coreC) + 130 * coreC :=
            Nat.le_trans (Nat.mul_le_mul_right (130 * coreC) (Nat.add_le_add_right hm12 1))
              (by rw [Nat.add_mul, Nat.one_mul])
          have hmW5 : max ((lenPoly t₂.toFunc).eval n) ((lenPoly t₁.toFunc).eval n) * (5 * coreC) ≤
              w_max * (5 * coreC + 1) := Nat.mul_le_mul (Nat.max_le.2 ⟨h2w, h1w⟩) (Nat.le_succ _)
          have hmBig : w_max * (1260 * coreC) + w_max * (1260 * coreC) + w_max * (24 * coreC) +
              w_max * (130 * coreC) ≤ w_max * (3000 * coreC + 1) := by
            have hfac : w_max * (1260 * coreC) + w_max * (1260 * coreC) + w_max * (24 * coreC) +
                w_max * (130 * coreC) = w_max * (2674 * coreC) := by
              rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
                show 1260 * coreC + 1260 * coreC + 24 * coreC + 130 * coreC = 2674 * coreC by omega]
            rw [hfac]; exact Nat.mul_le_mul_left w_max (by omega)
          dsimp only [w_max] at htr1 htr2 hsy heq hmW5 hmBig
          have dEqT_le : EF0 hyps' _ (pB₂_pre.eval n) := dEqT.le (by
            have hs2 := dSame.size_le; have hs1 := dEq1.size_le; have hsy' := dVecEq.size_le
            dsimp only [pB₂_pre, pSameT, w_max] at h1 h2 hmBig ⊢; omega)
          have hmIn : pB₂_pre.eval n + max ((lenPoly t₂.toFunc).eval n) ((lenPoly t₁.toFunc).eval n) *
              (5 * coreC) + 5 * coreC + 5 ≤ pB₂_in.eval n := by dsimp only [pB₂_in, w_max] at hi3 hi4 hmW5 ⊢; omega
          have hmOut := Nat.mul_le_mul (Nat.max_le.2 ⟨h2w, le_refl w_max⟩) hmIn
          have hzero : (substOne t₂ 0).toFunc = t₂.toFunc := rfl
          refine EF0.le (by rw [hzero]; dsimp only [pB₂, w_max] at hmOut hAdd ⊢; omega)
            (efAlignedVecEqCongr dEqT_le (fun _ => rfl) hPhi_slot0)
      | succ j =>
          refine EF0.le (by
            have hjlen : (lenPoly (substOne t₂ j.succ).toFunc).eval n = n + 1 := PolyBound.eval_id n
            have hmw : max ((lenPoly (substOne t₂ j.succ).toFunc).eval n) w_max = w_max :=
              Nat.max_eq_right (hjlen ▸ hnw1)
            have hi1 := PolyBound.le_eval_add pB₂_pre (pW.mul (PolyBound.const (5 * coreC))) n
            have hi2 := PolyBound.le_eval_add (pB₂_pre.add (pW.mul (PolyBound.const (5 * coreC))))
              (PolyBound.const (5 * coreC + 5)) n
            have hAdd := PolyBound.le_eval_add (pW.mul pB₂_in) (PolyBound.const (coreC + 5)) n
            rw [PolyBound.eval_const] at hi2; rw [PolyBound.eval_mul, PolyBound.eval_const] at hAdd
            have hc := coreC_ge
            have hmW : w_max * (coreC + 4 * coreC) ≤ w_max * pB₂_in.eval n :=
              Nat.mul_le_mul_left w_max (by dsimp only [pB₂_in]; omega)
            rw [hmw]; dsimp only [pB₂, pB₂_in, w_max] at hmW hAdd ⊢; omega)
            (EF0.vecEqFormula_of_padEq (B := coreC) (fun r _ =>
              EF0.retype _ (EF0.iffRefl hyps' (vecPadF (argVecF inF_mc j) r)) (by
                have hS' : HasGates hyps' (pv1FuncCircuit (.proj j) n).gates inF_mc inNegS gS := hS
                simp only [termOutF, substOne, PV1Term.toFunc, Fin.cases_succ]
                rw [proj_pad_eq j n hS' r, hPhi_slotSucc j r]))))
  let dPhi2 : EF0 hyps' (qfOutF n (φ.subst (substOne t₂)) inF_mc _ _) (pΦ.eval n) := by
    let d1 := EF0.iffMP dSub1 dPhi1Raw; let d2 := EF0.iffMPR dSub2 d1
    refine EF0.le (by
      have hm : max n w_max = w_max := Nat.max_eq_right hnw
      have h1 := PolyBound.le_eval_add ((pSub1.1.comp pW).mul pB₁) (pSub1.2.comp pW) n
      have h2 := PolyBound.le_eval_add ((pSub2.1.comp pW).mul pB₂) (pSub2.2.comp pW) n
      have h3 := PolyBound.le_eval_add (((pSub2.1.comp pW).mul pB₂).add (pSub2.2.comp pW))
        (PolyBound.const (120 * coreC + 50)) n
      have h4 := PolyBound.le_eval_add (((pSub1.1.comp pW).mul pB₁).add (pSub1.2.comp pW))
        ((((pSub2.1.comp pW).mul pB₂).add (pSub2.2.comp pW)).add (PolyBound.const (120 * coreC + 50))) n
      have hc1 := Nat.mul_le_mul_right (pB₁.eval n) (pSub1.1.le_eval_comp pW n)
      have hc2 := Nat.mul_le_mul_right (pB₂.eval n) (pSub2.1.le_eval_comp pW n)
      have hd1 := pSub1.2.le_eval_comp pW n; have hd2 := pSub2.2.le_eval_comp pW n
      rw [PolyBound.eval_mul] at h1 h2; rw [PolyBound.eval_const] at h3
      rw [hm]
      dsimp only [pΦ, pSub1, pSub2, w_max] at h1 h2 h3 h4 hc1 hc2 hd1 hd2 ⊢
      have hc := coreC_ge; omega) d2
  let dDisj := EF0.iffMPR hΔ_disj.2.2.2.2 (EF0.orIntroL _ dPhi2)
  let dOutAll : EF0 hyps_all (outVecF mc inF_mc _ _ ⟨0, Nat.one_pos⟩) (pOut.eval n) := by
    let dW := EF0.iffMPR sp.2.2.2.2 (EF0.deduct dDisj)
    refine EF0.le (by
      have h1 := PolyBound.le_eval_add pΦ (PolyBound.const (10 * coreC + 20)) n
      have h2 := PolyBound.le_eval_add ((PolyBound.const 5).mul pBody) (PolyBound.const (51 * coreC + 2)) n
      rw [PolyBound.eval_const] at h1; rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h2
      dsimp only [pOut, pBody] at h2 ⊢; have hc := coreC_ge; omega) dW
  have hgoal : outVecF mc inF_mc
      (fun v => (FregeFormula.var (Fin.castAdd gs.length ⟨v.val, by omega⟩)).neg)
      (fun idx => if h : idx < mc.gates.length then .var (Fin.castAdd gs.length ⟨ctx * n + idx, by omega⟩)
        else .falsum) ⟨0, Nat.one_pos⟩ = liftFormula gs.length (seqOutFormula n Γ' Δ') := by
    dsimp only [outVecF, seqOutFormula]; rw [liftFormula_wireToFrege]; rfl
  let dElim := efDeriv_elimExtHyps sPhi.builder.wf (efRetype _ _ dOutAll.deriv hgoal)
  refine ⟨⟨dElim, ?_⟩⟩
  have hgs_len : gs.length = (ctx * n + (pv1FuncCircuit t₁.toFunc n).gates.length) +
      ((ctx + 1) * w_max + (qfCircuit w_max φ).gates.length) := by
    have h1 := sT1.len_eq; have h2 := sPhi.len_eq; have h0 : b0.gates.length = 0 := rfl
    change sPhi.builder.gates.length = _; rw [h2, h1, h0, Nat.zero_add, Nat.add_assoc]
  have hcn : ctx * n ≤ pIn.eval n := by
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
    exact Nat.mul_le_mul (Nat.le_add_right ctx 1) (Nat.le_add_right n 1)
  have hcw : (ctx + 1) * w_max ≤ pInPhi.eval n := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.mul_le_mul (Nat.le_add_right (ctx + 1) 1) (le_refl w_max)
  have ht1 := (pv1FuncCircuit_spec t₁.toFunc n).2.1
  have hphi := Nat.le_trans (qfCircuit_spec w_max φ).2.1 ((qfSizePoly φ).le_eval_comp pW n)
  have hgs_le : gs.length ≤ pGs.eval n := by
    have hb1 := Nat.le_trans (Nat.add_le_add hcn ht1) (PolyBound.le_eval_add _ _ n)
    have hb2 := Nat.le_trans (Nat.add_le_add hb1 hcw) (PolyBound.le_eval_add _ _ n)
    have hb3 := Nat.le_trans (Nat.add_le_add hb2 hphi) (PolyBound.le_eval_add _ _ n)
    rw [hgs_len]; dsimp only [pGs] at hb3 ⊢; omega
  have hel : dElim.size ≤ gs.length * c_elim + dOutAll.deriv.size + 6 :=
    hElim sPhi.builder.wf (efRetype _ _ dOutAll.deriv hgoal)
  have hdOut := dOutAll.size_le
  have hm := Nat.mul_le_mul hgs_le (Nat.le_add_right c_elim 1)
  have h5 := PolyBound.le_eval_add (pGs.mul (PolyBound.const c_elim)) pOut n
  have h6 := PolyBound.le_eval_add ((pGs.mul (PolyBound.const c_elim)).add pOut) (PolyBound.const 6) n
  rw [PolyBound.eval_mul, PolyBound.eval_const] at h5; rw [PolyBound.eval_const] at h6
  dsimp only [EFDeriv.size] at hel hdOut ⊢; dsimp only [pTot]; omega

private def pindInWire {M₀ ctx n W n' : ℕ} (b : CircuitBuilder M₀)
    (inW : Fin (ctx * n) → SemWire b) (tOuts : Fin W → SemWire b) (k : ℕ) (hk : k ≤ W) (_hn : n ≤ n') (_hn'0 : 0 < n')
    (idx : Fin ((ctx + 1) * n')) : SemWire b :=
  let q := idx.val / n'
  let r := idx.val % n'
  if hq : q = 0 then
    if hr : r < k then tOuts ⟨W - k + r, by omega⟩
    else SemWire.const b false
  else
    if hr : r < n then
      inW ⟨(q - 1) * n + r, by
        have hqlt : q < ctx + 1 := Nat.div_lt_of_lt_mul (Nat.mul_comm (ctx + 1) n' ▸ idx.isLt)
        have hqpos : 0 < q := Nat.pos_of_ne_zero hq
        have h1 : q - 1 + 1 ≤ ctx := by omega
        have hmul : (q - 1) * n + n ≤ ctx * n := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n h1
        omega⟩
    else SemWire.const b false

private theorem vecPadF_eq_of_eq_pad {M w₁ w₂ : ℕ}
    (u : Fin w₁ → FregeFormula M) (v : Fin w₂ → FregeFormula M)
    (h : ∀ j : Fin w₁, u j = vecPadF v j.val) (hw : w₂ ≤ w₁) (r : ℕ) :
    vecPadF u r = vecPadF v r := by
  by_cases hr : r < w₁
  · dsimp only [vecPadF]; rw [dite_eq_left hr]; exact h ⟨r, hr⟩
  · rw [vecPadF_eq_falsum u (Nat.le_of_not_lt hr), vecPadF_eq_falsum v (by omega)]

private theorem zeroTerm_padBot {ctx M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
    {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (h : HasGates hyps (pv1FuncCircuit (zeroTerm (b := false) (ctx := ctx)).toFunc n).gates inF inNeg g) (r : ℕ) :
    vecPadF (termOutF (zeroTerm (b := false) (ctx := ctx)) n inF inNeg g) r = FregeFormula.falsum := by
  let wMid := (maxPolyFin fun i : Fin 0 => lenPoly (Fin.elim0 i : PV1Term false ctx).toFunc).eval n
  let sp := pv1FuncCircuit_hasGates (.comp (.zero 0) (fun i => (Fin.elim0 i : PV1Term false ctx).toFunc)) n h
  let hz := (pv1FuncCircuit_hasGates (.zero 0) wMid sp.2.2.1).down
  by_cases hr : r < (lenPoly (zeroTerm (b := false) (ctx := ctx)).toFunc).eval n
  · dsimp only [vecPadF, termOutF]
    rw [dite_eq_left hr]
    change outVecF (pv1FuncCircuit
      (.comp (.zero 0) (fun i => (Fin.elim0 i : PV1Term false ctx).toFunc)) n)
      inF inNeg g ⟨r, hr⟩ = FregeFormula.falsum
    rw [sp.2.2.2 ⟨r, hr⟩]
    by_cases hr2 : r < (lenPoly (.zero 0 : PV1Func false 0)).eval wMid
    · dsimp only [vecPadF]; rw [dite_eq_left hr2]; exact hz ⟨r, hr2⟩
    · exact vecPadF_eq_falsum _ (Nat.le_of_not_lt hr2)
  · exact vecPadF_eq_falsum _ (Nat.le_of_not_lt hr)

private theorem halfVar0_pad {ctx M : ℕ} (n : ℕ) {hyps : List (FregeFormula M)}
    {inF inNeg : Fin ((ctx + 1) * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (h : HasGates hyps (pv1FuncCircuit (halfTerm (.var ⟨0, Nat.succ_pos ctx⟩ : PV1Term false (ctx + 1))).toFunc n).gates
      inF inNeg g) (r : ℕ) :
    vecPadF (termOutF (halfTerm (.var ⟨0, Nat.succ_pos ctx⟩ : PV1Term false (ctx + 1))) n inF inNeg g) r =
      vecPadF (argVecF inF ⟨0, Nat.succ_pos ctx⟩) (r + 1) := by
  let v0 : PV1Term false (ctx + 1) := .var ⟨0, Nat.succ_pos ctx⟩
  let sp := pv1FuncCircuit_hasGates (.comp .half (fun _ : Fin 1 => v0.toFunc)) n h
  let wMid := (maxPolyFin fun _ : Fin 1 => lenPoly v0.toFunc).eval n
  let hh := (pv1FuncCircuit_hasGates .half wMid sp.2.2.1).down
  let hp := (pv1FuncCircuit_hasGates (.proj ⟨0, Nat.succ_pos ctx⟩) n (sp.2.1 ⟨0, Nat.one_pos⟩)).down
  have hwt : (lenPoly v0.toFunc).eval n ≤ wMid :=
    le_eval_maxPolyFin (fun _ : Fin 1 => lenPoly v0.toFunc) ⟨0, Nat.one_pos⟩ n
  have hHalfLen : (lenPoly (.half : PV1Func false 1)).eval wMid = wMid + 1 := by
    simp only [lenPoly, PolyBound.eval_id]
  have hOut : (lenPoly (.half : PV1Func false 1)).eval wMid ≤ (lenPoly (halfTerm v0).toFunc).eval n :=
    (lenPoly (.half : PV1Func false 1)).le_eval_comp _ n
  have hr_eq : ∀ j : ℕ, vecPadF (outVecF (pv1FuncCircuit .half wMid)
        (packVecsF fun (i : Fin 1) (k : Fin wMid) => vecPadF (outVecF (pv1FuncCircuit v0.toFunc n) inF
            (fun v => g (sp.1.offH i + v.val))
            (fun idx => g (sp.1.offH i + (ctx + 1) * n + idx))) k.val)
        (fun v => g (sp.1.offG + v.val)) (fun idx => g (sp.1.offG + 1 * wMid + idx))) j =
      vecPadF (termOutF v0 n inF (fun v => g (sp.1.offH ⟨0, Nat.one_pos⟩ + v.val))
        (fun idx => g (sp.1.offH ⟨0, Nat.one_pos⟩ + (ctx + 1) * n + idx))) (j + 1) := by
    intro j
    by_cases hj : j < (lenPoly (.half : PV1Func false 1)).eval wMid
    · rw [vecPadF, dite_eq_left hj, hh ⟨j, hj⟩]
      by_cases hj1 : j + 1 < wMid
      · rw [vecPadF, dite_eq_left hj1]; erw [argVecF_packVecsF]; rfl
      · rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hj1), vecPadF_eq_falsum _ (by omega)]
    · rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hj), vecPadF_eq_falsum _ (by omega)]
  have hOuter := vecPadF_eq_of_eq_pad (termOutF (halfTerm v0) n inF inNeg g) _ sp.2.2.2 hOut r
  have hv0 : (lenPoly (.proj ⟨0, Nat.succ_pos ctx⟩ : PV1Func false (ctx + 1))).eval n = n + 1 := by
    simp only [lenPoly, PolyBound.eval_id]
  have hInner := vecPadF_eq_of_eq_pad _ (argVecF inF ⟨0, Nat.succ_pos ctx⟩) hp
    (by rw [hv0]; omega) (r + 1)
  exact (hOuter.trans (hr_eq r)).trans hInner

private theorem eval_le_foldl_max_left (xs : List PolyBound) (acc : PolyBound) (n : ℕ) :
    acc.eval n ≤ (xs.foldl PolyBound.max acc).eval n := by
  induction xs generalizing acc with
  | nil => exact le_refl _
  | cons y ys ih =>
      dsimp only [List.foldl]; exact Nat.le_trans (PolyBound.le_eval_max_left acc y n) (ih _ )

private theorem mem_le_foldl_max {p : PolyBound} {xs : List PolyBound} (hp : p ∈ xs) (acc : PolyBound) (n : ℕ) :
    p.eval n ≤ (xs.foldl PolyBound.max acc).eval n := by
  induction xs generalizing acc with
  | nil => cases hp
  | cons y ys ih =>
      rcases List.mem_cons.mp hp with rfl | hp'
      · dsimp only [List.foldl]
        exact Nat.le_trans (PolyBound.le_eval_max_right acc p n) (eval_le_foldl_max_left ys (acc.max p) n)
      · exact ih hp' (acc.max y)

private theorem pindInWire_lift_wire {M₀ ctx n W n' : ℕ} {b₁ b₂ : CircuitBuilder M₀}
    (pref : ∃ suf, b₂.gates = b₁.gates ++ suf) (inW : Fin (ctx * n) → SemWire b₁) (tOuts : Fin W → SemWire b₁)
    (k : ℕ) (hk : k ≤ W) (hn : n ≤ n') (hn'0 : 0 < n') (idx : Fin ((ctx + 1) * n')) :
    (pindInWire b₂ (fun v => (inW v).lift pref) (fun j => (tOuts j).lift pref)
      k hk hn hn'0 idx).wire =
    (pindInWire b₁ inW tOuts k hk hn hn'0 idx).wire := by
  dsimp only [pindInWire]
  split_ifs <;> rfl

private structure PindAcc {M₀ ctx n W n' : ℕ} (b0 : CircuitBuilder M₀)
    (inW0 : Fin (ctx * n) → SemWire b0) (tOuts0 : Fin W → SemWire b0)
    (mcStep : MultiCircuit ((ctx + 1) * n') 1) (hn : n ≤ n') (hn'0 : 0 < n') (m : ℕ) (hm : m ≤ W) where
  builder : CircuitBuilder M₀
  pref : ∃ suf, builder.gates = b0.gates ++ suf
  len_le : builder.gates.length ≤ b0.gates.length + m * ((ctx + 1) * n' + mcStep.gates.length)
  stepHas : ∀ k : ℕ, (hk : k < m) → ∀ {M : ℕ} {hyps : List (FregeFormula M)}
    {inF inNeg : Fin M₀ → FregeFormula M} {g : ℕ → FregeFormula M},
    HasGates hyps builder.gates inF inNeg g →
    Σ' (inNegS : Fin ((ctx + 1) * n') → FregeFormula M) (gS : ℕ → FregeFormula M), HasGates hyps mcStep.gates
        (fun idx => wireFormula inF inNeg g
          (pindInWire b0 inW0 tOuts0 (k + 1) (by omega) hn hn'0 idx).wire) inNegS gS

private def mkPindSteps {M₀ ctx n W n' : ℕ} (b0 : CircuitBuilder M₀)
    (inW0 : Fin (ctx * n) → SemWire b0) (tOuts0 : Fin W → SemWire b0)
    (mcStep : MultiCircuit ((ctx + 1) * n') 1) (hStepWF : mcStep.WellFormed) (hn : n ≤ n') (hn'0 : 0 < n') (m : ℕ) :
    (hm : m ≤ W) → PindAcc b0 inW0 tOuts0 mcStep hn hn'0 m hm :=
  Nat.recOn m
    (fun _ =>
      { builder := b0
        pref := ⟨[], by rw [List.append_nil]⟩
        len_le := by omega
        stepHas := fun _ hk => False.elim (Nat.not_lt_zero _ hk) })
    (fun m rec hm => let prev := rec (Nat.le_of_lt hm)
      let inWm := pindInWire prev.builder (fun v => (inW0 v).lift prev.pref)
        (fun j => (tOuts0 j).lift prev.pref) (m + 1) hm hn hn'0
      let s := mkSub prev.builder inWm mcStep hStepWF
      { builder := s.builder
        pref := pref_trans prev.pref s.pref
        len_le := by
          have h1 := s.len_eq; have h2 := prev.len_le
          have hmul := Nat.succ_mul m ((ctx + 1) * n' + mcStep.gates.length); omega
        stepHas := fun k hk {M hyps inF inNeg g} hG => by
          by_cases hlt : k < m
          · exact prev.stepHas k hlt (hG.ofPrefix s.pref)
          · have heq : k = m := by omega
            subst heq
            have hs := hG.ofMkSub hStepWF
            have hfn : (fun idx => wireFormula inF inNeg g
                (pindInWire b0 inW0 tOuts0 (k + 1) (by omega) hn hn'0 idx).wire) =
                (fun idx => wireFormula inF inNeg g (inWm idx).wire) := by
              funext idx
              exact congrArg (wireFormula inF inNeg g)
                (pindInWire_lift_wire prev.pref inW0 tOuts0 (k + 1) hm hn hn'0 idx).symm
            exact ⟨_, _, hfn.symm ▸ hs.1⟩ })

attribute [irreducible] mkPindSteps

private def schPindChain : EF0 ([] : List (FregeFormula 5))
      (((FregeFormula.var 0).imp (FregeFormula.var 1)).imp
        (((FregeFormula.var 1).imp (FregeFormula.var 2)).imp
          (((FregeFormula.var 2).imp (fregeOr (FregeFormula.var 3) (FregeFormula.var 4))).imp
            ((fregeOr (FregeFormula.var 0) (FregeFormula.var 4)).imp
              (fregeOr (FregeFormula.var 3) (FregeFormula.var 4))))))
      (40 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [fregeOr, FregeFormula.neg, FregeFormula.eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> rfl)).le
    (by dsimp only [ttBound, ttElimBound, formulaSize, fregeOr, FregeFormula.neg, coreC]; omega)

attribute [irreducible] schPindChain

private def pRenElem {ctx : ℕ} (pN' : PolyBound) (γ : PV1QFFormula false ctx) : PolyBound :=
  (((qfSubstPoly (fun i => .var (Fin.succ i)) γ).1.comp pN').mul
    (((pN'.add (PolyBound.const 1)).mul ((pN'.mul (PolyBound.const (10 * coreC))).add
      (PolyBound.const (6 * coreC + 5)))).add (PolyBound.const coreC))).add
    ((qfSubstPoly (fun i => .var (Fin.succ i)) γ).2.comp pN')

private def pRenList {ctx : ℕ} (pN' : PolyBound) (L : List (PV1QFFormula false ctx)) : PolyBound :=
  (L.map (pRenElem pN')).foldl PolyBound.max (PolyBound.const 1)

private theorem ren_bound_le {ctx : ℕ} {pN' : PolyBound} {n n' : ℕ} (hnw : n ≤ n') (hn' : n' = pN'.eval n)
    {L : List (PV1QFFormula false ctx)} {γ : PV1QFFormula false ctx} (hγ : γ ∈ L) :
    (qfSubstPoly (fun i => .var (Fin.succ i)) γ).1.eval (max n' n) *
        ((max n' n + 1) * ((max n' n * (5 * coreC) + coreC) + max n' n * (5 * coreC) + 5 * coreC + 5) + coreC) +
        (qfSubstPoly (fun i => .var (Fin.succ i)) γ).2.eval (max n' n) ≤
      (pRenList pN' L).eval n := by
  rw [Nat.max_eq_left hnw]
  subst hn'
  let pMid := (pN'.mul (PolyBound.const (10 * coreC))).add (PolyBound.const (6 * coreC + 5))
  have hmemP : pRenElem pN' γ ∈ L.map (pRenElem pN') := List.mem_map.mpr ⟨γ, hγ, rfl⟩
  have hle := mem_le_foldl_max hmemP (PolyBound.const 1) n
  have ha1 := PolyBound.le_eval_add (pN'.mul (PolyBound.const (10 * coreC))) (PolyBound.const (6 * coreC + 5)) n
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at ha1
  have hm1 : pN'.eval n * (10 * coreC) ≤ pN'.eval n * (10 * coreC + 1) := Nat.mul_le_mul_left _ (Nat.le_add_right _ 1)
  have h2i : 2 * (pN'.eval n * (5 * coreC)) = pN'.eval n * (10 * coreC) := by
    rw [Nat.mul_left_comm, show 2 * (5 * coreC) = 10 * coreC by omega]
  have ha2 := Nat.mul_le_mul
    (show pN'.eval n + 1 ≤ (pN'.add (PolyBound.const 1)).eval n by
      have h := PolyBound.le_eval_add pN' (PolyBound.const 1) n; rw [PolyBound.eval_const] at h; omega)
    (show (pN'.eval n * (5 * coreC) + coreC) + pN'.eval n * (5 * coreC) + 5 * coreC + 5 ≤ pMid.eval n by
      dsimp only [pMid]; omega)
  rw [← PolyBound.eval_mul ((pN'.add (PolyBound.const 1))) pMid n] at ha2
  have hc_le : coreC ≤ (PolyBound.const coreC).eval n := by rw [PolyBound.eval_const]; exact Nat.le_add_right _ 1
  have ha3 := Nat.le_trans (Nat.add_le_add ha2 hc_le)
    (PolyBound.le_eval_add ((pN'.add (PolyBound.const 1)).mul pMid) (PolyBound.const coreC) n)
  have ha4 := Nat.mul_le_mul_left ((qfSubstPoly (fun i => .var (Fin.succ i)) γ).1.eval (pN'.eval n)) ha3
  have ha5 := PolyBound.le_eval_add
    (((qfSubstPoly (fun i => .var (Fin.succ i)) γ).1.comp pN').mul
      (((pN'.add (PolyBound.const 1)).mul pMid).add (PolyBound.const coreC)))
    ((qfSubstPoly (fun i => .var (Fin.succ i)) γ).2.comp pN') n
  have hcomp1 := Nat.mul_le_mul_right
    ((((pN'.add (PolyBound.const 1)).mul pMid).add (PolyBound.const coreC)).eval n)
    ((qfSubstPoly (fun i => .var (Fin.succ i)) γ).1.le_eval_comp pN' n)
  have hcomp2 := (qfSubstPoly (fun i => .var (Fin.succ i)) γ).2.le_eval_comp pN' n
  rw [PolyBound.eval_mul] at ha5
  dsimp only [pRenList, pRenElem, pMid] at hle ha3 ha4 ha5 hcomp1 ⊢; omega

private abbrev pindGammaS {ctx : ℕ} (φ : PV1QFFormula false (ctx + 1))
    (Γ : List (PV1QFFormula false ctx)) : List (PV1QFFormula false (ctx + 1)) :=
  φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)

private abbrev pindDeltaS {ctx : ℕ} (φ : PV1QFFormula false (ctx + 1))
    (Δ : List (PV1QFFormula false ctx)) : List (PV1QFFormula false (ctx + 1)) :=
  φ :: Δ.map (·.rename Fin.succ)

private def pindHalfLen (ctx : ℕ) : PolyBound :=
  lenPoly (halfTerm (.var ⟨0, Nat.succ_pos ctx⟩ : PV1Term false (ctx + 1))).toFunc

private def pindHalfB (ctx : ℕ) (pN' : PolyBound) : PolyBound :=
  ((((pindHalfLen ctx).max PolyBound.id).comp pN').mul (PolyBound.const (5 * coreC))).add (PolyBound.const (coreC + 5))

private def pindSubstHalf {ctx : ℕ} (φ : PV1QFFormula false (ctx + 1)) (pN' : PolyBound) : PolyBound :=
  (((qfSubstPoly (substZeroInPlace (halfTerm (.var 0))) φ).1.comp pN').mul (pindHalfB ctx pN')).add
    ((qfSubstPoly (substZeroInPlace (halfTerm (.var 0))) φ).2.comp pN')

private def pindAStep {ctx : ℕ} (Γ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (pN' : PolyBound) : PolyBound :=
  (PolyBound.const 5).mul (((PolyBound.const (pindGammaS φ Γ).length).mul
    ((((PolyBound.const Γ.length).mul (PolyBound.const (20 * coreC + 25))).add
      ((pRenList pN' Γ).add (pindSubstHalf φ pN'))).add (PolyBound.const (50 * coreC + 50)))).add
    ((efQFCongrPoly (conjQF Γ)).add (PolyBound.const (50 * coreC + 50))))

private def pindBStep {ctx : ℕ} (Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (pN' : PolyBound) : PolyBound :=
  (PolyBound.const 25).mul (((PolyBound.const (pindDeltaS φ Δ).length).mul
    ((((PolyBound.const Δ.length).mul (PolyBound.const (20 * coreC + 25))).add
      (pRenList pN' Δ)).add (PolyBound.const (50 * coreC + 50)))).add
    ((((PolyBound.const 10).mul ((efQFCongrPoly φ).comp pN')).add (efQFCongrPoly (disjQF Δ))).add
      (PolyBound.const (50 * coreC + 100))))

private def pindEmbStep {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (pN' P_step : PolyBound) : PolyBound :=
  ((((qfSizePoly (seqQFFormula (pindGammaS φ Γ) (pindDeltaS φ Δ))).comp pN').mul
    (PolyBound.const (35 * coreC + 20))).add (P_step.comp pN')).add (PolyBound.const (20 * coreC + 25))

private def pindStepOne {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (pN' P_step : PolyBound) : PolyBound :=
  (((pindEmbStep Γ Δ φ pN' P_step).add (PolyBound.const (60 * coreC + 5))).add
    ((pindAStep Γ φ pN').add (pindBStep Δ φ pN'))).add (PolyBound.const (100 * coreC + 50))

private theorem pindStepDeriv {ctx n M : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (pN' P_step : PolyBound) (hnw : n ≤ pN'.eval n)
    {hyps_Γ : List (FregeFormula M)} {inF_mc : Fin (ctx * n) → FregeFormula M}
    {inNegG inNegΔ : Fin (ctx * n) → FregeFormula M} {gG gΔ : ℕ → FregeFormula M}
    (hG : HasGates hyps_Γ (qfCircuit n (conjQF Γ)).gates inF_mc inNegG gG)
    (hGmem : qfOutF n (conjQF Γ) inF_mc inNegG gG ∈ hyps_Γ)
    (hΔ : HasGates hyps_Γ (qfCircuit n (disjQF Δ)).gates inF_mc inNegΔ gΔ)
    {inF_m inF_m1 : Fin ((ctx + 1) * pN'.eval n) → FregeFormula M}
    {inNegM inNegM1 inNegS : Fin ((ctx + 1) * pN'.eval n) → FregeFormula M} {gM gM1 gS : ℕ → FregeFormula M}
    (hPhiM : HasGates hyps_Γ (qfCircuit (pN'.eval n) φ).gates inF_m inNegM gM)
    (hPhiM1 : HasGates hyps_Γ (qfCircuit (pN'.eval n) φ).gates inF_m1 inNegM1 gM1)
    (hstepΓ : HasGates hyps_Γ (seqCircuit (pN'.eval n) (pindGammaS φ Γ) (pindDeltaS φ Δ)).gates inF_m1 inNegS gS)
    (hHalf : ∀ r, vecPadF (argVecF inF_m1 ⟨0, Nat.succ_pos ctx⟩) (r + 1) =
      vecPadF (argVecF inF_m ⟨0, Nat.succ_pos ctx⟩) r)
    (hSlotM : ∀ (j : Fin ctx) (r : ℕ), vecPadF (argVecF inF_m j.succ) r = vecPadF (argVecF inF_mc j) r)
    (hSlotM1 : ∀ (j : Fin ctx) (r : ℕ), vecPadF (argVecF inF_m1 j.succ) r = vecPadF (argVecF inF_mc j) r)
    (dStep_raw : EFDeriv (gateEquivHyps (seqCircuit (pN'.eval n) (pindGammaS φ Γ) (pindDeltaS φ Δ)).gates)
      (seqOutFormula (pN'.eval n) (pindGammaS φ Γ) (pindDeltaS φ Δ)))
    (hdStep_raw : dStep_raw.size ≤ P_step.eval (pN'.eval n))
    (prev : EFDeriv hyps_Γ (fregeOr (qfOutF (pN'.eval n) φ inF_m inNegM gM) (qfOutF n (disjQF Δ) inF_mc inNegΔ gΔ))) :
    Nonempty (Σ' d : EFDeriv hyps_Γ (fregeOr (qfOutF (pN'.eval n) φ inF_m1 inNegM1 gM1)
        (qfOutF n (disjQF Δ) inF_mc inNegΔ gΔ)),
      d.size ≤ prev.size + (pindStepOne Γ Δ φ pN' P_step).eval n) := by
  let n' := pN'.eval n; let Γ_s := pindGammaS φ Γ; let Δ_s := pindDeltaS φ Δ
  let mcS := seqCircuit n' Γ_s Δ_s
  let disjΔ := qfOutF n (disjQF Δ) inF_mc inNegΔ gΔ; let phiM1 := qfOutF n' φ inF_m1 inNegM1 gM1
  let pRenG := pRenList pN' Γ; let pRenD := pRenList pN' Δ
  let pHalfB := pindHalfB ctx pN'; let pSubstHalf := pindSubstHalf φ pN'
  let pA_step := pindAStep Γ φ pN'; let pB_step := pindBStep Δ φ pN'
  let pEmbStep := pindEmbStep Γ Δ φ pN' P_step; let pStepOne := pindStepOne Γ Δ φ pN' P_step
  obtain ⟨dStep_emb, hdStep_emb⟩ := efDeriv_embedByHasGates mcS (seqCircuit_spec n' Γ_s Δ_s).1 hstepΓ dStep_raw
  let spS := qfCircuit_hasGates n' (seqQFFormula Γ_s Δ_s) hstepΓ
  obtain ⟨dStep_imp, h0⟩ := efDeriv_mp_bnd dStep_emb (EF0.iffToImp spS.2.2.2.2).deriv
  let spGS := qfCircuit_hasGates n' (.conj (φ.subst (substZeroInPlace (halfTerm (.var 0))))
    (conjQF (Γ.map (fun γ : PV1QFFormula false ctx => γ.rename Fin.succ)))) (hasGates_conjQF_cons n' _ _ spS.2.2.1)
  have dHalfSub := ef_qf_subst (substZeroInPlace (halfTerm (.var 0))) φ n' n'
    spGS.2.2.1 hPhiM (B_in := pHalfB.eval n) (fun i {inNegS' gS'} hS => by
      cases i using Fin.cases with
      | zero =>
          let hsp := halfVar0_pad n' hS
          have dPad := EF0.vecEqFormula_of_padEq (B := coreC)
            (u := termOutF (substZeroInPlace (halfTerm (.var (0 : Fin (ctx + 1))) : PV1Term false (ctx + 1)) 0)
              n' inF_m1 inNegS' gS')
            (v := argVecF inF_m 0) (fun r _ =>
              EF0.retype _ (EF0.iffRefl hyps_Γ (vecPadF (argVecF inF_m ⟨0, Nat.succ_pos ctx⟩) r)) (by
                have h0t :
                    (substZeroInPlace (halfTerm (.var (0 : Fin (ctx + 1))) : PV1Term false (ctx + 1)) 0) =
                    halfTerm (.var ⟨0, Nat.succ_pos ctx⟩ : PV1Term false (ctx + 1)) := rfl
                rw [h0t, hsp r, hHalf r]; rfl))
          exact dPad.le (by
            have h0fn :
                (substZeroInPlace (halfTerm (.var (0 : Fin (ctx + 1))) : PV1Term false (ctx + 1)) 0).toFunc =
                (halfTerm (.var ⟨0, Nat.succ_pos ctx⟩ : PV1Term false (ctx + 1))).toFunc := rfl
            have hle0 :
                (lenPoly (substZeroInPlace (halfTerm (.var (0 : Fin (ctx + 1))) :
                  PV1Term false (ctx + 1)) 0).toFunc).eval n' ≤
                (((pindHalfLen ctx).max PolyBound.id).comp pN').eval n := by
              rw [h0fn]
              exact Nat.le_trans (PolyBound.le_eval_max_left (pindHalfLen ctx) PolyBound.id n')
                (((pindHalfLen ctx).max PolyBound.id).le_eval_comp pN' n)
            have hid : n' + 1 ≤ ((pindHalfLen ctx).max PolyBound.id).eval n' :=
              (PolyBound.eval_id n') ▸ PolyBound.le_eval_max_right (pindHalfLen ctx) PolyBound.id n'
            have hle1 : n' + 1 ≤ (((pindHalfLen ctx).max PolyBound.id).comp pN').eval n :=
              Nat.le_trans hid (((pindHalfLen ctx).max PolyBound.id).le_eval_comp pN' n)
            have hlen' : n' ≤ (((pindHalfLen ctx).max PolyBound.id).comp pN').eval n :=
              Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self n')) hle1
            have hmW : max ((lenPoly (substZeroInPlace (halfTerm (.var (0 : Fin (ctx + 1))) :
                  PV1Term false (ctx + 1)) 0).toFunc).eval n') n' * (coreC + 4 * coreC) ≤
                (((pindHalfLen ctx).max PolyBound.id).comp pN').eval n * (5 * coreC + 1) :=
              Nat.mul_le_mul (Nat.max_le.2 ⟨hle0, hlen'⟩) (by omega)
            have ha := PolyBound.le_eval_add
              ((((pindHalfLen ctx).max PolyBound.id).comp pN').mul (PolyBound.const (5 * coreC)))
              (PolyBound.const (coreC + 5)) n
            rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at ha
            have hc := coreC_ge; dsimp only [pHalfB, pindHalfB, n'] at hmW ha ⊢; omega)
      | succ j =>
          have dPad := EF0.vecEqFormula_of_padEq (B := coreC)
            (u := termOutF (substZeroInPlace (halfTerm (.var (0 : Fin (ctx + 1))) : PV1Term false (ctx + 1)) j.succ)
              n' inF_m1 inNegS' gS')
            (v := argVecF inF_m j.succ) (fun r _ =>
              EF0.retype _ (EF0.iffRefl hyps_Γ (vecPadF (argVecF inF_mc j) r)) (by
                have hS' : HasGates hyps_Γ (pv1FuncCircuit (.proj j.succ) n').gates inF_m1 inNegS' gS' := hS
                simp only [termOutF, substZeroInPlace, PV1Term.toFunc, Fin.cases_succ]
                rw [proj_pad_eq j.succ n' hS' r, hSlotM1 j r, hSlotM j r]))
          exact dPad.le (by
            have hlej : (lenPoly (substZeroInPlace (halfTerm (.var (0 : Fin (ctx + 1))) :
                PV1Term false (ctx + 1)) j.succ).toFunc).eval n' = n' + 1 := by
              simp only [substZeroInPlace, PV1Term.toFunc, Fin.cases_succ]; exact PolyBound.eval_id n'
            have hid : n' + 1 ≤ ((pindHalfLen ctx).max PolyBound.id).eval n' :=
              (PolyBound.eval_id n') ▸ PolyBound.le_eval_max_right (pindHalfLen ctx) PolyBound.id n'
            have hle1 : n' + 1 ≤ (((pindHalfLen ctx).max PolyBound.id).comp pN').eval n :=
              Nat.le_trans hid (((pindHalfLen ctx).max PolyBound.id).le_eval_comp pN' n)
            have hmW : max ((lenPoly (substZeroInPlace (halfTerm (.var (0 : Fin (ctx + 1))) :
                PV1Term false (ctx + 1)) j.succ).toFunc).eval n') n' * (coreC + 4 * coreC) ≤
                (((pindHalfLen ctx).max PolyBound.id).comp pN').eval n * (5 * coreC + 1) :=
              Nat.mul_le_mul (Nat.max_le.2 ⟨by rw [hlej]; exact hle1,
                Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self n')) hle1⟩) (by omega)
            have ha := PolyBound.le_eval_add
              ((((pindHalfLen ctx).max PolyBound.id).comp pN').mul (PolyBound.const (5 * coreC)))
              (PolyBound.const (coreC + 5)) n
            rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at ha
            have hc := coreC_ge; dsimp only [pHalfB, pindHalfB, n'] at hmW ha ⊢; omega))
  let hyps_m := qfOutF n' φ inF_m inNegM gM :: hyps_Γ
  let hSub_m : ∀ ψ ∈ hyps_Γ, ψ ∈ hyps_m := fun _ hψ => List.mem_cons_of_mem _ hψ
  obtain ⟨dG_ren⟩ := efConjQFIntro n' (Γ.map (·.rename Fin.succ)) (HasGates.weaken hSub_m spGS.2.2.2.1)
    (B := Γ.length * (20 * coreC + 25) + 10 + pRenG.eval n + coreC + 20) (fun {γ'} hmem {inNeg' g'} hγ' => by
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨inNegE, gE, hGE, dE⟩ := efConjQFExtract n Γ (HasGates.weaken hSub_m hG) hγ
      have dren := ef_qf_rename Fin.succ γ n' n hγ' hGE (B_in := max n' n * (5 * coreC) + coreC)
        (fun j => (EF0.vecEqFormula_of_padEq (B := coreC) (u := argVecF inF_m1 j.succ) (v := argVecF inF_mc j)
          (fun r _ => EF0.retype _ (EF0.iffRefl hyps_m (vecPadF (argVecF inF_mc j) r)) (by rw [hSlotM1 j r]))).le
          (by rw [show coreC + 4 * coreC = 5 * coreC by omega]))
      have hbound := ren_bound_le hnw rfl hγ
      have dγ := EF0.mp (EF0.hyp hyps_m _ (List.mem_cons_of_mem _ hGmem)) dE
      exact ⟨(EF0.iffMPR dren dγ).le (by dsimp only [pRenG, n']; omega)⟩)
  have dHead_m := EF0.iffMPR (EF0.weaken hSub_m dHalfSub) (EF0.hyp hyps_m _ List.mem_cons_self)
  have dConjS_m := EF0.iffMPR (EF0.weaken hSub_m spGS.2.2.2.2) (EF0.andIntro dHead_m dG_ren)
  have dA := EF0.deduct dConjS_m
  let spDS := qfCircuit_hasGates n' (.disj φ (disjQF (Δ.map (fun δ : PV1QFFormula false ctx => δ.rename Fin.succ))))
    (hasGates_disjQF_cons n' _ _ spS.2.2.2.1)
  obtain ⟨dΔ_ren_imp⟩ := efDisjQFElimImp n' (Δ.map (·.rename Fin.succ)) spDS.2.2.2.1 disjΔ
    (B := Δ.length * (20 * coreC + 25) + pRenD.eval n + 10 * coreC + 20) (fun {δ'} hmem {inNeg' g'} hδ' => by
      obtain ⟨δ, hδ, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨inNegI, gI, hGI, dI⟩ := efDisjQFIntro n Δ hΔ hδ
      have dren := ef_qf_rename Fin.succ δ n' n hδ' hGI (B_in := max n' n * (5 * coreC) + coreC)
        (fun j => (EF0.vecEqFormula_of_padEq (B := coreC) (u := argVecF inF_m1 j.succ) (v := argVecF inF_mc j)
          (fun r _ => EF0.retype _ (EF0.iffRefl hyps_Γ (vecPadF (argVecF inF_mc j) r)) (by rw [hSlotM1 j r]))).le
          (by rw [show coreC + 4 * coreC = 5 * coreC by omega]))
      have hbound := ren_bound_le hnw rfl hδ
      exact ⟨(EF0.impTrans (EF0.iffToImp dren) dI).le (by dsimp only [pRenD, n']; omega)⟩)
  let hyps_ds := qfOutF n' (disjQF Δ_s) inF_m1 (subNeg ((ctx + 1) * n') gS spS.2.1)
    (subG ((ctx + 1) * n') gS spS.2.1) :: hyps_Γ
  let hSub_ds : ∀ ψ ∈ hyps_Γ, ψ ∈ hyps_ds := fun _ hψ => List.mem_cons_of_mem _ hψ
  have dPhi_same := efQFSameInputs φ n' spDS.2.2.1 hPhiM1
  have dB_inner := EF0.orElim
    (EF0.iffMP (EF0.weaken hSub_ds spDS.2.2.2.2) (EF0.hyp hyps_ds _ List.mem_cons_self))
    (EF0.deduct (EF0.orIntroL disjΔ (EF0.iffMP
      (EF0.weaken (fun _ h => List.mem_cons_of_mem _ (hSub_ds _ h)) dPhi_same)
      (EF0.hyp _ _ List.mem_cons_self))))
    (EF0.deduct (EF0.orIntroR phiM1 (EF0.mp (EF0.hyp _ _ List.mem_cons_self)
      (EF0.weaken (fun _ h => List.mem_cons_of_mem _ (hSub_ds _ h)) dΔ_ren_imp))))
  have dB := EF0.deduct dB_inner
  let σ : Fin 5 → FregeFormula M := fun i => match i.val with
    | 0 => qfOutF n' φ inF_m inNegM gM
    | 1 => qfOutF n' (conjQF Γ_s) inF_m1 (subNeg ((ctx + 1) * n') gS spS.1) (subG ((ctx + 1) * n') gS spS.1)
    | 2 => qfOutF n' (disjQF Δ_s) inF_m1 (subNeg ((ctx + 1) * n') gS spS.2.1) (subG ((ctx + 1) * n') gS spS.2.1)
    | 3 => phiM1
    | _ => disjΔ
  have dSch := EF0.inst hyps_Γ _ schPindChain σ rfl
  obtain ⟨d1, hmp1⟩ := efDeriv_mp_bnd dA.deriv dSch.deriv
  obtain ⟨d2, hmp2⟩ := efDeriv_mp_bnd dStep_imp d1
  obtain ⟨dImp_m, hmp3⟩ := efDeriv_mp_bnd dB.deriv d2
  obtain ⟨dNext, hmp4⟩ := efDeriv_mp_bnd prev dImp_m
  refine ⟨⟨dNext, ?_⟩⟩
  have hstep_sz : dStep_imp.size ≤ pEmbStep.eval n + 60 * coreC + 2 := by
    have hgs : mcS.gates.length ≤ ((qfSizePoly (seqQFFormula Γ_s Δ_s)).comp pN').eval n :=
      Nat.le_trans (seqCircuit_spec n' _ _).2.1 ((qfSizePoly (seqQFFormula Γ_s Δ_s)).le_eval_comp pN' n)
    have h2 : dStep_emb.size ≤ pEmbStep.eval n := by
      have hm1 := Nat.mul_le_mul hgs (Nat.le_add_right (35 * coreC + 20) 1)
      have hcomp := P_step.le_eval_comp pN' n
      have ha1 := PolyBound.le_eval_add
        (((qfSizePoly (seqQFFormula Γ_s Δ_s)).comp pN').mul (PolyBound.const (35 * coreC + 20))) (P_step.comp pN') n
      have ha2 := PolyBound.le_eval_add
        ((((qfSizePoly (seqQFFormula Γ_s Δ_s)).comp pN').mul (PolyBound.const (35 * coreC + 20))).add (P_step.comp pN'))
        (PolyBound.const (20 * coreC + 25)) n
      rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1; rw [PolyBound.eval_const] at ha2
      dsimp only [EFDeriv.size] at hdStep_raw hdStep_emb ⊢
      dsimp only [pEmbStep, pindEmbStep, Γ_s, Δ_s, n'] at hgs hm1 ha1 ha2 hcomp ⊢; omega
    have h0' : dStep_imp.size ≤ dStep_emb.size + (51 * coreC + 1) + 1 :=
      Nat.le_trans h0 (Nat.add_le_add (Nat.add_le_add (le_refl _) (EF0.iffToImp spS.2.2.2.2).size_le) (le_refl 1))
    have hc := coreC_ge; omega
  have ha_le : dA.deriv.size ≤ pA_step.eval n := by
    have hda := dA.size_le; have hc := coreC_ge
    have hsub : (qfSubstPoly (substZeroInPlace (halfTerm (.var 0))) φ).1.eval (max n' n') * pHalfB.eval n +
        (qfSubstPoly (substZeroInPlace (halfTerm (.var 0))) φ).2.eval (max n' n') ≤ pSubstHalf.eval n := by
      rw [Nat.max_self]
      have ha := PolyBound.le_eval_add
        (((qfSubstPoly (substZeroInPlace (halfTerm (.var 0))) φ).1.comp pN').mul pHalfB)
        ((qfSubstPoly (substZeroInPlace (halfTerm (.var 0))) φ).2.comp pN') n
      have hc1 := Nat.mul_le_mul_right (pHalfB.eval n)
        ((qfSubstPoly (substZeroInPlace (halfTerm (.var 0))) φ).1.le_eval_comp pN' n)
      have hc2 := (qfSubstPoly (substZeroInPlace (halfTerm (.var 0))) φ).2.le_eval_comp pN' n
      rw [PolyBound.eval_mul] at ha; dsimp only [pSubstHalf, pindSubstHalf, pHalfB, n'] at hc1 ha ⊢; omega
    have hln : (Γ.map (·.rename Fin.succ)).length ≤ Γ_s.length := by
      simp only [Γ_s, List.length_cons, List.length_map]; omega
    have hmulΓ : Γ.length * (20 * coreC + 25) ≤ (Γ.length + 1) * (20 * coreC + 25 + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    have hlen1 := PolyBound.le_eval_add
      (PolyBound.const Γ.length |>.mul (PolyBound.const (20 * coreC + 25))) (pRenG.add pSubstHalf) n
    have hlen2 := PolyBound.le_eval_add pRenG pSubstHalf n
    have hlen3 := PolyBound.le_eval_add
      (((PolyBound.const Γ.length).mul (PolyBound.const (20 * coreC + 25))).add (pRenG.add pSubstHalf))
      (PolyBound.const (50 * coreC + 50)) n
    have hlen4 := PolyBound.le_eval_add
      ((PolyBound.const Γ_s.length).mul
        ((((PolyBound.const Γ.length).mul (PolyBound.const (20 * coreC + 25))).add
          (pRenG.add pSubstHalf)).add (PolyBound.const (50 * coreC + 50))))
      ((efQFCongrPoly (conjQF Γ)).add (PolyBound.const (50 * coreC + 50))) n
    have hlen5 := PolyBound.le_eval_add (efQFCongrPoly (conjQF Γ)) (PolyBound.const (50 * coreC + 50)) n
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at hlen1
    rw [PolyBound.eval_const] at hlen3 hlen5; rw [PolyBound.eval_mul, PolyBound.eval_const] at hlen4
    have hdcm := dConjS_m.size_le
    have hmul : (Γ.map (·.rename Fin.succ)).length *
          (Γ.length * (20 * coreC + 25) + 10 + pRenG.eval n + coreC + 20 + 10 * coreC + 10) ≤
        Γ_s.length * ((((PolyBound.const Γ.length).mul (PolyBound.const (20 * coreC + 25))).add
          (pRenG.add pSubstHalf)).add (PolyBound.const (50 * coreC + 50))).eval n :=
      Nat.mul_le_mul hln (by omega)
    rw [Nat.succ_mul] at hlen4
    have hm5 : dA.deriv.size ≤ (5 + 1) * ((PolyBound.const Γ_s.length).mul
          ((((PolyBound.const Γ.length).mul (PolyBound.const (20 * coreC + 25))).add
            (pRenG.add pSubstHalf)).add (PolyBound.const (50 * coreC + 50))) |>.add
          ((efQFCongrPoly (conjQF Γ)).add (PolyBound.const (50 * coreC + 50)))).eval n :=
      Nat.le_trans hda (Nat.mul_le_mul (Nat.le_succ 5) (Nat.le_trans (by omega) hlen4))
    dsimp only [pA_step, pindAStep, Γ_s] at hm5 ⊢
    rw [PolyBound.eval_mul, PolyBound.eval_const]; exact hm5
  have hb_le : dB.deriv.size ≤ pB_step.eval n := by
    have hdb := dB.size_le; have hc := coreC_ge
    have hln : (Δ.map (·.rename Fin.succ)).length ≤ Δ_s.length := by
      simp only [Δ_s, List.length_cons, List.length_map]; omega
    have hmulΔ : Δ.length * (20 * coreC + 25) ≤ (Δ.length + 1) * (20 * coreC + 25 + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    have hcPhi := (efQFCongrPoly φ).le_eval_comp pN' n
    have hlen1 := PolyBound.le_eval_add (PolyBound.const Δ.length |>.mul (PolyBound.const (20 * coreC + 25))) pRenD n
    have hlen2 := PolyBound.le_eval_add (((PolyBound.const Δ.length).mul (PolyBound.const (20 * coreC + 25))).add pRenD)
      (PolyBound.const (50 * coreC + 50)) n
    have hlenPhi := PolyBound.le_eval_add
      ((PolyBound.const 10).mul ((efQFCongrPoly φ).comp pN')) (efQFCongrPoly (disjQF Δ)) n
    have hlen4 := PolyBound.le_eval_add
      (((PolyBound.const 10).mul ((efQFCongrPoly φ).comp pN')).add (efQFCongrPoly (disjQF Δ)))
      (PolyBound.const (50 * coreC + 100)) n
    have hlen3 := PolyBound.le_eval_add
      ((PolyBound.const Δ_s.length).mul
        ((((PolyBound.const Δ.length).mul (PolyBound.const (20 * coreC + 25))).add pRenD).add
          (PolyBound.const (50 * coreC + 50))))
      ((((PolyBound.const 10).mul ((efQFCongrPoly φ).comp pN')).add (efQFCongrPoly (disjQF Δ))).add
        (PolyBound.const (50 * coreC + 100))) n
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at hlen1
    rw [PolyBound.eval_const] at hlen2 hlen4; rw [PolyBound.eval_mul, PolyBound.eval_const] at hlenPhi hlen3
    have hdbi := dB_inner.size_le
    have hmul : (Δ.map (·.rename Fin.succ)).length *
          (Δ.length * (20 * coreC + 25) + pRenD.eval n + 10 * coreC + 20 + 5 * coreC + 5) ≤
        Δ_s.length * ((((PolyBound.const Δ.length).mul (PolyBound.const (20 * coreC + 25))).add
          pRenD).add (PolyBound.const (50 * coreC + 50))).eval n :=
      Nat.mul_le_mul hln (by omega)
    rw [Nat.succ_mul] at hlen3
    dsimp only [n'] at hdb hdbi
    have hm5 : dB.deriv.size ≤ (25 + 1) * (((PolyBound.const Δ_s.length).mul
          ((((PolyBound.const Δ.length).mul (PolyBound.const (20 * coreC + 25))).add pRenD).add
            (PolyBound.const (50 * coreC + 50)))).add
          ((((PolyBound.const 10).mul ((efQFCongrPoly φ).comp pN')).add (efQFCongrPoly (disjQF Δ))).add
            (PolyBound.const (50 * coreC + 100)))).eval n :=
      Nat.le_trans hdb (Nat.le_trans (by omega) (Nat.mul_le_mul_left (25 + 1) hlen3))
    dsimp only [pB_step, pindBStep, Δ_s, pRenD] at hm5 ⊢
    rw [PolyBound.eval_mul, PolyBound.eval_const]; exact hm5
  have hsz : dNext.size ≤ prev.size + (pB_step.eval n + (pEmbStep.eval n + 60 * coreC + 2 +
      (pA_step.eval n + 40 * coreC + 1) + 1) + 1) + 1 :=
    Nat.le_trans hmp4 (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_trans hmp3 (Nat.add_le_add_right
      (Nat.add_le_add hb_le (Nat.le_trans hmp2 (Nat.add_le_add_right (Nat.add_le_add hstep_sz
        (Nat.le_trans hmp1 (Nat.add_le_add_right (Nat.add_le_add ha_le dSch.size_le) 1))) 1))) 1))
      prev.size) 1)
  have ha1 := PolyBound.le_eval_add pEmbStep (PolyBound.const (60 * coreC + 5)) n
  have ha2 := PolyBound.le_eval_add pA_step pB_step n
  have ha3 := PolyBound.le_eval_add (pEmbStep.add (PolyBound.const (60 * coreC + 5))) (pA_step.add pB_step) n
  have ha4 := PolyBound.le_eval_add ((pEmbStep.add (PolyBound.const (60 * coreC + 5))).add
    (pA_step.add pB_step)) (PolyBound.const (100 * coreC + 50)) n
  rw [PolyBound.eval_const] at ha1 ha4; have hc := coreC_ge
  exact Nat.le_trans hsz (by
    dsimp only [pStepOne, pindStepOne, pEmbStep, pA_step, pB_step] at ha1 ha2 ha3 ha4 ⊢; omega)

private def pindZeroB (pN' : PolyBound) : PolyBound :=
  (pN'.mul (PolyBound.const (5 * coreC))).add (PolyBound.const coreC)

private def pindTBInner {ctx : ℕ} (t : PV1Term false ctx) (pN' : PolyBound) : PolyBound :=
  ((funcSamePoly t.toFunc).add (pN'.mul (PolyBound.const (5 * coreC)))).add (PolyBound.const (5 * coreC + 5))

private def pindTB {ctx : ℕ} (t : PV1Term false ctx) (pN' : PolyBound) : PolyBound :=
  (pN'.mul (pindTBInner t pN')).add (PolyBound.const coreC)

private theorem pindZeroSub {ctx n M : ℕ} (pN' : PolyBound) (φ : PV1QFFormula false (ctx + 1))
    (hnw1 : n + 1 ≤ pN'.eval n) (hn'0 : 0 < pN'.eval n)
    {hyps_Γ : List (FregeFormula M)} {inF_mc : Fin (ctx * n) → FregeFormula M}
    {inNegB : Fin (ctx * n) → FregeFormula M} {gB : ℕ → FregeFormula M}
    {inF_0 : Fin ((ctx + 1) * pN'.eval n) → FregeFormula M}
    {inNeg0 : Fin ((ctx + 1) * pN'.eval n) → FregeFormula M} {g0 : ℕ → FregeFormula M}
    (hBasePhi : HasGates hyps_Γ (qfCircuit n (φ.subst (substOne zeroTerm))).gates inF_mc inNegB gB)
    (hPhi0 : HasGates hyps_Γ (qfCircuit (pN'.eval n) φ).gates inF_0 inNeg0 g0)
    (hInF_zero : ∀ r : ℕ, vecPadF (argVecF inF_0 ⟨0, Nat.succ_pos ctx⟩) r = FregeFormula.falsum)
    (hInF_slot0 : ∀ (j : Fin ctx) (r : ℕ), vecPadF (argVecF inF_0 j.succ) r = vecPadF (argVecF inF_mc j) r) :
    Nonempty (EF0 hyps_Γ (fregeIff (qfOutF n (φ.subst (substOne zeroTerm)) inF_mc inNegB gB)
      (qfOutF (pN'.eval n) φ inF_0 inNeg0 g0))
      ((qfSubstPoly (substOne zeroTerm) φ).1.eval (max n (pN'.eval n)) * (pindZeroB pN').eval n +
        (qfSubstPoly (substOne zeroTerm) φ).2.eval (max n (pN'.eval n)))) :=
  ⟨ef_qf_subst (substOne zeroTerm) φ n (pN'.eval n) hBasePhi hPhi0 (B_in := (pindZeroB pN').eval n)
    (fun i {inNegS gS} hS => by
      cases i using Fin.cases with
      | zero =>
          let hsp := zeroTerm_padBot n hS
          have dPad := EF0.vecEqFormula_of_padEq (B := coreC)
            (u := termOutF (substOne zeroTerm (0 : Fin (ctx + 1))) n inF_mc inNegS gS)
            (v := argVecF inF_0 0) (fun r _ => EF0.retype _ (EF0.iffRefl hyps_Γ FregeFormula.falsum) (by
              have h0z : substOne (zeroTerm : PV1Term false ctx) (0 : Fin (ctx + 1)) = zeroTerm := rfl
              rw [h0z, hsp r]; exact congrArg (fregeIff FregeFormula.falsum) (hInF_zero r).symm))
          exact dPad.le (by
            have h0len : (lenPoly (substOne (zeroTerm : PV1Term false ctx) (0 : Fin (ctx + 1))).toFunc).eval n = 1 := by
              dsimp only [substOne, zeroTerm, PV1Term.toFunc, lenPoly, PolyBound.comp, PolyBound.const, PolyBound.eval]
              rfl
            have hmax : max ((lenPoly (substOne (zeroTerm : PV1Term false ctx)
                (0 : Fin (ctx + 1))).toFunc).eval n) (pN'.eval n) ≤ pN'.eval n :=
              Nat.max_le.2 ⟨by rw [h0len]; exact hn'0, le_refl _⟩
            have h1 := PolyBound.le_eval_add (pN'.mul (PolyBound.const (5 * coreC))) (PolyBound.const coreC) n
            rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
            have hmW := Nat.mul_le_mul hmax (by omega : coreC + 4 * coreC ≤ 5 * coreC + 1)
            dsimp only [pindZeroB] at hmax hmW ⊢; omega)
      | succ j =>
          have dPad := EF0.vecEqFormula_of_padEq (B := coreC)
            (u := termOutF (substOne zeroTerm j.succ) n inF_mc inNegS gS)
            (v := argVecF inF_0 j.succ) (fun r _ =>
              EF0.retype _ (EF0.iffRefl hyps_Γ (vecPadF (argVecF inF_mc j) r)) (by
                have hS' : HasGates hyps_Γ (pv1FuncCircuit (.proj j) n).gates inF_mc inNegS gS := hS
                simp only [termOutF, substOne, PV1Term.toFunc, Fin.cases_succ]
                rw [proj_pad_eq j n hS' r, hInF_slot0 j r]))
          exact dPad.le (by
            have hlenj : (lenPoly (substOne (zeroTerm : PV1Term false ctx) j.succ).toFunc).eval n = n + 1 := by
              simp only [substOne, Fin.cases_succ, PV1Term.toFunc]; exact PolyBound.eval_id n
            have hmax : max ((lenPoly (substOne (zeroTerm : PV1Term false ctx) j.succ).toFunc).eval n)
                (pN'.eval n) ≤ pN'.eval n := Nat.max_le.2 ⟨by rw [hlenj]; exact hnw1, le_refl _⟩
            have h1 := PolyBound.le_eval_add (pN'.mul (PolyBound.const (5 * coreC))) (PolyBound.const coreC) n
            rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
            have hmW := Nat.mul_le_mul hmax (by omega : coreC + 4 * coreC ≤ 5 * coreC + 1)
            dsimp only [pindZeroB] at hmax hmW ⊢; omega))⟩

set_option maxRecDepth 400000 in
private theorem pindTermSub {ctx n M : ℕ} (pN' : PolyBound) (t : PV1Term false ctx) (φ : PV1QFFormula false (ctx + 1))
    (hww : (lenPoly t.toFunc).eval n ≤ pN'.eval n) (hnw1 : n + 1 ≤ pN'.eval n)
    {hyps_Γ : List (FregeFormula M)} {inF_mc : Fin (ctx * n) → FregeFormula M}
    {inNegT' : Fin (ctx * n) → FregeFormula M} {gT' : ℕ → FregeFormula M}
    {inF_W inNegW : Fin ((ctx + 1) * pN'.eval n) → FregeFormula M} {gW : ℕ → FregeFormula M}
    {inNegT : Fin (ctx * n) → FregeFormula M} {gT : ℕ → FregeFormula M}
    (htPhi : HasGates hyps_Γ (qfCircuit n (φ.subst (substOne t))).gates inF_mc inNegT' gT')
    (hPhiW : HasGates hyps_Γ (qfCircuit (pN'.eval n) φ).gates inF_W inNegW gW)
    (hT : HasGates hyps_Γ (pv1FuncCircuit t.toFunc n).gates inF_mc inNegT gT)
    (hInF_W : ∀ r, vecPadF (argVecF inF_W ⟨0, Nat.succ_pos ctx⟩) r = vecPadF (termOutF t n inF_mc inNegT gT) r)
    (hInF_slotW : ∀ (j : Fin ctx) (r : ℕ), vecPadF (argVecF inF_W j.succ) r = vecPadF (argVecF inF_mc j) r) :
    Nonempty (EF0 hyps_Γ (fregeIff (qfOutF n (φ.subst (substOne t)) inF_mc inNegT' gT')
      (qfOutF (pN'.eval n) φ inF_W inNegW gW))
      ((qfSubstPoly (substOne t) φ).1.eval (max n (pN'.eval n)) * (pindTB t pN').eval n +
        (qfSubstPoly (substOne t) φ).2.eval (max n (pN'.eval n)))) :=
  ⟨ef_qf_subst (substOne t) φ n (pN'.eval n) htPhi hPhiW (B_in := (pindTB t pN').eval n)
    (fun i {inNegS gS} hS => by
      cases i using Fin.cases with
      | zero =>
          have hS0 : HasGates hyps_Γ (pv1FuncCircuit t.toFunc n).gates inF_mc inNegS gS := hS
          let dSame := ef_func_same_inputs t.toFunc n hS0 hT
          have dAlg := efAlignedVecEqCongr dSame (fun _ => rfl) (fun r => by exact hInF_W r)
          exact dAlg.le (by
            have hmax1 : max ((lenPoly t.toFunc).eval n) (pN'.eval n) ≤ pN'.eval n := Nat.max_le.2 ⟨hww, le_refl _⟩
            have hmax2 := Nat.max_le.2 ⟨hww, hww⟩
            have hc := coreC_ge
            have ha1 := PolyBound.le_eval_add (funcSamePoly t.toFunc) (pN'.mul (PolyBound.const (5 * coreC))) n
            have ha2 := PolyBound.le_eval_add ((funcSamePoly t.toFunc).add (pN'.mul (PolyBound.const (5 * coreC))))
              (PolyBound.const (5 * coreC + 5)) n
            rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1; rw [PolyBound.eval_const] at ha2
            have hm2 := Nat.mul_le_mul hmax2 (by omega : 5 * coreC ≤ 5 * coreC + 1)
            have hInner : (funcSamePoly t.toFunc).eval n +
                max ((lenPoly t.toFunc).eval n) ((lenPoly t.toFunc).eval n) * (5 * coreC) + 5 * coreC + 5 ≤
                (pindTBInner t pN').eval n := by dsimp only [pindTBInner]; omega
            have hm1 := Nat.mul_le_mul hmax1 hInner
            rw [← PolyBound.eval_mul pN' (pindTBInner t pN') n] at hm1
            have ha3 := PolyBound.le_eval_add (pN'.mul (pindTBInner t pN')) (PolyBound.const coreC) n
            rw [PolyBound.eval_const] at ha3
            dsimp only [pindTB] at hmax1 hm1 ⊢; omega)
      | succ j =>
          have dPad := EF0.vecEqFormula_of_padEq (B := coreC)
            (u := termOutF (substOne t j.succ) n inF_mc inNegS gS) (v := argVecF inF_W j.succ) (fun r _ =>
              EF0.retype _ (EF0.iffRefl hyps_Γ (vecPadF (argVecF inF_mc j) r)) (by
                have hS' : HasGates hyps_Γ (pv1FuncCircuit (.proj j) n).gates inF_mc inNegS gS := hS
                simp only [termOutF, substOne, PV1Term.toFunc, Fin.cases_succ]
                rw [proj_pad_eq j n hS' r, hInF_slotW j r]))
          exact dPad.le (by
            have hlenj : (lenPoly (substOne t j.succ).toFunc).eval n = n + 1 := by
              simp only [substOne, Fin.cases_succ, PV1Term.toFunc]; exact PolyBound.eval_id n
            have hmax1 : max ((lenPoly (substOne t j.succ).toFunc).eval n) (pN'.eval n) ≤ pN'.eval n :=
              Nat.max_le.2 ⟨by rw [hlenj]; exact hnw1, le_refl _⟩
            have hc := coreC_ge
            have ha2 := PolyBound.le_eval_add ((funcSamePoly t.toFunc).add (pN'.mul (PolyBound.const (5 * coreC))))
              (PolyBound.const (5 * coreC + 5)) n
            rw [PolyBound.eval_const] at ha2
            have hInner : coreC + 4 * coreC ≤ (pindTBInner t pN').eval n := by dsimp only [pindTBInner]; omega
            have hm1 := Nat.mul_le_mul hmax1 hInner
            rw [← PolyBound.eval_mul pN' (pindTBInner t pN') n] at hm1
            have ha3 := PolyBound.le_eval_add (pN'.mul (pindTBInner t pN')) (PolyBound.const coreC) n
            rw [PolyBound.eval_const] at ha3
            dsimp only [pindTB] at hmax1 hm1 ⊢; omega))⟩

private def pindBaseBody {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (pN' : PolyBound) : PolyBound :=
  let pSubstZero := (((qfSubstPoly (substOne zeroTerm) φ).1.comp pN').mul (pindZeroB pN')).add
    ((qfSubstPoly (substOne zeroTerm) φ).2.comp pN')
  ((PolyBound.const 10).mul (pSubstZero.add
    ((efQFCongrPoly (conjQF Γ)).add (efQFCongrPoly (disjQF Δ))))).add (PolyBound.const (200 * coreC + 100))

private def pindBaseOne {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (pN' P_base : PolyBound) : PolyBound :=
  let pGB := qfSizePoly (seqQFFormula Γ (φ.subst (substOne zeroTerm) :: Δ))
  let pEmbBase := ((pGB.mul (PolyBound.const (35 * coreC + 20))).add P_base).add (PolyBound.const (20 * coreC + 25))
  (pEmbBase.add ((PolyBound.const 5).mul (pindBaseBody Γ Δ φ pN'))).add (PolyBound.const 10)

private def pindChainPoly {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (t : PV1Term false ctx) (pN' P_base P_step : PolyBound) : PolyBound :=
  let pSubstT := (((qfSubstPoly (substOne t) φ).1.comp pN').mul (pindTB t pN')).add
    ((qfSubstPoly (substOne t) φ).2.comp pN')
  ((pindBaseOne Γ Δ φ pN' P_base).add ((lenPoly t.toFunc).mul (pindStepOne Γ Δ φ pN' P_step))).add
    (((PolyBound.const 25).mul pSubstT).add (PolyBound.const (400 * coreC + 300)))

private def pindOutPoly {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (t : PV1Term false ctx) (pN' P_base P_step : PolyBound) : PolyBound :=
  ((PolyBound.const 5).mul (pindChainPoly Γ Δ φ t pN' P_base P_step)).add (PolyBound.const (100 * coreC + 50))

set_option maxRecDepth 400000 in
private theorem pindBaseToOr {ctx n M : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (pN' : PolyBound)
    (hnw : n ≤ pN'.eval n) (hnw1 : n + 1 ≤ pN'.eval n) (hn'0 : 0 < pN'.eval n)
    {hyps_Γ : List (FregeFormula M)} {inF_mc inNegG inNegΔ inNegB0 : Fin (ctx * n) → FregeFormula M}
    {gG gΔ gB0 : ℕ → FregeFormula M} (hG : HasGates hyps_Γ (qfCircuit n (conjQF Γ)).gates inF_mc inNegG gG)
    (hGmem : qfOutF n (conjQF Γ) inF_mc inNegG gG ∈ hyps_Γ)
    (hΔ : HasGates hyps_Γ (qfCircuit n (disjQF Δ)).gates inF_mc inNegΔ gΔ)
    (hBase : HasGates hyps_Γ (seqCircuit n Γ (φ.subst (substOne zeroTerm) :: Δ)).gates inF_mc inNegB0 gB0)
    {inF_0 inNeg0 : Fin ((ctx + 1) * pN'.eval n) → FregeFormula M} {g0 : ℕ → FregeFormula M}
    (hPhi0 : HasGates hyps_Γ (qfCircuit (pN'.eval n) φ).gates inF_0 inNeg0 g0)
    (hInF_zero : ∀ r : ℕ, vecPadF (argVecF inF_0 ⟨0, Nat.succ_pos ctx⟩) r = FregeFormula.falsum)
    (hInF_slot0 : ∀ (j : Fin ctx) (r : ℕ), vecPadF (argVecF inF_0 j.succ) r = vecPadF (argVecF inF_mc j) r) :
    Nonempty (EF0 hyps_Γ
      ((outVecF (seqCircuit n Γ (φ.subst (substOne zeroTerm) :: Δ)) inF_mc inNegB0 gB0 ⟨0, Nat.one_pos⟩).imp
        (fregeOr (qfOutF (pN'.eval n) φ inF_0 inNeg0 g0) (qfOutF n (disjQF Δ) inF_mc inNegΔ gΔ)))
      (((PolyBound.const 5).mul (pindBaseBody Γ Δ φ pN')).eval n)) := by
  let n' := pN'.eval n; let mcB := seqCircuit n Γ (φ.subst (substOne zeroTerm) :: Δ)
  let disjΔ := qfOutF n (disjQF Δ) inF_mc inNegΔ gΔ; let phi0 := qfOutF n' φ inF_0 inNeg0 g0
  let pZeroB := pindZeroB pN'
  let pSubstZero := (((qfSubstPoly (substOne zeroTerm) φ).1.comp pN').mul pZeroB).add
    ((qfSubstPoly (substOne zeroTerm) φ).2.comp pN')
  let hyps_b := outVecF mcB inF_mc inNegB0 gB0 ⟨0, Nat.one_pos⟩ :: hyps_Γ
  let hSub_b : ∀ ψ ∈ hyps_Γ, ψ ∈ hyps_b := fun _ h => List.mem_cons_of_mem _ h
  let hBase_b := HasGates.weaken hSub_b hBase
  let spBaseSeq_b := qfCircuit_hasGates n (seqQFFormula Γ (φ.subst (substOne zeroTerm) :: Δ)) hBase_b
  let spBaseDisj_b := qfCircuit_hasGates n (.disj (φ.subst (substOne zeroTerm)) (disjQF Δ))
    (hasGates_disjQF_cons n _ _ spBaseSeq_b.2.2.2.1)
  have dG_base := EF0.iffMP (efQFSameInputs (conjQF Γ) n (HasGates.weaken hSub_b hG) spBaseSeq_b.2.2.1)
    (EF0.hyp hyps_b _ (hSub_b _ hGmem))
  have dBaseDisj0 := efSeqPremDisj n Γ (φ.subst (substOne zeroTerm) :: Δ)
    hBase_b (EF0.hyp hyps_b _ List.mem_cons_self) dG_base
  have dBaseDisj1 := EF0.iffMP spBaseDisj_b.2.2.2.2 dBaseDisj0
  obtain ⟨dZeroSub⟩ := pindZeroSub pN' φ hnw1 hn'0 spBaseDisj_b.2.2.1
    (HasGates.weaken hSub_b hPhi0) hInF_zero hInF_slot0
  have dΔ_same_base := EF0.iffToImp (efQFSameInputs (disjQF Δ) n spBaseDisj_b.2.2.2.1 (HasGates.weaken hSub_b hΔ))
  have dBaseOr := EF0.orElim dBaseDisj1
    (EF0.deduct (EF0.orIntroL disjΔ (EF0.iffMP (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dZeroSub)
      (EF0.hyp _ _ List.mem_cons_self))))
    (EF0.deduct (EF0.orIntroR phi0 (EF0.mp (EF0.hyp _ _ List.mem_cons_self)
      (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dΔ_same_base))))
  have hsub : (qfSubstPoly (substOne zeroTerm) φ).1.eval (max n n') * pZeroB.eval n +
      (qfSubstPoly (substOne zeroTerm) φ).2.eval (max n n') ≤ pSubstZero.eval n := by
    rw [Nat.max_eq_right hnw]
    have ha := PolyBound.le_eval_add (((qfSubstPoly (substOne zeroTerm) φ).1.comp pN').mul pZeroB)
      ((qfSubstPoly (substOne zeroTerm) φ).2.comp pN') n
    have hc1 := Nat.mul_le_mul_right (pZeroB.eval n) ((qfSubstPoly (substOne zeroTerm) φ).1.le_eval_comp pN' n)
    have hc2 := (qfSubstPoly (substOne zeroTerm) φ).2.le_eval_comp pN' n
    rw [PolyBound.eval_mul] at ha; dsimp only [pSubstZero, n'] at ha ⊢; omega
  have h5 := PolyBound.le_eval_add pSubstZero ((efQFCongrPoly (conjQF Γ)).add (efQFCongrPoly (disjQF Δ))) n
  have h5' := PolyBound.le_eval_add (efQFCongrPoly (conjQF Γ)) (efQFCongrPoly (disjQF Δ)) n
  have h5m : 10 * (pSubstZero.eval n + ((efQFCongrPoly (conjQF Γ)).add (efQFCongrPoly (disjQF Δ))).eval n) ≤
      ((PolyBound.const 10).mul (pSubstZero.add
        ((efQFCongrPoly (conjQF Γ)).add (efQFCongrPoly (disjQF Δ))))).eval n := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.mul_le_mul (Nat.le_add_right 10 1) h5
  have h6 := PolyBound.le_eval_add ((PolyBound.const 10).mul (pSubstZero.add
    ((efQFCongrPoly (conjQF Γ)).add (efQFCongrPoly (disjQF Δ))))) (PolyBound.const (200 * coreC + 100)) n
  rw [PolyBound.eval_const] at h6
  have dBaseOr_bnd : EF0 hyps_b (fregeOr phi0 disjΔ) ((pindBaseBody Γ Δ φ pN').eval n) := dBaseOr.le (by
    have hc := coreC_ge; dsimp only [pindBaseBody, pSubstZero, pZeroB, n'] at hsub h5m h6 ⊢; omega)
  exact ⟨(EF0.deduct dBaseOr_bnd).le (by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.mul_le_mul_right _ (Nat.le_add_right 5 1))⟩

private theorem pindBaseDeriv {ctx n M : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (pN' P_base : PolyBound)
    (hnw : n ≤ pN'.eval n) (hnw1 : n + 1 ≤ pN'.eval n) (hn'0 : 0 < pN'.eval n)
    {hyps_Γ : List (FregeFormula M)} {inF_mc inNegG inNegΔ inNegB0 : Fin (ctx * n) → FregeFormula M}
    {gG gΔ gB0 : ℕ → FregeFormula M} (hG : HasGates hyps_Γ (qfCircuit n (conjQF Γ)).gates inF_mc inNegG gG)
    (hGmem : qfOutF n (conjQF Γ) inF_mc inNegG gG ∈ hyps_Γ)
    (hΔ : HasGates hyps_Γ (qfCircuit n (disjQF Δ)).gates inF_mc inNegΔ gΔ)
    (hBase : HasGates hyps_Γ (seqCircuit n Γ (φ.subst (substOne zeroTerm) :: Δ)).gates inF_mc inNegB0 gB0)
    {inF_0 inNeg0 : Fin ((ctx + 1) * pN'.eval n) → FregeFormula M} {g0 : ℕ → FregeFormula M}
    (hPhi0 : HasGates hyps_Γ (qfCircuit (pN'.eval n) φ).gates inF_0 inNeg0 g0)
    (hInF_zero : ∀ r : ℕ, vecPadF (argVecF inF_0 ⟨0, Nat.succ_pos ctx⟩) r = FregeFormula.falsum)
    (hInF_slot0 : ∀ (j : Fin ctx) (r : ℕ), vecPadF (argVecF inF_0 j.succ) r = vecPadF (argVecF inF_mc j) r)
    (dBase_raw : EFDeriv (gateEquivHyps (seqCircuit n Γ (φ.subst (substOne zeroTerm) :: Δ)).gates)
      (seqOutFormula n Γ (φ.subst (substOne zeroTerm) :: Δ)))
    (hdBase_raw : dBase_raw.size ≤ P_base.eval n) :
    Nonempty (Σ' d : EFDeriv hyps_Γ (fregeOr (qfOutF (pN'.eval n) φ inF_0 inNeg0 g0)
        (qfOutF n (disjQF Δ) inF_mc inNegΔ gΔ)), d.size ≤ (pindBaseOne Γ Δ φ pN' P_base).eval n) := by
  let mcB := seqCircuit n Γ (φ.subst (substOne zeroTerm) :: Δ)
  let pGB := qfSizePoly (seqQFFormula Γ (φ.subst (substOne zeroTerm) :: Δ))
  let pEmbBase := ((pGB.mul (PolyBound.const (35 * coreC + 20))).add P_base).add (PolyBound.const (20 * coreC + 25))
  let pBaseBody := pindBaseBody Γ Δ φ pN'; let pBaseOne := pindBaseOne Γ Δ φ pN' P_base
  obtain ⟨dBase_emb, hdBase_emb⟩ := efDeriv_embedByHasGates mcB (seqCircuit_spec n _ _).1 hBase dBase_raw
  obtain ⟨dBase_to_or⟩ := pindBaseToOr Γ Δ φ pN' hnw hnw1 hn'0 hG hGmem hΔ hBase hPhi0 hInF_zero hInF_slot0
  obtain ⟨d0_raw, h1⟩ := efDeriv_mp_bnd dBase_emb dBase_to_or.deriv
  refine ⟨⟨d0_raw, ?_⟩⟩
  have hgb : mcB.gates.length ≤ pGB.eval n := (seqCircuit_spec n _ _).2.1
  have h3 : dBase_emb.size ≤ pEmbBase.eval n := by
    have hm := Nat.mul_le_mul hgb (Nat.le_add_right (35 * coreC + 20) 1)
    have ha1 := PolyBound.le_eval_add (pGB.mul (PolyBound.const (35 * coreC + 20))) P_base n
    have ha2 := PolyBound.le_eval_add ((pGB.mul (PolyBound.const (35 * coreC + 20))).add P_base)
      (PolyBound.const (20 * coreC + 25)) n
    rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1; rw [PolyBound.eval_const] at ha2
    dsimp only [EFDeriv.size] at hdBase_raw hdBase_emb ⊢; dsimp only [pEmbBase] at ha2 ⊢; omega
  have h4 := dBase_to_or.size_le
  have h7 := PolyBound.le_eval_add pEmbBase ((PolyBound.const 5).mul pBaseBody) n
  have h8 := PolyBound.le_eval_add (pEmbBase.add ((PolyBound.const 5).mul pBaseBody)) (PolyBound.const 10) n
  rw [PolyBound.eval_const] at h8
  dsimp only [pBaseOne, pindBaseOne, pBaseBody, pEmbBase, pGB] at h3 h7 h8 ⊢; omega

set_option maxRecDepth 400000 in
private theorem pindFinishDeriv {ctx n M : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (t : PV1Term false ctx) (pN' P_base P_step : PolyBound)
    (hww : (lenPoly t.toFunc).eval n ≤ pN'.eval n) (hnw1 : n + 1 ≤ pN'.eval n) (hnw : n ≤ pN'.eval n)
    {hyps_all : List (FregeFormula M)} {inF_mc inNeg_mc : Fin (ctx * n) → FregeFormula M} {g_mc : ℕ → FregeFormula M}
    (hMC : HasGates hyps_all (seqCircuit n Γ (φ.subst (substOne t) :: Δ)).gates inF_mc inNeg_mc g_mc)
    {inNegT : Fin (ctx * n) → FregeFormula M} {gT : ℕ → FregeFormula M}
    (hT : HasGates hyps_all (pv1FuncCircuit t.toFunc n).gates inF_mc inNegT gT)
    {inF_W inNegW : Fin ((ctx + 1) * pN'.eval n) → FregeFormula M} {gW : ℕ → FregeFormula M}
    (hPhiW : HasGates hyps_all (qfCircuit (pN'.eval n) φ).gates inF_W inNegW gW)
    (hInF_W : ∀ r : ℕ, vecPadF (argVecF inF_W ⟨0, Nat.succ_pos ctx⟩) r = vecPadF (termOutF t n inF_mc inNegT gT) r)
    (hInF_slotW : ∀ (j : Fin ctx) (r : ℕ), vecPadF (argVecF inF_W j.succ) r = vecPadF (argVecF inF_mc j) r)
    (dChainW : let sp := qfCircuit_hasGates n (seqQFFormula Γ (φ.subst (substOne t) :: Δ)) hMC
      let hyps_Γ := qfOutF n (conjQF Γ) inF_mc (subNeg (ctx * n) g_mc sp.1) (subG (ctx * n) g_mc sp.1) :: hyps_all
      let hSubΓ : ∀ ψ ∈ hyps_all, ψ ∈ hyps_Γ := fun _ hψ => List.mem_cons_of_mem _ hψ
      let spΔ := qfCircuit_hasGates n (.disj (φ.subst (substOne t)) (disjQF Δ))
        (hasGates_disjQF_cons n _ _ (HasGates.weaken hSubΓ sp.2.2.2.1))
      let disjΔ := qfOutF n (disjQF Δ) inF_mc (subNeg (ctx * n) (subG (ctx * n) g_mc sp.2.1) spΔ.2.1)
        (subG (ctx * n) (subG (ctx * n) g_mc sp.2.1) spΔ.2.1)
      EFDeriv hyps_Γ (fregeOr (qfOutF (pN'.eval n) φ inF_W inNegW gW) disjΔ))
    (hdChainW : dChainW.size ≤
      (pindBaseOne Γ Δ φ pN' P_base).eval n + (lenPoly t.toFunc).eval n * (pindStepOne Γ Δ φ pN' P_step).eval n) :
    Nonempty (Σ' d : EFDeriv hyps_all (outVecF (seqCircuit n Γ (φ.subst (substOne t) :: Δ))
      inF_mc inNeg_mc g_mc ⟨0, Nat.one_pos⟩), d.size ≤ (pindOutPoly Γ Δ φ t pN' P_base P_step).eval n) := by
  let mc := seqCircuit n Γ (φ.subst (substOne t) :: Δ); let W := (lenPoly t.toFunc).eval n; let n' := pN'.eval n
  let sp := qfCircuit_hasGates n (seqQFFormula Γ (φ.subst (substOne t) :: Δ)) hMC
  let hyps_Γ := qfOutF n (conjQF Γ) inF_mc (subNeg (ctx * n) g_mc sp.1) (subG (ctx * n) g_mc sp.1) :: hyps_all
  let hSubΓ : ∀ ψ ∈ hyps_all, ψ ∈ hyps_Γ := fun _ hψ => List.mem_cons_of_mem _ hψ
  let spΔ := qfCircuit_hasGates n (.disj (φ.subst (substOne t)) (disjQF Δ))
    (hasGates_disjQF_cons n _ _ (HasGates.weaken hSubΓ sp.2.2.2.1))
  let disjΔ := qfOutF n (disjQF Δ) inF_mc (subNeg (ctx * n) (subG (ctx * n) g_mc sp.2.1) spΔ.2.1)
    (subG (ctx * n) (subG (ctx * n) g_mc sp.2.1) spΔ.2.1)
  obtain ⟨dTSub⟩ := pindTermSub pN' t φ hww hnw1 spΔ.2.2.1 (HasGates.weaken hSubΓ hPhiW)
    (HasGates.weaken hSubΓ hT) hInF_W hInF_slotW
  let hyps_w := fregeOr (qfOutF n' φ inF_W inNegW gW) disjΔ :: hyps_Γ
  let hSub_w : ∀ ψ ∈ hyps_Γ, ψ ∈ hyps_w := fun _ hψ => List.mem_cons_of_mem _ hψ
  have dW_to_disj := EF0.deduct (EF0.iffMPR (EF0.weaken hSub_w spΔ.2.2.2.2)
    (EF0.orElim (EF0.hyp hyps_w _ List.mem_cons_self)
      (EF0.deduct (EF0.orIntroL disjΔ (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ (hSub_w _ h)) dTSub)
        (EF0.hyp _ _ List.mem_cons_self))))
      (EF0.deduct (EF0.orIntroR _ (EF0.hyp _ _ List.mem_cons_self)))))
  obtain ⟨dDisjOut, hdDisj⟩ := efDeriv_mp_bnd dChainW dW_to_disj.deriv
  obtain ⟨dImpOut, himp_le⟩ := ef_deduction_bnd dDisjOut
  have dImpToOut := EF0.mp sp.2.2.2.2 (EF0.inst hyps_all
    ((fregeIff (outVecF mc inF_mc _ _ ⟨0, Nat.one_pos⟩)
      ((qfOutF n (conjQF Γ) inF_mc _ _).imp (qfOutF n (disjQF (φ.subst (substOne t) :: Δ)) inF_mc _ _))).imp
      (((qfOutF n (conjQF Γ) inF_mc _ _).imp (qfOutF n (disjQF (φ.subst (substOne t) :: Δ)) inF_mc _ _)).imp
        (outVecF mc inF_mc _ _ ⟨0, Nat.one_pos⟩)))
    schImpTransOut (fun i => match i.val with
      | 0 => outVecF mc inF_mc _ _ ⟨0, Nat.one_pos⟩
      | 1 => qfOutF n (conjQF Γ) inF_mc _ _
      | _ => qfOutF n (disjQF (φ.subst (substOne t) :: Δ)) inF_mc _ _) rfl)
  obtain ⟨dOut, hdOut_mp⟩ := efDeriv_mp_bnd dImpOut dImpToOut.deriv
  refine ⟨⟨dOut, ?_⟩⟩
  let pTB := pindTB t pN'
  let pSubstT := (((qfSubstPoly (substOne t) φ).1.comp pN').mul pTB).add ((qfSubstPoly (substOne t) φ).2.comp pN')
  let pBaseOne := pindBaseOne Γ Δ φ pN' P_base; let pStepOne := pindStepOne Γ Δ φ pN' P_step
  let pChain := pindChainPoly Γ Δ φ t pN' P_base P_step; let pOut := pindOutPoly Γ Δ φ t pN' P_base P_step
  have hTSub_le : (qfSubstPoly (substOne t) φ).1.eval (max n (pN'.eval n)) * (pindTB t pN').eval n +
      (qfSubstPoly (substOne t) φ).2.eval (max n (pN'.eval n)) ≤ pSubstT.eval n := by
    rw [Nat.max_eq_right hnw]
    have ha := PolyBound.le_eval_add (((qfSubstPoly (substOne t) φ).1.comp pN').mul (pindTB t pN'))
      ((qfSubstPoly (substOne t) φ).2.comp pN') n
    have hc1 := Nat.mul_le_mul_right ((pindTB t pN').eval n) ((qfSubstPoly (substOne t) φ).1.le_eval_comp pN' n)
    have hc2 := (qfSubstPoly (substOne t) φ).2.le_eval_comp pN' n
    rw [PolyBound.eval_mul] at ha; dsimp only [pSubstT, pTB, n'] at ha ⊢; omega
  have hdisj_le : dDisjOut.size ≤ pChain.eval n := by
    have h3 := dW_to_disj.size_le
    have ha1 := PolyBound.le_eval_add pBaseOne ((lenPoly t.toFunc).mul pStepOne) n
    have ha1m := Nat.mul_le_mul (Nat.le_add_right 25 1) hTSub_le
    have ha2 := PolyBound.le_eval_add ((PolyBound.const 25).mul pSubstT) (PolyBound.const (400 * coreC + 300)) n
    have ha3 := PolyBound.le_eval_add (pBaseOne.add ((lenPoly t.toFunc).mul pStepOne))
      (((PolyBound.const 25).mul pSubstT).add (PolyBound.const (400 * coreC + 300))) n
    rw [PolyBound.eval_mul] at ha1; rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at ha2
    have hc := coreC_ge
    dsimp only [pChain, pindChainPoly, pBaseOne, pStepOne, pSubstT, pTB] at hTSub_le ha1 ha2 ha3 ⊢; omega
  have hmp_sz : dOut.size ≤ dImpOut.size + 52 * coreC + 2 := by
    have hmp' : dOut.extCount + dOut.steps.length ≤ (dImpOut.extCount + dImpOut.steps.length) +
        (dImpToOut.deriv.extCount + dImpToOut.deriv.steps.length) + 1 := hdOut_mp
    have hdI : dImpToOut.deriv.extCount + dImpToOut.deriv.steps.length ≤ 50 * coreC + 2 * coreC + 1 := dImpToOut.size_le
    have h1 : dOut.size = dOut.extCount + dOut.steps.length := rfl
    have h2 : dImpOut.size = dImpOut.extCount + dImpOut.steps.length := rfl
    have hc := coreC_ge; omega
  have h5c : 5 * pChain.eval n ≤ ((PolyBound.const 5).mul pChain).eval n := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.mul_le_mul_right _ (Nat.le_add_right 5 1)
  have ha1 := PolyBound.le_eval_add ((PolyBound.const 5).mul pChain) (PolyBound.const (100 * coreC + 50)) n
  rw [PolyBound.eval_const] at ha1; have hc := coreC_ge
  dsimp only [pOut, pindOutPoly, pChain] at hdisj_le h5c ha1 ⊢; omega

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 400000 in
private theorem seqGate_pind {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (φ : PV1QFFormula false (ctx + 1)) (t : PV1Term false ctx) (P_base P_step : PolyBound)
    (ihBase : ∀ (n : ℕ), let mcB := seqCircuit n Γ (φ.subst (substOne zeroTerm) :: Δ)
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mcB.gates)
        (seqOutFormula n Γ (φ.subst (substOne zeroTerm) :: Δ)), d.size ≤ P_base.eval n))
    (ihStep : ∀ (n : ℕ), let Γ_s := φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ)
      let Δ_s := φ :: Δ.map (·.rename Fin.succ)
      let mcS := seqCircuit n Γ_s Δ_s
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mcS.gates) (seqOutFormula n Γ_s Δ_s), d.size ≤ P_step.eval n)) :
    ∃ P : PolyBound, ∀ (n : ℕ), let mc := seqCircuit n Γ (φ.subst (substOne t) :: Δ)
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mc.gates)
        (seqOutFormula n Γ (φ.subst (substOne t) :: Δ)), d.size ≤ P.eval n) := by
  let Γ_s := pindGammaS φ Γ; let Δ_s := pindDeltaS φ Δ
  obtain ⟨c_elim, hElim⟩ := elimExtHyps_const_bound
  let pW := lenPoly t.toFunc; let pN' := PolyBound.id.max pW
  let pIn : PolyBound := (PolyBound.const ctx).mul PolyBound.id
  let pInS : PolyBound := (PolyBound.const (ctx + 1)).mul pN'
  let pGB := qfSizePoly (seqQFFormula Γ (φ.subst (substOne zeroTerm) :: Δ))
  let pGS := (qfSizePoly (seqQFFormula Γ_s Δ_s)).comp pN'; let pGPhi := (qfSizePoly φ).comp pN'
  let pGs := ((((pIn.add (pv1FuncSizePoly t.toFunc)).add (pIn.add pGB)).add (pInS.add pGPhi))).add
    (pW.mul (pInS.add pGS))
  let pBaseOne := pindBaseOne Γ Δ φ pN' P_base
  let pStepOne := pindStepOne Γ Δ φ pN' P_step
  let pOut := pindOutPoly Γ Δ φ t pN' P_base P_step
  let pTot := ((pGs.mul (PolyBound.const c_elim)).add pOut).add (PolyBound.const 6)
  refine ⟨pTot, fun n => ?_⟩
  let mc := seqCircuit n Γ (φ.subst (substOne t) :: Δ)
  let mcB := seqCircuit n Γ (φ.subst (substOne zeroTerm) :: Δ)
  let W := pW.eval n; let n' := pN'.eval n
  have hWpos : 1 ≤ W := pW.eval_pos n
  have hnw1 : n + 1 ≤ n' := Nat.le_trans (Nat.le_refl _)
    (by have h := PolyBound.le_eval_max_left PolyBound.id pW n; rw [PolyBound.eval_id] at h; exact h)
  have hnw : n ≤ n' := Nat.le_trans (Nat.le_succ n) hnw1
  have hww : W ≤ n' := PolyBound.le_eval_max_right PolyBound.id pW n
  have hn'0 : 0 < n' := Nat.lt_of_lt_of_le hWpos hww
  let mcS := seqCircuit n' Γ_s Δ_s
  let b0 := CircuitBuilder.empty (ctx * n + mc.gates.length)
  let inW0 : Fin (ctx * n) → SemWire b0 := fun v => SemWire.lit b0 ⟨v.val, by omega⟩ true
  let sT := mkSub b0 inW0 (pv1FuncCircuit t.toFunc n) (pv1FuncCircuit_spec t.toFunc n).1
  let sB := mkSub sT.builder (fun v => (inW0 v).lift sT.pref) mcB
    (seqCircuit_spec n Γ (φ.subst (substOne zeroTerm) :: Δ)).1
  let inW_sB : Fin (ctx * n) → SemWire sB.builder := fun v => (inW0 v).lift (pref_trans sT.pref sB.pref)
  let tOuts_sB : Fin W → SemWire sB.builder := fun j => (sT.outs j).lift sB.pref
  let inW_phi0 := pindInWire sB.builder inW_sB tOuts_sB 0 (Nat.zero_le W) hnw hn'0
  let sPhi0 := mkSub sB.builder inW_phi0 (qfCircuit n' φ) (qfCircuit_spec n' φ).1
  let inW_sP : Fin (ctx * n) → SemWire sPhi0.builder := fun v => (inW_sB v).lift sPhi0.pref
  let tOuts_sP : Fin W → SemWire sPhi0.builder := fun j => (tOuts_sB j).lift sPhi0.pref
  let acc := mkPindSteps sPhi0.builder inW_sP tOuts_sP mcS (seqCircuit_spec n' Γ_s Δ_s).1 hnw hn'0 W (le_refl W)
  let gs := acc.builder.gates
  let hyps_all := gateEquivHyps gs ++ (gateEquivHyps mc.gates).map (liftFormula gs.length)
  let inF_mc : Fin (ctx * n) → FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun v => .var (Fin.castAdd gs.length ⟨v.val, by omega⟩)
  let inNeg_mc : Fin (ctx * n) → FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun v => (FregeFormula.var (Fin.castAdd gs.length ⟨v.val, by omega⟩)).neg
  let g_mc : ℕ → FregeFormula (ctx * n + mc.gates.length + gs.length) := fun idx =>
    if h : idx < mc.gates.length then .var (Fin.castAdd gs.length ⟨ctx * n + idx, by omega⟩) else .falsum
  have hMC : HasGates hyps_all mc.gates inF_mc inNeg_mc g_mc := hasGates_liftGateEquivHyps mc.gates gs
  let inF_b : Fin (ctx * n + mc.gates.length) → FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun w => .var (Fin.castAdd gs.length w)
  let inNeg_b : Fin (ctx * n + mc.gates.length) → FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun w => (FregeFormula.var (Fin.castAdd gs.length w)).neg
  let g_b : ℕ → FregeFormula (ctx * n + mc.gates.length + gs.length) := fun idx =>
    if h : idx < gs.length then .var ⟨ctx * n + mc.gates.length + idx, by omega⟩ else .falsum
  have hB : HasGates hyps_all gs inF_b inNeg_b g_b :=
    HasGates.weaken (fun _ => List.mem_append_left _) (HasGates.ofGateEquivHyps gs)
  have hsT := (hB.ofPrefix (pref_trans sB.pref (pref_trans sPhi0.pref acc.pref))).ofMkSub
    (pv1FuncCircuit_spec t.toFunc n).1
  have hsB := (hB.ofPrefix (pref_trans sPhi0.pref acc.pref)).ofMkSub
    (seqCircuit_spec n Γ (φ.subst (substOne zeroTerm) :: Δ)).1
  have hsPhi0 := (hB.ofPrefix acc.pref).ofMkSub (qfCircuit_spec n' φ).1
  let inF_at (k : ℕ) (hk : k ≤ W) : Fin ((ctx + 1) * n') →
      FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    fun idx => wireFormula inF_b inNeg_b g_b
      (pindInWire sPhi0.builder inW_sP tOuts_sP k hk hnw hn'0 idx).wire
  let sp := qfCircuit_hasGates n (seqQFFormula Γ (φ.subst (substOne t) :: Δ)) hMC
  let hyps_Γ := qfOutF n (conjQF Γ) inF_mc (subNeg (ctx * n) g_mc sp.1) (subG (ctx * n) g_mc sp.1) :: hyps_all
  let hSubΓ : ∀ ψ ∈ hyps_all, ψ ∈ hyps_Γ := fun _ hψ => List.mem_cons_of_mem _ hψ
  let spΔ := qfCircuit_hasGates n (.disj (φ.subst (substOne t)) (disjQF Δ))
    (hasGates_disjQF_cons n _ _ (HasGates.weaken hSubΓ sp.2.2.2.1))
  let disjΔ := qfOutF n (disjQF Δ) inF_mc (subNeg (ctx * n) (subG (ctx * n) g_mc sp.2.1) spΔ.2.1)
    (subG (ctx * n) (subG (ctx * n) g_mc sp.2.1) spΔ.2.1)
  have hPhiAt_spec : ∀ (k : ℕ) (hk : k ≤ W),
      Σ' (inNegK : Fin ((ctx + 1) * n') → FregeFormula (ctx * n + mc.gates.length + gs.length))
        (gK : ℕ → FregeFormula (ctx * n + mc.gates.length + gs.length)),
        HasGates hyps_all (qfCircuit n' φ).gates (inF_at k hk) inNegK gK := fun k hk =>
    match k with
    | 0 => by
        have hfn : inF_at 0 hk =
            (fun idx => wireFormula inF_b inNeg_b g_b (inW_phi0 idx).wire) := by
          funext idx
          exact congrArg (wireFormula inF_b inNeg_b g_b)
            (pindInWire_lift_wire sPhi0.pref inW_sB tOuts_sB 0 hk hnw hn'0 idx)
        exact ⟨_, _, hfn.symm ▸ hsPhi0.1⟩
    | m + 1 => by
        have hm : m < W := hk
        have hstep := acc.stepHas m hm hB
        let spS := qfCircuit_hasGates n' (seqQFFormula Γ_s Δ_s) hstep.2.2
        let spDS := qfCircuit_hasGates n'
          (.disj φ (disjQF (Δ.map (fun δ : PV1QFFormula false ctx => δ.rename Fin.succ))))
          (hasGates_disjQF_cons n' _ _ spS.2.2.2.1)
        exact ⟨_, _, spDS.2.2.1⟩
  let phiAt (k : ℕ) (hk : k ≤ W) : FregeFormula (ctx * n + mc.gates.length + gs.length) :=
    qfOutF n' φ (inF_at k hk) (hPhiAt_spec k hk).1 (hPhiAt_spec k hk).2.1
  -- Bit-vector agreement helpers for `inF_at`
  have hInF_slotSucc : ∀ (k : ℕ) (hk : k ≤ W) (j : Fin ctx) (r : ℕ),
      vecPadF (argVecF (inF_at k hk) j.succ) r = vecPadF (argVecF inF_mc j) r := fun k hk j r => by
    by_cases hrn' : r < n'
    · rw [vecPadF, dite_eq_left hrn']
      dsimp only [argVecF, inF_at, pindInWire]
      have hdiv : (j.succ.val * n' + r) / n' = j.succ.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn'0, Nat.div_eq_of_lt hrn', Nat.zero_add]
      have hmod : (j.succ.val * n' + r) % n' = r := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrn']
      have hne0 : j.succ.val ≠ 0 := Nat.succ_ne_zero j.val
      simp only [hdiv, hmod, hne0, ↓reduceDIte]
      by_cases hrn : r < n
      · rw [dite_eq_left hrn, vecPadF, dite_eq_left hrn]; rfl
      · rw [dite_eq_right hrn, vecPadF, dite_eq_right hrn]; rfl
    · have hrn : ¬ (r < n) := by omega
      rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hrn'), vecPadF_eq_falsum _ (Nat.le_of_not_lt hrn)]
  have hInF_zero : ∀ r : ℕ, vecPadF (argVecF (inF_at 0 (Nat.zero_le W)) ⟨0, Nat.succ_pos ctx⟩) r =
      FregeFormula.falsum := fun r => by
    by_cases hrn' : r < n'
    · rw [vecPadF, dite_eq_left hrn']
      dsimp only [argVecF, inF_at, pindInWire]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hrn', Nat.mod_eq_of_lt hrn',
        ↓reduceDIte, Nat.not_lt_zero]; rfl
    · exact vecPadF_eq_falsum _ (Nat.le_of_not_lt hrn')
  have hInF_W : ∀ r : ℕ, vecPadF (argVecF (inF_at W (le_refl W)) ⟨0, Nat.succ_pos ctx⟩) r =
      vecPadF (termOutF t n inF_mc _ _) r := fun r => by
    by_cases hrn' : r < n'
    · rw [vecPadF, dite_eq_left hrn']
      dsimp only [argVecF, inF_at, pindInWire]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hrn', Nat.mod_eq_of_lt hrn', ↓reduceDIte]
      by_cases hrw : r < W
      · rw [dite_eq_left hrw, vecPadF, dite_eq_left hrw]
        have hl : wireFormula inF_b inNeg_b g_b (tOuts_sP ⟨W - W + r, by omega⟩).wire =
            wireFormula inF_b inNeg_b g_b (sT.outs ⟨r, hrw⟩).wire := by simp only [show W - W + r = r by omega]; rfl
        rw [hl]; exact hsT.2 ⟨r, hrw⟩
      · rw [dite_eq_right hrw, vecPadF, dite_eq_right hrw]; rfl
    · have hrw : ¬ (r < W) := by omega
      rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hrn'), vecPadF_eq_falsum _ (Nat.le_of_not_lt hrw)]
  have hInF_half : ∀ (m : ℕ) (hm : m < W) (r : ℕ),
      vecPadF (argVecF (inF_at (m + 1) hm) ⟨0, Nat.succ_pos ctx⟩) (r + 1) =
      vecPadF (argVecF (inF_at m (Nat.le_of_lt hm)) ⟨0, Nat.succ_pos ctx⟩) r := fun m hm r => by
    by_cases hr1 : r + 1 < n'
    · have hrn' : r < n' := by omega
      rw [vecPadF, dite_eq_left hr1, vecPadF, dite_eq_left hrn']
      dsimp only [argVecF, inF_at, pindInWire]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hr1, Nat.mod_eq_of_lt hr1,
        Nat.div_eq_of_lt hrn', Nat.mod_eq_of_lt hrn', ↓reduceDIte]
      by_cases hrm : r < m
      · have hrm1 : r + 1 < m + 1 := by omega
        rw [dite_eq_left hrm1, dite_eq_left hrm]
        congr 2; exact congrArg tOuts_sP (Fin.ext (by dsimp only; omega))
      · have hrm1 : ¬ (r + 1 < m + 1) := by omega
        rw [dite_eq_right hrm1, dite_eq_right hrm]
    · have hrm : ¬ (r < m) := by omega
      rw [vecPadF_eq_falsum _ (Nat.le_of_not_lt hr1)]
      by_cases hrn' : r < n'
      · rw [vecPadF, dite_eq_left hrn']
        dsimp only [argVecF, inF_at, pindInWire]
        simp only [Nat.zero_mul, Nat.zero_add, Nat.div_eq_of_lt hrn', Nat.mod_eq_of_lt hrn',
          ↓reduceDIte, hrm]; rfl
      · exact (vecPadF_eq_falsum _ (Nat.le_of_not_lt hrn')).symm
  -- Base case: `EFDeriv hyps_Γ (fregeOr (phiAt 0 _) disjΔ)`
  have hInW0_eq : (fun v => wireFormula inF_b inNeg_b g_b ((inW0 v).lift sT.pref).wire) = inF_mc := rfl
  obtain ⟨dBase_raw, hdBase_raw⟩ := ihBase n
  obtain ⟨d0_raw, hd0_le⟩ := pindBaseDeriv Γ Δ φ pN' P_base hnw hnw1 hn'0
    (HasGates.weaken hSubΓ sp.2.2.1) List.mem_cons_self spΔ.2.2.2.1 (HasGates.weaken hSubΓ (hInW0_eq ▸ hsB.1))
    (HasGates.weaken hSubΓ (hPhiAt_spec 0 (Nat.zero_le W)).2.2) hInF_zero (hInF_slotSucc 0 (Nat.zero_le W))
    dBase_raw hdBase_raw
  -- Inductive step loop: advance `phiAt m ∨ disjΔ` to `phiAt (m + 1) ∨ disjΔ`
  obtain ⟨dStep_raw, hdStep_raw⟩ := ihStep n'
  have stepLoop : ∀ (m : ℕ) (hm : m ≤ W), Nonempty (Σ' d : EFDeriv hyps_Γ (fregeOr (phiAt m hm) disjΔ),
        d.size ≤ pBaseOne.eval n + m * pStepOne.eval n) := fun m =>
    Nat.recOn m
      (fun hm => ⟨⟨efRetype _ _ d0_raw rfl, by
        dsimp only [efRetype]; simpa only [Nat.zero_mul, Nat.add_zero] using hd0_le⟩⟩)
      (fun m ih hm => by
        obtain ⟨prev, hprev⟩ := ih (Nat.le_of_lt hm)
        obtain ⟨dNext, hdNext⟩ := pindStepDeriv Γ Δ φ pN' P_step hnw
          (HasGates.weaken hSubΓ sp.2.2.1) List.mem_cons_self spΔ.2.2.2.1
          (HasGates.weaken hSubΓ (hPhiAt_spec m (Nat.le_of_lt hm)).2.2)
          (HasGates.weaken hSubΓ (hPhiAt_spec (m + 1) hm).2.2)
          (HasGates.weaken hSubΓ (acc.stepHas m hm hB).2.2)
          (hInF_half m hm) (hInF_slotSucc m (Nat.le_of_lt hm)) (hInF_slotSucc (m + 1) hm)
          dStep_raw hdStep_raw prev
        exact ⟨⟨dNext, by dsimp only [pStepOne] at hprev hdNext ⊢; rw [Nat.succ_mul]; omega⟩⟩)
  obtain ⟨dChainW, hdChainW⟩ := stepLoop W (le_refl W)
  obtain ⟨dOut, hdOut_le⟩ := pindFinishDeriv Γ Δ φ t pN' P_base P_step hww hnw1 hnw hMC hsT.1
    (hPhiAt_spec W (le_refl W)).2.2 hInF_W (hInF_slotSucc W (le_refl W)) dChainW hdChainW
  have hgoal : outVecF mc inF_mc
      (fun v => (FregeFormula.var (Fin.castAdd gs.length ⟨v.val, by omega⟩)).neg)
      (fun idx => if h : idx < mc.gates.length then
        .var (Fin.castAdd gs.length ⟨ctx * n + idx, by omega⟩) else .falsum) ⟨0, Nat.one_pos⟩ =
      liftFormula gs.length (seqOutFormula n Γ (φ.subst (substOne t) :: Δ)) := by
    dsimp only [outVecF, seqOutFormula]; rw [liftFormula_wireToFrege]; rfl
  let dElim := efDeriv_elimExtHyps acc.builder.wf (efRetype _ _ dOut hgoal)
  refine ⟨⟨dElim, ?_⟩⟩
  have hs0 : sT.builder.gates.length = ctx * n + (pv1FuncCircuit t.toFunc n).gates.length := by
    have h1 := sT.len_eq; have h0 : b0.gates.length = 0 := rfl
    change sT.builder.gates.length = _; rw [h1, h0, Nat.zero_add]
  have hs1 : sB.builder.gates.length = sT.builder.gates.length + ctx * n + mcB.gates.length := sB.len_eq
  have hs2 : sPhi0.builder.gates.length = sB.builder.gates.length + (ctx + 1) * n' + (qfCircuit n' φ).gates.length :=
    sPhi0.len_eq
  have hacc : gs.length ≤ sPhi0.builder.gates.length + W * ((ctx + 1) * n' + mcS.gates.length) := acc.len_le
  have hcn : ctx * n ≤ pIn.eval n := by
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id]
    exact Nat.mul_le_mul (Nat.le_add_right ctx 1) (Nat.le_add_right n 1)
  have hcnS : (ctx + 1) * n' ≤ pInS.eval n := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.mul_le_mul (Nat.le_add_right (ctx + 1) 1) (le_refl n')
  have htG : (pv1FuncCircuit t.toFunc n).gates.length ≤ (pv1FuncSizePoly t.toFunc).eval n :=
    (pv1FuncCircuit_spec t.toFunc n).2.1
  have hgb : mcB.gates.length ≤ pGB.eval n := (seqCircuit_spec n _ _).2.1
  have hgs : mcS.gates.length ≤ pGS.eval n :=
    Nat.le_trans (seqCircuit_spec n' _ _).2.1 ((qfSizePoly (seqQFFormula Γ_s Δ_s)).le_eval_comp pN' n)
  have hphi : (qfCircuit n' φ).gates.length ≤ pGPhi.eval n :=
    Nat.le_trans (qfCircuit_spec n' φ).2.1 ((qfSizePoly φ).le_eval_comp pN' n)
  have hgs_le : gs.length ≤ pGs.eval n := by
    have b1 := Nat.le_trans (Nat.add_le_add hcn htG) (PolyBound.le_eval_add pIn (pv1FuncSizePoly t.toFunc) n)
    have b2 := Nat.le_trans (Nat.add_le_add hcn hgb) (PolyBound.le_eval_add pIn pGB n)
    have b3 := Nat.le_trans (Nat.add_le_add b1 b2)
      (PolyBound.le_eval_add (pIn.add (pv1FuncSizePoly t.toFunc)) (pIn.add pGB) n)
    have b4 := Nat.le_trans (Nat.add_le_add hcnS hphi) (PolyBound.le_eval_add pInS pGPhi n)
    have b5 := Nat.le_trans (Nat.add_le_add b3 b4)
      (PolyBound.le_eval_add ((pIn.add (pv1FuncSizePoly t.toFunc)).add (pIn.add pGB)) (pInS.add pGPhi) n)
    have b6 := Nat.le_trans (Nat.add_le_add hcnS hgs) (PolyBound.le_eval_add pInS pGS n)
    have b7 : W * ((ctx + 1) * n' + mcS.gates.length) ≤ (pW.mul (pInS.add pGS)).eval n := by
      rw [PolyBound.eval_mul]; exact Nat.mul_le_mul_left W b6
    have b8 := Nat.le_trans (Nat.add_le_add b5 b7)
      (PolyBound.le_eval_add (((pIn.add (pv1FuncSizePoly t.toFunc)).add (pIn.add pGB)).add (pInS.add pGPhi))
        (pW.mul (pInS.add pGS)) n)
    dsimp only [pGs, W] at hacc b8 ⊢; omega
  have hel : dElim.size ≤ gs.length * c_elim + dOut.size + 6 := hElim acc.builder.wf (efRetype _ _ dOut hgoal)
  have hm := Nat.mul_le_mul hgs_le (Nat.le_add_right c_elim 1)
  have h5 := PolyBound.le_eval_add (pGs.mul (PolyBound.const c_elim)) pOut n
  have h6 := PolyBound.le_eval_add ((pGs.mul (PolyBound.const c_elim)).add pOut) (PolyBound.const 6) n
  rw [PolyBound.eval_mul, PolyBound.eval_const] at h5; rw [PolyBound.eval_const] at h6
  dsimp only [pTot, pOut] at h5 h6 ⊢; omega

private abbrev efSeqPoly0 (pBody : PolyBound) : PolyBound :=
  ((PolyBound.const 5).mul pBody).add (PolyBound.const (50 * coreC + coreC + 2))

private abbrev efSeqPoly1 (pBody : PolyBound) : PolyBound := (PolyBound.const 5).mul (efSeqPoly0 pBody)

private abbrev efSeqPoly2 (pBody : PolyBound) : PolyBound := (PolyBound.const 5).mul (efSeqPoly1 pBody)

private def efSeqWrap0_le {ctx M : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx))
    {hyps : List (FregeFormula M)} {inF inNeg : Fin (ctx * n) → FregeFormula M}
    {g : ℕ → FregeFormula M} (hSeq : HasGates hyps (seqCircuit n Γ Δ).gates inF inNeg g) (pBody : PolyBound) {B : ℕ}
    (dBody : let sp := qfCircuit_hasGates n (seqQFFormula Γ Δ) hSeq
      EF0 (qfOutF n (conjQF Γ) inF (subNeg (ctx * n) g sp.1) (subG (ctx * n) g sp.1) :: hyps)
        (qfOutF n (disjQF Δ) inF (subNeg (ctx * n) g sp.2.1) (subG (ctx * n) g sp.2.1)) B)
    (hB : B ≤ pBody.eval n) :
    EF0 hyps (outVecF (seqCircuit n Γ Δ) inF inNeg g ⟨0, Nat.one_pos⟩) ((efSeqPoly0 pBody).eval n) :=
  (efSeqWrap n Γ Δ hSeq dBody).le (by
    have hm := Nat.mul_le_mul_left 5 hB
    have h := PolyBound.le_eval_add ((PolyBound.const 5).mul pBody) (PolyBound.const (50 * coreC + coreC + 2)) n
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h
    dsimp only [efSeqPoly0] at h ⊢; omega)

private def efSeqWrap1_le {ctx M : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx))
    {hyps : List (FregeFormula M)} {prem : FregeFormula M}
    {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (hSeq : HasGates hyps (seqCircuit n Γ Δ).gates inF inNeg g) (pBody : PolyBound) {B : ℕ}
    (dBody : let hSeq' := HasGates.weaken (hyps₂ := prem :: hyps) (fun _ h => List.mem_cons_of_mem _ h) hSeq
      let sp := qfCircuit_hasGates n (seqQFFormula Γ Δ) hSeq'
      EF0 (qfOutF n (conjQF Γ) inF (subNeg (ctx * n) g sp.1) (subG (ctx * n) g sp.1) :: prem :: hyps)
        (qfOutF n (disjQF Δ) inF (subNeg (ctx * n) g sp.2.1) (subG (ctx * n) g sp.2.1)) B)
    (hB : B ≤ pBody.eval n) :
    EF0 hyps (prem.imp (outVecF (seqCircuit n Γ Δ) inF inNeg g ⟨0, Nat.one_pos⟩)) ((efSeqPoly1 pBody).eval n) :=
  let hSeq' := HasGates.weaken (hyps₂ := prem :: hyps) (fun _ h => List.mem_cons_of_mem _ h) hSeq
  let d0 := efSeqWrap0_le n Γ Δ hSeq' pBody dBody hB
  (EF0.deduct d0).le (by
    dsimp only [efSeqPoly1]
    rw [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.mul_le_mul_right _ (by omega))

private def efSeqWrap2_le {ctx M : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx))
    {hyps : List (FregeFormula M)} {prem1 prem2 : FregeFormula M}
    {inF inNeg : Fin (ctx * n) → FregeFormula M} {g : ℕ → FregeFormula M}
    (hSeq : HasGates hyps (seqCircuit n Γ Δ).gates inF inNeg g) (pBody : PolyBound) {B : ℕ} (dBody :
      let hSeq' := HasGates.weaken (hyps₂ := prem2 :: prem1 :: hyps)
        (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hSeq
      let sp := qfCircuit_hasGates n (seqQFFormula Γ Δ) hSeq'
      EF0 (qfOutF n (conjQF Γ) inF (subNeg (ctx * n) g sp.1) (subG (ctx * n) g sp.1) :: prem2 :: prem1 :: hyps)
        (qfOutF n (disjQF Δ) inF (subNeg (ctx * n) g sp.2.1) (subG (ctx * n) g sp.2.1)) B)
    (hB : B ≤ pBody.eval n) :
    EF0 hyps (prem1.imp (prem2.imp (outVecF (seqCircuit n Γ Δ) inF inNeg g ⟨0, Nat.one_pos⟩)))
      ((efSeqPoly2 pBody).eval n) :=
  let hSeq1 := HasGates.weaken (hyps₂ := prem1 :: hyps) (fun _ h => List.mem_cons_of_mem _ h) hSeq
  let d1 := efSeqWrap1_le n Γ Δ hSeq1 pBody dBody hB
  (EF0.deduct d1).le (by
    dsimp only [efSeqPoly2, efSeqPoly1]
    simp only [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.mul_le_mul_right _ (Nat.le_add_right 5 1))

private theorem seqBody_scaled_le3 {B k C n : ℕ} (pA pB pC : PolyBound)
    (hB : B ≤ k * (pA.eval n + pB.eval n + pC.eval n) + C) :
    B ≤ (((PolyBound.const k).mul ((pA.add pB).add pC)).add (PolyBound.const C)).eval n := by
  have h1 := PolyBound.le_eval_add pA pB n; have h2 := PolyBound.le_eval_add (pA.add pB) pC n
  have h3 := PolyBound.le_eval_add ((PolyBound.const k).mul ((pA.add pB).add pC)) (PolyBound.const C) n
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h3
  have hm := Nat.mul_le_mul (Nat.le_add_right k 1)
    (show pA.eval n + pB.eval n + pC.eval n ≤ ((pA.add pB).add pC).eval n by omega)
  omega

private theorem seqBody_scaled_le4 {B k C n : ℕ} (pA pB pC pD : PolyBound)
    (hB : B ≤ k * (pA.eval n + pB.eval n + (pC.eval n + pD.eval n)) + C) :
    B ≤ (((PolyBound.const k).mul ((pA.add pB).add (pC.add pD))).add (PolyBound.const C)).eval n := by
  have h1 := PolyBound.le_eval_add pA pB n; have h2 := PolyBound.le_eval_add pC pD n
  have h3 := PolyBound.le_eval_add (pA.add pB) (pC.add pD) n
  have h4 := PolyBound.le_eval_add ((PolyBound.const k).mul ((pA.add pB).add (pC.add pD))) (PolyBound.const C) n
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h4
  have hm := Nat.mul_le_mul (Nat.le_add_right k 1)
    (show pA.eval n + pB.eval n + (pC.eval n + pD.eval n) ≤ ((pA.add pB).add (pC.add pD)).eval n by omega)
  omega

private theorem efSeqSim {ctx : ℕ} {Γ Δ : List (PV1QFFormula false ctx)}
    {target : PV1QFFormula false (ctx + 1)} (ht : target = .bot) (hpf : PV1SeqProof false Γ Δ target) :
    ∃ P : PolyBound, ∀ (n : ℕ), let mc := seqCircuit n Γ Δ
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mc.gates) (seqOutFormula n Γ Δ), d.size ≤ P.eval n) := by
  induction hpf with
  | ax hΓ hΔ =>
      rename_i ctx' Γ' Δ' tgt' φ'
      let pBody := (PolyBound.const (Γ'.length * (20 * coreC + 25) + 10)).add
        ((efQFCongrPoly φ').add (PolyBound.const (Δ'.length * (20 * coreC + 25) + coreC + 20)))
      refine ⟨efSeqPoly0 pBody, efSeqStep0 Γ' Δ' (efSeqPoly0 pBody) (fun {M} n {hyps inF inNeg g} hSeq => by
        let sp := qfCircuit_hasGates n (seqQFFormula Γ' Δ') hSeq
        let hyps' := qfOutF n (conjQF Γ') inF (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: hyps
        let hSub : ∀ ψ ∈ hyps, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
        obtain ⟨inNegE, gE, hGE, dE⟩ := efConjQFExtract n Γ' (HasGates.weaken hSub sp.2.2.1) hΓ
        obtain ⟨inNegI, gI, hGI, dI⟩ := efDisjQFIntro n Δ' (HasGates.weaken hSub sp.2.2.2.1) hΔ
        have dMid := EF0.iffMP (efQFSameInputs φ' n hGE hGI) (EF0.mp (EF0.hyp hyps' _ List.mem_cons_self) dE)
        have dBody := EF0.mp dMid dI
        exact ⟨efSeqWrap0_le n Γ' Δ' hSeq pBody dBody (by
          have h1 := PolyBound.le_eval_add (efQFCongrPoly φ')
            (PolyBound.const (Δ'.length * (20 * coreC + 25) + coreC + 20)) n
          have h2 := PolyBound.le_eval_add (PolyBound.const (Γ'.length * (20 * coreC + 25) + 10))
            ((efQFCongrPoly φ').add (PolyBound.const (Δ'.length * (20 * coreC + 25) + coreC + 20))) n
          rw [PolyBound.eval_const] at h1 h2; have hc := coreC_ge; dsimp only [pBody]; omega)⟩)⟩
  | eqAx hax =>
      rename_i ctx' Γ' Δ' tgt' φ'
      obtain ⟨P_ax, hAx⟩ := ef_pv1EqAx hax
      let pBody := P_ax.add (PolyBound.const (2 * coreC + 20))
      refine ⟨efSeqPoly0 pBody, efSeqStep0 Γ' (φ' :: Δ') (efSeqPoly0 pBody) (fun {M} n {hyps inF inNeg g} hSeq => by
        let sp := qfCircuit_hasGates n (seqQFFormula Γ' (φ' :: Δ')) hSeq
        let hyps' := qfOutF n (conjQF Γ') inF (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: hyps
        let hSub : ∀ ψ ∈ hyps, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
        let spΔ := qfCircuit_hasGates n (.disj φ' (disjQF Δ')) (HasGates.weaken hSub sp.2.2.2.1)
        obtain ⟨dAx⟩ := hAx n spΔ.2.2.1
        have dBody := EF0.iffMPR spΔ.2.2.2.2 (EF0.orIntroL _ dAx)
        exact ⟨efSeqWrap0_le n Γ' (φ' :: Δ') hSeq pBody dBody (by
          have h1 := PolyBound.le_eval_add P_ax (PolyBound.const (2 * coreC + 20)) n
          rw [PolyBound.eval_const] at h1; dsimp only [pBody]; omega)⟩)⟩
  | botL hΓ =>
      rename_i ctx' Γ' Δ' tgt'
      let pBody := PolyBound.const (Γ'.length * (20 * coreC + 25) + coreC + 20)
      refine ⟨efSeqPoly0 pBody, efSeqStep0 Γ' Δ' (efSeqPoly0 pBody) (fun {M} n {hyps inF inNeg g} hSeq => by
        let sp := qfCircuit_hasGates n (seqQFFormula Γ' Δ') hSeq
        let hyps' := qfOutF n (conjQF Γ') inF (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: hyps
        let hSub : ∀ ψ ∈ hyps, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
        obtain ⟨_, _, hGE, dE⟩ := efConjQFExtract n Γ' (HasGates.weaken hSub sp.2.2.1) hΓ
        let hBot := (qfCircuit_hasGates n .bot hGE).down
        have dBot := (EF0.mp (EF0.hyp hyps' _ List.mem_cons_self) dE).retype _ hBot
        have dBody := EF0.mp dBot (EF0.exFalso hyps'
          (qfOutF n (disjQF Δ') inF (subNeg (ctx' * n) g sp.2.1) (subG (ctx' * n) g sp.2.1)))
        exact ⟨efSeqWrap0_le n Γ' Δ' hSeq pBody dBody
          (by have hc := coreC_ge; dsimp only [pBody]; rw [PolyBound.eval_const]; omega)⟩)⟩
  | topR hΔ =>
      rename_i ctx' Γ' Δ' tgt'
      let pBody := PolyBound.const (Δ'.length * (20 * coreC + 25) + 20)
      refine ⟨efSeqPoly0 pBody, efSeqStep0 Γ' Δ' (efSeqPoly0 pBody) (fun {M} n {hyps inF inNeg g} hSeq => by
          let sp := qfCircuit_hasGates n (seqQFFormula Γ' Δ') hSeq
          let hyps' := qfOutF n (conjQF Γ') inF (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: hyps
          let hSub : ∀ ψ ∈ hyps, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
          obtain ⟨inNegI, gI, hGI, dI⟩ := efDisjQFIntro n Δ' (HasGates.weaken hSub sp.2.2.2.1) hΔ
          let hTop := (qfCircuit_hasGates n .top hGI).down
          let dTop : EF0 hyps' (qfOutF n .top inF inNegI gI) 5 := (EF0.top hyps').retype _ hTop.symm
          let dBody := EF0.mp dTop dI
          exact ⟨efSeqWrap0_le n Γ' Δ' hSeq pBody dBody
            (by have hc := coreC_ge; dsimp only [pBody]; rw [PolyBound.eval_const]; omega)⟩)⟩
  | negL h1 ih =>
      rename_i ctx' Γ' Δ' tgt' φ'
      obtain ⟨P₁, hP₁⟩ := ih ht
      let pBody := ((PolyBound.const 30).mul (((efQFCongrPoly (conjQF Γ')).add
        (efQFCongrPoly (disjQF Δ'))).add (efQFCongrPoly φ'))).add (PolyBound.const (2000 * coreC + 500))
      exact efSeqStep1 (.neg φ' :: Γ') Δ' Γ' (φ' :: Δ') P₁ (efSeqPoly1 pBody) hP₁
        (fun {M} n {hyps inF inNeg inNeg₁ g g₁} hSeq hPrem => by
          let prem₁ := outVecF (seqCircuit n Γ' (φ' :: Δ')) inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩
          let sp := qfCircuit_hasGates n (seqQFFormula (.neg φ' :: Γ') Δ')
            (HasGates.weaken (hyps₂ := prem₁ :: hyps) (fun _ h => List.mem_cons_of_mem _ h) hSeq)
          let hyps₁ := qfOutF n (conjQF (.neg φ' :: Γ')) inF
              (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: prem₁ :: hyps
          let hSub₁ : ∀ ψ ∈ hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          let hSubTop : ∀ ψ ∈ prem₁ :: hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ h
          let spC := qfCircuit_hasGates n (.conj (.neg φ') (conjQF Γ')) (HasGates.weaken hSubTop sp.2.2.1)
          let dAnd := EF0.iffMP spC.2.2.2.2 (EF0.hyp hyps₁ _ List.mem_cons_self)
          let spNeg := qfCircuit_hasGates n (.neg φ') spC.2.2.1
          let dNeg := EF0.iffMP spNeg.2.2 (EF0.andElimL dAnd)
          let spPrem := qfCircuit_hasGates n (seqQFFormula Γ' (φ' :: Δ')) (HasGates.weaken hSub₁ hPrem)
          let dG := EF0.iffMP (efQFSameInputs (conjQF Γ') n spC.2.2.2.1 spPrem.2.2.1) (EF0.andElimR dAnd)
          let dDisj0 := efSeqPremDisj n Γ' (φ' :: Δ') (HasGates.weaken hSub₁ hPrem)
            (EF0.hyp hyps₁ _ (List.mem_cons_of_mem _ List.mem_cons_self)) dG
          let spD1 := qfCircuit_hasGates n (.disj φ' (disjQF Δ')) spPrem.2.2.2.1
          let dD1 := EF0.iffMP spD1.2.2.2.2 dDisj0
          let dΔ_same := efQFSameInputs (disjQF Δ') n spD1.2.2.2.1 (HasGates.weaken hSubTop sp.2.2.2.1)
          let dφ_same := efQFSameInputs φ' n spD1.2.2.1 spNeg.2.1
          let goal := qfOutF n (disjQF Δ') inF (subNeg (ctx' * n) g sp.2.1) (subG (ctx' * n) g sp.2.1)
          let dBody := EF0.orElim dD1
            (EF0.deduct (EF0.contra goal
              (EF0.iffMP (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dφ_same)
                (EF0.hyp _ _ List.mem_cons_self))
              (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dNeg)))
            (EF0.iffToImp dΔ_same)
          exact ⟨efSeqWrap1_le n (.neg φ' :: Γ') Δ' hSeq pBody dBody
            (seqBody_scaled_le3 _ _ _ (by have hc := coreC_ge; omega))⟩)
  | negR h1 ih =>
      rename_i ctx' Γ' Δ' tgt' φ'
      obtain ⟨P₁, hP₁⟩ := ih ht
      let pBody := ((PolyBound.const 30).mul (((efQFCongrPoly (conjQF Γ')).add
        (efQFCongrPoly (disjQF Δ'))).add (efQFCongrPoly φ'))).add (PolyBound.const (2000 * coreC + 500))
      exact efSeqStep1 Γ' (.neg φ' :: Δ') (φ' :: Γ') Δ' P₁ (efSeqPoly1 pBody) hP₁
        (fun {M} n {hyps inF inNeg inNeg₁ g g₁} hSeq hPrem => by
          let prem₁ := outVecF (seqCircuit n (φ' :: Γ') Δ') inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩
          let sp := qfCircuit_hasGates n (seqQFFormula Γ' (.neg φ' :: Δ'))
            (HasGates.weaken (hyps₂ := prem₁ :: hyps) (fun _ h => List.mem_cons_of_mem _ h) hSeq)
          let hyps₁ := qfOutF n (conjQF Γ') inF (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: prem₁ :: hyps
          let hSub₁ : ∀ ψ ∈ hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          let hSubTop : ∀ ψ ∈ prem₁ :: hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ h
          let spD := qfCircuit_hasGates n (.disj (.neg φ') (disjQF Δ')) (HasGates.weaken hSubTop sp.2.2.2.1)
          let spNeg := qfCircuit_hasGates n (.neg φ') spD.2.2.1
          let spPrem := qfCircuit_hasGates n (seqQFFormula (φ' :: Γ') Δ') (HasGates.weaken hSub₁ hPrem)
          let spC1 := qfCircuit_hasGates n (.conj φ' (conjQF Γ')) spPrem.2.2.1
          let dG := EF0.iffMP (efQFSameInputs (conjQF Γ') n (HasGates.weaken hSubTop sp.2.2.1) spC1.2.2.2.1)
            (EF0.hyp hyps₁ _ List.mem_cons_self)
          let dφ_same := efQFSameInputs φ' n spNeg.2.1 spC1.2.2.1
          let dΔ_same := efQFSameInputs (disjQF Δ') n spPrem.2.2.2.1 spD.2.2.2.1
          let goal := qfOutF n (disjQF (.neg φ' :: Δ')) inF (subNeg (ctx' * n) g sp.2.1) (subG (ctx' * n) g sp.2.1)
          let dPos : EF0 hyps₁ ((qfOutOf spNeg.2.1).imp goal) _ := EF0.deduct (by
            let hypsP := qfOutOf spNeg.2.1 :: hyps₁
            let hSubP : ∀ ψ ∈ hyps₁, ψ ∈ hypsP := fun _ h => List.mem_cons_of_mem _ h
            let dφ1 := EF0.iffMP (EF0.weaken hSubP dφ_same) (EF0.hyp hypsP _ List.mem_cons_self)
            let dC1 := EF0.iffMPR (EF0.weaken hSubP spC1.2.2.2.2) (EF0.andIntro dφ1 (EF0.weaken hSubP dG))
            let dDisj1 := efSeqPremDisj n (φ' :: Γ') Δ'
              (HasGates.weaken hSubP (HasGates.weaken hSub₁ hPrem))
              (EF0.hyp hypsP _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) dC1
            exact EF0.iffMPR (EF0.weaken hSubP spD.2.2.2.2)
              (EF0.orIntroR _ (EF0.mp dDisj1 (EF0.iffToImp (EF0.weaken hSubP dΔ_same)))))
          let dNeg : EF0 hyps₁ (((qfOutOf spNeg.2.1).neg).imp goal) _ :=
            EF0.deduct (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spD.2.2.2.2)
              (EF0.orIntroL _ (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spNeg.2.2)
                (EF0.hyp _ _ List.mem_cons_self))))
          let dBody := EF0.byCases dPos dNeg
          exact ⟨efSeqWrap1_le n Γ' (.neg φ' :: Δ') hSeq pBody dBody
            (seqBody_scaled_le3 _ _ _ (by have hc := coreC_ge; omega))⟩)
  | conjL h1 ih =>
      rename_i ctx' Γ' Δ' tgt' φ' ψ'
      obtain ⟨P₁, hP₁⟩ := ih ht
      let pBody := ((PolyBound.const 200).mul (((efQFCongrPoly (conjQF Γ')).add
        (efQFCongrPoly (disjQF Δ'))).add ((efQFCongrPoly φ').add (efQFCongrPoly ψ')))).add
        (PolyBound.const (5000 * coreC + 1000))
      exact efSeqStep1 (.conj φ' ψ' :: Γ') Δ' (φ' :: ψ' :: Γ') Δ' P₁ (efSeqPoly1 pBody) hP₁
        (fun {M} n {hyps inF inNeg inNeg₁ g g₁} hSeq hPrem => by
          let prem₁ := outVecF (seqCircuit n (φ' :: ψ' :: Γ') Δ') inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩
          let sp := qfCircuit_hasGates n (seqQFFormula (.conj φ' ψ' :: Γ') Δ')
            (HasGates.weaken (hyps₂ := prem₁ :: hyps) (fun _ h => List.mem_cons_of_mem _ h) hSeq)
          let hyps₁ := qfOutF n (conjQF (.conj φ' ψ' :: Γ')) inF
              (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: prem₁ :: hyps
          let hSub₁ : ∀ ψ ∈ hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          let hSubTop : ∀ ψ ∈ prem₁ :: hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ h
          let spC := qfCircuit_hasGates n (.conj (.conj φ' ψ') (conjQF Γ')) (HasGates.weaken hSubTop sp.2.2.1)
          let dAnd := EF0.iffMP spC.2.2.2.2 (EF0.hyp hyps₁ _ List.mem_cons_self)
          let spPair := qfCircuit_hasGates n (.conj φ' ψ') spC.2.2.1
          let dPair := EF0.iffMP spPair.2.2.2.2 (EF0.andElimL dAnd)
          let spPrem := qfCircuit_hasGates n (seqQFFormula (φ' :: ψ' :: Γ') Δ') (HasGates.weaken hSub₁ hPrem)
          let spC1 := qfCircuit_hasGates n (.conj φ' (conjQF (ψ' :: Γ'))) spPrem.2.2.1
          let spC2 := qfCircuit_hasGates n (.conj ψ' (conjQF Γ')) spC1.2.2.2.1
          let dφ := EF0.iffMP (efQFSameInputs φ' n spPair.2.2.1 spC1.2.2.1) (EF0.andElimL dPair)
          let dψ := EF0.iffMP (efQFSameInputs ψ' n spPair.2.2.2.1 spC2.2.2.1) (EF0.andElimR dPair)
          let dG := EF0.iffMP (efQFSameInputs (conjQF Γ') n spC.2.2.2.1 spC2.2.2.2.1) (EF0.andElimR dAnd)
          let dC2 := EF0.iffMPR spC2.2.2.2.2 (EF0.andIntro dψ dG)
          let dC1 := EF0.iffMPR spC1.2.2.2.2 (EF0.andIntro dφ dC2)
          let dDisj0 := efSeqPremDisj n (φ' :: ψ' :: Γ') Δ' (HasGates.weaken hSub₁ hPrem)
            (EF0.hyp hyps₁ _ (List.mem_cons_of_mem _ List.mem_cons_self)) dC1
          let dΔ_same := efQFSameInputs (disjQF Δ') n spPrem.2.2.2.1 (HasGates.weaken hSubTop sp.2.2.2.1)
          let dBody := EF0.iffMP dΔ_same dDisj0
          exact ⟨efSeqWrap1_le n (.conj φ' ψ' :: Γ') Δ' hSeq pBody dBody
            (seqBody_scaled_le4 _ _ _ _ (by have hc := coreC_ge; omega))⟩)
  | conjR h1 h2 ih1 ih2 =>
      rename_i ctx' Γ' Δ' tgt' φ' ψ'
      obtain ⟨P₁, hP₁⟩ := ih1 ht
      obtain ⟨P₂, hP₂⟩ := ih2 ht
      let pBody := ((PolyBound.const 200).mul (((efQFCongrPoly (conjQF Γ')).add
        (efQFCongrPoly (disjQF Δ'))).add ((efQFCongrPoly φ').add (efQFCongrPoly ψ')))).add
        (PolyBound.const (5000 * coreC + 1000))
      exact efSeqStep2 Γ' (.conj φ' ψ' :: Δ') Γ' (φ' :: Δ') Γ' (ψ' :: Δ') P₁ P₂ (efSeqPoly2 pBody) hP₁ hP₂
        (fun {M} n {hyps inF inNeg inNeg₁ inNeg₂ g g₁ g₂} hSeq hP1 hP2 => by
          let prem₁ := outVecF (seqCircuit n Γ' (φ' :: Δ')) inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩
          let prem₂ := outVecF (seqCircuit n Γ' (ψ' :: Δ')) inF inNeg₂ g₂ ⟨0, Nat.one_pos⟩
          let sp := qfCircuit_hasGates n (seqQFFormula Γ' (.conj φ' ψ' :: Δ'))
            (HasGates.weaken (hyps₂ := prem₂ :: prem₁ :: hyps)
              (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hSeq)
          let hyps₁ := qfOutF n (conjQF Γ') inF
              (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: prem₂ :: prem₁ :: hyps
          let hSub₁ : ∀ ψ ∈ hyps, ψ ∈ hyps₁ := fun _ h =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          let hSubTop : ∀ ψ ∈ prem₂ :: prem₁ :: hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ h
          let spD := qfCircuit_hasGates n (.disj (.conj φ' ψ') (disjQF Δ')) (HasGates.weaken hSubTop sp.2.2.2.1)
          let spPair := qfCircuit_hasGates n (.conj φ' ψ') spD.2.2.1
          let spP1 := qfCircuit_hasGates n (seqQFFormula Γ' (φ' :: Δ')) (HasGates.weaken hSub₁ hP1)
          let spP2 := qfCircuit_hasGates n (seqQFFormula Γ' (ψ' :: Δ')) (HasGates.weaken hSub₁ hP2)
          let dG1 := EF0.iffMP (efQFSameInputs (conjQF Γ') n (HasGates.weaken hSubTop sp.2.2.1) spP1.2.2.1)
            (EF0.hyp hyps₁ _ List.mem_cons_self)
          let dG2 := EF0.iffMP (efQFSameInputs (conjQF Γ') n (HasGates.weaken hSubTop sp.2.2.1) spP2.2.2.1)
            (EF0.hyp hyps₁ _ List.mem_cons_self)
          let dDisj1 := efSeqPremDisj n Γ' (φ' :: Δ') (HasGates.weaken hSub₁ hP1)
            (EF0.hyp hyps₁ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) dG1
          let dDisj2 := efSeqPremDisj n Γ' (ψ' :: Δ') (HasGates.weaken hSub₁ hP2)
            (EF0.hyp hyps₁ _ (List.mem_cons_of_mem _ List.mem_cons_self)) dG2
          let spD1 := qfCircuit_hasGates n (.disj φ' (disjQF Δ')) spP1.2.2.2.1
          let spD2 := qfCircuit_hasGates n (.disj ψ' (disjQF Δ')) spP2.2.2.2.1
          let dOr1 := EF0.iffMP spD1.2.2.2.2 dDisj1
          let dOr2 := EF0.iffMP spD2.2.2.2.2 dDisj2
          let dΔ1 := efQFSameInputs (disjQF Δ') n spD1.2.2.2.1 spD.2.2.2.1
          let dΔ2 := efQFSameInputs (disjQF Δ') n spD2.2.2.2.1 spD.2.2.2.1
          let dφ_same := efQFSameInputs φ' n spD1.2.2.1 spPair.2.2.1
          let dψ_same := efQFSameInputs ψ' n spD2.2.2.1 spPair.2.2.2.1
          let goal := qfOutF n (disjQF (.conj φ' ψ' :: Δ')) inF (subNeg (ctx' * n) g sp.2.1) (subG (ctx' * n) g sp.2.1)
          let dOrR1 : EF0 hyps₁ ((qfOutOf spD1.2.2.2.1).imp goal) _ :=
            EF0.deduct (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spD.2.2.2.2)
              (EF0.orIntroR _ (EF0.iffMP (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dΔ1)
                (EF0.hyp _ _ List.mem_cons_self))))
          let dOrR2 : EF0 hyps₁ ((qfOutOf spD2.2.2.2.1).imp goal) _ :=
            EF0.deduct (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spD.2.2.2.2)
              (EF0.orIntroR _ (EF0.iffMP (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dΔ2)
                (EF0.hyp _ _ List.mem_cons_self))))
          let dMid : EF0 hyps₁ ((qfOutOf spD1.2.2.1).imp goal) _ := EF0.deduct (by
            let hypsL := qfOutOf spD1.2.2.1 :: hyps₁
            let hSubL : ∀ ψ ∈ hyps₁, ψ ∈ hypsL := fun _ h => List.mem_cons_of_mem _ h
            let dφ := EF0.iffMP (EF0.weaken hSubL dφ_same) (EF0.hyp hypsL _ List.mem_cons_self)
            let dLeftψ : EF0 hypsL ((qfOutOf spD2.2.2.1).imp goal) _ := EF0.deduct (by
              let hypsR := qfOutOf spD2.2.2.1 :: hypsL
              let hSubR : ∀ ψ ∈ hypsL, ψ ∈ hypsR := fun _ h => List.mem_cons_of_mem _ h
              let dψ := EF0.iffMP (EF0.weaken hSubR (EF0.weaken hSubL dψ_same)) (EF0.hyp hypsR _ List.mem_cons_self)
              let dConj := EF0.iffMPR (EF0.weaken hSubR (EF0.weaken hSubL spPair.2.2.2.2))
                (EF0.andIntro (EF0.weaken hSubR dφ) dψ)
              exact EF0.iffMPR (EF0.weaken hSubR (EF0.weaken hSubL spD.2.2.2.2)) (EF0.orIntroL _ dConj))
            exact EF0.orElim (EF0.weaken hSubL dOr2) dLeftψ (EF0.weaken hSubL dOrR2))
          let dBody := EF0.orElim dOr1 dMid dOrR1
          exact ⟨efSeqWrap2_le n Γ' (.conj φ' ψ' :: Δ') hSeq pBody dBody
            (seqBody_scaled_le4 _ _ _ _ (by have hc := coreC_ge; omega))⟩)
  | disjL h1 h2 ih1 ih2 =>
      rename_i ctx' Γ' Δ' tgt' φ' ψ'
      obtain ⟨P₁, hP₁⟩ := ih1 ht
      obtain ⟨P₂, hP₂⟩ := ih2 ht
      let pBody := ((PolyBound.const 200).mul (((efQFCongrPoly (conjQF Γ')).add
        (efQFCongrPoly (disjQF Δ'))).add ((efQFCongrPoly φ').add (efQFCongrPoly ψ')))).add
        (PolyBound.const (5000 * coreC + 1000))
      exact efSeqStep2 (.disj φ' ψ' :: Γ') Δ' (φ' :: Γ') Δ' (ψ' :: Γ') Δ' P₁ P₂ (efSeqPoly2 pBody) hP₁ hP₂
        (fun {M} n {hyps inF inNeg inNeg₁ inNeg₂ g g₁ g₂} hSeq hP1 hP2 => by
          let prem₁ := outVecF (seqCircuit n (φ' :: Γ') Δ') inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩
          let prem₂ := outVecF (seqCircuit n (ψ' :: Γ') Δ') inF inNeg₂ g₂ ⟨0, Nat.one_pos⟩
          let sp := qfCircuit_hasGates n (seqQFFormula (.disj φ' ψ' :: Γ') Δ')
            (HasGates.weaken (hyps₂ := prem₂ :: prem₁ :: hyps)
              (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hSeq)
          let hyps₁ := qfOutF n (conjQF (.disj φ' ψ' :: Γ')) inF
              (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: prem₂ :: prem₁ :: hyps
          let hSub₁ : ∀ ψ ∈ hyps, ψ ∈ hyps₁ := fun _ h =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          let hSubTop : ∀ ψ ∈ prem₂ :: prem₁ :: hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ h
          let spC := qfCircuit_hasGates n (.conj (.disj φ' ψ') (conjQF Γ')) (HasGates.weaken hSubTop sp.2.2.1)
          let dAnd := EF0.iffMP spC.2.2.2.2 (EF0.hyp hyps₁ _ List.mem_cons_self)
          let spDisj := qfCircuit_hasGates n (.disj φ' ψ') spC.2.2.1
          let dOr := EF0.iffMP spDisj.2.2.2.2 (EF0.andElimL dAnd)
          let spP1 := qfCircuit_hasGates n (seqQFFormula (φ' :: Γ') Δ') (HasGates.weaken hSub₁ hP1)
          let spP2 := qfCircuit_hasGates n (seqQFFormula (ψ' :: Γ') Δ') (HasGates.weaken hSub₁ hP2)
          let spC1 := qfCircuit_hasGates n (.conj φ' (conjQF Γ')) spP1.2.2.1
          let spC2 := qfCircuit_hasGates n (.conj ψ' (conjQF Γ')) spP2.2.2.1
          let dG1 := EF0.iffMP (efQFSameInputs (conjQF Γ') n spC.2.2.2.1 spC1.2.2.2.1) (EF0.andElimR dAnd)
          let dG2 := EF0.iffMP (efQFSameInputs (conjQF Γ') n spC.2.2.2.1 spC2.2.2.2.1) (EF0.andElimR dAnd)
          let dφ_same := efQFSameInputs φ' n spDisj.2.2.1 spC1.2.2.1
          let dψ_same := efQFSameInputs ψ' n spDisj.2.2.2.1 spC2.2.2.1
          let dΔ1 := efQFSameInputs (disjQF Δ') n spP1.2.2.2.1 (HasGates.weaken hSubTop sp.2.2.2.1)
          let dΔ2 := efQFSameInputs (disjQF Δ') n spP2.2.2.2.1 (HasGates.weaken hSubTop sp.2.2.2.1)
          let goal := qfOutF n (disjQF Δ') inF (subNeg (ctx' * n) g sp.2.1) (subG (ctx' * n) g sp.2.1)
          let dL : EF0 hyps₁ ((qfOutOf spDisj.2.2.1).imp goal) _ := EF0.deduct (by
            let hypsL := qfOutOf spDisj.2.2.1 :: hyps₁
            let hSubL : ∀ ψ ∈ hyps₁, ψ ∈ hypsL := fun _ h => List.mem_cons_of_mem _ h
            let dC1 := EF0.iffMPR (EF0.weaken hSubL spC1.2.2.2.2)
              (EF0.andIntro (EF0.iffMP (EF0.weaken hSubL dφ_same) (EF0.hyp hypsL _ List.mem_cons_self))
                (EF0.weaken hSubL dG1))
            let dOut1 := efSeqPremDisj n (φ' :: Γ') Δ' (HasGates.weaken hSubL (HasGates.weaken hSub₁ hP1))
              (EF0.hyp hypsL _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)))) dC1
            exact EF0.iffMP (EF0.weaken hSubL dΔ1) dOut1)
          let dR : EF0 hyps₁ ((qfOutOf spDisj.2.2.2.1).imp goal) _ := EF0.deduct (by
            let hypsR := qfOutOf spDisj.2.2.2.1 :: hyps₁
            let hSubR : ∀ ψ ∈ hyps₁, ψ ∈ hypsR := fun _ h => List.mem_cons_of_mem _ h
            let dC2 := EF0.iffMPR (EF0.weaken hSubR spC2.2.2.2.2)
              (EF0.andIntro (EF0.iffMP (EF0.weaken hSubR dψ_same) (EF0.hyp hypsR _ List.mem_cons_self))
                (EF0.weaken hSubR dG2))
            let dOut2 := efSeqPremDisj n (ψ' :: Γ') Δ' (HasGates.weaken hSubR (HasGates.weaken hSub₁ hP2))
              (EF0.hyp hypsR _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) dC2
            exact EF0.iffMP (EF0.weaken hSubR dΔ2) dOut2)
          let dBody := EF0.orElim dOr dL dR
          exact ⟨efSeqWrap2_le n (.disj φ' ψ' :: Γ') Δ' hSeq pBody dBody
            (seqBody_scaled_le4 _ _ _ _ (by have hc := coreC_ge; omega))⟩)
  | disjR h1 ih =>
      rename_i ctx' Γ' Δ' tgt' φ' ψ'
      obtain ⟨P₁, hP₁⟩ := ih ht
      let pBody := ((PolyBound.const 200).mul (((efQFCongrPoly (conjQF Γ')).add
        (efQFCongrPoly (disjQF Δ'))).add ((efQFCongrPoly φ').add (efQFCongrPoly ψ')))).add
        (PolyBound.const (5000 * coreC + 1000))
      exact efSeqStep1 Γ' (.disj φ' ψ' :: Δ') Γ' (φ' :: ψ' :: Δ') P₁ (efSeqPoly1 pBody) hP₁
        (fun {M} n {hyps inF inNeg inNeg₁ g g₁} hSeq hPrem => by
          let prem₁ := outVecF (seqCircuit n Γ' (φ' :: ψ' :: Δ')) inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩
          let sp := qfCircuit_hasGates n (seqQFFormula Γ' (.disj φ' ψ' :: Δ'))
            (HasGates.weaken (hyps₂ := prem₁ :: hyps) (fun _ h => List.mem_cons_of_mem _ h) hSeq)
          let hyps₁ := qfOutF n (conjQF Γ') inF (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: prem₁ :: hyps
          let hSub₁ : ∀ ψ ∈ hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          let hSubTop : ∀ ψ ∈ prem₁ :: hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ h
          let spD := qfCircuit_hasGates n (.disj (.disj φ' ψ') (disjQF Δ')) (HasGates.weaken hSubTop sp.2.2.2.1)
          let spPair := qfCircuit_hasGates n (.disj φ' ψ') spD.2.2.1
          let spPrem := qfCircuit_hasGates n (seqQFFormula Γ' (φ' :: ψ' :: Δ')) (HasGates.weaken hSub₁ hPrem)
          let dG := EF0.iffMP (efQFSameInputs (conjQF Γ') n (HasGates.weaken hSubTop sp.2.2.1) spPrem.2.2.1)
            (EF0.hyp hyps₁ _ List.mem_cons_self)
          let dDisj0 := efSeqPremDisj n Γ' (φ' :: ψ' :: Δ') (HasGates.weaken hSub₁ hPrem)
            (EF0.hyp hyps₁ _ (List.mem_cons_of_mem _ List.mem_cons_self)) dG
          let spD1 := qfCircuit_hasGates n (.disj φ' (disjQF (ψ' :: Δ'))) spPrem.2.2.2.1
          let spD2 := qfCircuit_hasGates n (.disj ψ' (disjQF Δ')) spD1.2.2.2.1
          let dφ_same := efQFSameInputs φ' n spD1.2.2.1 spPair.2.2.1
          let dψ_same := efQFSameInputs ψ' n spD2.2.2.1 spPair.2.2.2.1
          let dΔ_same := efQFSameInputs (disjQF Δ') n spD2.2.2.2.1 spD.2.2.2.1
          let goal := qfOutF n (disjQF (.disj φ' ψ' :: Δ')) inF (subNeg (ctx' * n) g sp.2.1) (subG (ctx' * n) g sp.2.1)
          let dφ_goal : EF0 hyps₁ ((qfOutOf spD1.2.2.1).imp goal) _ :=
            EF0.deduct (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spD.2.2.2.2)
              (EF0.orIntroL _ (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spPair.2.2.2.2)
                (EF0.orIntroL _ (EF0.iffMP (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dφ_same)
                  (EF0.hyp _ _ List.mem_cons_self))))))
          let dψ_goal : EF0 hyps₁ ((qfOutOf spD2.2.2.1).imp goal) _ :=
            EF0.deduct (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spD.2.2.2.2)
              (EF0.orIntroL _ (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spPair.2.2.2.2)
                (EF0.orIntroR _ (EF0.iffMP (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dψ_same)
                  (EF0.hyp _ _ List.mem_cons_self))))))
          let dΔ_goal : EF0 hyps₁ ((qfOutOf spD2.2.2.2.1).imp goal) _ :=
            EF0.deduct (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spD.2.2.2.2)
              (EF0.orIntroR _ (EF0.iffMP (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dΔ_same)
                (EF0.hyp _ _ List.mem_cons_self))))
          let dRest := EF0.deduct (EF0.orElim
            (EF0.iffMP (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spD2.2.2.2.2)
              (EF0.hyp _ _ List.mem_cons_self))
            (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dψ_goal)
            (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) dΔ_goal))
          let dBody := EF0.orElim (EF0.iffMP spD1.2.2.2.2 dDisj0) dφ_goal dRest
          exact ⟨efSeqWrap1_le n Γ' (.disj φ' ψ' :: Δ') hSeq pBody dBody
            (seqBody_scaled_le4 _ _ _ _ (by have hc := coreC_ge; omega))⟩)
  | implL h1 h2 ih1 ih2 =>
      rename_i ctx' Γ' Δ' tgt' φ' ψ'
      obtain ⟨P₁, hP₁⟩ := ih1 ht
      obtain ⟨P₂, hP₂⟩ := ih2 ht
      let pBody := ((PolyBound.const 200).mul (((efQFCongrPoly (conjQF Γ')).add
        (efQFCongrPoly (disjQF Δ'))).add ((efQFCongrPoly φ').add (efQFCongrPoly ψ')))).add
        (PolyBound.const (5000 * coreC + 1000))
      exact efSeqStep2 (.impl φ' ψ' :: Γ') Δ' Γ' (φ' :: Δ') (ψ' :: Γ') Δ' P₁ P₂ (efSeqPoly2 pBody) hP₁ hP₂
        (fun {M} n {hyps inF inNeg inNeg₁ inNeg₂ g g₁ g₂} hSeq hP1 hP2 => by
          let prem₁ := outVecF (seqCircuit n Γ' (φ' :: Δ')) inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩
          let prem₂ := outVecF (seqCircuit n (ψ' :: Γ') Δ') inF inNeg₂ g₂ ⟨0, Nat.one_pos⟩
          let sp := qfCircuit_hasGates n (seqQFFormula (.impl φ' ψ' :: Γ') Δ')
            (HasGates.weaken (hyps₂ := prem₂ :: prem₁ :: hyps)
              (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hSeq)
          let hyps₁ := qfOutF n (conjQF (.impl φ' ψ' :: Γ')) inF
              (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: prem₂ :: prem₁ :: hyps
          let hSub₁ : ∀ ψ ∈ hyps, ψ ∈ hyps₁ := fun _ h =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          let hSubTop : ∀ ψ ∈ prem₂ :: prem₁ :: hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ h
          let spC := qfCircuit_hasGates n (.conj (.impl φ' ψ') (conjQF Γ')) (HasGates.weaken hSubTop sp.2.2.1)
          let dAnd := EF0.iffMP spC.2.2.2.2 (EF0.hyp hyps₁ _ List.mem_cons_self)
          let spImp := qfCircuit_hasGates n (.impl φ' ψ') spC.2.2.1
          let dImp := EF0.iffMP spImp.2.2.2.2 (EF0.andElimL dAnd)
          let spP1 := qfCircuit_hasGates n (seqQFFormula Γ' (φ' :: Δ')) (HasGates.weaken hSub₁ hP1)
          let spP2 := qfCircuit_hasGates n (seqQFFormula (ψ' :: Γ') Δ') (HasGates.weaken hSub₁ hP2)
          let spD1 := qfCircuit_hasGates n (.disj φ' (disjQF Δ')) spP1.2.2.2.1
          let spC2 := qfCircuit_hasGates n (.conj ψ' (conjQF Γ')) spP2.2.2.1
          let dG1 := EF0.iffMP (efQFSameInputs (conjQF Γ') n spC.2.2.2.1 spP1.2.2.1) (EF0.andElimR dAnd)
          let dG2 := EF0.iffMP (efQFSameInputs (conjQF Γ') n spC.2.2.2.1 spC2.2.2.2.1) (EF0.andElimR dAnd)
          let dDisj1 := efSeqPremDisj n Γ' (φ' :: Δ') (HasGates.weaken hSub₁ hP1)
            (EF0.hyp hyps₁ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) dG1
          let dφ_same := efQFSameInputs φ' n spD1.2.2.1 spImp.2.2.1
          let dψ_same := efQFSameInputs ψ' n spImp.2.2.2.1 spC2.2.2.1
          let dΔ1 := efQFSameInputs (disjQF Δ') n spD1.2.2.2.1 (HasGates.weaken hSubTop sp.2.2.2.1)
          let dΔ2 := efQFSameInputs (disjQF Δ') n spP2.2.2.2.1 (HasGates.weaken hSubTop sp.2.2.2.1)
          let goal := qfOutF n (disjQF Δ') inF (subNeg (ctx' * n) g sp.2.1) (subG (ctx' * n) g sp.2.1)
          let dL : EF0 hyps₁ ((qfOutOf spD1.2.2.1).imp goal) _ := EF0.deduct (by
            let hypsL := qfOutOf spD1.2.2.1 :: hyps₁
            let hSubL : ∀ ψ ∈ hyps₁, ψ ∈ hypsL := fun _ h => List.mem_cons_of_mem _ h
            let dφ := EF0.iffMP (EF0.weaken hSubL dφ_same) (EF0.hyp hypsL _ List.mem_cons_self)
            let dψ := EF0.iffMP (EF0.weaken hSubL dψ_same) (EF0.mp dφ (EF0.weaken hSubL dImp))
            let dC2 := EF0.iffMPR (EF0.weaken hSubL spC2.2.2.2.2) (EF0.andIntro dψ (EF0.weaken hSubL dG2))
            let dOut2 := efSeqPremDisj n (ψ' :: Γ') Δ' (HasGates.weaken hSubL (HasGates.weaken hSub₁ hP2))
              (EF0.hyp hypsL _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) dC2
            exact EF0.iffMP (EF0.weaken hSubL dΔ2) dOut2)
          let dBody := EF0.orElim (EF0.iffMP spD1.2.2.2.2 dDisj1) dL (EF0.iffToImp dΔ1)
          exact ⟨efSeqWrap2_le n (.impl φ' ψ' :: Γ') Δ' hSeq pBody dBody
            (seqBody_scaled_le4 _ _ _ _ (by have hc := coreC_ge; omega))⟩)
  | implR h1 ih =>
      rename_i ctx' Γ' Δ' tgt' φ' ψ'
      obtain ⟨P₁, hP₁⟩ := ih ht
      let pBody := ((PolyBound.const 200).mul (((efQFCongrPoly (conjQF Γ')).add
        (efQFCongrPoly (disjQF Δ'))).add ((efQFCongrPoly φ').add (efQFCongrPoly ψ')))).add
        (PolyBound.const (5000 * coreC + 1000))
      exact efSeqStep1 Γ' (.impl φ' ψ' :: Δ') (φ' :: Γ') (ψ' :: Δ') P₁ (efSeqPoly1 pBody) hP₁
        (fun {M} n {hyps inF inNeg inNeg₁ g g₁} hSeq hPrem => by
          let prem₁ := outVecF (seqCircuit n (φ' :: Γ') (ψ' :: Δ')) inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩
          let sp := qfCircuit_hasGates n (seqQFFormula Γ' (.impl φ' ψ' :: Δ'))
            (HasGates.weaken (hyps₂ := prem₁ :: hyps) (fun _ h => List.mem_cons_of_mem _ h) hSeq)
          let hyps₁ := qfOutF n (conjQF Γ') inF (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: prem₁ :: hyps
          let hSub₁ : ∀ ψ ∈ hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          let hSubTop : ∀ ψ ∈ prem₁ :: hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ h
          let spD := qfCircuit_hasGates n (.disj (.impl φ' ψ') (disjQF Δ')) (HasGates.weaken hSubTop sp.2.2.2.1)
          let spImp := qfCircuit_hasGates n (.impl φ' ψ') spD.2.2.1
          let spPrem := qfCircuit_hasGates n (seqQFFormula (φ' :: Γ') (ψ' :: Δ')) (HasGates.weaken hSub₁ hPrem)
          let spC1 := qfCircuit_hasGates n (.conj φ' (conjQF Γ')) spPrem.2.2.1
          let spD1 := qfCircuit_hasGates n (.disj ψ' (disjQF Δ')) spPrem.2.2.2.1
          let dG := EF0.iffMP (efQFSameInputs (conjQF Γ') n (HasGates.weaken hSubTop sp.2.2.1) spC1.2.2.2.1)
            (EF0.hyp hyps₁ _ List.mem_cons_self)
          let dφ_same := efQFSameInputs φ' n spImp.2.2.1 spC1.2.2.1
          let dψ_same := efQFSameInputs ψ' n spD1.2.2.1 spImp.2.2.2.1
          let dΔ_same := efQFSameInputs (disjQF Δ') n spD1.2.2.2.1 spD.2.2.2.1
          let goal := qfOutF n (disjQF (.impl φ' ψ' :: Δ')) inF (subNeg (ctx' * n) g sp.2.1) (subG (ctx' * n) g sp.2.1)
          let dPos : EF0 hyps₁ ((qfOutOf spImp.2.2.1).imp goal) _ := EF0.deduct (by
            let hypsP := qfOutOf spImp.2.2.1 :: hyps₁
            let hSubP : ∀ ψ ∈ hyps₁, ψ ∈ hypsP := fun _ h => List.mem_cons_of_mem _ h
            let dφ := EF0.iffMP (EF0.weaken hSubP dφ_same) (EF0.hyp hypsP _ List.mem_cons_self)
            let dC1 := EF0.iffMPR (EF0.weaken hSubP spC1.2.2.2.2) (EF0.andIntro dφ (EF0.weaken hSubP dG))
            let dDisj1 := efSeqPremDisj n (φ' :: Γ') (ψ' :: Δ')
              (HasGates.weaken hSubP (HasGates.weaken hSub₁ hPrem))
              (EF0.hyp hypsP _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) dC1
            let dψ_goal : EF0 hypsP ((qfOutOf spD1.2.2.1).imp goal) _ :=
              EF0.deduct (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ (hSubP _ h)) spD.2.2.2.2)
                (EF0.orIntroL _ (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ (hSubP _ h)) spImp.2.2.2.2)
                  (efImpOfPos _ (EF0.iffMP (EF0.weaken (fun _ h => List.mem_cons_of_mem _ (hSubP _ h)) dψ_same)
                    (EF0.hyp _ _ List.mem_cons_self))))))
            let dΔ_goal : EF0 hypsP ((qfOutOf spD1.2.2.2.1).imp goal) _ :=
              EF0.deduct (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ (hSubP _ h)) spD.2.2.2.2)
                (EF0.orIntroR _ (EF0.iffMP (EF0.weaken (fun _ h => List.mem_cons_of_mem _ (hSubP _ h)) dΔ_same)
                  (EF0.hyp _ _ List.mem_cons_self))))
            exact EF0.orElim (EF0.iffMP (EF0.weaken hSubP spD1.2.2.2.2) dDisj1) dψ_goal dΔ_goal)
          let dNeg : EF0 hyps₁ (((qfOutOf spImp.2.2.1).neg).imp goal) _ :=
            EF0.deduct (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spD.2.2.2.2)
              (EF0.orIntroL _ (EF0.iffMPR (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) spImp.2.2.2.2)
                (efExFalsoImp (EF0.hyp _ _ List.mem_cons_self)))))
          let dBody := EF0.byCases dPos dNeg
          exact ⟨efSeqWrap1_le n Γ' (.impl φ' ψ' :: Δ') hSeq pBody dBody
            (seqBody_scaled_le4 _ _ _ _ (by have hc := coreC_ge; omega))⟩)
  | cut A h1 h2 ih1 ih2 =>
      rename_i ctx' Γ' Δ' tgt'
      obtain ⟨P₁, hP₁⟩ := ih1 ht
      obtain ⟨P₂, hP₂⟩ := ih2 ht
      let pBody := ((PolyBound.const 30).mul (((efQFCongrPoly (conjQF Γ')).add
        (efQFCongrPoly (disjQF Δ'))).add (efQFCongrPoly A))).add (PolyBound.const (2000 * coreC + 500))
      exact efSeqStep2 Γ' Δ' Γ' (A :: Δ') (A :: Γ') Δ' P₁ P₂ (efSeqPoly2 pBody) hP₁ hP₂
        (fun {M} n {hyps inF inNeg inNeg₁ inNeg₂ g g₁ g₂} hSeq hP1 hP2 => by
          let prem₁ := outVecF (seqCircuit n Γ' (A :: Δ')) inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩
          let prem₂ := outVecF (seqCircuit n (A :: Γ') Δ') inF inNeg₂ g₂ ⟨0, Nat.one_pos⟩
          let sp := qfCircuit_hasGates n (seqQFFormula Γ' Δ')
            (HasGates.weaken (hyps₂ := prem₂ :: prem₁ :: hyps)
              (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hSeq)
          let hyps₁ := qfOutF n (conjQF Γ') inF
              (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: prem₂ :: prem₁ :: hyps
          let hSub₁ : ∀ ψ ∈ hyps, ψ ∈ hyps₁ := fun _ h =>
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
          let hSubTop : ∀ ψ ∈ prem₂ :: prem₁ :: hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ h
          let spP1 := qfCircuit_hasGates n (seqQFFormula Γ' (A :: Δ')) (HasGates.weaken hSub₁ hP1)
          let spP2 := qfCircuit_hasGates n (seqQFFormula (A :: Γ') Δ') (HasGates.weaken hSub₁ hP2)
          let spD1 := qfCircuit_hasGates n (.disj A (disjQF Δ')) spP1.2.2.2.1
          let spC2 := qfCircuit_hasGates n (.conj A (conjQF Γ')) spP2.2.2.1
          let dG1 := EF0.iffMP (efQFSameInputs (conjQF Γ') n (HasGates.weaken hSubTop sp.2.2.1) spP1.2.2.1)
            (EF0.hyp hyps₁ _ List.mem_cons_self)
          let dG2 := EF0.iffMP (efQFSameInputs (conjQF Γ') n (HasGates.weaken hSubTop sp.2.2.1) spC2.2.2.2.1)
            (EF0.hyp hyps₁ _ List.mem_cons_self)
          let dDisj1 := efSeqPremDisj n Γ' (A :: Δ') (HasGates.weaken hSub₁ hP1)
            (EF0.hyp hyps₁ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) dG1
          let dA_same := efQFSameInputs A n spD1.2.2.1 spC2.2.2.1
          let dΔ1 := efQFSameInputs (disjQF Δ') n spD1.2.2.2.1 (HasGates.weaken hSubTop sp.2.2.2.1)
          let dΔ2 := efQFSameInputs (disjQF Δ') n spP2.2.2.2.1 (HasGates.weaken hSubTop sp.2.2.2.1)
          let goal := qfOutF n (disjQF Δ') inF (subNeg (ctx' * n) g sp.2.1) (subG (ctx' * n) g sp.2.1)
          let dCut : EF0 hyps₁ ((qfOutOf spD1.2.2.1).imp goal) _ := EF0.deduct (by
            let hypsL := qfOutOf spD1.2.2.1 :: hyps₁
            let hSubL : ∀ ψ ∈ hyps₁, ψ ∈ hypsL := fun _ h => List.mem_cons_of_mem _ h
            let dC2 := EF0.iffMPR (EF0.weaken hSubL spC2.2.2.2.2)
              (EF0.andIntro (EF0.iffMP (EF0.weaken hSubL dA_same) (EF0.hyp hypsL _ List.mem_cons_self))
                (EF0.weaken hSubL dG2))
            let dOut2 := efSeqPremDisj n (A :: Γ') Δ' (HasGates.weaken hSubL (HasGates.weaken hSub₁ hP2))
              (EF0.hyp hypsL _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) dC2
            exact EF0.iffMP (EF0.weaken hSubL dΔ2) dOut2)
          let dBody := EF0.orElim (EF0.iffMP spD1.2.2.2.2 dDisj1) dCut (EF0.iffToImp dΔ1)
          exact ⟨efSeqWrap2_le n Γ' Δ' hSeq pBody dBody
            (seqBody_scaled_le3 _ _ _ (by have hc := coreC_ge; omega))⟩)
  | eqRefl t =>
      rename_i ctx' Γ' Δ' tgt'
      let pBody := ((((funcSamePoly t.toFunc).add ((lenPoly t.toFunc).mul (PolyBound.const (5 * coreC)))).add
        (((lenPoly t.toFunc).add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC)))).add
        (PolyBound.const (20 * coreC + 20)))
      refine ⟨efSeqPoly0 pBody, efSeqStep0 Γ' (.eq t t :: Δ') (efSeqPoly0 pBody)
        (fun {M} n {hyps inF inNeg g} hSeq => by
          let sp := qfCircuit_hasGates n (seqQFFormula Γ' (.eq t t :: Δ')) hSeq
          let hyps' := qfOutF n (conjQF Γ') inF (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: hyps
          let hSub : ∀ ψ ∈ hyps, ψ ∈ hyps' := fun _ hψ => List.mem_cons_of_mem _ hψ
          let spD := qfCircuit_hasGates n (.disj (.eq t t) (disjQF Δ')) (HasGates.weaken hSub sp.2.2.2.1)
          let spEq := qfCircuit_hasGates n (.eq t t) spD.2.2.1
          let dSame := ef_func_same_inputs t.toFunc n spEq.2.2.1 spEq.2.2.2.1
          let dBody := EF0.iffMPR spD.2.2.2.2 (EF0.orIntroL _
            (EF0.iffMPR (by simpa only [Nat.max_self] using spEq.2.2.2.2) dSame))
          exact ⟨efSeqWrap0_le n Γ' (.eq t t :: Δ') hSeq pBody dBody (by
            have ha1 := PolyBound.le_eval_add (funcSamePoly t.toFunc)
              ((lenPoly t.toFunc).mul (PolyBound.const (5 * coreC))) n
            rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
            have ha2 := PolyBound.le_eval_add (lenPoly t.toFunc) (PolyBound.const 1) n
            rw [PolyBound.eval_const] at ha2
            have h2 : ((lenPoly t.toFunc).eval n + 1) * (130 * coreC) ≤
                (((lenPoly t.toFunc).add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))).eval n := by
              rw [PolyBound.eval_mul, PolyBound.eval_const]; exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ 1)
            have ha3 := PolyBound.le_eval_add
              ((funcSamePoly t.toFunc).add ((lenPoly t.toFunc).mul (PolyBound.const (5 * coreC))))
              (((lenPoly t.toFunc).add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))) n
            have ha4 := PolyBound.le_eval_add
              (((funcSamePoly t.toFunc).add ((lenPoly t.toFunc).mul (PolyBound.const (5 * coreC)))).add
                (((lenPoly t.toFunc).add (PolyBound.const 1)).mul (PolyBound.const (130 * coreC))))
              (PolyBound.const (20 * coreC + 20)) n
            rw [PolyBound.eval_const] at ha4
            have hc := coreC_ge; dsimp only [pBody]; omega)⟩)⟩
  | eqSubst t₁ t₂ φ => exact seqGate_eqSubst t₁ t₂ φ _ _
  | weaken hΓ hΔ h1 ih =>
      rename_i ctx' Γ₁ Γ₂ Δ₁ Δ₂ tgt'
      obtain ⟨P₁, hP₁⟩ := ih ht
      let pG : PolyBound := (Γ₁.map (fun γ => efQFCongrPoly γ)).foldl PolyBound.max (PolyBound.const 1)
      let pD : PolyBound := (Δ₁.map (fun δ => efQFCongrPoly δ)).foldl PolyBound.max (PolyBound.const 1)
      let pG_in := ((PolyBound.const (Γ₂.length * (20 * coreC + 25) + 10)).add pG).add
        (PolyBound.const (20 * coreC + 20))
      let pD_in := ((PolyBound.const (Δ₂.length * (20 * coreC + 25) + 10)).add pD).add
        (PolyBound.const (20 * coreC + 20))
      let pBody := ((PolyBound.const Γ₁.length).mul pG_in).add
        (((PolyBound.const Δ₁.length).mul pD_in).add (PolyBound.const (100 * coreC + 50)))
      exact efSeqStep1 Γ₂ Δ₂ Γ₁ Δ₁ P₁ (efSeqPoly1 pBody) hP₁
        (fun {M} n {hyps inF inNeg inNeg₁ g g₁} hSeq hPrem => by
          let prem₁ := outVecF (seqCircuit n Γ₁ Δ₁) inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩
          let sp := qfCircuit_hasGates n (seqQFFormula Γ₂ Δ₂)
            (HasGates.weaken (hyps₂ := prem₁ :: hyps) (fun _ h => List.mem_cons_of_mem _ h) hSeq)
          let hyps₁ := qfOutF n (conjQF Γ₂) inF (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: prem₁ :: hyps
          let hSub₁ : ∀ ψ ∈ hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          let hSubTop : ∀ ψ ∈ prem₁ :: hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ h
          let spPrem := qfCircuit_hasGates n (seqQFFormula Γ₁ Δ₁) (HasGates.weaken hSub₁ hPrem)
          obtain ⟨dΓ₁⟩ := efConjQFIntro n Γ₁ spPrem.2.2.1
            (B := Γ₂.length * (20 * coreC + 25) + 10 + pG.eval n + coreC + 10)
            (fun {γ} hmem {inNeg' g'} hγ => by
              obtain ⟨inNegE, gE, hGE, dE⟩ := efConjQFExtract n Γ₂ (HasGates.weaken hSubTop sp.2.2.1) (hΓ γ hmem)
              have hle : (efQFCongrPoly γ).eval n ≤ pG.eval n :=
                mem_le_foldl_max (List.mem_map.mpr ⟨γ, hmem, rfl⟩ : efQFCongrPoly γ ∈ Γ₁.map efQFCongrPoly)
                  (PolyBound.const 1) n
              have dγ := EF0.mp (EF0.hyp hyps₁ _ List.mem_cons_self) dE
              have dsame := efQFSameInputs γ n hGE hγ
              exact ⟨(EF0.iffMP dsame dγ).le (by omega)⟩)
          have dDisj1 := efSeqPremDisj n Γ₁ Δ₁ (HasGates.weaken hSub₁ hPrem)
            (EF0.hyp hyps₁ _ (List.mem_cons_of_mem _ List.mem_cons_self)) dΓ₁
          obtain ⟨dΔ₁⟩ := efDisjQFElimImp n Δ₁ spPrem.2.2.2.1 (qfOutOf (HasGates.weaken hSubTop sp.2.2.2.1))
            (B := Δ₂.length * (20 * coreC + 25) + 10 + pD.eval n + 3 * coreC + 20)
            (fun {δ} hmem {inNeg' g'} hδ => by
              obtain ⟨inNegI, gI, hGI, dI⟩ := efDisjQFIntro n Δ₂ (HasGates.weaken hSubTop sp.2.2.2.1) (hΔ δ hmem)
              have hle : (efQFCongrPoly δ).eval n ≤ pD.eval n :=
                mem_le_foldl_max (List.mem_map.mpr ⟨δ, hmem, rfl⟩ : efQFCongrPoly δ ∈ Δ₁.map efQFCongrPoly)
                  (PolyBound.const 1) n
              have dsame := efQFSameInputs δ n hδ hGI
              exact ⟨(EF0.impTrans (EF0.iffToImp dsame) dI).le (by omega)⟩)
          have dBody := EF0.mp dDisj1 dΔ₁
          exact ⟨efSeqWrap1_le n Γ₂ Δ₂ hSeq pBody dBody (by
            have hc := coreC_ge
            have ha1 := PolyBound.le_eval_add (PolyBound.const (Γ₂.length * (20 * coreC + 25) + 10)) pG n
            have ha2 := PolyBound.le_eval_add ((PolyBound.const (Γ₂.length * (20 * coreC + 25) + 10)).add pG)
              (PolyBound.const (20 * coreC + 20)) n
            have ha3 := PolyBound.le_eval_add (PolyBound.const (Δ₂.length * (20 * coreC + 25) + 10)) pD n
            have ha4 := PolyBound.le_eval_add ((PolyBound.const (Δ₂.length * (20 * coreC + 25) + 10)).add pD)
              (PolyBound.const (20 * coreC + 20)) n
            have ha5 := PolyBound.le_eval_add ((PolyBound.const Δ₁.length).mul pD_in)
              (PolyBound.const (100 * coreC + 50)) n
            have ha6 := PolyBound.le_eval_add ((PolyBound.const Γ₁.length).mul pG_in)
              (((PolyBound.const Δ₁.length).mul pD_in).add (PolyBound.const (100 * coreC + 50))) n
            rw [PolyBound.eval_const] at ha1 ha2 ha3 ha4 ha5; rw [PolyBound.eval_mul, PolyBound.eval_const] at ha6
            have hm1 := Nat.mul_le_mul (Nat.le_add_right Γ₁.length 1) (show Γ₂.length * (20 * coreC + 25) + 10 +
              pG.eval n + coreC + 10 + 10 * coreC + 10 ≤ pG_in.eval n by dsimp only [pG_in]; omega)
            have hm2 := Nat.mul_le_mul (Nat.le_add_right Δ₁.length 1) (show Δ₂.length * (20 * coreC + 25) + 10 +
              pD.eval n + 3 * coreC + 20 + 5 * coreC + 5 ≤ pD_in.eval n by dsimp only [pD_in]; omega)
            have hm3 := PolyBound.eval_mul (PolyBound.const Δ₁.length) pD_in n
            rw [PolyBound.eval_const] at hm3
            dsimp only [pBody]; omega)⟩)
  | exR t h1 ih =>
      rename_i ctx' Γ' Δ' tgt'
      obtain ⟨P₁, hP₁⟩ := ih ht
      have hsub : tgt'.subst (substOne t) = .bot := by rw [ht]; rfl
      let pBody := (efQFCongrPoly (conjQF Γ')).add
        ((efQFCongrPoly (disjQF Δ')).add (PolyBound.const (200 * coreC + 50)))
      exact efSeqStep1 Γ' Δ' Γ' (tgt'.subst (substOne t) :: Δ') P₁ (efSeqPoly1 pBody) hP₁
        (fun {M} n {hyps inF inNeg inNeg₁ g g₁} hSeq hPrem => by
          let prem₁ := outVecF (seqCircuit n Γ' (tgt'.subst (substOne t) :: Δ')) inF inNeg₁ g₁ ⟨0, Nat.one_pos⟩
          let sp := qfCircuit_hasGates n (seqQFFormula Γ' Δ')
            (HasGates.weaken (hyps₂ := prem₁ :: hyps) (fun _ h => List.mem_cons_of_mem _ h) hSeq)
          let hyps₁ := qfOutF n (conjQF Γ') inF (subNeg (ctx' * n) g sp.1) (subG (ctx' * n) g sp.1) :: prem₁ :: hyps
          let hSub₁ : ∀ ψ ∈ hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
          let hSubTop : ∀ ψ ∈ prem₁ :: hyps, ψ ∈ hyps₁ := fun _ h => List.mem_cons_of_mem _ h
          let spPrem := qfCircuit_hasGates n (seqQFFormula Γ' (tgt'.subst (substOne t) :: Δ'))
            (HasGates.weaken hSub₁ hPrem)
          let dG := EF0.iffMP (efQFSameInputs (conjQF Γ') n (HasGates.weaken hSubTop sp.2.2.1) spPrem.2.2.1)
            (EF0.hyp hyps₁ _ List.mem_cons_self)
          let dDisj0 := efSeqPremDisj n Γ' (tgt'.subst (substOne t) :: Δ') (HasGates.weaken hSub₁ hPrem)
            (EF0.hyp hyps₁ _ (List.mem_cons_of_mem _ List.mem_cons_self)) dG
          let spD1 := qfCircuit_hasGates n (.disj (tgt'.subst (substOne t)) (disjQF Δ')) spPrem.2.2.2.1
          let botNeg := subNeg (ctx' * n) (subG (ctx' * n) g₁ spPrem.2.1) spD1.1
          let botG := subG (ctx' * n) (subG (ctx' * n) g₁ spPrem.2.1) spD1.1
          let hbotG : HasGates hyps₁ (qfCircuit n .bot).gates inF botNeg botG := by rw [← hsub]; exact spD1.2.2.1
          have hBotEq : qfOutF n (tgt'.subst (substOne t)) inF botNeg botG = .falsum := by
            dsimp only [qfOutF]; rw [hsub]; exact (qfCircuit_hasGates n .bot hbotG).down
          let dΔ_same := efQFSameInputs (disjQF Δ') n spD1.2.2.2.1 (HasGates.weaken hSubTop sp.2.2.2.1)
          let dBotImp : EF0 hyps₁ ((qfOutOf spD1.2.2.1).imp (qfOutOf (HasGates.weaken hSubTop sp.2.2.2.1))) _ :=
            (EF0.exFalso hyps₁ (qfOutOf (HasGates.weaken hSubTop sp.2.2.2.1))).retype _ (by
              dsimp only [qfOutOf, botNeg, botG, subNeg, subG] at hBotEq ⊢; rw [hBotEq])
          let dBody := EF0.orElim (EF0.iffMP spD1.2.2.2.2 dDisj0) dBotImp (EF0.iffToImp dΔ_same)
          exact ⟨efSeqWrap1_le n Γ' Δ' hSeq pBody dBody (by
            have ha1 := PolyBound.le_eval_add (efQFCongrPoly (disjQF Δ')) (PolyBound.const (200 * coreC + 50)) n
            have ha2 := PolyBound.le_eval_add (efQFCongrPoly (conjQF Γ'))
              ((efQFCongrPoly (disjQF Δ')).add (PolyBound.const (200 * coreC + 50))) n
            rw [PolyBound.eval_const] at ha1; have hc := coreC_ge; dsimp only [pBody]; omega)⟩)
  | pind φ t hBase hStep ihBase ihStep =>
      rename_i ctx' Γ' Δ' tgt'
      have htS : tgt'.rename (liftRen Fin.succ) = .bot := by rw [ht]; rfl
      obtain ⟨P_base, hP_base⟩ := ihBase ht
      obtain ⟨P_step, hP_step⟩ := ihStep htS
      exact seqGate_pind Γ' Δ' φ t P_base P_step hP_base hP_step

/-- **Cook's (`STOC 1975`) Propositional Translation Theorem (`pv1_proof_translates_to_poly_ef`,
`[propext, Quot.sound]`):**
every `PV₁`-provable quantifier-free sequent `PV1SeqProof false Γ Δ .bot` translates uniformly for
every bit-length parameter `n : ℕ` into an explicit Extended Frege derivation `EFDeriv` of
`translateSeq n Γ Δ` (`seqOutFormula n Γ Δ`) from the extension definitions
`gateEquivHyps (seqCircuit n Γ Δ).gates`, with explicit polynomial size `≤ c * (n + 1) ^ k`. -/
theorem pv1_proof_translates_to_poly_ef {ctx : ℕ} {Γ Δ : List (PV1QFFormula false ctx)}
    (hpf : PV1SeqProof false Γ Δ .bot) : ∃ c k : ℕ, ∀ n : ℕ, let mc := seqCircuit n Γ Δ
      Nonempty (Σ' d : EFDeriv (gateEquivHyps mc.gates) (translateSeq n Γ Δ), d.size ≤ c * (n + 1) ^ k) := by
  obtain ⟨P, hP⟩ := efSeqSim rfl hpf
  refine ⟨P.coeff, P.deg, fun n => ?_⟩
  obtain ⟨d, hd⟩ := hP n
  exact ⟨⟨d, hd⟩⟩

end CookSimulation

/-! ## Section 3: Tseitin CNF `EFProof` Compilation and Superpolynomial `PV₁` Unprovability Barriers -/

section TseitinAndBarriers

/-- Package the bit-blasted sequent circuit `seqCircuit n Γ Δ` as a `BoundedSigma1Formula`
with `1` output wire. -/
def seqSigma1Formula {ctx : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx)) : BoundedSigma1Formula (ctx * n) 1 where
  mc := seqCircuit n Γ Δ
  wf := (seqCircuit_spec n Γ Δ).1

/-- Tseitin failure CNF asserting that `seqCircuit n Γ Δ` evaluates to `false` on some `n`-bit input. -/
def pv1FailureCNF {ctx : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx)) :
    CNF (ctx * n + (seqCircuit n Γ Δ).gates.length) := witnessFailureCNF (seqSigma1Formula n Γ Δ)

/-- **Unsatisfiability Equivalence for `pv1FailureCNF` (`pv1FailureCNF_unsat_iff`,
`[propext, Quot.sound]`):** `pv1FailureCNF n Γ Δ` is unsatisfiable if and only if the open `PV₁`
sequent `Γ ⇒ Δ` holds for every decoded `n`-bit tuple `ρ` (`∀ i, ρ i < 2 ^ n`). -/
theorem pv1FailureCNF_unsat_iff {ctx : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx)) :
    (pv1FailureCNF n Γ Δ).Unsatisfiable ↔ (∀ ρ : Fin ctx → ℕ, (∀ i, ρ i < 2 ^ n) →
      (∀ γ ∈ Γ, evalQF defaultOracleFamily ρ γ = true) →
      ∃ δ ∈ Δ, evalQF defaultOracleFamily ρ δ = true) := by
  dsimp only [pv1FailureCNF]
  refine (witnessFailureCNF_unsat_iff (seqSigma1Formula n Γ Δ)).trans ?_
  rw [← translateSeq_tautology_iff n Γ Δ]
  let mc := seqCircuit n Γ Δ; have hwf := (seqCircuit_spec n Γ Δ).1
  have hwValid : (mc.outputs.get ⟨0, by rw [mc.outputs_len]; omega⟩).valid mc.gates.length = true :=
    hwf.1 _ (List.get_mem _ _)
  constructor
  · intro h a; obtain ⟨i, hi⟩ := h a; rw [Fin.eq_zero i] at hi
    exact (wireToFrege_eval_compileMultiCircuit mc hwf.2 a hwValid).trans hi
  · intro h a; refine ⟨⟨0, Nat.one_pos⟩, ?_⟩
    exact (wireToFrege_eval_compileMultiCircuit mc hwf.2 a hwValid).symm.trans (h a)

private def tseitinTermToFrege {M : ℕ} : TseitinTerm M → FregeFormula M
  | .const false => .falsum
  | .const true => fregeTop
  | .lit l => litToFrege l

private def tseitinDisj {M : ℕ} : List (TseitinTerm M) → FregeFormula M
  | [] => .falsum
  | t :: ts => fregeOr (tseitinTermToFrege t) (tseitinDisj ts)

private def ef0_disj_constTrue {M : ℕ} {hyps : List (FregeFormula M)} : ∀ (ts : List (TseitinTerm M)),
    .const true ∈ ts → EF0 hyps (tseitinDisj ts) (ts.length * (coreC + 1) + 5)
  | [], hmem => False.elim (List.not_mem_nil hmem)
  | t :: rest, hmem =>
      match t with
      | .const true =>
          (EF0.orIntroL (tseitinDisj rest) (EF0.top hyps)).le (by simp only [List.length_cons, Nat.succ_mul]; omega)
      | .const false =>
          (EF0.orIntroR (tseitinTermToFrege (.const false)) (ef0_disj_constTrue rest
            ((List.mem_cons.mp hmem).resolve_left (by simp)))).le (by simp only [List.length_cons, Nat.succ_mul]; omega)
      | .lit l =>
          (EF0.orIntroR (tseitinTermToFrege (.lit l)) (ef0_disj_constTrue rest
            ((List.mem_cons.mp hmem).resolve_left (by simp)))).le (by simp only [List.length_cons, Nat.succ_mul]; omega)

private def ef0_disj_of_filterMap_imp {M : ℕ} (hyps : List (FregeFormula M)) : ∀ (ts : List (TseitinTerm M)),
      ts.any (fun t => match t with | .const true => true | _ => false) = false →
      EF0 hyps ((clauseToFrege (ts.filterMap (fun t => match t with
        | .const _ => none | .lit l => some l))).imp (tseitinDisj ts))
        (30 ^ ts.length * (30 * coreC))
  | [], _ =>
      (EF0.id hyps .falsum).le (by dsimp only [List.length_nil, Nat.pow_zero, Nat.one_mul]; have := coreC_ge; omega)
  | t :: rest, hno => by
      simp only [List.any_cons, Bool.or_eq_false_iff] at hno
      have ih := ef0_disj_of_filterMap_imp hyps rest hno.2
      have hpow : 30 ^ (rest.length + 1) = 30 ^ rest.length * 30 := Nat.pow_succ _ _
      have h1pow : 1 ≤ 30 ^ rest.length := Nat.one_le_pow _ _ (by decide)
      have hc := coreC_ge
      have hmulPow : 30 ^ rest.length * 30 * (30 * coreC) = 30 * (30 ^ rest.length * (30 * coreC)) := by
        rw [Nat.mul_assoc, Nat.mul_comm 30 (30 * coreC), ← Nat.mul_assoc, Nat.mul_comm _ 30]
      have h5d : 150 * coreC ≤ 5 * (30 ^ rest.length * (30 * coreC)) := by
        calc 150 * coreC = 1 * (5 * (30 * coreC)) := by omega
          _ ≤ 30 ^ rest.length * (5 * (30 * coreC)) := Nat.mul_le_mul_right _ h1pow
          _ = 5 * (30 ^ rest.length * (30 * coreC)) := Nat.mul_left_comm _ 5 _
      rcases t with b | l
      · cases b
        · dsimp only [List.filterMap_cons]
          exact (EF0.deduct (EF0.orIntroR .falsum (EF0.mp (EF0.hyp _ _ List.mem_cons_self)
            (EF0.weaken (fun _ h => List.mem_cons_of_mem _ h) ih)))).le
            (by simp only [List.length_cons, hpow, hmulPow]; omega)
        · simp at hno
      · dsimp only [List.filterMap_cons, clauseToFrege]
        let hypsC := ((litToFrege l).neg.imp (clauseToFrege (rest.filterMap (fun t => match t with
          | .const _ => none | .lit l => some l)))) :: hyps
        let hSubC : ∀ ψ ∈ hyps, ψ ∈ hypsC := fun _ h => List.mem_cons_of_mem _ h
        let dPos : EF0 hypsC ((litToFrege l).imp (tseitinDisj (TseitinTerm.lit l :: rest))) (5 * (1 + coreC + 1)) :=
          EF0.deduct (EF0.orIntroL (tseitinDisj rest)
            (EF0.hyp (litToFrege l :: hypsC) (litToFrege l) List.mem_cons_self))
        let dNeg : EF0 hypsC (((litToFrege l).neg).imp (tseitinDisj (TseitinTerm.lit l :: rest))) _ :=
          EF0.deduct (EF0.orIntroR (litToFrege l)
            (EF0.mp (EF0.mp (EF0.hyp ((litToFrege l).neg :: hypsC) _ List.mem_cons_self)
                (EF0.hyp ((litToFrege l).neg :: hypsC) _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              (EF0.weaken (fun _ h => List.mem_cons_of_mem _ (hSubC _ h)) ih)))
        exact (EF0.deduct (EF0.byCases dPos dNeg)).le (by
          simp only [List.length_cons, hpow, hmulPow]; omega)

private theorem findConstTrue {M : ℕ} : (ts : List (TseitinTerm M)) →
    ts.any (fun t => match t with | .const true => true | _ => false) = true → .const true ∈ ts
  | [], h => False.elim (by simp at h)
  | t :: rest, h => match t with
      | .const true => List.mem_cons_self
      | .const false => List.mem_cons_of_mem _ (findConstTrue rest (by simpa [List.any_cons] using h))
      | .lit _ => List.mem_cons_of_mem _ (findConstTrue rest (by simpa [List.any_cons] using h))

private def ef0_tseitinDisj_of_termsToClauses {M : ℕ} {hyps : List (FregeFormula M)} (ts : List (TseitinTerm M))
    (hc : ∀ c ∈ termsToClauses ts, clauseToFrege c ∈ hyps) :
    EF0 hyps (tseitinDisj ts) (30 ^ ts.length * (30 * coreC) + ts.length * (coreC + 1) + 10) := by
  cases htrue : ts.any (fun t => match t with | .const true => true | _ => false) with
  | true => exact (ef0_disj_constTrue ts (findConstTrue ts htrue)).le (by omega)
  | false =>
      have hc' : clauseToFrege (ts.filterMap (fun t => match t with
          | .const _ => none | .lit l => some l)) ∈ hyps := by
        apply hc
        dsimp only [termsToClauses]; split
        · rename_i h; exact False.elim (Bool.false_ne_true (htrue.symm.trans h))
        · exact List.mem_singleton.mpr rfl
      exact (EF0.mp (EF0.hyp hyps _ hc') (ef0_disj_of_filterMap_imp hyps ts htrue)).le (by omega)

private theorem mem_tseitinGatesAux_sigma1 {N G : ℕ} (idx : ℕ) (gs : List (InterpGate N))
    (hidx : idx + gs.length = G) (j : ℕ) (hj : j < gs.length) :
    ∀ c ∈ gateTseitinClauses (sigma1WireTerm (n := N) (G := G)) ⟨N + (idx + j), by omega⟩ gs[j],
      c ∈ tseitinGatesAux sigma1WireTerm sigma1GateVar idx gs := by
  induction gs generalizing idx j with
  | nil => cases hj
  | cons g rest ih =>
      intro c hc
      have hlt : idx < G := by simp only [List.length_cons] at hidx; omega
      dsimp only [tseitinGatesAux]
      rw [show sigma1GateVar (n := N) (G := G) idx = some ⟨N + idx, by omega⟩ from by
        dsimp only [sigma1GateVar]; simp [hlt]]
      cases j with
      | zero =>
          simp only [Nat.add_zero, List.getElem_cons_zero] at hc; exact List.mem_append_left _ hc
      | succ j' =>
          simp only [List.getElem_cons_succ] at hc
          have heq : idx + (j' + 1) = (idx + 1) + j' := by omega
          have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
          have hc' : c ∈ gateTseitinClauses (sigma1WireTerm (n := N) (G := G))
              ⟨N + ((idx + 1) + j'), by omega⟩ rest[j'] := by
            simpa only [heq] using hc
          exact List.mem_append_right _ (ih (idx + 1) (by simp only [List.length_cons] at hidx; omega) j' hj' c hc')

private theorem sigma1WireTerm_false_eq {N G : ℕ} (w : InterpWire N) :
    tseitinTermToFrege (sigma1WireTerm (n := N) (G := G) w false) = wireToFrege G w := by
  rcases w with b | ⟨v, s⟩ | idx
  · cases b <;> rfl
  · cases s <;> rfl
  · by_cases hi : idx < G
    · simp only [sigma1WireTerm, hi, ↓reduceDIte, tseitinTermToFrege, litToFrege, Bool.not_false,
        ↓reduceIte, wireToFrege]
    · simp only [sigma1WireTerm, hi, ↓reduceDIte, tseitinTermToFrege, wireToFrege]

private def sigma1WireTerm_true_iff {N G : ℕ} (hyps : List (FregeFormula (N + G))) (w : InterpWire N) :
    EF0 hyps (fregeIff (tseitinTermToFrege (sigma1WireTerm (n := N) (G := G) w true))
      (wireToFrege G w).neg) (15 * coreC) := by
  have hc := coreC_ge
  rcases w with b | ⟨v, s⟩ | idx
  · cases b with
    | false => exact (EF0.iffSymm (EF0.iffNotBot hyps)).le (by omega)
    | true => exact (EF0.iffSymm (EF0.iffNotTop hyps)).le (by omega)
  · cases s with
    | false =>
        exact (EF0.iffIntro
          (EF0.deduct (EF0.notNotI (EF0.hyp _ (FregeFormula.var (Fin.castAdd G v)) List.mem_cons_self)))
          (EF0.deduct (EF0.notNotE (EF0.hyp _ (FregeFormula.var (Fin.castAdd G v)).neg.neg List.mem_cons_self)))).le
          (by omega)
    | true =>
        exact (EF0.iffRefl hyps (FregeFormula.var (Fin.castAdd G v)).neg).le (by omega)
  · by_cases hi : idx < G
    · simp only [sigma1WireTerm, hi, ↓reduceDIte, tseitinTermToFrege, litToFrege, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, wireToFrege]
      exact (EF0.iffRefl hyps _).le (by omega)
    · simp only [sigma1WireTerm, hi, ↓reduceDIte, tseitinTermToFrege, wireToFrege]
      exact (EF0.iffSymm (EF0.iffNotBot hyps)).le (by omega)

private def schGateNotOfTseitin : EF0 ([] : List (FregeFormula 3))
      ((fregeOr (FregeFormula.var 0).neg (fregeOr (FregeFormula.var 2) .falsum)).imp
        ((fregeOr (FregeFormula.var 0) (fregeOr (FregeFormula.var 1) .falsum)).imp
          ((fregeIff (FregeFormula.var 2) (FregeFormula.var 1).neg).imp
            (fregeIff (FregeFormula.var 0) (FregeFormula.var 1).neg)))) (10 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [fregeOr, fregeIff, fregeAnd, FregeFormula.neg, FregeFormula.eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> rfl)).le
    (by dsimp only [ttBound, ttElimBound, formulaSize, fregeOr, fregeIff, fregeAnd, FregeFormula.neg, coreC]; omega)

private def schGateAndOfTseitin : EF0 ([] : List (FregeFormula 5))
      ((fregeOr (FregeFormula.var 0).neg (fregeOr (FregeFormula.var 1) .falsum)).imp
        ((fregeOr (FregeFormula.var 0).neg (fregeOr (FregeFormula.var 2) .falsum)).imp
          ((fregeOr (FregeFormula.var 0) (fregeOr (FregeFormula.var 3) (fregeOr (FregeFormula.var 4) .falsum))).imp
            ((fregeIff (FregeFormula.var 3) (FregeFormula.var 1).neg).imp
              ((fregeIff (FregeFormula.var 4) (FregeFormula.var 2).neg).imp
                (fregeIff (FregeFormula.var 0) (fregeAnd (FregeFormula.var 1) (FregeFormula.var 2))))))))
      (100 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [fregeOr, fregeIff, fregeAnd, FregeFormula.neg, FregeFormula.eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> rfl)).le
    (by dsimp only [ttBound, ttElimBound, formulaSize, fregeOr, fregeIff, fregeAnd, FregeFormula.neg, coreC]; omega)

private def schGateOrOfTseitin : EF0 ([] : List (FregeFormula 5))
      ((fregeOr (FregeFormula.var 0) (fregeOr (FregeFormula.var 3) .falsum)).imp
        ((fregeOr (FregeFormula.var 0) (fregeOr (FregeFormula.var 4) .falsum)).imp
          ((fregeOr (FregeFormula.var 0).neg (fregeOr (FregeFormula.var 1)
              (fregeOr (FregeFormula.var 2) .falsum))).imp
            ((fregeIff (FregeFormula.var 3) (FregeFormula.var 1).neg).imp
              ((fregeIff (FregeFormula.var 4) (FregeFormula.var 2).neg).imp
                (fregeIff (FregeFormula.var 0) (fregeOr (FregeFormula.var 1) (FregeFormula.var 2))))))))
      (100 * coreC) :=
  (ttComplete _ (fun a => by
    simp only [fregeOr, fregeIff, fregeAnd, FregeFormula.neg, FregeFormula.eval]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> rfl)).le
    (by dsimp only [ttBound, ttElimBound, formulaSize, fregeOr, fregeIff, fregeAnd, FregeFormula.neg, coreC]; omega)

attribute [irreducible] schGateNotOfTseitin schGateAndOfTseitin schGateOrOfTseitin

/-- **Polynomial-Size `EFProof` Compilation (`efProof_of_pv1SeqProof`, `[propext, Quot.sound]`):**
every `PV₁` proof `PV1SeqProof false Γ Δ .bot` compiles uniformly for every bit-length `n : ℕ` into
a closed Extended Frege refutation `EFProof (pv1FailureCNF n Γ Δ)` (`efSystem.Proof`) of explicit
polynomial size `≤ c * (n + 1) ^ k`. -/
theorem efProof_of_pv1SeqProof {ctx : ℕ} {Γ Δ : List (PV1QFFormula false ctx)} (hpf : PV1SeqProof false Γ Δ .bot) :
    ∃ c k : ℕ, ∀ n : ℕ, Nonempty (Σ' π : EFProof (pv1FailureCNF n Γ Δ), π.size ≤ c * (n + 1) ^ k) := by
  obtain ⟨c₀, k₀, hTr⟩ := pv1_proof_translates_to_poly_ef hpf
  let B_h : ℕ := 1000000 * coreC
  let B_out : ℕ := 2000 * coreC
  let P_g := qfSizePoly (seqQFFormula Γ Δ)
  let c_g := P_g.coeff
  let k_g := P_g.deg
  have hG : ∀ n : ℕ, P_g.eval n ≤ c_g * (n + 1) ^ k_g := fun _ => le_refl _
  refine ⟨c₀ + c_g * (B_h + 1) + (B_out + 10), max k₀ k_g, fun n => ?_⟩
  obtain ⟨d, hd⟩ := hTr n
  let φ := seqSigma1Formula n Γ Δ
  let mc := φ.mc
  let hyps := (pv1FailureCNF n Γ Δ).map clauseToFrege
  have hGateIn : ∀ i : Fin mc.gates.length,
      ∀ c ∈ gateTseitinClauses (sigma1WireTerm (n := ctx * n) (G := mc.gates.length))
          ⟨ctx * n + i.val, by omega⟩ mc.gates[i.val],
        clauseToFrege c ∈ hyps := by
    intro i c hc
    apply List.mem_map.mpr
    refine ⟨c, List.mem_append_left _ ?_, rfl⟩
    have hc' : c ∈ gateTseitinClauses (sigma1WireTerm (n := ctx * n) (G := mc.gates.length))
        ⟨ctx * n + (0 + i.val), by omega⟩ mc.gates[i.val] := by
      simpa only [Nat.zero_add] using hc
    exact mem_tseitinGatesAux_sigma1 0 mc.gates (Nat.zero_add _) i.val i.isLt c hc'
  let gHyp : Fin mc.gates.length → FregeFormula (ctx * n + mc.gates.length) := fun i =>
    fregeIff (.var ⟨ctx * n + i.val, by omega⟩) (gateToFrege mc.gates.length mc.gates[i.val])
  let dGates : ∀ ψ ∈ gateEquivHyps mc.gates, EF0 hyps ψ B_h := fun ψ hψ =>
    let r := findMappedIdx (List.finRange mc.gates.length) gHyp ψ hψ
    let i := r.1; let v : Fin (ctx * n + mc.gates.length) := ⟨ctx * n + i.val, by omega⟩
    let dGate : EF0 hyps (gHyp i) B_h := by
      cases hg : mc.gates[i.val] with
      | not w =>
          have h1 := ef0_tseitinDisj_of_termsToClauses [TseitinTerm.lit ⟨v, false⟩, sigma1WireTerm w true]
            (fun c hc => hGateIn i c (by rw [hg]; exact List.mem_append_left _ hc))
          have h2 := ef0_tseitinDisj_of_termsToClauses [TseitinTerm.lit ⟨v, true⟩, sigma1WireTerm w false]
            (fun c hc => hGateIn i c (by rw [hg]; exact List.mem_append_right _ hc))
          have hwT := sigma1WireTerm_true_iff hyps w
          let σ : Fin 3 → FregeFormula (ctx * n + mc.gates.length) := fun j => match j.val with
            | 0 => .var v | 1 => wireToFrege mc.gates.length w | _ => tseitinTermToFrege (sigma1WireTerm w true)
          have h1' : EF0 hyps (fregeOr (FregeFormula.var v).neg (fregeOr (σ ⟨2, by decide⟩) .falsum)) _ :=
            h1.retype _ rfl
          have h2' : EF0 hyps (fregeOr (FregeFormula.var v) (fregeOr (σ ⟨1, by decide⟩) .falsum)) _ :=
            h2.retype _ (by dsimp only [tseitinDisj, σ]; rw [sigma1WireTerm_false_eq]; rfl)
          let dSch := EF0.inst hyps _ schGateNotOfTseitin σ rfl
          have dRes := EF0.mp hwT (EF0.mp h2' (EF0.mp h1' dSch))
          exact (dRes.retype _ (by dsimp only [gHyp, gateToFrege, σ, v]; rw [hg]; rfl)).le (by
            dsimp only [B_h, List.length_cons, List.length_nil]; have := coreC_ge; omega)
      | and l r =>
          have h1 := ef0_tseitinDisj_of_termsToClauses [TseitinTerm.lit ⟨v, false⟩, sigma1WireTerm l false]
            (fun c hc => hGateIn i c (by rw [hg]; exact List.mem_append_left _ (List.mem_append_left _ hc)))
          have h2 := ef0_tseitinDisj_of_termsToClauses [TseitinTerm.lit ⟨v, false⟩, sigma1WireTerm r false]
            (fun c hc => hGateIn i c (by rw [hg]; exact List.mem_append_left _ (List.mem_append_right _ hc)))
          have h3 := ef0_tseitinDisj_of_termsToClauses
            [TseitinTerm.lit ⟨v, true⟩, sigma1WireTerm l true, sigma1WireTerm r true]
            (fun c hc => hGateIn i c (by rw [hg]; exact List.mem_append_right _ hc))
          let σ : Fin 5 → FregeFormula (ctx * n + mc.gates.length) := fun j => match j.val with
            | 0 => .var v | 1 => wireToFrege mc.gates.length l | 2 => wireToFrege mc.gates.length r
            | 3 => tseitinTermToFrege (sigma1WireTerm l true) | _ => tseitinTermToFrege (sigma1WireTerm r true)
          have h1' : EF0 hyps (fregeOr (FregeFormula.var v).neg (fregeOr (σ ⟨1, by decide⟩) .falsum)) _ :=
            h1.retype _ (by dsimp only [tseitinDisj, σ]; rw [sigma1WireTerm_false_eq]; rfl)
          have h2' : EF0 hyps (fregeOr (FregeFormula.var v).neg (fregeOr (σ ⟨2, by decide⟩) .falsum)) _ :=
            h2.retype _ (by dsimp only [tseitinDisj, σ]; rw [sigma1WireTerm_false_eq]; rfl)
          have h3' : EF0 hyps (fregeOr (FregeFormula.var v) (fregeOr (σ ⟨3, by decide⟩)
              (fregeOr (σ ⟨4, by decide⟩) .falsum))) _ := h3.retype _ rfl
          let dSch := EF0.inst hyps _ schGateAndOfTseitin σ rfl
          have dRes := EF0.mp (sigma1WireTerm_true_iff hyps r)
            (EF0.mp (sigma1WireTerm_true_iff hyps l) (EF0.mp h3' (EF0.mp h2' (EF0.mp h1' dSch))))
          exact (dRes.retype _ (by dsimp only [gHyp, gateToFrege, σ, v]; rw [hg]; rfl)).le (by
            dsimp only [B_h, List.length_cons, List.length_nil]; have := coreC_ge; omega)
      | or l r =>
          have h1 := ef0_tseitinDisj_of_termsToClauses [TseitinTerm.lit ⟨v, true⟩, sigma1WireTerm l true]
            (fun c hc => hGateIn i c (by rw [hg]; exact List.mem_append_left _ (List.mem_append_left _ hc)))
          have h2 := ef0_tseitinDisj_of_termsToClauses [TseitinTerm.lit ⟨v, true⟩, sigma1WireTerm r true]
            (fun c hc => hGateIn i c (by rw [hg]; exact List.mem_append_left _ (List.mem_append_right _ hc)))
          have h3 := ef0_tseitinDisj_of_termsToClauses
            [TseitinTerm.lit ⟨v, false⟩, sigma1WireTerm l false, sigma1WireTerm r false]
            (fun c hc => hGateIn i c (by rw [hg]; exact List.mem_append_right _ hc))
          let σ : Fin 5 → FregeFormula (ctx * n + mc.gates.length) := fun j => match j.val with
            | 0 => .var v | 1 => wireToFrege mc.gates.length l | 2 => wireToFrege mc.gates.length r
            | 3 => tseitinTermToFrege (sigma1WireTerm l true) | _ => tseitinTermToFrege (sigma1WireTerm r true)
          have h1' : EF0 hyps (fregeOr (FregeFormula.var v) (fregeOr (σ ⟨3, by decide⟩) .falsum)) _ := h1.retype _ rfl
          have h2' : EF0 hyps (fregeOr (FregeFormula.var v) (fregeOr (σ ⟨4, by decide⟩) .falsum)) _ := h2.retype _ rfl
          have h3' : EF0 hyps (fregeOr (FregeFormula.var v).neg (fregeOr (σ ⟨1, by decide⟩)
              (fregeOr (σ ⟨2, by decide⟩) .falsum))) _ :=
            h3.retype _ (by dsimp only [tseitinDisj, σ]; rw [sigma1WireTerm_false_eq, sigma1WireTerm_false_eq]; rfl)
          let dSch := EF0.inst hyps _ schGateOrOfTseitin σ rfl
          have dRes := EF0.mp (sigma1WireTerm_true_iff hyps r)
            (EF0.mp (sigma1WireTerm_true_iff hyps l) (EF0.mp h3' (EF0.mp h2' (EF0.mp h1' dSch))))
          exact (dRes.retype _ (by dsimp only [gHyp, gateToFrege, σ, v]; rw [hg]; rfl)).le (by
            dsimp only [B_h, List.length_cons, List.length_nil]; have := coreC_ge; omega)
    dGate.retype _ r.2.2
  let rc := efCut0Uniform d B_h dGates
  let outW := mc.outputs.get ⟨0, by rw [mc.outputs_len]; omega⟩
  have hOutIn : ∀ c ∈ termsToClauses [sigma1WireTerm (n := ctx * n) (G := mc.gates.length) outW true],
      clauseToFrege c ∈ hyps := by
    intro c hc
    refine List.mem_map.mpr ⟨c, List.mem_append_right _ ?_, rfl⟩
    dsimp only [sigma1OutClauses, sigma1OutPairs]
    exact List.mem_map.mpr ⟨(⟨0, Nat.one_pos⟩, c), List.mem_flatMap.mpr ⟨⟨0, Nat.one_pos⟩,
      List.mem_finRange _, List.mem_map.mpr ⟨c, hc, rfl⟩⟩, rfl⟩
  let dOutDisj := ef0_tseitinDisj_of_termsToClauses
    [sigma1WireTerm (n := ctx * n) (G := mc.gates.length) outW true] hOutIn
  let dNegOut : EF0 hyps (translateSeq n Γ Δ).neg B_out := by
    let dElimBot := EF0.orElim dOutDisj (EF0.id hyps _) (EF0.exFalso hyps _)
    exact (EF0.iffMP (sigma1WireTerm_true_iff hyps outW) dElimBot).le (by
      dsimp only [B_out, List.length_cons, List.length_nil]; have := coreC_ge; omega)
  let π : EFProof (pv1FailureCNF n Γ Δ) := efDeriv_mp rc.1 dNegOut.deriv
  refine ⟨π, ?_⟩
  have h1 : π.size ≤ rc.1.size + B_out + 1 := Nat.le_trans (Nat.le_of_eq (efDeriv_mp_size rc.1 dNegOut.deriv))
      (Nat.add_le_add_right (Nat.add_le_add_left dNegOut.size_le _) 1)
  have h2 := rc.2.2
  have h3 : (gateEquivHyps mc.gates).length = mc.gates.length := by dsimp only [gateEquivHyps]; simp
  have hmul_bh : (gateEquivHyps mc.gates).length * B_h ≤ mc.gates.length * (B_h + 1) := by
    rw [h3]; exact Nat.mul_le_mul_left _ (Nat.le_succ B_h)
  have h5 : mc.gates.length ≤ c_g * (n + 1) ^ k_g := Nat.le_trans (seqCircuit_spec n Γ Δ).2.1 (hG n)
  have hpow0 : 1 ≤ (n + 1) ^ max k₀ k_g := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hmul1 : c₀ * (n + 1) ^ k₀ ≤ c₀ * (n + 1) ^ max k₀ k_g :=
    Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left k₀ k_g))
  have hmul2 : c_g * (n + 1) ^ k_g ≤ c_g * (n + 1) ^ max k₀ k_g :=
    Nat.mul_le_mul_left c_g (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right k₀ k_g))
  have hmul3 : mc.gates.length * (B_h + 1) ≤ (c_g * (B_h + 1)) * (n + 1) ^ max k₀ k_g := by
    have hm := Nat.mul_le_mul_right (B_h + 1) (Nat.le_trans h5 hmul2)
    rwa [Nat.mul_assoc, Nat.mul_comm ((n + 1) ^ max k₀ k_g) (B_h + 1), ← Nat.mul_assoc] at hm
  have hmul4 : (B_out + 10) * 1 ≤ (B_out + 10) * (n + 1) ^ max k₀ k_g := Nat.mul_le_mul_left _ hpow0
  have hsum : c₀ * (n + 1) ^ max k₀ k_g + c_g * (1000000 * coreC + 1) * (n + 1) ^ max k₀ k_g +
      (2000 * coreC + 10) * (n + 1) ^ max k₀ k_g =
      (c₀ + c_g * (1000000 * coreC + 1) + (2000 * coreC + 10)) * (n + 1) ^ max k₀ k_g := by simp only [Nat.add_mul]
  dsimp only [B_h, B_out] at h1 h2 hmul_bh hmul3 hmul4 ⊢; dsimp only [mc, φ, seqSigma1Formula] at h3 h5 hmul_bh hmul3
  omega

/-- **Unprovability from Superpolynomial `EFProof` Lower Bounds (`pv1_unprovability_of_ef_hard_tautologies`,
`[propext, Quot.sound]`):**
if `pv1FailureCNF n Γ Δ` has no polynomial-size refutation in `efSystem` (`EFProof`), then the
sequent `Γ ⇒ Δ` cannot be proved in `PV₁` (`¬ PV1SeqProof false Γ Δ .bot`). -/
theorem pv1_unprovability_of_ef_hard_tautologies {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (hHard : ∀ c k : ℕ, ∃ n : ℕ, ∀ π : EFProof (pv1FailureCNF n Γ Δ), c * (n + 1) ^ k < π.size) :
    ¬ PV1SeqProof false Γ Δ .bot := by
  intro hpf
  obtain ⟨c, k, hPoly⟩ := efProof_of_pv1SeqProof hpf
  obtain ⟨n, hLB⟩ := hHard c k
  obtain ⟨π, hUB⟩ := hPoly n
  have hlt := hLB π
  omega

/-- **Superpolynomial `EF` Lower Bound Bridge for Arbitrary `CNFFamily`
(`ef_superpoly_lower_bound_implies_pv1_unprovable`, `[propext, Quot.sound]`):**
for any CNF family `F : CNFFamily` whose refutability reduces polynomially from `pv1FailureCNF n Γ Δ`
(as `efSystem.Proof`), a superpolynomial lower bound against `efSystem` proofs of `F` implies that
the corresponding `PV₁` sequent `Γ ⇒ Δ` is unprovable in `PV₁`. -/
theorem ef_superpoly_lower_bound_implies_pv1_unprovable (F : CNFFamily) {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (hPolyRed : (∀ c k : ℕ, (∀ n : ℕ, Nonempty (Σ' π : EFProof (pv1FailureCNF n Γ Δ), π.size ≤ c * (n + 1) ^ k)) →
      ∃ c' k' : ℕ, ∀ n : ℕ, Nonempty (Σ' π : efSystem.Proof (F.cnf n), efSystem.size π ≤ c' * (n + 1) ^ k')))
    (hSuperpoly : ∀ c' k' : ℕ, ∃ n : ℕ, ∀ π : efSystem.Proof (F.cnf n), c' * (n + 1) ^ k' < efSystem.size π) :
    ¬ PV1SeqProof false Γ Δ .bot := by
  intro hpf
  obtain ⟨c, k, hPoly⟩ := efProof_of_pv1SeqProof hpf
  obtain ⟨c', k', hF⟩ := hPolyRed c k hPoly
  obtain ⟨n, hLB⟩ := hSuperpoly c' k'
  obtain ⟨π, hUB⟩ := hF n
  exact absurd hUB (Nat.not_le.mpr (hLB π))

/-- **Weak Rank Principle (`wrpCNFFamily`) Specialization (`wrp_ef_superpoly_implies_pv1_unprovable`,
`[propext, Quot.sound]`):**
specializes `ef_superpoly_lower_bound_implies_pv1_unprovable` to `ExtendedFregeTFNPWitnessing.wrpCNFFamily`,
certifying both unsatisfiability of `wrpCNFFamily` and the `PV₁` unprovability barrier for any `PV₁`
encoding of `WRP` whenever `efSystem` requires superpolynomial proof size on `wrpCNFFamily`. -/
theorem wrp_ef_superpoly_implies_pv1_unprovable {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx))
    (hPolyRed : (∀ c k : ℕ, (∀ n : ℕ, Nonempty (Σ' π : EFProof (pv1FailureCNF n Γ Δ), π.size ≤ c * (n + 1) ^ k)) →
      ∃ c' k' : ℕ, ∀ n : ℕ, Nonempty (Σ' π : efSystem.Proof (wrpCNFFamily.cnf n), efSystem.size π ≤ c' * (n + 1) ^ k')))
    (hSuperpoly : ∀ c' k' : ℕ, ∃ n : ℕ, ∀ π : efSystem.Proof (wrpCNFFamily.cnf n),
      c' * (n + 1) ^ k' < efSystem.size π) :
    wrpCNFFamily.IsUnsat ∧ ¬ PV1SeqProof false Γ Δ .bot :=
  ⟨wrpCNFFamily_unsat, ef_superpoly_lower_bound_implies_pv1_unprovable wrpCNFFamily Γ Δ hPolyRed hSuperpoly⟩

/-- **Unified Cook (`1975`) `PV₁` ↔ Extended Frege Correspondence Synthesis
(`cook_pv1_ef_correspondence_synthesis`, `[propext, Quot.sound]`):**
combines in one strictly choice-free theorem:
1. Exact semantic agreement of `translateSeq n Γ Δ` and `pv1EqTautology n t₁ t₂` with `evalQF`,
   `evalTerm`, and bit-blasted `evalPV1Circuit_eq_natBits`;
2. Cook's polynomial-size `EFDeriv` simulation `pv1_proof_translates_to_poly_ef` of `PV1SeqProof`;
3. Closed Tseitin `EFProof` / `efSystem.Proof` compilation (`efProof_of_pv1SeqProof`) and
   `pv1FailureCNF_unsat_iff`;
4. Superpolynomial `EF` lower-bound unprovability barriers
   (`pv1_unprovability_of_ef_hard_tautologies`, `ef_superpoly_lower_bound_implies_pv1_unprovable`)
   and the `wrpCNFFamily` specialization (`wrp_ef_superpoly_implies_pv1_unprovable`). -/
theorem cook_pv1_ef_correspondence_synthesis : (∀ {ctx : ℕ} (n : ℕ) (Γ Δ : List (PV1QFFormula false ctx)),
      (∀ a : Assignment (ctx * n), (translateSeq n Γ Δ).eval
        (extendAssign a (compileMultiCircuitToExt (seqCircuit n Γ Δ))) = true) ↔
      (∀ ρ : Fin ctx → ℕ, (∀ i, ρ i < 2 ^ n) → (∀ γ ∈ Γ, evalQF defaultOracleFamily ρ γ = true) →
        ∃ δ ∈ Δ, evalQF defaultOracleFamily ρ δ = true)) ∧
    (∀ {ctx : ℕ} (n : ℕ) (t₁ t₂ : PV1Term false ctx) (a : Assignment (ctx * n)), ((pv1EqTautology n t₁ t₂).eval
        (extendAssign a (compileMultiCircuitToExt (seqCircuit n [] [.eq t₁ t₂]))) = true ↔
        evalTerm defaultOracleFamily (decodeEnv n a) t₁ = evalTerm defaultOracleFamily (decodeEnv n a) t₂)) ∧
    (∀ {ctx : ℕ} {Γ Δ : List (PV1QFFormula false ctx)}, PV1SeqProof false Γ Δ .bot →
      ∃ c k : ℕ, ∀ n : ℕ, let mc := seqCircuit n Γ Δ
        Nonempty (Σ' d : EFDeriv (gateEquivHyps mc.gates) (translateSeq n Γ Δ), d.size ≤ c * (n + 1) ^ k)) ∧
    (∀ {ctx : ℕ} {Γ Δ : List (PV1QFFormula false ctx)}, PV1SeqProof false Γ Δ .bot →
      ∃ c k : ℕ, ∀ n : ℕ, Nonempty (Σ' π : EFProof (pv1FailureCNF n Γ Δ), π.size ≤ c * (n + 1) ^ k)) ∧
    (∀ {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx)),
      (∀ c k : ℕ, ∃ n : ℕ, ∀ π : EFProof (pv1FailureCNF n Γ Δ), c * (n + 1) ^ k < π.size) →
      ¬ PV1SeqProof false Γ Δ .bot) ∧
    (∀ (F : CNFFamily) {ctx : ℕ} (Γ Δ : List (PV1QFFormula false ctx)),
      (∀ c k : ℕ, (∀ n : ℕ, Nonempty (Σ' π : EFProof (pv1FailureCNF n Γ Δ), π.size ≤ c * (n + 1) ^ k)) →
        ∃ c' k' : ℕ, ∀ n : ℕ, Nonempty (Σ' π : efSystem.Proof (F.cnf n), efSystem.size π ≤ c' * (n + 1) ^ k')) →
      (∀ c' k' : ℕ, ∃ n : ℕ, ∀ π : efSystem.Proof (F.cnf n), c' * (n + 1) ^ k' < efSystem.size π) →
      ¬ PV1SeqProof false Γ Δ .bot) ∧
    wrpCNFFamily.IsUnsat :=
  ⟨fun n Γ Δ => translateSeq_tautology_iff n Γ Δ, fun n t₁ t₂ a => (pv1EqTautology_eq_evalTerm n t₁ t₂ a).1,
   fun h => pv1_proof_translates_to_poly_ef h, fun h => efProof_of_pv1SeqProof h,
   fun Γ Δ h => pv1_unprovability_of_ef_hard_tautologies Γ Δ h,
   fun F {_ctx} Γ Δ h1 h2 => ef_superpoly_lower_bound_implies_pv1_unprovable F Γ Δ h1 h2, wrpCNFFamily_unsat⟩

end TseitinAndBarriers

end PNP.PV1ToExtendedFregeTranslation
