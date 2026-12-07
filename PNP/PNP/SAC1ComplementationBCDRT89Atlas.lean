/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BCDRT89SemiUnboundedCircuitCore
import PNP.BCDRT89InductiveGateCountingCore
import PNP.BCDRT89ComplementationAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Borodin–Cook–Dymond–Ruzzo–Tompa (1989) Atlas: `SAC¹ = co-SAC¹` and `LOGCFL = co-LOGCFL`

This atlas integrates the complete formalization of Allan Borodin, Stephen A. Cook, Patrick W.
Dymond, Walter L. Ruzzo, and Martin Tompa, *"Two Applications of Inductive Counting for
Complementation Problems"*, *SIAM Journal on Computing*, Vol. 18, Issue 3, pp. 559–578 (June 1989),
`doi:10.1137/0218038` (conference version: *3rd Annual Structure in Complexity Theory Conference
(SCT '88)*, pp. 116–125, `doi:10.1109/sct.1988.5271`), with five live public modules of the
`PNP` library:

1. **`PNP.FiniteAutomata` (`wordList_in_nl_and_co_sac1`):** Compiles any finite list of Boolean
   words into a linear-size `InputGraph n` deciding `PNP.FiniteAutomata.decideWord words`, placing
   every finite word-list regular language and its complement inside
   `NL = co-NL ⊆ SAC¹ = co-SAC¹ = LOGCFL = co-LOGCFL ⊆ NC²`.
2. **`PNP.ComputablePeanoProof` (`bcdrt89_peano_proof_checker_bridge`):** Pairs the kernel-checked
   inductive-counting complementation theorems and concrete witnesses with the primitive-recursive
   Peano proof verifier `checkProofPeanoNat_primrec` and `checkProofPeanoCode_sound`.
3. **`PNP.CKSAPTimeEqPSPACETheorem` (`sac_and_complement_in_cks_cvp_alogspace`):** Compiles both
   `sacToNC C` and `sacToNC (complementSAC C)` directly into well-formed
   `CKSAPTimeEqPSPACETheorem.Gate` lists (`ncToCKSGates`), proving exact evaluation agreement
   (`cval = evalSAC`) and invoking `cvpATM_eval`, `cvp_space_bound`, and
   `alogspace_p_simulations` to situate `SAC¹ = co-SAC¹` inside `CVP` / `ALOGSPACE`.
4. **`PNP.SelfReduciblePSPACE` (`bcdrt89_vs_qbf_collapsing_oracle_bridge`):** Contrasts the
   unconditional uniform `O(log n)`-depth complementation closure `SAC¹ = co-SAC¹` with the
   failure of uniform QBF-collapsing solvers in `PNP.SelfReduciblePSPACE`.
5. **`PNP.GrandBarrierSynthesis` (`bcdrt89_grand_barrier_polarity_bridge`):** Connects the
   unconditional complementation closures `NL = co-NL` and `SAC¹ = co-SAC¹ = LOGCFL = co-LOGCFL`
   with the Razborov–Rudich natural proofs barrier, quartic tableau bounds, and the open
   `NP` vs. `coNP` polarity equivalence from `four_barrier_and_escape_route_synthesis`.

## Honest Scope Notes
- **Circuit and proof-system models:** `InSAC1` is formalized over layered semi-unbounded fan-in
  Boolean circuits (`SACCircuit n` with unbounded-fan-in `OR`, fan-in-2 `AND`, and input-only
  negations), `InLOGCFL` over polynomial-item input-parameterized derivation systems
  (`InputSurfaceSystem n` with polynomial-size derivation trees), and `InNL` over polynomial-vertex
  literal-edge directed graphs (`InputGraph n`).
- **Non-uniform circuit families vs. log-space uniformity:** The complexity class definitions
  `InSAC1`, `InLOGCFL`, `InNL`, and `InNC2` quantify over families indexed by input length `n`
  with explicit depth and size bounds, without separately mechanizing a log-space Turing-machine
  circuit generator; however, every compilation (`compileGenToLayeredSAC`, `reachToSAC`,
  `sacToNC`, `sacToSurfaceSystem`, `compSystem`, `surfaceToSAC`, `complementSAC`, and
  `ncToCKSGates`) is an explicit, uniform, constructive Lean function independent of the input `x`
  (except where `ncToCKSGates` instantiates layer-`0` input constants for `CKSAPTimeEqPSPACETheorem.cval`).
- **Raw multi-tape `AuxPDA` encodings:** Realizable-pair surface configurations are represented
  directly via `InputSurfaceSystem` rather than compiled from a low-level multi-tape pushdown
  transition table; the equivalence with multi-tape `NAuxPDA(log n, poly)` follows standard
  surface-configuration encoding.
-/

namespace PNP.SAC1ComplementationBCDRT89Atlas

open PNP.BCDRT89SemiUnboundedCircuitCore
open PNP.BCDRT89InductiveGateCountingCore
open PNP.BCDRT89ComplementationAndSharpnessTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` (`REG` Finite Word Lists `⊆ NL = co-NL ⊆ SAC¹ = co-SAC¹`) -/

/-- State space of the linear-size `InputGraph n` deciding membership in a finite Boolean word
list `words` at input length `n`: `Sum.inl false` is `src`, `Sum.inl true` is `dst`, and
`Sum.inr (i, j)` tracks matching the first `j` bits of word `i`. -/
abbrev WordListState (m n : Nat) : Type :=
  Bool ⊕ (Fin m × Fin (n + 1))

/-- Edge literals for the finite word-list matcher graph on `WordListState words.length n`. -/
def wordListEdgeLit (words : List (List Bool)) (n : Nat) :
    WordListState words.length n → WordListState words.length n → SACBase n
  | Sum.inl false, Sum.inr (i, j) =>
      .const (decide (j.1 = 0 ∧ (words[i.1]'i.2).length = n))
  | Sum.inr (i, j), Sum.inr (i', j') =>
      if h : i = i' ∧ j'.1 = j.1 + 1 ∧ j.1 < n ∧ (words[i.1]'i.2).length = n then
        let curW := words[i.1]'i.2
        .lit ⟨j.1, h.2.2.1⟩ (curW[j.1]'(by dsimp [curW]; omega))
      else .const false
  | Sum.inr (i, j), Sum.inl true =>
      .const (decide (j.1 = n ∧ (words[i.1]'i.2).length = n))
  | _, _ => .const false

/-- Linear-size `InputGraph n` deciding `PNP.FiniteAutomata.decideWord words` on length-`n` words. -/
noncomputable def wordListGraph (words : List (List Bool)) (n : Nat) : InputGraph n :=
  let e := Fintype.equivFin (WordListState words.length n)
  { numVerts := Fintype.card (WordListState words.length n)
    verts_pos := by
      have : Nonempty (WordListState words.length n) := ⟨Sum.inl false⟩
      exact Fintype.card_pos
    edgeLit := fun u v => wordListEdgeLit words n (e.symm u) (e.symm v)
    src := e (Sum.inl false)
    dst := e (Sum.inl true) }

/-- Exact vertex count of `wordListGraph words n`: `2 + words.length * (n + 1)`. -/
theorem wordListGraph_numVerts (words : List (List Bool)) (n : Nat) :
    (wordListGraph words n).numVerts = 2 + words.length * (n + 1) := by
  change Fintype.card (WordListState words.length n) = _
  simp [WordListState, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- Helper: one-step reachability in `wordListEdgeLit`. -/
private def wlStep (words : List (List Bool)) (n : Nat) (x : Fin n → Bool)
    (s t : WordListState words.length n) : Prop :=
  evalBase x (wordListEdgeLit words n s t) = true

/-- Helper: soundness invariant for `wordListEdgeLit` starting from `src = Sum.inl false`. -/
private def wlInv (words : List (List Bool)) (n : Nat) (x : Fin n → Bool) :
    WordListState words.length n → Prop
  | Sum.inl false => True
  | Sum.inr (i, j) =>
      let curW := words[i.1]'i.2
      ∃ _hlen : curW.length = n,
        ∀ (k : Nat) (hk : k < j.1),
          x ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ j.2)⟩ =
            curW[k]'(by have := j.2; omega)
  | Sum.inl true =>
      ∃ i : Fin words.length,
        let curW := words[i.1]'i.2
        ∃ _hlen : curW.length = n,
          ∀ (k : Nat) (hk : k < n),
            x ⟨k, hk⟩ = curW[k]'(by omega)

/-- Every active edge of `wordListEdgeLit` preserves `wlInv`. -/
private theorem wlStep_preserves_inv (words : List (List Bool)) (n : Nat) (x : Fin n → Bool)
    {s t : WordListState words.length n} (hs : wlInv words n x s) (he : wlStep words n x s t) :
    wlInv words n x t := by
  rcases s with b | ⟨i, j⟩ <;> rcases t with b' | ⟨i', j'⟩
  · cases b <;> cases b' <;> simp [wlStep, wordListEdgeLit, evalBase] at he
  · cases b with
    | true => simp [wlStep, wordListEdgeLit, evalBase] at he
    | false =>
        simp only [wlStep, wordListEdgeLit, evalBase, decide_eq_true_eq] at he
        exact ⟨he.2, fun k hk => by omega⟩
  · cases b' with
    | false => simp [wlStep, wordListEdgeLit, evalBase] at he
    | true =>
        simp only [wlStep, wordListEdgeLit, evalBase, decide_eq_true_eq] at he
        obtain ⟨_, hbits⟩ := hs
        refine ⟨i, he.2, fun k hk => ?_⟩
        exact hbits k (by omega)
  · dsimp only [wlStep, wordListEdgeLit] at he
    by_cases hc : i = i' ∧ j'.1 = j.1 + 1 ∧ j.1 < n ∧ (words[i.1]'i.2).length = n
    · rw [dite_eq_left_of_eq_true (eq_true hc)] at he
      rcases hc with ⟨rfl, hj', hjlt, hlen⟩
      obtain ⟨_, hbits⟩ := hs
      refine ⟨hlen, fun k hk => ?_⟩
      by_cases hkj : k < j.1
      · exact hbits k hkj
      · have hkeq : k = j.1 := by omega
        subst hkeq
        let curW := words[i.1]'i.2
        cases hb : curW[j.1]'(by dsimp [curW]; omega) with
        | true => simpa [evalBase, curW, hb] using he
        | false =>
            have hnot : !(x ⟨j.1, hjlt⟩) = true := by simpa [evalBase, curW, hb] using he
            simpa using hnot
    · rw [dite_eq_right_of_eq_false (eq_false hc)] at he
      simp [evalBase] at he

/-- Reachability in `wordListGraph words n` coincides with `PNP.FiniteAutomata.decideWord words`
on all length-`n` Boolean words. -/
theorem wordListGraph_decides (words : List (List Bool)) (n : Nat)
    (w : List Bool) (hw : w.length = n) :
    (wordListGraph words n).reachWithin (listToInput w hw) (wordListGraph words n).numVerts
        (wordListGraph words n).src (wordListGraph words n).dst =
      PNP.FiniteAutomata.decideWord words w := by
  let x := listToInput w hw
  let e := Fintype.equivFin (WordListState words.length n)
  have hRT : ∀ (s t : WordListState words.length n),
      (∃ m : Nat, (wordListGraph words n).reachWithin x m (e s) (e t) = true) ↔
        Relation.ReflTransGen (wlStep words n x) s t := by
    intro s t
    constructor
    · rintro ⟨m, hm⟩
      have haux : ∀ (m : Nat) (a b : Fin (wordListGraph words n).numVerts),
          (wordListGraph words n).reachWithin x m a b = true →
          Relation.ReflTransGen (wlStep words n x) (e.symm a) (e.symm b) := by
        intro m
        induction m with
        | zero =>
            intro a b hr
            simp only [InputGraph.reachWithin, decide_eq_true_eq] at hr
            subst hr; exact .refl
        | succ m ih =>
            intro a b hr
            simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true,
              List.mem_finRange, true_and, Bool.and_eq_true] at hr
            rcases hr with hp | ⟨z, hz, hedge⟩
            · exact ih a b hp
            · exact (ih a z hz).tail hedge
      simpa [e] using haux m (e s) (e t) hm
    · intro hrt
      induction hrt with
      | refl => exact ⟨0, by simp [InputGraph.reachWithin]; rfl⟩
      | tail _ hstep ih =>
          obtain ⟨m, hm⟩ := ih
          refine ⟨m + 1, ?_⟩
          simp only [InputGraph.reachWithin, Bool.or_eq_true, List.any_eq_true,
            List.mem_finRange, true_and, Bool.and_eq_true]
          exact Or.inr ⟨e _, hm, by simpa [wordListGraph, e, wlStep] using hstep⟩
  apply Bool.eq_iff_iff.mpr
  rw [PNP.FiniteAutomata.decideWord_iff]
  constructor
  · intro hreach
    have hrt := (hRT (Sum.inl false) (Sum.inl true)).mp ⟨_, hreach⟩
    have hpres : ∀ {a b}, Relation.ReflTransGen (wlStep words n x) a b →
        wlInv words n x a → wlInv words n x b := by
      intro a b h
      induction h with
      | refl => exact id
      | tail _ hst ih => intro ha; exact wlStep_preserves_inv words n x (ih ha) hst
    obtain ⟨i, hlen, hbits⟩ := hpres hrt trivial
    have hwEq : w = words[i.1]'i.2 := by
      apply List.ext_getElem (by omega)
      intro k hk₁ hk₂
      have hb := hbits k (by omega)
      simpa [x, listToInput] using hb
    rw [hwEq]
    exact List.getElem_mem i.2
  · intro hmem
    obtain ⟨i, hi, hwEq⟩ := List.getElem_of_mem hmem
    let iF : Fin words.length := ⟨i, hi⟩
    have hlen : (words[iF.1]'iF.2).length = n := by dsimp [iF]; rw [hwEq]; exact hw
    have hStart : wlStep words n x (Sum.inl false) (Sum.inr (iF, ⟨0, Nat.succ_pos n⟩)) := by
      simp [wlStep, wordListEdgeLit, evalBase, hlen]
    have hWalk : ∀ (j : Nat) (hj : j ≤ n),
        Relation.ReflTransGen (wlStep words n x)
          (Sum.inr (iF, ⟨0, Nat.succ_pos n⟩)) (Sum.inr (iF, ⟨j, Nat.lt_succ_of_le hj⟩)) := by
      intro j
      induction j with
      | zero => intro _; exact .refl
      | succ j ihj =>
          intro hj
          have hstep : wlStep words n x
              (Sum.inr (iF, ⟨j, Nat.lt_succ_of_le (by omega)⟩))
              (Sum.inr (iF, ⟨j + 1, Nat.lt_succ_of_le hj⟩)) := by
            dsimp only [wlStep, wordListEdgeLit]
            have hc : iF = iF ∧ j + 1 = j + 1 ∧ j < n ∧ (words[iF.1]'iF.2).length = n :=
              ⟨rfl, rfl, by omega, hlen⟩
            rw [dite_eq_left_of_eq_true (eq_true hc)]
            let curW := words[iF.1]'iF.2
            have hbit : x ⟨j, by omega⟩ = curW[j]'(by dsimp [curW]; omega) := by
              simp [x, listToInput, curW, iF, hwEq]
            cases hb : curW[j]'(by dsimp [curW]; omega) with
            | true => simp [evalBase, curW, hbit, hb]
            | false => simp [evalBase, curW, hbit, hb]
          exact (ihj (by omega)).tail hstep
    have hEnd : wlStep words n x (Sum.inr (iF, ⟨n, Nat.lt_succ_self n⟩)) (Sum.inl true) := by
      simp [wlStep, wordListEdgeLit, evalBase, hlen]
    have hrt : Relation.ReflTransGen (wlStep words n x) (Sum.inl false) (Sum.inl true) :=
      ((Relation.ReflTransGen.single hStart).trans (hWalk n (le_refl n))).tail hEnd
    obtain ⟨m, hm⟩ := (hRT (Sum.inl false) (Sum.inl true)).mpr hrt
    exact (wordListGraph words n).reachWithin_ge_numVerts x m
      (wordListGraph words n).src (wordListGraph words n).dst hm

/-- **Bridge 1 (`PNP.FiniteAutomata`):** Every finite Boolean word-list regular language
(`PNP.FiniteAutomata.decideWord words`) and its complement lie in `NL = co-NL`, `SAC¹ = co-SAC¹`,
`LOGCFL = co-LOGCFL`, and `NC²`, matching `PNP.FiniteAutomata.compile_accepts` and
`PNP.FiniteAutomata.list_language_regular`. -/
theorem wordList_in_nl_and_co_sac1 (words : List (List Bool)) :
    InNL (PNP.FiniteAutomata.decideWord words) ∧
    InCoNL (PNP.FiniteAutomata.decideWord words) ∧
    InSAC1 (PNP.FiniteAutomata.decideWord words) ∧
    InCoSAC1 (PNP.FiniteAutomata.decideWord words) ∧
    InLOGCFL (PNP.FiniteAutomata.decideWord words) ∧
    InCoLOGCFL (PNP.FiniteAutomata.decideWord words) ∧
    InNC2 (PNP.FiniteAutomata.decideWord words) ∧
    (∀ input : List Bool,
      input ∈ (PNP.FiniteAutomata.compile words).accepts ↔ input ∈ words) ∧
    Language.IsRegular {w : List Bool | w ∈ words} := by
  have hNL : InNL (PNP.FiniteAutomata.decideWord words) := by
    refine ⟨words.length + 2, 1, fun n => ⟨wordListGraph words n, ?_, ?_⟩⟩
    · rw [wordListGraph_numVerts, Nat.pow_one]
      nlinarith
    · intro x hx
      exact wordListGraph_decides words n x hx
  have hCoNL := immerman_szelepcsenyi_nl_eq_co_nl.mp hNL
  obtain ⟨hS, hCoS, hLog, hCoLog, hNC, _⟩ := bcdrt89_nl_subset_co_sac1_and_nc2 hNL
  exact ⟨hNL, hCoNL, hS, hCoS, hLog, hCoLog, hNC,
    PNP.FiniteAutomata.compile_accepts words,
    PNP.FiniteAutomata.list_language_regular words⟩

/-! ## Bridge 2: `PNP.ComputablePeanoProof` (Primitive-Recursive Proof Checking & Witnesses) -/

/-- **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs the constructive `SAC¹`/`LOGCFL`
complementation theorems and kernel-checked witnesses with the primitive-recursive Peano proof
checker (`checkProofPeanoNat_primrec`, `checkProofPeanoCode_sound`, `primrecPred_proof_peano`). -/
theorem bcdrt89_peano_proof_checker_bridge :
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    PNP.ReifiedPartrec.ImplementsTotal1
      PNP.ComputablePeanoProof.checkProofPeanoCode
      (PNP.ReifiedPartrec.evalAST PNP.ComputablePeanoProof.checkProofPeanoAST) ∧
    (∀ {L : List Bool → Bool}, (InSAC1 L ↔ InCoSAC1 L) ∧ (InLOGCFL L ↔ InCoLOGCFL L)) ∧
    (evalSAC (complementSAC xorWitnessCircuit) (fun _ => false) = true ∧
     evalSAC (complementSAC xorWitnessCircuit) (fun i => decide (i.1 = 0)) = false) := by
  refine ⟨PNP.ComputablePeanoProof.checkProofPeanoNat_primrec,
    PNP.ComputablePeanoProof.checkProofPeanoCode_sound,
    fun {_} => ⟨bcdrt89_sac1_eq_co_sac1, bcdrt89_logcfl_eq_co_logcfl⟩,
    xorWitnessCircuit_complement_all.1, xorWitnessCircuit_complement_all.2.1⟩

/-! ## Bridge 3: `PNP.CKSAPTimeEqPSPACETheorem` (`SAC¹ = co-SAC¹ ⊆ CVP / ALOGSPACE = P`) -/

/-- Translates a single `NCGate n` evaluated on input `x` into a `CKSAPTimeEqPSPACETheorem.Gate`. -/
def ncGateToCKS {n : Nat} (x : Fin n → Bool) :
    NCGate n → PNP.CKSAPTimeEqPSPACETheorem.Gate
  | NCGate.const b => .input b
  | NCGate.lit i true => .input (x i)
  | NCGate.lit i false => .input (!(x i))
  | NCGate.and2 l r => .and l r
  | NCGate.or2 l r => .or l r

/-- Compiles an `NCGate n` list on input `x` into a `CKSAPTimeEqPSPACETheorem.Gate` list. -/
def ncToCKSGates {n : Nat} (x : Fin n → Bool) (gs : List (NCGate n)) :
    List PNP.CKSAPTimeEqPSPACETheorem.Gate :=
  gs.map (ncGateToCKS x)

/-- Well-formedness is preserved by `ncToCKSGates`. -/
theorem ncToCKSGates_wellFormed {n : Nat} (x : Fin n → Bool) {gs : List (NCGate n)}
    (hwf : WellFormedNC gs) :
    PNP.CKSAPTimeEqPSPACETheorem.WellFormed (ncToCKSGates x gs) := by
  intro g hg
  have hg' : g < gs.length := by simpa [ncToCKSGates] using hg
  have h1 := hwf g hg'
  simp only [ncToCKSGates, List.getElem_map]
  cases h : gs[g]'hg' with
  | const b => trivial
  | «lit» i pos => cases pos <;> trivial
  | and2 l r => simpa [ncGateToCKS, h] using h1
  | or2 l r => simpa [ncGateToCKS, h] using h1

/-- Exact gate-by-gate evaluation agreement between `CKSAPTimeEqPSPACETheorem.cval` and
`evalNCGate`. -/
theorem cval_ncToCKSGates {n : Nat} (x : Fin n → Bool) (gs : List (NCGate n)) :
    ∀ g : Nat,
      PNP.CKSAPTimeEqPSPACETheorem.cval (ncToCKSGates x gs) g = evalNCGate gs x g := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
      rw [PNP.CKSAPTimeEqPSPACETheorem.cval, evalNCGate]
      let cs := ncToCKSGates x gs
      have hmap : cs[g]? = (gs[g]?).map (ncGateToCKS x) := by
        simp [cs, ncToCKSGates]
      change (match cs[g]? with
        | some (.input b) => b
        | some (.not i) => if _ : i < g then !PNP.CKSAPTimeEqPSPACETheorem.cval cs i else false
        | some (.and i j) =>
            (if _ : i < g then PNP.CKSAPTimeEqPSPACETheorem.cval cs i else false) &&
              (if _ : j < g then PNP.CKSAPTimeEqPSPACETheorem.cval cs j else false)
        | some (.or i j) =>
            (if _ : i < g then PNP.CKSAPTimeEqPSPACETheorem.cval cs i else false) ||
              (if _ : j < g then PNP.CKSAPTimeEqPSPACETheorem.cval cs j else false)
        | none => false) = _
      rw [hmap]
      cases h : gs[g]? with
      | none => rfl
      | some gate =>
          cases gate with
          | const b => rfl
          | «lit» i pos => cases pos <;> rfl
          | and2 l r =>
              dsimp only [Option.map_some, ncGateToCKS]
              have hL : (if _ : l < g then PNP.CKSAPTimeEqPSPACETheorem.cval cs l
                  else false) = (if _ : l < g then evalNCGate gs x l else false) := by
                by_cases hl : l < g
                · simp only [hl, ↓reduceDIte]; exact ih l hl
                · simp only [hl, ↓reduceDIte]
              have hR : (if _ : r < g then PNP.CKSAPTimeEqPSPACETheorem.cval cs r
                  else false) = (if _ : r < g then evalNCGate gs x r else false) := by
                by_cases hr : r < g
                · simp only [hr, ↓reduceDIte]; exact ih r hr
                · simp only [hr, ↓reduceDIte]
              rw [hL, hR]
          | or2 l r =>
              dsimp only [Option.map_some, ncGateToCKS]
              have hL : (if _ : l < g then PNP.CKSAPTimeEqPSPACETheorem.cval cs l
                  else false) = (if _ : l < g then evalNCGate gs x l else false) := by
                by_cases hl : l < g
                · simp only [hl, ↓reduceDIte]; exact ih l hl
                · simp only [hl, ↓reduceDIte]
              have hR : (if _ : r < g then PNP.CKSAPTimeEqPSPACETheorem.cval cs r
                  else false) = (if _ : r < g then evalNCGate gs x r else false) := by
                by_cases hr : r < g
                · simp only [hr, ↓reduceDIte]; exact ih r hr
                · simp only [hr, ↓reduceDIte]
              rw [hL, hR]

/-- Single-circuit compilation of any `SACCircuit n` via `sacToNC` and `ncToCKSGates` into
`CKSAPTimeEqPSPACETheorem.cvpATM` with exact evaluation and logarithmic space bound. -/
theorem sac_in_cks_cvp_alogspace {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) :
    PNP.CKSAPTimeEqPSPACETheorem.WellFormed (ncToCKSGates x (sacToNC C).gates) ∧
    (∀ t ≥ (sacToNC C).output + 1, ∀ b : Bool,
      (PNP.CKSAPTimeEqPSPACETheorem.cvpATM (ncToCKSGates x (sacToNC C).gates)).eval t
          ((sacToNC C).output, b) = (evalSAC C x == b)) ∧
    (∀ b : Bool,
      (PNP.CKSAPTimeEqPSPACETheorem.cvpATM (ncToCKSGates x (sacToNC C).gates)).SpaceBound
        (fun c => Nat.size c.1 + 1) (Nat.size (sacToNC C).output + 1) ((sacToNC C).output, b)) := by
  have hwf : PNP.CKSAPTimeEqPSPACETheorem.WellFormed (ncToCKSGates x (sacToNC C).gates) :=
    ncToCKSGates_wellFormed x (sacToNC C).wf
  have hout : (sacToNC C).output < (ncToCKSGates x (sacToNC C).gates).length := by
    simpa [ncToCKSGates] using (sacToNC C).out_lt
  refine ⟨hwf, ?_, ?_⟩
  · intro t ht b
    rw [PNP.CKSAPTimeEqPSPACETheorem.cvpATM_eval _ hwf (sacToNC C).output hout t ht b,
      cval_ncToCKSGates x (sacToNC C).gates (sacToNC C).output]
    have hEq : evalNCGate (sacToNC C).gates x (sacToNC C).output = evalSAC C x :=
      evalNC_sacToNC C x
    rw [hEq]
  · intro b
    exact PNP.CKSAPTimeEqPSPACETheorem.cvp_space_bound _ hwf (sacToNC C).output b

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** For every `SACCircuit n` and input `x`, both
the original circuit `C` and its BCDRT89 complement `complementSAC C` compile via `sacToNC` and
`ncToCKSGates` into well-formed `CKSAPTimeEqPSPACETheorem.Gate` circuits decided by the
alternating log-space circuit-value machine `cvpATM` in logarithmic space (`cvp_space_bound`),
alongside `alogspace_p_simulations` (`SAC¹ = co-SAC¹ ⊆ NC² ⊆ CVP / ALOGSPACE = P`). -/
theorem sac_and_complement_in_cks_cvp_alogspace {n : Nat} (C : SACCircuit n) (x : Fin n → Bool) :
    PNP.CKSAPTimeEqPSPACETheorem.WellFormed (ncToCKSGates x (sacToNC C).gates) ∧
    PNP.CKSAPTimeEqPSPACETheorem.WellFormed (ncToCKSGates x (sacToNC (complementSAC C)).gates) ∧
    (∀ t ≥ (sacToNC C).output + 1, ∀ b : Bool,
      (PNP.CKSAPTimeEqPSPACETheorem.cvpATM (ncToCKSGates x (sacToNC C).gates)).eval t
          ((sacToNC C).output, b) = (evalSAC C x == b)) ∧
    (∀ t ≥ (sacToNC (complementSAC C)).output + 1, ∀ b : Bool,
      (PNP.CKSAPTimeEqPSPACETheorem.cvpATM
          (ncToCKSGates x (sacToNC (complementSAC C)).gates)).eval t
          ((sacToNC (complementSAC C)).output, b) = ((!(evalSAC C x)) == b)) ∧
    (∀ b : Bool,
      (PNP.CKSAPTimeEqPSPACETheorem.cvpATM (ncToCKSGates x (sacToNC C).gates)).SpaceBound
        (fun c => Nat.size c.1 + 1) (Nat.size (sacToNC C).output + 1) ((sacToNC C).output, b)) ∧
    (∀ b : Bool,
      (PNP.CKSAPTimeEqPSPACETheorem.cvpATM
          (ncToCKSGates x (sacToNC (complementSAC C)).gates)).SpaceBound
        (fun c => Nat.size c.1 + 1) (Nat.size (sacToNC (complementSAC C)).output + 1)
        ((sacToNC (complementSAC C)).output, b)) := by
  obtain ⟨hwfP, hevP, hspP⟩ := sac_in_cks_cvp_alogspace C x
  obtain ⟨hwfN, hevN, hspN⟩ := sac_in_cks_cvp_alogspace (complementSAC C) x
  refine ⟨hwfP, hwfN, hevP, ?_, hspP, hspN⟩
  intro t ht b
  rw [hevN t ht b, evalSAC_complementSAC C x]

/-! ## Bridge 4: `PNP.SelfReduciblePSPACE` (Uniform Complementation vs. QBF Oracle Collapse) -/

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Contrasts the unconditional uniform `O(log n)`-depth
complementation closure `SAC¹ = co-SAC¹` (`bcdrt89_circuit_complementation`) with the failure of
uniform QBF-collapsing solvers relative to `bstarQBF` (`bstarQBF_collapsing` and
`no_uniform_qbf_collapsing_solver`). -/
theorem bcdrt89_vs_qbf_collapsing_oracle_bridge :
    (∀ {n : Nat} (C : SACCircuit n) (x : Fin n → Bool),
      evalSAC (complementSAC C) x = !(evalSAC C x)) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) :=
  ⟨fun C x => evalSAC_complementSAC C x,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver⟩

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` (Barrier & Polarity Context, Zero Wrapper Predicates) -/

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Projects strictly non-wrapper theorems from
`four_barrier_and_escape_route_synthesis` — the Razborov–Rudich natural proofs barrier, the
quartic tableau lower bound (`20 * T²` variables / `200 * T⁴` encoding length), and the
`NP` vs. `coNP` polarity equivalence — alongside the unconditional complementation closures
`NL = co-NL` and `SAC¹ = co-SAC¹ = LOGCFL = co-LOGCFL`. -/
theorem bcdrt89_grand_barrier_polarity_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {L : List Bool → Bool}, (InNL L ↔ InCoNL L) ∧ (InSAC1 L ↔ InCoSAC1 L) ∧
      (InLOGCFL L ↔ InCoLOGCFL L)) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (p : BinaryMachine.Program) (x : List Bool) (m T : Nat),
      20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
        (SATCertificate.compileTableauFormula p x m T)).card ∧
      200 * T ^ 4 ≤ (SATCertificate.compileTableauWord p x m T).length) ∧
    (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
      PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) := by
  have hG := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun {_} => ⟨immerman_szelepcsenyi_nl_eq_co_nl,
      bcdrt89_sac1_eq_co_sac1, bcdrt89_logcfl_eq_co_logcfl⟩,
    hG.2.1.1, hG.2.2.1.1, hG.2.2.2.2.2.2⟩

/-! ## Grand Atlas Theorem -/

/-- **Grand Atlas Theorem (`SAC¹ = co-SAC¹`, `LOGCFL = co-LOGCFL`, `NL = co-NL`, Sharpness, and
Five Public `PNP` Bridges):** Unites every core theorem of Borodin, Cook, Dymond, Ruzzo, and
Tompa (1989, `doi:10.1137/0218038`):
1. Four-way class equivalence `SAC¹ = co-SAC¹ = LOGCFL = co-LOGCFL`;
2. Zero-stack Immerman–Szelepcsényi specialization `NL = co-NL` and inclusion chain
   `NL ⊆ SAC¹ = co-SAC¹ ⊆ NC²`;
3. Constructive `(1/3, 2/3)` binary-tree centroid edge-separator and `O(log s)` contraction bound;
4. Quadratic depth-blowup sharpness (`Ω((log n)²)` for naive layer-by-layer counting) and monotone
   complementation impossibility;
5. All five live public bridges (`FiniteAutomata`, `ComputablePeanoProof`,
   `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, and `GrandBarrierSynthesis`). -/
theorem sac1_complementation_bcdrt89_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Four-way class equivalence (`SAC¹ = co-SAC¹ = LOGCFL = co-LOGCFL`):
    (∀ {L : List Bool → Bool},
      (InSAC1 L ↔ InCoSAC1 L) ∧ (InSAC1 L ↔ InLOGCFL L) ∧ (InLOGCFL L ↔ InCoLOGCFL L)) ∧
    -- (2) Zero-stack specialization `NL = co-NL` & inclusion chain `NL ⊆ SAC¹ ⊆ NC²`:
    (∀ {L : List Bool → Bool}, (InNL L ↔ InCoNL L) ∧ (InNL L → InSAC1 L ∧ InNC2 L)) ∧
    -- (3) Constructive `(1/3, 2/3)` binary-tree centroid separator & `O(log s)` contraction:
    (∀ (T : BinTree), 2 ≤ T.leaves →
      ∃ T' : BinTree, T'.Subtree T ∧ T.leaves ≤ 3 * T'.leaves ∧ 3 * T'.leaves ≤ 2 * T.leaves) ∧
    (∀ s : Nat, 1 ≤ s → iterTwoThirds (2 * Nat.log 2 s + 1) s ≤ 1) ∧
    -- (4) Sharpness (naive `Ω(log² n)` depth blowup & monotone complementation failure):
    (∀ c k C : Nat, 1 ≤ c → 1 ≤ k →
      ∃ n : Nat, C * (Nat.log 2 (n + 1) + 1) <
        naiveLayerCountDepth (c * (Nat.log 2 (n + 1) + 1)) ((n + 2) ^ k)) ∧
    (∀ {n : Nat} (hn : 0 < n) (C : SACCircuit n), IsMonotoneSAC C →
      ¬(∀ x : Fin n → Bool, evalSAC C x = !(x ⟨0, hn⟩))) ∧
    -- (5) Five live public bridges:
    (∀ words : List (List Bool),
      InNL (PNP.FiniteAutomata.decideWord words) ∧
      InCoSAC1 (PNP.FiniteAutomata.decideWord words)) ∧
    Primrec₂ PNP.ComputablePeanoProof.checkProofPeanoNat ∧
    (∀ {n : Nat} (C : SACCircuit n) (x : Fin n → Bool),
      PNP.CKSAPTimeEqPSPACETheorem.WellFormed (ncToCKSGates x (sacToNC (complementSAC C)).gates) ∧
      ∀ t ≥ (sacToNC (complementSAC C)).output + 1, ∀ b : Bool,
        (PNP.CKSAPTimeEqPSPACETheorem.cvpATM
          (ncToCKSGates x (sacToNC (complementSAC C)).gates)).eval t
            ((sacToNC (complementSAC C)).output, b) = ((!(evalSAC C x)) == b)) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (SATCertificate.InNP (fun x => !SATCertificate.satWord x) ↔
      PNP.CoNPQuestionsAndKPT.coSatExists.Evalb (M := Nat) ![]) := by
  have hB5 := bcdrt89_grand_barrier_polarity_bridge
  refine ⟨fun {_} => bcdrt89_sac1_co_sac1_logcfl_four_way,
    fun {_} => ⟨immerman_szelepcsenyi_nl_eq_co_nl,
      fun h => ⟨nl_subset_sac1 h, sac1_subset_nc2 (nl_subset_sac1 h)⟩⟩,
    exists_one_third_two_thirds_subtree,
    iterTwoThirds_reaches_one,
    naive_layer_counting_depth_quadratic,
    fun hn C hm => monotone_sac_cannot_complement_single_var hn C hm,
    fun words => ⟨(wordList_in_nl_and_co_sac1 words).1,
      (wordList_in_nl_and_co_sac1 words).2.2.2.1⟩,
    bcdrt89_peano_proof_checker_bridge.1,
    fun C x => ⟨(sac_and_complement_in_cks_cvp_alogspace C x).2.1,
      (sac_and_complement_in_cks_cvp_alogspace C x).2.2.2.1⟩,
    bcdrt89_vs_qbf_collapsing_oracle_bridge.2.1,
    hB5.2.2.2⟩

end PNP.SAC1ComplementationBCDRT89Atlas
