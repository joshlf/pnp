/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KVW00LinearModelCheckAndComplTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Alternating Tree Automata & Linear `CTL` Model Checking (KVW 2000): Grand Atlas

This capstone module unites the formalization of Orna Kupferman, Moshe Y. Vardi, and Pierre
Wolper, *An automata-theoretic approach to branching-time model checking* (J. ACM
47(2):312–360, March 2000, `doi:10.1145/333979.333987`), developed across
`PNP.KVW00AltTreeAutomataCore`, `PNP.KVW00CTLToWeakATACore`, and
`PNP.KVW00LinearModelCheckAndComplTheorem`, with five genuine structural bridges to live
published modules of this repository:

1. **Bridge to `PNP.FiniteAutomata` (Deterministic Word-Chain Specialization & 1-Letter Product):**
   Encodes any bitstring `w : List Bool` as a deterministic serial chain Kripke structure
   `wordKripke w` and compiles single target words (`wordWATA`) and finite word lists
   (`wordListWATA`) into very-weak alternating tree automata matching `PNP.FiniteAutomata.wordDFA`
   and `PNP.FiniteAutomata.compile` (`wordWATA_accepts_iff_wordDFA`,
   `wordListWATA_accepts_iff_compile`, `wordListWATA_decide_eq_decideWord`, and 1-letter
   `productWATA` specialization `wordListWATA_product_emptiness_iff`).
2. **Bridge to `PNP.ComputablePeanoProof` (Bounded Proof-Search Kripke Structure vs.
   Primitive-Recursive PA Verification):**
   Encodes bounded Peano Arithmetic proof search `0 .. B` for a sentence code `φ` as a serial
   chain Kripke structure `peanoSearchKripke φ B` labeled by `checkProofPeanoNat`, proving that
   linear-size `CTL`/`WATA` reachability `decideCTLviaWATA (peanoSearchKripke φ B) 0 (EF atom)`
   decides `∃ d ≤ B, Proof Peano d φ` within product size `≤ 2 * (B + 1)`
   (`peanoSearchKripke_ef_iff`, `peanoSearchKripke_badCode_iff`,
   `kvw00_vs_peano_proof_decidability`).
3. **Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (`PosBool` Alternating Game Compilation into CKS `ATM`):**
   Compiles any positive Boolean transition formula `f : PosBool α` and Boolean valuation `v`
   into an explicit `PNP.CKSAlternatingTMCore.ATM (PosBool α)` (`posBoolATM v`) with universal
   branching on `.and` and existential branching on `.or`, proving exact depth-bounded minimax
   evaluation (`posBoolATM_eval_eq`), halting (`posBoolATM_halts`), exact duality alignment with
   `PosBool.dual` (`posBoolATM_dual_eq`), and CKS path-replay space evaluation
   (`posBoolATM_dfsEval_eq`), paired with `aptime_pspace_simulations` and `qbfATM_eval`.
4. **Bridge to `PNP.SelfReduciblePSPACE` (Bottom-Up Stratum Fixpoint Reduction vs. `TQBF` Local Self-Reducibility):**
   Compiles every prenex QBF `(qs, f)` into an explicit acyclic `WATA Unit` (`qbfToWATA qs f`)
   via `wata_union` (`∃`) and `wata_intersection` (`∀`), proving exact agreement with `evalQBF`
   and `qbfWord (encodeQBF qs f)` (`qbfToWATA_accepts_iff`, `qbfToWATA_decide_eq`), exact
   complementation (`qbfToWATA_dual_eq_not`), and proving that the resulting `WATA`-backed
   candidate satisfies `PNP.SelfReduciblePSPACE.qbfLocalTest` universally
   (`qbfWATACandidate_passes_local_test`).
5. **Bridge to `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone):**
   Unites the complete KVW00 alternating tree automata & linear `CTL` model-checking theorem
   suite with `unconditional_constructive_separations_choice_free` and
   `four_barrier_and_escape_route_synthesis` (`kvw00_alt_tree_automata_atlas`).

## Scope Caveats

- Kripke structures are finite and serial (`0 < (K.succ s).length`), matching standard infinite-path
  `CTL` and KVW00 semantics.
- The linear-size product complexity `|K| * |A|` is proved for exact state count
  (`productWATA_numStates`, `card_productVertex`) and exact total stratum-product cardinality
  (`totalStratumProductCard_eq`); compiling the executable table-backed Lean evaluator
  `decideWATAProduct` into an explicit RAM/Turing machine program with constant-factor overhead
  is outside this module's scope.
- All complexity separations (`P vs NP`, `P vs PSPACE`) remain neutral and unresolved.
-/

namespace PNP.AltTreeAutomataKVW00Atlas

open PNP.KVW00AltTreeAutomataCore
open PNP.KVW00CTLToWeakATACore
open PNP.KVW00LinearModelCheckAndComplTheorem

/-! ## Section 1: Bridge to `PNP.FiniteAutomata` (Word-Chain Specialization) -/

/-- Encodes a finite bitstring `w : List Bool` as a deterministic serial chain Kripke structure
over atomic propositions `Option Bool`: state `i < w.length` carries symbol `some w[i]` and steps
to `i + 1`; terminal sink state `w.length` carries endmarker `none` and self-loops. -/
def wordKripke (w : List Bool) : KripkeStruct (Option Bool) where
  numStates := w.length + 1
  succ := fun i =>
    [if h : i.val < w.length then ⟨i.val + 1, by omega⟩ else ⟨w.length, Nat.lt_succ_self _⟩]
  label := fun i a =>
    match a with
    | none => i.val == w.length
    | some b =>
      match w[i.val]? with
      | some c => b == c
      | none => false
  serial := fun _ => Nat.zero_lt_one

/-- Compiles a target bitstring into a linear-chain `CTLFormula` checking each bit via `EX` and
confirming the endmarker `none` at the end. -/
def wordCTL : List Bool → CTLFormula (Option Bool)
  | [] => .atom none
  | b :: bs => .and (.atom (some b)) (.ex (wordCTL bs))

/-- Exact syntactic size of `wordCTL target`: `3 * target.length + 1`. -/
theorem wordCTL_size (target : List Bool) :
    (wordCTL target).formulaSize = 3 * target.length + 1 := by
  induction target with
  | nil => rfl
  | cons b bs ih =>
    simp only [wordCTL, CTLFormula.formulaSize, List.length_cons, ih]
    omega

/-- Very-weak alternating tree automaton recognizing the singleton word language `{target}` on
chain Kripke structures `wordKripke w`. -/
def wordWATA (target : List Bool) : WATA (Option Bool) :=
  ctlToWATA (wordCTL target)

/-- `wordWATA target` has at most `3 * target.length + 1` states (strictly linear). -/
theorem wordWATA_numStates_le (target : List Bool) :
    (wordWATA target).numStates ≤ 3 * target.length + 1 := by
  rw [← wordCTL_size target]
  exact ctlToWATA_numStates_le (wordCTL target)

/-- Suffix-level correctness of `wordCTL` on `wordKripke w`: `wordCTL target` holds at position
`i ≤ w.length` if and only if `w.drop i = target`. -/
theorem evalCTL_wordKripke_iff (w : List Bool) :
    ∀ (target : List Bool) (i : Fin (wordKripke w).numStates),
      evalCTL (wordKripke w) i (wordCTL target) ↔ w.drop i.val = target := by
  intro target
  induction target with
  | nil =>
    intro i
    have hle : i.val ≤ w.length := Nat.lt_succ_iff.mp i.isLt
    simp only [wordCTL, evalCTL, wordKripke, beq_iff_eq, List.drop_eq_nil_iff]
    omega
  | cons b bs ih =>
    intro i
    simp only [wordCTL, evalCTL, wordKripke, List.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hb, hnext⟩
      cases hget : w[i.val]? with
      | none => simp [hget] at hb
      | some c =>
        simp only [hget, beq_iff_eq] at hb
        have hilt : i.val < w.length := by
          by_contra hge
          have := List.getElem?_eq_none (by omega : w.length ≤ i.val)
          rw [this] at hget
          cases hget
        simp only [hilt, ↓reduceDIte] at hnext
        have hdrop := (ih ⟨i.val + 1, Nat.succ_lt_succ hilt⟩).mp hnext
        rw [List.drop_eq_getElem_cons hilt, hdrop]
        have hce : w[i.val]'hilt = c := Option.some.inj (by rw [← List.getElem?_eq_getElem hilt]; exact hget)
        rw [hce, hb]
    · intro hdrop
      have hilt : i.val < w.length := by
        by_contra hge
        have hnil : w.drop i.val = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [hnil] at hdrop
        cases hdrop
      rw [List.drop_eq_getElem_cons hilt] at hdrop
      injection hdrop with hhd htl
      have hget : w[i.val]? = some b := by
        rw [List.getElem?_eq_getElem hilt, hhd]
      refine ⟨by simp [hget], ?_⟩
      simp only [hilt, ↓reduceDIte]
      exact (ih ⟨i.val + 1, Nat.succ_lt_succ hilt⟩).mpr htl

/-- **Bridge 1a (`wordWATA` ↔ `PNP.FiniteAutomata.wordDFA`):**
`wordWATA target` accepts `wordKripke w` at state `0` if and only if `PNP.FiniteAutomata.wordDFA`
accepts `w`. -/
theorem wordWATA_accepts_iff_wordDFA (target w : List Bool) :
    (wordWATA target).Accepts (wordKripke w) ⟨0, Nat.zero_lt_succ w.length⟩ ↔
      w ∈ (PNP.FiniteAutomata.wordDFA target).accepts := by
  rw [wordWATA, ← ctlToWATA_correct, evalCTL_wordKripke_iff, List.drop_zero,
    PNP.FiniteAutomata.wordDFA_accepts]

/-- Compiles a finite word list into a `WATA` via iterated linear-size `wata_union`. -/
def wordListWATA : List (List Bool) → WATA (Option Bool)
  | [] => ctlToWATA .ff
  | t :: ts => wata_union (wordWATA t) (wordListWATA ts)

/-- **Bridge 1b (`wordListWATA` ↔ `PNP.FiniteAutomata.compile`):**
`wordListWATA words` accepts `wordKripke w` at state `0` if and only if
`PNP.FiniteAutomata.compile words` accepts `w`. -/
theorem wordListWATA_accepts_iff_compile (words : List (List Bool)) (w : List Bool) :
    (wordListWATA words).Accepts (wordKripke w) ⟨0, Nat.zero_lt_succ w.length⟩ ↔
      w ∈ (PNP.FiniteAutomata.compile words).accepts := by
  rw [PNP.FiniteAutomata.compile_accepts]
  induction words with
  | nil =>
    rw [wordListWATA, ← ctlToWATA_correct]
    simp [evalCTL]
  | cons t ts ih =>
    rw [wordListWATA, wata_union_accepts_iff, wordWATA_accepts_iff_wordDFA,
      PNP.FiniteAutomata.wordDFA_accepts, ih, List.mem_cons]

/-- Executable agreement between `decideWATAProduct` on `wordListWATA` and
`PNP.FiniteAutomata.decideWord`. -/
theorem wordListWATA_decide_eq_decideWord (words : List (List Bool)) (w : List Bool) :
    decideWATAProduct (wordKripke w) (wordListWATA words) ⟨0, Nat.zero_lt_succ w.length⟩ =
      PNP.FiniteAutomata.decideWord words w := by
  apply Bool.eq_iff_iff.mpr
  rw [wata_product_model_check_iff, wordListWATA_accepts_iff_compile,
    PNP.FiniteAutomata.compile_accepts, PNP.FiniteAutomata.decideWord_iff]

/-- 1-letter product WATA specialization: emptiness of `productWATA (wordKripke w)
(wordListWATA words) 0` on `unitKripke` agrees identically with `PNP.FiniteAutomata.compile`. -/
theorem wordListWATA_product_emptiness_iff (words : List (List Bool)) (w : List Bool) :
    (productWATA (wordKripke w) (wordListWATA words) ⟨0, Nat.zero_lt_succ w.length⟩).Accepts
        KripkeStruct.unitKripke ⟨0, Nat.zero_lt_one⟩ ↔
      w ∈ (PNP.FiniteAutomata.compile words).accepts :=
  (productWATA_accepts_iff _ _ _).trans (wordListWATA_accepts_iff_compile words w)

/-! ## Section 2: Bridge to `PNP.ComputablePeanoProof` (Bounded PA Proof-Search Kripke Structure) -/

/-- Serial chain Kripke structure over proof codes `0 .. B` for a Gödel-coded arithmetic sentence
`φ`: state `d` is labeled `true` iff `PNP.ComputablePeanoProof.checkProofPeanoNat d φ = true`,
and transitions deterministically along `0 → 1 → ⋯ → B → B → ⋯`. -/
def peanoSearchKripke (φ B : Nat) : KripkeStruct Unit where
  numStates := B + 1
  succ := fun d =>
    [if h : d.val < B then ⟨d.val + 1, by omega⟩ else ⟨B, Nat.lt_succ_self B⟩]
  label := fun d _ => PNP.ComputablePeanoProof.checkProofPeanoNat d.val φ
  serial := fun _ => Nat.zero_lt_one

/-- Along any infinite path starting at `0` in `peanoSearchKripke φ B`, step `i` is `min i B`. -/
private theorem peanoSearchKripke_path_eq (φ B : Nat) {π : Nat → Fin (peanoSearchKripke φ B).numStates}
    (hπ : (peanoSearchKripke φ B).IsPath ⟨0, Nat.zero_lt_succ B⟩ π) :
    ∀ i : Nat, (π i).val = min i B := by
  intro i
  induction i with
  | zero => simp [hπ.1]
  | succ k ih =>
    have hstep : π (k + 1) =
        (if h : (π k).val < B then ⟨(π k).val + 1, Nat.succ_lt_succ h⟩
         else ⟨B, Nat.lt_succ_self B⟩) :=
      List.mem_singleton.mp (hπ.2 k)
    rw [hstep]
    by_cases hk : (π k).val < B
    · simp only [hk, ↓reduceDIte]
      omega
    · simp only [hk, ↓reduceDIte]
      omega

/-- **Bridge 2a (`decideCTLviaWATA` on `peanoSearchKripke` ↔ bounded `Proof Peano`):**
Linear-size `CTL`/`WATA` reachability `EF (atom ())` on `peanoSearchKripke φ B` holds if and
only if there exists a Peano Arithmetic proof of sentence code `φ` with Gödel code `d ≤ B`. -/
theorem peanoSearchKripke_ef_iff (φ B : Nat) :
    decideCTLviaWATA (peanoSearchKripke φ B) ⟨0, Nat.zero_lt_succ B⟩ (.ef (.atom ())) = true ↔
      ∃ d ≤ B, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
        FFL.FirstOrder.Arithmetic.Peano d φ := by
  rw [decideCTLviaWATA_iff]
  simp only [evalCTL]
  constructor
  · rintro ⟨π, hπ, i, hi⟩
    refine ⟨(π i).val, Nat.lt_succ_iff.mp (π i).isLt, ?_⟩
    exact (PNP.ComputablePeanoProof.checkProofPeanoNat_iff (π i).val φ).mp hi
  · rintro ⟨d, hd, hproof⟩
    obtain ⟨π, hπ⟩ := (peanoSearchKripke φ B).exists_path_from ⟨0, Nat.zero_lt_succ B⟩
    refine ⟨π, hπ, d, ?_⟩
    have hpi : (π d).val = d := by
      rw [peanoSearchKripke_path_eq φ B hπ d]
      exact Nat.min_eq_left hd
    show PNP.ComputablePeanoProof.checkProofPeanoNat (π d).val φ = true
    rw [hpi]
    exact (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mpr hproof

/-- **Bridge 2b (`badCode` falsum-proof search specialization):**
At sentence code `13 = ⌜⊥⌝`, `EF (atom ())` on `peanoSearchKripke 13 B` decides whether any
Peano inconsistency code `d ≤ B` exists (`PNP.FiniteObstruction.badCode d`). -/
theorem peanoSearchKripke_badCode_iff (B : Nat) :
    decideCTLviaWATA (peanoSearchKripke 13 B) ⟨0, Nat.zero_lt_succ B⟩ (.ef (.atom ())) = true ↔
      ∃ d ≤ B, PNP.FiniteObstruction.badCode d := by
  rw [peanoSearchKripke_ef_iff]
  refine exists_congr fun d => and_congr_right fun _ => ?_
  rw [← PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
    PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff]

/-- Exact linear product-automaton size for bounded PA proof search: `≤ 2 * (B + 1)`. -/
theorem peanoSearchKripke_product_size (φ B : Nat) :
    (productWATA (peanoSearchKripke φ B) (ctlToWATA (.ef (.atom ())))
      ⟨0, Nat.zero_lt_succ B⟩).numStates ≤ 2 * (B + 1) :=
  (decideCTLviaWATA_product_size (peanoSearchKripke φ B)
    ⟨0, Nat.zero_lt_succ B⟩ (.ef (.atom ()))).1

/-- **Bridge 2c (Paired decidability of `WATA` branching-time model checking and primitive-recursive
PA proof verification):** unites `decideCTLviaWATA_iff`, `peanoSearchKripke_ef_iff`,
`peanoSearchKripke_product_size`, and `PNP.ComputablePeanoProof.primrecRel_proof_peano`. -/
theorem kvw00_vs_peano_proof_decidability :
    (∀ {AP : Type} (K : KripkeStruct AP) (s : Fin K.numStates) (φ : CTLFormula AP),
      decideCTLviaWATA K s φ = true ↔ evalCTL K s φ) ∧
    (∀ φ B : Nat,
      decideCTLviaWATA (peanoSearchKripke φ B) ⟨0, Nat.zero_lt_succ B⟩ (.ef (.atom ())) = true ↔
        ∃ d ≤ B, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
          FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecRel (FFL.FirstOrder.Arithmetic.Bootstrapping.Proof (V := Nat)
      FFL.FirstOrder.Arithmetic.Peano) :=
  ⟨fun K s φ => decideCTLviaWATA_iff K s φ,
   peanoSearchKripke_ef_iff,
   PNP.ComputablePeanoProof.primrecRel_proof_peano⟩

/-! ## Section 3: Bridge to `PNP.CKSAPTimeEqPSPACETheorem` (`PosBool` as CKS `ATM`) -/

/-- Compiles a positive Boolean valuation `v : α → Bool` into an explicit Chandra–Kozen–Stockmeyer
configuration-graph alternating machine (`PNP.CKSAlternatingTMCore.ATM (PosBool α)`):
`.and` branches universally, `.or` branches existentially, and leaves halt in `.acc`/`.rej`. -/
def posBoolATM {α : Type} (v : α → Bool) : PNP.CKSAlternatingTMCore.ATM (PosBool α) where
  mode
    | .tt => .acc
    | .ff => .rej
    | .var x => if v x then .acc else .rej
    | .and _ _ => .univ
    | .or _ _ => .exist
  next
    | .and f g => [f, g]
    | .or f g => [f, g]
    | _ => []

/-- **Bridge 3a (Exact minimax evaluation of `PosBool` by `posBoolATM`):**
At every depth `t ≥ f.size`, CKS alternating evaluation `(posBoolATM v).eval t f` equals
`f.eval v`. -/
theorem posBoolATM_eval_eq {α : Type} (v : α → Bool) :
    ∀ (f : PosBool α) (t : Nat), f.size ≤ t → (posBoolATM v).eval t f = f.eval v
  | .tt, t, ht => by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by simp [PosBool.size] at ht; omega⟩
    exact PNP.CKSAlternatingTMCore.ATM.eval_succ_acc t' rfl
  | .ff, t, ht => by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by simp [PosBool.size] at ht; omega⟩
    exact PNP.CKSAlternatingTMCore.ATM.eval_succ_rej t' rfl
  | .var x, t, ht => by
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by simp [PosBool.size] at ht; omega⟩
    have hm : (posBoolATM v).mode (.var x) = if v x then .acc else .rej := rfl
    cases hv : v x
    · exact (PNP.CKSAlternatingTMCore.ATM.eval_succ_rej t' (by rw [hm, hv]; rfl)).trans
        (by simp [PosBool.eval, hv])
    · exact (PNP.CKSAlternatingTMCore.ATM.eval_succ_acc t' (by rw [hm, hv]; rfl)).trans
        (by simp [PosBool.eval, hv])
  | .and f g, t, ht => by
    simp only [PosBool.size] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hf := posBoolATM_eval_eq v f t' (by omega)
    have hg := posBoolATM_eval_eq v g t' (by omega)
    show ([f, g].all ((posBoolATM v).eval t')) = (f.eval v && g.eval v)
    simp only [List.all_cons, List.all_nil, Bool.and_true, hf, hg]
  | .or f g, t, ht => by
    simp only [PosBool.size] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hf := posBoolATM_eval_eq v f t' (by omega)
    have hg := posBoolATM_eval_eq v g t' (by omega)
    show ([f, g].any ((posBoolATM v).eval t')) = (f.eval v || g.eval v)
    simp only [List.any_cons, List.any_nil, Bool.or_false, hf, hg]

/-- Every `PosBool` formula halts in `posBoolATM v` within depth `f.size`. -/
theorem posBoolATM_halts {α : Type} (v : α → Bool) (f : PosBool α) :
    (posBoolATM v).HaltsIn f.size f := by
  have hmono : ∀ {a b : Nat} {h : PosBool α}, a ≤ b →
      (posBoolATM v).HaltsIn a h → (posBoolATM v).HaltsIn b h := by
    intro a b h hab ha
    induction hab with
    | refl => exact ha
    | step _ ih => exact PNP.CKSAlternatingTMCore.ATM.haltsIn_mono _ ih
  induction f with
  | tt => exact Or.inl rfl
  | ff => exact Or.inr (Or.inl rfl)
  | var x =>
    cases hv : v x
    · exact Or.inr (Or.inl (by simp [posBoolATM, hv]))
    · exact Or.inl (by simp [posBoolATM, hv])
  | and f g ihf ihg =>
    have hsize : (PosBool.and f g).size = (f.size + g.size) + 1 := by
      simp [PosBool.size]; omega
    rw [hsize]
    refine Or.inr (Or.inr fun d hd => ?_)
    simp only [posBoolATM, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl
    · exact hmono (Nat.le_add_right _ _) ihf
    · exact hmono (Nat.le_add_left _ _) ihg
  | or f g ihf ihg =>
    have hsize : (PosBool.or f g).size = (f.size + g.size) + 1 := by
      simp [PosBool.size]; omega
    rw [hsize]
    refine Or.inr (Or.inr fun d hd => ?_)
    simp only [posBoolATM, List.mem_cons, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | rfl
    · exact hmono (Nat.le_add_right _ _) ihf
    · exact hmono (Nat.le_add_left _ _) ihg

/-- **Bridge 3b (Duality alignment between CKS `ATM.dual` and KVW00 `PosBool.dual`):**
Dualizing `posBoolATM v` computes `f.dual` under the negated valuation `fun x => !v x`. -/
theorem posBoolATM_dual_eq {α : Type} (v : α → Bool) (f : PosBool α) :
    (posBoolATM v).dual.eval f.size f = f.dual.eval (fun x => !v x) := by
  rw [PNP.CKSAlternatingTMCore.ATM.eval_dual _ (posBoolATM_halts v f),
    posBoolATM_eval_eq v f f.size (Nat.le_refl _), PosBool.eval_dual]
  have hnn : (fun x => !(!v x)) = v := by funext x; exact Bool.not_not (v x)
  rw [hnn]

/-- **Bridge 3c (CKS path-replay space-bounded evaluation of `PosBool`):**
`PNP.CKSAlternatingTimeVsSpaceCore.dfsEval` on `posBoolATM v` decides `f.eval v` using a binary
branch stack of depth at most `f.size`. -/
theorem posBoolATM_dfsEval_eq {α : Type} (v : α → Bool) (f : PosBool α) :
    PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (posBoolATM v) f f.size [] = f.eval v := by
  rw [PNP.CKSAlternatingTimeVsSpaceCore.dfsEval_eq_eval]
  exact posBoolATM_eval_eq v f f.size (Nat.le_refl _)

/-- **Bridge 3d (KVW00 `PosBool` Alternation & CKS `APTIME = PSPACE` Package):**
Pairs `posBoolATM` evaluation, duality, and path-replay space evaluation with CKS's
`aptime_pspace_simulations` and `qbfATM_eval`. -/
theorem kvw00_cks_alternation_bridge :
    (∀ {α : Type} (v : α → Bool) (f : PosBool α),
      (posBoolATM v).eval f.size f = f.eval v ∧
      (posBoolATM v).dual.eval f.size f = f.dual.eval (fun x => !v x) ∧
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (posBoolATM v) f f.size [] = f.eval v) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAPTimeEqPSPACETheorem.qbfATM.eval qs.length ⟨qs, f⟩ =
        PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
     (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
       PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) :=
  ⟨fun v f => ⟨posBoolATM_eval_eq v f f.size (Nat.le_refl _),
     posBoolATM_dual_eq v f, posBoolATM_dfsEval_eq v f⟩,
   PNP.CKSAPTimeEqPSPACETheorem.qbfATM_eval,
   ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
    PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2⟩⟩

/-! ## Section 4: Bridge to `PNP.SelfReduciblePSPACE` (`TQBF` via Stratified `WATA`) -/

/-- Compiles any prenex quantified Boolean formula `(qs, f)` into an explicit acyclic `WATA Unit`
whose strata mirror the quantifier alternation tree: `true` (`∃`) uses `wata_union` and `false`
(`∀`) uses `wata_intersection`. -/
def qbfToWATA : (qs : List Bool) → PNP.FiniteSearch.Formula qs.length → WATA Unit
  | [], f =>
    WATA.single false (fun _ => if f.eval Fin.elim0 then .tt else .ff)
      (fun _ => by cases f.eval Fin.elim0 <;> trivial)
  | true :: qs, f =>
    wata_union (qbfToWATA qs (f.restrict false)) (qbfToWATA qs (f.restrict true))
  | false :: qs, f =>
    wata_intersection (qbfToWATA qs (f.restrict false)) (qbfToWATA qs (f.restrict true))

/-- **Bridge 4a (`qbfToWATA` semantic equivalence with `evalQBF`):**
`qbfToWATA qs f` accepts `KripkeStruct.unitKripke` if and only if `evalQBF qs f = true`. -/
theorem qbfToWATA_accepts_iff :
    ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      (qbfToWATA qs f).Accepts KripkeStruct.unitKripke ⟨0, Nat.zero_lt_one⟩ ↔
        PNP.SelfReduciblePSPACE.evalQBF qs f = true
  | [], f => by
    rw [WATA.Accepts, WATA.acceptsFrom_iff_stepSat]
    simp only [qbfToWATA, WATA.single, PNP.SelfReduciblePSPACE.evalQBF]
    split_ifs with hv <;> simp [StepSat, PosBool.Sat, hv]
  | true :: qs, f => by
    rw [qbfToWATA, wata_union_accepts_iff, qbfToWATA_accepts_iff qs (f.restrict false),
      qbfToWATA_accepts_iff qs (f.restrict true), PNP.SelfReduciblePSPACE.evalQBF, Bool.or_eq_true]
  | false :: qs, f => by
    rw [qbfToWATA, wata_intersection_accepts_iff, qbfToWATA_accepts_iff qs (f.restrict false),
      qbfToWATA_accepts_iff qs (f.restrict true), PNP.SelfReduciblePSPACE.evalQBF, Bool.and_eq_true]

/-- Executable bottom-up stratum evaluation `decideWATAProduct` on `qbfToWATA qs f` computes
`evalQBF qs f` identically. -/
theorem qbfToWATA_decide_eq (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    decideWATAProduct KripkeStruct.unitKripke (qbfToWATA qs f) ⟨0, Nat.zero_lt_one⟩ =
      PNP.SelfReduciblePSPACE.evalQBF qs f := by
  apply Bool.eq_iff_iff.mpr
  rw [wata_product_model_check_iff, qbfToWATA_accepts_iff]

/-- Complementation via `wata_complement` computes the exact negation `!evalQBF qs f`. -/
theorem qbfToWATA_dual_eq_not (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    decideWATAProduct KripkeStruct.unitKripke (wata_complement (qbfToWATA qs f))
        ⟨0, Nat.zero_lt_one⟩ =
      !PNP.SelfReduciblePSPACE.evalQBF qs f := by
  rw [wata_complement, decideWATAProduct_dual, qbfToWATA_decide_eq]

/-- `BoundedQBFCandidate` backed by our bottom-up stratum `WATA` product model checker. -/
def qbfWATACandidate : PNP.SelfReduciblePSPACE.BoundedQBFCandidate :=
  fun qs f => some (decideWATAProduct KripkeStruct.unitKripke (qbfToWATA qs f) ⟨0, Nat.zero_lt_one⟩)

/-- **Bridge 4b (`qbfWATACandidate` satisfies `SelfReduciblePSPACE.qbfLocalTest` everywhere and
matches `qbfWord` on canonical encodings):** -/
theorem qbfWATACandidate_passes_local_test :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.SelfReduciblePSPACE.qbfLocalTest qbfWATACandidate qs f = true) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decideWATAProduct KripkeStruct.unitKripke (qbfToWATA qs f) ⟨0, Nat.zero_lt_one⟩ =
        PNP.SelfReduciblePSPACE.qbfWord (PNP.SelfReduciblePSPACE.encodeQBF qs f)) := by
  refine ⟨(PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct qbfWATACandidate).mpr ?_, ?_⟩
  · intro qs f
    exact congrArg some (qbfToWATA_decide_eq qs f)
  · intro qs f
    rw [PNP.SelfReduciblePSPACE.qbfWord_encode_eq_evalQBF, qbfToWATA_decide_eq]

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` & Grand Atlas Capstone -/

/-- **KVW00 Core Capstone (`kvw00_core_capstone`):**
Packages the central theorems of Kupferman–Vardi–Wolper (J. ACM 2000):
1. Positive Boolean duality (`PosBool.dual_dual`, `PosBool.sat_dual_iff`),
2. Equivalence of weak and Büchi acceptance on stratified automata (`WATA.accepts_iff_ataAccepts`),
3. Complementation by dualization (`wata_dual_complementation`),
4. Linear-size `CTL → WATA` compilation (`ctlToWATA_numStates_le`, `ctlToWATA_veryWeak`,
   `ctlToWATA_correct`),
5. 1-letter product reduction & executable linear-size model checking (`productWATA_accepts_iff`,
   `totalStratumProductCard_eq`, `wata_product_model_check_iff`, `decideCTLviaWATA_iff`,
   `decideCTLviaWATA_product_size`),
6. Linear-size Boolean closure (`wata_boolean_closure_linear`),
7. Polarity-swap & non-weak Büchi dualization sharpness counterexamples plus concrete `AG EF p`
   vs. `AF AG p` and branching-fork witnesses. -/
theorem kvw00_core_capstone :
    -- (1) PosBool duality & WATA Büchi/weak collapse + complementation:
    ((∀ {α : Type} (f : PosBool α) (P : α → Prop),
        f.dual.dual = f ∧ (f.dual.Sat P ↔ ¬ f.Sat (fun x => ¬ P x))) ∧
      (∀ {AP : Type} (A : WATA AP) (K : KripkeStruct AP) (s : Fin K.numStates),
        (A.Accepts K s ↔ ATAAccepts A.toATA K s) ∧
        (A.dual.Accepts K s ↔ ¬ A.Accepts K s))) ∧
    -- (2) Linear-size CTL → WATA translation + exact semantic correctness:
    (∀ {AP : Type} (K : KripkeStruct AP) (s : Fin K.numStates) (φ : CTLFormula AP),
      (ctlToWATA φ).numStates ≤ φ.formulaSize ∧
      (ctlToWATA φ).IsVeryWeak ∧
      (evalCTL K s φ ↔ (ctlToWATA φ).Accepts K s)) ∧
    -- (3) 1-letter product reduction, exact stratum-sum accounting & executable model checking:
    ((∀ {AP : Type} (K : KripkeStruct AP) (A : WATA AP) (s : Fin K.numStates),
        (productWATA K A s).numStates = A.numStates * K.numStates ∧
        totalStratumProductCard A K = A.numStates * K.numStates ∧
        ((productWATA K A s).Accepts KripkeStruct.unitKripke ⟨0, Nat.zero_lt_one⟩ ↔
          A.Accepts K s) ∧
        (decideWATAProduct K A s = true ↔ A.Accepts K s)) ∧
      (∀ {AP : Type} (K : KripkeStruct AP) (s : Fin K.numStates) (φ : CTLFormula AP),
        (decideCTLviaWATA K s φ = true ↔ evalCTL K s φ) ∧
        (productWATA K (ctlToWATA φ) s).numStates ≤ φ.formulaSize * K.numStates)) ∧
    -- (4) Sharpness counterexamples & concrete AG EF / AF AG / branching witnesses:
    ((¬ evalCTL kripkeFalseLoop ⟨0, Nat.zero_lt_one⟩ (.ef (.atom ())) ∧
        efFlippedWATA.Accepts kripkeFalseLoop ⟨0, Nat.zero_lt_one⟩) ∧
      (evalCTL kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩ (.eg (.atom ())) ∧
        ¬ egFlippedWATA.Accepts kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩) ∧
      (ATAAccepts nonWeakToggleATA kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩ ∧
        ATAAccepts (naiveATADual nonWeakToggleATA) kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩) ∧
      (evalCTL kripkeAGEF ⟨0, by decide⟩ (.ag (.ef (.atom ()))) ∧
        ¬ evalCTL kripkeAGEF ⟨0, by decide⟩ (.af (.ag (.atom ())))) ∧
      (evalCTL kripkeAFAG ⟨0, by decide⟩ (.af (.ag (.atom ()))) ∧
        evalCTL kripkeAFAG ⟨0, by decide⟩ (.ag (.ef (.atom ()))))) :=
  ⟨⟨fun f P => ⟨PosBool.dual_dual f, PosBool.sat_dual_iff P f⟩,
    fun A K s => ⟨A.accepts_iff_ataAccepts K s, wata_dual_complementation A K s⟩⟩,
   fun K s φ => ⟨ctlToWATA_numStates_le φ, ctlToWATA_veryWeak φ, ctlToWATA_correct K s φ⟩,
   ⟨fun K A s => ⟨rfl, totalStratumProductCard_eq A K, productWATA_accepts_iff K A s,
      wata_product_model_check_iff K A s⟩,
    fun K s φ => ⟨decideCTLviaWATA_iff K s φ, (decideCTLviaWATA_product_size K s φ).1⟩⟩,
   ⟨ef_polarity_swap_unsound, eg_polarity_swap_unsound, nonweak_buchi_naive_dual_fails,
    ⟨kripkeAGEF_witness.1, kripkeAGEF_witness.2.1⟩, kripkeAFAG_witness⟩⟩

/-- **Grand Atlas Capstone (`kvw00_alt_tree_automata_atlas`):**
Unites the complete Kupferman–Vardi–Wolper (2000) alternating tree automata & linear `CTL`
model-checking development and all four cross-module structural bridges (`FiniteAutomata`,
`ComputablePeanoProof`, `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`) with the repository's
`GrandBarrierSynthesis` constructive separations and four-barrier synthesis. -/
theorem kvw00_alt_tree_automata_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Complete KVW00 core & sharpness witnesses:
    ((∀ {AP : Type} (K : KripkeStruct AP) (s : Fin K.numStates) (φ : CTLFormula AP),
        (ctlToWATA φ).numStates ≤ φ.formulaSize ∧
        (ctlToWATA φ).IsVeryWeak ∧
        (decideCTLviaWATA K s φ = true ↔ evalCTL K s φ)) ∧
      (∀ {AP : Type} (A B : WATA AP) (K : KripkeStruct AP) (s : Fin K.numStates),
        ((wata_complement A).Accepts K s ↔ ¬ A.Accepts K s) ∧
        ((wata_union A B).Accepts K s ↔ A.Accepts K s ∨ B.Accepts K s) ∧
        ((wata_intersection A B).Accepts K s ↔ A.Accepts K s ∧ B.Accepts K s)) ∧
      (ATAAccepts nonWeakToggleATA kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩ ∧
        ATAAccepts (naiveATADual nonWeakToggleATA) kripkeTrueLoop ⟨0, Nat.zero_lt_one⟩) ∧
      (evalCTL kripkeAGEF ⟨0, by decide⟩ (.ag (.ef (.atom ()))) ∧
        ¬ evalCTL kripkeAGEF ⟨0, by decide⟩ (.af (.ag (.atom ()))))) ∧
    -- (2) Four cross-module structural bridges (`FiniteAutomata`, `ComputablePeanoProof`,
    --     `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`):
    ((∀ (words : List (List Bool)) (w : List Bool),
        decideWATAProduct (wordKripke w) (wordListWATA words) ⟨0, Nat.zero_lt_succ w.length⟩ =
          PNP.FiniteAutomata.decideWord words w) ∧
      (∀ φ B : Nat,
        decideCTLviaWATA (peanoSearchKripke φ B) ⟨0, Nat.zero_lt_succ B⟩ (.ef (.atom ())) = true ↔
          ∃ d ≤ B, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
            FFL.FirstOrder.Arithmetic.Peano d φ) ∧
      (∀ {α : Type} (v : α → Bool) (f : PosBool α),
        (posBoolATM v).eval f.size f = f.eval v ∧
        (posBoolATM v).dual.eval f.size f = f.dual.eval (fun x => !v x)) ∧
      (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        PNP.SelfReduciblePSPACE.qbfLocalTest qbfWATACandidate qs f = true)) ∧
    -- (3) `GrandBarrierSynthesis` constructive core & four-barrier synthesis:
    ((¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
        (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
          PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcc := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨fun K s φ => ⟨ctlToWATA_numStates_le φ, ctlToWATA_veryWeak φ,
      decideCTLviaWATA_iff K s φ⟩,
    fun A B K s => ⟨wata_complement_accepts_iff A K s, wata_union_accepts_iff A B K s,
      wata_intersection_accepts_iff A B K s⟩,
    nonweak_buchi_naive_dual_fails,
    ⟨kripkeAGEF_witness.1, kripkeAGEF_witness.2.1⟩⟩,
   ⟨wordListWATA_decide_eq_decideWord,
    peanoSearchKripke_ef_iff,
    fun v f => ⟨posBoolATM_eval_eq v f f.size (Nat.le_refl _), posBoolATM_dual_eq v f⟩,
    qbfWATACandidate_passes_local_test.1⟩,
   ⟨⟨hcc.2.1, hcc.1⟩, hfb.2.1.1, hfb.2.2.2.1⟩⟩

end PNP.AltTreeAutomataKVW00Atlas
