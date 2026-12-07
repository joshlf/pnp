/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Ko83SelfReducibilityCore
import PNP.Ko83WeakPSelectiveAndAdviceCore

/-!
# Self-Reducible Collapses, Advice Self-Checking & Sharpness Counterexamples (Ko 1983)

This module proves Flagship Theorems 2 and 3 of our Lean 4 formalization of Ker-I Ko,
*"On self-reducibility and weak P-selectivity"*, *Journal of Computer and System Sciences*
**26**(2):209–221 (April 1983), `doi:10.1016/0022-0000(83)90013-2`:

1. **Flagship Theorem 2a — Disjunctive (and Conjunctive) Self-Reducible + P-Selective ⇒ Polynomial
   Pruning (`ko83_disjSelfRed_pSel_in_P`, `ko83_conjSelfRed_pSel_in_P`):**
   - Executable selector-pruning loop `disjSelfRedPrune` maintaining a SINGLE surviving instance
     per level of the self-reduction tree by folding the selector `p.sel` across `w.children cur`.
   - Works for **arbitrary non-transitive** P-selectors `p`: preserves `L cur = L x` at every step,
     terminates within at most `w.ord.rank x ≤ w.ord.depthBound.eval x.length` steps, and makes at
     most `w.ord.depthBound.eval x.length * w.fanoutBound.eval x.length` selector calls on
     length-nonincreasing witnesses (including `SAT`, `UNSAT`, and `TAUT`).
2. **Flagship Theorem 2b — General Turing Self-Reducible + `P/poly` ⇒ `Σ₂^P ∩ Π₂^P` Self-Checkable
   Advice (`selfRedAdviceCheck_iff_correct`, `ko83_turingSelfRed_in_Ppoly_sigma2`,
   `ko83_turingSelfRed_in_Ppoly_pi2`):**
   - Exact downward self-checking of polynomial-size advice tables `advs` across all lengths
     `0 .. n` (`selfRedAdviceCheck_iff_correct`), proving concrete `∃ advs ∀ y` (`Σ₂^P`) and
     `∀ advs (∀ y → ...)` (`Π₂^P`) characterizations for EVERY length-nonincreasing Turing
     self-reducible language in `InConcretePPoly` — generalizing Karp–Lipton from `SAT`
     (`ko83_sat_in_Ppoly_sigma2`) to `PSPACE`-complete `TQBF` (`ko83_qbf_in_Ppoly_sigma2`).
3. **Flagship Theorem 2c — Weakly P-Selective vs. P-Selective Hierarchy & Condorcet Sharpness
   (`condorcet_nontransitive_sharpness`, `weakPSelective_hierarchy_summary`):**
   - Explicit non-total weak selector on a 2-word slice proving `WeakPSelector` strictly
     generalizes total pairwise comparison relations (`weakSelector_incomparable_witness`).
   - Explicit Condorcet 3-cycle P-selector `condorcetSel` on `{0,1}^2` proving that NO 1-element
     dominating advice suffices (`condorcet_no_single_dominator`), whereas Ko's 2-element
     dominating set `[w₀, w₁]` succeeds (`condorcet_two_dominators_succeed`).
4. **Flagship Theorem 3 — Kernel-Checked `decide` Witnesses (`ko83_sharpness_witnesses_decide`):**
   - Kernel-checked `decide` verification of the Condorcet 3-cycle, exact `⌈log₂(N + 1)⌉`
     dominating-set extraction on the Paley quadratic-residue tournament `QR₇` (`N = 7`, with
     `decide`-verified proof that NO 2-element dominating set exists so `3 = ⌈log₂ 8⌉` is sharp!)
     and an `N = 8` tournament (`tourney8Edge`), plus a complete 3-variable `SAT` selector-pruning
     trace (`sat3_pruning_trace_decide`) deciding `sat3Formula` and `unsat3Formula` in 3 selector
     calls.

## Scope Notes

- Polynomial-time complexity of `disjSelfRedPrune` is established via explicit step counts and
  selector-call counts bounded by `w.ord.depthBound` and `w.fanoutBound`, and `Σ₂^P`/`Π₂^P`
  collapses are expressed directly via concrete polynomial-length advice tables and `QueryTree`
  verification predicates rather than Turing-machine clock wrappers.
-/

namespace PNP.Ko83SelfRedCollapseAndSharpnessTheorem

open PNP.FiniteSearch (Formula)
open PNP.SATCertificate (satWord encodeFormula decodeFormula)
open PNP.SelfReduciblePSPACE (qbfWord)
open PNP.Ko83SelfReducibilityCore
open PNP.Ko83WeakPSelectiveAndAdviceCore

/-! ## Section 1: Flagship Theorem 2a — Disjunctive Self-Reducible + P-Selective Pruning -/

/-- Folds a binary selector `sel` across a nonempty list `best :: rest` to pick a single survivor.
Works without any transitivity or symmetry assumption on `sel`. -/
def selectWinner (sel : Word → Word → Word) (best : Word) : List Word → Word
  | [] => best
  | y :: ys => selectWinner sel (sel best y) ys

/-- `selectWinner` always returns a member of `best :: rest` whenever `sel` always returns one of
its two arguments. -/
theorem selectWinner_mem {sel : Word → Word → Word} (hch : ∀ u v, sel u v = u ∨ sel u v = v) :
    ∀ (best : Word) (rest : List Word), selectWinner sel best rest ∈ best :: rest
  | best, [] => List.mem_cons_self ..
  | best, y :: ys => by
    unfold selectWinner
    have hrec := selectWinner_mem hch (sel best y) ys
    rcases List.mem_cons.mp hrec with hhead | htail
    · rw [hhead]
      rcases hch best y with h1 | h2
      · rw [h1]; exact List.mem_cons_self ..
      · rw [h2]; exact List.mem_cons_of_mem best (List.mem_cons_self ..)
    · exact List.mem_cons_of_mem best (List.mem_cons_of_mem y htail)

/-- **Non-Transitive Selector Fold Soundness:**
If `p` is any P-selector for `L` (possibly non-transitive and non-symmetric) and at least one
element of `best :: rest` belongs to `L`, then `selectWinner p.sel best rest` belongs to `L`. -/
theorem selectWinner_sound {L : Word → Bool} (p : PSelector L) :
    ∀ (best : Word) (rest : List Word),
      (L best = true ∨ ∃ y ∈ rest, L y = true) → L (selectWinner p.sel best rest) = true
  | best, [], hor => by
    rcases hor with hb | ⟨_, h, _⟩
    · exact hb
    · cases h
  | best, y :: ys, hor => by
    unfold selectWinner
    apply selectWinner_sound p (p.sel best y) ys
    rcases hor with hb | ⟨z, hz, hLz⟩
    · exact Or.inl (p.sound best y (Or.inl hb))
    · rcases List.mem_cons.mp hz with rfl | hzys
      · exact Or.inl (p.sound best z (Or.inr hLz))
      · exact Or.inr ⟨z, hzys, hLz⟩

/-- Executable single-survivor pruning loop for a disjunctive self-reduction using selector `sel`.
Returns `(decision, stepsUsed, selectorCallsUsed)` while keeping at most one survivor per level. -/
def disjSelfRedPruneLoop (base : Word → Bool) (children : Word → List Word)
    (sel : Word → Word → Word) : ℕ → Word → Bool × ℕ × ℕ
  | 0, cur => (base cur, 0, 0)
  | d + 1, cur =>
    match children cur with
    | [] => (base cur, 0, 0)
    | c :: cs =>
      let next := selectWinner sel c cs
      let res := disjSelfRedPruneLoop base children sel d next
      (res.1, res.2.1 + 1, res.2.2 + cs.length)

/-- Explicit surviving-word trace of `disjSelfRedPruneLoop` from `cur` to its terminal leaf. -/
def disjSelfRedTrace (children : Word → List Word) (sel : Word → Word → Word) :
    ℕ → Word → List Word
  | 0, cur => [cur]
  | d + 1, cur =>
    match children cur with
    | [] => [cur]
    | c :: cs => cur :: disjSelfRedTrace children sel d (selectWinner sel c cs)

/-- Top-level polynomial-depth pruning algorithm for a disjunctive self-reduction witness `w`. -/
def disjSelfRedPrune {L : Word → Bool} (w : DisjSelfRedWitness L) (sel : Word → Word → Word)
    (x : Word) : Bool × ℕ × ℕ :=
  disjSelfRedPruneLoop w.base w.children sel (w.ord.depthBound.eval x.length) x

/-- Pure Boolean decision function extracted from `disjSelfRedPrune`. -/
def disjSelfRedDecide {L : Word → Bool} (w : DisjSelfRedWitness L) (sel : Word → Word → Word)
    (x : Word) : Bool :=
  (disjSelfRedPrune w sel x).1

/-- Core correctness and step-count invariant of `disjSelfRedPruneLoop`:
whenever `w.ord.rank cur ≤ d`, the loop returns `(L cur, steps, calls)` with
`steps ≤ w.ord.rank cur`. -/
theorem disjSelfRedPruneLoop_correct {L : Word → Bool} (w : DisjSelfRedWitness L)
    (p : PSelector L) :
    ∀ (d : ℕ) (cur : Word), w.ord.rank cur ≤ d →
      let res := disjSelfRedPruneLoop w.base w.children p.sel d cur
      res.1 = L cur ∧ res.2.1 ≤ w.ord.rank cur
  | 0, cur, hrank => by
    have hnil : w.children cur = [] := by
      cases hc : w.children cur with
      | nil => rfl
      | cons y ys =>
        have hlt := w.ord.rank_lt (w.children_lt cur y (by rw [hc]; exact List.mem_cons_self ..))
        omega
    simp only [disjSelfRedPruneLoop, Nat.zero_le, and_true]
    exact (w.base_correct cur hnil).symm
  | d + 1, cur, hrank => by
    unfold disjSelfRedPruneLoop
    cases hc : w.children cur with
    | nil =>
      simp only [Nat.zero_le, and_true]
      exact (w.base_correct cur hc).symm
    | cons c cs =>
      dsimp only
      set next := selectWinner p.sel c cs
      have hnextMem : next ∈ w.children cur := by
        rw [hc]; exact selectWinner_mem p.choice c cs
      have hlt : w.ord.rank next < w.ord.rank cur := w.ord.rank_lt (w.children_lt cur next hnextMem)
      have hih := disjSelfRedPruneLoop_correct w p d next (by omega)
      have hLeq : L next = L cur := by
        have hne : w.children cur ≠ [] := by rw [hc]; exact List.cons_ne_nil c cs
        apply Bool.eq_iff_iff.mpr
        rw [w.disj_correct cur hne]
        constructor
        · intro hLn; exact ⟨next, hnextMem, hLn⟩
        · rintro ⟨y, hy, hLy⟩
          rw [hc] at hy
          rcases List.mem_cons.mp hy with hyc | hycs
          · subst hyc; exact selectWinner_sound p y cs (Or.inl hLy)
          · exact selectWinner_sound p c cs (Or.inr ⟨y, hycs, hLy⟩)
      exact ⟨hih.1.trans hLeq, by omega⟩

/-- Selector-call count upper bound on length-nonincreasing disjunctive self-reductions:
every recursive step makes fewer than `w.fanoutBound.eval cur.length` selector calls, giving
at most `steps * w.fanoutBound.eval cur.length` total selector calls. -/
theorem disjSelfRedPruneLoop_calls_le {L : Word → Bool} (w : DisjSelfRedWitness L)
    {sel : Word → Word → Word} (hch : ∀ u v, sel u v = u ∨ sel u v = v)
    (hlen : ∀ x y, y ∈ w.children x → y.length ≤ x.length) :
    ∀ (d : ℕ) (cur : Word),
      let res := disjSelfRedPruneLoop w.base w.children sel d cur
      res.2.2 ≤ res.2.1 * w.fanoutBound.eval cur.length
  | 0, _ => by simp [disjSelfRedPruneLoop]
  | d + 1, cur => by
    unfold disjSelfRedPruneLoop
    cases hc : w.children cur with
    | nil => simp
    | cons c cs =>
      dsimp only
      set next := selectWinner sel c cs
      have hnextMem : next ∈ w.children cur := by
        rw [hc]; exact selectWinner_mem hch c cs
      have hnextLen : next.length ≤ cur.length := hlen cur next hnextMem
      have hfan : cs.length ≤ w.fanoutBound.eval cur.length := by
        have h1 := w.children_length_le cur
        rw [hc, List.length_cons] at h1
        omega
      have hmono : w.fanoutBound.eval next.length ≤ w.fanoutBound.eval cur.length :=
        w.fanoutBound.eval_mono hnextLen
      have hih := disjSelfRedPruneLoop_calls_le w hch hlen d next
      set res := disjSelfRedPruneLoop w.base w.children sel d next
      have hmul : res.2.1 * w.fanoutBound.eval next.length ≤
          res.2.1 * w.fanoutBound.eval cur.length :=
        Nat.mul_le_mul_left res.2.1 hmono
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Flagship Theorem 2a (Ko 1983 Disjunctive Self-Reducible + P-Selective ⇒ Polynomial Pruning):**
For EVERY disjunctively self-reducible language `L` and EVERY P-selector `p` for `L` (even
non-transitive and non-symmetric), `disjSelfRedPrune w p.sel x` computes `L x` exactly in at most
`w.ord.depthBound.eval x.length` tree-descent steps (maintaining 1 survivor per level). Moreover,
whenever children do not increase bit length, the total number of selector queries is at most
`w.ord.depthBound.eval x.length * w.fanoutBound.eval x.length`. -/
theorem ko83_disjSelfRed_pSel_in_P {L : Word → Bool} (w : DisjSelfRedWitness L) (p : PSelector L)
    (x : Word) :
    (disjSelfRedPrune w p.sel x).1 = L x ∧
    (disjSelfRedPrune w p.sel x).2.1 ≤ w.ord.depthBound.eval x.length ∧
    ((∀ u v, v ∈ w.children u → v.length ≤ u.length) →
      (disjSelfRedPrune w p.sel x).2.2 ≤
        w.ord.depthBound.eval x.length * w.fanoutBound.eval x.length) := by
  have hc := disjSelfRedPruneLoop_correct w p (w.ord.depthBound.eval x.length) x (w.ord.rank_le x)
  have hsteps : (disjSelfRedPrune w p.sel x).2.1 ≤ w.ord.depthBound.eval x.length :=
    Nat.le_trans hc.2 (w.ord.rank_le x)
  refine ⟨hc.1, hsteps, fun hlen => ?_⟩
  have hcalls := disjSelfRedPruneLoop_calls_le w p.choice hlen (w.ord.depthBound.eval x.length) x
  exact Nat.le_trans hcalls (Nat.mul_le_mul_right _ hsteps)

/-- **Dual Corollary — Conjunctive Self-Reducible + P-Selective ⇒ Polynomial Pruning:**
By complement duality (`ConjSelfRedWitness.toDisjCompl` and `PSelector.dual`), every conjunctively
self-reducible P-selective language is also decided in polynomial steps and selector queries. -/
theorem ko83_conjSelfRed_pSel_in_P {L : Word → Bool} (w : ConjSelfRedWitness L) (p : PSelector L)
    (x : Word) :
    (!(disjSelfRedPrune w.toDisjCompl p.dual.sel x).1) = L x ∧
    (disjSelfRedPrune w.toDisjCompl p.dual.sel x).2.1 ≤ w.ord.depthBound.eval x.length ∧
    ((∀ u v, v ∈ w.children u → v.length ≤ u.length) →
      (disjSelfRedPrune w.toDisjCompl p.dual.sel x).2.2 ≤
        w.ord.depthBound.eval x.length * w.fanoutBound.eval x.length) := by
  have h := ko83_disjSelfRed_pSel_in_P w.toDisjCompl p.dual x
  refine ⟨by rw [h.1, Bool.not_not], h.2.1, fun hlen => h.2.2 hlen⟩

/-- **Direct `SAT` Instantiation:** Any P-selector `p` for `satWord` yields an exact `|x|`-step,
`≤ 2 * |x|`-query decider for `satWord`. -/
theorem ko83_sat_pSel_linear_pruning (p : PSelector satWord) (x : Word) :
    (disjSelfRedPrune satDisjSelfRed p.sel x).1 = satWord x ∧
    (disjSelfRedPrune satDisjSelfRed p.sel x).2.1 ≤ x.length ∧
    (disjSelfRedPrune satDisjSelfRed p.sel x).2.2 ≤ 2 * x.length := by
  have h := ko83_disjSelfRed_pSel_in_P satDisjSelfRed p x
  have hsteps : (disjSelfRedPrune satDisjSelfRed p.sel x).2.1 ≤ x.length := by
    simpa [satDisjSelfRed, lengthOrder, PolyBound.eval] using h.2.1
  have htight : ∀ (d : ℕ) (cur : Word),
      (disjSelfRedPruneLoop satBase satChildren p.sel d cur).2.2 ≤
        (disjSelfRedPruneLoop satBase satChildren p.sel d cur).2.1 := by
    intro d
    induction d with
    | zero => intro cur; simp [disjSelfRedPruneLoop]
    | succ d ih =>
      intro cur
      unfold disjSelfRedPruneLoop
      cases hc : satChildren cur with
      | nil => simp
      | cons c cs =>
        dsimp only
        have hcs : cs.length ≤ 1 := by
          unfold satChildren at hc
          rcases hd : decodeFormula cur with _ | ⟨_ | _, _⟩ <;> simp [hd] at hc
          rcases hc with ⟨_, rfl⟩
          simp
        have hrec := ih (selectWinner p.sel c cs)
        omega
  have hcalls : (disjSelfRedPrune satDisjSelfRed p.sel x).2.2 ≤ 2 * x.length := by
    have hle : (disjSelfRedPrune satDisjSelfRed p.sel x).2.2 ≤
        (disjSelfRedPrune satDisjSelfRed p.sel x).2.1 :=
      htight (satDisjSelfRed.ord.depthBound.eval x.length) x
    omega
  exact ⟨h.1, hsteps, hcalls⟩

/-! ## Section 2: Flagship Theorem 2b — Turing Self-Reducible + `P/poly` ⇒ `Σ₂^P ∩ Π₂^P` Advice -/

/-- Evaluates a finite table of per-length advice strings `advs : List (List Bool)` via a uniform
advice evaluator `evalAdv`. -/
def evalAdviceTable (evalAdv : ℕ → List Bool → Word → Bool) (advs : List (List Bool))
    (x : Word) : Bool :=
  evalAdv x.length (advs.getD x.length []) x

/-- Local downward self-check predicate for an advice table `advs` at word `x` under a Turing
self-reduction witness `w`. -/
def selfRedAdviceCheck {L : Word → Bool} (w : TuringSelfRedWitness L)
    (evalAdv : ℕ → List Bool → Word → Bool) (advs : List (List Bool)) (x : Word) : Bool :=
  decide ((w.tree x).eval (evalAdviceTable evalAdv advs) = evalAdviceTable evalAdv advs x)

/-- **Downward Self-Checking Equivalence (`selfRedAdviceCheck_iff_correct`):**
For any length-nonincreasing Turing self-reduction witness `w` and any length horizon `N`,
an advice table `advs` passes `selfRedAdviceCheck` on every word `y` of length `≤ N` if and only
if `evalAdviceTable evalAdv advs` computes `L` exactly on every word `y` of length `≤ N`. -/
theorem selfRedAdviceCheck_iff_correct {L : Word → Bool} (w : TuringSelfRedWitness L)
    (hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length)
    (evalAdv : ℕ → List Bool → Word → Bool) (advs : List (List Bool)) (N : ℕ) :
    (∀ y : Word, y.length ≤ N → selfRedAdviceCheck w evalAdv advs y = true) ↔
      (∀ y : Word, y.length ≤ N → evalAdviceTable evalAdv advs y = L y) := by
  simp only [selfRedAdviceCheck, decide_eq_true_eq]
  exact turingSelfRed_localCheck_le_iff_correct w hlen N (evalAdviceTable evalAdv advs)

/-- Builds the length-`(n + 1)` prefix advice table `[adv.advice 0, ..., adv.advice n]` from a
`PolyAdviceWitness L`. -/
def adviceTablePrefix {L : Word → Bool} (adv : PolyAdviceWitness L) (n : ℕ) : List (List Bool) :=
  (List.range (n + 1)).map adv.advice

/-- `adviceTablePrefix adv n` has length `n + 1`. -/
theorem adviceTablePrefix_length {L : Word → Bool} (adv : PolyAdviceWitness L) (n : ℕ) :
    (adviceTablePrefix adv n).length = n + 1 := by
  simp [adviceTablePrefix]

/-- For every `m ≤ n`, `adviceTablePrefix adv n` retrieves `adv.advice m`. -/
theorem adviceTablePrefix_getD {L : Word → Bool} (adv : PolyAdviceWitness L) {n m : ℕ}
    (hm : m ≤ n) :
    (adviceTablePrefix adv n).getD m [] = adv.advice m := by
  unfold adviceTablePrefix
  have hlt : m < n + 1 := Nat.lt_succ_of_le hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
  rfl

/-- Every entry `m < n + 1` in `adviceTablePrefix adv n` has length `≤ adv.adviceBound.eval m`. -/
theorem adviceTablePrefix_entry_length {L : Word → Bool} (adv : PolyAdviceWitness L) (n : ℕ)
    (m : ℕ) (hm : m < (adviceTablePrefix adv n).length) :
    ((adviceTablePrefix adv n).get ⟨m, hm⟩).length ≤ adv.adviceBound.eval m := by
  have hm' : m < n + 1 := by simpa [adviceTablePrefix] using hm
  have hget : (adviceTablePrefix adv n).get ⟨m, hm⟩ = adv.advice m := by
    simp [adviceTablePrefix]
  rw [hget]
  exact adv.advice_length_le m

/-- Total bit-length across all `n + 1` advice strings in any bounded advice table is at most
`(n + 1) * bound.eval n`. -/
theorem adviceTable_total_bits_le (bound : PolyBound) (n : ℕ) (advs : List (List Bool))
    (hlen : advs.length = n + 1)
    (hbound : ∀ m (hm : m < advs.length), (advs.get ⟨m, hm⟩).length ≤ bound.eval m) :
    (advs.map List.length).sum ≤ (n + 1) * bound.eval n := by
  have haux : ∀ (l : List (List Bool)), (∀ a ∈ l, a.length ≤ bound.eval n) →
      (l.map List.length).sum ≤ l.length * bound.eval n := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a as ih =>
      intro ha
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h0 := ha a (List.mem_cons_self ..)
      have hrest := ih (fun b hb => ha b (List.mem_cons_of_mem a hb))
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have hall : ∀ a ∈ advs, a.length ≤ bound.eval n := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp ha
    exact Nat.le_trans (hbound m hm) (bound.eval_mono (by omega))
  simpa [hlen] using haux advs hall

/-- **Flagship Theorem 2b (`Σ₂^P` Advice Verification — Ko 1983 Generalization of Karp–Lipton):**
For EVERY length-nonincreasing Turing self-reducible language `L` with polynomial-size advice
`adv : PolyAdviceWitness L`, membership `L x = true` on any input `x` of length `n` is equivalent
to the concrete `Σ₂^P` formula `∃ advs (total bits ≤ (n + 1) * adviceBound(n)), ∀ y (|y| ≤ n),
selfRedAdviceCheck w adv.evalAdv advs y = true ∧ evalAdviceTable adv.evalAdv advs x = true`. -/
theorem ko83_turingSelfRed_in_Ppoly_sigma2 {L : Word → Bool} (w : TuringSelfRedWitness L)
    (hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length)
    (adv : PolyAdviceWitness L) (x : Word) :
    L x = true ↔
      ∃ advs : List (List Bool),
        advs.length = x.length + 1 ∧
        (∀ m (hm : m < advs.length), (advs.get ⟨m, hm⟩).length ≤ adv.adviceBound.eval m) ∧
        (advs.map List.length).sum ≤ (x.length + 1) * adv.adviceBound.eval x.length ∧
        (∀ y : Word, y.length ≤ x.length → selfRedAdviceCheck w adv.evalAdv advs y = true) ∧
        evalAdviceTable adv.evalAdv advs x = true := by
  constructor
  · intro hLx
    refine ⟨adviceTablePrefix adv x.length, adviceTablePrefix_length adv x.length,
      adviceTablePrefix_entry_length adv x.length,
      adviceTable_total_bits_le adv.adviceBound x.length _ (adviceTablePrefix_length adv x.length)
        (adviceTablePrefix_entry_length adv x.length), ?_, ?_⟩
    · rw [selfRedAdviceCheck_iff_correct w hlen adv.evalAdv _ x.length]
      intro y hy
      unfold evalAdviceTable
      rw [adviceTablePrefix_getD adv hy]
      exact adv.correct y.length y rfl
    · unfold evalAdviceTable
      rw [adviceTablePrefix_getD adv (Nat.le_refl _), adv.correct x.length x rfl]
      exact hLx
  · rintro ⟨advs, _, _, _, hcheck, haccept⟩
    have hcorr := (selfRedAdviceCheck_iff_correct w hlen adv.evalAdv advs x.length).mp hcheck
    rw [← hcorr x (Nat.le_refl _)]
    exact haccept

/-- **Dual `Π₂^P` Advice Verification (`ko83_turingSelfRed_in_Ppoly_pi2`):**
Under the same hypotheses, `L x = true` is equivalently characterized by the concrete `Π₂^P`
formula quantifying universally over all locally self-consistent polynomial-size advice tables. -/
theorem ko83_turingSelfRed_in_Ppoly_pi2 {L : Word → Bool} (w : TuringSelfRedWitness L)
    (hlen : ∀ x q, q ∈ (w.tree x).queries → q.length ≤ x.length)
    (adv : PolyAdviceWitness L) (x : Word) :
    L x = true ↔
      ∀ advs : List (List Bool),
        advs.length = x.length + 1 →
        (∀ m (hm : m < advs.length), (advs.get ⟨m, hm⟩).length ≤ adv.adviceBound.eval m) →
        (∀ y : Word, y.length ≤ x.length → selfRedAdviceCheck w adv.evalAdv advs y = true) →
        evalAdviceTable adv.evalAdv advs x = true := by
  constructor
  · intro hLx advs _ _ hcheck
    have hcorr := (selfRedAdviceCheck_iff_correct w hlen adv.evalAdv advs x.length).mp hcheck
    rw [hcorr x (Nat.le_refl _)]
    exact hLx
  · intro hall
    have hcheck : ∀ y : Word, y.length ≤ x.length →
        selfRedAdviceCheck w adv.evalAdv (adviceTablePrefix adv x.length) y = true := by
      rw [selfRedAdviceCheck_iff_correct w hlen adv.evalAdv _ x.length]
      intro y hy
      unfold evalAdviceTable
      rw [adviceTablePrefix_getD adv hy]
      exact adv.correct y.length y rfl
    have hacc := hall (adviceTablePrefix adv x.length) (adviceTablePrefix_length adv x.length)
      (adviceTablePrefix_entry_length adv x.length) hcheck
    unfold evalAdviceTable at hacc
    rw [adviceTablePrefix_getD adv (Nat.le_refl _), adv.correct x.length x rfl] at hacc
    exact hacc

/-- **Instantiation 1 (`SAT ∈ P/poly ⇒ Σ₂^P ∩ Π₂^P` Advice Verification):**
Direct specialization of `ko83_turingSelfRed_in_Ppoly_sigma2` and `ko83_turingSelfRed_in_Ppoly_pi2`
to `satDisjSelfRed.toTuring`. -/
theorem ko83_sat_in_Ppoly_sigma2 (adv : PolyAdviceWitness satWord) (x : Word) :
    (satWord x = true ↔
      ∃ advs : List (List Bool),
        advs.length = x.length + 1 ∧
        (∀ m (hm : m < advs.length), (advs.get ⟨m, hm⟩).length ≤ adv.adviceBound.eval m) ∧
        (advs.map List.length).sum ≤ (x.length + 1) * adv.adviceBound.eval x.length ∧
        (∀ y : Word, y.length ≤ x.length →
          selfRedAdviceCheck satDisjSelfRed.toTuring adv.evalAdv advs y = true) ∧
        evalAdviceTable adv.evalAdv advs x = true) ∧
    (satWord x = true ↔
      ∀ advs : List (List Bool),
        advs.length = x.length + 1 →
        (∀ m (hm : m < advs.length), (advs.get ⟨m, hm⟩).length ≤ adv.adviceBound.eval m) →
        (∀ y : Word, y.length ≤ x.length →
          selfRedAdviceCheck satDisjSelfRed.toTuring adv.evalAdv advs y = true) →
        evalAdviceTable adv.evalAdv advs x = true) := by
  have hlen : ∀ u q, q ∈ (satDisjSelfRed.toTuring.tree u).queries → q.length ≤ u.length :=
    fun u q hq => Nat.le_of_lt (satDisjSelfRed.toTuring.queries_lt u q hq)
  exact ⟨ko83_turingSelfRed_in_Ppoly_sigma2 satDisjSelfRed.toTuring hlen adv x,
    ko83_turingSelfRed_in_Ppoly_pi2 satDisjSelfRed.toTuring hlen adv x⟩

/-- **Instantiation 2 (`TQBF ∈ P/poly ⇒ Σ₂^P ∩ Π₂^P` Advice Verification):**
Generalizes Karp–Lipton to `PSPACE`-complete `PNP.SelfReduciblePSPACE.qbfWord`. -/
theorem ko83_qbf_in_Ppoly_sigma2 (adv : PolyAdviceWitness qbfWord) (x : Word) :
    (qbfWord x = true ↔
      ∃ advs : List (List Bool),
        advs.length = x.length + 1 ∧
        (∀ m (hm : m < advs.length), (advs.get ⟨m, hm⟩).length ≤ adv.adviceBound.eval m) ∧
        (advs.map List.length).sum ≤ (x.length + 1) * adv.adviceBound.eval x.length ∧
        (∀ y : Word, y.length ≤ x.length →
          selfRedAdviceCheck qbfTuringSelfRed adv.evalAdv advs y = true) ∧
        evalAdviceTable adv.evalAdv advs x = true) ∧
    (qbfWord x = true ↔
      ∀ advs : List (List Bool),
        advs.length = x.length + 1 →
        (∀ m (hm : m < advs.length), (advs.get ⟨m, hm⟩).length ≤ adv.adviceBound.eval m) →
        (∀ y : Word, y.length ≤ x.length →
          selfRedAdviceCheck qbfTuringSelfRed adv.evalAdv advs y = true) →
        evalAdviceTable adv.evalAdv advs x = true) := by
  have hlen : ∀ u q, q ∈ (qbfTuringSelfRed.tree u).queries → q.length ≤ u.length :=
    fun u q hq => Nat.le_of_lt (qbfTuringSelfRed.queries_lt u q hq)
  exact ⟨ko83_turingSelfRed_in_Ppoly_sigma2 qbfTuringSelfRed hlen adv x,
    ko83_turingSelfRed_in_Ppoly_pi2 qbfTuringSelfRed hlen adv x⟩

/-! ## Section 3: Flagship Theorem 2c — Condorcet Non-Transitive Sharpness & Weak P-Selectivity -/

/-- The four 2-bit strings used in the Condorcet 3-cycle counterexample. -/
def cw0 : Word := [false, false]

/-- Second vertex of the Condorcet 3-cycle in `{0,1}^2`. -/
def cw1 : Word := [false, true]

/-- Third vertex of the Condorcet 3-cycle in `{0,1}^2`. -/
def cw2 : Word := [true, false]

/-- Non-member 2-bit word `[true, true]` outside the Condorcet 3-cycle set. -/
def cw3 : Word := [true, true]

/-- Concrete 3-element language `{00, 01, 10} ⊆ {0,1}^2` hosting the Condorcet 3-cycle selector. -/
def condorcetLang (w : Word) : Bool :=
  decide (w = cw0 ∨ w = cw1 ∨ w = cw2)

/-- Explicit symmetric non-transitive P-selector on `condorcetLang`:
- on `{cw0, cw1, cw2}` forms a rock-paper-scissors 3-cycle:
  `cw0` certifies `cw1` (`sel cw1 cw0 = cw1`),
  `cw1` certifies `cw2` (`sel cw2 cw1 = cw2`),
  `cw2` certifies `cw0` (`sel cw0 cw2 = cw0`);
- whenever one argument is in `condorcetLang` and the other is not, selects the member;
- on pairs outside `condorcetLang`, breaks ties symmetrically by `wordLt`. -/
def condorcetSel (x y : Word) : Word :=
  if x = cw0 ∧ y = cw1 then cw1
  else if x = cw1 ∧ y = cw0 then cw1
  else if x = cw1 ∧ y = cw2 then cw2
  else if x = cw2 ∧ y = cw1 then cw2
  else if x = cw2 ∧ y = cw0 then cw0
  else if x = cw0 ∧ y = cw2 then cw0
  else if condorcetLang x then x
  else if condorcetLang y then y
  else if wordLt x y then x else y

/-- `condorcetSel` is symmetric on all binary words. -/
theorem condorcetSel_comm (x y : Word) : condorcetSel x y = condorcetSel y x := by
  unfold condorcetSel
  by_cases hxy : x = y
  · subst hxy; rfl
  · by_cases h01 : x = cw0 ∧ y = cw1
    · rcases h01 with ⟨rfl, rfl⟩; decide
    · by_cases h10 : x = cw1 ∧ y = cw0
      · rcases h10 with ⟨rfl, rfl⟩; decide
      · by_cases h12 : x = cw1 ∧ y = cw2
        · rcases h12 with ⟨rfl, rfl⟩; decide
        · by_cases h21 : x = cw2 ∧ y = cw1
          · rcases h21 with ⟨rfl, rfl⟩; decide
          · by_cases h20 : x = cw2 ∧ y = cw0
            · rcases h20 with ⟨rfl, rfl⟩; decide
            · by_cases h02 : x = cw0 ∧ y = cw2
              · rcases h02 with ⟨rfl, rfl⟩; decide
              · have h01' : ¬ (y = cw0 ∧ x = cw1) := fun h => h10 ⟨h.2, h.1⟩
                have h10' : ¬ (y = cw1 ∧ x = cw0) := fun h => h01 ⟨h.2, h.1⟩
                have h12' : ¬ (y = cw1 ∧ x = cw2) := fun h => h21 ⟨h.2, h.1⟩
                have h21' : ¬ (y = cw2 ∧ x = cw1) := fun h => h12 ⟨h.2, h.1⟩
                have h20' : ¬ (y = cw2 ∧ x = cw0) := fun h => h02 ⟨h.2, h.1⟩
                have h02' : ¬ (y = cw0 ∧ x = cw2) := fun h => h20 ⟨h.2, h.1⟩
                simp only [h01, h10, h12, h21, h20, h02, h01', h10', h12', h21', h20', h02',
                  ↓reduceIte]
                cases hx : condorcetLang x <;> cases hy : condorcetLang y
                · rcases wordLt_total hxy with hlt | hgt
                  · simp [hlt, wordLt_asym hlt]
                  · simp [hgt, wordLt_asym hgt]
                · simp
                · simp
                · exfalso
                  simp only [condorcetLang, decide_eq_true_eq] at hx hy
                  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
                    first | exact hxy rfl | exact h01 ⟨rfl, rfl⟩ | exact h10 ⟨rfl, rfl⟩
                          | exact h12 ⟨rfl, rfl⟩ | exact h21 ⟨rfl, rfl⟩
                          | exact h20 ⟨rfl, rfl⟩ | exact h02 ⟨rfl, rfl⟩

/-- `condorcetSel` is a genuine P-selector for `condorcetLang`. -/
def condorcetPSelector : PSelector condorcetLang where
  sel := condorcetSel
  choice x y := by
    unfold condorcetSel
    split
    · next h => exact Or.inr h.2.symm
    · split
      · next h => exact Or.inl h.1.symm
      · split
        · next h => exact Or.inr h.2.symm
        · split
          · next h => exact Or.inl h.1.symm
          · split
            · next h => exact Or.inr h.2.symm
            · split
              · next h => exact Or.inl h.1.symm
              · split
                · exact Or.inl rfl
                · split
                  · exact Or.inr rfl
                  · split
                    · exact Or.inl rfl
                    · exact Or.inr rfl
  sound x y hor := by
    unfold condorcetSel
    split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · split
            · decide
            · split
              · decide
              · split
                · next h => exact h
                · split
                  · next h => exact h
                  · next _ _ _ _ _ _ hnx hny =>
                    rcases hor with hx | hy
                    · exact False.elim (hnx hx)
                    · exact False.elim (hny hy)

/-- **Single-Dominator Impossibility on the Condorcet 3-Cycle (`condorcet_no_single_dominator`):**
For EVERY single witness `d ∈ condorcetLang`, the 1-element advice list `[d]` fails to certify at
least one member `x ∈ {cw0, cw1, cw2}` under `condorcetSel`. -/
theorem condorcet_no_single_dominator (d : Word) (hd : condorcetLang d = true) :
    ∃ x ∈ [cw0, cw1, cw2], evalDomAdvice condorcetSel [d] x = false := by
  simp only [condorcetLang, decide_eq_true_eq] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨cw2, by decide, by decide⟩
  · exact ⟨cw0, by decide, by decide⟩
  · exact ⟨cw1, by decide, by decide⟩

/-- **Condorcet Non-Transitive Sharpness (`condorcet_nontransitive_sharpness`):**
Unites the 3-cycle non-transitivity of `condorcetSel`, impossibility of a 1-element dominating
set, exact correctness of the 2-element dominating set `[cw0, cw1]` on all of `{0,1}^2`, and
kernel-checked extraction of a 2-element dominating set by `extractDom`. -/
theorem condorcet_nontransitive_sharpness :
    (condorcetSel cw1 cw0 = cw1 ∧ condorcetSel cw2 cw1 = cw2 ∧ condorcetSel cw0 cw2 = cw0) ∧
    (∀ d : Word, condorcetLang d = true →
      ∃ x ∈ [cw0, cw1, cw2], evalDomAdvice condorcetSel [d] x = false) ∧
    (∀ x ∈ allWords 2, evalDomAdvice condorcetSel [cw0, cw1] x = condorcetLang x) ∧
    ((extractDom condorcetPSelector.toTournament.edge [cw0, cw1, cw2]).length = 2 ∧
     ∀ x ∈ allWords 2,
       evalDomAdvice condorcetSel
         (extractDom condorcetPSelector.toTournament.edge [cw0, cw1, cw2]) x =
           condorcetLang x) := by
  refine ⟨by decide, condorcet_no_single_dominator, by decide, ?_⟩
  decide

/-- Concrete 2-word sparse language `{[false, false], [true, true]}` separating non-total weak
selectors from total pairwise selectors. -/
def twoWordSparseLang (w : Word) : Bool :=
  decide (w = cw0 ∨ w = cw3)

/-- Concrete identity-relation `WeakPSelector` for `twoWordSparseLang` whose certification
relation `cert x y := decide (x = y)` is strictly non-total on distinct members `cw0 ≠ cw3`. -/
def twoWordWeakSelector : WeakPSelector twoWordSparseLang where
  cert x y := decide (x = y)
  domBound := ⟨0, 2⟩
  sound x y hAy hxy := by
    simp only [decide_eq_true_eq] at hxy
    rwa [hxy]
  exists_cover n := by
    cases n with
    | zero =>
      refine ⟨[], by simp [PolyBound.eval], (fun _ h => by cases h), fun x hxlen => ?_⟩
      have hx : x = [] := List.eq_nil_of_length_eq_zero hxlen
      subst hx; decide
    | succ m =>
      cases m with
      | zero =>
        refine ⟨[], by simp [PolyBound.eval], (fun _ h => by cases h), fun x hxlen => ?_⟩
        cases x with
        | nil => simp at hxlen
        | cons b rest =>
          cases rest with
          | nil => cases b <;> decide
          | cons _ _ => simp at hxlen
      | succ k =>
        cases k with
        | zero =>
          have h2 : ∀ x ∈ allWords 2,
              twoWordSparseLang x = true ↔
                x ∈ [cw0, cw3] ∨ ∃ d ∈ [cw0, cw3], decide (x = d) = true := by decide
          refine ⟨[cw0, cw3], by simp [PolyBound.eval], by decide, fun x hxlen => ?_⟩
          exact h2 x ((mem_allWords_iff 2 x).mpr hxlen)
        | succ j =>
          refine ⟨[], by simp [PolyBound.eval], (fun _ h => by cases h), fun x hxlen => ?_⟩
          have hne0 : x ≠ cw0 := fun h => by subst h; simp [cw0] at hxlen
          have hne3 : x ≠ cw3 := fun h => by subst h; simp [cw3] at hxlen
          simp [twoWordSparseLang, hne0, hne3]

/-- **Strict Incomparability Witness (`weakSelector_incomparable_witness`):**
`twoWordWeakSelector` is a valid `WeakPSelector` for `twoWordSparseLang`, yet its certification
relation leaves the two distinct members `cw0` and `cw3` mutually incomparable (`cert cw0 cw3 = false`
and `cert cw3 cw0 = false`), unlike every total P-selector's induced tournament. -/
theorem weakSelector_incomparable_witness :
    twoWordSparseLang cw0 = true ∧
    twoWordSparseLang cw3 = true ∧
    cw0 ≠ cw3 ∧
    twoWordWeakSelector.cert cw0 cw3 = false ∧
    twoWordWeakSelector.cert cw3 cw0 = false := by
  decide

/-- **Weak P-Selectivity Hierarchy Summary (`weakPSelective_hierarchy_summary`):**
Unites the inclusion `IsPSelective ⊆ IsWeakPSelective ⊆ InConcretePPoly`, downward-closed
total-preorder 1-element advice, Condorcet 2-element necessity, and the non-total weak-selector
witness. -/
theorem weakPSelective_hierarchy_summary :
    (∀ A : Word → Bool, IsPSelective A → IsWeakPSelective A) ∧
    (∀ A : Word → Bool, IsWeakPSelective A → InConcretePPoly A) ∧
    (∀ (A : Word → Bool) (pre : TotalPreorder), IsDownwardClosed A pre → IsPSelective A) ∧
    (∀ A : Word → Bool, IsSparse A → IsWeakPSelective A) ∧
    (IsPSelective condorcetLang ∧
      (∀ d : Word, condorcetLang d = true →
        ∃ x ∈ [cw0, cw1, cw2], evalDomAdvice condorcetSel [d] x = false)) ∧
    (IsWeakPSelective twoWordSparseLang ∧
      twoWordWeakSelector.cert cw0 cw3 = false ∧ twoWordWeakSelector.cert cw3 cw0 = false) :=
  ⟨fun _ => isPSelective_imp_isWeakPSelective,
   fun _ => weakPSelective_in_Ppoly,
   fun _ _ h => ⟨downwardClosed_toPSelector h⟩,
   fun _ => sparse_isWeakPSelective,
   ⟨⟨condorcetPSelector⟩, condorcet_no_single_dominator⟩,
   ⟨⟨twoWordWeakSelector⟩, rfl, rfl⟩⟩

/-! ## Section 4: Flagship Theorem 3 — Kernel-Checked `decide` Witnesses (`N = 7`, `N = 8`, 3-Var `SAT`) -/

/-- Paley quadratic-residue tournament `QR₇` on `Fin 7`: `i` beats `j` iff
`(j - i) mod 7 ∈ {1, 2, 4}` (the nonzero quadratic residues modulo `7`). -/
def paley7Edge (i j : Fin 7) : Bool :=
  let d := (j.val + 7 - i.val) % 7
  decide (d = 1 ∨ d = 2 ∨ d = 4)

/-- `paley7Edge` is a valid tournament on `Fin 7` (kernel-checked by `decide`). -/
def paley7Tournament : Tournament (Fin 7) where
  edge := paley7Edge
  irrefl := by decide
  complete_or := by decide
  asym := by decide

/-- Vertex enumeration `[0, 1, 2, 3, 4, 5, 6]` of `Fin 7`. -/
def fin7List : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

/-- 8-vertex tournament `tourney8Edge` on `Fin 8` extending `QR₇` by vertex `7` beating
`{0, 1, 2, 3}` and losing to `{4, 5, 6}`. -/
def tourney8Edge (i j : Fin 8) : Bool :=
  if h₁ : i.val < 7 then
    if h₂ : j.val < 7 then
      paley7Edge ⟨i.val, h₁⟩ ⟨j.val, h₂⟩
    else
      decide (4 ≤ i.val)
  else
    if j.val < 7 then decide (j.val < 4) else false

/-- `tourney8Edge` is a valid tournament on `Fin 8` (kernel-checked by `decide`). -/
def tourney8Tournament : Tournament (Fin 8) where
  edge := tourney8Edge
  irrefl := by decide
  complete_or := by decide
  asym := by decide

/-- Vertex enumeration `[0, 1, 2, 3, 4, 5, 6, 7]` of `Fin 8`. -/
def fin8List : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]

/-- **Kernel-Checked `N = 7` and `N = 8` Tournament Dominating-Set Extraction:**
- On `QR₇` (`N = 7`), `extractDom` extracts a 3-element dominating set matching
  `Nat.clog 2 (7 + 1) = 3`, and NO 2-element pair dominates `QR₇` (exact sharpness!).
- On `tourney8Edge` (`N = 8`), `extractDom` extracts a 3-element dominating set within
  `Nat.clog 2 (8 + 1) = 4`. -/
theorem ko83_tournament_n7_n8_decide :
    -- `N = 7` (`QR₇`): extracted size `= 3 = ⌈log₂(7 + 1)⌉`, dominates all 7, and no pair suffices!
    ((extractDom paley7Edge fin7List).length = 3 ∧
     Nat.clog 2 (7 + 1) = 3 ∧
     (∀ x : Fin 7,
       x ∈ extractDom paley7Edge fin7List ∨
       ∃ d ∈ extractDom paley7Edge fin7List, paley7Edge d x = true) ∧
     (∀ u v : Fin 7, ∃ x : Fin 7,
       x ≠ u ∧ x ≠ v ∧ paley7Edge u x = false ∧ paley7Edge v x = false)) ∧
    -- `N = 8`: extracted size `= 3 ≤ 4 = ⌈log₂(8 + 1)⌉`, dominates all 8 vertices!
    ((extractDom tourney8Edge fin8List).length = 3 ∧
     Nat.clog 2 (8 + 1) = 4 ∧
     (∀ x : Fin 8,
       x ∈ extractDom tourney8Edge fin8List ∨
       ∃ d ∈ extractDom tourney8Edge fin8List, tourney8Edge d x = true)) := by
  decide

/-- Concrete 3-variable satisfiable formula `x₀ ∧ ¬x₁ ∧ x₂` (uniquely satisfied by
`(true, false, true)`). -/
def sat3Formula : Formula 3 :=
  Formula.conj (Formula.var 0) (Formula.conj (Formula.neg (Formula.var 1)) (Formula.var 2))

/-- Concrete 3-variable unsatisfiable formula `x₀ ∧ ¬x₀ ∧ x₁ ∧ x₂`. -/
def unsat3Formula : Formula 3 :=
  Formula.conj (Formula.var 0)
    (Formula.conj (Formula.neg (Formula.var 0)) (Formula.conj (Formula.var 1) (Formula.var 2)))

/-- Concrete computable P-selector for `satWord` with an asymmetric non-trivial tie-breaker on
same-status pairs (used to trace `disjSelfRedPruneLoop` on 3-variable formulas). -/
def satTraceSel (x y : Word) : Word :=
  if satWord x then
    if satWord y then
      if (bitsToNatBE x + bitsToNatBE y) % 3 = 0 then x else y
    else x
  else if satWord y then y
  else if (bitsToNatBE x + bitsToNatBE y) % 3 = 0 then x else y

/-- `satTraceSel` is a valid `PSelector satWord`. -/
def satTracePSelector : PSelector satWord where
  sel := satTraceSel
  choice x y := by
    unfold satTraceSel
    split
    · split
      · split <;> simp
      · exact Or.inl rfl
    · split
      · exact Or.inr rfl
      · split <;> simp
  sound x y hor := by
    unfold satTraceSel
    split
    · next hx =>
      split
      · next hy =>
        split
        · exact hx
        · exact hy
      · exact hx
    · next hnx =>
      split
      · next hy => exact hy
      · next hny =>
        rcases hor with hx | hy
        · exact False.elim (hnx hx)
        · exact False.elim (hny hy)

/-- **Kernel-Checked 3-Variable `SAT` Selector-Pruning Trace (`sat3_pruning_trace_decide`):**
Verifies by `decide` that on the 3-variable formulas `sat3Formula` and `unsat3Formula`, Ko's
single-survivor pruning loop makes exactly 3 steps and 3 binary selector queries (instead of
evaluating all `2^3 = 8` truth assignments), tracks the exact surviving restriction path
`f₃ → f₃[x₀=1] → f₃[x₀=1,x₁=0] → f₃[x₀=1,x₁=0,x₂=1]`, and returns the exact `satWord` answers. -/
theorem sat3_pruning_trace_decide :
    satWord (encodeFormula sat3Formula) = true ∧
    satWord (encodeFormula unsat3Formula) = false ∧
    disjSelfRedPruneLoop satBase satChildren satTraceSel 3 (encodeFormula sat3Formula) =
      (true, 3, 3) ∧
    disjSelfRedPruneLoop satBase satChildren satTraceSel 3 (encodeFormula unsat3Formula) =
      (false, 3, 3) ∧
    disjSelfRedTrace satChildren satTraceSel 3 (encodeFormula sat3Formula) =
      [encodeFormula sat3Formula,
       encodeFormula (sat3Formula.restrict true),
       encodeFormula ((sat3Formula.restrict true).restrict false),
       encodeFormula (((sat3Formula.restrict true).restrict false).restrict true)] := by
  decide

/-- **Flagship Theorem 3 (Unified Sharpness & Kernel-Checked Witnesses):**
Packages Condorcet 3-cycle non-transitive sharpness, tight `N = 7` Paley and `N = 8` tournament
dominating-set extraction, and the concrete 3-variable `SAT` selector-pruning trace. -/
theorem ko83_sharpness_witnesses_decide :
    (∀ d : Word, condorcetLang d = true →
      ∃ x ∈ [cw0, cw1, cw2], evalDomAdvice condorcetSel [d] x = false) ∧
    (∀ x ∈ allWords 2, evalDomAdvice condorcetSel [cw0, cw1] x = condorcetLang x) ∧
    ((extractDom paley7Edge fin7List).length = 3 ∧
     ∀ u v : Fin 7, ∃ x : Fin 7,
       x ≠ u ∧ x ≠ v ∧ paley7Edge u x = false ∧ paley7Edge v x = false) ∧
    ((extractDom tourney8Edge fin8List).length = 3 ∧
     ∀ x : Fin 8,
       x ∈ extractDom tourney8Edge fin8List ∨
       ∃ d ∈ extractDom tourney8Edge fin8List, tourney8Edge d x = true) ∧
    (disjSelfRedPruneLoop satBase satChildren satTraceSel 3 (encodeFormula sat3Formula) =
      (true, 3, 3) ∧
     disjSelfRedPruneLoop satBase satChildren satTraceSel 3 (encodeFormula unsat3Formula) =
      (false, 3, 3)) :=
  ⟨condorcet_no_single_dominator,
   condorcet_nontransitive_sharpness.2.2.1,
   ⟨ko83_tournament_n7_n8_decide.1.1, ko83_tournament_n7_n8_decide.1.2.2.2⟩,
   ⟨ko83_tournament_n7_n8_decide.2.1, ko83_tournament_n7_n8_decide.2.2.2⟩,
   ⟨sat3_pruning_trace_decide.2.2.1, sat3_pruning_trace_decide.2.2.2.1⟩⟩

end PNP.Ko83SelfRedCollapseAndSharpnessTheorem
