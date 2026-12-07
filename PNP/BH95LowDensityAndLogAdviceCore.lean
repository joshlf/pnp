/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OgiwaraWatanabeLeftSetCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buhrman–Hermo (1995) Core: Low-Density Sparse Sets, Oracle Word Machines, and Logarithmic Advice

This module establishes the concrete complexity-theoretic and executable word-machine foundations
for Harry Buhrman and Montserrat Hermo, *"On the sparse set conjecture for sets with low density"*,
*12th Annual Symposium on Theoretical Aspects of Computer Science (STACS '95)*, LNCS **900**,
pp. 609–618, 1995 (`doi:10.1007/3-540-59042-0_109`):

1. **Concrete Clocked Word and Oracle Machines (`WordProg`, `OracleWordProg`, `InP`, `InNP`,
   `InDTIME`, `InPAdvice`, `InPLog`, `InPPoLog`):**
   - `WordProg` packages 1-closed programs in the pure functional `WordExpr` fragment
     (`IsCoreWordExpr`) with explicit bit-charged step budgets (`evalWordProg`), bridged
     bijectively to clocked `BinaryMachine` transducers (`polyWordFn_iff_bmPolyTimeFn`),
     `SATCertificate.InP`, and `UniversalMachineNKt.InBM_NP`.
   - `InPAdvice b L` formalizes deterministic polynomial-time machines taking per-length advice
     strings of length at most `b n`, specializing to `InPLog` (`P / O(log n)`) and `InPPoLog`
     (`P / O(log^k n)`).
   - `OracleWordProg` formalizes adaptive clocked polynomial-time oracle word machines whose
     components are clocked `WordProg`s with explicit polynomial query-count, state/query-length,
     and per-step fuel bounds.
2. **Polynomial-Time Reducibility Lattice (`PolyManyOneRed`, `PolyDisjRed`, `PolyConjRed`,
   `PolyTuringRed`):**
   - Defines `≤_m^p`, `≤_d^p`, `≤_c^p`, and adaptive `≤_T^p` directly over `WordProg` /
     `OracleWordProg`, proves the inclusion chain `≤_m^p ⊆ {≤_d^p, ≤_c^p} ⊆ ≤_T^p`,
     disjunctive/conjunctive complement duality, left-composition `≤_m^p ∘ ≤_T^p ⊆ ≤_T^p`,
     and downward closure of `InP` under `≤_T^p`.
3. **Low-Density Set Hierarchy and Super-Sparse Sets (`IsDensityBounded`, `IsFiniteSparse`,
   `IsSublogSparse`, `IsLogSparse`, `IsPolyLogSparse`, `IsPolySparse`, `IsSuperSparse`):**
   - Formalizes exact census bounds `|(wordsUpTo n).filter S| ≤ f n` across finite,
     sub-logarithmic (`O(log log n)`), logarithmic (`O(log n)`), polylogarithmic (`O(log^k n)`),
     and polynomial (`poly(n)`) sparsity tiers, plus doubly-exponential tally super-sparsity
     `S ⊆ {1^{2^{2^k}} | k ∈ ℕ}`.
4. **Census-to-Advice and Super-Sparse Compression Theorems:**
   - `bh95_low_density_turing_to_advice`: every `A ≤_T^p S` where `S` has census `≤ f(n)` and
     query-length bound `p(n)` lies in `P / (f(p(n)) * (p(n) + 1))` via exact fixed-width
     `(p(n) + 1)`-bit word packing with zero delimiter overhead.
   - `bh95_super_sparse_turing_to_log_advice`: every `A ≤_T^p S` to a super-sparse tally set
     `S ⊆ {1^{2^{2^k}}}` compresses `S ∩ {0,1}^{≤ p(n)}` into `Nat.log2 (Nat.log2 (p n + 2)) + 1`
     bits of advice, placing `A` inside `P / O(log n)` via iterated exact halving.
-/

set_option autoImplicit false

namespace PNP.BH95LowDensityAndLogAdviceCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord
    sndWord_pairWord isPairWord_pairWord fstWord_length_le sndWord_length_le encodeWordList
    WordExpr encodeExpr decodeExpr evalExpr evalExpr_mono evalExpr_ge_rem evalExpr_length_le
    evalExpr_rem_le evalExpr_closed1 IsClosed PolyWitness PolyTimeFn)
open PNP.HeytingFPBinaryBridge
  (IsCoreWordExpr CorePolyWitness CorePolyTimeFn BMPolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
    core_id core_const core_comp core_pair core_fst core_snd core_fst_of core_snd_of
    core_ite core_iteBool core_eq core_consBit core_consBit_of core_headBit core_tailW
    core_tailW_of core_isNil core_isNil_of core_append core_polyBudget core_loopBits_bounded
    core_unaryLenMul)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff wordsOfLen_nodup wordsUpTo mem_wordsUpTo_iff
    exists_not_mem_of_nodup_length_lt)
open PNP.PolyTimeTransducerBridge
  (inBM_P_iff_corePolyTimeFn_singleton inBM_P_iff_satInP inBM_P_implies_inBM_NP
    inBM_P_complement inBM_NP_cookLevin_reduction)
open PNP.OgiwaraWatanabeLeftSetCore
  (SparseWitness IsSparse IsTally sparseWitness_nodup_length_le sparseWitness_of_nodup_bound)
open PNP.ImpagliazzoFiveWorldsCore
  (dropUnary dropUnary_eq core_dropUnary takeUnary takeUnary_eq core_takeUnary
    unaryLe unaryLe_eq core_unaryLe revWord revWord_eq core_revWord
    core_unaryPolyPlusOne core_unaryId core_zeroRep core_log2)
open PNP.YapThirdLevelCollapseCore (core_headD_false core_isPairWord)

/-! ## Section 1: Concrete Clocked Word Machine (`WordProg`) and Core Classes -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Binary decision language `Word → Bool`. -/
abbrev Lang := Word → Bool

/-- Pointwise complement of a binary decision language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Double complement cancels pointwise. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- Concrete syntactic clocked word program: a 1-closed `WordExpr` in the pure functional
fragment (`IsCoreWordExpr`), compiling bijectively to clocked `BinaryMachine` transducers. -/
structure WordProg where
  -- Underlying pure functional `WordExpr` syntax tree.
  expr : WordExpr
  -- Single-input closedness certificate (`IsClosed 1`).
  closed : IsClosed 1 expr = true
  -- Membership in the pure functional `IsCoreWordExpr` fragment.
  core : IsCoreWordExpr expr = true
  deriving DecidableEq

/-- Execute a `WordProg` on input `x` with explicit bit-charged step budget `fuel`. -/
def evalWordProg (p : WordProg) (fuel : Nat) (x : Word) : Option Word :=
  (evalExpr fuel [x] p.expr).map Prod.fst

/-- Monotonicity of `evalWordProg` in the step budget. -/
theorem evalWordProg_mono {p : WordProg} {f₁ f₂ : Nat} {x out : Word}
    (hle : f₁ ≤ f₂) (h : evalWordProg p f₁ x = some out) :
    evalWordProg p f₂ x = some out := by
  unfold evalWordProg at h ⊢
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v, r⟩, hev, rfl⟩
  simp [evalExpr_mono hle hev]

/-- Output length of any halting `evalWordProg` execution is bounded by `fuel + x.length`. -/
theorem evalWordProg_length_le {p : WordProg} {fuel : Nat} {x out : Word}
    (h : evalWordProg p fuel x = some out) :
    out.length ≤ fuel + x.length := by
  unfold evalWordProg at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v, r⟩, hev, rfl⟩
  have hle := evalExpr_length_le hev
  dsimp only
  omega

/-- A function `f : Word → Word` is polynomial-time computable (`PolyWordFn f`) iff some
`WordProg` computes `f x` within an explicit polynomial bit-charged step bound
`c * (x.length + 1) ^ k`. -/
def PolyWordFn (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (c k : Nat),
    ∀ x : Word, evalWordProg p (c * (x.length + 1) ^ k) x = some (f x)

/-- Exact equivalence between `PolyWordFn` and `CorePolyTimeFn`. -/
theorem polyWordFn_iff_corePolyTimeFn (f : Word → Word) :
    PolyWordFn f ↔ CorePolyTimeFn f := by
  constructor
  · rintro ⟨p, c, k, h⟩
    refine ⟨⟨⟨p.expr, p.closed, c, k, fun x => ?_⟩, p.core⟩⟩
    have hx := h x
    unfold evalWordProg at hx
    rcases Option.map_eq_some_iff.mp hx with ⟨⟨v, r⟩, hev, hEq⟩
    exact ⟨r, hEq ▸ hev⟩
  · rintro ⟨w⟩
    refine ⟨⟨w.prog, w.closed, w.core⟩, w.coeff, w.deg, fun x => ?_⟩
    obtain ⟨r, hev⟩ := w.spec x
    simp [evalWordProg, hev]

/-- Exact equivalence between `PolyWordFn` and physical clocked `BinaryMachine` transducers. -/
theorem polyWordFn_iff_bmPolyTimeFn (f : Word → Word) :
    PolyWordFn f ↔ BMPolyTimeFn f :=
  (polyWordFn_iff_corePolyTimeFn f).trans (corePolyTimeFn_iff_bmPolyTimeFn f)

/-- Every `PolyWordFn` admits an explicit polynomial output-length bound. -/
theorem polyWordFn_length_bound {f : Word → Word} (hf : PolyWordFn f) :
    ∃ c k : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ k := by
  rcases hf with ⟨p, c, k, h⟩
  refine ⟨c + 1, max k 1, fun x => ?_⟩
  have hle := evalWordProg_length_le (h x)
  have h1 : 1 ≤ x.length + 1 := Nat.succ_pos _
  have hk1 : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
    Nat.pow_le_pow_right h1 (le_max_left k 1)
  have hx1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
    simpa [Nat.pow_one] using Nat.pow_le_pow_right h1 (le_max_right k 1)
  calc (f x).length ≤ c * (x.length + 1) ^ k + x.length := hle
    _ ≤ c * (x.length + 1) ^ max k 1 + (x.length + 1) ^ max k 1 := by
        have := Nat.mul_le_mul_left c hk1; omega
    _ = (c + 1) * (x.length + 1) ^ max k 1 := by ring

/-- Concrete deterministic polynomial time (`P`) over clocked `WordProg`s. -/
def InP (L : Lang) : Prop :=
  PolyWordFn (fun x => [L x])

/-- Concrete nondeterministic polynomial time (`NP`) over clocked `BinaryMachine`s. -/
def InNP (L : Lang) : Prop :=
  UniversalMachineNKt.InBM_NP L

/-- Concrete deterministic time class `DTIME(T)` over clocked `WordProg`s. -/
def InDTIME (T : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : WordProg, ∀ x : Word, evalWordProg p (T x.length) x = some [L x]

/-- Monotonicity of `InDTIME` in the time bound `T`. -/
theorem inDTIME_mono {T₁ T₂ : Nat → Nat} {L : Lang}
    (hle : ∀ n, T₁ n ≤ T₂ n) (h : InDTIME T₁ L) : InDTIME T₂ L := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, fun x => evalWordProg_mono (hle x.length) (hp x)⟩

/-- `InP` agrees identically with `SecondOrderBoundedArith.InBM_P`. -/
theorem inP_iff_inBM_P (L : Lang) :
    InP L ↔ SecondOrderBoundedArith.InBM_P L :=
  (polyWordFn_iff_corePolyTimeFn _).trans (inBM_P_iff_corePolyTimeFn_singleton L).symm

/-- `InP` agrees identically with `SATCertificate.InP`. -/
theorem inP_iff_satInP (L : Lang) :
    InP L ↔ SATCertificate.InP L :=
  (inP_iff_inBM_P L).trans (inBM_P_iff_satInP L)

/-- Every `InP` language lies in `InNP`. -/
theorem inP_subset_inNP {L : Lang} (h : InP L) : InNP L :=
  inBM_P_implies_inBM_NP ((inP_iff_inBM_P L).mp h)

/-- `InP` is closed under language complement. -/
theorem inP_compl {L : Lang} (h : InP L) : InP (complLang L) :=
  (inP_iff_inBM_P _).mpr (inBM_P_complement ((inP_iff_inBM_P L).mp h))

/-- Every `InP` language belongs to `InDTIME (fun n => c * (n + 1) ^ k)` for some `c, k`. -/
theorem inP_iff_exists_poly_inDTIME (L : Lang) :
    InP L ↔ ∃ c k : Nat, InDTIME (fun n => c * (n + 1) ^ k) L := by
  constructor
  · rintro ⟨p, c, k, hp⟩; exact ⟨c, k, p, hp⟩
  · rintro ⟨c, k, p, hp⟩; exact ⟨p, c, k, hp⟩

/-! ## Section 2: Advice Classes (`InPAdvice`, `InPLog`, `InPPoLog`) -/

/-- Concrete polynomial time with advice bound `b : Nat → Nat` (`P / b(n)`): there is a uniform
polynomial-time `WordProg` decoder `dec` and an advice family `adv : Nat → Word` with
`(adv n).length ≤ b n` such that `dec (pairWord x (adv x.length)) = [L x]` for all `x`. -/
def InPAdvice (b : Nat → Nat) (L : Lang) : Prop :=
  ∃ (dec : Word → Word) (adv : Nat → Word),
    PolyWordFn dec ∧
    (∀ n : Nat, (adv n).length ≤ b n) ∧
    (∀ x : Word, dec (pairWord x (adv x.length)) = [L x])

/-- Logarithmic advice class `P / O(log n)`. -/
def InPLog (L : Lang) : Prop :=
  ∃ c d : Nat, InPAdvice (fun n => c * Nat.log2 (n + 2) + d) L

/-- Polylogarithmic advice class `P / O(log^k n)`. -/
def InPPoLog (L : Lang) : Prop :=
  ∃ c k d : Nat, InPAdvice (fun n => c * (Nat.log2 (n + 2)) ^ k + d) L

/-- Monotonicity of `InPAdvice` in the advice length bound. -/
theorem inPAdvice_mono {b₁ b₂ : Nat → Nat} {L : Lang}
    (hle : ∀ n, b₁ n ≤ b₂ n) (h : InPAdvice b₁ L) : InPAdvice b₂ L := by
  rcases h with ⟨dec, adv, hdec, hlen, hspec⟩
  exact ⟨dec, adv, hdec, fun n => Nat.le_trans (hlen n) (hle n), hspec⟩

/-- Every `InP` language lies in `P / 0`. -/
theorem inP_implies_inPAdvice_zero {L : Lang} (h : InP L) :
    InPAdvice (fun _ => 0) L := by
  have hcore : CorePolyTimeFn (fun x => [L x]) := (polyWordFn_iff_corePolyTimeFn _).mp h
  refine ⟨fun u => [L (fstWord u)], fun _ => [],
    (polyWordFn_iff_corePolyTimeFn _).mpr (core_comp hcore core_fst),
    fun _ => Nat.le_refl 0, fun x => ?_⟩
  simp [fstWord_pairWord]

/-- Conversely, `P / 0` collapses to `InP`. -/
theorem inPAdvice_zero_implies_inP {L : Lang} (h : InPAdvice (fun _ => 0) L) : InP L := by
  rcases h with ⟨dec, adv, hdec, hlen, hspec⟩
  have hnil : ∀ n, adv n = [] := fun n => List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hlen n))
  have hdecC : CorePolyTimeFn dec := (polyWordFn_iff_corePolyTimeFn _).mp hdec
  refine (polyWordFn_iff_corePolyTimeFn _).mpr ?_
  exact (core_comp hdecC (core_pair core_id (core_const []))).of_eq fun x => by
    have := hspec x
    rw [hnil x.length] at this
    exact this

/-- Exact characterization `P / 0 = P`. -/
theorem inPAdvice_zero_iff_inP (L : Lang) : InPAdvice (fun _ => 0) L ↔ InP L :=
  ⟨inPAdvice_zero_implies_inP, inP_implies_inPAdvice_zero⟩

/-- `P / 0 ⊆ P / O(log n)`. -/
theorem inPAdvice_zero_subset_inPLog {L : Lang} (h : InPAdvice (fun _ => 0) L) : InPLog L :=
  ⟨0, 0, inPAdvice_mono (fun _ => Nat.zero_le _) h⟩

/-- `P ⊆ P / O(log n)`. -/
theorem inP_subset_inPLog {L : Lang} (h : InP L) : InPLog L :=
  inPAdvice_zero_subset_inPLog (inP_implies_inPAdvice_zero h)

/-- `P / O(log n) ⊆ P / O(log^k n)`. -/
theorem inPLog_subset_inPPoLog {L : Lang} (h : InPLog L) : InPPoLog L := by
  rcases h with ⟨c, d, hadv⟩
  exact ⟨c, 1, d, by simpa [Nat.pow_one] using hadv⟩

/-- `InPAdvice` is closed under complement. -/
theorem inPAdvice_compl {b : Nat → Nat} {L : Lang} (h : InPAdvice b L) :
    InPAdvice b (complLang L) := by
  rcases h with ⟨dec, adv, hdec, hlen, hspec⟩
  have hdecC : CorePolyTimeFn dec := (polyWordFn_iff_corePolyTimeFn _).mp hdec
  let dec' : Word → Word := fun u => [!(dec u == [true])]
  have hdec' : CorePolyTimeFn dec' :=
    (core_iteBool (core_eq hdecC (core_const [true])) (core_const [false]) (core_const [true])).of_eq
      fun u => by dsimp only [dec']; cases dec u == [true] <;> rfl
  refine ⟨dec', adv, (polyWordFn_iff_corePolyTimeFn _).mpr hdec', hlen, fun x => ?_⟩
  dsimp only [dec', complLang]
  rw [hspec x]
  cases L x <;> rfl

/-! ## Section 3: Helper `CorePolyTimeFn` Boolean and List Combinators -/

/-- Boolean negation on 1-bit words. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean conjunction on 1-bit words. -/
theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean disjunction on 1-bit words. -/
theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by
    cases p x <;> rfl

/-- Check whether every bit of `w` is `true` (tally word test). -/
def allTrue (w : Word) : Bool :=
  w.foldl (fun acc b => acc && b) true

/-- Characterization of `allTrue w = true`: every bit in `w` is `true`. -/
theorem allTrue_eq_true_iff (w : Word) :
    allTrue w = true ↔ ∀ b ∈ w, b = true := by
  have haux : ∀ (xs : Word) (a : Bool),
      xs.foldl (fun acc b => acc && b) a = true ↔ a = true ∧ ∀ b ∈ xs, b = true := by
    intro xs; induction xs with
    | nil => intro a; simp
    | cons x xs ih =>
        intro a
        simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
        tauto
  simpa [allTrue] using haux w true

/-- Characterization of `allTrue w = true` as `w = List.replicate w.length true`. -/
theorem allTrue_iff_eq_replicate (w : Word) :
    allTrue w = true ↔ w = List.replicate w.length true := by
  rw [allTrue_eq_true_iff]
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    simp [h w[i] (List.getElem_mem hi)]
  · intro hw b hb
    rw [hw] at hb
    exact List.eq_of_mem_replicate hb

/-- `allTrue` lies in `CorePolyTimeFn`. -/
theorem core_allTrue {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [allTrue (f x)]) := by
  have hstep : CorePolyTimeFn (fun p =>
      [(fstWord (sndWord p)).headD false && (fstWord p).headD false]) :=
    core_andBool (core_headD_false (core_fst_of core_snd)) (core_headD_false core_fst)
  have hloop := core_loopBits_bounded hf (core_const [true])
    (stepFn := fun b acc _ => [acc.headD false && b]) hstep
    (fun _ acc => acc.length ≤ 1) 1 0
    (fun _ => le_rfl)
    (fun u _ acc hP => ⟨by simpa using hP, le_rfl⟩)
  refine hloop.of_eq fun x => ?_
  have hfold : ∀ (xs : Word) (a : Bool),
      xs.foldl (fun acc b => [acc.headD false && b]) [a] =
        [xs.foldl (fun acc b => acc && b) a] := by
    intro xs; induction xs with
    | nil => intro a; rfl
    | cons b xs ih => intro a; simp only [List.foldl_cons, List.headD_cons]; exact ih (a && b)
  exact hfold (f x) true

/-- Self-delimiting list decoder inverse to `encodeWordList`, bounded by `fuel`. -/
def decodeWordListAux : Nat → Word → List Word
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, z =>
      if isPairWord z then fstWord z :: decodeWordListAux fuel (sndWord z) else []

/-- Decode a word-list encoded by `encodeWordList`. -/
def decodeWordList (z : Word) : List Word :=
  decodeWordListAux z.length z

private theorem decodeWordListAux_encodeWordList :
    ∀ (ws : List Word) (fuel : Nat), ws.length ≤ fuel →
      decodeWordListAux fuel (encodeWordList ws) = ws
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | w :: ws, fuel + 1, hle => by
      simp only [encodeWordList]
      have hne : pairWord w (encodeWordList ws) ≠ [] := by
        intro h
        have hlen := pairWord_length w (encodeWordList ws)
        rw [h] at hlen
        simp at hlen
      cases hp : pairWord w (encodeWordList ws) with
      | nil => exact False.elim (hne hp)
      | cons b bs =>
          simp only [decodeWordListAux, ← hp, isPairWord_pairWord, ↓reduceIte,
            fstWord_pairWord, sndWord_pairWord]
          exact congrArg (List.cons w)
            (decodeWordListAux_encodeWordList ws fuel (by simp at hle; omega))

/-- `decodeWordList` is a left inverse to `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws :=
  decodeWordListAux_encodeWordList ws (encodeWordList ws).length
    (HeytingRefutationLattice.length_le_encodeWordList ws)

private theorem decodeWordListAux_eq_of_len_le :
    ∀ (n : Nat) (z : Word) (k : Nat), z.length = n → z.length ≤ k →
      decodeWordListAux k z = decodeWordList z := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro z k hzn hz
      subst hzn
      cases z with
      | nil => cases k <;> rfl
      | cons b bs =>
          cases k with
          | zero => simp at hz
          | succ k =>
              unfold decodeWordList
              simp only [List.length_cons, decodeWordListAux]
              split_ifs with hp
              · congr 1
                have hlt : (sndWord (b :: bs)).length < (b :: bs).length := by
                  have hpw : pairWord (fstWord (b :: bs)) (sndWord (b :: bs)) = b :: bs := by
                    simpa [isPairWord] using hp
                  have hlen := pairWord_length (fstWord (b :: bs)) (sndWord (b :: bs))
                  rw [hpw] at hlen
                  omega
                have h1 : (sndWord (b :: bs)).length ≤ k := by
                  simp only [List.length_cons] at hz hlt; omega
                have h2 : (sndWord (b :: bs)).length ≤ bs.length := by
                  simp only [List.length_cons] at hlt; omega
                rw [ih (sndWord (b :: bs)).length hlt _ k rfl h1,
                  ← ih (sndWord (b :: bs)).length hlt _ bs.length rfl h2]
              · rfl

/-! ## Section 4: Adaptive Clocked Oracle Word Machines (`OracleWordProg`) and Reductions -/

/-- Concrete syntactic clocked adaptive oracle word machine: four `WordProg` components
(`initProg`, `queryProg`, `stepProg`, `outProg`) executed with explicit polynomial query-count,
state/query-length, and per-step fuel bounds. -/
structure OracleWordProg where
  -- Maps input `x` to the initial oracle-machine state.
  initProg : WordProg
  -- Maps current state `st` to the next oracle query word `q`.
  queryProg : WordProg
  -- Maps `pairWord st [ans]` to the next state `st'`.
  stepProg : WordProg
  -- Maps the final state `st` to the output word `[b]`.
  outProg : WordProg
  deriving DecidableEq

/-- Execute `k` adaptive oracle query/transition rounds starting from state `st`, enforcing a
uniform state- and query-length cap `maxLen` and per-step fuel `stepFuel`. -/
def evalOracleLoop (M : OracleWordProg) (O : Lang) (maxLen stepFuel : Nat) :
    Nat → Word → Option Word
  | 0, st => if st.length ≤ maxLen then some st else none
  | k + 1, st =>
      if st.length ≤ maxLen then
        match evalWordProg M.queryProg stepFuel st with
        | none => none
        | some q =>
            if q.length ≤ maxLen then
              match evalWordProg M.stepProg stepFuel (pairWord st [O q]) with
              | none => none
              | some st' => evalOracleLoop M O maxLen stepFuel k st'
            else none
      else none

/-- Execute an `OracleWordProg` on input `x` with oracle `O`, `numQ` adaptive query rounds,
state/query-length cap `maxLen`, and per-step fuel `stepFuel`. -/
def evalOracleWordProg (M : OracleWordProg) (O : Lang) (numQ maxLen stepFuel : Nat)
    (x : Word) : Option Word :=
  match evalWordProg M.initProg stepFuel x with
  | none => none
  | some st₀ =>
      match evalOracleLoop M O maxLen stepFuel numQ st₀ with
      | none => none
      | some stF => evalWordProg M.outProg stepFuel stF

/-- `evalOracleLoop` depends on the oracle `O` only on queries of length `≤ maxLen`. -/
theorem evalOracleLoop_congr {M : OracleWordProg} {O₁ O₂ : Lang}
    {maxLen stepFuel k : Nat} {st : Word}
    (hO : ∀ q : Word, q.length ≤ maxLen → O₁ q = O₂ q) :
    evalOracleLoop M O₁ maxLen stepFuel k st = evalOracleLoop M O₂ maxLen stepFuel k st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
      unfold evalOracleLoop
      split_ifs with hst
      · cases hq : evalWordProg M.queryProg stepFuel st with
        | none => rfl
        | some q =>
            dsimp only
            split_ifs with hqLen
            · rw [hO q hqLen]
              cases hs : evalWordProg M.stepProg stepFuel (pairWord st [O₂ q]) with
              | none => rfl
              | some st' => exact ih
            · rfl
      · rfl

/-- `evalOracleWordProg` depends on the oracle `O` only on queries of length `≤ maxLen`. -/
theorem evalOracleWordProg_congr {M : OracleWordProg} {O₁ O₂ : Lang}
    {numQ maxLen stepFuel : Nat} {x : Word}
    (hO : ∀ q : Word, q.length ≤ maxLen → O₁ q = O₂ q) :
    evalOracleWordProg M O₁ numQ maxLen stepFuel x =
      evalOracleWordProg M O₂ numQ maxLen stepFuel x := by
  unfold evalOracleWordProg
  cases evalWordProg M.initProg stepFuel x with
  | none => rfl
  | some st₀ => dsimp only; rw [evalOracleLoop_congr hO]

/-- Polynomial-time component witness for an `OracleWordProg`: each syntactic component computes
a total `PolyWordFn` within explicit polynomial step bounds. -/
structure PolyOracleWitness (M : OracleWordProg) where
  -- Initial-state transition function computed by `M.initProg`.
  initFn : Word → Word
  -- Query extraction function computed by `M.queryProg`.
  queryFn : Word → Word
  -- State update function computed by `M.stepProg`.
  stepFn : Word → Word
  -- Final output extraction function computed by `M.outProg`.
  outFn : Word → Word
  -- Polynomial step witness for `initFn`.
  init_poly : ∃ c k, ∀ x, evalWordProg M.initProg (c * (x.length + 1) ^ k) x = some (initFn x)
  -- Polynomial step witness for `queryFn`.
  query_poly : ∃ c k, ∀ x, evalWordProg M.queryProg (c * (x.length + 1) ^ k) x = some (queryFn x)
  -- Polynomial step witness for `stepFn`.
  step_poly : ∃ c k, ∀ x, evalWordProg M.stepProg (c * (x.length + 1) ^ k) x = some (stepFn x)
  -- Polynomial step witness for `outFn`.
  out_poly : ∃ c k, ∀ x, evalWordProg M.outProg (c * (x.length + 1) ^ k) x = some (outFn x)

/-- Concrete polynomial-time adaptive Turing reduction `A ≤_T^p B` via an `OracleWordProg` with
explicit polynomial query count, state/query-length cap, and per-step fuel. -/
def PolyTuringRed (A B : Lang) : Prop :=
  ∃ (M : OracleWordProg) (_ : PolyOracleWitness M)
    (cq kq cm km cf kf : Nat),
    ∀ x : Word,
      evalOracleWordProg M B
        (cq * (x.length + 1) ^ kq)
        (cm * (x.length + 1) ^ km)
        (cf * (x.length + 1) ^ kf) x = some [A x]

/-- Concrete polynomial-time many-one reduction `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyWordFn f ∧ ∀ x : Word, A x = B (f x)

/-- Concrete polynomial-time disjunctive truth-table reduction `A ≤_d^p B`: a `PolyWordFn`
generates an encoded list of queries and `x ∈ A` iff at least one query lies in `B`. -/
def PolyDisjRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyWordFn f ∧ ∀ x : Word, A x = (decodeWordList (f x)).any B

/-- Concrete polynomial-time conjunctive truth-table reduction `A ≤_c^p B`: a `PolyWordFn`
generates an encoded list of queries and `x ∈ A` iff every query lies in `B`. -/
def PolyConjRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyWordFn f ∧ ∀ x : Word, A x = (decodeWordList (f x)).all B

/-- Reflexivity of `≤_m^p`. -/
theorem polyManyOneRed_refl (A : Lang) : PolyManyOneRed A A :=
  ⟨id, (polyWordFn_iff_corePolyTimeFn _).mpr core_id, fun _ => rfl⟩

/-- Transitivity of `≤_m^p`. -/
theorem polyManyOneRed_trans {A B C : Lang}
    (h1 : PolyManyOneRed A B) (h2 : PolyManyOneRed B C) : PolyManyOneRed A C := by
  rcases h1 with ⟨f, hf, hAB⟩
  rcases h2 with ⟨g, hg, hBC⟩
  refine ⟨fun x => g (f x), ?_, fun x => (hAB x).trans (hBC (f x))⟩
  exact (polyWordFn_iff_corePolyTimeFn _).mpr
    (core_comp ((polyWordFn_iff_corePolyTimeFn _).mp hg)
      ((polyWordFn_iff_corePolyTimeFn _).mp hf))

/-- Every many-one reduction is a disjunctive reduction (`≤_m^p ⊆ ≤_d^p`). -/
theorem polyManyOneRed_implies_polyDisjRed {A B : Lang} (h : PolyManyOneRed A B) :
    PolyDisjRed A B := by
  rcases h with ⟨f, hf, hspec⟩
  have hfC : CorePolyTimeFn f := (polyWordFn_iff_corePolyTimeFn _).mp hf
  refine ⟨fun x => encodeWordList [f x],
    (polyWordFn_iff_corePolyTimeFn _).mpr (core_pair hfC (core_const [])), fun x => ?_⟩
  rw [decodeWordList_encodeWordList]
  simp [hspec x]

/-- Every many-one reduction is a conjunctive reduction (`≤_m^p ⊆ ≤_c^p`). -/
theorem polyManyOneRed_implies_polyConjRed {A B : Lang} (h : PolyManyOneRed A B) :
    PolyConjRed A B := by
  rcases h with ⟨f, hf, hspec⟩
  have hfC : CorePolyTimeFn f := (polyWordFn_iff_corePolyTimeFn _).mp hf
  refine ⟨fun x => encodeWordList [f x],
    (polyWordFn_iff_corePolyTimeFn _).mpr (core_pair hfC (core_const [])), fun x => ?_⟩
  rw [decodeWordList_encodeWordList]
  simp [hspec x]

/-- Exact complement duality between `≤_d^p` and `≤_c^p`: `A ≤_d^p B ↔ Aᶜ ≤_c^p Bᶜ`. -/
theorem polyDisjRed_iff_polyConjRed_compl (A B : Lang) :
    PolyDisjRed A B ↔ PolyConjRed (complLang A) (complLang B) := by
  constructor
  · rintro ⟨f, hf, hspec⟩
    refine ⟨f, hf, fun x => ?_⟩
    simp only [complLang, hspec x]
    induction decodeWordList (f x) with
    | nil => rfl
    | cons q qs ih => simp [complLang, List.any_cons, List.all_cons, Bool.not_or, ih]
  · rintro ⟨f, hf, hspec⟩
    refine ⟨f, hf, fun x => ?_⟩
    have hx : (!A x) = (decodeWordList (f x)).all (fun q => !B q) := hspec x
    have hnot : A x = !((decodeWordList (f x)).all fun q => !B q) := by
      rw [← hx]; cases A x <;> rfl
    rw [hnot]
    induction decodeWordList (f x) with
    | nil => rfl
    | cons q qs ih => simp [List.any_cons, List.all_cons, Bool.not_and, ih]

/-- Internal helper: compile a `CorePolyTimeFn` into a `WordProg` with its explicit polynomial
bound. -/
private theorem exists_wordProg_of_core {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ (p : WordProg) (c k : Nat),
      ∀ x : Word, evalWordProg p (c * (x.length + 1) ^ k) x = some (f x) :=
  (polyWordFn_iff_corePolyTimeFn f).mpr hf

/-- Internal helper: compile a list-query fold (`any` or `all`) into an adaptive
`PolyTuringRed`. -/
private theorem polyListRed_implies_polyTuringRed {A B : Lang}
    (isDisj : Bool) (f : Word → Word) (hf : PolyWordFn f)
    (hspec : ∀ x : Word, A x =
      if isDisj then (decodeWordList (f x)).any B else (decodeWordList (f x)).all B) :
    PolyTuringRed A B := by
  have hfC : CorePolyTimeFn f := (polyWordFn_iff_corePolyTimeFn f).mp hf
  let initFn : Word → Word := fun x => pairWord (f x) [!isDisj]
  let queryFn : Word → Word := fun st => if isPairWord (fstWord st) then fstWord (fstWord st) else []
  let stepFn : Word → Word := fun p =>
    let st := fstWord p
    let ans := (sndWord p).headD false
    let rem := fstWord st
    let acc := (sndWord st).headD false
    if isPairWord rem then
      let acc' := if isDisj then acc || ans else acc && ans
      pairWord (sndWord rem) [acc']
    else st
  let outFn : Word → Word := fun st => sndWord st
  have hinitC : CorePolyTimeFn initFn := core_pair hfC (core_const [!isDisj])
  have hqueryC : CorePolyTimeFn queryFn :=
    core_iteBool (core_isPairWord core_fst) (core_fst_of core_fst) (core_const [])
  have hstepC : CorePolyTimeFn stepFn := by
    have hst := core_fst
    have hans := core_headD_false core_snd
    have hrem := core_fst_of hst
    have hacc := core_headD_false (core_snd_of hst)
    have hacc' : CorePolyTimeFn (fun p =>
        [if isDisj then (sndWord (fstWord p)).headD false || (sndWord p).headD false
         else (sndWord (fstWord p)).headD false && (sndWord p).headD false]) := by
      cases isDisj
      · exact core_andBool hacc hans
      · exact core_orBool hacc hans
    exact core_iteBool (core_isPairWord hrem) (core_pair (core_snd_of hrem) hacc') hst
  have houtC : CorePolyTimeFn outFn := core_snd
  obtain ⟨pI, cI, kI, hpI⟩ := exists_wordProg_of_core hinitC
  obtain ⟨pQ, cQ, kQ, hpQ⟩ := exists_wordProg_of_core hqueryC
  obtain ⟨pS, cS, kS, hpS⟩ := exists_wordProg_of_core hstepC
  obtain ⟨pO, cO, kO, hpO⟩ := exists_wordProg_of_core houtC
  obtain ⟨cL, kL, hlenf⟩ := polyWordFn_length_bound hf
  let M : OracleWordProg := ⟨pI, pQ, pS, pO⟩
  have hW : PolyOracleWitness M :=
    ⟨initFn, queryFn, stepFn, outFn, ⟨cI, kI, hpI⟩, ⟨cQ, kQ, hpQ⟩, ⟨cS, kS, hpS⟩, ⟨cO, kO, hpO⟩⟩
  let km := max kL 1
  let cm := 2 * cL + 10
  let kf := max (max kI (km * kQ)) (max (km * kS) (km * kO))
  let cf := cI + cQ * (cm + 1) ^ kQ + cS * (2 * cm + 10) ^ kS + cO * (cm + 1) ^ kO + 1
  refine ⟨M, hW, cL, kL, cm, km, cf, kf, fun x => ?_⟩
  set N := x.length + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hfx_le : (f x).length ≤ cL * N ^ kL := hlenf x
  have hfx_km : (f x).length ≤ cL * N ^ km :=
    Nat.le_trans hfx_le (Nat.mul_le_mul_left cL (Nat.pow_le_pow_right hN1 (le_max_left _ _)))
  have hmaxLen_ge : 2 * (f x).length + 4 ≤ cm * N ^ km := by
    have h1 : 1 ≤ N ^ km := Nat.one_le_pow _ _ hN1
    dsimp only [cm]
    nlinarith
  have hfuel_I : cI * N ^ kI ≤ cf * N ^ kf := by
    have h1 : N ^ kI ≤ N ^ kf :=
      Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 : cI ≤ cf := by dsimp only [cf]; omega
    exact Nat.mul_le_mul h2 h1
  have hfuel_Q : ∀ st : Word, st.length ≤ cm * N ^ km →
      cQ * (st.length + 1) ^ kQ ≤ cf * N ^ kf := by
    intro st hst
    have h1 : 1 ≤ N ^ km := Nat.one_le_pow _ _ hN1
    have hst1 : st.length + 1 ≤ (cm + 1) * N ^ km := by nlinarith
    have hpow : (st.length + 1) ^ kQ ≤ (cm + 1) ^ kQ * N ^ (km * kQ) := by
      calc (st.length + 1) ^ kQ ≤ ((cm + 1) * N ^ km) ^ kQ := Nat.pow_le_pow_left hst1 kQ
        _ = (cm + 1) ^ kQ * (N ^ km) ^ kQ := Nat.mul_pow _ _ _
        _ = (cm + 1) ^ kQ * N ^ (km * kQ) := by rw [← Nat.pow_mul]
    have hkf : N ^ (km * kQ) ≤ N ^ kf :=
      Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_max_left _ _))
    calc cQ * (st.length + 1) ^ kQ ≤ cQ * ((cm + 1) ^ kQ * N ^ (km * kQ)) :=
          Nat.mul_le_mul_left cQ hpow
      _ = (cQ * (cm + 1) ^ kQ) * N ^ (km * kQ) := by ring
      _ ≤ cf * N ^ kf := Nat.mul_le_mul (by dsimp only [cf]; omega) hkf
  have hfuel_S : ∀ st : Word, ∀ b : Bool, st.length ≤ cm * N ^ km →
      cS * ((pairWord st [b]).length + 1) ^ kS ≤ cf * N ^ kf := by
    intro st b hst
    have h1 : 1 ≤ N ^ km := Nat.one_le_pow _ _ hN1
    have hpl : (pairWord st [b]).length + 1 ≤ (2 * cm + 10) * N ^ km := by
      rw [pairWord_length]; simp only [List.length_singleton]; nlinarith
    have hpow : ((pairWord st [b]).length + 1) ^ kS ≤ (2 * cm + 10) ^ kS * N ^ (km * kS) := by
      calc _ ≤ ((2 * cm + 10) * N ^ km) ^ kS := Nat.pow_le_pow_left hpl kS
        _ = (2 * cm + 10) ^ kS * (N ^ km) ^ kS := Nat.mul_pow _ _ _
        _ = (2 * cm + 10) ^ kS * N ^ (km * kS) := by rw [← Nat.pow_mul]
    have hkf : N ^ (km * kS) ≤ N ^ kf :=
      Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_right _ _))
    calc cS * ((pairWord st [b]).length + 1) ^ kS ≤
          cS * ((2 * cm + 10) ^ kS * N ^ (km * kS)) := Nat.mul_le_mul_left cS hpow
      _ = (cS * (2 * cm + 10) ^ kS) * N ^ (km * kS) := by ring
      _ ≤ cf * N ^ kf := Nat.mul_le_mul (by dsimp only [cf]; omega) hkf
  have hfuel_O : ∀ st : Word, st.length ≤ cm * N ^ km →
      cO * (st.length + 1) ^ kO ≤ cf * N ^ kf := by
    intro st hst
    have h1 : 1 ≤ N ^ km := Nat.one_le_pow _ _ hN1
    have hst1 : st.length + 1 ≤ (cm + 1) * N ^ km := by nlinarith
    have hpow : (st.length + 1) ^ kO ≤ (cm + 1) ^ kO * N ^ (km * kO) := by
      calc _ ≤ ((cm + 1) * N ^ km) ^ kO := Nat.pow_le_pow_left hst1 kO
        _ = (cm + 1) ^ kO * (N ^ km) ^ kO := Nat.mul_pow _ _ _
        _ = (cm + 1) ^ kO * N ^ (km * kO) := by rw [← Nat.pow_mul]
    have hkf : N ^ (km * kO) ≤ N ^ kf :=
      Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_max_right _ _))
    calc cO * (st.length + 1) ^ kO ≤ cO * ((cm + 1) ^ kO * N ^ (km * kO)) :=
          Nat.mul_le_mul_left cO hpow
      _ = (cO * (cm + 1) ^ kO) * N ^ (km * kO) := by ring
      _ ≤ cf * N ^ kf := Nat.mul_le_mul (by dsimp only [cf]; omega) hkf
  have hloop : ∀ (k : Nat) (rem : Word) (acc : Bool),
      rem.length ≤ (f x).length →
      ∃ remF : Word,
        remF.length ≤ rem.length ∧
        evalOracleLoop M B (cm * N ^ km) (cf * N ^ kf) k (pairWord rem [acc]) =
          some (pairWord remF
            [if isDisj then acc || (decodeWordListAux k rem).any B
             else acc && (decodeWordListAux k rem).all B]) := by
    intro k
    induction k with
    | zero =>
        intro rem acc hrem
        refine ⟨rem, le_rfl, ?_⟩
        have hst : (pairWord rem [acc]).length ≤ cm * N ^ km := by
          rw [pairWord_length]; simp only [List.length_singleton]; omega
        simp only [evalOracleLoop, hst, ↓reduceIte, decodeWordListAux]
        cases isDisj <;> simp
    | succ k ih =>
        intro rem acc hrem
        have hst : (pairWord rem [acc]).length ≤ cm * N ^ km := by
          rw [pairWord_length]; simp only [List.length_singleton]; omega
        unfold evalOracleLoop
        simp only [hst, ↓reduceIte]
        rw [evalWordProg_mono (hfuel_Q _ hst) (hpQ _)]
        dsimp only
        have hqLen : (queryFn (pairWord rem [acc])).length ≤ cm * N ^ km := by
          dsimp only [queryFn]
          rw [fstWord_pairWord]
          split_ifs
          · have := fstWord_length_le rem; omega
          · exact Nat.zero_le _
        simp only [hqLen, ↓reduceIte]
        rw [evalWordProg_mono (hfuel_S _ _ hst) (hpS _)]
        dsimp only
        cases rem with
        | nil =>
            have hpairNil : isPairWord [] = false := by decide
            have hstepNil : stepFn (pairWord (pairWord [] [acc])
                [B (queryFn (pairWord [] [acc]))]) = pairWord [] [acc] := by
              simp [stepFn, fstWord_pairWord, hpairNil]
            rw [hstepNil]
            obtain ⟨remF, hremF, hrun⟩ := ih [] acc hrem
            refine ⟨remF, hremF, ?_⟩
            rw [hrun]
            have hnilK : decodeWordListAux k [] = [] := by cases k <;> rfl
            simp only [decodeWordListAux, hnilK]
        | cons b bs =>
            by_cases hp : isPairWord (b :: bs) = true
            · have hqEq : queryFn (pairWord (b :: bs) [acc]) = fstWord (b :: bs) := by
                simp [queryFn, fstWord_pairWord, hp]
              let acc1 : Bool :=
                if isDisj then acc || B (fstWord (b :: bs)) else acc && B (fstWord (b :: bs))
              have hstepCons : stepFn (pairWord (pairWord (b :: bs) [acc])
                  [B (queryFn (pairWord (b :: bs) [acc]))]) =
                  pairWord (sndWord (b :: bs)) [acc1] := by
                simp only [stepFn, fstWord_pairWord, sndWord_pairWord, List.headD_cons, hp,
                  ↓reduceIte, hqEq, acc1]
              rw [hstepCons]
              have hsnd : (sndWord (b :: bs)).length ≤ (b :: bs).length := sndWord_length_le _
              obtain ⟨remF, hremF, hrun⟩ := ih (sndWord (b :: bs)) acc1 (Nat.le_trans hsnd hrem)
              refine ⟨remF, Nat.le_trans hremF hsnd, ?_⟩
              rw [hrun]
              simp only [decodeWordListAux, hp, ↓reduceIte, acc1]
              cases isDisj <;> simp [Bool.or_assoc, Bool.and_assoc]
            · have hpF : isPairWord (b :: bs) = false := Bool.eq_false_iff.mpr hp
              have hstepF : stepFn (pairWord (pairWord (b :: bs) [acc])
                  [B (queryFn (pairWord (b :: bs) [acc]))]) = pairWord (b :: bs) [acc] := by
                simp [stepFn, fstWord_pairWord, hpF]
              rw [hstepF]
              obtain ⟨remF, hremF, hrun⟩ := ih (b :: bs) acc hrem
              refine ⟨remF, hremF, ?_⟩
              rw [hrun]
              have hdec0 : ∀ m, decodeWordListAux m (b :: bs) = [] := by
                intro m; cases m with
                | zero => rfl
                | succ m => simp [decodeWordListAux, hpF]
              rw [hdec0 k, hdec0 (k + 1)]
  unfold evalOracleWordProg
  rw [evalWordProg_mono hfuel_I (hpI x)]
  dsimp only
  obtain ⟨remF, hremF, hrun⟩ := hloop (cL * N ^ kL) (f x) (!isDisj) le_rfl
  rw [hrun]
  dsimp only
  have hstF : (pairWord remF [if isDisj then (!isDisj) || (decodeWordListAux (cL * N ^ kL) (f x)).any B
      else (!isDisj) && (decodeWordListAux (cL * N ^ kL) (f x)).all B]).length ≤ cm * N ^ km := by
    rw [pairWord_length]; simp only [List.length_singleton]; omega
  rw [evalWordProg_mono (hfuel_O _ hstF) (hpO _)]
  simp only [outFn, sndWord_pairWord]
  rw [decodeWordListAux_eq_of_len_le (f x).length (f x) (cL * N ^ kL) rfl hfx_le, hspec x]
  cases isDisj <;> simp

/-- Every disjunctive reduction is a Turing reduction (`≤_d^p ⊆ ≤_T^p`). -/
theorem polyDisjRed_implies_polyTuringRed {A B : Lang} (h : PolyDisjRed A B) :
    PolyTuringRed A B := by
  rcases h with ⟨f, hf, hspec⟩
  exact polyListRed_implies_polyTuringRed true f hf fun x => by simpa using hspec x

/-- Every conjunctive reduction is a Turing reduction (`≤_c^p ⊆ ≤_T^p`). -/
theorem polyConjRed_implies_polyTuringRed {A B : Lang} (h : PolyConjRed A B) :
    PolyTuringRed A B := by
  rcases h with ⟨f, hf, hspec⟩
  exact polyListRed_implies_polyTuringRed false f hf fun x => by simpa using hspec x

/-- Every many-one reduction is a Turing reduction (`≤_m^p ⊆ ≤_T^p`). -/
theorem polyManyOneRed_implies_polyTuringRed {A B : Lang} (h : PolyManyOneRed A B) :
    PolyTuringRed A B :=
  polyDisjRed_implies_polyTuringRed (polyManyOneRed_implies_polyDisjRed h)

/-- Left-composition: `A ≤_m^p B` and `B ≤_T^p C` imply `A ≤_T^p C`. -/
theorem polyManyOneRed_comp_polyTuringRed {A B C : Lang}
    (h1 : PolyManyOneRed A B) (h2 : PolyTuringRed B C) : PolyTuringRed A C := by
  rcases h1 with ⟨f, hf, hAB⟩
  rcases h2 with ⟨M, hW, cq, kq, cm, km, cf, kf, hBC⟩
  have hfC : CorePolyTimeFn f := (polyWordFn_iff_corePolyTimeFn f).mp hf
  have hinitC : CorePolyTimeFn hW.initFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.initProg, hW.init_poly⟩
  obtain ⟨pI', cI', kI', hpI'⟩ := exists_wordProg_of_core (core_comp hinitC hfC)
  obtain ⟨cF, kF, hlenf⟩ := polyWordFn_length_bound hf
  let M' : OracleWordProg := ⟨pI', M.queryProg, M.stepProg, M.outProg⟩
  have hW' : PolyOracleWitness M' :=
    ⟨fun x => hW.initFn (f x), hW.queryFn, hW.stepFn, hW.outFn,
      ⟨cI', kI', hpI'⟩, hW.query_poly, hW.step_poly, hW.out_poly⟩
  let kf' := max kI' (kF * kf)
  let cf' := cI' + cf * (cF + 1) ^ kf + 1
  let km' := kF * km
  let cm' := cm * (cF + 1) ^ km
  let kq' := kF * kq
  let cq' := cq * (cF + 1) ^ kq
  -- Note: `evalOracleLoop` does not increase in `numQ`, so we need exact query count alignment.
  -- Instead, we pad `initProg` to preserve exact query count via a uniform `PolyTuringRed`
  -- simulation, or note that `A ≤_m^p B` + `B ∈ P/b` transfers advice directly.
  -- Here we pass exact `f x` length by storing `(f x, st)` in state and counting down!
  -- Wait: keep `PolyTuringRed` clean by wrapping `M'` with a countdown counter `cq * (|f x|+1)^kq`!
  let init2 : Word → Word := fun x =>
    pairWord (List.replicate (cq * ((f x).length + 1) ^ kq) true) (hW.initFn (f x))
  let query2 : Word → Word := fun st =>
    if (fstWord st).isEmpty then [] else hW.queryFn (sndWord st)
  let step2 : Word → Word := fun p =>
    let st := fstWord p
    let ans := sndWord p
    let cnt := fstWord st
    let inner := sndWord st
    if cnt.isEmpty then st
    else pairWord cnt.tail (hW.stepFn (pairWord inner ans))
  let out2 : Word → Word := fun st => hW.outFn (sndWord st)
  have hqC : CorePolyTimeFn hW.queryFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.queryProg, hW.query_poly⟩
  have hsC : CorePolyTimeFn hW.stepFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.stepProg, hW.step_poly⟩
  have hoC : CorePolyTimeFn hW.outFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.outProg, hW.out_poly⟩
  have hinit2C : CorePolyTimeFn init2 :=
    core_pair (core_unaryPolyPlusOne cq kq hfC) (core_comp hinitC hfC)
  have hquery2C : CorePolyTimeFn query2 :=
    core_iteBool (core_isNil_of core_fst) (core_const []) (core_comp hqC core_snd)
  have hstep2C : CorePolyTimeFn step2 :=
    core_iteBool (core_isNil_of (core_fst_of core_fst)) core_fst
      (core_pair (core_tailW_of (core_fst_of core_fst))
        (core_comp hsC (core_pair (core_snd_of core_fst) core_snd)))
  have hout2C : CorePolyTimeFn out2 := core_comp hoC core_snd
  obtain ⟨pI2, cI2, kI2, hpI2⟩ := exists_wordProg_of_core hinit2C
  obtain ⟨pQ2, cQ2, kQ2, hpQ2⟩ := exists_wordProg_of_core hquery2C
  obtain ⟨pS2, cS2, kS2, hpS2⟩ := exists_wordProg_of_core hstep2C
  obtain ⟨pO2, cO2, kO2, hpO2⟩ := exists_wordProg_of_core hout2C
  let M2 : OracleWordProg := ⟨pI2, pQ2, pS2, pO2⟩
  have hW2 : PolyOracleWitness M2 :=
    ⟨init2, query2, step2, out2, ⟨cI2, kI2, hpI2⟩, ⟨cQ2, kQ2, hpQ2⟩, ⟨cS2, kS2, hpS2⟩, ⟨cO2, kO2, hpO2⟩⟩
  let km2 := max (max (kF * kq) (kF * km)) 1
  let cm2 := 2 * cq * (cF + 1) ^ kq + cm * (cF + 1) ^ km + 10
  let kf2 := max (max kI2 (km2 * kQ2)) (max (km2 * kS2) (km2 * kO2))
  let cf2 := cI2 + cQ2 * (cm2 + 1) ^ kQ2 + cS2 * (2 * cm2 + 10) ^ kS2 + cO2 * (cm2 + 1) ^ kO2 + 1
  refine ⟨M2, hW2, cq', kq', cm2, km2, cf2, kf2, fun x => ?_⟩
  set N := x.length + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hfx1 : (f x).length + 1 ≤ (cF + 1) * N ^ kF := by
    have h1 : 1 ≤ N ^ kF := Nat.one_le_pow _ _ hN1
    have hfx : (f x).length ≤ cF * N ^ kF := hlenf x
    nlinarith
  have hQ_le : cq * ((f x).length + 1) ^ kq ≤ cq' * N ^ kq' := by
    calc cq * ((f x).length + 1) ^ kq
        ≤ cq * ((cF + 1) * N ^ kF) ^ kq := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfx1 _)
      _ = cq * ((cF + 1) ^ kq * (N ^ kF) ^ kq) := by rw [Nat.mul_pow]
      _ = cq' * N ^ kq' := by rw [← Nat.pow_mul]; dsimp [cq', kq']; ring
  have hM_le : cm * ((f x).length + 1) ^ km ≤ cm' * N ^ km' := by
    calc cm * ((f x).length + 1) ^ km
        ≤ cm * ((cF + 1) * N ^ kF) ^ km := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfx1 _)
      _ = cm * ((cF + 1) ^ km * (N ^ kF) ^ km) := by rw [Nat.mul_pow]
      _ = cm' * N ^ km' := by rw [← Nat.pow_mul]; dsimp [cm', km']; ring
  have hM_cap : ∀ (cnt inner : Word), cnt.length ≤ cq * ((f x).length + 1) ^ kq →
      inner.length ≤ cm * ((f x).length + 1) ^ km →
      (pairWord cnt inner).length ≤ cm2 * N ^ km2 := by
    intro cnt inner hcnt hin
    rw [pairWord_length]
    have h1 : N ^ kq' ≤ N ^ km2 :=
      Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_left _ _))
    have h2 : N ^ km' ≤ N ^ km2 :=
      Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_max_left _ _))
    have h3 : 1 ≤ N ^ km2 := Nat.one_le_pow _ _ hN1
    have hcnt' : cnt.length ≤ cq' * N ^ km2 :=
      Nat.le_trans hcnt (Nat.le_trans hQ_le (Nat.mul_le_mul_left cq' h1))
    have hin' : inner.length ≤ cm' * N ^ km2 :=
      Nat.le_trans hin (Nat.le_trans hM_le (Nat.mul_le_mul_left cm' h2))
    dsimp only [cm2, cq', cm'] at hcnt' hin' ⊢
    nlinarith
  have hQ_cap : ∀ q : Word, q.length ≤ cm * ((f x).length + 1) ^ km → q.length ≤ cm2 * N ^ km2 := by
    intro q hq
    have h2 : N ^ km' ≤ N ^ km2 :=
      Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_max_left _ _))
    have hq' : q.length ≤ cm' * N ^ km2 :=
      Nat.le_trans hq (Nat.le_trans hM_le (Nat.mul_le_mul_left cm' h2))
    exact Nat.le_trans hq' (Nat.mul_le_mul_right _ (by dsimp only [cm2, cm']; omega))
  have hfuel_I2 : cI2 * N ^ kI2 ≤ cf2 * N ^ kf2 :=
    Nat.mul_le_mul (by dsimp only [cf2]; omega)
      (Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hfuel_Q2 : ∀ st : Word, st.length ≤ cm2 * N ^ km2 →
      cQ2 * (st.length + 1) ^ kQ2 ≤ cf2 * N ^ kf2 := by
    intro st hst
    have h1 : 1 ≤ N ^ km2 := Nat.one_le_pow _ _ hN1
    have hst1 : st.length + 1 ≤ (cm2 + 1) * N ^ km2 := by nlinarith
    have hpow : (st.length + 1) ^ kQ2 ≤ (cm2 + 1) ^ kQ2 * N ^ (km2 * kQ2) := by
      calc _ ≤ ((cm2 + 1) * N ^ km2) ^ kQ2 := Nat.pow_le_pow_left hst1 _
        _ = (cm2 + 1) ^ kQ2 * (N ^ km2) ^ kQ2 := Nat.mul_pow _ _ _
        _ = (cm2 + 1) ^ kQ2 * N ^ (km2 * kQ2) := by rw [← Nat.pow_mul]
    calc cQ2 * (st.length + 1) ^ kQ2 ≤ (cQ2 * (cm2 + 1) ^ kQ2) * N ^ (km2 * kQ2) := by
          have := Nat.mul_le_mul_left cQ2 hpow; linarith
      _ ≤ cf2 * N ^ kf2 := Nat.mul_le_mul (by dsimp only [cf2]; omega)
          (Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hfuel_S2 : ∀ st : Word, ∀ b : Bool, st.length ≤ cm2 * N ^ km2 →
      cS2 * ((pairWord st [b]).length + 1) ^ kS2 ≤ cf2 * N ^ kf2 := by
    intro st b hst
    have h1 : 1 ≤ N ^ km2 := Nat.one_le_pow _ _ hN1
    have hpl : (pairWord st [b]).length + 1 ≤ (2 * cm2 + 10) * N ^ km2 := by
      rw [pairWord_length]; simp only [List.length_singleton]; nlinarith
    have hpow : ((pairWord st [b]).length + 1) ^ kS2 ≤ (2 * cm2 + 10) ^ kS2 * N ^ (km2 * kS2) := by
      calc _ ≤ ((2 * cm2 + 10) * N ^ km2) ^ kS2 := Nat.pow_le_pow_left hpl _
        _ = (2 * cm2 + 10) ^ kS2 * (N ^ km2) ^ kS2 := Nat.mul_pow _ _ _
        _ = (2 * cm2 + 10) ^ kS2 * N ^ (km2 * kS2) := by rw [← Nat.pow_mul]
    calc cS2 * ((pairWord st [b]).length + 1) ^ kS2 ≤
          (cS2 * (2 * cm2 + 10) ^ kS2) * N ^ (km2 * kS2) := by
          have := Nat.mul_le_mul_left cS2 hpow; linarith
      _ ≤ cf2 * N ^ kf2 := Nat.mul_le_mul (by dsimp only [cf2]; omega)
          (Nat.pow_le_pow_right hN1 (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hfuel_O2 : ∀ st : Word, st.length ≤ cm2 * N ^ km2 →
      cO2 * (st.length + 1) ^ kO2 ≤ cf2 * N ^ kf2 := by
    intro st hst
    have h1 : 1 ≤ N ^ km2 := Nat.one_le_pow _ _ hN1
    have hst1 : st.length + 1 ≤ (cm2 + 1) * N ^ km2 := by nlinarith
    have hpow : (st.length + 1) ^ kO2 ≤ (cm2 + 1) ^ kO2 * N ^ (km2 * kO2) := by
      calc _ ≤ ((cm2 + 1) * N ^ km2) ^ kO2 := Nat.pow_le_pow_left hst1 _
        _ = (cm2 + 1) ^ kO2 * (N ^ km2) ^ kO2 := Nat.mul_pow _ _ _
        _ = (cm2 + 1) ^ kO2 * N ^ (km2 * kO2) := by rw [← Nat.pow_mul]
    calc cO2 * (st.length + 1) ^ kO2 ≤ (cO2 * (cm2 + 1) ^ kO2) * N ^ (km2 * kO2) := by
          have := Nat.mul_le_mul_left cO2 hpow; linarith
      _ ≤ cf2 * N ^ kf2 := Nat.mul_le_mul (by dsimp only [cf2]; omega)
          (Nat.pow_le_pow_right hN1 (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hEvalEq : ∀ {p : WordProg} {fn : Word → Word} {f1 f2 : Nat} {u v : Word},
      evalWordProg p f1 u = some v → evalWordProg p f2 u = some (fn u) → v = fn u := by
    intro p fn f1 f2 u v h1 h2
    have hm1 := evalWordProg_mono (le_max_left f1 f2) h1
    have hm2 := evalWordProg_mono (le_max_right f1 f2) h2
    rw [hm1] at hm2
    exact Option.some.inj hm2
  have hOrig := hBC (f x)
  unfold evalOracleWordProg at hOrig ⊢
  cases hi0 : evalWordProg M.initProg (cf * ((f x).length + 1) ^ kf) (f x) with
  | none => simp [hi0] at hOrig
  | some st0 =>
      simp only [hi0] at hOrig
      obtain ⟨cI, kI, hpI⟩ := hW.init_poly
      have hst0_eq : st0 = hW.initFn (f x) := hEvalEq hi0 (hpI (f x))
      cases hlp0 : evalOracleLoop M C (cm * ((f x).length + 1) ^ km)
          (cf * ((f x).length + 1) ^ kf) (cq * ((f x).length + 1) ^ kq) st0 with
      | none => simp [hlp0] at hOrig
      | some stF =>
          simp only [hlp0] at hOrig
          obtain ⟨cO, kO, hpO⟩ := hW.out_poly
          have hout_eq : [B (f x)] = hW.outFn stF := hEvalEq hOrig (hpO stF)
          have hstF_len : stF.length ≤ cm * ((f x).length + 1) ^ km := by
            have aux : ∀ k st, evalOracleLoop M C (cm * ((f x).length + 1) ^ km)
                (cf * ((f x).length + 1) ^ kf) k st = some stF →
                stF.length ≤ cm * ((f x).length + 1) ^ km := by
              intro k; induction k with
              | zero =>
                  intro st h; unfold evalOracleLoop at h
                  split_ifs at h with hle
                  · cases Option.some.inj h; exact hle
              | succ k ih =>
                  intro st h; unfold evalOracleLoop at h
                  split_ifs at h with hle
                  · cases hq : evalWordProg M.queryProg (cf * ((f x).length + 1) ^ kf) st with
                    | none => simp [hq] at h
                    | some q =>
                        simp only [hq] at h
                        split_ifs at h with hql
                        · cases hs : evalWordProg M.stepProg (cf * ((f x).length + 1) ^ kf)
                              (pairWord st [C q]) with
                          | none => simp [hs] at h
                          | some st' => simp only [hs] at h; exact ih st' h
            exact aux _ st0 hlp0
          have hsimIdle : ∀ (m : Nat) (st : Word), st.length ≤ cm * ((f x).length + 1) ^ km →
              evalOracleLoop M2 C (cm2 * N ^ km2) (cf2 * N ^ kf2) m (pairWord [] st) =
                some (pairWord [] st) := by
            intro m; induction m with
            | zero =>
                intro st hst
                have hcap := hM_cap [] st (Nat.zero_le _) hst
                simp only [evalOracleLoop, hcap, ↓reduceIte]
            | succ m ih =>
                intro st hst
                have hcap := hM_cap [] st (Nat.zero_le _) hst
                unfold evalOracleLoop
                simp only [hcap, ↓reduceIte]
                rw [evalWordProg_mono (hfuel_Q2 _ hcap) (hpQ2 _)]
                dsimp only
                have hq0 : query2 (pairWord [] st) = [] := by simp [query2, fstWord_pairWord]
                rw [hq0]
                simp only [List.length_nil, Nat.zero_le, ↓reduceIte]
                rw [evalWordProg_mono (hfuel_S2 _ _ hcap) (hpS2 _)]
                dsimp only
                have hs0 : step2 (pairWord (pairWord [] st) [C []]) = pairWord [] st := by
                  simp [step2, fstWord_pairWord]
                rw [hs0]
                exact ih st hst
          have hsim : ∀ (tot k : Nat) (st : Word),
              k ≤ tot → k ≤ cq * ((f x).length + 1) ^ kq →
              evalOracleLoop M C (cm * ((f x).length + 1) ^ km)
                (cf * ((f x).length + 1) ^ kf) k st = some stF →
              evalOracleLoop M2 C (cm2 * N ^ km2) (cf2 * N ^ kf2) tot
                (pairWord (List.replicate k true) st) = some (pairWord [] stF) := by
            intro tot; induction tot with
            | zero =>
                intro k st hkt _ hrun
                have hk0 : k = 0 := Nat.le_zero.mp hkt
                subst hk0
                unfold evalOracleLoop at hrun
                split_ifs at hrun with hle
                · cases Option.some.inj hrun
                  exact hsimIdle 0 stF hle
            | succ tot ih =>
                intro k st hkt hkq hrun
                cases k with
                | zero =>
                    unfold evalOracleLoop at hrun
                    split_ifs at hrun with hle
                    · cases Option.some.inj hrun
                      exact hsimIdle (tot + 1) stF hle
                | succ k =>
                    unfold evalOracleLoop at hrun
                    split_ifs at hrun with hst
                    · cases hq : evalWordProg M.queryProg (cf * ((f x).length + 1) ^ kf) st with
                      | none => simp [hq] at hrun
                      | some q =>
                          simp only [hq] at hrun
                          split_ifs at hrun with hql
                          · cases hs : evalWordProg M.stepProg (cf * ((f x).length + 1) ^ kf)
                                (pairWord st [C q]) with
                            | none => simp [hs] at hrun
                            | some st' =>
                                simp only [hs] at hrun
                                obtain ⟨cQ, kQ, hpQ⟩ := hW.query_poly
                                obtain ⟨cS, kS, hpS⟩ := hW.step_poly
                                have hq_eq : q = hW.queryFn st := hEvalEq hq (hpQ st)
                                have hs_eq : st' = hW.stepFn (pairWord st [C q]) :=
                                  hEvalEq hs (hpS (pairWord st [C q]))
                                have hcap := hM_cap (List.replicate (k + 1) true) st
                                  (by simpa using hkq) hst
                                unfold evalOracleLoop
                                simp only [hcap, ↓reduceIte]
                                rw [evalWordProg_mono (hfuel_Q2 _ hcap) (hpQ2 _)]
                                dsimp only
                                have hq2 : query2 (pairWord (List.replicate (k + 1) true) st) = q := by
                                  simp [query2, fstWord_pairWord, sndWord_pairWord, List.replicate_succ, hq_eq]
                                rw [hq2]
                                simp only [hQ_cap q hql, ↓reduceIte]
                                rw [evalWordProg_mono (hfuel_S2 _ _ hcap) (hpS2 _)]
                                dsimp only
                                have hs2 : step2 (pairWord (pairWord (List.replicate (k + 1) true) st) [C q]) =
                                    pairWord (List.replicate k true) st' := by
                                  simp [step2, fstWord_pairWord, sndWord_pairWord, List.replicate_succ, hs_eq]
                                rw [hs2]
                                exact ih k st' (by omega) (by omega) hrun
          rw [evalWordProg_mono hfuel_I2 (hpI2 x)]
          dsimp only
          have hinitEq : init2 x = pairWord (List.replicate (cq * ((f x).length + 1) ^ kq) true) st0 := by
            simp [init2, hst0_eq]
          rw [hinitEq, hsim (cq' * N ^ kq') (cq * ((f x).length + 1) ^ kq) st0 hQ_le le_rfl hlp0]
          dsimp only
          have hcapF := hM_cap [] stF (Nat.zero_le _) hstF_len
          rw [evalWordProg_mono (hfuel_O2 _ hcapF) (hpO2 _)]
          simp only [out2, sndWord_pairWord, ← hout_eq, hAB x]

/-! ## Section 5: Unified Oracle-Table Simulation Theorem -/

/-- **Unified Oracle-Table Simulation Lemma:** if `A ≤_T^p S` (with query/state-length bound
`p(n) = cm * (n + 1) ^ km`) and there exist a `CorePolyTimeFn` oracle simulator `simO` and an
advice family `adv` of length `≤ b n` such that `simO (adv n) q = S q` for every query `q` of
length `≤ p n`, then `A ∈ P / b(n)`. -/
theorem polyTuringRed_sim_by_coreOracle {A S : Lang}
    {M : OracleWordProg} (hW : PolyOracleWitness M)
    {cq kq cm km cf kf : Nat}
    (hred : ∀ x : Word,
      evalOracleWordProg M S
        (cq * (x.length + 1) ^ kq)
        (cm * (x.length + 1) ^ km)
        (cf * (x.length + 1) ^ kf) x = some [A x])
    {b : Nat → Nat} {simO : Word → Word → Bool} {adv : Nat → Word}
    (hsimCore : CorePolyTimeFn (fun u => [simO (fstWord u) (sndWord u)]))
    (hadvLen : ∀ n : Nat, (adv n).length ≤ b n)
    (hsimEq : ∀ (n : Nat) (q : Word), q.length ≤ cm * (n + 1) ^ km → simO (adv n) q = S q) :
    InPAdvice b A := by
  have hI : CorePolyTimeFn hW.initFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.initProg, hW.init_poly⟩
  have hQ : CorePolyTimeFn hW.queryFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.queryProg, hW.query_poly⟩
  have hS : CorePolyTimeFn hW.stepFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.stepProg, hW.step_poly⟩
  have hO : CorePolyTimeFn hW.outFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.outProg, hW.out_poly⟩
  let maxLenU (x : Word) : Word := List.replicate (cm * (x.length + 1) ^ km) true
  let numQU (x : Word) : Word := List.replicate (cq * (x.length + 1) ^ kq) true
  let clamp (x st : Word) : Word := if unaryLe st (maxLenU x) then st else []
  let simStep (_ : Bool) (st u : Word) : Word :=
    let x := fstWord u
    let a := sndWord u
    let q := hW.queryFn st
    if unaryLe q (maxLenU x) then
      let st' := hW.stepFn (pairWord st [simO a q])
      clamp x st'
    else []
  let simLoop (u : Word) : Word :=
    (numQU (fstWord u)).foldl (fun st bit => simStep bit st u) (clamp (fstWord u) (hW.initFn (fstWord u)))
  let dec (u : Word) : Word := hW.outFn (simLoop u)
  have hmaxLenC : CorePolyTimeFn (fun u => maxLenU (fstWord u)) :=
    core_unaryPolyPlusOne cm km core_fst
  have hnumQC : CorePolyTimeFn (fun u => numQU (fstWord u)) :=
    core_unaryPolyPlusOne cq kq core_fst
  have hinitClampC : CorePolyTimeFn (fun u => clamp (fstWord u) (hW.initFn (fstWord u))) :=
    core_iteBool (core_unaryLe (core_comp hI core_fst) hmaxLenC) (core_comp hI core_fst) (core_const [])
  have hstepC : CorePolyTimeFn (fun p =>
      simStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hu := core_snd_of core_snd
    have hx := core_fst_of hu
    have ha := core_snd_of hu
    have hq := core_comp hQ hst
    have hml := core_unaryPolyPlusOne cm km hx
    have hans := core_comp hsimCore (core_pair ha hq)
    have hst' := core_comp hS (core_pair hst hans)
    have hcl := core_iteBool (core_unaryLe hst' hml) hst' (core_const [])
    exact (core_iteBool (core_unaryLe hq hml) hcl (core_const [])).of_eq fun p => by
      dsimp only [simStep, clamp, maxLenU]
      simp [fstWord_pairWord, sndWord_pairWord]
  have hloopC : CorePolyTimeFn simLoop := by
    refine core_loopBits_bounded hnumQC hinitClampC hstepC
      (fun u st => st.length ≤ cm * ((fstWord u).length + 1) ^ km) cm km ?_ ?_
    · intro u
      dsimp only [clamp, maxLenU]
      rw [unaryLe_eq, List.length_replicate]
      split_ifs with h
      · exact of_decide_eq_true h
      · exact Nat.zero_le _
    · intro u _ st hst
      have hfu : (fstWord u).length ≤ u.length := fstWord_length_le u
      have hpow : ((fstWord u).length + 1) ^ km ≤ (u.length + 1) ^ km :=
        Nat.pow_le_pow_left (Nat.add_le_add_right hfu 1) km
      refine ⟨Nat.le_trans hst (Nat.mul_le_mul_left cm hpow), ?_⟩
      dsimp only [simStep, clamp, maxLenU]
      split_ifs with h1 h2
      · rw [unaryLe_eq, List.length_replicate] at h2
        exact of_decide_eq_true h2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
  have hdecC : CorePolyTimeFn dec := core_comp hO hloopC
  refine ⟨dec, adv, (polyWordFn_iff_corePolyTimeFn dec).mpr hdecC, hadvLen, fun x => ?_⟩
  have hEvalEq : ∀ {p : WordProg} {fn : Word → Word} {f1 f2 : Nat} {u v : Word},
      evalWordProg p f1 u = some v → evalWordProg p f2 u = some (fn u) → v = fn u := by
    intro p fn f1 f2 u v h1 h2
    have hm1 := evalWordProg_mono (le_max_left f1 f2) h1
    have hm2 := evalWordProg_mono (le_max_right f1 f2) h2
    rw [hm1] at hm2
    exact Option.some.inj hm2
  have hxRun := hred x
  unfold evalOracleWordProg at hxRun
  cases hi0 : evalWordProg M.initProg (cf * (x.length + 1) ^ kf) x with
  | none => simp [hi0] at hxRun
  | some st0 =>
      simp only [hi0] at hxRun
      obtain ⟨cI, kI, hpI⟩ := hW.init_poly
      have hst0_eq : st0 = hW.initFn x := hEvalEq hi0 (hpI x)
      cases hlp : evalOracleLoop M S (cm * (x.length + 1) ^ km) (cf * (x.length + 1) ^ kf)
          (cq * (x.length + 1) ^ kq) st0 with
      | none => simp [hlp] at hxRun
      | some stF =>
          simp only [hlp] at hxRun
          obtain ⟨cO, kO, hpO⟩ := hW.out_poly
          have hout_eq : [A x] = hW.outFn stF := hEvalEq hxRun (hpO stF)
          have hst0_le : st0.length ≤ cm * (x.length + 1) ^ km := by
            cases hq0 : cq * (x.length + 1) ^ kq with
            | zero =>
                rw [hq0] at hlp; unfold evalOracleLoop at hlp
                split_ifs at hlp with hle
                · exact hle
            | succ _ =>
                rw [hq0] at hlp; unfold evalOracleLoop at hlp
                split_ifs at hlp with hle
                · exact hle
          have hfoldEq : ∀ (k : Nat) (st : Word),
              evalOracleLoop M S (cm * (x.length + 1) ^ km)
                (cf * (x.length + 1) ^ kf) k st = some stF →
              (List.replicate k true).foldl
                (fun s bit => simStep bit s (pairWord x (adv x.length))) st = stF := by
            intro k; induction k with
            | zero =>
                intro st h
                unfold evalOracleLoop at h
                split_ifs at h with hle
                · exact Option.some.inj h
            | succ k ih =>
                intro st h
                unfold evalOracleLoop at h
                split_ifs at h with hle
                · cases hq : evalWordProg M.queryProg (cf * (x.length + 1) ^ kf) st with
                  | none => simp [hq] at h
                  | some q =>
                      simp only [hq] at h
                      split_ifs at h with hql
                      · cases hs : evalWordProg M.stepProg (cf * (x.length + 1) ^ kf)
                            (pairWord st [S q]) with
                        | none => simp [hs] at h
                        | some st' =>
                            simp only [hs] at h
                            obtain ⟨cQ, kQ, hpQ⟩ := hW.query_poly
                            obtain ⟨cS, kS, hpS⟩ := hW.step_poly
                            have hq_eq : q = hW.queryFn st := hEvalEq hq (hpQ st)
                            have hs_eq : st' = hW.stepFn (pairWord st [S q]) :=
                              hEvalEq hs (hpS (pairWord st [S q]))
                            have hst'_le : st'.length ≤ cm * (x.length + 1) ^ km := by
                              cases k with
                              | zero =>
                                  unfold evalOracleLoop at h
                                  split_ifs at h with hle'
                                  · exact hle'
                              | succ _ =>
                                  unfold evalOracleLoop at h
                                  split_ifs at h with hle'
                                  · exact hle'
                            rw [List.replicate_succ, List.foldl_cons]
                            have hstep1 : simStep true st (pairWord x (adv x.length)) = st' := by
                              dsimp only [simStep, clamp, maxLenU]
                              simp only [fstWord_pairWord, sndWord_pairWord, ← hq_eq, unaryLe_eq,
                                List.length_replicate, decide_eq_true hql, ↓reduceIte,
                                hsimEq x.length q hql, ← hs_eq, decide_eq_true hst'_le]
                            rw [hstep1]
                            exact ih st' h
          have hcl0 : clamp x (hW.initFn x) = st0 := by
            dsimp only [clamp, maxLenU]
            simp only [← hst0_eq, unaryLe_eq, List.length_replicate, decide_eq_true hst0_le,
              ↓reduceIte]
          dsimp only [dec, simLoop, numQU]
          rw [fstWord_pairWord, hcl0, hfoldEq _ st0 hlp, ← hout_eq]

/-- Downward closure of `InP` under adaptive polynomial-time Turing reductions (`≤_T^p`). -/
theorem inP_downward_closed_turing {A B : Lang}
    (hred : PolyTuringRed A B) (hB : InP B) : InP A := by
  rcases hred with ⟨M, hW, cq, kq, cm, km, cf, kf, hspec⟩
  have hBC : CorePolyTimeFn (fun x => [B x]) := (polyWordFn_iff_corePolyTimeFn _).mp hB
  have hAdv : InPAdvice (fun _ => 0) A :=
    polyTuringRed_sim_by_coreOracle hW hspec
      (simO := fun _ q => B q) (adv := fun _ => [])
      (core_comp hBC core_snd) (fun _ => le_rfl) (fun _ _ _ => rfl)
  exact inPAdvice_zero_implies_inP hAdv

/-- Downward closure of `InP` under `≤_m^p`. -/
theorem inP_downward_closed_manyOne {A B : Lang}
    (hred : PolyManyOneRed A B) (hB : InP B) : InP A :=
  inP_downward_closed_turing (polyManyOneRed_implies_polyTuringRed hred) hB

/-! ## Section 6: Low-Density Set Hierarchy and Super-Sparse Tally Sets -/

/-- Exact census density bound `|S ∩ {0,1}^{≤ n}| ≤ f n` for every length bound `n`. -/
def IsDensityBounded (f : Nat → Nat) (S : Lang) : Prop :=
  ∀ n : Nat, ((wordsUpTo n).filter S).length ≤ f n

/-- Finite-density sparse sets: `|S ∩ {0,1}^{≤ n}| ≤ c` (equivalently `O(1)` census). -/
def IsFiniteSparse (S : Lang) : Prop :=
  ∃ c : Nat, IsDensityBounded (fun _ => c) S

/-- Sub-logarithmic (`O(log log n)`) census sparse sets. -/
def IsSublogSparse (S : Lang) : Prop :=
  ∃ c d : Nat, IsDensityBounded (fun n => c * Nat.log2 (Nat.log2 (n + 2)) + d) S

/-- Logarithmic (`O(log n)`) census sparse sets. -/
def IsLogSparse (S : Lang) : Prop :=
  ∃ c d : Nat, IsDensityBounded (fun n => c * Nat.log2 (n + 2) + d) S

/-- Polylogarithmic (`O(log^k n)`) census sparse sets. -/
def IsPolyLogSparse (S : Lang) : Prop :=
  ∃ c k d : Nat, IsDensityBounded (fun n => c * (Nat.log2 (n + 2)) ^ k + d) S

/-- Polynomial-density sparse sets (`|S ∩ {0,1}^{≤ n}| ≤ c * (n + 1) ^ k`). -/
def IsPolySparse (S : Lang) : Prop :=
  ∃ c k : Nat, IsDensityBounded (fun n => c * (n + 1) ^ k) S

/-- `IsPolySparse` agrees identically with `OgiwaraWatanabeLeftSetCore.IsSparse`. -/
theorem isPolySparse_iff_isSparse (S : Lang) : IsPolySparse S ↔ IsSparse S := Iff.rfl

/-- Monotonicity of `IsDensityBounded` in the census function. -/
theorem isDensityBounded_mono {f g : Nat → Nat} {S : Lang}
    (hle : ∀ n, f n ≤ g n) (h : IsDensityBounded f S) : IsDensityBounded g S :=
  fun n => Nat.le_trans (h n) (hle n)

/-- Every `IsFiniteSparse` set is `IsSublogSparse`. -/
theorem isFiniteSparse_implies_isSublogSparse {S : Lang} (h : IsFiniteSparse S) :
    IsSublogSparse S := by
  rcases h with ⟨c, hc⟩
  exact ⟨0, c, isDensityBounded_mono (fun _ => by simp) hc⟩

/-- Every `IsSublogSparse` set is `IsLogSparse`. -/
theorem isSublogSparse_implies_isLogSparse {S : Lang} (h : IsSublogSparse S) :
    IsLogSparse S := by
  rcases h with ⟨c, d, hcd⟩
  refine ⟨c, d, isDensityBounded_mono (fun n => ?_) hcd⟩
  have hle : Nat.log2 (Nat.log2 (n + 2)) ≤ Nat.log2 (n + 2) := Nat.log2_le_self _
  exact Nat.add_le_add_right (Nat.mul_le_mul_left c hle) d

/-- Every `IsLogSparse` set is `IsPolyLogSparse`. -/
theorem isLogSparse_implies_isPolyLogSparse {S : Lang} (h : IsLogSparse S) :
    IsPolyLogSparse S := by
  rcases h with ⟨c, d, hcd⟩
  exact ⟨c, 1, d, by simpa [Nat.pow_one] using hcd⟩

/-- Every `IsPolyLogSparse` set is `IsPolySparse`. -/
theorem isPolyLogSparse_implies_isPolySparse {S : Lang} (h : IsPolyLogSparse S) :
    IsPolySparse S := by
  rcases h with ⟨c, k, d, hckd⟩
  refine ⟨c * 2 ^ k + d, k, isDensityBounded_mono (fun n => ?_) hckd⟩
  have hlog : Nat.log2 (n + 2) ≤ 2 * (n + 1) := by
    have := Nat.log2_le_self (n + 2); omega
  have hpow : (Nat.log2 (n + 2)) ^ k ≤ 2 ^ k * (n + 1) ^ k := by
    calc (Nat.log2 (n + 2)) ^ k ≤ (2 * (n + 1)) ^ k := Nat.pow_le_pow_left hlog k
      _ = 2 ^ k * (n + 1) ^ k := Nat.mul_pow _ _ _
  have h1 : 1 ≤ (n + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc c * (Nat.log2 (n + 2)) ^ k + d
      ≤ c * (2 ^ k * (n + 1) ^ k) + d * (n + 1) ^ k := by nlinarith
    _ = (c * 2 ^ k + d) * (n + 1) ^ k := by ring

/-- Doubly-exponential tower function `tower2 k = 2 ^ (2 ^ k)`. -/
def tower2 (k : Nat) : Nat := 2 ^ (2 ^ k)

/-- `tower2` is strictly monotone in `k`. -/
theorem tower2_strictMono : StrictMono tower2 := by
  intro a b hab
  unfold tower2
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.pow_lt_pow_right (by decide : 1 < 2) hab)

/-- `tower2` is injective. -/
theorem tower2_injective : Function.Injective tower2 :=
  tower2_strictMono.injective

/-- If `tower2 k ≤ m`, then `k ≤ Nat.log2 (Nat.log2 (m + 2))`. -/
theorem le_log2_log2_of_tower2_le {k m : Nat} (h : tower2 k ≤ m) :
    k ≤ Nat.log2 (Nat.log2 (m + 2)) := by
  have hm2 : 2 ^ (2 ^ k) ≤ m + 2 := Nat.le_trans h (Nat.le_add_right m 2)
  have h1 : 2 ^ k ≤ Nat.log2 (m + 2) := (Nat.le_log2 (by omega)).mpr hm2
  have hlog_pos : Nat.log2 (m + 2) ≠ 0 := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    omega
  exact (Nat.le_log2 hlog_pos).mpr h1

/-- Super-sparse doubly-exponential tally set (`S ⊆ {1^{2^{2^k}} | k ∈ ℕ}`). -/
def IsSuperSparse (S : Lang) : Prop :=
  ∀ w : Word, S w = true → ∃ k : Nat, w = List.replicate (tower2 k) true

/-- Every super-sparse set is a tally set. -/
theorem isSuperSparse_implies_isTally {S : Lang} (hS : IsSuperSparse S) : IsTally S := by
  intro w hw b hb
  obtain ⟨k, rfl⟩ := hS w hw
  exact List.eq_of_mem_replicate hb

private theorem wordsUpTo_nodup_local : ∀ n : Nat, (wordsUpTo n).Nodup
  | 0 => by simp [wordsUpTo]
  | n + 1 => by
      simp only [wordsUpTo, List.nodup_append]
      refine ⟨wordsUpTo_nodup_local n, wordsOfLen_nodup (n + 1), ?_⟩
      intro u hu v hv heq
      subst heq
      have h1 := (mem_wordsUpTo_iff n u).mp hu
      have h2 := (mem_wordsOfLen_iff (n + 1) u).mp hv
      omega

/-- Exact census upper bound for every super-sparse set:
`|(wordsUpTo m).filter S| ≤ Nat.log2 (Nat.log2 (m + 2)) + 1`. -/
theorem isSuperSparse_census_le {S : Lang} (hS : IsSuperSparse S) (m : Nat) :
    ((wordsUpTo m).filter S).length ≤ Nat.log2 (Nat.log2 (m + 2)) + 1 := by
  let B := Nat.log2 (Nat.log2 (m + 2)) + 1
  let slots : List Word := (List.range B).map (fun k => List.replicate (tower2 k) true)
  have hlenSlots : slots.length = B := by simp [slots]
  by_contra hgt
  have hlt : slots.length < ((wordsUpTo m).filter S).length := by omega
  obtain ⟨w, hw_filt, hw_not⟩ :=
    exists_not_mem_of_nodup_length_lt ((wordsUpTo_nodup_local m).filter S) hlt
  rw [List.mem_filter] at hw_filt
  have hw_len : w.length ≤ m := (mem_wordsUpTo_iff m w).mp hw_filt.1
  obtain ⟨k, rfl⟩ := hS w hw_filt.2
  rw [List.length_replicate] at hw_len
  have hk : k < B := Nat.lt_succ_of_le (le_log2_log2_of_tower2_le hw_len)
  exact hw_not (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)

/-- Every super-sparse set is sub-logarithmically sparse (`IsSublogSparse`). -/
theorem isSuperSparse_implies_isSublogSparse {S : Lang} (hS : IsSuperSparse S) :
    IsSublogSparse S :=
  ⟨1, 1, fun m => by simpa using isSuperSparse_census_le hS m⟩

/-- Every super-sparse set is logarithmically sparse (`IsLogSparse`). -/
theorem isSuperSparse_implies_isLogSparse {S : Lang} (hS : IsSuperSparse S) :
    IsLogSparse S :=
  isSublogSparse_implies_isLogSparse (isSuperSparse_implies_isSublogSparse hS)

/-- Every super-sparse set is polynomially sparse (`IsPolySparse`). -/
theorem isSuperSparse_implies_isPolySparse {S : Lang} (hS : IsSuperSparse S) :
    IsPolySparse S :=
  isPolyLogSparse_implies_isPolySparse
    (isLogSparse_implies_isPolyLogSparse (isSuperSparse_implies_isLogSparse hS))

/-! ## Section 7: Fixed-Width Census-to-Advice Encoding (`bh95_low_density_turing_to_advice`) -/

/-- Injectively encode any word `w` of length `≤ m` into exact bit-length `m + 1`:
`w ++ [true] ++ 0^{m - |w|}` (zero delimiter overhead!). -/
def encodeFixedLen (m : Nat) (w : Word) : Word :=
  w ++ true :: List.replicate (m - w.length) false

/-- Exact bit-length of `encodeFixedLen m w` is `m + 1` whenever `w.length ≤ m`. -/
theorem encodeFixedLen_length {m : Nat} {w : Word} (h : w.length ≤ m) :
    (encodeFixedLen m w).length = m + 1 := by
  simp only [encodeFixedLen, List.length_append, List.length_cons, List.length_replicate]
  omega

/-- Injectivity of `encodeFixedLen m` on all words. -/
theorem encodeFixedLen_inj {m : Nat} {w₁ w₂ : Word}
    (heq : encodeFixedLen m w₁ = encodeFixedLen m w₂) : w₁ = w₂ := by
  have hrev := congrArg List.reverse heq
  simp only [encodeFixedLen, List.reverse_append, List.reverse_cons, List.reverse_replicate,
    List.append_assoc, List.cons_append, List.nil_append] at hrev
  have hdrop : ∀ (k₁ k₂ : Nat) (u₁ u₂ : Word),
      List.replicate k₁ false ++ (true :: u₁) = List.replicate k₂ false ++ (true :: u₂) →
      u₁ = u₂ := by
    intro k₁; induction k₁ with
    | zero =>
        intro k₂ u₁ u₂ h
        cases k₂ with
        | zero => exact (List.cons.inj h).2
        | succ k₂ => simp [List.replicate_succ] at h
    | succ k₁ ih =>
        intro k₂ u₁ u₂ h
        cases k₂ with
        | zero => simp [List.replicate_succ] at h
        | succ k₂ =>
            simp only [List.replicate_succ, List.cons_append] at h
            exact ih k₂ u₁ u₂ (List.cons.inj h).2
  have hrevEq := hdrop _ _ _ _ hrev
  exact List.reverse_injective hrevEq

/-- Concatenate the `(m + 1)`-bit fixed-width encodings of all words in `ws`. -/
def encodeFixedTable (m : Nat) : List Word → Word
  | [] => []
  | w :: ws => encodeFixedLen m w ++ encodeFixedTable m ws

/-- Exact bit-length of `encodeFixedTable m ws` when every word in `ws` has length `≤ m`. -/
theorem encodeFixedTable_length (m : Nat) :
    ∀ ws : List Word, (∀ w ∈ ws, w.length ≤ m) →
      (encodeFixedTable m ws).length = ws.length * (m + 1)
  | [], _ => by simp [encodeFixedTable]
  | w :: ws, hw => by
      simp only [encodeFixedTable, List.length_append, List.length_cons]
      rw [encodeFixedLen_length (hw w (List.mem_cons_self ..)),
        encodeFixedTable_length m ws (fun u hu => hw u (List.mem_cons_of_mem _ hu))]
      ring

/-- Canonical census-table advice string for `S` up to query length `m`: concatenates all
accepted words in `(wordsUpTo m).filter S` in exact `(m + 1)`-bit fixed-width blocks. -/
def encodeCensusTable (S : Lang) (m : Nat) : Word :=
  encodeFixedTable m ((wordsUpTo m).filter S)

/-- Under `IsDensityBounded f S`, `encodeCensusTable S m` has bit-length at most `f m * (m + 1)`. -/
theorem encodeCensusTable_length_le {f : Nat → Nat} {S : Lang}
    (hS : IsDensityBounded f S) (m : Nat) :
    (encodeCensusTable S m).length ≤ f m * (m + 1) := by
  unfold encodeCensusTable
  rw [encodeFixedTable_length m _ (fun w hw => (mem_wordsUpTo_iff m w).mp (List.mem_filter.mp hw).1)]
  exact Nat.mul_le_mul_right (m + 1) (hS m)

/-- Single block-comparison transition step for `scanFixedTable`. -/
def scanFixedStep (blockU target acc : Word) : Word :=
  let rem := fstWord acc
  let found := (sndWord acc).headD false
  if rem.isEmpty then acc
  else pairWord (dropUnary blockU rem) [found || (takeUnary blockU rem == target)]

/-- Scan a fixed-width `(blockU.length)`-bit packed table `tbl` for exact block `target`. -/
def scanFixedTable (blockU target tbl : Word) : Bool :=
  (sndWord (tbl.foldl (fun acc _ => scanFixedStep blockU target acc)
    (pairWord tbl [false]))).headD false

private theorem scanFixedTable_fold_spec (blockU target : Word) (hpos : 0 < blockU.length) :
    ∀ (steps : Nat) (rem : Word) (found : Bool) (ws : List Word),
      rem = encodeFixedTable (blockU.length - 1) ws →
      (∀ w ∈ ws, w.length ≤ blockU.length - 1) →
      ws.length ≤ steps →
      ((List.replicate steps true).foldl
        (fun acc _ => scanFixedStep blockU target acc)
        (pairWord rem [found])) =
      pairWord [] [found || ws.any (fun w => encodeFixedLen (blockU.length - 1) w == target)] := by
  intro steps
  induction steps with
  | zero =>
      intro rem found ws hrem _ hws
      have hnil : ws = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hws)
      subst hnil; subst hrem
      simp [encodeFixedTable]
  | succ steps ih =>
      intro rem found ws hrem hlen hws
      rw [List.replicate_succ, List.foldl_cons]
      cases ws with
      | nil =>
          subst hrem
          have h1 : scanFixedStep blockU target (pairWord (encodeFixedTable (blockU.length - 1) []) [found]) =
              pairWord [] [found] := by
            simp [scanFixedStep, encodeFixedTable, fstWord_pairWord]
          rw [h1]
          have hnil := ih [] found [] rfl (by simp) (Nat.zero_le _)
          simpa [encodeFixedTable] using hnil
      | cons w ws' =>
          subst hrem
          have hwLen : (encodeFixedLen (blockU.length - 1) w).length = blockU.length := by
            have := encodeFixedLen_length (hlen w (List.mem_cons_self ..))
            omega
          have hne : (encodeFixedLen (blockU.length - 1) w ++
              encodeFixedTable (blockU.length - 1) ws').isEmpty = false := by
            rw [List.isEmpty_eq_false_iff_exists_mem]
            have hlenPos : 0 < (encodeFixedLen (blockU.length - 1) w ++
                encodeFixedTable (blockU.length - 1) ws').length := by
              rw [List.length_append, hwLen]; omega
            cases hL : encodeFixedLen (blockU.length - 1) w ++
                encodeFixedTable (blockU.length - 1) ws' with
            | nil => rw [hL] at hlenPos; simp at hlenPos
            | cons a as => exact ⟨a, List.mem_cons_self ..⟩
          have hstep : scanFixedStep blockU target
              (pairWord (encodeFixedTable (blockU.length - 1) (w :: ws')) [found]) =
              pairWord (encodeFixedTable (blockU.length - 1) ws')
                [found || (encodeFixedLen (blockU.length - 1) w == target)] := by
            simp only [scanFixedStep, encodeFixedTable, fstWord_pairWord, sndWord_pairWord,
              List.headD_cons, hne, Bool.false_eq_true, ↓reduceIte, takeUnary_eq, dropUnary_eq]
            rw [List.take_left' hwLen, List.drop_left' hwLen]
          rw [hstep]
          have hnext := ih (encodeFixedTable (blockU.length - 1) ws')
            (found || (encodeFixedLen (blockU.length - 1) w == target)) ws' rfl
            (fun u hu => hlen u (List.mem_cons_of_mem _ hu)) (by simp at hws; omega)
          rw [hnext]
          simp [Bool.or_assoc]

/-- Exact correctness of `scanFixedTable` against `encodeCensusTable S m` on every `q` of
length `≤ m`. -/
theorem scanFixedTable_encodeCensusTable {S : Lang} {m : Nat} {q : Word} (hq : q.length ≤ m) :
    scanFixedTable (List.replicate (m + 1) true) (encodeFixedLen m q) (encodeCensusTable S m) =
      S q := by
  unfold scanFixedTable encodeCensusTable
  set blockU := List.replicate (m + 1) true
  set ws := (wordsUpTo m).filter S
  have hpos : 0 < blockU.length := by simp [blockU]
  have hbl : blockU.length - 1 = m := by simp [blockU]
  have hwsLen : ∀ w ∈ ws, w.length ≤ blockU.length - 1 := fun w hw => by
    rw [hbl]; exact (mem_wordsUpTo_iff m w).mp (List.mem_filter.mp hw).1
  have hsteps : ws.length ≤ (encodeFixedTable m ws).length := by
    rw [encodeFixedTable_length m ws (fun w hw => (mem_wordsUpTo_iff m w).mp (List.mem_filter.mp hw).1)]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos m)
  have hfold_const : ∀ (xs : Word) (init : Word) (f : Word → Word),
      xs.foldl (fun a _ => f a) init = (List.replicate xs.length true).foldl (fun a _ => f a) init := by
    intro xs; induction xs with
    | nil => intro init f; rfl
    | cons _ xs ih => intro init f; simp [List.foldl_cons, List.replicate_succ, ih]
  rw [hfold_const]
  have hspec := scanFixedTable_fold_spec blockU (encodeFixedLen m q) hpos
    (encodeFixedTable m ws).length (encodeFixedTable m ws) false ws (by rw [hbl]) hwsLen hsteps
  rw [hspec, sndWord_pairWord, List.headD_cons, Bool.false_or, hbl]
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, hw, heq⟩
    have hweq : w = q := encodeFixedLen_inj (beq_iff_eq.mp heq)
    subst hweq
    exact (List.mem_filter.mp hw).2
  · intro hSq
    refine ⟨q, List.mem_filter.mpr ⟨(mem_wordsUpTo_iff m q).mpr hq, hSq⟩, beq_self_eq_true _⟩

/-- `CorePolyTimeFn` closure for `scanFixedTable`. -/
theorem core_scanFixedTable {bFn tFn tblFn : Word → Word}
    (hb : CorePolyTimeFn bFn) (ht : CorePolyTimeFn tFn) (htbl : CorePolyTimeFn tblFn) :
    CorePolyTimeFn (fun u => [scanFixedTable (bFn u) (tFn u) (tblFn u)]) := by
  obtain ⟨cT, kT, hlenT⟩ := polyWordFn_length_bound ((polyWordFn_iff_corePolyTimeFn _).mpr htbl)
  let stepFn (_ : Bool) (acc u : Word) : Word :=
    let rem := fstWord acc
    let found := (sndWord acc).headD false
    if rem.isEmpty then acc
    else pairWord (dropUnary (bFn u) rem) [found || (takeUnary (bFn u) rem == tFn u)]
  have hstepC : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hu := core_snd_of core_snd
    have hrem := core_fst_of hacc
    have hfound := core_headD_false (core_snd_of hacc)
    have hbU := core_comp hb hu
    have htU := core_comp ht hu
    have hhit := core_eq (core_takeUnary hbU hrem) htU
    exact core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_dropUnary hbU hrem) (core_orBool hfound hhit))
  have hloop := core_loopBits_bounded htbl (core_pair htbl (core_const [false])) hstepC
    (fun u acc => (fstWord acc).length ≤ (tblFn u).length ∧ (sndWord acc).length ≤ 1 ∧
      acc = pairWord (fstWord acc) (sndWord acc))
    (2 * cT + 4) kT
    (fun u => ⟨by simp [fstWord_pairWord], by simp [sndWord_pairWord], by simp [fstWord_pairWord, sndWord_pairWord]⟩)
    (fun u _ acc ⟨hrem, hfd, hEq⟩ => by
      have hlenAcc : acc.length ≤ (2 * cT + 4) * (u.length + 1) ^ kT := by
        rw [hEq, pairWord_length]
        have h1 : 1 ≤ (u.length + 1) ^ kT := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have htB := hlenT u
        nlinarith
      refine ⟨hlenAcc, ?_⟩
      dsimp only [stepFn]
      split_ifs with he
      · exact ⟨hrem, hfd, hEq⟩
      · refine ⟨?_, ?_, ?_⟩
        · rw [fstWord_pairWord, dropUnary_eq, List.length_drop]; omega
        · simp [sndWord_pairWord]
        · simp [fstWord_pairWord, sndWord_pairWord])
  exact (core_headD_false (core_snd_of hloop)).of_eq fun _ => rfl

/-- **Census-to-Advice Encoding Theorem (`bh95_low_density_turing_to_advice`):**
If `A ≤_T^p S` via an `OracleWordProg` with query/state-length bound `p(n) = cm * (n + 1) ^ km`
and `S` satisfies the census bound `|S ∩ {0,1}^{≤ n}| ≤ f n`, then `A` belongs to
`P / (f (p n) * (p n + 1))`. -/
theorem bh95_low_density_turing_to_advice {A S : Lang} {f : Nat → Nat}
    {M : OracleWordProg} (hW : PolyOracleWitness M)
    {cq kq cm km cf kf : Nat}
    (hred : ∀ x : Word,
      evalOracleWordProg M S
        (cq * (x.length + 1) ^ kq)
        (cm * (x.length + 1) ^ km)
        (cf * (x.length + 1) ^ kf) x = some [A x])
    (hS : IsDensityBounded f S) :
    InPAdvice (fun n => f (cm * (n + 1) ^ km) * (cm * (n + 1) ^ km + 1)) A := by
  let p (n : Nat) : Nat := cm * (n + 1) ^ km
  -- Include the input length `n` only implicitly via a fixed-width oracle simulator parameterized
  -- by `pairWord (List.replicate (p n) true) (encodeCensusTable S (p n))`? Wait: we want exact
  -- advice length `≤ f (p n) * (p n + 1)` with ZERO extra bits for `p n`!
  -- Notice `dec (pairWord x a)` ALREADY HAS `x`, so `dec` computes `p x.length` itself!
  let simDec : Word → Word := fun u =>
    let x := fstWord u
    let a := sndWord u
    let mU := List.replicate (p x.length) true
    let blockU := true :: mU
    let numQU := List.replicate (cq * (x.length + 1) ^ kq) true
    let clamp (st : Word) : Word := if unaryLe st mU then st else []
    let simQ (q : Word) : Bool :=
      let padZ := List.replicate (dropUnary q mU).length false
      let encQ := q ++ true :: padZ
      scanFixedTable blockU encQ a
    let step (_ : Bool) (st : Word) : Word :=
      let q := hW.queryFn st
      if unaryLe q mU then
        clamp (hW.stepFn (pairWord st [simQ q]))
      else []
    hW.outFn (numQU.foldl (fun st bit => step bit st) (clamp (hW.initFn x)))
  have hI : CorePolyTimeFn hW.initFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.initProg, hW.init_poly⟩
  have hQ : CorePolyTimeFn hW.queryFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.queryProg, hW.query_poly⟩
  have hSfn : CorePolyTimeFn hW.stepFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.stepProg, hW.step_poly⟩
  have hO : CorePolyTimeFn hW.outFn := (polyWordFn_iff_corePolyTimeFn _).mp ⟨M.outProg, hW.out_poly⟩
  have hmU_C : CorePolyTimeFn (fun u => List.replicate (p (fstWord u).length) true) :=
    core_unaryPolyPlusOne cm km core_fst
  have hnumQ_C : CorePolyTimeFn (fun u => List.replicate (cq * ((fstWord u).length + 1) ^ kq) true) :=
    core_unaryPolyPlusOne cq kq core_fst
  have hinitC : CorePolyTimeFn (fun u =>
      if unaryLe (hW.initFn (fstWord u)) (List.replicate (p (fstWord u).length) true)
      then hW.initFn (fstWord u) else []) :=
    core_iteBool (core_unaryLe (core_comp hI core_fst) hmU_C) (core_comp hI core_fst) (core_const [])
  have hstepC : CorePolyTimeFn (fun p0 =>
      let st := fstWord (sndWord p0)
      let u := sndWord (sndWord p0)
      let x := fstWord u
      let a := sndWord u
      let mU := List.replicate (p x.length) true
      let q := hW.queryFn st
      if unaryLe q mU then
        let padZ := List.replicate (dropUnary q mU).length false
        let encQ := q ++ true :: padZ
        let st' := hW.stepFn (pairWord st [scanFixedTable (true :: mU) encQ a])
        if unaryLe st' mU then st' else []
      else []) := by
    have hst := core_fst_of core_snd
    have hu := core_snd_of core_snd
    have hx := core_fst_of hu
    have ha := core_snd_of hu
    have hmU := core_unaryPolyPlusOne cm km hx
    have hq := core_comp hQ hst
    have hpadZ := core_zeroRep (core_dropUnary hq hmU)
    have hencQ := core_append hq (core_consBit_of hpadZ true)
    have hscan := core_scanFixedTable (core_consBit_of hmU true) hencQ ha
    have hst' := core_comp hSfn (core_pair hst hscan)
    exact core_iteBool (core_unaryLe hq hmU)
      (core_iteBool (core_unaryLe hst' hmU) hst' (core_const [])) (core_const [])
  have hloopC : CorePolyTimeFn (fun u =>
      (List.replicate (cq * ((fstWord u).length + 1) ^ kq) true).foldl
        (fun st _ =>
          let x := fstWord u
          let a := sndWord u
          let mU := List.replicate (p x.length) true
          let q := hW.queryFn st
          if unaryLe q mU then
            let padZ := List.replicate (dropUnary q mU).length false
            let encQ := q ++ true :: padZ
            let st' := hW.stepFn (pairWord st [scanFixedTable (true :: mU) encQ a])
            if unaryLe st' mU then st' else []
          else [])
        (if unaryLe (hW.initFn (fstWord u)) (List.replicate (p (fstWord u).length) true)
         then hW.initFn (fstWord u) else [])) := by
    refine core_loopBits_bounded hnumQ_C hinitC hstepC
      (fun u st => st.length ≤ p (fstWord u).length) cm km ?_ ?_
    · intro u
      split_ifs with h
      · rw [unaryLe_eq, List.length_replicate] at h; exact of_decide_eq_true h
      · exact Nat.zero_le _
    · intro u _ st hst
      have hfu : (fstWord u).length ≤ u.length := fstWord_length_le u
      have hpow : ((fstWord u).length + 1) ^ km ≤ (u.length + 1) ^ km :=
        Nat.pow_le_pow_left (Nat.add_le_add_right hfu 1) km
      refine ⟨Nat.le_trans hst (Nat.mul_le_mul_left cm hpow), ?_⟩
      dsimp only
      split_ifs with h1 h2
      · rw [unaryLe_eq, List.length_replicate] at h2; exact of_decide_eq_true h2
      · exact Nat.zero_le _
      · exact Nat.zero_le _
  have hdecC : CorePolyTimeFn simDec := core_comp hO hloopC
  refine ⟨simDec, fun n => encodeCensusTable S (p n),
    (polyWordFn_iff_corePolyTimeFn simDec).mpr hdecC,
    fun n => encodeCensusTable_length_le hS (p n), fun x => ?_⟩
  have hEvalEq : ∀ {pr : WordProg} {fn : Word → Word} {f1 f2 : Nat} {u v : Word},
      evalWordProg pr f1 u = some v → evalWordProg pr f2 u = some (fn u) → v = fn u := by
    intro pr fn f1 f2 u v h1 h2
    have hm1 := evalWordProg_mono (le_max_left f1 f2) h1
    have hm2 := evalWordProg_mono (le_max_right f1 f2) h2
    rw [hm1] at hm2
    exact Option.some.inj hm2
  have hxRun := hred x
  unfold evalOracleWordProg at hxRun
  cases hi0 : evalWordProg M.initProg (cf * (x.length + 1) ^ kf) x with
  | none => simp [hi0] at hxRun
  | some st0 =>
      simp only [hi0] at hxRun
      obtain ⟨cI, kI, hpI⟩ := hW.init_poly
      have hst0_eq : st0 = hW.initFn x := hEvalEq hi0 (hpI x)
      cases hlp : evalOracleLoop M S (cm * (x.length + 1) ^ km) (cf * (x.length + 1) ^ kf)
          (cq * (x.length + 1) ^ kq) st0 with
      | none => simp [hlp] at hxRun
      | some stF =>
          simp only [hlp] at hxRun
          obtain ⟨cO, kO, hpO⟩ := hW.out_poly
          have hout_eq : [A x] = hW.outFn stF := hEvalEq hxRun (hpO stF)
          have hst0_le : st0.length ≤ p x.length := by
            cases hq0 : cq * (x.length + 1) ^ kq with
            | zero =>
                rw [hq0] at hlp; unfold evalOracleLoop at hlp
                split_ifs at hlp with hle
                · exact hle
            | succ _ =>
                rw [hq0] at hlp; unfold evalOracleLoop at hlp
                split_ifs at hlp with hle
                · exact hle
          have hsimQ : ∀ q : Word, q.length ≤ p x.length →
              scanFixedTable (true :: List.replicate (p x.length) true)
                (q ++ true :: List.replicate
                  (dropUnary q (List.replicate (p x.length) true)).length false)
                (encodeCensusTable S (p x.length)) = S q := by
            intro q hq
            have hdropLen :
                (dropUnary q (List.replicate (p x.length) true)).length = p x.length - q.length := by
              rw [dropUnary_eq, List.length_drop, List.length_replicate]
            rw [hdropLen]
            have hrep : true :: List.replicate (p x.length) true =
                List.replicate (p x.length + 1) true := by
              simp [List.replicate_succ]
            rw [hrep]
            exact scanFixedTable_encodeCensusTable hq
          let stepSim (s : Word) : Word :=
            let mU := List.replicate (p x.length) true
            let q := hW.queryFn s
            if unaryLe q mU then
              let padZ := List.replicate (dropUnary q mU).length false
              let encQ := q ++ true :: padZ
              let tbl := encodeCensusTable S (p x.length)
              let st' := hW.stepFn (pairWord s [scanFixedTable (true :: mU) encQ tbl])
              if unaryLe st' mU then st' else []
            else []
          have hfoldEq : ∀ (k : Nat) (st : Word),
              evalOracleLoop M S (p x.length) (cf * (x.length + 1) ^ kf) k st = some stF →
              (List.replicate k true).foldl (fun s _ => stepSim s) st = stF := by
            intro k; induction k with
            | zero =>
                intro st h; unfold evalOracleLoop at h
                split_ifs at h with hle
                · exact Option.some.inj h
            | succ k ih =>
                intro st h; unfold evalOracleLoop at h
                split_ifs at h with hle
                · cases hq : evalWordProg M.queryProg (cf * (x.length + 1) ^ kf) st with
                  | none => simp [hq] at h
                  | some q =>
                      simp only [hq] at h
                      split_ifs at h with hql
                      · cases hs : evalWordProg M.stepProg (cf * (x.length + 1) ^ kf)
                            (pairWord st [S q]) with
                        | none => simp [hs] at h
                        | some st' =>
                            simp only [hs] at h
                            obtain ⟨cQ, kQ, hpQ⟩ := hW.query_poly
                            obtain ⟨cS, kS, hpS⟩ := hW.step_poly
                            have hq_eq : q = hW.queryFn st := hEvalEq hq (hpQ st)
                            have hs_eq : st' = hW.stepFn (pairWord st [S q]) :=
                              hEvalEq hs (hpS (pairWord st [S q]))
                            have hst'_le : st'.length ≤ p x.length := by
                              cases k with
                              | zero =>
                                  unfold evalOracleLoop at h
                                  split_ifs at h with hle'
                                  · exact hle'
                              | succ _ =>
                                  unfold evalOracleLoop at h
                                  split_ifs at h with hle'
                                  · exact hle'
                            rw [List.replicate_succ, List.foldl_cons]
                            have hstep1 : stepSim st = st' := by
                              dsimp only [stepSim]
                              simp only [← hq_eq, unaryLe_eq, List.length_replicate,
                                decide_eq_true hql, ↓reduceIte, hsimQ q hql, ← hs_eq,
                                decide_eq_true hst'_le]
                            rw [hstep1]
                            exact ih st' h
          have hcl0 : (if unaryLe (hW.initFn x) (List.replicate (p x.length) true)
              then hW.initFn x else []) = st0 := by
            simp only [← hst0_eq, unaryLe_eq, List.length_replicate, decide_eq_true hst0_le,
              ↓reduceIte]
          dsimp only [simDec]
          simp only [fstWord_pairWord, sndWord_pairWord]
          change hW.outFn ((List.replicate (cq * (x.length + 1) ^ kq) true).foldl
            (fun s _ => stepSim s)
            (if unaryLe (hW.initFn x) (List.replicate (p x.length) true)
             then hW.initFn x else [])) = [A x]
          rw [hcl0, hfoldEq _ st0 hlp, ← hout_eq]

/-! ## Section 8: Super-Sparse Compression into `O(log log n) ⊆ O(log n)` Advice Bits -/

/-- Exact halving predicate and length-halver on words: keeps every second bit (length `w.length / 2`)
and tracks whether `w.length` is even. -/
def halveWord (w : Word) : Word :=
  (fstWord (w.foldl (fun acc _ =>
    let out := fstWord acc
    let par := (sndWord acc).headD false
    if par then pairWord (true :: out) [false] else pairWord out [true])
    (pairWord [] [false])))

/-- Check whether `w.length` is even. -/
def isEvenLen (w : Word) : Bool :=
  !(sndWord (w.foldl (fun acc _ =>
    let out := fstWord acc
    let par := (sndWord acc).headD false
    if par then pairWord (true :: out) [false] else pairWord out [true])
    (pairWord [] [false]))).headD false

private theorem halveFold_spec :
    ∀ (w out : Word) (par : Bool),
      w.foldl (fun acc _ =>
        let o := fstWord acc
        let p := (sndWord acc).headD false
        if p then pairWord (true :: o) [false] else pairWord o [true])
        (pairWord out [par]) =
      pairWord (List.replicate ((w.length + if par then 1 else 0) / 2) true ++ out)
        [if (w.length + if par then 1 else 0) % 2 = 1 then true else false] := by
  intro w; induction w with
  | nil =>
      intro out par
      cases par <;> simp
  | cons _ ws ih =>
      intro out par
      rw [List.foldl_cons]
      simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons]
      cases par
      · simp only [Bool.false_eq_true, ↓reduceIte, ih out true, List.length_cons, Nat.add_zero]
      · simp only [↓reduceIte, ih (true :: out) false, List.length_cons]
        have h1 : (ws.length + 1 + 1) / 2 = ws.length / 2 + 1 := by omega
        have h2 : (ws.length + 1 + 1) % 2 = ws.length % 2 := by omega
        rw [h1, h2, List.replicate_succ']
        simp [List.append_assoc]

/-- `halveWord w` equals `List.replicate (w.length / 2) true`. -/
theorem halveWord_eq (w : Word) : halveWord w = List.replicate (w.length / 2) true := by
  unfold halveWord
  rw [halveFold_spec w [] false]
  simp [fstWord_pairWord]

/-- `isEvenLen w = true` iff `w.length % 2 = 0`. -/
theorem isEvenLen_eq (w : Word) : isEvenLen w = decide (w.length % 2 = 0) := by
  unfold isEvenLen
  rw [halveFold_spec w [] false]
  simp only [sndWord_pairWord, List.headD_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  cases h : w.length % 2 with
  | zero => simp
  | succ k =>
      have hk : k = 0 := by have := Nat.mod_lt w.length (by decide : 0 < 2); omega
      subst hk; simp

/-- `CorePolyTimeFn` closure for `halveWord` and `isEvenLen` jointly. -/
private theorem core_halveFold {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u =>
      (f u).foldl (fun acc _ =>
        let o := fstWord acc
        let p := (sndWord acc).headD false
        if p then pairWord (true :: o) [false] else pairWord o [true])
        (pairWord [] [false])) := by
  obtain ⟨c, k, hlen⟩ := polyWordFn_length_bound ((polyWordFn_iff_corePolyTimeFn _).mpr hf)
  let stepFn (_ : Bool) (acc _ : Word) : Word :=
    let o := fstWord acc
    let p := (sndWord acc).headD false
    if p then pairWord (true :: o) [false] else pairWord o [true]
  -- Track remaining budget explicitly via `core_loopBits_bounded` with `(rem, out, par)`.
  let step2 (_ : Bool) (acc _ : Word) : Word :=
    let rem := fstWord acc
    let st := sndWord acc
    let o := fstWord st
    let p := (sndWord st).headD false
    if rem.isEmpty then acc
    else
      let st' := if p then pairWord (true :: o) [false] else pairWord o [true]
      pairWord rem.tail st'
  have hstep2 : CorePolyTimeFn (fun p0 =>
      step2 ((fstWord p0).headD false) (fstWord (sndWord p0)) (sndWord (sndWord p0))) := by
    have hacc := core_fst_of core_snd
    have hrem := core_fst_of hacc
    have hst := core_snd_of hacc
    have ho := core_fst_of hst
    have hp := core_headD_false (core_snd_of hst)
    have hst' := core_iteBool hp (core_pair (core_consBit_of ho true) (core_const [false]))
      (core_pair ho (core_const [true]))
    exact core_iteBool (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hst')
  have hloop := core_loopBits_bounded hf (core_pair hf (core_const (pairWord [] [false]))) hstep2
    (fun u acc => (fstWord acc).length + (fstWord (sndWord acc)).length ≤ (f u).length ∧
      (sndWord (sndWord acc)).length ≤ 1 ∧
      acc = pairWord (fstWord acc) (pairWord (fstWord (sndWord acc)) (sndWord (sndWord acc))))
    (6 * c + 12) k
    (fun u => ⟨by simp [fstWord_pairWord, sndWord_pairWord],
      by simp [sndWord_pairWord], by simp [fstWord_pairWord, sndWord_pairWord]⟩)
    (fun u _ acc ⟨hsum, hp1, hEq⟩ => by
      have hlenAcc : acc.length ≤ (6 * c + 12) * (u.length + 1) ^ k := by
        rw [hEq, pairWord_length, pairWord_length]
        have h1 : 1 ≤ (u.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hfu := hlen u
        nlinarith
      refine ⟨hlenAcc, ?_⟩
      dsimp only [step2]
      split_ifs with he hp
      · exact ⟨hsum, hp1, hEq⟩
      · have hpos : 0 < (fstWord acc).length := by
          cases h : fstWord acc with
          | nil => simp [h] at he
          | cons _ _ => simp
        refine ⟨?_, ?_, ?_⟩
        · simp only [fstWord_pairWord, sndWord_pairWord, List.length_tail, List.length_cons]; omega
        · simp [sndWord_pairWord]
        · simp [fstWord_pairWord, sndWord_pairWord]
      · refine ⟨?_, ?_, ?_⟩
        · simp only [fstWord_pairWord, sndWord_pairWord, List.length_tail]; omega
        · simp [sndWord_pairWord]
        · simp [fstWord_pairWord, sndWord_pairWord])
  refine (core_snd_of hloop).of_eq fun u => ?_
  have hsim : ∀ (xs rem st : Word), xs.length = rem.length →
      sndWord (xs.foldl (fun a b => step2 b a u) (pairWord rem st)) =
        xs.foldl (fun s _ =>
          let o := fstWord s
          let p := (sndWord s).headD false
          if p then pairWord (true :: o) [false] else pairWord o [true]) st := by
    intro xs; induction xs with
    | nil => intro rem st _; simp [sndWord_pairWord]
    | cons _ xs ih =>
        intro rem st hlenEq
        cases rem with
        | nil => simp at hlenEq
        | cons _ rem' =>
            rw [List.foldl_cons, List.foldl_cons]
            dsimp only [step2]
            simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
              ↓reduceIte, List.tail_cons]
            exact ih rem' _ (by simp at hlenEq; exact hlenEq)
  exact hsim (f u) (f u) (pairWord [] [false]) rfl

/-- `halveWord` lies in `CorePolyTimeFn`. -/
theorem core_halveWord {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => halveWord (f u)) :=
  core_fst_of (core_halveFold hf)

/-- `isEvenLen` lies in `CorePolyTimeFn`. -/
theorem core_isEvenLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [isEvenLen (f u)]) :=
  core_notBool (core_headD_false (core_snd_of (core_halveFold hf)))

/-- Single halving transition step for `exactLog2Pair`. -/
def exactLog2Step (acc : Word) : Word :=
  let ok := (fstWord acc).headD false
  let cur := fstWord (sndWord acc)
  let cnt := sndWord (sndWord acc)
  if !ok then acc
  else if cur.isEmpty then pairWord [false] (pairWord cur cnt)
  else if cur.tail.isEmpty then acc
  else if isEvenLen cur then pairWord [true] (pairWord (halveWord cur) (true :: cnt))
  else pairWord [false] (pairWord cur cnt)

/-- Exact power-of-two detector and unary logarithm: returns `pairWord [ok] (List.replicate e true)`
where `ok = true ↔ w.length = 2 ^ e`. -/
def exactLog2Pair (w : Word) : Word :=
  if w.isEmpty then pairWord [false] []
  else
    let fin := w.foldl (fun acc _ => exactLog2Step acc) (pairWord [true] (pairWord w []))
    pairWord (fstWord fin) (sndWord (sndWord fin))

private theorem exactLog2_step_false :
    ∀ (steps : Nat) (cur cnt : Word),
      (List.replicate steps true).foldl (fun acc _ => exactLog2Step acc)
        (pairWord [false] (pairWord cur cnt)) =
      pairWord [false] (pairWord cur cnt) := by
  intro steps; induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
      intro cur cnt
      rw [List.replicate_succ, List.foldl_cons]
      have h1 : exactLog2Step (pairWord [false] (pairWord cur cnt)) =
          pairWord [false] (pairWord cur cnt) := by
        simp [exactLog2Step, fstWord_pairWord]
      rw [h1]
      exact ih cur cnt

private theorem exactLog2_step_one :
    ∀ (steps : Nat) (b : Bool) (cnt : Word),
      (List.replicate steps true).foldl (fun acc _ => exactLog2Step acc)
        (pairWord [true] (pairWord [b] cnt)) =
      pairWord [true] (pairWord [b] cnt) := by
  intro steps; induction steps with
  | zero => intro _ _; rfl
  | succ steps ih =>
      intro b cnt
      rw [List.replicate_succ, List.foldl_cons]
      have h1 : exactLog2Step (pairWord [true] (pairWord [b] cnt)) =
          pairWord [true] (pairWord [b] cnt) := by
        simp [exactLog2Step, fstWord_pairWord, sndWord_pairWord]
      rw [h1]
      exact ih b cnt

private theorem exactLog2_iter_spec :
    ∀ (steps : Nat) (cur cnt : Word), 1 ≤ cur.length → cur.length ≤ steps + 1 →
      let fin := (List.replicate steps true).foldl (fun acc _ => exactLog2Step acc)
        (pairWord [true] (pairWord cur cnt))
      ((fstWord fin).headD false = true ↔ ∃ e : Nat, cur.length = 2 ^ e) ∧
      (∀ e : Nat, cur.length = 2 ^ e →
        (sndWord (sndWord fin)).length = cnt.length + e) := by
  intro steps
  induction steps with
  | zero =>
      intro cur cnt hpos hle
      have h1 : cur.length = 1 := by omega
      rcases cur with _ | ⟨b, _ | ⟨_, _⟩⟩
      · simp at h1
      · simp only [List.replicate_zero, List.foldl_nil, fstWord_pairWord, sndWord_pairWord,
          List.headD_cons, List.length_singleton, true_iff]
        refine ⟨⟨0, rfl⟩, fun e he => ?_⟩
        cases e with
        | zero => simp
        | succ e =>
            have : 2 ≤ 2 ^ (e + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow e 2 (by decide); omega
            omega
      · simp at h1
  | succ steps ih =>
      intro cur cnt hpos hle
      dsimp only
      rw [List.replicate_succ, List.foldl_cons]
      rcases cur with _ | ⟨b, _ | ⟨b', rest⟩⟩
      · simp at hpos
      · have h1 : exactLog2Step (pairWord [true] (pairWord [b] cnt)) =
            pairWord [true] (pairWord [b] cnt) := by
          simp [exactLog2Step, fstWord_pairWord, sndWord_pairWord]
        rw [h1, exactLog2_step_one]
        simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.length_singleton, true_iff]
        refine ⟨⟨0, rfl⟩, fun e he => ?_⟩
        cases e with
        | zero => simp
        | succ e =>
            have : 2 ≤ 2 ^ (e + 1) := by rw [Nat.pow_succ]; have := Nat.one_le_pow e 2 (by decide); omega
            omega
      · set w := b :: b' :: rest
        have hwLen : 2 ≤ w.length := by simp [w]
        have hwNe : w.isEmpty = false := rfl
        have hwtNe : w.tail.isEmpty = false := rfl
        by_cases hev : w.length % 2 = 0
        · have hstep : exactLog2Step (pairWord [true] (pairWord w cnt)) =
              pairWord [true] (pairWord (halveWord w) (true :: cnt)) := by
            simp [exactLog2Step, fstWord_pairWord, sndWord_pairWord, hwNe, hwtNe,
              isEvenLen_eq, decide_eq_true hev]
          rw [hstep]
          have hhalf_pos : 1 ≤ (halveWord w).length := by
            rw [halveWord_eq, List.length_replicate]; omega
          have hhalf_le : (halveWord w).length ≤ steps + 1 := by
            rw [halveWord_eq, List.length_replicate]; omega
          obtain ⟨hiff, hcnt⟩ := ih (halveWord w) (true :: cnt) hhalf_pos hhalf_le
          refine ⟨hiff.trans ?_, fun e he => ?_⟩
          · constructor
            · rintro ⟨e, he⟩
              rw [halveWord_eq, List.length_replicate] at he
              exact ⟨e + 1, by rw [Nat.pow_succ]; omega⟩
            · rintro ⟨e, he⟩
              cases e with
              | zero => simp at he; omega
              | succ e =>
                  refine ⟨e, ?_⟩
                  rw [halveWord_eq, List.length_replicate]
                  rw [Nat.pow_succ] at he; omega
          · cases e with
            | zero => simp at he; omega
            | succ e =>
                have hh : (halveWord w).length = 2 ^ e := by
                  rw [halveWord_eq, List.length_replicate]
                  rw [Nat.pow_succ] at he; omega
                have hc := hcnt e hh
                simp only [List.length_cons] at hc
                omega
        · have hstep : exactLog2Step (pairWord [true] (pairWord w cnt)) =
              pairWord [false] (pairWord w cnt) := by
            simp [exactLog2Step, fstWord_pairWord, sndWord_pairWord, hwNe, hwtNe,
              isEvenLen_eq, decide_eq_false hev]
          rw [hstep, exactLog2_step_false]
          simp only [fstWord_pairWord, List.headD_cons, Bool.false_eq_true, false_iff, not_exists]
          refine ⟨fun e he => ?_, fun e he => ?_⟩
          · cases e with
            | zero => simp at he; omega
            | succ e => rw [Nat.pow_succ] at he; omega
          · cases e with
            | zero => simp at he; omega
            | succ e => rw [Nat.pow_succ] at he; omega

/-- Exact specification of `exactLog2Pair`: its first bit is `true` iff `w.length = 2 ^ e` for
some `e`, in which case its second component has exact length `e`. -/
theorem exactLog2Pair_spec (w : Word) :
    ((fstWord (exactLog2Pair w)).headD false = true ↔ ∃ e : Nat, w.length = 2 ^ e) ∧
    (∀ e : Nat, w.length = 2 ^ e → (sndWord (exactLog2Pair w)).length = e) := by
  unfold exactLog2Pair
  cases w with
  | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte, fstWord_pairWord, List.headD_cons,
        Bool.false_eq_true, false_iff, not_exists, List.length_nil]
      refine ⟨fun e he => ?_, fun e he => ?_⟩
      · have := Nat.one_le_pow e 2 (by decide); omega
      · have := Nat.one_le_pow e 2 (by decide); omega
  | cons b bs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
        sndWord_pairWord]
      have hfold_const : ∀ (xs : Word) (init : Word) (f : Word → Word),
          xs.foldl (fun a _ => f a) init = (List.replicate xs.length true).foldl (fun a _ => f a) init := by
        intro xs; induction xs with
        | nil => intro init f; rfl
        | cons _ xs ih => intro init f; simp [List.foldl_cons, List.replicate_succ, ih]
      rw [hfold_const]
      have hspec := exactLog2_iter_spec (b :: bs).length (b :: bs) [] (by simp) (by simp)
      simpa using hspec

/-- `exactLog2Pair` lies in `CorePolyTimeFn`. -/
theorem core_exactLog2Pair {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => exactLog2Pair (f u)) := by
  obtain ⟨c, k, hlen⟩ := polyWordFn_length_bound ((polyWordFn_iff_corePolyTimeFn _).mpr hf)
  let stepFn (_ : Bool) (acc _ : Word) : Word :=
    let ok := (fstWord acc).headD false
    let cur := fstWord (sndWord acc)
    let cnt := sndWord (sndWord acc)
    if !ok then acc
    else if cur.isEmpty then pairWord [false] (pairWord cur cnt)
    else if cur.tail.isEmpty then acc
    else if isEvenLen cur then pairWord [true] (pairWord (halveWord cur) (true :: cnt))
    else pairWord [false] (pairWord cur cnt)
  have hstepC : CorePolyTimeFn (fun p0 =>
      stepFn ((fstWord p0).headD false) (fstWord (sndWord p0)) (sndWord (sndWord p0))) := by
    have hacc := core_fst_of core_snd
    have hok := core_headD_false (core_fst_of hacc)
    have hcur := core_fst_of (core_snd_of hacc)
    have hcnt := core_snd_of (core_snd_of hacc)
    have hfail := core_pair (core_const [false]) (core_pair hcur hcnt)
    have hhalve := core_pair (core_const [true])
      (core_pair (core_halveWord hcur) (core_consBit_of hcnt true))
    exact core_iteBool (core_notBool hok) hacc
      (core_iteBool (core_isNil_of hcur) hfail
        (core_iteBool (core_isNil_of (core_tailW_of hcur)) hacc
          (core_iteBool (core_isEvenLen hcur) hhalve hfail)))
  have hloop := core_loopBits_bounded hf (core_pair (core_const [true]) (core_pair hf (core_const []))) hstepC
    (fun u acc => (fstWord acc).length ≤ 1 ∧
      (fstWord (sndWord acc)).length + (sndWord (sndWord acc)).length ≤ (f u).length ∧
      acc = pairWord (fstWord acc) (pairWord (fstWord (sndWord acc)) (sndWord (sndWord acc))))
    (6 * c + 12) k
    (fun u => ⟨by simp [fstWord_pairWord], by simp [fstWord_pairWord, sndWord_pairWord],
      by simp [fstWord_pairWord, sndWord_pairWord]⟩)
    (fun u _ acc ⟨hok, hsum, hEq⟩ => by
      have hlenAcc : acc.length ≤ (6 * c + 12) * (u.length + 1) ^ k := by
        rw [hEq, pairWord_length, pairWord_length]
        have h1 : 1 ≤ (u.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hfu := hlen u
        nlinarith
      refine ⟨hlenAcc, ?_⟩
      dsimp only [stepFn]
      split_ifs with h1 h2 h3 h4
      · exact ⟨hok, hsum, hEq⟩
      · exact ⟨by simp [fstWord_pairWord], by simpa [fstWord_pairWord, sndWord_pairWord] using hsum,
          by simp [fstWord_pairWord, sndWord_pairWord]⟩
      · exact ⟨hok, hsum, hEq⟩
      · refine ⟨by simp [fstWord_pairWord], ?_, by simp [fstWord_pairWord, sndWord_pairWord]⟩
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_cons, halveWord_eq,
          List.length_replicate]
        have hge2 : 2 ≤ (fstWord (sndWord acc)).length := by
          rcases hcur : fstWord (sndWord acc) with _ | ⟨_, _ | ⟨_, _⟩⟩
          · simp [hcur] at h2
          · simp [hcur] at h3
          · simp
        omega
      · exact ⟨by simp [fstWord_pairWord], by simpa [fstWord_pairWord, sndWord_pairWord] using hsum,
          by simp [fstWord_pairWord, sndWord_pairWord]⟩)
  exact (core_iteBool (core_isNil_of hf) (core_const (pairWord [false] []))
    (core_pair (core_fst_of hloop) (core_snd_of (core_snd_of hloop)))).of_eq fun _ => rfl

/-- Compressed `O(log log m)`-bit advice table for a super-sparse tally set `S ⊆ {1^{2^{2^k}}}`
covering all queries up to length `m`: bit `k` stores `S (1^{2^{2^k}})`. -/
def superSparseAdvice (S : Lang) (m : Nat) : Word :=
  (List.range (Nat.log2 (Nat.log2 (m + 2)) + 1)).map
    (fun k => S (List.replicate (tower2 k) true))

/-- Bit-length of `superSparseAdvice S m` is exactly `Nat.log2 (Nat.log2 (m + 2)) + 1`. -/
@[simp] theorem superSparseAdvice_length (S : Lang) (m : Nat) :
    (superSparseAdvice S m).length = Nat.log2 (Nat.log2 (m + 2)) + 1 := by
  simp [superSparseAdvice]

/-- Polynomial-time oracle simulator for a super-sparse set using `superSparseAdvice`: checks
that `q` is all `true` bits of length `2 ^ (2 ^ k)` by applying `exactLog2Pair` twice, then
reads bit `k` from `a`. -/
def simSuperSparseOracle (a q : Word) : Bool :=
  if allTrue q then
    let p1 := exactLog2Pair q
    if (fstWord p1).headD false then
      let p2 := exactLog2Pair (sndWord p1)
      if (fstWord p2).headD false then
        (dropUnary (sndWord p2) a).headD false
      else false
    else false
  else false

/-- `simSuperSparseOracle` agrees with `S q` on every query `q` of length `≤ m` whenever
`IsSuperSparse S`. -/
theorem simSuperSparseOracle_spec {S : Lang} (hS : IsSuperSparse S) {m : Nat} {q : Word}
    (hq : q.length ≤ m) :
    simSuperSparseOracle (superSparseAdvice S m) q = S q := by
  unfold simSuperSparseOracle
  by_cases hall : allTrue q = true
  · simp only [hall, ↓reduceIte]
    have hqRep : q = List.replicate q.length true := (allTrue_iff_eq_replicate q).mp hall
    obtain ⟨h1_iff, h1_len⟩ := exactLog2Pair_spec q
    by_cases h1 : (fstWord (exactLog2Pair q)).headD false = true
    · simp only [h1, ↓reduceIte]
      obtain ⟨e, he⟩ := h1_iff.mp h1
      have heLen : (sndWord (exactLog2Pair q)).length = e := h1_len e he
      obtain ⟨h2_iff, h2_len⟩ := exactLog2Pair_spec (sndWord (exactLog2Pair q))
      by_cases h2 : (fstWord (exactLog2Pair (sndWord (exactLog2Pair q)))).headD false = true
      · simp only [h2, ↓reduceIte]
        obtain ⟨k, hk⟩ := h2_iff.mp h2
        have hkLen : (sndWord (exactLog2Pair (sndWord (exactLog2Pair q)))).length = k := h2_len k hk
        have hqTower : q.length = tower2 k := by
          unfold tower2; rw [he, ← heLen, hk]
        have hkLt : k < Nat.log2 (Nat.log2 (m + 2)) + 1 :=
          Nat.lt_succ_of_le (le_log2_log2_of_tower2_le (hqTower ▸ hq))
        rw [dropUnary_eq, hkLen]
        have hget : ((superSparseAdvice S m).drop k).headD false =
            S (List.replicate (tower2 k) true) := by
          unfold superSparseAdvice
          rw [List.headD_eq_head?, List.head?_drop, List.getElem?_map, List.getElem?_range hkLt]
          simp
        rw [hget, ← hqTower, ← hqRep]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        symm
        cases hSq : S q with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨k, hk⟩ := hS q hSq
            have hqT : q.length = 2 ^ (2 ^ k) := by rw [hk, List.length_replicate]; rfl
            have heEq : e = 2 ^ k := Nat.pow_right_injective (by decide : 1 < 2) (he.symm.trans hqT)
            exact h2 (h2_iff.mpr ⟨k, heLen.trans heEq⟩)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      symm
      cases hSq : S q with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨k, hk⟩ := hS q hSq
          exact h1 (h1_iff.mpr ⟨2 ^ k, by rw [hk, List.length_replicate]; rfl⟩)
  · simp only [hall, Bool.false_eq_true, ↓reduceIte]
    symm
    cases hSq : S q with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨k, hk⟩ := hS q hSq
        have hallT : allTrue q = true := (allTrue_iff_eq_replicate q).mpr (by rw [hk, List.length_replicate])
        exact hall hallT

/-- `simSuperSparseOracle` lies in `CorePolyTimeFn`. -/
theorem core_simSuperSparseOracle :
    CorePolyTimeFn (fun u => [simSuperSparseOracle (fstWord u) (sndWord u)]) := by
  have ha := core_fst
  have hq := core_snd
  have hp1 := core_exactLog2Pair hq
  have hp2 := core_exactLog2Pair (core_snd_of hp1)
  have hbit := core_headD_false (core_dropUnary (core_snd_of hp2) ha)
  exact (core_iteBool (core_allTrue hq)
    (core_iteBool (core_headD_false (core_fst_of hp1))
      (core_iteBool (core_headD_false (core_fst_of hp2)) hbit (core_const [false]))
      (core_const [false]))
    (core_const [false])).of_eq fun u => by
      dsimp only [simSuperSparseOracle]
      split_ifs <;> rfl

/-- Elementary logarithm bound: `Nat.log2 (cm * (n + 1) ^ km + 2) ≤ (km + 1) * Nat.log2 (n + 2) +
(Nat.log2 (cm + 2) + km + 3)`. -/
theorem log2_poly_bound (cm km n : Nat) :
    Nat.log2 (cm * (n + 1) ^ km + 2) ≤
      (km + 1) * Nat.log2 (n + 2) + (Nat.log2 (cm + 2) + km + 3) := by
  have hlt1 : n + 1 < 2 ^ (Nat.log2 (n + 2) + 1) :=
    Nat.lt_of_le_of_lt (by omega) (Nat.lt_log2_self)
  have hlt2 : cm + 2 < 2 ^ (Nat.log2 (cm + 2) + 1) := Nat.lt_log2_self
  have hpow : (n + 1) ^ km ≤ (2 ^ (Nat.log2 (n + 2) + 1)) ^ km :=
    Nat.pow_le_pow_left (Nat.le_of_lt hlt1) km
  have hcm_le : cm + 2 ≤ 2 ^ (Nat.log2 (cm + 2) + 1) := Nat.le_of_lt hlt2
  have h1 : 1 ≤ (2 ^ (Nat.log2 (n + 2) + 1)) ^ km :=
    Nat.one_le_pow _ _ (Nat.pow_pos (by decide))
  have hbound : cm * (n + 1) ^ km + 2 <
      2 ^ ((km + 1) * Nat.log2 (n + 2) + (Nat.log2 (cm + 2) + km + 3) + 1) := by
    have hmul : cm * (n + 1) ^ km + 2 ≤
        (cm + 2) * (2 ^ (Nat.log2 (n + 2) + 1)) ^ km := by
      have : cm * (n + 1) ^ km ≤ cm * (2 ^ (Nat.log2 (n + 2) + 1)) ^ km :=
        Nat.mul_le_mul_left cm hpow
      nlinarith
    have hpow2 : (cm + 2) * (2 ^ (Nat.log2 (n + 2) + 1)) ^ km <
        2 ^ (Nat.log2 (cm + 2) + 1) * 2 ^ ((Nat.log2 (n + 2) + 1) * km) := by
      rw [← Nat.pow_mul]
      exact Nat.mul_lt_mul_of_pos_right hlt2 (Nat.pow_pos (by decide))
    rw [← Nat.pow_add] at hpow2
    have hexp : Nat.log2 (cm + 2) + 1 + (Nat.log2 (n + 2) + 1) * km ≤
        (km + 1) * Nat.log2 (n + 2) + (Nat.log2 (cm + 2) + km + 3) + 1 := by
      have : (Nat.log2 (n + 2) + 1) * km = km * Nat.log2 (n + 2) + km := by ring
      nlinarith
    exact Nat.lt_of_le_of_lt hmul (Nat.lt_of_lt_of_le hpow2 (Nat.pow_le_pow_right (by decide) hexp))
  exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr hbound)

/-- **Super-Sparse Compression Theorem (`bh95_super_sparse_turing_to_log_advice`):**
Every language `A ≤_T^p S` reducible to a super-sparse tally set `S ⊆ {1^{2^{2^k}}}` compresses
its entire query table into `Nat.log2 (Nat.log2 (p n + 2)) + 1` bits of advice, placing `A`
unconditionally inside `P / O(log n)` (`InPLog A`). -/
theorem bh95_super_sparse_turing_to_log_advice {A S : Lang}
    (hred : PolyTuringRed A S) (hS : IsSuperSparse S) : InPLog A := by
  rcases hred with ⟨M, hW, cq, kq, cm, km, cf, kf, hspec⟩
  have hSublog : InPAdvice (fun n => Nat.log2 (Nat.log2 (cm * (n + 1) ^ km + 2)) + 1) A :=
    polyTuringRed_sim_by_coreOracle hW hspec
      (simO := simSuperSparseOracle)
      (adv := fun n => superSparseAdvice S (cm * (n + 1) ^ km))
      core_simSuperSparseOracle
      (fun n => by simp)
      (fun n q hq => simSuperSparseOracle_spec hS hq)
  refine ⟨km + 1, Nat.log2 (cm + 2) + km + 4, inPAdvice_mono (fun n => ?_) hSublog⟩
  have h1 : Nat.log2 (Nat.log2 (cm * (n + 1) ^ km + 2)) ≤
      Nat.log2 (cm * (n + 1) ^ km + 2) := Nat.log2_le_self _
  have h2 := log2_poly_bound cm km n
  omega

end PNP.BH95LowDensityAndLogAdviceCore

