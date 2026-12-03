/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKSAlternatingTimeVsSpaceCore
import PNP.SelfReduciblePSPACE
import Mathlib.Data.Nat.Log

/-!
# The Chandra–Kozen–Stockmeyer Class Identities

This module assembles the class identities of Chandra, Kozen, and Stockmeyer, *Alternation*
(J. ACM 28(1):114–133, 1981, Corollaries 3.5–3.6 and Section 4) from the four simulations of
`PNP.CKSAlternatingTimeVsSpaceCore`.

1. **Finite configuration graphs as bit strings (`accepts_iff_savitch`):** any nondeterministic
   machine whose reachable configurations lie in a finite set `U` is decided by the
   midpoint-splitting machine over `Nat.size |U|`-bit indices, at depth `O((log |U|)²)`. For a
   `TapeATM` in work space `S` this is `O((S + log n)²)` (`tape_nspace_savitch`).
2. **`APTIME = PSPACE` (`aptime_pspace_simulations`):** polynomial-time alternating tape machines
   are decided by the path-replay evaluator in polynomial space, and polynomial-space
   nondeterministic (in particular deterministic) tape machines are decided by the
   midpoint-splitting alternating machine in polynomial depth. `TQBF` is decided by an
   alternating machine at depth equal to its number of quantifiers (`qbfATM_eval`).
3. **`ALOGSPACE = P` (`alogspace_p_simulations`):** logarithmic-space alternating tape machines
   are decided by bottom-up fixed-point evaluation with polynomially many configurations and
   successor tests, and polynomial-time deterministic one-tape machines are decided by the
   tableau-verifying alternating machine in logarithmic space. The circuit value problem is in
   alternating logarithmic space (`cvpATM_eval`).
4. **`APSPACE = EXPTIME` (`apspace_exptime_simulations`):** the same two simulations with
   polynomial space and exponential time.
5. **Bounded alternation (`sigmaATM_eval`, `sigmaATM_levels`, `sigma_in_dspace`):** `k`-block
   quantified predicates `∃ y₁ ∀ y₂ ⋯` over `m`-bit blocks are exactly the acceptance of an
   alternating machine with at most `k - 1` alternations and depth `k (m + 1)`, and the
   path-replay evaluator decides them in space `k (m + 1)`: `Σₖ ⊆ APTIME ⊆ PSPACE`.

**Scope.** Each identity is presented as its two simulation directions. The deterministic
evaluators (path replay, bottom-up fixed point) and the alternating machines (midpoint
splitting, tableau verification, quantifier blocks) are explicit configuration-graph objects
with measured resources; turning them back into `TapeATM` transition tables (so that the
identities become literal equalities of the `TapeATM` classes of `PNP.CKSAlternatingTMCore`) is
the standard but unformalized compilation step. The separations `P ≠ PSPACE` and
`ALOGSPACE ≠ APTIME` remain open and are not addressed.
-/

namespace PNP.CKSAPTimeEqPSPACETheorem

open PNP.CKSAlternatingTMCore PNP.CKSAlternatingTimeVsSpaceCore

/-! ## Section 1: Finite Configuration Graphs as Fixed-Width Bit Strings -/

/-- The `W` low-order bits of `i`, least significant first. -/
def bitsOf : ℕ → ℕ → List Bool
  | 0, _ => []
  | W + 1, i => (i % 2 == 1) :: bitsOf W (i / 2)

/-- The value of a least-significant-first bit string. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

/-- `bitsOf W i` has exactly `W` bits. -/
@[simp] theorem bitsOf_length : ∀ (W i : ℕ), (bitsOf W i).length = W
  | 0, _ => rfl
  | W + 1, i => by simp [bitsOf, bitsOf_length W]

/-- `bitsOf W` computes `i mod 2^W`. -/
theorem bitsVal_bitsOf : ∀ (W i : ℕ), bitsVal (bitsOf W i) = i % 2 ^ W
  | 0, i => by simp [bitsOf, bitsVal, Nat.mod_one]
  | W + 1, i => by
    simp only [bitsOf, bitsVal, bitsVal_bitsOf W]
    rw [pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

/-- `bitsOf W` is decoded exactly on numbers below `2^W`. -/
theorem bitsVal_bitsOf_of_lt {W i : ℕ} (h : i < 2 ^ W) : bitsVal (bitsOf W i) = i := by
  rw [bitsVal_bitsOf, Nat.mod_eq_of_lt h]

section Encoding

variable {C : Type} [DecidableEq C]

/-- Index of a configuration in a fixed enumeration of the finite set `U`. -/
noncomputable def idx (U : Finset C) (c : C) : ℕ := U.toList.idxOf c

/-- Fixed-width bit-string code of a configuration: its index in `U`, in `W` bits. -/
noncomputable def encode (U : Finset C) (W : ℕ) (c : C) : List Bool := bitsOf W (idx U c)

/-- Decode a bit string to the configuration of `U` with that index, if any. -/
noncomputable def decode (U : Finset C) (l : List Bool) : Option C := U.toList[bitsVal l]?

/-- Codes have width exactly `W`. -/
@[simp] theorem encode_length (U : Finset C) (W : ℕ) (c : C) : (encode U W c).length = W :=
  bitsOf_length _ _

/-- Decoding inverts encoding on `U` whenever `|U| ≤ 2^W`. -/
theorem decode_encode {U : Finset C} {W : ℕ} (hW : U.card ≤ 2 ^ W) {c : C} (hc : c ∈ U) :
    decode U (encode U W c) = some c := by
  have hmem : c ∈ U.toList := Finset.mem_toList.mpr hc
  have hlt : idx U c < U.toList.length := List.idxOf_lt_length_iff.mpr hmem
  have hlt' : idx U c < 2 ^ W := by
    rw [Finset.length_toList] at hlt; omega
  show U.toList[bitsVal (bitsOf W (idx U c))]? = some c
  rw [bitsVal_bitsOf_of_lt hlt', List.getElem?_eq_getElem hlt]
  exact congrArg some (List.getElem_idxOf hlt)

/-- Decoded configurations lie in `U`. -/
theorem mem_of_decode {U : Finset C} {l : List Bool} {c : C} (h : decode U l = some c) : c ∈ U :=
  Finset.mem_toList.mp (List.mem_of_getElem? h)

/-- The bit-string edge relation induced by a configuration graph on `U`. -/
noncomputable def encEdge (M : ATM C) (U : Finset C) (a b : List Bool) : Bool :=
  match decode U a, decode U b with
  | some c, some d => decide ((M.mode c).IsActive) && decide (d ∈ M.next c)
  | _, _ => false

/-- The bit-string goal predicate induced by a configuration graph on `U`. -/
noncomputable def encGoal (M : ATM C) (U : Finset C) (a : List Bool) : Bool :=
  match decode U a with
  | some c => decide (M.mode c = .acc)
  | none => false

/-- Encoded configuration paths are walks of the induced bit-string graph. -/
theorem walk_of_reach_enc (M : ATM C) (U : Finset C) {W : ℕ} (hW : U.card ≤ 2 ^ W) {n : ℕ}
    {c d : C} (h : M.Reach n c d) (hU : ∀ m e, M.Reach m c e → e ∈ U) :
    Walk (encEdge M U) W n (encode U W c) (encode U W d) := by
  induction h with
  | refl => exact .refl _
  | @step c d' e n ha hd _ ih =>
    have hc : c ∈ U := hU 0 c (.refl c)
    have hd' : d' ∈ U := hU 1 d' (.step ha hd (.refl d'))
    refine .step ?_ (encode_length _ _ _) (ih fun m f hf => hU (m + 1) f (.step ha hd hf))
    simp [encEdge, decode_encode hW hc, decode_encode hW hd', ha, hd]

/-- Walks of the induced bit-string graph decode to configuration paths. -/
theorem reach_of_walk_enc (M : ATM C) (U : Finset C) {W n : ℕ} {a b : List Bool}
    (h : Walk (encEdge M U) W n a b) : ∀ c, decode U a = some c →
      ∃ d, decode U b = some d ∧ M.Reach n c d := by
  induction h with
  | refl => exact fun c hc => ⟨c, hc, .refl c⟩
  | @step a w b n he _ _ ih =>
    intro c hc
    simp only [encEdge, hc] at he
    rcases hw : decode U w with _ | d'
    · simp [hw] at he
    · simp only [hw, Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨d, hd, hr⟩ := ih d' hw
      exact ⟨d, hd, .step he.1 he.2 hr⟩

/-- **`NSPACE ⊆ ATIME(O(log² |U|))` on finite configuration graphs (CKS Theorem 3.2).** A
nondeterministic machine whose reachable configurations from `root` lie in `U` accepts iff the
midpoint-splitting machine over the `W`-bit codes accepts at depth `W (W + 2) + W + 1`, for any
`W` with `|U| ≤ 2^W`. -/
theorem accepts_iff_savitch (M : ATM C) (hN : M.IsNondet) (U : Finset C) (root : C)
    (hU : ∀ n d, M.Reach n root d → d ∈ U) (W : ℕ) (hW : U.card ≤ 2 ^ W) :
    M.Accepts root ↔
      (savitchATM (encEdge M U) (encGoal M U) W).eval (W * (W + 2) + W + 1)
        (.target (encode U W root) W []) = true := by
  rw [savitch_reachable_iff _ (encode_length U W root), M.accepts_iff_exists_eval]
  have hroot := decode_encode hW (hU 0 root (.refl root))
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨n, -, d, hr, hd⟩ := (M.eval_iff_path_of_nondet hN).mp ht
    refine ⟨encode U W d, n, ?_, walk_of_reach_enc M U hW hr hU⟩
    simp [encGoal, decode_encode hW (hU n d hr), hd]
  · rintro ⟨v, n, hG, h⟩
    obtain ⟨d, hd, hr⟩ := reach_of_walk_enc M U h root hroot
    refine ⟨n, (M.eval_iff_path_of_nondet hN).mpr ⟨n, le_refl _, d, hr, ?_⟩⟩
    simpa [encGoal, hd] using hG

omit [DecidableEq C] in
/-- `|U| ≤ 2^{size |U|}`. -/
theorem card_le_two_pow_size (U : Finset C) : U.card ≤ 2 ^ Nat.size U.card :=
  (Nat.lt_size_self _).le

end Encoding

/-- **`NSPACE(S) ⊆ ATIME(O((S + log n)²))` for tape machines (CKS Theorem 3.2).** If a
nondeterministic `TapeATM` decides `L` in work space `S`, then on every input `x` the
midpoint-splitting machine over codes of width `W = size |cfgSet n (S n)|` decides `L x` at depth
`W (W + 2) + W + 1`, and `W ≤ size (|Q| (n + 1) S(n) (|Γ| + 1)^{S(n)}) = O(S(n) + log n)`. -/
theorem tape_nspace_savitch {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    [DecidableEq Γ] (M : TapeATM Q Γ) (hN : M.IsNondet) (S : ℕ → ℕ) (L : List Bool → Bool)
    (hM : M.DecidesInSpace S L) (x : List Bool) :
    (L x = true ↔
      (savitchATM (encEdge (M.toATM x) (cfgSet x.length (S x.length)))
          (encGoal (M.toATM x) (cfgSet x.length (S x.length)))
          (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card)).eval
        (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
            (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card + 2) +
          Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card + 1)
        (.target (encode (cfgSet x.length (S x.length))
            (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) M.init)
          (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) []) = true) ∧
      Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
        Nat.size (Fintype.card Q * ((x.length + 1) *
          (S x.length * (Fintype.card Γ + 1) ^ S x.length))) := by
  obtain ⟨-, hB, hA⟩ := hM x
  have hU : ∀ n d, (M.toATM x).Reach n M.init d → d ∈ cfgSet x.length (S x.length) :=
    fun n d hr => mem_cfgSet d (ihead_reach_le M x hr (Nat.zero_le _)) (hB n d hr)
  refine ⟨?_, Nat.size_le_size (card_cfgSet_le _ _)⟩
  rw [← hA]
  exact accepts_iff_savitch _ (M.toATM_isNondet hN x) _ _ hU _ (card_le_two_pow_size _)

/-! ## Section 2: Polynomial and Logarithmic Resource Bounds -/

/-- A function is polynomially bounded when `f n ≤ n^k + k` for some `k`. -/
def PolyBounded (f : ℕ → ℕ) : Prop := ∃ k, ∀ n, f n ≤ n ^ k + k

/-- `APTIME`: alternating polynomial time on `TapeATM`s. -/
def APTIME (L : List Bool → Bool) : Prop := ∃ T, PolyBounded T ∧ ATIME T L

/-- `NPSPACE`: nondeterministic polynomial work space on `TapeATM`s. -/
def NPSPACE (L : List Bool → Bool) : Prop := ∃ S, PolyBounded S ∧ NSPACE S L

/-- `PSPACE`: deterministic polynomial work space on `TapeATM`s. -/
def PSPACE (L : List Bool → Bool) : Prop := ∃ S, PolyBounded S ∧ DSPACE S L

/-- `APSPACE`: alternating polynomial work space on `TapeATM`s. -/
def APSPACE (L : List Bool → Bool) : Prop := ∃ S, PolyBounded S ∧ ASPACE S L

/-- `ALOGSPACE`: alternating logarithmic work space on `TapeATM`s. -/
def ALOGSPACE (L : List Bool → Bool) : Prop := ∃ c, ASPACE (fun n => c * Nat.log 2 n + c) L

/-- `PSPACE ⊆ NPSPACE`. -/
theorem pspace_subset_npspace {L : List Bool → Bool} (h : PSPACE L) : NPSPACE L :=
  let ⟨S, hS, hD⟩ := h; ⟨S, hS, dspace_subset_nspace hD⟩

/-- `NPSPACE ⊆ APSPACE`. -/
theorem npspace_subset_apspace {L : List Bool → Bool} (h : NPSPACE L) : APSPACE L :=
  let ⟨S, hS, hN⟩ := h; ⟨S, hS, nspace_subset_aspace hN⟩

/-- `APTIME` is closed under complement. -/
theorem aptime_compl {L : List Bool → Bool} (h : APTIME L) : APTIME (fun x => !L x) :=
  let ⟨T, hT, hA⟩ := h; ⟨T, hT, atime_compl hA⟩

/-- `APSPACE` is closed under complement. -/
theorem apspace_compl {L : List Bool → Bool} (h : APSPACE L) : APSPACE (fun x => !L x) :=
  let ⟨S, hS, hA⟩ := h; ⟨S, hS, aspace_compl hA⟩

/-- `ALOGSPACE` is closed under complement. -/
theorem alogspace_compl {L : List Bool → Bool} (h : ALOGSPACE L) : ALOGSPACE (fun x => !L x) :=
  let ⟨c, hA⟩ := h; ⟨c, aspace_compl hA⟩

/-- `(b + 1)^{c log₂ n} ≤ n^{c b}` for `n ≥ 1`: exponentials of logarithms are polynomial. -/
theorem pow_clog_le (b c n : ℕ) (hn : 1 ≤ n) : (b + 1) ^ (c * Nat.log 2 n) ≤ n ^ (c * b) := by
  have h1 : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  calc (b + 1) ^ (c * Nat.log 2 n) ≤ (2 ^ b) ^ (c * Nat.log 2 n) := Nat.pow_le_pow_left h1 _
    _ = (2 ^ Nat.log 2 n) ^ (c * b) := by rw [← pow_mul, ← pow_mul]; ring_nf
    _ ≤ n ^ (c * b) := Nat.pow_le_pow_left h2 _

/-- Binary length of a power: `size (n^k) ≤ k · size n + 1`. -/
theorem size_pow_le (n k : ℕ) : Nat.size (n ^ k) ≤ k * Nat.size n + 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine le_trans (Nat.size_le.mpr ?_) (Nat.le_succ _)
    calc n ^ k < (2 ^ Nat.size n) ^ k := Nat.pow_lt_pow_left (Nat.lt_size_self n) (by omega)
      _ = 2 ^ (k * Nat.size n) := by rw [← pow_mul, Nat.mul_comm]

/-- Binary length of a power of two: `size (2^m) = m + 1`. -/
theorem size_two_pow (m : ℕ) : Nat.size (2 ^ m) = m + 1 :=
  le_antisymm (Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (by omega)))
    (Nat.lt_size.mpr le_rfl)

/-! ## Section 3: `APTIME = PSPACE` -/

/-- **`APTIME ⊆ PSPACE` (CKS Corollary 3.6, first half).** Every `APTIME` language is decided by
the path-replay evaluator of some finite alternating tape machine whose recursive calls store at
most `n^k + k` branch indices below `b` and recompute configurations of at most `n^k + k + 1`
work cells. -/
theorem aptime_subset_pspace_eval {L : List Bool → Bool} (h : APTIME L) :
    ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
      dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
      ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
        q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
          ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ x.length ^ k + k + 1 := by
  obtain ⟨T, ⟨k, hk⟩, Q, Γ, _, _, M, hM⟩ := h
  classical
  -- Pad the time bound to `n^k + k`: halting and evaluation are monotone in depth.
  have hM' : M.DecidesInTime (fun n => n ^ k + k) L := fun x => by
    obtain ⟨hH, hE⟩ := hM x
    refine ⟨(M.toATM x).haltsIn_mono_le (hk _) hH, ?_⟩
    have h1 := (M.toATM x).accepts_iff_eval_of_haltsIn hH
    have h2 := (M.toATM x).accepts_iff_eval_of_haltsIn ((M.toATM x).haltsIn_mono_le (hk _) hH)
    rw [← hE]
    exact Bool.eq_iff_iff.mpr (h2.symm.trans h1)
  let b := (Finset.univ.image fun p : Q × Option Bool × Γ => (M.delta p.1 p.2.1 p.2.2).length).sup id
  have hb : ∀ q a g, (M.delta q a g).length ≤ b := fun q a g =>
    Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨(q, a, g), Finset.mem_univ _, rfl⟩)
  exact ⟨Q, Γ, M, k, b, fun x => tape_atime_dfs M _ L b hb hM' x⟩

/-- **`PSPACE ⊆ NPSPACE ⊆ APTIME` (CKS Corollary 3.6, second half).** Every `NPSPACE` language
(in particular every `PSPACE` language) is decided by the midpoint-splitting alternating machine
at depth `W (W + 2) + W + 1`, where `W ≤ size (|Q| (n + 1) S(n) (|Γ| + 1)^{S(n)})` is polynomial
in `n` because `S` is. -/
theorem npspace_subset_aptime_savitch {L : List Bool → Bool} (h : NPSPACE L) :
    ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (M : TapeATM Q Γ) (S : ℕ → ℕ), PolyBounded S ∧ ∀ x : List Bool,
      (L x = true ↔
        (savitchATM (encEdge (M.toATM x) (cfgSet x.length (S x.length)))
            (encGoal (M.toATM x) (cfgSet x.length (S x.length)))
            (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card)).eval
          (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
              (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card + 2) +
            Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card + 1)
          (.target (encode (cfgSet x.length (S x.length))
              (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) M.init)
            (Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) []) = true) ∧
        Nat.size (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
          Nat.size (Fintype.card Q * ((x.length + 1) *
            (S x.length * (Fintype.card Γ + 1) ^ S x.length))) := by
  obtain ⟨S, hS, Q, Γ, hQ, hΓ, M, hN, hM⟩ := h
  classical
  exact ⟨Q, Γ, hQ, inferInstance, hΓ, inferInstance, M, S, hS,
    fun x => tape_nspace_savitch M hN S L hM x⟩

/-- **`APTIME = PSPACE`, two-way simulation form (CKS Corollary 3.6).** -/
theorem aptime_pspace_simulations :
    (∀ L, APTIME L → ∃ (Q Γ : Type) (M : TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
      dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
      ∀ t' q, Calls (M.toATM x) M.init (x.length ^ k + k) [] t' q →
        q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
          ∃ d, follow (M.toATM x) M.init q = some d ∧ d.size ≤ x.length ^ k + k + 1) ∧
    (∀ L, PSPACE L → NPSPACE L) ∧ (∀ L, APTIME L → APTIME (fun x => !L x)) :=
  ⟨fun _ h => aptime_subset_pspace_eval h, fun _ => pspace_subset_npspace,
    fun _ => aptime_compl⟩

/-! ### `TQBF` in alternating linear time -/

open PNP.FiniteSearch in
/-- Prenex quantified Boolean formulas from `PNP.SelfReduciblePSPACE`: a quantifier prefix
(`true` = `∃`) and a matrix over its variables. -/
abbrev QBFInst := Σ qs : List Bool, Formula qs.length

open PNP.FiniteSearch in
/-- The alternating `TQBF` evaluator: existential quantifiers branch existentially on the two
restrictions, universal ones universally, and the quantifier-free matrix is checked at the
leaf. -/
def qbfATM : ATM QBFInst where
  mode
    | ⟨[], f⟩ => if f.eval Fin.elim0 = true then .acc else .rej
    | ⟨true :: _, _⟩ => .exist
    | ⟨false :: _, _⟩ => .univ
  next
    | ⟨[], _⟩ => []
    | ⟨_ :: _, f⟩ => [⟨_, f.restrict false⟩, ⟨_, f.restrict true⟩]

open PNP.FiniteSearch in
/-- **`TQBF ∈ ATIME(n)` (CKS Section 3).** The alternating evaluator decides the published
prenex `QBF` semantics `PNP.SelfReduciblePSPACE.evalQBF` at depth equal to the number of
quantifiers. -/
theorem qbfATM_eval : ∀ (qs : List Bool) (f : Formula qs.length),
    qbfATM.eval qs.length ⟨qs, f⟩ = PNP.SelfReduciblePSPACE.evalQBF qs f
  | [], f => by
    show decide ((if f.eval Fin.elim0 = true then Mode.acc else Mode.rej) = .acc) = _
    simp only [PNP.SelfReduciblePSPACE.evalQBF]
    cases f.eval Fin.elim0 <;> rfl
  | true :: qs, f => by
    have hm : qbfATM.mode ⟨true :: qs, f⟩ = .exist := rfl
    show (match qbfATM.mode ⟨true :: qs, f⟩ with
      | .acc => true | .rej => false
      | .exist => (qbfATM.next ⟨true :: qs, f⟩).any (qbfATM.eval qs.length)
      | .univ => (qbfATM.next ⟨true :: qs, f⟩).all (qbfATM.eval qs.length)) = _
    rw [hm]
    show [qbfATM.eval qs.length ⟨qs, f.restrict false⟩,
      qbfATM.eval qs.length ⟨qs, f.restrict true⟩].any id = _
    rw [qbfATM_eval qs, qbfATM_eval qs]
    simp [PNP.SelfReduciblePSPACE.evalQBF]
  | false :: qs, f => by
    have hm : qbfATM.mode ⟨false :: qs, f⟩ = .univ := rfl
    show (match qbfATM.mode ⟨false :: qs, f⟩ with
      | .acc => true | .rej => false
      | .exist => (qbfATM.next ⟨false :: qs, f⟩).any (qbfATM.eval qs.length)
      | .univ => (qbfATM.next ⟨false :: qs, f⟩).all (qbfATM.eval qs.length)) = _
    rw [hm]
    show [qbfATM.eval qs.length ⟨qs, f.restrict false⟩,
      qbfATM.eval qs.length ⟨qs, f.restrict true⟩].all id = _
    rw [qbfATM_eval qs, qbfATM_eval qs]
    simp [PNP.SelfReduciblePSPACE.evalQBF]

open PNP.FiniteSearch in
/-- **`TQBF ∈ PSPACE` via path replay.** The path-replay evaluator decides `TQBF` with a stack
of at most `|qs|` binary branch indices. -/
theorem qbf_in_dspace (qs : List Bool) (f : Formula qs.length) :
    dfsEval qbfATM ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f ∧
      ∀ t' q, Calls qbfATM ⟨qs, f⟩ qs.length [] t' q → q.length ≤ qs.length ∧ ∀ i ∈ q, i < 2 := by
  refine ⟨by rw [dfsEval_eq_eval, qbfATM_eval], fun t' q hc => ?_⟩
  have hb : ∀ c : QBFInst, (qbfATM.next c).length ≤ 2 := by
    rintro ⟨_ | ⟨_, _⟩, _⟩ <;> simp [qbfATM]
  obtain ⟨h1, h2, -⟩ := dfs_calls_bound qbfATM _ (fun _ => 0) 2 _ 0 hb (fun _ _ _ => le_refl 0) hc
  exact ⟨h1, h2⟩

/-! ## Section 4: `ALOGSPACE = P` and `APSPACE = EXPTIME` -/

/-- Every finite tape machine has a uniform bound on the number of transitions per table
entry. -/
theorem exists_branch_bound {Q Γ : Type} [Fintype Q] [Fintype Γ] (M : TapeATM Q Γ) :
    ∃ b, ∀ q a g, (M.delta q a g).length ≤ b := by
  classical
  exact ⟨(Finset.univ.image fun p : Q × Option Bool × Γ => (M.delta p.1 p.2.1 p.2.2).length).sup id,
    fun q a g => Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨(q, a, g), Finset.mem_univ _, rfl⟩)⟩

/-- `(g + 1)^{c log₂ n + c} ≤ (g + 1)^c (n + 1)^{c g}`: logarithmic space gives polynomially many
work tapes. -/
theorem pow_log_space_le (g c n : ℕ) :
    (g + 1) ^ (c * Nat.log 2 n + c) ≤ (g + 1) ^ c * (n + 1) ^ (c * g) := by
  rw [pow_add, Nat.mul_comm ((g + 1) ^ (c * Nat.log 2 n))]
  apply Nat.mul_le_mul_left
  calc (g + 1) ^ (c * Nat.log 2 n) ≤ (g + 1) ^ (c * Nat.log 2 (n + 1)) :=
        Nat.pow_le_pow_right (Nat.succ_pos _)
          (Nat.mul_le_mul_left _ (Nat.log_mono_right (Nat.le_succ n)))
    _ ≤ (n + 1) ^ (c * g) := pow_clog_le g c (n + 1) (by omega)

/-- **`ALOGSPACE ⊆ P` (CKS Corollary 3.5, first half).** Every `ALOGSPACE` language is decided by
bottom-up fixed-point evaluation over at most
`|Q| (n + 1) (c log₂ n + c) (|Γ| + 1)^c (n + 1)^{c |Γ|}` configurations, a polynomial in `n`,
with at most `N · N · (b + 1)` successor tests. -/
theorem alogspace_subset_p_fixpoint {L : List Bool → Bool} (h : ALOGSPACE L) :
    ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (M : TapeATM Q Γ) (c b : ℕ), ∀ x : List Bool,
      (L x = true ↔ M.init ∈ labels (M.toATM x)
          (cfgSet x.length (c * Nat.log 2 x.length + c))
          (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card) ∧
      (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card ≤
        Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
          ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
      fixpointTests (M.toATM x) (cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
        (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card *
          (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card * (b + 1) := by
  obtain ⟨c, Q, Γ, hQ, hΓ, M, hM⟩ := h
  classical
  obtain ⟨b, hb⟩ := exists_branch_bound M
  refine ⟨Q, Γ, hQ, inferInstance, hΓ, inferInstance, M, c, b, fun x => ?_⟩
  obtain ⟨h1, h2, h3⟩ := tape_aspace_fixpoint M _ L b hb hM x
  refine ⟨h1, h2.trans ?_, h3⟩
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (pow_log_space_le _ c _)))

/-- **`APSPACE ⊆ EXPTIME` (CKS Corollary 3.6, first half).** Every `APSPACE` language is decided
by bottom-up fixed-point evaluation over at most `|Q| (n + 1) S(n) (|Γ| + 1)^{S(n)}`
configurations, i.e. `2^{O(S(n))}` with `S` polynomial, with at most `N · N · (b + 1)` successor
tests. -/
theorem apspace_subset_exptime_fixpoint {L : List Bool → Bool} (h : APSPACE L) :
    ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (M : TapeATM Q Γ) (S : ℕ → ℕ) (b : ℕ), PolyBounded S ∧ ∀ x : List Bool,
      (L x = true ↔ M.init ∈ labels (M.toATM x) (cfgSet x.length (S x.length))
          (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) ∧
      (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
        Fintype.card Q * ((x.length + 1) * (S x.length * (Fintype.card Γ + 1) ^ S x.length)) ∧
      fixpointTests (M.toATM x) (cfgSet x.length (S x.length)) ≤
        (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
          (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card * (b + 1) := by
  obtain ⟨S, hS, Q, Γ, hQ, hΓ, M, hM⟩ := h
  classical
  obtain ⟨b, hb⟩ := exists_branch_bound M
  exact ⟨Q, Γ, hQ, inferInstance, hΓ, inferInstance, M, S, b, hS,
    fun x => tape_aspace_fixpoint M S L b hb hM x⟩

/-- Space bounds are monotone in the bound. -/
theorem spaceBound_mono {C : Type} {M : ATM C} {size : C → ℕ} {s s' : ℕ} {c : C} (hs : s ≤ s')
    (h : M.SpaceBound size s c) : M.SpaceBound size s' c :=
  fun n d hr => (h n d hr).trans hs

/-- The initial configuration of a `DTM1` on input `x`: head at `0`, the input written on cells
`0, …, |x| - 1` via `sym`, and `blank` elsewhere. -/
def inputCfg {Q Γ : Type} (q₀ : Q) (blank : Γ) (sym : Bool → Γ) (x : List Bool) : Cfg1 Q Γ :=
  ⟨q₀, 0, fun p => if 0 ≤ p ∧ p < x.length then sym (x.getD p.toNat false) else blank⟩

/-- A `DTM1` decides `L` in time `T` when, started on `inputCfg x`, it is in state `qacc` at time
`T |x|` exactly for the inputs in `L`. -/
def DTM1Decides {Q Γ : Type} (M : DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ)
    (T : ℕ → ℕ) (L : List Bool → Bool) : Prop :=
  ∀ x, (M.step^[T x.length] (inputCfg q₀ blank sym x)).state = qacc ↔ L x = true

/-- **Deterministic time `T` in alternating space `O(log T)` (CKS Theorem 3.4).** For a finite
`DTM1` deciding `L` in time `T`, the tableau-verifying alternating machine decides `L x` at its
root, halts within `2 T(n) + 1` steps, and uses space `size(T(n)) + size(2 T(n)) + 4`. -/
theorem dtm1Decides_alt {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    {M : DTM1 Q Γ} {q₀ qacc : Q} {blank : Γ} {sym : Bool → Γ} {T : ℕ → ℕ} {L : List Bool → Bool}
    (hM : DTM1Decides M q₀ qacc blank sym T L) (x : List Bool) :
    (L x = true ↔
      (tableauATM (M.tableau (inputCfg q₀ blank sym x))
          (Finset.univ : Finset (Γ × Option Q)).toList
          ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
        (2 * T x.length + 1) (.root (T x.length)) = true) ∧
    (tableauATM (M.tableau (inputCfg q₀ blank sym x)) (Finset.univ : Finset (Γ × Option Q)).toList
        ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).HaltsIn
      (2 * T x.length + 1) (.root (T x.length)) ∧
    (tableauATM (M.tableau (inputCfg q₀ blank sym x)) (Finset.univ : Finset (Γ × Option Q)).toList
        ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound TabCfg.size
      (Nat.size (T x.length) + Nat.size (T x.length + T x.length) + 4) (.root (T x.length)) := by
  obtain ⟨h1, h2, h3⟩ := M.dtm1_in_alogspace (inputCfg q₀ blank sym x) rfl qacc
    (Finset.univ : Finset (Γ × Option Q)).toList (fun a => Finset.mem_toList.mpr (Finset.mem_univ a))
    (Finset.univ : Finset Γ).toList (fun a => Finset.mem_toList.mpr (Finset.mem_univ a))
    (T x.length)
  exact ⟨(hM x).symm.trans h1, h2, h3⟩

/-- `size (a + b) ≤ max (size a) (size b) + 1`. -/
theorem size_add_le (a b : ℕ) : Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
  apply Nat.size_le.mpr
  have ha : a < 2 ^ max (Nat.size a) (Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self a) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ max (Nat.size a) (Nat.size b) :=
    lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  rw [pow_succ]
  omega

/-- Binary length of a polynomial bound: `size (n^k + k) ≤ k · size n + size k + 2`. -/
theorem size_poly_le (n k : ℕ) : Nat.size (n ^ k + k) ≤ k * Nat.size n + Nat.size k + 2 := by
  have h1 := size_add_le (n ^ k) k
  have h2 := size_pow_le n k
  omega

/-- `P` on one-tape machines: languages decided by a finite `DTM1` in polynomial time. -/
def PTIME1 (L : List Bool → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ) (T : ℕ → ℕ),
    PolyBounded T ∧ DTM1Decides M q₀ qacc blank sym T L

/-- `EXPTIME` on one-tape machines: languages decided by a finite `DTM1` in time
`2^{n^k + k}`. -/
def EXPTIME1 (L : List Bool → Bool) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ) (T : ℕ → ℕ) (k : ℕ),
    (∀ n, T n ≤ 2 ^ (n ^ k + k)) ∧ DTM1Decides M q₀ qacc blank sym T L

/-- **`P ⊆ ALOGSPACE` (CKS Corollary 3.5, second half).** For every polynomial-time `DTM1`
language there is `k` such that on every input the tableau-verifying alternating machine decides
membership, halts, and uses space at most `2 (k · size n + size k + 3) + 4 = O(log n)`. -/
theorem p_subset_alogspace_tableau {L : List Bool → Bool} (h : PTIME1 L) :
    ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (M : DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ) (T : ℕ → ℕ) (k : ℕ),
      ∀ x : List Bool,
      (L x = true ↔
        (tableauATM (M.tableau (inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
          (2 * T x.length + 1) (.root (T x.length)) = true) ∧
      (tableauATM (M.tableau (inputCfg q₀ blank sym x))
          (Finset.univ : Finset (Γ × Option Q)).toList
          ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound TabCfg.size
        (2 * (k * Nat.size x.length + Nat.size k + 3) + 4) (.root (T x.length)) := by
  obtain ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, q₀, qacc, blank, sym, T, ⟨k, hk⟩, hM⟩ := h
  refine ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, q₀, qacc, blank, sym, T, k, fun x => ?_⟩
  obtain ⟨h1, -, h3⟩ := dtm1Decides_alt hM x
  refine ⟨h1, spaceBound_mono ?_ h3⟩
  have e1 : Nat.size (T x.length) ≤ Nat.size (x.length ^ k + k) := Nat.size_le_size (hk _)
  have e2 : Nat.size (T x.length + T x.length) ≤ Nat.size (x.length ^ k + k) + 1 := by
    have := size_add_le (T x.length) (T x.length)
    rw [max_self] at this
    omega
  have e3 := size_poly_le x.length k
  omega

/-- **`EXPTIME ⊆ APSPACE` (CKS Corollary 3.6, second half).** For every `DTM1` language decided
in time `2^{n^k + k}`, the tableau-verifying alternating machine decides membership in space at
most `2 (n^k + k) + 7`. -/
theorem exptime_subset_apspace_tableau {L : List Bool → Bool} (h : EXPTIME1 L) :
    ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (M : DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ) (T : ℕ → ℕ) (k : ℕ),
      ∀ x : List Bool,
      (L x = true ↔
        (tableauATM (M.tableau (inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
          (2 * T x.length + 1) (.root (T x.length)) = true) ∧
      (tableauATM (M.tableau (inputCfg q₀ blank sym x))
          (Finset.univ : Finset (Γ × Option Q)).toList
          ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound TabCfg.size
        (2 * (x.length ^ k + k) + 7) (.root (T x.length)) := by
  obtain ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, q₀, qacc, blank, sym, T, k, hk, hM⟩ := h
  refine ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, q₀, qacc, blank, sym, T, k, fun x => ?_⟩
  obtain ⟨h1, -, h3⟩ := dtm1Decides_alt hM x
  refine ⟨h1, spaceBound_mono ?_ h3⟩
  have e1 : Nat.size (T x.length) ≤ x.length ^ k + k + 1 := by
    rw [← size_two_pow (x.length ^ k + k)]; exact Nat.size_le_size (hk _)
  have e2 : Nat.size (T x.length + T x.length) ≤ x.length ^ k + k + 2 := by
    rw [show x.length ^ k + k + 2 = (x.length ^ k + k + 1) + 1 by omega, ← size_two_pow (x.length ^ k + k + 1)]
    apply Nat.size_le_size
    have := hk x.length
    rw [pow_succ]
    omega
  omega

/-- **`ALOGSPACE = P`, two-way simulation form (CKS Corollary 3.5).** -/
theorem alogspace_p_simulations :
    (∀ L, ALOGSPACE L → ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
      (_ : DecidableEq Γ) (M : TapeATM Q Γ) (c b : ℕ), ∀ x : List Bool,
      (L x = true ↔ M.init ∈ labels (M.toATM x)
          (cfgSet x.length (c * Nat.log 2 x.length + c))
          (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card) ∧
      (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card ≤
        Fintype.card Q * ((x.length + 1) * ((c * Nat.log 2 x.length + c) *
          ((Fintype.card Γ + 1) ^ c * (x.length + 1) ^ (c * Fintype.card Γ)))) ∧
      fixpointTests (M.toATM x) (cfgSet x.length (c * Nat.log 2 x.length + c)) ≤
        (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card *
          (cfgSet (Q := Q) (Γ := Γ) x.length (c * Nat.log 2 x.length + c)).card * (b + 1)) ∧
    (∀ L, PTIME1 L → ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
      (_ : DecidableEq Γ) (M : DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ)
      (T : ℕ → ℕ) (k : ℕ), ∀ x : List Bool,
      (L x = true ↔
        (tableauATM (M.tableau (inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
          (2 * T x.length + 1) (.root (T x.length)) = true) ∧
      (tableauATM (M.tableau (inputCfg q₀ blank sym x))
          (Finset.univ : Finset (Γ × Option Q)).toList
          ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound TabCfg.size
        (2 * (k * Nat.size x.length + Nat.size k + 3) + 4) (.root (T x.length))) :=
  ⟨fun _ h => alogspace_subset_p_fixpoint h, fun _ h => p_subset_alogspace_tableau h⟩

/-- **`APSPACE = EXPTIME`, two-way simulation form (CKS Corollary 3.6).** -/
theorem apspace_exptime_simulations :
    (∀ L, APSPACE L → ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
      (_ : DecidableEq Γ) (M : TapeATM Q Γ) (S : ℕ → ℕ) (b : ℕ), PolyBounded S ∧
      ∀ x : List Bool,
      (L x = true ↔ M.init ∈ labels (M.toATM x) (cfgSet x.length (S x.length))
          (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card) ∧
      (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card ≤
        Fintype.card Q * ((x.length + 1) * (S x.length * (Fintype.card Γ + 1) ^ S x.length)) ∧
      fixpointTests (M.toATM x) (cfgSet x.length (S x.length)) ≤
        (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card *
          (cfgSet (Q := Q) (Γ := Γ) x.length (S x.length)).card * (b + 1)) ∧
    (∀ L, EXPTIME1 L → ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ)
      (_ : DecidableEq Γ) (M : DTM1 Q Γ) (q₀ qacc : Q) (blank : Γ) (sym : Bool → Γ)
      (T : ℕ → ℕ) (k : ℕ), ∀ x : List Bool,
      (L x = true ↔
        (tableauATM (M.tableau (inputCfg q₀ blank sym x))
            (Finset.univ : Finset (Γ × Option Q)).toList
            ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).eval
          (2 * T x.length + 1) (.root (T x.length)) = true) ∧
      (tableauATM (M.tableau (inputCfg q₀ blank sym x))
          (Finset.univ : Finset (Γ × Option Q)).toList
          ((Finset.univ : Finset Γ).toList.map fun a => (a, some qacc))).SpaceBound TabCfg.size
        (2 * (x.length ^ k + k) + 7) (.root (T x.length))) :=
  ⟨fun _ h => apspace_subset_exptime_fixpoint h, fun _ h => exptime_subset_apspace_tableau h⟩

/-! ### The circuit value problem in alternating logarithmic space -/

/-- Gates of a Boolean circuit given as a list; child indices refer to earlier gates. -/
inductive Gate where
  -- A constant input.
  | input (b : Bool)
  -- Negation of gate `i`.
  | not (i : ℕ)
  -- Conjunction of gates `i` and `j`.
  | and (i j : ℕ)
  -- Disjunction of gates `i` and `j`.
  | or (i j : ℕ)

/-- A circuit is well formed when every gate refers only to strictly earlier gates. -/
def WellFormed (gs : List Gate) : Prop :=
  ∀ g (hg : g < gs.length), match gs[g] with
    | .input _ => True
    | .not i => i < g
    | .and i j => i < g ∧ j < g
    | .or i j => i < g ∧ j < g

/-- Value of gate `n` (children with indices not below `n`, or missing gates, read as
`false`). -/
def cval (gs : List Gate) (n : ℕ) : Bool :=
  match gs[n]? with
  | some (.input b) => b
  | some (.not i) => if _ : i < n then !cval gs i else false
  | some (.and i j) =>
    (if _ : i < n then cval gs i else false) && (if _ : j < n then cval gs j else false)
  | some (.or i j) =>
    (if _ : i < n then cval gs i else false) || (if _ : j < n then cval gs j else false)
  | none => false
termination_by n

/-- The alternating circuit-value machine: configuration `(g, b)` claims that gate `g` has value
`b`; conjunctions claimed true and disjunctions claimed false branch universally, the dual
claims branch existentially, and negations flip the claim. -/
def cvpATM (gs : List Gate) : ATM (ℕ × Bool) where
  mode
    | (g, b) => match gs[g]? with
      | some (.input c) => if c = b then .acc else .rej
      | some (.not _) => .exist
      | some (.and _ _) => if b then .univ else .exist
      | some (.or _ _) => if b then .exist else .univ
      | none => .rej
  next
    | (g, b) => match gs[g]? with
      | some (.input _) => []
      | some (.not i) => [(i, !b)]
      | some (.and i j) => [(i, b), (j, b)]
      | some (.or i j) => [(i, b), (j, b)]
      | none => []

/-- **`CVP ∈ ALOGSPACE` correctness (CKS Section 3).** In a well-formed circuit, the claim
`(g, b)` accepts at every depth `t ≥ g + 1` iff gate `g` has value `b`. -/
theorem cvpATM_eval (gs : List Gate) (hwf : WellFormed gs) :
    ∀ (g : ℕ), g < gs.length → ∀ t, g + 1 ≤ t → ∀ b : Bool,
      (cvpATM gs).eval t (g, b) = (cval gs g == b) := by
  intro g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    intro hg t ht b
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hchild : ∀ i, i < g → ∀ b', (cvpATM gs).eval t' (i, b') = (cval gs i == b') :=
      fun i hi b' => ih i hi (by omega) t' (by omega) b'
    have hw := hwf g hg
    have hget : gs[g]? = some gs[g] := List.getElem?_eq_getElem hg
    rw [cval, hget]
    revert hw hget
    generalize gs[g] = G
    intro hw hget
    cases G with
    | input c =>
      have hm : (cvpATM gs).mode (g, b) = if c = b then .acc else .rej := by simp [cvpATM, hget]
      by_cases hcb : c = b
      · rw [ATM.eval_succ_acc t' (by simp [hm, hcb])]; simp [hcb]
      · rw [ATM.eval_succ_rej t' (by simp [hm, hcb])]; simp [hcb]
    | not i =>
      simp only at hw
      have hm : (cvpATM gs).mode (g, b) = .exist := by simp [cvpATM, hget]
      have hn : (cvpATM gs).next (g, b) = [(i, !b)] := by simp [cvpATM, hget]
      simp only [ATM.eval, hm, hn, List.any_cons, List.any_nil, Bool.or_false, hchild i hw, hw,
        ↓reduceDIte]
      cases cval gs i <;> cases b <;> rfl
    | and i j =>
      simp only at hw
      have hn : (cvpATM gs).next (g, b) = [(i, b), (j, b)] := by simp [cvpATM, hget]
      cases b
      · have hm : (cvpATM gs).mode (g, false) = .exist := by simp [cvpATM, hget]
        simp only [ATM.eval, hm, hn, List.any_cons, List.any_nil, Bool.or_false, hchild i hw.1,
          hchild j hw.2, hw.1, hw.2, ↓reduceDIte]
        cases cval gs i <;> cases cval gs j <;> rfl
      · have hm : (cvpATM gs).mode (g, true) = .univ := by simp [cvpATM, hget]
        simp only [ATM.eval, hm, hn, List.all_cons, List.all_nil, Bool.and_true, hchild i hw.1,
          hchild j hw.2, hw.1, hw.2, ↓reduceDIte]
        cases cval gs i <;> cases cval gs j <;> rfl
    | or i j =>
      simp only at hw
      have hn : (cvpATM gs).next (g, b) = [(i, b), (j, b)] := by simp [cvpATM, hget]
      cases b
      · have hm : (cvpATM gs).mode (g, false) = .univ := by simp [cvpATM, hget]
        simp only [ATM.eval, hm, hn, List.all_cons, List.all_nil, Bool.and_true, hchild i hw.1,
          hchild j hw.2, hw.1, hw.2, ↓reduceDIte]
        cases cval gs i <;> cases cval gs j <;> rfl
      · have hm : (cvpATM gs).mode (g, true) = .exist := by simp [cvpATM, hget]
        simp only [ATM.eval, hm, hn, List.any_cons, List.any_nil, Bool.or_false, hchild i hw.1,
          hchild j hw.2, hw.1, hw.2, ↓reduceDIte]
        cases cval gs i <;> cases cval gs j <;> rfl

/-- In a well-formed circuit every transition moves to a strictly earlier gate. -/
theorem cvp_next_lt (gs : List Gate) (hwf : WellFormed gs) {c d : ℕ × Bool}
    (hd : d ∈ (cvpATM gs).next c) : d.1 < c.1 := by
  obtain ⟨g, b⟩ := c
  rcases hgg : gs[g]? with _ | G
  · simp [cvpATM, hgg] at hd
  · obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hgg
    have hw := hwf g hlt
    rw [heq] at hw
    cases G with
    | input c => simp [cvpATM, hgg] at hd
    | not i =>
      simp only [cvpATM, hgg, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rw [hd]; exact hw
    | and i j =>
      simp only [cvpATM, hgg, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl
      · exact hw.1
      · exact hw.2
    | or i j =>
      simp only [cvpATM, hgg, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl
      · exact hw.1
      · exact hw.2

/-- **`CVP ∈ ALOGSPACE` space bound.** From the claim `(g₀, b₀)`, every reachable configuration
stores a gate index at most `g₀`, i.e. `size(g₀) + 1 = O(log |gs|)` bits. -/
theorem cvp_space_bound (gs : List Gate) (hwf : WellFormed gs) (g₀ : ℕ) (b₀ : Bool) :
    (cvpATM gs).SpaceBound (fun c => Nat.size c.1 + 1) (Nat.size g₀ + 1) (g₀, b₀) := by
  intro n d h
  suffices hle : d.1 ≤ g₀ by
    have := Nat.size_le_size hle
    simp only
    omega
  have key : ∀ {n : ℕ} {c e : ℕ × Bool}, (cvpATM gs).Reach n c e → e.1 ≤ c.1 := by
    intro n c e hr
    induction hr with
    | refl => exact le_refl _
    | step _ hd _ ih => exact ih.trans (cvp_next_lt gs hwf hd).le
  exact key h

/-! ## Section 5: Bounded Alternation and the Polynomial Hierarchy -/

/-- `k`-block quantified predicates over `m`-bit blocks: `QPred m V k true []` is
`∃ y₁ ∀ y₂ ∃ y₃ ⋯ V [y₁, …, y_k]` (`Σ_k`), and `QPred m V k false []` is the `Π_k` dual. -/
def QPred (m : ℕ) (V : List (List Bool) → Bool) : ℕ → Bool → List (List Bool) → Prop
  | 0, _, ys => V ys = true
  | k + 1, true, ys => ∃ y : List Bool, y.length = m ∧ QPred m V k false (ys ++ [y])
  | k + 1, false, ys => ∀ y : List Bool, y.length = m → QPred m V k true (ys ++ [y])

/-- Configurations of the quantifier-block machine: remaining blocks, current quantifier,
completed blocks, and the reversed prefix of the current block. -/
structure QCfg where
  -- Number of remaining quantifier blocks.
  k : ℕ
  -- Whether the current block is existential.
  ex : Bool
  -- Completed blocks, in order.
  ys : List (List Bool)
  -- Reversed prefix of the current block.
  w : List Bool

/-- The quantifier-block alternating machine: block bits are guessed one per step in the block's
mode; a completed block switches to the dual mode; after `k` blocks the verifier `V` decides. -/
def sigmaATM (m : ℕ) (V : List (List Bool) → Bool) : ATM QCfg where
  mode c := match c.k with
    | 0 => if V c.ys = true then .acc else .rej
    | _ + 1 => if c.ex then .exist else .univ
  next c := match c.k with
    | 0 => []
    | k + 1 =>
      if c.w.length < m then [⟨k + 1, c.ex, c.ys, false :: c.w⟩, ⟨k + 1, c.ex, c.ys, true :: c.w⟩]
      else [⟨k, !c.ex, c.ys ++ [c.w.reverse], []⟩]

/-- **Bit-by-bit block guessing.** With `j` bits of the current block left, acceptance at depth
`D + j + 1` is the block's quantifier over all completions `z`. -/
theorem sigma_block (m : ℕ) (V : List (List Bool) → Bool) (D k : ℕ) (ys : List (List Bool)) :
    ∀ (ex : Bool) (j : ℕ) (w : List Bool), j + w.length = m →
      ((sigmaATM m V).eval (D + j + 1) ⟨k + 1, ex, ys, w⟩ = true ↔
        if ex then ∃ z : List Bool, z.length = j ∧
            (sigmaATM m V).eval D ⟨k, !ex, ys ++ [w.reverse ++ z], []⟩ = true
          else ∀ z : List Bool, z.length = j →
            (sigmaATM m V).eval D ⟨k, !ex, ys ++ [w.reverse ++ z], []⟩ = true)
  | ex, 0, w, hw => by
    have hlt : ¬ w.length < m := by omega
    have hn : (sigmaATM m V).next ⟨k + 1, ex, ys, w⟩ = [⟨k, !ex, ys ++ [w.reverse], []⟩] := by
      simp [sigmaATM, hlt]
    rw [show D + 0 + 1 = D + 1 by omega]
    cases ex
    · have hm : (sigmaATM m V).mode ⟨k + 1, false, ys, w⟩ = .univ := rfl
      rw [ATM.eval_succ_univ D hm, hn]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq, Bool.false_eq_true,
        ↓reduceIte]
      constructor
      · intro h z hz; rw [List.length_eq_zero_iff.mp hz, List.append_nil]; exact h
      · intro h; simpa using h [] rfl
    · have hm : (sigmaATM m V).mode ⟨k + 1, true, ys, w⟩ = .exist := rfl
      rw [ATM.eval_succ_exist D hm, hn]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, exists_eq_left, ↓reduceIte]
      constructor
      · intro h; exact ⟨[], rfl, by simpa using h⟩
      · rintro ⟨z, hz, h⟩; rw [List.length_eq_zero_iff.mp hz, List.append_nil] at h; exact h
  | ex, j + 1, w, hw => by
    have hlt : w.length < m := by omega
    have hn : (sigmaATM m V).next ⟨k + 1, ex, ys, w⟩ =
        [⟨k + 1, ex, ys, false :: w⟩, ⟨k + 1, ex, ys, true :: w⟩] := by simp [sigmaATM, hlt]
    have ih := fun b => sigma_block m V D k ys ex j (b :: w) (by simp; omega)
    rw [show D + (j + 1) + 1 = (D + j + 1) + 1 by omega]
    cases ex
    · have hm : (sigmaATM m V).mode ⟨k + 1, false, ys, w⟩ = .univ := rfl
      rw [ATM.eval_succ_univ _ hm, hn]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
        Bool.false_eq_true, ↓reduceIte] at ih ⊢
      rw [(ih false), (ih true)]
      constructor
      · rintro ⟨h0, h1⟩ z hz
        cases z with
        | nil => simp at hz
        | cons b z =>
          have hz' : z.length = j := by simpa using hz
          cases b
          · simpa using h0 z hz'
          · simpa using h1 z hz'
      · intro h
        exact ⟨fun z hz => by simpa using h (false :: z) (by simp [hz]),
          fun z hz => by simpa using h (true :: z) (by simp [hz])⟩
    · have hm : (sigmaATM m V).mode ⟨k + 1, true, ys, w⟩ = .exist := rfl
      rw [ATM.eval_succ_exist _ hm, hn]
      simp only [List.mem_cons, List.mem_nil_iff, or_false, ↓reduceIte] at ih ⊢
      constructor
      · rintro ⟨d, hd, hdt⟩
        rcases hd with rfl | rfl
        · obtain ⟨z, hz, h⟩ := (ih false).mp hdt
          exact ⟨false :: z, by simp [hz], by simpa using h⟩
        · obtain ⟨z, hz, h⟩ := (ih true).mp hdt
          exact ⟨true :: z, by simp [hz], by simpa using h⟩
      · rintro ⟨z, hz, h⟩
        cases z with
        | nil => simp at hz
        | cons b z =>
          have hz' : z.length = j := by simpa using hz
          have hb := (ih b).mpr ⟨z, hz', by simpa using h⟩
          cases b
          · exact ⟨_, Or.inl rfl, hb⟩
          · exact ⟨_, Or.inr rfl, hb⟩

/-- **Bounded alternation, exact equivalence (CKS Section 4).** The quantifier-block machine
accepts at depth `k (m + 1)` iff the `k`-block quantified predicate holds. -/
theorem sigmaATM_eval (m : ℕ) (V : List (List Bool) → Bool) :
    ∀ (k : ℕ) (ex : Bool) (ys : List (List Bool)),
      (sigmaATM m V).eval (k * (m + 1)) ⟨k, ex, ys, []⟩ = true ↔ QPred m V k ex ys
  | 0, ex, ys => by
    rw [Nat.zero_mul, ATM.eval_zero_iff]
    show (if V ys = true then Mode.acc else Mode.rej) = .acc ↔ V ys = true
    split_ifs with h <;> simp [h]
  | k + 1, ex, ys => by
    rw [show (k + 1) * (m + 1) = k * (m + 1) + m + 1 by ring,
      sigma_block m V (k * (m + 1)) k ys ex m [] (by simp)]
    cases ex
    · simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.nil_append, QPred,
        Bool.not_false]
      exact forall_congr' fun z => imp_congr_right fun _ => sigmaATM_eval m V k true _
    · simp only [↓reduceIte, List.reverse_nil, List.nil_append, QPred, Bool.not_true]
      exact exists_congr fun z => and_congr_right fun _ => sigmaATM_eval m V k false _

/-- Invariant of the quantifier-block machine started at `⟨K, ex₀, ys₀, []⟩`: the number of
completed blocks is `K - k`, and the current quantifier alternates with its parity. -/
def SigmaInv (K : ℕ) (ex₀ : Bool) (c : QCfg) : Prop :=
  c.k ≤ K ∧ c.ex = (if (K - c.k) % 2 = 0 then ex₀ else !ex₀)

/-- The invariant is preserved by transitions, and the block index `K - k` never decreases and
grows by at most one. -/
theorem sigmaInv_succ (m : ℕ) (V : List (List Bool) → Bool) {K : ℕ} {ex₀ : Bool} {c d : QCfg}
    (hc : SigmaInv K ex₀ c) (hd : d ∈ (sigmaATM m V).next c) :
    SigmaInv K ex₀ d ∧ K - c.k ≤ K - d.k ∧ K - d.k ≤ K - c.k + 1 := by
  obtain ⟨k, ex, ys, w⟩ := c
  cases k with
  | zero => simp [sigmaATM] at hd
  | succ k =>
    obtain ⟨hk, hex⟩ := hc
    simp only at hk hex
    by_cases hlt : w.length < m
    · simp only [sigmaATM, hlt, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hd
      rcases hd with rfl | rfl <;> exact ⟨⟨hk, hex⟩, le_refl _, by dsimp only; omega⟩
    · simp only [sigmaATM, hlt, ↓reduceIte, List.mem_cons, List.mem_nil_iff, or_false] at hd
      subst hd
      refine ⟨⟨by dsimp only; omega, ?_⟩, by dsimp only; omega, by dsimp only; omega⟩
      simp only [hex]
      have h1 : K - k = (K - (k + 1)) + 1 := by omega
      rw [h1]
      rcases Nat.mod_two_eq_zero_or_one (K - (k + 1)) with h | h
      · have h' : (K - (k + 1) + 1) % 2 = 1 := by omega
        simp [h, h']
      · have h' : (K - (k + 1) + 1) % 2 = 0 := by omega
        simp [h, h']

/-- **At most `K - 1` alternations (CKS Section 4).** Along every computation of the
quantifier-block machine from `⟨K, ex₀, ys₀, []⟩`, every active configuration lies in a block
`i = K - k < K` whose mode is existential iff `i` is even when `ex₀` holds (odd otherwise), and
block indices never decrease and grow by at most one per step. Hence modes alternate at most
`K - 1` times, starting with `ex₀`. -/
theorem sigmaATM_levels (m : ℕ) (V : List (List Bool) → Bool) (K : ℕ) (ex₀ : Bool)
    (ys₀ : List (List Bool)) {n : ℕ} {c : QCfg}
    (h : (sigmaATM m V).Reach n ⟨K, ex₀, ys₀, []⟩ c) :
    SigmaInv K ex₀ c ∧
      (((sigmaATM m V).mode c).IsActive →
        K - c.k < K ∧ (sigmaATM m V).mode c = (if c.ex then .exist else .univ)) := by
  have key : ∀ {n : ℕ} {c d : QCfg}, (sigmaATM m V).Reach n c d → SigmaInv K ex₀ c →
      SigmaInv K ex₀ d := by
    intro n c d hr
    induction hr with
    | refl => exact id
    | step _ hd _ ih => exact fun hc => ih (sigmaInv_succ m V hc hd).1
  have hinv : SigmaInv K ex₀ c := key h ⟨le_refl K, by simp⟩
  refine ⟨hinv, fun ha => ?_⟩
  obtain ⟨k, ex, ys, w⟩ := c
  cases k with
  | zero =>
    exfalso
    have : (sigmaATM m V).mode ⟨0, ex, ys, w⟩ = if V ys = true then .acc else .rej := rfl
    rw [this] at ha
    split_ifs at ha <;> rcases ha with h | h <;> cases h
  | succ k =>
    have h1 := hinv.1
    dsimp only at h1 ⊢
    exact ⟨by omega, rfl⟩

/-- **`Σ_k ⊆ APTIME ⊆ PSPACE` (CKS Section 4).** The path-replay evaluator decides every
`k`-block quantified predicate over `m`-bit blocks with a stack of at most `k (m + 1)` binary
branch indices. -/
theorem sigma_in_dspace (m : ℕ) (V : List (List Bool) → Bool) (k : ℕ) (ex : Bool) :
    (dfsEval (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] = true ↔ QPred m V k ex []) ∧
      ∀ t' q, Calls (sigmaATM m V) ⟨k, ex, [], []⟩ (k * (m + 1)) [] t' q →
        q.length ≤ k * (m + 1) ∧ ∀ i ∈ q, i < 2 := by
  refine ⟨by rw [dfsEval_eq_eval]; exact sigmaATM_eval m V k ex [], fun t' q hc => ?_⟩
  have hb : ∀ c : QCfg, ((sigmaATM m V).next c).length ≤ 2 := by
    rintro ⟨_ | k, ex, ys, w⟩
    · simp [sigmaATM]
    · simp only [sigmaATM]; split_ifs <;> simp
  obtain ⟨h1, h2, -⟩ :=
    dfs_calls_bound (sigmaATM m V) _ (fun _ => 0) 2 _ 0 hb (fun _ _ _ => le_refl 0) hc
  exact ⟨h1, h2⟩

end PNP.CKSAPTimeEqPSPACETheorem
