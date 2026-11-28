import PNP.ConstructiveKarpLipton
import PNP.WhiteBoxTableauDiagonal
import PNP.WitnessBoundedSwitch
import PNP.PrimitiveProofPredicate

/-!
# Natural Proofs Barrier (`D4`), Trunks A/B/C Evasion (`D5`), and `Peano`-Unprovable Circuit Lower Bounds (`D6`)

Trunk D Levels 4, 5, and 6:
1. **Node `D4` — Formal Razborov–Rudich Natural-Proofs Metatheorem:**
   - Grounded on `PNP.ConstructiveKarpLipton` (`wordsOfLen (2 ^ n)`, `circuitTable`, `OracleCircuit.Circuit`).
   - Defines `TruthTableProperty`, `UsefulAgainstBitSize`, `LargeDensity`, `ConstructiveProperty`
     (`P`-constructivity in truth-table length `N = 2 ^ n` on `BinaryMachine`), and explicit
     `PRFEnsemble` distinguishing advantage (`DistinguishesPRFWithInvAdvantage` over `Nat`).
   - Proves constructively (`Classical.choice`-free):
     - `useful_and_large_distinguishes_prf_with_zero_false_positives`
     - `razborov_rudich_natural_proofs_barrier`
2. **Node `D5` — Formal Certification That Trunks A, B & C Evade Razborov–Rudich:**
   - Proves constructively (`Classical.choice`-free):
     - `firstHardTable_useful_yet_anti_large` & `firstHardTable_anti_large_against_quasipoly`
       (Trunk B's `isFirstHardProp S` is useful against bit-size `S n`, has exact filter count `1`,
       and violates `LargeDensity` against every `invDenom n = 2 ^ (n ^ d)`).
     - `compileTableauWord_non_extensional`
       (Trunks A & C's `SATCertificate.compileTableauWord` produces distinct formulas for
       semantically identical `BinaryMachine.Program`s `witnessHeadTrueProg` and
       `witnessHeadTruePaddedProg`, evading truth-table extensionality).
3. **Node `D6` — Proof-Theoretic `Peano`-Unprovability of True Circuit Lower Bounds:**
   - Constructs `switchedHardTable (n S : Nat) : List Bool` branching on whether any `d ≤ n`
     satisfies `checkProofPeanoNat d 13 = true` (`checkProofPeanoAST d ⌜⊥⌝`), returning
     `List.replicate (2 ^ n) false` (computed by `constFalseCircuit n` of bit-size `n + 7`)
     on trigger and `ConstructiveKarpLipton.firstHardTable n S` otherwise.
   - Proves `switchedHardTable_primrec : Primrec₂ switchedHardTable`,
     `switchedHardTable_genuinely_hard_in_nat` (under `[Entailment.Consistent Peano]`, genuine
     circuit lower bound for all `n, S` with `S + 1 ≤ 2 ^ n`), `switchedHardTable_collapses_iff`
     (exact `HasCircuitOfBitSize ↔ switchedCollapseTrigger` equivalence for `S = 2 ^ n - 1, n ≥ 4`),
     and `pa_cannot_prove_no_contradiction_trigger` (via `PNP.Incompleteness` / Gödel II, `Peano`
     cannot prove either uniform non-collapse guard `switchedGuardASTSentence`,
     `switchedGuardBlueprintSentence`, or `switchedNonCollapsePiSentence`).
-/

namespace PNP.NaturalProofsBarrier

open PNP.BinaryMachine PNP.OracleCircuit PNP.SATCertificate PNP.ConstructiveKarpLipton

abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1 (Node `D4`): Constructive Razborov–Rudich Natural-Proofs Metatheorem -/

/-- Exact finite enumeration of all `2 ^ (2 ^ n)` Boolean truth tables on `{0,1}^n`. -/
def allTruthTables (n : Nat) : List Word :=
  ConstructiveKarpLipton.wordsOfLen (2 ^ n)

theorem allTruthTables_length (n : Nat) : (allTruthTables n).length = 2 ^ (2 ^ n) :=
  wordsOfLen_length (2 ^ n)

theorem allTruthTables_nodup (n : Nat) : (allTruthTables n).Nodup :=
  wordsOfLen_nodup (2 ^ n)

theorem mem_allTruthTables_iff (n : Nat) (T : Word) :
    T ∈ allTruthTables n ↔ T.length = 2 ^ n :=
  mem_wordsOfLen_iff (2 ^ n) T

/-- A Boolean property of `n`-variable truth tables (`2 ^ n`-bit words). -/
abbrev TruthTableProperty := (n : Nat) → Word → Bool

/-- **Usefulness (`UsefulAgainstBitSize`):** from some slice threshold `n₀` onward, `P` rejects
every `2 ^ n`-bit truth table computed by any well-formed `n`-input circuit of encoded bit-size `≤ S n`. -/
def UsefulAgainstBitSize (P : TruthTableProperty) (S : Nat → Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : OracleCircuit.Circuit,
    C.WellFormed → C.varCount = n → (OracleCircuit.encode C).length ≤ S n →
      P n (circuitTable n C) = false

/-- Exact finite count of truth tables accepted by `P` on slice `n`. -/
def uniformHits (P : TruthTableProperty) (n : Nat) : Nat :=
  ((allTruthTables n).filter (P n)).length

/-- **Largeness (`LargeDensity`):** at every slice `n`, `P n` accepts at least a `1 / invDenom n`
fraction of all `2 ^ (2 ^ n)` truth tables. -/
def LargeDensity (P : TruthTableProperty) (invDenom : Nat → Nat) : Prop :=
  ∀ n : Nat, 2 ^ (2 ^ n) ≤ invDenom n * uniformHits P n

/-- **Constructivity (`ConstructiveProperty`):** `P` is decided in deterministic polynomial time
in the **truth-table length** `N = 2 ^ n` on `BinaryMachine`. -/
def ConstructiveProperty (P : TruthTableProperty) : Prop :=
  ∃ (p_dist : BinaryMachine.Program) (c_d k_d : Nat),
    ∀ (n : Nat) (T : Word), T.length = 2 ^ n →
      BinaryMachine.evaluate p_dist T (c_d * (T.length + 1) ^ k_d) = some (P n T)

/-- Concrete non-uniform pseudorandom circuit ensemble indexed by seed `s : Fin (seedCount n)`
whose slices are well-formed `n`-input circuits of bit-size `≤ S n`. -/
structure PRFEnsemble (S : Nat → Nat) where
  seedCount : Nat → Nat
  seedCount_pos : ∀ n, 1 ≤ seedCount n
  fn : (n : Nat) → Fin (seedCount n) → OracleCircuit.Circuit
  wellFormed : ∀ n s, (fn n s).WellFormed
  varCount_eq : ∀ n s, (fn n s).varCount = n
  size_le : ∀ n s, (OracleCircuit.encode (fn n s)).length ≤ S n

/-- Exact count of pseudorandom seeds accepted by `P` on slice `n`. -/
def prfHits {S : Nat → Nat} (F : PRFEnsemble S) (P : TruthTableProperty) (n : Nat) : Nat :=
  ((List.finRange (F.seedCount n)).filter fun s => P n (circuitTable n (F.fn n s))).length

/-- Cross-multiplied distinguishing discrepancy `|uniformHits * seedCount - prfHits * 2^(2^n)|`. -/
def prfDistinguishGap {S : Nat → Nat} (F : PRFEnsemble S) (P : TruthTableProperty) (n : Nat) : Nat :=
  let U := 2 ^ (2 ^ n)
  let s := F.seedCount n
  let u := uniformHits P n
  let f := prfHits F P n
  if u * s ≥ f * U then u * s - f * U else f * U - u * s

/-- `D` achieves distinguishing advantage `≥ 1 / invDenom n` between uniform `{0,1}^{2^n}` and `F n`,
expressed identically over `Nat` without rationals or `Classical.choice`. -/
def DistinguishesPRFWithInvAdvantage {S : Nat → Nat} (F : PRFEnsemble S)
    (D : TruthTableProperty) (invDenom : Nat → Nat) (n : Nat) : Prop :=
  F.seedCount n * 2 ^ (2 ^ n) ≤ invDenom n * prfDistinguishGap F D n

/-- Truth-table predicate induced by a poly-time `BinaryMachine` distinguisher. -/
def evalMachineProp (p : BinaryMachine.Program) (c k : Nat) : TruthTableProperty :=
  fun _ T => (BinaryMachine.evaluate p T (c * (T.length + 1) ^ k)).getD false

/-- Cryptographic PRF security against all polynomial-time `BinaryMachine` distinguishers
running in time `O((2^n + 1)^k)` with distinguishing threshold `1 / invDenom n`. -/
def PRFSecure {S : Nat → Nat} (F : PRFEnsemble S) (invDenom : Nat → Nat) : Prop :=
  ∀ (p_dist : BinaryMachine.Program) (c_d k_d : Nat),
    ¬∃ n₀ : Nat, ∀ n ≥ n₀,
      DistinguishesPRFWithInvAdvantage F (evalMachineProp p_dist c_d k_d) invDenom n

private theorem list_filter_eq_nil_of_forall_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (∀ x ∈ xs, p x = false) → xs.filter p = []
  | [], _ => rfl
  | x :: xs, hx => by
      have h0 : p x = false := hx x List.mem_cons_self
      simp only [List.filter_cons, h0, Bool.false_eq_true, ↓reduceIte,
        list_filter_eq_nil_of_forall_false p xs (fun y hy => hx y (List.mem_cons_of_mem x hy))]

theorem prfHits_eq_zero_of_useful {S : Nat → Nat} (F : PRFEnsemble S)
    {P : TruthTableProperty} (hUse : UsefulAgainstBitSize P S) :
    ∃ n₀ : Nat, ∀ n ≥ n₀, prfHits F P n = 0 := by
  obtain ⟨n₀, hn₀⟩ := hUse
  exact ⟨n₀, fun n hn => by
    unfold prfHits
    rw [list_filter_eq_nil_of_forall_false _ (List.finRange (F.seedCount n)) fun s _ =>
      hn₀ n hn (F.fn n s) (F.wellFormed n s) (F.varCount_eq n s) (F.size_le n s)]
    rfl⟩

/-- **Node `D4` Core Lemma (`useful_and_large_distinguishes_prf_with_zero_false_positives`, `Classical.choice`-free):**
Any property that is both `UsefulAgainstBitSize P S` and `LargeDensity P invDenom` achieves
`0` hits on every PRF `F n` (`n ≥ n₀`) while hitting at least `2^(2^n) / invDenom n` uniform
truth tables, thereby attaining distinguishing advantage `≥ 1 / invDenom n`. -/
theorem useful_and_large_distinguishes_prf_with_zero_false_positives
    {S invDenom : Nat → Nat} (F : PRFEnsemble S) {P : TruthTableProperty}
    (hUse : UsefulAgainstBitSize P S) (hLarge : LargeDensity P invDenom) :
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      prfHits F P n = 0 ∧
      2 ^ (2 ^ n) ≤ invDenom n * uniformHits P n ∧
      DistinguishesPRFWithInvAdvantage F P invDenom n := by
  obtain ⟨n₀, hzero⟩ := prfHits_eq_zero_of_useful F hUse
  refine ⟨n₀, fun n hn => ?_⟩
  have hfz : prfHits F P n = 0 := hzero n hn
  have hld : 2 ^ (2 ^ n) ≤ invDenom n * uniformHits P n := hLarge n
  refine ⟨hfz, hld, ?_⟩
  unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap
  dsimp only
  simp only [hfz, Nat.zero_mul, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hmul := Nat.mul_le_mul_left (F.seedCount n) hld
  rwa [show F.seedCount n * (invDenom n * uniformHits P n) =
    invDenom n * (uniformHits P n * F.seedCount n) by ac_rfl] at hmul

/-- **Node `D4` Metatheorem (`razborov_rudich_natural_proofs_barrier`, `Classical.choice`-free):**
If `F` is a `PRFEnsemble` of circuit bit-size `≤ S n` secure against `P`-constructive (`2^n`-polytime
`BinaryMachine`) distinguishers at advantage `1 / invDenom n`, then **no** truth-table property
can simultaneously satisfy `ConstructiveProperty P`, `LargeDensity P invDenom`, and
`UsefulAgainstBitSize P S`. -/
theorem razborov_rudich_natural_proofs_barrier
    {S invDenom : Nat → Nat} (F : PRFEnsemble S) (hSec : PRFSecure F invDenom)
    (P : TruthTableProperty) :
    ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S) := by
  rintro ⟨⟨p_dist, c_d, k_d, hCons⟩, hLarge, hUse⟩
  obtain ⟨n₀, hn₀⟩ := useful_and_large_distinguishes_prf_with_zero_false_positives F hUse hLarge
  apply hSec p_dist c_d k_d
  refine ⟨n₀, fun n hn => ?_⟩
  have hdist := (hn₀ n hn).2.2
  have hagree_uni : uniformHits (evalMachineProp p_dist c_d k_d) n = uniformHits P n := by
    unfold uniformHits evalMachineProp
    congr 1
    refine List.filter_congr fun T hT => ?_
    rw [hCons n T ((mem_allTruthTables_iff n T).mp hT)]; rfl
  have hagree_prf : prfHits F (evalMachineProp p_dist c_d k_d) n = prfHits F P n := by
    unfold prfHits evalMachineProp
    congr 1
    refine List.filter_congr fun s _ => ?_
    rw [hCons n _ (circuitTable_length n (F.fn n s))]; rfl
  unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap at hdist ⊢
  dsimp only at hdist ⊢
  rwa [hagree_uni, hagree_prf]

/-- Choice-free abstract Razborov–Rudich barrier against any distinguisher class `IsEasy` closed
under extensional agreement on `2 ^ n`-bit words (`[propext, Quot.sound]`-only). -/
theorem razborov_rudich_barrier
    {S invDenom : Nat → Nat} (F : PRFEnsemble S)
    (IsEasy : TruthTableProperty → Prop)
    (hSec : ∀ D : TruthTableProperty, IsEasy D →
      ¬∃ n₀ : Nat, ∀ n ≥ n₀, DistinguishesPRFWithInvAdvantage F D invDenom n)
    (P : TruthTableProperty) :
    ¬ (IsEasy P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S) := by
  rintro ⟨hEasy, hLarge, hUse⟩
  obtain ⟨n₀, hn₀⟩ := useful_and_large_distinguishes_prf_with_zero_false_positives F hUse hLarge
  exact hSec P hEasy ⟨n₀, fun n hn => (hn₀ n hn).2.2⟩

/-! ## Section 2 (Node `D5`): Why Trunks A, B & C Evade Razborov–Rudich -/

/-- Characteristic truth-table property picking out `ConstructiveKarpLipton.firstHardTable n (S n)`. -/
def isFirstHardProp (S : Nat → Nat) : TruthTableProperty :=
  fun n T => T == firstHardTable n (S n)

private theorem filter_beq_eq_nil_of_not_mem {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (xs : List α), a ∉ xs → xs.filter (fun x => x == a) = []
  | [], _ => rfl
  | x :: xs, ha => by
      have hne : x ≠ a := fun h => ha (h ▸ List.mem_cons_self)
      simp only [List.filter_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
        filter_beq_eq_nil_of_not_mem a xs fun h => ha (List.mem_cons_of_mem x h)]

private theorem filter_beq_eq_singleton_of_nodup_mem {α : Type} [BEq α] [LawfulBEq α] (a : α) :
    ∀ (xs : List α), xs.Nodup → a ∈ xs → xs.filter (fun x => x == a) = [a]
  | [], _, ha => by cases ha
  | x :: xs, hnd, ha => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hm
      · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte,
          filter_beq_eq_nil_of_not_mem a xs hx_not]
      · have hne : x ≠ a := fun h => hx_not (h ▸ hm)
        simp only [List.filter_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
          filter_beq_eq_singleton_of_nodup_mem a xs hxs_nd hm]

private theorem uniformHits_isFirstHardProp {S : Nat → Nat} {n : Nat} (hn : S n + 1 ≤ 2 ^ n) :
    uniformHits (isFirstHardProp S) n = 1 := by
  have hmem : firstHardTable n (S n) ∈ allTruthTables n :=
    (mem_allTruthTables_iff n _).mpr (firstHardTable_spec hn).1
  unfold uniformHits isFirstHardProp
  rw [filter_beq_eq_singleton_of_nodup_mem (firstHardTable n (S n)) (allTruthTables n)
    (allTruthTables_nodup n) hmem]
  rfl

/-- **Node `D5a` (`firstHardTable_useful_yet_anti_large`, `Classical.choice`-free):**
Trunk B's `isFirstHardProp S` satisfies `UsefulAgainstBitSize` whenever `S n + 1 ≤ 2 ^ n`,
has exact uniform hit count `1` (out of `2 ^ (2 ^ n)` truth tables!), and therefore violates
`LargeDensity` against every `invDenom n < 2 ^ (2 ^ n)`. -/
theorem firstHardTable_useful_yet_anti_large (S : Nat → Nat)
    (hS : ∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) :
    UsefulAgainstBitSize (isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n → uniformHits (isFirstHardProp S) n = 1) ∧
      (∀ invDenom : Nat → Nat, (∃ n : Nat, S n + 1 ≤ 2 ^ n ∧ invDenom n < 2 ^ (2 ^ n)) →
        ¬LargeDensity (isFirstHardProp S) invDenom) := by
  refine ⟨?_, fun _ hn => uniformHits_isFirstHardProp hn, ?_⟩
  · obtain ⟨n₀, hn₀⟩ := hS
    refine ⟨n₀, fun n hn C hwf hvc hlen => beq_false_of_ne fun h => ?_⟩
    exact (firstHardTable_spec (hn₀ n hn)).2.1
      ((mem_coveredTables_iff n (S n) _).mpr ⟨C, hlen, hwf, hvc, h⟩)
  · rintro invDenom ⟨n, hSn, hlt⟩ hLarge
    have h2 := hLarge n
    rw [uniformHits_isFirstHardProp hSn, Nat.mul_one] at h2
    omega

private theorem two_pow_le_nat {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  induction b with
  | zero =>
      obtain rfl : a = 0 := by omega
      exact Nat.le_refl _
  | succ b ih =>
      if hle : a ≤ b then
        rw [Nat.pow_succ]; exact Nat.le_trans (ih hle) (Nat.le_mul_of_pos_right _ (by decide))
      else
        obtain rfl : a = b + 1 := by omega
        exact Nat.le_refl _

private theorem two_pow_lt_nat {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  have h1 : 2 ^ (a + 1) ≤ 2 ^ b := two_pow_le_nat h
  rw [Nat.pow_succ, Nat.mul_two] at h1
  have hpos : 0 < 2 ^ a := Nat.one_le_two_pow
  omega

private theorem lt_two_pow_self : ∀ k : Nat, k < 2 ^ k
  | 0 => by decide
  | k + 1 => by
      have ih := lt_two_pow_self k
      rw [Nat.pow_succ, Nat.mul_two]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega

private theorem two_mul_add_four_le_pow : ∀ d : Nat, 2 * d + 4 ≤ 2 ^ (d + 2)
  | 0 => by decide
  | d + 1 => by
      have ih := two_mul_add_four_le_pow d
      rw [Nat.add_right_comm d 1 2, Nat.pow_succ, Nat.mul_two]; omega

private theorem mul_lt_two_pow_of_ge (d : Nat) :
    ∀ t : Nat, (2 * d + 4 + t) * d < 2 ^ (2 * d + 4 + t)
  | 0 => by
      have h1 : 2 * d + 4 ≤ 2 ^ (d + 2) := two_mul_add_four_le_pow d
      have h2' : d < 2 ^ (d + 2) :=
        Nat.lt_of_lt_of_le (lt_two_pow_self d) (two_pow_le_nat (by omega))
      have hm1 : (2 * d + 4) * d ≤ 2 ^ (d + 2) * d := Nat.mul_le_mul_right d h1
      have hm2 : 2 ^ (d + 2) * d < 2 ^ (d + 2) * 2 ^ (d + 2) :=
        Nat.mul_lt_mul_of_pos_left h2' Nat.one_le_two_pow
      rw [← Nat.pow_add, show d + 2 + (d + 2) = 2 * d + 4 by omega] at hm2
      rw [Nat.add_zero]
      exact Nat.lt_of_le_of_lt hm1 hm2
  | t + 1 => by
      have ih := mul_lt_two_pow_of_ge d t
      have hd1 : d < 2 ^ (2 * d + 4 + t) :=
        Nat.lt_of_lt_of_le (lt_two_pow_self d) (two_pow_le_nat (by omega))
      rw [← Nat.add_assoc (2 * d + 4) t 1, Nat.add_mul, Nat.one_mul,
        Nat.pow_succ, Nat.mul_two]
      omega

/-- Quantitative Trunk B evasion against any quasipolynomial/subexponential largeness denominator
`invDenom n = 2 ^ (n ^ d)` (`Classical.choice`-free). -/
theorem firstHardTable_anti_large_against_quasipoly (S : Nat → Nat)
    (hS : ∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) (d : Nat) :
    ¬LargeDensity (isFirstHardProp S) (fun n => 2 ^ (n ^ d)) := by
  obtain ⟨n₀, hn₀⟩ := hS
  let m := 2 * d + 4 + n₀
  let n := 2 ^ m
  have hn_ge : n₀ ≤ n :=
    Nat.le_trans (Nat.le_add_left n₀ _) (Nat.le_of_lt (lt_two_pow_self m))
  have hnd_lt : n ^ d < 2 ^ n := by
    change (2 ^ m) ^ d < 2 ^ (2 ^ m)
    rw [← Nat.pow_mul]
    exact two_pow_lt_nat (mul_lt_two_pow_of_ge d n₀)
  exact (firstHardTable_useful_yet_anti_large S ⟨n₀, hn₀⟩).2.2
    (fun k => 2 ^ (k ^ d)) ⟨n, hn₀ n hn_ge, two_pow_lt_nat hnd_lt⟩

/-! ### Non-Extensionality of Trunks A & C (`compileTableauWord_non_extensional`) -/

private theorem emitMapRange_len_eq {α : Type}
    (step : α → List BGate × Nat → List BGate × Nat) (ctx : α) (C : Nat)
    (hstep : ∀ gs i, (step ctx (gs, i)).1.length = gs.length + C) :
    ∀ (gs₀ : List BGate) (k : Nat),
      (emitMapRange step ctx gs₀ k).1.length = gs₀.length + k * C ∧
        (emitMapRange step ctx gs₀ k).2.length = k
  | _, 0 => ⟨by simp only [emitMapRange, Nat.zero_mul, Nat.add_zero], rfl⟩
  | gs₀, k + 1 => by
      obtain ⟨ih₁, ih₂⟩ := emitMapRange_len_eq step ctx C hstep gs₀ k
      have hnext := hstep (emitMapRange step ctx gs₀ k).1 k
      have hlen : (emitMapRange step ctx gs₀ (k + 1)).1.length =
          (step ctx ((emitMapRange step ctx gs₀ k).1, k)).1.length := rfl
      refine ⟨by rw [hlen, hnext, ih₁, Nat.add_mul, Nat.one_mul, Nat.add_assoc], ?_⟩
      simp only [emitMapRange, List.length_append, List.length_cons, List.length_nil, ih₂]

private theorem emitOrList_len_eq (m fWire : Nat) (gs₀ : List BGate) (ws : List Nat) :
    (emitOrList m fWire gs₀ ws).1.length = gs₀.length + 4 * ws.length := by
  suffices h : ∀ (gs : List BGate) (f : Nat) (l : List Nat),
      (l.foldl (fun acc u => emitOr m acc.1 acc.2 u) (gs, f)).1.length = gs.length + 4 * l.length from
    h gs₀ fWire ws
  intro gs f l
  induction l generalizing gs f with
  | nil => exact (Nat.add_zero _).symm
  | cons u tl ih =>
      have hor : (emitOr m gs f u).1.length = gs.length + 4 := rfl
      simp only [List.foldl_cons, List.length_cons, ih, hor]; omega

private theorem emitDot_len_eq (m fWire : Nat) (gs₀ : List BGate) (xs ys : List Nat) (K : Nat) :
    (emitDot m fWire gs₀ xs ys K).1.length = gs₀.length + 5 * K := by
  obtain ⟨hmr₁, hmr₂⟩ := emitMapRange_len_eq dotAndStep ((m, fWire), (xs, ys)) 1
    (fun _ _ => rfl) gs₀ K
  have hor := emitOrList_len_eq m fWire
    (emitMapRange dotAndStep ((m, fWire), (xs, ys)) gs₀ K).1
    (emitMapRange dotAndStep ((m, fWire), (xs, ys)) gs₀ K).2
  dsimp only [emitDot]
  rw [hor, hmr₂, hmr₁]; omega

private theorem stepReadHead_len_eq (m fWire W : Nat) (gs₀ : List BGate)
    (pos isSome bit : List Nat) :
    (stepReadHead m fWire W gs₀ pos isSome bit).1.length = gs₀.length + 10 * W + 4 := by
  dsimp only [stepReadHead]
  have d1 := emitDot_len_eq m fWire gs₀ pos isSome W
  have d2 := emitDot_len_eq m fWire (emitDot m fWire gs₀ pos isSome W).1 pos bit W
  change (emitDot m fWire (emitDot m fWire gs₀ pos isSome W).1 pos bit W).1.length + 1 + 1 + 1 + 1 = _
  rw [d2, d1]; omega

private theorem emitStateSymPred_len_eq (p : Program)
    (mode target m fWire sym0 sym1 sym2 : Nat)
    (qWires : List Nat) (Q : Nat) (gs₀ : List BGate) :
    (emitStateSymPred p mode target m fWire sym0 sym1 sym2 qWires Q gs₀).1.length =
      gs₀.length + 13 * Q := by
  dsimp only [emitStateSymPred]
  obtain ⟨hmr₁, _⟩ := emitMapRange_len_eq stateRowStep
    ((p, (mode, target)), (m, (fWire, (sym0, (sym1, sym2))))) 8 (fun _ _ => rfl) gs₀ Q
  rw [emitDot_len_eq, hmr₁]; omega

private theorem stepControlOps_len_eq (p : Program)
    (m fWire Q wSym0 wSym1 wSym2 : Nat) (qWires : List Nat) (gs : List BGate) :
    (stepControlOps p m fWire Q wSym0 wSym1 wSym2 qWires gs).1.length =
      gs.length + 13 * Q ^ 2 + 65 * Q + 13 := by
  let pred := fun (mode target : Nat) (g : List BGate) =>
    emitStateSymPred p mode target m fWire wSym0 wSym1 wSym2 qWires Q g
  have hp : ∀ mode target g, (pred mode target g).1.length = g.length + 13 * Q :=
    fun mode target g => emitStateSymPred_len_eq p mode target m fWire wSym0 wSym1 wSym2 qWires Q g
  let rQW := emitMapRange nextQRowStep
    ((p, m), ((fWire, (wSym0, (wSym1, wSym2))), (qWires, Q))) gs Q
  let rOp1 := pred 1 1 rQW.1
  let rOp2 := pred 1 2 rOp1.1
  let rOp3 := pred 1 3 rOp2.1
  let rOp4 := pred 1 4 rOp3.1
  let rOp5 := pred 1 5 rOp4.1
  have h1 : rQW.1.length = gs.length + Q * (13 * Q) :=
    (emitMapRange_len_eq nextQRowStep _ (13 * Q)
      (fun gs' i => by dsimp only [nextQRowStep]; exact hp 0 i gs') gs Q).1
  have hsq : Q * (13 * Q) = 13 * Q ^ 2 := by rw [Nat.pow_two]; ac_rfl
  change rOp5.1.length + 4 + 1 + 4 + 4 = _
  rw [hp 1 5, hp 1 4, hp 1 3, hp 1 2, hp 1 1, h1, hsq]; omega

private theorem stepUpdateTape_len_eq (m fWire W wStay wOp1 wOp2 wWr wWFT wOp5 : Nat)
    (posWires isSomeWires bitWires : List Nat) (gs : List BGate) :
    (stepUpdateTape m fWire W wStay wOp1 wOp2 wWr wWFT wOp5
      posWires isSomeWires bitWires gs).1.length = gs.length + 27 * W := by
  let rPos := emitMapRange posUpdateStep
    ((m, fWire), ((wStay, (wOp1, wOp2)), (W, posWires))) gs W
  let rIsSome := emitMapRange cellUpdateStep
    ((m, fWire), ((wWr, wWFT), (posWires, isSomeWires))) rPos.1 W
  have hpos := (emitMapRange_len_eq posUpdateStep
    ((m, fWire), ((wStay, (wOp1, wOp2)), (W, posWires))) 11 (fun _ _ => rfl) gs W).1
  have his := (emitMapRange_len_eq cellUpdateStep
    ((m, fWire), ((wWr, wWFT), (posWires, isSomeWires))) 8 (fun _ _ => rfl) rPos.1 W).1
  have hbit := (emitMapRange_len_eq cellUpdateStep
    ((m, fWire), ((wWr, wOp5), (posWires, bitWires))) 8 (fun _ _ => rfl) rIsSome.1 W).1
  change (emitMapRange cellUpdateStep
    ((m, fWire), ((wWr, wOp5), (posWires, bitWires))) rIsSome.1 W).1.length = _
  rw [hbit, his, hpos]; omega

theorem tableauDAG_length_eq (p : Program) (x : Word) (m T : Nat) :
    let Q := p.length + 1
    let W := 2 * T + x.length + m + 2
    (tableauDAG p x m T).1.length =
      2 + T * (13 * Q ^ 2 + 65 * Q + 37 * W + 17) + (10 * W + 4) + 4 * Q + 1 := by
  set Q := p.length + 1
  set W := 2 * T + x.length + m + 2
  have hstep : ∀ ws : WireState, (stepCircuit p m m Q W ws).1.length =
      ws.1.length + (13 * Q ^ 2 + 65 * Q + 37 * W + 17) := fun ws => by
    let rh := stepReadHead m m W ws.1 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2
    let rc := stepControlOps p m m Q rh.2.1 rh.2.2.1 rh.2.2.2 ws.2.1 rh.1
    let rt := stepUpdateTape m m W rc.2.2.1 rc.2.2.2.1 rc.2.2.2.2.1
      rc.2.2.2.2.2.1 rc.2.2.2.2.2.2.1 rc.2.2.2.2.2.2.2 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2 rc.1
    have hr := stepReadHead_len_eq m m W ws.1 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2
    have hc := stepControlOps_len_eq p m m Q rh.2.1 rh.2.2.1 rh.2.2.2 ws.2.1 rh.1
    have hu := stepUpdateTape_len_eq m m W rc.2.2.1 rc.2.2.2.1 rc.2.2.2.2.1
      rc.2.2.2.2.2.1 rc.2.2.2.2.2.2.1 rc.2.2.2.2.2.2.2 ws.2.2.1 ws.2.2.2.1 ws.2.2.2.2 rc.1
    change rt.1.length = _; rw [hu, hc, hr]; omega
  have hrun : ∀ t : Nat, (runStepCircuit p m m Q W (initWireState x m T Q W) t).1.length =
      2 + t * (13 * Q ^ 2 + 65 * Q + 37 * W + 17) := by
    intro t; induction t with
    | zero => simp only [Nat.zero_mul, Nat.add_zero]; rfl
    | succ t ih =>
        change (stepCircuit p m m Q W (runStepCircuit p m m Q W (initWireState x m T Q W) t)).1.length = _
        rw [hstep, ih, Nat.add_mul, Nat.one_mul]; omega
  dsimp only [tableauDAG]
  set wsT := runStepCircuit p m m Q W (initWireState x m T Q W) T
  let rh := stepReadHead m m W wsT.1 wsT.2.2.1 wsT.2.2.2.1 wsT.2.2.2.2
  let accWires := (List.range Q).map fun q =>
    if acceptsState p q then wireAt wsT.2.1 m q else m
  have hrh := stepReadHead_len_eq m m W wsT.1 wsT.2.2.1 wsT.2.2.2.1 wsT.2.2.2.2
  have hor := emitOrList_len_eq m m rh.1 accWires
  have hmap : accWires.length = Q := by simp only [accWires, List.length_map, List.length_range]
  change (emitOrList m m rh.1 accWires).1.length + 1 = _
  rw [hor, hmap, hrh, hrun T]
  omega

/-- Single-state row that ignores symbols `none`/`some false` (invalid opcode `99`) and halts on
`some true` (opcode `0`). -/
def acceptOnTrueRow : List BinaryMachine.Instruction := [(0, 99), (0, 99), (0, 0)]

/-- 1-state `BinaryMachine.Program` accepting inputs whose first bit is `true`. -/
def witnessHeadTrueProg : BinaryMachine.Program := [acceptOnTrueRow]

/-- 2-state `BinaryMachine.Program` with an unreachable duplicate state row computing the
exact same transition function and witness relation on every input and time bound. -/
def witnessHeadTruePaddedProg : BinaryMachine.Program := [acceptOnTrueRow, acceptOnTrueRow]

private theorem action_eq_none_acceptOnTrueRow (K : Nat) (s : Symbol) (t : TapeData) :
    (acceptOnTrueRow[Encodable.encode s]?).bind
      (fun ins => if ins.1 < K then (action ins.2 t).map (ins.1, ·) else none) = none := by
  cases s with
  | none =>
      have h0 : Encodable.encode (none : Symbol) = 0 := rfl
      rw [h0]; change (if 0 < K then (none : Option TapeData).map (0, ·) else none) = none
      split_ifs <;> rfl
  | some b =>
      cases b with
      | false =>
          have h1 : Encodable.encode (some false : Symbol) = 1 := rfl
          rw [h1]; change (if 0 < K then (none : Option TapeData).map (0, ·) else none) = none
          split_ifs <;> rfl
      | true =>
          have h2 : Encodable.encode (some true : Symbol) = 2 := rfl
          rw [h2]; change (if 0 < K then (none : Option TapeData).map (0, ·) else none) = none
          split_ifs <;> rfl

private theorem boundedRun_acceptOnTrue (prog : BinaryMachine.Program)
    (hstep : ∀ t : TapeData, step prog (0, t) = none) :
    ∀ (fuel : Nat) (t : TapeData), (boundedRun prog fuel (0, t)).1 = (0, t)
  | 0, _ => rfl
  | fuel + 1, t => by
      rw [boundedRun_succ]
      simp only [tick, hstep t, boundedRun_acceptOnTrue prog hstep fuel t]

/-- **Node `D5b` (`compileTableauWord_non_extensional`, `Classical.choice`-free):**
Exhibits two explicit `BinaryMachine.Program`s (`witnessHeadTrueProg`, `witnessHeadTruePaddedProg`)
that decide the **exact same** witness predicate `(x ++ w).head? = some true` for every `x, w, T`
(and accept non-empty witnesses whenever `x = []` and `m ≥ 1`), yet produce **distinct**
compiled Cook–Levin formulas `compileTableauWord p₁ x m T ≠ compileTableauWord p₂ x m T`
for every `x, m, T` — certifying that Trunks A & C's white-box tableau reductions are strictly
syntax-sensitive rather than truth-table extensional. -/
theorem compileTableauWord_non_extensional :
    ∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : Word) (m T : Nat) (w : Word), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ m : Nat, 1 ≤ m → ∀ T : Nat,
        ∃ w : Word, w.length = m ∧ BinaryMachine.evaluate p₁ w T = some true) ∧
      (∀ (x : Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T) := by
  have hs1 : ∀ t : TapeData, step witnessHeadTrueProg (0, t) = none := fun t => by
    simp only [step, BinaryMachine.lookup, witnessHeadTrueProg, List.length_singleton]
    exact action_eq_none_acceptOnTrueRow 1 t.2.1 t
  have hs2 : ∀ t : TapeData, step witnessHeadTruePaddedProg (0, t) = none := fun t => by
    simp only [step, BinaryMachine.lookup, witnessHeadTruePaddedProg, List.length_cons, List.length_nil]
    exact action_eq_none_acceptOnTrueRow 2 t.2.1 t
  refine ⟨witnessHeadTrueProg, witnessHeadTruePaddedProg, ?_, ?_, ?_⟩
  · intro x _ T w _
    unfold BinaryMachine.evaluate
    change haltOutput witnessHeadTrueProg (boundedRun witnessHeadTrueProg T (0, ([], _))).1 =
      haltOutput witnessHeadTruePaddedProg (boundedRun witnessHeadTruePaddedProg T (0, ([], _))).1
    rw [boundedRun_acceptOnTrue _ hs1, boundedRun_acceptOnTrue _ hs2]
    rfl
  · intro m hm T
    refine ⟨true :: List.replicate (m - 1) false, by simp only [List.length_cons, List.length_replicate]; omega, ?_⟩
    unfold BinaryMachine.evaluate
    change haltOutput witnessHeadTrueProg (boundedRun witnessHeadTrueProg T (0, ([], _))).1 = some true
    rw [boundedRun_acceptOnTrue _ hs1]
    rfl
  · intro x m T heq
    rw [compileTableauWord_eq, compileTableauWord_eq, SATCertificate.encodeFormula,
      SATCertificate.encodeFormula] at heq
    have hparse := congrArg SATCertificate.parseUnary heq
    rw [SATCertificate.parseUnary_append, SATCertificate.parseUnary_append] at hparse
    have hvar : tableauVarCount witnessHeadTrueProg x m T =
        tableauVarCount witnessHeadTruePaddedProg x m T :=
      (Prod.mk.inj (Option.some.inj hparse)).1
    have h1 := tableauDAG_length_eq witnessHeadTrueProg x m T
    have h2 := tableauDAG_length_eq witnessHeadTruePaddedProg x m T
    change (tableauDAG witnessHeadTrueProg x m T).1.length = _ at h1
    change (tableauDAG witnessHeadTruePaddedProg x m T).1.length = _ at h2
    unfold tableauVarCount at hvar
    rw [h1, h2] at hvar
    simp only [witnessHeadTrueProg, witnessHeadTruePaddedProg, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.reducePow, Nat.reduceMul] at hvar
    have hmul : T * (182 + 37 * (2 * T + x.length + m + 2) + 17) ≤
        T * (312 + 37 * (2 * T + x.length + m + 2) + 17) :=
      Nat.mul_le_mul_left T (by omega)
    omega

/-! ## Section 3 (Node `D6`): `Primrec` Switched Hard Slice & `Peano`-Unprovable Lower Bounds -/

private theorem wordsOfLen_primrec : Primrec ConstructiveKarpLipton.wordsOfLen := by
  let step : List Word → List Word :=
    fun acc => acc.map (false :: ·) ++ acc.map (true :: ·)
  have hstep : Primrec step :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const false) Primrec.snd))
      (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const true) Primrec.snd))
  exact (Primrec.nat_iterate Primrec.id (Primrec.const ([[]] : List Word))
    (hstep.comp Primrec.snd).to₂).of_eq fun k => by
    dsimp only [id]
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem wordsUpTo_primrec : Primrec ConstructiveKarpLipton.wordsUpTo := by
  let step : Nat × List Word → Nat × List Word :=
    fun p => (p.1 + 1, p.2 ++ ConstructiveKarpLipton.wordsOfLen (p.1 + 1))
  have hstep : Primrec step :=
    (Primrec.succ.comp Primrec.fst).pair
      (Primrec.list_append.comp Primrec.snd
        (wordsOfLen_primrec.comp (Primrec.succ.comp Primrec.fst)))
  exact (Primrec.snd.comp (Primrec.nat_iterate Primrec.id (Primrec.const (0, ([[]] : List Word)))
    (hstep.comp Primrec.snd).to₂)).of_eq fun S => by
    suffices h : step^[S] (0, ([[]] : List Word)) = (S, ConstructiveKarpLipton.wordsUpTo S) by
      exact congrArg Prod.snd h
    induction S with
    | zero => rfl
    | succ S ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem twoPow_primrec : Primrec (fun n : Nat => 2 ^ n) := by
  have hstep : Primrec (fun x : Nat => 2 * x) := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  exact (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (hstep.comp Primrec.snd).to₂).of_eq fun n => by
    dsimp only [id]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ, Nat.mul_comm]

private theorem map_range_const {β : Type} (m : Nat) (b : β) :
    (List.range m).map (fun _ => b) = List.replicate m b := by
  apply List.ext_getElem (by simp only [List.length_map, List.length_range, List.length_replicate])
  intro i hi _; simp only [List.getElem_map, List.getElem_replicate]

private theorem list_replicate_primrec {α β : Type} [Primcodable α] [Primcodable β]
    {n : α → Nat} {v : α → β} (hn : Primrec n) (hv : Primrec v) :
    Primrec (fun a => List.replicate (n a) (v a)) :=
  (Primrec.list_map (Primrec.list_range.comp hn) (hv.comp Primrec.fst).to₂).of_eq
    fun a => map_range_const (n a) (v a)

private theorem list_filter_foldl {α : Type} (p : α → Bool) :
    ∀ (xs acc : List α),
      xs.foldl (fun a x => if p x then a ++ [x] else a) acc = acc ++ xs.filter p
  | [], acc => (List.append_nil acc).symm
  | x :: xs, acc => by
      cases hx : p x
      · simp only [List.foldl_cons, List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte,
          list_filter_foldl p xs acc]
      · simp only [List.foldl_cons, List.filter_cons, hx, ↓reduceIte,
          list_filter_foldl p xs (acc ++ [x]), List.append_assoc, List.singleton_append]

private theorem list_filter_primrec {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) :=
  (Primrec.list_foldl hf (Primrec.const ([] : List β))
    (Primrec.cond (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const ([] : List β))))
      (Primrec.fst.comp Primrec.snd)).to₂).of_eq fun a => by
    simpa only [Bool.cond_eq_ite, List.nil_append] using list_filter_foldl (p a) (f a) []

private abbrev GateT := Nat × (Nat × (Nat × List Nat))
private abbrev CircuitT := Nat × (List GateT × Nat)

private def ofGate : OracleCircuit.Gate → GateT
  | .falsum => (0, 0, 0, [])
  | .verum => (1, 0, 0, [])
  | .input i => (2, i, 0, [])
  | .neg i => (3, i, 0, [])
  | .conj i j => (4, i, j, [])
  | .oracle is => (5, 0, 0, is)

private def ofCircuit (c : OracleCircuit.Circuit) : CircuitT :=
  (c.varCount, c.gates.map ofGate, c.output)

private theorem parseUnary_primrec : Primrec OracleCircuit.parseUnary := by
  let step : Bool × Word × Option (Nat × Word) → Option (Nat × Word) :=
    fun p => if p.1 then p.2.2.map (fun q => (q.1 + 1, q.2)) else some (0, p.2.1)
  have hm : Primrec (fun p : Bool × Word × Option (Nat × Word) =>
      p.2.2.map (fun q => (q.1 + 1, q.2))) :=
    Primrec.option_map (Primrec.snd.comp Primrec.snd)
      ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)).to₂
  have hs : Primrec step :=
    (Primrec.cond Primrec.fst hm
      (Primrec.option_some.comp ((Primrec.const 0).pair (Primrec.fst.comp Primrec.snd)))).of_eq
      fun p => by simp only [step, Bool.cond_eq_ite]
  exact (Primrec.list_rec Primrec.id (Primrec.const (none : Option (Nat × Word)))
    (hs.comp Primrec.snd).to₂).of_eq fun xs => by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
        change step (b, xs, List.recOn xs none (fun b l r => step (b, l, r))) = _
        have ih' : List.recOn xs none (fun b l r => step (b, l, r)) = OracleCircuit.parseUnary xs := ih
        rw [ih']
        cases b <;> rfl

private def iterParse {α : Type*} (step : Word → Option (α × Word)) (n : Nat) (xs : Word) :
    Option (List α × Word) :=
  ((fun st : Option (List α × Word) =>
    st.bind fun p => (step p.2).map fun q => (p.1 ++ [q.1], q.2))^[n]) (some ([], xs))

private theorem iterParse_primrec {α : Type*} [Primcodable α] {step : Word → Option (α × Word)}
    (hs : Primrec step) : Primrec₂ (iterParse step) :=
  (Primrec.nat_iterate Primrec.fst
    (Primrec.option_some.comp ((Primrec.const ([] : List α)).pair Primrec.snd))
    ((Primrec.option_bind Primrec.id
      (Primrec.option_map (hs.comp (Primrec.snd.comp Primrec.snd))
        ((Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.const []))).pair
          (Primrec.snd.comp Primrec.snd)).to₂).to₂).comp Primrec.snd).to₂).of_eq fun _ => rfl

private theorem iterParse_spec {α β : Type*} (step : Word → Option (α × Word))
    (orig : Word → Option (β × Word)) (f : β → α)
    (heq : ∀ xs, step xs = (orig xs).map fun p => (f p.1, p.2))
    (recP : Nat → Word → Option (List β × Word))
    (h0 : ∀ xs, recP 0 xs = some ([], xs))
    (hS : ∀ n xs, recP (n + 1) xs = (orig xs).bind fun p =>
      (recP n p.2).map fun q => (p.1 :: q.1, q.2)) (n : Nat) (xs : Word) :
    iterParse step n xs = (recP n xs).map fun r => (r.1.map f, r.2) := by
  let F (st : Option (List α × Word)) := st.bind fun p => (step p.2).map fun q => (p.1 ++ [q.1], q.2)
  have hnone : ∀ k, F^[k] none = none := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply, F, ih, Option.bind_none]
  suffices ∀ k acc ys, F^[k] (some (acc, ys)) = (recP k ys).map fun r => (acc ++ r.1.map f, r.2) by
    simpa only [iterParse, F, List.nil_append] using this n [] xs
  intro k; induction k with
  | zero => intro acc ys; simp only [Function.iterate_zero_apply, h0, Option.map_some, List.map_nil, List.append_nil]
  | succ k ih =>
      intro acc ys
      rw [Function.iterate_succ_apply, hS]
      dsimp only [F]
      rw [Option.bind_some, heq ys]
      rcases orig ys with _ | ⟨b, tail⟩
      · simpa only [Option.map_none, Option.bind_none] using hnone k
      · simp only [Option.map_some, Option.bind_some]
        rw [ih (acc ++ [f b]) tail]
        cases recP k tail <;> simp only [Option.map_none, Option.map_some, List.map_cons,
          List.append_assoc, List.singleton_append]

private theorem parseFields_primrec : Primrec₂ OracleCircuit.parseFields :=
  Primrec₂.of_eq (iterParse_primrec parseUnary_primrec) fun n xs => by
    have h := iterParse_spec OracleCircuit.parseUnary OracleCircuit.parseUnary id
      (fun w => by cases OracleCircuit.parseUnary w <;> rfl)
      OracleCircuit.parseFields (fun _ => rfl) (fun m w => by
        dsimp only [OracleCircuit.parseFields]
        cases OracleCircuit.parseUnary w with
        | none => rfl
        | some q1 =>
            dsimp only [Bind.bind, Option.bind]
            cases OracleCircuit.parseFields m q1.2 <;> rfl) n xs
    simpa only [List.map_id, Option.map_id'] using h

private def parseGateT (xs : Word) : Option (GateT × Word) :=
  if xs.take 3 = [false, false, false] then some ((0, 0, 0, []), xs.drop 3)
  else if xs.take 3 = [false, false, true] then some ((1, 0, 0, []), xs.drop 3)
  else if xs.take 3 = [false, true, false] then
    (OracleCircuit.parseUnary (xs.drop 3)).map fun q => ((2, q.1, 0, []), q.2)
  else if xs.take 3 = [false, true, true] then
    (OracleCircuit.parseUnary (xs.drop 3)).map fun q => ((3, q.1, 0, []), q.2)
  else if xs.take 3 = [true, false, false] then
    (OracleCircuit.parseUnary (xs.drop 3)).bind fun q1 =>
      (OracleCircuit.parseUnary q1.2).map fun q2 => ((4, q1.1, q2.1, []), q2.2)
  else if xs.take 3 = [true, false, true] then
    (OracleCircuit.parseUnary (xs.drop 3)).bind fun q1 =>
      (OracleCircuit.parseFields q1.1 q1.2).map fun q2 => ((5, 0, 0, q2.1), q2.2)
  else none

private theorem parseGateT_eq (xs : Word) :
    parseGateT xs = (OracleCircuit.parseGate xs).map fun p => (ofGate p.1, p.2) := by
  unfold parseGateT OracleCircuit.parseGate
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
  · rfl
  · cases b0 <;> rfl
  · cases b0 <;> cases b1 <;> rfl
  · cases b0 <;> cases b1 <;> cases b2
    · rfl
    · rfl
    · simp [List.take, List.drop]; cases OracleCircuit.parseUnary rest <;> rfl
    · simp [List.take, List.drop]; cases OracleCircuit.parseUnary rest <;> rfl
    · simp [List.take, List.drop]
      cases OracleCircuit.parseUnary rest with
      | none => rfl
      | some q1 =>
          dsimp only [Option.bind]
          cases OracleCircuit.parseUnary q1.2 <;> rfl
    · simp [List.take, List.drop]
      cases OracleCircuit.parseUnary rest with
      | none => rfl
      | some q1 =>
          dsimp only [Option.bind]
          cases OracleCircuit.parseFields q1.1 q1.2 <;> rfl
    · rfl
    · rfl

private theorem parseGateT_primrec : Primrec parseGateT := by
  have mkG : Primrec (fun t : (Nat × Nat) × (Nat × List Nat) => (t.1.1, t.1.2, t.2.1, t.2.2)) :=
    (Primrec.fst.comp Primrec.fst).pair
      ((Primrec.snd.comp Primrec.fst).pair
        ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.snd)))
  have htake : Primrec (fun xs : Word => xs.take 3) :=
    Primrec.list_take.comp (Primrec.const 3) Primrec.id
  have hdrop : Primrec (fun xs : Word => xs.drop 3) :=
    Primrec.list_drop.comp (Primrec.const 3) Primrec.id
  have hpu : Primrec (fun xs : Word => OracleCircuit.parseUnary (xs.drop 3)) :=
    parseUnary_primrec.comp hdrop
  have hb2 := Primrec.option_map hpu
    ((mkG.comp (((Primrec.const 2).pair (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.const (0, ([] : List Nat))))).pair (Primrec.snd.comp Primrec.snd)).to₂
  have hb3 := Primrec.option_map hpu
    ((mkG.comp (((Primrec.const 3).pair (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.const (0, ([] : List Nat))))).pair (Primrec.snd.comp Primrec.snd)).to₂
  have hb4 := Primrec.option_bind hpu
    (Primrec.option_map (parseUnary_primrec.comp (Primrec.snd.comp Primrec.snd))
      ((mkG.comp (((Primrec.const 4).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
        ((Primrec.fst.comp Primrec.snd).pair (Primrec.const ([] : List Nat))))).pair
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  have hb5 := Primrec.option_bind hpu
    (Primrec.option_map
      (parseFields_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      ((mkG.comp ((Primrec.const (5, 0)).pair ((Primrec.const 0).pair (Primrec.fst.comp Primrec.snd)))).pair
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  exact (Primrec.ite (Primrec.eq.comp htake (Primrec.const [false, false, false]))
    (Primrec.option_some.comp ((Primrec.const ((0 : Nat), (0 : Nat), (0 : Nat), ([] : List Nat))).pair hdrop))
    (Primrec.ite (Primrec.eq.comp htake (Primrec.const [false, false, true]))
      (Primrec.option_some.comp ((Primrec.const ((1 : Nat), (0 : Nat), (0 : Nat), ([] : List Nat))).pair hdrop))
    (Primrec.ite (Primrec.eq.comp htake (Primrec.const [false, true, false])) hb2
    (Primrec.ite (Primrec.eq.comp htake (Primrec.const [false, true, true])) hb3
    (Primrec.ite (Primrec.eq.comp htake (Primrec.const [true, false, false])) hb4
    (Primrec.ite (Primrec.eq.comp htake (Primrec.const [true, false, true])) hb5
      (Primrec.const none))))))).of_eq fun _ => rfl

private def parseGatesT (n : Nat) (xs : Word) : Option (List GateT × Word) :=
  iterParse parseGateT n xs

private theorem parseGatesT_eq (n : Nat) (xs : Word) :
    parseGatesT n xs = (OracleCircuit.parseGates n xs).map fun r => (r.1.map ofGate, r.2) :=
  iterParse_spec parseGateT OracleCircuit.parseGate ofGate parseGateT_eq
    OracleCircuit.parseGates (fun _ => rfl)
    (fun m w => by
      dsimp only [OracleCircuit.parseGates]
      cases OracleCircuit.parseGate w with
      | none => rfl
      | some q1 =>
          dsimp only [Bind.bind, Option.bind]
          cases OracleCircuit.parseGates m q1.2 <;> rfl) n xs

private theorem parseGatesT_primrec : Primrec₂ parseGatesT :=
  iterParse_primrec parseGateT_primrec

private def gateValidT (vc pr : Nat) (g : GateT) : Bool :=
  if g.1 = 0 ∨ g.1 = 1 then true
  else if g.1 = 2 then decide (g.2.1 < vc)
  else if g.1 = 3 then decide (g.2.1 < pr)
  else if g.1 = 4 then decide (g.2.1 < pr ∧ g.2.2.1 < pr)
  else decide (∀ k < g.2.2.2.length, g.2.2.2.getD k 0 < pr)

private theorem gateValidT_ofGate (vc pr : Nat) (g : OracleCircuit.Gate) :
    gateValidT vc pr (ofGate g) = g.valid vc pr := by
  cases g with
  | falsum | verum => rfl
  | input _ | neg _ | conj _ _ => rfl
  | oracle is =>
      change decide (∀ k < is.length, is.getD k 0 < pr) = is.all (fun x => decide (x < pr))
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, List.all_eq_true]
      exact ⟨fun h x hx => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] using h k hk,
        fun h k hk => by
          simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] using
            h is[k] (List.getElem_mem hk)⟩

private theorem gateValidT_primrec :
    Primrec (fun t : Nat × (Nat × GateT) => gateValidT t.1 t.2.1 t.2.2) := by
  have p_tag : Primrec (fun t : Nat × (Nat × GateT) => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have p_i : Primrec (fun t : Nat × (Nat × GateT) => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have p_j : Primrec (fun t : Nat × (Nat × GateT) => t.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have p_is : Primrec (fun t : Nat × (Nat × GateT) => t.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have p_pr : Primrec (fun t : Nat × (Nat × GateT) => t.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hlt : Primrec₂ (fun a b : Nat => decide (a < b)) := Primrec.nat_lt.decide
  have hgetD : Primrec₂ (fun (l : List Nat) (k : Nat) => l.getD k 0) :=
    (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const 0)).of_eq fun p => by
      simp only [List.getD_eq_getElem?_getD]
  have hall : Primrec (fun p : Nat × List Nat => decide (∀ k < p.2.length, p.2.getD k 0 < p.1)) := by
    classical
    exact (PrimrecPred.forall_lt' (Primrec.list_length.comp Primrec.snd)
      (PrimrecRel.mk (Primrec.nat_lt.comp
        (hgetD.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.fst.comp Primrec.fst)))).decide
  exact (Primrec.cond
    (Primrec.or.comp ((Primrec.eq.comp p_tag (Primrec.const 0)).decide)
      ((Primrec.eq.comp p_tag (Primrec.const 1)).decide)) (Primrec.const true)
    (Primrec.cond ((Primrec.eq.comp p_tag (Primrec.const 2)).decide) (hlt.comp p_i Primrec.fst)
    (Primrec.cond ((Primrec.eq.comp p_tag (Primrec.const 3)).decide) (hlt.comp p_i p_pr)
    (Primrec.cond ((Primrec.eq.comp p_tag (Primrec.const 4)).decide)
      (Primrec.and.comp (hlt.comp p_i p_pr) (hlt.comp p_j p_pr))
      (hall.comp (p_pr.pair p_is)))))).of_eq fun ⟨vc, pr, tag, i, j, is⟩ => by
    unfold gateValidT
    rcases tag with _ | _ | _ | _ | _ | _ <;> simp only [Bool.cond_eq_ite, Bool.or_eq_true,
      decide_eq_true_eq, ↓reduceIte, true_or, or_true, Nat.add_one_ne_zero, reduceCtorEq,
      Bool.decide_and]

private def wellFormedT (c : CircuitT) : Bool :=
  decide (c.2.2 < c.2.1.length ∧
    ∀ i < c.2.1.length, gateValidT c.1 i (c.2.1.getD i (0, 0, 0, [])) = true)

private theorem wellFormedT_ofCircuit (c : OracleCircuit.Circuit) :
    wellFormedT (ofCircuit c) = decide c.WellFormed := by
  unfold wellFormedT ofCircuit OracleCircuit.Circuit.WellFormed
  apply decide_eq_decide.mpr; simp only [List.length_map]
  exact ⟨fun ⟨ho, hg⟩ => ⟨ho, fun i => by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      Option.map_some, Option.getD_some, gateValidT_ofGate] using hg i.val i.isLt⟩,
    fun ⟨ho, hg⟩ => ⟨ho, fun i hi => by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some, gateValidT_ofGate] using hg ⟨i, hi⟩⟩⟩

private theorem wellFormedT_primrec : Primrec wellFormedT := by
  have p_gs : Primrec (fun c : CircuitT => c.2.1) := Primrec.fst.comp Primrec.snd
  have p_out : Primrec (fun c : CircuitT => c.2.2) := Primrec.snd.comp Primrec.snd
  have hg : Primrec (fun p : CircuitT × Nat => p.1.2.1.getD p.2 (0, 0, 0, ([] : List Nat))) :=
    (Primrec.option_getD.comp (Primrec.list_getElem?.comp (p_gs.comp Primrec.fst) Primrec.snd)
      (Primrec.const (0, 0, 0, ([] : List Nat)))).of_eq fun p => by
      simp only [List.getD_eq_getElem?_getD]
  classical
  exact ((Primrec.nat_lt.comp p_out (Primrec.list_length.comp p_gs)).and
    (PrimrecPred.forall_lt' (Primrec.list_length.comp p_gs)
      (PrimrecRel.mk (Primrec.eq.comp
        (gateValidT_primrec.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.pair hg)))
        (Primrec.const true))))).decide.of_eq fun _ => rfl

private def parseCircuitT (xs : Word) : Option CircuitT :=
  (OracleCircuit.parseUnary xs).bind fun p1 =>
  (OracleCircuit.parseUnary p1.2).bind fun p2 =>
  (OracleCircuit.parseUnary p2.2).bind fun p3 =>
  (parseGatesT p2.1 p3.2).bind fun p4 =>
  if p4.2 = [] ∧ wellFormedT (p1.1, p4.1, p3.1) = true then some (p1.1, p4.1, p3.1) else none

private theorem parseCircuitT_eq (xs : Word) :
    parseCircuitT xs = (OracleCircuit.parse xs).map ofCircuit := by
  unfold parseCircuitT OracleCircuit.parse OracleCircuit.parseRaw
  rcases OracleCircuit.parseUnary xs with _ | ⟨vc, t1⟩; · rfl
  simp only [Option.bind_eq_bind, Option.bind_some]
  rcases OracleCircuit.parseUnary t1 with _ | ⟨ng, t2⟩; · rfl
  simp only [Option.bind_some]
  rcases OracleCircuit.parseUnary t2 with _ | ⟨out, t3⟩; · rfl
  simp only [Option.bind_some, parseGatesT_eq]
  rcases OracleCircuit.parseGates ng t3 with _ | ⟨gs, rest⟩; · rfl
  by_cases hr : rest = []
  · subst hr
    have hwf := wellFormedT_ofCircuit ⟨vc, gs, out⟩
    simp only [ofCircuit, Option.map_some, Option.bind_some, true_and] at hwf ⊢
    by_cases hwf' : OracleCircuit.Circuit.WellFormed ⟨vc, gs, out⟩
    · simp only [hwf, hwf', decide_true, ↓reduceIte, Option.bind_some, Option.map_some]; rfl
    · simp only [hwf, hwf', decide_false, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
        Option.map_none]
  · simp only [Option.map_some, Option.bind_some, hr, false_and, ↓reduceIte]; rfl

private theorem parseCircuitT_primrec : Primrec parseCircuitT := by
  have h1 := Primrec.option_bind parseUnary_primrec
    (Primrec.option_map (parseUnary_primrec.comp (Primrec.snd.comp Primrec.snd))
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd).to₂).to₂
  have h2 := Primrec.option_bind h1
    (Primrec.option_map (parseUnary_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      ((((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))).pair (Primrec.fst.comp Primrec.snd)))).pair
        (Primrec.snd.comp Primrec.snd)).to₂).to₂
  have hmk : Primrec (fun r : ((Nat × (Nat × Nat)) × Word) × (List GateT × Word) =>
      (r.1.1.1, r.2.1, r.1.1.2.2)) :=
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))))
  exact (Primrec.option_bind h2
    (Primrec.option_bind
      (parseGatesT_primrec.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd))
      (Primrec.ite
        ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])).and
          (Primrec.eq.comp (wellFormedT_primrec.comp (hmk.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
            (Primrec.const true)))
        (Primrec.option_some.comp (hmk.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)))
        (Primrec.const none)).to₂).to₂).of_eq fun xs => by
    unfold parseCircuitT
    rcases OracleCircuit.parseUnary xs with _ | p1; · rfl
    simp only [Option.bind_some]
    rcases OracleCircuit.parseUnary p1.2 with _ | p2; · rfl
    simp only [Option.map_some, Option.bind_some]
    cases OracleCircuit.parseUnary p2.2 <;> simp only [Option.map_none, Option.map_some,
      Option.bind_none, Option.bind_some]

private def evalGatePureT (z vs : Word) (g : GateT) : Bool :=
  if g.1 = 0 then false
  else if g.1 = 1 then true
  else if g.1 = 2 then OracleCircuit.lookup z g.2.1
  else if g.1 = 3 then !(OracleCircuit.lookup vs g.2.1)
  else if g.1 = 4 then OracleCircuit.lookup vs g.2.1 && OracleCircuit.lookup vs g.2.2.1
  else false

private def evaluatePureT (c : CircuitT) (z : Word) : Bool :=
  OracleCircuit.lookup (c.2.1.foldl (fun vs g => vs ++ [evalGatePureT z vs g]) []) c.2.2

private theorem evaluatePureT_ofCircuit (c : OracleCircuit.Circuit) (z : Word) :
    evaluatePureT (ofCircuit c) z = evalPure c z := by
  unfold evaluatePureT evalPure OracleCircuit.evaluate ofCircuit
  suffices ∀ (gs : List OracleCircuit.Gate) (vs : Word),
      (gs.map ofGate).foldl (fun acc g => acc ++ [evalGatePureT z acc g]) vs =
        OracleCircuit.evalGates emptyOracle z gs vs from
    congrArg (OracleCircuit.lookup · c.output) (this c.gates [])
  intro gs; induction gs with
  | nil => intro _; rfl
  | cons g gs ih =>
      intro vs
      cases g <;> exact ih _

private def circuitTableT (n : Nat) (c : CircuitT) : Word :=
  (wordsOfLen n).map fun z => evaluatePureT c z

private theorem circuitTableT_ofCircuit (n : Nat) (c : OracleCircuit.Circuit) :
    circuitTableT n (ofCircuit c) = circuitTable n c := by
  simp only [circuitTableT, circuitTable]
  exact List.map_congr_left fun z _ => evaluatePureT_ofCircuit c z

private def coveredTablesT (n S : Nat) : List Word :=
  (wordsUpTo S).filterMap fun xs =>
    (parseCircuitT xs).bind fun c =>
      if c.1 = n then some (circuitTableT n c) else none

private theorem coveredTablesT_eq (n S : Nat) :
    coveredTablesT n S = coveredTables n S := by
  unfold coveredTablesT coveredTables
  congr 1
  funext xs
  rw [parseCircuitT_eq]
  cases OracleCircuit.parse xs with
  | none => rfl
  | some c =>
      dsimp only [Option.map_some, Option.bind_some, ofCircuit]
      split_ifs
      · exact congrArg some (circuitTableT_ofCircuit n c)
      · rfl

private theorem list_filterMap_foldl {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (acc : List β),
      xs.foldl (fun a x => Option.rec a (fun val => a ++ [val]) (f x)) acc = acc ++ xs.filterMap f
  | [], acc => (List.append_nil acc).symm
  | x :: xs, acc => by
      cases hx : f x with
      | none => simp only [List.foldl_cons, hx, List.filterMap_cons, list_filterMap_foldl f xs acc]
      | some val =>
          simp only [List.foldl_cons, hx, List.filterMap_cons, list_filterMap_foldl f xs (acc ++ [val]),
            List.append_assoc, List.singleton_append]

private theorem list_filterMap_primrec {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {f : α → β → Option γ} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec (fun a => (l a).filterMap (f a)) := by
  let g : α × (List γ × β) → List γ := fun p =>
    Option.rec p.2.1 (fun val => p.2.1 ++ [val]) (f p.1 p.2.2)
  have hg : Primrec g :=
    Primrec.option_casesOn (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
      (Primrec.fst.comp Primrec.snd)
      (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : List γ)))).to₂
  exact (Primrec.list_foldl hl (Primrec.const ([] : List γ)) hg.to₂).of_eq
    fun a => list_filterMap_foldl (f a) (l a) []

private theorem coveredTables_primrec : Primrec₂ coveredTables := by
  have hlk : Primrec₂ OracleCircuit.lookup :=
    (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const false)).of_eq fun _ => rfl
  have hgate : Primrec (fun t : Word × (Word × GateT) => evalGatePureT t.1 t.2.1 t.2.2) := by
    have p_z : Primrec (fun t : Word × (Word × GateT) => t.1) := Primrec.fst
    have p_vs : Primrec (fun t : Word × (Word × GateT) => t.2.1) := Primrec.fst.comp Primrec.snd
    have p_g : Primrec (fun t : Word × (Word × GateT) => t.2.2) := Primrec.snd.comp Primrec.snd
    have p_tag := Primrec.fst.comp p_g
    have p_i := Primrec.fst.comp (Primrec.snd.comp p_g)
    have p_j := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp p_g))
    exact (Primrec.cond ((Primrec.eq.comp p_tag (Primrec.const 0)).decide) (Primrec.const false)
      (Primrec.cond ((Primrec.eq.comp p_tag (Primrec.const 1)).decide) (Primrec.const true)
      (Primrec.cond ((Primrec.eq.comp p_tag (Primrec.const 2)).decide) (hlk.comp p_z p_i)
      (Primrec.cond ((Primrec.eq.comp p_tag (Primrec.const 3)).decide) (Primrec.not.comp (hlk.comp p_vs p_i))
      (Primrec.cond ((Primrec.eq.comp p_tag (Primrec.const 4)).decide)
        (Primrec.and.comp (hlk.comp p_vs p_i) (hlk.comp p_vs p_j))
        (Primrec.const false)))))).of_eq fun ⟨z, vs, g⟩ => by
      unfold evalGatePureT
      rcases g with ⟨tag, i, j, is⟩
      rcases tag with _ | _ | _ | _ | _ | _ <;> simp only [Bool.cond_eq_ite, decide_eq_true_eq,
        ↓reduceIte, Nat.add_one_ne_zero, reduceCtorEq]
  have heval : Primrec₂ evaluatePureT := by
    have p_gs : Primrec (fun p : CircuitT × Word => p.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have p_out : Primrec (fun p : CircuitT × Word => p.1.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
    have hstep : Primrec₂ (fun (a : CircuitT × Word) (p : Word × GateT) => p.1 ++ [evalGatePureT a.2 p.1 p.2]) :=
      (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.list_cons.comp
          (hgate.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))
          (Primrec.const ([] : Word)))).to₂
    exact (hlk.comp (Primrec.list_foldl p_gs (Primrec.const ([] : Word)) hstep) p_out).of_eq fun _ => rfl
  have htab : Primrec₂ circuitTableT :=
    (Primrec.list_map (wordsOfLen_primrec.comp Primrec.fst)
      (heval.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).of_eq fun _ => rfl
  have hstep : Primrec (fun p : (Nat × Nat) × Word =>
      (parseCircuitT p.2).bind fun c => if c.1 = p.1.1 then some (circuitTableT p.1.1 c) else none) :=
    (Primrec.option_bind (parseCircuitT_primrec.comp Primrec.snd)
      (Primrec.ite
        (Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.option_some.comp (htab.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
        (Primrec.const none)).to₂).of_eq fun _ => rfl
  exact (list_filterMap_primrec (wordsUpTo_primrec.comp Primrec.snd) hstep.to₂).of_eq
    fun p => coveredTablesT_eq p.1 p.2

private theorem list_find?_eq_filter_head? {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.find? p = (xs.filter p).head?
  | [] => rfl
  | x :: xs => by
      cases hx : p x
      · simp only [List.find?, List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte]
        exact list_find?_eq_filter_head? p xs
      · simp only [List.find?, List.filter_cons, hx, ↓reduceIte, List.head?_cons]

/-- **Node `D6` (`firstHardTable_primrec`):** `ConstructiveKarpLipton.firstHardTable` is
primitive recursive as a binary function `(n, S) ↦ firstHardTable n S`. -/
theorem firstHardTable_primrec : Primrec₂ firstHardTable := by
  let inCov : (Nat × Nat) × Word → Bool := fun p =>
    !decide (((coveredTables p.1.1 p.1.2).filter (fun U => decide (U = p.2))).length = 0)
  have hinCov : Primrec inCov := by
    have hf : Primrec (fun p : (Nat × Nat) × Word =>
        (coveredTables p.1.1 p.1.2).filter (fun U => decide (U = p.2))) :=
      (list_filter_primrec
        (coveredTables_primrec.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
        (Primrec.eq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).decide.to₂).of_eq fun _ => rfl
    exact (Primrec.not.comp ((Primrec.eq.comp (Primrec.list_length.comp hf) (Primrec.const 0)).decide)).of_eq
      fun _ => rfl
  have hfind : Primrec (fun p : Nat × Nat =>
      ((wordsOfLen (2 ^ p.1)).filter (fun T => !inCov (p, T))).head?.getD []) :=
    (Primrec.option_getD.comp
      (Primrec.list_head?.comp
        (list_filter_primrec
          (wordsOfLen_primrec.comp (twoPow_primrec.comp Primrec.fst))
          (Primrec.not.comp hinCov).to₂))
      (Primrec.const ([] : Word))).of_eq fun _ => rfl
  refine hfind.of_eq fun p => ?_
  unfold firstHardTable
  rw [list_find?_eq_filter_head?]
  congr 1
  congr 1
  apply List.filter_congr
  intro T _
  have hmem : decide (T ∈ coveredTables p.1 p.2) =
      !decide (((coveredTables p.1 p.2).filter (fun U => decide (U = T))).length = 0) := by
    by_cases hm : T ∈ coveredTables p.1 p.2
    · have hne : ((coveredTables p.1 p.2).filter (fun U => decide (U = T))).length ≠ 0 := fun heq => by
        have hmemf : T ∈ (coveredTables p.1 p.2).filter (fun U => decide (U = T)) :=
          List.mem_filter.mpr ⟨hm, decide_eq_true rfl⟩
        rw [List.length_eq_zero_iff.mp heq] at hmemf
        cases hmemf
      simp only [hm, decide_true, hne, decide_false, Bool.not_false]
    · have heq : (coveredTables p.1 p.2).filter (fun U => decide (U = T)) = [] :=
        List.filter_eq_nil_iff.mpr fun U hU => by simp only [decide_eq_true_eq]; exact fun h => hm (h ▸ hU)
      simp only [hm, decide_false, heq, List.length_nil, decide_true, Bool.not_true]
  simp only [inCov, hmem]

/-- Bounded Peano contradiction-proof trigger: `true` iff some `d ≤ n` satisfies
`checkProofPeanoNat d 13 = true` (`checkProofPeanoAST d ⌜⊥⌝`). -/
def switchedCollapseTrigger (n : Nat) : Bool :=
  (List.range (n + 1)).any fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d 13

theorem switchedCollapseTrigger_iff (n : Nat) :
    switchedCollapseTrigger n = true ↔
      ∃ d ≤ n, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof
        FFL.FirstOrder.Arithmetic.Peano d
        (⌜(⊥ : FFL.FirstOrder.ArithmeticSentence)⌝ : ℕ) := by
  unfold switchedCollapseTrigger
  rw [List.any_eq_true]
  simp only [List.mem_range, Nat.lt_succ_iff,
    PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff,
    PNP.FiniteObstruction.badCode, PNP.ComputablePeanoProof.quote_falsum_eq_thirteen]

theorem switchedCollapseTrigger_primrec : Primrec switchedCollapseTrigger := by
  classical
  have hrel : PrimrecRel (fun _n d : Nat =>
      PNP.ComputablePeanoProof.checkProofPeanoNat d 13 = true) :=
    PrimrecRel.mk (Primrec.eq.comp
      (PNP.ComputablePeanoProof.checkProofPeanoNat_primrec.comp Primrec.snd (Primrec.const 13))
      (Primrec.const true))
  exact (PrimrecPred.exists_lt' (Primrec.succ.comp Primrec.id) hrel).decide.of_eq fun n => by
    apply Bool.eq_iff_iff.mpr
    simp only [switchedCollapseTrigger, decide_eq_true_eq, List.any_eq_true,
      List.mem_range, Nat.lt_succ_iff, id_eq]

/-- **Switched Hard Truth-Table Generator (`switchedHardTable`):**
Checks whether any proof code `d ≤ n` verifies a contradiction proof in `Peano` (`checkProofPeanoAST d ⌜⊥⌝`);
if yes, outputs the trivial all-`false` table `List.replicate (2 ^ n) false`; otherwise outputs
`ConstructiveKarpLipton.firstHardTable n S`. -/
def switchedHardTable (n S : Nat) : Word :=
  if switchedCollapseTrigger n then List.replicate (2 ^ n) false
  else ConstructiveKarpLipton.firstHardTable n S

theorem switchedHardTable_primrec : Primrec₂ switchedHardTable :=
  (Primrec.cond (switchedCollapseTrigger_primrec.comp Primrec.fst)
    (list_replicate_primrec (twoPow_primrec.comp Primrec.fst) (Primrec.const false))
    (firstHardTable_primrec.comp Primrec.fst Primrec.snd)).of_eq fun p => by
    simp only [switchedHardTable, Bool.cond_eq_ite]

/-- Constant-`false` `n`-variable circuit `⟨n, [.falsum], 0⟩` of exact bit-size `n + 7`. -/
def constFalseCircuit (n : Nat) : OracleCircuit.Circuit :=
  ⟨n, [.falsum], 0⟩

theorem constFalseCircuit_wellFormed (n : Nat) : (constFalseCircuit n).WellFormed := by
  refine ⟨by simp only [constFalseCircuit, List.length_singleton, Nat.zero_lt_one], fun i => ?_⟩
  have hi : i.val = 0 := Nat.lt_one_iff.mp i.isLt
  simp only [constFalseCircuit, List.getElem_cons_zero, hi]; rfl

theorem constFalseCircuit_encode_length (n : Nat) :
    (OracleCircuit.encode (constFalseCircuit n)).length = n + 7 := by
  simp only [constFalseCircuit, OracleCircuit.encode, OracleCircuit.encodeGates,
    OracleCircuit.encodeGate, OracleCircuit.unary, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil]

private theorem lookup_replicate_false : ∀ (m k : Nat),
    OracleCircuit.lookup (List.replicate m false) k = false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | m + 1, k + 1 => lookup_replicate_false m k

theorem constFalseCircuit_computesSlice (n : Nat) :
    ComputesSlice (constFalseCircuit n) (evalTable n (List.replicate (2 ^ n) false)) n := by
  refine ⟨constFalseCircuit_wellFormed n, rfl, fun z hz => ?_⟩
  simp only [evalPure, OracleCircuit.evaluate, constFalseCircuit, OracleCircuit.evalGates,
    OracleCircuit.Gate.eval, OracleCircuit.lookup, evalTable, hz, ↓reduceIte]
  exact (lookup_replicate_false (2 ^ n) (wordIndex n z)).symm

private theorem add_seven_le_two_pow_sub_one : ∀ k : Nat, (k + 4) + 7 ≤ 2 ^ (k + 4) - 1
  | 0 => by decide
  | k + 1 => by
      have ih := add_seven_le_two_pow_sub_one k
      rw [show (k + 1) + 4 = (k + 4) + 1 by omega, Nat.pow_succ, Nat.mul_two]
      omega

private theorem firstHardTable_not_hasCircuit {n S : Nat} (hS : S + 1 ≤ 2 ^ n) :
    ¬HasCircuitOfBitSize (evalTable n (firstHardTable n S)) n S := by
  rintro ⟨C, hlen, hwf, hvc, heval⟩
  obtain ⟨hT_len, hT_not_mem, _⟩ := firstHardTable_spec hS
  have htable_eq : circuitTable n C = firstHardTable n S := by
    calc
      circuitTable n C = (wordsOfLen n).map (evalTable n (firstHardTable n S)) :=
        List.map_congr_left fun z hz => heval z ((mem_wordsOfLen_iff n z).mp hz)
      _ = firstHardTable n S := map_evalTable_eq_of_length hT_len
  exact hT_not_mem ((mem_coveredTables_iff n S _).mpr ⟨C, hlen, hwf, hvc, htable_eq⟩)

section NatStandardConsistency

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-- **Node `D6a` (`switchedHardTable_genuinely_hard_in_nat`):**
Assuming `[Entailment.Consistent Peano]`, the trigger
`switchedCollapseTrigger n` is `false` for every `n`, so `switchedHardTable n S = firstHardTable n S`
always holds in `ℕ`, and whenever `S + 1 ≤ 2 ^ n`, **no** circuit of encoded bit-size `≤ S`
computes `switchedHardTable n S` on `{0,1}^n`. -/
theorem switchedHardTable_genuinely_hard_in_nat
    [Entailment.Consistent Peano] :
    (∀ n : Nat, switchedCollapseTrigger n = false) ∧
    (∀ n S : Nat, switchedHardTable n S = firstHardTable n S) ∧
    (∀ n S : Nat, S + 1 ≤ 2 ^ n →
      ¬HasCircuitOfBitSize (evalTable n (switchedHardTable n S)) n S) := by
  have hc : Peano.Consistent ℕ := (standard_consistent Peano).mpr inferInstance
  have htrig : ∀ n : Nat, switchedCollapseTrigger n = false := fun n =>
    Bool.eq_false_iff.mpr fun htr => by
      obtain ⟨d, _, hd⟩ := (switchedCollapseTrigger_iff n).mp htr
      exact hc ⟨d, hd⟩
  have heq : ∀ n S : Nat, switchedHardTable n S = firstHardTable n S := fun n S => by
    simp only [switchedHardTable, htrig n, Bool.false_eq_true, ↓reduceIte]
  exact ⟨htrig, heq, fun n S hS hhas => by
    rw [heq n S] at hhas
    exact firstHardTable_not_hasCircuit hS hhas⟩

end NatStandardConsistency

/-- **Exact Trigger–Collapse Equivalence (`switchedHardTable_collapses_iff`):**
For every `n ≥ 4` and circuit threshold `S = 2 ^ n - 1`, `switchedHardTable n (2 ^ n - 1)` drops
into `HasCircuitOfBitSize` (via `constFalseCircuit n` of bit-size `n + 7 ≤ 2 ^ n - 1`) **if and
only if** `switchedCollapseTrigger n = true`. -/
theorem switchedHardTable_collapses_iff (n : Nat) (hn : 4 ≤ n) :
    HasCircuitOfBitSize (evalTable n (switchedHardTable n (2 ^ n - 1))) n (2 ^ n - 1) ↔
      switchedCollapseTrigger n = true := by
  constructor
  · intro hhas
    by_contra hnt
    have hff : switchedCollapseTrigger n = false := Bool.eq_false_iff.mpr hnt
    rw [show switchedHardTable n (2 ^ n - 1) = firstHardTable n (2 ^ n - 1) by
      simp only [switchedHardTable, hff, Bool.false_eq_true, ↓reduceIte]] at hhas
    have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    exact firstHardTable_not_hasCircuit (by omega) hhas
  · intro htr
    rw [show switchedHardTable n (2 ^ n - 1) = List.replicate (2 ^ n) false by
      simp only [switchedHardTable, htr, ↓reduceIte]]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hlen : (OracleCircuit.encode (constFalseCircuit (k + 4))).length ≤ 2 ^ (k + 4) - 1 := by
      rw [constFalseCircuit_encode_length]; exact add_seven_le_two_pow_sub_one k
    exact ⟨constFalseCircuit (k + 4), hlen, constFalseCircuit_computesSlice (k + 4)⟩

section PeanoUnprovability

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Internalized `Peano` sentence asserting that `checkProofSigma` (`checkProofPeanoAST`)
never detects a contradiction proof code `d ≤ n` at any `n`. -/
noncomputable def switchedGuardASTSentence : ArithmeticSentence :=
  “∀ n, ∀ d ≤ n, ¬!PNP.PrimitiveProofPredicate.checkProofSigma.val d !!(⌜(⊥ : ArithmeticSentence)⌝)”

/-- Internalized `Peano` sentence directly over `checkProofBlueprint.resultDef` at `⌜⊥⌝ = 13`. -/
noncomputable def switchedGuardBlueprintSentence : ArithmeticSentence :=
  “∀ n, ∀ d ≤ n, ∀ p, !pairDef.val p d 13 → ¬!PNP.ComputablePeanoProof.checkProofBlueprint.resultDef.val 1 p”

/-- `Π₁`-style `Peano` sentence asserting that no `n` triggers `∃ d ≤ n, Proof Peano d ⌜⊥⌝`. -/
noncomputable def switchedNonCollapsePiSentence : ArithmeticSentence :=
  “∀ n, ¬∃ d ≤ n, !(proof Peano).pi d !!(⌜(⊥ : ArithmeticSentence)⌝)”

theorem pa_switchedGuardAST_iff_consistent :
    Peano ⊢ switchedGuardASTSentence 🡘 Peano.consistent.val := by
  apply complete.{0} Peano _; intro V _ _
  simp [models_iff, switchedGuardASTSentence, PNP.PrimitiveProofPredicate.checkProofSigma_eval,
    Theory.Consistent, Provable]
  exact ⟨fun h d hd => h d d (le_refl d) hd, fun h _ d _ hd => h d hd⟩

theorem pa_switchedGuardBlueprint_iff_consistent :
    Peano ⊢ switchedGuardBlueprintSentence 🡘 Peano.consistent.val := by
  apply complete.{0} Peano _; intro V _ _
  have h13 : ORingStructure.numeral 13 = (13 : V) := by rw [numeral_eq_natCast]; norm_num
  have h1 : ORingStructure.numeral 1 = (1 : V) := by rw [numeral_eq_natCast]; norm_num
  have hq : (⌜(⊥ : ArithmeticSentence)⌝ : V) = 13 :=
    PNP.PrimitiveProofPredicate.quote_falsum_eq_thirteen_V
  simp [models_iff, switchedGuardBlueprintSentence, Theory.Consistent, Provable, h13, h1]
  exact ⟨fun h d hd =>
      h d d (le_refl d) ((PNP.PrimitiveProofPredicate.checkProofBlueprint_eval_iff_proof d 13).mpr (hq ▸ hd)),
    fun h _ d _ hbp => h d (hq ▸ (PNP.PrimitiveProofPredicate.checkProofBlueprint_eval_iff_proof d 13).mp hbp)⟩

theorem pa_switchedNonCollapse_iff_consistent :
    Peano ⊢ switchedNonCollapsePiSentence 🡘 Peano.consistent.val := by
  apply complete.{0} Peano _; intro V _ _
  simp [models_iff, switchedNonCollapsePiSentence, Theory.Consistent, Provable]
  exact ⟨fun h d hd => h d d (le_refl d) hd, fun h _ d _ hd => h d hd⟩

/-- **Node `D6b` (`pa_cannot_prove_no_contradiction_trigger`):**
Under `[Entailment.Consistent Peano]`:
1. For every fixed finite slice `K : ℕ`, `Peano` **proves** the finite interval guard
   `∼PNP.FiniteObstruction.boundedProofLE K` (so each fixed `n = K` is provably safe).
2. Yet **by Gödel's Second Incompleteness Theorem** (`PNP.Incompleteness` / `consistent_unprovable Peano`),
   `Peano` **cannot** uniformly prove any of the three internalized non-collapse lower-bound guards
   (`switchedGuardASTSentence`, `switchedGuardBlueprintSentence`, `switchedNonCollapsePiSentence`),
   nor any sentence `P` that `Peano`-provably forces contradiction proofs below a fixed `K`. -/
theorem pa_cannot_prove_no_contradiction_trigger [Entailment.Consistent Peano] :
    (∀ K : ℕ, Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
    (Peano ⊬ switchedGuardASTSentence) ∧
    (Peano ⊬ switchedGuardBlueprintSentence) ∧
    (Peano ⊬ switchedNonCollapsePiSentence) ∧
    (∀ (P : ArithmeticSentence) (K : ℕ),
      (Peano ⊢ P 🡒 (PNP.FiniteObstruction.someProof 🡒 PNP.FiniteObstruction.boundedProofLE K)) →
      Peano ⊬ P) :=
  ⟨fun K => PNP.FiniteObstruction.bounded_inclusive_refutation K,
   fun h => consistent_unprovable Peano (Entailment.mdp (Entailment.C_of_E_mp pa_switchedGuardAST_iff_consistent) h),
   fun h => consistent_unprovable Peano (Entailment.mdp (Entailment.C_of_E_mp pa_switchedGuardBlueprint_iff_consistent) h),
   fun h => consistent_unprovable Peano (Entailment.mdp (Entailment.C_of_E_mp pa_switchedNonCollapse_iff_consistent) h),
   fun P K hcut => PNP.FiniteObstruction.finite_obstruction_inclusive P K hcut⟩

end PeanoUnprovability

end PNP.NaturalProofsBarrier
