import PNP.OracleFuel
import PNP.ExponentialDomination
import PNP.ClockedDiagonal
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Computability.Primrec.List

/-! Explicit fresh lengths and bounded selection of an unqueried block word.
Only fuel+1 candidates are generated. A numerical protection bound covers the
whole conceptual block and the visited transcript without enumerating that
block. The circuit-size bound and a concrete oracle machine remain inputs. -/

namespace PNP.FreshBlock

/-- Alias for binary words (`List Bool`) queried against an oracle. -/
abbrev Word := List Bool

/-- Combined polynomial leading coefficient `c * (a + 1) ^ k` when composing a size bound `a * (n + 1) ^ d` with clock `c * (s + 1) ^ k`. -/
def coefficient (a c k : Nat) : Nat := c * (a + 1) ^ k
/-- Combined polynomial degree `d * k` when composing size degree `d` with clock exponent `k`. -/
def degree (d k : Nat) : Nat := d * k

/-- Computable length `n ≥ max p (L + 1)` large enough that `2 ^ n` dominates the composed polynomial clock bound `coefficient a c k * (n + 1) ^ degree d k`. -/
def freshLength (a d c k p L : Nat) : Nat :=
  ExponentialDomination.witness (coefficient a c k) (degree d k) (max p (L + 1))

/-- Composing `size n ≤ a * (n + 1) ^ d` with the clock polynomial yields `c * (size n + 1) ^ k ≤ coefficient a c k * (n + 1) ^ degree d k`. -/
theorem clock_bound (size : Nat → Nat) (a d c k n : Nat)
    (hsize : size n ≤ a * (n + 1) ^ d) :
    c * (size n + 1) ^ k ≤ coefficient a c k * (n + 1) ^ degree d k := by
  have hp : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (by omega)
  have hs : size n + 1 ≤ (a + 1) * (n + 1) ^ d := by nlinarith
  calc
    c * (size n + 1) ^ k ≤ c * ((a + 1) * (n + 1) ^ d) ^ k :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left hs k)
    _ = coefficient a c k * (n + 1) ^ degree d k := by
      simp [coefficient, degree, mul_pow, ←pow_mul, Nat.mul_assoc]

/-- The explicit exponential witness lies beyond all old protected lengths,
and its block exceeds the actual clock measured on the supplied input size. -/
theorem freshLength_spec (size : Nat → Nat) (a d c k p L : Nat)
    (hsize : ∀ n, size n ≤ a * (n + 1) ^ d) :
    p ≤ freshLength a d c k p L ∧ L < freshLength a d c k p L ∧
      c * (size (freshLength a d c k p L) + 1) ^ k < 2 ^ freshLength a d c k p L := by
  obtain ⟨hn, ht⟩ := ExponentialDomination.explicit_domination
    (coefficient a c k) (degree d k) (max p (L + 1))
  refine ⟨?_, ?_, (clock_bound size a d c k _ (hsize _)).trans_lt ht⟩
  · exact (Nat.le_max_left _ _).trans hn
  · exact lt_of_lt_of_le (Nat.lt_succ_self L) ((Nat.le_max_right _ _).trans hn)

/-- Fixed-length little-endian bits; padding includes leading zeroes. -/
def bits (n j : Nat) : Word := (List.range n).map (Nat.testBit j)

/-- Prefixes `bits n j` with a leading `true` marker bit to form the `j`-th candidate word of length `n + 1`. -/
def word (n j : Nat) : Word := true :: bits n j

/-- `bits n j` has exact length `n`. -/
@[simp] theorem bits_length (n j : Nat) : (bits n j).length = n := by simp [bits]
/-- `word n j` has exact length `n + 1`. -/
@[simp] theorem word_length (n j : Nat) : (word n j).length = n + 1 := by simp [word]

/-- Binary bit-vector encoding `bits n` is injective on indices `< 2 ^ n`. -/
theorem bits_injective_below (n i j : Nat) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (h : bits n i = bits n j) : i = j := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < n
  · have hh := congrArg (fun xs : List Bool => xs[b]?) h
    simpa [bits, hb] using hh
  · have hp : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt (hi.trans_le hp), Nat.testBit_eq_false_of_lt (hj.trans_le hp)]

/-- Marked candidate encoding `word n` is injective on indices `< 2 ^ n`. -/
theorem word_injective_below (n i j : Nat) (hi : i < 2 ^ n) (hj : j < 2 ^ n)
    (h : word n i = word n j) : i = j :=
  bits_injective_below n i j hi hj (List.cons.inj h).2

/-- The selector examines exactly fuel+1 candidate strings, not all 2^n. -/
def candidates (n fuel : Nat) : List Word := (List.range (fuel + 1)).map (word n)

/-- `candidates n fuel` contains exactly `fuel + 1` candidate words. -/
@[simp] theorem candidates_length (n fuel : Nat) : (candidates n fuel).length = fuel + 1 := by
  simp [candidates]

/-- Whenever `fuel < 2 ^ n`, all `fuel + 1` words in `candidates n fuel` are pairwise distinct. -/
theorem candidates_nodup (n fuel : Nat) (h : fuel < 2 ^ n) : (candidates n fuel).Nodup := by
  apply List.Nodup.map_on ?_ List.nodup_range
  intro i hi j hj heq
  simp only [List.mem_range] at hi hj
  exact word_injective_below n i j (by omega) (by omega) heq

/-- Every word in `candidates n fuel` has length `n + 1`. -/
theorem candidate_length (n fuel : Nat) (q : Word) (hq : q ∈ candidates n fuel) :
    q.length = n + 1 := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
  exact word_length n j

/-- Selects the first word in `candidates n fuel` not appearing in the queried list `asked`. -/
def choose (n fuel : Nat) (asked : List Word) : Option Word :=
  FiniteOracleStages.freshChoice (candidates n fuel) asked

/-- Bounded first-match search always finds an unqueried candidate from the
proved query budget and numerical block-size inequality. -/
theorem choose_exists (n fuel : Nat) (asked : List Word)
    (hsize : fuel < 2 ^ n) (hqueries : asked.length ≤ fuel) :
    ∃ q, choose n fuel asked = some q := by
  exact FiniteOracleStages.freshChoice_exists _ _ (candidates_nodup n fuel hsize)
    (by simpa using Nat.lt_succ_of_le hqueries)

/-- Any word `q` returned by `choose n fuel asked` lies in `candidates n fuel`, has length `n + 1`, and is not in `asked`. -/
theorem choose_sound (n fuel : Nat) (asked : List Word) (q : Word)
    (h : choose n fuel asked = some q) :
    q ∈ candidates n fuel ∧ q.length = n + 1 ∧ q ∉ asked := by
  obtain ⟨hq, hn⟩ := FiniteOracleStages.freshChoice_sound _ _ h
  exact ⟨hq, candidate_length n fuel q hq, hn⟩

/-- Maximum bit-length among all words in a list (`0` for the empty list). -/
def maxLength : List Word → Nat
  | [] => 0
  | q :: qs => max q.length (maxLength qs)

/-- Every word `q ∈ asked` satisfies `q.length ≤ maxLength asked`. -/
theorem length_le_maxLength (asked : List Word) (q : Word) (hq : q ∈ asked) :
    q.length ≤ maxLength asked := by
  induction asked with
  | nil => simp at hq
  | cons x xs ih =>
      rcases List.mem_cons.mp hq with rfl | h
      · exact Nat.le_max_left _ _
      · exact (ih h).trans (Nat.le_max_right _ _)

/-- Updated length-protection watermark `max L (max (n + 1) (maxLength asked))` covering old protected words, the current block, and all words in `asked`. -/
def protection (L n : Nat) (asked : List Word) : Nat := max L (max (n + 1) (maxLength asked))

/-- `protection L n asked` is at least the previous watermark `L`. -/
theorem protection_old (L n : Nat) (asked : List Word) : L ≤ protection L n asked :=
  Nat.le_max_left _ _

/-- Every marked length-`(n + 1)` block word `true :: z` has length at most `protection L n asked`. -/
theorem protection_block (L n : Nat) (asked : List Word) (z : Word) (hz : z.length = n) :
    (true :: z).length ≤ protection L n asked := by
  have := Nat.le_max_left (n + 1) (maxLength asked)
  have := Nat.le_max_right L (max (n + 1) (maxLength asked))
  unfold protection
  simp only [List.length_cons, hz]
  omega

/-- Every word `q ∈ asked` has length at most `protection L n asked`. -/
theorem protection_trace (L n : Nat) (asked : List Word) (q : Word) (hq : q ∈ asked) :
    q.length ≤ protection L n asked :=
  (length_le_maxLength asked q hq).trans
    ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))

/-- Protecting by length preserves the entire conceptual block, not merely
the small list used to find an unqueried insertion. -/
theorem longer_insert_preserves (A : Word → Bool) (L : Nat) (x q : Word)
    (hx : L < x.length) (hq : q.length ≤ L) : OracleQueries.insertBit A x q = A q := by
  have hn : q ≠ x := by intro h; subst q; omega
  simp [OracleQueries.insertBit, hn]

/-- Whenever `L < n` and all words in `old` have length `≤ L`, every word in `candidates n fuel` is disjoint from `old`. -/
theorem candidates_fresh (n fuel L : Nat) (old : List Word)
    (hn : L < n) (hold : ∀ q ∈ old, q.length ≤ L) :
    ∀ q ∈ candidates n fuel, q ∉ old := by
  intro q hq hf
  have := candidate_length n fuel q hq
  have := hold q hf
  omega

/-- All freshness/counting resources for the existing finite adversary are
constructed. Only the old oracle's empty block and protected-prefix invariant
remain as the state hypotheses. -/
theorem operational_stage_ready {C : Type} (M : OracleFuel.Machine C Word)
    (c : C) (fuel n L : Nat) (s : ClockedOracle.State (α := Word))
    (hsize : fuel < 2 ^ n) (hn : L < n)
    (hold : ∀ q ∈ s.frozen, q.length ≤ L)
    (hempty : ∀ z : Word, z.length = n → s.oracle (true :: z) = false) :
    ClockedOracle.FreshReady s (OracleFuel.stage M fuel c (candidates n fuel)) := by
  apply OracleFuel.stage_freshReady M fuel c s _ (candidates_nodup n fuel hsize) ?_
    (candidates_fresh n fuel L s.frozen hn hold) (by simp)
  intro q hq
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
  exact hempty (bits n j) (bits_length n j)

/-- Agreement below the new numerical protection bound preserves the exact
bounded outcome, even when it is timeout or invalid output. -/
theorem protection_preserves_outcome {C : Type} (M : OracleFuel.Machine C Word)
    (A B : Word → Bool) (c : C) (fuel L n : Nat)
    (h : ∀ q, q.length ≤ protection L n (OracleFuel.transcript M A fuel c) → B q = A q) :
    OracleFuel.evalOracle M B c fuel = OracleFuel.evalOracle M A c fuel := by
  apply OracleFuel.eval_eq_of_transcript_agreement
  intro q hq
  exact h q (protection_trace L n _ q hq)

/-- The test concerns the whole 2^n block. This proposition requires no
runtime enumeration of that block. -/
def BlockTrue (A : Word → Bool) (n : Nat) : Prop :=
  ∃ z : Word, z.length = n ∧ A (true :: z) = true

/-- Every word `q ∈ candidates n fuel` has the form `true :: z` for some `z` of length `n`. -/
theorem candidate_in_block (n fuel : Nat) (q : Word) (hq : q ∈ candidates n fuel) :
    ∃ z : Word, z.length = n ∧ q = true :: z := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
  exact ⟨bits n j, bits_length n j, rfl⟩

/-- After this one-insertion stage the small candidate-list answer is exactly
the whole block's existential answer, because the whole block started empty. -/
theorem advance_block_truth (s : ClockedOracle.State (α := Word))
    (tree : ClockedOracle.QueryTree Word) (n fuel : Nat)
    (hempty : ∀ z : Word, z.length = n → s.oracle (true :: z) = false) :
    let r : ClockedOracle.Stage := ⟨tree, candidates n fuel⟩
    (candidates n fuel).any (ClockedOracle.advance s r).oracle = true ↔
      BlockTrue (ClockedOracle.advance s r).oracle n := by
  dsimp only
  let r : ClockedOracle.Stage := ⟨tree, candidates n fuel⟩
  change (candidates n fuel).any (ClockedOracle.advance s r).oracle = true ↔ _
  cases hs : FiniteOracleStages.selected s (ClockedOracle.projectStage r) with
  | none =>
      have hA : (ClockedOracle.advance s r).oracle = s.oracle := by
        simp [ClockedOracle.advance, FiniteOracleStages.advance, hs]
      rw [hA]
      constructor
      · intro h
        obtain ⟨q, hq, htrue⟩ := List.any_eq_true.mp h
        obtain ⟨z, hz, rfl⟩ := candidate_in_block n fuel q hq
        simp [hempty z hz] at htrue
      · rintro ⟨z, hz, htrue⟩
        simp [hempty z hz] at htrue
  | some q =>
      have hq : q ∈ candidates n fuel := (FiniteOracleStages.selected_sound s _ hs).1
      have hA : (ClockedOracle.advance s r).oracle = OracleQueries.insertBit s.oracle q := by
        simp [ClockedOracle.advance, FiniteOracleStages.advance, hs]
      rw [hA]
      apply iff_of_true
      · exact List.any_eq_true.mpr ⟨q, hq, by simp [OracleQueries.insertBit]⟩
      · obtain ⟨z, hz, heq⟩ := candidate_in_block n fuel q hq
        exact ⟨z, hz, by simp [←heq, OracleQueries.insertBit]⟩

/-- Complete one-stage error against the intended whole-block existential.
A timeout is a failure too, since a successful Boolean answer is required. -/
theorem operational_defeats_full_block {C : Type} (M : OracleFuel.Machine C Word)
    (c : C) (fuel n L : Nat) (s : ClockedOracle.State (α := Word))
    (hsize : fuel < 2 ^ n) (hn : L < n)
    (hold : ∀ q ∈ s.frozen, q.length ≤ L)
    (hempty : ∀ z : Word, z.length = n → s.oracle (true :: z) = false) :
    let r := OracleFuel.stage M fuel c (candidates n fuel)
    let B := (ClockedOracle.advance s r).oracle
    ¬∃ b : Bool, OracleFuel.evalOracle M B c fuel = some b ∧ (b = true ↔ BlockTrue B n) := by
  dsimp only
  have hr := operational_stage_ready M c fuel n L s hsize hn hold hempty
  have hd := ClockedOracle.defeat_of_projection _ _
    (ClockedOracle.advance_project_defeats_fresh s _ hr)
  rw [ClockedOracle.Defeated, OracleFuel.stage, OracleFuel.unroll_outcome] at hd
  rintro ⟨b, hb, he⟩
  have hsame : b = (candidates n fuel).any
      (ClockedOracle.advance s (OracleFuel.stage M fuel c (candidates n fuel))).oracle :=
    Bool.eq_iff_iff.mpr (he.trans (advance_block_truth s (OracleFuel.unroll M fuel c) n fuel hempty).symm)
  exact hd (hb.trans (congrArg some hsame))

/-- A length bound protects the whole block's truth under every later change,
not only under insertion of a particular bit. -/
theorem protection_preserves_block (A B : Word → Bool) (L n : Nat) (asked : List Word)
    (h : ∀ q, q.length ≤ protection L n asked → B q = A q) :
    BlockTrue B n ↔ BlockTrue A n := by
  unfold BlockTrue
  apply exists_congr
  intro z
  constructor <;> rintro ⟨hz, hb⟩
  · exact ⟨hz, by rwa [h _ (protection_block L n asked z hz)] at hb⟩
  · exact ⟨hz, by rwa [h _ (protection_block L n asked z hz)]⟩

/-- Put the explicit size calculation together with the operational stage.
The only semantic block premise is that this freshly selected block is empty;
neither a query bound nor a search for a suitable length is assumed. -/
theorem explicit_stage_defeats {C : Type} (M : OracleFuel.Machine C Word)
    (initial : Nat → C) (size : Nat → Nat) (a d c k p L : Nat)
    (s : ClockedOracle.State (α := Word))
    (hsize : ∀ n, size n ≤ a * (n + 1) ^ d)
    (hold : ∀ q ∈ s.frozen, q.length ≤ L)
    (hempty : ∀ z : Word, z.length = freshLength a d c k p L →
      s.oracle (true :: z) = false) :
    let n := freshLength a d c k p L
    let fuel := c * (size n + 1) ^ k
    let r := OracleFuel.stage M fuel (initial n) (candidates n fuel)
    let B := (ClockedOracle.advance s r).oracle
    p ≤ n ∧ (∃ q, choose n fuel (OracleFuel.transcript M s.oracle fuel (initial n)) = some q) ∧
      ¬∃ b : Bool, OracleFuel.evalOracle M B (initial n) fuel = some b ∧ (b = true ↔ BlockTrue B n) := by
  dsimp only
  obtain ⟨hp, hL, ht⟩ := freshLength_spec size a d c k p L hsize
  exact ⟨hp, choose_exists _ _ _ ht (OracleFuel.transcript_length_le _ _ _ _),
    operational_defeats_full_block M _ _ _ L s ht hL hold hempty⟩

/-- The complete full-block defeat survives any later oracle agreeing through
the new protection bound. This covers timeout as well as Boolean errors. -/
theorem protected_defeat_persists {C : Type} (M : OracleFuel.Machine C Word)
    (A B : Word → Bool) (initial : C) (fuel L n : Nat)
    (hdef : ¬∃ b : Bool, OracleFuel.evalOracle M A initial fuel = some b ∧ (b = true ↔ BlockTrue A n))
    (hag : ∀ q, q.length ≤ protection L n (OracleFuel.transcript M A fuel initial) → B q = A q) :
    ¬∃ b : Bool, OracleFuel.evalOracle M B initial fuel = some b ∧ (b = true ↔ BlockTrue B n) := by
  rintro ⟨b, hb, hcorrect⟩
  apply hdef
  rw [protection_preserves_outcome M A B initial fuel L n hag] at hb
  exact ⟨b, hb, hcorrect.trans (protection_preserves_block A B L n _ hag)⟩

/-- The computed protection bound is an invariant for the actual frozen list
produced by ClockedOracle.advance, including failed bounded runs. -/
theorem advance_frozen_bound {C : Type} (M : OracleFuel.Machine C Word)
    (initial : C) (fuel L n : Nat) (s : ClockedOracle.State (α := Word))
    (hold : ∀ q ∈ s.frozen, q.length ≤ L) :
    let r := OracleFuel.stage M fuel initial (candidates n fuel)
    ∀ q ∈ (ClockedOracle.advance s r).frozen,
      q.length ≤ protection L n (OracleFuel.transcript M s.oracle fuel initial) := by
  dsimp only
  intro q hq
  rw [ClockedOracle.advance_frozen] at hq
  simp only [OracleFuel.stage, OracleFuel.unroll_queries, List.mem_append] at hq
  rcases hq with (hq | hq) | hq
  · exact (hold q hq).trans (protection_old L n _)
  · exact protection_trace L n _ q hq
  · obtain ⟨z, hz, rfl⟩ := candidate_in_block n fuel q hq
    exact protection_block L n _ z hz

/-- The fresh stage changes no bit in the previously protected length prefix,
even when that prefix is too large to enumerate in the frozen list. -/
theorem advance_preserves_prefix (s : ClockedOracle.State (α := Word))
    (tree : ClockedOracle.QueryTree Word) (n fuel L : Nat) (hn : L < n)
    (q : Word) (hq : q.length ≤ L) :
    (ClockedOracle.advance s ⟨tree, candidates n fuel⟩).oracle q = s.oracle q := by
  let r : ClockedOracle.Stage := ⟨tree, candidates n fuel⟩
  change (ClockedOracle.advance s r).oracle q = _
  cases hs : FiniteOracleStages.selected s (ClockedOracle.projectStage r) with
  | none => simp [ClockedOracle.advance, FiniteOracleStages.advance, hs]
  | some x =>
      have hx : x ∈ candidates n fuel := (FiniteOracleStages.selected_sound s _ hs).1
      have hlen := candidate_length n fuel x hx
      have he := longer_insert_preserves s.oracle L x q (by omega) hq
      simpa [ClockedOracle.advance, FiniteOracleStages.advance, hs] using he

/-! Primitive-recursive resource construction. The actual visited transcript
is an input here; a coded oracle-machine transcript generator is separate. -/

/-- Binary bit extraction `Nat.testBit` is primitive recursive. -/
theorem testBit_primrec : Primrec₂ Nat.testBit := by
  apply ((Primrec.eq.comp
    (Primrec.nat_mod.comp
      (Primrec.nat_div.comp Primrec.fst (ClockedDiagonal.pow_primrec.comp (Primrec.const 2) Primrec.snd))
      (Primrec.const 2)) (Primrec.const 1)).decide).of_eq
  intro v
  exact Nat.testBit_eq_decide_div_mod_eq.symm

/-- Fixed-width bit-vector encoding `bits` is primitive recursive. -/
theorem bits_primrec : Primrec₂ bits :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (testBit_primrec.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂

/-- Marked candidate word construction `word` is primitive recursive. -/
theorem word_primrec : Primrec₂ word :=
  Primrec.list_cons.comp (Primrec.const true) bits_primrec

/-- Candidate-block generation `candidates` is primitive recursive. -/
theorem candidates_primrec : Primrec₂ candidates :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    (word_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

/-- First-unqueried-word selection `FiniteOracleStages.freshChoice` on `Word` is primitive recursive. -/
theorem freshChoice_primrec : Primrec₂ (FiniteOracleStages.freshChoice (α := Word)) := by
  have hmem : PrimrecRel (fun (xs : List Word) q => q ∈ xs) :=
    (Primrec.eq.exists_mem_list).of_eq (by intro xs q; simp)
  have hp : Primrec (fun v : (List Word × List Word) × Word => !v.1.2.contains v.2) := by
    apply (Primrec.not.comp (hmem.decide.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).of_eq
    intro v
    simp
  apply (Primrec.list_getElem?.comp Primrec.fst (Primrec.list_findIdx Primrec.fst hp.to₂)).of_eq
  intro v
  simp [FiniteOracleStages.freshChoice, List.find?_eq_getElem?_findIdx]
  apply congrArg (fun pred : Word → Bool => v.1[v.1.findIdx pred]?)
  funext x
  simp

/-- Fresh-candidate selection `choose` is primitive recursive. -/
theorem choose_primrec : Primrec (fun v : Nat × Nat × List Word => choose v.1 v.2.1 v.2.2) :=
  freshChoice_primrec.comp
    (candidates_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)

/-- The fresh block length schedule `freshLength` is primitive recursive in all six parameters. -/
theorem freshLength_primrec :
    Primrec (fun v : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) =>
      freshLength v.1.1 v.1.2 v.2.1.1 v.2.1.2 v.2.2.1 v.2.2.2) := by
  have hC : Primrec (fun v : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) =>
      coefficient v.1.1 v.2.1.1 v.2.1.2) :=
    Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (ClockedDiagonal.pow_primrec.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
  have hK : Primrec (fun v : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) =>
      degree v.1.2 v.2.1.2) := Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hN : Primrec (fun v : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) =>
      max v.2.2.1 (v.2.2.2 + 1)) :=
    Primrec.nat_max.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.succ.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact ClockedDiagonal.pow_primrec.comp (Primrec.const 2)
    (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hC hK) hN)
        (Primrec.const 2)))

/-- Maximum word-length computation `maxLength` is primitive recursive. -/
theorem maxLength_primrec : Primrec maxLength := by
  apply (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq
  intro xs
  induction xs with
  | nil => rfl
  | cons q qs ih => simpa only [id_eq, List.foldr_cons, maxLength] using congrArg (max q.length) ih

/-- Protection watermark update `protection` is primitive recursive. -/
theorem protection_primrec :
    Primrec (fun v : Nat × Nat × List Word => protection v.1 v.2.1 v.2.2) :=
  Primrec.nat_max.comp Primrec.fst
    (Primrec.nat_max.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (maxLength_primrec.comp (Primrec.snd.comp Primrec.snd)))

end PNP.FreshBlock
