import PNP.SATUniversalSearch
import PNP.Incompleteness
import PNP.ConsistencySwitch
import PNP.WitnessBoundedSwitch
import PNP.PrimitiveProofPredicate
import PNP.BinaryUnaryCompare

/-!
# Cook–Reckhow Proof Systems, Krajíček–Pudlák Optimality, and Soundness Obstructions

This module formalizes four results about propositional proof systems on physical
`BinaryMachine` verifiers and their interaction with formal soundness proofs in Peano
arithmetic:

1. **Cook–Reckhow Equivalence (1979):** Physical `BinaryMachine` verifiers for
   `coSatWord` (`!satWord xs`) and `unSatWord` (`(decodeFormula xs).isSome && !satWord xs`),
   proving `InNP coSatWord ↔ (∃ V : CookReckhowVerifier, PolyBoundedProofs V)`,
   `InNP unSatWord ↔ (∃ S : CookReckhowSystem, PolyBoundedFor S)`,
   `InNP unSatWord ↔ InNP coSatWord`, `InNP satWord`, and `np_closed_under_complement_iff`.
2. **Krajíček–Pudlák Optimality to Standard-Model `CoNP_Q4_Model`:** Constructive,
   `Classical.choice`-free witness of `CoNP_Q4_Model` from any `IsOptimalProofSystem`
   or `IsPOptimalProofSystem`, contrasted with an explicit `truthTableVerifier` baseline
   and non-constructive classical case-splitting.
3. **Uncertified Combiner Spoofing Barrier:** Unconditional refutation of
   disjunctive and black-box `UNSAT` verifier combiners when even a single unsound
   candidate is present (`uncertified_disjunctive_combiner_unsound`,
   `unsound_candidate_spoofs_blackbox_combiner`).
4. **`Peano`-Certified Proof Enumerator vs. Consistency-Switched Verifier:**
   Additive-overhead universal simulation of all `PeanoSoundCert` proof systems via
   `checkProofPeanoAST`, contrasted with an explicit consistency-switched `UNSAT`
   proof relation `switchedUnsatProof` that is sound and complete in `Nat` under
   `[Entailment.Consistent Peano]` yet whose soundness sentence is unprovable in
   `Peano` by Gödel's Second Incompleteness Theorem (`PNP.Incompleteness`).

Scope note: Ordinary `P = NP`, `NP = coNP`, and the existence of an optimal proof
system (`IsOptimalProofSystem`) remain open mathematical problems; none is claimed
unconditionally here.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.OptimalProofSystems

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FiniteSearch PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.SATUniversalSearch

/-! ## Section 1: `coSatWord`, `unSatWord`, `pairProof`, and Physical `BinaryMachine` Gadgets -/

/-- Total complement of `satWord` on raw binary words: accepts unsatisfiable encoded
formulas and malformed binary words (`satWord xs = false`). -/
def coSatWord (xs : Word) : Bool :=
  !satWord xs

/-- Proper unsatisfiable-formula language on raw binary words: accepts iff `xs` is a
well-formed encoded propositional formula (`decodeFormula xs = some ⟨n, f⟩`) with `sat f = false`. -/
def unSatWord (xs : Word) : Bool :=
  (decodeFormula xs).isSome && !satWord xs

/-- `coSatWord xs = true` iff `satWord xs = false`. -/
@[simp] theorem coSatWord_eq_true_iff (xs : Word) :
    coSatWord xs = true ↔ satWord xs = false := by
  simp only [coSatWord, Bool.not_eq_true']

/-- `coSatWord xs = false` iff `satWord xs = true`. -/
@[simp] theorem coSatWord_eq_false_iff (xs : Word) :
    coSatWord xs = false ↔ satWord xs = true := by
  simp only [coSatWord, Bool.not_eq_false']

/-- On a canonical formula encoding `encodeFormula f`, `coSatWord` evaluates to `!FiniteSearch.sat f`. -/
@[simp] theorem coSatWord_encodeFormula {n : Nat} (f : Formula n) :
    coSatWord (encodeFormula f) = !FiniteSearch.sat f := by
  simp only [coSatWord, SATCertificate.satWord_encodeFormula]

/-- On a canonical formula encoding `encodeFormula f`, `unSatWord` evaluates to `!FiniteSearch.sat f`. -/
@[simp] theorem unSatWord_encodeFormula {n : Nat} (f : Formula n) :
    unSatWord (encodeFormula f) = !FiniteSearch.sat f := by
  simp only [unSatWord, SATCertificate.decodeFormula_encodeFormula, Option.isSome_some,
    Bool.true_and, SATCertificate.satWord_encodeFormula]

/-- `unSatWord` and `coSatWord` agree on every well-formed `encodeFormula f`. -/
theorem unSatWord_eq_coSatWord_of_encodeFormula {n : Nat} (f : Formula n) :
    unSatWord (encodeFormula f) = coSatWord (encodeFormula f) := by
  simp only [unSatWord_encodeFormula, coSatWord_encodeFormula]

/-- Any malformed word (`decodeFormula xs = none`) is rejected by `unSatWord`. -/
theorem unSatWord_eq_false_of_malformed {xs : Word} (h : decodeFormula xs = none) :
    unSatWord xs = false := by
  simp only [unSatWord, h, Option.isSome_none, Bool.false_and]

/-- `coSatWord xs` holds iff either `unSatWord xs` holds or `xs` fails to decode as a formula. -/
theorem coSatWord_eq_unSatWord_or_malformed (xs : Word) :
    coSatWord xs = (unSatWord xs || (decodeFormula xs).isNone) := by
  rcases h : decodeFormula xs with _ | ⟨n, f⟩
  · simp only [coSatWord, unSatWord, h, satWord_malformed h, Bool.not_false, Option.isSome_none,
      Bool.false_and, Option.isNone_none, Bool.false_or]
  · simp only [coSatWord, unSatWord, h, Option.isSome_some, Bool.true_and,
      Option.isNone_some, Bool.or_false]

/-- Every word accepted by `unSatWord` is also accepted by `coSatWord`. -/
theorem unSatWord_imp_coSatWord {xs : Word} (h : unSatWord xs = true) :
    coSatWord xs = true := by
  simp only [unSatWord, Bool.and_eq_true] at h
  simpa only [coSatWord, Bool.not_eq_true'] using h.2

/-- `coSatWord` is primitive recursive, as Boolean negation of `satWord`. -/
theorem coSatWord_primrec : Primrec coSatWord :=
  Primrec.not.comp satWord_primrec

private theorem nat_le_sq {S : Nat} (h : 1 ≤ S) : S ≤ S ^ 2 := by
  rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left S h

private theorem nat_sq_le_cu {S : Nat} (h : 1 ≤ S) : S ^ 2 ≤ S ^ 3 := by
  rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ h

private theorem nat_le_pow_pos {S d : Nat} (h : 1 ≤ S) (hd : 1 ≤ d) : S ≤ S ^ d := by
  simpa only [Nat.pow_one] using Nat.pow_le_pow_right h hd

private theorem mul_left_sq (c s : Nat) : s * (c * s) = c * s ^ 2 := by
  rw [Nat.mul_left_comm, Nat.pow_two]

private theorem mul_left_cube (c s : Nat) : s * (c * s ^ 2) = c * s ^ 3 := by
  rw [Nat.mul_left_comm, Nat.mul_comm s (s ^ 2), ← Nat.pow_succ]

private theorem mul_pow_const (c a s d : Nat) : c * (a * s) ^ d = (c * a ^ d) * s ^ d := by
  rw [Nat.mul_pow, Nat.mul_assoc]

private theorem lin_mul_sq_bound {t a b1 b2 S : Nat} (c0 c1 c2 : Nat)
    (hS : S ≤ S ^ 2) (ht : t ≤ a + b1 * b2)
    (ha : a ≤ c0 * S) (hb1 : b1 ≤ c1 * S) (hb2 : b2 ≤ c2 * S) :
    t ≤ (c0 + c1 * c2) * S ^ 2 := by
  have h1 : b1 * b2 ≤ (c1 * c2) * S ^ 2 := by
    calc b1 * b2 ≤ (c1 * S) * (c2 * S) := Nat.mul_le_mul hb1 hb2
      _ = (c1 * c2) * S ^ 2 := by rw [Nat.mul_assoc, mul_left_sq, ← Nat.mul_assoc]
  have h0 : a ≤ c0 * S ^ 2 := Nat.le_trans ha (Nat.mul_le_mul_left c0 hS)
  rw [Nat.add_mul]
  clear * - ht h0 h1; omega

/-- Self-delimiting binary word pairing `(x, π) ↦ 1^{|x|} 0 ++ x ++ π` for two-argument
`BinaryMachine` proof verifiers. -/
def pairProof (x π : Word) : Word :=
  unary x.length ++ x ++ π

/-- Exact bit-length of `pairProof x π`: `2 * x.length + π.length + 1`. -/
@[simp] theorem pairProof_length (x π : Word) :
    (pairProof x π).length = 2 * x.length + π.length + 1 := by
  simp only [pairProof, List.length_append, unary_length]; omega

/-- Parsing the leading unary length prefix of `pairProof x π` recovers `(x.length, x ++ π)`. -/
theorem parseUnary_pairProof (x π : Word) :
    parseUnary (pairProof x π) = some (x.length, x ++ π) := by
  simp only [pairProof, List.append_assoc, parseUnary_append]

/-- Inverse of `pairProof`: parse the unary length prefix `n` and split the remainder into `(x, π)` of length `n` and the tail, returning `none` if malformed or truncated. -/
def unpackPairProof (z : Word) : Option (Word × Word) := do
  let (n, rest) ← parseUnary z
  if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- `unpackPairProof` is a left inverse to `pairProof`. -/
@[simp] theorem unpackPairProof_pairProof (x π : Word) :
    unpackPairProof (pairProof x π) = some (x, π) := by
  simp only [unpackPairProof, parseUnary_pairProof, bind, Option.bind_some,
    List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left, List.drop_left]

/-- `pairProof` is injective in both the formula word and the proof word. -/
theorem pairProof_injective {x₁ pf₁ x₂ pf₂ : Word} :
    pairProof x₁ pf₁ = pairProof x₂ pf₂ ↔ x₁ = x₂ ∧ pf₁ = pf₂ := by
  constructor
  · intro h
    have hu := congrArg unpackPairProof h
    simpa only [unpackPairProof_pairProof, Option.some.injEq, Prod.mk.injEq] using hu
  · rintro ⟨rfl, rfl⟩; rfl

/-- `pairProof` is primitive recursive in both arguments. -/
theorem pairProof_primrec : Primrec₂ pairProof :=
  Primrec.list_append.comp
    (Primrec.list_append.comp (unary_primrec.comp (Primrec.list_length.comp Primrec.fst)) Primrec.fst)
    Primrec.snd

/-! ### Output-Inverting Program Transformer (`invertProgram`) and `InP` Complement Closure -/

/-- Transform transition `(q, a)` of `p` so active moves/writes (`q' < p.length`, `1 ≤ op ≤ 5`)
are unchanged, Boolean halts (`op = 0` on `some b`) write `!b` and jump to boolean-halt row
`p.length + 1`, and all invalid/blank halts jump to dead non-halting row `p.length`. -/
def invertIns (p : Program) (q : Nat) (a : Symbol) : Instruction :=
  match lookup p q a with
  | some (q', op) =>
      if q' < p.length ∧ 1 ≤ op ∧ op ≤ 5 then (q', op)
      else if op = 0 then
        match a with
        | none => (p.length, 6)
        | some b => (p.length + 1, if b then 4 else 5)
      else (p.length, 6)
  | none => (p.length, 6)

/-- Transformed 3-symbol transition row for state `q` of `p` under output inversion. -/
def invertRow (p : Program) (q : Nat) : List Instruction :=
  [invertIns p q none, invertIns p q (some false), invertIns p q (some true)]

/-- Transform a `BinaryMachine` program `p` into one that accepts iff `p` rejects (and vice versa), appending a dead loop row `p.length` and a halting row `p.length + 1`. -/
def invertProgram (p : Program) : Program :=
  (List.range p.length).map (invertRow p) ++ [constRow p.length 6, constRow (p.length + 1) 0]

/-- `invertProgram p` adds exactly two auxiliary states to `p`. -/
@[simp] theorem invertProgram_length (p : Program) :
    (invertProgram p).length = p.length + 2 := by
  simp only [invertProgram, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]

private theorem lookup_invertProgram_lt (p : Program) {q : Nat} (hq : q < p.length) (a : Symbol) :
    lookup (invertProgram p) q a = some (invertIns p q a) := by
  unfold lookup invertProgram
  rw [List.getElem?_append_left (by simp only [List.length_map, List.length_range]; exact hq),
    List.getElem?_map, List.getElem?_range hq]
  cases a with
  | none => rfl
  | some b => cases b <;> rfl

private theorem lookup_invertProgram_dead (p : Program) (a : Symbol) :
    lookup (invertProgram p) p.length a = some (p.length, 6) := by
  unfold lookup invertProgram
  rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range, Nat.le_refl])]
  simp

private theorem lookup_invertProgram_halt (p : Program) (a : Symbol) :
    lookup (invertProgram p) (p.length + 1) a = some (p.length + 1, 0) := by
  unfold lookup invertProgram
  rw [List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
  simp

private theorem step_invertProgram_dead (p : Program) (td : TapeData) :
    step (invertProgram p) (p.length, td) = none := by
  simp [step, lookup_invertProgram_dead, action]

private theorem step_invertProgram_halt (p : Program) (td : TapeData) :
    step (invertProgram p) (p.length + 1, td) = none := by
  simp [step, lookup_invertProgram_halt, action]

private theorem step_preserved_invertProgram (p : Program) {c d : Config} (hs : step p c = some d) :
    step (invertProgram p) c = some d := by
  obtain ⟨q', op, td', hl, hq', ha, rfl⟩ := (PNP.BinaryObservation.step_some_iff p c d).mp hs
  have hc : c.1 < p.length := lookup_label_lt hl
  have hop : 1 ≤ op ∧ op ≤ 5 := (PNP.BinaryObservation.action_success_iff op c.2).mp (by simp [ha])
  have hins : invertIns p c.1 c.2.2.1 = (q', op) := by simp [invertIns, hl, hq', hop]
  simp [step, lookup_invertProgram_lt p hc, hins, show q' < p.length + 2 by omega, ha]

private theorem executes_preserved_invertProgram (p : Program) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) : Executes (step (invertProgram p)) c t d := by
  induction h with
  | refl _ => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_preserved_invertProgram p hs) ih

private theorem haltOutput_invertProgram_iff (p : Program) (c : Config) (b : Bool) :
    haltOutput (invertProgram p) c = some b ↔ c.1 = p.length + 1 ∧ c.2.2.1 = some b := by
  rcases c with ⟨qc, td⟩
  dsimp only
  constructor
  · intro h
    unfold haltOutput at h
    obtain ⟨ins, hl, hi⟩ := Option.bind_eq_some_iff.mp h
    have hlt : qc < p.length + 2 := by simpa using lookup_label_lt hl
    by_cases hc : qc < p.length
    · rw [lookup_invertProgram_lt p hc] at hl
      injection hl with heq; subst heq
      have hop0 : (invertIns p qc td.2.1).2 ≠ 0 := by
        unfold invertIns
        rcases lookup p qc td.2.1 with _ | ⟨q', op⟩
        · simp
        · dsimp only
          split_ifs with h1 h2
          · omega
          · cases td.2.1 with
            | none => simp
            | some bit => cases bit <;> simp
          · simp
      simp [hop0] at hi
    · by_cases hd : qc = p.length
      · subst hd; rw [lookup_invertProgram_dead] at hl
        injection hl with heq; subst heq; simp at hi
      · have hh : qc = p.length + 1 := by omega
        subst hh; rw [lookup_invertProgram_halt] at hl
        injection hl with heq; subst heq
        exact ⟨rfl, by simpa using hi⟩
  · rintro ⟨rfl, hhead⟩
    simp [haltOutput, lookup_invertProgram_halt, hhead]

private theorem step_to_halt_invertProgram_iff (p : Program) (c : Config) (td' : TapeData) :
    step (invertProgram p) c = some (p.length + 1, td') ↔
      ∃ b : Bool, haltOutput p c = some b ∧ td' = write (some (!b)) c.2 := by
  rcases c with ⟨qc, tdL, tdH, tdR⟩
  dsimp only
  constructor
  · intro hs
    obtain ⟨q', op, td_out, hl, _, ha, heq⟩ :=
      (PNP.BinaryObservation.step_some_iff (invertProgram p) (qc, tdL, tdH, tdR) (p.length + 1, td')).mp hs
    injection heq with hq_eq htd_eq; subst hq_eq; subst htd_eq
    have hlt : qc < p.length + 2 := by simpa using lookup_label_lt hl
    by_cases hc : qc < p.length
    · rw [lookup_invertProgram_lt p hc] at hl
      injection hl with hins
      unfold invertIns at hins
      rcases hlk : lookup p qc tdH with _ | ⟨q0, op0⟩
      · simp [hlk] at hins
      · simp only [hlk] at hins
        split_ifs at hins with h1 h2
        · have : q0 = p.length + 1 := congrArg Prod.fst hins; omega
        · cases tdH with
          | none => simp at hins
          | some b =>
              simp only at hins
              injection hins with _ hop_eq; subst hop_eq
              refine ⟨b, by simp [haltOutput, hlk, h2], ?_⟩
              cases b <;> simp [action] at ha <;> exact ha.symm
        · have : p.length = p.length + 1 := congrArg Prod.fst hins; omega
    · by_cases hd : qc = p.length
      · subst hd; simp [step_invertProgram_dead] at hs
      · have hh : qc = p.length + 1 := by omega
        subst hh; simp [step_invertProgram_halt] at hs
  · rintro ⟨b, hho, rfl⟩
    unfold haltOutput at hho
    obtain ⟨⟨q0, op0⟩, hlk, hi⟩ := Option.bind_eq_some_iff.mp hho
    dsimp only at hlk hi
    have hc : qc < p.length := lookup_label_lt hlk
    have hop0 : op0 = 0 := by by_contra hn; simp [hn] at hi
    subst hop0
    have hsym : tdH = some b := by simpa using hi
    subst hsym
    have hins : invertIns p qc (some b) = (p.length + 1, if b then 4 else 5) := by
      unfold invertIns; simp [hlk]
    cases b <;> simp [step, lookup_invertProgram_lt p hc, hins, action]

private theorem executes_to_halt_invertProgram {p : Program} {c fin' : Config} {t : Nat} {b : Bool}
    (hc : c.1 ≤ p.length)
    (hex : Executes (step (invertProgram p)) c t fin')
    (hfin : fin'.1 = p.length + 1) (hhead : fin'.2.2.1 = some b) :
    ∃ t₀ < t, ∃ fin, Executes (step p) c t₀ fin ∧ haltOutput p fin = some (!b) := by
  induction hex with
  | refl cfg => omega
  | @next cfg cfg' fin_last t_rem hs hrem ih =>
      by_cases hdest : cfg'.1 = p.length + 1
      · cases hrem with
        | refl =>
            rcases cfg' with ⟨_, td'⟩
            dsimp only at hdest hhead
            subst hdest
            obtain ⟨b0, hho, rfl⟩ := (step_to_halt_invertProgram_iff p cfg td').mp hs
            simp only [write] at hhead
            injection hhead with hb_eq
            have hb0 : b0 = !b := by cases b0 <;> cases b <;> simp_all
            subst hb0
            exact ⟨0, Nat.zero_lt_succ _, cfg, Executes.refl _, hho⟩
        | next hs2 _ =>
            rcases cfg' with ⟨_, td'⟩
            dsimp only at hdest; subst hdest
            simp [step_invertProgram_halt] at hs2
      · by_cases hdead : cfg'.1 = p.length
        · cases hrem with
          | refl => omega
          | next hs2 _ =>
              rcases cfg' with ⟨_, td'⟩
              dsimp only at hdead; subst hdead
              simp [step_invertProgram_dead] at hs2
        · have hcfg_lt : cfg.1 < p.length := by
            by_contra hge
            have heq : cfg.1 = p.length := by omega
            rcases cfg with ⟨_, td⟩
            dsimp only at heq; subst heq
            simp [step_invertProgram_dead] at hs
          obtain ⟨q', op, td', hl, hq_lt, ha, rfl⟩ :=
            (PNP.BinaryObservation.step_some_iff (invertProgram p) cfg cfg').mp hs
          dsimp only at hdest hdead
          rw [invertProgram_length] at hq_lt
          have hq'_lt : q' < p.length := by omega
          rw [lookup_invertProgram_lt p hcfg_lt] at hl
          injection hl with hins
          have hstep_p : step p cfg = some (q', td') := by
            unfold invertIns at hins
            rcases hlk : lookup p cfg.1 cfg.2.2.1 with _ | ⟨q0, op0⟩
            · rw [hlk] at hins; dsimp only at hins
              have := congrArg Prod.fst hins; omega
            · simp only [hlk] at hins
              split_ifs at hins with h1 h2
              · injection hins with hq0 hop0; subst hq0; subst hop0
                simp [step, hlk, hq'_lt, ha]
              · cases hsym : cfg.2.2.1 with
                | none => have := congrArg Prod.fst hins; simp [hsym] at this; omega
                | some bit => have := congrArg Prod.fst hins; simp [hsym] at this; omega
              · have := congrArg Prod.fst hins; omega
          obtain ⟨t₀, ht₀, fin, hex_p, hho⟩ := ih (Nat.le_of_lt hq'_lt) hfin hhead
          exact ⟨t₀ + 1, Nat.succ_lt_succ ht₀, fin, Executes.next hstep_p hex_p, hho⟩

/-- Running `invertProgram p` for `fuel + 1` steps halts with output `b` iff `p` halts within `fuel` steps with output `!b`. -/
theorem evaluate_invertProgram_succ (p : Program) (x : Word) (fuel : Nat) (b : Bool) :
    evaluate (invertProgram p) x (fuel + 1) = some b ↔ evaluate p x fuel = some (!b) := by
  rw [evaluate_spec, evaluate_spec]
  constructor
  · rintro ⟨t, ht, fin', hex, hho⟩
    obtain ⟨hfin, hhead⟩ := (haltOutput_invertProgram_iff p fin' b).mp hho
    obtain ⟨t₀, ht₀, fin, hex_p, hho_p⟩ :=
      executes_to_halt_invertProgram (Nat.zero_le _) hex hfin hhead
    exact ⟨t₀, by omega, fin, hex_p, hho_p⟩
  · rintro ⟨t, ht, fin, hex, hho⟩
    have hex_inv := executes_preserved_invertProgram p hex
    have hs_end : step (invertProgram p) fin = some (p.length + 1, write (some b) fin.2) :=
      (step_to_halt_invertProgram_iff p fin (write (some b) fin.2)).mpr
        ⟨!b, hho, by simp⟩
    refine ⟨t + 1, by omega, (p.length + 1, write (some b) fin.2),
      execComp hex_inv (Executes.next hs_end (Executes.refl _)), ?_⟩
    exact (haltOutput_invertProgram_iff p _ b).mpr ⟨rfl, rfl⟩

/-- `invertProgram p` cannot halt in `0` steps because halting outputs pass through the extra rewrite state `p.length + 1`. -/
theorem evaluate_invertProgram_zero (p : Program) (x : Word) :
    evaluate (invertProgram p) x 0 = none := by
  cases hev : evaluate (invertProgram p) x 0 with
  | none => rfl
  | some b =>
      obtain ⟨t, ht, fin', hex, hho⟩ := (evaluate_spec _ x 0 b).mp hev
      obtain ⟨hfin, _⟩ := (haltOutput_invertProgram_iff p fin' b).mp hho
      have ht0 : t = 0 := by omega
      subst ht0
      cases hex
      simp [initial] at hfin

/-- `InP` is unconditionally closed under Boolean complement via `invertProgram`. -/
theorem inP_complement {L : Word → Bool} (h : InP L) : InP (fun x => !L x) := by
  obtain ⟨p, c, k, hp⟩ := h
  refine ⟨invertProgram p, c + 1, k, fun x => ?_⟩
  set N := (x.length + 1) ^ k
  have hN1 : 1 ≤ N := Nat.one_le_pow k (x.length + 1) (by omega)
  have hle : c * N + 1 ≤ (c + 1) * N := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hev : evaluate (invertProgram p) x (c * N + 1) = some (!L x) :=
    (evaluate_invertProgram_succ p x (c * N) (!L x)).mpr (by simpa using hp x)
  obtain ⟨t, ht, fin, hex, hho⟩ := (evaluate_spec _ x (c * N + 1) (!L x)).mp hev
  exact (evaluate_spec _ x ((c + 1) * N) (!L x)).mpr ⟨t, Nat.le_trans ht hle, fin, hex, hho⟩

/-- `InP` is closed under Boolean complementation (`InP (!L) ↔ InP L`). -/
theorem inP_complement_iff (L : Word → Bool) : InP (fun x => !L x) ↔ InP L :=
  ⟨fun h => by simpa using inP_complement h, inP_complement⟩

/-- `coSatWord` is in `P` iff `satWord` is in `P`. -/
theorem inP_coSatWord_iff_inP_satWord : InP coSatWord ↔ InP satWord :=
  inP_complement_iff satWord

/-! ### Reusable `BinaryBlock` Field Gadgets for Paired Verifier & `InNP` Reductions -/

/-- One-step entry from `initial x` into delimited field layout `([], none, x.map some)`,
which is tape-congruent to `([], none, encodeFields [x] ++ blanks 0)`. -/
def enterFieldBlock : Block 1 :=
  Block.branch3 (0, 3) (0, 1) (0, 1)

/-- `enterFieldBlock` occupies a single state. -/
@[simp] theorem enterFieldBlock_len : enterFieldBlock.len = 1 := rfl

/-- In one step from the `initial x` tape, `enterFieldBlock` positions the head on a leading blank immediately left of `x.map some`. -/
theorem enterFieldBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed enterFieldBlock p base exits) (x : Word) :
    Executes (step p) (base, (initial x).2) 1 (exits 0, [], none, x.map some) := by
  unfold enterFieldBlock at h
  cases x with
  | nil =>
      simpa [initial, action, write] using
        Block.branch3_exec h (t := ([], none, [])) (t' := ([], none, [])) (by simp [action, write])
  | cons b tl =>
      cases b
      · have hs := Block.branch3_exec h (t := ([], some false, tl.map some))
          (t' := left ([], some false, tl.map some)) (by simp [action])
        simpa [initial, left] using hs
      · have hs := Block.branch3_exec h (t := ([], some true, tl.map some))
          (t' := left ([], some true, tl.map some)) (by simp [action])
        simpa [initial, left] using hs

/-- Wrap a 0-exit field-tape `Block 0` with `enterFieldBlock` to produce a standalone `Program` starting from `initial x`. -/
def runFromInitial (B : Block 0) : Program :=
  (enterFieldBlock.seq B).toProgram

/-- Evaluates `runFromInitial B` on `x` with fuel `1 + fuel` whenever `B` halts with output `ans` from the single-field tape `[x]` within `fuel` steps. -/
theorem runFromInitial_eval {B : Block 0} (hB_pos : 0 < B.len) {x : Word} {fuel : Nat} {ans : Bool}
    (hrun : Installed B (runFromInitial B) 1 Fin.elim0 →
      ∃ tf fin, tf ≤ fuel ∧
        Executes (step (runFromInitial B)) (1, [], none, encodeFields [x] ++ blanks 0) tf fin ∧
        haltOutput (runFromInitial B) fin = some ans) :
    evaluate (runFromInitial B) x (1 + fuel) = some ans := by
  set p := runFromInitial B
  have hinst : Installed (enterFieldBlock.seq B) p 0 Fin.elim0 := Installed.toProgram _
  have iEnt := hinst.seq_left (Or.inr hB_pos)
  have iB : Installed B p 1 Fin.elim0 := by simpa using hinst.seq_right
  have s0 := enterFieldBlock_exec iEnt x
  rw [exits1_app, entry_of_pos hB_pos] at s0
  simp only [Nat.zero_add, enterFieldBlock_len] at s0
  obtain ⟨tf, fin, htf, hex, hho⟩ := hrun iB
  have hpad : toConfig (1, [], none, encodeFields [x] ++ blanks 0) =
      toConfig (1, [], none, x.map some) := by
    simpa [encodeFields, blanks] using
      PNP.BinaryTapeCongruence.padding 1 [] (x.map some) none 0 1
  obtain ⟨fin', hex', hcfg⟩ := PNP.BinaryTapeCongruence.executes p hex hpad
  have hho' : haltOutput p fin' = some ans :=
    (PNP.BinaryTapeCongruence.observation p hcfg).symm.trans hho
  exact evaluate_of_executes_halt (Nat.add_le_add_left htf 1) (execComp s0 hex') hho'

/-- One-state `Block 2` that unconditionally leaves the tape unchanged and routes to exit `1`. -/
def jumpExit1 : Block 2 :=
  Block.branch3 (1, 3) (1, 4) (1, 5)

/-- Wraps a preprocessing `Block 2` with `enterFieldBlock` on entry and shifts the head right onto exit `0`'s output word for handoff to a tail `Program`. -/
def branchPreprocessWrap (B : Block 2) : Block 2 :=
  (enterFieldBlock.seq B).seq2 ((Block.atom 2).retarget (fun _ => 0)) jumpExit1

/-- Build a `Program` that runs preprocessing block `B`; on exit `0` it hands the rewritten word to `tail`, and on exit `1` it halts immediately with Boolean `b`. -/
def branchPreprocessProgramBool (B : Block 2) (tail : Program) (b : Bool) : Program :=
  (branchPreprocessWrap B).branchProgram tail b

/-- Specialization of `branchPreprocessProgramBool` that halts with `false` on preprocessing exit `1`. -/
abbrev branchPreprocessProgram (B : Block 2) (tail : Program) : Program :=
  branchPreprocessProgramBool B tail false

/-- If preprocessing block `B` reaches exit `1` within `fuel - 3` steps, `branchPreprocessProgramBool B tail b` halts with output `b` within `fuel` steps. -/
theorem branchPreprocessBool_exit1 {B : Block 2} (hB_pos : 0 < B.len) (tail : Program) (b : Bool)
    {x : Word} {fuel : Nat}
    (hrun : ∀ {exB : Fin 2 → Nat}, Installed B (branchPreprocessProgramBool B tail b) 1 exB →
      ∃ tf td, tf + 3 ≤ fuel ∧
        Executes (step (branchPreprocessProgramBool B tail b))
          (1, [], none, encodeFields [x] ++ blanks 0) tf (exB 1, td)) :
    evaluate (branchPreprocessProgramBool B tail b) x fuel = some b := by
  set W := branchPreprocessWrap B
  set p := branchPreprocessProgramBool B tail b
  obtain ⟨iW, _⟩ := branchProgram_installed W tail b
  have iW' : Installed ((enterFieldBlock.seq B).seq2 ((Block.atom 2).retarget (fun _ => 0)) jumpExit1)
      p 0 (exits2 (W.len + 2) W.len) := iW
  obtain ⟨iEB, _, iPj⟩ := iW'.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have iEnt := iEB.seq_left (Or.inl (by decide))
  have iB := iEB.seq_right
  simp only [Nat.zero_add, enterFieldBlock_len] at iB
  have s0 := enterFieldBlock_exec iEnt x
  rw [exits1_app, entry_of_pos hB_pos] at s0
  simp only [Nat.zero_add, enterFieldBlock_len] at s0
  obtain ⟨tf, td, htf, hex⟩ := hrun iB
  have hpad : toConfig (1, [], none, encodeFields [x] ++ blanks 0) =
      toConfig (1, [], none, x.map some) := by
    simpa [encodeFields, blanks] using
      PNP.BinaryTapeCongruence.padding 1 [] (x.map some) none 0 1
  obtain ⟨c1, hex1, hcfg1⟩ := PNP.BinaryTapeCongruence.executes p hex hpad
  rcases c1 with ⟨q1, tdL, tdH, tdR⟩
  have hlbl1 : q1 = (enterFieldBlock.seq B).len + ((Block.atom 2).retarget (fun _ => (0 : Fin 2))).len := by
    have hle := PNP.BinaryTapeCongruence.label_eq hcfg1
    simp only [exits2_one, jumpExit1, entry, Block.branch3_len, Nat.one_ne_zero, ↓reduceIte,
      Nat.zero_add] at hle
    exact hle.symm
  subst hlbl1
  have s_pj : Executes (step p)
      ((enterFieldBlock.seq B).len + ((Block.atom 2).retarget (fun _ => (0 : Fin 2))).len, tdL, tdH, tdR) 1
      (W.len, tdL, tdH, tdR) := by
    unfold jumpExit1 at iPj
    rcases tdH with _ | false | true
    · simpa [exits2_one, action, write, Nat.zero_add] using
        Block.branch3_exec iPj (t := (tdL, none, tdR)) (t' := (tdL, none, tdR)) (by simp [action, write])
    · simpa [exits2_one, action, write, Nat.zero_add] using
        Block.branch3_exec iPj (t := (tdL, some false, tdR)) (t' := (tdL, some false, tdR)) (by simp [action, write])
    · simpa [exits2_one, action, write, Nat.zero_add] using
        Block.branch3_exec iPj (t := (tdL, some true, tdR)) (t' := (tdL, some true, tdR)) (by simp [action, write])
  exact branchProgram_exit1_eval (by omega) (execComp s0 (execComp hex1 s_pj))

/-- If preprocessing block `B` reaches exit `1` within `fuel - 3` steps, `branchPreprocessProgram B tail` halts with `false` within `fuel` steps. -/
theorem branchPreprocess_exit1 {B : Block 2} (hB_pos : 0 < B.len) (tail : Program)
    {x : Word} {fuel : Nat}
    (hrun : ∀ {exB : Fin 2 → Nat}, Installed B (branchPreprocessProgram B tail) 1 exB →
      ∃ tf td, tf + 3 ≤ fuel ∧
        Executes (step (branchPreprocessProgram B tail))
          (1, [], none, encodeFields [x] ++ blanks 0) tf (exB 1, td)) :
    evaluate (branchPreprocessProgram B tail) x fuel = some false :=
  branchPreprocessBool_exit1 hB_pos tail false hrun

/-- If preprocessing block `B` rewrites `[x]` to `[y]` via exit `0` in `tf` steps and `tail` evaluates `y` to `ans` in `t₁` steps, then `branchPreprocessProgramBool B tail b` evaluates `x` to `ans` within `tf + 2 + t₁` steps. -/
theorem branchPreprocessBool_exit0 {B : Block 2} (hB_pos : 0 < B.len) (tail : Program) (b : Bool)
    {x y : Word} {t₁ fuel : Nat} {ans : Bool}
    (hrun : ∀ {exB : Fin 2 → Nat}, Installed B (branchPreprocessProgramBool B tail b) 1 exB →
      ∃ tf M', tf + 2 + t₁ ≤ fuel ∧
        Executes (step (branchPreprocessProgramBool B tail b))
          (1, [], none, encodeFields [x] ++ blanks 0) tf
          (exB 0, [], none, encodeFields [y] ++ blanks M'))
    (hev : evaluate tail y t₁ = some ans) :
    evaluate (branchPreprocessProgramBool B tail b) x fuel = some ans := by
  set W := branchPreprocessWrap B
  set p := branchPreprocessProgramBool B tail b
  obtain ⟨iW, _⟩ := branchProgram_installed W tail b
  have iW' : Installed ((enterFieldBlock.seq B).seq2 ((Block.atom 2).retarget (fun _ => 0)) jumpExit1)
      p 0 (exits2 (W.len + 2) W.len) := iW
  obtain ⟨iEB, iA2, _⟩ := iW'.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have iEnt := iEB.seq_left (Or.inl (by decide))
  have iB := iEB.seq_right
  simp only [Nat.zero_add, enterFieldBlock_len] at iB
  have s0 := enterFieldBlock_exec iEnt x
  rw [exits1_app, entry_of_pos hB_pos] at s0
  simp only [Nat.zero_add, enterFieldBlock_len] at s0
  obtain ⟨tf, M', htf, hex⟩ := hrun iB
  have hpad_in : toConfig (1, [], none, encodeFields [x] ++ blanks 0) =
      toConfig (1, [], none, x.map some) := by
    simpa [encodeFields, blanks] using
      PNP.BinaryTapeCongruence.padding 1 [] (x.map some) none 0 1
  set bA2 := (enterFieldBlock.seq B).len
  have hpad_out : toConfig (bA2, [], none, encodeFields [y] ++ blanks M') =
      toConfig (bA2, [], none, y.map some) := by
    have : encodeFields [y] ++ blanks M' = y.map some ++ List.replicate (M' + 1) none := by
      simp [encodeFields, blanks, List.replicate_succ]
    rw [this]
    simpa using PNP.BinaryTapeCongruence.padding bA2 [] (y.map some) none 0 (M' + 1)
  rw [exits2_zero, entry_of_pos (by simp)] at hex
  simp only [Nat.zero_add] at hex iA2
  obtain ⟨c_mid, hex_mid, hcfg_mid⟩ := PNP.BinaryTapeCongruence.executes p hex hpad_in
  have hcfg_y : toConfig (bA2, [], none, y.map some) = toConfig c_mid :=
    hpad_out.symm.trans hcfg_mid
  have s_a2 := Block.atom_exec iA2.retarget
    (t := ([], none, y.map some)) (t' := right ([], none, y.map some)) (by simp [action])
  simp only [exits2_zero] at s_a2
  obtain ⟨c_end, hex_end, hcfg_end⟩ := PNP.BinaryTapeCongruence.executes p s_a2 hcfg_y
  have hcfg_init : toConfig c_end = toConfig (shiftConfig (W.len + 2) (initial y)) := by
    refine hcfg_end.symm.trans ?_
    simpa [right, shiftConfig, initial] using
      PNP.BinaryTapeCongruence.left_blanks (W.len + 2) 1
        ((y.map some).head?.getD none) ((y.map some).tail)
  obtain ⟨t₂, ht₂, fin, hex_tail, hhalt⟩ := (evaluate_spec tail y t₁ ans).mp hev
  let pre := W.rows 0 (exits2 (W.len + 2) W.len) ++ (Block.haltBool b).rows W.len Fin.elim0
  have hpre : pre.length = W.len + 2 := by simp [pre, W.rows_length, Block.haltBool]
  have hp_eq : p = linked pre tail [constRow 0 6] := rfl
  have hlink : Executes (step p) (shiftConfig (W.len + 2) (initial y)) t₂
      (shiftConfig (W.len + 2) fin) := by
    rw [hp_eq, ← hpre]; exact executes_linked pre [constRow 0 6] hex_tail
  obtain ⟨d_fin, hd, hcd⟩ := PNP.BinaryTapeCongruence.executes p hlink hcfg_init.symm
  have hobs : haltOutput p (shiftConfig (W.len + 2) fin) = some ans := by
    unfold haltOutput at hhalt ⊢
    obtain ⟨ins, hl, hi⟩ := Option.bind_eq_some_iff.mp hhalt
    have hll := lookup_linked pre tail [constRow 0 6] fin.1 fin.2.2.1 (lookup_label_lt hl)
    rw [hp_eq, shiftConfig, ← hpre, hll, hl]
    simpa [relocateInstruction] using hi
  exact evaluate_of_executes_halt (by omega)
    (execComp (execComp s0 (execComp hex_mid hex_end)) hd)
    ((PNP.BinaryTapeCongruence.observation p hcd).symm.trans hobs)

/-- Specialization of `branchPreprocessBool_exit0` for `branchPreprocessProgram` (`b = false`). -/
theorem branchPreprocess_exit0 {B : Block 2} (hB_pos : 0 < B.len) (tail : Program)
    {x y : Word} {t₁ fuel : Nat} {ans : Bool}
    (hrun : ∀ {exB : Fin 2 → Nat}, Installed B (branchPreprocessProgram B tail) 1 exB →
      ∃ tf M', tf + 2 + t₁ ≤ fuel ∧
        Executes (step (branchPreprocessProgram B tail))
          (1, [], none, encodeFields [x] ++ blanks 0) tf
          (exB 0, [], none, encodeFields [y] ++ blanks M'))
    (hev : evaluate tail y t₁ = some ans) :
    evaluate (branchPreprocessProgram B tail) x fuel = some ans :=
  branchPreprocessBool_exit0 hB_pos tail false hrun hev

/-- Relocatable three-way unary length comparator (`<`, `=`, `>`). -/
def cmpExit (a b : Nat) : Fin 3 :=
  if a < b then 0 else if a = b then 1 else 2

/-- 3-exit `Block 3` lifting `BinaryUnaryCompare` to compare two adjacent unary fields `[1^a, 1^b]`, routing to exit `0` (`a < b`), `1` (`a = b`), or `2` (`a > b`). -/
def unaryCompareBlock : Block 3 :=
  liftSub (PNP.BinaryUnaryCompare.programWithExits [] [] [])
    [(21, 0, 3), (22, 1, 3), (23, 2, 3)]

/-- `unaryCompareBlock` consists of exactly `24` states. -/
@[simp] theorem unaryCompareBlock_len : unaryCompareBlock.len = 24 := rfl

/-- Execution and quadratic step bound for `unaryCompareBlock`: leaves `[1^a, 1^b]` intact and branches to `exits (cmpExit a b)` in at most `4 * (a + b + 2)^2 + 1` steps. -/
theorem unaryCompareBlock_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (hinst : Installed unaryCompareBlock p base exits) (a b : Nat) (L R : List Symbol) :
    ∃ t ≤ 4 * (a + b + 2) ^ 2 + 1,
      Executes (step p) (base, L, none, encodeFields [List.replicate a true, List.replicate b true] ++ R) t
        (exits (cmpExit a b), L, none, encodeFields [List.replicate a true, List.replicate b true] ++ R) := by
  let sub := PNP.BinaryUnaryCompare.programWithExits [] [] []
  have hports : ∀ pt ∈ ([(21, (0 : Fin 3), 3), (22, (1 : Fin 3), 3), (23, (2 : Fin 3), 3)] : List _),
      sub[pt.1]? = some [] := by
    rintro pt hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rfl
    · rcases List.mem_cons.mp hmem with rfl | hmem
      · rfl
      · rcases List.mem_singleton.mp hmem with rfl; rfl
  have hex := PNP.BinaryUnaryCompare.compares [] [] [] a b L R
  have hbnd := PNP.BinaryUnaryCompare.quadratic_bound a b
  have htr := liftSub_trace hports hinst hex
  have hmap : ∀ k : Nat, (List.replicate k true).map some = List.replicate k (some true) := by
    intro k; simp
  set td : TapeData := (L, none, encodeFields [List.replicate a true, List.replicate b true] ++ R)
  have hcfg0 : PNP.BinaryUnaryCompare.initial a b L R = (0, td) := by
    simp [PNP.BinaryUnaryCompare.initial, td, encodeFields, hmap]
  have hcfgF : PNP.BinaryUnaryCompare.final a b L R = (PNP.BinaryUnaryCompare.exit a b, td) := by
    simp [PNP.BinaryUnaryCompare.final, hcfg0]
  rw [hcfg0, hcfgF] at htr
  simp only [shiftConfig, Nat.add_zero] at htr
  have hexit : Executes (step p) (base + PNP.BinaryUnaryCompare.exit a b, td) 1
      (exits (cmpExit a b), td) := by
    unfold PNP.BinaryUnaryCompare.exit cmpExit
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceIte]
      exact liftSub_exit hinst (td := td) (td' := td) (by decide) rfl (by simp [action, write, td])
    · by_cases heq : a = b
      · subst heq
        simp only [Nat.lt_irrefl, ↓reduceIte]
        exact liftSub_exit hinst (td := td) (td' := td) (by decide) rfl (by simp [action, write, td])
      · simp only [hlt, heq, ↓reduceIte]
        exact liftSub_exit hinst (td := td) (td' := td) (by decide) rfl (by simp [action, write, td])
  exact ⟨PNP.BinaryUnaryCompare.cost a b + 1, by omega, execComp htr hexit⟩

/-- `unaryCompareBlock` has positive state count. -/
theorem unaryCompareBlock_len_pos : 0 < unaryCompareBlock.len := by decide

attribute [irreducible] unaryCompareBlock

/-- Irreducible wrapper around `indexedReadBlock` to keep downstream block-installation proofs fast. -/
def irredIndexedRead : Block 3 := indexedReadBlock

/-- `irredIndexedRead` has positive state count. -/
theorem irredIndexedRead_len_pos : 0 < irredIndexedRead.len := by
  simp [irredIndexedRead, indexedReadBlock_len]

/-- Execution and step bound for `irredIndexedRead`: reads `xs[i]?` from `[1^i, xs]` without modifying the tape and branches to `optBoolExit xs[i]?` in at most `8 * (i + 2)^2 + 1` steps. -/
theorem irredIndexedRead_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (hinst : Installed irredIndexedRead p base exits)
    (i : Nat) (xs : Word) (L R : List Symbol) :
    ∃ t ≤ 8 * (i + 2) ^ 2 + 1,
      Executes (step p)
        (base, L, none, List.replicate i (some true) ++ [none, none] ++ xs.map some ++ [none] ++ R)
        t
        (exits (optBoolExit xs[i]?), L, none,
          List.replicate i (some true) ++ [none, none] ++ xs.map some ++ [none] ++ R) :=
  indexedReadBlock_exec hinst i xs L R

attribute [irreducible] irredIndexedRead

/-- Irreducible wrapper around `acrossFields3 k B` that runs a 3-exit block `B` past `k` leading fields and returns the head to the start. -/
def acrossFields3_irred (k : Nat) (B : Block 3) : Block 3 := acrossFields3 k B

/-- `acrossFields3_irred k B` has positive state count. -/
theorem acrossFields3_irred_len_pos (k : Nat) (B : Block 3) : 0 < (acrossFields3_irred k B).len := by
  simp [acrossFields3_irred, acrossFields3]

/-- Execution and overhead bound for `acrossFields3_irred`: preserves the `ws.length` leading fields while forwarding any execution of `B` on the trailing suffix `R`. -/
theorem acrossFields3_irred_exec {p : Program} {B : Block 3} (ws : List Word)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (acrossFields3_irred ws.length B) p base exits)
    {L R R' : List Symbol} {Bnd : Nat} {ei : Fin 3}
    (hB : ∀ {bB eB}, Installed B p bB eB →
      ∃ t ≤ Bnd, Executes (step p) (bB, leftStack ws L, none, R) t (eB ei, leftStack ws L, none, R')) :
    ∃ t ≤ 2 * fieldsCost ws + Bnd + 1,
      Executes (step p) (base, L, none, encodeFields ws ++ R)
        t (exits ei, L, none, encodeFields ws ++ R') := by
  unfold acrossFields3_irred at h
  obtain ⟨t, ht, hex⟩ := acrossFields3_exists ws h hB
  rw [entry_of_pos (by simp [acrossFields3])] at hex
  exact ⟨t, ht, hex⟩

/-- Existential-postcondition variant of `acrossFields3_irred_exec` threading a predicate `P` on the resulting right-hand tape suffix `R'`. -/
theorem acrossFields3_irred_exec_P {p : Program} {B : Block 3} (ws : List Word)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (acrossFields3_irred ws.length B) p base exits)
    {L R : List Symbol} (P : List Symbol → Prop) {Bnd : Nat} {ei : Fin 3}
    (hB : ∀ {bB eB}, Installed B p bB eB →
      ∃ t R', t ≤ Bnd ∧ P R' ∧
        Executes (step p) (bB, leftStack ws L, none, R) t (eB ei, leftStack ws L, none, R')) :
    ∃ t R', t ≤ 2 * fieldsCost ws + Bnd + 1 ∧ P R' ∧
      Executes (step p) (base, L, none, encodeFields ws ++ R)
        t (exits ei, L, none, encodeFields ws ++ R') := by
  unfold acrossFields3_irred at h
  have hL := h.seq_left (Or.inl (by decide))
  obtain ⟨hM, hC0, hC1, hC2⟩ := seq3_parts h.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have e1 := skipFieldsRight_exec ws hL L R
  obtain ⟨tB, R', htB, hPR', e2⟩ := hB hM
  have hentM : entry (seq3 B
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 0))
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 1))
      (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 2)))
      (base + (repSeq ws.length skipFieldRight).len) exits =
      base + (repSeq ws.length skipFieldRight).len := by
    apply entry_of_pos; simp
  have hstart : entry (repSeq ws.length skipFieldRight) base
      (exits1 (entry (seq3 B
        (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 0))
        (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 1))
        (((Block.atom 3).seq (repSeq ws.length skipFieldLeft)).retarget (fun _ => 2)))
        (base + (repSeq ws.length skipFieldRight).len) exits)) = base := by
    cases ws <;> simp [entry]
  rw [hstart, exits1_app, hentM] at e1
  rcases ei with ⟨_ | _ | _, hlt⟩
  · have ea := Block.atom_exec (hC0.retarget.seq_left (Or.inl (by decide)))
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) (by simp [action, write])
    have e3 := skipFieldsLeft_exec ws hC0.retarget.seq_right L R'
    have he0 : (⟨0, hlt⟩ : Fin 3) = 0 := rfl
    rw [he0, exits3_zero, entry_of_pos (by simp)] at e2
    rw [he0]
    exact ⟨fieldsCost ws + (tB + (1 + fieldsCost ws)), R', by omega, hPR',
      by simpa [Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))⟩
  · have ea := Block.atom_exec (hC1.retarget.seq_left (Or.inl (by decide)))
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) (by simp [action, write])
    have e3 := skipFieldsLeft_exec ws hC1.retarget.seq_right L R'
    have he1 : (⟨1, hlt⟩ : Fin 3) = 1 := rfl
    rw [he1, exits3_one, entry_of_pos (by simp)] at e2
    rw [he1]
    exact ⟨fieldsCost ws + (tB + (1 + fieldsCost ws)), R', by omega, hPR',
      by simpa [Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))⟩
  · have ea := Block.atom_exec (hC2.retarget.seq_left (Or.inl (by decide)))
      (t := (leftStack ws L, none, R')) (t' := (leftStack ws L, none, R')) (by simp [action, write])
    have e3 := skipFieldsLeft_exec ws hC2.retarget.seq_right L R'
    have he2 : (⟨_ + 2, hlt⟩ : Fin 3) = 2 := by ext; simp; omega
    rw [he2, exits3_two, entry_of_pos (by simp)] at e2
    rw [he2]
    exact ⟨fieldsCost ws + (tB + (1 + fieldsCost ws)), R', by omega, hPR',
      by simpa [Nat.add_assoc] using execComp e1 (execComp e2 (execComp ea e3))⟩

attribute [irreducible] acrossFields3_irred

/-- Stream transducer extracting the suffix after the first `false` delimiter (`1^n 0 ++ q ↦ q`). -/
def tailAfterZeroStep (s : Fin 2) (b : Bool) : Fin 2 × Word :=
  if s.val = 0 then
    if b then (0, []) else (1, [])
  else
    (1, [b])

private theorem foldl_tailAfterZeroStep_state1 (xs acc : Word) :
    xs.foldl (streamFoldStep tailAfterZeroStep) (1, acc) = (1, acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons b xs ih => simpa [streamFoldStep, tailAfterZeroStep, List.append_assoc] using ih (acc ++ [b])

private theorem foldl_tailAfterZeroStep_unary (n : Nat) (q acc : Word) :
    (List.replicate n true ++ false :: q).foldl (streamFoldStep tailAfterZeroStep) (0, acc) =
      (1, acc ++ q) := by
  induction n generalizing acc with
  | zero =>
      simp only [List.replicate_zero, List.nil_append, List.foldl_cons, streamFoldStep,
        tailAfterZeroStep, Fin.val_zero, ↓reduceIte, Bool.false_eq_true, List.append_nil]
      exact foldl_tailAfterZeroStep_state1 q acc
  | succ n ih =>
      simpa [List.replicate_succ, streamFoldStep, tailAfterZeroStep] using ih acc

/-- 2-exit block that scans field `0`, appends all bits strictly after its first `false` as a new field past `k_mid` intermediate fields, and takes exit `1` iff a `false` delimiter was found. -/
def tailAfterZeroBlock (k_mid : Nat) : Block 2 :=
  (pushFieldIrred (k_mid + 1)).seq (streamTransduceWord tailAfterZeroStep k_mid)

/-- `tailAfterZeroBlock k_mid` has positive state count. -/
theorem tailAfterZeroBlock_len_pos (k_mid : Nat) : 0 < (tailAfterZeroBlock k_mid).len := by
  simp [tailAfterZeroBlock, pushFieldIrred_len_pos]

/-- On a field `src = 1^n ++ 0 :: q` followed by `mid` (`mid.length = k_mid`), `tailAfterZeroBlock` appends `q` and takes exit `1` in quadratic steps. -/
theorem tailAfterZeroBlock_exec {p : Program} (mid : List Word) {k_mid : Nat}
    (hmid : mid.length = k_mid) {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (tailAfterZeroBlock k_mid) p base exits)
    (n : Nat) (q : Word) (M : Nat) :
    let src := List.replicate n true ++ false :: q
    let S := src.length + fieldsCost mid + 10
    ∃ t M', t ≤ 40 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields (src :: mid) ++ blanks M)
        t (exits 1, [], none, encodeFields (src :: (mid ++ [q])) ++ blanks M') := by
  subst hmid
  dsimp only
  set src := List.replicate n true ++ false :: q
  set S := src.length + fieldsCost mid + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  unfold tailAfterZeroBlock at h
  have i1 := h.seq_left (Or.inl (by decide))
  have i2 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec (src :: mid) (by simp) i1 [] M
  rw [exits1_app, entry_of_pos (by simp [streamTransduceWord])] at e1
  have hmB : ∀ (s : Fin 2) (b : Bool), (tailAfterZeroStep s b).2.length ≤ 1 := by
    intro s b; unfold tailAfterZeroStep; split <;> try cases b <;> simp
  obtain ⟨t2, M2, ht2, e2⟩ :=
    streamTransduceWord_exec (by decide) tailAfterZeroStep mid hmB i2 src [] [] M1
  have hex0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  rw [hex0, foldl_tailAfterZeroStep_unary n q []] at e2
  simp only [List.nil_append] at e2
  have htot : t1 + t2 ≤ 40 * S ^ 2 := by
    simp only [fieldsCost, List.length_nil] at ht1 ht2
    have h2 : t2 ≤ S * (10 * S) :=
      Nat.le_trans ht2 (Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega))
    rw [mul_left_sq] at h2
    have hS_sq : S ≤ S ^ 2 := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    have : t1 ≤ 4 * S := by dsimp only [S]; omega
    omega
  exact ⟨t1 + t2, M2, htot,
    by simpa only [List.cons_append, List.nil_append] using execComp e1 e2⟩

attribute [irreducible] tailAfterZeroBlock

/-- Drop the first `m` fields from `encodeFields (ws ++ [y]) ++ blanks M`, leaving `encodeFields [y] ++ blanks M'`. -/
def dropPrefixFields : Nat → Block 1
  | 0 => passJump 0
  | m + 1 => (acrossFields1_irred m dropFirstField).seq (dropPrefixFields m)

/-- `dropPrefixFields m` has positive state count for every `m`. -/
theorem dropPrefixFields_len_pos : ∀ m, 0 < (dropPrefixFields m).len
  | 0 => passJump_len_pos 0
  | m + 1 => by simp [dropPrefixFields, acrossFields1_irred_len_pos]

private theorem fieldsCost_nonneg_len (ws : List Word) : ws.length ≤ fieldsCost ws := by
  induction ws with
  | nil => simp only [fieldsCost, List.length_nil, Nat.le_refl]
  | cons w ws ih => simp only [fieldsCost, List.length_cons]; omega

private theorem ef_app (a b : List Word) (M : Nat) :
    encodeFields a ++ (encodeFields b ++ blanks M) = encodeFields (a ++ b) ++ blanks M := by
  rw [← List.append_assoc, ← encodeFields_append]

private theorem fc_app (a b : List Word) : fieldsCost (a ++ b) = fieldsCost a + fieldsCost b := by
  induction a with
  | nil => simp only [List.nil_append, fieldsCost, Nat.zero_add]
  | cons _ _ ih => simp only [List.cons_append, fieldsCost, ih, Nat.add_assoc]

private theorem fc_replicate (m : Nat) (w : Word) :
    fieldsCost (List.replicate m w) = m * (w.length + 2) := by
  induction m with
  | zero => simp only [List.replicate_zero, fieldsCost, Nat.zero_mul]
  | succ m ih => simp only [List.replicate_succ, fieldsCost, ih, Nat.succ_mul]; omega

/-- Drops the first `m` fields `ws` in front of `y`, leaving `[y]` on the tape in `O((fieldsCost ws + |y|)^2)` steps. -/
theorem dropPrefixFields_exec {p : Program} :
    ∀ (m : Nat) (ws : List Word) (_hws : ws.length = m) (y : Word)
      {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (dropPrefixFields m) p base exits) (M : Nat),
      let S := fieldsCost ws + y.length + 10
      ∃ t M', t ≤ 40 * S ^ 3 ∧
        Executes (step p) (base, [], none, encodeFields (ws ++ [y]) ++ blanks M)
          t (exits 0, [], none, encodeFields [y] ++ blanks M')
  | 0, ws, hws, y, base, exits, h, M => by
      cases ws with
      | nil =>
          dsimp only [dropPrefixFields] at h
          have e1 := passJump_exec h ([], none, encodeFields [y] ++ blanks M)
          have h1 : 1 ≤ 40 * (fieldsCost [] + y.length + 10) ^ 3 := by
            have := Nat.one_le_pow 3 (fieldsCost [] + y.length + 10) (by simp [fieldsCost])
            omega
          exact ⟨1, M, h1, by simpa using e1⟩
      | cons _ _ => simp at hws
  | m + 1, ws, hws, y, base, exits, h, M => by
      dsimp only
      have hne : ws ≠ [] := by intro he; subst he; simp at hws
      have hsplit : ws = ws.dropLast ++ [ws.getLast hne] := (List.dropLast_append_getLast hne).symm
      set pre := ws.dropLast
      set u := ws.getLast hne
      have hpre_len : pre.length = m := by simp [pre, hws]
      have hfc_split : fieldsCost ws = fieldsCost pre + (u.length + 2) := by
        conv_lhs => rw [hsplit]
        rw [fc_app]; simp only [fieldsCost, Nat.add_assoc]
      set S := fieldsCost ws + y.length + 10
      have hS10 : 10 ≤ S := by dsimp only [S]; omega
      unfold dropPrefixFields at h
      have i1 := h.seq_left (Or.inl Nat.zero_lt_one)
      have i2 := h.seq_right
      have hi1' : Installed (acrossFields1_irred pre.length dropFirstField) p _ _ := hpre_len.symm ▸ i1
      obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields1_irred_exec pre hi1'
        (L := []) (R := encodeFields [u, y] ++ blanks M)
        (P := fun R1 => ∃ M1, R1 = encodeFields [y] ++ blanks M1)
        (Bnd := (u.length + 2) * (8 * u.length + 6 * y.length + 24))
        (fun {bB eB} hiDf => by
          obtain ⟨td, M1, htd, hexd⟩ := dropFirstField_exec hiDf u y _ M
          have hd_pos : 0 < dropFirstField.len := by simp [dropFirstField, shiftAcrossBlank]
          rw [entry_of_pos hd_pos]
          exact ⟨td, _, htd, ⟨M1, rfl⟩, hexd⟩)
      rw [hpre_len, exits1_app, entry_of_pos (dropPrefixFields_len_pos m)] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := dropPrefixFields_exec m pre hpre_len y i2 M1
      have he1_in : encodeFields pre ++ (encodeFields [u, y] ++ blanks M) =
          encodeFields (ws ++ [y]) ++ blanks M := by
        conv_rhs => rw [hsplit]
        simp [encodeFields_append, List.append_assoc]
      have he1_out : encodeFields pre ++ (encodeFields [y] ++ blanks M1) =
          encodeFields (pre ++ [y]) ++ blanks M1 := by
        simp [encodeFields_append]
      rw [he1_in, he1_out] at e1
      -- Step bound via `S_pre + 1 ≤ S`:
      set S_pre := fieldsCost pre + y.length + 10
      have hSp_lt : S_pre + 2 ≤ S := by dsimp only [S_pre, S]; omega
      have ht1_b : t1 ≤ 20 * S ^ 2 := by
        have hu_S : u.length + 2 ≤ S := by dsimp only [S]; omega
        have hy_S : 8 * u.length + 6 * y.length + 24 ≤ 10 * S := by dsimp only [S]; omega
        have hmul := Nat.mul_le_mul hu_S hy_S
        rw [mul_left_sq] at hmul
        have hS_sq : S ≤ S ^ 2 := by
          calc S = S ^ 1 := (Nat.pow_one S).symm
            _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
        have : 2 * fieldsCost pre + 2 ≤ 2 * S := by dsimp only [S]; omega
        omega
      have hcube : S_pre ^ 3 + S ^ 2 ≤ S ^ 3 := by
        have p1 : S_pre ^ 3 ≤ S_pre * S ^ 2 := by
          calc S_pre ^ 3 = S_pre * S_pre ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
            _ ≤ S_pre * S ^ 2 := Nat.mul_le_mul_left S_pre (Nat.pow_le_pow_left (by omega) 2)
        have p2 : (S_pre + 2) * S ^ 2 ≤ S * S ^ 2 := Nat.mul_le_mul_right (S ^ 2) hSp_lt
        have p3 : (S_pre + 2) * S ^ 2 = S_pre * S ^ 2 + 2 * S ^ 2 := Nat.add_mul S_pre 2 (S ^ 2)
        have p4 : S * S ^ 2 = S ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
        omega
      refine ⟨t1 + t2, M2, ?_, execComp e1 e2⟩
      have hm40 := Nat.mul_le_mul_left 40 hcube
      rw [Nat.mul_add] at hm40
      omega

attribute [irreducible] dropPrefixFields

/-- Replace `[1^m, src]` with `[1^m, src.drop m]` in polynomial steps. -/
def dropStepInner : Block 1 :=
  (acrossFields1 1 pushEmptyField).seq ((mapTailWord 0 (fun b => [b])).seq dropFirstField)

/-- `dropStepInner` has positive state count. -/
theorem dropStepInner_len_pos : 0 < dropStepInner.len := by
  simp [dropStepInner]

/-- Wheel loop that applies `dropStepInner` `m` times on `[1^m, src]` to replace `src` with `src.drop m`. -/
def dropSelfAtUnary : Block 1 :=
  runWheel dropStepInner

/-- `dropSelfAtUnary` has positive state count. -/
theorem dropSelfAtUnary_len_pos : 0 < dropSelfAtUnary.len := by
  simp [dropSelfAtUnary]

/-- Replaces `[1^m, src]` with `[1^m, src.drop m]` in at most `60 * (m + |src| + 10)^3` steps. -/
theorem dropSelfAtUnary_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed dropSelfAtUnary p base exits)
    (m : Nat) (src : Word) (L : List Symbol) (M : Nat) :
    let S := m + src.length + 10
    ∃ t M', t ≤ 60 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [List.replicate m true, src] ++ blanks M)
        t (exits 0, L, none, encodeFields [List.replicate m true, src.drop m] ++ blanks M') := by
  dsimp only
  set S := m + src.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  let Rel (idx : Nat) (R_cur : List Symbol) : Prop :=
    ∃ Mc, R_cur = encodeFields [src.drop idx] ++ blanks Mc
  let Bnd := 30 * S ^ 2
  obtain ⟨t, R_f, ht, ⟨M', rfl⟩, hex⟩ := runWheel_exec m Rel Bnd
    (fun idx {bI eI} _ hiI L' R_in ⟨Mc, hRin⟩ => by
      subst hRin
      set cur := src.drop idx
      have hcur_le : cur.length ≤ src.length := by simp [cur]
      unfold dropStepInner at hiI
      have j1 := hiI.seq_left (Or.inl (by decide))
      have j2 := hiI.seq_right.seq_left (Or.inl (by decide))
      have j3 := hiI.seq_right.seq_right
      obtain ⟨t1, M1, ht1, e1⟩ := pushField_k [cur] rfl j1 L' Mc
      have hp1 : 0 < (acrossFields1 1 pushEmptyField).len := by simp
      have hp2 : 0 < (mapTailWord 0 (fun b => [b])).len := by simp [mapTailWord]
      have hp3 : 0 < dropFirstField.len := by simp [dropFirstField, shiftAcrossBlank]
      dsimp only [List.length_cons, List.length_nil] at e1
      rw [entry_of_pos hp1, exits1_app, entry_seq, entry_of_pos hp2] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := mapTailWord_exec [] (fun b => [b]) j2 cur [] L' M1
      have hid : ∀ l : Word, l.flatMap (fun b => [b]) = l := by
        intro l; induction l with | nil => rfl | cons b l ih => simp [ih]
      simp only [List.nil_append, hid, exits1_app, entry_of_pos hp3] at e2
      obtain ⟨t3, M3, ht3, e3⟩ := dropFirstField_exec j3 cur cur.tail L' M2
      have htail_eq : cur.tail = src.drop (idx + 1) := by simp [cur, List.tail_drop]
      rw [htail_eq] at e2 e3 ht3
      have hcur_t : (src.drop (idx + 1)).length ≤ src.length := by simp
      have hbnd : t1 + (t2 + t3) ≤ Bnd := by
        simp only [fieldsCost, List.length_nil, List.length_singleton, max_self] at ht1 ht2
        have ht2' : t2 ≤ S * (8 * S) + 4 :=
          Nat.le_trans ht2 (Nat.add_le_add_right
            (Nat.mul_le_mul (show cur.length + 1 ≤ S by dsimp only [S]; omega)
              (show 2 * cur.length + 2 * 0 + 2 * (0 + cur.length * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 8 * S by
                dsimp only [S]; omega)) 4)
        have ht3' : t3 ≤ S * (16 * S) :=
          Nat.le_trans ht3
            (Nat.mul_le_mul (show cur.length + 2 ≤ S by dsimp only [S]; omega)
              (show 8 * cur.length + 6 * (src.drop (idx + 1)).length + 24 ≤ 16 * S by
                dsimp only [S]; omega))
        have hS_sq : S ≤ S ^ 2 := by
          calc S = S ^ 1 := (Nat.pow_one S).symm
            _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
        rw [mul_left_sq] at ht3'; rw [mul_left_sq] at ht2'
        have : t1 ≤ 3 * S := by dsimp only [S]; omega
        dsimp only [Bnd]; omega
      rw [entry_of_pos dropStepInner_len_pos]
      exact ⟨t1 + (t2 + t3), _, hbnd, ⟨M3, rfl⟩,
        execComp (by simpa [encodeFields] using e1) (execComp e2 e3)⟩)
    h L (encodeFields [src] ++ blanks M) ⟨M, by simp⟩
  have htot : t ≤ 60 * S ^ 3 := by
    dsimp only [Bnd] at ht
    have hm1 : m + 1 ≤ S := by dsimp only [S]; omega
    have hS_sq : S ≤ S ^ 2 := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    have h4m : 30 * S ^ 2 + 4 * m + 12 ≤ 34 * S ^ 2 := by
      have : 4 * m + 12 ≤ 4 * S := by dsimp only [S]; omega
      omega
    have hmul := Nat.mul_le_mul hm1 h4m
    rw [mul_left_cube] at hmul; omega
  exact ⟨t, M', htot, by simpa [encodeFields] using hex⟩

attribute [irreducible] dropStepInner dropSelfAtUnary

/-- Prepare `[src, acc, 1^|acc|, [], src]` from `[src, acc]`. -/
def takePrepBlock : Block 1 :=
  (pushFieldIrred 2).seq
    ((mapScanIrred 1 0 (fun _ => [true])).seq
      ((pushFieldIrred 3).seq
        ((pushFieldIrred 4).seq
          (mapScanIrred 0 3 (fun b => [b])))))

/-- `takePrepBlock` has positive state count. -/
theorem takePrepBlock_len_pos : 0 < takePrepBlock.len := by
  simp [takePrepBlock, pushFieldIrred_len_pos]

private theorem takePrep_bound_aux {src_len acc_len S t1 t2 t3 t4 t5 : Nat}
    (hS : src_len + acc_len + 10 ≤ S)
    (ht1 : t1 ≤ 2 * (src_len + 2 + (acc_len + 2 + 0)) + 2)
    (ht2 : t2 ≤ 2 * (src_len + 2 + 0) + (acc_len + 1) *
      (2 * acc_len + 2 * 0 + 2 * (0 + acc_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht3 : t3 ≤ 2 * (src_len + 2 + (acc_len + 2 + (acc_len + 2 + 0))) + 2)
    (ht4 : t4 ≤ 2 * (src_len + 2 + (acc_len + 2 + (acc_len + 2 + (0 + 2 + 0)))) + 2)
    (ht5 : t5 ≤ 2 * 0 + (src_len + 1) *
      (2 * src_len + 2 * (acc_len + 2 + (acc_len + 2 + (0 + 2 + 0))) +
        2 * (0 + src_len * (1 + 1)) + 3 * (1 + 1) + 16)) :
    t1 + (t2 + (t3 + (t4 + t5))) ≤ 26 * S ^ 2 := by
  have h2 : t2 ≤ 3 * S + S * (8 * S) :=
    Nat.le_trans ht2 (Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  have h5 : t5 ≤ 0 + S * (12 * S) :=
    Nat.le_trans ht5 (Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  rw [mul_left_sq] at h2; rw [mul_left_sq] at h5
  have h134 : t1 + t3 + t4 ≤ 20 * S := by omega
  have h20 : 20 * S ≤ 2 * S ^ 2 := by
    calc 20 * S = S * 20 := Nat.mul_comm 20 S
      _ ≤ S * (2 * S) := Nat.mul_le_mul_left S (by omega)
      _ = 2 * S ^ 2 := mul_left_sq 2 S
  have h3S : 3 * S ≤ S ^ 2 := by
    calc 3 * S = S * 3 := Nat.mul_comm 3 S
      _ ≤ S * S := Nat.mul_le_mul_left S (by omega)
      _ = S ^ 2 := (Nat.pow_two S).symm
  omega

/-- Prepares `[src, acc]` for one `take` step by appending `[1^|acc|, [], src]` in at most `26 * S^2` steps. -/
theorem takePrepBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed takePrepBlock p base exits)
    (src acc : Word) (S : Nat) (hS : src.length + acc.length + 10 ≤ S)
    (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 26 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [src, acc] ++ blanks M)
        t (exits 0, L, none,
          encodeFields [src, acc, List.replicate acc.length true, [], src] ++ blanks M') := by
  unfold takePrepBlock at h
  have j1 := h.seq_left (Or.inl (by decide))
  have j2 := h.seq_right.seq_left (Or.inl (by decide))
  have j3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j5 := h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [src, acc] rfl j1 L M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [src] [] (fun _ => [true]) acc [] rfl rfl j2 L M1
  have hu_acc : [] ++ acc.flatMap (fun _ => [true]) = List.replicate acc.length true := by
    have hfl : ∀ l : Word, l.flatMap (fun _ => [true]) = List.replicate l.length true := by
      intro l; induction l with | nil => rfl | cons _ l ih => simp [ih, List.replicate_succ]
    simp [hfl]
  rw [hu_acc] at e2
  set u_a := List.replicate acc.length true
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec [src, acc, u_a] rfl j3 L M2
  obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec [src, acc, u_a, []] rfl j4 L M3
  obtain ⟨t5, M5, ht5, e5⟩ := mapScanIrred_exec [] [acc, u_a, []] (fun b => [b]) src [] rfl rfl j5 L M4
  have hid : src.flatMap (fun b => [b]) = src := by
    induction src with | nil => rfl | cons b l ih => simp [ih]
  simp only [List.nil_append, hid] at e5
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 1 0 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 3)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 4)] at e3
  rw [exits1_app, entry_of_pos (mapScanIrred_len_pos 0 3 _)] at e4
  simp only [List.cons_append, List.nil_append, List.singleton_append] at e1 e2 e3 e4 e5
  simp only [fieldsCost, u_a, List.length_replicate, List.length_nil,
    List.length_singleton, max_self] at ht1 ht2 ht3 ht4 ht5
  exact ⟨_, M5, takePrep_bound_aux hS ht1 ht2 ht3 ht4 ht5,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))⟩

attribute [irreducible] takePrepBlock

/-- Read `src[|acc|]?` and update `[src, acc, 1^|acc|, [], src]` to `[src, acc']`. -/
def takeFinishBlock : Block 1 :=
  seq3 (acrossFields3_irred 2 irredIndexedRead)
    (wipeFieldsIrred 2 3)
    ((wipeFieldsIrred 2 3).seq (appendConstIrred 1 [false]))
    ((wipeFieldsIrred 2 3).seq (appendConstIrred 1 [true]))

/-- `takeFinishBlock` has positive state count. -/
theorem takeFinishBlock_len_pos : 0 < takeFinishBlock.len := by
  have := acrossFields3_irred_len_pos 2 irredIndexedRead
  simp only [takeFinishBlock, seq3_len]; omega

/-- Completes one `take` step by reading `src[acc.length]?`, wiping the three scratch fields, and appending the bit (if present) to `acc`. -/
theorem takeFinishBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed takeFinishBlock p base exits)
    (src acc : Word) (S : Nat) (hS : src.length + acc.length + 10 ≤ S)
    (L : List Symbol) (M : Nat) :
    let acc' := match src[acc.length]? with | none => acc | some b => acc ++ [b]
    ∃ t M', t ≤ 24 * S ^ 2 ∧
      Executes (step p)
        (base, L, none, encodeFields [src, acc, List.replicate acc.length true, [], src] ++ blanks M)
        t (exits 0, L, none, encodeFields [src, acc'] ++ blanks M') := by
  dsimp only
  unfold takeFinishBlock at h
  obtain ⟨jRd, jW0, jW1, jW2⟩ := seq3_parts h
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  set u_a := List.replicate acc.length true
  obtain ⟨t6, ht6, e6⟩ := acrossFields3_irred_exec [src, acc] jRd
    (L := L) (R := encodeFields [u_a, [], src] ++ blanks M)
    (R' := encodeFields [u_a, [], src] ++ blanks M)
    (Bnd := 8 * (acc.length + 2) ^ 2 + 1)
    (ei := optBoolExit src[acc.length]?)
    (fun hiRd => by
      obtain ⟨tr, htr, hexr⟩ := irredIndexedRead_exec hiRd acc.length src _ (blanks M)
      exact ⟨tr, htr, by simpa [u_a, encodeFields] using hexr⟩)
  have he6_eq : encodeFields [src, acc] ++ (encodeFields [u_a, [], src] ++ blanks M) =
      encodeFields [src, acc, u_a, [], src] ++ blanks M := by
    rw [← List.append_assoc, ← encodeFields_append]; rfl
  rw [he6_eq] at e6
  have ht6_b : t6 ≤ 14 * S ^ 2 := by
    simp only [fieldsCost] at ht6
    have hpow := Nat.pow_le_pow_left (show acc.length + 2 ≤ S by omega) 2
    have hS_sq : S ≤ S ^ 2 := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    have h1S : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S (by omega)
    omega
  have hwipe : ∀ {bW eW}, Installed (wipeFieldsIrred 2 3) p bW eW →
      ∃ tw Mw, tw ≤ 5 * S ^ 2 ∧
        Executes (step p) (bW, L, none,
          encodeFields [src, acc, u_a, [], src] ++ blanks M)
          tw (eW 0, L, none, encodeFields [src, acc] ++ blanks Mw) := by
    intro bW eW hiW
    obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec [src, acc] [u_a, [], src] rfl rfl hiW L M
    have htw_b : tw ≤ 5 * S ^ 2 := by
      simp only [fieldsCost, u_a, List.length_replicate, List.length_nil] at htw
      have htw_16 : tw ≤ 16 * S := by omega
      have h16_5 : 16 * S ≤ 5 * S ^ 2 := by
        calc 16 * S = S * 16 := Nat.mul_comm 16 S
          _ ≤ S * (5 * S) := Nat.mul_le_mul_left S (by omega)
          _ = 5 * S ^ 2 := mul_left_sq 5 S
      omega
    exact ⟨tw, Mw, htw_b, by simpa only [List.cons_append, List.nil_append] using ew⟩
  rcases hopt : src[acc.length]? with _ | false | true
  · simp only [hopt, optBoolExit, exits3_zero] at e6 ⊢
    rw [entry_of_pos (wipeFieldsIrred_len_pos 2 3)] at e6
    obtain ⟨tw, Mw, htw, ew⟩ := hwipe jW0
    exact ⟨t6 + tw, Mw, by omega, execComp e6 ew⟩
  · simp only [hopt, optBoolExit, exits3_one] at e6 ⊢
    rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 2 3) _)] at e6
    obtain ⟨tw, Mw, htw, ew⟩ := hwipe (jW1.seq_left (Or.inl (by decide)))
    rw [exits1_app, entry_of_pos (appendConstIrred_len_pos 1 [false])] at ew
    obtain ⟨ta, Ma, hta, ea⟩ := appendConstIrred_exec [src] acc [false] rfl jW1.seq_right L Mw
    have hta_b : ta ≤ 5 * S ^ 2 := by
      simp only [fieldsCost, List.length_singleton] at hta
      have hS_sq : S ≤ S ^ 2 := by
        calc S = S ^ 1 := (Nat.pow_one S).symm
          _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    simp only [List.cons_append, List.nil_append] at ea
    exact ⟨t6 + (tw + ta), Ma, by omega, execComp e6 (execComp ew ea)⟩
  · simp only [hopt, optBoolExit, exits3_two] at e6 ⊢
    rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 2 3) _)] at e6
    obtain ⟨tw, Mw, htw, ew⟩ := hwipe (jW2.seq_left (Or.inl (by decide)))
    rw [exits1_app, entry_of_pos (appendConstIrred_len_pos 1 [true])] at ew
    obtain ⟨ta, Ma, hta, ea⟩ := appendConstIrred_exec [src] acc [true] rfl jW2.seq_right L Mw
    have hta_b : ta ≤ 5 * S ^ 2 := by
      simp only [fieldsCost, List.length_singleton] at hta
      have hS_sq : S ≤ S ^ 2 := by
        calc S = S ^ 1 := (Nat.pow_one S).symm
          _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    simp only [List.cons_append, List.nil_append] at ea
    exact ⟨t6 + (tw + ta), Ma, by omega, execComp e6 (execComp ew ea)⟩

attribute [irreducible] takeFinishBlock

/-- Replace `[1^m, src, []]` with `[1^m, src, src.take m]` in polynomial steps. -/
def takeStepInner : Block 1 :=
  takePrepBlock.seq takeFinishBlock

/-- `takeStepInner` has positive state count. -/
theorem takeStepInner_len_pos : 0 < takeStepInner.len := by
  simp [takeStepInner, takePrepBlock_len_pos]

/-- Wheel loop that runs `takeStepInner` `m` times on `[1^m, src, []]` to materialize `src.take m` in field `2`. -/
def takeFromAtUnary : Block 1 :=
  runWheel takeStepInner

/-- `takeFromAtUnary` has positive state count. -/
theorem takeFromAtUnary_len_pos : 0 < takeFromAtUnary.len := by
  simp [takeFromAtUnary]

private theorem take_succ_opt (src : Word) (idx : Nat) :
    src.take (idx + 1) =
      match src[(src.take idx).length]? with
      | none => src.take idx
      | some b => src.take idx ++ [b] := by
  by_cases hlt : idx < src.length
  · have hlen : (src.take idx).length = idx := List.length_take_of_le (Nat.le_of_lt hlt)
    rw [hlen, List.getElem?_eq_getElem hlt]
    exact List.take_succ_eq_append_getElem hlt
  · have hge : src.length ≤ idx := Nat.le_of_not_lt hlt
    have htake1 : src.take idx = src := List.take_of_length_le hge
    have htake2 : src.take (idx + 1) = src := List.take_of_length_le (by omega)
    rw [htake1, htake2, List.getElem?_eq_none (le_rfl)]

/-- Transforms `[1^m, src, []]` into `[1^m, src, src.take m]` in at most `80 * (m + |src| + 10)^3` steps. -/
theorem takeFromAtUnary_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed takeFromAtUnary p base exits)
    (m : Nat) (src : Word) (L : List Symbol) (M : Nat) :
    let S := m + src.length + 10
    ∃ t M', t ≤ 80 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [List.replicate m true, src, []] ++ blanks M)
        t (exits 0, L, none, encodeFields [List.replicate m true, src, src.take m] ++ blanks M') := by
  dsimp only
  generalize hS_def : m + src.length + 10 = S
  let Rel (idx : Nat) (R_cur : List Symbol) : Prop :=
    ∃ Mc, R_cur = encodeFields [src, src.take idx] ++ blanks Mc
  obtain ⟨t, R_f, ht, ⟨M', rfl⟩, hex⟩ := runWheel_exec m Rel (50 * S ^ 2)
    (fun idx {bI eI} hlt hiI L' R_in ⟨Mc, hRin⟩ => by
      subst hRin
      have hacc_le : (src.take idx).length ≤ m := by
        have := List.length_take_le idx src; omega
      have hS_step : src.length + (src.take idx).length + 10 ≤ S := by omega
      unfold takeStepInner at hiI
      obtain ⟨t1, M1, ht1, e1⟩ := takePrepBlock_exec
        (hiI.seq_left (Or.inl (by decide))) src (src.take idx) S hS_step L' Mc
      rw [exits1_app, entry_of_pos takeFinishBlock_len_pos] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := takeFinishBlock_exec hiI.seq_right src (src.take idx) S hS_step L' M1
      rw [entry_of_pos takeStepInner_len_pos]
      exact ⟨t1 + t2, _, by omega, ⟨M2, by rw [take_succ_opt src idx]⟩, execComp e1 e2⟩)
    h L (encodeFields [src, []] ++ blanks M) ⟨M, by simp⟩
  have htot : t ≤ 80 * S ^ 3 := by
    have hm1 : m + 1 ≤ S := by omega
    have hS_sq : S ≤ S ^ 2 := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    have h4m : 50 * S ^ 2 + 4 * m + 12 ≤ 54 * S ^ 2 := by omega
    have hmul := Nat.mul_le_mul hm1 h4m
    rw [mul_left_cube] at hmul; omega
  exact ⟨t, M', htot, by simpa [encodeFields] using hex⟩

attribute [irreducible] takeStepInner takeFromAtUnary

/-- Append unary field `1^(c * (|src| + 1) ^ k)` onto `pre = preL ++ (src :: preR)`. -/
def pushPolyUnaryCost (c k : Nat) : Nat :=
  2000 * 2 ^ k * (c + k + 1) ^ 2

/-- Appends a new unary field of length `c * (|src| + 1)^k` after `idx_src + 1 + k_mid_src` existing fields, using nested wheel counters for `k > 0`. -/
def pushPolyUnaryBlock (c k idx_src k_mid_src : Nat) : Block 1 :=
  let k_pre := idx_src + 1 + k_mid_src
  match k with
  | 0 =>
      (pushFieldIrred k_pre).seq (appendConstIrred k_pre (List.replicate c true))
  | d + 1 =>
      (pushFieldIrred k_pre).seq
        ((appendConstIrred k_pre [true]).seq
          ((mapScanIrred idx_src k_mid_src (fun _ => [true])).seq
            ((pushCopiesIrred d k_pre).seq
              ((pushFieldIrred (k_pre + d + 1)).seq
                ((wheelAppendConstIrred (d + 1) k_pre 0 (List.replicate c true)).seq
                  (dropWheelsRight k_pre (d + 1)))))))

/-- `pushPolyUnaryBlock` has positive state count for all parameters. -/
theorem pushPolyUnaryBlock_len_pos (c k idx_src k_mid_src : Nat) :
    0 < (pushPolyUnaryBlock c k idx_src k_mid_src).len := by
  cases k <;> simp [pushPolyUnaryBlock, pushFieldIrred_len_pos]

private theorem pushPolyUnary_succ_bound
    (c d src_len fc_pre fcL fcR t1 t2 t3 t4 t5 t6 t7 : Nat)
    (hfc_eq : fc_pre = fcL + ((src_len + 2) + fcR))
    (ht1 : t1 ≤ 2 * fc_pre + 2)
    (ht2 : t2 ≤ 2 * fc_pre + 2 * 0 + 3 * 1 + 5)
    (ht3 : t3 ≤ 2 * fcL + (src_len + 1) *
      (2 * src_len + 2 * fcR + 2 * (1 + src_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht4 : t4 ≤ d * (4 * fc_pre + 4 * d * ((src_len + 1) + 2) +
      ((src_len + 1) + 3) * (6 * (src_len + 1) + 28)) + 1)
    (ht5 : t5 ≤ 2 * (fc_pre + (d + 1) * ((src_len + 1) + 2)) + 2)
    (ht6 : t6 ≤ 2 * fc_pre + ((src_len + 1) + 1) ^ (d + 1) *
      (2 * 0 + (2 * (0 + (src_len + 1) ^ (d + 1) * c) + 3 * c + 4) +
        (d + 1) * (4 * (src_len + 1) + 12)) + 1)
    (ht7 : t7 ≤ (d + 1) * (2 * fc_pre + 2 * (d + 1) * ((src_len + 1) + 2) +
      ((src_len + 1) + 2) * (8 * (src_len + 1) + 6 * (c * (src_len + 1) ^ (d + 1)) + 24) + 1) + 1) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) ≤
      pushPolyUnaryCost c (d + 1) * (fc_pre + (src_len + 1) + 10) ^ (2 * (d + 1) + 4) := by
  let N := src_len + 1; have hN_def : src_len + 1 = N := rfl
  rw [hN_def] at ht3 ht4 ht5 ht6 ht7
  let S := fc_pre + N + 10; have hS_def : fc_pre + N + 10 = S := rfl
  let K_i := 2 * (d + 1) + 4; have hKi_def : 2 * (d + 1) + 4 = K_i := rfl
  let CK := c + (d + 1) + 1; have hCK_def : c + (d + 1) + 1 = CK := rfl
  have hS10 : 10 ≤ S := by clear * - hS_def; omega
  have hS1 : 1 ≤ S := by clear * - hS10; omega
  have hN_S : N ≤ S := by clear * - hS_def; omega
  have hCK1 : 1 ≤ CK := by clear * - hCK_def; omega
  have h1_CK2 : 1 ≤ CK ^ 2 := Nat.one_le_pow 2 CK hCK1
  have hCK_sq : CK ≤ CK ^ 2 := by
    calc CK = CK ^ 1 := (Nat.pow_one CK).symm
      _ ≤ CK ^ 2 := Nat.pow_le_pow_right hCK1 (by decide)
  have h1_pow2 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow (d + 1) 2 (by decide)
  have hS_pow (m_e : Nat) (hm : m_e ≤ K_i) : S ^ m_e ≤ S ^ K_i :=
    Nat.pow_le_pow_right hS1 hm
  have hS1_Ki : S ≤ S ^ K_i := nat_le_pow_pos hS1 (by clear * - hKi_def; omega)
  have hS2_Ki : S ^ 2 ≤ S ^ K_i := hS_pow 2 (by clear * - hKi_def; omega)
  have hSd1_Ki : N ^ (d + 1) ≤ S ^ (d + 1) := Nat.pow_le_pow_left hN_S (d + 1)
  let Z := CK ^ 2 * S ^ K_i; have hZ_def : CK ^ 2 * S ^ K_i = Z := rfl
  have hS_Z : S ≤ Z := by
    rw [← hZ_def]
    exact (Nat.one_mul S).symm.trans_le (Nat.mul_le_mul h1_CK2 hS1_Ki)
  have h1_Z : 1 ≤ Z := by
    rw [← hZ_def]; exact Nat.mul_le_mul h1_CK2 (Nat.one_le_pow K_i S hS1)
  have ht1_Z : t1 ≤ 4 * Z := by clear * - ht1 hS_def hS_Z h1_Z; omega
  have ht2_Z : t2 ≤ 10 * Z := by clear * - ht2 hS_def hS_Z h1_Z; omega
  have ht3_Z : t3 ≤ 30 * Z := by
    clear * - ht3 hfc_eq hN_def hS_def hS_Z h1_CK2 hS2_Ki hZ_def
    have h3a : t3 ≤ 2 * S + S * (10 * S) :=
      Nat.le_trans ht3 (Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega)))
    rw [mul_left_sq] at h3a
    have hS2_Z : S ^ 2 ≤ Z := by
      rw [← hZ_def]
      exact (Nat.one_mul (S ^ 2)).symm.trans_le (Nat.mul_le_mul h1_CK2 hS2_Ki)
    omega
  have ht4_Z : t4 ≤ 60 * Z := by
    clear * - ht4 hN_def hS_def hCK_def hS1 hCK1 hS2_Ki hZ_def h1_Z
    have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
    have hd_CK : d ≤ CK := by clear * - hCK_def; omega
    have h_in : 4 * fc_pre + 4 * d * (N + 2) + (N + 3) * (6 * N + 28) ≤ 50 * (CK * S ^ 2) := by
      have p1 : 4 * d * (N + 2) ≤ 12 * (CK * S) := by
        calc 4 * d * (N + 2) = d * (4 * N + 8) := by rw [Nat.mul_comm 4 d, Nat.mul_assoc, Nat.mul_add]
          _ ≤ CK * (12 * S) := Nat.mul_le_mul hd_CK (by clear * - hS_def hN_def; omega)
          _ = 12 * (CK * S) := Nat.mul_left_comm CK 12 S
      have p2 : (N + 3) * (6 * N + 28) ≤ 20 * (1 * S ^ 2) := by
        have h12 := Nat.mul_le_mul (show N + 3 ≤ 2 * S by clear * - hS_def hN_def; omega)
          (show 6 * N + 28 ≤ 10 * S by clear * - hS_def hN_def; omega)
        have hr : (2 * S) * (10 * S) = 20 * (1 * S ^ 2) := by
          rw [Nat.mul_assoc, mul_left_sq, ← Nat.mul_assoc, Nat.one_mul]
        clear * - h12 hr; omega
      have p3 : CK * S ≤ CK * S ^ 2 := Nat.mul_le_mul_left CK hS_sq
      have p4 : 1 * S ^ 2 ≤ CK * S ^ 2 := Nat.mul_le_mul_right _ hCK1
      have p5 : 4 * fc_pre ≤ 4 * (CK * S ^ 2) := by
        calc 4 * fc_pre ≤ 4 * (1 * S) := by clear * - hS_def; omega
          _ ≤ 4 * (CK * S ^ 2) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul hCK1 hS_sq)
      clear * - p1 p2 p3 p4 p5; omega
    have hm := Nat.mul_le_mul hd_CK h_in
    rw [Nat.mul_left_comm, ← Nat.mul_assoc CK CK, ← Nat.pow_two] at hm
    have hZ : CK ^ 2 * S ^ 2 ≤ Z := by rw [← hZ_def]; exact Nat.mul_le_mul_left _ hS2_Ki
    have hm' := Nat.le_trans hm (Nat.mul_le_mul_left 50 hZ)
    clear * - ht4 hm' h1_Z; omega
  have ht5_Z : t5 ≤ 20 * Z := by
    clear * - ht5 hN_def hS_def hCK_def hS_Z h1_Z hCK1 hCK_sq hS1_Ki hZ_def
    have hm1 : (d + 1) * (N + 2) ≤ 3 * (CK * S) := by
      calc (d + 1) * (N + 2) ≤ CK * (3 * S) :=
            Nat.mul_le_mul (by clear * - hCK_def; omega) (by clear * - hS_def hN_def; omega)
        _ = 3 * (CK * S) := Nat.mul_left_comm CK 3 S
    have hZ5 : CK * S ≤ Z := by rw [← hZ_def]; exact Nat.mul_le_mul hCK_sq hS1_Ki
    clear * - ht5 hS_def hS_Z h1_Z hm1 hZ5; omega
  have ht6_Z : t6 ≤ 50 * (2 ^ (d + 1) * Z) := by
    clear * - ht6 hN_def hS_def hCK_def hKi_def hS1 hN_S hCK1 h1_pow2 hS_pow hSd1_Ki hS_Z h1_Z hCK_sq hZ_def h1_CK2
    have hN1_pow : (N + 1) ^ (d + 1) ≤ 2 ^ (d + 1) * S ^ (d + 1) := by
      have h2S : N + 1 ≤ 2 * S := by clear * - hS_def hN_def; omega
      calc (N + 1) ^ (d + 1) ≤ (2 * S) ^ (d + 1) := Nat.pow_le_pow_left h2S (d + 1)
        _ = 2 ^ (d + 1) * S ^ (d + 1) := Nat.mul_pow 2 S (d + 1)
    have hin6 : 2 * 0 + (2 * (0 + N ^ (d + 1) * c) + 3 * c + 4) + (d + 1) * (4 * N + 12) ≤
        25 * (CK * S ^ (d + 1)) := by
      have h1 : 2 * (N ^ (d + 1) * c) + 3 * c + 4 ≤ 9 * (CK * S ^ (d + 1)) := by
        have hc1 : c ≤ CK := by clear * - hCK_def; omega
        have h1S : 1 ≤ S ^ (d + 1) := Nat.one_le_pow (d + 1) S hS1
        have p1 : N ^ (d + 1) * c ≤ CK * S ^ (d + 1) := by
          calc N ^ (d + 1) * c = c * N ^ (d + 1) := Nat.mul_comm _ _
            _ ≤ CK * S ^ (d + 1) := Nat.mul_le_mul hc1 hSd1_Ki
        have p2 : c ≤ CK * S ^ (d + 1) := by
          calc c = c * 1 := (Nat.mul_one c).symm
            _ ≤ CK * S ^ (d + 1) := Nat.mul_le_mul hc1 h1S
        have p3 : 1 ≤ CK * S ^ (d + 1) := Nat.mul_le_mul hCK1 h1S
        clear * - p1 p2 p3; omega
      have h2 : (d + 1) * (4 * N + 12) ≤ 16 * (CK * S ^ (d + 1)) := by
        have hS_d1 : S ≤ S ^ (d + 1) := nat_le_pow_pos hS1 (Nat.succ_pos d)
        calc (d + 1) * (4 * N + 12) ≤ CK * (16 * S) :=
              Nat.mul_le_mul (by clear * - hCK_def; omega) (by clear * - hS_def hN_def; omega)
          _ ≤ CK * (16 * S ^ (d + 1)) := Nat.mul_le_mul_left CK (Nat.mul_le_mul_left 16 hS_d1)
          _ = 16 * (CK * S ^ (d + 1)) := Nat.mul_left_comm CK 16 (S ^ (d + 1))
      clear * - h1 h2; omega
    have hm6 := Nat.mul_le_mul hN1_pow hin6
    have hr6 : (2 ^ (d + 1) * S ^ (d + 1)) * (25 * (CK * S ^ (d + 1))) =
        25 * (2 ^ (d + 1) * (CK * S ^ (2 * (d + 1)))) := by
      rw [show 2 * (d + 1) = (d + 1) + (d + 1) by clear * -; omega, Nat.pow_add S (d + 1) (d + 1),
        Nat.mul_left_comm _ 25, Nat.mul_assoc (2 ^ (d + 1)), Nat.mul_left_comm (S ^ (d + 1)) CK]
    rw [hr6] at hm6
    have hsubZ : CK * S ^ (2 * (d + 1)) ≤ Z := by
      rw [← hZ_def]; exact Nat.mul_le_mul hCK_sq (hS_pow (2 * (d + 1)) (by clear * - hKi_def; omega))
    have hm6' := Nat.le_trans hm6 (Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left _ hsubZ))
    have hpre6 : 2 * fc_pre + 2 ≤ 4 * (2 ^ (d + 1) * Z) := by
      have hSZ : S ≤ 2 ^ (d + 1) * Z :=
        (Nat.one_mul S).symm.trans_le (Nat.mul_le_mul h1_pow2 hS_Z)
      have h1Z : 1 ≤ 2 ^ (d + 1) * Z := Nat.mul_le_mul h1_pow2 h1_Z
      clear * - hS_def hSZ h1Z; omega
    clear * - ht6 hm6' hpre6; omega
  have ht7_Z : t7 ≤ 200 * Z := by
    clear * - ht7 hN_def hS_def hCK_def hKi_def hS1 hCK1 hSd1_Ki hS_pow hCK_sq hZ_def h1_Z
    have hS_d1 : S ≤ S ^ (d + 1) := nat_le_pow_pos hS1 (Nat.succ_pos d)
    have hS_d2 : S ≤ S ^ (d + 2) := nat_le_pow_pos hS1 (Nat.succ_pos (d + 1))
    have hd_cap : 2 * fc_pre + 2 * (d + 1) * (N + 2) +
        (N + 2) * (8 * N + 6 * (c * N ^ (d + 1)) + 24) + 1 ≤ 150 * (CK * S ^ (d + 2)) := by
      have p1 : 2 * fc_pre + 2 * (d + 1) * (N + 2) + 1 ≤ 30 * (CK * S ^ (d + 2)) := by
        have q1 : 2 * (d + 1) * (N + 2) ≤ 6 * (CK * S) := by
          calc 2 * (d + 1) * (N + 2) = (d + 1) * (2 * N + 4) := by rw [Nat.mul_comm 2 (d + 1), Nat.mul_assoc, Nat.mul_add]
            _ ≤ CK * (6 * S) := Nat.mul_le_mul (by clear * - hCK_def; omega) (by clear * - hS_def hN_def; omega)
            _ = 6 * (CK * S) := Nat.mul_left_comm CK 6 S
        have q2 : 2 * fc_pre + 1 ≤ 4 * (CK * S) := by
          calc 2 * fc_pre + 1 ≤ 4 * (1 * S) := by clear * - hS_def; omega
            _ ≤ 4 * (CK * S) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right S hCK1)
        calc 2 * fc_pre + 2 * (d + 1) * (N + 2) + 1 ≤ 30 * (CK * S) := by clear * - q1 q2; omega
          _ ≤ 30 * (CK * S ^ (d + 2)) := Nat.mul_le_mul_left 30 (Nat.mul_le_mul_left CK hS_d2)
      have p2 : (N + 2) * (8 * N + 6 * (c * N ^ (d + 1)) + 24) ≤ 120 * (CK * S ^ (d + 2)) := by
        have hb_in : 8 * N + 6 * (c * N ^ (d + 1)) + 24 ≤ 40 * (CK * S ^ (d + 1)) := by
          have hcb : c * N ^ (d + 1) ≤ CK * S ^ (d + 1) :=
            Nat.mul_le_mul (by clear * - hCK_def; omega) hSd1_Ki
          have h8N : 8 * N + 24 ≤ 32 * (CK * S ^ (d + 1)) := by
            calc 8 * N + 24 ≤ 32 * (1 * S) := by clear * - hS_def hN_def; omega
              _ ≤ 32 * (CK * S ^ (d + 1)) := Nat.mul_le_mul_left 32 (Nat.mul_le_mul hCK1 hS_d1)
          clear * - hcb h8N; omega
        calc (N + 2) * (8 * N + 6 * (c * N ^ (d + 1)) + 24)
            ≤ (3 * S) * (40 * (CK * S ^ (d + 1))) :=
              Nat.mul_le_mul (by clear * - hS_def hN_def; omega) hb_in
          _ = 120 * (CK * S ^ (d + 2)) := by
              rw [show d + 2 = (d + 1) + 1 by clear * -; omega, Nat.pow_succ S (d + 1), Nat.mul_assoc 3,
                Nat.mul_left_comm S 40, Nat.mul_left_comm S CK, ← Nat.mul_assoc 3 40, Nat.mul_comm S]
      clear * - p1 p2; omega
    have hm7 := Nat.mul_le_mul (show d + 1 ≤ CK by clear * - hCK_def; omega) hd_cap
    rw [Nat.mul_left_comm CK 150, ← Nat.mul_assoc CK CK, ← Nat.pow_two] at hm7
    have hZ7 : CK ^ 2 * S ^ (d + 2) ≤ Z := by
      rw [← hZ_def]; exact Nat.mul_le_mul_left _ (hS_pow (d + 2) (by clear * - hKi_def; omega))
    have hm7' := Nat.le_trans hm7 (Nat.mul_le_mul_left 150 hZ7)
    clear * - ht7 hm7' h1_Z; omega
  have hZ_2Z : Z ≤ 2 ^ (d + 1) * Z := by
    calc Z = 1 * Z := (Nat.one_mul Z).symm
      _ ≤ 2 ^ (d + 1) * Z := Nat.mul_le_mul_right Z h1_pow2
  have hsum : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) ≤ 2000 * (2 ^ (d + 1) * Z) := by
    clear * - ht1_Z ht2_Z ht3_Z ht4_Z ht5_Z ht6_Z ht7_Z hZ_2Z
    omega
  calc t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7)))))
      ≤ 2000 * (2 ^ (d + 1) * Z) := hsum
    _ = pushPolyUnaryCost c (d + 1) * S ^ K_i := by
        rw [← hZ_def, ← hCK_def]; dsimp only [pushPolyUnaryCost]; rw [← Nat.mul_assoc 2000, ← Nat.mul_assoc]

/-- Execution and polynomial step bound for `pushPolyUnaryBlock`: leaves `pre` unchanged and appends `1^(c * (|src| + 1)^k)` in at most `pushPolyUnaryCost c k * S^(2 * k + 4)` steps. -/
theorem pushPolyUnaryBlock_exec {p : Program} (c k : Nat)
    (preL preR : List Word) (src : Word) {idx_src k_mid_src : Nat}
    (hL : preL.length = idx_src) (hR : preR.length = k_mid_src)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushPolyUnaryBlock c k idx_src k_mid_src) p base exits) (M : Nat) :
    let pre := preL ++ (src :: preR)
    let N := src.length + 1
    let S := fieldsCost pre + N + 10
    ∃ tf M', tf ≤ pushPolyUnaryCost c k * S ^ (2 * k + 4) ∧
      Executes (step p) (base, [], none, encodeFields pre ++ blanks M)
        tf (exits 0, [], none,
          encodeFields (pre ++ [List.replicate (c * N ^ k) true]) ++ blanks M') := by
  subst hL; subst hR
  dsimp only
  set pre := preL ++ (src :: preR)
  set k_pre := preL.length + 1 + preR.length
  have hk_pre : pre.length = k_pre := by simp [pre, k_pre]; omega
  set N := src.length + 1
  cases k with
  | zero =>
      simp only [Nat.pow_zero, Nat.mul_one, Nat.mul_zero, Nat.zero_add]
      unfold pushPolyUnaryBlock at h
      dsimp only at h
      have i1 := h.seq_left (Or.inl (by decide))
      have i2 := h.seq_right
      obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec pre hk_pre i1 [] M
      rw [exits1_app, entry_of_pos (appendConstIrred_len_pos k_pre _)] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec pre [] (List.replicate c true) hk_pre i2 [] M1
      simp only [List.nil_append, List.length_nil, List.length_replicate] at e2 ht2
      have htot : t1 + t2 ≤ pushPolyUnaryCost c 0 * (fieldsCost pre + N + 10) ^ 4 := by
        generalize hS_def : fieldsCost pre + N + 10 = S
        dsimp only [pushPolyUnaryCost]
        simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero]
        have hS1 : 1 ≤ S := by omega
        have hfc : fieldsCost pre ≤ S := by omega
        have hS4 : S ≤ S ^ 4 := by
          calc S = S ^ 1 := (Nat.pow_one S).symm
            _ ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
        have h1S4 : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS1
        have hc_sq : c ≤ (c + 1) ^ 2 := by
          have hr : (c + 1) ^ 2 = c * c + 2 * c + 1 := by
            rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          omega
        have h1_c : 1 ≤ (c + 1) ^ 2 := Nat.one_le_pow 2 (c + 1) (by omega)
        have hm1 := Nat.mul_le_mul hc_sq h1S4
        have hm2 := Nat.mul_le_mul h1_c hS4
        rw [Nat.mul_assoc]
        omega
      exact ⟨t1 + t2, M2, htot, execComp e1 e2⟩
  | succ d =>
      unfold pushPolyUnaryBlock at h
      dsimp only at h
      have i1 := h.seq_left (Or.inl (by decide))
      have i2 := h.seq_right.seq_left (Or.inl (by decide))
      have i3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
      have i4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
      have i5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
      have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
      have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
      obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec pre hk_pre i1 [] M
      rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos k_pre [true])] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec pre [] [true] hk_pre i2 [] M1
      simp only [List.nil_append] at e2
      rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e2
      obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec preL preR (fun _ => [true]) src [true] rfl rfl i3 [] M2
      have huN : [true] ++ src.flatMap (fun _ => [true]) = List.replicate N true := by
        have hfl : ∀ l : Word, l.flatMap (fun _ => [true]) = List.replicate l.length true := by
          intro l; induction l with | nil => rfl | cons _ l ih => simp [ih, List.replicate_succ]
        rw [hfl]; dsimp only [N]
        rw [show src.length + 1 = 1 + src.length by omega, List.replicate_add]; rfl
      have hsp3a : preL ++ (src :: (preR ++ [[true]])) = pre ++ [[true]] := by
        simp [pre, List.append_assoc]
      have hsp3b : preL ++ (src :: (preR ++ [[true] ++ src.flatMap (fun _ => [true])])) =
          pre ++ [List.replicate N true] := by
        rw [huN]; simp [pre, List.append_assoc]
      rw [hsp3a, hsp3b, exits1_app, entry_seq, entry_of_pos (pushCopiesIrred_len_pos d k_pre)] at e3
      set u_N := List.replicate N true
      obtain ⟨t4, M4, ht4, e4⟩ := pushCopiesIrred_exec d pre u_N hk_pre i4 [] M3
      rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos (k_pre + d + 1))] at e4
      obtain ⟨t5, M5, ht5, e5⟩ := pushFieldIrred_exec (pre ++ List.replicate (d + 1) u_N)
        (by simp [hk_pre]; omega) i5 [] M4
      rw [exits1_app, entry_seq, entry_of_pos (wheelAppendConstIrred_len_pos (d + 1) k_pre 0 _)] at e5
      obtain ⟨t6, M6, ht6, e6⟩ :=
        wheelAppendConstIrred_exec (d + 1) N pre [] [] (List.replicate c true) hk_pre rfl i6 [] M5
      have hfl_c : [] ++ (List.replicate (N ^ (d + 1)) (List.replicate c true)).flatten =
          List.replicate (c * N ^ (d + 1)) true := by
        simp only [List.nil_append, replicate_flatten_replicate, Nat.mul_comm]
      rw [hfl_c, exits1_app, entry_of_pos (dropWheelsRight_len_pos k_pre (d + 1))] at e6
      simp only [List.append_nil] at e5 e6
      set w_lim := List.replicate (c * N ^ (d + 1)) true
      obtain ⟨t7, M7, ht7, e7⟩ := dropWheelsRight_exec pre u_N w_lim hk_pre (d + 1) i7 M6
      have he_all := execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 e7)))))
      have hfc_eq : fieldsCost pre = fieldsCost preL + ((src.length + 2) + fieldsCost preR) := by
        dsimp only [pre]; clear * -
        induction preL with
        | nil => simp [fieldsCost]
        | cons a as ih => simp [fieldsCost, ih]; omega
      have hfc_rep : fieldsCost (pre ++ List.replicate (d + 1) u_N) =
          fieldsCost pre + (d + 1) * (N + 2) := by
        rw [fc_app, fc_replicate]; simp only [u_N, List.length_replicate]
      simp only [List.length_nil, List.length_singleton, max_self, u_N, w_lim,
        List.length_replicate, fieldsCost, hfc_rep] at ht2 ht3 ht4 ht5 ht6 ht7
      exact ⟨_, M7, pushPolyUnary_succ_bound c d src.length (fieldsCost pre)
        (fieldsCost preL) (fieldsCost preR) t1 t2 t3 t4 t5 t6 t7 hfc_eq
        ht1 ht2 ht3 ht4 ht5 ht6 ht7, he_all⟩

attribute [irreducible] pushPolyUnaryBlock

/-! ## Section 2: Cook–Reckhow Equivalence, `unSatWord` vs `coSatWord`, and Complement Closure -/

private theorem parseUnary_eq_none_replicate {w : Word} (h : parseUnary w = none) :
    w = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
      cases b with
      | false => simp [parseUnary] at h
      | true =>
          rcases hp : parseUnary ws with _ | ⟨m, r⟩
          · simpa [List.replicate_succ] using congrArg (List.cons true) (ih hp)
          · simp [parseUnary, hp] at h

private theorem foldl_tailAfterZeroStep_all_true (k : Nat) (acc : Word) :
    (List.replicate k true).foldl (streamFoldStep tailAfterZeroStep) (0, acc) = (0, acc) := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, streamFoldStep, tailAfterZeroStep] using ih acc

/-- General execution specification for `tailAfterZeroBlock` on an arbitrary word `w`, branching via `parseUnary w` to exit `0` (`none`) or exit `1` (`some (_, q)`) with `q` appended. -/
theorem tailAfterZeroBlock_any_exec {p : Program} (mid : List Word) {k_mid : Nat}
    (hmid : mid.length = k_mid) {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (tailAfterZeroBlock k_mid) p base exits)
    (w : Word) (L : List Symbol) (M : Nat) :
    let S := w.length + fieldsCost mid + 10
    match parseUnary w with
    | none =>
        ∃ t M', t ≤ 40 * S ^ 2 ∧
          Executes (step p) (base, L, none, encodeFields (w :: mid) ++ blanks M)
            t (exits 0, L, none, encodeFields (w :: (mid ++ [[]])) ++ blanks M')
    | some (n, q) =>
        w = List.replicate n true ++ false :: q ∧
        ∃ t M', t ≤ 40 * S ^ 2 ∧
          Executes (step p) (base, L, none, encodeFields (w :: mid) ++ blanks M)
            t (exits 1, L, none, encodeFields (w :: (mid ++ [q])) ++ blanks M') := by
  subst hmid
  dsimp only
  generalize hS_def : w.length + fieldsCost mid + 10 = S
  unfold tailAfterZeroBlock at h
  have i1 := h.seq_left (Or.inl (by decide))
  have i2 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec (w :: mid) (by simp) i1 L M
  rw [exits1_app, entry_of_pos (by simp [streamTransduceWord])] at e1
  have hmB : ∀ (s : Fin 2) (b : Bool), (tailAfterZeroStep s b).2.length ≤ 1 := by
    intro s b; unfold tailAfterZeroStep; split <;> try cases b <;> simp
  obtain ⟨t2, M2, ht2, e2⟩ :=
    streamTransduceWord_exec (by decide) tailAfterZeroStep mid hmB i2 w [] L M1
  have hex0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have htot : t1 + t2 ≤ 40 * S ^ 2 := by
    simp only [fieldsCost, List.length_nil] at ht1 ht2
    have h2 : t2 ≤ S * (10 * S) :=
      Nat.le_trans ht2 (Nat.mul_le_mul (by omega) (by omega))
    rw [mul_left_sq] at h2
    have hS_sq : S ≤ S ^ 2 := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  rcases hp : parseUnary w with _ | ⟨n, q⟩
  · have hw_rep := parseUnary_eq_none_replicate hp
    have hfl : w.foldl (streamFoldStep tailAfterZeroStep) (0, []) = (0, []) := by
      conv_lhs => rw [hw_rep]
      exact foldl_tailAfterZeroStep_all_true w.length []
    rw [hex0, hfl] at e2
    exact ⟨t1 + t2, M2, htot,
      by simpa only [List.cons_append, List.nil_append] using execComp e1 e2⟩
  · have hw_eq : w = List.replicate n true ++ false :: q := by
      simpa [unary] using parseUnary_sound hp
    have hfl : w.foldl (streamFoldStep tailAfterZeroStep) (0, []) = (1, q) := by
      rw [hw_eq]; simpa using foldl_tailAfterZeroStep_unary n q []
    rw [hex0, hfl] at e2
    exact ⟨hw_eq, t1 + t2, M2, htot,
      by simpa only [List.cons_append, List.nil_append] using execComp e1 e2⟩

/-- Check `n ≤ q.length` on `[z, 1^n, q]`, leaving `[z, 1^n, q]` intact. -/
def unpackPairCheckLen : Block 2 :=
  (pushFieldIrred 3).seq
    ((mapScanIrred 2 0 (fun _ => [true])).seq
      ((pushFieldIrred 4).seq
        ((mapScanIrred 1 2 (fun _ => [true])).seq
          (seq3 (acrossFields3_irred 3 unaryCompareBlock)
            ((wipeFieldsIrred 3 2).seq (passJump 0))
            ((wipeFieldsIrred 3 2).seq (passJump 1))
            ((wipeFieldsIrred 3 2).seq (passJump 1))))))

/-- `unpackPairCheckLen` has positive state count. -/
theorem unpackPairCheckLen_len_pos : 0 < unpackPairCheckLen.len := by
  simp [unpackPairCheckLen, pushFieldIrred_len_pos]

/-- Checks `n ≤ q.length` on `[z, 1^n, q]` without altering the three fields, taking exit `1` iff `n ≤ q.length`. -/
theorem unpackPairCheckLen_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed unpackPairCheckLen p base exits)
    (z q : Word) (n : Nat) (hn_z : n ≤ z.length) (hq_z : q.length ≤ z.length) (M : Nat) :
    let S := z.length + 10
    ∃ t M', t ≤ 80 * S ^ 2 ∧
      Executes (step p)
        (base, [], none, encodeFields [z, List.replicate n true, q] ++ blanks M)
        t (exits (if n ≤ q.length then 1 else 0), [], none,
          encodeFields [z, List.replicate n true, q] ++ blanks M') := by
  dsimp only
  generalize hS_def : z.length + 10 = S
  unfold unpackPairCheckLen at h
  have j1 := h.seq_left (Or.inl (by decide))
  have j2 := h.seq_right.seq_left (Or.inl (by decide))
  have j3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨jCmp, jW0, jW1, jW2⟩ := seq3_parts
    h.seq_right.seq_right.seq_right.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  set u_n := List.replicate n true
  set u_q := List.replicate q.length true
  have hfl_true : ∀ l : Word, l.flatMap (fun _ => [true]) = List.replicate l.length true := by
    intro l; induction l with | nil => rfl | cons _ l ih => simp [ih, List.replicate_succ]
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [z, u_n, q] rfl j1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [z, u_n] [] (fun _ => [true]) q [] rfl rfl j2 [] M1
  simp only [List.nil_append, hfl_true] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec [z, u_n, q, u_q] rfl j3 [] M2
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec [z] [q, u_q] (fun _ => [true]) u_n [] rfl rfl j4 [] M3
  have hu_n_fl : u_n.flatMap (fun _ => [true]) = u_n := by simp [u_n, hfl_true]
  simp only [List.nil_append, hu_n_fl] at e4
  have hp_s3 : 0 < (seq3 (acrossFields3_irred 3 unaryCompareBlock)
      ((wipeFieldsIrred 3 2).seq (passJump (0 : Fin 2)))
      ((wipeFieldsIrred 3 2).seq (passJump (1 : Fin 2)))
      ((wipeFieldsIrred 3 2).seq (passJump (1 : Fin 2)))).len := by
    have := acrossFields3_irred_len_pos 3 unaryCompareBlock
    simp only [seq3_len]; omega
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 2 0 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 4)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 1 2 _)] at e3
  rw [exits1_app, entry_of_pos hp_s3] at e4
  simp only [List.cons_append, List.nil_append, List.singleton_append] at e1 e2 e3 e4
  obtain ⟨t5, ht5, e5⟩ := acrossFields3_irred_exec [z, u_n, q] jCmp
    (L := []) (R := encodeFields [u_q, u_n] ++ blanks M4)
    (R' := encodeFields [u_q, u_n] ++ blanks M4)
    (Bnd := 4 * (q.length + n + 2) ^ 2 + 1)
    (ei := cmpExit q.length n)
    (fun hiC => by
      obtain ⟨tc, htc, hexc⟩ := unaryCompareBlock_exec hiC q.length n _ (blanks M4)
      exact ⟨tc, htc, hexc⟩)
  have he5_eq : encodeFields [z, u_n, q] ++ (encodeFields [u_q, u_n] ++ blanks M4) =
      encodeFields [z, u_n, q, u_q, u_n] ++ blanks M4 := by
    rw [← List.append_assoc, ← encodeFields_append]; rfl
  rw [he5_eq] at e5
  have he15 := execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))
  have ht15 : t1 + (t2 + (t3 + (t4 + t5))) ≤ 72 * S ^ 2 := by
    simp only [fieldsCost, u_n, u_q, List.length_replicate, List.length_nil,
      List.length_singleton, max_self] at ht1 ht2 ht3 ht4 ht5
    have hS_sq : S ≤ S ^ 2 := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    have h1S : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S (by omega)
    have h2 : t2 ≤ 5 * S + S * (8 * S) :=
      Nat.le_trans ht2 (Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega)))
    have h4 : t4 ≤ 3 * S + S * (10 * S) :=
      Nat.le_trans ht4 (Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega)))
    have h5 : t5 ≤ 7 * S + 4 * (2 * S) ^ 2 + 2 := by
      have hp := Nat.pow_le_pow_left (show q.length + n + 2 ≤ 2 * S by omega) 2
      omega
    have hr5 : 4 * (2 * S) ^ 2 = 16 * S ^ 2 := mul_pow_const 4 2 S 2
    rw [mul_left_sq] at h2; rw [mul_left_sq] at h4; rw [hr5] at h5
    have h13 : t1 + t3 ≤ 16 * S := by omega
    have h31 : 31 * S ≤ 4 * S ^ 2 := by
      calc 31 * S = S * 31 := Nat.mul_comm 31 S
        _ ≤ S * (4 * S) := Nat.mul_le_mul_left S (by omega)
        _ = 4 * S ^ 2 := mul_left_sq 4 S
    omega
  have hwipe_jmp : ∀ (dst : Fin 2) {bW eW},
      Installed ((wipeFieldsIrred 3 2).seq (passJump dst)) p bW eW →
      ∃ tw Mw, tw ≤ 5 * S ^ 2 ∧
        Executes (step p) (bW, [], none, encodeFields [z, u_n, q, u_q, u_n] ++ blanks M4)
          tw (eW dst, [], none, encodeFields [z, u_n, q] ++ blanks Mw) := by
    intro dst bW eW hiW
    obtain ⟨tw, Mw, htw, ew⟩ :=
      wipeFieldsIrred_exec [z, u_n, q] [u_q, u_n] rfl rfl (hiW.seq_left (Or.inl (by decide))) [] M4
    rw [exits1_app, entry_of_pos (passJump_len_pos dst)] at ew
    have ep := passJump_exec hiW.seq_right ([], none, encodeFields [z, u_n, q] ++ blanks Mw)
    have htw_b : tw + 1 ≤ 5 * S ^ 2 := by
      simp only [fieldsCost, u_n, u_q, List.length_replicate] at htw
      have h18 : tw + 1 ≤ 18 * S := by omega
      have h18_5 : 18 * S ≤ 5 * S ^ 2 := by
        calc 18 * S = S * 18 := Nat.mul_comm 18 S
          _ ≤ S * (5 * S) := Nat.mul_le_mul_left S (by omega)
          _ = 5 * S ^ 2 := mul_left_sq 5 S
      omega
    exact ⟨tw + 1, Mw, htw_b, execComp (by simpa only [List.cons_append, List.nil_append] using ew) ep⟩
  unfold cmpExit at he15
  by_cases hlt : q.length < n
  · have hle : ¬ n ≤ q.length := by omega
    simp only [hlt, hle, ↓reduceIte, exits3_zero] at he15 ⊢
    rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 3 2) _)] at he15
    obtain ⟨tw, Mw, htw, ew⟩ := hwipe_jmp 0 jW0
    exact ⟨_, Mw, by omega, execComp he15 ew⟩
  · have hle : n ≤ q.length := by omega
    by_cases heq : q.length = n
    · simp only [hlt, heq, Nat.lt_irrefl, le_rfl, ↓reduceIte, exits3_one] at he15 ⊢
      rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 3 2) _)] at he15
      obtain ⟨tw, Mw, htw, ew⟩ := hwipe_jmp 1 jW1
      exact ⟨(t1 + (t2 + (t3 + (t4 + t5)))) + tw, Mw, by omega, execComp he15 ew⟩
    · simp only [hlt, heq, hle, ↓reduceIte, exits3_two] at he15 ⊢
      rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 3 2) _)] at he15
      obtain ⟨tw, Mw, htw, ew⟩ := hwipe_jmp 1 jW2
      exact ⟨_, Mw, by omega, execComp he15 ew⟩

attribute [irreducible] unpackPairCheckLen

/-- Unpack `z` via `unpackPairProof`: exits `0` when `unpackPairProof z = none`, and exits `1` with
`encodeFields [z, 1^(|x|), x ++ pf, x] ++ blanks M'` when `unpackPairProof z = some (x, pf)`. -/
def unpackPairBlock : Block 2 :=
  headerBlock.seq2
    (passJump 0)
    ((tailAfterZeroBlock 1).seq2
      (passJump 0)
      (unpackPairCheckLen.seq2
        (passJump 0)
        ((pushFieldIrred 3).seq
          ((acrossFields1_irred 1 takeFromAtUnary).seq (passJump 1)))))

/-- `unpackPairBlock` has positive state count. -/
theorem unpackPairBlock_len_pos : 0 < unpackPairBlock.len := by
  simp [unpackPairBlock, headerBlock_len_pos]

/-- Unpacks `[z]` into `[z, 1^|x|, x ++ pf, x]` via exit `1` when `unpackPairProof z = some (x, pf)`, or routes to exit `0` when `unpackPairProof z = none`, in `O((|z| + 10)^3)` steps. -/
theorem unpackPairBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed unpackPairBlock p base exits) (z : Word) (M : Nat) :
    let S := z.length + 10
    match unpackPairProof z with
    | none =>
        ∃ t RF, t ≤ 950 * S ^ 3 ∧
          Executes (step p) (base, [], none, encodeFields [z] ++ blanks M)
            t (exits 0, [], none, RF)
    | some (x, pf) =>
        z = pairProof x pf ∧
        ∃ t M', t ≤ 950 * S ^ 3 ∧
          Executes (step p) (base, [], none, encodeFields [z] ++ blanks M)
            t (exits 1, [], none,
              encodeFields [z, List.replicate x.length true, x ++ pf, x] ++ blanks M') := by
  dsimp only
  generalize hS_def : z.length + 10 = S
  have hS10 : 10 ≤ S := by omega
  have hS_sq : S ≤ S ^ 2 := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
  have hS_cu : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1S3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
  unfold unpackPairBlock at h
  obtain ⟨iHdr, iP0a, iRest1⟩ := h.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
  obtain ⟨iTail, iP0b, iRest2⟩ := iRest1.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
  obtain ⟨iChk, iP0c, iSlice⟩ := iRest2.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
  have hhdr := headerBlock_exec iHdr z M
  rcases hp : parseUnary z with _ | ⟨n, q⟩
  · simp only [hp] at hhdr
    obtain ⟨_, t1, M1, ht1, e1⟩ := hhdr
    have hunp : unpackPairProof z = none := by simp [unpackPairProof, hp]
    rw [hunp]; dsimp only
    rw [exits2_zero, entry_of_pos (passJump_len_pos 0)] at e1
    have ht1' : t1 + 1 ≤ 950 * S ^ 3 := by
      have hp2 := Nat.pow_le_pow_left (show z.length + 1 ≤ S by omega) 2
      omega
    exact ⟨t1 + 1, _, ht1', execComp e1 (passJump_exec iP0a _)⟩
  · simp only [hp] at hhdr
    obtain ⟨hz_eq, t1, M1, ht1, e1⟩ := hhdr
    have hn_z : n ≤ z.length := by rw [hz_eq]; simp
    have hq_z : q.length ≤ z.length := by rw [hz_eq]; simp; omega
    have ht1_b : t1 ≤ 40 * S ^ 2 := by
      have hp2 := Nat.pow_le_pow_left (show z.length + 1 ≤ S by omega) 2
      omega
    rw [exits2_one, entry_of_pos (by simp [tailAfterZeroBlock_len_pos])] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := tailAfterZeroBlock_exec [List.replicate n true] rfl iTail n q M1
    rw [← hz_eq] at e2 ht2
    simp only [List.singleton_append] at e2
    have ht2_b : t2 ≤ 160 * S ^ 2 := by
      simp only [fieldsCost, List.length_replicate] at ht2
      have hp2 := Nat.pow_le_pow_left (show z.length + (n + 2 + 0) + 10 ≤ 2 * S by omega) 2
      have hr : 40 * (2 * S) ^ 2 = 160 * S ^ 2 := mul_pow_const 40 2 S 2
      omega
    rw [exits2_one, entry_of_pos (by simp [unpackPairCheckLen_len_pos])] at e2
    obtain ⟨t3, M3, ht3, e3⟩ := unpackPairCheckLen_exec iChk z q n hn_z hq_z M2
    rw [hS_def] at ht3
    by_cases hle : n ≤ q.length
    · have hunp : unpackPairProof z = some (q.take n, q.drop n) := by
        simp [unpackPairProof, hp, hle]
      rw [hunp]; dsimp only
      set x := q.take n
      set pf := q.drop n
      have hq_split : x ++ pf = q := List.take_append_drop n q
      have hx_len : x.length = n := List.length_take_of_le hle
      have hz_pair : z = pairProof x pf := by
        rw [hz_eq, ← hq_split]; simp [pairProof, unary, hx_len]
      simp only [hle, ↓reduceIte, exits2_one] at e3
      rw [entry_of_pos (Nat.add_pos_left (pushFieldIrred_len_pos 3) _)] at e3
      have jS1 := iSlice.seq_left (Or.inl Nat.zero_lt_two)
      have jS2 := iSlice.seq_right.seq_left (Or.inl Nat.zero_lt_two)
      have jS3 := iSlice.seq_right.seq_right
      obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec [z, List.replicate n true, q] rfl jS1 [] M3
      rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 1 takeFromAtUnary)] at e4
      simp only [List.cons_append, List.nil_append] at e4
      obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields1_irred_exec [z] jS2
        (L := []) (R := encodeFields [List.replicate n true, q, []] ++ blanks M4)
        (P := fun R5 => ∃ M5, R5 = encodeFields [List.replicate n true, q, x] ++ blanks M5)
        (Bnd := 80 * (n + q.length + 10) ^ 3)
        (fun hiTk => by
          rw [entry_of_pos takeFromAtUnary_len_pos]
          obtain ⟨ttk, M5, httk, hextk⟩ := takeFromAtUnary_exec hiTk n q _ M4
          exact ⟨ttk, _, httk, ⟨M5, rfl⟩, hextk⟩)
      have he5_in : encodeFields [z] ++ (encodeFields [List.replicate n true, q, []] ++ blanks M4) =
          encodeFields [z, List.replicate n true, q, []] ++ blanks M4 := ef_app _ _ _
      have he5_out : encodeFields [z] ++ (encodeFields [List.replicate n true, q, x] ++ blanks M5) =
          encodeFields [z, List.replicate n true, q, x] ++ blanks M5 := ef_app _ _ _
      rw [he5_in, he5_out, exits1_app, entry_of_pos (passJump_len_pos 1)] at e5
      have e6 := passJump_exec jS3 ([], none, encodeFields [z, List.replicate n true, q, x] ++ blanks M5)
      have ht4_b : t4 ≤ 10 * S ^ 2 := by
        simp only [fieldsCost, List.length_replicate] at ht4
        have : t4 ≤ 8 * S := by omega
        omega
      have ht5_b : t5 ≤ 650 * S ^ 3 := by
        simp only [fieldsCost] at ht5
        have hp3 := Nat.pow_le_pow_left (show n + q.length + 10 ≤ 2 * S by omega) 3
        have hr : 80 * (2 * S) ^ 3 = 640 * S ^ 3 := mul_pow_const 80 2 S 3
        have h3S : 3 * S ≤ 5 * S ^ 3 := by
          calc 3 * S ≤ 3 * S ^ 2 := Nat.mul_le_mul_left 3 hS_sq
            _ ≤ 5 * S ^ 3 := by omega
        omega
      refine ⟨hz_pair, t1 + (t2 + (t3 + (t4 + (t5 + 1)))), M5, by omega, ?_⟩
      rw [hx_len, hq_split]
      exact execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))
    · have hunp : unpackPairProof z = none := by simp [unpackPairProof, hp, hle]
      rw [hunp]; dsimp only
      simp only [hle, ↓reduceIte, exits2_zero] at e3
      rw [entry_of_pos (passJump_len_pos 0)] at e3
      exact ⟨_, _, by omega, execComp e1 (execComp e2 (execComp e3 (passJump_exec iP0c _)))⟩

attribute [irreducible] unpackPairBlock

/-- `evaluate` is monotone in the step budget: halting with `some b` within `t₁` steps implies the same result for any `t₂ ≥ t₁`. -/
theorem evaluate_mono_fuel {p : Program} {x : Word} {t₁ t₂ : Nat} {b : Bool}
    (hle : t₁ ≤ t₂) (h : evaluate p x t₁ = some b) :
    evaluate p x t₂ = some b := by
  rw [evaluate_spec] at h ⊢
  obtain ⟨t, ht, fin, hex, ho⟩ := h
  exact ⟨t, Nat.le_trans ht hle, fin, hex, ho⟩

/-- Compile a `Block 2` decision block on `encodeFields [x] ++ blanks 0` into a `Program`. -/
def runBoolBlock (B : Block 2) : Program :=
  runFromInitial (B.seq2 (Block.haltBool false) (Block.haltBool true))

/-- Evaluates `runBoolBlock B` to `some ans` in `1 + (fuel + 1)` steps whenever `B` routes `[x]` to exit `1` (if `ans`) or exit `0` (if `!ans`) within `fuel` steps. -/
theorem runBoolBlock_eval {B : Block 2} (_hB_pos : 0 < B.len) {x : Word} {fuel : Nat} {ans : Bool}
    (hrun : ∀ {exB : Fin 2 → Nat},
      Installed B (runBoolBlock B) 1 exB →
      ∃ tf td, tf ≤ fuel ∧
        Executes (step (runBoolBlock B)) (1, [], none, encodeFields [x] ++ blanks 0)
          tf (exB (if ans then 1 else 0), td)) :
    evaluate (runBoolBlock B) x (1 + (fuel + 1)) = some ans := by
  have hall_pos : 0 < (B.seq2 (Block.haltBool false) (Block.haltBool true)).len := by
    simp [Block.seq2]
  refine runFromInitial_eval hall_pos (fun hinst => ?_)
  obtain ⟨iB, iF, iT⟩ := hinst.seq2_parts (Or.inr (by simp)) (Or.inr (by simp))
  obtain ⟨tf, td, htf, hex⟩ := hrun iB
  cases ans
  · simp only [Bool.false_eq_true, ↓reduceIte, exits2_zero] at hex
    rw [entry_of_pos (by simp)] at hex
    obtain ⟨eh, ho⟩ := Block.haltBool_exec false iF td
    exact ⟨tf + 1, _, Nat.add_le_add_right htf 1, execComp hex eh, ho⟩
  · simp only [↓reduceIte, exits2_one] at hex
    rw [entry_of_pos (by simp)] at hex
    obtain ⟨eh, ho⟩ := Block.haltBool_exec true iT td
    exact ⟨tf + 1, _, Nat.add_le_add_right htf 1, execComp hex eh, ho⟩

/-- Check `(decodeFormula xs).isSome` on `encodeFields [xs] ++ blanks M`, exiting `1` iff well-formed. -/
def isWellFormedFormulaBlock : Block 2 :=
  headerBlock.seq2
    (passJump 0)
    (seq3 (verifyFormulaBlock 0)
      (passJump 0)
      (passJump 1)
      (passJump 1))

/-- `isWellFormedFormulaBlock` has positive state count. -/
theorem isWellFormedFormulaBlock_len_pos : 0 < isWellFormedFormulaBlock.len := by
  simp [isWellFormedFormulaBlock, headerBlock_len_pos]

/-- Decides `(decodeFormula xs).isSome` on `[xs]` in at most `4500 * (|xs| + 10)^3` steps, routing to exit `1` for well-formed formula words and exit `0` otherwise. -/
theorem isWellFormedFormulaBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed isWellFormedFormulaBlock p base exits) (xs : Word) (M : Nat) :
    ∃ t RF, t ≤ 4500 * (xs.length + 10) ^ 3 ∧
      Executes (step p) (base, [], none, encodeFields [xs] ++ blanks M)
        t (exits (if (decodeFormula xs).isSome then 1 else 0), [], none, RF) := by
  generalize hS_def : xs.length + 10 = S
  have hS10 : 10 ≤ S := by omega
  have hS_sq : S ≤ S ^ 2 := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
  have hS_cu : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h1S3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
  unfold isWellFormedFormulaBlock at h
  obtain ⟨iHdr, iP0, iVerSeq⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨iVer, iV0, iV1, iV2⟩ := seq3_parts iVerSeq
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have hhdr := headerBlock_exec iHdr xs M
  rcases hp : parseUnary xs with _ | ⟨n, body⟩
  · simp only [hp] at hhdr
    obtain ⟨hdec, t1, M1, ht1, e1⟩ := hhdr
    simp only [hdec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [exits2_zero, entry_of_pos (passJump_len_pos 0)] at e1
    have ht1_b : t1 + 1 ≤ 4500 * S ^ 3 := by
      have hp2 := Nat.pow_le_pow_left (show xs.length + 1 ≤ S by omega) 2
      omega
    exact ⟨t1 + 1, _, ht1_b, execComp e1 (passJump_exec iP0 _)⟩
  · simp only [hp] at hhdr
    obtain ⟨hxs_eq, t1, M1, ht1, e1⟩ := hhdr
    have hn_le : n ≤ xs.length := by rw [hxs_eq]; simp
    have ht1_b : t1 ≤ 40 * S ^ 2 := by
      have hp2 := Nat.pow_le_pow_left (show xs.length + 1 ≤ S by omega) 2
      omega
    have hp_v : 0 < (seq3 (verifyFormulaBlock 0)
        (passJump (0 : Fin 2)) (passJump (1 : Fin 2)) (passJump (1 : Fin 2))).len := by
      have := verifyFormulaBlock_len_pos 0; simp only [seq3_len]; omega
    rw [exits2_one, entry_of_pos hp_v] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := verifyFormulaBlock_exec [] iVer body (List.replicate n true) [] M1
    simp only [List.length_replicate, List.nil_append] at e2 ht2
    rw [← hxs_eq] at e2 ht2
    have ht2_b : t2 ≤ 4000 * S ^ 3 := by
      simp only [fieldsCost] at ht2
      have hp3 := Nat.pow_le_pow_left (show xs.length + 0 + n + 10 ≤ 2 * S by omega) 3
      have hr : 500 * (2 * S) ^ 3 = 4000 * S ^ 3 := mul_pow_const 500 2 S 3
      omega
    rcases hdec : decodeFormula xs with _ | ⟨ar, f⟩
    · simp only [hdec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, optBoolExit,
        exits3_zero] at e2 ⊢
      rw [entry_of_pos (passJump_len_pos 0)] at e2
      exact ⟨t1 + (t2 + 1), _, by omega, execComp e1 (execComp e2 (passJump_exec iV0 _))⟩
    · simp only [hdec, Option.isSome_some, ↓reduceIte] at e2 ⊢
      cases hev : f.eval (fun i => (PNP.BinaryCounter.value (List.replicate n true)).testBit i.val)
      · simp only [hev, optBoolExit, exits3_one] at e2
        rw [entry_of_pos (passJump_len_pos 1)] at e2
        exact ⟨t1 + (t2 + 1), _, by omega, execComp e1 (execComp e2 (passJump_exec iV1 _))⟩
      · simp only [hev, optBoolExit, exits3_two] at e2
        rw [entry_of_pos (passJump_len_pos 1)] at e2
        exact ⟨t1 + (t2 + 1), _, by omega, execComp e1 (execComp e2 (passJump_exec iV2 _))⟩

attribute [irreducible] isWellFormedFormulaBlock

/-- `(decodeFormula xs).isSome` is polynomial-time decidable on `BinaryMachine`. -/
theorem inP_isSome_decodeFormula :
    SATCertificate.InP (fun xs => (decodeFormula xs).isSome) := by
  refine ⟨runBoolBlock isWellFormedFormulaBlock, 5000000, 3, fun xs => ?_⟩
  have hev := runBoolBlock_eval isWellFormedFormulaBlock_len_pos
    (x := xs) (fuel := 4500 * (xs.length + 10) ^ 3) (ans := (decodeFormula xs).isSome)
    (fun hi => by
      obtain ⟨t, RF, ht, hex⟩ := isWellFormedFormulaBlock_exec hi xs 0
      exact ⟨t, ([], none, RF), ht, hex⟩)
  have hle : 1 + (4500 * (xs.length + 10) ^ 3 + 1) ≤ 5000000 * (xs.length + 1) ^ 3 := by
    have hp3 := Nat.pow_le_pow_left (show xs.length + 10 ≤ 10 * (xs.length + 1) by omega) 3
    rw [Nat.mul_pow] at hp3
    have hm := Nat.mul_le_mul_left 4500 hp3
    rw [← Nat.mul_assoc] at hm
    have h1 : 1 ≤ (xs.length + 1) ^ 3 := Nat.one_le_pow 3 (xs.length + 1) (by omega)
    omega
  exact evaluate_mono_fuel hle hev

/-! ### Cook–Reckhow Verifiers and Forward Reduction (`InNP L → ∃ V, PolyBoundedFor V`) -/

private theorem flatMap_const_true (l : Word) :
    l.flatMap (fun _ => [true]) = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp [ih, List.replicate_succ]

private theorem flatMap_singleton_id (l : Word) : l.flatMap (fun b => [b]) = l := by
  induction l with
  | nil => rfl
  | cons _ l ih => simp [ih]

/-- Determinism of `BinaryMachine.evaluate` across arbitrary fuel budgets once any budget halts. -/
theorem evaluate_eq_of_some {p : Program} {x : Word} {t₁ t₂ : Nat} {b₁ b₂ : Bool}
    (h1 : evaluate p x t₁ = some b₁) (h2 : evaluate p x t₂ = some b₂) : b₁ = b₂ := by
  have m1 := evaluate_mono_fuel (Nat.le_max_left t₁ t₂) h1
  have m2 := evaluate_mono_fuel (Nat.le_max_right t₁ t₂) h2
  rw [m1] at m2
  injection m2

/-- A clocked polynomial-time `BinaryMachine` proof/certificate verifier for language `L` on
paired inputs `pairProof x pf = unary x.length ++ x ++ pf`. -/
structure ClockedVerifierFor (L : Word → Bool) where
  prog : Program
  c : Nat
  k : Nat
  total : ∀ z : Word, ∃ b : Bool,
    evaluate prog z (c * (z.length + 1) ^ k) = some b
  sound : ∀ x pf : Word,
    evaluate prog (pairProof x pf) (c * ((pairProof x pf).length + 1) ^ k) = some true →
      L x = true
  complete : ∀ x : Word, L x = true → ∃ pf : Word,
    evaluate prog (pairProof x pf) (c * ((pairProof x pf).length + 1) ^ k) = some true

/-- Boolean acceptance relation of a clocked verifier `V` on `(x, pf)`. -/
def ClockedVerifierFor.accepts {L : Word → Bool} (V : ClockedVerifierFor L) (x pf : Word) : Bool :=
  (evaluate V.prog (pairProof x pf) (V.c * ((pairProof x pf).length + 1) ^ V.k) == some true)

/-- `V.accepts x pf = true` iff `V.prog` evaluates `pairProof x pf` to `some true` within its polynomial clock bound. -/
@[simp] theorem ClockedVerifierFor.accepts_eq_true_iff {L : Word → Bool}
    (V : ClockedVerifierFor L) (x pf : Word) :
    V.accepts x pf = true ↔
      evaluate V.prog (pairProof x pf) (V.c * ((pairProof x pf).length + 1) ^ V.k) = some true := by
  simp [ClockedVerifierFor.accepts]

/-- Soundness of `V.accepts`: any accepted pair `(x, pf)` witnesses `L x = true`. -/
theorem ClockedVerifierFor.accepts_sound {L : Word → Bool} (V : ClockedVerifierFor L)
    {x pf : Word} (h : V.accepts x pf = true) : L x = true :=
  V.sound x pf ((V.accepts_eq_true_iff x pf).mp h)

/-- Completeness of `V.accepts`: every `x` with `L x = true` has some proof `pf` accepted by `V`. -/
theorem ClockedVerifierFor.accepts_complete {L : Word → Bool} (V : ClockedVerifierFor L)
    {x : Word} (h : L x = true) : ∃ pf : Word, V.accepts x pf = true := by
  obtain ⟨pf, hpf⟩ := V.complete x h
  exact ⟨pf, (V.accepts_eq_true_iff x pf).mpr hpf⟩

/-- Soundness of `V.prog` holds at any fuel budget: because `V` is total within its polynomial clock, halting with `some true` at any `fuel` forces `L x = true`. -/
theorem ClockedVerifierFor.sound_any_fuel {L : Word → Bool} (V : ClockedVerifierFor L)
    {x pf : Word} {fuel : Nat} (hev : evaluate V.prog (pairProof x pf) fuel = some true) :
    L x = true := by
  obtain ⟨b, hb⟩ := V.total (pairProof x pf)
  have hbeq : b = true := evaluate_eq_of_some hb hev
  subst hbeq
  exact V.sound x pf hb

/-- Polynomial proof-size bound for `ClockedVerifierFor L`. -/
def PolyBoundedFor {L : Word → Bool} (V : ClockedVerifierFor L) : Prop :=
  ∃ cp kp : Nat, ∀ x : Word, L x = true →
    ∃ pf : Word, pf.length ≤ cp * (x.length + 1) ^ kp ∧ V.accepts x pf = true

/-- Cook–Reckhow proof verifier for `coSatWord` (`satWord x = false`). -/
abbrev CookReckhowVerifier : Type := ClockedVerifierFor coSatWord

/-- Cook–Reckhow proof system restricted to well-formed unsatisfiable formulas (`unSatWord`). -/
abbrev CookReckhowSystem : Type := ClockedVerifierFor unSatWord

/-- Polynomial proof-size bound for a `CookReckhowVerifier`. -/
abbrev PolyBoundedProofs (V : CookReckhowVerifier) : Prop := PolyBoundedFor V

/-- Soundness of a `CookReckhowVerifier` stated directly on `satWord`: `V.accepts x pf = true` implies `satWord x = false`. -/
theorem CookReckhowVerifier.sound_unsat (V : CookReckhowVerifier) {x pf : Word}
    (h : V.accepts x pf = true) : satWord x = false :=
  (coSatWord_eq_true_iff x).mp (V.accepts_sound h)

/-- Completeness of a `CookReckhowVerifier` stated directly on `satWord`: `satWord x = false` implies `∃ pf, V.accepts x pf = true`. -/
theorem CookReckhowVerifier.complete_unsat (V : CookReckhowVerifier) {x : Word}
    (h : satWord x = false) : ∃ pf : Word, V.accepts x pf = true :=
  V.accepts_complete ((coSatWord_eq_true_iff x).mpr h)

/-- On `[z, 1^|x|, q, x]`, check `|q| = cw * (|x| + 1) ^ kw + |x|`, preserving `[z, 1^|x|, q, x]` on exit `1`. -/
def checkNPWitnessLenBlock (cw kw : Nat) : Block 2 :=
  (pushFieldIrred 4).seq
    ((mapScanIrred 2 1 (fun _ => [true])).seq
      ((pushPolyUnaryBlock cw kw 3 1).seq
        ((mapScanIrred 1 3 (fun _ => [true])).seq
          (seq3 (acrossFields3_irred 4 unaryCompareBlock)
            (passJump 0)
            ((wipeFieldsIrred 4 2).seq (passJump 1))
            (passJump 0)))))

/-- `checkNPWitnessLenBlock cw kw` has positive state count. -/
theorem checkNPWitnessLenBlock_len_pos (cw kw : Nat) : 0 < (checkNPWitnessLenBlock cw kw).len := by
  simp [checkNPWitnessLenBlock, pushFieldIrred_len_pos]

/-- Constant factor in the polynomial step bound for `checkNPWitnessLenBlock cw kw`. -/
def checkNPWitnessLenCost (cw kw : Nat) : Nat :=
  (pushPolyUnaryCost cw kw + 150) * 8 ^ (2 * kw + 4) * (cw + 2) ^ 2

/-- Checks whether `q.length = cw * (x.length + 1)^kw + x.length` on `[z, 1^|x|, q, x]`, exiting `1` (restoring the four fields) on match and `0` otherwise. -/
theorem checkNPWitnessLenBlock_exec {p : Program} (cw kw : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (checkNPWitnessLenBlock cw kw) p base exits)
    (z q x : Word) (hx_z : x.length ≤ z.length) (hq_z : q.length ≤ z.length) (M : Nat) :
    let W := cw * (x.length + 1) ^ kw
    let ok := decide (q.length = W + x.length)
    let S := z.length + 10
    ∃ t RF, t ≤ checkNPWitnessLenCost cw kw * S ^ (2 * kw + 4) ∧
      Executes (step p)
        (base, [], none, encodeFields [z, List.replicate x.length true, q, x] ++ blanks M)
        t (exits (if ok then 1 else 0), [], none, RF) ∧
      (ok = true → ∃ M', RF = encodeFields [z, List.replicate x.length true, q, x] ++ blanks M') := by
  dsimp only
  generalize hS_def : z.length + 10 = S
  have hS10 : 10 ≤ S := by omega
  have hS1 : 1 ≤ S := by omega
  set K_e := 2 * kw + 4
  have hS_pow (m_e : Nat) (hm : m_e ≤ K_e) : S ^ m_e ≤ S ^ K_e := Nat.pow_le_pow_right hS1 hm
  have hS1_Ke : S ≤ S ^ K_e := by simpa using hS_pow 1 (by dsimp only [K_e]; omega)
  have hS2_Ke : S ^ 2 ≤ S ^ K_e := hS_pow 2 (by dsimp only [K_e]; omega)
  have h1_Ke : 1 ≤ S ^ K_e := Nat.one_le_pow K_e S hS1
  unfold checkNPWitnessLenBlock at h
  have j1 := h.seq_left (Or.inl (by decide))
  have j2 := h.seq_right.seq_left (Or.inl (by decide))
  have j3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨jCmp, jP0a, jW1, jP0b⟩ := seq3_parts
    h.seq_right.seq_right.seq_right.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  set u_x := List.replicate x.length true
  set u_q := List.replicate q.length true
  set W := cw * (x.length + 1) ^ kw
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [z, u_x, q, x] rfl j1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [z, u_x] [x] (fun _ => [true]) q [] rfl rfl j2 [] M1
  simp only [List.nil_append, flatMap_const_true] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushPolyUnaryBlock_exec cw kw [z, u_x, q] [u_q] x rfl rfl j3 M2
  have hpre3 : [z, u_x, q] ++ x :: [u_q] = [z, u_x, q, x, u_q] := rfl
  rw [hpre3] at e3 ht3
  set u_W := List.replicate W true
  obtain ⟨t4, M4, ht4, e4⟩ :=
    mapScanIrred_exec [z] [q, x, u_q] (fun _ => [true]) u_x u_W rfl rfl j4 [] M3
  have hu_Wx : u_W ++ u_x.flatMap (fun _ => [true]) = List.replicate (W + x.length) true := by
    simp [u_W, u_x, flatMap_const_true]
  rw [hu_Wx] at e4
  set u_Wx := List.replicate (W + x.length) true
  have hp_s3 : 0 < (seq3 (acrossFields3_irred 4 unaryCompareBlock)
      (passJump (0 : Fin 2))
      ((wipeFieldsIrred 4 2).seq (passJump (1 : Fin 2)))
      (passJump (0 : Fin 2))).len := by
    have := acrossFields3_irred_len_pos 4 unaryCompareBlock
    simp only [seq3_len]; omega
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 2 1 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushPolyUnaryBlock_len_pos cw kw 3 1)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 1 3 _)] at e3
  rw [exits1_app, entry_of_pos hp_s3] at e4
  simp only [List.cons_append, List.nil_append, List.singleton_append] at e1 e2 e3 e4
  obtain ⟨t5, ht5, e5⟩ := acrossFields3_irred_exec [z, u_x, q, x] jCmp
    (L := []) (R := encodeFields [u_q, u_Wx] ++ blanks M4)
    (R' := encodeFields [u_q, u_Wx] ++ blanks M4)
    (Bnd := 4 * (q.length + (W + x.length) + 2) ^ 2 + 1)
    (ei := cmpExit q.length (W + x.length))
    (fun hiC => unaryCompareBlock_exec hiC q.length (W + x.length) _ (blanks M4))
  have he5_eq : encodeFields [z, u_x, q, x] ++ (encodeFields [u_q, u_Wx] ++ blanks M4) =
      encodeFields [z, u_x, q, x, u_q, u_Wx] ++ blanks M4 := by
    rw [← List.append_assoc, ← encodeFields_append]; rfl
  rw [he5_eq] at e5
  have he15 := execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))
  -- Bound `W ≤ cw * S ^ kw`:
  have hW_b : W ≤ (cw + 2) * S ^ (kw + 1) := by
    have hp := Nat.pow_le_pow_left (show x.length + 1 ≤ S by omega) kw
    have hS_k1 : S ^ kw ≤ S ^ (kw + 1) := Nat.pow_le_pow_right hS1 (by omega)
    exact Nat.mul_le_mul (by omega) (Nat.le_trans hp hS_k1)
  set Z := (cw + 2) ^ 2 * S ^ K_e
  have h1_cw2 : 1 ≤ (cw + 2) ^ 2 := Nat.one_le_pow 2 (cw + 2) (by omega)
  have hS_Z : S ≤ Z := by
    calc S = 1 * S := (Nat.one_mul S).symm
      _ ≤ (cw + 2) ^ 2 * S ^ K_e := Nat.mul_le_mul h1_cw2 hS1_Ke
  have hS2_Z : S ^ 2 ≤ Z := by
    calc S ^ 2 = 1 * S ^ 2 := (Nat.one_mul _).symm
      _ ≤ (cw + 2) ^ 2 * S ^ K_e := Nat.mul_le_mul h1_cw2 hS2_Ke
  have h1_Z : 1 ≤ Z := Nat.mul_le_mul h1_cw2 h1_Ke
  have ht1_Z : t1 ≤ 12 * Z := by
    simp only [fieldsCost, u_x, List.length_replicate] at ht1
    omega
  have ht2_Z : t2 ≤ 20 * Z := by
    simp only [fieldsCost, u_x, List.length_replicate, List.length_nil,
      List.length_singleton, max_self] at ht2
    have h2 : t2 ≤ 6 * S + S * (10 * S) :=
      Nat.le_trans ht2 (Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) (by omega)))
    rw [mul_left_sq] at h2; omega
  have ht3_Z : t3 ≤ pushPolyUnaryCost cw kw * (8 ^ K_e * Z) := by
    have h8 : fieldsCost [z, u_x, q, x, u_q] + (x.length + 1) + 10 ≤ 8 * S := by
      simp only [fieldsCost, u_x, u_q, List.length_replicate]; omega
    have hp := Nat.pow_le_pow_left h8 K_e
    have hm := Nat.le_trans ht3 (Nat.mul_le_mul_left (pushPolyUnaryCost cw kw) hp)
    rw [mul_pow_const, Nat.mul_assoc] at hm
    have hZ_up : S ^ K_e ≤ Z := by
      calc S ^ K_e = 1 * S ^ K_e := (Nat.one_mul _).symm
        _ ≤ (cw + 2) ^ 2 * S ^ K_e := Nat.mul_le_mul h1_cw2 le_rfl
    exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ_up))
  have hS_k1 : S ≤ S ^ (kw + 1) := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ (kw + 1) := Nat.pow_le_pow_right hS1 (by omega)
  have h1_cS : S ≤ (cw + 2) * S ^ (kw + 1) := by
    calc S = 1 * S := (Nat.one_mul S).symm
      _ ≤ (cw + 2) * S ^ (kw + 1) := Nat.mul_le_mul (by omega) hS_k1
  have ht4_Z : t4 ≤ 20 * Z := by
    simp only [fieldsCost, u_x, u_q, u_W, List.length_replicate,
      List.length_singleton, max_self] at ht4
    have hW_in : 2 * x.length + 2 * (q.length + 2 + (x.length + 2 + (q.length + 2 + 0))) +
        2 * (W + x.length * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 16 * ((cw + 2) * S ^ (kw + 1)) := by
      omega
    have hm := Nat.mul_le_mul (show x.length + 1 ≤ S by omega) hW_in
    have hr : S * (16 * ((cw + 2) * S ^ (kw + 1))) = 16 * ((cw + 2) * S ^ (kw + 2)) := by
      rw [Nat.mul_left_comm S 16, Nat.mul_left_comm S (cw + 2), Nat.mul_comm S (S ^ (kw + 1)),
        ← Nat.pow_succ]
    rw [hr] at hm
    have hZ4 : (cw + 2) * S ^ (kw + 2) ≤ Z :=
      Nat.mul_le_mul (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
        (hS_pow (kw + 2) (by dsimp only [K_e]; omega))
    have hm' := Nat.le_trans hm (Nat.mul_le_mul_left 16 hZ4)
    omega
  have ht5_Z : t5 ≤ 50 * Z := by
    simp only [fieldsCost, u_x, List.length_replicate] at ht5
    have hsum : q.length + (W + x.length) + 2 ≤ 3 * ((cw + 2) * S ^ (kw + 1)) := by
      omega
    have hp := Nat.pow_le_pow_left hsum 2
    have hr : (3 * ((cw + 2) * S ^ (kw + 1))) ^ 2 = 9 * ((cw + 2) ^ 2 * S ^ (2 * kw + 2)) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, show (kw + 1) * 2 = 2 * kw + 2 by omega]
    rw [hr] at hp
    have hZ5 : (cw + 2) ^ 2 * S ^ (2 * kw + 2) ≤ Z :=
      Nat.mul_le_mul_left _ (hS_pow (2 * kw + 2) (by dsimp only [K_e]; omega))
    have hp' := Nat.le_trans hp (Nat.mul_le_mul_left 9 hZ5)
    omega
  have h1_8 : 1 ≤ 8 ^ K_e := Nat.one_le_pow K_e 8 (by decide)
  have hZ_8Z : Z ≤ 8 ^ K_e * Z := by
    calc Z = 1 * Z := (Nat.one_mul Z).symm
      _ ≤ 8 ^ K_e * Z := Nat.mul_le_mul_right Z h1_8
  have hsum_mid : t1 + t2 + t4 + t5 + 1 ≤ 120 * (8 ^ K_e * Z) := by omega
  have hcost_eq : (pushPolyUnaryCost cw kw + 150) * (8 ^ K_e * Z) =
      checkNPWitnessLenCost cw kw * S ^ K_e := by
    dsimp only [checkNPWitnessLenCost, K_e, Z]
    simp only [Nat.mul_assoc]
  unfold cmpExit at he15
  by_cases hlt : q.length < W + x.length
  · have hne : q.length ≠ W + x.length := by omega
    simp only [hlt, hne, decide_false, Bool.false_eq_true, ↓reduceIte, exits3_zero] at he15 ⊢
    rw [entry_of_pos (passJump_len_pos 0)] at he15
    refine ⟨(t1 + (t2 + (t3 + (t4 + t5)))) + 1, _, ?_, execComp he15 (passJump_exec jP0a _),
      fun h => by cases h⟩
    rw [← hcost_eq, Nat.add_mul]
    clear * - ht3_Z hsum_mid
    omega
  · by_cases heq : q.length = W + x.length
    · simp only [heq, Nat.lt_irrefl, decide_true, ↓reduceIte, exits3_one] at he15 ⊢
      rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 4 2) _)] at he15
      obtain ⟨tw, Mw, htw, ew⟩ :=
        wipeFieldsIrred_exec [z, u_x, q, x] [u_q, u_Wx] rfl rfl (jW1.seq_left (Or.inl (by decide))) [] M4
      rw [exits1_app, entry_of_pos (passJump_len_pos 1)] at ew
      have ep := passJump_exec jW1.seq_right ([], none, encodeFields [z, u_x, q, x] ++ blanks Mw)
      have htw_Z : tw + 1 ≤ 15 * (8 ^ K_e * Z) := by
        simp only [fieldsCost, u_x, u_q, u_Wx, List.length_replicate] at htw
        have hZ_w : (cw + 2) * S ^ (kw + 1) ≤ Z :=
          Nat.mul_le_mul (by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega))
            (hS_pow (kw + 1) (by dsimp only [K_e]; omega))
        omega
      refine ⟨(t1 + (t2 + (t3 + (t4 + t5)))) + (tw + 1), _, ?_,
        execComp he15 (execComp (by simpa only [List.cons_append, List.nil_append] using ew) ep),
        fun _ => ⟨Mw, rfl⟩⟩
      rw [← hcost_eq, Nat.add_mul]
      clear * - ht3_Z hsum_mid htw_Z
      omega
    · simp only [hlt, heq, decide_false, Bool.false_eq_true, ↓reduceIte, exits3_two] at he15 ⊢
      rw [entry_of_pos (passJump_len_pos 0)] at he15
      refine ⟨(t1 + (t2 + (t3 + (t4 + t5)))) + 1, _, ?_, execComp he15 (passJump_exec jP0b _),
        fun h => by cases h⟩
      rw [← hcost_eq, Nat.add_mul]
      clear * - ht3_Z hsum_mid
      omega

attribute [irreducible] checkNPWitnessLenBlock

/-- On `[z, 1^|x|, q, x]`, simulate code `e` on `q` for `ct * (|x| + 1) ^ kt` steps. -/
def runNPSimBlock (ct kt e : Nat) : Block 2 :=
  (pushPolyUnaryBlock ct kt 3 0).seq
    ((pushFieldIrred 5).seq
      ((mapScanIrred 4 0 (fun _ => [true])).seq
        ((appendConstIrred 5 (List.replicate e true)).seq
          ((pushFieldIrred 6).seq
            ((appendConstIrred 6 (List.replicate e true)).seq
              ((pushFieldIrred 7).seq
                ((mapScanIrred 4 2 (fun _ => [true])).seq
                  ((pushFieldIrred 8).seq
                    ((mapScanIrred 2 5 (fun b => [b])).seq
                      (acrossFields2_irred 5 (simCallBlock 0 0 0)))))))))))

/-- `runNPSimBlock ct kt e` has positive state count. -/
theorem runNPSimBlock_len_pos (ct kt e : Nat) : 0 < (runNPSimBlock ct kt e).len := by
  rw [runNPSimBlock, Block.seq_len]
  exact Nat.add_pos_left (pushPolyUnaryBlock_len_pos ct kt 3 0) _

/-- Constant factor in the polynomial step bound for `runNPSimBlock ct kt e`. -/
def runNPSimCost (ct kt e : Nat) : Nat :=
  (pushPolyUnaryCost ct kt + 10 ^ 13) * 20 ^ (10 * kt + 14) * (ct + e + 10) ^ 10

private theorem runNPSim_bound_aux (ct kt e z_len x_len q_len t_sim
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 : Nat)
    (hx_z : x_len ≤ z_len) (hq_z : q_len ≤ z_len)
    (ht_sim : t_sim = ct * (x_len + 1) ^ kt)
    (ht1 : t1 ≤ pushPolyUnaryCost ct kt *
      (z_len + 2 + (x_len + 2 + (q_len + 2 + (x_len + 2 + 0))) + (x_len + 1) + 10) ^ (2 * kt + 4))
    (ht2 : t2 ≤ 2 * (z_len + 2 + (x_len + 2 + (q_len + 2 + (x_len + 2 + (t_sim + 2 + 0))))) + 2)
    (ht3 : t3 ≤ 2 * (z_len + 2 + (x_len + 2 + (q_len + 2 + (x_len + 2 + 0)))) +
      (t_sim + 1) * (2 * t_sim + 2 * 0 + 2 * (0 + t_sim * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht4 : t4 ≤ 2 * (z_len + 2 + (x_len + 2 + (q_len + 2 + (x_len + 2 + (t_sim + 2 + 0))))) +
      2 * t_sim + 3 * e + 5)
    (ht5 : t5 ≤ 2 * (z_len + 2 + (x_len + 2 + (q_len + 2 + (x_len + 2 +
      (t_sim + 2 + ((t_sim + e) + 2 + 0)))))) + 2)
    (ht6 : t6 ≤ 2 * (z_len + 2 + (x_len + 2 + (q_len + 2 + (x_len + 2 +
      (t_sim + 2 + ((t_sim + e) + 2 + 0)))))) + 2 * 0 + 3 * e + 5)
    (ht7 : t7 ≤ 2 * (z_len + 2 + (x_len + 2 + (q_len + 2 + (x_len + 2 +
      (t_sim + 2 + ((t_sim + e) + 2 + (e + 2 + 0))))))) + 2)
    (ht8 : t8 ≤ 2 * (z_len + 2 + (x_len + 2 + (q_len + 2 + (x_len + 2 + 0)))) +
      (t_sim + 1) * (2 * t_sim + 2 * ((t_sim + e) + 2 + (e + 2 + 0)) +
        2 * (0 + t_sim * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht9 : t9 ≤ 2 * (z_len + 2 + (x_len + 2 + (q_len + 2 + (x_len + 2 +
      (t_sim + 2 + ((t_sim + e) + 2 + (e + 2 + (t_sim + 2 + 0)))))))) + 2)
    (ht10 : t10 ≤ 2 * (z_len + 2 + (x_len + 2 + 0)) +
      (q_len + 1) * (2 * q_len + 2 * (x_len + 2 + (t_sim + 2 + ((t_sim + e) + 2 +
        (e + 2 + (t_sim + 2 + 0))))) + 2 * (0 + q_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht11 : t11 ≤ 2 * (z_len + 2 + (x_len + 2 + (q_len + 2 + (x_len + 2 + (t_sim + 2 + 0))))) +
      10 ^ 12 * (((t_sim + e) + 2 + (e + 2 + (t_sim + 2 + (q_len + 2 + 0)))) + (t_sim + e) + 20) ^ 10 + 1) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + t11))))))))) ≤
      runNPSimCost ct kt e * (z_len + 10) ^ (10 * kt + 14) := by
  let S := z_len + 10; have hS_def : z_len + 10 = S := rfl
  let K_s := 10 * kt + 14; have hKs_def : 10 * kt + 14 = K_s := rfl
  let CE := ct + e + 10; have hCE_def : ct + e + 10 = CE := rfl
  have hS10 : 10 ≤ S := by clear * - hS_def; omega
  have hS1 : 1 ≤ S := by clear * - hS10; omega
  have hCE1 : 1 ≤ CE := by clear * - hCE_def; omega
  have h1_CE10 : 1 ≤ CE ^ 10 := Nat.one_le_pow 10 CE hCE1
  have hS_pow (m_e : Nat) (hm : m_e ≤ K_s) : S ^ m_e ≤ S ^ K_s := Nat.pow_le_pow_right hS1 hm
  have hS_k1 : S ≤ S ^ (kt + 1) := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ (kt + 1) := Nat.pow_le_pow_right hS1 (by omega)
  have h1_Sk1 : 1 ≤ S ^ (kt + 1) := Nat.one_le_pow (kt + 1) S hS1
  let Y := CE * S ^ (kt + 1); have hY_def : CE * S ^ (kt + 1) = Y := rfl
  let Z := CE ^ 10 * S ^ K_s; have hZ_def : CE ^ 10 * S ^ K_s = Z := rfl
  have hS_Y : S ≤ Y := by
    rw [← hY_def]
    calc S = 1 * S := (Nat.one_mul S).symm
      _ ≤ CE * S ^ (kt + 1) := Nat.mul_le_mul hCE1 hS_k1
  have h10Y : 10 ≤ Y := Nat.le_trans hS10 hS_Y
  have h1_Y : 1 ≤ Y := by clear * - h10Y; omega
  have hY_sq : Y ≤ Y ^ 2 := by
    calc Y = Y ^ 1 := (Nat.pow_one Y).symm
      _ ≤ Y ^ 2 := Nat.pow_le_pow_right h1_Y (by decide)
  have ht_Y : t_sim ≤ Y := by
    clear * - ht_sim hCE_def hY_def hS_def hx_z hS1
    rw [ht_sim, ← hY_def]
    have hp := Nat.pow_le_pow_left (show x_len + 1 ≤ S by omega) kt
    have hk := Nat.pow_le_pow_right hS1 (show kt ≤ kt + 1 by omega)
    exact Nat.mul_le_mul (by omega) (Nat.le_trans hp hk)
  have he_Y : e ≤ Y := by
    clear * - hCE_def hY_def h1_Sk1
    rw [← hY_def]
    calc e ≤ CE * 1 := by omega
      _ ≤ CE * S ^ (kt + 1) := Nat.mul_le_mul_left CE h1_Sk1
  have hY2_Z : Y ^ 2 ≤ Z := by
    clear * - hY_def hZ_def hKs_def hCE1 hS_pow
    rw [← hY_def, ← hZ_def, Nat.mul_pow, ← Nat.pow_mul,
      show (kt + 1) * 2 = 2 * kt + 2 by omega]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hCE1 (by decide)) (hS_pow (2 * kt + 2) (by omega))
  have hY_Z : Y ≤ Z := Nat.le_trans hY_sq hY2_Z
  have h1_Z : 1 ≤ Z := Nat.le_trans h1_Y hY_Z
  have ht1_Z : t1 ≤ pushPolyUnaryCost ct kt * (20 ^ K_s * Z) := by
    clear * - ht1 hx_z hq_z hS_def hKs_def hS1 h1_CE10 hZ_def
    have h20 : z_len + 2 + (x_len + 2 + (q_len + 2 + (x_len + 2 + 0))) + (x_len + 1) + 10 ≤ 20 * S := by omega
    have hp := Nat.pow_le_pow_left h20 (2 * kt + 4)
    have hp' := Nat.le_trans hp (Nat.pow_le_pow_right (by omega) (show 2 * kt + 4 ≤ K_s by omega))
    have hm := Nat.le_trans ht1 (Nat.mul_le_mul_left (pushPolyUnaryCost ct kt) hp')
    rw [mul_pow_const, Nat.mul_assoc] at hm
    have hZ_up : S ^ K_s ≤ Z := by
      rw [← hZ_def]
      calc S ^ K_s = 1 * S ^ K_s := (Nat.one_mul _).symm
        _ ≤ CE ^ 10 * S ^ K_s := Nat.mul_le_mul h1_CE10 le_rfl
    exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ_up))
  have ht_lin : t2 + t4 + t5 + t6 + t7 + t9 ≤ 100 * Z := by
    clear * - hx_z hq_z hS_def ht2 ht4 ht5 ht6 ht7 ht9 ht_Y he_Y hS_Y hY_Z h1_Z; omega
  have ht3_Z : t3 ≤ 40 * Z := by
    clear * - ht3 ht_Y hY2_Z hS_def hx_z hq_z hS_Y hY_Z h1_Z
    have hm := Nat.mul_le_mul (show t_sim + 1 ≤ 2 * Y by omega)
      (show 2 * t_sim + 2 * 0 + 2 * (0 + t_sim * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 10 * Y by omega)
    have hr : (2 * Y) * (10 * Y) = 20 * Y ^ 2 := by
      rw [Nat.mul_assoc, Nat.mul_left_comm Y 10 Y, ← Nat.mul_assoc, Nat.pow_two]
    rw [hr] at hm; omega
  have ht8_Z : t8 ≤ 50 * Z := by
    clear * - ht8 ht_Y he_Y hY2_Z hS_def hx_z hq_z hS_Y hY_Z h1_Z
    have hm := Nat.mul_le_mul (show t_sim + 1 ≤ 2 * Y by omega)
      (show 2 * t_sim + 2 * ((t_sim + e) + 2 + (e + 2 + 0)) + 2 * (0 + t_sim * (1 + 1)) +
          3 * (1 + 1) + 16 ≤ 16 * Y by omega)
    have hr : (2 * Y) * (16 * Y) = 32 * Y ^ 2 := by
      rw [Nat.mul_assoc, Nat.mul_left_comm Y 16 Y, ← Nat.mul_assoc, Nat.pow_two]
    rw [hr] at hm; omega
  have ht10_Z : t10 ≤ 40 * Z := by
    clear * - ht10 ht_Y he_Y hY2_Z hS_def hx_z hq_z hS_Y hY_Z h1_Z
    have hm := Nat.mul_le_mul (show q_len + 1 ≤ Y by omega)
      (show 2 * q_len + 2 * (x_len + 2 + (t_sim + 2 + ((t_sim + e) + 2 + (e + 2 + (t_sim + 2 + 0))))) +
          2 * (0 + q_len * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 25 * Y by omega)
    rw [mul_left_sq] at hm; omega
  have ht11_Z : t11 ≤ 10 ^ 12 * (20 ^ K_s * Z) + 20 * Z := by
    clear * - ht11 hS_def hx_z hq_z hS_Y hY_Z h1_Z ht_Y he_Y hY_def hZ_def hS_pow hKs_def
    have hsim_in : ((t_sim + e) + 2 + (e + 2 + (t_sim + 2 + (q_len + 2 + 0)))) + (t_sim + e) + 20 ≤ 20 * Y := by omega
    have hp := Nat.pow_le_pow_left hsim_in 10
    have hr : (20 * Y) ^ 10 = 20 ^ 10 * (CE ^ 10 * S ^ (10 * kt + 10)) := by
      rw [← hY_def, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul,
        show (kt + 1) * 10 = 10 * kt + 10 by omega]
    rw [hr] at hp
    have h20_le : 20 ^ 10 ≤ 20 ^ K_s := Nat.pow_le_pow_right (by decide) (by omega)
    have hZ_10 : CE ^ 10 * S ^ (10 * kt + 10) ≤ Z := by
      rw [← hZ_def]; exact Nat.mul_le_mul_left _ (hS_pow (10 * kt + 10) (by omega))
    have hp' := Nat.le_trans hp (Nat.mul_le_mul h20_le hZ_10)
    have hm11 := Nat.mul_le_mul_left (10 ^ 12) hp'
    clear * - ht11 hm11 hS_def hx_z hq_z hS_Y hY_Z h1_Z ht_Y; omega
  let W_z := 20 ^ K_s * Z; have hW_def : 20 ^ K_s * Z = W_z := rfl
  change t1 ≤ pushPolyUnaryCost ct kt * W_z at ht1_Z
  change t11 ≤ 10 ^ 12 * W_z + 20 * Z at ht11_Z
  have hZ_Wz : Z ≤ W_z := by
    rw [← hW_def]
    have h1_20 : 1 ≤ 20 ^ K_s := Nat.one_le_pow K_s 20 (by decide)
    calc Z = 1 * Z := (Nat.one_mul Z).symm
      _ ≤ 20 ^ K_s * Z := Nat.mul_le_mul_right Z h1_20
  have hcost_eq : (pushPolyUnaryCost ct kt + 10 ^ 13) * W_z = runNPSimCost ct kt e * S ^ K_s := by
    rw [← hW_def, ← hZ_def, ← hKs_def, ← hCE_def]
    dsimp only [runNPSimCost]
    simp only [Nat.mul_assoc]
  rw [← hcost_eq, Nat.add_mul]
  clear * - ht1_Z ht_lin ht3_Z ht8_Z ht10_Z ht11_Z hZ_Wz
  omega

/-- Simulates coded program `e` on `q` for `ct * (x.length + 1)^kt` steps via `simCallBlock`, exiting `1` iff the simulation halts with `some true`. -/
theorem runNPSimBlock_exec {p : Program} (ct kt e : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (runNPSimBlock ct kt e) p base exits)
    (z q x : Word) (hx_z : x.length ≤ z.length) (hq_z : q.length ≤ z.length) (M : Nat) :
    let t_sim := ct * (x.length + 1) ^ kt
    let ans := decide (BinaryMachine.evalCode e q t_sim = some true)
    let S := z.length + 10
    ∃ tf RF, tf ≤ runNPSimCost ct kt e * S ^ (10 * kt + 14) ∧
      Executes (step p)
        (base, [], none, encodeFields [z, List.replicate x.length true, q, x] ++ blanks M)
        tf (exits (if ans then 1 else 0), [], none, RF) := by
  dsimp only
  unfold runNPSimBlock at h
  have j1 := h.seq_left (Or.inl Nat.zero_lt_two)
  have j2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_two)
  have j3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_two)
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_two)
  have j5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_two)
  have j6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_two)
  have j7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_two)
  have j8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_two)
  have j9 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_two)
  have j10 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_two)
  have j11 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  set u_x := List.replicate x.length true
  set t_sim := ct * (x.length + 1) ^ kt
  set s_sim := t_sim + e
  set u_s := List.replicate s_sim true
  set u_e := List.replicate e true
  set u_t := List.replicate t_sim true
  obtain ⟨t1, M1, ht1, e1⟩ := pushPolyUnaryBlock_exec ct kt [z, u_x, q] [] x rfl rfl j1 M
  have hpre1 : [z, u_x, q] ++ x :: ([] : List Word) = [z, u_x, q, x] := rfl
  rw [hpre1] at e1 ht1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [z, u_x, q, x, u_t] rfl j2 [] M1
  obtain ⟨t3, M3, ht3, e3⟩ :=
    mapScanIrred_exec [z, u_x, q, x] [] (fun _ => [true]) u_t [] rfl rfl j3 [] M2
  have hut_fl : u_t.flatMap (fun _ => [true]) = u_t := by simp [u_t, flatMap_const_true]
  simp only [List.nil_append, hut_fl] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := appendConstIrred_exec [z, u_x, q, x, u_t] u_t u_e rfl j4 [] M3
  have hus_eq : u_t ++ u_e = u_s := List.replicate_append_replicate
  rw [hus_eq] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := pushFieldIrred_exec [z, u_x, q, x, u_t, u_s] rfl j5 [] M4
  obtain ⟨t6, M6, ht6, e6⟩ := appendConstIrred_exec [z, u_x, q, x, u_t, u_s] [] u_e rfl j6 [] M5
  simp only [List.nil_append] at e6
  obtain ⟨t7, M7, ht7, e7⟩ := pushFieldIrred_exec [z, u_x, q, x, u_t, u_s, u_e] rfl j7 [] M6
  obtain ⟨t8, M8, ht8, e8⟩ :=
    mapScanIrred_exec [z, u_x, q, x] [u_s, u_e] (fun _ => [true]) u_t [] rfl rfl j8 [] M7
  simp only [List.nil_append, hut_fl] at e8
  obtain ⟨t9, M9, ht9, e9⟩ := pushFieldIrred_exec [z, u_x, q, x, u_t, u_s, u_e, u_t] rfl j9 [] M8
  obtain ⟨t10, M10, ht10, e10⟩ :=
    mapScanIrred_exec [z, u_x] [x, u_t, u_s, u_e, u_t] (fun b => [b]) q [] rfl rfl j10 [] M9
  simp only [List.nil_append, flatMap_singleton_id] at e10
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 5)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 4 0 _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 5 _)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 6)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 6 _)] at e5
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 7)] at e6
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 4 2 _)] at e7
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 8)] at e8
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 2 5 _)] at e9
  rw [exits1_app, entry_of_pos (acrossFields2_irred_len_pos 5 _)] at e10
  simp only [List.cons_append, List.nil_append, List.singleton_append] at e1 e2 e3 e4 e5
  simp only [List.cons_append, List.nil_append, List.singleton_append] at e6 e7 e8 e9 e10
  set ans := decide (BinaryMachine.evalCode e q t_sim = some true)
  obtain ⟨t11, R11, ht11, ⟨M11, rfl⟩, e11⟩ := acrossFields2_irred_exec [z, u_x, q, x, u_t] j11
    (L := []) (R := encodeFields [u_s, u_e, u_t, q] ++ blanks M10)
    (P := fun R11 => ∃ M11, R11 = encodeFields [u_s, u_e, u_t, q] ++ blanks M11)
    (Bnd := 10 ^ 12 * (fieldsCost [u_s, u_e, u_t, q] + s_sim + 20) ^ 10)
    (ei := if ans then 1 else 0)
    (fun hiSim => by
      obtain ⟨ts, Ms, hts, hexs⟩ := simCallBlock_exec s_sim e t_sim [] [] [] q
        (by dsimp only [s_sim]; omega) (by dsimp only [s_sim]; omega) hiSim _ M10
      exact ⟨ts, _, hts, ⟨Ms, rfl⟩, hexs⟩)
  have he11_in : encodeFields [z, u_x, q, x, u_t] ++ (encodeFields [u_s, u_e, u_t, q] ++ blanks M10) =
      encodeFields [z, u_x, q, x, u_t, u_s, u_e, u_t, q] ++ blanks M10 := by
    rw [← List.append_assoc, ← encodeFields_append]; rfl
  rw [he11_in] at e11
  simp only [fieldsCost, u_x, u_t, u_s, u_e, s_sim, List.length_replicate,
    List.length_nil, List.length_singleton, max_self] at ht1 ht2 ht3 ht4 ht5 ht6
  simp only [fieldsCost, u_x, u_t, u_s, u_e, s_sim, List.length_replicate,
    List.length_nil, List.length_singleton, max_self] at ht7 ht8 ht9 ht10 ht11
  exact ⟨_, _, runNPSim_bound_aux ct kt e z.length x.length q.length t_sim
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 hx_z hq_z rfl
    ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5
      (execComp e6 (execComp e7 (execComp e8 (execComp e9 (execComp e10 e11)))))))))⟩

attribute [irreducible] runNPSimBlock

/-- Combined verifier block for `InNP L`: unpacks `pairProof x pf`, checks `|pf| = cw * (|x| + 1) ^ kw`,
and simulates `p_np` (code `e`) on `x ++ pf` for `ct * (|x| + 1) ^ kt` steps. -/
def verifierOfNPBlock (cw kw ct kt e : Nat) : Block 2 :=
  unpackPairBlock.seq2
    (passJump 0)
    ((checkNPWitnessLenBlock cw kw).seq2
      (passJump 0)
      (runNPSimBlock ct kt e))

/-- `verifierOfNPBlock cw kw ct kt e` has positive state count. -/
theorem verifierOfNPBlock_len_pos (cw kw ct kt e : Nat) :
    0 < (verifierOfNPBlock cw kw ct kt e).len := by
  simp [verifierOfNPBlock, unpackPairBlock_len_pos]

/-- Polynomial degree of the step bound for `verifierOfNPBlock` given witness degree `kw` and simulation degree `kt`. -/
def verifierOfNPDeg (kw kt : Nat) : Nat :=
  max (2 * kw + 4) (10 * kt + 14)

/-- Constant factor in the polynomial step bound for `verifierOfNPBlock`. -/
def verifierOfNPCost (cw kw ct kt e : Nat) : Nat :=
  (950 + checkNPWitnessLenCost cw kw + runNPSimCost ct kt e + 10) *
    10 ^ verifierOfNPDeg kw kt

/-- End-to-end execution of `verifierOfNPBlock` on `[z]`: unpacks `z = pairProof x pf`, checks `|pf| = cw * (|x| + 1)^kw`, simulates code `e` on `x ++ pf`, and exits `1` iff all checks accept. -/
theorem verifierOfNPBlock_exec {p : Program} (cw kw ct kt e : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (verifierOfNPBlock cw kw ct kt e) p base exits) (z : Word) (M : Nat) :
    let ans : Bool :=
      match unpackPairProof z with
      | none => false
      | some (x, pf) =>
          decide (pf.length = cw * (x.length + 1) ^ kw) &&
            decide (BinaryMachine.evalCode e (x ++ pf) (ct * (x.length + 1) ^ kt) = some true)
    let K_v := verifierOfNPDeg kw kt
    ∃ tf RF, tf + 2 ≤ verifierOfNPCost cw kw ct kt e * (z.length + 1) ^ K_v ∧
      Executes (step p) (base, [], none, encodeFields [z] ++ blanks M)
        tf (exits (if ans then 1 else 0), [], none, RF) := by
  dsimp only
  set S := z.length + 10
  set K_v := verifierOfNPDeg kw kt
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS_Kv (m_e : Nat) (hm : m_e ≤ K_v) : S ^ m_e ≤ S ^ K_v := Nat.pow_le_pow_right hS1 hm
  have h3_Kv : S ^ 3 ≤ S ^ K_v := hS_Kv 3 (by
    dsimp only [K_v, verifierOfNPDeg]; have := Nat.le_max_right (2 * kw + 4) (10 * kt + 14); omega)
  have hkw_Kv : S ^ (2 * kw + 4) ≤ S ^ K_v :=
    hS_Kv (2 * kw + 4) (Nat.le_max_left _ _)
  have hkt_Kv : S ^ (10 * kt + 14) ≤ S ^ K_v :=
    hS_Kv (10 * kt + 14) (Nat.le_max_right _ _)
  have h1_Kv : 1 ≤ S ^ K_v := Nat.one_le_pow K_v S hS1
  have hscale : ∀ A : Nat, A * S ^ K_v ≤ A * 10 ^ K_v * (z.length + 1) ^ K_v := by
    intro A
    have hp := Nat.pow_le_pow_left (show S ≤ 10 * (z.length + 1) by dsimp only [S]; omega) K_v
    have hm := Nat.mul_le_mul_left A hp
    rwa [mul_pow_const] at hm
  unfold verifierOfNPBlock at h
  obtain ⟨iUnp, iP0a, iRest⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨iChk, iP0b, iSim⟩ := iRest.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hunp := unpackPairBlock_exec iUnp z M
  rcases hu : unpackPairProof z with _ | ⟨x, pf⟩
  · simp only [hu] at hunp ⊢
    obtain ⟨t1, RF1, ht1, e1⟩ := hunp
    change t1 ≤ 950 * S ^ 3 at ht1
    rw [exits2_zero, entry_of_pos (passJump_len_pos 0)] at e1
    have ht_all : (t1 + 1) + 2 ≤ verifierOfNPCost cw kw ct kt e * (z.length + 1) ^ K_v := by
      have h1 : (t1 + 1) + 2 ≤ (950 + checkNPWitnessLenCost cw kw + runNPSimCost ct kt e + 10) * S ^ K_v := by
        have := Nat.mul_le_mul_left 950 h3_Kv
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
        omega
      exact Nat.le_trans h1 (hscale _)
    exact ⟨t1 + 1, _, ht_all, execComp e1 (passJump_exec iP0a _)⟩
  · simp only [hu] at hunp ⊢
    obtain ⟨hz_eq, t1, M1, ht1, e1⟩ := hunp
    change t1 ≤ 950 * S ^ 3 at ht1
    have hx_z : x.length ≤ z.length := by rw [hz_eq]; simp; omega
    have hq_z : (x ++ pf).length ≤ z.length := by rw [hz_eq]; simp; omega
    rw [exits2_one, entry_of_pos (by simp [checkNPWitnessLenBlock_len_pos])] at e1
    obtain ⟨t2, RF2, ht2, e2, hok_rf⟩ :=
      checkNPWitnessLenBlock_exec cw kw iChk z (x ++ pf) x hx_z hq_z M1
    change t2 ≤ checkNPWitnessLenCost cw kw * S ^ (2 * kw + 4) at ht2
    have hlen_iff : ((x ++ pf).length = cw * (x.length + 1) ^ kw + x.length) ↔
        pf.length = cw * (x.length + 1) ^ kw := by simp; omega
    by_cases hpf_len : pf.length = cw * (x.length + 1) ^ kw
    · have hq_len : (x ++ pf).length = cw * (x.length + 1) ^ kw + x.length := hlen_iff.mpr hpf_len
      simp only [hpf_len, hq_len, decide_true, Bool.true_and, ↓reduceIte, exits2_one] at e2 hok_rf ⊢
      obtain ⟨M2, rfl⟩ := hok_rf trivial
      rw [entry_of_pos (runNPSimBlock_len_pos ct kt e)] at e2
      obtain ⟨t3, RF3, ht3, e3⟩ := runNPSimBlock_exec ct kt e iSim z (x ++ pf) x hx_z hq_z M2
      change t3 ≤ runNPSimCost ct kt e * S ^ (10 * kt + 14) at ht3
      have ht_all : (t1 + (t2 + t3)) + 2 ≤ verifierOfNPCost cw kw ct kt e * (z.length + 1) ^ K_v := by
        have h1 : (t1 + (t2 + t3)) + 2 ≤
            (950 + checkNPWitnessLenCost cw kw + runNPSimCost ct kt e + 10) * S ^ K_v := by
          have m1 := Nat.mul_le_mul_left 950 h3_Kv
          have m2 := Nat.mul_le_mul_left (checkNPWitnessLenCost cw kw) hkw_Kv
          have m3 := Nat.mul_le_mul_left (runNPSimCost ct kt e) hkt_Kv
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
          omega
        exact Nat.le_trans h1 (hscale _)
      exact ⟨t1 + (t2 + t3), RF3, ht_all, execComp e1 (execComp e2 e3)⟩
    · have hq_ne : (x ++ pf).length ≠ cw * (x.length + 1) ^ kw + x.length :=
        fun h => hpf_len (hlen_iff.mp h)
      simp only [hpf_len, hq_ne, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, exits2_zero] at e2 ⊢
      rw [entry_of_pos (passJump_len_pos 0)] at e2
      have ht_all : (t1 + (t2 + 1)) + 2 ≤ verifierOfNPCost cw kw ct kt e * (z.length + 1) ^ K_v := by
        have h1 : (t1 + (t2 + 1)) + 2 ≤
            (950 + checkNPWitnessLenCost cw kw + runNPSimCost ct kt e + 10) * S ^ K_v := by
          have m1 := Nat.mul_le_mul_left 950 h3_Kv
          have m2 := Nat.mul_le_mul_left (checkNPWitnessLenCost cw kw) hkw_Kv
          rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]
          omega
        exact Nat.le_trans h1 (hscale _)
      exact ⟨t1 + (t2 + 1), _, ht_all, execComp e1 (execComp e2 (passJump_exec iP0b _))⟩

attribute [irreducible] verifierOfNPBlock

/-- Forward Cook–Reckhow reduction: every language `L` in `SATCertificate.InNP` admits a
polynomial-time `ClockedVerifierFor L` with `PolyBoundedFor V`. -/
theorem inNP_imp_exists_polyBounded_verifier {L : Word → Bool} (hL : SATCertificate.InNP L) :
    ∃ V : ClockedVerifierFor L, PolyBoundedFor V := by
  obtain ⟨p_np, cw, kw, ct, kt, hp_np⟩ := hL
  set e := Encodable.encode p_np
  set B := verifierOfNPBlock cw kw ct kt e
  set prog := runBoolBlock B
  set c_v := verifierOfNPCost cw kw ct kt e
  set k_v := verifierOfNPDeg kw kt
  have heval : ∀ z : Word,
      evaluate prog z (c_v * (z.length + 1) ^ k_v) =
        some (match unpackPairProof z with
          | none => false
          | some (x, pf) =>
              decide (pf.length = cw * (x.length + 1) ^ kw) &&
                decide (BinaryMachine.evalCode e (x ++ pf) (ct * (x.length + 1) ^ kt) = some true)) := by
    intro z
    set ans := match unpackPairProof z with
      | none => false
      | some (x, pf) =>
          decide (pf.length = cw * (x.length + 1) ^ kw) &&
            decide (BinaryMachine.evalCode e (x ++ pf) (ct * (x.length + 1) ^ kt) = some true)
    set cap := c_v * (z.length + 1) ^ k_v
    have h2 : 2 ≤ cap := by
      have h1 : 1 ≤ (z.length + 1) ^ k_v := Nat.one_le_pow k_v (z.length + 1) (by omega)
      have hc : 10 ≤ c_v := by
        dsimp only [c_v, verifierOfNPCost]
        have h10 : 1 ≤ 10 ^ k_v := Nat.one_le_pow k_v 10 (by decide)
        have := Nat.mul_le_mul (show 10 ≤ 950 + checkNPWitnessLenCost cw kw + runNPSimCost ct kt e + 10 by omega) h10
        omega
      have := Nat.mul_le_mul hc h1
      dsimp only [cap]; omega
    have hev := runBoolBlock_eval (verifierOfNPBlock_len_pos cw kw ct kt e)
      (x := z) (fuel := cap - 2) (ans := ans)
      (fun hi => by
        obtain ⟨tf, RF, htf, hex⟩ := verifierOfNPBlock_exec cw kw ct kt e hi z 0
        exact ⟨tf, ([], none, RF), by dsimp only [cap, c_v, k_v] at h2 ⊢; omega, hex⟩)
    exact evaluate_mono_fuel (by omega) hev
  let V : ClockedVerifierFor L :=
    { prog := prog
      c := c_v
      k := k_v
      total := fun z => ⟨_, heval z⟩
      sound := fun x pf hacc => by
        rw [heval (pairProof x pf), unpackPairProof_pairProof] at hacc
        injection hacc with hb
        simp only [Bool.and_eq_true, decide_eq_true_eq, e, evalCode_encode_eq_evaluate] at hb
        exact (hp_np x).mpr ⟨pf, hb.1, hb.2⟩
      complete := fun x hx => by
        obtain ⟨w, hw_len, hw_ev⟩ := (hp_np x).mp hx
        refine ⟨w, ?_⟩
        rw [heval (pairProof x w), unpackPairProof_pairProof]
        simp [hw_len, e, evalCode_encode_eq_evaluate, hw_ev] }
  refine ⟨V, cw, kw, fun x hx => ?_⟩
  obtain ⟨w, hw_len, hw_ev⟩ := (hp_np x).mp hx
  refine ⟨w, le_of_eq hw_len, ?_⟩
  rw [ClockedVerifierFor.accepts_eq_true_iff]
  dsimp only [V]
  rw [heval (pairProof x w), unpackPairProof_pairProof]
  simp [hw_len, e, evalCode_encode_eq_evaluate, hw_ev]

/-! ### Converse Cook–Reckhow Reduction (`(∃ V, PolyBoundedFor V) → InNP L`) -/

/-- Total combined length `cw * (m + 1)^kw + m` of an input of length `m` concatenated with an NP witness of length `cw * (m + 1)^kw`. -/
def splitTargetLen (cw kw m : Nat) : Nat :=
  cw * (m + 1) ^ kw + m

/-- `splitTargetLen cw kw` is strictly increasing in `m` (assuming `1 ≤ cw`), so `m` is uniquely recoverable from `|x ++ w|`. -/
theorem splitTargetLen_strictMono {cw : Nat} (_hcw : 1 ≤ cw) (kw : Nat) {m₁ m₂ : Nat}
    (hlt : m₁ < m₂) : splitTargetLen cw kw m₁ < splitTargetLen cw kw m₂ := by
  have hp := Nat.pow_le_pow_left (show m₁ + 1 ≤ m₂ + 1 by omega) kw
  have hm := Nat.mul_le_mul_left cw hp
  dsimp only [splitTargetLen]; omega

/-- For `1 ≤ cw`, `splitTargetLen cw kw m` strictly exceeds `m`. -/
theorem splitTargetLen_gt_self {cw : Nat} (hcw : 1 ≤ cw) (kw m : Nat) :
    m < splitTargetLen cw kw m := by
  have h1 : 1 ≤ (m + 1) ^ kw := Nat.one_le_pow kw (m + 1) (by omega)
  have hm := Nat.mul_le_mul hcw h1
  dsimp only [splitTargetLen]; omega

/-- Loop body on `[z, 1^|z|, 1^m]` comparing `splitTargetLen cw kw m` against `|z|`:
exit `0` if `f(m) > |z|`, exit `1` if `f(m) = |z|`, exit `2` (incrementing `1^m`) if `f(m) < |z|`. -/
def findSplitStep (cw kw : Nat) : Block 3 :=
  (pushPolyUnaryBlock cw kw 2 0).seq
    ((mapScanIrred 2 0 (fun _ => [true])).seq
      ((pushFieldIrred 4).seq
        ((mapScanIrred 1 2 (fun _ => [true])).seq
          (seq3 (acrossFields3_irred 3 unaryCompareBlock)
            ((wipeFieldsIrred 3 2).seq ((appendConstIrred 2 [true]).seq (passJump 2)))
            ((wipeFieldsIrred 3 2).seq (passJump 1))
            ((wipeFieldsIrred 3 2).seq (passJump 0))))))

/-- `findSplitStep cw kw` has positive state count. -/
theorem findSplitStep_len_pos (cw kw : Nat) : 0 < (findSplitStep cw kw).len := by
  simp [findSplitStep, pushPolyUnaryBlock_len_pos]

/-- Constant factor in the polynomial step bound for a single iteration of `findSplitStep cw kw`. -/
def findSplitStepCost (cw kw : Nat) : Nat :=
  (pushPolyUnaryCost cw kw + 200) * 8 ^ (2 * kw + 4) * (cw + 2) ^ 2

private theorem findSplitStep_bound_aux (cw kw z_len m W t1 t2 t3 t4 t5 tw : Nat)
    (hm_z : m ≤ z_len) (hW : W = cw * (m + 1) ^ kw)
    (ht1 : t1 ≤ pushPolyUnaryCost cw kw *
      (z_len + 2 + (z_len + 2 + (m + 2 + 0)) + (m + 1) + 10) ^ (2 * kw + 4))
    (ht2 : t2 ≤ 2 * (z_len + 2 + (z_len + 2 + 0)) +
      (m + 1) * (2 * m + 2 * 0 + 2 * (W + m * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht3 : t3 ≤ 2 * (z_len + 2 + (z_len + 2 + (m + 2 + ((W + m) + 2 + 0)))) + 2)
    (ht4 : t4 ≤ 2 * (z_len + 2 + 0) +
      (z_len + 1) * (2 * z_len + 2 * (m + 2 + ((W + m) + 2 + 0)) +
        2 * (0 + z_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht5 : t5 ≤ 2 * (z_len + 2 + (z_len + 2 + (m + 2 + 0))) +
      (4 * ((W + m) + z_len + 2) ^ 2 + 1) + 1)
    (htw : tw ≤ 2 * (z_len + 2 + (z_len + 2 + (m + 2 + 0))) +
      3 * ((W + m) + 2 + (z_len + 2 + 0)) + 1 +
      (2 * (z_len + 2 + (z_len + 2 + 0)) + 2 * m + 3 * 1 + 5) + 2) :
    t1 + (t2 + (t3 + (t4 + t5))) + tw ≤
      findSplitStepCost cw kw * (z_len + 10) ^ (2 * kw + 4) := by
  let S := z_len + 10; have hS_def : z_len + 10 = S := rfl
  let K_e := 2 * kw + 4; have hKe_def : 2 * kw + 4 = K_e := rfl
  have hS10 : 10 ≤ S := by clear * - hS_def; omega
  have hS1 : 1 ≤ S := by clear * - hS10; omega
  have hS_pow (m_e : Nat) (hm : m_e ≤ K_e) : S ^ m_e ≤ S ^ K_e := Nat.pow_le_pow_right hS1 hm
  have hS_k1 : S ≤ S ^ (kw + 1) := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ (kw + 1) := Nat.pow_le_pow_right hS1 (by omega)
  have h1_Sk1 : 1 ≤ S ^ (kw + 1) := Nat.one_le_pow (kw + 1) S hS1
  let Y := (cw + 2) * S ^ (kw + 1); have hY_def : (cw + 2) * S ^ (kw + 1) = Y := rfl
  let Z := (cw + 2) ^ 2 * S ^ K_e; have hZ_def : (cw + 2) ^ 2 * S ^ K_e = Z := rfl
  have hS_Y : S ≤ Y := by
    rw [← hY_def]
    calc S = 1 * S := (Nat.one_mul S).symm
      _ ≤ (cw + 2) * S ^ (kw + 1) := Nat.mul_le_mul (by omega) hS_k1
  have h10Y : 10 ≤ Y := Nat.le_trans hS10 hS_Y
  have h1_Y : 1 ≤ Y := by clear * - h10Y; omega
  have hY_sq : Y ≤ Y ^ 2 := by
    calc Y = Y ^ 1 := (Nat.pow_one Y).symm
      _ ≤ Y ^ 2 := Nat.pow_le_pow_right h1_Y (by decide)
  have hW_Y : W ≤ Y := by
    clear * - hW hY_def hS_def hm_z hS1
    rw [hW, ← hY_def]
    have hp := Nat.pow_le_pow_left (show m + 1 ≤ S by omega) kw
    have hk := Nat.pow_le_pow_right hS1 (show kw ≤ kw + 1 by omega)
    exact Nat.mul_le_mul (by omega) (Nat.le_trans hp hk)
  have hY2_Z : Y ^ 2 ≤ Z := by
    clear * - hY_def hZ_def hKe_def hS_pow
    rw [← hY_def, ← hZ_def, Nat.mul_pow, ← Nat.pow_mul,
      show (kw + 1) * 2 = 2 * kw + 2 by omega]
    exact Nat.mul_le_mul le_rfl (hS_pow (2 * kw + 2) (by omega))
  have hY_Z : Y ≤ Z := Nat.le_trans hY_sq hY2_Z
  have ht1_Z : t1 ≤ pushPolyUnaryCost cw kw * (8 ^ K_e * Z) := by
    clear * - ht1 hm_z hS_def hKe_def hZ_def
    have h8 : z_len + 2 + (z_len + 2 + (m + 2 + 0)) + (m + 1) + 10 ≤ 8 * S := by omega
    have hp := Nat.pow_le_pow_left h8 K_e
    rw [← hKe_def] at hp
    have hm := Nat.le_trans ht1 (Nat.mul_le_mul_left (pushPolyUnaryCost cw kw) hp)
    rw [hKe_def, mul_pow_const, Nat.mul_assoc] at hm
    have hZ_up : S ^ K_e ≤ Z := by
      rw [← hZ_def]
      calc S ^ K_e = 1 * S ^ K_e := (Nat.one_mul _).symm
        _ ≤ (cw + 2) ^ 2 * S ^ K_e := Nat.mul_le_mul (Nat.one_le_pow 2 (cw + 2) (by omega)) le_rfl
    exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hZ_up))
  have ht2_Z : t2 ≤ 20 * Z := by
    clear * - ht2 hW_Y hY2_Z hS_def hm_z hS_Y hY_Z h1_Y
    have hm := Nat.mul_le_mul (show m + 1 ≤ Y by omega)
      (show 2 * m + 2 * 0 + 2 * (W + m * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 14 * Y by omega)
    rw [mul_left_sq] at hm; omega
  have ht3_Z : t3 ≤ 15 * Z := by clear * - ht3 hW_Y hm_z hS_def hS_Y hY_Z h1_Y; omega
  have ht4_Z : t4 ≤ 25 * Z := by
    clear * - ht4 hW_Y hY2_Z hS_def hm_z hS_Y hY_Z h1_Y
    have hm := Nat.mul_le_mul (show z_len + 1 ≤ Y by omega)
      (show 2 * z_len + 2 * (m + 2 + ((W + m) + 2 + 0)) + 2 * (0 + z_len * (1 + 1)) +
          3 * (1 + 1) + 16 ≤ 20 * Y by omega)
    rw [mul_left_sq] at hm; omega
  have ht5_Z : t5 ≤ 50 * Z := by
    clear * - ht5 hW_Y hY2_Z hS_def hm_z hS_Y hY_Z h1_Y
    have hsum : (W + m) + z_len + 2 ≤ 3 * Y := by omega
    have hp := Nat.pow_le_pow_left hsum 2
    rw [Nat.mul_pow] at hp
    have hp' := Nat.le_trans hp (Nat.mul_le_mul_left 9 hY2_Z)
    omega
  have htw_Z : tw ≤ 30 * Z := by clear * - htw hm_z hW_Y hS_def hS_Y hY_Z h1_Y; omega
  let W_z := 8 ^ K_e * Z; have hWz_def : 8 ^ K_e * Z = W_z := rfl
  change t1 ≤ pushPolyUnaryCost cw kw * W_z at ht1_Z
  have hZ_Wz : Z ≤ W_z := by
    rw [← hWz_def]
    calc Z = 1 * Z := (Nat.one_mul Z).symm
      _ ≤ 8 ^ K_e * Z := Nat.mul_le_mul_right Z (Nat.one_le_pow K_e 8 (by decide))
  have hcost_eq : (pushPolyUnaryCost cw kw + 200) * W_z = findSplitStepCost cw kw * S ^ K_e := by
    rw [← hWz_def, ← hZ_def, ← hKe_def]
    dsimp only [findSplitStepCost]
    simp only [Nat.mul_assoc]
  rw [← hcost_eq, Nat.add_mul]
  clear * - ht1_Z ht2_Z ht3_Z ht4_Z ht5_Z htw_Z hZ_Wz
  omega

/-- One iteration of `findSplitStep cw kw` on `[z, 1^|z|, 1^m]`: compares `splitTargetLen cw kw m` to `|z|` and takes exit `2` (incrementing `m`) if smaller, exit `1` if equal, or exit `0` if larger. -/
theorem findSplitStep_exec {p : Program} (cw kw : Nat)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (findSplitStep cw kw) p base exits)
    (z : Word) (m : Nat) (hm_z : m ≤ z.length) (M : Nat) :
    let fm := splitTargetLen cw kw m
    let S := z.length + 10
    ∃ tf M', tf ≤ findSplitStepCost cw kw * S ^ (2 * kw + 4) ∧
      (if fm < z.length then
        Executes (step p)
          (base, [], none, encodeFields [z, List.replicate z.length true, List.replicate m true] ++ blanks M)
          tf (exits 2, [], none, encodeFields [z, List.replicate z.length true, List.replicate (m + 1) true] ++ blanks M')
      else if fm = z.length then
        Executes (step p)
          (base, [], none, encodeFields [z, List.replicate z.length true, List.replicate m true] ++ blanks M)
          tf (exits 1, [], none, encodeFields [z, List.replicate z.length true, List.replicate m true] ++ blanks M')
      else
        Executes (step p)
          (base, [], none, encodeFields [z, List.replicate z.length true, List.replicate m true] ++ blanks M)
          tf (exits 0, [], none, encodeFields [z, List.replicate z.length true, List.replicate m true] ++ blanks M')) := by
  dsimp only
  unfold findSplitStep at h
  have j1 := h.seq_left (Or.inl (by decide))
  have j2 := h.seq_right.seq_left (Or.inl (by decide))
  have j3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨jCmp, jB0, jB1, jB2⟩ := seq3_parts
    h.seq_right.seq_right.seq_right.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  set u_z := List.replicate z.length true
  set u_m := List.replicate m true
  set W := cw * (m + 1) ^ kw
  set fm := splitTargetLen cw kw m
  obtain ⟨t1, M1, ht1, e1⟩ := pushPolyUnaryBlock_exec cw kw [z, u_z] [] u_m rfl rfl j1 M
  have hpre1 : [z, u_z] ++ u_m :: ([] : List Word) = [z, u_z, u_m] := rfl
  have hum_len : u_m.length = m := List.length_replicate
  rw [hpre1, hum_len] at e1 ht1
  set u_W := List.replicate W true
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [z, u_z] [] (fun _ => [true]) u_m u_W rfl rfl j2 [] M1
  have hu_fm : u_W ++ u_m.flatMap (fun _ => [true]) = List.replicate fm true := by
    dsimp only [u_W, u_m, fm, splitTargetLen]
    rw [flatMap_const_true, List.length_replicate]
    exact List.replicate_append_replicate
  rw [hu_fm] at e2
  set u_fm := List.replicate fm true
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec [z, u_z, u_m, u_fm] rfl j3 [] M2
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec [z] [u_m, u_fm] (fun _ => [true]) u_z [] rfl rfl j4 [] M3
  have huz_fl : u_z.flatMap (fun _ => [true]) = u_z := by simp [u_z, flatMap_const_true]
  simp only [List.nil_append, huz_fl] at e4
  have hp_s3 : 0 < (seq3 (acrossFields3_irred 3 unaryCompareBlock)
      ((wipeFieldsIrred 3 2).seq ((appendConstIrred 2 [true]).seq (passJump (2 : Fin 3))))
      ((wipeFieldsIrred 3 2).seq (passJump (1 : Fin 3)))
      ((wipeFieldsIrred 3 2).seq (passJump (0 : Fin 3)))).len := by
    have := acrossFields3_irred_len_pos 3 unaryCompareBlock
    simp only [seq3_len]; omega
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 2 0 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 4)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 1 2 _)] at e3
  rw [exits1_app, entry_of_pos hp_s3] at e4
  simp only [List.cons_append, List.nil_append, List.singleton_append] at e1 e2 e3 e4
  obtain ⟨t5, ht5, e5⟩ := acrossFields3_irred_exec [z, u_z, u_m] jCmp
    (L := []) (R := encodeFields [u_fm, u_z] ++ blanks M4)
    (R' := encodeFields [u_fm, u_z] ++ blanks M4)
    (Bnd := 4 * (fm + z.length + 2) ^ 2 + 1)
    (ei := cmpExit fm z.length)
    (fun hiC => unaryCompareBlock_exec hiC fm z.length _ (blanks M4))
  have he5_eq : encodeFields [z, u_z, u_m] ++ (encodeFields [u_fm, u_z] ++ blanks M4) =
      encodeFields [z, u_z, u_m, u_fm, u_z] ++ blanks M4 := by
    rw [← List.append_assoc, ← encodeFields_append]; rfl
  rw [he5_eq] at e5
  have he15 := execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))
  simp only [fieldsCost, u_z, u_m, u_W, u_fm, fm, splitTargetLen,
    List.length_replicate, List.length_nil, List.length_singleton, max_self] at ht1 ht2 ht3 ht4 ht5
  unfold cmpExit at he15
  by_cases hlt : fm < z.length
  · simp only [hlt, ↓reduceIte, exits3_zero] at he15 ⊢
    rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 3 2) _)] at he15
    have jW := jB0.seq_left (Or.inl (by decide))
    have jA := jB0.seq_right.seq_left (Or.inl (by decide))
    have jP := jB0.seq_right.seq_right
    obtain ⟨tw1, Mw1, htw1, ew1⟩ := wipeFieldsIrred_exec [z, u_z, u_m] [u_fm, u_z] rfl rfl jW [] M4
    rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 2 [true])] at ew1
    simp only [List.cons_append, List.nil_append] at ew1
    obtain ⟨tw2, Mw2, htw2, ew2⟩ := appendConstIrred_exec [z, u_z] u_m [true] rfl jA [] Mw1
    have hum_succ : u_m ++ [true] = List.replicate (m + 1) true := by
      dsimp only [u_m]
      clear * -
      induction m with
      | zero => rfl
      | succ m ih => simp [List.replicate_succ, ih]
    rw [hum_succ, exits1_app, entry_of_pos (passJump_len_pos 2)] at ew2
    simp only [List.cons_append, List.nil_append] at ew2
    have ew3 := passJump_exec jP ([], none, encodeFields [z, u_z, List.replicate (m + 1) true] ++ blanks Mw2)
    simp only [fieldsCost, u_z, u_m, u_fm, fm, splitTargetLen, List.length_replicate,
      List.length_singleton] at htw1 htw2
    exact ⟨_, Mw2, findSplitStep_bound_aux cw kw z.length m W t1 t2 t3 t4 t5 (tw1 + (tw2 + 1))
      hm_z rfl ht1 ht2 ht3 ht4 ht5 (by omega),
      execComp he15 (execComp ew1 (execComp ew2 ew3))⟩
  · by_cases heq : fm = z.length
    · simp only [hlt, heq, Nat.lt_irrefl, ↓reduceIte, exits3_one] at he15 ⊢
      rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 3 2) _)] at he15
      obtain ⟨tw1, Mw1, htw1, ew1⟩ :=
        wipeFieldsIrred_exec [z, u_z, u_m] [u_fm, u_z] rfl rfl (jB1.seq_left (Or.inl (by decide))) [] M4
      rw [exits1_app, entry_of_pos (passJump_len_pos 1)] at ew1
      simp only [List.cons_append, List.nil_append] at ew1
      have ew2 := passJump_exec jB1.seq_right ([], none, encodeFields [z, u_z, u_m] ++ blanks Mw1)
      simp only [fieldsCost, u_z, u_m, u_fm, fm, splitTargetLen, List.length_replicate] at htw1
      exact ⟨_, Mw1, findSplitStep_bound_aux cw kw z.length m W t1 t2 t3 t4 t5 (tw1 + 1)
        hm_z rfl ht1 ht2 ht3 ht4 ht5 (by omega),
        execComp he15 (execComp ew1 ew2)⟩
    · simp only [hlt, heq, ↓reduceIte, exits3_two] at he15 ⊢
      rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 3 2) _)] at he15
      obtain ⟨tw1, Mw1, htw1, ew1⟩ :=
        wipeFieldsIrred_exec [z, u_z, u_m] [u_fm, u_z] rfl rfl (jB2.seq_left (Or.inl (by decide))) [] M4
      rw [exits1_app, entry_of_pos (passJump_len_pos 0)] at ew1
      simp only [List.cons_append, List.nil_append] at ew1
      have ew2 := passJump_exec jB2.seq_right ([], none, encodeFields [z, u_z, u_m] ++ blanks Mw1)
      simp only [fieldsCost, u_z, u_m, u_fm, fm, splitTargetLen, List.length_replicate] at htw1
      exact ⟨_, Mw1, findSplitStep_bound_aux cw kw z.length m W t1 t2 t3 t4 t5 (tw1 + 1)
        hm_z rfl ht1 ht2 ht3 ht4 ht5 (by omega),
        execComp he15 (execComp ew1 ew2)⟩

attribute [irreducible] findSplitStep

/-- Loops `findSplitStep cw kw` from `m = 0` to locate the unique `m` satisfying `splitTargetLen cw kw m = |z|`. -/
def findSplitLoop (cw kw : Nat) : Block 2 :=
  loop2 (findSplitStep cw kw)

/-- `findSplitLoop cw kw` has positive state count. -/
theorem findSplitLoop_len_pos (cw kw : Nat) : 0 < (findSplitLoop cw kw).len :=
  findSplitStep_len_pos cw kw

private theorem findSplitLoop_from {p : Program} {cw : Nat} (hcw : 1 ≤ cw) (kw : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (findSplitLoop cw kw) p base exits)
    (z : Word) (m_star : Nat) (hm_star : m_star ≤ z.length)
    (hstar : splitTargetLen cw kw m_star = z.length) :
    ∀ (rem m : Nat), m + rem = m_star → ∀ M : Nat,
      ∃ tf M', tf ≤ (rem + 1) * (findSplitStepCost cw kw * (z.length + 10) ^ (2 * kw + 4)) ∧
        Executes (step p)
          (base, [], none, encodeFields [z, List.replicate z.length true, List.replicate m true] ++ blanks M)
          tf (exits 1, [], none,
            encodeFields [z, List.replicate z.length true, List.replicate m_star true] ++ blanks M')
  | 0, m, hm, M => by
      have hmeq : m = m_star := by omega
      subst hmeq
      have ib := loop2_body (findSplitStep_len_pos cw kw) h
      obtain ⟨tf, M', htf, hexf⟩ := findSplitStep_exec cw kw ib z m hm_star M
      simp only [hstar, Nat.lt_irrefl, ↓reduceIte, exits3_one] at hexf
      simpa only [Nat.zero_add, Nat.one_mul] using ⟨tf, M', htf, hexf⟩
  | rem + 1, m, hm, M => by
      have hlt_m : m < m_star := by omega
      have hlt_f : splitTargetLen cw kw m < z.length :=
        hstar ▸ splitTargetLen_strictMono hcw kw hlt_m
      have ib := loop2_body (findSplitStep_len_pos cw kw) h
      obtain ⟨t1, M1, ht1, hex1⟩ := findSplitStep_exec cw kw ib z m (by omega) M
      simp only [hlt_f, ↓reduceIte, exits3_two] at hex1
      obtain ⟨t2, M2, ht2, hex2⟩ :=
        findSplitLoop_from hcw kw h z m_star hm_star hstar rem (m + 1) (by omega) M1
      refine ⟨t1 + t2, M2, ?_, execComp hex1 hex2⟩
      rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ht1 ht2

/-- Given `z = x ++ w` with `|w| = cw * (|x| + 1)^kw` (`1 ≤ cw`), initializes `[z, 1^|z|, []]` and runs `findSplitLoop` to reach exit `1` with `[z, 1^|z|, 1^|x|]`. -/
theorem findSplitInitAndLoop_exec {p : Program} {cw : Nat} (hcw : 1 ≤ cw) (kw : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed ((pushFieldIrred 1).seq
      ((mapScanIrred 0 0 (fun _ => [true])).seq
        ((pushFieldIrred 2).seq (findSplitLoop cw kw)))) p base exits)
    (x w : Word) (hw : w.length = cw * (x.length + 1) ^ kw) (M : Nat) :
    let z := x ++ w
    let S := z.length + 10
    ∃ tf M', tf ≤ (findSplitStepCost cw kw + 50) * S ^ (2 * kw + 5) ∧
      Executes (step p) (base, [], none, encodeFields [z] ++ blanks M)
        tf (exits 1, [], none,
          encodeFields [z, List.replicate z.length true, List.replicate x.length true] ++ blanks M') := by
  dsimp only
  set z := x ++ w
  set S := z.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have j1 := h.seq_left (Or.inl (by decide))
  have j2 := h.seq_right.seq_left (Or.inl (by decide))
  have j3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j4 := h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [z] rfl j1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [] [] (fun _ => [true]) z [] rfl rfl j2 [] M1
  simp only [List.nil_append, flatMap_const_true] at e2
  set u_z := List.replicate z.length true
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec [z, u_z] rfl j3 [] M2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 0 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 2)] at e2
  rw [exits1_app, entry_of_pos (findSplitLoop_len_pos cw kw)] at e3
  simp only [List.cons_append, List.nil_append] at e1 e2 e3
  have hx_z : x.length ≤ z.length := by dsimp only [z]; simp
  have hstar : splitTargetLen cw kw x.length = z.length := by
    dsimp only [splitTargetLen, z]; simp [hw]; omega
  obtain ⟨t4, M4, ht4, e4⟩ := findSplitLoop_from hcw kw j4 z x.length hx_z hstar x.length 0
    (Nat.zero_add _) M3
  simp only [List.replicate_zero] at e4
  change t4 ≤ (x.length + 1) * (findSplitStepCost cw kw * S ^ (2 * kw + 4)) at ht4
  have htot : t1 + (t2 + (t3 + t4)) ≤ (findSplitStepCost cw kw + 50) * S ^ (2 * kw + 5) := by
    simp only [fieldsCost, u_z, List.length_replicate, List.length_nil,
      List.length_singleton, max_self] at ht1 ht2 ht3
    have ht123 : t1 + t2 + t3 ≤ 50 * S ^ (2 * kw + 5) := by
      have h2 : t2 ≤ 2 * 0 + S * (10 * S) :=
        Nat.le_trans ht2 (Nat.add_le_add_left
          (Nat.mul_le_mul (show z.length + 1 ≤ S by dsimp only [S]; omega)
            (show 2 * z.length + 2 * 0 + 2 * (0 + z.length * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 10 * S by
              dsimp only [S]; omega)) _)
      rw [mul_left_sq] at h2
      have hS2 : S ^ 2 ≤ S ^ (2 * kw + 5) := Nat.pow_le_pow_right hS1 (by omega)
      have hS1_p : S ≤ S ^ (2 * kw + 5) := by
        calc S = S ^ 1 := (Nat.pow_one S).symm
          _ ≤ S ^ (2 * kw + 5) := Nat.pow_le_pow_right hS1 (by omega)
      have : t1 + t3 ≤ 15 * S := by dsimp only [S]; omega
      omega
    have ht4' : t4 ≤ findSplitStepCost cw kw * S ^ (2 * kw + 5) := by
      have hm := Nat.le_trans ht4 (Nat.mul_le_mul_right _ (show x.length + 1 ≤ S by dsimp only [S]; omega))
      have hr : S * (findSplitStepCost cw kw * S ^ (2 * kw + 4)) =
          findSplitStepCost cw kw * S ^ (2 * kw + 5) := by
        rw [Nat.mul_left_comm, Nat.mul_comm S (S ^ (2 * kw + 4)), ← Nat.pow_succ]
      rwa [hr] at hm
    rw [Nat.add_mul]
    omega
  exact ⟨_, M4, htot, execComp e1 (execComp e2 (execComp e3 e4))⟩

/-- From `[z, 1^|z|, 1^|x|]` where `z = x ++ w`, slice `[z, 1^|z|, 1^|x|, w, 1^|x|, z, x, w]`. -/
def sliceXWBlock : Block 1 :=
  (pushFieldIrred 3).seq
    ((mapScanIrred 0 2 (fun b => [b])).seq
      ((acrossFields1_irred 2 dropSelfAtUnary).seq
        ((pushFieldIrred 4).seq
          ((mapScanIrred 2 1 (fun _ => [true])).seq
            ((pushFieldIrred 5).seq
              ((mapScanIrred 0 4 (fun b => [b])).seq
                ((pushFieldIrred 6).seq
                  ((acrossFields1_irred 4 takeFromAtUnary).seq
                    ((pushFieldIrred 7).seq
                      (mapScanIrred 3 3 (fun b => [b])))))))))))

/-- `sliceXWBlock` has positive state count. -/
theorem sliceXWBlock_len_pos : 0 < sliceXWBlock.len := by
  simp [sliceXWBlock, pushFieldIrred_len_pos]

private theorem sliceXW_bound_aux (z_len x_len w_len t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 : Nat)
    (hx_z : x_len ≤ z_len) (hw_z : w_len ≤ z_len)
    (ht1 : t1 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + 0))) + 2)
    (ht2 : t2 ≤ 2 * 0 + (z_len + 1) *
      (2 * z_len + 2 * (z_len + 2 + (x_len + 2 + 0)) + 2 * (0 + z_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht3 : t3 ≤ 2 * (z_len + 2 + (z_len + 2 + 0)) + 60 * (x_len + z_len + 10) ^ 3 + 1)
    (ht4 : t4 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + 0)))) + 2)
    (ht5 : t5 ≤ 2 * (z_len + 2 + (z_len + 2 + 0)) +
      (x_len + 1) * (2 * x_len + 2 * (w_len + 2 + 0) + 2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht6 : t6 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + 0))))) + 2)
    (ht7 : t7 ≤ 2 * 0 + (z_len + 1) *
      (2 * z_len + 2 * (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + 0)))) +
        2 * (0 + z_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht8 : t8 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (z_len + 2 + 0)))))) + 2)
    (ht9 : t9 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + 0)))) +
      80 * (x_len + z_len + 10) ^ 3 + 1)
    (ht10 : t10 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + 0))))))) + 2)
    (ht11 : t11 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + 0))) +
      (w_len + 1) * (2 * w_len + 2 * (x_len + 2 + (z_len + 2 + (x_len + 2 + 0))) +
        2 * (0 + w_len * (1 + 1)) + 3 * (1 + 1) + 16)) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + t11))))))))) ≤
      1300 * (z_len + 10) ^ 3 := by
  let S := z_len + 10; have hS_def : z_len + 10 = S := rfl
  change t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + t11))))))))) ≤ 1300 * S ^ 3
  have hS10 : 10 ≤ S := by clear * - hS_def; omega
  have hS1 : 1 ≤ S := by clear * - hS10; omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have hS_3 : S ≤ S ^ 3 := Nat.le_trans hS_sq hS2_3
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have hp3 := Nat.pow_le_pow_left (show x_len + z_len + 10 ≤ 2 * S by clear * - hx_z hS_def; omega) 3
  rw [Nat.mul_pow] at hp3
  have hlin : t1 + t4 + t6 + t8 + t10 ≤ 80 * S := by
    clear * - ht1 ht4 ht6 ht8 ht10 hx_z hw_z hS_def; omega
  have h2_b : t2 ≤ 15 * S ^ 2 :=
    lin_mul_sq_bound 0 1 15 hS_sq ht2 (by omega) (by clear * - hS_def; omega) (by clear * - hx_z hS_def; omega)
  have h5_b : t5 ≤ 20 * S ^ 2 :=
    lin_mul_sq_bound 4 1 16 hS_sq ht5 (by clear * - hS_def; omega) (by clear * - hx_z hS_def; omega)
      (by clear * - hx_z hw_z hS_def; omega)
  have h7_b : t7 ≤ 20 * S ^ 2 :=
    lin_mul_sq_bound 0 1 20 hS_sq ht7 (by omega) (by clear * - hS_def; omega) (by clear * - hx_z hw_z hS_def; omega)
  have h11_b : t11 ≤ 25 * S ^ 2 :=
    lin_mul_sq_bound 6 1 19 hS_sq ht11 (by clear * - hx_z hS_def; omega) (by clear * - hw_z hS_def; omega)
      (by clear * - hx_z hw_z hS_def; omega)
  have h3_b : t3 ≤ 490 * S ^ 3 := by clear * - ht3 hp3 hx_z hS_def hS_3 h1_3; omega
  have h9_b : t9 ≤ 650 * S ^ 3 := by clear * - ht9 hp3 hx_z hw_z hS_def hS_3 h1_3; omega
  clear * - hlin h2_b h5_b h7_b h11_b h3_b h9_b hS_3 hS2_3; omega

/-- Given `[z, 1^|z|, 1^|x|]` where `z = x ++ w`, slices out `x` and `w` into fields `6` and `7` in `O((|z| + 10)^3)` steps. -/
theorem sliceXWBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed sliceXWBlock p base exits) (x w : Word) (M : Nat) :
    let z := x ++ w
    let S := z.length + 10
    ∃ tf M', tf ≤ 1300 * S ^ 3 ∧
      Executes (step p)
        (base, [], none,
          encodeFields [z, List.replicate z.length true, List.replicate x.length true] ++ blanks M)
        tf (exits 0, [], none,
          encodeFields [z, List.replicate z.length true, List.replicate x.length true,
            w, List.replicate x.length true, z, x, w] ++ blanks M') := by
  dsimp only
  unfold sliceXWBlock at h
  have j1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have j2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j9 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j10 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j11 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  set z := x ++ w
  set u_z := List.replicate z.length true
  set u_x := List.replicate x.length true
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [z, u_z, u_x] rfl j1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [] [u_z, u_x] (fun b => [b]) z [] rfl rfl j2 [] M1
  simp only [List.nil_append, flatMap_singleton_id] at e2
  obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields1_irred_exec [z, u_z] j3
    (L := []) (R := encodeFields [u_x, z] ++ blanks M2)
    (P := fun R3 => ∃ M3, R3 = encodeFields [u_x, w] ++ blanks M3)
    (Bnd := 60 * (x.length + z.length + 10) ^ 3)
    (fun hiDr => by
      rw [entry_of_pos dropSelfAtUnary_len_pos]
      obtain ⟨tdr, M3, htdr, hexdr⟩ := dropSelfAtUnary_exec hiDr x.length z _ M2
      have hdr_eq : z.drop x.length = w := by dsimp only [z]; exact List.drop_left
      rw [hdr_eq] at hexdr
      exact ⟨tdr, _, htdr, ⟨M3, rfl⟩, hexdr⟩)
  have he3_in : encodeFields [z, u_z] ++ (encodeFields [u_x, z] ++ blanks M2) =
      encodeFields [z, u_z, u_x, z] ++ blanks M2 := by
    rw [← List.append_assoc, ← encodeFields_append]; rfl
  have he3_out : encodeFields [z, u_z] ++ (encodeFields [u_x, w] ++ blanks M3) =
      encodeFields [z, u_z, u_x, w] ++ blanks M3 := by
    rw [← List.append_assoc, ← encodeFields_append]; rfl
  rw [he3_in, he3_out] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec [z, u_z, u_x, w] rfl j4 [] M3
  obtain ⟨t5, M5, ht5, e5⟩ := mapScanIrred_exec [z, u_z] [w] (fun _ => [true]) u_x [] rfl rfl j5 [] M4
  have hux_fl : u_x.flatMap (fun _ => [true]) = u_x := by simp [u_x, flatMap_const_true]
  simp only [List.nil_append, hux_fl] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := pushFieldIrred_exec [z, u_z, u_x, w, u_x] rfl j6 [] M5
  obtain ⟨t7, M7, ht7, e7⟩ :=
    mapScanIrred_exec [] [u_z, u_x, w, u_x] (fun b => [b]) z [] rfl rfl j7 [] M6
  simp only [List.nil_append, flatMap_singleton_id] at e7
  obtain ⟨t8, M8, ht8, e8⟩ := pushFieldIrred_exec [z, u_z, u_x, w, u_x, z] rfl j8 [] M7
  obtain ⟨t9, R9, ht9, ⟨M9, rfl⟩, e9⟩ := acrossFields1_irred_exec [z, u_z, u_x, w] j9
    (L := []) (R := encodeFields [u_x, z, []] ++ blanks M8)
    (P := fun R9 => ∃ M9, R9 = encodeFields [u_x, z, x] ++ blanks M9)
    (Bnd := 80 * (x.length + z.length + 10) ^ 3)
    (fun hiTk => by
      rw [entry_of_pos takeFromAtUnary_len_pos]
      obtain ⟨ttk, M9, httk, hextk⟩ := takeFromAtUnary_exec hiTk x.length z _ M8
      have htk_eq : z.take x.length = x := by dsimp only [z]; exact List.take_left
      rw [htk_eq] at hextk
      exact ⟨ttk, _, httk, ⟨M9, rfl⟩, hextk⟩)
  have he9_in : encodeFields [z, u_z, u_x, w] ++ (encodeFields [u_x, z, []] ++ blanks M8) =
      encodeFields [z, u_z, u_x, w, u_x, z, []] ++ blanks M8 := by
    rw [← List.append_assoc, ← encodeFields_append]; rfl
  have he9_out : encodeFields [z, u_z, u_x, w] ++ (encodeFields [u_x, z, x] ++ blanks M9) =
      encodeFields [z, u_z, u_x, w, u_x, z, x] ++ blanks M9 := by
    rw [← List.append_assoc, ← encodeFields_append]; rfl
  rw [he9_in, he9_out] at e9
  obtain ⟨t10, M10, ht10, e10⟩ := pushFieldIrred_exec [z, u_z, u_x, w, u_x, z, x] rfl j10 [] M9
  obtain ⟨t11, M11, ht11, e11⟩ :=
    mapScanIrred_exec [z, u_z, u_x] [u_x, z, x] (fun b => [b]) w [] rfl rfl j11 [] M10
  simp only [List.nil_append, flatMap_singleton_id] at e11
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 2 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 2 _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 4)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 2 1 _)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 5)] at e5
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 4 _)] at e6
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 6)] at e7
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 4 _)] at e8
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 7)] at e9
  rw [exits1_app, entry_of_pos (mapScanIrred_len_pos 3 3 _)] at e10
  simp only [List.cons_append, List.nil_append, List.singleton_append] at e1 e2 e4 e5 e6
  simp only [List.cons_append, List.nil_append, List.singleton_append] at e7 e8 e10 e11
  simp only [fieldsCost, u_z, u_x, List.length_replicate, List.length_nil,
    List.length_singleton, max_self] at ht1 ht2 ht3 ht4 ht5 ht6
  simp only [fieldsCost, u_z, u_x, List.length_replicate, List.length_nil,
    List.length_singleton, max_self] at ht7 ht8 ht9 ht10 ht11
  exact ⟨_, M11, sliceXW_bound_aux z.length x.length w.length
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11
    (by dsimp only [z]; simp) (by dsimp only [z]; simp)
    ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5
      (execComp e6 (execComp e7 (execComp e8 (execComp e9 (execComp e10 e11)))))))))⟩

attribute [irreducible] sliceXWBlock

/-- Assemble `[pairProof x pf]` from `[z, 1^|z|, 1^|x|, w, 1^|x|, z, x, w, 1^L_pf, rest]` and drop prefixes. -/
def buildPairAfterParseBlock : Block 1 :=
  (pushFieldIrred 10).seq
    ((acrossFields1_irred 8 takeFromAtUnary).seq
      ((pushFieldIrred 11).seq
        ((mapScanIrred 2 8 (fun _ => [true])).seq
          ((appendConstIrred 11 [false]).seq
            ((mapScanIrred 6 4 (fun b => [b])).seq
              ((mapScanIrred 10 0 (fun b => [b])).seq
                (dropPrefixFields 11)))))))

/-- `buildPairAfterParseBlock` has positive state count. -/
theorem buildPairAfterParseBlock_len_pos : 0 < buildPairAfterParseBlock.len := by
  simp [buildPairAfterParseBlock, pushFieldIrred_len_pos]

private theorem buildPairAfterParse_bound_aux
    (z_len x_len w_len L_pf rest_len pf_len t1 t2 t3 t4 t5 t6 t7 t8 : Nat)
    (hx_z : x_len ≤ z_len) (hw_z : w_len ≤ z_len)
    (hL_z : L_pf ≤ z_len) (hr_z : rest_len ≤ z_len) (hpf_z : pf_len ≤ z_len)
    (ht1 : t1 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + 0)))))))))) + 2)
    (ht2 : t2 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + 0)))))))) +
      80 * (L_pf + rest_len + 10) ^ 3 + 1)
    (ht3 : t3 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0))))))))))) + 2)
    (ht4 : t4 ≤ 2 * (z_len + 2 + (z_len + 2 + 0)) +
      (x_len + 1) * (2 * x_len + 2 * (w_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 +
        (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0)))))))) +
        2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht5 : t5 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0))))))))))) +
      2 * x_len + 3 * 1 + 5)
    (ht6 : t6 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (z_len + 2 + 0)))))) +
      (x_len + 1) * (2 * x_len + 2 * (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0)))) +
        2 * ((x_len + 1) + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht7 : t7 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + 0)))))))))) +
      (pf_len + 1) * (2 * pf_len + 2 * 0 + 2 * ((2 * x_len + 1) + pf_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht8 : t8 ≤ 40 * ((z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0))))))))))) +
      (2 * x_len + pf_len + 1) + 10) ^ 3) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + t8)))))) ≤ 140000 * (z_len + 10) ^ 3 := by
  let S := z_len + 10; have hS_def : z_len + 10 = S := rfl
  change t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + t8)))))) ≤ 140000 * S ^ 3
  have hS10 : 10 ≤ S := by clear * - hS_def; omega
  have hS1 : 1 ≤ S := by clear * - hS10; omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have hS_3 : S ≤ S ^ 3 := Nat.le_trans hS_sq hS2_3
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have hp2 := Nat.pow_le_pow_left (show L_pf + rest_len + 10 ≤ 2 * S by clear * - hL_z hr_z hS_def; omega) 3
  rw [Nat.mul_pow] at hp2
  have hp8 := Nat.pow_le_pow_left
    (show (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (z_len + 2 +
        (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0))))))))))) +
      (2 * x_len + pf_len + 1) + 10 ≤ 15 * S by clear * - hx_z hw_z hL_z hr_z hpf_z hS_def; omega) 3
  rw [Nat.mul_pow] at hp8
  have hlin : t1 + t3 + t5 ≤ 100 * S := by
    clear * - ht1 ht3 ht5 hx_z hw_z hL_z hr_z hpf_z hS_def; omega
  have h4_b : t4 ≤ 40 * S ^ 2 :=
    lin_mul_sq_bound 10 1 30 hS_sq ht4 (by clear * - hS_def; omega) (by clear * - hx_z hS_def; omega)
      (by clear * - hx_z hw_z hL_z hr_z hpf_z hS_def; omega)
  have h6_b : t6 ≤ 40 * S ^ 2 :=
    lin_mul_sq_bound 15 1 25 hS_sq ht6 (by clear * - hx_z hw_z hS_def; omega) (by clear * - hx_z hS_def; omega)
      (by clear * - hx_z hw_z hL_z hr_z hpf_z hS_def; omega)
  have h7_b : t7 ≤ 40 * S ^ 2 :=
    lin_mul_sq_bound 25 1 15 hS_sq ht7 (by clear * - hx_z hw_z hL_z hr_z hS_def; omega) (by clear * - hpf_z hS_def; omega)
      (by clear * - hx_z hpf_z hS_def; omega)
  have h2_b : t2 ≤ 700 * S ^ 3 := by
    clear * - ht2 hp2 hx_z hw_z hL_z hr_z hS_def hS_3 h1_3; omega
  have h8_b : t8 ≤ 135000 * S ^ 3 := by
    have hm8 := Nat.mul_le_mul_left 40 hp8
    rw [← Nat.mul_assoc, show 40 * 15 ^ 3 = 135000 from rfl] at hm8
    exact Nat.le_trans ht8 hm8
  clear * - hlin h4_b h6_b h7_b h2_b h8_b hS_3 hS2_3; omega

/-- After `parseUnary w = some (L_pf, rest)`, extracts `pf = rest.take L_pf`, constructs `pairProof x pf`, and drops the scratch prefix to leave `[pairProof x pf]`. -/
theorem buildPairAfterParseBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed buildPairAfterParseBlock p base exits)
    (x w rest : Word) (L_pf : Nat)
    (hw_eq : w = List.replicate L_pf true ++ false :: rest) (M : Nat) :
    let z := x ++ w
    let pf := rest.take L_pf
    let S := z.length + 10
    ∃ tf M', tf ≤ 140000 * S ^ 3 ∧
      Executes (step p)
        (base, [], none,
          encodeFields [z, List.replicate z.length true, List.replicate x.length true,
            w, List.replicate x.length true, z, x, w, List.replicate L_pf true, rest] ++ blanks M)
        tf (exits 0, [], none, encodeFields [pairProof x pf] ++ blanks M') := by
  dsimp only
  unfold buildPairAfterParseBlock at h
  have j1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have j2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  set z := x ++ w
  set u_z := List.replicate z.length true
  set u_x := List.replicate x.length true
  set u_L := List.replicate L_pf true
  set pf := rest.take L_pf
  set pre8 : List Word := [z, u_z, u_x, w, u_x, z, x, w]
  set pre10 : List Word := [z, u_z, u_x, w, u_x, z, x, w, u_L, rest]
  set pre11 : List Word := [z, u_z, u_x, w, u_x, z, x, w, u_L, rest, pf]
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec pre10 rfl j1 [] M
  obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields1_irred_exec pre8 j2
    (L := []) (R := encodeFields [u_L, rest, []] ++ blanks M1)
    (P := fun R2 => ∃ M2, R2 = encodeFields [u_L, rest, pf] ++ blanks M2)
    (Bnd := 80 * (L_pf + rest.length + 10) ^ 3)
    (fun hiTk => by
      rw [entry_of_pos takeFromAtUnary_len_pos]
      obtain ⟨ttk, M2, httk, hextk⟩ := takeFromAtUnary_exec hiTk L_pf rest _ M1
      exact ⟨ttk, _, httk, ⟨M2, rfl⟩, hextk⟩)
  have he2_in : encodeFields pre8 ++ (encodeFields [u_L, rest, []] ++ blanks M1) =
      encodeFields (pre10 ++ [[]]) ++ blanks M1 := ef_app _ _ _
  have he2_out : encodeFields pre8 ++ (encodeFields [u_L, rest, pf] ++ blanks M2) =
      encodeFields pre11 ++ blanks M2 := ef_app _ _ _
  rw [he2_in, he2_out] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec pre11 rfl j3 [] M2
  obtain ⟨t4, M4, ht4, e4⟩ :=
    mapScanIrred_exec [z, u_z] [w, u_x, z, x, w, u_L, rest, pf] (fun _ => [true]) u_x [] rfl rfl j4 [] M3
  have hux_fl : u_x.flatMap (fun _ => [true]) = u_x := by simp [u_x, flatMap_const_true]
  simp only [List.nil_append, hux_fl] at e4
  have he4_in : [z, u_z] ++ u_x :: ([w, u_x, z, x, w, u_L, rest, pf] ++ [[]]) = pre11 ++ [[]] := rfl
  have he4_out : [z, u_z] ++ u_x :: ([w, u_x, z, x, w, u_L, rest, pf] ++ [u_x]) = pre11 ++ [u_x] := rfl
  rw [he4_in, he4_out] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := appendConstIrred_exec pre11 u_x [false] rfl j5 [] M4
  have hun_eq : u_x ++ [false] = unary x.length := rfl
  rw [hun_eq] at e5
  obtain ⟨t6, M6, ht6, e6⟩ :=
    mapScanIrred_exec [z, u_z, u_x, w, u_x, z] [w, u_L, rest, pf] (fun b => [b]) x (unary x.length)
      rfl rfl j6 [] M5
  simp only [flatMap_singleton_id] at e6
  have he6_in : [z, u_z, u_x, w, u_x, z] ++ x :: ([w, u_L, rest, pf] ++ [unary x.length]) =
      pre11 ++ [unary x.length] := rfl
  have he6_out : [z, u_z, u_x, w, u_x, z] ++ x :: ([w, u_L, rest, pf] ++ [unary x.length ++ x]) =
      pre11 ++ [unary x.length ++ x] := rfl
  rw [he6_in, he6_out] at e6
  obtain ⟨t7, M7, ht7, e7⟩ :=
    mapScanIrred_exec [z, u_z, u_x, w, u_x, z, x, w, u_L, rest] [] (fun b => [b]) pf
      (unary x.length ++ x) rfl rfl j7 [] M6
  simp only [flatMap_singleton_id] at e7
  have he7_in : [z, u_z, u_x, w, u_x, z, x, w, u_L, rest] ++ pf :: ([] ++ [unary x.length ++ x]) =
      pre11 ++ [unary x.length ++ x] := rfl
  have he7_out : [z, u_z, u_x, w, u_x, z, x, w, u_L, rest] ++ pf :: ([] ++ [unary x.length ++ x ++ pf]) =
      pre11 ++ [pairProof x pf] := rfl
  rw [he7_in, he7_out] at e7
  obtain ⟨t8, M8, ht8, e8⟩ := dropPrefixFields_exec 11 pre11 rfl (pairProof x pf) j8 M7
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 8 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 11)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 2 8 _)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 11 _)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 6 4 _)] at e5
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 10 0 _)] at e6
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 11)] at e7
  have hx_z : x.length ≤ z.length := by dsimp only [z]; simp
  have hw_z : w.length ≤ z.length := by dsimp only [z]; simp
  have hL_z : L_pf ≤ z.length := by
    have : L_pf ≤ w.length := by rw [hw_eq]; simp [u_L]
    omega
  have hr_z : rest.length ≤ z.length := by
    have : rest.length ≤ w.length := by rw [hw_eq]; simp [u_L]; omega
    omega
  have hpf_z : pf.length ≤ z.length := by
    have : pf.length ≤ rest.length := by simp [pf]
    omega
  have hun_len : (unary x.length).length = x.length + 1 := unary_length x.length
  have hunx_len : (unary x.length ++ x).length = 2 * x.length + 1 := by simp; omega
  have hpp_len : (pairProof x pf).length = 2 * x.length + pf.length + 1 := pairProof_length x pf
  simp only [pre8, pre10, pre11, fieldsCost, u_z, u_x, u_L, hun_len, hunx_len, hpp_len,
    List.length_replicate, List.length_nil, List.length_singleton, max_self] at ht1 ht2 ht3 ht4
  simp only [pre8, pre10, pre11, fieldsCost, u_z, u_x, u_L, hun_len, hunx_len, hpp_len,
    List.length_replicate, List.length_nil, List.length_singleton, max_self] at ht5 ht6 ht7 ht8
  exact ⟨_, M8, buildPairAfterParse_bound_aux z.length x.length w.length L_pf rest.length pf.length
    t1 t2 t3 t4 t5 t6 t7 t8 hx_z hw_z hL_z hr_z hpf_z
    ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 (execComp e7 e8))))))⟩

attribute [irreducible] buildPairAfterParseBlock

private theorem foldl_headerStep_s1 (xs acc : Word) :
    xs.foldl (streamFoldStep headerStep) (1, acc) = (1, acc) := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simpa [streamFoldStep, headerStep] using ih

private theorem foldl_headerStep_all_true (k : Nat) (acc : Word) :
    (List.replicate k true).foldl (streamFoldStep headerStep) (0, acc) =
      (0, acc ++ List.replicate k true) := by
  induction k generalizing acc with
  | zero => simp
  | succ k ih =>
      simpa [List.replicate_succ, streamFoldStep, headerStep, List.append_assoc] using
        ih (acc ++ [true])

private theorem foldl_headerStep_unary (n : Nat) (q acc : Word) :
    (List.replicate n true ++ false :: q).foldl (streamFoldStep headerStep) (0, acc) =
      (1, acc ++ List.replicate n true) := by
  induction n generalizing acc with
  | zero =>
      simp only [List.replicate_zero, List.nil_append, List.foldl_cons, streamFoldStep,
        headerStep, Fin.val_zero, ↓reduceIte, Bool.false_eq_true, List.append_nil]
      exact foldl_headerStep_s1 q acc
  | succ n ih =>
      simpa [List.replicate_succ, streamFoldStep, headerStep, List.append_assoc] using
        ih (acc ++ [true])

/-- 2-exit block that parses a leading unary run of `true` bits from field `0` at any tape position `L`, appending `1^n` and taking exit `1` iff a terminating `false` exists. -/
def headerGenBlock : Block 2 :=
  (pushFieldIrred 1).seq (streamTransduceWord headerStep 0)

/-- `headerGenBlock` has positive state count. -/
theorem headerGenBlock_len_pos : 0 < headerGenBlock.len := by
  simp [headerGenBlock, pushFieldIrred_len_pos]

/-- Execution of `headerGenBlock` on `[w]`: branches on `parseUnary w` in `O((|w| + 10)^2)` steps, appending `1^n` on exit `1` (`some (n, q)`) or `1^|w|` on exit `0` (`none`). -/
theorem headerGenBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed headerGenBlock p base exits) (w : Word) (L : List Symbol) (M : Nat) :
    let S := w.length + 10
    match parseUnary w with
    | none =>
        ∃ tf M', tf ≤ 40 * S ^ 2 ∧
          Executes (step p) (base, L, none, encodeFields [w] ++ blanks M)
            tf (exits 0, L, none, encodeFields [w, List.replicate w.length true] ++ blanks M')
    | some (n, q) =>
        w = List.replicate n true ++ false :: q ∧
        ∃ tf M', tf ≤ 40 * S ^ 2 ∧
          Executes (step p) (base, L, none, encodeFields [w] ++ blanks M)
            tf (exits 1, L, none, encodeFields [w, List.replicate n true] ++ blanks M') := by
  dsimp only
  generalize hS_def : w.length + 10 = S
  unfold headerGenBlock at h
  have i1 := h.seq_left (Or.inl (by decide))
  have i2 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [w] rfl i1 L M
  rw [exits1_app, entry_of_pos (by simp [streamTransduceWord])] at e1
  have hmB : ∀ (s : Fin 2) (b : Bool), (headerStep s b).2.length ≤ 1 := by
    intro s b; unfold headerStep; split <;> try cases b <;> simp
  obtain ⟨t2, M2, ht2, e2⟩ := streamTransduceWord_exec (by decide) headerStep [] hmB i2 w [] L M1
  have hex0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have htot : t1 + t2 ≤ 40 * S ^ 2 := by
    simp only [fieldsCost, List.length_nil] at ht1 ht2
    have h2 : t2 ≤ S * (10 * S) :=
      Nat.le_trans ht2 (Nat.mul_le_mul (by omega) (by omega))
    rw [mul_left_sq] at h2
    have hS_sq : S ≤ S ^ 2 := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  rcases hp : parseUnary w with _ | ⟨n, q⟩
  · have hw_rep := parseUnary_eq_none_replicate hp
    have hfl : w.foldl (streamFoldStep headerStep) (0, []) = (0, List.replicate w.length true) := by
      conv_lhs => rw [hw_rep]
      simpa using foldl_headerStep_all_true w.length []
    rw [hex0, hfl] at e2
    exact ⟨t1 + t2, M2, htot,
      by simpa only [List.cons_append, List.nil_append] using execComp e1 e2⟩
  · have hw_eq : w = List.replicate n true ++ false :: q := by
      simpa [unary] using parseUnary_sound hp
    have hfl : w.foldl (streamFoldStep headerStep) (0, []) = (1, List.replicate n true) := by
      rw [hw_eq]; simpa using foldl_headerStep_unary n q []
    rw [hex0, hfl] at e2
    exact ⟨hw_eq, t1 + t2, M2, htot,
      by simpa only [List.cons_append, List.nil_append] using execComp e1 e2⟩

attribute [irreducible] headerGenBlock

/-- Preprocess `z = x ++ w` (`w.length = cw * (x.length + 1) ^ kw`): exit `1` to reject when
`parseUnary w = none`, or exit `0` with `encodeFields [pairProof x (rest.take L_pf)] ++ blanks M'`
to chain into `V.prog` via `branchPreprocessProgram`. -/
def npPreprocessBlock (cw kw : Nat) : Block 2 :=
  ((pushFieldIrred 1).seq
    ((mapScanIrred 0 0 (fun _ => [true])).seq
      ((pushFieldIrred 2).seq (findSplitLoop cw kw)))).seq2
    (passJump 1)
    (sliceXWBlock.seq
      ((acrossFields2_irred 7 headerGenBlock).seq2
        (passJump 1)
        ((acrossFields2_irred 7 (tailAfterZeroBlock 1)).seq2
          (passJump 1)
          (buildPairAfterParseBlock.seq (passJump 0)))))

/-- `npPreprocessBlock cw kw` has positive state count. -/
theorem npPreprocessBlock_len_pos (cw kw : Nat) : 0 < (npPreprocessBlock cw kw).len := by
  simp [npPreprocessBlock, pushFieldIrred_len_pos]

/-- Constant factor in the polynomial step bound for `npPreprocessBlock cw kw`. -/
def npPreprocessCost (cw kw : Nat) : Nat :=
  (findSplitStepCost cw kw + 150000) * 10 ^ (2 * kw + 5)

/-- Full NP-to-verifier preprocessing on `z = x ++ w`: recovers `x` and `w`, parses `w` as `unary L_pf ++ rest`, and either rewrites the tape to `[pairProof x (rest.take L_pf)]` on exit `0` or rejects via exit `1`. -/
theorem npPreprocessBlock_exec {p : Program} {cw : Nat} (hcw : 1 ≤ cw) (kw : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (npPreprocessBlock cw kw) p base exits)
    (x w : Word) (hw : w.length = cw * (x.length + 1) ^ kw) :
    let z := x ++ w
    let K_p := 2 * kw + 5
    match parseUnary w with
    | none =>
        ∃ tf td, tf + 3 ≤ npPreprocessCost cw kw * (z.length + 1) ^ K_p ∧
          Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf (exits 1, td)
    | some (L_pf, rest) =>
        ∃ tf M', tf + 3 ≤ npPreprocessCost cw kw * (z.length + 1) ^ K_p ∧
          Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf
            (exits 0, [], none, encodeFields [pairProof x (rest.take L_pf)] ++ blanks M') := by
  dsimp only
  set z := x ++ w
  set S := z.length + 10
  set K_p := 2 * kw + 5
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have h3_Kp : S ^ 3 ≤ S ^ K_p := Nat.pow_le_pow_right hS1 (by dsimp only [K_p]; omega)
  have h2_Kp : S ^ 2 ≤ S ^ K_p := Nat.pow_le_pow_right hS1 (by dsimp only [K_p]; omega)
  have h1_Kp : 1 ≤ S ^ K_p := Nat.one_le_pow K_p S hS1
  have hscale : ∀ A : Nat, A * S ^ K_p ≤ A * 10 ^ K_p * (z.length + 1) ^ K_p := by
    intro A
    have hp := Nat.pow_le_pow_left (show S ≤ 10 * (z.length + 1) by dsimp only [S]; omega) K_p
    have hm := Nat.mul_le_mul_left A hp
    rwa [mul_pow_const] at hm
  unfold npPreprocessBlock at h
  obtain ⟨iFind, _, iAfterFind⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have iSl := iAfterFind.seq_left (Or.inl (by decide))
  obtain ⟨iHdr, iRej1, iAfterHdr⟩ := iAfterFind.seq_right.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
  obtain ⟨iTail, _, iBuild⟩ := iAfterHdr.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
  obtain ⟨t1, M1, ht1, e1⟩ := findSplitInitAndLoop_exec hcw kw iFind x w hw 0
  change t1 ≤ (findSplitStepCost cw kw + 50) * S ^ K_p at ht1
  rw [exits2_one, entry_of_pos (Nat.add_pos_left sliceXWBlock_len_pos _)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := sliceXWBlock_exec iSl x w M1
  change t2 ≤ 1300 * S ^ 3 at ht2
  rw [exits1_app, entry_of_pos (by simp [acrossFields2_irred_len_pos])] at e2
  set pre7 : List Word := [z, List.replicate z.length true, List.replicate x.length true,
    w, List.replicate x.length true, z, x]
  have hw_z : w.length ≤ z.length := by dsimp only [z]; simp only [List.length_append, Nat.le_add_left]
  have hpre7_fc : fieldsCost pre7 ≤ 9 * S := by
    simp only [pre7, fieldsCost, List.length_replicate]
    have : x.length ≤ z.length := by dsimp only [z]; simp only [List.length_append, Nat.le_add_right]
    dsimp only [S]; omega
  have hS_3 : S ≤ S ^ 3 := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hS2_3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  rcases hp : parseUnary w with _ | ⟨L_pf, rest⟩
  · obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields2_irred_exec pre7 iHdr
      (L := []) (R := encodeFields [w] ++ blanks M2)
      (P := fun R3 => ∃ M3, R3 = encodeFields [w, List.replicate w.length true] ++ blanks M3)
      (Bnd := 40 * (w.length + 10) ^ 2)
      (ei := 0)
      (fun hiH => by
        have hh := headerGenBlock_exec hiH w (leftStack pre7 []) M2
        simp only [hp] at hh
        obtain ⟨th, M3, hth, hexh⟩ := hh
        exact ⟨th, _, hth, ⟨M3, rfl⟩, hexh⟩)
    have he3_in : encodeFields pre7 ++ (encodeFields [w] ++ blanks M2) =
        encodeFields [z, List.replicate z.length true, List.replicate x.length true,
          w, List.replicate x.length true, z, x, w] ++ blanks M2 := ef_app _ _ _
    rw [he3_in, exits2_zero, entry_of_pos (passJump_len_pos 1)] at e3
    have ht3_b : t3 ≤ 200 * S ^ 3 := by
      have hp2 := Nat.pow_le_pow_left (show w.length + 10 ≤ S by dsimp only [S]; omega) 2
      omega
    have ht_all : (t1 + (t2 + (t3 + 1))) + 3 ≤ npPreprocessCost cw kw * (z.length + 1) ^ K_p := by
      have h1 : (t1 + (t2 + (t3 + 1))) + 3 ≤ (findSplitStepCost cw kw + 150000) * S ^ K_p := by
        have m3 := Nat.mul_le_mul_left 2000 h3_Kp
        rw [Nat.add_mul] at ht1 ⊢
        omega
      exact Nat.le_trans h1 (hscale _)
    exact ⟨t1 + (t2 + (t3 + 1)), _, ht_all,
      execComp e1 (execComp e2 (execComp e3 (passJump_exec iRej1 _)))⟩
  · have hw_eq : w = List.replicate L_pf true ++ false :: rest := by
      simpa [unary] using parseUnary_sound hp
    obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields2_irred_exec pre7 iHdr
      (L := []) (R := encodeFields [w] ++ blanks M2)
      (P := fun R3 => ∃ M3, R3 = encodeFields [w, List.replicate L_pf true] ++ blanks M3)
      (Bnd := 40 * (w.length + 10) ^ 2)
      (ei := 1)
      (fun hiH => by
        have hh := headerGenBlock_exec hiH w (leftStack pre7 []) M2
        simp only [hp] at hh
        obtain ⟨_, th, M3, hth, hexh⟩ := hh
        exact ⟨th, _, hth, ⟨M3, rfl⟩, hexh⟩)
    have he3_in : encodeFields pre7 ++ (encodeFields [w] ++ blanks M2) =
        encodeFields [z, List.replicate z.length true, List.replicate x.length true,
          w, List.replicate x.length true, z, x, w] ++ blanks M2 := ef_app _ _ _
    rw [he3_in, exits2_one, entry_of_pos (by simp [acrossFields2_irred_len_pos])] at e3
    obtain ⟨t4, R4, ht4, ⟨M4, rfl⟩, e4⟩ := acrossFields2_irred_exec pre7 iTail
      (L := []) (R := encodeFields [w, List.replicate L_pf true] ++ blanks M3)
      (P := fun R4 => ∃ M4, R4 = encodeFields [w, List.replicate L_pf true, rest] ++ blanks M4)
      (Bnd := 40 * (w.length + (L_pf + 2 + 0) + 10) ^ 2)
      (ei := 1)
      (fun hiTl => by
        have htl := tailAfterZeroBlock_any_exec [List.replicate L_pf true] rfl hiTl w (leftStack pre7 []) M3
        simp only [hp] at htl
        obtain ⟨_, ttl, M4, httl, hextl⟩ := htl
        simp only [fieldsCost, List.length_replicate, List.singleton_append] at httl hextl
        exact ⟨ttl, _, httl, ⟨M4, rfl⟩, hextl⟩)
    have he4_out : encodeFields pre7 ++ (encodeFields [w, List.replicate L_pf true, rest] ++ blanks M4) =
        encodeFields [z, List.replicate z.length true, List.replicate x.length true,
          w, List.replicate x.length true, z, x, w, List.replicate L_pf true, rest] ++ blanks M4 := ef_app _ _ _
    rw [he4_out, exits2_one, entry_of_pos (Nat.add_pos_left buildPairAfterParseBlock_len_pos _)] at e4
    obtain ⟨t5, M5, ht5, e5⟩ :=
      buildPairAfterParseBlock_exec (iBuild.seq_left (Or.inl Nat.zero_lt_two)) x w rest L_pf hw_eq M4
    change t5 ≤ 140000 * S ^ 3 at ht5
    rw [exits1_app, entry_of_pos (passJump_len_pos 0)] at e5
    have e6 := passJump_exec iBuild.seq_right ([], none, encodeFields [pairProof x (rest.take L_pf)] ++ blanks M5)
    have ht34_b : t3 + t4 ≤ 500 * S ^ 3 := by
      have hL_w : L_pf ≤ w.length := by rw [hw_eq]; simp only [List.length_append, List.length_replicate, List.length_cons]; omega
      have hp3 := Nat.pow_le_pow_left (show w.length + 10 ≤ S by dsimp only [S]; omega) 2
      have hp4 := Nat.pow_le_pow_left (show w.length + (L_pf + 2 + 0) + 10 ≤ 2 * S by dsimp only [S]; omega) 2
      rw [Nat.mul_pow] at hp4
      omega
    have ht_all : (t1 + (t2 + (t3 + (t4 + (t5 + 1))))) + 3 ≤
        npPreprocessCost cw kw * (z.length + 1) ^ K_p := by
      have h1 : (t1 + (t2 + (t3 + (t4 + (t5 + 1))))) + 3 ≤
          (findSplitStepCost cw kw + 150000) * S ^ K_p := by
        have m3 := Nat.mul_le_mul_left 145000 h3_Kp
        rw [Nat.add_mul] at ht1 ⊢
        omega
      exact Nat.le_trans h1 (hscale _)
    exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + 1)))), M5, ht_all,
      execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))⟩

attribute [irreducible] npPreprocessBlock

/-- Converse Cook–Reckhow reduction: any `ClockedVerifierFor L` with `PolyBoundedFor V`
places `L` into `SATCertificate.InNP`. -/
theorem exists_polyBounded_verifier_imp_inNP {L : Word → Bool}
    (hV : ∃ V : ClockedVerifierFor L, PolyBoundedFor V) :
    SATCertificate.InNP L := by
  obtain ⟨V, cp, kp, hpoly⟩ := hV
  set cw := 2 * cp + 2
  set kw := kp
  have hcw1 : 1 ≤ cw := by dsimp only [cw]; omega
  set K_p := 2 * kw + 5
  set K_tot := max (K_p + kp * K_p) (V.k + kp * V.k)
  set C_pre := npPreprocessCost cw kw * (cw + 1) ^ K_p
  set C_ver := V.c * (3 * (cw + 1)) ^ V.k
  set ct := C_pre + C_ver + 10
  set p_np := branchPreprocessProgram (npPreprocessBlock cw kw) V.prog
  refine ⟨p_np, cw, kw, ct, K_tot, fun x => ?_⟩
  have hlen_z : ∀ {w : Word}, w.length = cw * (x.length + 1) ^ kw →
      (x ++ w).length + 1 ≤ (cw + 1) * (x.length + 1) ^ (kw + 1) := by
    intro w hw
    have h1_kw : (x.length + 1) ^ 1 ≤ (x.length + 1) ^ (kw + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hkw_1 : (x.length + 1) ^ kw ≤ (x.length + 1) ^ (kw + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_one] at h1_kw
    have m1 := Nat.mul_le_mul_left cw hkw_1
    simp only [List.length_append, hw, Nat.add_mul, Nat.one_mul]
    omega
  -- Wait: `(kw + 1) * K_p` vs `K_p + kp * K_p`: since `kw = kp`, `(kw + 1) * K_p = K_p + kp * K_p`!
  have hpre_fuel : ∀ {w : Word}, w.length = cw * (x.length + 1) ^ kw →
      npPreprocessCost cw kw * ((x ++ w).length + 1) ^ K_p ≤
        C_pre * (x.length + 1) ^ K_tot := by
    intro w hw
    have hp := Nat.pow_le_pow_left (hlen_z hw) K_p
    rw [Nat.mul_pow, ← Nat.pow_mul,
      show (kw + 1) * K_p = K_p + kp * K_p by dsimp only [kw]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]] at hp
    have hK := Nat.pow_le_pow_right (show 1 ≤ x.length + 1 by omega)
      (Nat.le_max_left (K_p + kp * K_p) (V.k + kp * V.k))
    have hp' := Nat.le_trans hp (Nat.mul_le_mul_left _ hK)
    have hm := Nat.mul_le_mul_left (npPreprocessCost cw kw) hp'
    rwa [← Nat.mul_assoc] at hm
  have hver_fuel : ∀ {w pf : Word}, w.length = cw * (x.length + 1) ^ kw →
      pf.length ≤ w.length →
      V.c * ((pairProof x pf).length + 1) ^ V.k ≤ C_ver * (x.length + 1) ^ K_tot := by
    intro w pf hw hpf_w
    have hpp : (pairProof x pf).length + 1 ≤ 3 * ((x ++ w).length + 1) := by
      simp [pairProof_length]; omega
    have hpp' : (pairProof x pf).length + 1 ≤ (3 * (cw + 1)) * (x.length + 1) ^ (kw + 1) := by
      calc (pairProof x pf).length + 1 ≤ 3 * ((x ++ w).length + 1) := hpp
        _ ≤ 3 * ((cw + 1) * (x.length + 1) ^ (kw + 1)) := Nat.mul_le_mul_left 3 (hlen_z hw)
        _ = (3 * (cw + 1)) * (x.length + 1) ^ (kw + 1) := (Nat.mul_assoc _ _ _).symm
    have hp := Nat.pow_le_pow_left hpp' V.k
    rw [Nat.mul_pow, ← Nat.pow_mul,
      show (kw + 1) * V.k = V.k + kp * V.k by dsimp only [kw]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]] at hp
    have hK := Nat.pow_le_pow_right (show 1 ≤ x.length + 1 by omega)
      (Nat.le_max_right (K_p + kp * K_p) (V.k + kp * V.k))
    have hp' := Nat.le_trans hp (Nat.mul_le_mul_left _ hK)
    have hm := Nat.mul_le_mul_left V.c hp'
    rwa [← Nat.mul_assoc] at hm
  constructor
  · intro hx
    obtain ⟨pf, hpf_len, hacc⟩ := hpoly x hx
    have h1_kp : 1 ≤ (x.length + 1) ^ kp := Nat.one_le_pow kp (x.length + 1) (by omega)
    have hfit : 2 * pf.length + 1 ≤ cw * (x.length + 1) ^ kw := by
      dsimp only [cw, kw] at hpf_len ⊢
      rw [Nat.add_mul, Nat.mul_assoc 2 cp]
      omega
    set pad := cw * (x.length + 1) ^ kw - (2 * pf.length + 1)
    set rest := pf ++ List.replicate pad false
    set w := unary pf.length ++ rest
    have hw_len : w.length = cw * (x.length + 1) ^ kw := by
      simp [w, rest, pad]; omega
    refine ⟨w, hw_len, ?_⟩
    have hp_w : parseUnary w = some (pf.length, rest) := parseUnary_append pf.length rest
    have htake : rest.take pf.length = pf := by dsimp only [rest]; exact List.take_left
    have hev_V := (V.accepts_eq_true_iff x pf).mp hacc
    have hpre_b := hpre_fuel hw_len
    have hver_b := hver_fuel hw_len (pf := pf) (by simp [w, rest]; omega)
    set T_tot := ct * (x.length + 1) ^ K_tot
    have hsum_T : npPreprocessCost cw kw * ((x ++ w).length + 1) ^ K_p +
        V.c * ((pairProof x pf).length + 1) ^ V.k ≤ T_tot := by
      dsimp only [T_tot, ct]
      rw [Nat.add_mul, Nat.add_mul]
      omega
    exact branchPreprocess_exit0 (npPreprocessBlock_len_pos cw kw) V.prog
      (x := x ++ w) (y := pairProof x pf)
      (t₁ := V.c * ((pairProof x pf).length + 1) ^ V.k) (fuel := T_tot)
      (fun hi => by
        have hrun := npPreprocessBlock_exec hcw1 kw hi x w hw_len
        simp only [hp_w, htake] at hrun
        obtain ⟨tf, M', htf, hexf⟩ := hrun
        change tf + 3 ≤ npPreprocessCost cw kw * ((x ++ w).length + 1) ^ K_p at htf
        exact ⟨tf, M', by omega, hexf⟩)
      hev_V
  · rintro ⟨w, hw_len, hev_np⟩
    set T_tot := ct * (x.length + 1) ^ K_tot
    have hpre_b := hpre_fuel hw_len
    have h1_Kt : 1 ≤ (x.length + 1) ^ K_tot := Nat.one_le_pow K_tot (x.length + 1) (by omega)
    rcases hp_w : parseUnary w with _ | ⟨L_pf, rest⟩
    · have hfalse : evaluate p_np (x ++ w) T_tot = some false :=
        branchPreprocess_exit1 (npPreprocessBlock_len_pos cw kw) V.prog
          (x := x ++ w) (fuel := T_tot)
          (fun hi => by
            have hrun := npPreprocessBlock_exec hcw1 kw hi x w hw_len
            simp only [hp_w] at hrun
            obtain ⟨tf, td, htf, hexf⟩ := hrun
            change tf + 3 ≤ npPreprocessCost cw kw * ((x ++ w).length + 1) ^ K_p at htf
            have : npPreprocessCost cw kw * ((x ++ w).length + 1) ^ K_p ≤ T_tot := by
              dsimp only [T_tot, ct]; rw [Nat.add_mul, Nat.add_mul]; omega
            exact ⟨tf, td, by omega, hexf⟩)
      rw [hfalse] at hev_np
      cases hev_np
    · set pf := rest.take L_pf
      have hpf_w : pf.length ≤ w.length := by
        have hw_eq := parseUnary_sound hp_w
        have h1 : pf.length ≤ rest.length := by simp [pf]
        have h2 : rest.length ≤ w.length := by rw [hw_eq]; simp
        omega
      have hver_b := hver_fuel hw_len hpf_w
      obtain ⟨b_v, hbv⟩ := V.total (pairProof x pf)
      have hsum_T : npPreprocessCost cw kw * ((x ++ w).length + 1) ^ K_p +
          V.c * ((pairProof x pf).length + 1) ^ V.k ≤ T_tot := by
        dsimp only [T_tot, ct]; rw [Nat.add_mul, Nat.add_mul]; omega
      have hsim : evaluate p_np (x ++ w) T_tot = some b_v :=
        branchPreprocess_exit0 (npPreprocessBlock_len_pos cw kw) V.prog
          (x := x ++ w) (y := pairProof x pf)
          (t₁ := V.c * ((pairProof x pf).length + 1) ^ V.k) (fuel := T_tot)
          (fun hi => by
            have hrun := npPreprocessBlock_exec hcw1 kw hi x w hw_len
            simp only [hp_w] at hrun
            obtain ⟨tf, M', htf, hexf⟩ := hrun
            change tf + 3 ≤ npPreprocessCost cw kw * ((x ++ w).length + 1) ^ K_p at htf
            exact ⟨tf, M', by omega, hexf⟩)
          hbv
      rw [hsim] at hev_np
      injection hev_np with hbeq
      subst hbeq
      exact V.sound x pf hbv

/-- General Cook–Reckhow Theorem on `BinaryMachine`: a word language `L` belongs to
`SATCertificate.InNP` iff it admits a polynomial-time `ClockedVerifierFor L` with
polynomial-size proofs (`PolyBoundedFor V`). -/
theorem inNP_iff_exists_polyBounded_verifier (L : Word → Bool) :
    SATCertificate.InNP L ↔ ∃ V : ClockedVerifierFor L, PolyBoundedFor V :=
  ⟨inNP_imp_exists_polyBounded_verifier, exists_polyBounded_verifier_imp_inNP⟩

/-- **Cook–Reckhow Theorem for `coSatWord`:** `coSatWord ∈ InNP` iff there exists
a `CookReckhowVerifier` with `PolyBoundedProofs`. -/
theorem inNP_coSatWord_iff_exists_polyBounded_verifier :
    SATCertificate.InNP coSatWord ↔ ∃ V : CookReckhowVerifier, PolyBoundedProofs V :=
  inNP_iff_exists_polyBounded_verifier coSatWord

/-- **Cook–Reckhow Theorem for `unSatWord`:** `unSatWord ∈ InNP` iff there exists
a `CookReckhowSystem` with `PolyBoundedFor`. -/
theorem inNP_unSatWord_iff_polyBounded_proofSystem :
    SATCertificate.InNP unSatWord ↔ ∃ S : CookReckhowSystem, PolyBoundedFor S :=
  inNP_iff_exists_polyBounded_verifier unSatWord

/-! ### Equivalence of `unSatWord` and `coSatWord` Proof Systems, `InNP satWord`, and Complement Closure -/

private theorem decodeFormula_eq_none_of_parseUnary_none {xs : Word} (h : parseUnary xs = none) :
    decodeFormula xs = none := by
  simp [decodeFormula, h]

/-- Position-independent `Block 2` checking `(decodeFormula xs).isSome` at any left-tape prefix `L`, combining `headerGenBlock` and `verifyFormulaBlock 0`. -/
def isWellFormedGenBlock : Block 2 :=
  headerGenBlock.seq2
    (passJump 0)
    (seq3 (verifyFormulaBlock 0)
      (passJump 0)
      (passJump 1)
      (passJump 1))

/-- `isWellFormedGenBlock` has positive state count. -/
theorem isWellFormedGenBlock_len_pos : 0 < isWellFormedGenBlock.len := by
  simp [isWellFormedGenBlock, headerGenBlock_len_pos]

/-- Execution of `isWellFormedGenBlock` at arbitrary left prefix `L`: branches to exit `1` iff `(decodeFormula xs).isSome`, leaving `[xs, w_aux]` in `O((|xs| + 10)^3)` steps. -/
theorem isWellFormedGenBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed isWellFormedGenBlock p base exits) (xs : Word) (L : List Symbol) (M : Nat) :
    ∃ t w_aux M', w_aux.length ≤ xs.length ∧ t ≤ 4500 * (xs.length + 10) ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [xs] ++ blanks M)
        t (exits (if (decodeFormula xs).isSome then 1 else 0), L, none,
          encodeFields [xs, w_aux] ++ blanks M') := by
  generalize hS_def : xs.length + 10 = S
  have hS1 : 1 ≤ S := by omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  unfold isWellFormedGenBlock at h
  obtain ⟨iHdr, iP0, iVerSeq⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨iVer, iV0, iV1, iV2⟩ := seq3_parts iVerSeq
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have hhdr := headerGenBlock_exec iHdr xs L M
  rcases hp : parseUnary xs with _ | ⟨n, body⟩
  · simp only [hp] at hhdr
    obtain ⟨t1, M1, ht1, e1⟩ := hhdr
    rw [hS_def] at ht1
    have hdec := decodeFormula_eq_none_of_parseUnary_none hp
    simp only [hdec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [exits2_zero, entry_of_pos (passJump_len_pos 0)] at e1
    exact ⟨t1 + 1, List.replicate xs.length true, M1, by simp, by omega,
      execComp e1 (passJump_exec iP0 _)⟩
  · simp only [hp] at hhdr
    obtain ⟨hxs_eq, t1, M1, ht1, e1⟩ := hhdr
    rw [hS_def] at ht1
    have hn_le : n ≤ xs.length := by rw [hxs_eq]; simp
    have hp_v : 0 < (seq3 (verifyFormulaBlock 0)
        (passJump (0 : Fin 2)) (passJump (1 : Fin 2)) (passJump (1 : Fin 2))).len := by
      have := verifyFormulaBlock_len_pos 0; simp only [seq3_len]; omega
    rw [exits2_one, entry_of_pos hp_v] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := verifyFormulaBlock_exec [] iVer body (List.replicate n true) L M1
    simp only [List.length_replicate, List.nil_append] at e2 ht2
    rw [← hxs_eq] at e2 ht2
    have ht2_b : t2 ≤ 4000 * S ^ 3 := by
      simp only [fieldsCost] at ht2
      have hp3 := Nat.pow_le_pow_left (show xs.length + 0 + n + 10 ≤ 2 * S by omega) 3
      rw [Nat.mul_pow] at hp3
      omega
    rcases hdec : decodeFormula xs with _ | ⟨ar, f⟩
    · simp only [hdec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, optBoolExit,
        exits3_zero] at e2 ⊢
      rw [entry_of_pos (passJump_len_pos 0)] at e2
      exact ⟨t1 + (t2 + 1), List.replicate n true, M2, by simpa using hn_le, by omega,
        execComp e1 (execComp e2 (passJump_exec iV0 _))⟩
    · simp only [hdec, Option.isSome_some, ↓reduceIte] at e2 ⊢
      cases hev : f.eval (fun i => (PNP.BinaryCounter.value (List.replicate n true)).testBit i.val)
      · simp only [hev, optBoolExit, exits3_one] at e2
        rw [entry_of_pos (passJump_len_pos 1)] at e2
        exact ⟨t1 + (t2 + 1), List.replicate n true, M2, by simpa using hn_le, by omega,
          execComp e1 (execComp e2 (passJump_exec iV1 _))⟩
      · simp only [hev, optBoolExit, exits3_two] at e2
        rw [entry_of_pos (passJump_len_pos 1)] at e2
        exact ⟨t1 + (t2 + 1), List.replicate n true, M2, by simpa using hn_le, by omega,
          execComp e1 (execComp e2 (passJump_exec iV2 _))⟩

attribute [irreducible] isWellFormedGenBlock

/-- Unpack `z`: if `z = pairProof x pf` with `(decodeFormula x).isSome = true`, restore
`encodeFields [z] ++ blanks M'` and exit `0`; otherwise exit `1`. -/
def checkWellFormedKeepZBlock : Block 2 :=
  unpackPairBlock.seq2
    (passJump 1)
    ((acrossFields2_irred 3 isWellFormedGenBlock).seq2
      (passJump 1)
      ((wipeFieldsIrred 1 4).seq (passJump 0)))

/-- `checkWellFormedKeepZBlock` has positive state count. -/
theorem checkWellFormedKeepZBlock_len_pos : 0 < checkWellFormedKeepZBlock.len := by
  simp [checkWellFormedKeepZBlock, unpackPairBlock_len_pos]

/-- Checks that `z` unpacks to `(x, pf)` with `(decodeFormula x).isSome`; restores `[z]` on exit `0` when valid and routes to exit `1` otherwise. -/
theorem checkWellFormedKeepZBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed checkWellFormedKeepZBlock p base exits) (z : Word) :
    let ok : Bool :=
      match unpackPairProof z with
      | none => false
      | some (x, _) => (decodeFormula x).isSome
    ∃ tf, tf + 3 ≤ 6000000 * (z.length + 1) ^ 3 ∧
      (if ok then
        ∃ M', Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0)
          tf (exits 0, [], none, encodeFields [z] ++ blanks M')
      else
        ∃ td, Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0)
          tf (exits 1, td)) := by
  dsimp only
  set S := z.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have hS_3 : S ≤ S ^ 3 := Nat.le_trans hS_sq hS2_3
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have hscale : 5600 * S ^ 3 ≤ 6000000 * (z.length + 1) ^ 3 := by
    have hp := Nat.pow_le_pow_left (show S ≤ 10 * (z.length + 1) by dsimp only [S]; omega) 3
    rw [Nat.mul_pow] at hp
    have hm := Nat.mul_le_mul_left 5600 hp
    rw [← Nat.mul_assoc] at hm
    omega
  unfold checkWellFormedKeepZBlock at h
  obtain ⟨iUnp, iP1a, iAfterUnp⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨iWf, iP1b, iWipe⟩ := iAfterUnp.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hunp := unpackPairBlock_exec iUnp z 0
  rcases hu : unpackPairProof z with _ | ⟨x, pf⟩
  · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hunp ⊢
    obtain ⟨t1, RF1, ht1, e1⟩ := hunp
    change t1 ≤ 950 * S ^ 3 at ht1
    rw [exits2_zero, entry_of_pos (passJump_len_pos 1)] at e1
    exact ⟨t1 + 1, by omega, ⟨_, execComp e1 (passJump_exec iP1a _)⟩⟩
  · simp only [hu] at hunp ⊢
    obtain ⟨hz_eq, t1, M1, ht1, e1⟩ := hunp
    change t1 ≤ 950 * S ^ 3 at ht1
    have hx_z : x.length ≤ z.length := by rw [hz_eq]; simp; omega
    have hq_z : (x ++ pf).length ≤ z.length := by rw [hz_eq]; simp; omega
    rw [exits2_one, entry_of_pos (by simp [acrossFields2_irred_len_pos])] at e1
    set pre3 : List Word := [z, List.replicate x.length true, x ++ pf]
    obtain ⟨t2, R2, ht2, ⟨w_aux, M2, hw_len, rfl⟩, e2⟩ := acrossFields2_irred_exec pre3 iWf
      (L := []) (R := encodeFields [x] ++ blanks M1)
      (P := fun R2 => ∃ w_aux M2, w_aux.length ≤ x.length ∧ R2 = encodeFields [x, w_aux] ++ blanks M2)
      (Bnd := 4500 * (x.length + 10) ^ 3)
      (ei := if (decodeFormula x).isSome then 1 else 0)
      (fun hiG => by
        obtain ⟨tg, w_aux, M2, hw_len, htg, hexg⟩ := isWellFormedGenBlock_exec hiG x (leftStack pre3 []) M1
        exact ⟨tg, _, htg, ⟨w_aux, M2, hw_len, rfl⟩, hexg⟩)
    have he2_in : encodeFields pre3 ++ (encodeFields [x] ++ blanks M1) =
        encodeFields [z, List.replicate x.length true, x ++ pf, x] ++ blanks M1 := by
      rw [← List.append_assoc, ← encodeFields_append]; rfl
    have he2_out : encodeFields pre3 ++ (encodeFields [x, w_aux] ++ blanks M2) =
        encodeFields [z, List.replicate x.length true, x ++ pf, x, w_aux] ++ blanks M2 := by
      rw [← List.append_assoc, ← encodeFields_append]; rfl
    rw [he2_in, he2_out] at e2
    have ht2_b : t2 ≤ 4550 * S ^ 3 := by
      simp only [pre3, fieldsCost, List.length_replicate] at ht2
      have hp3 := Nat.pow_le_pow_left (show x.length + 10 ≤ S by dsimp only [S]; omega) 3
      omega
    by_cases hwf : (decodeFormula x).isSome = true
    · simp only [hwf, ↓reduceIte, exits2_one] at e2 ⊢
      rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 1 4) _)] at e2
      obtain ⟨tw, Mw, htw, ew⟩ :=
        wipeFieldsIrred_exec [z] [List.replicate x.length true, x ++ pf, x, w_aux] rfl rfl
          (iWipe.seq_left (Or.inl (by decide))) [] M2
      rw [exits1_app, entry_of_pos (passJump_len_pos 0)] at ew
      simp only [List.cons_append, List.nil_append] at ew
      have ep := passJump_exec iWipe.seq_right ([], none, encodeFields [z] ++ blanks Mw)
      have htw_b : tw + 1 ≤ 50 * S ^ 3 := by
        simp only [fieldsCost, List.length_replicate] at htw
        have : tw + 1 ≤ 20 * S := by dsimp only [S]; omega
        omega
      exact ⟨t1 + (t2 + (tw + 1)), by omega, ⟨Mw, execComp e1 (execComp e2 (execComp ew ep))⟩⟩
    · have hwf_f : (decodeFormula x).isSome = false := Bool.eq_false_iff.mpr hwf
      simp only [hwf_f, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e2 ⊢
      rw [entry_of_pos (passJump_len_pos 1)] at e2
      exact ⟨t1 + (t2 + 1), by omega, ⟨_, execComp e1 (execComp e2 (passJump_exec iP1b _))⟩⟩

attribute [irreducible] checkWellFormedKeepZBlock

private theorem eval_branchKeepZ {L : Word → Bool} (V : ClockedVerifierFor L) (b_mal : Bool) (z : Word) :
    let prog := branchPreprocessProgramBool checkWellFormedKeepZBlock V.prog b_mal
    let c_s := 6000000 + V.c
    let k_s := max 3 V.k
    evaluate prog z (c_s * (z.length + 1) ^ k_s) =
      some (match unpackPairProof z with
        | none => b_mal
        | some (x, _) =>
            if (decodeFormula x).isSome then
              (evaluate V.prog z (V.c * (z.length + 1) ^ V.k) == some true)
            else b_mal) := by
  dsimp only
  set prog := branchPreprocessProgramBool checkWellFormedKeepZBlock V.prog b_mal
  set c_s := 6000000 + V.c
  set k_s := max 3 V.k
  set N := z.length + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have h3_ks : N ^ 3 ≤ N ^ k_s := Nat.pow_le_pow_right hN1 (Nat.le_max_left 3 V.k)
  have hvk_ks : N ^ V.k ≤ N ^ k_s := Nat.pow_le_pow_right hN1 (Nat.le_max_right 3 V.k)
  have hcap_split : 6000000 * N ^ 3 + V.c * N ^ V.k ≤ c_s * N ^ k_s := by
    dsimp only [c_s]; rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left 6000000 h3_ks) (Nat.mul_le_mul_left V.c hvk_ks)
  rcases hu : unpackPairProof z with _ | ⟨x, pf⟩
  · exact branchPreprocessBool_exit1 checkWellFormedKeepZBlock_len_pos V.prog b_mal
      (x := z) (fuel := c_s * N ^ k_s)
      (fun hi => by
        have hrun := checkWellFormedKeepZBlock_exec hi z
        simp only [hu, Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨tf, htf, td, hexf⟩ := hrun
        exact ⟨tf, td, by dsimp only [N] at hcap_split ⊢; omega, hexf⟩)
  · by_cases hwf : (decodeFormula x).isSome = true
    · simp only [hu, hwf, ↓reduceIte]
      obtain ⟨b, hb⟩ := V.total z
      have hb_eq : (evaluate V.prog z (V.c * N ^ V.k) == some true) = b := by
        dsimp only [N]; rw [hb]; cases b <;> rfl
      rw [hb_eq]
      exact branchPreprocessBool_exit0 checkWellFormedKeepZBlock_len_pos V.prog b_mal
        (x := z) (y := z) (t₁ := V.c * N ^ V.k) (fuel := c_s * N ^ k_s)
        (fun hi => by
          have hrun := checkWellFormedKeepZBlock_exec hi z
          simp only [hu, hwf, ↓reduceIte] at hrun
          obtain ⟨tf, htf, M', hexf⟩ := hrun
          exact ⟨tf, M', by dsimp only [N] at hcap_split ⊢; omega, hexf⟩)
        hb
    · have hwf_f : (decodeFormula x).isSome = false := Bool.eq_false_iff.mpr hwf
      simp only [hu, hwf_f, Bool.false_eq_true, ↓reduceIte]
      exact branchPreprocessBool_exit1 checkWellFormedKeepZBlock_len_pos V.prog b_mal
        (x := z) (fuel := c_s * N ^ k_s)
        (fun hi => by
          have hrun := checkWellFormedKeepZBlock_exec hi z
          simp only [hu, hwf_f, Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨tf, htf, td, hexf⟩ := hrun
          exact ⟨tf, td, by dsimp only [N] at hcap_split ⊢; omega, hexf⟩)

/-- Convert any `CookReckhowVerifier` (for `coSatWord`) into a `CookReckhowSystem` (for `unSatWord`)
preserving proof lengths. -/
def verifierToSystem (V : CookReckhowVerifier) : CookReckhowSystem where
  prog := branchPreprocessProgramBool checkWellFormedKeepZBlock V.prog false
  c := 6000000 + V.c
  k := max 3 V.k
  total := fun z => ⟨_, eval_branchKeepZ V false z⟩
  sound := fun x pf hacc => by
    simp only [eval_branchKeepZ V false (pairProof x pf), unpackPairProof_pairProof] at hacc
    by_cases hwf : (decodeFormula x).isSome = true
    · simp only [hwf, ↓reduceIte, Option.some.injEq, beq_iff_eq] at hacc
      have hco := V.sound x pf hacc
      simp [unSatWord, hwf, (coSatWord_eq_true_iff x).mp hco]
    · have hwf_f : (decodeFormula x).isSome = false := Bool.eq_false_iff.mpr hwf
      simp only [hwf_f, Bool.false_eq_true, ↓reduceIte] at hacc
      cases hacc
  complete := fun x hun => by
    have hwf : (decodeFormula x).isSome = true := by
      simp only [unSatWord, Bool.and_eq_true] at hun; exact hun.1
    obtain ⟨pf, hpf⟩ := V.complete x (unSatWord_imp_coSatWord hun)
    refine ⟨pf, ?_⟩
    simp only [eval_branchKeepZ V false (pairProof x pf), unpackPairProof_pairProof,
      hwf, ↓reduceIte, Option.some.injEq, beq_iff_eq]
    exact hpf

/-- Exact acceptance characterization of `verifierToSystem V`: accepts `(x, pf)` iff `x` decodes as a formula and `V.accepts x pf = true`. -/
theorem verifierToSystem_accepts (V : CookReckhowVerifier) (x pf : Word) :
    (verifierToSystem V).accepts x pf = ((decodeFormula x).isSome && V.accepts x pf) := by
  dsimp only [ClockedVerifierFor.accepts, verifierToSystem]
  simp only [eval_branchKeepZ V false (pairProof x pf), unpackPairProof_pairProof]
  by_cases hwf : (decodeFormula x).isSome = true
  · simp [hwf, ClockedVerifierFor.accepts]
  · have hwf_f : (decodeFormula x).isSome = false := Bool.eq_false_iff.mpr hwf
    simp [hwf_f]

/-- Converting a polynomially bounded `CookReckhowVerifier` via `verifierToSystem` preserves polynomial proof-size bounds for `unSatWord`. -/
theorem verifierToSystem_polyBounded {V : CookReckhowVerifier} (hV : PolyBoundedProofs V) :
    PolyBoundedFor (verifierToSystem V) := by
  obtain ⟨cp, kp, hpoly⟩ := hV
  refine ⟨cp, kp, fun x hun => ?_⟩
  have hwf : (decodeFormula x).isSome = true := by
    simp only [unSatWord, Bool.and_eq_true] at hun; exact hun.1
  obtain ⟨pf, hlen, hacc⟩ := hpoly x (unSatWord_imp_coSatWord hun)
  exact ⟨pf, hlen, by simp [verifierToSystem_accepts, hwf, hacc]⟩

/-- Unpack `z` keeping `[z]` on exit `0` when `unpackPairProof z = some _`, or exiting `1` on `none`. -/
def unpackPairOnlyKeepZBlock : Block 2 :=
  unpackPairBlock.seq2
    (passJump 1)
    ((wipeFieldsIrred 1 3).seq (passJump 0))

/-- `unpackPairOnlyKeepZBlock` has positive state count. -/
theorem unpackPairOnlyKeepZBlock_len_pos : 0 < unpackPairOnlyKeepZBlock.len := by
  simp [unpackPairOnlyKeepZBlock, unpackPairBlock_len_pos]

/-- Checks `unpackPairProof z = some _` and restores `[z]` on exit `0` when valid, or exits `1` when malformed. -/
theorem unpackPairOnlyKeepZBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed unpackPairOnlyKeepZBlock p base exits) (z : Word) :
    ∃ tf, tf + 3 ≤ 2000000 * (z.length + 1) ^ 3 ∧
      (match unpackPairProof z with
      | none => ∃ td, Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf (exits 1, td)
      | some _ => ∃ M', Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf
          (exits 0, [], none, encodeFields [z] ++ blanks M')) := by
  set S := z.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have hS_3 : S ≤ S ^ 3 := Nat.le_trans hS_sq hS2_3
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have hscale : 1000 * S ^ 3 ≤ 2000000 * (z.length + 1) ^ 3 := by
    have hp := Nat.pow_le_pow_left (show S ≤ 10 * (z.length + 1) by dsimp only [S]; omega) 3
    rw [Nat.mul_pow] at hp
    have hm := Nat.mul_le_mul_left 1000 hp
    rw [← Nat.mul_assoc] at hm
    omega
  unfold unpackPairOnlyKeepZBlock at h
  obtain ⟨iUnp, iP1, iWipe⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hunp := unpackPairBlock_exec iUnp z 0
  rcases hu : unpackPairProof z with _ | ⟨x, pf⟩
  · simp only [hu] at hunp ⊢
    obtain ⟨t1, RF1, ht1, e1⟩ := hunp
    change t1 ≤ 950 * S ^ 3 at ht1
    rw [exits2_zero, entry_of_pos (passJump_len_pos 1)] at e1
    exact ⟨t1 + 1, by omega, _, execComp e1 (passJump_exec iP1 _)⟩
  · simp only [hu] at hunp ⊢
    obtain ⟨hz_eq, t1, M1, ht1, e1⟩ := hunp
    change t1 ≤ 950 * S ^ 3 at ht1
    have hx_z : x.length ≤ z.length := by rw [hz_eq]; simp; omega
    have hq_z : (x ++ pf).length ≤ z.length := by rw [hz_eq]; simp; omega
    rw [exits2_one, entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 1 3) _)] at e1
    obtain ⟨tw, Mw, htw, ew⟩ :=
      wipeFieldsIrred_exec [z] [List.replicate x.length true, x ++ pf, x] rfl rfl
        (iWipe.seq_left (Or.inl (by decide))) [] M1
    rw [exits1_app, entry_of_pos (passJump_len_pos 0)] at ew
    simp only [List.cons_append, List.nil_append] at ew
    have ep := passJump_exec iWipe.seq_right ([], none, encodeFields [z] ++ blanks Mw)
    have htw_b : tw + 1 ≤ 45 * S ^ 3 := by
      simp only [fieldsCost, List.length_replicate] at htw
      have : tw + 1 ≤ 20 * S := by dsimp only [S]; omega
      omega
    exact ⟨t1 + (tw + 1), by omega, Mw, execComp e1 (execComp ew ep)⟩

attribute [irreducible] unpackPairOnlyKeepZBlock

private theorem eval_systemToVerifier (S : CookReckhowSystem) (z : Word) :
    let inner := branchPreprocessProgramBool checkWellFormedKeepZBlock S.prog true
    let c_in := 6000000 + S.c
    let k_in := max 3 S.k
    let prog := branchPreprocessProgramBool unpackPairOnlyKeepZBlock inner false
    let c_v := 2000000 + c_in
    evaluate prog z (c_v * (z.length + 1) ^ k_in) =
      some (match unpackPairProof z with
        | none => false
        | some (x, _) =>
            if (decodeFormula x).isSome then
              (evaluate S.prog z (S.c * (z.length + 1) ^ S.k) == some true)
            else true) := by
  dsimp only
  set inner := branchPreprocessProgramBool checkWellFormedKeepZBlock S.prog true
  set c_in := 6000000 + S.c
  set k_in := max 3 S.k
  set prog := branchPreprocessProgramBool unpackPairOnlyKeepZBlock inner false
  set c_v := 2000000 + c_in
  set N := z.length + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have h3_kin : N ^ 3 ≤ N ^ k_in := Nat.pow_le_pow_right hN1 (Nat.le_max_left 3 S.k)
  have hcap_split : 2000000 * N ^ 3 + c_in * N ^ k_in ≤ c_v * N ^ k_in := by
    calc 2000000 * N ^ 3 + c_in * N ^ k_in
        ≤ 2000000 * N ^ k_in + c_in * N ^ k_in :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 2000000 h3_kin) _
      _ = (2000000 + c_in) * N ^ k_in := (Nat.add_mul 2000000 c_in (N ^ k_in)).symm
  rcases hu : unpackPairProof z with _ | ⟨x, pf⟩
  · exact branchPreprocessBool_exit1 unpackPairOnlyKeepZBlock_len_pos inner false
      (x := z) (fuel := c_v * N ^ k_in)
      (fun hi => by
        have hrun := unpackPairOnlyKeepZBlock_exec hi z
        simp only [hu] at hrun
        obtain ⟨tf, htf, td, hexf⟩ := hrun
        exact ⟨tf, td, by dsimp only [N] at hcap_split ⊢; omega, hexf⟩)
  · have hin := eval_branchKeepZ S true z
    simp only [hu] at hin
    change evaluate inner z (c_in * N ^ k_in) =
      some (if (decodeFormula x).isSome = true then
        (evaluate S.prog z (S.c * N ^ S.k) == some true) else true) at hin
    exact branchPreprocessBool_exit0 unpackPairOnlyKeepZBlock_len_pos inner false
      (x := z) (y := z) (t₁ := c_in * N ^ k_in) (fuel := c_v * N ^ k_in)
      (fun hi => by
        have hrun := unpackPairOnlyKeepZBlock_exec hi z
        simp only [hu] at hrun
        obtain ⟨tf, htf, M', hexf⟩ := hrun
        exact ⟨tf, M', by dsimp only [N] at hcap_split ⊢; omega, hexf⟩)
      hin

/-- Convert any `CookReckhowSystem` (for `unSatWord`) into a `CookReckhowVerifier` (for `coSatWord`)
by accepting malformed inputs directly with empty proof `[]`. -/
def systemToVerifier (S : CookReckhowSystem) : CookReckhowVerifier where
  prog := branchPreprocessProgramBool unpackPairOnlyKeepZBlock
    (branchPreprocessProgramBool checkWellFormedKeepZBlock S.prog true) false
  c := 2000000 + (6000000 + S.c)
  k := max 3 S.k
  total := fun z => ⟨_, eval_systemToVerifier S z⟩
  sound := fun x pf hacc => by
    simp only [eval_systemToVerifier S (pairProof x pf), unpackPairProof_pairProof] at hacc
    by_cases hwf : (decodeFormula x).isSome = true
    · simp only [hwf, ↓reduceIte, Option.some.injEq, beq_iff_eq] at hacc
      exact unSatWord_imp_coSatWord (S.sound x pf hacc)
    · have hnone : decodeFormula x = none := Option.eq_none_iff_forall_ne_some.mpr fun p hp =>
        hwf (by simp [hp])
      simp [coSatWord, satWord_malformed hnone]
  complete := fun x hco => by
    by_cases hwf : (decodeFormula x).isSome = true
    · have hun : unSatWord x = true := by simp [unSatWord, hwf, (coSatWord_eq_true_iff x).mp hco]
      obtain ⟨pf, hpf⟩ := S.complete x hun
      refine ⟨pf, ?_⟩
      simp only [eval_systemToVerifier S (pairProof x pf), unpackPairProof_pairProof,
        hwf, ↓reduceIte, Option.some.injEq, beq_iff_eq]
      exact hpf
    · have hwf_f : (decodeFormula x).isSome = false := Bool.eq_false_iff.mpr hwf
      refine ⟨[], ?_⟩
      simp only [eval_systemToVerifier S (pairProof x []), unpackPairProof_pairProof,
        hwf_f, Bool.false_eq_true, ↓reduceIte]

/-- Exact acceptance characterization of `systemToVerifier S`: accepts `(x, pf)` iff either `x` is malformed (`decodeFormula x = none`) or `S.accepts x pf = true`. -/
theorem systemToVerifier_accepts (S : CookReckhowSystem) (x pf : Word) :
    (systemToVerifier S).accepts x pf = (!(decodeFormula x).isSome || S.accepts x pf) := by
  dsimp only [ClockedVerifierFor.accepts, systemToVerifier]
  simp only [eval_systemToVerifier S (pairProof x pf), unpackPairProof_pairProof]
  by_cases hwf : (decodeFormula x).isSome = true
  · simp [hwf, ClockedVerifierFor.accepts]
  · have hwf_f : (decodeFormula x).isSome = false := Bool.eq_false_iff.mpr hwf
    simp [hwf_f]

/-- Converting a polynomially bounded `CookReckhowSystem` via `systemToVerifier` preserves polynomial proof-size bounds for `coSatWord` (malformed words use the empty proof `[]`). -/
theorem systemToVerifier_polyBounded {S : CookReckhowSystem} (hS : PolyBoundedFor S) :
    PolyBoundedProofs (systemToVerifier S) := by
  obtain ⟨cp, kp, hpoly⟩ := hS
  refine ⟨cp, kp, fun x hco => ?_⟩
  by_cases hwf : (decodeFormula x).isSome = true
  · have hun : unSatWord x = true := by simp [unSatWord, hwf, (coSatWord_eq_true_iff x).mp hco]
    obtain ⟨pf, hlen, hacc⟩ := hpoly x hun
    exact ⟨pf, hlen, by simp [systemToVerifier_accepts, hacc]⟩
  · have hwf_f : (decodeFormula x).isSome = false := Bool.eq_false_iff.mpr hwf
    exact ⟨[], Nat.zero_le _, by simp [systemToVerifier_accepts, hwf_f]⟩

/-- `unSatWord` and `coSatWord` are equivalently in `SATCertificate.InNP`. -/
theorem inNP_unSatWord_iff_inNP_coSatWord :
    SATCertificate.InNP unSatWord ↔ SATCertificate.InNP coSatWord := by
  rw [inNP_unSatWord_iff_polyBounded_proofSystem, inNP_coSatWord_iff_exists_polyBounded_verifier]
  exact ⟨fun ⟨S, hS⟩ => ⟨systemToVerifier S, systemToVerifier_polyBounded hS⟩,
    fun ⟨V, hV⟩ => ⟨verifierToSystem V, verifierToSystem_polyBounded hV⟩⟩

/-! ### `InNP satWord` on Physical `BinaryMachine` & Complement Closure Equivalence -/

/-- Nondeterministic polynomial-time verifier block for `satWord` on `z = xs ++ w` (`|w| = |xs| + 1`):
slices `(xs, w)`, reads arity `n` of `xs`, takes `a_word := w.take n`, and checks `verifyFormulaBlock 0`. -/
def satNPBlock : Block 2 :=
  ((pushFieldIrred 1).seq
    ((mapScanIrred 0 0 (fun _ => [true])).seq
      ((pushFieldIrred 2).seq (findSplitLoop 1 1)))).seq2
    (passJump 0)
    (sliceXWBlock.seq
      ((pushFieldIrred 8).seq
        ((mapScanIrred 6 1 (fun b => [b])).seq
          ((acrossFields2_irred 8 headerGenBlock).seq2
            (passJump 0)
            ((pushFieldIrred 10).seq
              ((mapScanIrred 7 2 (fun b => [b])).seq
                ((pushFieldIrred 11).seq
                  ((acrossFields1_irred 9 takeFromAtUnary).seq
                    ((pushFieldIrred 12).seq
                      ((mapScanIrred 6 5 (fun b => [b])).seq
                        ((pushFieldIrred 13).seq
                          ((mapScanIrred 11 1 (fun b => [b])).seq
                            (seq3 (acrossFields3_irred 12 (verifyFormulaBlock 0))
                              (passJump 0)
                              (passJump 0)
                              (passJump 1))))))))))))))

/-- `satNPBlock` has positive state count. -/
theorem satNPBlock_len_pos : 0 < satNPBlock.len := by
  simp [satNPBlock, pushFieldIrred_len_pos]

/-- Constant factor in the degree-7 polynomial step bound for `satNPBlock`. -/
def satNPBlockCost : Nat :=
  (findSplitStepCost 1 1 + 30000) * 10 ^ 7

private theorem satNPBlock_bound_aux {z_len x_len w_len n t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 : Nat}
    (hx_z : x_len ≤ z_len) (hw_z : w_len ≤ z_len) (hn_x : n ≤ x_len)
    (ht1 : t1 ≤ (findSplitStepCost 1 1 + 50) * (z_len + 10) ^ (2 * 1 + 5))
    (ht2 : t2 ≤ 1300 * (z_len + 10) ^ 3)
    (ht3 : t3 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + (w_len + 2 + 0)))))))) + 2)
    (ht4 : t4 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (z_len + 2 + 0)))))) +
      (x_len + 1) * (2 * x_len + 2 * (w_len + 2 + 0) + 2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht5 : t5 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + (w_len + 2 + 0)))))))) + 40 * (x_len + 10) ^ 2 + 1)
    (ht6 : t6 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (n + 2 + 0)))))))))) + 2)
    (ht7 : t7 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + 0))))))) +
      (w_len + 1) * (2 * w_len + 2 * (x_len + 2 + (n + 2 + 0)) + 2 * (0 + w_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht8 : t8 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (n + 2 + (w_len + 2 + 0))))))))))) + 2)
    (ht9 : t9 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + 0))))))))) + 80 * (n + w_len + 10) ^ 3 + 1)
    (ht10 : t10 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (n + 2 + (w_len + 2 + (n + 2 + 0)))))))))))) + 2)
    (ht11 : t11 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (z_len + 2 + 0)))))) +
      (x_len + 1) * (2 * x_len + 2 * (w_len + 2 + (x_len + 2 + (n + 2 + (w_len + 2 + (n + 2 + 0))))) +
        2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht12 : t12 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (n + 2 + (w_len + 2 + (n + 2 + (x_len + 2 + 0))))))))))))) + 2)
    (ht13 : t13 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (n + 2 + (w_len + 2 + 0))))))))))) +
      (n + 1) * (2 * n + 2 * (x_len + 2 + 0) + 2 * (0 + n * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht14 : t14 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (n + 2 + (w_len + 2 + (n + 2 + 0)))))))))))) +
      500 * (x_len + 0 + n + 10) ^ 3 + 1) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + (t11 + (t12 + (t13 + t14)))))))))))) + 3 ≤
      satNPBlockCost * (z_len + 1) ^ 7 := by
  let S := z_len + 10; have hS_def : z_len + 10 = S := rfl
  change t1 ≤ (findSplitStepCost 1 1 + 50) * S ^ (2 * 1 + 5) at ht1
  change t2 ≤ 1300 * S ^ 3 at ht2
  have hS1 : 1 ≤ S := by clear * - hS_def; omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have hS3_7 : S ^ 3 ≤ S ^ 7 := Nat.pow_le_pow_right hS1 (by decide)
  have h1_7 : 1 ≤ S ^ 7 := Nat.one_le_pow 7 S hS1
  have hlin : t3 + t6 + t8 + t10 + t12 ≤ 200 * S := by
    clear * - hx_z hw_z hn_x hS_def ht3 ht6 ht8 ht10 ht12 hS1; omega
  have h4_b : t4 ≤ 35 * S ^ 2 :=
    lin_mul_sq_bound 20 1 15 hS_sq ht4 (by clear * - hx_z hw_z hS_def; omega)
      (by clear * - hx_z hS_def; omega) (by clear * - hx_z hw_z hS_def; omega)
  have h5_b : t5 ≤ 80 * S ^ 2 := by
    clear * - ht5 hx_z hw_z hS_def hS_sq
    have hp := Nat.pow_le_pow_left (show x_len + 10 ≤ S by omega) 2; omega
  have h7_b : t7 ≤ 40 * S ^ 2 :=
    lin_mul_sq_bound 20 1 20 hS_sq ht7 (by clear * - hx_z hw_z hS_def; omega)
      (by clear * - hw_z hS_def; omega) (by clear * - hx_z hw_z hn_x hS_def; omega)
  have h9_b : t9 ≤ 700 * S ^ 3 := by
    clear * - ht9 hx_z hw_z hn_x hS_def hS_sq hS2_3
    have hp := Nat.pow_le_pow_left (show n + w_len + 10 ≤ 2 * S by omega) 3
    rw [Nat.mul_pow] at hp; omega
  have h11_b : t11 ≤ 50 * S ^ 2 :=
    lin_mul_sq_bound 20 1 30 hS_sq ht11 (by clear * - hx_z hw_z hS_def; omega)
      (by clear * - hx_z hS_def; omega) (by clear * - hx_z hw_z hn_x hS_def; omega)
  have h13_b : t13 ≤ 50 * S ^ 2 :=
    lin_mul_sq_bound 35 1 15 hS_sq ht13 (by clear * - hx_z hw_z hn_x hS_def; omega)
      (by clear * - hx_z hn_x hS_def; omega) (by clear * - hx_z hn_x hS_def; omega)
  have h14_b : t14 ≤ 4100 * S ^ 3 := by
    clear * - ht14 hx_z hw_z hn_x hS_def hS_sq hS2_3
    have hp := Nat.pow_le_pow_left (show x_len + 0 + n + 10 ≤ 2 * S by omega) 3
    rw [Nat.mul_pow] at hp; omega
  have hmid : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + (t11 + (t12 + (t13 + t14)))))))))))) + 3 ≤
      (findSplitStepCost 1 1 + 30000) * S ^ 7 := by
    rw [show 2 * 1 + 5 = 7 by decide, Nat.add_mul] at ht1
    rw [Nat.add_mul]
    have hlin' := Nat.le_trans hlin (Nat.mul_le_mul_left 200 (Nat.le_trans hS_sq hS2_3))
    have hsq3 : 255 * S ^ 2 ≤ 255 * S ^ 3 := Nat.mul_le_mul_left 255 hS2_3
    have hsum3 : t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 + t11 + t12 + t13 + t14 + 3 ≤ 7000 * S ^ 3 := by
      clear * - hlin' h4_b h5_b h7_b h9_b h11_b h13_b h14_b ht2 hsq3 h1_7 hS3_7 hS1
      have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
      omega
    have h_rem := Nat.le_trans hsum3 (Nat.mul_le_mul_left 7000 hS3_7)
    clear * - ht1 h_rem; omega
  have hp7 := Nat.pow_le_pow_left (show S ≤ 10 * (z_len + 1) by clear * - hS_def; omega) 7
  rw [Nat.mul_pow] at hp7
  have hm := Nat.mul_le_mul_left (findSplitStepCost 1 1 + 30000) hp7
  rw [← Nat.mul_assoc] at hm
  exact Nat.le_trans hmid hm

private theorem satNPBlock_none_bound_aux {z_len x_len w_len t1 t2 t3 t4 t5 : Nat}
    (hx_z : x_len ≤ z_len) (hw_z : w_len ≤ z_len)
    (ht1 : t1 ≤ (findSplitStepCost 1 1 + 50) * (z_len + 10) ^ (2 * 1 + 5))
    (ht2 : t2 ≤ 1300 * (z_len + 10) ^ 3)
    (ht3 : t3 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + (w_len + 2 + 0)))))))) + 2)
    (ht4 : t4 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (z_len + 2 + 0)))))) +
      (x_len + 1) * (2 * x_len + 2 * (w_len + 2 + 0) + 2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht5 : t5 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 +
      (z_len + 2 + (x_len + 2 + (w_len + 2 + 0)))))))) + 40 * (x_len + 10) ^ 2 + 1) :
    (t1 + (t2 + (t3 + (t4 + (t5 + 1))))) + 2 ≤ satNPBlockCost * (z_len + 1) ^ 7 := by
  let S := z_len + 10; have hS_def : z_len + 10 = S := rfl
  change t1 ≤ (findSplitStepCost 1 1 + 50) * S ^ (2 * 1 + 5) at ht1
  change t2 ≤ 1300 * S ^ 3 at ht2
  have hS1 : 1 ≤ S := by clear * - hS_def; omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have hS3_7 : S ^ 3 ≤ S ^ 7 := Nat.pow_le_pow_right hS1 (by decide)
  have h1_7 : 1 ≤ S ^ 7 := Nat.one_le_pow 7 S hS1
  have ht4_b : t4 ≤ 35 * S ^ 2 := by
    have hm := Nat.mul_le_mul (show x_len + 1 ≤ S by omega)
      (show 2 * x_len + 2 * (w_len + 2 + 0) + 2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 15 * S by omega)
    rw [mul_left_sq] at hm; omega
  have ht5_b : t5 ≤ 80 * S ^ 2 := by
    have hp2 := Nat.pow_le_pow_left (show x_len + 10 ≤ S by omega) 2
    omega
  have ht3_b : t3 ≤ 20 * S := by omega
  rw [show 2 * 1 + 5 = 7 by decide, Nat.add_mul] at ht1
  have hmid : (t1 + (t2 + (t3 + (t4 + (t5 + 1))))) + 2 ≤ (findSplitStepCost 1 1 + 30000) * S ^ 7 := by
    rw [Nat.add_mul]; have := Nat.mul_le_mul_left 29950 hS3_7; omega
  have hp7 := Nat.pow_le_pow_left (show S ≤ 10 * (z_len + 1) by omega) 7
  rw [Nat.mul_pow] at hp7
  have hm := Nat.mul_le_mul_left (findSplitStepCost 1 1 + 30000) hp7
  rw [← Nat.mul_assoc] at hm
  exact Nat.le_trans hmid hm

/-- On `z = xs ++ w` with `|w| = |xs| + 1`, `satNPBlock` recovers `xs` and `w`, parses the variable count `n` of `xs`, takes the first `n` bits of `w` as an assignment, and exits `1` iff `xs` decodes to a formula satisfied by that assignment. -/
theorem satNPBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed satNPBlock p base exits) (xs w : Word)
    (hw : w.length = 1 * (xs.length + 1) ^ 1) :
    let z := xs ++ w
    let ans : Bool :=
      match decodeFormula xs with
      | none => false
      | some ⟨n, f⟩ => f.eval (fun i => (PNP.BinaryCounter.value (w.take n)).testBit i.val)
    ∃ tf RF, tf + 2 ≤ satNPBlockCost * (z.length + 1) ^ 7 ∧
      Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0)
        tf (exits (if ans then 1 else 0), [], none, RF) := by
  dsimp only
  set z := xs ++ w
  set S := z.length + 10
  have hx_z : xs.length ≤ z.length := by dsimp only [z]; simp
  have hw_z : w.length ≤ z.length := by dsimp only [z]; simp
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have hS3_7 : S ^ 3 ≤ S ^ 7 := Nat.pow_le_pow_right hS1 (by decide)
  have h1_7 : 1 ≤ S ^ 7 := Nat.one_le_pow 7 S hS1
  unfold satNPBlock at h
  obtain ⟨iFind, _, iAfterFind⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have iSl := iAfterFind.seq_left (Or.inl (by decide))
  have iP8 := iAfterFind.seq_right.seq_left (Or.inl (by decide))
  have iM61 := iAfterFind.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨iHdr, iRej0, iAfterHdr⟩ := iAfterFind.seq_right.seq_right.seq_right.seq2_parts
    (Or.inl (by decide)) (Or.inl (by decide))
  have iP10 := iAfterHdr.seq_left (Or.inl (by decide))
  have iM72 := iAfterHdr.seq_right.seq_left (Or.inl (by decide))
  have iP11 := iAfterHdr.seq_right.seq_right.seq_left (Or.inl (by decide))
  have iTk := iAfterHdr.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have iP12 := iAfterHdr.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have iM65 := iAfterHdr.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have iP13 := iAfterHdr.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have iM111 := iAfterHdr.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨iVer, iV0, iV1, iV2⟩ := seq3_parts
    iAfterHdr.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := findSplitInitAndLoop_exec (by decide : 1 ≤ 1) 1 iFind xs w hw 0
  rw [exits2_one, entry_of_pos (Nat.add_pos_left sliceXWBlock_len_pos _)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := sliceXWBlock_exec iSl xs w M1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 8)] at e2
  set pre8 : List Word := [z, List.replicate z.length true, List.replicate xs.length true,
    w, List.replicate xs.length true, z, xs, w]
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec pre8 rfl iP8 [] M2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 6 1 _)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ :=
    mapScanIrred_exec [z, List.replicate z.length true, List.replicate xs.length true,
      w, List.replicate xs.length true, z] [w] (fun b => [b]) xs [] rfl rfl iM61 [] M3
  simp only [List.nil_append, flatMap_singleton_id] at e4
  have hp4a : [z, List.replicate z.length true, List.replicate xs.length true,
      w, List.replicate xs.length true, z] ++ xs :: ([w] ++ [[]]) = pre8 ++ [[]] := rfl
  have hp4b : [z, List.replicate z.length true, List.replicate xs.length true,
      w, List.replicate xs.length true, z] ++ xs :: ([w] ++ [xs]) = pre8 ++ [xs] := rfl
  rw [hp4a, hp4b, exits1_app, entry_of_pos (by simp [acrossFields2_irred_len_pos])] at e4
  rcases hp : parseUnary xs with _ | ⟨n, body⟩
  · have hdec := decodeFormula_eq_none_of_parseUnary_none hp
    simp only [hdec, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields2_irred_exec pre8 iHdr
      (L := []) (R := encodeFields [xs] ++ blanks M4)
      (P := fun R5 => ∃ M5, R5 = encodeFields [xs, List.replicate xs.length true] ++ blanks M5)
      (Bnd := 40 * (xs.length + 10) ^ 2) (ei := 0)
      (fun hiH => by
        have hh := headerGenBlock_exec hiH xs (leftStack pre8 []) M4
        simp only [hp] at hh
        obtain ⟨th, M5, hth, hexh⟩ := hh
        exact ⟨th, _, hth, ⟨M5, rfl⟩, hexh⟩)
    have he5_in : encodeFields pre8 ++ (encodeFields [xs] ++ blanks M4) =
        encodeFields (pre8 ++ [xs]) ++ blanks M4 := by
      rw [← List.append_assoc, ← encodeFields_append]
    rw [he5_in, exits2_zero, entry_of_pos (passJump_len_pos 0)] at e5
    simp only [pre8, fieldsCost, List.length_replicate, List.length_nil, List.length_singleton,
      max_self] at ht3 ht4 ht5
    have hx_z' : xs.length ≤ z.length := hx_z
    have hw_z' : w.length ≤ z.length := hw_z
    have ht_all : (t1 + (t2 + (t3 + (t4 + (t5 + 1))))) + 2 ≤ satNPBlockCost * (z.length + 1) ^ 7 :=
      satNPBlock_none_bound_aux hx_z' hw_z' ht1 ht2 ht3 ht4 ht5
    exact ⟨_, _, ht_all, execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (passJump_exec iRej0 _)))))⟩
  · have hxs_eq : xs = List.replicate n true ++ false :: body := by
      simpa [unary] using parseUnary_sound hp
    have hn_x : n ≤ xs.length := by rw [hxs_eq]; simp
    have hn_w : n ≤ w.length := by rw [hw, Nat.pow_one]; omega
    set u_n := List.replicate n true
    obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields2_irred_exec pre8 iHdr
      (L := []) (R := encodeFields [xs] ++ blanks M4)
      (P := fun R5 => ∃ M5, R5 = encodeFields [xs, u_n] ++ blanks M5)
      (Bnd := 40 * (xs.length + 10) ^ 2) (ei := 1)
      (fun hiH => by
        have hh := headerGenBlock_exec hiH xs (leftStack pre8 []) M4
        simp only [hp] at hh
        obtain ⟨_, th, M5, hth, hexh⟩ := hh
        exact ⟨th, _, hth, ⟨M5, rfl⟩, hexh⟩)
    have he5_in : encodeFields pre8 ++ (encodeFields [xs] ++ blanks M4) =
        encodeFields (pre8 ++ [xs]) ++ blanks M4 := ef_app _ _ _
    have he5_out : encodeFields pre8 ++ (encodeFields [xs, u_n] ++ blanks M5) =
        encodeFields (pre8 ++ [xs, u_n]) ++ blanks M5 := ef_app _ _ _
    rw [he5_in, he5_out, exits2_one, entry_seq, entry_of_pos (pushFieldIrred_len_pos 10)] at e5
    obtain ⟨t6, M6, ht6, e6⟩ := pushFieldIrred_exec (pre8 ++ [xs, u_n]) rfl iP10 [] M5
    rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 7 2 _)] at e6
    obtain ⟨t7, M7, ht7, e7⟩ :=
      mapScanIrred_exec [z, List.replicate z.length true, List.replicate xs.length true,
        w, List.replicate xs.length true, z, xs] [xs, u_n] (fun b => [b]) w [] rfl rfl iM72 [] M6
    simp only [List.nil_append, flatMap_singleton_id] at e7
    have hp7a : [z, List.replicate z.length true, List.replicate xs.length true,
        w, List.replicate xs.length true, z, xs] ++ w :: ([xs, u_n] ++ [[]]) =
        pre8 ++ [xs, u_n, []] := rfl
    have hp7b : [z, List.replicate z.length true, List.replicate xs.length true,
        w, List.replicate xs.length true, z, xs] ++ w :: ([xs, u_n] ++ [w]) =
        pre8 ++ [xs, u_n, w] := rfl
    rw [hp7a, hp7b, exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 11)] at e7
    obtain ⟨t8, M8, ht8, e8⟩ := pushFieldIrred_exec (pre8 ++ [xs, u_n, w]) rfl iP11 [] M7
    rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 9 takeFromAtUnary)] at e8
    set a_word := w.take n
    have ha_len : a_word.length = n := List.length_take_of_le hn_w
    obtain ⟨t9, R9, ht9, ⟨M9, rfl⟩, e9⟩ := acrossFields1_irred_exec (pre8 ++ [xs]) iTk
      (L := []) (R := encodeFields [u_n, w, []] ++ blanks M8)
      (P := fun R9 => ∃ M9, R9 = encodeFields [u_n, w, a_word] ++ blanks M9)
      (Bnd := 80 * (n + w.length + 10) ^ 3)
      (fun hiTk => by
        rw [entry_of_pos takeFromAtUnary_len_pos]
        obtain ⟨ttk, M9, httk, hextk⟩ := takeFromAtUnary_exec hiTk n w _ M8
        exact ⟨ttk, _, httk, ⟨M9, rfl⟩, hextk⟩)
    have he9_in : encodeFields (pre8 ++ [xs]) ++ (encodeFields [u_n, w, []] ++ blanks M8) =
        encodeFields (pre8 ++ [xs, u_n, w, []]) ++ blanks M8 := ef_app _ _ _
    have he9_out : encodeFields (pre8 ++ [xs]) ++ (encodeFields [u_n, w, a_word] ++ blanks M9) =
        encodeFields (pre8 ++ [xs, u_n, w, a_word]) ++ blanks M9 := ef_app _ _ _
    rw [he9_in, he9_out, exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 12)] at e9
    obtain ⟨t10, M10, ht10, e10⟩ := pushFieldIrred_exec (pre8 ++ [xs, u_n, w, a_word]) rfl iP12 [] M9
    rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 6 5 _)] at e10
    obtain ⟨t11, M11, ht11, e11⟩ :=
      mapScanIrred_exec [z, List.replicate z.length true, List.replicate xs.length true,
        w, List.replicate xs.length true, z] [w, xs, u_n, w, a_word] (fun b => [b]) xs [] rfl rfl iM65 [] M10
    simp only [List.nil_append, flatMap_singleton_id] at e11
    have hp11a : [z, List.replicate z.length true, List.replicate xs.length true,
        w, List.replicate xs.length true, z] ++ xs :: ([w, xs, u_n, w, a_word] ++ [[]]) =
        pre8 ++ [xs, u_n, w, a_word, []] := rfl
    have hp11b : [z, List.replicate z.length true, List.replicate xs.length true,
        w, List.replicate xs.length true, z] ++ xs :: ([w, xs, u_n, w, a_word] ++ [xs]) =
        pre8 ++ [xs, u_n, w, a_word, xs] := rfl
    rw [hp11a, hp11b, exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 13)] at e11
    obtain ⟨t12, M12, ht12, e12⟩ :=
      pushFieldIrred_exec (pre8 ++ [xs, u_n, w, a_word, xs]) rfl iP13 [] M11
    rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 11 1 _)] at e12
    obtain ⟨t13, M13, ht13, e13⟩ :=
      mapScanIrred_exec (pre8 ++ [xs, u_n, w]) [xs] (fun b => [b]) a_word [] rfl rfl iM111 [] M12
    simp only [List.nil_append, flatMap_singleton_id] at e13
    have hp13a : (pre8 ++ [xs, u_n, w]) ++ a_word :: ([xs] ++ [[]]) =
        pre8 ++ [xs, u_n, w, a_word, xs, []] := rfl
    have hp13b : (pre8 ++ [xs, u_n, w]) ++ a_word :: ([xs] ++ [a_word]) =
        pre8 ++ [xs, u_n, w, a_word, xs, a_word] := rfl
    have hp_s3 : 0 < (seq3 (acrossFields3_irred 12 (verifyFormulaBlock 0))
        (passJump (0 : Fin 2)) (passJump (0 : Fin 2)) (passJump (1 : Fin 2))).len := by
      have := acrossFields3_irred_len_pos 12 (verifyFormulaBlock 0)
      simp only [seq3_len]; omega
    rw [hp13a, hp13b, exits1_app, entry_of_pos hp_s3] at e13
    set outOpt : Option Bool :=
      match decodeFormula xs with
      | none => none
      | some ⟨_, f⟩ => some (f.eval (fun i => (PNP.BinaryCounter.value a_word).testBit i.val))
    obtain ⟨t14, R14, ht14, ⟨M14, rfl⟩, e14⟩ := acrossFields3_irred_exec_P (pre8 ++ [xs, u_n, w, a_word]) iVer
      (L := []) (R := encodeFields [xs, a_word] ++ blanks M13)
      (P := fun R14 => ∃ M14, R14 = encodeFields [xs, a_word] ++ blanks M14)
      (Bnd := 500 * (xs.length + 0 + a_word.length + 10) ^ 3)
      (ei := optBoolExit outOpt)
      (fun hiV => by
        obtain ⟨tv, Mv, htv, hexv⟩ := verifyFormulaBlock_exec [] hiV body a_word _ M13
        have hxs_aw : List.replicate a_word.length true ++ false :: body = xs := by
          rw [ha_len]; exact hxs_eq.symm
        simp only [hxs_aw, fieldsCost, List.nil_append] at htv hexv
        exact ⟨tv, _, htv, ⟨Mv, rfl⟩, hexv⟩)
    have he14_in : encodeFields (pre8 ++ [xs, u_n, w, a_word]) ++ (encodeFields [xs, a_word] ++ blanks M13) =
        encodeFields (pre8 ++ [xs, u_n, w, a_word, xs, a_word]) ++ blanks M13 := ef_app _ _ _
    rw [he14_in] at e14
    dsimp only [pre8, u_n] at ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13 ht14
    simp only [fieldsCost, ha_len, List.append_assoc, List.cons_append, List.nil_append,
      List.length_replicate, List.length_nil, List.length_singleton, max_self]
      at ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13 ht14
    have hbnd := satNPBlock_bound_aux hx_z hw_z hn_x
      ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13 ht14
    have he_pref := execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5
      (execComp e6 (execComp e7 (execComp e8 (execComp e9 (execComp e10
        (execComp e11 (execComp e12 (execComp e13 e14))))))))))))
    rcases hdec : decodeFormula xs with _ | ⟨ar, f⟩
    · simp only [outOpt, hdec, Bool.false_eq_true, ↓reduceIte, optBoolExit, exits3_zero] at he_pref ⊢
      rw [entry_of_pos (passJump_len_pos 0)] at he_pref
      exact ⟨_, _, by omega, execComp he_pref (passJump_exec iV0 _)⟩
    · have har : ar = n := by
        have hs := decodeFormula_sound hdec
        have hpu := congrArg parseUnary hs
        have h1 : parseUnary xs = some (n, body) := hp
        have h2 : parseUnary (encodeFormula f) = some (ar, encodeBody f) := by
          simp [encodeFormula]
        rw [h1, h2] at hpu
        exact (Prod.mk.inj (Option.some.inj hpu)).1.symm
      subst har
      cases hevf : f.eval (fun i => (PNP.BinaryCounter.value (w.take ar)).testBit i.val)
      · simp only [outOpt, hdec, a_word, hevf, Bool.false_eq_true, ↓reduceIte, optBoolExit, exits3_one] at he_pref ⊢
        rw [entry_of_pos (passJump_len_pos 0)] at he_pref
        exact ⟨_, _, by omega, execComp he_pref (passJump_exec iV1 _)⟩
      · simp only [outOpt, hdec, a_word, hevf, ↓reduceIte, optBoolExit, exits3_two] at he_pref ⊢
        rw [entry_of_pos (passJump_len_pos 1)] at he_pref
        exact ⟨_, _, by omega, execComp he_pref (passJump_exec iV2 _)⟩

attribute [irreducible] satNPBlock

/-- `satWord` belongs to `SATCertificate.InNP` unconditionally on `BinaryMachine`. -/
theorem inNP_satWord : SATCertificate.InNP satWord := by
  refine ⟨runBoolBlock satNPBlock, 1, 1, satNPBlockCost * 3 ^ 7 + 10, 7, fun xs => ?_⟩
  have hev : ∀ w : Word, w.length = 1 * (xs.length + 1) ^ 1 →
      evaluate (runBoolBlock satNPBlock) (xs ++ w) ((satNPBlockCost * 3 ^ 7 + 10) * (xs.length + 1) ^ 7) =
        some (match decodeFormula xs with
          | none => false
          | some ⟨n, f⟩ => f.eval (fun i => (PNP.BinaryCounter.value (w.take n)).testBit i.val)) := by
    intro w hw
    set ans := match decodeFormula xs with
      | none => false
      | some ⟨n, f⟩ => f.eval (fun i => (PNP.BinaryCounter.value (w.take n)).testBit i.val)
    have hrun := runBoolBlock_eval satNPBlock_len_pos (x := xs ++ w)
      (fuel := satNPBlockCost * ((xs ++ w).length + 1) ^ 7) (ans := ans)
      (fun hi => by
        obtain ⟨tf, RF, htf, hex⟩ := satNPBlock_exec hi xs w hw
        exact ⟨tf, ([], none, RF), by omega, hex⟩)
    have hlen : (xs ++ w).length + 1 ≤ 3 * (xs.length + 1) := by
      simp only [List.length_append, hw, Nat.pow_one, Nat.one_mul]; omega
    have hp := Nat.pow_le_pow_left hlen 7
    rw [Nat.mul_pow] at hp
    have hm := Nat.mul_le_mul_left satNPBlockCost hp
    rw [← Nat.mul_assoc] at hm
    have h1 : 1 ≤ (xs.length + 1) ^ 7 := Nat.one_le_pow 7 (xs.length + 1) (by omega)
    have hm' : 1 + (satNPBlockCost * ((xs ++ w).length + 1) ^ 7 + 1) ≤
        (satNPBlockCost * 3 ^ 7 + 10) * (xs.length + 1) ^ 7 := by
      rw [Nat.add_mul]; omega
    exact evaluate_mono_fuel hm' hrun
  constructor
  · intro hsat
    rcases hd : decodeFormula xs with _ | ⟨n, f⟩
    · simp [satWord, hd] at hsat
    · have hsat_f : FiniteSearch.sat f = true := by simpa [satWord, hd] using hsat
      obtain ⟨assign, hassign⟩ := (FiniteSearch.sat_iff_satisfiable f).mp hsat_f
      have hxs_eq := decodeFormula_sound hd
      have hn_le : n ≤ xs.length + 1 := by
        rw [hxs_eq]; simp [encodeFormula]; omega
      let w := List.ofFn assign ++ List.replicate (xs.length + 1 - n) false
      have hw_len : w.length = 1 * (xs.length + 1) ^ 1 := by
        simp [w]; omega
      have htake : w.take n = List.ofFn assign := by
        dsimp only [w]
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      have heval_w : f.eval (fun i => (PNP.BinaryCounter.value (w.take n)).testBit i.val) = true := by
        have hfn : (fun i : Fin n => (PNP.BinaryCounter.value (w.take n)).testBit i.val) = assign := by
          funext i
          rw [htake, value_testBit_eq_getElem (List.ofFn assign) i.val (by simp)]
          simp
        rw [hfn]; exact hassign
      refine ⟨w, hw_len, ?_⟩
      rw [hev w hw_len]
      simp [hd, heval_w]
  · rintro ⟨w, hw_len, hevw⟩
    rw [hev w hw_len] at hevw
    rcases hd : decodeFormula xs with _ | ⟨n, f⟩
    · simp [hd] at hevw
    · simp only [hd, Option.some.injEq] at hevw
      have hsat_f : FiniteSearch.sat f = true :=
        (FiniteSearch.sat_iff_satisfiable f).mpr ⟨_, hevw⟩
      simpa [satWord, hd] using hsat_f

/-- If `InNP` is closed under complementation, then `coSatWord ∈ InNP` (since `satWord ∈ InNP`). -/
theorem np_closed_under_complement_imp_inNP_coSatWord
    (hclosed : ∀ L : Word → Bool, SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x)) :
    SATCertificate.InNP coSatWord :=
  hclosed satWord inNP_satWord

/-- If `InNP` is closed under complementation, then there exists a polynomially bounded `CookReckhowSystem` for `unSatWord`. -/
theorem np_closed_under_complement_imp_polyBounded_proofSystem
    (hclosed : ∀ L : Word → Bool, SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x)) :
    ∃ S : CookReckhowSystem, PolyBoundedFor S :=
  inNP_unSatWord_iff_polyBounded_proofSystem.mp
    (inNP_unSatWord_iff_inNP_coSatWord.mpr (np_closed_under_complement_imp_inNP_coSatWord hclosed))

/-- Polynomial-time framed word-to-word transducer on physical `BinaryMachine` via `Block 1`. -/
def PolyTimeBlockMap (f : Word → Word) : Prop :=
  ∃ (B : Block 1) (c k : Nat), 0 < B.len ∧
    (∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ k) ∧
    (∀ {p base exits} (L : List Symbol) (M : Nat), Installed B p base exits →
      ∀ x : Word, ∃ t M', t ≤ c * (x.length + 10) ^ k ∧
        Executes (step p) (base, L, none, encodeFields [x] ++ blanks M)
          t (exits 0, L, none, encodeFields [f x] ++ blanks M'))

/-- Polynomial-time many-one reduction realized by a `PolyTimeBlockMap`. -/
def PolyTimeReduces (L₁ L₂ : Word → Bool) : Prop :=
  ∃ f : Word → Word, PolyTimeBlockMap f ∧ ∀ x : Word, L₁ x = L₂ (f x)

/-- Applies a reduction block `B` to the extracted input `x`, then assembles `[pairProof (f x) (rest.take L_pf)]` and drops the 12 scratch prefix fields. -/
def reduceBuildPairAfterParse (B : Block 1) : Block 1 :=
  (pushFieldIrred 10).seq
    ((acrossFields1_irred 8 takeFromAtUnary).seq
      ((pushFieldIrred 11).seq
        ((mapScanIrred 6 4 (fun b => [b])).seq
          ((acrossFields1_irred 11 B).seq
            ((pushFieldIrred 12).seq
              ((mapScanIrred 11 0 (fun _ => [true])).seq
                ((appendConstIrred 12 [false]).seq
                  ((mapScanIrred 11 0 (fun b => [b])).seq
                    ((mapScanIrred 10 1 (fun b => [b])).seq
                      (dropPrefixFields 12))))))))))

/-- `reduceBuildPairAfterParse B` has positive state count. -/
theorem reduceBuildPairAfterParse_len_pos (B : Block 1) :
    0 < (reduceBuildPairAfterParse B).len := by
  simp [reduceBuildPairAfterParse, pushFieldIrred_len_pos]

private theorem reduceBuildPair_bound_aux
    (c_f k_f z_len x_len w_len L_pf rest_len pf_len fx_len
      t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 : Nat)
    (hx_z : x_len ≤ z_len) (hw_z : w_len ≤ z_len)
    (hL_z : L_pf ≤ z_len) (hr_z : rest_len ≤ z_len) (hpf_z : pf_len ≤ z_len)
    (ht1 : t1 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + 0)))))))))) + 2)
    (ht2 : t2 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + 0)))))))) +
      80 * (L_pf + rest_len + 10) ^ 3 + 1)
    (ht3 : t3 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0))))))))))) + 2)
    (ht4 : t4 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (z_len + 2 + 0)))))) +
      (x_len + 1) * (2 * x_len + 2 * (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0)))) +
        2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht5 : t5 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0))))))))))) +
      c_f * (x_len + 10) ^ k_f + 1)
    (ht6 : t6 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 +
        (fx_len + 2 + 0)))))))))))) + 2)
    (ht7 : t7 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0))))))))))) +
      (fx_len + 1) * (2 * fx_len + 2 * 0 + 2 * (0 + fx_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht8 : t8 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 +
        (fx_len + 2 + 0)))))))))))) + 2 * fx_len + 3 * 1 + 5)
    (ht9 : t9 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0))))))))))) +
      (fx_len + 1) * (2 * fx_len + 2 * 0 + 2 * ((fx_len + 1) + fx_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht10 : t10 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + 0)))))))))) +
      (pf_len + 1) * (2 * pf_len + 2 * (fx_len + 2 + 0) +
        2 * ((2 * fx_len + 1) + pf_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht11 : t11 ≤ 40 * ((z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 +
      (x_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 +
        (fx_len + 2 + 0)))))))))))) + (2 * fx_len + pf_len + 1) + 10) ^ 3) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + t11))))))))) ≤
      (c_f + 350000) * (z_len + fx_len + 10) ^ (max 3 k_f) := by
  let S := z_len + fx_len + 10; have hS_def : z_len + fx_len + 10 = S := rfl
  let K_b := max 3 k_f
  change t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + t11))))))))) ≤ (c_f + 350000) * S ^ K_b
  have hS10 : 10 ≤ S := by clear * - hS_def; omega
  have hS1 : 1 ≤ S := by clear * - hS10; omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have hS10_sq : 10 * S ≤ S ^ 2 := by
    have := Nat.mul_le_mul_right S hS10; rwa [← Nat.pow_two] at this
  have hS3_Kb : S ^ 3 ≤ S ^ K_b := Nat.pow_le_pow_right hS1 (Nat.le_max_left 3 k_f)
  have hSk_Kb : S ^ k_f ≤ S ^ K_b := Nat.pow_le_pow_right hS1 (Nat.le_max_right 3 k_f)
  have h1_Kb : 1 ≤ S ^ K_b := Nat.one_le_pow K_b S hS1
  have hS_Kb : S ≤ S ^ K_b := Nat.le_trans hS_sq (Nat.le_trans hS2_3 hS3_Kb)
  have hp2 := Nat.pow_le_pow_left (show L_pf + rest_len + 10 ≤ 2 * S by clear * - hL_z hr_z hS_def; omega) 3
  rw [Nat.mul_pow] at hp2
  have hp5 := Nat.pow_le_pow_left (show x_len + 10 ≤ S by clear * - hx_z hS_def; omega) k_f
  have hm5 := Nat.mul_le_mul_left c_f hp5
  have hm5' := Nat.le_trans hm5 (Nat.mul_le_mul_left c_f hSk_Kb)
  have hp11 := Nat.pow_le_pow_left
    (show (z_len + 2 + (z_len + 2 + (x_len + 2 + (w_len + 2 + (x_len + 2 + (z_len + 2 +
        (x_len + 2 + (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 +
          (fx_len + 2 + 0)))))))))))) + (2 * fx_len + pf_len + 1) + 10 ≤ 20 * S by
      clear * - hx_z hw_z hL_z hr_z hpf_z hS_def; omega) 3
  rw [Nat.mul_pow] at hp11
  have hlin : t1 + t3 + t6 + t8 ≤ 200 * S := by
    clear * - hx_z hw_z hL_z hr_z hpf_z hS_def ht1 ht3 ht6 ht8 hS1; omega
  have h4_b : t4 ≤ 30 * S ^ 2 := by
    clear * - ht4 hx_z hw_z hL_z hr_z hpf_z hS_def hS_sq hS10_sq
    have hm := Nat.mul_le_mul (show x_len + 1 ≤ S by omega)
      (show 2 * x_len + 2 * (w_len + 2 + (L_pf + 2 + (rest_len + 2 + (pf_len + 2 + 0)))) +
          2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 25 * S by omega)
    rw [mul_left_sq] at hm; omega
  have h7_b : t7 ≤ 20 * S ^ 2 := by
    clear * - ht7 hx_z hw_z hL_z hr_z hpf_z hS_def hS_sq hS10_sq
    have hm := Nat.mul_le_mul (show fx_len + 1 ≤ S by omega)
      (show 2 * fx_len + 2 * 0 + 2 * (0 + fx_len * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 15 * S by omega)
    rw [mul_left_sq] at hm; omega
  have h9_b : t9 ≤ 20 * S ^ 2 := by
    clear * - ht9 hx_z hw_z hL_z hr_z hpf_z hS_def hS_sq hS10_sq
    have hm := Nat.mul_le_mul (show fx_len + 1 ≤ S by omega)
      (show 2 * fx_len + 2 * 0 + 2 * ((fx_len + 1) + fx_len * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 15 * S by omega)
    rw [mul_left_sq] at hm; omega
  have h10_b : t10 ≤ 25 * S ^ 2 := by
    clear * - ht10 hx_z hw_z hL_z hr_z hpf_z hS_def hS_sq hS10_sq
    have hm := Nat.mul_le_mul (show pf_len + 1 ≤ S by omega)
      (show 2 * pf_len + 2 * (fx_len + 2 + 0) + 2 * ((2 * fx_len + 1) + pf_len * (1 + 1)) +
          3 * (1 + 1) + 16 ≤ 20 * S by omega)
    rw [mul_left_sq] at hm; omega
  have h2_b : t2 ≤ 700 * S ^ 3 := by clear * - ht2 hp2 hS_def hx_z hw_z hL_z hr_z hpf_z hS_sq hS2_3; omega
  have h5_b : t5 ≤ c_f * S ^ K_b + 30 * S := by clear * - ht5 hm5' hS_def hx_z hw_z hL_z hr_z hpf_z hS1; omega
  have h11_b : t11 ≤ 320000 * S ^ 3 := by
    have hm11 := Nat.mul_le_mul_left 40 hp11
    rw [← Nat.mul_assoc, show 40 * 20 ^ 3 = 320000 from rfl] at hm11
    exact Nat.le_trans ht11 hm11
  have hmid : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + t11))))))))) ≤
      c_f * S ^ K_b + 350000 * S ^ 3 := by
    clear * - hlin h4_b h7_b h9_b h10_b h2_b h5_b h11_b hS_sq hS2_3; omega
  rw [Nat.add_mul]
  exact Nat.le_trans hmid (Nat.add_le_add_left (Nat.mul_le_mul_left 350000 hS3_Kb) _)

/-- Execution and polynomial step bound for `reduceBuildPairAfterParse B`: transforms the post-parse tape into `[pairProof (f x) (rest.take L_pf)]` when `B` computes `f`. -/
theorem reduceBuildPairAfterParse_exec {f : Word → Word} {B : Block 1} {c_f k_f : Nat}
    (hBpos : 0 < B.len)
    (hB : ∀ {p' base' exits'} (L : List Symbol) (M : Nat), Installed B p' base' exits' →
      ∀ x : Word, ∃ t M', t ≤ c_f * (x.length + 10) ^ k_f ∧
        Executes (step p') (base', L, none, encodeFields [x] ++ blanks M)
          t (exits' 0, L, none, encodeFields [f x] ++ blanks M'))
    {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (reduceBuildPairAfterParse B) p base exits)
    (x w rest : Word) (L_pf : Nat)
    (hw_eq : w = List.replicate L_pf true ++ false :: rest) (M : Nat) :
    let z := x ++ w
    let pf := rest.take L_pf
    let S := z.length + (f x).length + 10
    ∃ tf M', tf ≤ (c_f + 350000) * S ^ (max 3 k_f) ∧
      Executes (step p)
        (base, [], none,
          encodeFields [z, List.replicate z.length true, List.replicate x.length true,
            w, List.replicate x.length true, z, x, w, List.replicate L_pf true, rest] ++ blanks M)
        tf (exits 0, [], none, encodeFields [pairProof (f x) pf] ++ blanks M') := by
  dsimp only
  unfold reduceBuildPairAfterParse at h
  have j1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have j2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j9 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j10 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j11 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  set z := x ++ w
  set u_z := List.replicate z.length true
  set u_x := List.replicate x.length true
  set u_L := List.replicate L_pf true
  set pf := rest.take L_pf
  set pre8 : List Word := [z, u_z, u_x, w, u_x, z, x, w]
  set pre10 : List Word := [z, u_z, u_x, w, u_x, z, x, w, u_L, rest]
  set pre11 : List Word := [z, u_z, u_x, w, u_x, z, x, w, u_L, rest, pf]
  set pre12 : List Word := [z, u_z, u_x, w, u_x, z, x, w, u_L, rest, pf, f x]
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec pre10 rfl j1 [] M
  obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields1_irred_exec pre8 j2
    (L := []) (R := encodeFields [u_L, rest, []] ++ blanks M1)
    (P := fun R2 => ∃ M2, R2 = encodeFields [u_L, rest, pf] ++ blanks M2)
    (Bnd := 80 * (L_pf + rest.length + 10) ^ 3)
    (fun hiTk => by
      rw [entry_of_pos takeFromAtUnary_len_pos]
      obtain ⟨ttk, M2, httk, hextk⟩ := takeFromAtUnary_exec hiTk L_pf rest _ M1
      exact ⟨ttk, _, httk, ⟨M2, rfl⟩, hextk⟩)
  have he2_in : encodeFields pre8 ++ (encodeFields [u_L, rest, []] ++ blanks M1) =
      encodeFields (pre10 ++ [[]]) ++ blanks M1 := ef_app _ _ _
  have he2_out : encodeFields pre8 ++ (encodeFields [u_L, rest, pf] ++ blanks M2) =
      encodeFields pre11 ++ blanks M2 := ef_app _ _ _
  rw [he2_in, he2_out] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec pre11 rfl j3 [] M2
  obtain ⟨t4, M4, ht4, e4⟩ :=
    mapScanIrred_exec [z, u_z, u_x, w, u_x, z] [w, u_L, rest, pf] (fun b => [b]) x [] rfl rfl j4 [] M3
  simp only [List.nil_append, flatMap_singleton_id] at e4
  have he4_in : [z, u_z, u_x, w, u_x, z] ++ x :: ([w, u_L, rest, pf] ++ [[]]) = pre11 ++ [[]] := rfl
  have he4_out : [z, u_z, u_x, w, u_x, z] ++ x :: ([w, u_L, rest, pf] ++ [x]) = pre11 ++ [x] := rfl
  rw [he4_in, he4_out] at e4
  obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields1_irred_exec pre11 j5
    (L := []) (R := encodeFields [x] ++ blanks M4)
    (P := fun R5 => ∃ M5, R5 = encodeFields [f x] ++ blanks M5)
    (Bnd := c_f * (x.length + 10) ^ k_f)
    (fun hiB => by
      rw [entry_of_pos hBpos]
      obtain ⟨tb, Mb, htb, hexb⟩ := hB (leftStack pre11 []) M4 hiB x
      exact ⟨tb, _, htb, ⟨Mb, rfl⟩, hexb⟩)
  have he5_in : encodeFields pre11 ++ (encodeFields [x] ++ blanks M4) =
      encodeFields (pre11 ++ [x]) ++ blanks M4 := ef_app _ _ _
  have he5_out : encodeFields pre11 ++ (encodeFields [f x] ++ blanks M5) =
      encodeFields pre12 ++ blanks M5 := ef_app _ _ _
  rw [he5_in, he5_out] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := pushFieldIrred_exec pre12 rfl j6 [] M5
  obtain ⟨t7, M7, ht7, e7⟩ :=
    mapScanIrred_exec pre11 [] (fun _ => [true]) (f x) [] rfl rfl j7 [] M6
  have hufx_fl : (f x).flatMap (fun _ => [true]) = List.replicate (f x).length true := flatMap_const_true (f x)
  simp only [List.nil_append, hufx_fl] at e7
  set u_fx := List.replicate (f x).length true
  have he7_in : pre11 ++ (f x) :: [[]] = pre12 ++ [[]] := rfl
  have he7_out : pre11 ++ (f x) :: [u_fx] = pre12 ++ [u_fx] := rfl
  rw [he7_in, he7_out] at e7
  obtain ⟨t8, M8, ht8, e8⟩ := appendConstIrred_exec pre12 u_fx [false] rfl j8 [] M7
  have hun_eq : u_fx ++ [false] = unary (f x).length := rfl
  rw [hun_eq] at e8
  obtain ⟨t9, M9, ht9, e9⟩ :=
    mapScanIrred_exec pre11 [] (fun b => [b]) (f x) (unary (f x).length) rfl rfl j9 [] M8
  simp only [flatMap_singleton_id] at e9
  have he9_in : pre11 ++ (f x) :: ([] ++ [unary (f x).length]) = pre12 ++ [unary (f x).length] := rfl
  have he9_out : pre11 ++ (f x) :: ([] ++ [unary (f x).length ++ f x]) =
      pre12 ++ [unary (f x).length ++ f x] := rfl
  rw [he9_in, he9_out] at e9
  obtain ⟨t10, M10, ht10, e10⟩ :=
    mapScanIrred_exec [z, u_z, u_x, w, u_x, z, x, w, u_L, rest] [f x] (fun b => [b]) pf
      (unary (f x).length ++ f x) rfl rfl j10 [] M9
  simp only [flatMap_singleton_id] at e10
  have he10_in : [z, u_z, u_x, w, u_x, z, x, w, u_L, rest] ++ pf :: ([f x] ++ [unary (f x).length ++ f x]) =
      pre12 ++ [unary (f x).length ++ f x] := rfl
  have he10_out : [z, u_z, u_x, w, u_x, z, x, w, u_L, rest] ++ pf :: ([f x] ++ [unary (f x).length ++ f x ++ pf]) =
      pre12 ++ [pairProof (f x) pf] := rfl
  rw [he10_in, he10_out] at e10
  obtain ⟨t11, M11, ht11, e11⟩ := dropPrefixFields_exec 12 pre12 rfl (pairProof (f x) pf) j11 M10
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 8 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 11)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 6 4 _)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 11 _)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 12)] at e5
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 11 0 _)] at e6
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 12 _)] at e7
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 11 0 _)] at e8
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 10 1 _)] at e9
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 12)] at e10
  have hx_z : x.length ≤ z.length := by dsimp only [z]; simp
  have hw_z : w.length ≤ z.length := by dsimp only [z]; simp
  have hL_z : L_pf ≤ z.length := by
    have : L_pf ≤ w.length := by rw [hw_eq]; simp [u_L]
    omega
  have hr_z : rest.length ≤ z.length := by
    have : rest.length ≤ w.length := by rw [hw_eq]; simp [u_L]; omega
    omega
  have hpf_z : pf.length ≤ z.length := by
    have : pf.length ≤ rest.length := by simp [pf]
    omega
  have hun_len : (unary (f x).length).length = (f x).length + 1 := unary_length (f x).length
  have hunfx_len : (unary (f x).length ++ f x).length = 2 * (f x).length + 1 := by simp; omega
  have hpp_len : (pairProof (f x) pf).length = 2 * (f x).length + pf.length + 1 := pairProof_length (f x) pf
  simp only [pre8, pre10, pre11, pre12, fieldsCost, u_z, u_x, u_L, u_fx, hun_len, hunfx_len, hpp_len,
    List.length_replicate, List.length_nil, List.length_singleton, max_self] at ht1 ht2 ht3 ht4 ht5
  simp only [pre8, pre10, pre11, pre12, fieldsCost, u_z, u_x, u_L, u_fx, hun_len, hunfx_len, hpp_len,
    List.length_replicate, List.length_nil, List.length_singleton, max_self] at ht6 ht7 ht8 ht9 ht10 ht11
  exact ⟨_, M11, reduceBuildPair_bound_aux c_f k_f z.length x.length w.length L_pf rest.length pf.length (f x).length
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 hx_z hw_z hL_z hr_z hpf_z
    ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5
      (execComp e6 (execComp e7 (execComp e8 (execComp e9 (execComp e10 e11)))))))))⟩

attribute [irreducible] reduceBuildPairAfterParse

/-- Full many-one NP preprocessing block: splits `z = x ++ w`, parses `w`, computes `f x` via `B`, and emits `[pairProof (f x) (rest.take L_pf)]` on exit `0`. -/
def reducePreprocessBlock (cw kw : Nat) (B : Block 1) : Block 2 :=
  ((pushFieldIrred 1).seq
    ((mapScanIrred 0 0 (fun _ => [true])).seq
      ((pushFieldIrred 2).seq (findSplitLoop cw kw)))).seq2
    (passJump 1)
    (sliceXWBlock.seq
      ((acrossFields2_irred 7 headerGenBlock).seq2
        (passJump 1)
        ((acrossFields2_irred 7 (tailAfterZeroBlock 1)).seq2
          (passJump 1)
          ((reduceBuildPairAfterParse B).seq (passJump 0)))))

/-- `reducePreprocessBlock cw kw B` has positive state count. -/
theorem reducePreprocessBlock_len_pos (cw kw : Nat) (B : Block 1) :
    0 < (reducePreprocessBlock cw kw B).len := by
  simp [reducePreprocessBlock, pushFieldIrred_len_pos]

/-- Polynomial degree of the step bound for `reducePreprocessBlock` given witness degree `kw` and reduction degree `k_f`. -/
def reducePreprocessDeg (kw k_f : Nat) : Nat :=
  max (2 * kw + 5) ((k_f + 1) * max 3 k_f)

/-- Constant factor in the polynomial step bound for `reducePreprocessBlock`. -/
def reducePreprocessCost (cw kw c_f k_f : Nat) : Nat :=
  (findSplitStepCost cw kw + c_f + 400000) * (c_f + 2) ^ (max 3 k_f) *
    10 ^ (reducePreprocessDeg kw k_f)

/-- Execution of `reducePreprocessBlock cw kw B` on `z = x ++ w`: outputs `[pairProof (f x) (rest.take L_pf)]` on exit `0` when `w` parses as `unary L_pf ++ rest`, or exits `1` otherwise. -/
theorem reducePreprocessBlock_exec {f : Word → Word} {B : Block 1} {c_f k_f : Nat}
    (hflen : ∀ x : Word, (f x).length ≤ c_f * (x.length + 1) ^ k_f)
    (hBpos : 0 < B.len)
    (hB : ∀ {p' base' exits'} (L : List Symbol) (M : Nat), Installed B p' base' exits' →
      ∀ x : Word, ∃ t M', t ≤ c_f * (x.length + 10) ^ k_f ∧
        Executes (step p') (base', L, none, encodeFields [x] ++ blanks M)
          t (exits' 0, L, none, encodeFields [f x] ++ blanks M'))
    {p : Program} {cw : Nat} (hcw : 1 ≤ cw) (kw : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (reducePreprocessBlock cw kw B) p base exits)
    (x w : Word) (hw : w.length = cw * (x.length + 1) ^ kw) :
    let z := x ++ w
    let K_r := reducePreprocessDeg kw k_f
    match parseUnary w with
    | none =>
        ∃ tf td, tf + 3 ≤ reducePreprocessCost cw kw c_f k_f * (z.length + 1) ^ K_r ∧
          Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf (exits 1, td)
    | some (L_pf, rest) =>
        ∃ tf M', tf + 3 ≤ reducePreprocessCost cw kw c_f k_f * (z.length + 1) ^ K_r ∧
          Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf
            (exits 0, [], none, encodeFields [pairProof (f x) (rest.take L_pf)] ++ blanks M') := by
  dsimp only
  set z := x ++ w
  set S := z.length + 10
  set S_f := z.length + (f x).length + 10
  set K_b := max 3 k_f
  set K_r := reducePreprocessDeg kw k_f
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hKb3 : 3 ≤ K_b := Nat.le_max_left 3 k_f
  have h3_Kb : 3 ≤ (k_f + 1) * K_b := by
    calc 3 ≤ K_b := hKb3
      _ = 1 * K_b := (Nat.one_mul K_b).symm
      _ ≤ (k_f + 1) * K_b := Nat.mul_le_mul_right K_b (by omega)
  have h3_Kr : S ^ 3 ≤ S ^ K_r :=
    Nat.pow_le_pow_right hS1 (Nat.le_trans h3_Kb (Nat.le_max_right _ _))
  have h2_Kr : S ^ 2 ≤ S ^ K_r :=
    Nat.pow_le_pow_right hS1 (by dsimp only [K_r, reducePreprocessDeg]; omega)
  have hKp_Kr : S ^ (2 * kw + 5) ≤ S ^ K_r :=
    Nat.pow_le_pow_right hS1 (Nat.le_max_left _ _)
  have h1_Kr : 1 ≤ S ^ K_r := Nat.one_le_pow K_r S hS1
  have h1_cfKb : 1 ≤ (c_f + 2) ^ K_b := Nat.one_le_pow K_b (c_f + 2) (by omega)
  have hS_scale : S ^ K_r ≤ 10 ^ K_r * (z.length + 1) ^ K_r := by
    have hp := Nat.pow_le_pow_left (show S ≤ 10 * (z.length + 1) by dsimp only [S]; omega) K_r
    rwa [Nat.mul_pow] at hp
  have hSf_up : S_f ≤ (c_f + 2) * S ^ (k_f + 1) := by
    have hx_z : x.length ≤ z.length := by dsimp only [z]; simp
    have hp := Nat.pow_le_pow_left (show x.length + 1 ≤ S by dsimp only [S]; omega) k_f
    have hk := Nat.pow_le_pow_right hS1 (show k_f ≤ k_f + 1 by omega)
    have hfx : (f x).length ≤ c_f * S ^ (k_f + 1) :=
      Nat.le_trans (hflen x) (Nat.mul_le_mul_left c_f (Nat.le_trans hp hk))
    have hS_k1 : S ≤ S ^ (k_f + 1) := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ (k_f + 1) := Nat.pow_le_pow_right hS1 (by omega)
    dsimp only [S_f, S] at hfx hS_k1 ⊢; rw [Nat.add_mul]; omega
  have hSf_scale : S_f ^ K_b ≤ (c_f + 2) ^ K_b * S ^ K_r := by
    have hp := Nat.pow_le_pow_left hSf_up K_b
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have hS_pow := Nat.pow_le_pow_right hS1 (Nat.le_max_right (2 * kw + 5) ((k_f + 1) * K_b))
    exact Nat.le_trans hp (Nat.mul_le_mul_left _ hS_pow)
  have hscale_S : ∀ A : Nat, A * S ^ K_r ≤
      A * (c_f + 2) ^ K_b * 10 ^ K_r * (z.length + 1) ^ K_r := by
    intro A
    calc A * S ^ K_r
        ≤ A * (10 ^ K_r * (z.length + 1) ^ K_r) := Nat.mul_le_mul_left A hS_scale
      _ ≤ (A * (c_f + 2) ^ K_b) * (10 ^ K_r * (z.length + 1) ^ K_r) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right A h1_cfKb)
      _ = A * (c_f + 2) ^ K_b * 10 ^ K_r * (z.length + 1) ^ K_r := by repeat rw [← Nat.mul_assoc]
  unfold reducePreprocessBlock at h
  obtain ⟨iFind, _, iAfterFind⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have iSl := iAfterFind.seq_left (Or.inl (by decide))
  obtain ⟨iHdr, iRej1, iAfterHdr⟩ := iAfterFind.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨iTail, _, iBuild⟩ := iAfterHdr.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := findSplitInitAndLoop_exec hcw kw iFind x w hw 0
  rw [exits2_one, entry_of_pos (Nat.add_pos_left sliceXWBlock_len_pos _)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := sliceXWBlock_exec iSl x w M1
  change t2 ≤ 1300 * S ^ 3 at ht2
  rw [exits1_app, entry_of_pos (by simp [acrossFields2_irred_len_pos])] at e2
  set pre7 : List Word := [z, List.replicate z.length true, List.replicate x.length true,
    w, List.replicate x.length true, z, x]
  have hpre7_fc : fieldsCost pre7 ≤ 9 * S := by
    simp only [pre7, fieldsCost, List.length_replicate]
    have : x.length ≤ z.length := by dsimp only [z]; simp
    have : w.length ≤ z.length := by dsimp only [z]; simp
    dsimp only [S]; omega
  have hw_z : w.length ≤ z.length := by dsimp only [z]; simp
  rcases hp : parseUnary w with _ | ⟨L_pf, rest⟩
  · obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields2_irred_exec pre7 iHdr
      (L := []) (R := encodeFields [w] ++ blanks M2)
      (P := fun R3 => ∃ M3, R3 = encodeFields [w, List.replicate w.length true] ++ blanks M3)
      (Bnd := 40 * (w.length + 10) ^ 2)
      (ei := 0)
      (fun hiH => by
        have hh := headerGenBlock_exec hiH w (leftStack pre7 []) M2
        simp only [hp] at hh
        obtain ⟨th, M3, hth, hexh⟩ := hh
        exact ⟨th, _, hth, ⟨M3, rfl⟩, hexh⟩)
    have he3_in : encodeFields pre7 ++ (encodeFields [w] ++ blanks M2) =
        encodeFields [z, List.replicate z.length true, List.replicate x.length true,
          w, List.replicate x.length true, z, x, w] ++ blanks M2 := by
      rw [← List.append_assoc, ← encodeFields_append]; rfl
    rw [he3_in, exits2_zero, entry_of_pos (passJump_len_pos 1)] at e3
    have ht1_K : t1 ≤ (findSplitStepCost cw kw + 50) * S ^ K_r :=
      Nat.le_trans ht1 (Nat.mul_le_mul_left _ hKp_Kr)
    have ht2_K : t2 ≤ 1300 * S ^ K_r := Nat.le_trans ht2 (Nat.mul_le_mul_left 1300 h3_Kr)
    have ht3_K : t3 ≤ 200 * S ^ K_r := by
      have hp2 := Nat.pow_le_pow_left (show w.length + 10 ≤ S by dsimp only [S]; omega) 2
      have hS_K : S ≤ S ^ K_r := by
        calc S = S ^ 1 := (Nat.pow_one S).symm
          _ ≤ S ^ 2 := Nat.pow_le_pow_right hS1 (by decide)
          _ ≤ S ^ K_r := h2_Kr
      omega
    have hpre_K : (t1 + (t2 + (t3 + 1))) + 3 ≤ (findSplitStepCost cw kw + c_f + 400000) * S ^ K_r := by
      rw [Nat.add_mul] at ht1_K; rw [Nat.add_mul, Nat.add_mul]; omega
    have ht_all : (t1 + (t2 + (t3 + 1))) + 3 ≤ reducePreprocessCost cw kw c_f k_f * (z.length + 1) ^ K_r :=
      Nat.le_trans hpre_K (hscale_S _)
    exact ⟨t1 + (t2 + (t3 + 1)), _, ht_all,
      execComp e1 (execComp e2 (execComp e3 (passJump_exec iRej1 _)))⟩
  · have hw_eq : w = List.replicate L_pf true ++ false :: rest := by
      simpa [unary] using parseUnary_sound hp
    have hLw : L_pf + 1 ≤ w.length := by rw [hw_eq]; simp
    obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields2_irred_exec pre7 iHdr
      (L := []) (R := encodeFields [w] ++ blanks M2)
      (P := fun R3 => ∃ M3, R3 = encodeFields [w, List.replicate L_pf true] ++ blanks M3)
      (Bnd := 40 * (w.length + 10) ^ 2)
      (ei := 1)
      (fun hiH => by
        have hh := headerGenBlock_exec hiH w (leftStack pre7 []) M2
        simp only [hp] at hh
        obtain ⟨_, th, M3, hth, hexh⟩ := hh
        exact ⟨th, _, hth, ⟨M3, rfl⟩, hexh⟩)
    have he3_in : encodeFields pre7 ++ (encodeFields [w] ++ blanks M2) =
        encodeFields [z, List.replicate z.length true, List.replicate x.length true,
          w, List.replicate x.length true, z, x, w] ++ blanks M2 := ef_app _ _ _
    rw [he3_in, exits2_one, entry_of_pos (by simp [acrossFields2_irred_len_pos])] at e3
    obtain ⟨t4, R4, ht4, ⟨M4, rfl⟩, e4⟩ := acrossFields2_irred_exec pre7 iTail
      (L := []) (R := encodeFields [w, List.replicate L_pf true] ++ blanks M3)
      (P := fun R4 => ∃ M4, R4 = encodeFields [w, List.replicate L_pf true, rest] ++ blanks M4)
      (Bnd := 40 * (w.length + (L_pf + 2 + 0) + 10) ^ 2)
      (ei := 1)
      (fun hiTl => by
        have htl := tailAfterZeroBlock_any_exec [List.replicate L_pf true] rfl hiTl w (leftStack pre7 []) M3
        simp only [hp] at htl
        obtain ⟨_, ttl, M4, httl, hextl⟩ := htl
        simp only [fieldsCost, List.length_replicate, List.singleton_append] at httl hextl
        exact ⟨ttl, _, httl, ⟨M4, rfl⟩, hextl⟩)
    have he4_out : encodeFields pre7 ++ (encodeFields [w, List.replicate L_pf true, rest] ++ blanks M4) =
        encodeFields [z, List.replicate z.length true, List.replicate x.length true,
          w, List.replicate x.length true, z, x, w, List.replicate L_pf true, rest] ++ blanks M4 := ef_app _ _ _
    rw [he4_out, exits2_one, entry_of_pos (Nat.add_pos_left (reduceBuildPairAfterParse_len_pos B) _)] at e4
    obtain ⟨t5, M5, ht5, e5⟩ :=
      reduceBuildPairAfterParse_exec hBpos hB (iBuild.seq_left (Or.inl Nat.zero_lt_two)) x w rest L_pf hw_eq M4
    change t5 ≤ (c_f + 350000) * S_f ^ K_b at ht5
    rw [exits1_app, entry_of_pos (passJump_len_pos 0)] at e5
    have e6 := passJump_exec iBuild.seq_right
      ([], none, encodeFields [pairProof (f x) (rest.take L_pf)] ++ blanks M5)
    have hS_K : S ≤ S ^ K_r := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ 2 := Nat.pow_le_pow_right hS1 (by decide)
        _ ≤ S ^ K_r := h2_Kr
    have ht1_K : t1 ≤ (findSplitStepCost cw kw + 50) * S ^ K_r :=
      Nat.le_trans ht1 (Nat.mul_le_mul_left _ hKp_Kr)
    have ht2_K : t2 ≤ 1300 * S ^ K_r := Nat.le_trans ht2 (Nat.mul_le_mul_left 1300 h3_Kr)
    have ht3_K : t3 ≤ 200 * S ^ K_r := by
      have hp2 := Nat.pow_le_pow_left (show w.length + 10 ≤ S by dsimp only [S]; omega) 2
      omega
    have ht4_K : t4 ≤ 300 * S ^ K_r := by
      have hp2 := Nat.pow_le_pow_left
        (show w.length + (L_pf + 2 + 0) + 10 ≤ 2 * S by dsimp only [S]; omega) 2
      rw [Nat.mul_pow] at hp2
      omega
    have h1234 : t1 + t2 + t3 + t4 + 4 ≤ (findSplitStepCost cw kw + 2050) * S ^ K_r := by
      rw [Nat.add_mul] at ht1_K ⊢; omega
    have h1234_b : t1 + t2 + t3 + t4 + 4 ≤
        (findSplitStepCost cw kw + 2050) * (c_f + 2) ^ K_b * S ^ K_r :=
      Nat.le_trans h1234 (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ h1_cfKb))
    have ht5_b : t5 ≤ (c_f + 350000) * (c_f + 2) ^ K_b * S ^ K_r := by
      have h := Nat.le_trans ht5 (Nat.mul_le_mul_left _ hSf_scale)
      rwa [← Nat.mul_assoc] at h
    have hsum_K : (t1 + t2 + t3 + t4 + 4) + t5 ≤
        (findSplitStepCost cw kw + c_f + 400000) * (c_f + 2) ^ K_b * S ^ K_r := by
      have hadd := Nat.add_le_add h1234_b ht5_b
      rw [← Nat.add_mul, ← Nat.add_mul] at hadd
      exact Nat.le_trans hadd (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (show findSplitStepCost cw kw + 2050 + (c_f + 350000) ≤
          findSplitStepCost cw kw + c_f + 400000 by omega)))
    have ht_all : (t1 + (t2 + (t3 + (t4 + (t5 + 1))))) + 3 ≤
        reducePreprocessCost cw kw c_f k_f * (z.length + 1) ^ K_r := by
      have hsub : (t1 + (t2 + (t3 + (t4 + (t5 + 1))))) + 3 = (t1 + t2 + t3 + t4 + 4) + t5 := by omega
      rw [hsub]
      calc (t1 + t2 + t3 + t4 + 4) + t5
          ≤ (findSplitStepCost cw kw + c_f + 400000) * (c_f + 2) ^ K_b * S ^ K_r := hsum_K
        _ ≤ (findSplitStepCost cw kw + c_f + 400000) * (c_f + 2) ^ K_b *
              (10 ^ K_r * (z.length + 1) ^ K_r) := Nat.mul_le_mul_left _ hS_scale
        _ = reducePreprocessCost cw kw c_f k_f * (z.length + 1) ^ K_r := by
              dsimp only [reducePreprocessCost]; rw [← Nat.mul_assoc]
    exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + 1)))), M5, ht_all,
      execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))⟩

/-- `InNP` is closed downward under polynomial-time block-map reductions (`PolyTimeReduces L₁ L₂ → InNP L₂ → InNP L₁`). -/
theorem inNP_of_polyTimeReduces {L₁ L₂ : Word → Bool}
    (hred : PolyTimeReduces L₁ L₂) (hL₂ : SATCertificate.InNP L₂) :
    SATCertificate.InNP L₁ := by
  obtain ⟨f, ⟨B, c_f, k_f, hBpos, hflen, hB⟩, hcorr⟩ := hred
  obtain ⟨V, cp, kp, hpoly⟩ := inNP_imp_exists_polyBounded_verifier hL₂
  set cw := 2 * cp * (c_f + 1) ^ kp + 2
  set kw := k_f * kp
  have hcw1 : 1 ≤ cw := by dsimp only [cw]; omega
  set K_r := reducePreprocessDeg kw k_f
  set K_tot := max ((kw + 1) * K_r) ((k_f + kw) * V.k)
  set C_pre := reducePreprocessCost cw kw c_f k_f * (cw + 1) ^ K_r
  set C_ver := V.c * (2 * c_f + cw + 2) ^ V.k
  set ct := C_pre + C_ver + 10
  set p_np := branchPreprocessProgram (reducePreprocessBlock cw kw B) V.prog
  refine ⟨p_np, cw, kw, ct, K_tot, fun x => ?_⟩
  have hlen_z : ∀ {w : Word}, w.length = cw * (x.length + 1) ^ kw →
      (x ++ w).length + 1 ≤ (cw + 1) * (x.length + 1) ^ (kw + 1) := by
    intro w hw
    have h1_kw : (x.length + 1) ^ 1 ≤ (x.length + 1) ^ (kw + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hkw_1 : (x.length + 1) ^ kw ≤ (x.length + 1) ^ (kw + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.pow_one] at h1_kw
    have m1 := Nat.mul_le_mul_left cw hkw_1
    simp only [List.length_append, hw, Nat.add_mul, Nat.one_mul]
    omega
  have hpre_fuel : ∀ {w : Word}, w.length = cw * (x.length + 1) ^ kw →
      reducePreprocessCost cw kw c_f k_f * ((x ++ w).length + 1) ^ K_r ≤
        C_pre * (x.length + 1) ^ K_tot := by
    intro w hw
    have hp := Nat.pow_le_pow_left (hlen_z hw) K_r
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have hK := Nat.pow_le_pow_right (show 1 ≤ x.length + 1 by omega)
      (Nat.le_max_left ((kw + 1) * K_r) ((k_f + kw) * V.k))
    have hp' := Nat.le_trans hp (Nat.mul_le_mul_left _ hK)
    have hm := Nat.mul_le_mul_left (reducePreprocessCost cw kw c_f k_f) hp'
    rwa [← Nat.mul_assoc] at hm
  have hver_fuel : ∀ {w pf : Word}, w.length = cw * (x.length + 1) ^ kw →
      pf.length ≤ w.length →
      V.c * ((pairProof (f x) pf).length + 1) ^ V.k ≤ C_ver * (x.length + 1) ^ K_tot := by
    intro w pf hw hpf_w
    have h1_kf : 1 ≤ (x.length + 1) ^ k_f := Nat.one_le_pow k_f (x.length + 1) (by omega)
    have hk_f_tot : (x.length + 1) ^ k_f ≤ (x.length + 1) ^ (k_f + kw) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hkw_tot : (x.length + 1) ^ kw ≤ (x.length + 1) ^ (k_f + kw) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h1_tot : 1 ≤ (x.length + 1) ^ (k_f + kw) :=
      Nat.one_le_pow (k_f + kw) (x.length + 1) (by omega)
    have hfx := Nat.le_trans (hflen x) (Nat.mul_le_mul_left c_f hk_f_tot)
    have hpf := Nat.le_trans hpf_w (Nat.le_trans (by rw [hw]) (Nat.mul_le_mul_left cw hkw_tot))
    have hpp : (pairProof (f x) pf).length + 1 ≤ (2 * c_f + cw + 2) * (x.length + 1) ^ (k_f + kw) := by
      simp only [pairProof_length]
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
      omega
    have hp := Nat.pow_le_pow_left hpp V.k
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have hK := Nat.pow_le_pow_right (show 1 ≤ x.length + 1 by omega)
      (Nat.le_max_right ((kw + 1) * K_r) ((k_f + kw) * V.k))
    have hp' := Nat.le_trans hp (Nat.mul_le_mul_left _ hK)
    have hm := Nat.mul_le_mul_left V.c hp'
    rwa [← Nat.mul_assoc] at hm
  constructor
  · intro hx
    have hx2 : L₂ (f x) = true := by rw [← hcorr x]; exact hx
    obtain ⟨pf, hpf_len, hacc⟩ := hpoly (f x) hx2
    have hfx_1 : (f x).length + 1 ≤ (c_f + 1) * (x.length + 1) ^ k_f := by
      have h1_kf : 1 ≤ (x.length + 1) ^ k_f := Nat.one_le_pow k_f (x.length + 1) (by omega)
      have := hflen x; rw [Nat.add_mul, Nat.one_mul]; omega
    have hp_fx := Nat.pow_le_pow_left hfx_1 kp
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp_fx
    have h1_kw : 1 ≤ (x.length + 1) ^ kw := Nat.one_le_pow kw (x.length + 1) (by omega)
    have hfit : 2 * pf.length + 1 ≤ cw * (x.length + 1) ^ kw := by
      have h2 := Nat.mul_le_mul_left 2 (Nat.le_trans hpf_len (Nat.mul_le_mul_left cp hp_fx))
      rw [← Nat.mul_assoc 2 cp, ← Nat.mul_assoc (2 * cp) ((c_f + 1) ^ kp)] at h2
      dsimp only [cw, kw] at h1_kw ⊢
      rw [Nat.add_mul]
      omega
    set pad := cw * (x.length + 1) ^ kw - (2 * pf.length + 1)
    set rest := pf ++ List.replicate pad false
    set w := unary pf.length ++ rest
    have hw_len : w.length = cw * (x.length + 1) ^ kw := by
      simp [w, rest, pad]; omega
    refine ⟨w, hw_len, ?_⟩
    have hp_w : parseUnary w = some (pf.length, rest) := parseUnary_append pf.length rest
    have htake : rest.take pf.length = pf := by dsimp only [rest]; exact List.take_left
    have hev_V := (V.accepts_eq_true_iff (f x) pf).mp hacc
    have hpre_b := hpre_fuel hw_len
    have hver_b := hver_fuel hw_len (pf := pf) (by simp [w, rest]; omega)
    set T_tot := ct * (x.length + 1) ^ K_tot
    have hsum_T : reducePreprocessCost cw kw c_f k_f * ((x ++ w).length + 1) ^ K_r +
        V.c * ((pairProof (f x) pf).length + 1) ^ V.k ≤ T_tot := by
      dsimp only [T_tot, ct]
      rw [Nat.add_mul, Nat.add_mul]
      omega
    exact branchPreprocess_exit0 (reducePreprocessBlock_len_pos cw kw B) V.prog
      (x := x ++ w) (y := pairProof (f x) pf)
      (t₁ := V.c * ((pairProof (f x) pf).length + 1) ^ V.k) (fuel := T_tot)
      (fun hi => by
        have hrun := reducePreprocessBlock_exec hflen hBpos hB hcw1 kw hi x w hw_len
        simp only [hp_w, htake] at hrun
        obtain ⟨tf, M', htf, hexf⟩ := hrun
        change tf + 3 ≤ reducePreprocessCost cw kw c_f k_f * ((x ++ w).length + 1) ^ K_r at htf
        exact ⟨tf, M', by omega, hexf⟩)
      (evaluate_mono_fuel (by omega) hev_V)
  · rintro ⟨w, hw, hev_np⟩
    set T_tot := ct * (x.length + 1) ^ K_tot
    rcases hp_w : parseUnary w with _ | ⟨L_pf, rest⟩
    · exfalso
      have hpre_b := hpre_fuel hw
      have hsum_T : reducePreprocessCost cw kw c_f k_f * ((x ++ w).length + 1) ^ K_r ≤ T_tot := by
        dsimp only [T_tot, ct]
        rw [Nat.add_mul, Nat.add_mul]
        omega
      have hfalse := branchPreprocess_exit1 (reducePreprocessBlock_len_pos cw kw B) V.prog
        (x := x ++ w) (fuel := T_tot)
        (fun hi => by
          have hrun := reducePreprocessBlock_exec hflen hBpos hB hcw1 kw hi x w hw
          simp only [hp_w] at hrun
          obtain ⟨tf, td, htf, hexf⟩ := hrun
          change tf + 3 ≤ reducePreprocessCost cw kw c_f k_f * ((x ++ w).length + 1) ^ K_r at htf
          exact ⟨tf, td, by omega, hexf⟩)
      change evaluate p_np (x ++ w) T_tot = some true at hev_np
      rw [hfalse] at hev_np
      cases hev_np
    · set pf := rest.take L_pf
      have hpf_len : pf.length ≤ w.length := by
        have hw_eq := parseUnary_sound hp_w
        have hLw : L_pf + 1 ≤ w.length := by rw [hw_eq]; simp [unary]
        dsimp only [pf]; exact Nat.le_trans (List.length_take_le _ _) (by omega)
      have hpre_b := hpre_fuel hw
      have hver_b := hver_fuel hw hpf_len
      have hsum_T : reducePreprocessCost cw kw c_f k_f * ((x ++ w).length + 1) ^ K_r +
          V.c * ((pairProof (f x) pf).length + 1) ^ V.k ≤ T_tot := by
        dsimp only [T_tot, ct]
        rw [Nat.add_mul, Nat.add_mul]
        omega
      obtain ⟨b_v, hbv⟩ := V.total (pairProof (f x) pf)
      have hsim := branchPreprocess_exit0 (reducePreprocessBlock_len_pos cw kw B) V.prog
        (x := x ++ w) (y := pairProof (f x) pf)
        (t₁ := V.c * ((pairProof (f x) pf).length + 1) ^ V.k) (fuel := T_tot)
        (fun hi => by
          have hrun := reducePreprocessBlock_exec hflen hBpos hB hcw1 kw hi x w hw
          simp only [hp_w] at hrun
          obtain ⟨tf, M', htf, hexf⟩ := hrun
          change tf + 3 ≤ reducePreprocessCost cw kw c_f k_f * ((x ++ w).length + 1) ^ K_r at htf
          exact ⟨tf, M', by omega, hexf⟩)
        hbv
      change evaluate p_np (x ++ w) T_tot = some true at hev_np
      rw [hsim] at hev_np
      injection hev_np with hbeq
      subst hbeq
      have hL₂fx : L₂ (f x) = true := V.sound (f x) pf hbv
      rw [hcorr x]; exact hL₂fx

/-- Primitive-recursive polynomial-witness NP (`PolyPrimrecInNP`) matching `SATCertificate.PolyPrimrecReduces`. -/
def PolyPrimrecInNP (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Bool) (cw kw : Nat), Primrec₂ R ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length = cw * (x.length + 1) ^ kw ∧ R x w = true

/-- Every language in physical `BinaryMachine` `InNP` also belongs to the primitive-recursive witness class `PolyPrimrecInNP`. -/
theorem inNP_imp_polyPrimrecInNP {L : Word → Bool} (h : SATCertificate.InNP L) :
    PolyPrimrecInNP L := by
  obtain ⟨p, cw, kw, ct, kt, hp⟩ := h
  refine ⟨fun x w => decide (BinaryMachine.evaluate p (x ++ w) (ct * (x.length + 1) ^ kt) = some true),
    cw, kw, ?_, fun x => ?_⟩
  · dsimp only [Primrec₂, Function.uncurry]
    have hev : Primrec (fun a : Word × Word => BinaryMachine.evaluate p (a.1 ++ a.2) (ct * (a.1.length + 1) ^ kt)) :=
      BinaryMachine.evaluate_primrec.comp
        ((Primrec.const p).pair
          ((Primrec.list_append.comp Primrec.fst Primrec.snd).pair
            (Primrec.nat_mul.comp (Primrec.const ct)
              (ClockedDiagonal.pow_primrec.comp
                (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst)) (Primrec.const kt)))))
    exact (Primrec.eq.comp hev (Primrec.const (some true))).decide
  · simpa [decide_eq_true_eq] using hp x

/-- `PolyPrimrecInNP` is closed downward under polynomial-growth primitive-recursive reductions (`PolyPrimrecReduces`). -/
theorem polyPrimrecInNP_of_polyPrimrecReduces {L₁ L₂ : Word → Bool}
    (hred : SATCertificate.PolyPrimrecReduces L₁ L₂) (hL₂ : PolyPrimrecInNP L₂) :
    PolyPrimrecInNP L₁ := by
  obtain ⟨f, C, d, hf, hflen, hcorr⟩ := hred
  obtain ⟨R, cw, kw, hR, hRspec⟩ := hL₂
  let c' := 2 * cw * (C + 1) ^ kw + 2
  let k' := d * kw
  have hfit : ∀ x : Word, 2 * (cw * ((f x).length + 1) ^ kw) + 1 ≤ c' * (x.length + 1) ^ k' := by
    intro x
    have hfx : (f x).length + 1 ≤ (C + 1) * (x.length + 1) ^ d := by
      have h1d : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow d (x.length + 1) (by omega)
      have := hflen x; rw [Nat.add_mul, Nat.one_mul]; omega
    have hp := Nat.pow_le_pow_left hfx kw
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have hm := Nat.mul_le_mul_left cw hp
    have h2 : 2 * (cw * ((f x).length + 1) ^ kw) ≤
        2 * cw * (C + 1) ^ kw * (x.length + 1) ^ (d * kw) := by
      calc 2 * (cw * ((f x).length + 1) ^ kw)
          ≤ 2 * (cw * ((C + 1) ^ kw * (x.length + 1) ^ (d * kw))) := Nat.mul_le_mul_left 2 hm
        _ = 2 * cw * ((C + 1) ^ kw * (x.length + 1) ^ (d * kw)) := (Nat.mul_assoc _ _ _).symm
        _ = 2 * cw * (C + 1) ^ kw * (x.length + 1) ^ (d * kw) := (Nat.mul_assoc _ _ _).symm
    dsimp only [c', k']
    have h1 : 1 ≤ (x.length + 1) ^ (d * kw) := Nat.one_le_pow (d * kw) (x.length + 1) (by omega)
    rw [Nat.add_mul]
    omega
  refine ⟨fun x w =>
      Option.casesOn (parseUnary w) false
        (fun q => decide (q.1 = cw * ((f x).length + 1) ^ kw) && R (f x) (q.2.take q.1)),
    c', k', ?_, fun x => ?_⟩
  · dsimp only [Primrec₂, Function.uncurry]
    have hm : Primrec (fun p : Word × Word => cw * ((f p.1).length + 1) ^ kw) :=
      Primrec.nat_mul.comp (Primrec.const cw)
        (ClockedDiagonal.pow_primrec.comp
          (Primrec.succ.comp (Primrec.list_length.comp (hf.comp Primrec.fst))) (Primrec.const kw))
    have hpu : (parseUnary : Word → Option (Nat × Word)) = OracleCircuit.parseUnary := by
      funext w; induction w with
      | nil => rfl
      | cons b bs ih => cases b <;> simp [parseUnary, OracleCircuit.parseUnary, ih]
    have hparse : Primrec (fun p : Word × Word => parseUnary p.2) := by
      rw [hpu]; exact BoundedAcceptance.parseUnary_primrec.comp Primrec.snd
    refine Primrec.option_casesOn hparse (Primrec.const false) ?_
    have hfst_q : Primrec (fun q : (Word × Word) × (Nat × Word) => q.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hsnd_q : Primrec (fun q : (Word × Word) × (Nat × Word) => q.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hfx_q : Primrec (fun q : (Word × Word) × (Nat × Word) => f q.1.1) :=
      hf.comp (Primrec.fst.comp Primrec.fst)
    exact Primrec.and.comp
      ((Primrec.eq.comp hfst_q (hm.comp Primrec.fst)).decide)
      (hR.comp hfx_q (Primrec.list_take.comp hfst_q hsnd_q))
  · constructor
    · intro hx
      have hx2 : L₂ (f x) = true := by rw [← hcorr x]; exact hx
      obtain ⟨w₂, hw₂_len, hw₂_R⟩ := (hRspec (f x)).mp hx2
      have hfitx := hfit x
      let pad := c' * (x.length + 1) ^ k' - (2 * (cw * ((f x).length + 1) ^ kw) + 1)
      let rest := w₂ ++ List.replicate pad false
      let w := unary (cw * ((f x).length + 1) ^ kw) ++ rest
      refine ⟨w, ?_, ?_⟩
      · have hlen_w : w.length = 2 * (cw * ((f x).length + 1) ^ kw) + 1 + pad := by
          simp only [w, rest, List.length_append, unary_length, hw₂_len, List.length_replicate]; omega
        rw [hlen_w]; dsimp only [pad]; exact Nat.add_sub_of_le hfitx
      · simp [w, rest, parseUnary_append, hw₂_len, hw₂_R]
    · rintro ⟨w, hw_len, hw_acc⟩
      rcases hp : parseUnary w with _ | ⟨m, rest⟩
      · simp [hp] at hw_acc
      · simp only [hp, Bool.and_eq_true, decide_eq_true_eq] at hw_acc
        have hw_eq := parseUnary_sound hp
        have hfitx := hfit x
        have hm_le : m ≤ rest.length := by
          have hw_l : w.length = m + 1 + rest.length := by rw [hw_eq]; simp [unary]; omega
          omega
        have hfx2 : L₂ (f x) = true :=
          (hRspec (f x)).mpr ⟨rest.take m, by rw [List.length_take_of_le hm_le, hw_acc.1], hw_acc.2⟩
        rw [hcorr x]; exact hfx2

/-- Under `InNP coSatWord`, every `InNP` language has its complement in `PolyPrimrecInNP`
via `SATCertificate.inNP_polyPrimrecReduces_satWord`. -/
theorem inNP_coSatWord_imp_forall_complement_polyPrimrec
    (hco : SATCertificate.InNP coSatWord) :
    ∀ L : Word → Bool, SATCertificate.InNP L → PolyPrimrecInNP (fun x => !L x) := by
  intro L hL
  obtain ⟨f, C, d, hf, hflen, hred⟩ := inNP_polyPrimrecReduces_satWord hL
  have hred_co : SATCertificate.PolyPrimrecReduces (fun x => !L x) coSatWord :=
    ⟨f, C, d, hf, hflen, fun x => by simp [coSatWord, hred x]⟩
  exact polyPrimrecInNP_of_polyPrimrecReduces hred_co (inNP_imp_polyPrimrecInNP hco)

/-- Under the `BinaryMachine` Cook–Levin hypothesis (`∀ L, InNP L → PolyTimeReduces L satWord`),
`NP = coNP` on `BinaryMachine` holds iff `coSatWord ∈ InNP`, iff there exists a polynomially
bounded Cook–Reckhow proof system for `unSatWord` (and iff there exists a polynomially bounded
`CookReckhowVerifier` for `coSatWord`). -/
theorem np_closed_under_complement_iff_of_polyTimeReduces
    (hCL : ∀ L : Word → Bool, SATCertificate.InNP L → PolyTimeReduces L satWord) :
    (∀ L : Word → Bool, SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x)) ↔
      (∃ S : CookReckhowSystem, PolyBoundedFor S) := by
  constructor
  · exact np_closed_under_complement_imp_polyBounded_proofSystem
  · intro hS L hL
    have hco : SATCertificate.InNP coSatWord :=
      inNP_unSatWord_iff_inNP_coSatWord.mp (inNP_unSatWord_iff_polyBounded_proofSystem.mpr hS)
    obtain ⟨f, hfB, hcorr⟩ := hCL L hL
    have hred_co : PolyTimeReduces (fun x => !L x) coSatWord :=
      ⟨f, hfB, fun x => by simp [coSatWord, hcorr x]⟩
    exact inNP_of_polyTimeReduces hred_co hco

/-- Variant of `np_closed_under_complement_iff_of_polyTimeReduces` in terms of `CookReckhowVerifier`. -/
theorem np_closed_under_complement_iff
    (hCL : ∀ L : Word → Bool, SATCertificate.InNP L → PolyTimeReduces L satWord) :
    (∀ L : Word → Bool, SATCertificate.InNP L → SATCertificate.InNP (fun x => !L x)) ↔
      (∃ V : CookReckhowVerifier, PolyBoundedProofs V) := by
  rw [← inNP_coSatWord_iff_exists_polyBounded_verifier,
    ← inNP_unSatWord_iff_inNP_coSatWord, inNP_unSatWord_iff_polyBounded_proofSystem]
  exact np_closed_under_complement_iff_of_polyTimeReduces hCL

/-- Unconditional complement closure equivalence in `PolyPrimrecInNP` via `SATCertificate.inNP_polyPrimrecReduces_satWord`. -/
theorem polyPrimrecInNP_complement_iff_coSatWord :
    (∀ L : Word → Bool, SATCertificate.InNP L → PolyPrimrecInNP (fun x => !L x)) ↔
      PolyPrimrecInNP coSatWord := by
  constructor
  · intro h
    exact h satWord inNP_satWord
  · intro hco L hL
    obtain ⟨f, C, d, hf, hflen, hred⟩ := inNP_polyPrimrecReduces_satWord hL
    have hred_co : SATCertificate.PolyPrimrecReduces (fun x => !L x) coSatWord :=
      ⟨f, C, d, hf, hflen, fun x => by simp [coSatWord, hred x]⟩
    exact polyPrimrecInNP_of_polyPrimrecReduces hred_co hco

/-! ## Section 4: Krajíček–Pudlák Optimality ↔ Standard-Model `CoNP_Q4` -/

/-- `U` polynomially simulates (`optimalSimulates`) `V` on proof length: every `V`-proof `π`
of `x` translates (non-uniformly) to a `U`-proof `π'` of length `≤ c * (x.length + π.length + 1) ^ k`. -/
def optimalSimulates (U V : CookReckhowVerifier) : Prop :=
  ∃ c k : Nat, ∀ x π : Word, V.accepts x π = true →
    ∃ π' : Word, π'.length ≤ c * (x.length + π.length + 1) ^ k ∧ U.accepts x π' = true

/-- `U` p-simulates (`pSimulates`) `V`: a single polynomial-time `BinaryMachine` transducer
maps every valid `(x, π)` of `V` to a valid `U`-proof `π'`. -/
def pSimulates (U V : CookReckhowVerifier) : Prop :=
  ∃ f : Word → Word, PolyTimeBlockMap f ∧
    ∀ x π : Word, V.accepts x π = true → U.accepts x (f (pairProof x π)) = true

/-- Polynomial-time proof simulation (`pSimulates U V`) implies proof-size simulation (`optimalSimulates U V`). -/
theorem pSimulates_imp_optimalSimulates {U V : CookReckhowVerifier}
    (hp : pSimulates U V) : optimalSimulates U V := by
  obtain ⟨f, ⟨_, cf, kf, _, hflen, _⟩, hcorr⟩ := hp
  refine ⟨cf * 2 ^ kf, kf, fun x π hacc => ⟨f (pairProof x π), ?_, hcorr x π hacc⟩⟩
  have hlen := hflen (pairProof x π)
  have hle : (pairProof x π).length + 1 ≤ 2 * (x.length + π.length + 1) := by
    simp only [pairProof_length]; omega
  have hpow := Nat.pow_le_pow_left hle kf
  rw [Nat.mul_pow] at hpow
  calc (f (pairProof x π)).length
      ≤ cf * ((pairProof x π).length + 1) ^ kf := hlen
    _ ≤ cf * (2 ^ kf * (x.length + π.length + 1) ^ kf) := Nat.mul_le_mul_left cf hpow
    _ = (cf * 2 ^ kf) * (x.length + π.length + 1) ^ kf := (Nat.mul_assoc _ _ _).symm

/-- If `U` simulates `V` with polynomial proof-length blowup and `V` is polynomially bounded, then `U` is polynomially bounded. -/
theorem optimalSimulates_preserves_polyBounded {U V : CookReckhowVerifier}
    (hsim : optimalSimulates U V) (hV : PolyBoundedProofs V) : PolyBoundedProofs U := by
  obtain ⟨c, k, hU⟩ := hsim
  obtain ⟨cp, kp, hVp⟩ := hV
  refine ⟨c * (cp + 1) ^ k, (kp + 1) * k, fun x hx => ?_⟩
  obtain ⟨π, hπ_len, hπ_acc⟩ := hVp x hx
  obtain ⟨π', hπ'_len, hπ'_acc⟩ := hU x π hπ_acc
  refine ⟨π', ?_, hπ'_acc⟩
  have hx1 : x.length + 1 ≤ (x.length + 1) ^ (kp + 1) := by
    calc x.length + 1 = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (x.length + 1) ^ (kp + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hkp : (x.length + 1) ^ kp ≤ (x.length + 1) ^ (kp + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsum : x.length + π.length + 1 ≤ (cp + 1) * (x.length + 1) ^ (kp + 1) := by
    have hπ1 := Nat.le_trans hπ_len (Nat.mul_le_mul_left cp hkp)
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hpow := Nat.pow_le_pow_left hsum k
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc π'.length
      ≤ c * (x.length + π.length + 1) ^ k := hπ'_len
    _ ≤ c * ((cp + 1) ^ k * (x.length + 1) ^ ((kp + 1) * k)) := Nat.mul_le_mul_left c hpow
    _ = (c * (cp + 1) ^ k) * (x.length + 1) ^ ((kp + 1) * k) := (Nat.mul_assoc _ _ _).symm

/-- Krajíček–Pudlák optimality: `U` polynomially simulates every `CookReckhowVerifier`. -/
def IsOptimalProofSystem (U : CookReckhowVerifier) : Prop :=
  ∀ V : CookReckhowVerifier, optimalSimulates U V

/-- Cook–Reckhow p-optimality: `U` p-simulates every `CookReckhowVerifier`. -/
def IsPOptimalProofSystem (U : CookReckhowVerifier) : Prop :=
  ∀ V : CookReckhowVerifier, pSimulates U V

/-- Every p-optimal proof system (`IsPOptimalProofSystem`) is also optimal (`IsOptimalProofSystem`). -/
theorem isPOptimal_imp_isOptimal {U : CookReckhowVerifier}
    (hU : IsPOptimalProofSystem U) : IsOptimalProofSystem U :=
  fun V => pSimulates_imp_optimalSimulates (hU V)

/-- Standard-model formulation of `CoNP_Q4`: there exists a fixed `CookReckhowVerifier U`
that has polynomially bounded proofs whenever ANY polynomially bounded verifier exists. -/
def CoNP_Q4_Model : Prop :=
  ∃ U : CookReckhowVerifier, (∃ V : CookReckhowVerifier, PolyBoundedProofs V) → PolyBoundedProofs U

/-- Any optimal proof system `U` explicitly, constructively witnesses `CoNP_Q4_Model`
(`Classical.choice`-free). -/
theorem optimal_proofSystem_witnesses_coNP_Q4 (U : CookReckhowVerifier)
    (hU : IsOptimalProofSystem U) :
    (∃ V : CookReckhowVerifier, PolyBoundedProofs V) → PolyBoundedProofs U :=
  fun ⟨V, hV⟩ => optimalSimulates_preserves_polyBounded (hU V) hV

/-- Constructive witness of `CoNP_Q4_Model` from any optimal proof system `U` (Krajíček–Pudlák). -/
theorem optimal_proofSystem_implies_coNP_Q4 (U : CookReckhowVerifier)
    (hU : IsOptimalProofSystem U) : CoNP_Q4_Model :=
  ⟨U, optimal_proofSystem_witnesses_coNP_Q4 U hU⟩

/-- Constructive witness of `CoNP_Q4_Model` from any p-optimal proof system `U`. -/
theorem pOptimal_proofSystem_implies_coNP_Q4 (U : CookReckhowVerifier)
    (hU : IsPOptimalProofSystem U) : CoNP_Q4_Model :=
  optimal_proofSystem_implies_coNP_Q4 U (isPOptimal_imp_isOptimal hU)

/-! ### Explicit `Classical.choice`-Free Baseline `truthTableVerifier : CookReckhowVerifier` -/

private theorem skipFieldLeft_anyHead_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipFieldLeft p base exits) (w : Word) (L : List Symbol) (s : Symbol) (R : List Symbol) :
    Executes (step p) (base, w.reverse.map some ++ none :: L, s, R) (w.length + 2)
      (exits 0, L, none, w.map some ++ s :: R) := by
  have ha := h.seq_left (Or.inl (by decide))
  have hl := h.seq_right.loop (by decide)
  have hloop : ∀ (u : Word) (R' : List Symbol),
      Executes (step p)
        (base + 1, (u.map some ++ none :: L).tail, (u.map some ++ none :: L).head?.getD none, R')
        (u.length + 1)
        (exits 0, L, none, u.reverse.map some ++ R') := by
    intro u
    induction u with
    | nil =>
        intro L'
        simpa [action, write] using Block.branch3_exec hl (t := (L, none, L')) rfl
    | cons b u ih =>
        intro R'
        have hs : Executes (step p)
            (base + 1, u.map some ++ none :: L, some b, R') 1
            (base + 1, left (u.map some ++ none :: L, some b, R')) := by
          cases b <;> exact Block.branch3_exec hl
            (t := (u.map some ++ none :: L, _, R'))
            (t' := left (u.map some ++ none :: L, _, R')) (by simp [action])
        have hs' : Executes (step p)
            (base + 1, u.map some ++ none :: L, some b, R') 1
            (base + 1, (u.map some ++ none :: L).tail,
              (u.map some ++ none :: L).head?.getD none, some b :: R') := by
          simpa only [left] using hs
        simpa [List.length_cons, Nat.add_comm 1, List.reverse_cons, List.append_assoc] using
          execComp hs' (ih (some b :: R'))
  have h1 := Block.atom_exec ha (t := (w.reverse.map some ++ none :: L, s, R))
    (t' := left (w.reverse.map some ++ none :: L, s, R)) (by simp [action])
  have h2 := hloop w.reverse (s :: R)
  rw [List.reverse_reverse] at h2
  simpa [left, entry, List.map_reverse, Nat.add_comm 1] using execComp h1 h2

/-- In-place unary tally decrement block: scans for the first `true` and flips it to `false`
(exit `1`, preserving field length and `r`), or exits `0` unchanged if `bits.countP id = 0`. -/
def unaryDecInPlaceBlock : Block 2 :=
  (Block.atom 2).seq
    ((Block.loop (Block.branch3 (0, 3) (1, 2) (0, 4))).seq
      ((Block.branch3 (0, 3) (1, 4) (1, 4)).seq2
        (skipFieldLeft.retarget (fun _ => 0))
        (skipFieldLeft.retarget (fun _ => 1))))

/-- `unaryDecInPlaceBlock` has positive state count. -/
theorem unaryDecInPlaceBlock_len_pos : 0 < unaryDecInPlaceBlock.len := by
  decide

private theorem countP_id_append (a b : Word) :
    (a ++ b).countP id = a.countP id + b.countP id := by
  induction a with
  | nil => simp
  | cons x a ih => cases x <;> (simp [List.countP_cons, ih]; try omega)

private theorem countP_id_replicate_true (n : Nat) :
    (List.replicate n true).countP id = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.countP_cons, ih]

/-- Scans a Boolean tally field in place: if no `true` bit remains, exits `0` unchanged; otherwise flips the first `true` bit to `false`, preserving length and decrementing `countP id` by `1`, and exits `1`. -/
theorem unaryDecInPlaceBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed unaryDecInPlaceBlock p base exits)
    (bits : Word) (L r : List Symbol) :
    (bits.countP id = 0 → ∃ t ≤ 2 * bits.length + 6,
      Executes (step p) (base, L, none, bits.map some ++ none :: r) t
        (exits 0, L, none, bits.map some ++ none :: r)) ∧
    (0 < bits.countP id → ∃ (out : Word) (t : Nat), t ≤ 2 * bits.length + 6 ∧
      out.length = bits.length ∧ out.countP id + 1 = bits.countP id ∧
      Executes (step p) (base, L, none, bits.map some ++ none :: r) t
        (exits 1, L, none, out.map some ++ none :: r)) := by
  have iA := h.seq_left (Or.inl (by decide))
  have iL := h.seq_right.seq_left (Or.inl (by decide))
  have hl := iL.loop (by decide)
  obtain ⟨iB, iS0, iS1⟩ := h.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have h1 := Block.atom_exec iA (t := (L, none, bits.map some ++ none :: r))
    (t' := right (L, none, bits.map some ++ none :: r)) (by simp [action])
  have hentL : entry ((Block.loop (Block.branch3 (0, 3) (1, 2) (0, 4))).seq
      ((Block.branch3 (0, 3) (1, 4) (1, 4)).seq2
        (skipFieldLeft.retarget (fun _ => 0))
        (skipFieldLeft.retarget (fun _ => 1)))) (base + (Block.atom 2).len) exits = base + 1 := by
    apply entry_of_pos; decide
  rw [exits1_app, hentL] at h1
  have hentB : entry ((Block.branch3 (0, 3) (1, 4) (1, 4)).seq2
      (skipFieldLeft.retarget (fun _ => 0))
      (skipFieldLeft.retarget (fun _ => 1))) (base + 1 + 1) exits = base + 2 := by
    apply entry_of_pos; decide
  have hentB' : entry ((Block.branch3 (0, 3) (1, 4) (1, 4)).seq2
      (skipFieldLeft.retarget (fun _ => 0))
      (skipFieldLeft.retarget (fun _ => 1)))
      (base + (Block.atom 2).len + (Block.loop (Block.branch3 (0, 3) (1, 2) (0, 4))).len) exits = base + 2 := by
    rw [entry_of_pos (by decide)]; simp [Block.atom, Block.loop]
  have hloop_zero : ∀ (post pre : Word), pre.countP id = 0 → post.countP id = 0 →
      Executes (step p)
        (base + 1, pre.reverse.map some ++ none :: L,
          (post.map some ++ none :: r).head?.getD none, (post.map some ++ none :: r).tail)
        (post.length + 1)
        (base + 2, (pre ++ post).reverse.map some ++ none :: L, none, r) := by
    intro post
    induction post with
    | nil =>
        intro pre _ _
        simpa [hentB, exits2_zero, action, write] using
          Block.branch3_exec hl (t := (pre.reverse.map some ++ none :: L, none, r)) rfl
    | cons b post ih =>
        intro pre hpre hpost
        cases b
        · have hs := Block.branch3_exec hl
            (t := (pre.reverse.map some ++ none :: L, some false, post.map some ++ none :: r))
            (t' := right (pre.reverse.map some ++ none :: L, some false, post.map some ++ none :: r))
            (by simp [action])
          simp only [exits2_one, right, List.map_cons, List.head?_cons, List.tail_cons,
            Option.getD_some] at hs ⊢
          have hpre' : (pre ++ [false]).countP id = 0 := by simp [countP_id_append, hpre]
          have hpost' : post.countP id = 0 := by simpa [List.countP_cons] using hpost
          have hrest := ih (pre ++ [false]) hpre' hpost'
          rw [show (pre ++ [false]).reverse.map some ++ none :: L =
              some false :: (pre.reverse.map some ++ none :: L) by simp] at hrest
          simpa [List.length_cons, Nat.add_comm 1, List.append_assoc] using execComp hs hrest
        · simp [List.countP_cons] at hpost
  have hloop_pos : ∀ (post pre : Word), pre.countP id = 0 → 0 < post.countP id →
      ∃ p₁ p₂ : Word, post = p₁ ++ true :: p₂ ∧ p₁.countP id = 0 ∧
        Executes (step p)
          (base + 1, pre.reverse.map some ++ none :: L,
            (post.map some ++ none :: r).head?.getD none, (post.map some ++ none :: r).tail)
          (p₁.length + 1)
          (base + 2, (pre ++ p₁).reverse.map some ++ none :: L, some false, p₂.map some ++ none :: r) := by
    intro post
    induction post with
    | nil => intro pre _ hp; simp at hp
    | cons b post ih =>
        intro pre hpre hp
        cases b
        · have hp' : 0 < post.countP id := by simpa [List.countP_cons] using hp
          have hs := Block.branch3_exec hl
            (t := (pre.reverse.map some ++ none :: L, some false, post.map some ++ none :: r))
            (t' := right (pre.reverse.map some ++ none :: L, some false, post.map some ++ none :: r))
            (by simp [action])
          simp only [exits2_one, right, List.map_cons, List.head?_cons, List.tail_cons,
            Option.getD_some] at hs
          have hpre' : (pre ++ [false]).countP id = 0 := by simp [countP_id_append, hpre]
          obtain ⟨p₁, p₂, hpeq, hp1z, hrest⟩ := ih (pre ++ [false]) hpre' hp'
          rw [show (pre ++ [false]).reverse.map some ++ none :: L =
              some false :: (pre.reverse.map some ++ none :: L) by simp] at hrest
          refine ⟨false :: p₁, p₂, by simp [hpeq], by simpa [List.countP_cons] using hp1z, ?_⟩
          simpa [List.length_cons, Nat.add_comm 1, List.append_assoc] using execComp hs hrest
        · have hs := Block.branch3_exec hl
            (t := (pre.reverse.map some ++ none :: L, some true, post.map some ++ none :: r))
            (t' := write (some false) (pre.reverse.map some ++ none :: L, some true, post.map some ++ none :: r))
            (by simp [action])
          simp only [exits2_zero, hentB', write, List.map_cons, List.head?_cons, List.tail_cons,
            Option.getD_some] at hs
          exact ⟨[], post, rfl, rfl, by simpa using hs⟩
  constructor
  · intro hzero
    have h2 := hloop_zero bits [] rfl hzero
    simp only [List.reverse_nil, List.map_nil, List.nil_append, List.nil_append] at h2
    have h3 := Block.branch3_exec iB
      (t := (bits.reverse.map some ++ none :: L, none, r)) rfl
    simp only [exits2_zero, entry_of_pos (by simp [skipFieldLeft] : 0 < (skipFieldLeft.retarget (fun _ => 0)).len),
      action, write] at h3
    have h4 := skipFieldLeft_exec iS0.retarget bits L r
    have h1' : Executes (step p) (base, L, none, bits.map some ++ none :: r) 1
        (base + 1, none :: L, (bits.map some ++ none :: r).head?.getD none, (bits.map some ++ none :: r).tail) := by
      simpa only [right] using h1
    exact ⟨1 + ((bits.length + 1) + (1 + (bits.length + 2))), by omega,
      execComp h1' (execComp h2 (execComp h3 h4))⟩
  · intro hpos
    obtain ⟨p₁, p₂, hbeq, hp1z, h2⟩ := hloop_pos bits [] rfl hpos
    simp only [List.reverse_nil, List.map_nil, List.nil_append] at h2
    have h3 := Block.branch3_exec iB
      (t := (p₁.reverse.map some ++ none :: L, some false, p₂.map some ++ none :: r)) rfl
    simp only [exits2_one, entry_of_pos (by simp [skipFieldLeft] : 0 < (skipFieldLeft.retarget (fun _ => 1)).len),
      action, write] at h3
    have h4 := skipFieldLeft_anyHead_exec iS1.retarget p₁ L (some false) (p₂.map some ++ none :: r)
    have h1' : Executes (step p) (base, L, none, bits.map some ++ none :: r) 1
        (base + 1, none :: L, (bits.map some ++ none :: r).head?.getD none, (bits.map some ++ none :: r).tail) := by
      simpa only [right] using h1
    have hout_map : p₁.map some ++ some false :: (p₂.map some ++ none :: r) =
        (p₁ ++ false :: p₂).map some ++ none :: r := by
      simp [List.map_append, List.append_assoc]
    rw [hout_map] at h4
    refine ⟨p₁ ++ false :: p₂, 1 + ((p₁.length + 1) + (1 + (p₁.length + 2))), ?_, ?_, ?_,
      execComp h1' (execComp h2 (execComp h3 h4))⟩
    · have : p₁.length < bits.length := by rw [hbeq]; simp
      omega
    · rw [hbeq]; simp
    · rw [hbeq]; simp [countP_id_append, List.countP_cons, hp1z]

attribute [irreducible] unaryDecInPlaceBlock

/-- 3-step `Block 1` that overwrites the single Boolean symbol immediately right of the head with `false` and returns the head to its starting cell. -/
def setFlagFalseBlock : Block 1 :=
  (Block.atom 2).seq ((Block.atom 4).seq (Block.atom 1))

/-- `setFlagFalseBlock` has positive state count. -/
theorem setFlagFalseBlock_len_pos : 0 < setFlagFalseBlock.len := by decide

/-- Overwrites `some b` immediately right of the head with `some false` in exactly `3` steps. -/
theorem setFlagFalseBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed setFlagFalseBlock p base exits) (b : Bool) (L r : List Symbol) :
    Executes (step p) (base, L, none, some b :: r) 3
      (exits 0, L, none, some false :: r) := by
  have i1 := h.seq_left (Or.inl (by decide))
  have i2 := h.seq_right.seq_left (Or.inl (by decide))
  have i3 := h.seq_right.seq_right
  have e1 := Block.atom_exec i1 (t := (L, none, some b :: r))
    (t' := right (L, none, some b :: r)) (by simp [action])
  rw [exits1_app, entry_of_pos (by decide)] at e1
  have e2 := Block.atom_exec i2 (t := (none :: L, some b, r))
    (t' := write (some false) (none :: L, some b, r)) (by simp [action])
  rw [exits1_app, entry_of_pos (by decide)] at e2
  have e3 := Block.atom_exec i3 (t := (none :: L, some false, r))
    (t' := left (none :: L, some false, r)) (by simp [action])
  simpa [right, write, left] using execComp e1 (execComp e2 e3)

attribute [irreducible] setFlagFalseBlock

/-- 3-step `Block 2` that inspects the Boolean symbol immediately right of the head without modifying it, routing to exit `1` if `true` and exit `0` if `false`. -/
def testFlagTrueBlock : Block 2 :=
  (Block.atom 2).seq
    ((Block.branch3 (0, 3) (0, 4) (1, 5)).seq2
      ((Block.atom 1).retarget (fun _ => 0))
      ((Block.atom 1).retarget (fun _ => 1)))

/-- `testFlagTrueBlock` has positive state count. -/
theorem testFlagTrueBlock_len_pos : 0 < testFlagTrueBlock.len := by decide

/-- Inspects `some b` immediately right of the head in `3` steps, preserving the tape and taking exit `1` if `b = true` or exit `0` if `b = false`. -/
theorem testFlagTrueBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed testFlagTrueBlock p base exits) (b : Bool) (L r : List Symbol) :
    Executes (step p) (base, L, none, some b :: r) 3
      (exits (if b then 1 else 0), L, none, some b :: r) := by
  have i1 := h.seq_left (Or.inl (by decide))
  obtain ⟨iB, iL0, iL1⟩ := h.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have e1 := Block.atom_exec i1 (t := (L, none, some b :: r))
    (t' := right (L, none, some b :: r)) (by simp [action])
  rw [exits1_app, entry_of_pos (by decide)] at e1
  have e2 := Block.branch3_exec iB (t := (none :: L, some b, r)) (t' := (none :: L, some b, r))
    (by cases b <;> simp [action, write])
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, exits2_zero,
      entry_of_pos (by decide : 0 < ((Block.atom 1).retarget (fun _ : Fin 1 => (0 : Fin 2))).len)] at e2 ⊢
    have e3 := Block.atom_exec iL0.retarget (t := (none :: L, some false, r))
      (t' := left (none :: L, some false, r)) (by simp [action])
    simpa [right, left] using execComp e1 (execComp e2 e3)
  · simp only [↓reduceIte, exits2_one,
      entry_of_pos (by decide : 0 < ((Block.atom 1).retarget (fun _ : Fin 1 => (1 : Fin 2))).len)] at e2 ⊢
    have e3 := Block.atom_exec iL1.retarget (t := (none :: L, some true, r))
      (t' := left (none :: L, some true, r)) (by simp [action])
    simpa [right, left] using execComp e1 (execComp e2 e3)

attribute [irreducible] testFlagTrueBlock

/-- Builds the 12-field working tape for the truth-table loop from `[z, 1^|x|, x ++ pf, x, x, 1^n]`, initializing the acceptance flag `[true]`, formula copy, proof tally `1^|pf|`, and starting assignment `1^n`. -/
def ttSetupBuild : Block 1 :=
  (pushFieldIrred 6).seq
    ((mapScanIrred 1 4 (fun _ => [true])).seq
      ((pushFieldIrred 7).seq
        ((mapScanIrred 2 4 (fun b => [b])).seq
          ((acrossFields1_irred 6 dropSelfAtUnary).seq
            ((pushFieldIrred 8).seq
              ((appendConstIrred 8 [true]).seq
                ((pushFieldIrred 9).seq
                  ((mapScanIrred 3 5 (fun b => [b])).seq
                    ((pushFieldIrred 10).seq
                      ((mapScanIrred 7 2 (fun _ => [true])).seq
                        ((pushFieldIrred 11).seq
                          (mapScanIrred 5 5 (fun _ => [true])))))))))))))

/-- `ttSetupBuild` has positive state count. -/
theorem ttSetupBuild_len_pos : 0 < ttSetupBuild.len := by
  simp [ttSetupBuild, pushFieldIrred_len_pos]

private theorem ttSetupBuild_bound_aux {z_len x_len pf_len n
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 : Nat}
    (hx_z : x_len ≤ z_len) (hpf_z : pf_len ≤ z_len) (hn_x : n ≤ x_len)
    (ht1 : t1 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 + (x_len + 2 + (n + 2 + 0)))))) + 2)
    (ht2 : t2 ≤ 2 * (z_len + 2 + 0) + (x_len + 1) * (2 * x_len +
        2 * (x_len + pf_len + 2 + (x_len + 2 + (x_len + 2 + (n + 2 + 0)))) +
        2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht3 : t3 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 +
        (x_len + 2 + (n + 2 + (x_len + 2 + 0))))))) + 2)
    (ht4 : t4 ≤ 2 * (z_len + 2 + (x_len + 2 + 0)) + (x_len + pf_len + 1) * (2 * (x_len + pf_len) +
        2 * (x_len + 2 + (x_len + 2 + (n + 2 + (x_len + 2 + 0)))) +
        2 * (0 + (x_len + pf_len) * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht5 : t5 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 + (x_len + 2 + (n + 2 + 0)))))) +
        60 * (x_len + (x_len + pf_len) + 10) ^ 3 + 1)
    (ht6 : t6 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 + (x_len + 2 +
        (n + 2 + (x_len + 2 + (pf_len + 2 + 0)))))))) + 2)
    (ht7 : t7 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 + (x_len + 2 +
        (n + 2 + (x_len + 2 + (pf_len + 2 + 0)))))))) + 2 * 0 + 3 * 1 + 5)
    (ht8 : t8 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 + (x_len + 2 +
        (n + 2 + (x_len + 2 + (pf_len + 2 + (1 + 2 + 0))))))))) + 2)
    (ht9 : t9 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + 0))) +
        (x_len + 1) * (2 * x_len + 2 * (x_len + 2 + (n + 2 + (x_len + 2 + (pf_len + 2 + (1 + 2 + 0))))) +
        2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht10 : t10 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 + (x_len + 2 +
        (n + 2 + (x_len + 2 + (pf_len + 2 + (1 + 2 + (x_len + 2 + 0)))))))))) + 2)
    (ht11 : t11 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 + (x_len + 2 +
        (n + 2 + (x_len + 2 + 0))))))) + (pf_len + 1) * (2 * pf_len + 2 * (1 + 2 + (x_len + 2 + 0)) +
        2 * (0 + pf_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht12 : t12 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 + (x_len + 2 +
        (n + 2 + (x_len + 2 + (pf_len + 2 + (1 + 2 + (x_len + 2 + (pf_len + 2 + 0))))))))))) + 2)
    (ht13 : t13 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 + (x_len + 2 + 0))))) +
        (n + 1) * (2 * n + 2 * (x_len + 2 + (pf_len + 2 + (1 + 2 + (x_len + 2 + (pf_len + 2 + 0))))) +
        2 * (0 + n * (1 + 1)) + 3 * (1 + 1) + 16)) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + (t11 + (t12 + t13))))))))))) ≤
      2500 * (z_len + 10) ^ 3 := by
  let S := z_len + 10; have hS_def : z_len + 10 = S := rfl
  change t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + (t11 + (t12 + t13))))))))))) ≤ 2500 * S ^ 3
  have hS1 : 1 ≤ S := by clear * - hS_def; omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have hlin : t1 + t3 + t6 + t7 + t8 + t10 + t12 ≤ 400 * S := by
    clear * - hx_z hpf_z hn_x hS_def ht1 ht3 ht6 ht7 ht8 ht10 ht12 hS1; omega
  have ht2_b : t2 ≤ 50 * S ^ 2 :=
    lin_mul_sq_bound 20 1 30 hS_sq ht2 (by clear * - hS_def; omega) (by clear * - hx_z hS_def; omega) (by clear * - hx_z hpf_z hn_x hS_def; omega)
  have ht4_b : t4 ≤ 120 * S ^ 2 :=
    lin_mul_sq_bound 40 2 40 hS_sq ht4 (by clear * - hx_z hS_def; omega) (by clear * - hx_z hpf_z hS_def; omega) (by clear * - hx_z hpf_z hn_x hS_def; omega)
  have ht5_b : t5 ≤ 1700 * S ^ 3 := by
    clear * - ht5 hx_z hpf_z hn_x hS_def hS_sq hS2_3
    have hp := Nat.pow_le_pow_left (show x_len + (x_len + pf_len) + 10 ≤ 3 * S by omega) 3
    have hmul := Nat.le_trans (Nat.mul_le_mul_left 60 hp)
      (show 60 * (3 * S) ^ 3 = 1620 * S ^ 3 from mul_pow_const 60 3 S 3).le
    omega
  have ht9_b : t9 ≤ 50 * S ^ 2 :=
    lin_mul_sq_bound 20 1 30 hS_sq ht9 (by clear * - hx_z hpf_z hS_def; omega) (by clear * - hx_z hS_def; omega) (by clear * - hx_z hpf_z hn_x hS_def; omega)
  have ht11_b : t11 ≤ 50 * S ^ 2 :=
    lin_mul_sq_bound 20 1 30 hS_sq ht11 (by clear * - hx_z hpf_z hn_x hS_def; omega) (by clear * - hpf_z hS_def; omega) (by clear * - hx_z hpf_z hn_x hS_def; omega)
  have ht13_b : t13 ≤ 50 * S ^ 2 :=
    lin_mul_sq_bound 20 1 30 hS_sq ht13 (by clear * - hx_z hpf_z hn_x hS_def; omega) (by clear * - hx_z hn_x hS_def; omega) (by clear * - hx_z hpf_z hn_x hS_def; omega)
  have hlin' := Nat.le_trans hlin (Nat.mul_le_mul_left 400 (Nat.le_trans hS_sq hS2_3))
  have hsq3 : 320 * S ^ 2 ≤ 320 * S ^ 3 := Nat.mul_le_mul_left 320 hS2_3
  clear * - hlin' ht2_b ht4_b ht5_b ht9_b ht11_b ht13_b hsq3; omega

/-- Execution and cubic step bound for `ttSetupBuild`, populating the truth-table loop fields in at most `3500 * (|z| + 10)^3` steps. -/
theorem ttSetupBuild_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed ttSetupBuild p base exits)
    (z x pf : Word) (n : Nat) (hx_z : x.length ≤ z.length) (hpf_z : pf.length ≤ z.length)
    (hn_x : n ≤ x.length) (M : Nat) :
    let u_x := List.replicate x.length true
    let u_n := List.replicate n true
    let pre6 : List Word := [z, u_x, x ++ pf, x, x, u_n]
    let pre8 : List Word := pre6 ++ [u_x, pf]
    ∃ t M', t ≤ 2500 * (z.length + 10) ^ 3 ∧
      Executes (step p) (base, [], none, encodeFields pre6 ++ blanks M) t
        (exits 0, [], none, encodeFields (pre8 ++ [[true], x, List.replicate pf.length true, u_n]) ++ blanks M') := by
  dsimp only
  unfold ttSetupBuild at h
  have j1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have j2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j9 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j10 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j11 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j12 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j13 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  set u_x := List.replicate x.length true
  set u_n := List.replicate n true
  set pf_t := List.replicate pf.length true
  set pre6 : List Word := [z, u_x, x ++ pf, x, x, u_n]
  set pre8 : List Word := [z, u_x, x ++ pf, x, x, u_n, u_x, pf]
  set pre10 : List Word := [z, u_x, x ++ pf, x, x, u_n, u_x, pf, [true], x]
  set pre11 : List Word := [z, u_x, x ++ pf, x, x, u_n, u_x, pf, [true], x, pf_t]
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec pre6 rfl j1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ :=
    mapScanIrred_exec [z] [x ++ pf, x, x, u_n] (fun _ => [true]) u_x [] rfl rfl j2 [] M1
  have hu_fl : u_x.flatMap (fun _ => [true]) = u_x := by
    rw [flatMap_const_true, List.length_replicate]
  simp only [List.nil_append, List.cons_append, hu_fl] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec (pre6 ++ [u_x]) rfl j3 [] M2
  obtain ⟨t4, M4, ht4, e4⟩ :=
    mapScanIrred_exec [z, u_x] [x, x, u_n, u_x] (fun b => [b]) (x ++ pf) [] rfl rfl j4 [] M3
  simp only [List.nil_append, List.cons_append, flatMap_singleton_id] at e4
  obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields1_irred_exec pre6 j5
    (L := []) (R := encodeFields [u_x, x ++ pf] ++ blanks M4)
    (P := fun R5 => ∃ M5, R5 = encodeFields [u_x, pf] ++ blanks M5)
    (Bnd := 60 * (x.length + (x ++ pf).length + 10) ^ 3)
    (fun hiD => by
      rw [entry_of_pos dropSelfAtUnary_len_pos]
      obtain ⟨td, Md, htd, hexd⟩ := dropSelfAtUnary_exec hiD x.length (x ++ pf) (leftStack pre6 []) M4
      rw [List.drop_left] at hexd
      exact ⟨td, _, htd, ⟨Md, rfl⟩, hexd⟩)
  rw [ef_app, ef_app] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := pushFieldIrred_exec pre8 rfl j6 [] M5
  obtain ⟨t7, M7, ht7, e7⟩ := appendConstIrred_exec pre8 [] [true] rfl j7 [] M6
  simp only [List.nil_append] at e7
  obtain ⟨t8, M8, ht8, e8⟩ := pushFieldIrred_exec (pre8 ++ [[true]]) rfl j8 [] M7
  obtain ⟨t9, M9, ht9, e9⟩ :=
    mapScanIrred_exec [z, u_x, x ++ pf] [x, u_n, u_x, pf, [true]] (fun b => [b]) x [] rfl rfl j9 [] M8
  simp only [List.nil_append, List.cons_append, flatMap_singleton_id] at e9
  obtain ⟨t10, M10, ht10, e10⟩ := pushFieldIrred_exec pre10 rfl j10 [] M9
  obtain ⟨t11, M11, ht11, e11⟩ :=
    mapScanIrred_exec [z, u_x, x ++ pf, x, x, u_n, u_x] [[true], x] (fun _ => [true]) pf [] rfl rfl j11 [] M10
  have hpf_fl : pf.flatMap (fun _ => [true]) = pf_t := flatMap_const_true pf
  simp only [List.nil_append, List.cons_append, hpf_fl] at e11
  obtain ⟨t12, M12, ht12, e12⟩ := pushFieldIrred_exec pre11 rfl j12 [] M11
  obtain ⟨t13, M13, ht13, e13⟩ :=
    mapScanIrred_exec [z, u_x, x ++ pf, x, x] [u_x, pf, [true], x, pf_t] (fun _ => [true]) u_n [] rfl rfl j13 [] M12
  have hun_fl : u_n.flatMap (fun _ => [true]) = u_n := by
    rw [flatMap_const_true, List.length_replicate]
  simp only [List.nil_append, List.cons_append, hun_fl] at e13
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 1 4 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 7)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 2 4 _)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 6 dropSelfAtUnary)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 8)] at e5
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 8 _)] at e6
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 9)] at e7
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 3 5 _)] at e8
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 10)] at e9
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 7 2 _)] at e10
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 11)] at e11
  rw [exits1_app, entry_of_pos (mapScanIrred_len_pos 5 5 _)] at e12
  dsimp only [pre6, pre8, pre10, pre11, u_x, u_n, pf_t] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13
  simp only [fieldsCost, List.append_assoc, List.cons_append, List.nil_append,
    List.length_append, List.length_replicate, List.length_nil, List.length_singleton,
    max_self] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13
  exact ⟨_, M13, ttSetupBuild_bound_aux hx_z hpf_z hn_x
      ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10 ht11 ht12 ht13,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6
      (execComp e7 (execComp e8 (execComp e9 (execComp e10 (execComp e11 (execComp e12 e13)))))))))))⟩

attribute [irreducible] ttSetupBuild

/-- 3-exit setup stage for `truthTableBlock`: exits `0` if `unpackPairProof z = none`, exits `1` if `parseUnary x = none` (malformed formula), or prepares the 12-field loop tape and exits `2`. -/
def ttSetupBlock : Block 3 :=
  unpackPairBlock.seq2
    (passJump 0)
    ((pushFieldIrred 4).seq
      ((mapScanIrred 3 0 (fun b => [b])).seq
        ((acrossFields2_irred 4 headerGenBlock).seq2
          (passJump 1)
          (ttSetupBuild.seq (passJump 2)))))

/-- `ttSetupBlock` has positive state count. -/
theorem ttSetupBlock_len_pos : 0 < ttSetupBlock.len := by
  simp [ttSetupBlock, unpackPairBlock_len_pos]

private theorem ttSetupBlock_bound_aux {z_len x_len pf_len n t1 t2 t3 t4 t5 : Nat}
    (hx_z : x_len ≤ z_len) (hpf_z : pf_len ≤ z_len) (_hn_x : n ≤ x_len)
    (ht1 : t1 ≤ 950 * (z_len + 10) ^ 3)
    (ht2 : t2 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 + 0)))) + 2)
    (ht3 : t3 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + 0))) + (x_len + 1) * (2 * x_len + 2 * 0 +
        2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht4 : t4 ≤ 2 * (z_len + 2 + (x_len + 2 + (x_len + pf_len + 2 + (x_len + 2 + 0)))) +
        40 * (x_len + 10) ^ 2 + 1)
    (ht5 : t5 ≤ 2500 * (z_len + 10) ^ 3) :
    t1 + (t2 + (t3 + (t4 + (t5 + 1)))) ≤ 4000 * (z_len + 10) ^ 3 := by
  let S := z_len + 10; have hS_def : z_len + 10 = S := rfl
  change t1 ≤ 950 * S ^ 3 at ht1
  change t5 ≤ 2500 * S ^ 3 at ht5
  change t1 + (t2 + (t3 + (t4 + (t5 + 1)))) ≤ 4000 * S ^ 3
  have hS1 : 1 ≤ S := by clear * - hS_def; omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have ht3_b : t3 ≤ 40 * S ^ 2 := by
    clear * - ht3 hx_z hpf_z hS_def hS_sq
    have hm := Nat.mul_le_mul (show x_len + 1 ≤ S by omega)
      (show 2 * x_len + 2 * 0 + 2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 20 * S by omega)
    rw [mul_left_sq] at hm; omega
  have ht4_b : t4 ≤ 80 * S ^ 2 := by
    clear * - ht4 hx_z hpf_z hS_def hS_sq
    have hp := Nat.pow_le_pow_left (show x_len + 10 ≤ S by omega) 2
    omega
  clear * - ht1 ht2 ht3_b ht4_b ht5 hx_z hpf_z hS_def hS_sq hS2_3 h1_3; omega

/-- Execution and cubic step bound (`≤ 4000 * (|z| + 10)^3`) for `ttSetupBlock`, branching on `unpackPairProof z` and `parseUnary x`. -/
theorem ttSetupBlock_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed ttSetupBlock p base exits) (z : Word) (M : Nat) :
    match unpackPairProof z with
    | none =>
        ∃ t RF, t ≤ 4000 * (z.length + 10) ^ 3 ∧
          Executes (step p) (base, [], none, encodeFields [z] ++ blanks M) t (exits 0, [], none, RF)
    | some (x, pf) =>
        match parseUnary x with
        | none =>
            ∃ t RF, t ≤ 4000 * (z.length + 10) ^ 3 ∧
              Executes (step p) (base, [], none, encodeFields [z] ++ blanks M) t (exits 1, [], none, RF)
        | some (n, body) =>
            z = pairProof x pf ∧ x = List.replicate n true ++ false :: body ∧
            ∃ t M', t ≤ 4000 * (z.length + 10) ^ 3 ∧
              Executes (step p) (base, [], none, encodeFields [z] ++ blanks M) t
                (exits 2, [], none,
                  encodeFields ([z, List.replicate x.length true, x ++ pf, x, x, List.replicate n true,
                    List.replicate x.length true, pf] ++ [[true], x, List.replicate pf.length true,
                      List.replicate n true]) ++ blanks M') := by
  unfold ttSetupBlock at h
  obtain ⟨iUnp, iRej0, iAfterUnp⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have iP4 := iAfterUnp.seq_left (Or.inl (by decide))
  have iM30 := iAfterUnp.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨iHdr, iAcc1, iAfterHdr⟩ := iAfterUnp.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have iBuild := iAfterHdr.seq_left (Or.inl (by decide))
  have iLoop2 := iAfterHdr.seq_right
  have hu := unpackPairBlock_exec iUnp z M
  rcases hup : unpackPairProof z with _ | ⟨x, pf⟩
  · simp only [hup] at hu ⊢
    obtain ⟨t1, RF, ht1, e1⟩ := hu
    rw [exits2_zero, entry_of_pos (passJump_len_pos 0)] at e1
    have hS1 : 1 ≤ (z.length + 10) ^ 3 := Nat.one_le_pow 3 (z.length + 10) (by omega)
    exact ⟨t1 + 1, RF, by omega, execComp e1 (passJump_exec iRej0 _)⟩
  · simp only [hup] at hu ⊢
    obtain ⟨hz_eq, t1, M1, ht1, e1⟩ := hu
    have hx_z : x.length ≤ z.length := by rw [hz_eq, pairProof_length]; omega
    have hpf_z : pf.length ≤ z.length := by rw [hz_eq, pairProof_length]; omega
    have hxp_z : (x ++ pf).length ≤ z.length := by rw [hz_eq, pairProof_length]; simp; omega
    set u_x := List.replicate x.length true
    set pre4 : List Word := [z, u_x, x ++ pf, x]
    rw [exits2_one, entry_seq, entry_of_pos (pushFieldIrred_len_pos 4)] at e1
    obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec pre4 rfl iP4 [] M1
    rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 3 0 _)] at e2
    obtain ⟨t3, M3, ht3, e3⟩ :=
      mapScanIrred_exec [z, u_x, x ++ pf] [] (fun b => [b]) x [] rfl rfl iM30 [] M2
    simp only [List.nil_append, flatMap_singleton_id] at e3
    have hp3a : [z, u_x, x ++ pf] ++ x :: [[]] = pre4 ++ [[]] := rfl
    have hp3b : [z, u_x, x ++ pf] ++ x :: [x] = pre4 ++ [x] := rfl
    rw [hp3a, hp3b, exits1_app, entry_of_pos (by simp [acrossFields2_irred_len_pos])] at e3
    rcases hp : parseUnary x with _ | ⟨n, body⟩
    · simp only [hp] at ⊢
      obtain ⟨t4, R4, ht4, ⟨M4, rfl⟩, e4⟩ := acrossFields2_irred_exec pre4 iHdr
        (L := []) (R := encodeFields [x] ++ blanks M3)
        (P := fun R4 => ∃ M4, R4 = encodeFields [x, u_x] ++ blanks M4)
        (Bnd := 40 * (x.length + 10) ^ 2) (ei := 0)
        (fun hiH => by
          have hh := headerGenBlock_exec hiH x (leftStack pre4 []) M3
          simp only [hp] at hh
          obtain ⟨th, M4, hth, hexh⟩ := hh
          exact ⟨th, _, hth, ⟨M4, rfl⟩, hexh⟩)
      have he4_in : encodeFields pre4 ++ (encodeFields [x] ++ blanks M3) =
          encodeFields (pre4 ++ [x]) ++ blanks M3 := ef_app _ _ _
      rw [he4_in, exits2_zero, entry_of_pos (passJump_len_pos 1)] at e4
      have htot : t1 + (t2 + (t3 + (t4 + 1))) ≤ 4000 * (z.length + 10) ^ 3 := by
        dsimp only [pre4, u_x] at ht2 ht3 ht4
        simp only [fieldsCost, List.length_append, List.length_replicate, List.length_nil,
          List.length_singleton, max_self] at ht2 ht3 ht4
        set S := z.length + 10
        have hS1 : 1 ≤ S := by dsimp only [S]; omega
        have hS_sq : S ≤ S ^ 2 := by
          calc S = S ^ 1 := (Nat.pow_one S).symm
            _ ≤ S ^ 2 := Nat.pow_le_pow_right hS1 (by decide)
        have hS2_3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
        have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
        have ht1_b : t1 ≤ 950 * S ^ 3 := ht1
        have ht2_b : t2 ≤ 20 * S := by dsimp only [S] at ht2 ⊢; omega
        have ht3_pre : t3 ≤ 10 * S + (x.length + 1) * (2 * x.length + 2 * 0 +
            2 * (0 + x.length * (1 + 1)) + 3 * (1 + 1) + 16) := by
          dsimp only [S] at ht3 ⊢; omega
        have ht3_b : t3 ≤ 40 * S ^ 2 := by
          have hm := Nat.mul_le_mul (show x.length + 1 ≤ S by dsimp only [S]; omega)
            (show 2 * x.length + 2 * 0 + 2 * (0 + x.length * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 20 * S by
              dsimp only [S]; omega)
          rw [mul_left_sq] at hm; omega
        have ht4_pre : t4 ≤ 15 * S + 40 * (x.length + 10) ^ 2 + 1 := by
          dsimp only [S] at ht4 ⊢; omega
        have ht4_b : t4 ≤ 80 * S ^ 2 := by
          have hp2 := Nat.pow_le_pow_left (show x.length + 10 ≤ S by dsimp only [S]; omega) 2
          omega
        change t1 + (t2 + (t3 + (t4 + 1))) ≤ 4000 * S ^ 3
        omega
      exact ⟨_, _, htot, execComp e1 (execComp e2 (execComp e3 (execComp e4 (passJump_exec iAcc1 _))))⟩
    · simp only [hp] at ⊢
      have hx_eq : x = List.replicate n true ++ false :: body := by
        simpa [unary] using parseUnary_sound hp
      have hn_x : n ≤ x.length := by rw [hx_eq]; simp
      set u_n := List.replicate n true
      obtain ⟨t4, R4, ht4, ⟨M4, rfl⟩, e4⟩ := acrossFields2_irred_exec pre4 iHdr
        (L := []) (R := encodeFields [x] ++ blanks M3)
        (P := fun R4 => ∃ M4, R4 = encodeFields [x, u_n] ++ blanks M4)
        (Bnd := 40 * (x.length + 10) ^ 2) (ei := 1)
        (fun hiH => by
          have hh := headerGenBlock_exec hiH x (leftStack pre4 []) M3
          simp only [hp] at hh
          obtain ⟨_, th, M4, hth, hexh⟩ := hh
          exact ⟨th, _, hth, ⟨M4, rfl⟩, hexh⟩)
      have he4_in : encodeFields pre4 ++ (encodeFields [x] ++ blanks M3) =
          encodeFields (pre4 ++ [x]) ++ blanks M3 := ef_app _ _ _
      have he4_out : encodeFields pre4 ++ (encodeFields [x, u_n] ++ blanks M4) =
          encodeFields (pre4 ++ [x, u_n]) ++ blanks M4 := ef_app _ _ _
      rw [he4_in, he4_out, exits2_one, entry_seq, entry_of_pos ttSetupBuild_len_pos] at e4
      obtain ⟨t5, M5, ht5, e5⟩ := ttSetupBuild_exec iBuild z x pf n hx_z hpf_z hn_x M4
      rw [exits1_app, entry_of_pos (passJump_len_pos 2)] at e5
      have e6 := passJump_exec iLoop2 ([], none, encodeFields ([z, u_x, x ++ pf, x, x, u_n, u_x, pf] ++
        [[true], x, List.replicate pf.length true, u_n]) ++ blanks M5)
      dsimp only [pre4, u_x, u_n] at ht2 ht3 ht4
      simp only [fieldsCost, List.length_append, List.length_replicate, List.length_nil,
        List.length_singleton, max_self] at ht2 ht3 ht4
      have ht_all := ttSetupBlock_bound_aux hx_z hpf_z hn_x ht1 ht2 ht3 ht4 ht5
      exact ⟨hz_eq, hx_eq, _, M5, ht_all,
        execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))⟩

attribute [irreducible] ttSetupBlock

/-- One iteration of the exhaustive truth-table verifier: evaluates `x` under the current assignment (field `11`), clears the acceptance flag on satisfaction or tally exhaustion, and decrements the binary assignment counter and proof tally. -/
def ttLoopBody : Block 2 :=
  seq3 (acrossFields3_irred 9 (verifyFormulaBlock 1))
    (passJump 0)
    ((acrossFields2_irred 11 binaryDecBlock).seq2
      (passJump 0)
      ((acrossFields2_irred 10 unaryDecInPlaceBlock).seq2
        ((acrossFields1_irred 8 setFlagFalseBlock).seq (passJump 0))
        (passJump 1)))
    ((acrossFields1_irred 8 setFlagFalseBlock).seq (passJump 0))

/-- `ttLoopBody` has positive state count. -/
theorem ttLoopBody_len_pos : 0 < ttLoopBody.len := by
  simp [ttLoopBody, acrossFields3_irred_len_pos]

private theorem ttLoop_step_bound {S t1 t2 t3 t4 : Nat} (hS1 : 1 ≤ S) (hS_sq : S ≤ S ^ 2) (hS2_3 : S ^ 2 ≤ S ^ 3)
    (h1 : t1 ≤ 30 * S + 500 * (3 * S) ^ 3 + 1)
    (h2 : t2 ≤ 35 * S + 4 * S + 4)
    (h3 : t3 ≤ 30 * S + 2 * S + 6)
    (h4 : t4 ≤ 30 * S + 4) :
    t1 + (t2 + (t3 + (t4 + 1))) ≤ 15000 * S ^ 3 := by
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  rw [Nat.mul_pow] at h1
  omega

private theorem ttLoop_fc8 {z x pf : Word} {n : Nat}
    (hx : x.length ≤ z.length) (hpf : pf.length ≤ z.length) (hn : n ≤ x.length) :
    fieldsCost [z, List.replicate x.length true, x ++ pf, x, x,
      List.replicate n true, List.replicate x.length true, pf] + 20 ≤ 10 * (z.length + 10) := by
  simp only [fieldsCost, List.length_append, List.length_replicate, List.length_nil]; omega

private theorem ttLoop_t1_b {pre8 : List Word} {t1 x_len pf_len a_len S : Nat}
    (hpre : fieldsCost pre8 + 20 ≤ 10 * S)
    (ht1 : t1 ≤ 2 * fieldsCost (pre8 ++ [[true]]) + 500 * (x_len + (pf_len + 2 + 0) + a_len + 10) ^ 3 + 1)
    (h3 : x_len + (pf_len + 2 + 0) + a_len + 10 ≤ 3 * S) :
    t1 ≤ 30 * S + 500 * (3 * S) ^ 3 + 1 := by
  rw [fc_app] at ht1; simp only [fieldsCost, List.length_singleton] at ht1
  have := Nat.pow_le_pow_left h3 3; omega

private theorem ttLoop_t2_b {pre8 : List Word} {x pf_tally a_cur : Word} {t2 pf_len S : Nat}
    (hpre : fieldsCost pre8 + 20 ≤ 10 * S)
    (ht2 : t2 ≤ 2 * fieldsCost (pre8 ++ [[true], x, pf_tally]) + (4 * a_cur.length + 4) + 1)
    (hpf_len : pf_tally.length = pf_len) (hpf_S : pf_len ≤ S)
    (hx_S : x.length ≤ S) (ha_S : a_cur.length ≤ S) :
    t2 ≤ 35 * S + 4 * S + 4 := by
  rw [fc_app] at ht2; simp only [fieldsCost, List.length_singleton, hpf_len] at ht2; omega

private theorem ttLoop_t3_b {pre8 : List Word} {x pf_tally : Word} {t3 pf_len S : Nat}
    (hpre : fieldsCost pre8 + 20 ≤ 10 * S)
    (ht3 : t3 ≤ 2 * fieldsCost (pre8 ++ [[true], x]) + (2 * pf_tally.length + 6) + 1)
    (hpf_len : pf_tally.length = pf_len) (hpf_S : pf_len ≤ S) (hx_S : x.length ≤ S) :
    t3 ≤ 30 * S + 2 * S + 6 := by
  rw [fc_app] at ht3; simp only [fieldsCost, List.length_singleton, hpf_len] at ht3; omega

private theorem ttLoop_t4_b {pre8 : List Word} {t4 S : Nat}
    (hpre : fieldsCost pre8 + 20 ≤ 10 * S) (ht4 : t4 ≤ 2 * fieldsCost pre8 + 3 + 1) :
    t4 ≤ 30 * S + 4 := by omega

private theorem ttLoop_har {x body : Word} {n ar : Nat} {f : Formula ar}
    (hx_eq : x = List.replicate n true ++ false :: body)
    (hdec : decodeFormula x = some ⟨ar, f⟩) : ar = n := by
  have hs := decodeFormula_sound hdec
  have hpu := congrArg parseUnary hs
  have hx_u : parseUnary x = some (n, body) := by rw [hx_eq]; simpa [unary] using parseUnary_append n body
  have hf_u : parseUnary (encodeFormula f) = some (ar, encodeBody f) := by simp [encodeFormula]
  rw [hx_u, hf_u] at hpu
  exact (Prod.mk.inj (Option.some.inj hpu)).1.symm

private theorem ttLoop_step {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (Block.loop ttLoopBody) p base exits)
    (z x pf body a_cur pf_tally : Word) (n : Nat)
    (hz_eq : z = pairProof x pf)
    (hx_eq : x = List.replicate n true ++ false :: body)
    (ha_len : a_cur.length = n)
    (hpf_len : pf_tally.length = pf.length)
    (k_cnt : Nat) (hcnt : pf_tally.countP id = k_cnt) (M : Nat) :
    let pre8 : List Word := [z, List.replicate x.length true, x ++ pf, x, x, List.replicate n true,
      List.replicate x.length true, pf]
    (∃ b_out pf_out a_out M' t,
      t ≤ 15000 * (z.length + 10) ^ 3 ∧
      Executes (step p)
        (base, [], none, encodeFields (pre8 ++ [[true], x, pf_tally, a_cur]) ++ blanks M)
        t (exits 0, [], none, encodeFields (pre8 ++ [[b_out], x, pf_out, a_out]) ++ blanks M') ∧
      (b_out = true → match decodeFormula x with
        | none => True
        | some ⟨ar, f⟩ => ∃ _ : ar = n,
            PNP.BinaryCounter.value a_cur ≤ k_cnt ∧
            ∀ v ≤ PNP.BinaryCounter.value a_cur, f.eval (fun i => v.testBit i.val) = false) ∧
      (match decodeFormula x with
        | none => b_out = true
        | some ⟨_, f⟩ =>
            (∀ v ≤ PNP.BinaryCounter.value a_cur, f.eval (fun i => v.testBit i.val) = false) →
            PNP.BinaryCounter.value a_cur ≤ k_cnt → b_out = true)) ∨
    (∃ k' a_next pf_next M1 t_step,
      k_cnt = k' + 1 ∧
      a_next.length = n ∧
      pf_next.length = pf.length ∧
      pf_next.countP id = k' ∧
      t_step ≤ 15000 * (z.length + 10) ^ 3 ∧
      Executes (step p)
        (base, [], none, encodeFields (pre8 ++ [[true], x, pf_tally, a_cur]) ++ blanks M)
        t_step (base, [], none, encodeFields (pre8 ++ [[true], x, pf_next, a_next]) ++ blanks M1) ∧
      (∀ v : Nat, v = PNP.BinaryCounter.value a_cur →
        match decodeFormula x with
        | none => True
        | some ⟨_, f⟩ => f.eval (fun i => v.testBit i.val) = false) ∧
      PNP.BinaryCounter.value a_next + 1 = PNP.BinaryCounter.value a_cur) := by
  intro pre8
  have hl := h.loop ttLoopBody_len_pos
  unfold ttLoopBody at hl
  obtain ⟨iVer, iV0, iV1, iV2⟩ := seq3_parts hl (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨iDec, iD0, iD1⟩ := iV1.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨iUdec, iU0, iU1⟩ := iD1.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hx_z : x.length ≤ z.length := by rw [hz_eq, pairProof_length]; omega
  have hpf_z : pf.length ≤ z.length := by rw [hz_eq, pairProof_length]; omega
  have hn_x : n ≤ x.length := by rw [hx_eq, List.length_append, List.length_replicate]; omega
  set S := z.length + 10
  have hS1 : 1 ≤ S := by clear * -; dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS2_3 : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  set pre9 : List Word := pre8 ++ [[true]]
  set outOpt : Option Bool := match decodeFormula x with
    | none => none | some ⟨_, f⟩ => some (f.eval fun i => (PNP.BinaryCounter.value a_cur).testBit i.val)
  have hpre8 : fieldsCost pre8 + 20 ≤ 10 * S := ttLoop_fc8 hx_z hpf_z hn_x
  obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields3_irred_exec_P pre9 iVer
    (L := []) (R := encodeFields [x, pf_tally, a_cur] ++ blanks M)
    (P := fun R1 => ∃ M1, R1 = encodeFields [x, pf_tally, a_cur] ++ blanks M1)
    (Bnd := 500 * (x.length + fieldsCost [pf_tally] + a_cur.length + 10) ^ 3)
    (ei := optBoolExit outOpt)
    (fun hiV => by
      obtain ⟨tv, Mv, htv, hexv⟩ := verifyFormulaBlock_exec [pf_tally] hiV body a_cur _ M
      have hx_aw : List.replicate a_cur.length true ++ false :: body = x := by
        rw [ha_len]; exact hx_eq.symm
      simp only [hx_aw, List.cons_append] at htv hexv
      exact ⟨tv, _, htv, ⟨Mv, rfl⟩, hexv⟩)
  rw [ef_app, ef_app, List.append_assoc] at e1
  have ht1_b : t1 ≤ 30 * S + 500 * (3 * S) ^ 3 + 1 := by
    simp only [fieldsCost, hpf_len, ha_len] at ht1
    exact ttLoop_t1_b hpre8 ht1 (by omega)
  rcases hdec : decodeFormula x with _ | ⟨ar, f⟩
  · left
    simp only [outOpt, hdec, Bool.false_eq_true, ↓reduceIte, optBoolExit, exits3_zero] at e1
    rw [entry_of_pos (passJump_len_pos 0)] at e1
    have e2 := passJump_exec iV0 ([], none, encodeFields (pre8 ++ [[true], x, pf_tally, a_cur]) ++ blanks M1)
    rw [exits2_zero] at e2
    have hstep := ttLoop_step_bound hS1 hS_sq hS2_3 ht1_b (by omega : 0 ≤ 35 * S + 4 * S + 4)
      (by omega : 0 ≤ 30 * S + 2 * S + 6) (by omega : 0 ≤ 30 * S + 4)
    refine ⟨true, pf_tally, a_cur, M1, t1 + 1, by simpa only [S] using hstep,
      execComp e1 e2, fun _ => by simp only [hdec], by simp only [hdec]⟩
  · have har : ar = n := ttLoop_har hx_eq hdec
    subst har
    cases hevf : f.eval (fun i => (PNP.BinaryCounter.value a_cur).testBit i.val)
    · simp only [outOpt, hdec, hevf, Bool.false_eq_true, ↓reduceIte, optBoolExit, exits3_one] at e1
      rw [entry_of_pos (by dsimp only [Block.seq2]; exact Nat.add_pos_left (Nat.add_pos_left (acrossFields2_irred_len_pos _ _) _) _)] at e1
      by_cases hval : PNP.BinaryCounter.value a_cur = 0
      · left
        obtain ⟨t2, R2, ht2, ⟨rfl⟩, e2⟩ := acrossFields2_irred_exec (pre8 ++ [[true], x, pf_tally]) iDec
          (L := []) (R := encodeFields [a_cur] ++ blanks M1)
          (P := fun R2 => R2 = encodeFields [a_cur] ++ blanks M1)
          (Bnd := 4 * a_cur.length + 4) (ei := 0)
          (fun hiD => by
            obtain ⟨td, htd, hexd⟩ := (binaryDecBlock_exec hiD a_cur (leftStack (pre8 ++ [[true], x, pf_tally]) []) (blanks M1)).1 hval
            exact ⟨td, _, htd, rfl, by
              simpa only [encodeFields, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                List.append_assoc] using hexd⟩)
        rw [ef_app, List.append_assoc] at e2
        rw [exits2_zero, entry_of_pos (passJump_len_pos 0)] at e2
        have e3 := passJump_exec iD0 ([], none, encodeFields (pre8 ++ [[true], x, pf_tally, a_cur]) ++ blanks M1)
        rw [exits2_zero] at e3
        have ht2_b := ttLoop_t2_b hpre8 ht2 hpf_len (by omega) (by omega) (by omega)
        have hstep := ttLoop_step_bound hS1 hS_sq hS2_3 ht1_b ht2_b
          (by omega : 0 ≤ 30 * S + 2 * S + 6) (by omega : 0 ≤ 30 * S + 4)
        refine ⟨true, pf_tally, a_cur, M1, t1 + (t2 + 1), by simpa only [S] using hstep,
          execComp e1 (execComp e2 e3), fun _ => by
            dsimp only
            refine ⟨rfl, by omega, fun v hv => by
              have hv0 : v = PNP.BinaryCounter.value a_cur := by omega
              rw [hv0]; exact hevf⟩,
          by simp only [hdec]; exact fun _ _ => trivial⟩
      · have hpos_val : 0 < PNP.BinaryCounter.value a_cur := Nat.pos_of_ne_zero hval
        obtain ⟨t2, R2, ht2, ⟨a_next, ha_nlen, ha_nval, rfl⟩, e2⟩ :=
          acrossFields2_irred_exec (pre8 ++ [[true], x, pf_tally]) iDec
            (L := []) (R := encodeFields [a_cur] ++ blanks M1)
            (P := fun R2 => ∃ a_next : Word, a_next.length = a_cur.length ∧
              PNP.BinaryCounter.value a_next + 1 = PNP.BinaryCounter.value a_cur ∧
              R2 = encodeFields [a_next] ++ blanks M1)
            (Bnd := 4 * a_cur.length + 4) (ei := 1)
            (fun hiD => by
              obtain ⟨a_next, td, htd, hlen, hdecv, hexd⟩ :=
                (binaryDecBlock_exec hiD a_cur (leftStack (pre8 ++ [[true], x, pf_tally]) []) (blanks M1)).2 hpos_val
              exact ⟨td, _, htd, ⟨a_next, hlen, hdecv, rfl⟩, by
                simpa only [encodeFields, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                  List.append_assoc] using hexd⟩)
        rw [ef_app, ef_app, List.append_assoc, List.append_assoc] at e2
        rw [exits2_one, entry_of_pos (by dsimp only [Block.seq2]; exact Nat.add_pos_left (Nat.add_pos_left (acrossFields2_irred_len_pos _ _) _) _)] at e2
        cases k_cnt with
        | zero =>
            left
            obtain ⟨t3, R3, ht3, ⟨rfl⟩, e3⟩ :=
              acrossFields2_irred_exec (pre8 ++ [[true], x]) iUdec
                (L := []) (R := encodeFields [pf_tally, a_next] ++ blanks M1)
                (P := fun R3 => R3 = encodeFields [pf_tally, a_next] ++ blanks M1)
                (Bnd := 2 * pf_tally.length + 6) (ei := 0)
                (fun hiU => by
                  obtain ⟨tu, htu, hexu⟩ := (unaryDecInPlaceBlock_exec hiU pf_tally (leftStack (pre8 ++ [[true], x]) [])
                    (encodeFields [a_next] ++ blanks M1)).1 hcnt
                  refine ⟨tu, _, htu, rfl, ?_⟩
                  simpa only [encodeFields, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                    List.append_assoc] using hexu)
            rw [ef_app, List.append_assoc] at e3
            rw [exits2_zero, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 8 setFlagFalseBlock)] at e3
            obtain ⟨t4, R4, ht4, ⟨rfl⟩, e4⟩ :=
              acrossFields1_irred_exec pre8 (iU0.seq_left (Or.inl (by decide)))
                (L := []) (R := encodeFields [[true], x, pf_tally, a_next] ++ blanks M1)
                (P := fun R4 => R4 = encodeFields [[false], x, pf_tally, a_next] ++ blanks M1)
                (Bnd := 3)
                (fun hiF => by
                  rw [entry_of_pos setFlagFalseBlock_len_pos]
                  refine ⟨3, _, le_rfl, rfl, ?_⟩
                  simpa only [encodeFields, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
                    setFlagFalseBlock_exec hiF true (leftStack pre8 [])
                      (none :: (encodeFields [x, pf_tally, a_next] ++ blanks M1)))
            rw [ef_app, ef_app] at e4
            rw [exits1_app, entry_of_pos (passJump_len_pos 0)] at e4
            have e5 := passJump_exec iU0.seq_right ([], none, encodeFields (pre8 ++ [[false], x, pf_tally, a_next]) ++ blanks M1)
            rw [exits2_zero] at e5
            have ht2_b := ttLoop_t2_b hpre8 ht2 hpf_len (by omega) (by omega) (by omega)
            have ht3_b := ttLoop_t3_b hpre8 ht3 hpf_len (by omega) (by omega)
            have ht4_b := ttLoop_t4_b hpre8 ht4
            have hstep := ttLoop_step_bound hS1 hS_sq hS2_3 ht1_b ht2_b ht3_b ht4_b
            refine ⟨false, pf_tally, a_next, M1, t1 + (t2 + (t3 + (t4 + 1))),
              (by simpa only [S, Nat.zero_add] using hstep),
              execComp e1 (execComp e2 (execComp e3 (execComp e4 e5))),
              (fun hbf => False.elim (Bool.false_ne_true hbf)), (by simp only [hdec]; intro _ hle; omega)⟩
        | succ k' =>
            right
            have hcnt_pos : 0 < pf_tally.countP id := by omega
            obtain ⟨t3, R3, ht3, ⟨pf_next, hpf_nlen, hpf_ncnt, rfl⟩, e3⟩ :=
              acrossFields2_irred_exec (pre8 ++ [[true], x]) iUdec
                (L := []) (R := encodeFields [pf_tally, a_next] ++ blanks M1)
                (P := fun R3 => ∃ pf_next : Word, pf_next.length = pf_tally.length ∧
                  pf_next.countP id + 1 = pf_tally.countP id ∧
                  R3 = encodeFields [pf_next, a_next] ++ blanks M1)
                (Bnd := 2 * pf_tally.length + 6) (ei := 1)
                (fun hiU => by
                  obtain ⟨pf_next, tu, htu, hlen, hncnt, hexu⟩ :=
                    (unaryDecInPlaceBlock_exec hiU pf_tally (leftStack (pre8 ++ [[true], x]) [])
                      (encodeFields [a_next] ++ blanks M1)).2 hcnt_pos
                  refine ⟨tu, _, htu, ⟨pf_next, hlen, hncnt, rfl⟩, ?_⟩
                  simpa only [encodeFields, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                    List.append_assoc] using hexu)
            rw [ef_app, ef_app, List.append_assoc, List.append_assoc] at e3
            rw [exits2_one, entry_of_pos (passJump_len_pos 1)] at e3
            have e4 := passJump_exec iU1 ([], none, encodeFields (pre8 ++ [[true], x, pf_next, a_next]) ++ blanks M1)
            rw [exits2_one] at e4
            have ht2_b := ttLoop_t2_b hpre8 ht2 hpf_len (by omega) (by omega) (by omega)
            have ht3_b := ttLoop_t3_b hpre8 ht3 hpf_len (by omega) (by omega)
            have hstep := ttLoop_step_bound hS1 hS_sq hS2_3 ht1_b ht2_b ht3_b (by omega : 0 ≤ 30 * S + 4)
            refine ⟨k', a_next, pf_next, M1, t1 + (t2 + (t3 + 1)), rfl, ha_nlen.trans ha_len,
              hpf_nlen.trans hpf_len, by omega, by simpa only [S, Nat.zero_add] using hstep,
              execComp e1 (execComp e2 (execComp e3 e4)),
              fun v hv => by subst hv; simp only [hdec]; exact hevf, ha_nval⟩
    · left
      simp only [outOpt, hdec, hevf, ↓reduceIte, optBoolExit, exits3_two] at e1
      rw [entry_seq, entry_of_pos (acrossFields1_irred_len_pos 8 setFlagFalseBlock)] at e1
      obtain ⟨t4, R4, ht4, ⟨rfl⟩, e2⟩ :=
        acrossFields1_irred_exec pre8 (iV2.seq_left (Or.inl (by decide)))
          (L := []) (R := encodeFields [[true], x, pf_tally, a_cur] ++ blanks M1)
          (P := fun R4 => R4 = encodeFields [[false], x, pf_tally, a_cur] ++ blanks M1)
          (Bnd := 3)
          (fun hiF => by
            rw [entry_of_pos setFlagFalseBlock_len_pos]
            refine ⟨3, _, le_rfl, rfl, ?_⟩
            simpa only [encodeFields, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
              setFlagFalseBlock_exec hiF true (leftStack pre8 [])
                (none :: (encodeFields [x, pf_tally, a_cur] ++ blanks M1)))
      rw [ef_app, ef_app] at e2
      rw [exits1_app, entry_of_pos (passJump_len_pos 0)] at e2
      have e3 := passJump_exec iV2.seq_right ([], none, encodeFields (pre8 ++ [[false], x, pf_tally, a_cur]) ++ blanks M1)
      rw [exits2_zero] at e3
      have ht4_b := ttLoop_t4_b hpre8 ht4
      have hstep := ttLoop_step_bound hS1 hS_sq hS2_3 ht1_b
        (by omega : 0 ≤ 35 * S + 4 * S + 4) (by omega : 0 ≤ 30 * S + 2 * S + 6) ht4_b
      simp only [Nat.zero_add] at hstep
      refine ⟨false, pf_tally, a_cur, M1, t1 + (t4 + 1), by simpa only [S] using hstep,
        execComp e1 (execComp e2 e3), (fun hbf => False.elim (Bool.false_ne_true hbf)),
        (by simp only [hdec]; intro hall _; have := hall (PNP.BinaryCounter.value a_cur) le_rfl; rw [hevf] at this; cases this)⟩

private theorem ttLoop_exec_core {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (Block.loop ttLoopBody) p base exits)
    (z x pf body a_cur pf_tally : Word) (n : Nat)
    (hz_eq : z = pairProof x pf)
    (hx_eq : x = List.replicate n true ++ false :: body)
    (ha_len : a_cur.length = n)
    (hpf_len : pf_tally.length = pf.length)
    (k_cnt : Nat) (hcnt : pf_tally.countP id = k_cnt) (M : Nat) :
    let pre8 : List Word := [z, List.replicate x.length true, x ++ pf, x, x, List.replicate n true,
      List.replicate x.length true, pf]
    ∃ b_out pf_out a_out M' t,
      t ≤ (k_cnt + 1) * (15000 * (z.length + 10) ^ 3) ∧
      Executes (step p)
        (base, [], none, encodeFields (pre8 ++ [[true], x, pf_tally, a_cur]) ++ blanks M)
        t (exits 0, [], none, encodeFields (pre8 ++ [[b_out], x, pf_out, a_out]) ++ blanks M') ∧
      (b_out = true → match decodeFormula x with
        | none => True
        | some ⟨ar, f⟩ => ∃ _ : ar = n,
            PNP.BinaryCounter.value a_cur ≤ k_cnt ∧
            ∀ v ≤ PNP.BinaryCounter.value a_cur, f.eval (fun i => v.testBit i.val) = false) ∧
      (match decodeFormula x with
        | none => b_out = true
        | some ⟨_, f⟩ =>
            (∀ v ≤ PNP.BinaryCounter.value a_cur, f.eval (fun i => v.testBit i.val) = false) →
            PNP.BinaryCounter.value a_cur ≤ k_cnt → b_out = true) := by
  induction k_cnt generalizing a_cur pf_tally M with
  | zero =>
      rcases ttLoop_step h z x pf body a_cur pf_tally n hz_eq hx_eq ha_len hpf_len 0 hcnt M with
        ⟨b_out, pf_out, a_out, M', t, ht, hex, hs, hc⟩ | ⟨k', _, _, _, _, hk, _⟩
      · exact ⟨b_out, pf_out, a_out, M', t, by simpa only [Nat.zero_add, Nat.one_mul] using ht, hex, hs, hc⟩
      · cases hk
  | succ k' ih =>
      rcases ttLoop_step h z x pf body a_cur pf_tally n hz_eq hx_eq ha_len hpf_len (k' + 1) hcnt M with
        ⟨b_out, pf_out, a_out, M', t, ht, hex, hs, hc⟩ |
        ⟨k1, a_next, pf_next, M1, t_step, hk, ha_n, hpf_n, hk_n, ht_s, hex_s, hev_s, hdec_v⟩
      · refine ⟨b_out, pf_out, a_out, M', t, Nat.le_trans ht (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)),
          hex, hs, hc⟩
      · injection hk with hk_eq; subst hk_eq
        obtain ⟨b_out, pf_out, a_out, M_fin, t_rem, ht_rem, e_rem, hsound_rem, hcomp_rem⟩ :=
          ih a_next pf_next ha_n hpf_n hk_n M1
        refine ⟨b_out, pf_out, a_out, M_fin, t_step + t_rem, ?_, execComp hex_s e_rem, fun hb => ?_, ?_⟩
        · rw [Nat.add_mul, Nat.one_mul, Nat.add_comm _ (15000 * _)]
          exact Nat.add_le_add ht_s ht_rem
        · have hsr := hsound_rem hb
          cases hdec : decodeFormula x with
          | none => trivial
          | some p_f =>
              rcases p_f with ⟨ar, f⟩
              rw [hdec] at hsr
              obtain ⟨rfl, hk_rec, hrec⟩ := hsr
              refine ⟨rfl, by omega, fun v hv => ?_⟩
              by_cases hveq : v = PNP.BinaryCounter.value a_cur
              · have := hev_s v hveq; rwa [hdec] at this
              · exact hrec v (by omega)
        · cases hdec : decodeFormula x with
          | none =>
              have := hcomp_rem; rwa [hdec] at this
          | some p_f =>
              rcases p_f with ⟨ar, f⟩
              intro hall hle
              have := hcomp_rem
              rw [hdec] at this
              exact this (fun v hv => hall v (by omega)) (by omega)

/-- Full execution invariant for `Block.loop ttLoopBody`: completes in `O((k_cnt + 1) * S^3)` steps and leaves the acceptance flag `true` iff `x` is malformed or `x` evaluates to `false` on all assignments `≤ value a_cur` within the remaining tally budget `k_cnt`. -/
theorem ttLoop_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (Block.loop ttLoopBody) p base exits)
    (z x pf body a_cur pf_tally : Word) (n : Nat)
    (hz_eq : z = pairProof x pf)
    (hx_eq : x = List.replicate n true ++ false :: body)
    (ha_len : a_cur.length = n)
    (hpf_len : pf_tally.length = pf.length) :
    ∀ k_cnt, pf_tally.countP id = k_cnt →
    ∀ M,
    let pre8 : List Word := [z, List.replicate x.length true, x ++ pf, x, x, List.replicate n true,
      List.replicate x.length true, pf]
    ∃ b_out pf_out a_out M' t,
      t ≤ (k_cnt + 1) * (15000 * (z.length + 10) ^ 3) ∧
      Executes (step p)
        (base, [], none, encodeFields (pre8 ++ [[true], x, pf_tally, a_cur]) ++ blanks M)
        t (exits 0, [], none, encodeFields (pre8 ++ [[b_out], x, pf_out, a_out]) ++ blanks M') ∧
      (b_out = true → match decodeFormula x with
        | none => True
        | some ⟨ar, f⟩ => ∃ _ : ar = n,
            PNP.BinaryCounter.value a_cur ≤ k_cnt ∧
            ∀ v ≤ PNP.BinaryCounter.value a_cur, f.eval (fun i => v.testBit i.val) = false) ∧
      (match decodeFormula x with
        | none => b_out = true
        | some ⟨_, f⟩ =>
            (∀ v ≤ PNP.BinaryCounter.value a_cur, f.eval (fun i => v.testBit i.val) = false) →
            PNP.BinaryCounter.value a_cur ≤ k_cnt → b_out = true) :=
  fun k_cnt hcnt M =>
    ttLoop_exec_core h z x pf body a_cur pf_tally n hz_eq hx_eq ha_len hpf_len k_cnt hcnt M

attribute [irreducible] ttLoopBody

/-- Complete 2-exit `BinaryMachine` block for the truth-table `coSatWord` verifier: runs `ttSetupBlock`, loops `ttLoopBody`, and outputs the final acceptance flag via `testFlagTrueBlock`. -/
def truthTableBlock : Block 2 :=
  seq3 ttSetupBlock
    (passJump 0)
    (passJump 1)
    ((Block.loop ttLoopBody).seq (acrossFields2_irred 8 testFlagTrueBlock))

/-- `truthTableBlock` has positive state count. -/
theorem truthTableBlock_len_pos : 0 < truthTableBlock.len := by
  simp [truthTableBlock, ttSetupBlock_len_pos]

/-- Constant factor (`30000 * 10^4`) in the degree-4 polynomial step bound for `truthTableBlock`. -/
def truthTableCost : Nat := 30000 * 10 ^ 4

/-- Exact Boolean acceptance specification of `truthTableBlock`: accepts `pairProof x pf` iff either `x` is malformed or `x` encodes an unsatisfiable `n`-variable formula with padding `2^n ≤ pf.length + 1`. -/
def ttAccepts (z : Word) : Bool :=
  match unpackPairProof z with
  | none => false
  | some (x, pf) =>
      match decodeFormula x with
      | none => true
      | some ⟨n, f⟩ => !FiniteSearch.sat f && decide (2 ^ n ≤ pf.length + 1)

/-- `truthTableBlock` decides `ttAccepts z` in at most `truthTableCost * (|z| + 1)^4 - 2` steps. -/
theorem truthTableBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed truthTableBlock p base exits) (z : Word) :
    ∃ (tf : Nat) (RF : List Symbol),
      tf + 2 ≤ truthTableCost * (z.length + 1) ^ 4 ∧
      Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf
        (exits (if ttAccepts z then 1 else 0), [], none, RF) := by
  unfold truthTableBlock at h
  obtain ⟨iSetup, iR0, iA1, iAfter⟩ := seq3_parts h (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
  have iLoop := iAfter.seq_left (Or.inl Nat.zero_lt_two)
  have iTest := iAfter.seq_right
  set S := z.length + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS_cu : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  have hS_lin : S ≤ S ^ 4 := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  have h1_4 : 1 ≤ S ^ 4 := Nat.one_le_pow 4 S hS1
  have hS_scale : S ^ 4 ≤ 10 ^ 4 * (z.length + 1) ^ 4 := by
    have hp := Nat.pow_le_pow_left (show S ≤ 10 * (z.length + 1) by dsimp only [S]; omega) 4
    rwa [Nat.mul_pow] at hp
  have hS_scale_cost : ∀ t, t + 2 ≤ 30000 * S ^ 4 → t + 2 ≤ truthTableCost * (z.length + 1) ^ 4 :=
    fun _ h1 => Nat.le_trans h1 (by dsimp only [truthTableCost]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 30000 hS_scale)
  have hs := ttSetupBlock_exec iSetup z 0
  rcases hup : unpackPairProof z with _ | ⟨x, pf⟩
  · simp only [hup] at hs
    obtain ⟨t_s, RF, ht_s, e_s⟩ := hs
    rw [exits3_zero, entry_of_pos (passJump_len_pos 0)] at e_s
    have ht_s_b : t_s ≤ 4000 * S ^ 3 := ht_s
    have hcost := hS_scale_cost (t_s + 1) (by have := Nat.mul_le_mul_left 4000 hS_cu; omega)
    have htt : ttAccepts z = false := by simp only [ttAccepts, hup]
    rw [htt]
    exact ⟨t_s + 1, RF, hcost, execComp e_s (passJump_exec iR0 _)⟩
  · simp only [hup] at hs
    rcases hp : parseUnary x with _ | ⟨n, body⟩
    · simp only [hp] at hs
      obtain ⟨t_s, RF, ht_s, e_s⟩ := hs
      rw [exits3_one, entry_of_pos (passJump_len_pos 1)] at e_s
      have ht_s_b : t_s ≤ 4000 * S ^ 3 := ht_s
      have hcost := hS_scale_cost (t_s + 1) (by have := Nat.mul_le_mul_left 4000 hS_cu; omega)
      have hdec := decodeFormula_eq_none_of_parseUnary_none hp
      have htt : ttAccepts z = true := by simp only [ttAccepts, hup, hdec]
      rw [htt]
      exact ⟨t_s + 1, RF, hcost, execComp e_s (passJump_exec iA1 _)⟩
    · simp only [hp] at hs
      obtain ⟨hz_eq, hx_eq, t_s, M_s, ht_s, e_s⟩ := hs
      rw [exits3_two, entry_seq, entry_of_pos (by simp [Block.loop_len, ttLoopBody_len_pos])] at e_s
      set pre8 : List Word := [z, List.replicate x.length true, x ++ pf, x, x,
        List.replicate n true, List.replicate x.length true, pf]
      obtain ⟨b_out, pf_out, a_out, M_l, t_l, ht_l, e_l, hsound_l, hcomp_l⟩ :=
        ttLoop_exec iLoop z x pf body (List.replicate n true) (List.replicate pf.length true) n
          hz_eq hx_eq (by simp) (by simp) pf.length
          (countP_id_replicate_true pf.length) M_s
      rw [exits1_app, entry_of_pos (acrossFields2_irred_len_pos 8 testFlagTrueBlock)] at e_l
      obtain ⟨t_t, R_t, ht_t, ⟨rfl⟩, e_t⟩ := acrossFields2_irred_exec pre8 iTest
        (L := []) (R := encodeFields [[b_out], x, pf_out, a_out] ++ blanks M_l)
        (P := fun R_t => R_t = encodeFields [[b_out], x, pf_out, a_out] ++ blanks M_l)
        (Bnd := 3) (ei := if b_out then 1 else 0)
        (fun hiT => by
          refine ⟨3, _, le_rfl, rfl, ?_⟩
          simpa only [encodeFields, List.map_cons, List.map_nil, List.cons_append, List.nil_append] using
            testFlagTrueBlock_exec hiT b_out (leftStack pre8 [])
              (none :: (encodeFields [x, pf_out, a_out] ++ blanks M_l)))
      have he_tin : encodeFields pre8 ++ (encodeFields [[b_out], x, pf_out, a_out] ++ blanks M_l) =
          encodeFields (pre8 ++ [[b_out], x, pf_out, a_out]) ++ blanks M_l := ef_app _ _ _
      rw [he_tin] at e_t
      have hpf_z : pf.length ≤ z.length := by rw [hz_eq, pairProof_length]; omega
      have hx_z : x.length ≤ z.length := by rw [hz_eq, pairProof_length]; omega
      have hn_x : n ≤ x.length := by rw [hx_eq, List.length_append, List.length_replicate]; omega
      have ht_l_b : t_l ≤ 15000 * S ^ 4 := by
        have hpf_S : pf.length + 1 ≤ S := by dsimp only [S]; omega
        calc t_l ≤ (pf.length + 1) * (15000 * S ^ 3) := ht_l
          _ ≤ S * (15000 * S ^ 3) := Nat.mul_le_mul_right _ hpf_S
          _ = 15000 * (S * S ^ 3) := by rw [Nat.mul_left_comm]
          _ = 15000 * S ^ 4 := by rw [← Nat.pow_succ']
      have ht_t_b : t_t ≤ 25 * S := by
        dsimp only [pre8] at ht_t
        simp only [fieldsCost, List.length_append, List.length_replicate,
          List.length_nil, List.length_singleton, max_self] at ht_t
        dsimp only [S] at *; omega
      have hcost := hS_scale_cost (t_s + (t_l + t_t)) (by
        have ht_s_b : t_s ≤ 4000 * S ^ 3 := ht_s
        have := Nat.mul_le_mul_left 4000 hS_cu; omega)
      have hb_eq : b_out = ttAccepts z := by
        cases hb : b_out
        · cases htt : ttAccepts z
          · rfl
          · exfalso
            simp only [ttAccepts, hup] at htt
            rcases hdec : decodeFormula x with _ | ⟨ar, f⟩
            · have := hcomp_l; simp only [hdec] at this; rw [hb] at this; cases this
            · simp only [hdec, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at htt
              have har : ar = n := by
                have hs_d := decodeFormula_sound hdec
                have hpu := congrArg parseUnary hs_d
                have hf_u : parseUnary (encodeFormula f) = some (ar, encodeBody f) := by simp [encodeFormula]
                rw [hp, hf_u] at hpu
                exact (Prod.mk.inj (Option.some.inj hpu)).1.symm
              subst har
              have hall : ∀ v ≤ PNP.BinaryCounter.value (List.replicate ar true),
                  f.eval (fun i => v.testBit i.val) = false := by
                intro v _
                cases hv : f.eval (fun i => v.testBit i.val)
                · rfl
                · exfalso
                  have hsat_t := (FiniteSearch.sat_iff_satisfiable f).mpr ⟨_, hv⟩
                  rw [htt.1] at hsat_t; cases hsat_t
              have hval_le : PNP.BinaryCounter.value (List.replicate ar true) ≤ pf.length := by
                have hones := value_all_ones_eq ar; omega
              have hcomp' := hcomp_l
              simp only [hdec] at hcomp'
              have hbt := hcomp' hall hval_le
              rw [hb] at hbt; cases hbt
        · symm
          simp only [ttAccepts, hup]
          rcases hdec : decodeFormula x with _ | ⟨ar, f⟩
          · rfl
          · have hsr := hsound_l hb
            simp only [hdec] at hsr
            obtain ⟨har, hval_le, hall⟩ := hsr
            subst har
            have hones := value_all_ones_eq ar
            have hsatf : FiniteSearch.sat f = false := Bool.eq_false_iff.mpr fun hs_f => by
              obtain ⟨assign, hassign⟩ := (FiniteSearch.sat_iff_satisfiable f).mp hs_f
              let w_a := List.ofFn assign
              have hwa_len : w_a.length = ar := by simp [w_a]
              have hval_lt : PNP.BinaryCounter.value w_a < 2 ^ ar := by
                rw [← hwa_len]; exact value_lt_two_pow w_a
              have hfn : (fun i : Fin ar => (PNP.BinaryCounter.value w_a).testBit i.val) = assign := by
                funext i
                rw [value_testBit_eq_getElem w_a i.val (by omega)]
                simp [w_a]
              have hev_true := hall (PNP.BinaryCounter.value w_a) (by omega)
              rw [hfn, hassign] at hev_true
              cases hev_true
            simp [hsatf]; omega
      rw [← hb_eq]
      exact ⟨t_s + (t_l + t_t), _, hcost, execComp e_s (execComp e_l e_t)⟩

attribute [irreducible] truthTableBlock

/-- Explicit, `Classical.choice`-free baseline `CookReckhowVerifier` for `coSatWord`
that verifies `coSatWord x` via an exhaustive `2^n`-assignment truth-table check guided
by a unary proof budget `|π| ≥ 2^n`. -/
def truthTableVerifier : CookReckhowVerifier :=
  let prog := runBoolBlock truthTableBlock
  let c := truthTableCost
  let k := 4
  have heval : ∀ z : Word, evaluate prog z (c * (z.length + 1) ^ k) = some (ttAccepts z) := by
    intro z
    have h1 : 2 ≤ c * (z.length + 1) ^ k := by
      have hp := Nat.one_le_pow k (z.length + 1) (by omega)
      dsimp only [c, truthTableCost]; omega
    have hrun := runBoolBlock_eval truthTableBlock_len_pos (x := z)
      (fuel := c * (z.length + 1) ^ k - 2) (ans := ttAccepts z)
      (fun hi => by
        obtain ⟨tf, RF, htf, hex⟩ := truthTableBlock_exec hi z
        exact ⟨tf, ([], none, RF), by dsimp only [c, k] at h1 htf ⊢; omega, hex⟩)
    exact evaluate_mono_fuel (by omega) hrun
  { prog := prog
    c := c
    k := k
    total := fun z => ⟨ttAccepts z, heval z⟩
    sound := fun x pf hacc => by
      rw [heval (pairProof x pf)] at hacc
      have htt : ttAccepts (pairProof x pf) = true := Option.some.inj hacc
      simp only [ttAccepts, unpackPairProof_pairProof] at htt
      rcases hdec : decodeFormula x with _ | ⟨n, f⟩
      · simp [coSatWord, satWord, hdec]
      · simp only [hdec, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at htt
        simp [coSatWord, satWord, hdec, htt.1]
    complete := fun x hx => by
      rcases hdec : decodeFormula x with _ | ⟨n, f⟩
      · refine ⟨[], ?_⟩
        rw [heval (pairProof x [])]
        simp [ttAccepts, hdec]
      · have hsatf : FiniteSearch.sat f = false := by simpa [coSatWord, satWord, hdec] using hx
        refine ⟨List.replicate (2 ^ n) true, ?_⟩
        rw [heval (pairProof x (List.replicate (2 ^ n) true))]
        simp [ttAccepts, hdec, hsatf] }

/-- Classical non-constructive proof of `CoNP_Q4_Model` using `Classical.em` and `truthTableVerifier`. -/
theorem classical_coNP_Q4_model_nonconstructive : CoNP_Q4_Model := by
  by_cases h : ∃ V : CookReckhowVerifier, PolyBoundedProofs V
  · obtain ⟨V, hV⟩ := h
    exact ⟨V, fun _ => hV⟩
  · exact ⟨truthTableVerifier, fun hex => False.elim (h hex)⟩

/-! ## Section 5: Uncertified Nondeterministic Combiner Spoofing Barrier

Contrast with `SATCandidateCombiner` and `SelfReduciblePSPACE`:
* In `SATCandidateCombiner` (`NP` / search for `SAT`), a combiner can accept a
  candidate solver's witness `a` on formula `f` and check `f.eval a = true` in
  polynomial time per input, guaranteeing soundness even when unsound or
  adversarial candidates inhabit the candidate list `ws`.
* In `coNP` (`coSatWord` / `unSatWord` proof verifiers), there is no polynomial-time
  oracle check on `(x, π)` independent of the candidate verifier `V` to confirm that
  no satisfying assignment exists. Consequently, even a **single** unsound candidate
  verifier `V_bad` in a finite list `Vs` that accepts some satisfiable formula
  `encodeFormula f` on some witness `π` permanently breaks soundness of any
  disjunctive / Levin-style uncertified combiner on `(x, i, π)`.
-/

/-- An uncertified clocked polynomial-time `BinaryMachine` candidate verifier: total on
all inputs, without an attached soundness or completeness certificate. -/
structure UncertifiedCandidateVerifier where
  prog : Program
  c : Nat
  k : Nat
  total : ∀ z : Word, ∃ b : Bool,
    evaluate prog z (c * (z.length + 1) ^ k) = some b

/-- Boolean acceptance relation of an uncertified candidate verifier `V` on `(x, pf)`. -/
def UncertifiedCandidateVerifier.accepts (V : UncertifiedCandidateVerifier)
    (x pf : Word) : Bool :=
  (evaluate V.prog (pairProof x pf) (V.c * ((pairProof x pf).length + 1) ^ V.k) == some true)

/-- `V.accepts x pf = true` iff `V.prog` evaluates `pairProof x pf` to `some true` within its polynomial clock bound. -/
@[simp] theorem UncertifiedCandidateVerifier.accepts_eq_true_iff
    (V : UncertifiedCandidateVerifier) (x pf : Word) :
    V.accepts x pf = true ↔
      evaluate V.prog (pairProof x pf) (V.c * ((pairProof x pf).length + 1) ^ V.k) = some true := by
  simp [UncertifiedCandidateVerifier.accepts]

/-- Soundness predicate for an uncertified candidate verifier with respect to `coSatWord`. -/
def UncertifiedCandidateVerifier.IsSound (V : UncertifiedCandidateVerifier) : Prop :=
  ∀ x pf : Word, V.accepts x pf = true → coSatWord x = true

/-- Completeness predicate for an uncertified candidate verifier with respect to `coSatWord`. -/
def UncertifiedCandidateVerifier.IsComplete (V : UncertifiedCandidateVerifier) : Prop :=
  ∀ x : Word, coSatWord x = true → ∃ pf : Word, V.accepts x pf = true

/-- Forget the soundness and completeness certificates of a `CookReckhowVerifier`. -/
def CookReckhowVerifier.toUncertified (V : CookReckhowVerifier) : UncertifiedCandidateVerifier :=
  ⟨V.prog, V.c, V.k, V.total⟩

/-- Forgetting soundness and completeness via `toUncertified` preserves acceptance behavior identically. -/
@[simp] theorem CookReckhowVerifier.toUncertified_accepts (V : CookReckhowVerifier) (x pf : Word) :
    V.toUncertified.accepts x pf = V.accepts x pf := rfl

/-- Every `CookReckhowVerifier` satisfies `IsSound` when viewed as an `UncertifiedCandidateVerifier`. -/
theorem CookReckhowVerifier.toUncertified_isSound (V : CookReckhowVerifier) :
    V.toUncertified.IsSound :=
  fun _ _ hacc => V.accepts_sound hacc

/-- Every `CookReckhowVerifier` satisfies `IsComplete` when viewed as an `UncertifiedCandidateVerifier`. -/
theorem CookReckhowVerifier.toUncertified_isComplete (V : CookReckhowVerifier) :
    V.toUncertified.IsComplete :=
  fun _ hx => V.accepts_complete hx

/-- Soundness predicate for any proof relation `A : Word → Word → Bool` on `coSatWord`. -/
def CombinerIsSound (A : Word → Word → Bool) : Prop :=
  ∀ x pf : Word, A x pf = true → coSatWord x = true

/-- Indexed disjunctive combiner over uncertified candidates `Vs`: accepts `(x, i, pf)`
whenever `Vs[i]? = some V` and `V.accepts x pf = true`. -/
def disjunctiveCombinerAccepts (Vs : List UncertifiedCandidateVerifier)
    (x : Word) (i : Nat) (pf : Word) : Bool :=
  match Vs[i]? with
  | none => false
  | some V => V.accepts x pf

/-- Paired-witness disjunctive combiner over uncertified candidates `Vs`: decodes `pf_pair`
as `unary i ++ pf` and delegates to `Vs[i]?`. -/
def disjunctiveCombinerAcceptsPair (Vs : List UncertifiedCandidateVerifier)
    (x pf_pair : Word) : Bool :=
  match parseUnary pf_pair with
  | none => false
  | some (i, pf) => disjunctiveCombinerAccepts Vs x i pf

/-- `disjunctiveCombinerAcceptsPair` on a unary-tagged proof `unary i ++ pf` delegates directly to `disjunctiveCombinerAccepts Vs x i pf`. -/
@[simp] theorem disjunctiveCombinerAcceptsPair_unary_append
    (Vs : List UncertifiedCandidateVerifier) (x : Word) (i : Nat) (pf : Word) :
    disjunctiveCombinerAcceptsPair Vs x (unary i ++ pf) =
      disjunctiveCombinerAccepts Vs x i pf := by
  have hp : parseUnary (unary i ++ pf) = some (i, pf) := by
    simpa [unary] using parseUnary_append i pf
  simp [disjunctiveCombinerAcceptsPair, hp]

/-- Abstract black-box disjunctive / Levin-style combiner interface: whenever some
candidate `Vs[i]` accepts `(x, pf)`, the combined verifier accepts `x` on some witness `w`. -/
def BlackBoxDisjunctiveCombiner
    (Comb : List UncertifiedCandidateVerifier → Word → Word → Bool) : Prop :=
  ∀ (Vs : List UncertifiedCandidateVerifier) (x : Word) (i : Nat) (pf : Word)
    (hi : i < Vs.length), Vs[i].accepts x pf = true → ∃ w : Word, Comb Vs x w = true

/-- `disjunctiveCombinerAcceptsPair` satisfies the `BlackBoxDisjunctiveCombiner` specification, using `unary i ++ pf` as the combined witness. -/
theorem disjunctiveCombinerAcceptsPair_is_blackBox :
    BlackBoxDisjunctiveCombiner disjunctiveCombinerAcceptsPair := by
  intro Vs x i pf hi hacc
  exact ⟨unary i ++ pf, by simp [disjunctiveCombinerAccepts, List.getElem?_eq_getElem hi, hacc]⟩

/-- Explicit clocked malicious verifier (`runBoolBlock (passJump 1)`, 3 steps) that
blindly accepts every input word and proof. -/
def alwaysTrueVerifier : UncertifiedCandidateVerifier :=
  let prog := runBoolBlock (passJump 1)
  have heval : ∀ z : Word, evaluate prog z 3 = some true := fun z => by
    have hrun := runBoolBlock_eval (passJump_len_pos 1) (x := z) (fuel := 1) (ans := true)
      (fun hi => ⟨1, ([], none, encodeFields [z] ++ blanks 0), le_rfl, passJump_exec hi _⟩)
    exact evaluate_mono_fuel (by omega) hrun
  { prog := prog
    c := 3
    k := 0
    total := fun z => ⟨true, by simpa using heval z⟩ }

/-- `alwaysTrueVerifier` accepts every `(x, pf)` pair. -/
@[simp] theorem alwaysTrueVerifier_accepts (x pf : Word) :
    alwaysTrueVerifier.accepts x pf = true := by
  have hrun := runBoolBlock_eval (passJump_len_pos 1) (x := pairProof x pf) (fuel := 1) (ans := true)
    (fun hi => ⟨1, ([], none, encodeFields [pairProof x pf] ++ blanks 0), le_rfl, passJump_exec hi _⟩)
  have hev : evaluate (runBoolBlock (passJump 1)) (pairProof x pf) 3 = some true :=
    evaluate_mono_fuel (by omega) hrun
  simp [UncertifiedCandidateVerifier.accepts, alwaysTrueVerifier, hev]

/-- The 0-variable tautology `¬⊥` is satisfiable, so `coSatWord` evaluates to `false` on its encoding. -/
theorem tautology_coSatWord_false :
    coSatWord (encodeFormula (Formula.neg Formula.falsum : Formula 0)) = false := by
  have hsat : FiniteSearch.Satisfiable (Formula.neg Formula.falsum : Formula 0) :=
    ⟨fun i => i.elim0, by simp only [Formula.eval, Bool.not_false]⟩
  have hsw := (SATCertificate.satWord_encodeFormula_iff
    (Formula.neg Formula.falsum : Formula 0)).mpr hsat
  simp only [coSatWord, hsw, Bool.not_true]

/-- `alwaysTrueVerifier` is unsound because it accepts the satisfiable tautology `¬⊥`. -/
theorem alwaysTrueVerifier_not_isSound : ¬alwaysTrueVerifier.IsSound := by
  intro hs
  have h := hs (encodeFormula (Formula.neg Formula.falsum : Formula 0)) []
    (alwaysTrueVerifier_accepts _ _)
  rw [tautology_coSatWord_false] at h
  cases h

/-- Unconditional spoofing barrier for uncertified combiners: if a candidate list `Vs` contains
even one verifier `Vs[i]` accepting some satisfiable formula `encodeFormula f` on some witness
`pf`, then both the indexed disjunctive combiner and its paired-witness version fail soundness. -/
theorem uncertified_disjunctive_combiner_unsound
    {Vs : List UncertifiedCandidateVerifier} {i : Nat} (hi : i < Vs.length)
    {n : Nat} (f : Formula n) (assign : Fin n → Bool) (hsat : f.eval assign = true)
    (pf : Word) (hacc : (Vs[i]).accepts (encodeFormula f) pf = true) :
    disjunctiveCombinerAccepts Vs (encodeFormula f) i pf = true ∧
    coSatWord (encodeFormula f) = false ∧
    ¬CombinerIsSound (disjunctiveCombinerAcceptsPair Vs) := by
  have hcomb : disjunctiveCombinerAccepts Vs (encodeFormula f) i pf = true := by
    simp only [disjunctiveCombinerAccepts, List.getElem?_eq_getElem hi, Option.bind_some, hacc]
  have hsw : satWord (encodeFormula f) = true :=
    (SATCertificate.satWord_encodeFormula_iff f).mpr ⟨assign, hsat⟩
  have hco : coSatWord (encodeFormula f) = false := by simp only [coSatWord, hsw, Bool.not_true]
  refine ⟨hcomb, hco, fun hsound => ?_⟩
  have hpair : disjunctiveCombinerAcceptsPair Vs (encodeFormula f) (unary i ++ pf) = true := by
    simpa only [disjunctiveCombinerAcceptsPair, parseUnary_append] using hcomb
  have htrue := hsound (encodeFormula f) (unary i ++ pf) hpair
  rw [hco] at htrue
  cases htrue

/-- Black-box spoofing barrier: ANY uncertified disjunctive / Levin-style combiner `Comb`
is rendered unsound by a single unsound witness on a satisfiable formula `encodeFormula f`. -/
theorem unsound_candidate_spoofs_blackbox_combiner
    (Comb : List UncertifiedCandidateVerifier → Word → Word → Bool)
    (hcomb : BlackBoxDisjunctiveCombiner Comb)
    {Vs : List UncertifiedCandidateVerifier} {i : Nat} (hi : i < Vs.length)
    {n : Nat} (f : Formula n) (assign : Fin n → Bool) (hsat : f.eval assign = true)
    (pf : Word) (hacc : (Vs[i]).accepts (encodeFormula f) pf = true) :
    ¬CombinerIsSound (Comb Vs) := by
  intro hsound
  obtain ⟨w, hw⟩ := hcomb Vs (encodeFormula f) i pf hi hacc
  have hco : coSatWord (encodeFormula f) = false := by
    have hsw := (SATCertificate.satWord_encodeFormula_iff f).mpr ⟨assign, hsat⟩
    simp only [coSatWord, hsw, Bool.not_true]
  have htrue := hsound (encodeFormula f) w hw
  rw [hco] at htrue
  cases htrue

/-- Exact soundness characterization: the paired disjunctive combiner over `Vs` is sound
iff EVERY candidate verifier in `Vs` is individually sound (no runtime output verification
can rescue an unsound member, in contrast to `SATCandidateCombiner`). -/
theorem disjunctive_combiner_sound_iff_all_sound (Vs : List UncertifiedCandidateVerifier) :
    CombinerIsSound (disjunctiveCombinerAcceptsPair Vs) ↔ ∀ V ∈ Vs, V.IsSound := by
  constructor
  · intro hsound V hmem x pf hacc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hpair : disjunctiveCombinerAcceptsPair Vs x (unary i ++ pf) = true := by
      simp only [disjunctiveCombinerAcceptsPair, disjunctiveCombinerAccepts,
        parseUnary_append, List.getElem?_eq_getElem hi, hacc]
    exact hsound x (unary i ++ pf) hpair
  · intro hall x pf_pair hacc
    rcases hp : parseUnary pf_pair with _ | ⟨i, pf⟩
    · simp only [disjunctiveCombinerAcceptsPair, hp, Bool.false_eq_true] at hacc
    · simp only [disjunctiveCombinerAcceptsPair, disjunctiveCombinerAccepts, hp] at hacc
      rcases hget : Vs[i]? with _ | V
      · simp only [hget, Bool.false_eq_true] at hacc
      · simp only [hget] at hacc
        exact hall V (List.mem_of_getElem? hget) x pf hacc

/-- Every finite candidate list containing an unsound (malicious or buggy) verifier `Vbad`
spoofs any black-box disjunctive / Levin-style combiner `Comb`. -/
theorem every_finite_list_with_malicious_verifier_is_unsound
    (Comb : List UncertifiedCandidateVerifier → Word → Word → Bool)
    (hcomb : BlackBoxDisjunctiveCombiner Comb)
    (Vs : List UncertifiedCandidateVerifier) (Vbad : UncertifiedCandidateVerifier)
    (hmem : Vbad ∈ Vs) (huns : ¬Vbad.IsSound) :
    ¬CombinerIsSound (Comb Vs) := by
  intro hsound
  apply huns
  intro x pf hacc
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨w, hw⟩ := hcomb Vs x i pf hi hacc
  exact hsound x w hw

/-- Prepending `alwaysTrueVerifier` to any candidate list `Vs` makes `disjunctiveCombinerAcceptsPair` unsound. -/
theorem cons_alwaysTrueVerifier_unsound (Vs : List UncertifiedCandidateVerifier) :
    ¬CombinerIsSound (disjunctiveCombinerAcceptsPair (alwaysTrueVerifier :: Vs)) :=
  every_finite_list_with_malicious_verifier_is_unsound
    disjunctiveCombinerAcceptsPair disjunctiveCombinerAcceptsPair_is_blackBox
    (alwaysTrueVerifier :: Vs) alwaysTrueVerifier List.mem_cons_self alwaysTrueVerifier_not_isSound

/-! ## Section 6: `Peano`-Certified Universal Proof Enumerator vs. Consistency-Switched Verifier

1. **Certified Universal Proof Enumerator (`certifiedUniversalAccepts`):**
   By gating candidate verifier indices `e = index (encode V.prog) V.c V.k` with an
   explicit Peano proof `d` of soundness (`checkProofPeanoAST d ⌜Sound(e)⌝`),
   `certifiedUniversalAccepts` is unconditionally sound in the standard model `Nat`
   and simulates every `Peano`-provably sound proof verifier with purely additive
   proof-length overhead `|π'| = |π| + d + e + 2`.

2. **Consistency-Switched Verifier (`switchedUnsatProof`):**
   Accepting `(x, π)` iff either `(!satWord x ∧ π = [])` or
   `checkProofPeanoAST π.length ⌜⊥⌝ = 1` yields a relation that under
   `[Entailment.Consistent Peano]` is 100% sound and complete for `coSatWord` in `Nat`,
   yet whose internalized `Peano` soundness statement (`switchedSoundnessSentence`)
   cannot be proved in `Peano` by Gödel's Second Incompleteness Theorem (`PNP.Incompleteness`).
-/

section D1d

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open PNP.ReifiedPartrec
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- First-order arithmetic graph of `z = pairProof x pf` (`unary |x| ++ x ++ pf`) over
HFS binary-word codes. -/
def pairProofDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “z x pf. !PNP.WordNormalization.wordDef.val z ∧
    !PNP.WordNormalization.wordDef.val x ∧
    !PNP.WordNormalization.wordDef.val pf ∧
    ∃ lz lx lpf,
      !PNP.WordNormalization.lengthDef.val lz z ∧
      !PNP.WordNormalization.lengthDef.val lx x ∧
      !PNP.WordNormalization.lengthDef.val lpf pf ∧
      lz = lx + 1 + lx + lpf ∧
      (∀ j < lx, !znthDef 1 z j) ∧
      !znthDef 0 z lx ∧
      (∀ j < lx, ∃ b < 2, !znthDef b x j ∧ !znthDef b z (lx + 1 + j)) ∧
      (∀ j < lpf, ∃ b < 2, !znthDef b pf j ∧ !znthDef b z (lx + 1 + lx + j))”

private lemma word_encodeWordNat (xs : Word) :
    PNP.WordNormalization.Word (V := Nat) (PNP.HFSWordTable.encodeWordNat xs) := by
  refine ⟨?_, ?_⟩
  · rw [PNP.HFSWordTable.encodeWordNat_eq]
    exact PNP.ArithmeticCoding.encodeWord_sequence xs
  · intro i hi
    rw [PNP.HFSWordTable.encodeWordNat_eq, PNP.ArithmeticCoding.encodeWord_length] at hi
    have hi' : i < xs.length := by simpa using hi
    rw [PNP.HFSWordTable.znth_encodeWordNat xs hi']
    cases xs[i] <;> decide

private lemma pa_wordDef_encodeWordNat (xs : Word) :
    Peano ⊢ PNP.WordNormalization.wordDef.val/[(↑(PNP.HFSWordTable.encodeWordNat xs) : ClosedTerm ℒₒᵣ)] := by
  apply sigma_one_completeness (by simp)
  simpa [models_iff, Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
    Matrix.constant_eq_singleton, numeral_eq_natCast, PNP.WordNormalization.wordDef_eval] using
    word_encodeWordNat xs

private lemma length_encodeWordNat (xs : Word) :
    (lh (PNP.HFSWordTable.encodeWordNat xs : Nat) : Nat) = xs.length := by
  rw [PNP.HFSWordTable.encodeWordNat_eq, PNP.ArithmeticCoding.encodeWord_length]
  simp

private lemma znth_encodeWordNat_eq_bit (xs : Word) {i : Nat} (hi : i < xs.length) :
    (znth (PNP.HFSWordTable.encodeWordNat xs : Nat) i : Nat) =
      if xs[i] then 1 else 0 :=
  PNP.HFSWordTable.znth_encodeWordNat xs hi

private lemma bool_eq_of_ite_one_zero {a b : Bool}
    (h : (if a then 1 else 0) = (if b then 1 else 0)) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h

private lemma pairProof_getElem_x (pq x pf : Word) (hpq : pq = pairProof x pf)
    {j : Nat} (hj : j < x.length) :
    pq[x.length + 1 + j]'(by rw [hpq, pairProof_length]; omega) = x[j] := by
  subst hpq
  simp only [pairProof, List.append_assoc]
  rw [List.getElem_append_right (by simp [unary_length]),
    List.getElem_append_left (by simp [unary_length]; omega)]
  congr 1; simp [unary_length]

private lemma pairProof_getElem_pf (pq x pf : Word) (hpq : pq = pairProof x pf)
    {j : Nat} (hj : j < pf.length) :
    pq[x.length + 1 + x.length + j]'(by rw [hpq, pairProof_length]; omega) = pf[j] := by
  subst hpq
  simp only [pairProof, List.append_assoc]
  rw [List.getElem_append_right (by simp [unary_length]; omega),
    List.getElem_append_right (by simp [unary_length]; omega)]
  congr 1; simp [unary_length]; omega

/-- In the standard model `Nat`, `pairProofDef` defines the graph `z = pairProof x pf` on HFS-encoded words. -/
@[simp] theorem pairProofDef_eval_nat (z x pf : Word) :
    pairProofDef.val.Evalb (M := Nat)
      ![PNP.HFSWordTable.encodeWordNat z, PNP.HFSWordTable.encodeWordNat x,
        PNP.HFSWordTable.encodeWordNat pf] ↔ z = pairProof x pf := by
  simp only [pairProofDef]
  simp [word_encodeWordNat, length_encodeWordNat]
  constructor
  · rintro ⟨hlz, h1, h0, hx_bits, hpf_bits⟩
    have hlen : z.length = (pairProof x pf).length := by
      rw [pairProof_length]; omega
    refine List.ext_getElem hlen fun i hi hi' => ?_
    have hz_i := znth_encodeWordNat_eq_bit z hi
    let pq := pairProof x pf
    change z[i] = pq[i]'hi'
    by_cases hi1 : i < x.length
    · have hp : pq[i]'hi' = true := by
        simp [pq, pairProof, unary, List.getElem_append, hi1]
      have hzi : (znth (PNP.HFSWordTable.encodeWordNat z : Nat) i : Nat) = 1 :=
        (h1 i hi1).symm
      rw [hz_i] at hzi
      cases hzb : z[i]
      · simp [hzb] at hzi
      · exact hp.symm
    · by_cases hi2 : i = x.length
      · subst hi2
        have hp : pq[x.length]'hi' = false := by
          simp [pq, pairProof, unary, List.getElem_append]
        have hz0 : (znth (PNP.HFSWordTable.encodeWordNat z : Nat) x.length : Nat) = 0 := h0.symm
        rw [hz_i] at hz0
        cases hzb : z[x.length]
        · exact hp.symm
        · simp [hzb] at hz0
      · by_cases hi3 : i < x.length + 1 + x.length
        · set j := i - (x.length + 1)
          have hj : j < x.length := by omega
          have hi_eq : x.length + 1 + j = i := by omega
          obtain ⟨_, hxb⟩ := hx_bits j hj
          rw [hi_eq] at hxb
          rw [hz_i, znth_encodeWordNat_eq_bit x hj] at hxb
          have hp : pq[i]'hi' = x[j]'hj := by
            simpa only [hi_eq] using pairProof_getElem_x pq x pf rfl hj
          rw [hp]
          exact bool_eq_of_ite_one_zero hxb
        · set j := i - (x.length + 1 + x.length)
          have hj : j < pf.length := by omega
          have hi_eq : x.length + 1 + x.length + j = i := by omega
          obtain ⟨_, hpfb⟩ := hpf_bits j hj
          rw [hi_eq] at hpfb
          rw [hz_i, znth_encodeWordNat_eq_bit pf hj] at hpfb
          have hp : pq[i]'hi' = pf[j]'hj := by
            simpa only [hi_eq] using pairProof_getElem_pf pq x pf rfl hj
          rw [hp]
          exact bool_eq_of_ite_one_zero hpfb
  · rintro rfl
    set pq := pairProof x pf
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [pairProof_length]; omega
    · intro j hj
      have hj_len : j < pq.length := by rw [pairProof_length]; omega
      have hp : pq[j]'hj_len = true := by
        simp [pq, pairProof, unary, List.getElem_append, hj]
      have hz := znth_encodeWordNat_eq_bit pq hj_len
      change 1 = (znth (PNP.HFSWordTable.encodeWordNat pq : Nat) j : Nat)
      rw [hz, hp]; rfl
    · have hl_len : x.length < pq.length := by rw [pairProof_length]; omega
      have hp : pq[x.length]'hl_len = false := by
        simp [pq, pairProof, unary, List.getElem_append]
      have hz := znth_encodeWordNat_eq_bit pq hl_len
      change 0 = (znth (PNP.HFSWordTable.encodeWordNat pq : Nat) x.length : Nat)
      rw [hz, hp]; rfl
    · intro j hj
      have hj_len : x.length + 1 + j < pq.length := by rw [pairProof_length]; omega
      have hp : pq[x.length + 1 + j]'hj_len = x[j]'hj :=
        pairProof_getElem_x pq x pf rfl hj
      have hzx := znth_encodeWordNat_eq_bit pq hj_len
      rw [hp] at hzx
      have hxx := znth_encodeWordNat_eq_bit x hj
      refine ⟨?_, by change (znth (PNP.HFSWordTable.encodeWordNat pq : Nat) (x.length + 1 + j) : Nat) =
          (znth (PNP.HFSWordTable.encodeWordNat x : Nat) j : Nat); rw [hzx, hxx]⟩
      change (znth (PNP.HFSWordTable.encodeWordNat pq : Nat) (x.length + 1 + j) : Nat) < 2
      rw [hzx]; cases x[j] <;> decide
    · intro j hj
      have hj_len : x.length + 1 + x.length + j < pq.length := by
        rw [pairProof_length]; omega
      have hp : pq[x.length + 1 + x.length + j]'hj_len = pf[j]'hj :=
        pairProof_getElem_pf pq x pf rfl hj
      have hzp := znth_encodeWordNat_eq_bit pq hj_len
      rw [hp] at hzp
      have hpp := znth_encodeWordNat_eq_bit pf hj
      refine ⟨?_, by change (znth (PNP.HFSWordTable.encodeWordNat pq : Nat) (x.length + 1 + x.length + j) : Nat) =
          (znth (PNP.HFSWordTable.encodeWordNat pf : Nat) j : Nat); rw [hzp, hpp]⟩
      change (znth (PNP.HFSWordTable.encodeWordNat pq : Nat) (x.length + 1 + x.length + j) : Nat) < 2
      rw [hzp]; cases pf[j] <;> decide

/-- Arithmetic soundness sentence for any `ArithmeticSemisentence 2` verifier predicate `vPred`:
`∀ x pf, vPred(x, pf) → ¬satWordDef(x)`. -/
def soundnessSentence (vPred : ArithmeticSemisentence 2) : ArithmeticSentence :=
  “∀ x pf, !vPred x pf → ¬!SATCertificate.satWordDef x”

private lemma models_soundnessSentence_iff (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano]
    (vPred : ArithmeticSemisentence 2) :
    (M↓[ℒₒᵣ] ⊧ soundnessSentence vPred) ↔
      ∀ x pf : M, vPred.Evalb (M := M) ![x, pf] →
        ¬SATCertificate.satWordDef.Evalb (M := M) ![x] := by
  simp [soundnessSentence, models_iff]

/-- `Peano` soundness certification predicate for `vPred : ArithmeticSemisentence 2`. -/
def PeanoSoundCert (vPred : ArithmeticSemisentence 2) : Prop :=
  Peano ⊢ soundnessSentence vPred

/-- Indexed candidate acceptance relation `∃ z, pairProof z x pf ∧ relation e z 1`
(machine `e` accepts `pairProof x pf` returning `true` within its supplied polynomial clock). -/
def candidateAcceptsPred : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “e x pf. ∃ z, !pairProofDef.val z x pf ∧ !PNP.ArithmeticEvaluator.relationDef.val e z 1”

/-- Concrete `ArithmeticSemisentence 2` instantiating `candidateAcceptsPred` at code `e : Nat`. -/
def candidateAcceptsAt (e : Nat) : ArithmeticSemisentence 2 :=
  “x pf. !candidateAcceptsPred.val !!(e : Nat) x pf”

/-- Parameterized `ArithmeticSemisentence 1` template asserting soundness of indexed machine `e`. -/
def universalSoundTemplate : ArithmeticSemisentence 1 :=
  “e. ∀ x pf, !candidateAcceptsPred.val e x pf → ¬!SATCertificate.satWordDef x”

/-- In the standard model `Nat`, `candidateAcceptsPred` holds on `(e, x, pf)` iff coded clocked verifier `e` halts with `some true` on `pairProof x pf`. -/
theorem candidateAcceptsPred_eval_nat (e : Nat) (x pf : Word) :
    candidateAcceptsPred.val.Evalb (M := Nat)
      ![e, PNP.HFSWordTable.encodeWordNat x, PNP.HFSWordTable.encodeWordNat pf] ↔
      PNP.CodedClockedFamily.run e (pairProof x pf) = some true := by
  simp [candidateAcceptsPred]
  constructor
  · rintro ⟨z, hz, hrel⟩
    have hword_z : PNP.WordNormalization.Word (V := Nat) z := by
      have hz' := hz
      simp [pairProofDef] at hz'
      exact hz'.1
    set w := PNP.HFSWordTable.wordUnrank (PNP.HFSWordTable.wordRankHFS (V := Nat) z)
    have hzw : z = PNP.HFSWordTable.encodeWordNat w := by
      have h1 := PNP.WordNormalization.norm_of_word hword_z
      have h2 := PNP.SATCertificate.norm_nat_eq_encodeWord z
      rw [← h1, h2, ← PNP.HFSWordTable.encodeWordNat_eq]
    rw [hzw] at hz hrel
    have hzp := (pairProofDef_eval_nat w x pf).mp hz
    rw [hzp] at hrel
    have hrel' : PNP.ArithmeticEvaluator.relation.Evalb (M := Nat)
        ![e, PNP.ArithmeticCoding.encodeWord (pairProof x pf), Encodable.encode true] := by
      rw [PNP.ArithmeticEvaluator.relation_eval]
      refine ⟨by decide, ?_⟩
      simpa [PNP.HFSWordTable.encodeWordNat_eq] using hrel
    exact (PNP.ArithmeticCorrespondence.relation_run e (pairProof x pf) true).mp hrel'
  · intro hrun
    refine ⟨PNP.HFSWordTable.encodeWordNat (pairProof x pf),
      (pairProofDef_eval_nat (pairProof x pf) x pf).mpr rfl, ?_⟩
    have hr := (PNP.ArithmeticCorrespondence.relation_run e (pairProof x pf) true).mpr hrun
    rw [PNP.ArithmeticEvaluator.relation_eval] at hr
    simpa [PNP.HFSWordTable.encodeWordNat_eq] using hr.2

/-- Specialization of `candidateAcceptsPred_eval_nat` to the 2-variable predicate `candidateAcceptsAt e` at a fixed verifier code `e`. -/
theorem candidateAcceptsAt_eval_nat (e : Nat) (x pf : Word) :
    (candidateAcceptsAt e).Evalb (M := Nat)
      ![PNP.HFSWordTable.encodeWordNat x, PNP.HFSWordTable.encodeWordNat pf] ↔
      PNP.CodedClockedFamily.run e (pairProof x pf) = some true := by
  simpa [candidateAcceptsAt, numeral_eq_natCast] using candidateAcceptsPred_eval_nat e x pf

private lemma candidateAcceptsAt_eval_model (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano]
    (e : Nat) (x pf : M) :
    (candidateAcceptsAt e).Evalb (M := M) ![x, pf] ↔
      candidateAcceptsPred.val.Evalb (M := M) ![((e : Nat) : M), x, pf] := by
  simp [candidateAcceptsAt, numeral_eq_natCast]

private lemma models_universalSoundTemplate_iff (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano]
    (e : Nat) :
    (M↓[ℒₒᵣ] ⊧ universalSoundTemplate/[(↑e : ClosedTerm ℒₒᵣ)]) ↔
      ∀ x pf : M, candidateAcceptsPred.val.Evalb (M := M) ![((e : Nat) : M), x, pf] →
        ¬SATCertificate.satWordDef.Evalb (M := M) ![x] := by
  simp [universalSoundTemplate, models_iff, Semiformula.eval_substs, Semiformula.eval_rew,
    Rew.q_subst, Matrix.constant_eq_singleton, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three,
    Function.comp_def, numeral_eq_natCast]

private theorem pa_universalTemplate_iff_soundness (e : Nat) :
    Peano ⊢ universalSoundTemplate/[(↑e : ClosedTerm ℒₒᵣ)] ↔
      PeanoSoundCert (candidateAcceptsAt e) := by
  constructor
  · intro hp
    apply complete.{0} Peano _
    intro M _ _
    have hs := Theory.Proof.sound hp (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    rw [models_universalSoundTemplate_iff] at hs
    rw [models_soundnessSentence_iff]
    intro x pf hacc
    rw [candidateAcceptsAt_eval_model] at hacc
    exact hs x pf hacc
  · intro hc
    apply complete.{0} Peano _
    intro M _ _
    have hs := Theory.Proof.sound hc (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    rw [models_soundnessSentence_iff] at hs
    rw [models_universalSoundTemplate_iff]
    intro x pf hacc
    exact hs x pf ((candidateAcceptsAt_eval_model M e x pf).mpr hacc)

/-- Certified universal proof enumerator gated by `checkProofPeanoAST` (`checkProofPeanoNat`):
parses `pf' = unary d ++ unary e ++ pf`, checks `checkProofPeanoAST d ⌜Sound(e)⌝ = 1`,
and runs indexed clocked verifier `e` on `pairProof x pf`. -/
noncomputable def certifiedUniversalAccepts (x pf' : Word) : Bool :=
  match parseUnary pf' with
  | none => false
  | some (d, rest) =>
    match parseUnary rest with
    | none => false
    | some (e, pf) =>
      (evalAST PNP.ComputablePeanoProof.checkProofPeanoAST
          (Nat.pair d (PNP.ComputablePeanoProof.substNumeralNat
            (⌜universalSoundTemplate⌝ : Nat) e)) == 1) &&
        (PNP.CodedClockedFamily.run e (pairProof x pf) == some true)

/-- On a double unary-tagged proof `unary d ++ (unary e ++ pf)`, `certifiedUniversalAccepts` checks that `d` encodes a `Peano` proof of soundness for verifier `e` and that verifier `e` accepts `pairProof x pf`. -/
@[simp] theorem certifiedUniversalAccepts_unary_append (x : Word) (d e : Nat) (pf : Word) :
    certifiedUniversalAccepts x (unary d ++ (unary e ++ pf)) =
      ((PNP.ComputablePeanoProof.checkProofPeanoNat d
          (PNP.ComputablePeanoProof.substNumeralNat (⌜universalSoundTemplate⌝ : Nat) e)) &&
        (PNP.CodedClockedFamily.run e (pairProof x pf) == some true)) := by
  have hd : parseUnary (unary d ++ (unary e ++ pf)) = some (d, unary e ++ pf) := by
    simpa [unary] using parseUnary_append d (unary e ++ pf)
  have he : parseUnary (unary e ++ pf) = some (e, pf) := by
    simpa [unary] using parseUnary_append e pf
  rw [certifiedUniversalAccepts]
  simp only [hd, he]
  rfl

/-- Unconditional standard-model soundness of `certifiedUniversalAccepts`: any `(x, pf')`
accepted by the certified universal enumerator genuinely satisfies `coSatWord x = true`. -/
theorem certified_enumerator_sound (x pf' : Word)
    (hacc : certifiedUniversalAccepts x pf' = true) : coSatWord x = true := by
  rcases h1 : parseUnary pf' with _ | ⟨d, rest⟩
  · simp [certifiedUniversalAccepts, h1] at hacc
  · rcases h2 : parseUnary rest with _ | ⟨e, pf⟩
    · simp [certifiedUniversalAccepts, h1, h2] at hacc
    · simp only [certifiedUniversalAccepts, h1, h2, Bool.and_eq_true, beq_iff_eq] at hacc
      obtain ⟨hproof_ast, hrun⟩ := hacc
      have hproof_nat : PNP.ComputablePeanoProof.checkProofPeanoNat d
          (PNP.ComputablePeanoProof.substNumeralNat (⌜universalSoundTemplate⌝ : Nat) e) = true := by
        simpa [PNP.ComputablePeanoProof.checkProofPeanoNat] using hproof_ast
      rw [PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
        PNP.ComputablePeanoProof.substNumeralNat_quote] at hproof_nat
      have hpa : Peano ⊢ universalSoundTemplate/[(↑e : ClosedTerm ℒₒᵣ)] :=
        provable_iff_provable.mp ⟨d, hproof_nat⟩
      have hcert : PeanoSoundCert (candidateAcceptsAt e) :=
        (pa_universalTemplate_iff_soundness e).mp hpa
      have hnat := Theory.Proof.sound hcert (inferInstance : (Nat)↓[ℒₒᵣ] ⊧* Peano)
      have hcand : (candidateAcceptsAt e).Evalb (M := Nat)
          ![PNP.HFSWordTable.encodeWordNat x, PNP.HFSWordTable.encodeWordNat pf] :=
        (candidateAcceptsAt_eval_nat e x pf).mpr hrun
      rw [models_soundnessSentence_iff] at hnat
      have hnsat : ¬SATCertificate.satWordDef.Evalb (M := Nat)
          ![PNP.HFSWordTable.encodeWordNat x] :=
        hnat (PNP.HFSWordTable.encodeWordNat x) (PNP.HFSWordTable.encodeWordNat pf) hcand
      have hswf : satWord x = false := by
        cases hsw : satWord x
        · rfl
        · exact False.elim (hnsat ((SATCertificate.satWordDef_encodeWordNat x).mpr hsw))
      simp only [coSatWord, hswf, Bool.not_false]

/-- Certified optimality on coded verifiers: for every `V : UncertifiedCandidateVerifier`
whose machine index `e = index (encode V.prog) V.c V.k` has a `PeanoSoundCert`,
`certifiedUniversalAccepts` simulates `V` with exact additive proof-length overhead
`|pf'| = |pf| + d + e + 2`. -/
theorem certified_enumerator_simulates_coded (V : UncertifiedCandidateVerifier)
    (hcert : PeanoSoundCert (candidateAcceptsAt
      (PNP.CodedClockedFamily.index (Encodable.encode V.prog) V.c V.k))) :
    ∃ (d e : Nat),
      e = PNP.CodedClockedFamily.index (Encodable.encode V.prog) V.c V.k ∧
      evalAST PNP.ComputablePeanoProof.checkProofPeanoAST
        (Nat.pair d (PNP.ComputablePeanoProof.substNumeralNat
          (⌜universalSoundTemplate⌝ : Nat) e)) = 1 ∧
      ∀ x pf : Word, V.accepts x pf = true →
        ∃ pf' : Word, certifiedUniversalAccepts x pf' = true ∧
          pf'.length = pf.length + d + e + 2 := by
  set e := PNP.CodedClockedFamily.index (Encodable.encode V.prog) V.c V.k
  have hpa : Peano ⊢ universalSoundTemplate/[(↑e : ClosedTerm ℒₒᵣ)] :=
    (pa_universalTemplate_iff_soundness e).mpr hcert
  obtain ⟨d, hd⟩ := provable_iff_provable.mpr hpa
  have hchk : PNP.ComputablePeanoProof.checkProofPeanoNat d
      (PNP.ComputablePeanoProof.substNumeralNat (⌜universalSoundTemplate⌝ : Nat) e) = true := by
    rw [PNP.ComputablePeanoProof.checkProofPeanoNat_iff,
      PNP.ComputablePeanoProof.substNumeralNat_quote]
    exact hd
  refine ⟨d, e, rfl, by simpa [PNP.ComputablePeanoProof.checkProofPeanoNat] using hchk, ?_⟩
  intro x pf hacc
  have hev : evaluate V.prog (pairProof x pf) (V.c * ((pairProof x pf).length + 1) ^ V.k) =
      some true := (V.accepts_eq_true_iff x pf).mp hacc
  have hrun : PNP.CodedClockedFamily.run e (pairProof x pf) = some true := by
    dsimp only [e]; rw [PNP.CodedClockedFamily.run_index, evalCode_encode]; exact hev
  refine ⟨unary d ++ (unary e ++ pf),
    by rw [certifiedUniversalAccepts_unary_append, hchk, hrun]; rfl,
    by simp only [List.length_append, unary_length]; omega⟩

/-- General certified optimality theorem: for any `vPred : ArithmeticSemisentence 2`
certified by `PeanoSoundCert vPred` and any `V : UncertifiedCandidateVerifier` linked to
`vPred` in `Peano`, `certifiedUniversalAccepts` simulates `V` with additive proof-length
overhead `pf'.length = pf.length + d + e + 2`. -/
theorem certified_enumerator_optimal_for_certified
    (vPred : ArithmeticSemisentence 2) (hcert : PeanoSoundCert vPred)
    (V : UncertifiedCandidateVerifier)
    (hlink : Peano ⊢ “∀ x pf, !candidateAcceptsPred.val
      !!(PNP.CodedClockedFamily.index (Encodable.encode V.prog) V.c V.k) x pf → !vPred x pf”) :
    ∃ (d e : Nat),
      e = PNP.CodedClockedFamily.index (Encodable.encode V.prog) V.c V.k ∧
      evalAST PNP.ComputablePeanoProof.checkProofPeanoAST
        (Nat.pair d (PNP.ComputablePeanoProof.substNumeralNat
          (⌜universalSoundTemplate⌝ : Nat) e)) = 1 ∧
      ∀ x pf : Word, V.accepts x pf = true →
        ∃ pf' : Word, certifiedUniversalAccepts x pf' = true ∧
          pf'.length = pf.length + d + e + 2 := by
  have hcert_at : PeanoSoundCert (candidateAcceptsAt
      (PNP.CodedClockedFamily.index (Encodable.encode V.prog) V.c V.k)) := by
    apply complete.{0} Peano _
    intro M _ _
    have hs1 := Theory.Proof.sound hcert (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    have hs2 := Theory.Proof.sound hlink (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    rw [models_soundnessSentence_iff] at hs1 ⊢
    simp [models_iff, candidateAcceptsAt, numeral_eq_natCast] at hs2 ⊢
    exact fun x pf hacc => hs1 x pf (hs2 x pf hacc)
  exact certified_enumerator_simulates_coded V hcert_at

/-- Explicit computable consistency-switched `UNSAT` proof relation: accepts `(x, pf)` iff EITHER
`(!satWord x && pf = [])` OR `checkProofPeanoAST pf.length ⌜⊥⌝ == 1` (`checkProofPeanoNat pf.length 13`). -/
def switchedUnsatProof (x pf : Word) : Bool :=
  (!SATCertificate.satWord x && decide (pf = [])) ||
  (evalAST PNP.ComputablePeanoProof.checkProofPeanoAST (Nat.pair pf.length 13) == 1)

/-- Equivalent form of `switchedUnsatProof` displaying the explicit Gödel quote `⌜⊥⌝` in place of the literal `13`. -/
theorem switchedUnsatProof_def_quote (x pf : Word) :
    switchedUnsatProof x pf =
      ((!SATCertificate.satWord x && decide (pf = [])) ||
        (evalAST PNP.ComputablePeanoProof.checkProofPeanoAST
            (Nat.pair pf.length (⌜(⊥ : ArithmeticSentence)⌝ : Nat)) == 1)) := by
  simp [switchedUnsatProof, PNP.ComputablePeanoProof.quote_falsum_eq_thirteen]

/-- Definitional unfolding of `switchedUnsatProof` in terms of `checkProofPeanoNat pf.length 13`. -/
theorem switchedUnsatProof_eq_checkProofPeanoNat (x pf : Word) :
    switchedUnsatProof x pf =
      ((!SATCertificate.satWord x && decide (pf = [])) ||
        PNP.ComputablePeanoProof.checkProofPeanoNat pf.length 13) := rfl

/-- Under `[Entailment.Consistent Peano]`, `switchedUnsatProof` is 100% sound in `Nat`. -/
theorem switchedUnsatProof_sound [Entailment.Consistent Peano] (x pf : Word)
    (hacc : switchedUnsatProof x pf = true) : coSatWord x = true := by
  rw [switchedUnsatProof_eq_checkProofPeanoNat] at hacc
  rcases Bool.or_eq_true_iff.mp hacc with hl | hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    simpa only [coSatWord, Bool.not_eq_true'] using hl.1
  · exfalso
    rw [PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff] at hr
    exact Entailment.Consistent.not_bot (provable_iff_provable.mp ⟨pf.length, hr⟩)

/-- `switchedUnsatProof` is unconditionally complete in `Nat` (witnessed by `pf = []`). -/
theorem switchedUnsatProof_complete (x : Word) (hx : coSatWord x = true) :
    ∃ pf : Word, switchedUnsatProof x pf = true := by
  refine ⟨[], ?_⟩
  have hsw : SATCertificate.satWord x = false := by simpa only [coSatWord, Bool.not_eq_true'] using hx
  simp only [switchedUnsatProof, hsw, Bool.not_false, Bool.true_and, decide_true, Bool.true_or]

/-- First-order arithmetic predicate representing `switchedUnsatProof` inside `Peano`:
`Word x ∧ Word pf ∧ ((¬satWordDef x ∧ pf = 0) ∨ ∃ d, lengthDef d pf ∧ checkProofSigma d 13)`. -/
def switchedUnsatPred : ArithmeticSemisentence 2 :=
  “x pf. (!PNP.WordNormalization.wordDef.val x ∧ !PNP.WordNormalization.wordDef.val pf) ∧
    ((¬!SATCertificate.satWordDef x ∧ pf = 0) ∨
      ∃ d, !PNP.WordNormalization.lengthDef.val d pf ∧
        !PNP.PrimitiveProofPredicate.checkProofSigma.val d !!(13 : Nat))”

/-- In the standard model `Nat`, the first-order predicate `switchedUnsatPred` is equivalent to `switchedUnsatProof x pf = true`. -/
theorem switchedUnsatPred_nat_iff (x pf : Word) :
    switchedUnsatPred.Evalb (M := Nat)
      ![PNP.HFSWordTable.encodeWordNat x, PNP.HFSWordTable.encodeWordNat pf] ↔
      switchedUnsatProof x pf = true := by
  have hpf0 : PNP.HFSWordTable.encodeWordNat pf = 0 ↔ pf = [] := by
    have hz : PNP.HFSWordTable.encodeWordNat [] = 0 := rfl
    constructor
    · intro h; exact PNP.HFSWordTable.encodeWordNat_injective (h.trans hz.symm)
    · rintro rfl; exact hz
  have h13 : (13 : Nat) = (⌜(⊥ : ArithmeticSentence)⌝ : Nat) :=
    PNP.ComputablePeanoProof.quote_falsum_eq_thirteen.symm
  simp only [switchedUnsatPred]
  simp [switchedUnsatProof_eq_checkProofPeanoNat,
    word_encodeWordNat, length_encodeWordNat, hpf0,
    PNP.ComputablePeanoProof.checkProofPeanoNat_thirteen_iff,
    PNP.FiniteObstruction.badCode, h13]

/-- Soundness sentence of the consistency-switched `UNSAT` proof predicate `switchedUnsatPred`. -/
def switchedSoundnessSentence : ArithmeticSentence :=
  soundnessSentence switchedUnsatPred

private lemma eval_peano_consistent_iff (M : Type*) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] :
    (M↓[ℒₒᵣ] ⊧ Peano.consistent.val) ↔ Peano.Consistent M := by
  simp [models_iff]

/-- Gödel II unprovability barrier: although `switchedUnsatProof` is sound and complete
for `coSatWord` in `Nat` (under `[Entailment.Consistent Peano]`), its internalized `Peano`
soundness sentence `switchedSoundnessSentence` cannot be proved in `Peano`, because
instantiating it at the satisfiable tautology `x₀ = encodeFormula (.neg .falsum)` derives
`Peano ⊢ Peano.consistent`, contradicting `consistent_unprovable Peano`. -/
theorem consistency_switched_verifier_unprovable_soundness [Entailment.Consistent Peano] :
    Peano ⊬ switchedSoundnessSentence := by
  intro hPA
  let x0 : Word := encodeFormula (Formula.neg Formula.falsum : Formula 0)
  have hx0_true : SATCertificate.satWord x0 = true := by
    have hsat : FiniteSearch.Satisfiable (Formula.neg Formula.falsum : Formula 0) :=
      ⟨fun i => i.elim0, by simp [Formula.eval]⟩
    exact (SATCertificate.satWord_encodeFormula_iff
      (Formula.neg Formula.falsum : Formula 0)).mpr hsat
  have hpa_sat : Peano ⊢ SATCertificate.satWordDef/[(↑(PNP.HFSWordTable.encodeWordNat x0) : ClosedTerm ℒₒᵣ)] :=
    SATCertificate.pa_satWord_numeral_true hx0_true
  have hpa_word : Peano ⊢ PNP.WordNormalization.wordDef.val/[(↑(PNP.HFSWordTable.encodeWordNat x0) : ClosedTerm ℒₒᵣ)] :=
    pa_wordDef_encodeWordNat x0
  have hpa_cons : Peano ⊢ Peano.consistent.val := by
    apply complete.{0} Peano _
    intro M _ _
    have hs_sound := Theory.Proof.sound hPA (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    have hs_sat := Theory.Proof.sound hpa_sat (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    have hs_word := Theory.Proof.sound hpa_word (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    dsimp only [switchedSoundnessSentence] at hs_sound
    rw [models_soundnessSentence_iff] at hs_sound
    simp only [models_iff] at hs_sat hs_word
    rw [eval_peano_consistent_iff]
    change ¬∃ d : M, Bootstrapping.Proof Peano d (⌜(⊥ : ArithmeticSentence)⌝ : M)
    rintro ⟨d, hd⟩
    let pfM : M := PNP.ArithmeticCoding.repeatAppend (0 : M) 0 d
    have hpf_word : PNP.WordNormalization.Word (V := M) pfM :=
      PNP.WordNormalization.repeat_word 0 0 d PNP.WordNormalization.word_zero (by norm_num)
    have hpf_len : lh pfM = d := by
      dsimp only [pfM]
      rw [PNP.ArithmeticCoding.repeat_length 0 0 d PNP.ArithmeticCoding.sequence_zero,
        show lh (0 : M) = 0 from by simp [emptyset_def, lh_empty], zero_add]
    have hchk : PNP.PrimitiveProofPredicate.checkProofSigma.val.Evalb (M := M) ![d, 13] := by
      rw [PNP.PrimitiveProofPredicate.checkProofSigma_eval,
        ← PNP.PrimitiveProofPredicate.quote_falsum_eq_thirteen_V]
      exact hd
    have hpred : switchedUnsatPred.Evalb (M := M)
        ![((PNP.HFSWordTable.encodeWordNat x0 : Nat) : M), pfM] := by
      simp [Semiformula.Realize, Semiformula.eval_substs, Matrix.constant_eq_singleton,
        numeral_eq_natCast] at hs_word
      simp only [switchedUnsatPred]
      simp [hs_word, hpf_word, numeral_eq_natCast, -PNP.PrimitiveProofPredicate.checkProofSigma_eval]
      exact Or.inr (by rw [hpf_len]; exact hchk)
    have hnsat : ¬SATCertificate.satWordDef.Evalb (M := M)
        ![((PNP.HFSWordTable.encodeWordNat x0 : Nat) : M)] :=
      hs_sound ((PNP.HFSWordTable.encodeWordNat x0 : Nat) : M) pfM hpred
    have hsatM : SATCertificate.satWordDef.Evalb (M := M)
        ![((PNP.HFSWordTable.encodeWordNat x0 : Nat) : M)] := by
      simpa [Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
        Matrix.constant_eq_singleton, numeral_eq_natCast] using hs_sat
    exact hnsat hsatM
  exact consistent_unprovable Peano hpa_cons

end D1d

end PNP.OptimalProofSystems

