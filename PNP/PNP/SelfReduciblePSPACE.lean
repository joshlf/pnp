import PNP.SATCertificate
import PNP.SATQuestions
import PNP.ConstructivePrenex
import PNP.HeytingKleeneSlash
import PNP.CircuitClosureCollapse

/-! # Self-Reducible `PSPACE` (`TQBF`): Game Refereeing, `PrenexBounded` Certificates & `bstarQBF`

Formalizes the `P` vs `PSPACE` (`TQBF`) regime beyond `P` vs `NP`:
1. Prenex `QBF` semantics (`evalQBF`), 3-call Bellman local test (`qbfLocalTest`),
   monotone binary codec (`encodeQBF` / `decodeQBF`), and `Primrec qbfWord`.
2. Choice-free Prover–Skeptic game referee (`refereeDisagreement_catches_liar`),
   pairwise duel (`duelQBF`), linear-round finite candidate combiner (`combineQBFCandidates`),
   and the `∀`-branch coalition-spoofing / one-sided witness barrier.
3. `𝗜𝚺₁`-internalized `qbfWordDef`, choice-free `PrenexBounded` (`Π₁⁰`) `PA`/`HA`
   certificates (`qbfCert`, `qbfPsi`), neutral open `OrdinaryPSPACE_Q1`–`OrdinaryPSPACE_Q4`
   (unrelativized `P` vs `PSPACE` remains open), and `Heyting`/`OpenHeyting` stability
   and witness-extraction equivalences.
4. `OracleQBF`, primitive-recursive `QBF`-closure oracle `bstarQBF`, linear-time 1-query
   collapse via `OneQueryCandidate.program`, and an unconditional uniform-oracle refutation
   across all `QBF`-collapsing oracles even with unbounded per-input fuel off `bstarQBF`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SelfReduciblePSPACE

open FiniteSearch LocalCorrectness SATCertificate

/-! ## Section 1: Prenex `QBF` Semantics, Monotone Bit Codec & `Primrec qbfWord` -/

/-- Exact prenex `QBF` evaluation (`true` = `∃`, `false` = `∀`). -/
def evalQBF : (qs : List Bool) → Formula qs.length → Bool
  | [], f => f.eval Fin.elim0
  | true :: qs, f => evalQBF qs (f.restrict false) || evalQBF qs (f.restrict true)
  | false :: qs, f => evalQBF qs (f.restrict false) && evalQBF qs (f.restrict true)

/-- A clocked/partial `QBF` decision candidate (`none` denotes timeout). -/
abbrev BoundedQBFCandidate := (qs : List Bool) → Formula qs.length → Option Bool

/-- 3-call local Bellman game test: halting at `[]` agrees with evaluation, and halting
at `q :: qs` agrees with the `∃`/`∀` combination of its two single-variable restrictions. -/
def qbfLocalTest (run : BoundedQBFCandidate) : (qs : List Bool) → Formula qs.length → Bool
  | [], f => match run [] f with | none => false | some b => b == f.eval Fin.elim0
  | q :: qs, f =>
      match run (q :: qs) f, run qs (f.restrict false), run qs (f.restrict true) with
      | some b, some b₀, some b₁ => b == (if q then (b₀ || b₁) else (b₀ && b₁))
      | _, _, _ => false

/-- Passing `qbfLocalTest` on all quantified formulas is equivalent to computing `some (evalQBF qs f)` everywhere. -/
theorem passesQBFLocalTests_iff_correct (run : BoundedQBFCandidate) :
    (∀ qs f, qbfLocalTest run qs f = true) ↔ (∀ qs f, run qs f = some (evalQBF qs f)) := by
  refine ⟨fun h qs f => ?_, fun h qs f => ?_⟩
  · induction qs with
    | nil =>
        have h0 := h [] f; rcases hr : run [] f with _ | b <;> simp only [qbfLocalTest, hr] at h0
        · cases h0
        · exact congrArg some (eq_of_beq h0)
    | cons q qs ih =>
        have hq := h (q :: qs) f; dsimp only [qbfLocalTest] at hq
        rw [ih (f.restrict false), ih (f.restrict true)] at hq
        rcases hr : run (q :: qs) f with _ | b <;> rw [hr] at hq; · cases hq
        cases q <;> exact congrArg some (eq_of_beq hq)
  · rcases qs with _ | ⟨q, qs⟩ <;> simp only [qbfLocalTest, h]
    · exact beq_self_eq_true _
    · cases q <;> exact beq_self_eq_true _

/-- Monotone binary encoding of prenex `QBF`: `unary |qs| ++ qs ++ encodeBody f`. -/
def encodeQBF (qs : List Bool) (f : Formula qs.length) : Word :=
  unary qs.length ++ qs ++ encodeBody f

/-- Strict bit-length shrinkage under single-variable restriction (by at least 2 bits). -/
theorem encodeQBF_restrict_length_lt (q : Bool) (qs : List Bool)
    (f : Formula (q :: qs).length) (b : Bool) :
    (encodeQBF qs (f.restrict b)).length < (encodeQBF (q :: qs) f).length := by
  have hb := encodeBody_restrict_length_le f b
  simp only [encodeQBF, List.length_append, List.length_cons, unary_length]; omega

private def decodeQBFBody (qs body : Word) : Option ((qs' : List Bool) × Formula qs'.length) :=
  (decodeBody qs.length body.length body).bind fun p =>
    if p.2.isEmpty then some ⟨qs, p.1⟩ else none

/-- Exact inverse decoder for `encodeQBF`; rejects malformed prefixes, bodies, or trailing bits. -/
def decodeQBF (xs : Word) : Option ((qs : List Bool) × Formula qs.length) :=
  (parseUnary xs).bind fun p =>
    if p.1 ≤ p.2.length then decodeQBFBody (p.2.take p.1) (p.2.drop p.1) else none

/-- `decodeQBF` is a left inverse to `encodeQBF`. -/
@[simp] theorem decodeQBF_encodeQBF (qs : List Bool) (f : Formula qs.length) :
    decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩ := by
  have h1 : parseUnary (encodeQBF qs f) = some (qs.length, qs ++ encodeBody f) := by simp [encodeQBF, List.append_assoc]
  have h2 : decodeBody qs.length (encodeBody f).length (encodeBody f) = some (f, []) := by
    simpa using decodeBody_encodeBody f [] (Nat.le_refl _)
  simp only [decodeQBF, h1, Option.bind_some, List.length_append, Nat.le_add_right, ↓reduceIte, List.take_left, List.drop_left]
  simp [decodeQBFBody, h2]

/-- Whenever `decodeQBF xs = some ⟨qs, f⟩`, `xs` equals the canonical encoding `encodeQBF qs f`. -/
theorem decodeQBF_sound {xs : Word} {qs : List Bool} {f : Formula qs.length}
    (h : decodeQBF xs = some ⟨qs, f⟩) : xs = encodeQBF qs f := by
  unfold decodeQBF at h
  obtain ⟨⟨n, tail⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  split at h; swap; · cases h
  next hle =>
    unfold decodeQBFBody at h
    obtain ⟨⟨g, _ | _⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h; swap; · simp at h
    simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at h; cases h
    have htake : (tail.take n).length = n := by simp [List.length_take, Nat.min_eq_left hle]
    have hbody := decodeBody_sound hb; rw [List.append_nil] at hbody
    calc xs = unary n ++ tail := parseUnary_sound hp
      _ = unary (tail.take n).length ++ (tail.take n ++ tail.drop n) := by rw [htake, List.take_append_drop]
      _ = encodeQBF (tail.take n) g := by rw [hbody]; simp [encodeQBF, List.append_assoc]

/-- Injectivity of `encodeQBF` on dependent pairs `⟨qs, f⟩`. -/
theorem encodeQBF_injective {qs₁ qs₂ : List Bool} {f₁ : Formula qs₁.length} {f₂ : Formula qs₂.length}
    (h : encodeQBF qs₁ f₁ = encodeQBF qs₂ f₂) :
    (⟨qs₁, f₁⟩ : (qs : List Bool) × Formula qs.length) = ⟨qs₂, f₂⟩ := by
  simpa using congrArg decodeQBF h

/-- Total raw-word `QBF` membership; malformed binary words are rejected. -/
def qbfWord (xs : Word) : Bool :=
  match decodeQBF xs with | none => false | some ⟨qs, f⟩ => evalQBF qs f

/-- `qbfWord` evaluated on `encodeQBF qs f` equals `evalQBF qs f`. -/
@[simp] theorem qbfWord_encode_eq_evalQBF (qs : List Bool) (f : Formula qs.length) :
    qbfWord (encodeQBF qs f) = evalQBF qs f := by simp [qbfWord]

/-- Malformed words rejected by `decodeQBF` evaluate to `false` under `qbfWord`. -/
theorem qbfWord_malformed {xs : Word} (h : decodeQBF xs = none) : qbfWord xs = false := by
  simp [qbfWord, h]

/-- Abstract quantifier-prefix evaluator over a bitmask truth table `g : Nat → Bool`. -/
def evalQBFGen : List Bool → (Nat → Bool) → Bool
  | [], g => g 0
  | q :: qs, g =>
      let b₀ := evalQBFGen qs (fun a => g (2 * a))
      let b₁ := evalQBFGen qs (fun a => g (2 * a + 1))
      if q then b₀ || b₁ else b₀ && b₁

private theorem evalQBFGen_eq_evalQBF (qs : List Bool) (f : Formula qs.length) :
    evalQBFGen qs (fun a => f.eval (fun i => a.testBit i.val)) = evalQBF qs f := by
  induction qs with
  | nil => simp only [evalQBFGen, evalQBF]; congr 1; funext i; exact Fin.elim0 i
  | cons q qs ih =>
      have hsub (b : Bool) (a : Nat) :
          (f.restrict b).eval (fun i => a.testBit i.val) =
            f.eval (fun i => (2 * a + if b then 1 else 0).testBit i.val) := by
        rw [Formula.eval_restrict]; congr 1; funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · cases b <;> simp [extend, Nat.testBit_zero]
        · simp only [extend, Fin.cases_succ, Fin.val_succ, Nat.testBit_succ]
          cases b with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_div_right _ (by decide : 0 < 2)]
          | true => simp only [↓reduceIte]; rw [Nat.mul_add_div (by decide : 0 < 2) a 1]; rfl
      cases q <;> simp only [evalQBFGen, evalQBF, ← ih, hsub, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

/-- One bottom-up truth-table reduction step folding the outermost bit-halves by quantifier `q`. -/
def qbfLayer (q : Bool) (tbl : List Bool) : List Bool :=
  let h := tbl.length / 2
  (List.range h).map fun a =>
    let b₀ := tbl.getD a false; let b₁ := tbl.getD (a + h) false
    if q then b₀ || b₁ else b₀ && b₁

private theorem foldr_qbfLayer (qs : List Bool) :
    ∀ (k : Nat) (g : Nat → Bool),
      qs.foldr qbfLayer ((List.range (2 ^ (k + qs.length))).map g) =
        (List.range (2 ^ k)).map fun low => evalQBFGen qs (fun hi => g (low + 2 ^ k * hi)) := by
  induction qs with
  | nil => intro k g; simp only [List.length_nil, Nat.add_zero, List.foldr_nil, evalQBFGen, Nat.mul_zero]
  | cons q qs ih =>
      intro k g
      rw [List.foldr_cons, show k + (q :: qs).length = (k + 1) + qs.length by simp only [List.length_cons]; omega, ih (k + 1) g]
      unfold qbfLayer
      simp only [List.length_map, List.length_range, Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      refine List.map_congr_left fun low hlow => ?_
      have hlow_lt : low < 2 ^ k := List.mem_range.mp hlow
      have h0 : low < 2 ^ k * 2 := by omega
      have h1 : low + 2 ^ k < 2 ^ k * 2 := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h0, List.getElem?_range h1,
        Option.map_some, Option.getD_some, Nat.mul_assoc,
        show ∀ hi, low + 2 ^ k + 2 ^ k * (2 * hi) = low + 2 ^ k * (2 * hi + 1) from fun hi => by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm (2 ^ k)]]; rfl

/-- Bottom-up `qbfLayer` folding over `2 ^ qs.length` truth-table entries equals `evalQBFGen qs g`. -/
theorem foldr_qbfLayer_evalQBFGen (qs : List Bool) (g : Nat → Bool) :
    (qs.foldr qbfLayer ((List.range (2 ^ qs.length)).map g)).getD 0 false = evalQBFGen qs g := by
  have h := foldr_qbfLayer qs 0 g
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] at h
  simp [h]

/-- Raw-word `QBF` evaluator via `SATCertificate.evalFormulaNat` and `qbfLayer` folding. -/
def qbfWordFast (xs : Word) : Bool :=
  match parseUnary xs with
  | none => false
  | some (n, tail) =>
      if n ≤ tail.length then
        let formW := unary n ++ tail.drop n
        match evalFormulaNat formW 0 with
        | none => false
        | some _ =>
            ((tail.take n).foldr qbfLayer ((List.range (2 ^ n)).map fun a =>
              (evalFormulaNat formW a).getD false)).getD 0 false
      else false

open List in
/-- Fast bottom-up evaluator `qbfWordFast` agrees pointwise with `qbfWord`. -/
theorem qbfWordFast_eq_qbfWord (xs : Word) : qbfWordFast xs = qbfWord xs := by
  unfold qbfWordFast qbfWord
  rcases hp : parseUnary xs with _ | ⟨n, tail⟩; · simp only [decodeQBF, hp, Option.bind_none]
  by_cases hle : n ≤ tail.length
  · simp only [hle, ↓reduceIte]
    have hlen : (tail.take n).length = n := by rw [length_take, Nat.min_eq_left hle]
    generalize hqs : tail.take n = qs at hlen ⊢; subst hlen
    have hdecQ : decodeQBF xs = decodeQBFBody qs (tail.drop qs.length) := by
      simp only [decodeQBF, hp, Option.bind_some, hle, ↓reduceIte, hqs]
    have hdf : decodeFormula (unary qs.length ++ tail.drop qs.length) =
        (decodeBody qs.length (tail.drop qs.length).length (tail.drop qs.length)).bind
          fun q => if q.2.isEmpty then some ⟨qs.length, q.1⟩ else none := by simp [decodeFormula]
    rw [hdecQ, decodeQBFBody, evalFormulaNat_eq, hdf]
    rcases hb : decodeBody qs.length (tail.drop qs.length).length (tail.drop qs.length) with _ | ⟨f, _ | _⟩
    · rfl
    · simp only [Option.bind_some, isEmpty_nil, ↓reduceIte]
      rw [map_congr_left (fun a _ => by rw [evalFormulaNat_eq, hdf, hb]; rfl :
          ∀ a ∈ range (2 ^ qs.length), (evalFormulaNat (unary qs.length ++ tail.drop qs.length) a).getD false =
            f.eval (fun i => a.testBit i.val)),
        foldr_qbfLayer_evalQBFGen, evalQBFGen_eq_evalQBF]
    · rfl
  · simp only [decodeQBF, hp, Option.bind_some, hle, ↓reduceIte]

private theorem satParseUnary_eq (xs : Word) :
    parseUnary xs = OracleCircuit.parseUnary xs := by
  induction xs with | nil => rfl | cons b _ ih => cases b <;> simp [parseUnary, OracleCircuit.parseUnary, ih]

open Primrec in
private theorem qbfLayer_primrec : Primrec₂ qbfLayer := by
  have hh := nat_div.comp (list_length.comp (snd (α := Bool) (β := List Bool))) (const 2)
  have hb0 := (list_getD false).comp (snd.comp (fst (α := Bool × List Bool) (β := Nat))) snd
  have hb1 := (list_getD false).comp (snd.comp (fst (α := Bool × List Bool) (β := Nat))) (nat_add.comp snd (hh.comp fst))
  exact (list_map (list_range.comp hh) (Primrec.cond (fst.comp fst) (Primrec.or.comp hb0 hb1) (Primrec.and.comp hb0 hb1)).to₂).of_eq
    fun ⟨q, tbl⟩ => by unfold qbfLayer; exact List.map_congr_left fun _ _ => by cases q <;> rfl

open Primrec in
private theorem evalFormulaNat_primrec : Primrec₂ evalFormulaNat := by
  have htokStep : Primrec₂ tokStep := by
    let TDom := TokState × Bool; let _ : Primcodable TDom := inferInstance
    have s := fst (α := TokState) (β := Bool); have b := snd (α := TokState) (β := Bool)
    have ph := fst.comp s; have n := fst.comp (snd.comp s)
    have cur := fst.comp (snd.comp (snd.comp s)); have rev := snd.comp (snd.comp (snd.comp s))
    have mk {c1 c2 c3 : TDom → Nat} {c4 : TDom → List Nat}
        (h1 : Primrec c1) (h2 : Primrec c2) (h3 : Primrec c3) (h4 : Primrec c4) := h1.pair (h2.pair (h3.pair h4))
    have c0 := const (α := TDom) 0; have c1 := const (α := TDom) 1
    have err := mk (const 6) c0 c0 (const [])
    have br5 := Primrec.cond b (mk (const 5) n (succ.comp cur) rev)
      (ite (nat_lt.comp cur n) (mk c1 n c0 (list_cons.comp (nat_add.comp cur (const 3)) rev)) err)
    refine (ite (Primrec.eq.comp ph c0)
      (Primrec.cond b (mk c0 (succ.comp n) c0 (const [])) (mk c1 n c0 (const []))) <|
      ite (Primrec.eq.comp ph c1) (Primrec.cond b (mk (const 3) n c0 rev) (mk (const 2) n c0 rev)) <|
      ite (Primrec.eq.comp ph (const 2)) (Primrec.cond b (mk c1 n c0 (list_cons.comp c1 rev)) (mk c1 n c0 (list_cons.comp c0 rev))) <|
      ite (Primrec.eq.comp ph (const 3)) (Primrec.cond b (mk (const 4) n c0 rev) (mk c1 n c0 (list_cons.comp (const 2) rev))) <|
      ite (Primrec.eq.comp ph (const 4)) (Primrec.cond b (mk (const 5) n c0 rev) err) <|
      ite (Primrec.eq.comp ph (const 5)) br5 err).of_eq fun ⟨⟨phv, _, _, _⟩, bv⟩ => by
        rcases phv with _ | _ | _ | _ | _ | _ | k
        · cases bv <;> rfl
        · cases bv <;> rfl
        · cases bv <;> rfl
        · cases bv <;> rfl
        · cases bv <;> rfl
        · cases bv <;> (simp only [tokStep, Bool.cond_true, Bool.cond_false, Nat.reduceEqDiff, ↓reduceIte]; try rfl)
        · simp only [tokStep, Nat.succ_ne_zero, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
            Nat.reduceEqDiff, ↓reduceIte]
  have htok : Primrec SATCertificate.tokenize :=
    list_foldl Primrec.id (const (0, (0, (0, [])))) (htokStep.comp (fst.comp snd) (snd.comp snd)).to₂
  have hrpnStep : Primrec (fun p : Nat × ((Bool × List Bool) × Nat) => rpnStep p.1 p.2.1 p.2.2) := by
    let RDom := Nat × ((Bool × List Bool) × Nat); let _ : Primcodable RDom := inferInstance
    have a := fst (α := Nat) (β := (Bool × List Bool) × Nat); have r := snd (α := Nat) (β := (Bool × List Bool) × Nat)
    have ok := fst.comp (fst.comp r); have stk := snd.comp (fst.comp r); have tok := snd.comp r
    have hd1 := option_getD.comp (list_head?.comp stk) (const false)
    have tl1 := list_tail.comp stk; have hd2 := option_getD.comp (list_head?.comp tl1) (const false)
    have fail := const (α := RDom) (false, ([] : List Bool))
    refine (Primrec.cond (Primrec.not.comp ok) fail <|
      ite (Primrec.eq.comp tok (const 0)) ((const true).pair (list_cons.comp (const false) stk)) <|
      ite (Primrec.eq.comp tok (const 1)) (ite (nat_le.comp (const 1) (list_length.comp stk))
        ((const true).pair (list_cons.comp (Primrec.not.comp hd1) tl1)) fail) <|
      ite (Primrec.eq.comp tok (const 2)) (ite (nat_le.comp (const 2) (list_length.comp stk))
        ((const true).pair (list_cons.comp (Primrec.and.comp hd1 hd2) (list_tail.comp tl1))) fail) <|
      (const true).pair (list_cons.comp (FreshBlock.testBit_primrec.comp a (nat_sub.comp tok (const 3))) stk)).of_eq
        fun ⟨_, ⟨⟨okv, stkv⟩, tokv⟩⟩ => by
        cases okv with
        | false => rfl
        | true =>
          rcases tokv with _ | _ | _ | k
          · rfl
          · rcases stkv with _ | ⟨_, _⟩ <;> rfl
          · rcases stkv with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
          · simp only [rpnStep, Bool.not_true, Bool.cond_false, Bool.false_eq_true, Nat.add_eq_zero_iff,
              OfNat.ofNat_ne_zero, and_false, Nat.reduceEqDiff, ↓reduceIte,
            show k + 1 + 1 + 1 - 3 = k from (Nat.add_assoc (k + 1) 1 1 ▸ Nat.add_assoc k 1 2 ▸ Nat.add_sub_cancel k 3)]
  have st := htok.comp (fst (α := Word) (β := Nat))
  have rpn := list_foldl (snd.comp (snd.comp (snd.comp st))) (const (true, ([] : List Bool)))
    (hrpnStep.comp ((snd.comp fst).pair snd)).to₂
  have out := Primrec.cond (fst.comp rpn)
    (ite (Primrec.eq.comp (list_length.comp (snd.comp rpn)) (const 1)) (list_head?.comp (snd.comp rpn)) (const none)) (const none)
  refine (ite (Primrec.eq.comp (fst.comp st) (const 1)) out (const none)).of_eq fun ⟨xs, a⟩ => ?_
  simp only [evalFormulaNat]; split
  · rcases (tokenize xs).2.2.2.foldl (rpnStep a) (true, []) with ⟨ok, stk⟩
    cases ok with | false => rfl | true => rcases stk with _ | ⟨_, _ | _⟩ <;> rfl
  · rfl

open Primrec in
/-- Primitive-recursiveness of the total binary-word `TQBF` language `qbfWord`. -/
theorem qbfWord_primrec : Primrec qbfWord := by
  have hp : Primrec parseUnary := BoundedAcceptance.parseUnary_primrec.of_eq fun xs => (satParseUnary_eq xs).symm
  have hu : Primrec unary := OracleCircuit.unary_primrec.of_eq fun _ => rfl
  have p2 := snd (α := Word) (β := Nat × Word)
  have hform := list_append.comp (hu.comp (fst.comp p2)) (list_drop.comp (fst.comp p2) (snd.comp p2))
  have htbl := list_map (list_range.comp (ClockedDiagonal.pow_primrec.comp (const 2) (fst.comp p2)))
    (option_getD.comp (evalFormulaNat_primrec.comp (hform.comp fst) snd) (const false)).to₂
  have hfold := (list_getD false).comp (list_foldr (list_take.comp (fst.comp p2) (snd.comp p2)) htbl
    (qbfLayer_primrec.comp (fst.comp snd) (snd.comp snd)).to₂) (const 0)
  have hinner := ite (nat_le.comp (fst.comp p2) (list_length.comp (snd.comp p2)))
    (option_casesOn (evalFormulaNat_primrec.comp hform (const 0)) (const false) (hfold.comp fst).to₂) (const false)
  exact ((option_casesOn hp (const false) hinner.to₂).of_eq fun xs => by
    unfold qbfWordFast; rcases parseUnary xs with _ | ⟨n, tail⟩
    · rfl
    · dsimp only; split_ifs <;> try rfl
      cases evalFormulaNat (unary n ++ tail.drop n) 0 <;> rfl).of_eq
    qbfWordFast_eq_qbfWord

/-! ## Section 2: Choice-Free Prover–Skeptic `TQBFCandidateCombiner` & Coalition-Spoofing -/

/-- Choice-free Prover (`run₁`) vs. Skeptic (`run₂`) referee exposing a `qbfLocalTest` failure
in at most `qs.length` restriction steps. -/
def refereeDisagreement (run₁ run₂ : BoundedQBFCandidate) :
    (qs : List Bool) → (f : Formula qs.length) → (qs' : List Bool) × Formula qs'.length
  | [], f => ⟨[], f⟩
  | true :: qs, f =>
      if !(qbfLocalTest run₁ (true :: qs) f && qbfLocalTest run₂ (true :: qs) f) then ⟨true :: qs, f⟩
      else match run₁ qs (f.restrict false) with
        | some true => refereeDisagreement run₁ run₂ qs (f.restrict false)
        | _ => refereeDisagreement run₁ run₂ qs (f.restrict true)
  | false :: qs, f =>
      if !(qbfLocalTest run₁ (false :: qs) f && qbfLocalTest run₂ (false :: qs) f) then ⟨false :: qs, f⟩
      else match run₂ qs (f.restrict false) with
        | some false => refereeDisagreement run₁ run₂ qs (f.restrict false)
        | _ => refereeDisagreement run₁ run₂ qs (f.restrict true)

/-- Whenever `run₁` and `run₂` disagree (`some true` vs `some false`), `refereeDisagreement` locates a failing `qbfLocalTest` within `|qs|` steps. -/
theorem refereeDisagreement_catches_liar (run₁ run₂ : BoundedQBFCandidate)
    (qs : List Bool) (f : Formula qs.length)
    (h1 : run₁ qs f = some true) (h2 : run₂ qs f = some false) :
    (refereeDisagreement run₁ run₂ qs f).1.length ≤ qs.length ∧
      (qbfLocalTest run₁ (refereeDisagreement run₁ run₂ qs f).1 (refereeDisagreement run₁ run₂ qs f).2 = false ∨
       qbfLocalTest run₂ (refereeDisagreement run₁ run₂ qs f).1 (refereeDisagreement run₁ run₂ qs f).2 = false) := by
  induction qs with
  | nil => refine ⟨Nat.le_refl _, by cases f.eval Fin.elim0 <;> simp [refereeDisagreement, qbfLocalTest, h1, h2]⟩
  | cons q qs ih =>
      have step (b : Bool) (g1 : run₁ qs (f.restrict b) = some true) (g2 : run₂ qs (f.restrict b) = some false) :=
        let ⟨hl, hf⟩ := ih (f.restrict b) g1 g2; And.intro (Nat.le_succ_of_le hl) hf
      cases ht : qbfLocalTest run₁ (q :: qs) f && qbfLocalTest run₂ (q :: qs) f
      · have heq : refereeDisagreement run₁ run₂ (q :: qs) f = ⟨q :: qs, f⟩ := by
          cases q <;> simp [refereeDisagreement, ht]
        rw [heq]; exact ⟨Nat.le_refl _, Bool.and_eq_false_iff.mp ht⟩
      · obtain ⟨ht1, ht2⟩ := Bool.and_eq_true_iff.mp ht
        dsimp only [qbfLocalTest] at ht1 ht2; rw [h1] at ht1; rw [h2] at ht2
        rcases h10 : run₁ qs (f.restrict false) with _ | b10 <;> rw [h10] at ht1; · cases ht1
        rcases h11 : run₁ qs (f.restrict true) with _ | b11 <;> rw [h11] at ht1; · cases ht1
        rcases h20 : run₂ qs (f.restrict false) with _ | b20 <;> rw [h20] at ht2; · cases ht2
        rcases h21 : run₂ qs (f.restrict true) with _ | b21 <;> rw [h21] at ht2; · cases ht2
        cases q
        · cases b10; · cases ht1
          cases b11; · cases ht1
          cases b20 with
          | false => exact (show refereeDisagreement run₁ run₂ (false :: qs) f = refereeDisagreement run₁ run₂ qs (f.restrict false) by
              simp only [refereeDisagreement, ht, h20]; rfl).symm ▸ step false h10 h20
          | true => cases b21; swap; · cases ht2
                    exact (show refereeDisagreement run₁ run₂ (false :: qs) f = refereeDisagreement run₁ run₂ qs (f.restrict true) by
                      simp only [refereeDisagreement, ht, h20]; rfl).symm ▸ step true h11 h21
        · cases b20; swap; · cases ht2
          cases b21; swap; · cases ht2
          cases b10 with
          | true => exact (show refereeDisagreement run₁ run₂ (true :: qs) f = refereeDisagreement run₁ run₂ qs (f.restrict false) by
              simp only [refereeDisagreement, ht, h10]; rfl).symm ▸ step false h10 h20
          | false => cases b11; · cases ht1
                     exact (show refereeDisagreement run₁ run₂ (true :: qs) f = refereeDisagreement run₁ run₂ qs (f.restrict true) by
                       simp only [refereeDisagreement, ht, h10]; rfl).symm ▸ step true h11 h21

/-- Pairwise Prover–Skeptic duel between two `QBF` candidates. -/
def duelQBF (r₁ r₂ : BoundedQBFCandidate) (qs : List Bool) (f : Formula qs.length) :
    BoundedQBFCandidate :=
  match r₁ qs f, r₂ qs f with
  | none, _ => r₂
  | _, none => r₁
  | some true, some false =>
      let out := refereeDisagreement r₁ r₂ qs f
      match qbfLocalTest r₁ out.1 out.2 with | true => r₁ | false => r₂
  | some false, some true =>
      let out := refereeDisagreement r₂ r₁ qs f
      match qbfLocalTest r₂ out.1 out.2 with | true => r₂ | false => r₁
  | some _, some _ => r₁

/-- If either `r₁` or `r₂` passes `qbfLocalTest` everywhere, their pairwise duel `duelQBF r₁ r₂` returns `some (evalQBF qs f)`. -/
theorem duelQBF_preserves_truth (r₁ r₂ : BoundedQBFCandidate)
    (qs : List Bool) (f : Formula qs.length)
    (h : (∀ qs' f', qbfLocalTest r₁ qs' f' = true) ∨ (∀ qs' f', qbfLocalTest r₂ qs' f' = true)) :
    (duelQBF r₁ r₂ qs f) qs f = some (evalQBF qs f) := by
  rcases h with h1 | h2
  · have hc1 := (passesQBFLocalTests_iff_correct r₁).mp h1 qs f
    unfold duelQBF; rw [hc1]; rcases hr2 : r₂ qs f with _ | b2; · exact hc1
    cases hev : evalQBF qs f <;> cases b2 <;> dsimp only [] <;> try exact hev ▸ hc1
    · rcases (refereeDisagreement_catches_liar r₂ r₁ qs f hr2 (hev ▸ hc1)).2 with hl2 | hl1
      · rw [hl2]; exact hc1.trans (congrArg some hev)
      · rw [h1] at hl1; cases hl1
    · rw [h1]; exact hc1.trans (congrArg some hev)
  · have hc2 := (passesQBFLocalTests_iff_correct r₂).mp h2 qs f
    unfold duelQBF; rw [hc2]; rcases hr1 : r₁ qs f with _ | b1; · exact hc2
    cases b1 <;> cases hev : evalQBF qs f <;> dsimp only [] <;> try exact hr1
    · rw [h2]; exact hc2.trans (congrArg some hev)
    · rcases (refereeDisagreement_catches_liar r₁ r₂ qs f hr1 (hev ▸ hc2)).2 with hl1 | hl2
      · rw [hl1]; exact hc2.trans (congrArg some hev)
      · rw [h2] at hl2; cases hl2

/-- Choice-free structurally recursive two-team elimination pitting Prover-team (`some true`)
against Skeptic-team (`some false`) candidates in at most `|ts| + |fs| - 1` duels. -/
def elimTeamsFuel (qs : List Bool) (f : Formula qs.length) :
    Nat → List BoundedQBFCandidate → List BoundedQBFCandidate → Option Bool
  | 0, _, _ => none
  | _ + 1, [], [] => none
  | _ + 1, _ :: _, [] => some true
  | _ + 1, [], _ :: _ => some false
  | fuel + 1, r₁ :: ts, r₂ :: fs =>
      let out := refereeDisagreement r₁ r₂ qs f
      match qbfLocalTest r₁ out.1 out.2 with
      | true => elimTeamsFuel qs f fuel (r₁ :: ts) fs
      | false => elimTeamsFuel qs f fuel ts (r₂ :: fs)

/-- Full-fuel two-team elimination pitting Prover-team `ts` against Skeptic-team `fs`. -/
def elimTeams (qs : List Bool) (f : Formula qs.length)
    (ts fs : List BoundedQBFCandidate) : Option Bool :=
  elimTeamsFuel qs f (ts.length + fs.length) ts fs

/-- Choice-free finite-list `TQBFCandidateCombiner` (for `PSPACE`). -/
def combineQBFCandidates (rs : List BoundedQBFCandidate) : BoundedQBFCandidate := fun qs f =>
  elimTeams qs f
    (rs.filter fun r => match r qs f with | some true => true | _ => false)
    (rs.filter fun r => match r qs f with | some false => true | _ => false)

private theorem elimTeamsFuel_true_of_good (qs : List Bool) (f : Formula qs.length)
    (fuel : Nat) (ts fs : List BoundedQBFCandidate) (hle : ts.length + fs.length ≤ fuel)
    (hgood : ∃ r ∈ ts, ∀ qs' f', qbfLocalTest r qs' f' = true) : elimTeamsFuel qs f fuel ts fs = some true := by
  induction fuel generalizing ts fs with
  | zero => cases ts with | nil => exact absurd hgood fun ⟨_, hm, _⟩ => nomatch hm | cons => simp at hle
  | succ fuel ih =>
      rcases ts with _ | ⟨r₁, ts'⟩; · exact absurd hgood fun ⟨_, hm, _⟩ => nomatch hm
      rcases fs with _ | ⟨r₂, fs'⟩; · rfl
      dsimp only [elimTeamsFuel]
      cases ht : qbfLocalTest r₁ (refereeDisagreement r₁ r₂ qs f).1 (refereeDisagreement r₁ r₂ qs f).2 with
      | true => exact ih (r₁ :: ts') fs' (by simp only [List.length_cons] at hle ⊢; clear * - hle; omega) hgood
      | false =>
          rcases hgood with ⟨r, _ | ⟨_, hm'⟩, hr⟩
          · rw [hr] at ht; cases ht
          · exact ih ts' (r₂ :: fs') (by simp only [List.length_cons] at hle ⊢; clear * - hle; omega) ⟨r, hm', hr⟩

private theorem elimTeamsFuel_false_of_good (qs : List Bool) (f : Formula qs.length)
    (fuel : Nat) (ts fs : List BoundedQBFCandidate) (hle : ts.length + fs.length ≤ fuel)
    (hts : ∀ r ∈ ts, r qs f = some true) (hfs : ∀ r ∈ fs, r qs f = some false)
    (hgood : ∃ r ∈ fs, ∀ qs' f', qbfLocalTest r qs' f' = true) : elimTeamsFuel qs f fuel ts fs = some false := by
  induction fuel generalizing ts fs with
  | zero => cases fs with | nil => exact absurd hgood fun ⟨_, hm, _⟩ => nomatch hm | cons => simp at hle
  | succ fuel ih =>
      rcases fs with _ | ⟨r₂, fs'⟩; · exact absurd hgood fun ⟨_, hm, _⟩ => nomatch hm
      rcases ts with _ | ⟨r₁, ts'⟩; · rfl
      dsimp only [elimTeamsFuel]
      cases ht : qbfLocalTest r₁ (refereeDisagreement r₁ r₂ qs f).1 (refereeDisagreement r₁ r₂ qs f).2 with
      | true =>
          rcases hgood with ⟨r, _ | ⟨_, hm'⟩, hr⟩
          · rcases (refereeDisagreement_catches_liar r₁ r₂ qs f (hts r₁ (.head _)) (hfs r₂ (.head _))).2 with h1 | h2
            · rw [h1] at ht; cases ht
            · rw [hr] at h2; cases h2
          · exact ih (r₁ :: ts') fs' (by simp only [List.length_cons] at hle ⊢; clear * - hle; omega) hts
              (fun x hx => hfs x (.tail _ hx)) ⟨r, hm', hr⟩
      | false =>
          exact ih ts' (r₂ :: fs') (by simp only [List.length_cons] at hle ⊢; clear * - hle; omega)
            (fun x hx => hts x (.tail _ hx)) hfs hgood

/-- Soundness of `combineQBFCandidates`: if any candidate in `rs` passes `qbfLocalTest` everywhere, the combined solver computes `some (evalQBF qs f)`. -/
theorem combineQBFCandidates_correct (rs : List BoundedQBFCandidate)
    (hgood : ∃ r ∈ rs, ∀ qs f, qbfLocalTest r qs f = true) :
    ∀ qs f, combineQBFCandidates rs qs f = some (evalQBF qs f) := by
  intro qs f; rcases hgood with ⟨r, hm, hr⟩
  have hcor := (passesQBFLocalTests_iff_correct r).mp hr qs f
  unfold combineQBFCandidates elimTeams
  cases hev : evalQBF qs f <;> [exact elimTeamsFuel_false_of_good qs f _ _ _ (Nat.le_refl _)
      (fun x hx => by have hfx := (List.mem_filter.mp hx).2; rcases hrx : x qs f with _ | _ | _ <;> first | rfl | (rw [hrx] at hfx; cases hfx))
      (fun x hx => by have hfx := (List.mem_filter.mp hx).2; rcases hrx : x qs f with _ | _ | _ <;> first | rfl | (rw [hrx] at hfx; cases hfx))
      ⟨r, List.mem_filter.mpr ⟨hm, by rw [hcor, hev]⟩, hr⟩;
    exact elimTeamsFuel_true_of_good qs f _ _ _ (Nat.le_refl _) ⟨r, List.mem_filter.mpr ⟨hm, by rw [hcor, hev]⟩, hr⟩]

/-- If any candidate in `rs` passes `qbfLocalTest` everywhere, `combineQBFCandidates rs` also passes `qbfLocalTest` everywhere. -/
theorem combineQBFCandidates_passesQBFLocalTests (rs : List BoundedQBFCandidate)
    (hgood : ∃ r ∈ rs, ∀ qs f, qbfLocalTest r qs f = true) :
    ∀ qs f, qbfLocalTest (combineQBFCandidates rs) qs f = true :=
  (passesQBFLocalTests_iff_correct _).mpr (combineQBFCandidates_correct rs hgood)

/-! ### Coalition-Spoofing & Universal One-Sided Barrier (`∀` vs. `∃`) -/

private def liftFormula {n : Nat} : Formula n → Formula (n + 1)
  | .var i => .var i.succ | .falsum => .falsum
  | .conj f g => .conj (liftFormula f) (liftFormula g) | .neg f => .neg (liftFormula f)

private theorem liftFormula_eval {n : Nat} (f : Formula n) (a : Assignment (n + 1)) :
    (liftFormula f).eval a = f.eval (fun i => a i.succ) := by
  induction f with
  | var _ | falsum => rfl
  | conj _ _ ih1 ih2 => simp [liftFormula, Formula.eval, ih1, ih2]
  | neg _ ih => simp [liftFormula, Formula.eval, ih]

/-- Formula true on every assignment except the single hidden secret `s : Assignment n`. -/
def avoidSecret : {n : Nat} → Assignment n → Formula n
  | 0, _ => .falsum
  | _ + 1, s =>
      .neg (.conj (.neg (if s 0 then .neg (.var 0) else .var 0))
        (.neg (liftFormula (avoidSecret (fun i => s i.succ)))))

/-- Constant-`true` formula `¬⊥` on `n` variables. -/
def tautFormula (n : Nat) : Formula n := .neg .falsum

/-- `avoidSecret s` evaluates to `false` on assignment `a` iff `a` matches `s` at every coordinate. -/
theorem avoidSecret_eval {n : Nat} (s a : Assignment n) :
    (avoidSecret s).eval a = false ↔ ∀ i : Fin n, a i = s i := by
  induction n with
  | zero => simp [avoidSecret, Formula.eval]
  | succ n ih =>
      simp only [avoidSecret, Formula.eval, liftFormula_eval, Bool.not_eq_false',
        Bool.and_eq_true, Bool.not_eq_true']
      rw [ih (fun i => s i.succ) (fun i => a i.succ)]
      exact ⟨fun ⟨h0, ht⟩ i => Fin.cases (by cases hs : s 0 <;> cases ha : a 0 <;> simp [Formula.eval, hs, ha] at h0 ⊢) ht i,
        fun hall => ⟨by have h0 := hall 0; cases hs : s 0 <;> simp [Formula.eval, hs, h0], fun i => hall i.succ⟩⟩

/-- Sequentially restrict all `n` variables of `f` along assignment `a`, producing a closed `Formula 0`. -/
def restrictPath : {n : Nat} → Formula n → Assignment n → Formula 0
  | 0, f, _ => f
  | _ + 1, f, a => restrictPath (f.restrict (a 0)) (fun i => a i.succ)

/-- Evaluating the fully restricted `restrictPath f a` equals `f.eval a`. -/
theorem restrictPath_eval {n : Nat} (f : Formula n) (a : Assignment n) :
    (restrictPath f a).eval Fin.elim0 = f.eval a := by
  induction n with
  | zero => simp only [restrictPath]; congr 1; funext i; exact Fin.elim0 i
  | succ n ih => simp only [restrictPath, ih, Formula.eval_restrict]; congr 1; funext i; exact Fin.cases rfl (fun _ => rfl) i

private theorem extend_eta {n} (a : Assignment (n + 1)) : extend (a 0) (fun i => a i.succ) = a :=
  funext fun i => Fin.cases rfl (fun _ => rfl) i

private theorem evalQBF_all_false (qs : List Bool) (hq : ∀ q ∈ qs, q = false) (f : Formula qs.length) :
    evalQBF qs f = true ↔ ∀ a : Assignment qs.length, f.eval a = true := by
  induction qs with
  | nil => exact ⟨fun h a => (funext fun i => Fin.elim0 i : Fin.elim0 = a) ▸ h, fun h => h Fin.elim0⟩
  | cons q qs ih =>
      obtain rfl := hq q (.head _)
      simp only [evalQBF, Bool.and_eq_true, ih fun x hx => hq x (.tail _ hx), Formula.eval_restrict]
      exact ⟨fun ⟨h0, h1⟩ a => by cases ha : a 0 with
          | false => exact (ha ▸ extend_eta a) ▸ h0 (fun i => a i.succ)
          | true => exact (ha ▸ extend_eta a) ▸ h1 (fun i => a i.succ),
        fun h => ⟨fun a => h (extend false a), fun a => h (extend true a)⟩⟩

private theorem evalQBF_all_true (qs : List Bool) (hq : ∀ q ∈ qs, q = true) (f : Formula qs.length) :
    evalQBF qs f = true ↔ ∃ a : Assignment qs.length, f.eval a = true := by
  induction qs with
  | nil => exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨a, ha⟩ => by rw [show a = Fin.elim0 from funext fun i => Fin.elim0 i] at ha; exact ha⟩
  | cons q qs ih =>
      obtain rfl := hq q (.head _)
      simp only [evalQBF, Bool.or_eq_true, ih fun x hx => hq x (.tail _ hx), Formula.eval_restrict]
      exact ⟨fun h => h.elim (fun ⟨a, ha⟩ => ⟨extend false a, ha⟩) fun ⟨a, ha⟩ => ⟨extend true a, ha⟩,
        fun ⟨a, ha⟩ => by cases h0 : a 0 with
          | false => exact Or.inl ⟨fun i => a i.succ, (h0 ▸ extend_eta a).symm ▸ ha⟩
          | true => exact Or.inr ⟨fun i => a i.succ, (h0 ▸ extend_eta a).symm ▸ ha⟩⟩

/-- Positive contrast (`SAT`): any single satisfying leaf certifies an existential `QBF`. -/
theorem sat_one_branch_witness (qs : List Bool) (hq : ∀ q ∈ qs, q = true)
    (f : Formula qs.length) (a : Assignment qs.length) (h : f.eval a = true) :
    evalQBF qs f = true := (evalQBF_all_true qs hq f).mpr ⟨a, h⟩

/-- Fast constant-`true` spoofing candidate. -/
def spoofTrue : BoundedQBFCandidate := fun _ _ => some true

private def assignToNat : {n : Nat} → Assignment n → Nat
  | 0, _ => 0
  | _ + 1, a => (if a 0 then 1 else 0) + 2 * assignToNat (fun i => a i.succ)

private theorem assignToNat_lt {n : Nat} (a : Assignment n) : assignToNat a < 2 ^ n := by
  induction n with
  | zero => simp [assignToNat]
  | succ n ih => have := ih (fun i => a i.succ); rw [assignToNat, Nat.pow_succ]; cases a 0 <;> simp <;> omega

private theorem testBit_assignToNat {n : Nat} (a : Assignment n) (i : Fin n) :
    (assignToNat a).testBit i.val = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero, assignToNat, Nat.testBit_zero]; cases a 0 <;> simp [Nat.add_mod]
      · simp only [Fin.val_succ, assignToNat, Nat.testBit_succ]
        cases h0 : a 0 with
        | false => simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_div_right _ (by decide : 0 < 2)]; exact ih _ j
        | true => simp only [h0, ↓reduceIte]; rw [Nat.add_comm 1, Nat.mul_add_div (by decide : 0 < 2) _ 1]; exact ih _ j

private theorem exists_not_mem_lt (m : Nat) (L : List Nat) (h : L.length < m) : ∃ k < m, k ∉ L := by
  induction m generalizing L with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ m ih =>
      refine if hm : m ∈ L then ?_ else ⟨m, Nat.lt_succ_self m, hm⟩
      have hpos := List.length_pos_of_mem hm
      obtain ⟨k, hk, hkn⟩ := ih (L.erase m) (by rw [List.length_erase_of_mem hm]; clear * - h hpos; omega)
      exact ⟨k, Nat.lt_succ_of_lt hk, fun hmem => hkn ((List.mem_erase_of_ne (Nat.ne_of_lt hk)).mpr hmem)⟩

/-- **Coalition-Spoofing & Universal One-Sided Barrier (`∀` vs. `∃`)**:
For any universal prefix `qs` and any probe list `Q` of `< 2 ^ qs.length` leaves, there exists a
hidden secret `s` such that: `evalQBF qs (avoidSecret s) = false`, `evalQBF qs (tautFormula _) = true`,
both formulas agree on every probed leaf `a ∈ Q`, and any nonempty `spoofTrue` coalition unanimously
outputs `some true` at the root while passing `qbfLocalTest` at every nonempty prefix and every `a ∈ Q`. -/
theorem universal_one_sided_spoofing_barrier (qs : List Bool) (hq : ∀ q ∈ qs, q = false)
    (Q : List (Assignment qs.length)) (hQ : Q.length < 2 ^ qs.length) :
    ∃ s : Assignment qs.length,
      evalQBF qs (avoidSecret s) = false ∧
      evalQBF qs (tautFormula qs.length) = true ∧
      (∀ a ∈ Q, (avoidSecret s).eval a = (tautFormula qs.length).eval a ∧
        qbfLocalTest spoofTrue [] (restrictPath (avoidSecret s) a) = true) ∧
      (∀ (q : Bool) (qs' : List Bool) (g : Formula (q :: qs').length),
        qbfLocalTest spoofTrue (q :: qs') g = true) ∧
      (∀ m : Nat, 0 < m →
        combineQBFCandidates (List.replicate m spoofTrue) qs (avoidSecret s) = some true) := by
  obtain ⟨k, hk_lt, hk_not⟩ := exists_not_mem_lt (2 ^ qs.length) (Q.map assignToNat) (by simpa using hQ)
  let s : Assignment qs.length := fun i => k.testBit i.val
  refine ⟨s, ?_, (evalQBF_all_false qs hq _).mpr fun _ => rfl, ?_, fun q _ _ => by cases q <;> rfl, ?_⟩
  · cases hev : evalQBF qs (avoidSecret s) with | false => rfl | true =>
      exact absurd ((avoidSecret_eval s s).mpr fun _ => rfl) (by rw [(evalQBF_all_false qs hq _).mp hev s]; exact Bool.false_ne_true.symm)
  · intro a ha
    have hnot : ¬ ∀ i : Fin qs.length, a i = s i := fun hall => hk_not <| List.mem_map.mpr ⟨a, ha, Nat.eq_of_testBit_eq fun i => by
      by_cases hi : i < qs.length
      · exact (testBit_assignToNat a ⟨i, hi⟩).trans (hall ⟨i, hi⟩)
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (assignToNat_lt a) (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hk_lt (Nat.pow_le_pow_right (by decide) (by omega)))]⟩
    have hv : (avoidSecret s).eval a = true := by
      cases h : (avoidSecret s).eval a <;> first | rfl | exact False.elim (hnot ((avoidSecret_eval s a).mp h))
    exact ⟨by simpa [tautFormula, Formula.eval] using hv, by simp [qbfLocalTest, spoofTrue, restrictPath_eval, hv]⟩
  · rintro (_ | m) hm; · omega
    have hfl : (List.replicate (m + 1) spoofTrue).filter (fun r => match r qs (avoidSecret s) with | some false => true | _ => false) = [] :=
      List.filter_eq_nil_iff.mpr fun r hr => by rw [(List.mem_replicate.mp hr).2]; exact Bool.false_ne_true
    have htr : (List.replicate (m + 1) spoofTrue).filter (fun r => match r qs (avoidSecret s) with | some true => true | _ => false) =
        spoofTrue :: List.replicate m spoofTrue := by simp [List.replicate_succ, spoofTrue]
    simp only [combineQBFCandidates, hfl, htr, elimTeams, List.length_cons, List.length_nil, Nat.add_zero, elimTeamsFuel]

/-! ## Section 3: `PrenexBounded` (`Π₁⁰`) `PA`/`HA` Certificates for `QBF` (`PSPACE_Q1`–`PSPACE_Q4`)

Scope note: Unrelativized `P` vs `PSPACE` and `OrdinaryPSPACE_Q1`–`OrdinaryPSPACE_Q4`
remain genuinely open mathematical problems; none is assumed or settled unconditionally here. -/

section ArithmeticQBF

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open ArithmeticCoding WordNormalization ArithmeticInput
open ArithmeticMachine ArithmeticEvaluator ArithmeticEvaluationPersistence
open ArithmeticCorrespondence BoundedTranslation ExistentialClockErasure
open WordCertificates StandardRoot LJPropositional
open TranslationErasure ObjectLogic ReadingTranslation
open ConstructivePrenex HeytingKleeneSlash

/-- Clocked `BinaryMachine` candidate viewed as a `BoundedQBFCandidate` on `encodeQBF`. -/
def candidateQBFRun (w : Nat) : BoundedQBFCandidate :=
  fun qs f => CodedClockedFamily.run w (encodeQBF qs f)

/-- `CorrectWithinClock` for `qbfWord` is equivalent to passing `qbfLocalTest` on all encoded QBFs plus returning `some false` on malformed words. -/
theorem correctWithinClock_qbfWord_iff_bellman (w : Nat) :
    ClockedDiagonal.CorrectWithinClock CodedClockedFamily.run qbfWord w ↔
      (∀ qs f, qbfLocalTest (candidateQBFRun w) qs f = true) ∧
        ∀ xs : Word, decodeQBF xs = none → CodedClockedFamily.run w xs = some false := by
  rw [passesQBFLocalTests_iff_correct]
  constructor
  · intro h
    exact ⟨fun qs f => by simpa [candidateQBFRun, qbfWord] using h (encodeQBF qs f),
      fun xs hnone => by simpa [qbfWord, hnone] using h xs⟩
  · rintro ⟨hform, hmal⟩ xs
    rcases hd : decodeQBF xs with _ | ⟨qs, f⟩
    · simpa [qbfWord, hd] using hmal xs hd
    · obtain rfl := decodeQBF_sound hd
      simpa [candidateQBFRun, qbfWord] using hform qs f

open FFL.FirstOrder.Bounding.HierarchySymbol

private theorem op_num_val {V : Type*} [ORingStructure V] (n : Nat) (v : Fin 0 → V) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = ORingStructure.numeral n := by
  rw [show v = ![] from funext fun i => Fin.elim0 i]; simp
private theorem op_add_val {V : Type*} [ORingStructure V] (v : Fin 2 → V) :
    (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val v = v 0 + v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp

local syntax "evalb_simp" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| evalb_simp [$ts,*] $[$loc]?) => `(tactic| simp only [
      $ts,*, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.Fin1.eq_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succ_two_eq_three, Semiformula.val_mkSigma, Semiformula.val_mkPi,
      Semiformula.eval_ex, Semiformula.eval_all, Semiformula.eval_ballLT, Semiformula.eval_bexsLT,
      eval_bexsLTSucc', Semiformula.eval_substs, Semiformula.eval_operator, Rewriting.subst1_bvar0_eq,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg,
      LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_iff,
      LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq, LogicalConnective.Prop.neg_eq,
      LogicalConnective.Prop.arrow_eq, LogicalConnective.Prop.iff_eq,
      Semiterm.val_bvar, Semiterm.val_operator, op_num_val, op_add_val,
      Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_app_two,
      Matrix.cons_app_three, Matrix.cons_app_four, Matrix.cons_app_five, Matrix.cons_app_six,
      Matrix.cons_app_seven, Matrix.cons_app_eight, Language.TermRec.Construction.cons_app_9,
      Defined.iff, Tarski.Structure.Mul.mul, Tarski.Structure.LE.le,
      Tarski.Structure.eq_iff_eq, Tarski.Structure.lt_iff_lt, Tarski.Structure.mem_iff_mem,
      ORingStructure.zero_eq_zero, ORingStructure.one_eq_one, numeral_two_eq_two, numeral_three_eq_three,
      ↓existsAndEq, exists_and_left, exists_eq_left, exists_eq_right_right, true_and, ne_eq] $[$loc]?)

section ModelQBF
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
section
variable {k} {Γ} {f g : (Fin k → V) → V} (a : 𝚺ᴬ₁.DefinableFunction f) (b : 𝚺ᴬ₁.DefinableFunction g)
include a b
private theorem dEq : 𝚺ᴬ₁.Definable fun v => f v = g v := DefinableRel.comp DefinableRel.eq a b
private theorem dLe : (Bounding.HierarchySymbol.mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable fun v => f v ≤ g v := DefinableRel.comp DefinableRel.arithmetic_le a b
private theorem dMem : (Bounding.HierarchySymbol.mk (ℬ := ℬ[<, ℒₒᵣ]) Γ 1).Definable fun v => f v ∈ g v := DefinableRel.comp (P := (· ∈ ·)) (mem_definable' _) a b
private theorem dZn : 𝚺ᴬ₁.DefinableFunction fun v => znth (f v) (g v) := DefinableFunction₂.comp a b
end

/-- Semantic split of normalized HFS word `x` into unary quantifier count `n` and formula HFS word
`formX` (`unary n ++ body`). -/
def SplitQBF (x n formX : V) : Prop :=
  Word formX ∧ 2 * n + 1 ≤ lh (norm x) ∧
  (∀ i < n, znth (norm x) i = 1) ∧ znth (norm x) n = 0 ∧
  lh formX = lh (norm x) - n ∧
  (∀ i < n + 1, znth formX i = znth (norm x) i) ∧
  (∀ j < lh (norm x) - (2 * n + 1), znth formX (n + 1 + j) = znth (norm x) (2 * n + 1 + j))

/-- Bounded `𝚺ᴬ₀` formula defining `SplitQBF x n formX`. -/
def splitQBFDef : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “x n formX. !wordDef formX ∧
    ∃ nx <⁺ x, !normDef nx x ∧
    ∃ l <⁺ 2 * nx, !lhDef l nx ∧
    2 * n + 1 ≤ l ∧
    (∀ i < n, !znthDef 1 nx i) ∧ !znthDef 0 nx n ∧
    ∃ lf <⁺ l, !subDef lf l n ∧ !lhDef lf formX ∧
    (∀ i < n + 1, ∃ b < 2, !znthDef b formX i ∧ !znthDef b nx i) ∧
    (∃ r <⁺ l, !subDef r l (2 * n + 1) ∧
      ∀ j < r, ∃ b < 2, !znthDef b formX (n + 1 + j) ∧ !znthDef b nx (2 * n + 1 + j))”

/-- Semantic evaluation of `splitQBFDef` in any `𝗜𝚺₁` model `V` matches `SplitQBF x n formX`. -/
@[simp] theorem splitQBFDef_eval (x n formX : V) :
    splitQBFDef.val.Evalb ![x, n, formX] ↔ SplitQBF x n formX := by
  evalb_simp [splitQBFDef, SplitQBF, tsub_le_iff_right, le_add_iff_nonneg_right, zero_le, lh_bound]
  constructor
  · rintro ⟨hw, _, h2n, hones, hzero, hlf, hpref, hsuf⟩
    exact ⟨hw, h2n, fun i hi => (hones i hi).symm, hzero.symm, hlf.symm,
      fun i hi => (hpref i hi).2.symm, fun j hj => (hsuf j hj).2.symm⟩
  · rintro ⟨hw, h2n, hones, hzero, hlf, hpref, hsuf⟩
    refine ⟨hw, norm_le x, h2n, fun i hi => (hones i hi).symm, hzero.symm, hlf.symm,
      fun i hi => ⟨(word_norm x).2 i (lt_of_lt_of_le hi (le_trans (by rw [two_mul]; exact add_le_add le_self_add le_rfl) h2n)),
        (hpref i hi).symm⟩,
      fun j hj => ⟨(word_norm x).2 _ (lt_tsub_iff_left.mp hj), (hsuf j hj).symm⟩⟩

instance splitQBF_defined : 𝚺ᴬ₀-Relation₃[V] SplitQBF via splitQBFDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact splitQBFDef_eval _ _ _
instance splitQBF_definable : 𝚺ᴬ₀-Relation₃[V] SplitQBF := splitQBF_defined.to_definable

/-- Predicate asserting that normalized HFS word `x` starts with a valid unary quantifier-count header and at least `n` quantifier bits. -/
def HasQBFHeader (x : V) : Prop :=
  ∃ n ≤ lh (norm x), 2 * n + 1 ≤ lh (norm x) ∧ (∀ i < n, znth (norm x) i = 1) ∧ znth (norm x) n = 0

/-- Bounded `𝚺ᴬ₀` formula defining `HasQBFHeader x`. -/
def hasQBFHeaderDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “x. ∃ nx <⁺ x, !normDef nx x ∧ ∃ l <⁺ 2 * nx, !lhDef l nx ∧
    ∃ n <⁺ l, 2 * n + 1 ≤ l ∧ (∀ i < n, !znthDef 1 nx i) ∧ !znthDef 0 nx n”

/-- Semantic evaluation of `hasQBFHeaderDef` in `V` matches `HasQBFHeader x`. -/
@[simp] theorem hasQBFHeaderDef_eval (x : V) :
    hasQBFHeaderDef.val.Evalb ![x] ↔ HasQBFHeader x := by
  evalb_simp [hasQBFHeaderDef, HasQBFHeader, norm_le x, lh_bound, eq_comm]

private theorem splitQBF_unique {x n₁ n₂ f₁ f₂ : V}
    (h1 : SplitQBF x n₁ f₁) (h2 : SplitQBF x n₂ f₂) : n₁ = n₂ ∧ f₁ = f₂ := by
  rcases h1 with ⟨hw1, h2n1, ho1, hz1, hl1, hp1, hs1⟩
  rcases h2 with ⟨hw2, _, ho2, hz2, hl2, hp2, hs2⟩
  obtain rfl : n₁ = n₂ := lt_trichotomy n₁ n₂ |>.elim (fun h => (_root_.one_ne_zero ((ho2 _ h).symm.trans hz1)).elim)
    (fun h => h.elim id fun h => (_root_.one_ne_zero ((ho1 _ h).symm.trans hz2)).elim)
  refine ⟨rfl, hw1.1.lh_ext hw2.1 (hl1.trans hl2.symm) fun i a b ha hb => ?_⟩
  have hi : i < lh (norm x) - n₁ := hl1 ▸ hw1.1.lt_lh_of_mem ha
  rw [← hw1.1.znth_eq_of_mem ha, ← hw2.1.znth_eq_of_mem hb]
  by_cases hlt : i < n₁ + 1
  · exact (hp1 i hlt).trans (hp2 i hlt).symm
  · let j := i - (n₁ + 1)
    have hij : n₁ + 1 + j = i := add_tsub_cancel_of_le (not_lt.mp hlt)
    have hj : j < lh (norm x) - (2 * n₁ + 1) := lt_tsub_iff_left.mpr <| by
      have h := add_lt_add_right (hij.symm ▸ hi) n₁
      rwa [add_tsub_cancel_of_le (le_trans (by rw [two_mul]; exact le_trans le_self_add (le_add_right le_rfl)) h2n1),
        ← add_assoc n₁ (n₁ + 1) j, ← add_assoc n₁ n₁ 1, ← two_mul] at h
    rw [← hij, hs1 j hj, hs2 j hj]

private theorem splitWord_build (nx n L : V) (hwx : Word nx) (h2n : 2 * n + 1 ≤ lh nx)
    (hL : L = lh nx - n) :
    ∀ m, m ≤ L → ∃ s, Word s ∧ lh s = m ∧
      ∀ i < m, (i < n + 1 ∧ znth s i = znth nx i) ∨ (n + 1 ≤ i ∧ znth s i = znth nx (i + n)) := by
  intro m; induction m using ISigma1.sigma1_succ_induction
  · exact (dLe (.var 0) (.const L)).imp
      ((DefinablePred.comp (P := Word) word_definable.of_zero (.var 0)).and
        ((dEq (DefinableFunction₁.comp (F := lh) (.var 0)) (.var 1)).and
          (Definable.arithmetic_ball_lt (m := 0) (.var 1)
            (((DefinableRel.comp DefinableRel.lt (.var 0) (.const (n + 1))).and
              (dEq (dZn (.var 1) (.var 0)) (dZn (.const nx) (.var 0)))).or
            ((dLe (.const (n + 1)) (.var 0)).and
              (dEq (dZn (.var 1) (.var 0)) (dZn (.const nx) (DefinableFunction₂.comp (F := (· + ·)) (.var 0) (.const n))))))))).exs
  case zero =>
    exact fun _ => ⟨0, word_zero, by simp [emptyset_def],
      fun _ h => False.elim ((not_lt_of_ge (Arithmetic.zero_le _)) h)⟩
  case succ m ih =>
    intro hm
    have hlt_m : m < L := lt_of_lt_of_le (lt_add_one m) hm
    obtain ⟨s, hw, hlen, hbits⟩ := ih (le_of_lt hlt_m)
    let bit := if m < n + 1 then znth nx m else znth nx (m + n)
    have hbit : bit < 2 := by
      dsimp only [bit]
      by_cases h1 : m < n + 1
      · simp only [h1, ↓reduceIte]
        exact hwx.2 m (lt_of_lt_of_le h1 (le_trans (by rw [two_mul]; exact add_le_add le_self_add le_rfl) h2n))
      · simp only [h1, ↓reduceIte]
        exact hwx.2 (m + n) (add_comm n m ▸ lt_tsub_iff_left.mp (hL ▸ hlt_m))
    refine ⟨s ⁀' bit, hw.append hbit, hlen ▸ hw.1.lh_seqCons bit, fun i hi => ?_⟩
    rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hi) with hilt | rfl
    · rw [znth_append_old hw.1 (hlen ▸ hilt)]; exact hbits i hilt
    · rw [← hlen, znth_append_last hw.1]
      by_cases h1 : lh s < n + 1
      · exact Or.inl ⟨h1, by simp only [bit, ← hlen, h1, ↓reduceIte]⟩
      · exact Or.inr ⟨not_lt.mp h1, by simp only [bit, ← hlen, h1, ↓reduceIte]⟩

private theorem splitQBF_exists {x : V} (hh : HasQBFHeader x) :
    ∃ n formX, SplitQBF x n formX := by
  obtain ⟨n, _, h2n, hones, hzero⟩ := hh
  obtain ⟨s, hw, hlen, hbits⟩ := splitWord_build (norm x) n (lh (norm x) - n) (word_norm x) h2n rfl _ le_rfl
  refine ⟨n, s, hw, h2n, hones, hzero, hlen, fun i hi => ?_, fun j hj => ?_⟩
  · have hi' : i < lh (norm x) - n :=
      lt_tsub_iff_left.mpr (lt_of_lt_of_le (by rw [two_mul, add_assoc]; exact add_lt_add_right hi n) h2n)
    exact (hbits i hi').elim And.right fun ⟨hge, _⟩ => False.elim ((not_lt_of_ge hge) hi)
  · have hj' : n + 1 + j < lh (norm x) - n :=
      lt_tsub_iff_left.mpr (by rw [← add_assoc n (n + 1) j, ← add_assoc n n 1, ← two_mul]; exact lt_tsub_iff_left.mp hj)
    exact (hbits (n + 1 + j) hj').elim (fun ⟨hlt, _⟩ => False.elim ((not_lt_of_ge le_self_add) hlt))
      fun ⟨_, he⟩ => by rwa [add_right_comm (n + 1) j n, add_right_comm n 1 n, ← two_mul] at he

/-- Partial bottom-up `QBF` truth-table sequence `T` of length `r + 1` (with `r = n` giving full `QBFTable`). -/
def QBFTablePrefix (x n formX r T : V) : Prop :=
  Seq T ∧ lh T = r + 1 ∧
  (∀ a < Exp.exp n, evalFormulaHFS formX a ≠ 0 ∧ (a ∈ znth T 0 ↔ evalFormulaHFS formX a = 2)) ∧
  ∀ k < r, ∀ a < Exp.exp (n - (k + 1)),
    a ∈ znth T (k + 1) ↔
      ((znth (norm x) (n + 1 + (n - (k + 1))) = 1 ∧ (a ∈ znth T k ∨ (a + Exp.exp (n - (k + 1))) ∈ znth T k)) ∨
       (znth (norm x) (n + 1 + (n - (k + 1))) = 0 ∧ (a ∈ znth T k ∧ (a + Exp.exp (n - (k + 1))) ∈ znth T k)))

/-- `𝚺ᴬ₁` formula defining the partial bottom-up `QBFTablePrefix x n formX r T`. -/
def qbfTablePrefixDef : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “T x n formX r. :Seq T ∧ !lhDef (r + 1) T ∧
    (∃ p0 s0, !expDef p0 n ∧ !znthDef s0 T 0 ∧
      ∀ a < p0, ∃ v < 3, !evalFormulaDef v formX a ∧ v ≠ 0 ∧ ((a ∈ s0 ∧ v = 2) ∨ (a ∉ s0 ∧ v ≠ 2))) ∧
    ∀ k < r, ∃ m h sk sk1 nx qBit,
      !subDef m n (k + 1) ∧ !expDef h m ∧ !znthDef sk T k ∧ !znthDef sk1 T (k + 1) ∧
      !normDef nx x ∧ !znthDef qBit nx (n + 1 + m) ∧
      ∀ a < h,
        ((a ∈ sk1 ∧ ((qBit = 1 ∧ (a ∈ sk ∨ (a + h) ∈ sk)) ∨ (qBit = 0 ∧ (a ∈ sk ∧ (a + h) ∈ sk)))) ∨
         (a ∉ sk1 ∧ ((qBit = 1 ∧ a ∉ sk ∧ (a + h) ∉ sk) ∨ (qBit = 0 ∧ (a ∉ sk ∨ (a + h) ∉ sk)) ∨
           (qBit ≠ 1 ∧ qBit ≠ 0))))”

/-- Semantic evaluation of `qbfTablePrefixDef` in `V` matches `QBFTablePrefix x n formX r T`. -/
@[simp] theorem qbfTablePrefixDef_eval (T x n formX r : V) :
    qbfTablePrefixDef.val.Evalb ![T, x, n, formX, r] ↔ QBFTablePrefix x n formX r T := by
  have hlt3 (a : V) : evalFormulaHFS formX a < 3 := by
    rcases evalFormulaHFS_range formX a with h | h | h <;> rw [h] <;> norm_num
  have hiff0 (P Q : Prop) : (P ∧ Q ∨ ¬P ∧ ¬Q) ↔ (P ↔ Q) := by
    by_cases h : P <;> simp only [h, true_and, false_and, not_true_eq_false, not_false_eq_true, or_false, false_or, true_iff, false_iff]
  have hiff1 (a sk sk1 h qBit : V) :
      (a ∈ sk1 ∧ (qBit = 1 ∧ (a ∈ sk ∨ a + h ∈ sk) ∨ qBit = 0 ∧ a ∈ sk ∧ a + h ∈ sk) ∨
       a ∉ sk1 ∧ (qBit = 1 ∧ a ∉ sk ∧ a + h ∉ sk ∨ qBit = 0 ∧ (a ∉ sk ∨ a + h ∉ sk) ∨ qBit ≠ 1 ∧ qBit ≠ 0)) ↔
      (a ∈ sk1 ↔ qBit = 1 ∧ (a ∈ sk ∨ a + h ∈ sk) ∨ qBit = 0 ∧ a ∈ sk ∧ a + h ∈ sk) := by
    refine Iff.trans (or_congr_right (and_congr_right fun _ => ?_)) (hiff0 _ _)
    by_cases h1 : qBit = 1
    · subst h1; simp only [ne_eq, _root_.one_ne_zero, not_true_eq_false, true_and, false_and, or_false, not_or]
    · by_cases h0 : qBit = 0
      · subst h0; simp only [ne_eq, _root_.zero_ne_one, not_true_eq_false, true_and, false_and, and_false, false_or, or_false, not_and_or]
      · simp only [ne_eq, h1, h0, false_and, or_self, false_or, not_false_eq_true, and_self]
  evalb_simp [qbfTablePrefixDef, QBFTablePrefix, eq_comm]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · exact forall_congr' fun a => imp_congr_right fun _ =>
      ⟨fun ⟨_, hne, hmem⟩ => ⟨hne, (hiff0 _ _).mp hmem⟩, fun ⟨hne, hmem⟩ => ⟨hlt3 a, hne, (hiff0 _ _).mpr hmem⟩⟩
  · exact forall_congr' fun k => imp_congr_right fun _ => forall_congr' fun a => imp_congr_right fun _ => by
      simpa only [eq_comm, ne_eq] using hiff1 a (znth T k) (znth T (k + 1)) (Exp.exp (n - (k + 1))) (znth (norm x) (n + 1 + (n - (k + 1))))

/-- Packed-pair wrapper `QBFTableP T x nf r` unpacking `nf = ⟪n, formX⟫` for `QBFTablePrefix`. -/
def QBFTableP (T x nf r : V) : Prop := QBFTablePrefix x (π₁ nf) (π₂ nf) r T

/-- `𝚺ᴬ₁` formula defining `QBFTableP T x nf r`. -/
def qbfTablePDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “T x nf r. ∃ n formX, !pi₁Def n nf ∧ !pi₂Def formX nf ∧ !qbfTablePrefixDef T x n formX r”

/-- Semantic evaluation of `qbfTablePDef` in `V` matches `QBFTableP T x nf r`. -/
@[simp] theorem qbfTablePDef_eval (T x nf r : V) :
    qbfTablePDef.val.Evalb ![T, x, nf, r] ↔ QBFTableP T x nf r := by
  have hv : (Semiterm.val (L := ℒₒᵣ) (M := V) ![π₂ nf, π₁ nf, T, x, nf, r] Empty.elim ∘ ![#2, #3, #1, #0, #5]) =
      ![T, x, π₁ nf, π₂ nf, r] := by
    funext i; rcases i with ⟨_ | _ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
  evalb_simp [qbfTablePDef, QBFTableP, hv, qbfTablePrefixDef_eval]

instance qbfTableP_defined : 𝚺ᴬ₁-Relation₄[V] QBFTableP via qbfTablePDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_four v]; exact qbfTablePDef_eval _ _ _ _
instance qbfTableP_definable : 𝚺ᴬ₁-Relation₄[V] QBFTableP := qbfTableP_defined.to_definable

/-- Full bottom-up QBF truth-table sequence (`r = n`) for `x, n, formX`. -/
abbrev QBFTable (x n formX T : V) : Prop := QBFTablePrefix x n formX n T

/-- `𝚺ᴬ₁` formula defining full `QBFTable x n formX T`. -/
def qbfTableDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “T x n formX. ∃ r, r = n ∧ !qbfTablePrefixDef T x n formX r”

/-- Semantic evaluation of `qbfTableDef` in `V` matches `QBFTable x n formX T`. -/
@[simp] theorem qbfTableDef_eval (T x n formX : V) :
    qbfTableDef.val.Evalb ![T, x, n, formX] ↔ QBFTable x n formX T := by
  have hv : (Semiterm.val (L := ℒₒᵣ) (M := V) ![n, T, x, n, formX] Empty.elim ∘ ![#1, #2, #3, #4, #0]) =
      ![T, x, n, formX, n] := by
    funext i; rcases i with ⟨_ | _ | _ | _ | _ | _, hi⟩ <;> first | rfl | omega
  evalb_simp [qbfTableDef, QBFTable, hv, qbfTablePrefixDef_eval]

private theorem qbfTable_unique {x n formX T₁ T₂ : V}
    (h1 : QBFTable x n formX T₁) (h2 : QBFTable x n formX T₂) :
    0 ∈ znth T₁ n ↔ 0 ∈ znth T₂ n := by
  suffices ∀ k, k ≤ n → ∃ s₁ s₂ : V, s₁ = znth T₁ k ∧ s₂ = znth T₂ k ∧
      ∀ a < Exp.exp (n - k), (a ∈ s₁ ∧ a ∈ s₂) ∨ (a ∉ s₁ ∧ a ∉ s₂) by
    obtain ⟨_, _, rfl, rfl, h0⟩ := this n le_rfl
    rcases h0 0 (by simp) with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb]
  intro k; induction k using ISigma1.sigma1_succ_induction
  · exact (dLe (.var 0) (.const n)).imp
      ((dEq (.var 1) (dZn (.const T₁) (.var 2))).and
        ((dEq (.var 0) (dZn (.const T₂) (.var 2))).and
          (Definable.arithmetic_ball_lt (m := 0)
            (DefinableFunction₁.comp (F := Exp.exp) (DefinableFunction₂.comp (F := (· - ·)) (.const n) (.var 2)))
            (((dMem (.var 0) (.var 2)).and (dMem (.var 0) (.var 1))).or
              ((Definable.not (Γ := 𝚺) (dMem (Γ := SigmaPiDelta.alt 𝚺) (.var 0) (.var 2))).and
                (Definable.not (Γ := 𝚺) (dMem (Γ := SigmaPiDelta.alt 𝚺) (.var 0) (.var 1)))))))).exs.exs
  case zero =>
    refine fun _ => ⟨znth T₁ 0, znth T₂ 0, rfl, rfl, fun a ha => ?_⟩
    have hiff := (h1.2.2.1 a (Arithmetic.sub_zero n ▸ ha)).2.trans (h2.2.2.1 a (Arithmetic.sub_zero n ▸ ha)).2.symm
    exact by_cases (fun h : a ∈ znth T₁ 0 => Or.inl ⟨h, hiff.mp h⟩) fun h => Or.inr ⟨h, mt hiff.mpr h⟩
  case succ k ih =>
    intro hk
    have hklt : k < n := lt_of_lt_of_le (lt_add_one k) hk
    obtain ⟨_, _, rfl, rfl, ihk⟩ := ih (le_of_lt hklt)
    have hexp : Exp.exp (n - (k + 1)) + Exp.exp (n - (k + 1)) = Exp.exp (n - k) := by
      have hsub : n - (k + 1) + 1 = n - k := by simpa only [_root_.zero_add, _root_.add_zero] using sub_succ_add_succ hklt 0
      rw [← hsub, exp_succ, two_mul]
    have mem_iff {u : V} (hu : u < Exp.exp (n - k)) : u ∈ znth T₁ k ↔ u ∈ znth T₂ k := by
      rcases ihk u hu with ⟨p, q⟩ | ⟨p, q⟩ <;> simp [p, q]
    refine ⟨znth T₁ (k + 1), znth T₂ (k + 1), rfl, rfl, fun a ha => ?_⟩
    have hiff : a ∈ znth T₁ (k + 1) ↔ a ∈ znth T₂ (k + 1) := by
      rw [h1.2.2.2 k hklt a ha, h2.2.2.2 k hklt a ha,
        mem_iff (lt_of_lt_of_le ha (hexp ▸ le_self_add)),
        mem_iff (hexp ▸ add_lt_add_left ha _)]
    exact by_cases (fun h : a ∈ znth T₁ (k + 1) => Or.inl ⟨h, hiff.mp h⟩) fun h => Or.inr ⟨h, mt hiff.mpr h⟩

private theorem qbfStepSet_exists [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (qBit sk h : V) :
    ∃ s' : V, ∀ a < h, a ∈ s' ↔
      (qBit = 1 ∧ (a ∈ sk ∨ (a + h) ∈ sk)) ∨ (qBit = 0 ∧ (a ∈ sk ∧ (a + h) ∈ sk)) := by
  have hm0 := dMem (Γ := 𝚺) (k := 1) (.var 0) (.const sk)
  have hmh := dMem (Γ := 𝚺) (k := 1) (DefinableFunction₂.comp (F := (· + ·)) (.var 0) (.const h)) (.const sk)
  obtain ⟨s', _, hs'⟩ := finset_comprehension₁ (Γ := 𝚺)
    (P := fun a : V => (qBit = 1 ∧ (a ∈ sk ∨ (a + h) ∈ sk)) ∨ (qBit = 0 ∧ (a ∈ sk ∧ (a + h) ∈ sk)))
    ((Definable.const.and (hm0.or hmh)).or (Definable.const.and (hm0.and hmh))) h
  exact ⟨s', hs'⟩

private theorem qbfTable_exists {x n formX : V} (_hs : SplitQBF x n formX)
    (hvalid : ∀ a < Exp.exp n, evalFormulaHFS formX a ≠ 0) :
    ∃ T, QBFTable x n formX T := by
  obtain ⟨s₀, _, hs₀⟩ := finset_comprehension₁ (Γ := 𝚺) (P := fun a : V => evalFormulaHFS formX a = 2)
    (dEq (DefinableFunction₂.comp (F := evalFormulaHFS) (.const formX) (.var 0)) (.const 2)) (Exp.exp n)
  suffices ∀ r, r ≤ n → ∃ T, QBFTableP T x ⟪n, formX⟫ r by
    have h := this n le_rfl; dsimp only [QBFTableP] at h; rwa [pi₁_pair, pi₂_pair] at h
  intro r; induction r using ISigma1.sigma1_succ_induction
  · exact (dLe (.var 0) (.const n)).imp (DefinableRel₄.comp qbfTableP_definable (.var 0) (.const x) (.const ⟪n, formX⟫) (.var 1)).exs
  case zero =>
    have hz : lh (0 : V) = 0 := by simp [emptyset_def, lh_empty]
    exact fun _ => ⟨0 ⁀' s₀, by
      simp only [QBFTableP, pi₁_pair, pi₂_pair, QBFTablePrefix]
      exact ⟨sequence_zero.seqCons s₀, by simpa only [hz] using sequence_zero.lh_seqCons s₀,
        fun a ha => ⟨hvalid a ha, by rw [show znth (0 ⁀' s₀) 0 = s₀ by simpa only [hz] using znth_append_last sequence_zero s₀]; exact hs₀ a ha⟩,
        fun _ h => (not_lt_of_ge (Arithmetic.zero_le _) h).elim⟩⟩
  case succ r ih =>
    intro hr
    have hrlt : r < n := lt_of_lt_of_le (lt_add_one r) hr
    have hprev := ih (le_of_lt hrlt); simp only [QBFTableP, pi₁_pair, pi₂_pair, QBFTablePrefix] at hprev
    obtain ⟨T, hseq, hlen, h0, hsteps⟩ := hprev
    obtain ⟨s', hs'⟩ := qbfStepSet_exists (znth (norm x) (n + 1 + (n - (r + 1)))) (znth T r) (Exp.exp (n - (r + 1)))
    refine ⟨T ⁀' s', ?_⟩
    simp only [QBFTableP, pi₁_pair, pi₂_pair, QBFTablePrefix]
    refine ⟨hseq.seqCons s', hlen ▸ hseq.lh_seqCons s',
      fun a ha => by rw [znth_append_old hseq (hlen ▸ lt_of_le_of_lt (Arithmetic.zero_le r) (lt_add_one r))]; exact h0 a ha,
      fun k hk a ha => ?_⟩
    rcases le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hk) with hkl | rfl
    · have hk1 : k + 1 < lh T := hlen ▸ add_lt_add_left hkl 1
      rw [znth_append_old hseq hk1, znth_append_old hseq (lt_trans (lt_add_one k) hk1)]; exact hsteps k hkl a ha
    · rw [show znth (T ⁀' s') (k + 1) = s' from hlen ▸ znth_append_last hseq s',
        znth_append_old hseq (hlen ▸ lt_add_one k)]; exact hs' a ha

end ModelQBF

/-- Positive `𝚺ᴬ₁` arithmetic definition of `qbfWord` (exists valid split and QBF table with `0 ∈ T_n`). -/
def qbfWordPos : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n formX T t_top, !splitQBFDef x n formX ∧ !qbfTableDef T x n formX ∧
    !znthDef t_top T n ∧ 0 ∈ t_top”

/-- Negative `𝚺ᴬ₁` arithmetic definition of `¬qbfWord` (missing header, malformed body, or `0 ∉ T_n`). -/
def qbfWordNeg : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ¬!hasQBFHeaderDef x ∨
    ∃ n formX, !splitQBFDef x n formX ∧
      ((∃ p a, !expDef p n ∧ a < p ∧ !evalFormulaDef 0 formX a) ∨
       (∃ T t_top, !qbfTableDef T x n formX ∧ !znthDef t_top T n ∧ 0 ∉ t_top))”

/-- Canonical arithmetic semisentence `qbfWordDef` defining `qbfWord` inside arithmetic. -/
def qbfWordDef : ArithmeticSemisentence 1 := qbfWordPos.val

/-- Equivalent `𝚷ᴬ₁` presentation `qbfWordPi := ¬qbfWordNeg` of `qbfWordDef`. -/
def qbfWordPi : 𝚷ᴬ₁.Semisentence 1 := .mkPi “x. ¬!qbfWordNeg.val x”

section ModelQBFProps
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Semantic evaluation of `qbfWordPos` in any `𝗜𝚺₁` model `V`. -/
theorem qbfWordPos_eval (x : V) :
    qbfWordPos.val.Evalb ![x] ↔ ∃ n formX T, SplitQBF x n formX ∧ QBFTable x n formX T ∧ 0 ∈ znth T n := by
  evalb_simp [qbfWordPos, qbfTableDef_eval]

/-- In any `𝗜𝚺₁` model `V`, `qbfWordNeg` holds iff `qbfWordPos` fails. -/
@[simp] theorem qbfWordNeg_eval (x : V) :
    qbfWordNeg.val.Evalb ![x] ↔ ¬ qbfWordPos.val.Evalb ![x] := by
  rw [qbfWordPos_eval]
  have hneg : qbfWordNeg.val.Evalb ![x] ↔ ¬ HasQBFHeader x ∨
      ∃ n formX, SplitQBF x n formX ∧
        ((∃ a < Exp.exp n, evalFormulaHFS formX a = 0) ∨
         (∃ T, QBFTable x n formX T ∧ 0 ∉ znth T n)) := by
    evalb_simp [qbfWordNeg, hasQBFHeaderDef_eval, qbfTableDef_eval, eq_comm]
  rw [hneg]
  constructor
  · rintro (hno | ⟨n₂, f₂, hs₂, ⟨a, ha, h0⟩ | ⟨T₂, hT₂, hnot⟩⟩) ⟨n₁, f₁, T₁, hs₁, hT₁, hmem⟩
    · have hle : n₁ ≤ lh (norm x) := le_trans (by rw [two_mul]; exact le_trans le_self_add (le_add_right le_rfl)) hs₁.2.1
      exact hno ⟨n₁, hle, hs₁.2.1, hs₁.2.2.1, hs₁.2.2.2.1⟩
    · obtain ⟨rfl, rfl⟩ := splitQBF_unique hs₁ hs₂
      exact (hT₁.2.2.1 a ha).1 h0
    · obtain ⟨rfl, rfl⟩ := splitQBF_unique hs₁ hs₂
      exact hnot ((qbfTable_unique hT₁ hT₂).mp hmem)
  · intro hn
    refine by_cases (fun (hh : HasQBFHeader x) => Or.inr ?_) Or.inl
    obtain ⟨n, formX, hs⟩ := splitQBF_exists hh
    refine ⟨n, formX, hs, ?_⟩
    by_cases hbad : ∃ a < Exp.exp n, evalFormulaHFS formX a = 0
    · exact Or.inl hbad
    · push Not at hbad; obtain ⟨T, hT⟩ := qbfTable_exists hs hbad
      exact Or.inr ⟨T, hT, fun hmem => hn ⟨n, formX, T, hs, hT, hmem⟩⟩

/-- `qbfWordDef` is invariant under HFS word normalization `norm x`. -/
@[simp] theorem qbfWordDef_norm (x : V) :
    qbfWordDef.Evalb ![norm x] ↔ qbfWordDef.Evalb ![x] := by
  have hs (n formX : V) : SplitQBF (norm x) n formX ↔ SplitQBF x n formX := by
    simp only [SplitQBF, norm_idempotent]
  have ht (n formX T : V) : QBFTable (norm x) n formX T ↔ QBFTable x n formX T := by
    simp only [QBFTable, QBFTablePrefix, norm_idempotent]
  simp only [qbfWordDef, qbfWordPos_eval, hs, ht]

end ModelQBFProps

/-- `𝗜𝚺₁` proves that `qbfWordDef` is `Δ₁` (equivalent to both `qbfWordPos` and `qbfWordPi`). -/
theorem isigma1_qbfWord_delta1 : 𝗜𝚺₁ ⊢ ∀¹
    ((qbfWordDef 🡘 qbfWordPos.val) ⋏ (qbfWordDef 🡘 qbfWordPi.val)) := by
  apply complete.{0} 𝗜𝚺₁ _; intro M _ _
  evalb_simp [models_iff, qbfWordPi]
  intro x; change (qbfWordDef.Evalb ![x] ↔ qbfWordPos.val.Evalb ![x]) ∧ (qbfWordDef.Evalb ![x] ↔ ¬qbfWordNeg.val.Evalb ![x])
  exact ⟨Iff.rfl, by rw [qbfWordDef, qbfWordNeg_eval, not_not]⟩

@[simp] private theorem sub_nat_eq (a b : Nat) :
    @HSub.hSub Nat Nat Nat (@instHSub Nat instSub_foundation) a b =
      @HSub.hSub Nat Nat Nat (@instHSub Nat instSubNat) a b :=
  ((Arithmetic.sub_eq_iff (V := Nat)).mpr
    ⟨fun h => by
       cases Nat.lt_or_ge a b with
       | inl hlt => rcases h with rfl | hgt; exact (Nat.lt_irrefl _ hlt).elim; exact (Nat.lt_asymm hlt hgt).elim
       | inr hge => exact (Nat.add_sub_of_le hge).symm,
     fun h => Nat.sub_eq_zero_of_le (Nat.le_of_lt (show a < b from h))⟩).symm

@[simp] private theorem foundation_le_iff_nat_le (a b : Nat) :
    @LE.le Nat instLE_foundation a b ↔ @LE.le Nat instLENat a b :=
  (Arithmetic.le_def (M := Nat)).trans
    ⟨fun | Or.inl h => Nat.le_of_eq h | Or.inr h => Nat.le_of_lt h, Nat.eq_or_lt_of_le⟩

open List in
private theorem splitQBF_nat_iff (xs : Word) (n formX : Nat) :
    SplitQBF (V := Nat) (encodeWord xs) n formX ↔
      ∃ tail, parseUnary xs = some (n, tail) ∧ n ≤ tail.length ∧
        formX = encodeWord (V := Nat) (unary n ++ tail.drop n) := by
  have hnorm : norm (encodeWord (V := Nat) xs) = encodeWord (V := Nat) xs := norm_encodeWord xs
  have hlen (w : Word) : (lh (encodeWord (V := Nat) w) : Nat) = w.length := by
    simpa [HFSWordTable.encodeWordNat_eq] using encodeWord_length (V := Nat) w
  have hzn (w : Word) (i : Nat) (hi : i < w.length) :
      (znth (encodeWord (V := Nat) w) i : Nat) = if w[i] then 1 else 0 :=
    HFSWordTable.encodeWordNat_eq w ▸ HFSWordTable.znth_encodeWordNat w hi
  have hul : (unary n).length = n + 1 := unary_length n
  have hgetL {a b c : Word} (hab : c = a ++ b) (i : Nat) (hi : i < a.length) :
      c[i]'(hab ▸ Nat.lt_of_lt_of_le hi (length_append ▸ Nat.le_add_right _ _)) = a[i] := by subst hab; exact getElem_append_left hi
  have hgetR {a b c : Word} (hab : c = a ++ b) (i : Nat) (hlo : a.length ≤ i) (hi : i < c.length) :
      c[i] = b[i - a.length]'(by rw [hab, length_append] at hi; clear * - hlo hi; omega) := by subst hab; exact getElem_append_right hlo
  constructor
  · rintro ⟨hw, h2n, hones, hzero, hlf, hpref, hsuf⟩
    rw [hnorm] at h2n hones hzero hlf hpref hsuf
    rw [hlen xs] at h2n hlf hsuf
    rw [sub_nat_eq] at hlf hsuf
    rw [@two_mul Nat instCommSemiring_foundation.toNonAssocSemiring] at h2n hsuf
    rw [foundation_le_iff_nat_le] at h2n
    have hn_lt : n < xs.length := by clear * - h2n; omega
    have hpre_ones : xs.take n = replicate n true := by
      refine ext_getElem (by rw [length_take, length_replicate]; clear * - hn_lt; omega) fun i _ hi2 => ?_
      have hi : i < n := (length_replicate (a := true) (n := n)) ▸ hi2
      have hlt : i < xs.length := Nat.lt_trans hi hn_lt
      have hz := hones i hi; rw [hzn xs i hlt] at hz; rw [getElem_take, getElem_replicate]
      cases hx : xs[i]'hlt with | true => rfl | false => rw [hx] at hz; cases hz
    have hbit_n : xs[n]'hn_lt = false := by
      have hz := hzero; rw [hzn xs n hn_lt] at hz
      cases hx : xs[n]'hn_lt with | false => rfl | true => rw [hx] at hz; cases hz
    have hxs_eq : xs = unary n ++ xs.drop (n + 1) := by
      conv_lhs => rw [← take_append_drop n xs, hpre_ones, drop_eq_getElem_cons hn_lt, hbit_n]
      simp only [unary, append_assoc, singleton_append]
    refine ⟨xs.drop (n + 1), by conv_lhs => rw [hxs_eq]; exact parseUnary_append n _, by rw [length_drop]; clear * - h2n; omega, ?_⟩
    set target := unary n ++ (xs.drop (n + 1)).drop n
    have htlen : target.length = xs.length - n := by simp only [target, length_append, hul, length_drop]; clear * - h2n; omega
    have htw : Word (encodeWord (V := Nat) target) := encodeWord_word target
    apply hw.1.lh_ext htw.1 (hlf.trans (htlen.symm.trans (hlen target).symm))
    intro i a b ha hb
    have hi : i < xs.length - n := hlf ▸ hw.1.lt_lh_of_mem ha
    rw [← hw.1.znth_eq_of_mem ha, ← htw.1.znth_eq_of_mem hb, hzn target i (htlen.symm ▸ hi)]
    by_cases hilt : i < n + 1
    · rw [hpref i hilt, hzn xs i (by clear * - hilt h2n; omega),
        hgetL (a := unary n) (b := (xs.drop (n + 1)).drop n) rfl i (hul.symm ▸ hilt), ← hgetL hxs_eq i (hul.symm ▸ hilt)]
    · let j := i - (n + 1)
      have hij : n + 1 + j = i := Nat.add_sub_cancel' (Nat.le_of_not_lt hilt)
      have hsf := hsuf j (by clear * - hi hilt h2n; omega); rw [hij] at hsf
      rw [hsf, hzn xs (n + n + 1 + j) (by clear * - hi hilt h2n; omega)]
      have h1 := hgetR (a := unary n) (b := (xs.drop (n + 1)).drop n) (c := target) rfl i (hul ▸ Nat.le_of_not_lt hilt) (htlen ▸ hi)
      simp only [hul, getElem_drop] at h1
      simp only [h1, show n + 1 + (n + (i - (n + 1))) = n + n + 1 + j by clear * - hilt; omega]
  · rintro ⟨tail, hp, hle, rfl⟩
    have hxs := parseUnary_sound hp
    have hlen_xs : xs.length = n + 1 + tail.length := by rw [hxs, length_append, hul]
    set target := unary n ++ tail.drop n
    have htlen : target.length = xs.length - n := by simp only [target, length_append, hul, length_drop]; clear * - hlen_xs hle; omega
    have hxs' : xs = replicate n true ++ (false :: tail) := by rwa [unary, append_assoc, singleton_append] at hxs
    simp only [SplitQBF, hnorm, hlen xs, sub_nat_eq, @two_mul Nat instCommSemiring_foundation.toNonAssocSemiring, foundation_le_iff_nat_le]
    have h2n : n + n + 1 ≤ xs.length := by clear * - hlen_xs hle; omega
    refine ⟨encodeWord_word target, h2n, fun i hi => ?_, ?_, (hlen target).trans htlen, fun i hi => ?_, fun j hj => ?_⟩
    · rw [hzn xs i (by clear * - hi h2n; omega), hgetL hxs' i (length_replicate ▸ hi), getElem_replicate]; rfl
    · rw [hzn xs n (by clear * - h2n; omega)]
      have h1 := hgetR hxs' n (by rw [length_replicate]) (by clear * - h2n; omega)
      simp only [length_replicate, Nat.sub_self, getElem_cons_zero] at h1; rw [h1]; rfl
    · rw [hzn target i (by clear * - hi htlen h2n; omega), hzn xs i (by clear * - hi h2n; omega),
        hgetL (a := unary n) (b := tail.drop n) rfl i (hul.symm ▸ hi), ← hgetL hxs i (hul.symm ▸ hi)]
    · rw [hzn target (n + 1 + j) (by clear * - hj htlen h2n; omega), hzn xs (n + n + 1 + j) (by clear * - hj h2n; omega)]
      have h1 := hgetR (a := unary n) (b := tail.drop n) (c := target) rfl (n + 1 + j) (hul ▸ Nat.le_add_right _ j) (by clear * - hj htlen h2n; omega)
      have h2 := hgetR hxs (n + n + 1 + j) (by rw [hul]; clear * -; omega) (by clear * - hj h2n; omega)
      simp only [hul, Nat.add_sub_cancel_left, getElem_drop] at h1 h2
      simp only [h1, h2, show n + n + 1 + j - (n + 1) = n + j by clear * -; omega]

/-- On standard `ℕ`, `qbfWordDef` evaluated at `encodeWord xs` matches `qbfWord xs = true`. -/
@[simp] theorem qbfWordDef_encodeWord (xs : Word) :
    qbfWordDef.Evalb (M := Nat) ![encodeWord xs] ↔ qbfWord xs = true := by
  rw [← qbfWordFast_eq_qbfWord, qbfWordDef, qbfWordPos_eval]
  unfold qbfWordFast
  cases hp : parseUnary xs with
  | none =>
      simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
      intro n fX _ hs _ _; obtain ⟨_, hp', _, _⟩ := (splitQBF_nat_iff xs n fX).mp hs
      rw [hp] at hp'; cases hp'
  | some p =>
      rcases p with ⟨n, tail⟩
      by_cases hle : n ≤ tail.length
      · simp only [hle, ↓reduceIte]
        set formW := unary n ++ tail.drop n
        have hsplit : SplitQBF (V := Nat) (encodeWord xs) n (encodeWord formW) :=
          (splitQBF_nat_iff xs n (encodeWord formW)).mpr ⟨tail, hp, hle, rfl⟩
        have hev_nat (a : Nat) : evalFormulaHFS (V := Nat) (encodeWord formW) a =
            Encodable.encode (evalFormulaNat formW a) :=
          evalFormulaHFS_encodeWord formW a
        cases hev0 : evalFormulaNat formW 0 with
        | none =>
            simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
            intro n' fX T hs hT _
            obtain ⟨rfl, rfl⟩ := splitQBF_unique hs hsplit
            have h0 := (hT.2.2.1 0 (by simp [exp_nat_eq_two_pow])).1
            rw [hev_nat 0, hev0] at h0; exact h0 rfl
        | some b0 =>
            have hsome : ∀ a : Nat, evalFormulaNat formW a ≠ none := by
              rw [evalFormulaNat_eq] at hev0
              cases hd : decodeFormula formW with
              | none => rw [hd] at hev0; cases hev0
              | some _ => intro a; rw [evalFormulaNat_eq, hd]; exact Option.some_ne_none _
            have hvalid : ∀ a < Exp.exp (n : Nat), evalFormulaHFS (V := Nat) (encodeWord formW) a ≠ 0 := fun a _ => by
              rw [hev_nat a]; cases h : evalFormulaNat formW a with
              | none => exact False.elim (hsome a h) | some b => cases b <;> decide
            obtain ⟨T₀, hT₀⟩ := qbfTable_exists hsplit hvalid
            let qs := tail.take n
            let base := (List.range (2 ^ n)).map fun j => (evalFormulaNat formW j).getD false
            have hqs_len : qs.length = n := by rw [List.length_take, Nat.min_eq_left hle]
            have hlen_fold : ∀ (qs' : List Bool) (t : List Bool), t.length = 2 ^ n →
                qs'.length ≤ n → (qs'.foldr qbfLayer t).length = 2 ^ (n - qs'.length) := by
              intro qs'; induction qs' with
              | nil => intro t ht _; exact ht
              | cons q qs' ih =>
                  intro t ht hle'
                  rw [List.foldr_cons]; change ((List.range ((qs'.foldr qbfLayer t).length / 2)).map _).length = _
                  rw [List.length_map, List.length_range, ih t ht (Nat.le_of_succ_le hle'),
                    show n - qs'.length = (n - (q :: qs').length) + 1 by rw [List.length_cons] at hle' ⊢; omega,
                    Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
            have hxs := parseUnary_sound hp
            have htable_eq : ∀ k ≤ n, ∀ a < 2 ^ (n - k),
                ((a : Nat) ∈ (znth T₀ k : Nat)) ↔
                ((qs.drop (n - k)).foldr qbfLayer base).getD a false = true := by
              intro k; induction k with
              | zero =>
                  intro _ a ha
                  have ha0 : a < 2 ^ n := Nat.sub_zero n ▸ ha
                  simp only [Nat.sub_zero, List.drop_eq_nil_of_le (Nat.le_of_eq hqs_len), List.foldr_nil, base,
                    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha0, Option.map_some, Option.getD_some]
                  rw [(hT₀.2.2.1 a (exp_nat_eq_two_pow n ▸ ha0)).2, hev_nat a]
                  cases h : evalFormulaNat formW a with
                  | none => exact False.elim (hsome a h) | some b => cases b <;> decide
              | succ k ih =>
                  intro hk a ha
                  have hklt : k < n := hk
                  let m := n - (k + 1)
                  have ha' : a < 2 ^ m := ha
                  have hm_lt : m < qs.length := by omega
                  have hsub1 : n - k = m + 1 := by omega
                  rw [hT₀.2.2.2 k hklt a (by rw [sub_nat_eq, exp_nat_eq_two_pow]; exact ha')]
                  simp only [m, sub_nat_eq, List.drop_eq_getElem_cons hm_lt, List.foldr_cons]
                  set prev := (qs.drop (m + 1)).foldr qbfLayer base
                  have hhalf : prev.length / 2 = 2 ^ m := by
                    have hdl : (qs.drop (m + 1)).length = n - (m + 1) := by rw [List.length_drop, hqs_len]
                    have hpl := hlen_fold (qs.drop (m + 1)) base (by rw [List.length_map, List.length_range]) (by omega)
                    rw [hdl, show n - (n - (m + 1)) = m + 1 by omega] at hpl
                    rw [hpl, Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
                  have hqbit : (znth (norm (encodeWord (V := Nat) xs)) (n + 1 + m) : Nat) = if qs[m] then 1 else 0 := by
                    have hix : n + 1 + m < xs.length := by rw [hxs, List.length_append, unary_length]; omega
                    rw [norm_encodeWord, ← HFSWordTable.encodeWordNat_eq xs, HFSWordTable.znth_encodeWordNat xs hix]
                    have hget : xs[n + 1 + m] = qs[m] := Option.some.inj <| by
                      rw [← List.getElem?_eq_getElem hix, ← List.getElem?_eq_getElem hm_lt, hxs,
                        List.getElem?_append_right (by rw [unary_length]; exact Nat.le_add_right _ _),
                        unary_length, Nat.add_sub_cancel_left]
                      dsimp only [qs]; exact (List.getElem?_take_of_lt (by omega : m < n)).symm
                    rw [hget]
                  have ih1 := hsub1 ▸ ih (Nat.le_of_succ_le hk) a (by rw [hsub1, Nat.pow_succ]; clear * - ha'; omega)
                  have ih2 := hsub1 ▸ ih (Nat.le_of_succ_le hk) (a + 2 ^ m) (by rw [hsub1, Nat.pow_succ]; clear * - ha'; omega)
                  rw [exp_nat_eq_two_pow, ih1, ih2, hqbit]
                  simp only [qbfLayer, hhalf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ha', Option.map_some, Option.getD_some]
                  cases qs[m] <;> simp only [prev, ↓reduceIte, Bool.false_eq_true, Nat.one_ne_zero,
                    Nat.zero_ne_one, eq_self_iff_true, true_and, false_and, or_false, false_or, Bool.or_eq_true, Bool.and_eq_true]
            have h0 := htable_eq n le_rfl 0 (by rw [Nat.sub_self]; decide)
            simp only [Nat.sub_self, List.drop_zero] at h0
            exact ⟨fun ⟨n', fX, T, hs, hT, hmem⟩ => by
                obtain ⟨rfl, rfl⟩ := splitQBF_unique hs hsplit; exact h0.mp ((qbfTable_unique hT hT₀).mp hmem),
              fun htrue => ⟨n, encodeWord formW, T₀, hsplit, hT₀, h0.mpr htrue⟩⟩
      · simp only [hle, ↓reduceIte, Bool.false_eq_true, iff_false, not_exists, not_and]
        intro n' fX _ hs _ _
        obtain ⟨tail', hp', hle', _⟩ := (splitQBF_nat_iff xs n' fX).mp hs
        rw [hp] at hp'; cases hp'; exact hle hle'

/-- On arbitrary `m : Nat`, `qbfWordDef` matches `qbfWord` on the unranked normalized word of `m`. -/
theorem qbfWordDef_nat (m : Nat) :
    qbfWordDef.Evalb (M := Nat) ![m] ↔
      qbfWord (HFSWordTable.wordUnrank (HFSWordTable.wordRankHFS (V := Nat) m)) = true := by
  rw [← qbfWordDef_norm, norm_nat_eq_encodeWord, qbfWordDef_encodeWord]

/-! ### Choice-Free `PrenexBounded` (`Π₁⁰`) QBF Certificate, `qbfPsi`, and `OrdinaryPSPACE_Q1`–`Q4` -/

/-- Unnormalized `LanguageTransport.certificate` for `qbfWordDef`. -/
def qbfCertRaw : ArithmeticSemisentence 1 :=
  LanguageTransport.certificate relation qbfWordDef

/-- Explicit `𝚷ᴬ₁` certificate formula asserting that clocked candidate `w` agrees with `qbfWord` on every input `x`. -/
def qbfCertPi : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x z, ¬!satEvalRunDef.val z w x ∨
    ((z = 2 ∧ ¬!qbfWordNeg.val x) ∨ (z = 1 ∧ ¬!qbfWordPos.val x))”

/-- Choice-free `Bounded` matrix produced syntactically by `ConstructivePrenex.collectPi1`. -/
def qbfBoundedMatrix : ArithmeticSemisentence 2 :=
  ConstructivePrenex.collectPi1 qbfCertPi.val

/-- Choice-free literal `PrenexBounded` (`Π₁⁰`) `QBF` solver certificate for `w = ⟪e, ⟪c, k⟫⟫`. -/
def qbfCert : ArithmeticSemisentence 1 := ∀¹ qbfBoundedMatrix

/-- Existential arithmetic sentence `∃¹ qbfCert` expressing `qbfWord ∈ P` (`P = PSPACE`). -/
def qbfExists : ArithmeticSentence := ∃¹ qbfCert

/-- Syntactic `Bounded` proof for `qbfBoundedMatrix`. -/
theorem qbfBoundedMatrix_supported : Bounded qbfBoundedMatrix :=
  ConstructivePrenex.collectPi1_bounded qbfCertPi.pi_prop

/-- Syntactic `PrenexBounded` (`Π₁`) proof for `qbfCert`. -/
theorem qbfCert_supported : PrenexBounded qbfCert :=
  ConstructivePrenex.collectPi1_prenexBounded qbfCertPi.pi_prop

private theorem open_closure {m : Nat} {φ : ArithmeticSemisentence m} (h : φ.Open) :
    ℬ[<, ℒₒᵣ].Closure φ := by
  induction φ with
  | verum => exact .verum _
  | falsum => exact .falsum _
  | rel r _ => exact .rel r _
  | nrel r _ => exact .nrel r _
  | and _ _ i1 i2 => obtain ⟨h1, h2⟩ := Nat.max_eq_zero_iff.mp h; exact (i1 h1).and (i2 h2)
  | or _ _ i1 i2 => obtain ⟨h1, h2⟩ := Nat.max_eq_zero_iff.mp h; exact (i1 h1).or (i2 h2)
  | all _ _ => exact False.elim (Nat.succ_ne_zero _ h)
  | exs _ _ => exact False.elim (Nat.succ_ne_zero _ h)

private theorem bounded_closure {m : Nat} {φ : ArithmeticSemisentence m}
    (hb : Bounded φ) : ℬ[<, ℒₒᵣ].Closure φ := by
  induction hb with
  | matrix h => exact open_closure h
  | and _ _ i1 i2 => exact i1.and i2
  | or _ _ i1 i2 => exact i1.or i2
  | ball _ i => exact .ball rfl (Rew.bShift_positive _) i
  | bex _ i => exact .bexs rfl (Rew.bShift_positive _) i

/-- Arithmetic hierarchy classification: `qbfCert` is syntactically `Π₁`. -/
theorem qbfCert_pi1 : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 qbfCert :=
  .all (.bounded _ _ _ (bounded_closure qbfBoundedMatrix_supported))

/-- `𝗜𝚺₁` proves pointwise equivalence between `qbfCertRaw` and the normalized `qbfCert`. -/
theorem isigma1_qbfCert_equiv : 𝗜𝚺₁ ⊢ ∀¹ (qbfCertRaw 🡘 qbfCert) := by
  have hpi : 𝗜𝚺₁ ⊢ ∀¹ (qbfCertPi.val 🡘 qbfCert) :=
    ConstructivePrenex.collectPi1_provable_iSigma1 qbfCertPi.pi_prop
  apply complete.{0} 𝗜𝚺₁ _; intro M _ _
  have hs := Theory.Proof.sound hpi (inferInstance : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  evalb_simp [models_iff, Matrix.constant_eq_singleton] at hs ⊢
  intro w; change qbfCertRaw.Evalb ![w] ↔ qbfCert.Evalb ![w]; rw [← (show qbfCertPi.val.Evalb ![w] ↔ qbfCert.Evalb ![w] from hs w)]
  have hpi_eval : qbfCertPi.val.Evalb ![w] ↔
      ∀ x : M, (evaluate (program w) x (clock w x) = 2 ∧ qbfWordDef.Evalb ![x]) ∨
        (evaluate (program w) x (clock w x) = 1 ∧ ¬ qbfWordDef.Evalb ![x]) := by
    evalb_simp [qbfCertPi, satEvalRunDef, Matrix.constant_eq_singleton,
      qbfWordNeg_eval, qbfWordDef, or_iff_not_imp_left, not_not, forall_eq]
  have hraw_eval : qbfCertRaw.Evalb ![w] ↔
      ∀ x : M, (qbfWordDef.Evalb ![x] → evaluate (program w) x (clock w x) = 2) ∧
        (¬ qbfWordDef.Evalb ![x] → evaluate (program w) x (clock w x) = 1) := by
    simp only [qbfCertRaw, certificate_eval, relation_eval, zero_lt_two, one_lt_two, zero_add, one_add_one_eq_two, true_and]
  rw [hraw_eval, hpi_eval]
  refine forall_congr' fun x => ?_
  by_cases hq : qbfWordDef.Evalb ![x] <;>
    simp only [hq, true_implies, false_implies, not_true_eq_false, not_false_eq_true, true_and, and_true, and_false, or_false, false_or]

/-- `Peano` proves pointwise equivalence between `qbfCertRaw` and `qbfCert`. -/
theorem pa_qbfCert_equiv : Peano ⊢ ∀¹ (qbfCertRaw 🡘 qbfCert) :=
  Entailment.WeakerThan.pbl isigma1_qbfCert_equiv

/-- On standard `ℕ`, `qbfCert` holds at `w` iff `CodedClockedFamily.run w` decides `qbfWord` on all binary words. -/
theorem qbfCert_nat_iff (w : Nat) :
    qbfCert.Evalb (M := Nat) ![w] ↔
      ∀ xs : Word, CodedClockedFamily.run w xs = some (qbfWord xs) := by
  have he := Theory.Proof.sound pa_qbfCert_equiv (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at he
  rw [← he w]; simp only [qbfCertRaw, certificate_eval]
  constructor
  · intro h xs
    cases hq : qbfWord xs <;>
      [exact (relation_run w xs false).mp ((h (encodeWord xs)).2 (by simp [hq]));
       exact (relation_run w xs true).mp ((h (encodeWord xs)).1 (by simp [hq]))]
  · intro h m
    set xs := HFSWordTable.wordUnrank (HFSWordTable.wordRankHFS (V := Nat) m)
    rw [← qbfWordDef_norm, ← relation_norm w m 1, ← relation_norm w m 0, norm_nat_eq_encodeWord m, qbfWordDef_encodeWord]
    cases hq : qbfWord xs <;>
      [exact ⟨fun ht => by simp [hq] at ht, fun _ => (relation_run w xs false).mpr (hq ▸ h xs)⟩;
       exact ⟨fun _ => (relation_run w xs true).mpr (hq ▸ h xs), fun hf => False.elim (hf rfl)⟩]

/-- Bellman local-test equivalence for the `PrenexBounded` arithmetic certificate `qbfCert` on `ℕ`. -/
theorem qbfCert_nat_iff_bellman (w : Nat) :
    qbfCert.Evalb (M := Nat) ![w] ↔
      (∀ qs f, qbfLocalTest (candidateQBFRun w) qs f = true) ∧
        ∀ xs : Word, decodeQBF xs = none → CodedClockedFamily.run w xs = some false :=
  (qbfCert_nat_iff w).trans (correctWithinClock_qbfWord_iff_bellman w)

/-- Standard-model equivalence: `SATCertificate.InP qbfWord` holds iff `qbfExists` is true in `ℕ`. -/
theorem inP_qbfWord_iff_qbfExists :
    SATCertificate.InP qbfWord ↔ qbfExists.Evalb (M := Nat) ![] := by
  have hex : qbfExists.Evalb (M := Nat) ![] ↔ ∃ w : Nat, qbfCert.Evalb (M := Nat) ![w] := by
    rw [qbfExists, Semiformula.Evalb, Semiformula.eval_ex]
  rw [SATCertificate.InP, hex]
  exact ⟨fun ⟨p, c, k, hp⟩ => ⟨CodedClockedFamily.index (Encodable.encode p) c k,
      (qbfCert_nat_iff _).mpr fun xs => by simpa [CodedClockedFamily.run_index, BinaryMachine.evalCode] using hp xs⟩,
    fun ⟨w, hw⟩ => ⟨BinaryMachine.decodeProgram w.unpair.1, w.unpair.2.unpair.1, w.unpair.2.unpair.2,
      fun xs => by
        have h := (qbfCert_nat_iff w).mp hw xs
        dsimp only [CodedClockedFamily.run, ClockedDiagonal.withClocks,
          ClockedDiagonal.suppliedClock, BinaryMachine.evalCode, CodedClockedFamily.enumerate] at h
        exact h⟩⟩

/-- Arithmetic formula asserting that machine code `e` eventually halts with the correct `qbfWordDef` answer on every `x`. -/
def qbfCorrect : ArithmeticSemisentence 1 :=
  “e. ∀ x, (!qbfWordDef x → ∃ t, !evaluateDef.val 2 e x t) ∧
    (¬!qbfWordDef x → ∃ t, !evaluateDef.val 1 e x t)”

/-- Arithmetic formula asserting that machine code `e` admits some polynomial clock `(c, k)` halting on every `x`. -/
def qbfPolytime : ArithmeticSemisentence 1 :=
  “e. ∃ c k w, !packDef.val w e c k ∧ ∀ x, (!relation w x 0 ∨ !relation w x 1)”

/-- Unnormalized arithmetic formula asserting `e` packs with some polynomial clock `(c, k)` into a valid `qbfCertRaw` code `w`. -/
def qbfRawCert : ArithmeticSemisentence 1 :=
  “e. ∃ c k w, !packDef.val w e c k ∧ !qbfCertRaw w”

/-- Explicit `𝚷ᴬ₁` matrix expressing that every packing `w` of `(e, c, k)` satisfies `qbfCertPi`. -/
def qbfPsiPi : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “k c e. ∀ w, ¬!packDef.val w e c k ∨ !qbfCertPi.val w”

/-- Choice-free `PrenexBounded` (`Π₁`) matrix obtained by `ConstructivePrenex.collectPi1` on `qbfPsiPi`. -/
def qbfPsiMatrix : ArithmeticSemisentence 3 := ∀¹ (ConstructivePrenex.collectPi1 qbfPsiPi.val)

/-- Existential clock wrapper `rawCert qbfPsiMatrix` asserting machine `e` solves `qbfWord` in some polynomial time. -/
def qbfPsi : ArithmeticSemisentence 1 := rawCert qbfPsiMatrix

/-- Syntactic `PrenexBounded` proof for `qbfPsiMatrix`. -/
theorem qbfPsiMatrix_supported : PrenexBounded qbfPsiMatrix :=
  ConstructivePrenex.collectPi1_prenexBounded qbfPsiPi.pi_prop

/-- `Peano` proves pointwise equivalence between `qbfCorrect ∧ qbfPolytime` and `qbfPsi`. -/
theorem pa_correct_and_polytime_iff_qbfPsi :
    Peano ⊢ ∀¹ ((qbfCorrect ⋏ qbfPolytime) 🡘 qbfPsi) := by
  have hp : Peano ⊢ ∀¹* (qbfPsiPi.val 🡘 qbfPsiMatrix) := ConstructivePrenex.collectPi1_provable qbfPsiPi.pi_prop
  have hc2 : Peano ⊢ ∀¹ (qbfCertPi.val 🡘 qbfCert) := ConstructivePrenex.collectPi1_provable qbfCertPi.pi_prop
  apply complete.{0} Peano _; intro M _ _
  have hps : ∀ v : Fin 3 → M, qbfPsiPi.val.Evalb v ↔ qbfPsiMatrix.Evalb v := by
    simpa [models_iff, Semiformula.Evalb] using Theory.Proof.sound hp (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  have hs1 := Theory.Proof.sound pa_qbfCert_equiv (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  have hs2 := Theory.Proof.sound hc2 (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  evalb_simp [models_iff, qbfPsi, rawCert, Matrix.constant_eq_singleton] at hs1 hs2 ⊢
  intro e
  have h02 : (0 : M) < 2 := zero_lt_two
  have h12 : (1 : M) < 2 := one_lt_two
  have hcorr : qbfCorrect.Evalb ![e] ↔ ∀ x : M, (qbfWordDef.Evalb ![x] → ∃ t, evaluate e x t = 2) ∧
      (¬ qbfWordDef.Evalb ![x] → ∃ t, evaluate e x t = 1) := by
    evalb_simp [qbfCorrect, Matrix.constant_eq_singleton, eq_comm]
  have hpoly : qbfPolytime.Evalb ![e] ↔ ∃ c k : M, ∀ x : M,
      evaluate e x (clock (pack e c k) x) = 1 ∨ evaluate e x (clock (pack e c k) x) = 2 := by
    evalb_simp [qbfPolytime, relation_eval, h02, h12, program_pack, zero_add, one_add_one_eq_two, exists_eq_left']
  have hrhs : (∃ c k : M, qbfPsiMatrix.Evalb ![k, c, e]) ↔
      ∃ c k : M, ∀ x : M, (qbfWordDef.Evalb ![x] → evaluate e x (clock (pack e c k) x) = 2) ∧
        (¬ qbfWordDef.Evalb ![x] → evaluate e x (clock (pack e c k) x) = 1) := by
    refine exists_congr fun c => exists_congr fun k => ?_
    have hpack : qbfPsiPi.val.Evalb ![k, c, e] ↔ qbfCertRaw.Evalb ![pack e c k] := by
      have h1 : qbfPsiPi.val.Evalb ![k, c, e] ↔ ∀ w : M, w = pack e c k → qbfCertPi.val.Evalb ![w] := by
        evalb_simp [qbfPsiPi, Matrix.constant_eq_singleton]
        simp only [or_iff_not_imp_left, not_not]
      rw [h1, (show qbfCertRaw.Evalb ![pack e c k] ↔ qbfCertPi.val.Evalb ![pack e c k] from (hs1 _).trans (hs2 _).symm)]
      exact ⟨fun h => h _ rfl, fun h w hw => hw ▸ h⟩
    rw [← hps ![k, c, e], hpack]
    simp only [qbfCertRaw, certificate_eval, relation_eval, h02, h12, program_pack, zero_add, one_add_one_eq_two, true_and]
  change (qbfCorrect.Evalb ![e] ∧ qbfPolytime.Evalb ![e]) ↔ ∃ c k : M, qbfPsiMatrix.Evalb ![k, c, e]
  rw [hcorr, hpoly, hrhs]
  constructor
  · rintro ⟨hc', c, k, hp'⟩; refine ⟨c, k, fun x => ⟨fun hq => ?_, fun hnq => ?_⟩⟩
    · obtain ⟨t, ht⟩ := (hc' x).1 hq
      rcases hp' x with h1 | h2
      · exact False.elim (zero_ne_one (successful_bits_unique (show evaluate e x _ = 0 + 1 by rw [zero_add]; exact h1) (show evaluate e x _ = 1 + 1 by rw [one_add_one_eq_two]; exact ht)))
      · exact h2
    · obtain ⟨t, ht⟩ := (hc' x).2 hnq
      rcases hp' x with h1 | h2
      · exact h1
      · exact False.elim (zero_ne_one (successful_bits_unique (show evaluate e x _ = 0 + 1 by rw [zero_add]; exact ht) (show evaluate e x _ = 1 + 1 by rw [one_add_one_eq_two]; exact h2)))
  · rintro ⟨c, k, hck⟩
    refine ⟨fun x => ⟨fun hq => ⟨clock (pack e c k) x, (hck x).1 hq⟩,
      fun hnq => ⟨clock (pack e c k) x, (hck x).2 hnq⟩⟩, c, k, fun x => ?_⟩
    by_cases hq : qbfWordDef.Evalb ![x]
    · exact Or.inr ((hck x).1 hq)
    · exact Or.inl ((hck x).2 hq)

attribute [irreducible] qbfBoundedMatrix qbfPsiMatrix

/-! ### Neutral Open Propositions `OrdinaryPSPACE_Q1`–`Q4` & `Heyting`/`OpenHeyting` Stability Equivalences -/

/-- Open question Q1 for `PSPACE`: if `Peano ⊢ qbfExists`, does `StandardRoot.Heyting` prove `∃¹ intuitionisticReading qbfCert`? -/
def OrdinaryPSPACE_Q1 : Prop :=
  (Peano ⊢ qbfExists) → (StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading qbfCert)

/-- Open question Q2 for `PSPACE`: does `StandardRoot.Heyting` prove double-negation stability (`∼∼∃ → ∃`) for `qbfCert`? -/
def OrdinaryPSPACE_Q2 : Prop :=
  StandardRoot.Heyting ⊢ (∼∼(∃¹ intuitionisticReading qbfCert) 🡒 ∃¹ intuitionisticReading qbfCert)

/-- Open question Q3 for `PSPACE`: if `qbfExists` is true in `ℕ`, does some concrete `w` satisfy `Peano ⊢ qbfCert/[↑w]`? -/
def OrdinaryPSPACE_Q3 : Prop :=
  qbfExists.Evalb (M := Nat) ![] → ∃ w : Nat, Peano ⊢ qbfCert/[(↑w : ClosedTerm ℒₒᵣ)]

/-- Open question Q4 for `PSPACE`: does there exist a concrete machine `U` provably correct in `Peano` and provably polytime conditional on `qbfExists`? -/
def OrdinaryPSPACE_Q4 : Prop :=
  ∃ U : Nat, (Peano ⊢ qbfCorrect/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊢ (qbfExists 🡒 qbfPolytime/[(↑U : ClosedTerm ℒₒᵣ)]))

/-- `StandardRoot.Heyting` proves `∃¹ intuitionisticReading qbfCert` iff `Peano` proves `qbfCert/[↑w]` for some concrete `w`. -/
theorem qbf_existential_iff_pa_certificate :
    (StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading qbfCert) ↔
      ∃ w : Nat, Peano ⊢ qbfCert/[(↑w : ClosedTerm ℒₒᵣ)] :=
  existential_iff_pa_certificate qbfCert qbfCert_supported

/-- `OpenHeyting` proves `∃¹ intuitionisticReading qbfCert` iff `Peano` proves `qbfCert/[↑w]` for some concrete `w`. -/
theorem qbf_openHeyting_existential_iff_pa_certificate :
    (OpenHeyting ⊢ ∃¹ intuitionisticReading qbfCert) ↔
      ∃ w : Nat, Peano ⊢ qbfCert/[(↑w : ClosedTerm ℒₒᵣ)] :=
  (openHeyting_provable_iff _).trans qbf_existential_iff_pa_certificate

/-- Equivalence of `OrdinaryPSPACE_Q1` with its `OpenHeyting` formulation. -/
theorem ordinaryPSPACE_Q1_iff_openHeyting :
    OrdinaryPSPACE_Q1 ↔ ((Peano ⊢ qbfExists) → (OpenHeyting ⊢ ∃¹ intuitionisticReading qbfCert)) :=
  imp_congr_right fun _ => (openHeyting_provable_iff _).symm

/-- Equivalence of `OrdinaryPSPACE_Q1` with extracting a named `Peano`-certified solver whenever `Peano ⊢ qbfExists`. -/
theorem ordinaryPSPACE_Q1_iff_pa_cert :
    OrdinaryPSPACE_Q1 ↔ ((Peano ⊢ qbfExists) → ∃ w : Nat, Peano ⊢ qbfCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  imp_congr_right fun _ => qbf_existential_iff_pa_certificate

/-- Stability equivalence for `PSPACE`: `Heyting` / `OpenHeyting` stability holds iff a conditional `Peano` certificate exists. -/
theorem ordinaryPSPACE_Q2_iff_openHeyting :
    OrdinaryPSPACE_Q2 ↔
      (OpenHeyting ⊢ (∼∼(∃¹ intuitionisticReading qbfCert) 🡒 ∃¹ intuitionisticReading qbfCert)) :=
  (openHeyting_provable_iff _).symm

/-- Equivalence of `OrdinaryPSPACE_Q2` with existence of a conditional `Peano` certificate `Peano ⊢ qbfExists → qbfCert/[↑w]`. -/
theorem ordinaryPSPACE_Q2_iff_conditional_pa_cert :
    OrdinaryPSPACE_Q2 ↔ ∃ w : Nat, Peano ⊢ (qbfExists 🡒 qbfCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  stability_iff_conditional_pa_certificate qbfCert qbfCert_supported

/-- Standard-model falsity branch for `PSPACE`: assuming `¬qbfExists` holds in `ℕ` (`P ≠ PSPACE`), stability holds iff `Peano ⊢ ∼qbfExists`. -/
theorem ordinaryPSPACE_Q2_of_false_iff_pa_refutes (hfalse : ¬ qbfExists.Evalb (M := Nat) ![]) :
    OrdinaryPSPACE_Q2 ↔ (Peano ⊢ ∼qbfExists) :=
  (stability_provability_erasure qbfCert qbfCert_supported).symm.trans
    (PNP.NegativeCertificates.false_pi_one_stability_iff_pa_refutation qbfCert qbfCert_pi1 hfalse)

/-- Classical-provability branch for `PSPACE`: under `Peano ⊢ qbfExists`, stability holds iff a named `Peano` certificate exists iff `OpenHeyting` proves an explicit witness. -/
theorem ordinaryPSPACE_Q2_of_pa_exists_iff_pa_cert (hpa : Peano ⊢ qbfExists) :
    OrdinaryPSPACE_Q2 ↔ ∃ w : Nat, Peano ⊢ qbfCert/[(↑w : ClosedTerm ℒₒᵣ)] :=
  (stability_provability_erasure qbfCert qbfCert_supported).symm.trans
    (PNP.NegativeCertificates.negative_existential_stability_iff_certificate qbfCert hpa)

/-- Logical implication `OrdinaryPSPACE_Q2 → OrdinaryPSPACE_Q1`. -/
theorem ordinaryPSPACE_Q2_imp_Q1 : OrdinaryPSPACE_Q2 → OrdinaryPSPACE_Q1 :=
  fun h2 hpa => qbf_existential_iff_pa_certificate.mpr ((ordinaryPSPACE_Q2_of_pa_exists_iff_pa_cert hpa).mp h2)

/-- Reformulation of `OrdinaryPSPACE_Q3` directly in terms of `SATCertificate.InP qbfWord`. -/
theorem ordinaryPSPACE_Q3_iff_inP_cert :
    OrdinaryPSPACE_Q3 ↔ (SATCertificate.InP qbfWord → ∃ w : Nat, Peano ⊢ qbfCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  imp_congr_left inP_qbfWord_iff_qbfExists.symm

/-- Logical implication `OrdinaryPSPACE_Q3 → OrdinaryPSPACE_Q1`. -/
theorem ordinaryPSPACE_Q3_imp_Q1 : OrdinaryPSPACE_Q3 → OrdinaryPSPACE_Q1 := fun h3 hpa =>
  qbf_existential_iff_pa_certificate.mpr (h3 (by
    simpa [models_iff, Semiformula.Evalb] using Theory.Proof.sound hpa (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano)))

/-- Equivalence of `OrdinaryPSPACE_Q4` with conditional `Peano` provability of `qbfPsi/[↑U]`. -/
theorem ordinaryPSPACE_Q4_iff_conditional_qbfPsi :
    OrdinaryPSPACE_Q4 ↔ ∃ U : Nat, (Peano ⊢ qbfCorrect/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
      (Peano ⊢ (qbfExists 🡒 qbfPsi/[(↑U : ClosedTerm ℒₒᵣ)])) := by
  refine exists_congr fun U => and_congr_right fun hcorr => ?_
  have heq : Peano ⊢ ((qbfCorrect/[(↑U : ClosedTerm ℒₒᵣ)] ⋏ qbfPolytime/[(↑U : ClosedTerm ℒₒᵣ)]) 🡘
      qbfPsi/[(↑U : ClosedTerm ℒₒᵣ)]) := by
    apply complete.{0} Peano _; intro M _ _
    have h := Theory.Proof.sound pa_correct_and_polytime_iff_qbfPsi (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    simp [models_iff] at h
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using h (ORingStructure.numeral U)
  exact ⟨fun hp => Entailment.C_trans (Entailment.CK_of_C_of_C (Entailment.C_of_conseq hcorr) hp) (Entailment.C_of_E_mp heq),
    fun hp => Entailment.C_trans hp (Entailment.C_trans (Entailment.C_of_E_mpr heq) Entailment.and₂)⟩

end ArithmeticQBF

/-! ## Section 4: Primitive-Recursive `QBF`-Closure Oracle `bstarQBF`, 1-Query Collapse & Uniform-Oracle Refutation -/

section OracleQBFClosure

open OracleCircuit hiding Word
open OracleTapeMachine HFSWordTable CircuitClosureOracle CircuitClosureCollapse

/-- Quantified oracle Boolean circuit: quantifier prefix `qs` (`true = ∃`, `false = ∀`)
binding the `body.varCount` input wires of an `OracleCircuit.Circuit`. -/
structure OracleQBF where
  qs : List Bool
  body : OracleCircuit.Circuit
  deriving DecidableEq, Repr

/-- Well-formedness: the body oracle circuit is valid and matches the quantifier prefix length. -/
def OracleQBF.WellFormed (Φ : OracleQBF) : Prop :=
  Φ.body.WellFormed ∧ Φ.qs.length = Φ.body.varCount

instance (Φ : OracleQBF) : Decidable Φ.WellFormed := inferInstanceAs (Decidable (_ ∧ _))

/-- Binary encoding `unary |qs| ++ qs ++ OracleCircuit.encode body`. -/
def encodeOracleQBF (Φ : OracleQBF) : Word :=
  OracleCircuit.unary Φ.qs.length ++ Φ.qs ++ encode Φ.body

/-- Total parser rejecting malformed prefixes, invalid circuits, or arity mismatch. -/
def parseOracleQBF (xs : Word) : Option OracleQBF :=
  match OracleCircuit.parseUnary xs with
  | none => none
  | some (n, tail) =>
    if n ≤ tail.length then
      match parse (tail.drop n) with
      | none => none
      | some c => if n = c.varCount then some ⟨tail.take n, c⟩ else none
    else none

/-- `parseOracleQBF` is a left inverse to `encodeOracleQBF` on well-formed `OracleQBF` instances. -/
theorem parseOracleQBF_encodeOracleQBF (Φ : OracleQBF) (hΦ : Φ.WellFormed) :
    parseOracleQBF (encodeOracleQBF Φ) = some Φ := by
  simp [parseOracleQBF, encodeOracleQBF, List.append_assoc,
    parse_encode Φ.body hΦ.1, hΦ.2]

/-- Soundness of `parseOracleQBF`: returning `some Φ` guarantees `xs = encodeOracleQBF Φ` and `Φ.WellFormed`. -/
theorem parseOracleQBF_sound (xs : Word) (Φ : OracleQBF) (h : parseOracleQBF xs = some Φ) :
    xs = encodeOracleQBF Φ ∧ Φ.WellFormed := by
  unfold parseOracleQBF at h
  rcases hp : OracleCircuit.parseUnary xs with _ | ⟨n, tail⟩ <;> simp only [hp] at h; · cases h
  split at h; swap; · cases h
  next hle =>
    rcases hc : parse (tail.drop n) with _ | c <;> simp only [hc] at h; · cases h
    split at h; swap; · cases h
    next hvc =>
      cases Option.some.inj h; obtain ⟨hcd, hwf⟩ := (parse_eq_some_iff _ _).mp hc
      have hlen : (tail.take n).length = n := by rw [List.length_take, Nat.min_eq_left hle]
      exact ⟨by rw [OracleCircuit.parseUnary_sound xs n tail hp, encodeOracleQBF, hlen, ← hcd,
        List.append_assoc, List.take_append_drop], hwf, hlen.trans hvc⟩

/-- Prenex evaluation of an `OracleQBF` over oracle `A` via `evalQBFGen` and `FreshBlock.bits`. -/
def OracleQBF.eval (A : Word → Bool) (Φ : OracleQBF) : Bool :=
  evalQBFGen Φ.qs fun a => OracleCircuit.evaluate A Φ.body (FreshBlock.bits Φ.qs.length a)

/-- Relativized `TQBF^A` language on binary words (rejecting malformed encodings). -/
def OracleQBF.Sat (A : Word → Bool) (xs : Word) : Prop :=
  ∃ Φ : OracleQBF, parseOracleQBF xs = some Φ ∧ Φ.eval A = true

/-- Computable Boolean decider for `OracleQBF.Sat A`. -/
def qbfOracleSatBool (A : Word → Bool) (xs : Word) : Bool :=
  match parseOracleQBF xs with
  | none => false
  | some Φ => Φ.eval A

/-- `qbfOracleSatBool A xs = true` holds iff `OracleQBF.Sat A xs`. -/
theorem qbfOracleSatBool_iff_sat (A : Word → Bool) (xs : Word) :
    qbfOracleSatBool A xs = true ↔ OracleQBF.Sat A xs := by
  unfold qbfOracleSatBool OracleQBF.Sat
  cases parseOracleQBF xs <;> simp

/-- Query-length locality: `qbfOracleSatBool A xs` depends only on oracle values `A q` at strict shorter lengths `|q| < |xs|`. -/
theorem qbfOracleSatBool_congr_short {A B : Word → Bool} {xs : Word}
    (hAB : ∀ q : Word, q.length < xs.length → A q = B q) :
    qbfOracleSatBool A xs = qbfOracleSatBool B xs := by
  unfold qbfOracleSatBool
  cases hp : parseOracleQBF xs with
  | none => rfl
  | some Φ =>
    obtain ⟨hxs, hwf⟩ := parseOracleQBF_sound xs Φ hp
    have hbody_le : (encode Φ.body).length ≤ xs.length := by
      rw [hxs, encodeOracleQBF]; simp; omega
    have hgates : ∀ sources, Gate.oracle sources ∈ Φ.body.gates → sources.length < xs.length :=
      fun s hs => lt_of_lt_of_le (oracle_argument_length_lt (parse_encode Φ.body hwf.1) hs) hbody_le
    exact congrArg (evalQBFGen Φ.qs) (funext fun a =>
      congrArg (OracleCircuit.lookup · Φ.body.output) (evalGates_congr_short _ Φ.body.gates [] hgates hAB))

/-! ### `Primrec₂ qbfOracleSatBool` via `.verum`-Tail Validity & Input-Pinning Circuits -/

private theorem unary_getLast? (n : Nat) : (OracleCircuit.unary n).getLast? = some false := by
  simp [OracleCircuit.unary]

private theorem fields_getLast? (is : List Nat) (h : is ≠ []) :
    (OracleCircuit.fields is).getLast? = some false := by
  induction is with
  | nil => exact False.elim (h rfl)
  | cons a rest ih =>
      cases rest with
      | nil => simp [OracleCircuit.fields, unary_getLast?]
      | cons b rest' =>
          have hne : OracleCircuit.fields (b :: rest') ≠ [] := by
            simp [OracleCircuit.fields, OracleCircuit.unary]
          change (OracleCircuit.unary a ++ OracleCircuit.fields (b :: rest')).getLast? = some false
          rw [List.getLast?_append_of_ne_nil _ hne]
          exact ih (List.cons_ne_nil _ _)

private theorem encodeGate_ne_nil (g : Gate) : encodeGate g ≠ [] := by
  cases g <;> simp [encodeGate]

private theorem encodeGate_last_true_iff (g : Gate) :
    (encodeGate g).getLast? = some true ↔ g = .verum := by
  have hun (n : Nat) (p : Word) : (p ++ OracleCircuit.unary n).getLast? ≠ some true := by
    rw [List.getLast?_append_of_ne_nil _ (by simp [OracleCircuit.unary]), unary_getLast?]; simp
  cases g with
  | falsum | verum => simp [encodeGate]
  | input i => simpa [encodeGate] using hun i [false, true, false]
  | neg i => simpa [encodeGate] using hun i [false, true, true]
  | conj i j => simpa [encodeGate, List.append_assoc] using hun j ([true, false, false] ++ OracleCircuit.unary i)
  | oracle is =>
    rcases is with _ | ⟨a, rest⟩
    · simpa [encodeGate, OracleCircuit.fields] using hun 0 [true, false, true]
    · change (([true, false, true] ++ OracleCircuit.unary (a :: rest).length) ++ OracleCircuit.fields (a :: rest)).getLast? = some true ↔ _
      rw [List.getLast?_append_of_ne_nil _ (by simp [OracleCircuit.fields, OracleCircuit.unary]),
        fields_getLast? _ (List.cons_ne_nil _ _)]; simp

private theorem evalGates_length (A : Word → Bool) (z : Word)
    (gs : List Gate) (vs : Word) : (evalGates A z gs vs).length = vs.length + gs.length := by
  induction gs generalizing vs with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalGates, ih, List.length_append, List.length_cons, List.length_nil,
        Nat.add_assoc, Nat.add_comm 1 gs.length]

private theorem lookup_append_left {vs suf : Word} {i : Nat} (hi : i < vs.length) :
    OracleCircuit.lookup (vs ++ suf) i = OracleCircuit.lookup vs i := by
  simp [OracleCircuit.lookup, List.getElem?_append_left hi]

private def checkCircuitWord (cxs : Word) : Option (Nat × Nat × Nat × Word) :=
  match OracleCircuit.parseUnary cxs with
  | none => none
  | some (vc, t1) =>
    match OracleCircuit.parseUnary t1 with
    | none => none
    | some (ng, t2) =>
      match OracleCircuit.parseUnary t2 with
      | none => none
      | some (out, body) => if out < ng then some (vc, ng, out, body) else none

private def verumTestWord (vc ng : Nat) (body : Word) : Word :=
  OracleCircuit.unary vc ++ OracleCircuit.unary (ng + 1) ++ OracleCircuit.unary ng ++
    body ++ encodeGate .verum

open List in
private theorem parse_isSome_iff_verumTest (cxs : Word) :
    (parse cxs).isSome ↔
      ∃ vc ng out body, checkCircuitWord cxs = some (vc, ng, out, body) ∧
        satBool (fun _ => false) (verumTestWord vc ng body) = true := by
  constructor
  · intro h
    cases hp : parse cxs with
    | none => rw [hp] at h; cases h
    | some c =>
      obtain ⟨hxs, hwf⟩ := (parse_eq_some_iff cxs c).mp hp
      refine ⟨c.varCount, c.gates.length, c.output, encodeGates c.gates, ?_, ?_⟩
      · simp only [checkCircuitWord, hxs, encode, append_assoc,
          OracleCircuit.parseUnary_append, Option.bind_some, hwf.1, ↓reduceIte]
      · rw [satBool_iff_sat]
        let c' : Circuit := ⟨c.varCount, c.gates ++ [.verum], c.gates.length⟩
        have hwf' : c'.WellFormed := ⟨by rw [length_append]; exact Nat.lt_succ_self _, fun i => by
          by_cases hi : i.val < c.gates.length
          · simp only [c', getElem_append_left hi]; exact hwf.2 ⟨i.val, hi⟩
          · have heq : i.val = c.gates.length := by
              have hlt := i.isLt; simp only [c', length_append, length_singleton] at hlt; clear * - hi hlt; omega
            simp only [c', heq, getElem_append_right (Nat.le_refl _), Nat.sub_self, getElem_cons_zero, Gate.valid]⟩
        have henc : verumTestWord c.varCount c.gates.length (encodeGates c.gates) = encode c' := by
          simp only [verumTestWord, encode, c', length_append, length_singleton,
            encodeGates, flatMap_append, flatMap_cons, flatMap_nil, append_nil, append_assoc]
        refine ⟨c', by rw [henc]; exact parse_encode c' hwf',
          FreshBlock.bits c.varCount 0, FreshBlock.bits_length _ _, ?_⟩
        simp only [OracleCircuit.evaluate, c', evalGates_append, evalGates, Gate.eval]
        have hlen := evalGates_length (fun _ => false) (FreshBlock.bits c.varCount 0) c.gates []
        rw [length_nil, Nat.zero_add] at hlen
        rw [OracleCircuit.lookup, ← hlen, getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  · rintro ⟨vc, ng, out, body, hchk, hsat⟩
    unfold checkCircuitWord at hchk
    rcases hv : OracleCircuit.parseUnary cxs with _ | ⟨v, t1⟩ <;> simp only [hv] at hchk; · cases hchk
    rcases hn : OracleCircuit.parseUnary t1 with _ | ⟨n, t2⟩ <;> simp only [hn] at hchk; · cases hchk
    rcases ho : OracleCircuit.parseUnary t2 with _ | ⟨o, b⟩ <;> simp only [ho] at hchk; · cases hchk
    split at hchk
    · next hlt =>
      rcases Option.some.inj hchk with ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨c', hc', _⟩ := (satBool_iff_sat _ _).mp hsat
      obtain ⟨hver, hwf'⟩ := (parse_eq_some_iff _ _).mp hc'
      have hp1 := congrArg OracleCircuit.parseUnary hver
      simp only [verumTestWord, encode, append_assoc, OracleCircuit.parseUnary_append] at hp1
      have ⟨hv_eq, hrest1⟩ := Prod.mk.inj (Option.some.inj hp1)
      have hp2 := congrArg OracleCircuit.parseUnary hrest1; simp only [OracleCircuit.parseUnary_append] at hp2
      have ⟨hn_eq, hrest2⟩ := Prod.mk.inj (Option.some.inj hp2)
      have hp3 := congrArg OracleCircuit.parseUnary hrest2; simp only [OracleCircuit.parseUnary_append] at hp3
      have ⟨_, hbody_eq⟩ := Prod.mk.inj (Option.some.inj hp3)
      have hne : c'.gates ≠ [] := fun he => by rw [he, length_nil] at hn_eq; exact Nat.succ_ne_zero _ hn_eq
      let gs := c'.gates.dropLast; let gl := c'.gates.getLast hne
      have hg_eq : c'.gates = gs ++ [gl] := (dropLast_append_getLast hne).symm
      have hgs_len : gs.length = ng := by
        have hlen := congrArg length hg_eq; rw [length_append, length_singleton, ← hn_eq] at hlen; exact Nat.succ.inj hlen.symm
      have hflat : encodeGates gs ++ encodeGate gl = body ++ encodeGate .verum := by
        rw [hg_eq, encodeGates, flatMap_append, flatMap_cons, flatMap_nil, append_nil] at hbody_eq; exact hbody_eq.symm
      have hlast : (encodeGate gl).getLast? = some true := by
        have h := congrArg getLast? hflat
        rw [getLast?_append_of_ne_nil _ (encodeGate_ne_nil gl), getLast?_append_of_ne_nil _ (encodeGate_ne_nil .verum)] at h
        exact h
      rw [(encodeGate_last_true_iff gl).mp hlast] at hflat
      have hbody : encodeGates gs = body := append_inj_left' hflat rfl
      let c : Circuit := ⟨vc, gs, out⟩
      have hwf : c.WellFormed := ⟨hgs_len.symm ▸ hlt, fun i => by
        have hi_gs : i.val < gs.length := i.isLt
        have hget : c'.gates[i.val]'(by omega) = gs[i.val] := by
          simpa only [hg_eq] using getElem_append_left (as := gs) (bs := [gl]) (h' := by rw [length_append]; omega) hi_gs
        have hval := hwf'.2 ⟨i.val, by omega⟩; rw [hget, ← hv_eq] at hval; exact hval⟩
      have hcxs : cxs = encode c := by
        rw [OracleCircuit.parseUnary_sound cxs vc t1 hv, OracleCircuit.parseUnary_sound t1 ng t2 hn,
          OracleCircuit.parseUnary_sound t2 out body ho, encode, ← hgs_len, ← hbody]
        simp only [c, append_assoc]
      rw [hcxs, parse_encode c hwf]; rfl
    · cases hchk

private def pinStepGates (ng out : Nat) (z : Word) (i : Nat) : List Gate :=
  let gIn := ng + 3 * i
  let gMatch := if z.getD i false then .conj gIn gIn else .neg gIn
  let gAcc := if i = 0 then out else ng + 3 * i - 1
  [.input i, gMatch, .conj gAcc (gIn + 1)]

private def pinCircuitStep (c : Circuit) (z : Word) (k : Nat) : Circuit :=
  ⟨c.varCount, c.gates ++ (List.range k).flatMap (pinStepGates c.gates.length c.output z),
    if k = 0 then c.output else c.gates.length + 3 * k - 1⟩

private def pinWord (vc ng out : Nat) (body z : Word) : Word :=
  OracleCircuit.unary vc ++ OracleCircuit.unary (ng + 3 * vc) ++
    OracleCircuit.unary (if vc = 0 then out else ng + 3 * vc - 1) ++
    body ++ encodeGates ((List.range z.length).flatMap (pinStepGates ng out z))

open List in
private theorem pinCircuitStep_props (A : Word → Bool) (c : Circuit) (hc : c.WellFormed) (z : Word) :
    ∀ k ≤ c.varCount,
      (pinCircuitStep c z k).gates.length = c.gates.length + 3 * k ∧
      (pinCircuitStep c z k).WellFormed ∧
      ∀ w : Word, OracleCircuit.evaluate A (pinCircuitStep c z k) w = true ↔
        (OracleCircuit.evaluate A c w = true ∧ ∀ i < k, OracleCircuit.lookup w i = z.getD i false) := by
  have hlook_last (l : List Bool) (x : Bool) : OracleCircuit.lookup (l ++ [x]) l.length = x := by
    rw [OracleCircuit.lookup, getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  intro k; induction k with
  | zero =>
    have h0 : pinCircuitStep c z 0 = c := by simp only [pinCircuitStep, range_zero, flatMap_nil, append_nil, ↓reduceIte]
    rw [h0]; exact fun _ => ⟨(Nat.add_zero _).symm, hc, fun _ => ⟨fun h => ⟨h, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩, And.left⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨hlen_k, hwf_k, hev_k⟩ := ih (Nat.le_of_succ_le hk)
    let ng := c.gates.length; let gIn := ng + 3 * k
    let gMatch : Gate := if z.getD k false then .conj gIn gIn else .neg gIn
    let gAcc := if k = 0 then c.output else ng + 3 * k - 1
    let ext : List Gate := [.input k, gMatch, .conj gAcc (gIn + 1)]
    have hgates_eq : (pinCircuitStep c z (k + 1)).gates = (pinCircuitStep c z k).gates ++ ext := by
      simp only [pinCircuitStep, range_succ, flatMap_append, flatMap_cons, flatMap_nil,
        append_nil, pinStepGates, ext, gIn, gMatch, gAcc, ng, append_assoc]
    have hlen_succ : (pinCircuitStep c z (k + 1)).gates.length = ng + 3 * (k + 1) := by
      rw [hgates_eq, length_append, hlen_k]; simp only [ext, length_cons, length_nil]; clear * -; omega
    have hwf_succ : (pinCircuitStep c z (k + 1)).WellFormed := by
      refine ⟨by rw [hlen_succ]; simp only [pinCircuitStep, Nat.succ_ne_zero, ↓reduceIte]; clear * -; omega, fun i => ?_⟩
      by_cases hi : i.val < (pinCircuitStep c z k).gates.length
      · rw [show (pinCircuitStep c z (k + 1)).gates[i.val] = (pinCircuitStep c z k).gates[i.val] by simp only [hgates_eq]; exact getElem_append_left hi]
        exact hwf_k.2 ⟨i.val, hi⟩
      · have hlt : i.val < ng + 3 * (k + 1) := hlen_succ ▸ i.isLt
        have hlo : ng + 3 * k ≤ i.val := hlen_k ▸ Nat.not_lt.mp hi
        have hext_lt : i.val - (ng + 3 * k) < ext.length := by simp only [ext, length_cons, length_nil]; clear * - hlt hlo; omega
        rw [show (pinCircuitStep c z (k + 1)).gates[i.val] = ext[i.val - (ng + 3 * k)]'hext_lt by simpa only [hgates_eq, hlen_k] using getElem_append_right (Nat.not_lt.mp hi)]
        rcases show i.val = ng + 3 * k ∨ i.val = ng + 3 * k + 1 ∨ i.val = ng + 3 * k + 2 by clear * - hlt hlo; omega with h0 | h1 | h2
        · simp only [h0, Nat.sub_self, ext, getElem_cons_zero, Gate.valid, pinCircuitStep]; exact decide_eq_true hk
        · simp only [h1, Nat.add_sub_cancel_left, ext, getElem_cons_succ, getElem_cons_zero]
          dsimp only [gMatch]; split <;> simp only [Gate.valid, gIn, Bool.and_eq_true, decide_eq_true_eq]
          · exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
          · exact Nat.lt_succ_self _
        · simp only [h2, Nat.add_sub_cancel_left, ext, getElem_cons_succ, getElem_cons_zero, Gate.valid, gIn, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨?_, Nat.lt_succ_self _⟩
          dsimp only [gAcc, ng]; cases k with | zero => exact Nat.lt_trans hc.1 (by clear * -; omega) | succ _ => simp only [Nat.succ_ne_zero, ↓reduceIte]; clear * -; omega
    refine ⟨hlen_succ, hwf_succ, fun w => ?_⟩
    set vs := evalGates A w (pinCircuitStep c z k).gates []
    have hvs_len : vs.length = ng + 3 * k := by rw [← hlen_k]; exact (evalGates_length A w (pinCircuitStep c z k).gates []).trans (Nat.zero_add _)
    have hacc_lt : gAcc < vs.length := by
      rw [hvs_len]; dsimp only [gAcc, ng]; cases k with | zero => exact hc.1 | succ _ => simp only [Nat.succ_ne_zero, ↓reduceIte]; clear * -; omega
    have hacc_val : OracleCircuit.lookup vs gAcc = OracleCircuit.evaluate A (pinCircuitStep c z k) w := rfl
    have hev_step : OracleCircuit.evaluate A (pinCircuitStep c z (k + 1)) w =
        (OracleCircuit.evaluate A (pinCircuitStep c z k) w && (OracleCircuit.lookup w k == z.getD k false)) := by
      rw [OracleCircuit.evaluate, hgates_eq, evalGates_append]
      change OracleCircuit.lookup (evalGates A w [.input k, gMatch, .conj gAcc (gIn + 1)] vs) (ng + 3 * (k + 1) - 1) = _
      set v0 := OracleCircuit.lookup w k
      have hg0 : Gate.eval A w vs (.input k) = v0 := rfl
      have hlook_in : OracleCircuit.lookup (vs ++ [v0]) gIn = v0 := by dsimp only [gIn]; rw [← hvs_len]; exact hlook_last vs v0
      have hg1 : gMatch.eval A w (vs ++ [v0]) = (v0 == z.getD k false) := by
        dsimp only [gMatch]; cases z.getD k false <;> simp only [↓reduceIte, Bool.false_eq_true, Gate.eval, hlook_in,
          Bool.and_self, beq_true, beq_false]
      set v1 := (v0 == z.getD k false)
      have hg2 : (Gate.conj gAcc (gIn + 1)).eval A w ((vs ++ [v0]) ++ [v1]) = (OracleCircuit.evaluate A (pinCircuitStep c z k) w && v1) := by
        rw [Gate.eval, show OracleCircuit.lookup ((vs ++ [v0]) ++ [v1]) (gIn + 1) = v1 by
          rw [← show (vs ++ [v0]).length = gIn + 1 by rw [length_append, hvs_len]; rfl]; exact hlook_last _ _,
          append_assoc, lookup_append_left hacc_lt, hacc_val]
      simp only [evalGates, hg0, hg1, hg2]
      rw [← show ((vs ++ [v0]) ++ [v1]).length = ng + 3 * (k + 1) - 1 by simp only [length_append, length_singleton, hvs_len]; clear * -; omega]
      exact hlook_last _ _
    rw [hev_step, Bool.and_eq_true, hev_k w, beq_iff_eq]
    exact ⟨fun ⟨⟨hcw, hall⟩, hlast⟩ => ⟨hcw, fun i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim (hall i) (· ▸ hlast)⟩,
      fun ⟨hcw, hall⟩ => ⟨⟨hcw, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩, hall k (Nat.lt_succ_self k)⟩⟩

private theorem satBool_pinWord_eq (A : Word → Bool) (c : Circuit) (hc : c.WellFormed)
    (z : Word) (hz : z.length = c.varCount) :
    satBool A (pinWord c.varCount c.gates.length c.output (encodeGates c.gates) z) =
      OracleCircuit.evaluate A c z := by
  obtain ⟨hlen, hwf, hev⟩ := pinCircuitStep_props A c hc z c.varCount le_rfl
  have henc : pinWord c.varCount c.gates.length c.output (encodeGates c.gates) z =
      encode (pinCircuitStep c z c.varCount) := by
    rw [encode, hlen]
    simp [pinWord, pinCircuitStep, encodeGates, List.flatMap_append, hz, List.append_assoc]
  apply Bool.eq_iff_iff.mpr
  rw [henc, satBool_iff_sat]
  constructor
  · rintro ⟨c', hc', w, hw_len, hwev⟩
    have hce : c' = pinCircuitStep c z c.varCount := Option.some.inj (hc'.symm.trans (parse_encode _ hwf))
    subst hce
    obtain ⟨hcw, hbits⟩ := (hev w).mp hwev
    have hwz : w = z := List.ext_getElem (hw_len.trans hz.symm) fun i hi1 hi2 => by
      have h := hbits i (by omega)
      simpa [OracleCircuit.lookup, List.getD_eq_getElem?_getD, hi1, hi2] using h
    exact hwz ▸ hcw
  · intro hcz
    refine ⟨pinCircuitStep c z c.varCount, parse_encode _ hwf, z, hz, (hev z).mpr ⟨hcz, fun i hi => ?_⟩⟩
    simp [OracleCircuit.lookup, List.getD_eq_getElem?_getD]

open Primrec in
private theorem checkCircuitWord_primrec : Primrec checkCircuitWord := by
  let D1 := Word × (Nat × Word); let D2 := D1 × (Nat × Word); let D3 := D2 × (Nat × Word)
  let _ : Primcodable D1 := inferInstance; let _ : Primcodable D2 := inferInstance; let _ : Primcodable D3 := inferInstance
  have hstep3 := ite (α := D3) (nat_lt.comp (fst.comp snd) (fst.comp (snd.comp fst)))
    (option_some.comp ((fst.comp (snd.comp (fst.comp fst))).pair
      ((fst.comp (snd.comp fst)).pair ((fst.comp snd).pair (snd.comp snd))))) (const none)
  have hstep2 := option_casesOn (α := D2) (BoundedAcceptance.parseUnary_primrec.comp (snd.comp snd)) (const none) hstep3.to₂
  have hstep1 := option_casesOn (α := D1) (BoundedAcceptance.parseUnary_primrec.comp (snd.comp snd)) (const none) hstep2.to₂
  exact (option_casesOn BoundedAcceptance.parseUnary_primrec (const none) hstep1.to₂).of_eq fun xs => by
    unfold checkCircuitWord
    cases OracleCircuit.parseUnary xs <;> [rfl;
      (dsimp only; cases OracleCircuit.parseUnary _ <;> [rfl; (dsimp only; cases OracleCircuit.parseUnary _ <;> rfl)])]

private theorem verumTestWord_primrec :
    Primrec (fun p : Nat × Nat × Word => verumTestWord p.1 p.2.1 p.2.2) :=
  Primrec.list_append.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (OracleCircuit.unary_primrec.comp Primrec.fst)
          (OracleCircuit.unary_primrec.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))))
        (OracleCircuit.unary_primrec.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd))
    (Primrec.const (encodeGate .verum))

private theorem list_flatMap_assoc {α β γ : Type} (l : List α) (f : α → List β) (g : β → List γ) :
    (l.flatMap f).flatMap g = l.flatMap fun a => (f a).flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.flatMap_append, ih]

open Primrec in
private theorem pinWord_primrec :
    Primrec (fun p : (Nat × Nat × Nat × Word) × Word =>
      pinWord p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2) := by
  let PDom := (Nat × Nat × Nat × Word) × Word; let QDom := PDom × Nat
  let _ : Primcodable PDom := inferInstance; let _ : Primcodable QDom := inferInstance
  have app {α : Type} [Primcodable α] {f g : α → Word} (hf : Primrec f) (hg : Primrec g) := list_append.comp hf hg
  have u {α : Type} [Primcodable α] {f : α → Nat} (hf : Primrec f) := OracleCircuit.unary_primrec.comp hf
  have q1 := fst (α := PDom) (β := Nat); have qi := snd (α := PDom) (β := Nat)
  have hgIn := nat_add.comp (fst.comp (snd.comp (fst.comp q1))) (nat_mul.comp (const 3) qi)
  have hgAcc := ite (Primrec.eq.comp qi (const 0)) (fst.comp (snd.comp (snd.comp (fst.comp q1)))) (pred.comp hgIn)
  have hg1 := app (const [false, true, false]) (u qi)
  have hg2 := Primrec.cond ((list_getD false).comp (snd.comp q1) qi)
    (app (app (const [true, false, false]) (u hgIn)) (u hgIn)) (app (const [false, true, true]) (u hgIn))
  have hg3 := app (app (const [true, false, false]) (u hgAcc)) (u (succ.comp hgIn))
  have hstep : Primrec (fun q : QDom => encodeGates (pinStepGates q.1.1.2.1 q.1.1.2.2.1 q.1.2 q.2)) :=
    (app (app hg1 hg2) hg3).of_eq fun q => by
      dsimp only [pinStepGates, encodeGates]
      cases q.1.2.getD q.2 false <;>
        simp only [Bool.cond_true, Bool.cond_false, ↓reduceIte, Bool.false_eq_true, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, encodeGate, List.append_assoc, Nat.pred_eq_sub_one, Nat.succ_eq_add_one]
  have htail : Primrec (fun p : PDom => encodeGates ((List.range p.2.length).flatMap (pinStepGates p.1.2.1 p.1.2.2.1 p.2))) :=
    (list_flatMap (list_range.comp (list_length.comp snd)) hstep.to₂).of_eq fun p =>
      (list_flatMap_assoc (List.range p.2.length) (pinStepGates p.1.2.1 p.1.2.2.1 p.2) encodeGate).symm
  have p1 := fst (α := Nat × Nat × Nat × Word) (β := Word)
  have hvc := fst.comp p1; have hng3 := nat_add.comp (fst.comp (snd.comp p1)) (nat_mul.comp (const 3) hvc)
  have hout := ite (Primrec.eq.comp hvc (const 0)) (fst.comp (snd.comp (snd.comp p1))) (pred.comp hng3)
  exact app (app (app (app (u hvc) (u hng3)) (u hout)) (snd.comp (snd.comp (snd.comp p1)))) htail

attribute [local irreducible] satBool pinWord verumTestWord

open Primrec in
/-- Binary primitive-recursiveness of `qbfOracleSatBool (A a) xs` for any `Primrec₂` oracle family `A`. -/
theorem qbfOracleSatBool_primrec₂ {α : Type} [Primcodable α] {A : α → Word → Bool}
    (hA : Primrec₂ A) : Primrec₂ (fun a xs => qbfOracleSatBool (A a) xs) := by
  let MDom := (α × Word) × (Nat × Word); let QDom := MDom × (Nat × Nat × Nat × Word)
  let _ : Primcodable MDom := inferInstance; let _ : Primcodable QDom := inferInstance
  have hsatA := satBool_primrec₂ hA; have hsat0 := satBool_primrec (A := fun _ => false) (const false)
  have q1 := fst (α := MDom) (β := Nat × Nat × Nat × Word); have qr := snd (α := MDom) (β := Nat × Nat × Nat × Word)
  have qn := fst.comp (snd.comp q1); have qtl := snd.comp (snd.comp q1)
  have htbl := list_map (list_range.comp (ClockedDiagonal.pow_primrec.comp (const 2) qn))
    (hsatA.comp (fst.comp (fst.comp (fst.comp fst)))
      (pinWord_primrec.comp ((qr.comp fst).pair (FreshBlock.bits_primrec.comp (qn.comp fst) snd)))).to₂
  have hfold := (list_getD false).comp
    (list_foldr (list_take.comp qn qtl) htbl (qbfLayer_primrec.comp (fst.comp snd) (snd.comp snd)).to₂) (const 0)
  have hchkValid := ite (α := QDom)
    ((Primrec.eq.comp (fst.comp qr) qn).and (Primrec.eq.comp (hsat0.comp (verumTestWord_primrec.comp
      ((fst.comp qr).pair ((fst.comp (snd.comp qr)).pair (snd.comp (snd.comp (snd.comp qr))))))) (const true)))
    hfold (const false)
  have p2 := snd (α := α × Word) (β := Nat × Word)
  have pn := fst.comp p2; have ptl := snd.comp p2
  have hmid := ite (α := MDom) (nat_le.comp pn (list_length.comp ptl))
    (option_casesOn (checkCircuitWord_primrec.comp (list_drop.comp pn ptl)) (const false) hchkValid.to₂) (const false)
  refine (option_casesOn (BoundedAcceptance.parseUnary_primrec.comp snd) (const false) hmid.to₂).of_eq fun ⟨a, xs⟩ => ?_
  dsimp only [qbfOracleSatBool, parseOracleQBF]
  rcases hp : OracleCircuit.parseUnary xs with _ | ⟨n, tail⟩
  · rfl
  · dsimp only; by_cases hle : n ≤ tail.length
    · simp only [hle, ↓reduceIte]
      have hvalid := parse_isSome_iff_verumTest (tail.drop n)
      cases hc : parse (tail.drop n) with
      | none =>
        rcases hchk : checkCircuitWord (tail.drop n) with _ | ⟨vc, ng, out, body⟩
        · rfl
        · dsimp only; split_ifs with hcond
          · have := hvalid.mpr ⟨vc, ng, out, body, hchk, hcond.2⟩; rw [hc] at this; cases this
          · rfl
      | some c =>
        obtain ⟨hcd, hwf⟩ := (parse_eq_some_iff _ _).mp hc
        have hchk_eq : checkCircuitWord (tail.drop n) = some (c.varCount, c.gates.length, c.output, encodeGates c.gates) := by
          simp only [checkCircuitWord, hcd, encode, List.append_assoc, OracleCircuit.parseUnary_append, Option.bind_some, hwf.1, ↓reduceIte]
        have hsat_true : satBool (fun _ => false) (verumTestWord c.varCount c.gates.length (encodeGates c.gates)) = true := by
          obtain ⟨_, _, _, _, hchk', hs'⟩ := hvalid.mp (hc ▸ rfl)
          rw [hchk_eq] at hchk'; rcases Option.some.inj hchk' with ⟨rfl, rfl, rfl, rfl⟩; exact hs'
        rw [hchk_eq]
        by_cases hvc : n = c.varCount
        · rcases hvc with rfl; simp only [true_and, hsat_true, ↓reduceIte]
          have hlen_qs : (tail.take c.varCount).length = c.varCount := by rw [List.length_take, Nat.min_eq_left hle]
          have hmap : ((List.range (2 ^ c.varCount)).map fun j =>
              satBool (A a) (pinWord c.varCount c.gates.length c.output (encodeGates c.gates) (FreshBlock.bits c.varCount j))) =
              (List.range (2 ^ (tail.take c.varCount).length)).map fun j =>
                OracleCircuit.evaluate (A a) c (FreshBlock.bits (tail.take c.varCount).length j) := by
            rw [hlen_qs]; exact List.map_congr_left fun j _ => satBool_pinWord_eq (A a) c hwf _ (FreshBlock.bits_length _ _)
          rw [hmap, foldr_qbfLayer_evalQBFGen]; rfl
        · simp only [Ne.symm hvc, hvc, false_and, ↓reduceIte]
    · simp only [hle, ↓reduceIte]

/-- Unary primitive-recursiveness of `qbfOracleSatBool A` for any `Primrec` oracle `A`. -/
theorem qbfOracleSatBool_primrec {A : Word → Bool} (hA : Primrec A) :
    Primrec (qbfOracleSatBool A) :=
  (qbfOracleSatBool_primrec₂ (α := Unit) (hA.comp Primrec.snd).to₂).comp (Primrec.const ()) Primrec.id

/-! ### Primitive-Recursive `QBF`-Closure Oracle `bstarQBF` -/

/-- Whether dyadic rank `r` is accepted at step `r` given bitset history `prev`. -/
def bstarQBFStep (r prev : Nat) : Bool :=
  match BoundedAcceptance.parse (wordUnrank r) with
  | some (e, x, 0) => qbfOracleSatBool (fun q => prev.testBit (wordRank q) || tableMemNat e q) x
  | _ => false

attribute [local irreducible] qbfOracleSatBool

open Primrec in
/-- Primitive-recursiveness of the single-step `bstarQBFStep` acceptance predicate. -/
theorem bstarQBFStep_primrec : Primrec₂ bstarQBFStep := by
  let Dom := (Nat × Nat) × (Nat × (Word × Nat)); let _ : Primcodable Dom := inferInstance
  have hsat := qbfOracleSatBool_primrec₂ (α := Nat × Nat)
    (A := fun pe q => pe.1.testBit (wordRank q) || tableMemNat pe.2 q)
    (Primrec.or.comp (FreshBlock.testBit_primrec.comp (fst.comp fst) (wordRank_primrec.comp snd))
      (tableMemNat_primrec.comp (snd.comp fst) snd))
  have hbody := ite (α := Dom) (Primrec.eq.comp (snd.comp (snd.comp snd)) (const 0))
    (hsat.comp ((snd.comp fst).pair (fst.comp snd)) (fst.comp (snd.comp snd))) (const false)
  exact (Primrec.option_casesOn (BoundedAcceptance.parse_primrec.comp (wordUnrank_primrec.comp Primrec.fst))
    (Primrec.const false) hbody.to₂).of_eq fun ⟨r, prev⟩ => by
    unfold bstarQBFStep
    rcases BoundedAcceptance.parse (wordUnrank r) with _ | ⟨e, x, _ | s⟩
    · rfl
    · rfl
    · simp only [Nat.succ_ne_zero, ↓reduceIte]

/-- Computable 1D bitset history for `bstarQBF` indexed by `r = wordRank y`. -/
def bstarQBFBits : Nat → Nat
  | 0 => 0
  | r + 1 =>
    let prev := bstarQBFBits r
    if bstarQBFStep r prev then hfsInsertNat r prev else prev

/-- Primitive-recursiveness of the cumulative bitset history `bstarQBFBits`. -/
theorem bstarQBFBits_primrec : Primrec bstarQBFBits := by
  have hstep : Primrec (fun p : Nat × (Nat × Nat) =>
      if bstarQBFStep p.2.1 p.2.2 then hfsInsertNat p.2.1 p.2.2 else p.2.2) :=
    (Primrec.cond (bstarQBFStep_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (hfsInsertNat_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).of_eq fun _ => by simp [Bool.cond_eq_ite]
  exact (Primrec.nat_rec' Primrec.id (Primrec.const 0) hstep.to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun p => if bstarQBFStep n p then hfsInsertNat n p else p) ih

private theorem bstarQBFBits_lt_pow (r : Nat) : bstarQBFBits r < 2 ^ r := by
  induction r with
  | zero => exact Nat.zero_lt_one
  | succ r ih =>
      by_cases hb : bstarQBFStep r (bstarQBFBits r)
      · simp only [bstarQBFBits, hb, ↓reduceIte, hfsInsertNat, Nat.pow_succ]; split <;> clear * - ih <;> omega
      · simp only [bstarQBFBits, hb, Bool.false_eq_true, ↓reduceIte, Nat.pow_succ]; clear * - ih; omega

private theorem bstarQBFBits_testBit_self (r : Nat) :
    (bstarQBFBits (r + 1)).testBit r = bstarQBFStep r (bstarQBFBits r) := by
  have hfalse : (bstarQBFBits r).testBit r = false := Nat.testBit_eq_false_of_lt (bstarQBFBits_lt_pow r)
  simp only [bstarQBFBits]
  cases hb : bstarQBFStep r (bstarQBFBits r) <;> simp [testBit_hfsInsertNat, hfalse]

private theorem bstarQBFBits_testBit_lt {i R : Nat} (h : i < R) :
    (bstarQBFBits R).testBit i = (bstarQBFBits (i + 1)).testBit i := by
  induction R with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ R ih =>
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
      · exact (by simp only [bstarQBFBits]; split <;> simp [testBit_hfsInsertNat, Nat.ne_of_lt hlt] :
          (bstarQBFBits (R + 1)).testBit i = (bstarQBFBits R).testBit i).trans (ih hlt)
      · rfl

/-- Primitive-recursive `QBF`-closure oracle `B*_QBF` (`PSPACE^A` collapse baseline). -/
def bstarQBF (y : Word) : Bool :=
  (bstarQBFBits (wordRank y + 1)).testBit (wordRank y)

/-- Primitive-recursiveness of the `QBF`-closure oracle `bstarQBF`. -/
theorem bstarQBF_primrec : Primrec bstarQBF :=
  FreshBlock.testBit_primrec.comp
    (bstarQBFBits_primrec.comp (Primrec.succ.comp wordRank_primrec))
    wordRank_primrec

/-- Fixed-point defining equation of `bstarQBF` on `BoundedAcceptance.parse y`. -/
theorem bstarQBF_def_eq (y : Word) :
    bstarQBF y = match BoundedAcceptance.parse y with
      | some (e, x, 0) => qbfOracleSatBool (fun q => bstarQBF q || tableMemNat e q) x
      | _ => false := by
  rw [bstarQBF, bstarQBFBits_testBit_self, bstarQBFStep, wordUnrank_wordRank]
  rcases hp : BoundedAcceptance.parse y with _ | ⟨e, x, _ | s⟩
  · rfl
  · have hxy : x.length < y.length := by
      rw [BoundedAcceptance.parse_sound y e x 0 hp, BoundedAcceptance.encode_length]; omega
    exact qbfOracleSatBool_congr_short fun q hqx => by
      have hr : wordRank q < wordRank y := wordRank_lt_of_length_lt (Nat.lt_trans hqx hxy)
      rw [bstarQBFBits_testBit_lt hr, bstarQBF]
  · rfl

/-- `bstarQBF` rejects every reserved word starting with `true` (`1`-prefixed words are free for finite extensions). -/
@[simp] theorem bstarQBF_prefix_one (z : Word) : bstarQBF (true :: z) = false := by
  rw [bstarQBF_def_eq]; simp

/-- On packet `BoundedAcceptance.encode (encodeTableNat S) x 0`, `bstarQBF` directly answers `qbfOracleSatBool (finiteOracle bstarQBF S) x`. -/
@[simp] theorem bstarQBF_packet (S : List Word) (x : Word) :
    bstarQBF (BoundedAcceptance.encode (encodeTableNat S) x 0) =
      qbfOracleSatBool (finiteOracle bstarQBF S) x := by
  rw [bstarQBF_def_eq, BoundedAcceptance.parse_encode]
  exact congrArg (fun A => qbfOracleSatBool A x) (funext fun q => by
    simp [finiteOracle, tableMemNat_encodeTableNat])

/-! ### Linear-Time 1-Query `PSPACE^A` Collapse & Uniform-Oracle Refutation -/

/-- Exact evaluation of `solverCode S` on `finiteOracle bstarQBF S` within linear time `solverCoeff S * (|x| + 1)`. -/
theorem qbfSolver_eval (S : List Word) (hS : ∀ q ∈ S, ∃ z, q = true :: z) (x : Word) :
    evalCode (solverCode S) (finiteOracle bstarQBF S) x (solverCoeff S * (x.length + 1)) =
      some (qbfOracleSatBool (finiteOracle bstarQBF S) x) := by
  have hq := (OracleOneQueryApplication.arbitrary_oracle (encodeTableNat S) 0 0
    (finiteOracle bstarQBF S) x).1
  have hc : OracleOneQueryReduction.coefficient (encodeTableNat S) 0 0 = solverCoeff S := by
    simp [OracleOneQueryReduction.coefficient, solverCoeff]
  have hnot : BoundedAcceptance.encode (encodeTableNat S) x 0 ∉ S := by
    intro hm; obtain ⟨z, hz⟩ := hS _ hm; simp [BoundedAcceptance.encode] at hz
  have hans : finiteOracle bstarQBF S (BoundedAcceptance.encode (encodeTableNat S) x 0) =
      qbfOracleSatBool (finiteOracle bstarQBF S) x := by
    simp only [finiteOracle, bstarQBF_packet, List.contains_eq_mem, decide_eq_false hnot, Bool.or_false]
  simpa only [solverCode, hc, Nat.zero_mul, Nat.add_zero, hans] using hq

/-- Linear-time 1-query collapse of `OracleQBF.Sat` on every reserved finite extension
`finiteOracle bstarQBF S`, reusing the exact same `OneQueryCandidate.program` in
`(3 * encodeTableNat S + 31) * (|x| + 1)` physical transitions. -/
theorem qbfSolver_decides (S : List Word) (hS : ∀ q ∈ S, ∃ z, q = true :: z) (x : Word) :
    evalCode (solverCode S) (finiteOracle bstarQBF S) x (solverCoeff S * (x.length + 1)) =
      some (qbfOracleSatBool (finiteOracle bstarQBF S) x) ∧
    (qbfOracleSatBool (finiteOracle bstarQBF S) x = true ↔
      OracleQBF.Sat (finiteOracle bstarQBF S) x) :=
  ⟨qbfSolver_eval S hS x, qbfOracleSatBool_iff_sat _ _⟩

/-- Oracles `A` for which `OracleQBF.Sat A` (`TQBF^A`) is decided by an `OracleTapeMachine`
within an explicit polynomial transition budget `c * (|x| + 1)^k`. -/
def QBFCollapsingOracle (A : Word → Bool) : Prop :=
  ∃ e c k : Nat, ∀ x : Word, ∃ b : Bool,
    evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
    (b = true ↔ OracleQBF.Sat A x)

/-- Every `true`-prefixed finite extension `finiteOracle bstarQBF S` is a `QBFCollapsingOracle`. -/
theorem finiteOracle_bstarQBF_collapsing (S : List Word) (hS : ∀ q ∈ S, ∃ z, q = true :: z) :
    QBFCollapsingOracle (finiteOracle bstarQBF S) :=
  ⟨solverCode S, solverCoeff S, 1, fun x =>
    ⟨_, Nat.pow_one _ ▸ (qbfSolver_decides S hS x).1, (qbfSolver_decides S hS x).2⟩⟩

/-- The base closure oracle `bstarQBF` itself is a `QBFCollapsingOracle`. -/
theorem bstarQBF_collapsing : QBFCollapsingOracle bstarQBF := by
  exact (show finiteOracle bstarQBF [] = bstarQBF from funext fun q => by simp [finiteOracle]) ▸
    finiteOracle_bstarQBF_collapsing [] (by simp)

/-- Purely existential `OracleQBF` over `OracleCircuit.testCircuit n` probing `FreshBlock.BlockTrue A n`. -/
def testOracleQBF (n : Nat) : OracleQBF :=
  ⟨List.replicate n true, testCircuit n⟩

/-- `testOracleQBF n` is a well-formed `OracleQBF`. -/
theorem testOracleQBF_wellFormed (n : Nat) : (testOracleQBF n).WellFormed :=
  ⟨testCircuit_wellFormed n, by simp [testOracleQBF, testCircuit]⟩

private theorem evalQBFGen_replicate_true (n : Nat) (g : Nat → Bool) :
    evalQBFGen (List.replicate n true) g = true ↔ ∃ a < 2 ^ n, g a = true := by
  induction n generalizing g with
  | zero => simp [evalQBFGen]
  | succ n ih =>
      simp only [List.replicate_succ, evalQBFGen, ↓reduceIte, Bool.or_eq_true, ih]
      exact ⟨fun h => h.elim (fun ⟨a, ha, hga⟩ => ⟨2 * a, by rw [Nat.pow_succ]; clear * - ha; omega, hga⟩)
          fun ⟨a, ha, hga⟩ => ⟨2 * a + 1, by rw [Nat.pow_succ]; clear * - ha; omega, hga⟩,
        fun ⟨a, ha, hga⟩ => (Nat.even_or_odd a).elim
          (fun ⟨k, hk⟩ => Or.inl ⟨k, by rw [Nat.pow_succ] at ha; clear * - ha hk; omega, (two_mul k ▸ hk) ▸ hga⟩)
          fun ⟨k, hk⟩ => Or.inr ⟨k, by rw [Nat.pow_succ] at ha; clear * - ha hk; omega, hk ▸ hga⟩⟩

private def ofBitsQBF : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBitsQBF bs

private theorem ofBitsQBF_lt_pow (z : Word) : ofBitsQBF z < 2 ^ z.length := by
  induction z with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih => rw [List.length_cons, Nat.pow_succ]; cases b <;> simp only [ofBitsQBF, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem bits_ofBitsQBF (z : Word) : FreshBlock.bits z.length (ofBitsQBF z) = z := by
  induction z with
  | nil => rfl
  | cons b bs ih =>
      simp only [FreshBlock.bits, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · cases b <;> simp [ofBitsQBF]
      · refine (List.map_congr_left fun i _ => ?_).trans ih
        simp only [Function.comp_apply, ofBitsQBF]
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.testBit_succ]
        · rw [Nat.mul_div_right _ (by decide : 0 < 2)]
        · rw [Nat.add_comm 1, Nat.mul_add_div (by decide : 0 < 2) (ofBitsQBF bs) 1]; rfl

/-- `testOracleQBF n` is satisfied over oracle `A` iff `FreshBlock.BlockTrue A n` holds. -/
theorem testOracleQBF_sat (A : Word → Bool) (n : Nat) :
    OracleQBF.Sat A (encodeOracleQBF (testOracleQBF n)) ↔ FreshBlock.BlockTrue A n := by
  unfold OracleQBF.Sat
  rw [parseOracleQBF_encodeOracleQBF _ (testOracleQBF_wellFormed n)]
  simp only [Option.some.injEq, exists_eq_left', OracleQBF.eval, testOracleQBF,
    List.length_replicate, evalQBFGen_replicate_true]
  exact ⟨fun ⟨a, _, ha⟩ => ⟨FreshBlock.bits n a, FreshBlock.bits_length n a,
      by simpa only [testCircuit_evaluate A n _ (FreshBlock.bits_length n a)] using ha⟩,
    fun ⟨z, hz, hAz⟩ => ⟨ofBitsQBF z, hz ▸ ofBitsQBF_lt_pow z,
      by rw [testCircuit_evaluate A n _ (FreshBlock.bits_length n _), ← hz, bits_ofBitsQBF z]; exact hAz⟩⟩

/-- Quadratic bit-length upper bound `|encodeOracleQBF (testOracleQBF n)| ≤ 16 * (n + 1) ^ 2`. -/
theorem testOracleQBF_size_bound (n : Nat) :
    (encodeOracleQBF (testOracleQBF n)).length ≤ 16 * (n + 1) ^ 2 := by
  simp only [encodeOracleQBF, testOracleQBF, List.length_append, OracleCircuit.unary_length, List.length_replicate, testCircuit_length, add_sq]; omega

/-- Unconditional uniform-oracle refutation for `TQBF^A`: no single oracle machine `e` decides
`OracleQBF.Sat A` across all `QBFCollapsingOracle A`, even when polynomial runtime is required
*only* on `bstarQBF` and arbitrary unbounded per-input fuel `t` is allowed on every other
`QBFCollapsingOracle A`. -/
theorem no_uniform_qbf_collapsing_solver_unbounded_fuel :
    ¬ ∃ e : Nat,
      (∃ c₀ k₀ : Nat, ∀ x : Word, ∃ b : Bool,
        evalCode e bstarQBF x (c₀ * (x.length + 1) ^ k₀) = some b ∧
        (b = true ↔ OracleQBF.Sat bstarQBF x)) ∧
      (∀ A : Word → Bool, QBFCollapsingOracle A → ∀ x : Word, ∃ t : Nat, ∃ b : Bool,
        evalCode e A x t = some b ∧ (b = true ↔ OracleQBF.Sat A x)) := by
  rintro ⟨e, ⟨c₀, k₀, hbase⟩, hother⟩
  let n₀ := FreshBlock.freshLength 16 2 c₀ k₀ 0 0
  let xs₀ := encodeOracleQBF (testOracleQBF n₀)
  let t₀ := c₀ * (xs₀.length + 1) ^ k₀
  have hspec := FreshBlock.freshLength_spec (fun n => (encodeOracleQBF (testOracleQBF n)).length)
    16 2 c₀ k₀ 0 0 testOracleQBF_size_bound
  obtain ⟨b₀, hb₀_eval, hb₀_iff⟩ := hbase xs₀
  obtain rfl : b₀ = false := by cases b₀ with | false => rfl | true =>
    obtain ⟨_, _, hz⟩ := (testOracleQBF_sat bstarQBF n₀).mp (hb₀_iff.mp rfl); simp at hz
  obtain ⟨q, hq_choose⟩ := FreshBlock.choose_exists n₀ t₀ (transcriptCode e bstarQBF xs₀ t₀) hspec.2.2 (transcriptCode_length_le _ _ _ _)
  obtain ⟨hq_cand, _, hq_unasked⟩ := FreshBlock.choose_sound n₀ t₀ _ q hq_choose
  obtain ⟨z, hz_len, hq_eq⟩ := FreshBlock.candidate_in_block n₀ t₀ q hq_cand
  obtain ⟨t₁, b₁, hb₁_eval, hb₁_iff⟩ := hother (finiteOracle bstarQBF [q])
    (finiteOracle_bstarQBF_collapsing [q] fun w hw => (List.mem_singleton.mp hw) ▸ ⟨z, hq_eq⟩) xs₀
  obtain rfl : b₁ = true := hb₁_iff.mpr ((testOracleQBF_sat (finiteOracle bstarQBF [q]) n₀).mpr
    ⟨z, hz_len, by simp [finiteOracle, ← hq_eq]⟩)
  have heval_same : evalCode e (finiteOracle bstarQBF [q]) xs₀ t₀ = evalCode e bstarQBF xs₀ t₀ := by
    rw [evalCode_corresponds, evalCode_corresponds]
    exact OracleFuel.eval_eq_of_transcript_agreement _ _ _ _ _ fun w hw => by
      simp [finiteOracle, show w ≠ q from fun h => hq_unasked (h ▸ (by simpa [transcriptCode_corresponds] using hw))]
  exact Bool.noConfusion (evalCode_unique hb₁_eval (heval_same.trans hb₀_eval))

/-- Polynomial-clock corollary: no single oracle machine `e` decides `OracleQBF.Sat A` in
oracle-dependent polynomial time across all `QBFCollapsingOracle A`. -/
theorem no_uniform_qbf_collapsing_solver :
    ¬ ∃ e : Nat, ∀ A : Word → Bool, QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleQBF.Sat A x) :=
  fun ⟨e, he⟩ => no_uniform_qbf_collapsing_solver_unbounded_fuel
    ⟨e, he bstarQBF bstarQBF_collapsing, fun A hA x => let ⟨_, _, hck⟩ := he A hA; ⟨_, hck x⟩⟩

end OracleQBFClosure

end PNP.SelfReduciblePSPACE
