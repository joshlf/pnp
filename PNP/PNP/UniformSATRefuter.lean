import PNP.SATCertificate

/-!
# Uniform SAT Refuters, Bellman Defect Projection, and the GST Self-Reduction Dichotomy

This module develops uniform refutation of candidate polynomial-time `SAT` deciders via
local Bellman defects and Gutfreund–Shaltiel–Ta-Shma (GST) downward self-reduction:

1. **Local Bellman & Malformedness Defect Projection (`hasLocalDefect`, `defectCandidates`):**
   Every failure of `ClockedDiagonal.CorrectWithinClock CodedClockedFamily.run SATCertificate.satWord w`
   projects to an input word `xs` with `hasLocalDefect w xs = true` (either a malformed word not
   rejected with `some false`, or an encoded formula failing `LocalCorrectness.localTest`), and
   `defectCandidates xs` (at most 3 words, each of length `≤ xs.length` by strict restriction
   shrinkage `encodeFormula_restrict_length_lt`) produces an explicit `satWord` counterexample.
2. **Impossibility of Naive Single-Query Self-Defeat (`naive_single_query_self_defeat_false`):**
   A single decision query to candidate `w` on a satisfiable formula `Ψ` (including `w`'s own
   defect-existence Tseitin/Cook–Levin formula) cannot refute `w`: the 1-step always-`true`
   candidate `alwaysTrueCand` has genuine local defects yet agrees with `satWord` on every
   satisfiable formula `Ψ`.
3. **Unconditional GST Downward Self-Reduction Refuter (`selfReduce_dichotomy`,
   `gst_self_reduction_refuter`, `not_inP_satWord_iff_gst_refuter`):**
   Running `w`-guided downward Boolean self-reduction (`candidateSelfReduce` / `selfReduceWord`)
   on any satisfiable formula `f` either finds a true satisfying assignment or exposes an explicit
   decision/timeout error against `satWord` along the `n`-query path. Combining this dichotomy with
   `SATCertificate.compileDAG` / `SATCertificate.compileTableauWord` (`tableauDAG_spec`) yields an
   explicit `Primrec₂` polynomial-size refuter candidate list `gstRefuterCandidates w m` using at
   most `|Ψ(w, m)|` calls to `CodedClockedFamily.run w`.
-/

set_option maxHeartbeats 1600000

namespace PNP.UniformSATRefuter

open PNP.FiniteSearch PNP.LocalCorrectness PNP.ClockedDiagonal
open PNP.CodedClockedFamily PNP.SATCertificate

/-- Alias for binary words (`List Bool`) representing encoded formulas and machine inputs. -/
abbrev Word := List Bool

/-! ## Section 1: Word-Level Restriction, `hasLocalDefect`, and `defectCandidates` -/

/-- Finite-state bit transducer computing `encodeFormula (f.restrict bit)` directly on raw
encoded formula words `xs = encodeFormula f` (`f : Formula (n + 1)`), avoiding dependent
`Formula` decoding in `Primrec` and circuit constructions. -/
def restStep (bit : Bool) (st : Nat × Word) (b : Bool) : Nat × Word :=
  match st.1 with
  | 0 => if b then (1, []) else (7, [])
  | 1 => if b then (1, st.2 ++ [true]) else (2, st.2 ++ [false])
  | 2 => if b then (4, st.2) else (3, st.2 ++ [false])
  | 3 => (2, st.2 ++ [b])
  | 4 => if b then (5, st.2) else (2, st.2 ++ [true, false])
  | 5 => if b then (6, st.2) else (7, [])
  | 6 =>
      if b then (8, st.2 ++ [true, true, true])
      else (2, st.2 ++ (if bit then [false, true, false, false] else [false, false]))
  | 8 => if b then (8, st.2 ++ [true]) else (2, st.2 ++ [false])
  | _ => (7, [])

/-- Runs the finite-state transducer `restStep bit` over raw word `xs` to compute the encoded restriction `f.restrict bit`. -/
def restrictWord (xs : Word) (bit : Bool) : Word :=
  (xs.foldl (restStep bit) (0, [])).2

private theorem foldl_restStep_unary1 (bit : Bool) (k : Nat) (acc rest : Word) :
    (List.replicate k true ++ false :: rest).foldl (restStep bit) (1, acc) =
      rest.foldl (restStep bit) (2, acc ++ unary k) := by
  induction k generalizing acc with
  | zero => simp [restStep, unary]
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, List.foldl_cons, restStep, ↓reduceIte]
      rw [ih (acc ++ [true])]
      simp [unary, List.replicate_succ, List.append_assoc]

private theorem foldl_restStep_unary8 (bit : Bool) (k : Nat) (acc rest : Word) :
    (List.replicate k true ++ false :: rest).foldl (restStep bit) (8, acc) =
      rest.foldl (restStep bit) (2, acc ++ unary k) := by
  induction k generalizing acc with
  | zero => simp [restStep, unary]
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, List.foldl_cons, restStep, ↓reduceIte]
      rw [ih (acc ++ [true])]
      simp [unary, List.replicate_succ, List.append_assoc]

private theorem foldl_restStep_encodeBody {n : Nat} (bit : Bool) (f : Formula (n + 1)) :
    ∀ (acc rest : Word),
      (encodeBody f ++ rest).foldl (restStep bit) (2, acc) =
        rest.foldl (restStep bit) (2, acc ++ encodeBody (f.restrict bit)) := by
  induction f with
  | falsum =>
      intro acc rest
      simp [encodeBody, Formula.restrict, restStep, List.append_assoc]
  | neg g ih =>
      intro acc rest
      simp only [encodeBody, Formula.restrict, List.cons_append, List.nil_append, List.foldl_cons,
        restStep, Bool.false_eq_true, ↓reduceIte, List.append_assoc]
      rw [ih (acc ++ [false, true]) rest]
      simp [List.append_assoc]
  | conj g₁ g₂ ih₁ ih₂ =>
      intro acc rest
      simp only [encodeBody, Formula.restrict, List.cons_append, List.nil_append, List.append_assoc,
        List.foldl_cons, restStep, ↓reduceIte, Bool.false_eq_true]
      rw [ih₁ (acc ++ [true, false]) (encodeBody g₂ ++ rest), ih₂ _ rest]
      simp [List.append_assoc]
  | var i =>
      intro acc rest
      refine Fin.cases ?_ (fun j => ?_) i
      · cases bit <;>
          simp [encodeBody, unary, Formula.restrict, restStep]
      · simp only [encodeBody, unary, Fin.val_succ, List.replicate_succ, Formula.restrict,
          Fin.cases_succ, List.cons_append, List.nil_append, List.append_assoc, List.foldl_cons,
          restStep, ↓reduceIte]
        rw [foldl_restStep_unary8 bit j.val (acc ++ [true, true, true]) rest]
        simp [unary, List.append_assoc]

/-- On any well-formed encoded formula `encodeFormula f`, `restrictWord` computes `encodeFormula (f.restrict bit)` exactly. -/
@[simp] theorem restrictWord_encodeFormula {n : Nat} (f : Formula (n + 1)) (bit : Bool) :
    restrictWord (encodeFormula f) bit = encodeFormula (f.restrict bit) := by
  have h1 := foldl_restStep_unary1 bit n [] (encodeBody f)
  have hb := foldl_restStep_encodeBody bit f (unary n) []
  simp only [List.nil_append, List.append_nil] at h1 hb
  have h0 : (encodeFormula f).foldl (restStep bit) (0, []) =
      (encodeBody f).foldl (restStep bit) (2, unary n) := by
    simpa [encodeFormula, unary, List.replicate_succ, List.append_assoc, restStep] using h1
  unfold restrictWord
  rw [h0.trans hb]
  simp [encodeFormula]

/-- The single-bit transition step `restStep` of the word-level restriction transducer is primitive recursive. -/
theorem restStep_primrec :
    Primrec (fun p : Bool × ((Nat × Word) × Bool) => restStep p.1 p.2.1 p.2.2) := by
  let Dom := Bool × ((Nat × Word) × Bool)
  have bit : Primrec (fun p : Dom => p.1) := Primrec.fst
  have q : Primrec (fun p : Dom => p.2.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have acc : Primrec (fun p : Dom => p.2.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have b : Primrec (fun p : Dom => p.2.2) := Primrec.snd.comp Primrec.snd
  have appC (w : Word) : Primrec (fun p : Dom => p.2.1.2 ++ w) :=
    Primrec.list_append.comp acc (Primrec.const w)
  have err : Primrec (fun _ : Dom => (7, ([] : Word))) := Primrec.const (7, [])
  have s0 := Primrec.cond b (Primrec.const (1, ([] : Word))) err
  have s1 := Primrec.cond b ((Primrec.const 1).pair (appC [true]))
    ((Primrec.const 2).pair (appC [false]))
  have s2 := Primrec.cond b ((Primrec.const 4).pair acc)
    ((Primrec.const 3).pair (appC [false]))
  have s3 := (Primrec.const 2).pair
    (Primrec.list_append.comp acc (Primrec.list_cons.comp b (Primrec.const [])))
  have s4 := Primrec.cond b ((Primrec.const 5).pair acc)
    ((Primrec.const 2).pair (appC [true, false]))
  have s5 := Primrec.cond b ((Primrec.const 6).pair acc) err
  have s6 := Primrec.cond b ((Primrec.const 8).pair (appC [true, true, true]))
    ((Primrec.const 2).pair
      (Primrec.cond bit (appC [false, true, false, false]) (appC [false, false])))
  have s8 := Primrec.cond b ((Primrec.const 8).pair (appC [true]))
    ((Primrec.const 2).pair (appC [false]))
  refine (Primrec.ite (Primrec.eq.comp q (Primrec.const 0)) s0 <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 1)) s1 <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 2)) s2 <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 3)) s3 <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 4)) s4 <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 5)) s5 <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 6)) s6 <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 8)) s8 err).of_eq fun ⟨bitv, ⟨⟨qv, accv⟩, bv⟩⟩ => ?_
  match qv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 8 => cases bv <;> rfl
  | 6 => cases bitv <;> cases bv <;> rfl
  | k + 9 =>
      have h : k + 9 ≠ 0 ∧ k + 9 ≠ 1 ∧ k + 9 ≠ 2 ∧ k + 9 ≠ 3 ∧ k + 9 ≠ 4 ∧ k + 9 ≠ 5 ∧ k + 9 ≠ 6 ∧ k + 9 ≠ 8 := by omega
      simp only [h, ↓reduceIte, restStep]

/-- Word-level formula restriction `restrictWord` is primitive recursive in both arguments. -/
theorem restrictWord_primrec : Primrec₂ restrictWord :=
  Primrec.snd.comp <|
    Primrec.list_foldl Primrec.fst (Primrec.const (0, ([] : Word)))
      (restStep_primrec.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂

/-- Local Bellman or malformedness defect predicate for packed candidate `w : Nat` on `xs : Word`:
returns `true` iff either `xs` is malformed (`decodeFormula xs = none`) and `run w xs ≠ some false`,
or `xs` decodes to `⟨n, f⟩` and `localTest (candidateRun w) f = false`. -/
def hasLocalDefect (w : Nat) (xs : Word) : Bool :=
  match decodeFormula xs with
  | none => CodedClockedFamily.run w xs != some false
  | some ⟨_, f⟩ => !localTest (candidateRun w) f

/-- Semantic characterization of `hasLocalDefect w xs`: holds iff either `xs` is malformed and not rejected by `w`, or `xs` decodes to a formula failing `localTest (candidateRun w)`. -/
theorem hasLocalDefect_iff (w : Nat) (xs : Word) :
    hasLocalDefect w xs = true ↔
      (decodeFormula xs = none ∧ CodedClockedFamily.run w xs ≠ some false) ∨
        ∃ (n : Nat) (f : Formula n),
          decodeFormula xs = some ⟨n, f⟩ ∧ localTest (candidateRun w) f = false := by
  rcases hd : decodeFormula xs with _ | ⟨n, f⟩
  · simp [hasLocalDefect, hd, bne_iff_ne]
  · constructor
    · intro h
      refine Or.inr ⟨n, f, rfl, ?_⟩
      simpa [hasLocalDefect, hd] using h
    · rintro (⟨hnone, _⟩ | ⟨n', f', hsome, hlt⟩)
      · cases hnone
      · injection hsome with hsig
        cases hsig
        simpa [hasLocalDefect, hd] using hlt

private theorem evalZeroFormula_eq_elim0 (f : Formula 0) :
    f.eval (fun i : Fin 0 => (0 : Nat).testBit i.val) = f.eval Fin.elim0 :=
  congrArg f.eval (funext fun i => i.elim0)

/-- Non-dependent rewrite of `hasLocalDefect` via `evalFormulaNat _ 0` and `restrictWord`. -/
theorem hasLocalDefect_eq (w : Nat) (xs : Word) :
    hasLocalDefect w xs =
      match evalFormulaNat xs 0 with
      | none => CodedClockedFamily.run w xs != some false
      | some b0 =>
          if xs.head? == some true then
            match CodedClockedFamily.run w xs,
                  CodedClockedFamily.run w (restrictWord xs false),
                  CodedClockedFamily.run w (restrictWord xs true) with
            | some b, some r0, some r1 => b != (r0 || r1)
            | _, _, _ => true
          else
            CodedClockedFamily.run w xs != some b0 := by
  rw [evalFormulaNat_eq]
  rcases hd : decodeFormula xs with _ | ⟨n, f⟩
  · simp [hasLocalDefect, hd]
  · obtain rfl := decodeFormula_sound hd
    cases n with
    | zero =>
        have hhd : (encodeFormula f).head? = some false := by
          simp [encodeFormula, unary]
        rw [hasLocalDefect, decodeFormula_encodeFormula, hhd]
        dsimp only
        rw [evalZeroFormula_eq_elim0]
        simp only [beq_iff_eq, Option.some.injEq, Bool.false_eq_true, ↓reduceIte,
          localTest, candidateRun]
        cases CodedClockedFamily.run w (encodeFormula f) with
        | none => rfl
        | some b => cases b <;> cases f.eval Fin.elim0 <;> rfl
    | succ n =>
        have hhd : (encodeFormula f).head? = some true := by
          simp [encodeFormula, unary, List.replicate_succ]
        rw [hasLocalDefect, decodeFormula_encodeFormula, hhd]
        dsimp only
        rw [restrictWord_encodeFormula, restrictWord_encodeFormula]
        simp only [beq_self_eq_true, ↓reduceIte, localTest, candidateRun]
        rcases CodedClockedFamily.run w (encodeFormula f) with _ | ⟨_ | _⟩ <;>
          rcases CodedClockedFamily.run w (encodeFormula (f.restrict false)) with _ | ⟨_ | _⟩ <;>
          rcases CodedClockedFamily.run w (encodeFormula (f.restrict true)) with _ | ⟨_ | _⟩ <;>
          rfl

private theorem tokStep_primrec' : Primrec₂ tokStep := by
  have ph : Primrec (fun p : TokState × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
  have n : Primrec (fun p : TokState × Bool => p.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have cur : Primrec (fun p : TokState × Bool => p.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have rev : Primrec (fun p : TokState × Bool => p.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have b : Primrec (fun p : TokState × Bool => p.2) := Primrec.snd
  have mkSt {cph cn ccur : TokState × Bool → Nat} {crev : TokState × Bool → List Nat}
      (hph : Primrec cph) (hn : Primrec cn) (hcur : Primrec ccur) (hrev : Primrec crev) :
      Primrec (fun p => (cph p, (cn p, (ccur p, crev p)))) :=
    hph.pair (hn.pair (hcur.pair hrev))
  have err := mkSt (Primrec.const 6) (Primrec.const 0) (Primrec.const 0) (Primrec.const [])
  have br5 := Primrec.cond b
    (mkSt (Primrec.const 5) n (Primrec.succ.comp cur) rev)
    (Primrec.ite (Primrec.nat_lt.comp cur n)
      (mkSt (Primrec.const 1) n (Primrec.const 0)
        (Primrec.list_cons.comp (Primrec.nat_add.comp cur (Primrec.const 3)) rev))
      err)
  have br4 := Primrec.cond b (mkSt (Primrec.const 5) n (Primrec.const 0) rev) err
  have br3 := Primrec.cond b (mkSt (Primrec.const 4) n (Primrec.const 0) rev)
    (mkSt (Primrec.const 1) n (Primrec.const 0) (Primrec.list_cons.comp (Primrec.const 2) rev))
  have br2 := Primrec.cond b
    (mkSt (Primrec.const 1) n (Primrec.const 0) (Primrec.list_cons.comp (Primrec.const 1) rev))
    (mkSt (Primrec.const 1) n (Primrec.const 0) (Primrec.list_cons.comp (Primrec.const 0) rev))
  have br1 := Primrec.cond b (mkSt (Primrec.const 3) n (Primrec.const 0) rev)
    (mkSt (Primrec.const 2) n (Primrec.const 0) rev)
  have br0 := Primrec.cond b
    (mkSt (Primrec.const 0) (Primrec.succ.comp n) (Primrec.const 0) (Primrec.const []))
    (mkSt (Primrec.const 1) n (Primrec.const 0) (Primrec.const []))
  refine (Primrec.ite (Primrec.eq.comp ph (Primrec.const 0)) br0 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 1)) br1 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 2)) br2 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 3)) br3 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 4)) br4 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 5)) br5 err).of_eq fun ⟨⟨phv, nv, curv, revv⟩, bit⟩ => ?_
  match phv with
  | 0 | 1 | 2 | 3 | 4 | 5 => cases bit <;> rfl
  | k + 6 =>
      have h : k + 6 ≠ 0 ∧ k + 6 ≠ 1 ∧ k + 6 ≠ 2 ∧ k + 6 ≠ 3 ∧ k + 6 ≠ 4 ∧ k + 6 ≠ 5 := by omega
      simp only [h, ↓reduceIte, tokStep]

private theorem evalZeroWord_primrec : Primrec (fun xs : Word => evalFormulaNat xs 0) := by
  have htok : Primrec tokenize :=
    Primrec.list_foldl Primrec.id (Primrec.const (0, (0, (0, []))))
      (tokStep_primrec'.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have hrpn0 : Primrec₂ (rpnStep 0) := by
    have ok : Primrec (fun p : (Bool × List Bool) × Nat => p.1.1) := Primrec.fst.comp Primrec.fst
    have stk : Primrec (fun p : (Bool × List Bool) × Nat => p.1.2) := Primrec.snd.comp Primrec.fst
    have tok : Primrec (fun p : (Bool × List Bool) × Nat => p.2) := Primrec.snd
    have hd1 := Primrec.option_getD.comp (Primrec.list_head?.comp stk) (Primrec.const false)
    have tl1 := Primrec.list_tail.comp stk
    have hd2 := Primrec.option_getD.comp (Primrec.list_head?.comp tl1) (Primrec.const false)
    have tl2 := Primrec.list_tail.comp tl1
    have fail : Primrec (fun _ : (Bool × List Bool) × Nat => (false, ([] : List Bool))) :=
      Primrec.const (false, [])
    have pushF := (Primrec.const true).pair (Primrec.list_cons.comp (Primrec.const false) stk)
    have c1 := Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) (Primrec.list_length.comp stk))
      ((Primrec.const true).pair (Primrec.list_cons.comp (Primrec.not.comp hd1) tl1)) fail
    have c2 := Primrec.ite (Primrec.nat_le.comp (Primrec.const 2) (Primrec.list_length.comp stk))
      ((Primrec.const true).pair (Primrec.list_cons.comp (Primrec.and.comp hd1 hd2) tl2)) fail
    refine (Primrec.cond (Primrec.not.comp ok) fail <|
      Primrec.ite (Primrec.eq.comp tok (Primrec.const 1)) c1 <|
      Primrec.ite (Primrec.eq.comp tok (Primrec.const 2)) c2 pushF).of_eq fun ⟨⟨okv, stkv⟩, tokv⟩ => ?_
    cases okv with
    | false => simp [rpnStep]
    | true =>
        match tokv with
        | 0 => simp [rpnStep]
        | 1 => rcases stkv with _ | ⟨b, tl⟩ <;> simp [rpnStep]
        | 2 => rcases stkv with _ | ⟨b₁, _ | ⟨b₂, tl⟩⟩ <;> simp [rpnStep]
        | k + 3 => simp [rpnStep]
  have rev : Primrec (fun xs : Word => (tokenize xs).2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp htok))
  have rpn : Primrec (fun xs : Word => (tokenize xs).2.2.2.foldl (rpnStep 0) (true, [])) :=
    Primrec.list_foldl rev (Primrec.const (true, ([] : List Bool)))
      (hrpn0.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  have r_ok := Primrec.fst.comp rpn
  have r_stk := Primrec.snd.comp rpn
  have out := Primrec.cond r_ok
    (Primrec.ite (Primrec.eq.comp (Primrec.list_length.comp r_stk) (Primrec.const 1))
      (Primrec.list_head?.comp r_stk) (Primrec.const (none : Option Bool)))
    (Primrec.const (none : Option Bool))
  refine (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp htok) (Primrec.const 1))
    out (Primrec.const (none : Option Bool))).of_eq fun xs => ?_
  simp only [evalFormulaNat]
  split
  · rcases (tokenize xs).2.2.2.foldl (rpnStep 0) (true, []) with ⟨ok, stk⟩
    cases ok with
    | false => rfl
    | true => rcases stk with _ | ⟨b, _ | _⟩ <;> simp
  · rfl

private theorem uDefect_prim_bool (a b c : Option Bool) :
    cond (a.isSome && (b.isSome && c.isSome))
      (!(a.getD false == (b.getD false || c.getD false))) true =
      match a, b, c with | some x, some r0, some r1 => x != (r0 || r1) | _, _, _ => true := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rcases c with _ | _ | _ <;> rfl

/-- Local defect detection `hasLocalDefect` is primitive recursive in `(w, xs)`. -/
theorem hasLocalDefect_primrec : Primrec₂ hasLocalDefect := by
  let Dom := Nat × Word
  have w : Primrec (fun p : Dom => p.1) := Primrec.fst
  have xs : Primrec (fun p : Dom => p.2) := Primrec.snd
  have ev0 := evalZeroWord_primrec.comp xs
  have r_xs := CodedClockedFamily.run_primrec.comp w xs
  have r_f := CodedClockedFamily.run_primrec.comp w
    (restrictWord_primrec.comp xs (Primrec.const false))
  have r_t := CodedClockedFamily.run_primrec.comp w
    (restrictWord_primrec.comp xs (Primrec.const true))
  have malBr : Primrec (fun p : Dom => CodedClockedFamily.run p.1 p.2 != some false) :=
    (Primrec.ite (Primrec.eq.comp r_xs (Primrec.const (some false)))
      (Primrec.const false) (Primrec.const true)).of_eq fun p => by
      cases CodedClockedFamily.run p.1 p.2 with
      | none => rfl
      | some b => cases b <;> rfl
  have succBr : Primrec (fun p : Dom =>
      match CodedClockedFamily.run p.1 p.2,
            CodedClockedFamily.run p.1 (restrictWord p.2 false),
            CodedClockedFamily.run p.1 (restrictWord p.2 true) with
      | some b, some r0, some r1 => b != (r0 || r1)
      | _, _, _ => true) := by
    have allSome : Primrec (fun p : Dom =>
        (CodedClockedFamily.run p.1 p.2).isSome &&
        ((CodedClockedFamily.run p.1 (restrictWord p.2 false)).isSome &&
        (CodedClockedFamily.run p.1 (restrictWord p.2 true)).isSome)) :=
      Primrec.and.comp (Primrec.option_isSome.comp r_xs)
        (Primrec.and.comp (Primrec.option_isSome.comp r_f) (Primrec.option_isSome.comp r_t))
    have bv := Primrec.option_getD.comp r_xs (Primrec.const false)
    have r0v := Primrec.option_getD.comp r_f (Primrec.const false)
    have r1v := Primrec.option_getD.comp r_t (Primrec.const false)
    exact (Primrec.cond allSome
      (Primrec.not.comp (Primrec.beq.comp bv (Primrec.or.comp r0v r1v)))
      (Primrec.const true)).of_eq fun _ => uDefect_prim_bool _ _ _
  have hdTrue : Primrec (fun p : Dom => p.2.head? == some true) :=
    (Primrec.ite (Primrec.eq.comp (Primrec.list_head?.comp xs) (Primrec.const (some true)))
      (Primrec.const true) (Primrec.const false)).of_eq fun p => by
      rcases p.2.head? with _ | false | true <;> rfl
  have zeroNe : Primrec (fun q : Dom × Bool => CodedClockedFamily.run q.1.1 q.1.2 != some q.2) :=
    (Primrec.ite (Primrec.eq.comp (r_xs.comp Primrec.fst) (Primrec.option_some.comp Primrec.snd))
      (Primrec.const false) (Primrec.const true)).of_eq fun q => by
      cases CodedClockedFamily.run q.1.1 q.1.2 with
      | none => cases q.2 <;> rfl
      | some b => cases b <;> cases q.2 <;> rfl
  have someBr : Primrec₂ (fun (p : Dom) (b0 : Bool) =>
      if p.2.head? == some true then
        match CodedClockedFamily.run p.1 p.2,
              CodedClockedFamily.run p.1 (restrictWord p.2 false),
              CodedClockedFamily.run p.1 (restrictWord p.2 true) with
        | some b, some r0, some r1 => b != (r0 || r1)
        | _, _, _ => true
      else CodedClockedFamily.run p.1 p.2 != some b0) :=
    (Primrec.cond (hdTrue.comp Primrec.fst) (succBr.comp Primrec.fst) zeroNe).to₂.of_eq
      fun _ _ => by simp [Bool.cond_eq_ite]
  refine (Primrec.option_casesOn ev0 malBr someBr).of_eq fun ⟨wv, xsv⟩ => ?_
  rw [hasLocalDefect_eq]
  cases evalFormulaNat xsv 0 <;> simp

/-- Candidate `w` fails to decide `satWord` within its clock iff it either fails to reject a malformed input or violates `localTest` on some formula. -/
theorem not_correctWithinClock_iff_local_or_malformed_defect (w : Nat) :
    ¬CorrectWithinClock CodedClockedFamily.run satWord w ↔
      (∃ xs : Word, decodeFormula xs = none ∧ CodedClockedFamily.run w xs ≠ some false) ∨
        ∃ (n : Nat) (f : Formula n), localTest (candidateRun w) f = false := by
  rw [correctWithinClock_satWord_iff_localTests, PassesLocalTests]
  constructor
  · intro h
    by_cases hmal : ∃ xs : Word, decodeFormula xs = none ∧ CodedClockedFamily.run w xs ≠ some false
    · exact Or.inl hmal
    · refine Or.inr ?_
      by_contra hloc
      apply h
      refine ⟨fun n f => ?_, fun xs hnone => ?_⟩
      · cases ht : localTest (candidateRun w) f with
        | true => rfl
        | false => exact False.elim (hloc ⟨n, f, ht⟩)
      · by_contra hne
        exact hmal ⟨xs, hnone, hne⟩
  · rintro (⟨xs, hnone, hne⟩ | ⟨n, f, hlt⟩) ⟨hpass, hmal⟩
    · exact hne (hmal xs hnone)
    · rw [hpass n f] at hlt
      cases hlt

/-- Global-to-local defect projection: `w` fails to decide `satWord` within its clock iff there exists a word `xs` with `hasLocalDefect w xs = true`. -/
theorem not_correctWithinClock_iff_exists_defect (w : Nat) :
    ¬CorrectWithinClock CodedClockedFamily.run satWord w ↔
      ∃ xs : Word, hasLocalDefect w xs = true := by
  rw [not_correctWithinClock_iff_local_or_malformed_defect]
  constructor
  · rintro (⟨xs, hnone, hne⟩ | ⟨n, f, hlt⟩)
    · exact ⟨xs, (hasLocalDefect_iff w xs).mpr (Or.inl ⟨hnone, hne⟩)⟩
    · exact ⟨encodeFormula f, (hasLocalDefect_iff w (encodeFormula f)).mpr
        (Or.inr ⟨n, f, decodeFormula_encodeFormula f, hlt⟩)⟩
  · rintro ⟨xs, hdef⟩
    rcases (hasLocalDefect_iff w xs).mp hdef with ⟨hnone, hne⟩ | ⟨n, f, _, hlt⟩
    · exact Or.inl ⟨xs, hnone, hne⟩
    · exact Or.inr ⟨n, f, hlt⟩

/-- Explicit computable witness-expansion function returning at most 3 words of length `≤ xs.length`:
`[xs]` if `xs` is malformed or `0`-variable, and `[xs, encodeFormula (f.restrict false),
encodeFormula (f.restrict true)]` when `xs` encodes an `(n + 1)`-variable formula `f`. -/
def defectCandidates (xs : Word) : List Word :=
  match decodeFormula xs with
  | none => [xs]
  | some ⟨0, _⟩ => [xs]
  | some ⟨_ + 1, f⟩ =>
      [xs, encodeFormula (f.restrict false), encodeFormula (f.restrict true)]

/-- `defectCandidates xs` emits at most 3 candidate counterexample words (`xs` and its two 1-bit restrictions). -/
theorem defectCandidates_length_le_three (xs : Word) :
    (defectCandidates xs).length ≤ 3 := by
  unfold defectCandidates
  rcases decodeFormula xs with _ | ⟨_ | n, f⟩ <;> simp

/-- Explicit non-dependent characterization of `defectCandidates xs` via `evalFormulaNat xs 0` and `restrictWord`. -/
theorem defectCandidates_eq (xs : Word) :
    defectCandidates xs =
      match evalFormulaNat xs 0 with
      | none => [xs]
      | some _ =>
          if xs.head? == some true then
            [xs, restrictWord xs false, restrictWord xs true]
          else [xs] := by
  rw [evalFormulaNat_eq]
  rcases hd : decodeFormula xs with _ | ⟨n, f⟩
  · simp [defectCandidates, hd]
  · obtain rfl := decodeFormula_sound hd
    cases n with
    | zero =>
        have hhd : (encodeFormula f).head? = some false := by simp [encodeFormula, unary]
        simp [defectCandidates, hhd]
    | succ n =>
        have hhd : (encodeFormula f).head? = some true := by
          simp [encodeFormula, unary, List.replicate_succ]
        simp [defectCandidates, hhd]

/-- The local counterexample candidate generator `defectCandidates` is primitive recursive. -/
theorem defectCandidates_primrec : Primrec defectCandidates := by
  have single : Primrec (fun xs : Word => [xs]) :=
    Primrec.list_cons.comp Primrec.id (Primrec.const [])
  have triple : Primrec (fun xs : Word =>
      [xs, restrictWord xs false, restrictWord xs true]) :=
    Primrec.list_cons.comp Primrec.id
      (Primrec.list_cons.comp (restrictWord_primrec.comp Primrec.id (Primrec.const false))
        (Primrec.list_cons.comp (restrictWord_primrec.comp Primrec.id (Primrec.const true))
          (Primrec.const [])))
  have hdTrue : Primrec (fun xs : Word => xs.head? == some true) :=
    (Primrec.ite (Primrec.eq.comp Primrec.list_head? (Primrec.const (some true)))
      (Primrec.const true) (Primrec.const false)).of_eq fun xs => by
      rcases xs.head? with _ | false | true <;> rfl
  refine (Primrec.option_casesOn evalZeroWord_primrec single
    (Primrec.cond (hdTrue.comp Primrec.fst) (triple.comp Primrec.fst)
      (single.comp Primrec.fst)).to₂).of_eq fun xs => ?_
  rw [defectCandidates_eq]
  cases evalFormulaNat xs 0 <;> simp [Bool.cond_eq_ite]

/-- Every candidate word `y ∈ defectCandidates xs` has bit-length at most `xs.length`. -/
theorem defectCandidates_mem_length_le {xs y : Word} (hy : y ∈ defectCandidates xs) :
    y.length ≤ xs.length := by
  unfold defectCandidates at hy
  rcases hd : decodeFormula xs with _ | ⟨_ | n, f⟩ <;> rw [hd] at hy
  · simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _
  · simp only [List.mem_singleton] at hy; subst hy; exact Nat.le_refl _
  · obtain rfl := decodeFormula_sound hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (encodeFormula_restrict_length_lt f false)
    · exact Nat.le_of_lt (encodeFormula_restrict_length_lt f true)

/-- Any local defect `hasLocalDefect w xs = true` guarantees an explicit `satWord` counterexample `y ∈ defectCandidates xs` with `y.length ≤ xs.length`. -/
theorem defect_yields_explicit_counterexample {w : Nat} {xs : Word}
    (hdef : hasLocalDefect w xs = true) :
    ∃ y ∈ defectCandidates xs,
      y.length ≤ xs.length ∧ CodedClockedFamily.run w y ≠ some (satWord y) := by
  rcases (hasLocalDefect_iff w xs).mp hdef with ⟨hnone, hne⟩ | ⟨n, f, hd, hlt⟩
  · refine ⟨xs, by simp [defectCandidates, hnone], Nat.le_refl _, ?_⟩
    rwa [satWord_malformed hnone]
  · obtain rfl := decodeFormula_sound hd
    cases n with
    | zero =>
        refine ⟨encodeFormula f, by simp [defectCandidates], Nat.le_refl _, ?_⟩
        intro hrun
        have hok : localTest (candidateRun w) f = true :=
          (localTest_zero_iff (candidateRun w) f).mpr
            (by simpa [candidateRun, satWord_encodeFormula, sat] using hrun)
        rw [hok] at hlt
        cases hlt
    | succ n =>
        by_contra hall
        have hmem_self : encodeFormula f ∈ defectCandidates (encodeFormula f) := by
          simp [defectCandidates]
        have hmem_f : encodeFormula (f.restrict false) ∈ defectCandidates (encodeFormula f) := by
          simp [defectCandidates]
        have hmem_t : encodeFormula (f.restrict true) ∈ defectCandidates (encodeFormula f) := by
          simp [defectCandidates]
        have h_self : CodedClockedFamily.run w (encodeFormula f) =
            some (satWord (encodeFormula f)) := by
          by_contra hne
          exact hall ⟨encodeFormula f, hmem_self, Nat.le_refl _, hne⟩
        have h_rf : CodedClockedFamily.run w (encodeFormula (f.restrict false)) =
            some (satWord (encodeFormula (f.restrict false))) := by
          by_contra hne
          exact hall ⟨encodeFormula (f.restrict false), hmem_f,
            Nat.le_of_lt (encodeFormula_restrict_length_lt f false), hne⟩
        have h_rt : CodedClockedFamily.run w (encodeFormula (f.restrict true)) =
            some (satWord (encodeFormula (f.restrict true))) := by
          by_contra hne
          exact hall ⟨encodeFormula (f.restrict true), hmem_t,
            Nat.le_of_lt (encodeFormula_restrict_length_lt f true), hne⟩
        have hok : localTest (candidateRun w) f = true :=
          (localTest_succ_iff (candidateRun w) n f).mpr
            ⟨sat (f.restrict false), sat (f.restrict true),
              by simpa [candidateRun] using h_rf,
              by simpa [candidateRun] using h_rt,
              by simpa [candidateRun, sat] using h_self⟩
        rw [hok] at hlt
        cases hlt

/-! ## Section 2: Refutation of Naive 1-Query Tableau Self-Defeat -/

/-- Packed `1`-step candidate running `BinaryMachine.writeTrueProgram` under clock `1 * (|x| + 1)^0`. -/
def alwaysTrueCand : Nat :=
  CodedClockedFamily.index (Encodable.encode PNP.BinaryMachine.writeTrueProgram) 1 0

/-- `BinaryMachine.writeTrueProgram` halts with `some true` on every input `xs` within any fuel budget `≥ 1`. -/
theorem evaluate_writeTrueProgram (xs : Word) {fuel : Nat} (hf : 1 ≤ fuel) :
    PNP.BinaryMachine.evaluate PNP.BinaryMachine.writeTrueProgram xs fuel = some true := by
  apply (PNP.BinaryMachine.evaluate_spec PNP.BinaryMachine.writeTrueProgram xs fuel true).mpr
  set td := (PNP.BinaryMachine.initial xs).2
  refine ⟨1, hf, (1, PNP.BinaryMachine.write (some true) td), ?_, ?_⟩
  · refine PNP.ClockedSearch.Executes.next ?_ (PNP.ClockedSearch.Executes.refl _)
    change PNP.BinaryMachine.step PNP.BinaryMachine.writeTrueProgram (0, td) =
      some (1, PNP.BinaryMachine.write (some true) td)
    rcases td with ⟨l, none | false | true, r⟩ <;> rfl
  · rfl

/-- The 1-step always-`true` candidate `alwaysTrueCand` outputs `some true` on every input word `xs`. -/
@[simp] theorem alwaysTrueCand_run (xs : Word) :
    CodedClockedFamily.run alwaysTrueCand xs = some true := by
  simp only [alwaysTrueCand, CodedClockedFamily.run_index, PNP.BinaryMachine.evalCode_encode,
    Nat.pow_zero, Nat.mul_one]
  exact evaluate_writeTrueProgram xs (Nat.le_refl 1)

/-- `alwaysTrueCand` has a malformedness defect on the empty word `[]`. -/
theorem alwaysTrueCand_defect_nil : hasLocalDefect alwaysTrueCand [] = true := by
  have hnone : decodeFormula [] = none := rfl
  simp [hasLocalDefect, hnone, alwaysTrueCand_run]

/-- `alwaysTrueCand` has a local Bellman defect on the encoded 0-variable contradiction `Formula.falsum`. -/
theorem alwaysTrueCand_defect_falsum :
    hasLocalDefect alwaysTrueCand (encodeFormula (.falsum : Formula 0)) = true := by
  simp [hasLocalDefect, localTest, candidateRun, Formula.eval, alwaysTrueCand_run]

/-- Universal agreement on satisfiable formulas: `alwaysTrueCand` has genuine local defects yet
outputs `some (satWord Ψ)` on *every* satisfiable formula word `Ψ` (including its own defect
tableau). -/
theorem alwaysTrueCand_agrees_on_satisfiable {Ψ : Word} (hΨ : satWord Ψ = true) :
    CodedClockedFamily.run alwaysTrueCand Ψ = some (satWord Ψ) := by
  rw [alwaysTrueCand_run, hΨ]

/-- **Impossibility of Naive 1-Query Self-Defeat:** Single-query decision evaluation on a satisfiable formula `Ψ`
cannot refute a defective candidate `w`, because `alwaysTrueCand` exhibits a local defect while
agreeing with `satWord` on every satisfiable `Ψ`. -/
theorem naive_single_query_self_defeat_false :
    ∃ (w : Nat) (Ψ xs : Word),
      hasLocalDefect w xs = true ∧
        satWord Ψ = true ∧
        CodedClockedFamily.run w Ψ = some (satWord Ψ) := by
  refine ⟨alwaysTrueCand, encodeFormula (.neg .falsum : Formula 0), [],
    alwaysTrueCand_defect_nil, ?_, ?_⟩
  · simp [satWord_encodeFormula, sat, Formula.eval]
  · exact alwaysTrueCand_agrees_on_satisfiable (by simp [satWord_encodeFormula, sat, Formula.eval])

/-! ## Section 3: Downward Candidate-Guided Self-Reduction Dichotomy (`candidateSelfReduce`) -/

/-- Interpret a bit-list `bs : Word` as a total `Assignment n` (defaulting out-of-range indices
to `false`). -/
def lookupBits (bs : Word) {n : Nat} (i : Fin n) : Bool :=
  bs[i.val]?.getD false

/-- Interpreting `b :: bs` as an assignment on `n + 1` variables equals extending `lookupBits bs` with `b` at index `0`. -/
@[simp] theorem lookupBits_cons_extend {n : Nat} (b : Bool) (bs : Word) :
    (lookupBits (b :: bs) : Assignment (n + 1)) = extend b (lookupBits bs) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [lookupBits, extend]

/-- Downward `n`-round candidate-guided self-reduction: queries `CodedClockedFamily.run w` on
`encodeFormula (f.restrict false)` (treating `!= some true`, including timeouts `none`, as `false`),
returning `(assignment_bits, visited_query_words)`. -/
def candidateSelfReduce (w : Nat) : {n : Nat} → Formula n → Word × List Word
  | 0, _ => ([], [])
  | _ + 1, f =>
      let q0 := encodeFormula (f.restrict false)
      if CodedClockedFamily.run w q0 == some true then
        let res := candidateSelfReduce w (f.restrict false)
        (false :: res.1, q0 :: res.2)
      else
        let res := candidateSelfReduce w (f.restrict true)
        (true :: res.1, q0 :: res.2)

/-- The candidate assignment produced by `candidateSelfReduce w f` has length `n`. -/
@[simp] theorem candidateSelfReduce_assign_length (w : Nat) {n : Nat} (f : Formula n) :
    (candidateSelfReduce w f).1.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [candidateSelfReduce]
      split
      · simp [ih (f.restrict false)]
      · simp [ih (f.restrict true)]

/-- `candidateSelfReduce w f` visits exactly `n` restricted subformulas along its search path. -/
@[simp] theorem candidateSelfReduce_visited_length (w : Nat) {n : Nat} (f : Formula n) :
    (candidateSelfReduce w f).2.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [candidateSelfReduce]
      split
      · simp [ih (f.restrict false)]
      · simp [ih (f.restrict true)]

/-- Every subformula queried along `candidateSelfReduce w f` has strictly smaller bit-length than `encodeFormula f`. -/
theorem candidateSelfReduce_visited_length_lt (w : Nat) {n : Nat} (f : Formula n) :
    ∀ y ∈ (candidateSelfReduce w f).2, y.length < (encodeFormula f).length := by
  induction n with
  | zero => intro _ hy; simp [candidateSelfReduce] at hy
  | succ n ih =>
      intro y hy
      dsimp only [candidateSelfReduce] at hy
      have hlt0 := encodeFormula_restrict_length_lt f false
      have hlt1 := encodeFormula_restrict_length_lt f true
      split at hy
      · rcases List.mem_cons.mp hy with rfl | hmem
        · exact hlt0
        · exact Nat.lt_trans (ih (f.restrict false) y hmem) hlt0
      · rcases List.mem_cons.mp hy with rfl | hmem
        · exact hlt0
        · exact Nat.lt_trans (ih (f.restrict true) y hmem) hlt1

/-- **Core Self-Reduction Soundness Dichotomy (`selfReduce_dichotomy`):**
For any `f : Formula n` with `sat f = true`, running `candidateSelfReduce w f` either produces
a genuine satisfying assignment (`f.eval (lookupBits assign) = true`) or visits an explicit
formula word `y` of strictly smaller bit-length (`y.length < (encodeFormula f).length`, hence
`≤`) on which `CodedClockedFamily.run w y ≠ some (satWord y)`. -/
theorem selfReduce_dichotomy (w : Nat) {n : Nat} (f : Formula n) (hsat : sat f = true) :
    f.eval (lookupBits (candidateSelfReduce w f).1) = true ∨
      ∃ y ∈ (candidateSelfReduce w f).2,
        y.length ≤ (encodeFormula f).length ∧
          CodedClockedFamily.run w y ≠ some (satWord y) := by
  induction n with
  | zero =>
      left
      have heq : (lookupBits ([] : Word) : Assignment 0) = Fin.elim0 :=
        funext fun i => i.elim0
      simpa [candidateSelfReduce, sat, heq] using hsat
  | succ n ih =>
      dsimp only [candidateSelfReduce]
      set q0 := encodeFormula (f.restrict false)
      have hq0_le : q0.length ≤ (encodeFormula f).length :=
        Nat.le_of_lt (encodeFormula_restrict_length_lt f false)
      by_cases hrun : CodedClockedFamily.run w q0 == some true
      · simp only [hrun, ↓reduceIte]
        cases hs0 : sat (f.restrict false) with
        | false =>
            right
            refine ⟨q0, List.mem_cons_self, hq0_le, ?_⟩
            rw [beq_iff_eq] at hrun
            rw [hrun, satWord_encodeFormula, hs0]
            decide
        | true =>
            rcases ih (f.restrict false) hs0 with heval | ⟨y, hy, _, hne⟩
            · left
              rw [lookupBits_cons_extend, ← Formula.eval_restrict]
              exact heval
            · right
              exact ⟨y, List.mem_cons_of_mem _ hy,
                Nat.le_of_lt (Nat.lt_trans
                  (candidateSelfReduce_visited_length_lt w (f.restrict false) y hy)
                  (encodeFormula_restrict_length_lt f false)),
                hne⟩
      · simp only [hrun, Bool.false_eq_true, ↓reduceIte]
        cases hs1 : sat (f.restrict true) with
        | false =>
            have hs0 : sat (f.restrict false) = true := by
              simp [sat, hs1] at hsat
              exact hsat
            right
            refine ⟨q0, List.mem_cons_self, hq0_le, ?_⟩
            intro heq
            apply hrun
            rw [beq_iff_eq, heq, satWord_encodeFormula, hs0]
        | true =>
            rcases ih (f.restrict true) hs1 with heval | ⟨y, hy, _, hne⟩
            · left
              rw [lookupBits_cons_extend, ← Formula.eval_restrict]
              exact heval
            · right
              exact ⟨y, List.mem_cons_of_mem _ hy,
                Nat.le_of_lt (Nat.lt_trans
                  (candidateSelfReduce_visited_length_lt w (f.restrict true) y hy)
                  (encodeFormula_restrict_length_lt f true)),
                hne⟩

/-- Direct `Word`-level downward self-reduction avoiding dependent `Formula` types for `Primrec`. -/
def selfReduceWord (w : Nat) : Nat → Word → Word × List Word
  | 0, _ => ([], [])
  | n + 1, xs =>
      let q0 := restrictWord xs false
      if CodedClockedFamily.run w q0 == some true then
        let res := selfReduceWord w n q0
        (false :: res.1, q0 :: res.2)
      else
        let res := selfReduceWord w n (restrictWord xs true)
        (true :: res.1, q0 :: res.2)

/-- On any encoded `n`-variable formula `encodeFormula f`, the raw-word self-reducer `selfReduceWord w n` matches `candidateSelfReduce w f` verbatim. -/
@[simp] theorem selfReduceWord_encodeFormula (w : Nat) {n : Nat} (f : Formula n) :
    selfReduceWord w n (encodeFormula f) = candidateSelfReduce w f := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [selfReduceWord, candidateSelfReduce, restrictWord_encodeFormula]
      split
      · rw [ih (f.restrict false)]
      · rw [ih (f.restrict true)]

/-- The assignment bitstring returned by `selfReduceWord w n xs` always has length `n`. -/
@[simp] theorem selfReduceWord_assign_length (w n : Nat) (xs : Word) :
    (selfReduceWord w n xs).1.length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      dsimp only [selfReduceWord]
      split <;> simp [ih]

/-- The list of queried words returned by `selfReduceWord w n xs` always has length `n`. -/
@[simp] theorem selfReduceWord_visited_length (w n : Nat) (xs : Word) :
    (selfReduceWord w n xs).2.length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      dsimp only [selfReduceWord]
      split <;> simp [ih]

/-- Raw-word downward self-reduction `selfReduceWord` is primitive recursive in `(w, n, xs)`. -/
theorem selfReduceWord_primrec :
    Primrec (fun p : Nat × (Nat × Word) => selfReduceWord p.1 p.2.1 p.2.2) := by
  -- Express `n`-round downward self-reduction iteratively via `Nat.rec`:
  -- Step 1: forward pass records the `n` queried words `q0` and chosen branch bits `bs`;
  -- `selfReduceWord w n xs` is simply that `n`-step forward pass!
  let stepFn (w : Nat) (st : Word × (Word × List Word)) : Word × (Word × List Word) :=
    let cur := st.1
    let bsRev := st.2.1
    let visRev := st.2.2
    let q0 := restrictWord cur false
    if CodedClockedFamily.run w q0 == some true then
      (q0, (false :: bsRev, q0 :: visRev))
    else
      (restrictWord cur true, (true :: bsRev, q0 :: visRev))
  have hrec_shift : ∀ (w : Nat) (t : Nat) (s : Word × (Word × List Word)),
      Nat.rec (motive := fun _ => Word × (Word × List Word))
        s (fun _ acc => stepFn w acc) (t + 1) =
      Nat.rec (motive := fun _ => Word × (Word × List Word))
        (stepFn w s) (fun _ acc => stepFn w acc) t := by
    intro w t
    induction t with
    | zero => intro s; rfl
    | succ t iht =>
        intro s
        change stepFn w (Nat.rec s (fun _ acc => stepFn w acc) (t + 1)) =
          stepFn w (Nat.rec (stepFn w s) (fun _ acc => stepFn w acc) t)
        rw [iht s]
  have hstep_eq : ∀ (k w : Nat) (cur bsRev : Word) (visRev : List Word),
      ((Nat.rec (motive := fun _ => Word × (Word × List Word))
          (cur, (bsRev, visRev)) (fun _ acc => stepFn w acc) k).2.1.reverse,
       (Nat.rec (motive := fun _ => Word × (Word × List Word))
          (cur, (bsRev, visRev)) (fun _ acc => stepFn w acc) k).2.2.reverse) =
        (bsRev.reverse ++ (selfReduceWord w k cur).1,
         visRev.reverse ++ (selfReduceWord w k cur).2) := by
    intro k
    induction k with
    | zero =>
        intro w cur bsRev visRev
        simp [selfReduceWord]
    | succ k ih =>
        intro w cur bsRev visRev
        rw [hrec_shift w k (cur, (bsRev, visRev))]
        dsimp only [stepFn, selfReduceWord]
        split
        · rw [ih w (restrictWord cur false) (false :: bsRev) (restrictWord cur false :: visRev)]
          simp [List.append_assoc]
        · rw [ih w (restrictWord cur true) (true :: bsRev) (restrictWord cur false :: visRev)]
          simp [List.append_assoc]
  let SDom := Nat × (Word × (Word × List Word))
  have hstep_prim : Primrec (fun a : SDom => stepFn a.1 a.2) := by
    have w : Primrec (fun a : SDom => a.1) := Primrec.fst
    have cur : Primrec (fun a : SDom => a.2.1) := Primrec.fst.comp Primrec.snd
    have bsR : Primrec (fun a : SDom => a.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have visR : Primrec (fun a : SDom => a.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have q0 := restrictWord_primrec.comp cur (Primrec.const false)
    have q1 := restrictWord_primrec.comp cur (Primrec.const true)
    have cond : Primrec (fun a : SDom =>
        CodedClockedFamily.run a.1 (restrictWord a.2.1 false) == some true) :=
      (Primrec.ite (Primrec.eq.comp (CodedClockedFamily.run_primrec.comp w q0)
          (Primrec.const (some true)))
        (Primrec.const true) (Primrec.const false)).of_eq fun a => by
        rcases CodedClockedFamily.run a.1 (restrictWord a.2.1 false) with _ | false | true <;> rfl
    have brT := q0.pair ((Primrec.list_cons.comp (Primrec.const false) bsR).pair
      (Primrec.list_cons.comp q0 visR))
    have brF := q1.pair ((Primrec.list_cons.comp (Primrec.const true) bsR).pair
      (Primrec.list_cons.comp q0 visR))
    exact (Primrec.cond cond brT brF).of_eq fun _ => by simp [stepFn, Bool.cond_eq_ite]
  let Dom := Nat × (Nat × Word)
  have hrec : Primrec (fun p : Dom =>
      Nat.rec (motive := fun _ => Word × (Word × List Word))
        (p.2.2, ([], [])) (fun _ acc => stepFn p.1 acc) p.2.1) :=
    Primrec.nat_rec' (Primrec.fst.comp Primrec.snd)
      ((Primrec.snd.comp Primrec.snd).pair (Primrec.const (([] : Word), ([] : List Word))))
      (hstep_prim.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))).to₂
  refine ((Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp hrec))).pair
    (Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.snd.comp hrec)))).of_eq
      fun ⟨wv, nv, xsv⟩ => ?_
  simpa using hstep_eq nv wv xsv [] []

/-! ### Zero-Overhead Witness Extraction from `compileDAG` and `compileTableauWord` -/

private theorem eval_wireVar_lt {N u : Nat} (hu : u < N + 1) (σ : Assignment (N + 1)) :
    (wireVar N u).eval σ = σ ⟨u, hu⟩ := by
  have hm : min u N = u := Nat.min_eq_left (by omega)
  simp [wireVar, Formula.eval, hm]

private theorem eval_gateRhs_agree {N : Nat} {vals : Word} {g : BGate} (σ : Assignment (N + 1))
    (hbound : vals.length ≤ N) (hg : wfGate vals.length g)
    (hagree : ∀ (i : Nat) (hi : i < vals.length), σ ⟨i, by omega⟩ = wireVal vals i) :
    (gateRhs N g).eval σ = evalGate vals g := by
  rcases g with ⟨op, u, v⟩
  match op with
  | 0 | 1 => simp [gateRhs, evalGate, Formula.eval]
  | 2 =>
      have hu : u < vals.length := hg
      simp [gateRhs, evalGate, Formula.eval, eval_wireVar_lt (by omega : u < N + 1), hagree u hu]
  | _ + 3 =>
      obtain ⟨hu, hv⟩ : u < vals.length ∧ v < vals.length := hg
      simp [gateRhs, evalGate, Formula.eval, eval_wireVar_lt (by omega : u < N + 1),
        eval_wireVar_lt (by omega : v < N + 1), hagree u hu, hagree v hv]

private theorem compileDAGConstraints_eval_agree {N m : Nat} {gs : List BGate} {bs : Word}
    (hbs : m ≤ bs.length) (hN : m + gs.length ≤ N) (hwf : wfDAG m gs)
    (hc : (compileDAGConstraints N m gs).eval (lookupBits bs) = true) :
    ∀ (i : Nat) (hi : i < m + gs.length),
      lookupBits bs (⟨i, by omega⟩ : Fin (N + 1)) = wireVal (evalDAG (bs.take m) gs) i := by
  have htake_len : (bs.take m).length = m := List.length_take_of_le hbs
  induction gs with
  | nil =>
      intro i hi
      simp only [List.length_nil, Nat.add_zero] at hi
      have hi_bs : i < bs.length := Nat.lt_of_lt_of_le hi hbs
      simp [evalDAG, wireVal, lookupBits, hi, hi_bs]
  | cons g gs ih =>
      obtain ⟨hwf_gs, hwf_g⟩ := hwf
      simp only [List.length_cons] at hN
      simp only [compileDAGConstraints, Formula.eval, Bool.and_eq_true] at hc
      obtain ⟨hc_prev, hc_gate⟩ := hc
      have hprev := ih (by omega) hwf_gs hc_prev
      have hvals_len : (evalDAG (bs.take m) gs).length = m + gs.length := by
        simp [htake_len]
      intro i hi
      simp only [List.length_cons] at hi
      by_cases hlt : i < m + gs.length
      · have hsub : i < (evalDAG (bs.take m) gs).length := by omega
        simp only [evalDAG, wireVal, List.getElem?_append_left hsub]
        exact hprev i hlt
      · have heq : i = m + gs.length := by omega
        subst heq
        have hrhs := eval_gateRhs_agree (lookupBits bs) (vals := evalDAG (bs.take m) gs)
          (by omega) (by simpa [hvals_len] using hwf_g)
          (fun j hj => hprev j (by omega))
        simp only [gateConstraint, eval_formulaIff, beq_iff_eq,
          eval_wireVar_lt (by omega : m + gs.length < N + 1), hrhs] at hc_gate
        simp [evalDAG, wireVal, hvals_len, hc_gate]

/-- Any satisfying bit-list `bs` (`bs.length = m + gs.length + 1`) for `compileDAG m gs out`
directly holds an `m`-bit witness `bs.take m` evaluating `out` to `true` in `gs`. -/
theorem compileDAG_eval_extract_take {m : Nat} {gs : List BGate} {out : Nat} {bs : Word}
    (hwf : wfDAG m gs) (hout : out < m + gs.length) (hlen : bs.length = m + gs.length + 1)
    (heval : (compileDAG m gs out).eval (lookupBits bs) = true) :
    (bs.take m).length = m ∧ wireVal (evalDAG (bs.take m) gs) out = true := by
  have hm_le : m ≤ bs.length := by omega
  refine ⟨List.length_take_of_le hm_le, ?_⟩
  simp only [compileDAG, Formula.eval, Bool.and_eq_true, eval_formulaIff, beq_iff_eq,
    eval_wireVar_lt (Nat.lt_succ_self (m + gs.length)),
    eval_wireVar_lt (by omega : out < m + gs.length + 1)] at heval
  obtain ⟨⟨hc, hout_eq⟩, htop⟩ := heval
  have hall := compileDAGConstraints_eval_agree hm_le (Nat.le_refl _) hwf hc out hout
  rw [← hall, ← hout_eq, htop]

/-- Witness extraction on `compileTableauFormula`: taking the first `m` assignment bits recovers
a genuine `m`-bit accepting witness for `BinaryMachine.evaluate p (x ++ _) T`. -/
theorem compileTableauFormula_eval_extract_take (p : PNP.BinaryMachine.Program) (x : Word)
    (m T : Nat) {bs : Word} (hlen : bs.length = tableauVarCount p x m T)
    (heval : (compileTableauFormula p x m T).eval (lookupBits bs) = true) :
    (bs.take m).length = m ∧ PNP.BinaryMachine.evaluate p (x ++ bs.take m) T = some true := by
  obtain ⟨hwf, hout, _, hspec⟩ := tableauDAG_spec p x m T
  obtain ⟨htake, hwire⟩ := compileDAG_eval_extract_take hwf hout hlen heval
  exact ⟨htake, (hspec (bs.take m) htake).mp hwire⟩

/-- Combining `selfReduce_dichotomy` with `compileTableauWord` (`satWord_compileTableauWord_iff`):
if `p` accepts `x ++ wit` (`|wit| = m`) within `T` steps, running `selfReduceWord` with candidate
`w` on `compileTableauWord p x m T` either recovers an accepting witness `bs.take m` or yields
an explicit `satWord` counterexample along the `tableauVarCount`-step restriction path. -/
theorem compileTableauWord_selfReduce_dichotomy (w : Nat) (p : PNP.BinaryMachine.Program)
    (x : Word) (m T : Nat)
    (hex : ∃ wit : Word, wit.length = m ∧ PNP.BinaryMachine.evaluate p (x ++ wit) T = some true) :
    let Ψ := compileTableauWord p x m T
    let res := selfReduceWord w (tableauVarCount p x m T) Ψ
    ((res.1.take m).length = m ∧
      PNP.BinaryMachine.evaluate p (x ++ res.1.take m) T = some true) ∨
      ∃ y ∈ res.2, y.length ≤ Ψ.length ∧ CodedClockedFamily.run w y ≠ some (satWord y) := by
  have hsatW : satWord (compileTableauWord p x m T) = true :=
    (satWord_compileTableauWord_iff p x m T).mpr hex
  rw [compileTableauWord_eq, satWord_encodeFormula] at hsatW
  dsimp only
  rw [compileTableauWord_eq, selfReduceWord_encodeFormula]
  rcases selfReduce_dichotomy w (compileTableauFormula p x m T) hsatW with heval | hfail
  · left
    exact compileTableauFormula_eval_extract_take p x m T
      (candidateSelfReduce_assign_length w (compileTableauFormula p x m T)) heval
  · right
    exact hfail

/-- Bridge over any `BinaryMachine` defect verifier `p_def` recognizing `{ (x, xs) | |xs| = m ∧
hasLocalDefect w xs = true }`: self-reducing `compileTableauWord p_def x m T` followed by
`defectCandidates` produces an explicit counterexample to `w` in `≤ tableauVarCount + 3` words. -/
theorem verifier_tableau_refuter (w : Nat) (p_def : PNP.BinaryMachine.Program) (x : Word)
    (m T : Nat)
    (hver : ∀ xs : Word, xs.length = m →
      (PNP.BinaryMachine.evaluate p_def (x ++ xs) T = some true ↔ hasLocalDefect w xs = true))
    (hdef : ∃ xs : Word, xs.length = m ∧ hasLocalDefect w xs = true) :
    let Ψ := compileTableauWord p_def x m T
    let res := selfReduceWord w (tableauVarCount p_def x m T) Ψ
    ∃ y ∈ res.2 ++ defectCandidates (res.1.take m),
      y.length ≤ max Ψ.length m ∧ CodedClockedFamily.run w y ≠ some (satWord y) := by
  obtain ⟨xs, hxs_len, hxs_def⟩ := hdef
  have hex : ∃ wit : Word, wit.length = m ∧
      PNP.BinaryMachine.evaluate p_def (x ++ wit) T = some true :=
    ⟨xs, hxs_len, (hver xs hxs_len).mpr hxs_def⟩
  dsimp only
  rcases compileTableauWord_selfReduce_dichotomy w p_def x m T hex with ⟨htake, hev⟩ | ⟨y, hy, hlen, hne⟩
  · have hdef' : hasLocalDefect w ((selfReduceWord w (tableauVarCount p_def x m T)
        (compileTableauWord p_def x m T)).1.take m) = true :=
      (hver _ htake).mp hev
    obtain ⟨y, hy, hylen, hne⟩ := defect_yields_explicit_counterexample hdef'
    exact ⟨y, List.mem_append_right _ hy,
      Nat.le_trans (htake ▸ hylen) (Nat.le_max_right _ _), hne⟩
  · exact ⟨y, List.mem_append_left _ hy,
      Nat.le_trans hlen (Nat.le_max_left _ _), hne⟩

/-! ## Section 4: Polynomial-Size Defect DAG (`defectDAG`) & Unconditional GST Refuter -/

/-! ### 4.1 Halt-Inverting Program Wrapper (`evaluate p ys T = some false`) -/

/-- Rewrites a single `BinaryMachine` instruction cell so that halting (`op = 0`) jumps to the flip state `len` that inverts `false` to `true`. -/
def invertCell (len : Nat) (a : PNP.BinaryMachine.Symbol) :
    Option PNP.BinaryMachine.Instruction → PNP.BinaryMachine.Instruction
  | none => (0, 6)
  | some (q', op) =>
      if op = 0 then
        match a with
        | none => (0, 6)
        | some false => (len, 5)
        | some true => (len, 4)
      else if decide (q' < len ∧ 1 ≤ op ∧ op ≤ 5) then (q', op)
      else (0, 6)

/-- Program wrapper that accepts (`some true`) within `T + 1` steps iff `p` halts returning
`some false` within `T` steps. -/
def invertHaltProgram (p : PNP.BinaryMachine.Program) : PNP.BinaryMachine.Program :=
  if p.isEmpty then [[(0, 6), (0, 6), (0, 6)]]
  else
    ((List.range p.length).map fun q =>
      [invertCell p.length none (PNP.BinaryMachine.lookup p q none),
       invertCell p.length (some false) (PNP.BinaryMachine.lookup p q (some false)),
       invertCell p.length (some true) (PNP.BinaryMachine.lookup p q (some true))]) ++
    [[(0, 0), (0, 0), (0, 0)]]

/-- Adding the halt-inversion state increases program length by at most `1`. -/
theorem invertHaltProgram_length_le (p : PNP.BinaryMachine.Program) :
    (invertHaltProgram p).length ≤ p.length + 1 := by
  unfold invertHaltProgram
  split <;> simp

/-- The halt-output inversion compiler `invertHaltProgram` is primitive recursive. -/
theorem invertHaltProgram_primrec : Primrec invertHaltProgram := by
  have hcell (a : PNP.BinaryMachine.Symbol) :
      Primrec₂ (fun (len : Nat) (oi : Option PNP.BinaryMachine.Instruction) =>
        invertCell len a oi) := by
    let SDom := (Nat × Option PNP.BinaryMachine.Instruction) × PNP.BinaryMachine.Instruction
    have len : Primrec (fun x : SDom => x.1.1) := Primrec.fst.comp Primrec.fst
    have q' : Primrec (fun x : SDom => x.2.1) := Primrec.fst.comp Primrec.snd
    have op : Primrec (fun x : SDom => x.2.2) := Primrec.snd.comp Primrec.snd
    have actCond : Primrec (fun x : SDom =>
        decide (x.2.1 < x.1.1 ∧ 1 ≤ x.2.2 ∧ x.2.2 ≤ 5)) :=
      ((Primrec.nat_lt.comp q' len).and
        ((Primrec.nat_le.comp (Primrec.const 1) op).and
          (Primrec.nat_le.comp op (Primrec.const 5)))).decide
    have op0Br : Primrec (fun x : SDom =>
        match a with
        | none => (0, 6)
        | some false => (x.1.1, 5)
        | some true => (x.1.1, 4)) := by
      rcases a with _ | false | true
      · exact Primrec.const (0, 6)
      · exact len.pair (Primrec.const 5)
      · exact len.pair (Primrec.const 4)
    have someFn : Primrec₂ (fun (pr : Nat × Option PNP.BinaryMachine.Instruction)
        (ins : PNP.BinaryMachine.Instruction) => invertCell pr.1 a (some ins)) :=
      (Primrec.ite (Primrec.eq.comp op (Primrec.const 0)) op0Br
        (Primrec.cond actCond (q'.pair op) (Primrec.const (0, 6)))).to₂.of_eq fun _ ⟨_, _⟩ => by
        simp [invertCell, Bool.cond_eq_ite]
    exact (Primrec.option_casesOn Primrec.snd (Primrec.const (0, 6)) someFn).to₂.of_eq
      fun _ oi => by cases oi <;> rfl
  let RDom := PNP.BinaryMachine.Program × Nat
  have mkRow : Primrec₂ (fun (p : PNP.BinaryMachine.Program) (q : Nat) =>
      [invertCell p.length none (PNP.BinaryMachine.lookup p q none),
       invertCell p.length (some false) (PNP.BinaryMachine.lookup p q (some false)),
       invertCell p.length (some true) (PNP.BinaryMachine.lookup p q (some true))]) := by
    have plen : Primrec (fun x : RDom => x.1.length) := Primrec.list_length.comp Primrec.fst
    have lk (a : PNP.BinaryMachine.Symbol) :
        Primrec (fun x : RDom => PNP.BinaryMachine.lookup x.1 x.2 a) :=
      PNP.BinaryMachine.lookup_primrec.comp (Primrec.fst.pair (Primrec.snd.pair (Primrec.const a)))
    exact (Primrec.list_cons.comp ((hcell none).comp plen (lk none))
      (Primrec.list_cons.comp ((hcell (some false)).comp plen (lk (some false)))
        (Primrec.list_cons.comp ((hcell (some true)).comp plen (lk (some true)))
          (Primrec.const [])))).to₂
  have nonEmp : Primrec (fun p : PNP.BinaryMachine.Program =>
      ((List.range p.length).map fun q =>
        [invertCell p.length none (PNP.BinaryMachine.lookup p q none),
         invertCell p.length (some false) (PNP.BinaryMachine.lookup p q (some false)),
         invertCell p.length (some true) (PNP.BinaryMachine.lookup p q (some true))]) ++
      [[(0, 0), (0, 0), (0, 0)]]) :=
    Primrec.list_append.comp
      (Primrec.list_map (Primrec.list_range.comp Primrec.list_length) mkRow)
      (Primrec.const [[(0, 0), (0, 0), (0, 0)]])
  refine (Primrec.ite (Primrec.eq.comp Primrec.list_length (Primrec.const 0))
    (Primrec.const [[(0, 6), (0, 6), (0, 6)]]) nonEmp).of_eq fun p => ?_
  cases p <;> simp [invertHaltProgram]

private theorem lookup_invertHaltProgram_lt {p : PNP.BinaryMachine.Program} {q : Nat}
    (hp : 0 < p.length) (hq : q < p.length) (a : PNP.BinaryMachine.Symbol) :
    PNP.BinaryMachine.lookup (invertHaltProgram p) q a =
      some (invertCell p.length a (PNP.BinaryMachine.lookup p q a)) := by
  have hemp : p.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hp)
  simp only [invertHaltProgram, hemp, Bool.false_eq_true, ↓reduceIte, PNP.BinaryMachine.lookup]
  rw [List.getElem?_append_left (by simp [hq])]
  simp only [List.getElem?_map, List.getElem?_range hq, Option.map_some, Option.bind_some]
  rcases a with _ | false | true <;> rfl

private theorem lookup_invertHaltProgram_top {p : PNP.BinaryMachine.Program}
    (hp : 0 < p.length) (a : PNP.BinaryMachine.Symbol) :
    PNP.BinaryMachine.lookup (invertHaltProgram p) p.length a = some (0, 0) := by
  have hemp : p.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hp)
  simp only [invertHaltProgram, hemp, Bool.false_eq_true, ↓reduceIte, PNP.BinaryMachine.lookup]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem?_cons_zero,
    Option.bind_some]
  rcases a with _ | false | true <;> rfl

private theorem haltOutput_invertHaltProgram_lt {p : PNP.BinaryMachine.Program} {q : Nat}
    (hp : 0 < p.length) (hq : q < p.length) (td : PNP.BinaryMachine.TapeData) :
    PNP.BinaryMachine.haltOutput (invertHaltProgram p) (q, td) = none := by
  simp only [PNP.BinaryMachine.haltOutput, lookup_invertHaltProgram_lt hp hq td.2.1,
    Option.bind_some]
  rcases PNP.BinaryMachine.lookup p q td.2.1 with _ | ⟨q', op⟩
  · simp [invertCell]
  · by_cases hop0 : op = 0
    · subst hop0
      rcases td.2.1 with _ | false | true <;> simp [invertCell]
    · by_cases hact : q' < p.length ∧ 1 ≤ op ∧ op ≤ 5
      · simp [invertCell, hop0, hact]
      · simp [invertCell, hop0, hact]

private theorem step_invertHaltProgram_of_step {p : PNP.BinaryMachine.Program}
    {c c' : PNP.BinaryMachine.Config} (hp : 0 < p.length) (hq : c.1 < p.length)
    (hs : PNP.BinaryMachine.step p c = some c') :
    c'.1 < p.length ∧ PNP.BinaryMachine.step (invertHaltProgram p) c = some c' := by
  rcases c with ⟨q, td⟩
  dsimp only at hq
  have hemp : p.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hp)
  have hplen : (invertHaltProgram p).length = p.length + 1 := by simp [invertHaltProgram, hemp]
  unfold PNP.BinaryMachine.step at hs
  rcases hlk : PNP.BinaryMachine.lookup p q td.2.1 with _ | ⟨q₁, op⟩ <;> rw [hlk] at hs
  · simp at hs
  · dsimp only [Option.bind_some] at hs
    by_cases hq₁ : q₁ < p.length
    · simp only [hq₁, ↓reduceIte] at hs
      obtain ⟨td₁, hact, rfl⟩ := Option.map_eq_some_iff.mp hs
      have hop_range : 1 ≤ op ∧ op ≤ 5 := by
        unfold PNP.BinaryMachine.action at hact
        split_ifs at hact <;> omega
      have hop0 : op ≠ 0 := by omega
      have hic : invertCell p.length td.2.1 (some (q₁, op)) = (q₁, op) := by
        simp [invertCell, hop0, hq₁, hop_range]
      refine ⟨hq₁, ?_⟩
      simp [PNP.BinaryMachine.step, lookup_invertHaltProgram_lt hp hq td.2.1, hlk, hic,
        hplen, Nat.le_of_lt hq₁, hact]
    · simp [hq₁] at hs

private theorem executes_invertHaltProgram_of_executes {p : PNP.BinaryMachine.Program}
    {c fin : PNP.BinaryMachine.Config} {t : Nat} (hp : 0 < p.length) (hq : c.1 < p.length)
    (he : PNP.ClockedSearch.Executes (PNP.BinaryMachine.step p) c t fin) :
    fin.1 < p.length ∧
      PNP.ClockedSearch.Executes (PNP.BinaryMachine.step (invertHaltProgram p)) c t fin := by
  induction he with
  | refl => exact ⟨hq, PNP.ClockedSearch.Executes.refl _⟩
  | next hs _ ih =>
      obtain ⟨hq', hs'⟩ := step_invertHaltProgram_of_step hp hq hs
      obtain ⟨hfin, hex'⟩ := ih hq'
      exact ⟨hfin, PNP.ClockedSearch.Executes.next hs' hex'⟩

private theorem step_invertHaltProgram_classify {p : PNP.BinaryMachine.Program}
    {q : Nat} {td : PNP.BinaryMachine.TapeData} {c' : PNP.BinaryMachine.Config}
    (hp : 0 < p.length) (hq : q < p.length)
    (hs : PNP.BinaryMachine.step (invertHaltProgram p) (q, td) = some c') :
    (c'.1 < p.length ∧ PNP.BinaryMachine.step p (q, td) = some c') ∨
      ∃ b : Bool, c' = (p.length, PNP.BinaryMachine.write (some (!b)) td) ∧
        PNP.BinaryMachine.haltOutput p (q, td) = some b := by
  have hemp : p.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hp)
  have hplen : (invertHaltProgram p).length = p.length + 1 := by simp [invertHaltProgram, hemp]
  unfold PNP.BinaryMachine.step at hs
  rw [lookup_invertHaltProgram_lt hp hq td.2.1] at hs
  dsimp only [Option.bind_some] at hs
  rcases hlk : PNP.BinaryMachine.lookup p q td.2.1 with _ | ⟨q', op⟩ <;> rw [hlk] at hs
  · simp [invertCell, PNP.BinaryMachine.action] at hs
  · by_cases hop0 : op = 0
    · subst hop0
      rcases hhd : td.2.1 with _ | false | true <;>
        simp [invertCell, hhd, hplen, PNP.BinaryMachine.action] at hs
      · rw [hhd] at hlk
        right
        exact ⟨false, hs.symm, by simp [PNP.BinaryMachine.haltOutput, hhd, hlk]⟩
      · rw [hhd] at hlk
        right
        exact ⟨true, hs.symm, by simp [PNP.BinaryMachine.haltOutput, hhd, hlk]⟩
    · by_cases hact : q' < p.length ∧ 1 ≤ op ∧ op ≤ 5
      · have hic : invertCell p.length td.2.1 (some (q', op)) = (q', op) := by
          simp [invertCell, hop0, hact]
        rw [hic] at hs
        simp only [hplen, Nat.lt_succ_of_lt hact.1, ↓reduceIte] at hs
        obtain ⟨td', ha, rfl⟩ := Option.map_eq_some_iff.mp hs
        left
        exact ⟨hact.1, by simp [PNP.BinaryMachine.step, hlk, hact.1, ha]⟩
      · simp [invertCell, hop0, hact, PNP.BinaryMachine.action] at hs

private theorem execTrans {C : Type} {f : C → Option C} {a b c : C} {m n : Nat}
    (h1 : PNP.ClockedSearch.Executes f a m b) (h2 : PNP.ClockedSearch.Executes f b n c) :
    PNP.ClockedSearch.Executes f a (m + n) c := by
  induction h1 with
  | refl => simpa using h2
  | next hs _ ih => simpa [Nat.succ_add] using PNP.ClockedSearch.Executes.next hs (ih h2)

/-- Exact semantic law for `invertHaltProgram`: accepts in `T + 1` steps iff `p` rejects with `some false` in `T` steps. -/
theorem evaluate_invertHaltProgram_iff (p : PNP.BinaryMachine.Program) (ys : Word) (T : Nat) :
    PNP.BinaryMachine.evaluate (invertHaltProgram p) ys (T + 1) = some true ↔
      PNP.BinaryMachine.evaluate p ys T = some false := by
  constructor
  · intro hev'
    obtain ⟨s, hs_le, fin', hex', hhalt'⟩ :=
      (PNP.BinaryMachine.evaluate_spec (invertHaltProgram p) ys (T + 1) true).mp hev'
    by_cases hp0 : p.length = 0
    · obtain rfl : p = [] := List.eq_nil_of_length_eq_zero hp0
      have hnone : ∀ c, PNP.BinaryMachine.haltOutput (invertHaltProgram []) c = none := by
        rintro ⟨_ | _, _, _ | false | true, _⟩ <;>
          simp [invertHaltProgram, PNP.BinaryMachine.haltOutput, PNP.BinaryMachine.lookup]
      rw [hnone fin'] at hhalt'
      cases hhalt'
    · have hp : 0 < p.length := Nat.pos_of_ne_zero hp0
      have hback : ∀ {s : Nat} {c : PNP.BinaryMachine.Config},
          c.1 < p.length →
          PNP.ClockedSearch.Executes (PNP.BinaryMachine.step (invertHaltProgram p)) c s fin' →
          ∃ t, t + 1 = s ∧ ∃ fin,
            PNP.ClockedSearch.Executes (PNP.BinaryMachine.step p) c t fin ∧
              PNP.BinaryMachine.haltOutput p fin = some false := by
        intro s
        induction s with
        | zero =>
            intro c hcq hex0
            cases hex0
            rw [haltOutput_invertHaltProgram_lt hp hcq fin'.2] at hhalt'
            cases hhalt'
        | succ s ih =>
            intro c hcq hexs
            rcases c with ⟨q, td⟩
            cases hexs with
            | next hstep hrest =>
                rcases step_invertHaltProgram_classify hp hcq hstep with
                  ⟨hc₁, hstep_p⟩ | ⟨b, rfl, hho⟩
                · obtain ⟨t, ht_eq, fin, hex_p, hfin_o⟩ := ih hc₁ hrest
                  exact ⟨t + 1, by omega, fin,
                    PNP.ClockedSearch.Executes.next hstep_p hex_p, hfin_o⟩
                · have hstop : PNP.BinaryMachine.step (invertHaltProgram p)
                      (p.length, PNP.BinaryMachine.write (some (!b)) td) = none := by
                    simp [PNP.BinaryMachine.step, lookup_invertHaltProgram_top hp,
                      PNP.BinaryMachine.action]
                  cases hrest with
                  | refl =>
                      simp only [PNP.BinaryMachine.haltOutput,
                        lookup_invertHaltProgram_top hp, Option.bind_some, ↓reduceIte,
                        PNP.BinaryMachine.write, Option.some.injEq, Bool.not_eq_true'] at hhalt'
                      subst hhalt'
                      exact ⟨0, rfl, (q, td), PNP.ClockedSearch.Executes.refl _, hho⟩
                  | next hs2 _ =>
                      rw [hstop] at hs2
                      cases hs2
      obtain ⟨t, ht_eq, fin, hex_p, hfin_o⟩ := hback hp hex'
      exact (PNP.BinaryMachine.evaluate_spec p ys T false).mpr
        ⟨t, by omega, fin, hex_p, hfin_o⟩
  · intro hev
    obtain ⟨t, ht_le, ⟨q, td⟩, hex_p, hho⟩ :=
      (PNP.BinaryMachine.evaluate_spec p ys T false).mp hev
    have hp : 0 < p.length := by
      cases p with
      | nil => simp [PNP.BinaryMachine.haltOutput, PNP.BinaryMachine.lookup] at hho
      | cons _ _ => simp
    have hemp : p.isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos hp)
    have hplen : (invertHaltProgram p).length = p.length + 1 := by simp [invertHaltProgram, hemp]
    obtain ⟨hq, hex'⟩ := executes_invertHaltProgram_of_executes hp hp hex_p
    dsimp only at hq
    unfold PNP.BinaryMachine.haltOutput at hho
    rcases hlk : PNP.BinaryMachine.lookup p q td.2.1 with _ | ⟨q', op⟩ <;> rw [hlk] at hho
    · simp at hho
    · dsimp only [Option.bind_some] at hho
      by_cases hop0 : op = 0
      · subst hop0
        simp only [↓reduceIte] at hho
        rw [hho] at hlk
        have hic : invertCell p.length (some false) (some (q', 0)) = (p.length, 5) := rfl
        have hstep_last : PNP.BinaryMachine.step (invertHaltProgram p) (q, td) =
            some (p.length, PNP.BinaryMachine.write (some true) td) := by
          have hl_inv := lookup_invertHaltProgram_lt hp hq (some false)
          rw [hlk, hic] at hl_inv
          simp [PNP.BinaryMachine.step, hho, hl_inv, hplen, PNP.BinaryMachine.action]
        have hex_full : PNP.ClockedSearch.Executes
            (PNP.BinaryMachine.step (invertHaltProgram p)) (PNP.BinaryMachine.initial ys) (t + 1)
            (p.length, PNP.BinaryMachine.write (some true) td) :=
          execTrans hex' (PNP.ClockedSearch.Executes.next hstep_last
            (PNP.ClockedSearch.Executes.refl _))
        exact (PNP.BinaryMachine.evaluate_spec (invertHaltProgram p) ys (T + 1) true).mpr
          ⟨t + 1, by omega, (p.length, PNP.BinaryMachine.write (some true) td), hex_full,
            by simp [PNP.BinaryMachine.haltOutput, lookup_invertHaltProgram_top hp,
              PNP.BinaryMachine.write]⟩
      · simp [hop0] at hho

attribute [irreducible] invertHaltProgram

/-! ### 4.2 Monotone Gate Emitters, One-Hot Predicates, and `spliceDAG` -/

private theorem uExt_refl {m : Nat} {gs : List BGate} (h : wfDAG m gs) :
    ExtendsDAG m gs gs := ⟨h, Nat.le_refl _, fun _ _ _ _ => rfl⟩

private theorem uLt_ext {m u : Nat} {gs₁ gs₂ : List BGate}
    (h : ExtendsDAG m gs₁ gs₂) (hu : u < m + gs₁.length) : u < m + gs₂.length :=
  Nat.lt_of_lt_of_le hu (Nat.add_le_add_left h.len_le m)

private theorem uMem_ext {m : Nat} {gs₁ gs₂ : List BGate} {ws : List Nat}
    (h : ExtendsDAG m gs₁ gs₂) (hw : ∀ u ∈ ws, u < m + gs₁.length) :
    ∀ u ∈ ws, u < m + gs₂.length :=
  fun u hu => uLt_ext h (hw u hu)

private theorem uExt_trans {m : Nat} {gs₁ gs₂ gs₃ : List BGate}
    (h₁ : ExtendsDAG m gs₁ gs₂) (h₂ : ExtendsDAG m gs₂ gs₃) : ExtendsDAG m gs₁ gs₃ :=
  ⟨h₂.wf, h₁.len_le.trans h₂.len_le, fun w hw u hu =>
    (h₂.preserves w hw u (uLt_ext h₁ hu)).trans (h₁.preserves w hw u hu)⟩

private theorem uAny_range_congr {n : Nat} {f g : Nat → Bool}
    (h : ∀ i < n, f i = g i) : (List.range n).any f = (List.range n).any g := by
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
  exact exists_congr fun i => and_congr_right fun hi => by rw [h i hi]

private theorem uCollapse_onehot_tbl {n sCur : Nat} {bCur : Bool}
    {val : Nat → Bool} {tbl : List (Bool × Bool)}
    (hsCur : sCur < n) (hoh : ∀ s < n, val s = decide (s = sCur)) :
    ((List.range n).any fun s =>
      let pr := tbl[s]?.getD (false, false)
      if bCur then if pr.2 then val s else false
      else if pr.1 then val s else false) =
    if bCur then (tbl[sCur]?.getD (false, false)).2
    else (tbl[sCur]?.getD (false, false)).1 := by
  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨s, hs, htr⟩
    rw [hoh s hs] at htr
    cases bCur <;> (
      simp only [Bool.false_eq_true, ↓reduceIte] at htr ⊢
      split at htr
      · rw [decide_eq_true_eq] at htr; subst htr; assumption
      · cases htr)
  · intro hv
    refine ⟨sCur, hsCur, ?_⟩
    rw [hoh sCur hsCur]
    cases bCur <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> simp only [hv, ↓reduceIte, decide_true]

private theorem uEmitGate_spec {m : Nat} {gs : List BGate} {g : BGate}
    (hwf : wfDAG m gs) (hg : wfGate (m + gs.length) g) :
    let r := emitGate m gs g
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = m → wireVal (evalDAG w r.1) r.2 = evalGate (evalDAG w gs) g := by
  refine ⟨⟨⟨hwf, hg⟩, Nat.le_succ _, fun w hw u hu => ?_⟩, by simp [emitGate], rfl, fun w hw => ?_⟩
  · simp only [emitGate, evalDAG, wireVal]
    rw [List.getElem?_append_left (by simp [hw, hu])]
  · simp only [emitGate, evalDAG, wireVal]
    have hlen : (evalDAG w gs).length = m + gs.length := by simp [hw]
    rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl

private theorem uEmitNot_spec {m : Nat} {gs : List BGate} {u : Nat}
    (hwf : wfDAG m gs) (hu : u < m + gs.length) :
    let r := emitNot m gs u
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = m → wireVal (evalDAG w r.1) r.2 = !(wireVal (evalDAG w gs) u) :=
  uEmitGate_spec hwf (g := (2, (u, 0))) hu

private theorem uEmitAnd_spec {m : Nat} {gs : List BGate} {u v : Nat}
    (hwf : wfDAG m gs) (hu : u < m + gs.length) (hv : v < m + gs.length) :
    let r := emitAnd m gs u v
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = m →
        wireVal (evalDAG w r.1) r.2 = (wireVal (evalDAG w gs) u && wireVal (evalDAG w gs) v) :=
  uEmitGate_spec hwf (g := (3, (u, v))) ⟨hu, hv⟩

private theorem uEmitOr_spec {m : Nat} {gs : List BGate} {u v : Nat}
    (hwf : wfDAG m gs) (hu : u < m + gs.length) (hv : v < m + gs.length) :
    let r := emitOr m gs u v
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 4 ∧
      ∀ w : Word, w.length = m →
        wireVal (evalDAG w r.1) r.2 = (wireVal (evalDAG w gs) u || wireVal (evalDAG w gs) v) := by
  obtain ⟨h1, hu1, hl1, hv1⟩ := uEmitNot_spec hwf hu
  obtain ⟨h2, hu2, hl2, hv2⟩ := uEmitNot_spec h1.wf (u := v) (by omega)
  obtain ⟨h3, hu3, hl3, hv3⟩ := uEmitAnd_spec h2.wf (u := (emitNot m gs u).2) (by omega) hu2
  obtain ⟨h4, hu4, hl4, hv4⟩ := uEmitNot_spec h3.wf hu3
  refine ⟨uExt_trans h1 (uExt_trans h2 (uExt_trans h3 h4)), hu4, by dsimp only [emitOr]; omega,
    fun w hw => ?_⟩
  dsimp only [emitOr]
  rw [hv4 w hw, hv3 w hw, h2.preserves w hw _ hu1, hv1 w hw, hv2 w hw, h1.preserves w hw v hv]
  cases wireVal (evalDAG w gs) u <;> cases wireVal (evalDAG w gs) v <;> rfl

private theorem uEmitMux_spec {m : Nat} {gs : List BGate} {sel t f : Nat}
    (hwf : wfDAG m gs) (hs : sel < m + gs.length) (ht : t < m + gs.length)
    (hf : f < m + gs.length) :
    let r := emitMux m gs sel t f
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 7 ∧
      ∀ w : Word, w.length = m →
        wireVal (evalDAG w r.1) r.2 =
          if wireVal (evalDAG w gs) sel then wireVal (evalDAG w gs) t
          else wireVal (evalDAG w gs) f := by
  obtain ⟨h1, hu1, hl1, hv1⟩ := uEmitAnd_spec hwf hs ht
  obtain ⟨h2, hu2, hl2, hv2⟩ := uEmitNot_spec h1.wf (u := sel) (by omega)
  obtain ⟨h3, hu3, hl3, hv3⟩ := uEmitAnd_spec h2.wf hu2 (v := f) (by omega)
  obtain ⟨h4, hu4, hl4, hv4⟩ := uEmitOr_spec h3.wf (u := (emitAnd m gs sel t).2) (by omega) hu3
  have h12 := uExt_trans h1 h2
  have h13 := uExt_trans h12 h3
  refine ⟨uExt_trans h13 h4, hu4, by dsimp only [emitMux]; omega, fun w hw => ?_⟩
  dsimp only [emitMux]
  rw [hv4 w hw, (uExt_trans h2 h3).preserves w hw _ hu1, hv1 w hw, hv3 w hw, hv2 w hw,
    h1.preserves w hw sel hs, h12.preserves w hw f hf]
  cases wireVal (evalDAG w gs) sel <;> cases wireVal (evalDAG w gs) t <;>
    cases wireVal (evalDAG w gs) f <;> rfl

private theorem uEmitOrList_spec {m fWire : Nat} {gs₀ : List BGate} {ws : List Nat}
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length) (hws : ∀ u ∈ ws, u < m + gs₀.length) :
    let r := emitOrList m fWire gs₀ ws
    ExtendsDAG m gs₀ r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs₀.length + 4 * ws.length ∧
      ∀ w : Word, w.length = m →
        wireVal (evalDAG w r.1) r.2 =
          (wireVal (evalDAG w gs₀) fWire || ws.any fun u => wireVal (evalDAG w gs₀) u) := by
  induction ws generalizing gs₀ fWire with
  | nil =>
      exact ⟨uExt_refl hwf₀, hf, by simp [emitOrList], fun _ _ => by simp [emitOrList]⟩
  | cons u tl ih =>
      have hu : u < m + gs₀.length := hws u (by simp)
      obtain ⟨h1, ho1, hl1, hv1⟩ := uEmitOr_spec hwf₀ hf hu
      have htl : ∀ v ∈ tl, v < m + (emitOr m gs₀ fWire u).1.length := fun v hv => by
        have := hws v (by simp [hv]); omega
      obtain ⟨h2, ho2, hl2, hv2⟩ := ih h1.wf ho1 htl
      have hstep : emitOrList m fWire gs₀ (u :: tl) =
          emitOrList m (emitOr m gs₀ fWire u).2 (emitOr m gs₀ fWire u).1 tl := rfl
      refine ⟨uExt_trans h1 (hstep ▸ h2), hstep ▸ ho2, ?_, fun w hw => ?_⟩
      · rw [hstep, hl2, hl1, List.length_cons]; omega
      · rw [hstep, hv2 w hw, hv1 w hw, List.any_cons, Bool.or_assoc]
        congr 2
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true]
        exact exists_congr fun v => and_congr_right fun hv => by
          rw [h1.preserves w hw v (hws v (by simp [hv]))]

/-- Remap a wire index of a sub-DAG (`L` inputs + `subGs` gates) into an enclosing DAG at
offset `base = m + gs₀.length` with input wire vector `inWires` (`inWires.length = L`). -/
def remapWire (base : Nat) (inWires : List Nat) (u : Nat) : Nat :=
  if u < inWires.length then wireAt inWires 0 u else base + (u - inWires.length)

/-- Remaps input and internal wire indices of a sub-DAG gate `g` when splicing into a host DAG at offset `base`. -/
def remapGate (base : Nat) (inWires : List Nat) (g : BGate) : BGate :=
  (g.1, (remapWire base inWires g.2.1, remapWire base inWires g.2.2))

/-- Splices a self-contained Boolean sub-DAG `subGs` into host DAG `gs₀`, connecting its inputs to `inWires`. -/
def spliceDAG (m : Nat) (gs₀ : List BGate) (inWires : List Nat) (subGs : List BGate) :
    List BGate :=
  subGs.map (remapGate (m + gs₀.length) inWires) ++ gs₀

/-- DAG splicing `spliceDAG` is primitive recursive. -/
theorem spliceDAG_primrec :
    Primrec (fun p : (Nat × List BGate) × (List Nat × List BGate) =>
      spliceDAG p.1.1 p.1.2 p.2.1 p.2.2) := by
  let Outer := (Nat × List BGate) × (List Nat × List BGate)
  let _ : Primcodable Outer := inferInstance
  let MDom := Outer × BGate
  let _ : Primcodable MDom := inferInstance
  have base : Primrec (fun x : MDom => x.1.1.1 + x.1.1.2.length) :=
    Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have inW : Primrec (fun x : MDom => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have rw1 (sel : MDom → Nat) (hsel : Primrec sel) :
      Primrec (fun x : MDom => remapWire (x.1.1.1 + x.1.1.2.length) x.1.2.1 (sel x)) :=
    Primrec.ite (Primrec.nat_lt.comp hsel (Primrec.list_length.comp inW))
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp inW hsel) (Primrec.const 0))
      (Primrec.nat_add.comp base (Primrec.nat_sub.comp hsel (Primrec.list_length.comp inW)))
  have rg : Primrec (fun x : MDom => remapGate (x.1.1.1 + x.1.1.2.length) x.1.2.1 x.2) :=
    (Primrec.fst.comp Primrec.snd).pair
      ((rw1 _ (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
        (rw1 _ (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_append.comp
    (Primrec.list_map (Primrec.snd.comp Primrec.snd) rg.to₂)
    (Primrec.snd.comp Primrec.fst)

/-- Specification of `spliceDAG`: extends `gs₀`, preserves well-formedness, adds `subGs.length` gates, and evaluates every spliced gate to the value of `subGs` on the wire vector `inWires`. -/
theorem spliceDAG_spec {m : Nat} {gs₀ : List BGate} {inWires : List Nat}
    {subGs : List BGate} (hwf₀ : wfDAG m gs₀) (hin : ∀ u ∈ inWires, u < m + gs₀.length)
    (hwf_sub : wfDAG inWires.length subGs) :
    let gs' := spliceDAG m gs₀ inWires subGs
    ExtendsDAG m gs₀ gs' ∧
      gs'.length = gs₀.length + subGs.length ∧
      ∀ (w : Word), w.length = m →
        ∀ u < inWires.length + subGs.length,
          remapWire (m + gs₀.length) inWires u < m + gs'.length ∧
            wireVal (evalDAG w gs') (remapWire (m + gs₀.length) inWires u) =
              wireVal (evalDAG (inWires.map fun x => wireVal (evalDAG w gs₀) x) subGs) u := by
  set L := inWires.length
  set base := m + gs₀.length
  induction subGs with
  | nil =>
      refine ⟨uExt_refl hwf₀, by simp [spliceDAG], fun w _ u hu => ?_⟩
      simp only [List.length_nil, Nat.add_zero] at hu
      have hmem : inWires[u] ∈ inWires := List.getElem_mem hu
      have hlt : inWires[u] < base := hin _ hmem
      have hrw : remapWire base inWires u = inWires[u] := by
        simp [remapWire, L, hu, wireAt]
      have hget : inWires[u]? = some inWires[u] := List.getElem?_eq_getElem hu
      refine ⟨by simpa [spliceDAG, hrw] using hlt, ?_⟩
      simp [spliceDAG, hrw, evalDAG, wireVal, hget]
  | cons g rest ih =>
      obtain ⟨hwf_rest, hwf_g⟩ := hwf_sub
      obtain ⟨hext_r, hlen_r, hval_r⟩ := ih hwf_rest
      set gs_r := spliceDAG m gs₀ inWires rest
      have hg_wf : wfGate (m + gs_r.length) (remapGate base inWires g) := by
        rcases g with ⟨op, u, v⟩
        match op with
        | 0 | 1 => trivial
        | 2 =>
            have hu : u < L + rest.length := hwf_g
            exact (hval_r (List.replicate m false) (List.length_replicate) u hu).1
        | _ + 3 =>
            obtain ⟨hu, hv⟩ : u < L + rest.length ∧ v < L + rest.length := hwf_g
            exact ⟨(hval_r (List.replicate m false) (List.length_replicate) u hu).1,
              (hval_r (List.replicate m false) (List.length_replicate) v hv).1⟩
      obtain ⟨hext_g, hlt_g, hlen_g, hev_g⟩ := uEmitGate_spec hext_r.wf hg_wf
      have hcons : spliceDAG m gs₀ inWires (g :: rest) =
          (emitGate m gs_r (remapGate base inWires g)).1 := rfl
      refine ⟨uExt_trans hext_r (hcons ▸ hext_g), ?_, fun w hw u hu => ?_⟩
      · simp [spliceDAG]
        omega
      · let ys := inWires.map fun x => wireVal (evalDAG w gs₀) x
        have hys_len : ys.length = L := by simp [ys, L]
        simp only [List.length_cons] at hu
        by_cases hlt : u < L + rest.length
        · obtain ⟨hrw_lt, hrw_val⟩ := hval_r w hw u hlt
          refine ⟨by rw [hcons, hlen_g]; omega, ?_⟩
          rw [hcons, hext_g.preserves w hw _ hrw_lt, hrw_val]
          simp only [evalDAG, wireVal]
          rw [List.getElem?_append_left (by simp; omega)]
        · have heq : u = L + rest.length := by omega
          subst heq
          have hrw_top : remapWire base inWires (L + rest.length) = m + gs_r.length := by
            simp [remapWire, L, base, hlen_r]; omega
          refine ⟨by rw [hcons, hrw_top, hlen_g]; omega, ?_⟩
          have hrw_gate : evalGate (evalDAG w gs_r) (remapGate base inWires g) =
              evalGate (evalDAG ys rest) g := by
            rcases g with ⟨op, gu, gv⟩
            match op with
            | 0 | 1 => rfl
            | 2 =>
                have hgu : gu < L + rest.length := hwf_g
                simp [remapGate, evalGate, ys, (hval_r w hw gu hgu).2]
            | _ + 3 =>
                obtain ⟨hgu, hgv⟩ : gu < L + rest.length ∧ gv < L + rest.length := hwf_g
                simp [remapGate, evalGate, ys, (hval_r w hw gu hgu).2, (hval_r w hw gv hgv).2]
          have h1 : wireVal (evalDAG w (spliceDAG m gs₀ inWires (g :: rest)))
              (remapWire base inWires (L + rest.length)) =
              evalGate (evalDAG w gs_r) (remapGate base inWires g) := by
            rw [hcons, hrw_top]
            exact hev_g w hw
          rw [h1, hrw_gate]
          change evalGate (evalDAG ys rest) g =
            wireVal (evalDAG ys rest ++ [evalGate (evalDAG ys rest) g]) (L + rest.length)
          have hlen_eval : (evalDAG ys rest).length = L + rest.length := by simp [hys_len]
          rw [← hlen_eval]
          simp [wireVal]

attribute [irreducible] spliceDAG

private theorem uEmitConst_spec {m : Nat} {gs : List BGate} (hwf : wfDAG m gs) (b : Bool) :
    let r := emitConst m gs b
    ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs.length + 1 ∧
      ∀ w : Word, w.length = m → wireVal (evalDAG w r.1) r.2 = b := by
  have hg : wfGate (m + gs.length) (if b then 1 else 0, (0, 0)) := by cases b <;> trivial
  obtain ⟨hext, hlt, hlen, hev⟩ := uEmitGate_spec hwf hg
  exact ⟨hext, hlt, hlen, fun w hw => (hev w hw).trans (by cases b <;> rfl)⟩

private theorem uWireAt_lt {ws : List Nat} {d B : Nat}
    (hd : d < B) (hws : ∀ u ∈ ws, u < B) (i : Nat) : wireAt ws d i < B := by
  rcases h : ws[i]? with _ | u
  · simpa [wireAt, h] using hd
  · simpa [wireAt, h] using hws u (List.mem_of_getElem? h)

private theorem uEmitMapRange_spec {α : Type} {m C k : Nat}
    {step : α → List BGate × Nat → List BGate × Nat} {ctx : α} {gs₀ : List BGate}
    {valFn : Word → Nat → Bool} (hwf₀ : wfDAG m gs₀)
    (hstep : ∀ gs i, ExtendsDAG m gs₀ gs → i < k →
      let r := step ctx (gs, i)
      ExtendsDAG m gs r.1 ∧ r.2 < m + r.1.length ∧ r.1.length ≤ gs.length + C ∧
        ∀ w : Word, w.length = m → wireVal (evalDAG w r.1) r.2 = valFn w i) :
    let res := emitMapRange step ctx gs₀ k
    ExtendsDAG m gs₀ res.1 ∧ res.2.length = k ∧
      (∀ u ∈ res.2, u < m + res.1.length) ∧
      res.1.length ≤ gs₀.length + k * C ∧
      ∀ w : Word, w.length = m → ∀ i < k, ∀ d : Nat,
        wireVal (evalDAG w res.1) (wireAt res.2 d i) = valFn w i := by
  induction k with
  | zero =>
      exact ⟨uExt_refl hwf₀, rfl, by simp [emitMapRange], by simp [emitMapRange],
        fun _ _ _ h _ => by omega⟩
  | succ k ih =>
      obtain ⟨hext1, hlen1, hmem1, hcnt1, hev1⟩ :=
        ih (fun gs i hg hi => hstep gs i hg (Nat.lt_succ_of_lt hi))
      set prev := emitMapRange step ctx gs₀ k
      obtain ⟨hext2, hlt2, hcnt2, hev2⟩ := hstep prev.1 k hext1 (Nat.lt_succ_self k)
      set r := step ctx (prev.1, k)
      have hres1 : (emitMapRange step ctx gs₀ (k + 1)).1 = r.1 := rfl
      have hres2 : (emitMapRange step ctx gs₀ (k + 1)).2 = prev.2 ++ [r.2] := rfl
      refine ⟨uExt_trans hext1 hext2, by rw [hres2]; simp [hlen1], ?_, ?_, ?_⟩
      · intro u hu
        rw [hres1]; rw [hres2, List.mem_append, List.mem_singleton] at hu
        rcases hu with hu1 | rfl
        · have := hmem1 u hu1; have := hext2.len_le; omega
        · exact hlt2
      · rw [hres1, Nat.succ_mul]; omega
      · intro w hw i hi d
        rw [hres1, hres2]
        by_cases hik : i < k
        · have hprev_i : wireAt (prev.2 ++ [r.2]) d i = wireAt prev.2 d i := by
            simp [wireAt, List.getElem?_append_left (by omega : i < prev.2.length)]
          have hu_lt : wireAt prev.2 d i < m + prev.1.length := by
            have hget : prev.2[i]? = some (prev.2[i]'(by omega)) :=
              List.getElem?_eq_getElem (by omega)
            simpa [wireAt, hget] using hmem1 _ (List.getElem_mem _)
          rw [hprev_i]
          exact (hext2.preserves w hw _ hu_lt).trans (hev1 w hw i hik d)
        · obtain rfl : i = k := by omega
          have hlast : wireAt (prev.2 ++ [r.2]) d i = r.2 := by
            simp [wireAt, hlen1]
          rw [hlast]
          exact hev2 w hw

private theorem uEmitGate_primrec :
    Primrec (fun p : Nat × (List BGate × BGate) => emitGate p.1 p.2.1 p.2.2) :=
  (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_add.comp Primrec.fst (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))

private theorem uEmitConst_primrec :
    Primrec (fun p : Nat × (List BGate × Bool) => emitConst p.1 p.2.1 p.2.2) :=
  (uEmitGate_primrec.comp <| Primrec.fst.pair <| (Primrec.fst.comp Primrec.snd).pair <|
    (Primrec.cond (Primrec.snd.comp Primrec.snd) (Primrec.const 1) (Primrec.const 0)).pair
      (Primrec.const (0, 0))).of_eq fun ⟨_, _, b⟩ => by cases b <;> rfl

private theorem uEmitNot_primrec :
    Primrec (fun p : Nat × (List BGate × Nat) => emitNot p.1 p.2.1 p.2.2) :=
  uEmitGate_primrec.comp <| Primrec.fst.pair <| (Primrec.fst.comp Primrec.snd).pair <|
    (Primrec.const 2).pair ((Primrec.snd.comp Primrec.snd).pair (Primrec.const 0))

private theorem uEmitAnd_primrec :
    Primrec (fun p : Nat × (List BGate × (Nat × Nat)) => emitAnd p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  uEmitGate_primrec.comp <| Primrec.fst.pair <| (Primrec.fst.comp Primrec.snd).pair <|
    (Primrec.const 3).pair (Primrec.snd.comp Primrec.snd)

private theorem uEmitOr_primrec :
    Primrec (fun p : Nat × (List BGate × (Nat × Nat)) => emitOr p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Dom := Nat × (List BGate × (Nat × Nat))
  have m : Primrec (fun p : Dom => p.1) := Primrec.fst
  have gs : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have u : Primrec (fun p : Dom => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have v : Primrec (fun p : Dom => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have r1 := uEmitNot_primrec.comp (m.pair (gs.pair u))
  have r2 := uEmitNot_primrec.comp (m.pair ((Primrec.fst.comp r1).pair v))
  have r3 := uEmitAnd_primrec.comp
    (m.pair ((Primrec.fst.comp r2).pair ((Primrec.snd.comp r1).pair (Primrec.snd.comp r2))))
  exact uEmitNot_primrec.comp (m.pair ((Primrec.fst.comp r3).pair (Primrec.snd.comp r3)))

private theorem uEmitMux_primrec :
    Primrec (fun p : Nat × (List BGate × (Nat × (Nat × Nat))) =>
      emitMux p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let Dom := Nat × (List BGate × (Nat × (Nat × Nat)))
  have m : Primrec (fun p : Dom => p.1) := Primrec.fst
  have gs : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have sel : Primrec (fun p : Dom => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have t : Primrec (fun p : Dom => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have f : Primrec (fun p : Dom => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have r1 := uEmitAnd_primrec.comp (m.pair (gs.pair (sel.pair t)))
  have r2 := uEmitNot_primrec.comp (m.pair ((Primrec.fst.comp r1).pair sel))
  have r3 := uEmitAnd_primrec.comp
    (m.pair ((Primrec.fst.comp r2).pair ((Primrec.snd.comp r2).pair f)))
  exact uEmitOr_primrec.comp
    (m.pair ((Primrec.fst.comp r3).pair ((Primrec.snd.comp r1).pair (Primrec.snd.comp r3))))

private theorem uEmitOrList_primrec :
    Primrec (fun p : (Nat × Nat) × (List BGate × List Nat) =>
      emitOrList p.1.1 p.1.2 p.2.1 p.2.2) :=
  Primrec.list_foldl (Primrec.snd.comp Primrec.snd)
    ((Primrec.fst.comp Primrec.snd).pair (Primrec.snd.comp Primrec.fst))
    (uEmitOr_primrec.comp <|
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
        ((Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).pair
          ((Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).pair
            (Primrec.snd.comp Primrec.snd)))).to₂

attribute [local irreducible] emitNot emitAnd emitOr emitMux emitOrList

private theorem uEmitMapRange_primrec {α : Type} [Primcodable α]
    {step : α → List BGate × Nat → List BGate × Nat} (hstep : Primrec₂ step) :
    Primrec (fun p : α × (List BGate × Nat) => emitMapRange step p.1 p.2.1 p.2.2) := by
  let Dom := (α × (List BGate × Nat)) × (Nat × (List BGate × List Nat))
  have ctx : Primrec (fun x : Dom => x.1.1) := Primrec.fst.comp Primrec.fst
  have idx : Primrec (fun x : Dom => x.2.1) := Primrec.fst.comp Primrec.snd
  have accGs : Primrec (fun x : Dom => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have accWs : Primrec (fun x : Dom => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have r := hstep.comp ctx (accGs.pair idx)
  refine (Primrec.nat_rec' (Primrec.snd.comp Primrec.snd)
    ((Primrec.fst.comp Primrec.snd).pair (Primrec.const ([] : List Nat)))
    ((Primrec.fst.comp r).pair (Primrec.list_concat.comp accWs (Primrec.snd.comp r))).to₂).of_eq
    fun ⟨ctxv, gs₀, k⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp [emitMapRange, ← ih]

attribute [local irreducible] emitGate emitConst

/-- Vectorwise 2-way mux over `W` wire indices (`7 * W` gates). -/
def emitMuxVec (m fWire sel : Nat) (tVec fVec : List Nat) (gs₀ : List BGate) (W : Nat) :
    List BGate × List Nat :=
  emitMapRange
    (fun (ctx : Nat × (Nat × (Nat × (List Nat × List Nat)))) (acc : List BGate × Nat) =>
      emitMux ctx.1 acc.1 ctx.2.2.1
        (wireAt ctx.2.2.2.1 ctx.2.1 acc.2)
        (wireAt ctx.2.2.2.2 ctx.2.1 acc.2))
    (m, (fWire, (sel, (tVec, fVec)))) gs₀ W

private theorem emitMuxVec_prim {α : Type} [Primcodable α]
    {m fW sel W : α → Nat} {tV fV : α → List Nat} {gs₀ : α → List BGate}
    (hm : Primrec m) (hfW : Primrec fW) (hsel : Primrec sel)
    (htV : Primrec tV) (hfV : Primrec fV) (hgs : Primrec gs₀) (hW : Primrec W) :
    Primrec (fun a => emitMuxVec (m a) (fW a) (sel a) (tV a) (fV a) (gs₀ a) (W a)) := by
  let SDom := α × (List BGate × Nat)
  let _ : Primcodable SDom := inferInstance
  have sa : Primrec (fun x : SDom => x.1) := Primrec.fst
  have gs : Primrec (fun x : SDom => x.2.1) := Primrec.fst.comp Primrec.snd
  have idx : Primrec (fun x : SDom => x.2.2) := Primrec.snd.comp Primrec.snd
  have wT := Primrec.option_getD.comp (Primrec.list_getElem?.comp (htV.comp sa) idx) (hfW.comp sa)
  have wF := Primrec.option_getD.comp (Primrec.list_getElem?.comp (hfV.comp sa) idx) (hfW.comp sa)
  have hstep := (uEmitMux_primrec.comp
    ((hm.comp sa).pair (gs.pair ((hsel.comp sa).pair (wT.pair wF))))).to₂
  refine ((uEmitMapRange_primrec hstep).comp (Primrec.id.pair (hgs.pair hW))).of_eq fun a => ?_
  dsimp only [emitMuxVec]
  suffices ∀ k,
      emitMapRange (fun a_1 acc => emitMux (m a_1) acc.1 (sel a_1)
        (wireAt (tV a_1) (fW a_1) acc.2) (wireAt (fV a_1) (fW a_1) acc.2)) a (gs₀ a) k =
      emitMapRange (fun (ctx : Nat × (Nat × (Nat × (List Nat × List Nat)))) (acc : List BGate × Nat) =>
        emitMux ctx.1 acc.1 ctx.2.2.1
          (wireAt ctx.2.2.2.1 ctx.2.1 acc.2) (wireAt ctx.2.2.2.2 ctx.2.1 acc.2))
        (m a, (fW a, (sel a, (tV a, fV a)))) (gs₀ a) k from this (W a)
  intro k
  induction k with
  | zero => rfl
  | succ k ih => simp [emitMapRange, ih]

/-- Specification of `emitMuxVec`: emits a `W`-bit multiplexer selecting `tVec` when `sel` is `true` and `fVec` otherwise, with linear gate overhead `3 * W`. -/
theorem emitMuxVec_spec {m fWire sel W : Nat} {tVec fVec : List Nat} {gs₀ : List BGate}
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length) (hsel : sel < m + gs₀.length)
    (htV : ∀ u ∈ tVec, u < m + gs₀.length) (hfV : ∀ u ∈ fVec, u < m + gs₀.length) :
    let res := emitMuxVec m fWire sel tVec fVec gs₀ W
    ExtendsDAG m gs₀ res.1 ∧ res.2.length = W ∧
      (∀ u ∈ res.2, u < m + res.1.length) ∧
      res.1.length ≤ gs₀.length + 7 * W ∧
      ∀ w : Word, w.length = m → ∀ i < W, ∀ d : Nat,
        wireVal (evalDAG w res.1) (wireAt res.2 d i) =
          if wireVal (evalDAG w gs₀) sel then wireVal (evalDAG w gs₀) (wireAt tVec fWire i)
          else wireVal (evalDAG w gs₀) (wireAt fVec fWire i) := by
  have hm := uEmitMapRange_spec (C := 7) (k := W)
    (step := fun (ctx : Nat × (Nat × (Nat × (List Nat × List Nat)))) (acc : List BGate × Nat) =>
      emitMux ctx.1 acc.1 ctx.2.2.1
        (wireAt ctx.2.2.2.1 ctx.2.1 acc.2)
        (wireAt ctx.2.2.2.2 ctx.2.1 acc.2))
    (ctx := (m, (fWire, (sel, (tVec, fVec)))))
    (valFn := fun w i =>
      if wireVal (evalDAG w gs₀) sel then wireVal (evalDAG w gs₀) (wireAt tVec fWire i)
      else wireVal (evalDAG w gs₀) (wireAt fVec fWire i))
    hwf₀
    fun gs i hext _ => by
      have hwT : wireAt tVec fWire i < m + gs₀.length := uWireAt_lt hf htV i
      have hwF : wireAt fVec fWire i < m + gs₀.length := uWireAt_lt hf hfV i
      have hsel' := uLt_ext hext hsel; have hwT' := uLt_ext hext hwT; have hwF' := uLt_ext hext hwF
      obtain ⟨hmux, hlt, hlen, hev⟩ := uEmitMux_spec hext.wf hsel' hwT' hwF'
      refine ⟨hmux, hlt, by dsimp only; omega, fun w hw => ?_⟩
      dsimp only
      rw [hev w hw, hext.preserves w hw sel hsel, hext.preserves w hw _ hwT,
        hext.preserves w hw _ hwF]
  obtain ⟨hext, hlen, hmem, hcnt, hev⟩ := hm
  exact ⟨hext, hlen, hmem, by rw [Nat.mul_comm] at hcnt; exact hcnt, hev⟩

attribute [irreducible] emitMuxVec

/-- Evaluate a tabulated predicate `tbl : List (Bool × Bool)` (`tbl[i] = (pred i false, pred i true)`)
against a one-hot state vector `sWires` and input bit wire `bWire` (`11 * tbl.length` gates). -/
def emitOneHotTerm (m fWire bWire : Nat) (sWires : List Nat) (tbl : List (Bool × Bool))
    (gs : List BGate) (i : Nat) : List BGate × Nat :=
  let si := wireAt sWires fWire i
  let pr := tbl[i]?.getD (false, false)
  emitMux m gs bWire (if pr.2 then si else fWire) (if pr.1 then si else fWire)

/-- Emits a DAG predicate over one-hot state wires `sWires` and input bit `bWire` specified by truth table `tbl`. -/
def emitOneHotPred (m fWire : Nat) (tbl : List (Bool × Bool)) (gs₀ : List BGate)
    (sWires : List Nat) (bWire : Nat) : List BGate × Nat :=
  let terms := emitMapRange
    (fun (ctx : Nat × (Nat × (Nat × (List Nat × List (Bool × Bool))))) (acc : List BGate × Nat) =>
      emitOneHotTerm ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2 acc.1 acc.2)
    (m, (fWire, (bWire, (sWires, tbl)))) gs₀ tbl.length
  emitOrList m fWire terms.1 terms.2

private theorem emitOneHotPred_prim {α : Type} [Primcodable α]
    {m fW bW : α → Nat} {tbl : α → List (Bool × Bool)} {gs₀ : α → List BGate}
    {sW : α → List Nat}
    (hm : Primrec m) (hfW : Primrec fW) (htbl : Primrec tbl)
    (hgs : Primrec gs₀) (hsW : Primrec sW) (hbW : Primrec bW) :
    Primrec (fun a => emitOneHotPred (m a) (fW a) (tbl a) (gs₀ a) (sW a) (bW a)) := by
  let SDom := α × (List BGate × Nat)
  let _ : Primcodable SDom := inferInstance
  have sa : Primrec (fun x : SDom => x.1) := Primrec.fst
  have gs : Primrec (fun x : SDom => x.2.1) := Primrec.fst.comp Primrec.snd
  have idx : Primrec (fun x : SDom => x.2.2) := Primrec.snd.comp Primrec.snd
  have si : Primrec (fun x : SDom => wireAt (sW x.1) (fW x.1) x.2.2) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (hsW.comp sa) idx) (hfW.comp sa)
  have pr : Primrec (fun x : SDom => (let l := tbl x.1; l[x.2.2]?).getD (false, false)) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp (htbl.comp sa) idx)
      (Primrec.const (false, false))
  have tBr : Primrec (fun x : SDom =>
      if ((let l := tbl x.1; l[x.2.2]?).getD (false, false)).2 then wireAt (sW x.1) (fW x.1) x.2.2
      else fW x.1) :=
    (Primrec.cond (Primrec.snd.comp pr) si (hfW.comp sa)).of_eq fun _ => by
      simp [Bool.cond_eq_ite]
  have fBr : Primrec (fun x : SDom =>
      if ((let l := tbl x.1; l[x.2.2]?).getD (false, false)).1 then wireAt (sW x.1) (fW x.1) x.2.2
      else fW x.1) :=
    (Primrec.cond (Primrec.fst.comp pr) si (hfW.comp sa)).of_eq fun _ => by
      simp [Bool.cond_eq_ite]
  have hstep := (uEmitMux_primrec.comp
    ((hm.comp sa).pair (gs.pair ((hbW.comp sa).pair (tBr.pair fBr))))).to₂
  have terms := (uEmitMapRange_primrec hstep).comp
    (Primrec.id.pair (hgs.pair (Primrec.list_length.comp htbl)))
  refine (uEmitOrList_primrec.comp ((hm.pair hfW).pair terms)).of_eq fun a => ?_
  dsimp only [emitOneHotPred]
  congr 1
  · suffices ∀ k,
        (emitMapRange (fun a_1 acc => emitOneHotTerm (m a_1) (fW a_1) (bW a_1)
          (sW a_1) (tbl a_1) acc.1 acc.2) a (gs₀ a) k) =
        (emitMapRange (fun (ctx : Nat × (Nat × (Nat × (List Nat × List (Bool × Bool)))))
            (acc : List BGate × Nat) =>
          emitOneHotTerm ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2 acc.1 acc.2)
          (m a, (fW a, (bW a, (sW a, tbl a)))) (gs₀ a) k) by
      exact congrArg Prod.fst (this (tbl a).length)
    intro k; induction k with | zero => rfl | succ k ih => simp [emitMapRange, ih]
  · suffices ∀ k,
        (emitMapRange (fun a_1 acc => emitOneHotTerm (m a_1) (fW a_1) (bW a_1)
          (sW a_1) (tbl a_1) acc.1 acc.2) a (gs₀ a) k) =
        (emitMapRange (fun (ctx : Nat × (Nat × (Nat × (List Nat × List (Bool × Bool)))))
            (acc : List BGate × Nat) =>
          emitOneHotTerm ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2 acc.1 acc.2)
          (m a, (fW a, (bW a, (sW a, tbl a)))) (gs₀ a) k) by
      exact congrArg Prod.snd (this (tbl a).length)
    intro k; induction k with | zero => rfl | succ k ih => simp [emitMapRange, ih]

private theorem emitOneHotPred_raw_spec {m fWire : Nat} {tbl : List (Bool × Bool)}
    {gs₀ : List BGate} {sWires : List Nat} {bWire : Nat}
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length)
    (hb : bWire < m + gs₀.length) (hsW : ∀ u ∈ sWires, u < m + gs₀.length) :
    let r := emitOneHotPred m fWire tbl gs₀ sWires bWire
    ExtendsDAG m gs₀ r.1 ∧ r.2 < m + r.1.length ∧ r.1.length ≤ gs₀.length + 11 * tbl.length ∧
      ∀ w : Word, w.length = m →
        wireVal (evalDAG w r.1) r.2 =
          (wireVal (evalDAG w gs₀) fWire ||
            (List.range tbl.length).any fun i =>
              let pr := tbl[i]?.getD (false, false)
              if wireVal (evalDAG w gs₀) bWire then
                if pr.2 then wireVal (evalDAG w gs₀) (wireAt sWires fWire i)
                else wireVal (evalDAG w gs₀) fWire
              else
                if pr.1 then wireVal (evalDAG w gs₀) (wireAt sWires fWire i)
                else wireVal (evalDAG w gs₀) fWire) := by
  have hterms := uEmitMapRange_spec (C := 7) (k := tbl.length)
    (step := fun (ctx : Nat × (Nat × (Nat × (List Nat × List (Bool × Bool)))))
        (acc : List BGate × Nat) =>
      emitOneHotTerm ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2 acc.1 acc.2)
    (ctx := (m, (fWire, (bWire, (sWires, tbl)))))
    (valFn := fun w i =>
      let pr := tbl[i]?.getD (false, false)
      if wireVal (evalDAG w gs₀) bWire then
        if pr.2 then wireVal (evalDAG w gs₀) (wireAt sWires fWire i)
        else wireVal (evalDAG w gs₀) fWire
      else
        if pr.1 then wireVal (evalDAG w gs₀) (wireAt sWires fWire i)
        else wireVal (evalDAG w gs₀) fWire)
    hwf₀
    fun gs i hext _ => by
      have hf' : fWire < m + gs.length := Nat.lt_of_lt_of_le hf (Nat.add_le_add_left hext.len_le m)
      have hb' : bWire < m + gs.length := Nat.lt_of_lt_of_le hb (Nat.add_le_add_left hext.len_le m)
      have hsi : wireAt sWires fWire i < m + gs₀.length := uWireAt_lt hf hsW i
      have hsi' : wireAt sWires fWire i < m + gs.length :=
        Nat.lt_of_lt_of_le hsi (Nat.add_le_add_left hext.len_le m)
      set pr := tbl[i]?.getD (false, false)
      have ht_lt : (if pr.2 then wireAt sWires fWire i else fWire) < m + gs.length := by
        split <;> assumption
      have hf_lt : (if pr.1 then wireAt sWires fWire i else fWire) < m + gs.length := by
        split <;> assumption
      obtain ⟨hmux, hlt, hlen, hev⟩ := uEmitMux_spec hext.wf hb' ht_lt hf_lt
      refine ⟨hmux, hlt, by dsimp only [emitOneHotTerm, pr] at hlen ⊢; omega, fun w hw => ?_⟩
      dsimp only [emitOneHotTerm]
      rw [hev w hw, hext.preserves w hw bWire hb]
      by_cases hbw : wireVal (evalDAG w gs₀) bWire = true
      · simp only [hbw, ↓reduceIte]
        by_cases hp2 : pr.2 = true
        · simp [hp2, hext.preserves w hw _ hsi]
        · simp [hp2, hext.preserves w hw fWire hf]
      · simp only [hbw, Bool.false_eq_true, ↓reduceIte]
        by_cases hp1 : pr.1 = true
        · simp [hp1, hext.preserves w hw _ hsi]
        · simp [hp1, hext.preserves w hw fWire hf]
  obtain ⟨hext1, hlen1, hmem1, hcnt1, hev1⟩ := hterms
  set terms := emitMapRange
    (fun (ctx : Nat × (Nat × (Nat × (List Nat × List (Bool × Bool))))) (acc : List BGate × Nat) =>
      emitOneHotTerm ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2 acc.1 acc.2)
    (m, (fWire, (bWire, (sWires, tbl)))) gs₀ tbl.length
  have hf1 : fWire < m + terms.1.length := Nat.lt_of_lt_of_le hf (Nat.add_le_add_left hext1.len_le m)
  obtain ⟨hext2, hlt2, hlen2, hev2⟩ := uEmitOrList_spec hext1.wf hf1 hmem1
  refine ⟨uExt_trans hext1 hext2, hlt2, ?_, fun w hw => ?_⟩
  · change (emitOrList m fWire terms.1 terms.2).1.length ≤ gs₀.length + 11 * tbl.length
    rw [hlen2, hlen1]
    omega
  · change wireVal (evalDAG w (emitOrList m fWire terms.1 terms.2).1)
      (emitOrList m fWire terms.1 terms.2).2 = _
    rw [hev2 w hw, hext1.preserves w hw fWire hf]
    congr 1
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h
      obtain ⟨u, hu, htrue⟩ := List.any_eq_true.mp h
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      have hi_t : i < tbl.length := by omega
      have hw_at : wireAt terms.2 0 i = terms.2[i] := by
        simp [wireAt, List.getElem?_eq_getElem hi]
      rw [← hw_at, hev1 w hw i hi_t 0] at htrue
      exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi_t, htrue⟩
    · intro h
      obtain ⟨i, hi_r, htrue⟩ := List.any_eq_true.mp h
      have hi_t : i < tbl.length := List.mem_range.mp hi_r
      have hi : i < terms.2.length := by omega
      have hw_at : wireAt terms.2 0 i = terms.2[i] := by
        simp [wireAt, List.getElem?_eq_getElem hi]
      refine List.any_eq_true.mpr ⟨terms.2[i], List.mem_iff_getElem.mpr ⟨i, hi, rfl⟩, ?_⟩
      rw [← hw_at, hev1 w hw i hi_t 0]
      exact htrue

/-- Correctness and gate-count bound (`≤ 11 * tbl.length`) for `emitOneHotPred`. -/
theorem emitOneHotPred_spec {m fWire : Nat} {tbl : List (Bool × Bool)} {gs₀ : List BGate}
    {sWires : List Nat} {bWire : Nat} (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length)
    (hb : bWire < m + gs₀.length) (hsW : ∀ u ∈ sWires, u < m + gs₀.length) :
    let r := emitOneHotPred m fWire tbl gs₀ sWires bWire
    ExtendsDAG m gs₀ r.1 ∧ r.2 < m + r.1.length ∧ r.1.length ≤ gs₀.length + 11 * tbl.length ∧
      ∀ (w : Word) (s : Nat), w.length = m → wireVal (evalDAG w gs₀) fWire = false →
        s < tbl.length →
        (∀ i < tbl.length, wireVal (evalDAG w gs₀) (wireAt sWires fWire i) = decide (i = s)) →
        wireVal (evalDAG w r.1) r.2 =
          (if wireVal (evalDAG w gs₀) bWire then (tbl[s]?.getD (false, false)).2
           else (tbl[s]?.getD (false, false)).1) := by
  obtain ⟨hext, hlt, hcnt, hraw⟩ := emitOneHotPred_raw_spec hwf₀ hf hb hsW
  refine ⟨hext, hlt, hcnt, fun w s hw hf_val hs hoh => ?_⟩
  rw [hraw w hw, hf_val, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, hi, htrue⟩
    by_cases hbw : wireVal (evalDAG w gs₀) bWire = true
    · simp only [hbw, ↓reduceIte] at htrue ⊢
      by_cases hp : (tbl[i]?.getD (false, false)).2 = true
      · simp only [hp, ↓reduceIte, hoh i hi, decide_eq_true_eq] at htrue
        subst htrue; exact hp
      · simp [hp] at htrue
    · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at htrue ⊢
      by_cases hp : (tbl[i]?.getD (false, false)).1 = true
      · simp only [hp, ↓reduceIte, hoh i hi, decide_eq_true_eq] at htrue
        subst htrue; exact hp
      · simp [hp] at htrue
  · intro hval
    refine ⟨s, hs, ?_⟩
    by_cases hbw : wireVal (evalDAG w gs₀) bWire = true
    · simp only [hbw, ↓reduceIte] at hval ⊢
      simp [hval, hoh s hs]
    · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at hval ⊢
      simp [hval, hoh s hs]

/-- Transition a one-hot state vector `sWires` (`K` states) into a `K'`-state one-hot vector
via transition table `transTbl : List (Nat × Nat)` (`transTbl[s] = (next s false, next s true)`),
emitting `≤ 11 * K * K'` gates. -/
def emitOneHotTrans (m fWire K' : Nat) (transTbl : List (Nat × Nat)) (gs₀ : List BGate)
    (sWires : List Nat) (bWire : Nat) : List BGate × List Nat :=
  emitMapRange
    (fun (ctx : Nat × (Nat × (Nat × (List Nat × List (Nat × Nat))))) (acc : List BGate × Nat) =>
      let tbl_j := ctx.2.2.2.2.map fun pr => (pr.1 == acc.2, pr.2 == acc.2)
      emitOneHotPred ctx.1 ctx.2.1 tbl_j acc.1 ctx.2.2.2.1 ctx.2.2.1)
    (m, (fWire, (bWire, (sWires, transTbl)))) gs₀ K'

private theorem emitOneHotTrans_prim {α : Type} [Primcodable α]
    {m fW K' bW : α → Nat} {tr : α → List (Nat × Nat)} {gs₀ : α → List BGate}
    {sW : α → List Nat}
    (hm : Primrec m) (hfW : Primrec fW) (hK' : Primrec K') (htr : Primrec tr)
    (hgs : Primrec gs₀) (hsW : Primrec sW) (hbW : Primrec bW) :
    Primrec (fun a => emitOneHotTrans (m a) (fW a) (K' a) (tr a) (gs₀ a) (sW a) (bW a)) := by
  let SDom := α × (List BGate × Nat)
  let _ : Primcodable SDom := inferInstance
  have sa : Primrec (fun x : SDom => x.1) := Primrec.fst
  have cgs : Primrec (fun x : SDom => x.2.1) := Primrec.fst.comp Primrec.snd
  have cj : Primrec (fun x : SDom => x.2.2) := Primrec.snd.comp Primrec.snd
  have tbl_j : Primrec (fun x : SDom =>
      (tr x.1).map fun pr => (pr.1 == x.2.2, pr.2 == x.2.2)) :=
    Primrec.list_map (htr.comp sa)
      ((Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (cj.comp Primrec.fst)).pair
        (Primrec.beq.comp (Primrec.snd.comp Primrec.snd) (cj.comp Primrec.fst))).to₂
  have hstep := (emitOneHotPred_prim (hm.comp sa) (hfW.comp sa) tbl_j cgs
    (hsW.comp sa) (hbW.comp sa)).to₂
  refine ((uEmitMapRange_primrec hstep).comp (Primrec.id.pair (hgs.pair hK'))).of_eq fun a => ?_
  dsimp only [emitOneHotTrans]
  suffices ∀ k,
      emitMapRange (fun a_1 acc => emitOneHotPred (m a_1) (fW a_1)
        ((tr a_1).map fun pr => (pr.1 == acc.2, pr.2 == acc.2)) acc.1 (sW a_1) (bW a_1))
        a (gs₀ a) k =
      emitMapRange (fun (ctx : Nat × (Nat × (Nat × (List Nat × List (Nat × Nat)))))
          (acc : List BGate × Nat) =>
        let tbl_j := ctx.2.2.2.2.map fun pr => (pr.1 == acc.2, pr.2 == acc.2)
        emitOneHotPred ctx.1 ctx.2.1 tbl_j acc.1 ctx.2.2.2.1 ctx.2.2.1)
        (m a, (fW a, (bW a, (sW a, tr a)))) (gs₀ a) k from this (K' a)
  intro k; induction k with | zero => rfl | succ k ih => simp [emitMapRange, ih]

/-- Correctness and size bound for the one-hot automaton transition layer `emitOneHotTrans`. -/
theorem emitOneHotTrans_spec {m fWire K' : Nat} {transTbl : List (Nat × Nat)} {gs₀ : List BGate}
    {sWires : List Nat} {bWire : Nat} (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length)
    (hb : bWire < m + gs₀.length) (hsW : ∀ u ∈ sWires, u < m + gs₀.length) :
    let res := emitOneHotTrans m fWire K' transTbl gs₀ sWires bWire
    ExtendsDAG m gs₀ res.1 ∧ res.2.length = K' ∧
      (∀ u ∈ res.2, u < m + res.1.length) ∧
      res.1.length ≤ gs₀.length + K' * (11 * transTbl.length) ∧
      ∀ (w : Word) (s : Nat), w.length = m → wireVal (evalDAG w gs₀) fWire = false →
        s < transTbl.length →
        (∀ i < transTbl.length,
          wireVal (evalDAG w gs₀) (wireAt sWires fWire i) = decide (i = s)) →
        let nextS := if wireVal (evalDAG w gs₀) bWire then (transTbl[s]?.getD (0, 0)).2
                     else (transTbl[s]?.getD (0, 0)).1
        ∀ j < K', wireVal (evalDAG w res.1) (wireAt res.2 fWire j) = decide (j = nextS) := by
  let rawFn (w : Word) (j : Nat) : Bool :=
    let tj := transTbl.map (fun q => (q.1 == j, q.2 == j))
    wireVal (evalDAG w gs₀) fWire ||
      (List.range transTbl.length).any fun i =>
        let pr := tj[i]?.getD (false, false)
        if wireVal (evalDAG w gs₀) bWire then
          if pr.2 then wireVal (evalDAG w gs₀) (wireAt sWires fWire i)
          else wireVal (evalDAG w gs₀) fWire
        else
          if pr.1 then wireVal (evalDAG w gs₀) (wireAt sWires fWire i)
          else wireVal (evalDAG w gs₀) fWire
  have hm := uEmitMapRange_spec (C := 11 * transTbl.length) (k := K')
    (step := fun (ctx : Nat × (Nat × (Nat × (List Nat × List (Nat × Nat)))))
        (acc : List BGate × Nat) =>
      let tbl_j := ctx.2.2.2.2.map fun pr => (pr.1 == acc.2, pr.2 == acc.2)
      emitOneHotPred ctx.1 ctx.2.1 tbl_j acc.1 ctx.2.2.2.1 ctx.2.2.1)
    (ctx := (m, (fWire, (bWire, (sWires, transTbl)))))
    (valFn := rawFn) hwf₀
    fun gs j hext _ => by
      let tj := transTbl.map (fun q => (q.1 == j, q.2 == j))
      obtain ⟨hp_ext, hp_lt, hp_cnt, hp_raw⟩ := emitOneHotPred_raw_spec hext.wf
        (uLt_ext hext hf) (uLt_ext hext hb) (uMem_ext hext hsW) (tbl := tj)
      refine ⟨hp_ext, hp_lt, by simpa [tj] using hp_cnt, fun w hw => ?_⟩
      dsimp only
      rw [hp_raw w hw, hext.preserves w hw fWire hf, hext.preserves w hw bWire hb]
      simp only [tj, List.length_map, rawFn]
      exact congrArg _ (uAny_range_congr fun i _ => by rw [hext.preserves w hw _ (uWireAt_lt hf hsW i)])
  obtain ⟨hext, hlen, hmem, hcnt, hev⟩ := hm
  refine ⟨hext, hlen, hmem, hcnt, fun w s hw hf_val hs hoh j hj => ?_⟩
  set nextS := if wireVal (evalDAG w gs₀) bWire then (transTbl[s]?.getD (0, 0)).2
               else (transTbl[s]?.getD (0, 0)).1
  dsimp only [emitOneHotTrans]
  rw [hev w hw j hj fWire]
  dsimp only [rawFn]
  rw [hf_val, Bool.false_or]
  have hget_s : transTbl[s]? = some (transTbl[s]'hs) := List.getElem?_eq_getElem hs
  let tj := transTbl.map (fun q => (q.1 == j, q.2 == j))
  change ((List.range transTbl.length).any fun i =>
    let pr := tj[i]?.getD (false, false)
    if wireVal (evalDAG w gs₀) bWire then
      if pr.2 then wireVal (evalDAG w gs₀) (wireAt sWires fWire i)
      else false
    else
      if pr.1 then wireVal (evalDAG w gs₀) (wireAt sWires fWire i)
      else false) = decide (j = nextS)
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, hi, htrue⟩
    have hget_i : tj[i]? =
        some ((transTbl[i]'hi).1 == j, (transTbl[i]'hi).2 == j) := by
      simp [tj, List.getElem?_eq_getElem hi]
    rw [hget_i] at htrue
    dsimp only [Option.getD_some] at htrue
    by_cases hbw : wireVal (evalDAG w gs₀) bWire = true
    · simp only [hbw, ↓reduceIte] at htrue
      by_cases hp : ((transTbl[i]'hi).2 == j) = true
      · simp only [hp, ↓reduceIte, hoh i hi, decide_eq_true_eq] at htrue
        subst htrue
        rw [beq_iff_eq] at hp
        simp [nextS, hbw, hget_s, hp]
      · simp [hp] at htrue
    · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at htrue
      by_cases hp : ((transTbl[i]'hi).1 == j) = true
      · simp only [hp, ↓reduceIte, hoh i hi, decide_eq_true_eq] at htrue
        subst htrue
        rw [beq_iff_eq] at hp
        simp [nextS, hbw, hget_s, hp]
      · simp [hp] at htrue
  · intro hj_eq
    rw [decide_eq_true_eq] at hj_eq
    refine ⟨s, hs, ?_⟩
    have hget_map : tj[s]? =
        some ((transTbl[s]'hs).1 == j, (transTbl[s]'hs).2 == j) := by
      simp [tj, List.getElem?_eq_getElem hs]
    rw [hget_map]
    dsimp only [Option.getD_some]
    by_cases hbw : wireVal (evalDAG w gs₀) bWire = true
    · have hns : nextS = (transTbl[s]'hs).2 := by simp [nextS, hbw, hget_s]
      subst hj_eq
      simp [hbw, hns, hoh s hs]
    · have hns : nextS = (transTbl[s]'hs).1 := by simp [nextS, hbw, hget_s]
      subst hj_eq
      simp [hbw, hns, hoh s hs]

attribute [irreducible] emitOneHotPred emitOneHotTrans
attribute [local irreducible] tableauDAG

/-! ### 4.3 Clocked `BinaryMachine` Sub-DAGs via `tableauDAG` Splicing -/

private def evalClockedHalf (m : Nat) (p : PNP.BinaryMachine.Program) (T : Nat)
    (gs : List BGate) (inWires : List Nat) : List BGate × Nat :=
  let dag := tableauDAG p [] inWires.length T
  (spliceDAG m gs inWires dag.1, remapWire (m + gs.length) inWires dag.2)

private theorem evalClockedHalf_prim {α : Type} [Primcodable α]
    {m T : α → Nat} {p : α → PNP.BinaryMachine.Program} {gs : α → List BGate} {inW : α → List Nat}
    (hm : Primrec m) (hp : Primrec p) (hT : Primrec T) (hgs : Primrec gs) (hinW : Primrec inW) :
    Primrec (fun a => evalClockedHalf (m a) (p a) (T a) (gs a) (inW a)) := by
  have L := Primrec.list_length.comp hinW
  have dag := tableauDAG_primrec.comp (hp.pair ((Primrec.const ([] : Word)).pair (L.pair hT)))
  have out := Primrec.snd.comp dag
  exact (spliceDAG_primrec.comp ((hm.pair hgs).pair (hinW.pair (Primrec.fst.comp dag)))).pair
    (Primrec.ite (Primrec.nat_lt.comp out L)
      (Primrec.option_getD.comp (Primrec.list_getElem?.comp hinW out) (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.nat_add.comp hm (Primrec.list_length.comp hgs)) (Primrec.nat_sub.comp out L)))

private theorem evalClockedHalf_spec {m : Nat} {p : PNP.BinaryMachine.Program} {T : Nat}
    {gs₀ : List BGate} {inWires : List Nat} (hwf₀ : wfDAG m gs₀)
    (hin : ∀ u ∈ inWires, u < m + gs₀.length) :
    let r := evalClockedHalf m p T gs₀ inWires
    ExtendsDAG m gs₀ r.1 ∧ r.2 < m + r.1.length ∧
      r.1.length ≤ gs₀.length + 1320 * (p.length + inWires.length + T + 1) ^ 3 ∧
      ∀ w : Word, w.length = m →
        let ys := inWires.map fun u => wireVal (evalDAG w gs₀) u
        wireVal (evalDAG w r.1) r.2 = decide (PNP.BinaryMachine.evaluate p ys T = some true) := by
  obtain ⟨hwfD, houtD, hlenD, hevD⟩ := tableauDAG_spec p [] inWires.length T
  obtain ⟨hext, hlen, hsp⟩ := spliceDAG_spec hwf₀ hin hwfD
  set dag := tableauDAG p [] inWires.length T
  refine ⟨hext, (hsp (List.replicate m false) List.length_replicate dag.2 houtD).1, ?_, fun w hw => ?_⟩
  · change (spliceDAG m gs₀ inWires dag.1).length ≤ _
    dsimp only [dag] at hlen ⊢
    rw [hlen]; simp only [List.length_nil] at hlenD
    exact Nat.add_le_add_left (by simpa only [Nat.add_zero] using hlenD) gs₀.length
  · change wireVal (evalDAG w (spliceDAG m gs₀ inWires dag.1)) (remapWire (m + gs₀.length) inWires dag.2) = _
    rw [(hsp w hw dag.2 houtD).2]
    have hev := hevD (inWires.map fun u => wireVal (evalDAG w gs₀) u) (by simp only [List.length_map])
    simp only [List.nil_append] at hev
    exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact hev)

attribute [irreducible] evalClockedHalf

/-- Spliced sub-DAG computing `(evaluate p ys T == some true, evaluate p ys T == some false)`
on fixed-length wire vector `inWires` (`L := inWires.length`, `T := c * (L + 1) ^ k`). -/
def evalClockedFixedDAG (m : Nat) (p : PNP.BinaryMachine.Program) (c k : Nat)
    (gs₀ : List BGate) (inWires : List Nat) : List BGate × (Nat × Nat) :=
  let T := c * (inWires.length + 1) ^ k
  let rT := evalClockedHalf m p T gs₀ inWires
  let rF := evalClockedHalf m (invertHaltProgram p) (T + 1) rT.1 inWires
  (rF.1, (rT.2, rF.2))

private theorem evalClockedFixedDAG_prim {α : Type} [Primcodable α]
    {m c k : α → Nat} {p : α → PNP.BinaryMachine.Program}
    {gs₀ : α → List BGate} {inW : α → List Nat}
    (hm : Primrec m) (hp : Primrec p) (hc : Primrec c) (hk : Primrec k)
    (hgs : Primrec gs₀) (hinW : Primrec inW) :
    Primrec (fun a => evalClockedFixedDAG (m a) (p a) (c a) (k a) (gs₀ a) (inW a)) := by
  have hT := Primrec.nat_mul.comp hc
    (ClockedDiagonal.pow_primrec.comp (Primrec.succ.comp (Primrec.list_length.comp hinW)) hk)
  have rT := evalClockedHalf_prim hm hp hT hgs hinW
  have rF := evalClockedHalf_prim hm (invertHaltProgram_primrec.comp hp)
    (Primrec.succ.comp hT) (Primrec.fst.comp rT) hinW
  exact (Primrec.fst.comp rF).pair ((Primrec.snd.comp rT).pair (Primrec.snd.comp rF))

/-- Correctness and polynomial gate bound for compiling fixed-length clocked execution of `(p, c, k)` into a Boolean DAG returning both acceptance and rejection flags. -/
theorem evalClockedFixedDAG_spec {m : Nat} {p : PNP.BinaryMachine.Program} {c k : Nat}
    {gs₀ : List BGate} {inWires : List Nat} (hwf₀ : wfDAG m gs₀)
    (hin : ∀ u ∈ inWires, u < m + gs₀.length) :
    let L := inWires.length
    let T := c * (L + 1) ^ k
    let r := evalClockedFixedDAG m p c k gs₀ inWires
    ExtendsDAG m gs₀ r.1 ∧ r.2.1 < m + r.1.length ∧ r.2.2 < m + r.1.length ∧
      r.1.length ≤ gs₀.length + 2640 * (p.length + L + T + 3) ^ 3 ∧
      ∀ w : Word, w.length = m →
        let ys := inWires.map fun u => wireVal (evalDAG w gs₀) u
        wireVal (evalDAG w r.1) r.2.1 =
          decide (PNP.BinaryMachine.evaluate p ys T = some true) ∧
        wireVal (evalDAG w r.1) r.2.2 =
          decide (PNP.BinaryMachine.evaluate p ys T = some false) := by
  set L := inWires.length
  set T := c * (L + 1) ^ k
  obtain ⟨hext1, hwT1, hcnt1, hev1⟩ := evalClockedHalf_spec (T := T) (p := p) hwf₀ hin
  set rT := evalClockedHalf m p T gs₀ inWires
  have hin1 : ∀ u ∈ inWires, u < m + rT.1.length := fun u hu =>
    Nat.lt_of_lt_of_le (hin u hu) (Nat.add_le_add_left hext1.len_le m)
  obtain ⟨hext2, hwF2, hcnt2, hev2⟩ := evalClockedHalf_spec (T := T + 1) (p := invertHaltProgram p) hext1.wf hin1
  set rF := evalClockedHalf m (invertHaltProgram p) (T + 1) rT.1 inWires
  have hinv_len := invertHaltProgram_length_le p
  have hpow1 : (p.length + L + T + 1) ^ 3 ≤ (p.length + L + T + 3) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hpow2 : ((invertHaltProgram p).length + L + (T + 1) + 1) ^ 3 ≤ (p.length + L + T + 3) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  refine ⟨uExt_trans hext1 hext2, Nat.lt_of_lt_of_le hwT1 (Nat.add_le_add_left hext2.len_le m), hwF2, ?_, fun w hw => ?_⟩
  · change rF.1.length ≤ gs₀.length + 2640 * (p.length + L + T + 3) ^ 3
    have hL : inWires.length = L := rfl
    rw [hL] at hcnt1 hcnt2
    have hd1 := Nat.mul_le_mul_left 1320 hpow1
    have hd2 := Nat.mul_le_mul_left 1320 hpow2
    omega
  · have hys_eq1 : (inWires.map fun u => wireVal (evalDAG w rT.1) u) = inWires.map fun u => wireVal (evalDAG w gs₀) u :=
      List.map_congr_left fun u hu => hext1.preserves w hw u (hin u hu)
    constructor
    · change wireVal (evalDAG w rF.1) rT.2 = _; rw [hext2.preserves w hw rT.2 hwT1]; exact hev1 w hw
    · change wireVal (evalDAG w rF.1) rF.2 = _
      rw [hev2 w hw, hys_eq1]
      exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, evaluate_invertHaltProgram_iff, decide_eq_true_eq])

attribute [irreducible] evalClockedFixedDAG

/-- Variable-length clocked `BinaryMachine` evaluator over all possible lengths `L < bound`,
selected by one-hot length wires `lenWires`. -/
def varLenStep (m : Nat) (p : PNP.BinaryMachine.Program) (c k : Nat)
    (lenWires bitWires : List Nat) (fWire : Nat) (L : Nat)
    (st : List BGate × (Nat × Nat)) : List BGate × (Nat × Nat) :=
  let rFix := evalClockedFixedDAG m p c k st.1 (bitWires.take L)
  let wLen := wireAt lenWires fWire L
  let mT := emitAnd m rFix.1 wLen rFix.2.1
  let mF := emitAnd m mT.1 wLen rFix.2.2
  let accT := emitOr m mF.1 st.2.1 mT.2
  let accF := emitOr m accT.1 st.2.2 mF.2
  (accF.1, (accT.2, accF.2))

/-- Compiles variable-length clocked execution of `(p, c, k)` over length-selected prefixes up to `bound` into a single Boolean DAG. -/
def evalClockedVarLenDAG (m fWire : Nat) (p : PNP.BinaryMachine.Program) (c k : Nat)
    (gs₀ : List BGate) (lenWires bitWires : List Nat) (bound : Nat) : List BGate × (Nat × Nat) :=
  Nat.rec (gs₀, (fWire, fWire))
    (fun L st => varLenStep m p c k lenWires bitWires fWire L st) bound

private theorem evalClockedVarLenDAG_prim {α : Type} [Primcodable α]
    {m fW c k bnd : α → Nat} {p : α → PNP.BinaryMachine.Program}
    {gs₀ : α → List BGate} {lenW bitW : α → List Nat}
    (hm : Primrec m) (hfW : Primrec fW) (hp : Primrec p) (hc : Primrec c) (hk : Primrec k)
    (hgs : Primrec gs₀) (hlenW : Primrec lenW) (hbitW : Primrec bitW) (hbnd : Primrec bnd) :
    Primrec (fun a => evalClockedVarLenDAG (m a) (fW a) (p a) (c a) (k a)
      (gs₀ a) (lenW a) (bitW a) (bnd a)) := by
  let SDom := α × (Nat × (List BGate × (Nat × Nat)))
  let _ : Primcodable SDom := inferInstance
  have sa : Primrec (fun x : SDom => x.1) := Primrec.fst
  have sL : Primrec (fun x : SDom => x.2.1) := Primrec.fst.comp Primrec.snd
  have stGs : Primrec (fun x : SDom => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have stT : Primrec (fun x : SDom => x.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have stF : Primrec (fun x : SDom => x.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have takeB : Primrec (fun x : SDom => (bitW x.1).take x.2.1) :=
    Primrec.list_take.comp sL (hbitW.comp sa)
  have rFix := evalClockedFixedDAG_prim (hm.comp sa) (hp.comp sa) (hc.comp sa) (hk.comp sa)
    stGs takeB
  have wLen := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (hlenW.comp sa) sL) (hfW.comp sa)
  have sm := hm.comp sa
  have mT := uEmitAnd_primrec.comp
    (sm.pair ((Primrec.fst.comp rFix).pair (wLen.pair (Primrec.fst.comp (Primrec.snd.comp rFix)))))
  have mF := uEmitAnd_primrec.comp
    (sm.pair ((Primrec.fst.comp mT).pair (wLen.pair (Primrec.snd.comp (Primrec.snd.comp rFix)))))
  have accT := uEmitOr_primrec.comp
    (sm.pair ((Primrec.fst.comp mF).pair (stT.pair (Primrec.snd.comp mT))))
  have accF := uEmitOr_primrec.comp
    (sm.pair ((Primrec.fst.comp accT).pair (stF.pair (Primrec.snd.comp mF))))
  have stepP := (Primrec.fst.comp accF).pair ((Primrec.snd.comp accT).pair (Primrec.snd.comp accF))
  exact Primrec.nat_rec' hbnd (hgs.pair (hfW.pair hfW)) stepP.to₂

/-- Correctness and size bound for `evalClockedVarLenDAG`: computes `(accept, reject)` for the clocked run of `(p, c, k)` on the active prefix determined by `lenWires`. -/
theorem evalClockedVarLenDAG_spec {m fWire bound : Nat} {p : PNP.BinaryMachine.Program}
    {c k : Nat} {gs₀ : List BGate} {lenWires bitWires : List Nat}
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length)
    (hlenW : ∀ u ∈ lenWires, u < m + gs₀.length)
    (hbitW : ∀ u ∈ bitWires, u < m + gs₀.length) (hb_le : bound ≤ bitWires.length) :
    let r := evalClockedVarLenDAG m fWire p c k gs₀ lenWires bitWires bound
    ExtendsDAG m gs₀ r.1 ∧ r.2.1 < m + r.1.length ∧ r.2.2 < m + r.1.length ∧
      r.1.length ≤ gs₀.length + bound * (2640 * (p.length + bound + c * (bound + 1) ^ k + 3) ^ 3 + 10) ∧
      ∀ (w ys : Word), w.length = m → wireVal (evalDAG w gs₀) fWire = false →
        ys.length < bound →
        (∀ L < bound, wireVal (evalDAG w gs₀) (wireAt lenWires fWire L) = decide (L = ys.length)) →
        ((bitWires.take ys.length).map (fun u => wireVal (evalDAG w gs₀) u) = ys) →
        wireVal (evalDAG w r.1) r.2.1 =
          decide (PNP.BinaryMachine.evaluate p ys (c * (ys.length + 1) ^ k) = some true) ∧
        wireVal (evalDAG w r.1) r.2.2 =
          decide (PNP.BinaryMachine.evaluate p ys (c * (ys.length + 1) ^ k) = some false) := by
  set stepBound := 2640 * (p.length + bound + c * (bound + 1) ^ k + 3) ^ 3 + 10
  suffices hgen : ∀ K ≤ bound,
      let r := evalClockedVarLenDAG m fWire p c k gs₀ lenWires bitWires K
      ExtendsDAG m gs₀ r.1 ∧ r.2.1 < m + r.1.length ∧ r.2.2 < m + r.1.length ∧
        r.1.length ≤ gs₀.length + K * stepBound ∧
        ∀ (w : Word), w.length = m → wireVal (evalDAG w gs₀) fWire = false →
          wireVal (evalDAG w r.1) r.2.1 =
            ((List.range K).any fun L =>
              wireVal (evalDAG w gs₀) (wireAt lenWires fWire L) &&
                decide (PNP.BinaryMachine.evaluate p
                  ((bitWires.take L).map fun u => wireVal (evalDAG w gs₀) u)
                  (c * (L + 1) ^ k) = some true)) ∧
          wireVal (evalDAG w r.1) r.2.2 =
            ((List.range K).any fun L =>
              wireVal (evalDAG w gs₀) (wireAt lenWires fWire L) &&
                decide (PNP.BinaryMachine.evaluate p
                  ((bitWires.take L).map fun u => wireVal (evalDAG w gs₀) u)
                  (c * (L + 1) ^ k) = some false)) by
    obtain ⟨hext, hlt1, hlt2, hcnt, hev⟩ := hgen bound (Nat.le_refl _)
    refine ⟨hext, hlt1, hlt2, hcnt, fun w ys hw hf_val hys_lt hoh hbits => ?_⟩
    obtain ⟨hv1, hv2⟩ := hev w hw hf_val
    have collapse (target : Option Bool) :
        ((List.range bound).any fun L =>
          wireVal (evalDAG w gs₀) (wireAt lenWires fWire L) &&
            decide (PNP.BinaryMachine.evaluate p
              ((bitWires.take L).map fun u => wireVal (evalDAG w gs₀) u)
              (c * (L + 1) ^ k) = target)) =
        decide (PNP.BinaryMachine.evaluate p ys (c * (ys.length + 1) ^ k) = target) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
      constructor
      · rintro ⟨L, hL, hlen_eq, hdec⟩
        rw [hoh L hL, decide_eq_true_eq] at hlen_eq
        subst hlen_eq
        rwa [hbits] at hdec
      · intro hdec
        refine ⟨ys.length, hys_lt, ?_, ?_⟩
        · rw [hoh ys.length hys_lt]; simp
        · rwa [hbits]
    exact ⟨hv1.trans (collapse (some true)), hv2.trans (collapse (some false))⟩
  intro K hK
  induction K with
  | zero =>
      exact ⟨uExt_refl hwf₀, hf, hf, by simp [evalClockedVarLenDAG],
        fun w _ hf_val => ⟨by simp [evalClockedVarLenDAG, hf_val],
          by simp [evalClockedVarLenDAG, hf_val]⟩⟩
  | succ L ih =>
      obtain ⟨hext0, ht0_lt, hf0_lt, hcnt0, hev0⟩ := ih (Nat.le_of_lt hK)
      set prev := evalClockedVarLenDAG m fWire p c k gs₀ lenWires bitWires L
      have htake_mem : ∀ u ∈ bitWires.take L, u < m + prev.1.length := fun u hu =>
        uLt_ext hext0 (hbitW u (List.mem_of_mem_take hu))
      have htake_len : (bitWires.take L).length = L := List.length_take_of_le (by omega)
      obtain ⟨hextF, hwT_lt, hwF_lt, hcntF, hevF⟩ :=
        evalClockedFixedDAG_spec (p := p) (c := c) (k := k) hext0.wf htake_mem
      set rFix := evalClockedFixedDAG m p c k prev.1 (bitWires.take L)
      have hwLen0 : wireAt lenWires fWire L < m + gs₀.length := uWireAt_lt hf hlenW L
      have hwLenF := uLt_ext (uExt_trans hext0 hextF) hwLen0
      obtain ⟨hmT_ext, hmT_lt, hmT_len, hmT_ev⟩ := uEmitAnd_spec hextF.wf hwLenF hwT_lt
      set mT := emitAnd m rFix.1 (wireAt lenWires fWire L) rFix.2.1
      obtain ⟨hmF_ext, hmF_lt, hmF_len, hmF_ev⟩ :=
        uEmitAnd_spec hmT_ext.wf (uLt_ext hmT_ext hwLenF) (uLt_ext hmT_ext hwF_lt)
      set mF := emitAnd m mT.1 (wireAt lenWires fWire L) rFix.2.2
      have hext_to_mF := uExt_trans hextF (uExt_trans hmT_ext hmF_ext)
      obtain ⟨haccT_ext, haccT_lt, haccT_len, haccT_ev⟩ :=
        uEmitOr_spec hmF_ext.wf (uLt_ext hext_to_mF ht0_lt) (uLt_ext hmF_ext hmT_lt)
      set accT := emitOr m mF.1 prev.2.1 mT.2
      obtain ⟨haccF_ext, haccF_lt, haccF_len, haccF_ev⟩ :=
        uEmitOr_spec haccT_ext.wf (uLt_ext (uExt_trans hext_to_mF haccT_ext) hf0_lt) (uLt_ext haccT_ext hmF_lt)
      set accF := emitOr m accT.1 prev.2.2 mF.2
      have htot_ext := uExt_trans hext0 (uExt_trans hext_to_mF (uExt_trans haccT_ext haccF_ext))
      have haccT_final := uLt_ext haccF_ext haccT_lt
      have hpow_le : (p.length + (bitWires.take L).length + c * ((bitWires.take L).length + 1) ^ k + 3) ^ 3 ≤
          (p.length + bound + c * (bound + 1) ^ k + 3) ^ 3 := by
        rw [htake_len]
        apply Nat.pow_le_pow_left _ 3
        have hp_pow : (L + 1) ^ k ≤ (bound + 1) ^ k :=
          Nat.pow_le_pow_left (by omega) k
        have hmul : c * (L + 1) ^ k ≤ c * (bound + 1) ^ k :=
          Nat.mul_le_mul_left c hp_pow
        omega
      have hstep_cnt : accF.1.length ≤ prev.1.length + stepBound := by
        rw [haccF_len, haccT_len, hmF_len, hmT_len]
        have := Nat.mul_le_mul_left 2640 hpow_le
        dsimp only [stepBound]
        omega
      refine ⟨htot_ext, haccT_final, haccF_lt, ?_, fun w hw hf_val => ?_⟩
      · change accF.1.length ≤ _
        rw [Nat.succ_mul]
        omega
      · obtain ⟨hprev1, hprev2⟩ := hev0 w hw hf_val
        have hmap_eq : ((bitWires.take L).map fun u => wireVal (evalDAG w prev.1) u) =
            ((bitWires.take L).map fun u => wireVal (evalDAG w gs₀) u) := by
          apply List.map_congr_left
          intro u hu
          exact hext0.preserves w hw u (hbitW u (List.mem_of_mem_take hu))
        obtain ⟨hfixT, hfixF⟩ := hevF w hw
        simp only [htake_len, hmap_eq] at hfixT hfixF
        have hlen_pres1 : wireVal (evalDAG w rFix.1) (wireAt lenWires fWire L) =
            wireVal (evalDAG w gs₀) (wireAt lenWires fWire L) :=
          (uExt_trans hext0 hextF).preserves w hw _ hwLen0
        have hlen_pres2 : wireVal (evalDAG w mT.1) (wireAt lenWires fWire L) =
            wireVal (evalDAG w gs₀) (wireAt lenWires fWire L) :=
          (uExt_trans (uExt_trans hext0 hextF) hmT_ext).preserves w hw _ hwLen0
        constructor
        · change wireVal (evalDAG w accF.1) accT.2 = _
          rw [haccF_ext.preserves w hw _ haccT_lt, haccT_ev w hw,
            hext_to_mF.preserves w hw _ ht0_lt, hprev1,
            hmF_ext.preserves w hw _ hmT_lt, hmT_ev w hw, hlen_pres1, hfixT,
            List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        · change wireVal (evalDAG w accF.1) accF.2 = _
          rw [haccF_ev w hw,
            (uExt_trans hext_to_mF haccT_ext).preserves w hw _ hf0_lt, hprev2,
            haccT_ext.preserves w hw _ hmF_lt, hmF_ev w hw, hlen_pres2,
            hmT_ext.preserves w hw _ hwF_lt, hfixF,
            List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

attribute [irreducible] evalClockedVarLenDAG

/-! ### 4.4 Polynomial-Size `restrictDAG` and `evalZeroDAG` Sub-Circuits -/

/-- Output-length capacity (`4 * m + 1`) tracked per automaton state when compiling `restrictWord` on length-`m` inputs. -/
def restCap (m : Nat) : Nat := 4 * m + 1
/-- Total number of `(state, outputLen)` pairs in the bounded-length restriction transducer for width `m`. -/
def restStates (m : Nat) : Nat := 9 * restCap m

/-- Packs transducer control state `q ∈ [0, 8]` and output length `len ≤ 4 * m` into a single state index below `restStates m`. -/
def packRest (m q len : Nat) : Nat :=
  min q 8 * restCap m + min len (4 * m)

/-- Single-step output chunk `(keepPrev, emittedBits)` produced by `restStep bit` in control state `q` on input bit `b`. -/
def restChunk (bit : Bool) (q : Nat) (b : Bool) : Bool × Word :=
  match q with
  | 0 => (false, [])
  | 1 => (true, [b])
  | 2 => if b then (true, []) else (true, [false])
  | 3 => (true, [b])
  | 4 => if b then (true, []) else (true, [true, false])
  | 5 => if b then (true, []) else (false, [])
  | 6 => if b then (true, [true, true, true])
         else (true, if bit then [false, true, false, false] else [false, false])
  | 8 => (true, [b])
  | _ => (false, [])

/-- Next control state of the word-level restriction transducer `restStep` on input bit `b`. -/
def restNextQ (q : Nat) (b : Bool) : Nat :=
  match q with
  | 0 => if b then 1 else 7
  | 1 => if b then 1 else 2
  | 2 => if b then 4 else 3
  | 3 => 2
  | 4 => if b then 5 else 2
  | 5 => if b then 6 else 7
  | 6 => if b then 8 else 2
  | 8 => if b then 8 else 2
  | _ => 7

private theorem restStep_decomp (bit : Bool) (q : Nat) (acc : Word) (b : Bool) :
    restStep bit (q, acc) b =
      (restNextQ q b, (if (restChunk bit q b).1 then acc else []) ++ (restChunk bit q b).2) := by
  match q with
  | 0 | 1 | 3 | 7 | 8 | _ + 9 => cases b <;> rfl
  | 2 | 4 | 5 => cases b with | false => rfl | true => exact congrArg _ (List.append_nil acc).symm
  | 6 => cases b <;> cases bit <;> rfl

private theorem restNextQ_le (q : Nat) (b : Bool) : restNextQ q b ≤ 8 := by
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 9 => cases b <;> exact Nat.le_of_ble_eq_true rfl

private theorem restChunk_len_le (bit : Bool) (q : Nat) (b : Bool) :
    (restChunk bit q b).2.length ≤ 4 := by
  match q with
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 8 | _ + 9 => cases b <;> exact Nat.le_of_ble_eq_true rfl
  | 6 => cases b <;> cases bit <;> exact Nat.le_of_ble_eq_true rfl

private theorem restChunk_false_nil (bit : Bool) (q : Nat) (b : Bool)
    (hf : (restChunk bit q b).1 = false) : (restChunk bit q b).2 = [] := by
  match q with
  | 0 | 7 | _ + 9 => cases b <;> rfl
  | 1 | 2 | 3 | 4 | 8 => cases b <;> cases hf
  | 5 => cases b with | false => rfl | true => cases hf
  | 6 => cases b <;> cases bit <;> cases hf

private theorem packRest_lt (m q len : Nat) : packRest m q len < restStates m := by
  have h1 : min q 8 ≤ 8 := Nat.min_le_right _ _
  have h2 : min len (4 * m) < restCap m := by
    have := Nat.min_le_right len (4 * m)
    dsimp only [restCap]; omega
  dsimp only [packRest, restStates]
  have hmul : min q 8 * restCap m ≤ 8 * restCap m := Nat.mul_le_mul_right _ h1
  omega

private theorem packRest_div_mod {m q len : Nat} (hq : q ≤ 8) (hlen : len ≤ 4 * m) :
    packRest m q len / restCap m = q ∧ packRest m q len % restCap m = len := by
  have hc : 0 < restCap m := by dsimp only [restCap]; omega
  have hlt : len < restCap m := by dsimp only [restCap]; omega
  simp only [packRest, Nat.min_eq_left hq, Nat.min_eq_left hlen]
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt hlt, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

/-- Packed transition function advancing state-and-length index `s` by one input bit `b`. -/
def restTransEntry (m : Nat) (bit : Bool) (s : Nat) (b : Bool) : Nat :=
  let q := s / restCap m
  let len := s % restCap m
  let c := restChunk bit q b
  packRest m (restNextQ q b) ((if c.1 then len else 0) + c.2.length)

/-- Full `(false, true)` transition table of length `restStates m` for compiling the restriction transducer. -/
def restTransTbl (m : Nat) (bit : Bool) : List (Nat × Nat) :=
  (List.range (restStates m)).map fun s => (restTransEntry m bit s false, restTransEntry m bit s true)

/-- One-hot table indicating whether output bit position `p` keeps its previously written value on the current transducer step. -/
def restKeepTbl (m : Nat) (bit : Bool) (p : Nat) : List (Bool × Bool) :=
  (List.range (restStates m)).map fun s =>
    let q := s / restCap m
    let len := s % restCap m
    ((restChunk bit q false).1 && decide (p < len),
     (restChunk bit q true).1 && decide (p < len))

/-- One-hot table indicating whether output bit position `p` is newly written to `true` on the current transducer step. -/
def restSetTbl (m : Nat) (bit : Bool) (p : Nat) : List (Bool × Bool) :=
  (List.range (restStates m)).map fun s =>
    let q := s / restCap m
    let len := s % restCap m
    let cF := restChunk bit q false
    let cT := restChunk bit q true
    (cF.1 && decide (len ≤ p) && (cF.2[p - len]?.getD false),
     cT.1 && decide (len ≤ p) && (cT.2[p - len]?.getD false))

/-- Emits the DAG update for output bit position `p` in one step of the word-level restriction transducer. -/
def restBitStep (m fWire bWire : Nat) (bit : Bool) (sWires bitWires : List Nat)
    (gs : List BGate) (p : Nat) : List BGate × Nat :=
  let rKeep := emitOneHotPred m fWire (restKeepTbl m bit p) gs sWires bWire
  let rSet := emitOneHotPred m fWire (restSetTbl m bit p) rKeep.1 sWires bWire
  let rOld := emitAnd m rSet.1 rKeep.2 (wireAt bitWires fWire p)
  emitOr m rOld.1 rOld.2 rSet.2

/-- Advances the compiled restriction transducer DAG by one input bit `t`, updating both one-hot state and output bit wires. -/
def restrictStepDAG (m fWire : Nat) (bit : Bool) (t : Nat)
    (st : List BGate × (List Nat × List Nat)) : List BGate × (List Nat × List Nat) :=
  let gs := st.1
  let sW := st.2.1
  let bitW := st.2.2
  let rBits := emitMapRange
    (fun (ctx : Nat × (Nat × (Nat × (Bool × (List Nat × List Nat))))) (acc : List BGate × Nat) =>
      restBitStep ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2.1 ctx.2.2.2.2.2 acc.1 acc.2)
    (m, (fWire, (t, (bit, (sW, bitW))))) gs (4 * m)
  let rS := emitOneHotTrans m fWire (restStates m) (restTransTbl m bit) rBits.1 sW t
  (rS.1, (rS.2, rBits.2))

/-- Unrolls `restrictStepDAG` over the first `t` input bits of the length-`m` word. -/
def restrictLoopDAG (m fWire : Nat) (bit : Bool) (init : List BGate × (List Nat × List Nat)) :
    Nat → List BGate × (List Nat × List Nat)
  | 0 => init
  | t + 1 => restrictStepDAG m fWire bit t (restrictLoopDAG m fWire bit init t)

/-- One-hot table selecting transducer states whose recorded output length equals `L`. -/
def restLenTbl (m L : Nat) : List (Bool × Bool) :=
  (List.range (restStates m)).map fun s =>
    let eqL := s % restCap m == L
    (eqL, eqL)

/-- Compiles `restrictWord xs bit` on `m`-bit inputs into a Boolean DAG returning one-hot output-length wires and output bit wires. -/
def restrictDAG (m fWire tWire : Nat) (bit : Bool) (gs₀ : List BGate) :
    List BGate × (List Nat × List Nat) :=
  let sW0 := tWire :: List.replicate (restStates m - 1) fWire
  let bitW0 := List.replicate (4 * m) fWire
  let fin := restrictLoopDAG m fWire bit (gs₀, (sW0, bitW0)) m
  let rLen := emitMapRange
    (fun (ctx : Nat × (Nat × List Nat)) (acc : List BGate × Nat) =>
      emitOneHotPred ctx.1 ctx.2.1 (restLenTbl ctx.1 acc.2) acc.1 ctx.2.2 ctx.2.1)
    (m, (fWire, fin.2.1)) fin.1 m
  (rLen.1, (rLen.2, fin.2.2.take m))

private theorem restChunk_primrec :
    Primrec (fun p : Bool × (Nat × Bool) => restChunk p.1 p.2.1 p.2.2) := by
  let Dom := Bool × (Nat × Bool)
  have bit : Primrec (fun p : Dom => p.1) := Primrec.fst
  have q : Primrec (fun p : Dom => p.2.1) := Primrec.fst.comp Primrec.snd
  have b : Primrec (fun p : Dom => p.2.2) := Primrec.snd.comp Primrec.snd
  have fNil : Primrec (fun _ : Dom => (false, ([] : Word))) := Primrec.const (false, [])
  have tNil : Primrec (fun _ : Dom => (true, ([] : Word))) := Primrec.const (true, [])
  have tB : Primrec (fun p : Dom => (true, [p.2.2])) :=
    (Primrec.const true).pair (Primrec.list_cons.comp b (Primrec.const []))
  have s2 := Primrec.cond b tNil (Primrec.const (true, [false]))
  have s4 := Primrec.cond b tNil (Primrec.const (true, [true, false]))
  have s5 := Primrec.cond b tNil fNil
  have s6 := Primrec.cond b (Primrec.const (true, [true, true, true]))
    (Primrec.cond bit (Primrec.const (true, [false, true, false, false]))
      (Primrec.const (true, [false, false])))
  refine (Primrec.ite (Primrec.eq.comp q (Primrec.const 0)) fNil <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 1)) tB <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 2)) s2 <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 3)) tB <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 4)) s4 <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 5)) s5 <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 6)) s6 <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 8)) tB fNil).of_eq fun ⟨bitv, qv, bv⟩ => ?_
  match qv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 7 | 8 => cases bv <;> rfl
  | 6 => cases bv <;> cases bitv <;> rfl
  | k + 9 =>
      have h : k + 9 ≠ 0 ∧ k + 9 ≠ 1 ∧ k + 9 ≠ 2 ∧ k + 9 ≠ 3 ∧ k + 9 ≠ 4 ∧ k + 9 ≠ 5 ∧ k + 9 ≠ 6 ∧ k + 9 ≠ 8 := by omega
      simp only [h, ↓reduceIte, restChunk]

private theorem restNextQ_primrec : Primrec₂ restNextQ := by
  have q : Primrec (fun p : Nat × Bool => p.1) := Primrec.fst
  have b : Primrec (fun p : Nat × Bool => p.2) := Primrec.snd
  refine (Primrec.ite (Primrec.eq.comp q (Primrec.const 0))
      (Primrec.cond b (Primrec.const 1) (Primrec.const 7)) <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 1))
      (Primrec.cond b (Primrec.const 1) (Primrec.const 2)) <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 2))
      (Primrec.cond b (Primrec.const 4) (Primrec.const 3)) <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 3)) (Primrec.const 2) <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 4))
      (Primrec.cond b (Primrec.const 5) (Primrec.const 2)) <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 5))
      (Primrec.cond b (Primrec.const 6) (Primrec.const 7)) <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 6))
      (Primrec.cond b (Primrec.const 8) (Primrec.const 2)) <|
    Primrec.ite (Primrec.eq.comp q (Primrec.const 8))
      (Primrec.cond b (Primrec.const 8) (Primrec.const 2)) (Primrec.const 7)).of_eq
    fun ⟨qv, bv⟩ => ?_
  match qv with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => cases bv <;> rfl
  | k + 9 =>
      have h : k + 9 ≠ 0 ∧ k + 9 ≠ 1 ∧ k + 9 ≠ 2 ∧ k + 9 ≠ 3 ∧ k + 9 ≠ 4 ∧ k + 9 ≠ 5 ∧ k + 9 ≠ 6 ∧ k + 9 ≠ 8 := by omega
      simp only [h, ↓reduceIte, restNextQ]

private theorem restrictDAG_prim {α : Type} [Primcodable α]
    {m fW tW : α → Nat} (bit : Bool) {gs₀ : α → List BGate}
    (hm : Primrec m) (hfW : Primrec fW) (htW : Primrec tW) (hgs : Primrec gs₀) :
    Primrec (fun a => restrictDAG (m a) (fW a) (tW a) bit (gs₀ a)) := by
  have rCap : ∀ {β : Type} [Primcodable β] {fm : β → Nat}, Primrec fm →
      Primrec (fun b => restCap (fm b)) := fun h =>
    Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 4) h)
  have rSt : ∀ {β : Type} [Primcodable β] {fm : β → Nat}, Primrec fm →
      Primrec (fun b => restStates (fm b)) := fun h =>
    Primrec.nat_mul.comp (Primrec.const 9) (rCap h)
  have hTransTbl : ∀ {β : Type} [Primcodable β] {fm : β → Nat}, Primrec fm →
      Primrec (fun b => restTransTbl (fm b) bit) := fun {β _ fm} hfm => by
    let MDom := β × Nat
    let _ : Primcodable MDom := inferInstance
    have bm : Primrec (fun x : MDom => fm x.1) := hfm.comp Primrec.fst
    have bs : Primrec (fun x : MDom => x.2) := Primrec.snd
    have cap := rCap bm
    have q := Primrec.nat_div.comp bs cap
    have len := Primrec.nat_mod.comp bs cap
    have mkEnt (bv : Bool) : Primrec (fun x : MDom => restTransEntry (fm x.1) bit x.2 bv) := by
      have c := restChunk_primrec.comp ((Primrec.const bit).pair (q.pair (Primrec.const bv)))
      have nq := restNextQ_primrec.comp q (Primrec.const bv)
      have ifLen : Primrec (fun x : MDom =>
          if (restChunk bit (x.2 / restCap (fm x.1)) bv).1 then x.2 % restCap (fm x.1) else 0) :=
        (Primrec.cond (Primrec.fst.comp c) len (Primrec.const 0)).of_eq fun _ => by
          simp [Bool.cond_eq_ite]
      have nlen := Primrec.nat_add.comp ifLen (Primrec.list_length.comp (Primrec.snd.comp c))
      exact Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_min.comp nq (Primrec.const 8)) cap)
        (Primrec.nat_min.comp nlen (Primrec.nat_mul.comp (Primrec.const 4) bm))
    exact Primrec.list_map (Primrec.list_range.comp (rSt hfm))
      ((mkEnt false).pair (mkEnt true)).to₂
  have hKeepTbl : ∀ {β : Type} [Primcodable β] {fm fp : β → Nat}, Primrec fm → Primrec fp →
      Primrec (fun b => restKeepTbl (fm b) bit (fp b)) := fun {β _ fm fp} hfm hfp => by
    let MDom := β × Nat
    let _ : Primcodable MDom := inferInstance
    have bm : Primrec (fun x : MDom => fm x.1) := hfm.comp Primrec.fst
    have bp : Primrec (fun x : MDom => fp x.1) := hfp.comp Primrec.fst
    have bs : Primrec (fun x : MDom => x.2) := Primrec.snd
    have cap := rCap bm
    have q := Primrec.nat_div.comp bs cap
    have len := Primrec.nat_mod.comp bs cap
    have cF := restChunk_primrec.comp ((Primrec.const bit).pair (q.pair (Primrec.const false)))
    have cT := restChunk_primrec.comp ((Primrec.const bit).pair (q.pair (Primrec.const true)))
    have ltP := (Primrec.nat_lt.comp bp len).decide
    exact Primrec.list_map (Primrec.list_range.comp (rSt hfm))
      ((Primrec.and.comp (Primrec.fst.comp cF) ltP).pair
        (Primrec.and.comp (Primrec.fst.comp cT) ltP)).to₂
  have hSetTbl : ∀ {β : Type} [Primcodable β] {fm fp : β → Nat}, Primrec fm → Primrec fp →
      Primrec (fun b => restSetTbl (fm b) bit (fp b)) := fun {β _ fm fp} hfm hfp => by
    let MDom := β × Nat
    let _ : Primcodable MDom := inferInstance
    have bm : Primrec (fun x : MDom => fm x.1) := hfm.comp Primrec.fst
    have bp : Primrec (fun x : MDom => fp x.1) := hfp.comp Primrec.fst
    have bs : Primrec (fun x : MDom => x.2) := Primrec.snd
    have cap := rCap bm
    have q := Primrec.nat_div.comp bs cap
    have len := Primrec.nat_mod.comp bs cap
    have leP := (Primrec.nat_le.comp len bp).decide
    have subP := Primrec.nat_sub.comp bp len
    have mkB (bv : Bool) : Primrec (fun x : MDom =>
        let q := x.2 / restCap (fm x.1)
        let len := x.2 % restCap (fm x.1)
        let c := restChunk bit q bv
        c.1 && decide (len ≤ fp x.1) && (c.2[fp x.1 - len]?.getD false)) := by
      have c := restChunk_primrec.comp ((Primrec.const bit).pair (q.pair (Primrec.const bv)))
      have gb := Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.snd.comp c) subP) (Primrec.const false)
      exact Primrec.and.comp (Primrec.and.comp (Primrec.fst.comp c) leP) gb
    exact Primrec.list_map (Primrec.list_range.comp (rSt hfm))
      ((mkB false).pair (mkB true)).to₂
  -- `restrictStepDAG` primitive recursiveness:
  let RDom := α × (Nat × (List BGate × (List Nat × List Nat)))
  let _ : Primcodable RDom := inferInstance
  have stepPrim : Primrec (fun x : RDom =>
      restrictStepDAG (m x.1) (fW x.1) bit x.2.1 x.2.2) := by
    let BDom := RDom × (List BGate × Nat)
    let _ : Primcodable BDom := inferInstance
    have ba : Primrec (fun z : BDom => z.1.1) := Primrec.fst.comp Primrec.fst
    have bm : Primrec (fun z : BDom => m z.1.1) := hm.comp ba
    have bfW : Primrec (fun z : BDom => fW z.1.1) := hfW.comp ba
    have bt : Primrec (fun z : BDom => z.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
    have bsW : Primrec (fun z : BDom => z.1.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have bbitW : Primrec (fun z : BDom => z.1.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    have bgs : Primrec (fun z : BDom => z.2.1) := Primrec.fst.comp Primrec.snd
    have bp : Primrec (fun z : BDom => z.2.2) := Primrec.snd.comp Primrec.snd
    have rKeep := emitOneHotPred_prim bm bfW (hKeepTbl bm bp) bgs bsW bt
    have rSet := emitOneHotPred_prim bm bfW (hSetTbl bm bp) (Primrec.fst.comp rKeep) bsW bt
    have oldBit := Primrec.option_getD.comp (Primrec.list_getElem?.comp bbitW bp) bfW
    have rOld := uEmitAnd_primrec.comp
      (bm.pair ((Primrec.fst.comp rSet).pair ((Primrec.snd.comp rKeep).pair oldBit)))
    have rOr := uEmitOr_primrec.comp
      (bm.pair ((Primrec.fst.comp rOld).pair ((Primrec.snd.comp rOld).pair (Primrec.snd.comp rSet))))
    have stepB : Primrec₂ (fun (x : RDom) (acc : List BGate × Nat) =>
        restBitStep (m x.1) (fW x.1) x.2.1 bit x.2.2.2.1 x.2.2.2.2 acc.1 acc.2) := rOr.to₂
    have rGs : Primrec (fun x : RDom => x.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have rm : Primrec (fun x : RDom => m x.1) := hm.comp Primrec.fst
    have rfW : Primrec (fun x : RDom => fW x.1) := hfW.comp Primrec.fst
    have rt : Primrec (fun x : RDom => x.2.1) := Primrec.fst.comp Primrec.snd
    have rsW : Primrec (fun x : RDom => x.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have rBits := (uEmitMapRange_primrec stepB).comp
      (Primrec.id.pair (rGs.pair (Primrec.nat_mul.comp (Primrec.const 4) rm)))
    have rS := emitOneHotTrans_prim rm rfW (rSt rm) (hTransTbl rm)
      (Primrec.fst.comp rBits) rsW rt
    refine ((Primrec.fst.comp rS).pair
      ((Primrec.snd.comp rS).pair (Primrec.snd.comp rBits))).of_eq fun x => ?_
    dsimp only [restrictStepDAG, Function.comp_apply, id_eq]
    suffices ∀ k,
        emitMapRange (fun x_1 acc => restBitStep (m x_1.1) (fW x_1.1) x_1.2.1 bit
          x_1.2.2.2.1 x_1.2.2.2.2 acc.1 acc.2) x x.2.2.1 k =
        emitMapRange
          (fun (ctx : Nat × (Nat × (Nat × (Bool × (List Nat × List Nat)))))
              (acc : List BGate × Nat) =>
            restBitStep ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2.1 ctx.2.2.2.2.2 acc.1 acc.2)
          (m x.1, (fW x.1, (x.2.1, (bit, (x.2.2.2.1, x.2.2.2.2))))) x.2.2.1 k by
      rw [this (4 * m x.1)]
    intro k; induction k with | zero => rfl | succ k ih => simp [emitMapRange, ih]
  have repF (cnt : α → Nat) (hcnt : Primrec cnt) :
      Primrec (fun a => List.replicate (cnt a) (fW a)) := by
    let PDom := α × Nat
    let _ : Primcodable PDom := inferInstance
    have pa : Primrec (fun z : PDom => fW z.1) := hfW.comp Primrec.fst
    exact (Primrec.list_map (Primrec.list_range.comp hcnt) pa.to₂).of_eq fun a => by simp
  have sW0 := Primrec.list_cons.comp htW
    (repF _ (Primrec.nat_sub.comp (rSt hm) (Primrec.const 1)))
  have bitW0 := repF _ (Primrec.nat_mul.comp (Primrec.const 4) hm)
  have fin : Primrec (fun a =>
      restrictLoopDAG (m a) (fW a) bit
        (gs₀ a, (tW a :: List.replicate (restStates (m a) - 1) (fW a),
          List.replicate (4 * m a) (fW a))) (m a)) := by
    refine (Primrec.nat_rec' hm (hgs.pair (sW0.pair bitW0)) stepPrim.to₂).of_eq fun a => ?_
    suffices ∀ k,
        Nat.rec (motive := fun _ => List BGate × (List Nat × List Nat))
          (gs₀ a, (tW a :: List.replicate (restStates (m a) - 1) (fW a),
            List.replicate (4 * m a) (fW a)))
          (fun t st => restrictStepDAG (m a) (fW a) bit t st) k =
        restrictLoopDAG (m a) (fW a) bit
          (gs₀ a, (tW a :: List.replicate (restStates (m a) - 1) (fW a),
            List.replicate (4 * m a) (fW a))) k from this (m a)
    intro k; induction k with | zero => rfl | succ k ih => simp [restrictLoopDAG, ← ih]
  let LDom := α × (List BGate × Nat)
  let _ : Primcodable LDom := inferInstance
  have lenStep : Primrec₂ (fun (a : α) (acc : List BGate × Nat) =>
      emitOneHotPred (m a) (fW a) (restLenTbl (m a) acc.2) acc.1
        (restrictLoopDAG (m a) (fW a) bit
          (gs₀ a, (tW a :: List.replicate (restStates (m a) - 1) (fW a),
            List.replicate (4 * m a) (fW a))) (m a)).2.1
        (fW a)) := by
    have lm : Primrec (fun z : LDom => m z.1) := hm.comp Primrec.fst
    have lfW : Primrec (fun z : LDom => fW z.1) := hfW.comp Primrec.fst
    have lgs : Primrec (fun z : LDom => z.2.1) := Primrec.fst.comp Primrec.snd
    have lL : Primrec (fun z : LDom => z.2.2) := Primrec.snd.comp Primrec.snd
    have lsW : Primrec (fun z : LDom =>
        (restrictLoopDAG (m z.1) (fW z.1) bit
          (gs₀ z.1, (tW z.1 :: List.replicate (restStates (m z.1) - 1) (fW z.1),
            List.replicate (4 * m z.1) (fW z.1))) (m z.1)).2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (fin.comp Primrec.fst))
    have tblL : Primrec (fun z : LDom => restLenTbl (m z.1) z.2.2) := by
      let TDom := LDom × Nat
      let _ : Primcodable TDom := inferInstance
      have tm : Primrec (fun u : TDom => m u.1.1) := lm.comp Primrec.fst
      have tL : Primrec (fun u : TDom => u.1.2.2) := lL.comp Primrec.fst
      have eqL := Primrec.beq.comp (Primrec.nat_mod.comp Primrec.snd (rCap tm)) tL
      exact Primrec.list_map (Primrec.list_range.comp (rSt lm)) (eqL.pair eqL).to₂
    exact (emitOneHotPred_prim lm lfW tblL lgs lsW lfW).to₂
  have rLen := (uEmitMapRange_primrec lenStep).comp
    (Primrec.id.pair ((Primrec.fst.comp fin).pair hm))
  have outBits := Primrec.list_take.comp hm (Primrec.snd.comp (Primrec.snd.comp fin))
  refine ((Primrec.fst.comp rLen).pair ((Primrec.snd.comp rLen).pair outBits)).of_eq fun a => ?_
  dsimp only [restrictDAG, Function.comp_apply, id_eq]
  suffices ∀ k,
      emitMapRange (fun a_1 acc =>
        emitOneHotPred (m a_1) (fW a_1) (restLenTbl (m a_1) acc.2) acc.1
          (restrictLoopDAG (m a_1) (fW a_1) bit
            (gs₀ a_1, (tW a_1 :: List.replicate (restStates (m a_1) - 1) (fW a_1),
              List.replicate (4 * m a_1) (fW a_1))) (m a_1)).2.1
          (fW a_1))
        a (restrictLoopDAG (m a) (fW a) bit
            (gs₀ a, (tW a :: List.replicate (restStates (m a) - 1) (fW a),
              List.replicate (4 * m a) (fW a))) (m a)).1 k =
      emitMapRange (fun (ctx : Nat × (Nat × List Nat)) (acc : List BGate × Nat) =>
        emitOneHotPred ctx.1 ctx.2.1 (restLenTbl ctx.1 acc.2) acc.1 ctx.2.2 ctx.2.1)
        (m a, (fW a, (restrictLoopDAG (m a) (fW a) bit
            (gs₀ a, (tW a :: List.replicate (restStates (m a) - 1) (fW a),
              List.replicate (4 * m a) (fW a))) (m a)).2.1))
        (restrictLoopDAG (m a) (fW a) bit
            (gs₀ a, (tW a :: List.replicate (restStates (m a) - 1) (fW a),
              List.replicate (4 * m a) (fW a))) (m a)).1 k by
    rw [this (m a)]
  intro k; induction k with | zero => rfl | succ k ih => simp [emitMapRange, ih]

private theorem uRest_step_bound {m p b s : Nat}
    (hb : b ≤ p + 4 * m * (22 * restStates m + 5))
    (hs : s ≤ b + restStates m * (11 * restStates m)) :
    s ≤ p + 17500 * (m + 1) ^ 2 := by
  have hrs : restStates m ≤ 36 * (m + 1) := by dsimp only [restStates, restCap]; omega
  have h1 : 4 * m * (22 * restStates m + 5) ≤ 3200 * (m + 1) ^ 2 := by
    have ha := Nat.mul_le_mul (by omega : 4 * m ≤ 4 * (m + 1)) (by omega : 22 * restStates m + 5 ≤ 800 * (m + 1))
    rwa [Nat.mul_mul_mul_comm, ← Nat.pow_two] at ha
  have h2 : restStates m * (11 * restStates m) ≤ 14300 * (m + 1) ^ 2 := by
    have hc := Nat.mul_le_mul hrs (by omega : 11 * restStates m ≤ 396 * (m + 1))
    rw [Nat.mul_mul_mul_comm, ← Nat.pow_two] at hc; omega
  omega

private theorem uRest_tot_bound {m g f r : Nat}
    (hf : f ≤ g + m * (17500 * (m + 1) ^ 2))
    (hr : r ≤ f + m * (11 * restStates m)) :
    r ≤ g + 18000 * (m + 1) ^ 3 := by
  have hrs : restStates m ≤ 36 * (m + 1) := by dsimp only [restStates, restCap]; omega
  have h1 : m * (11 * restStates m) ≤ 400 * (m + 1) ^ 2 := by
    have ha := Nat.mul_le_mul (Nat.le_succ m) (by omega : 11 * restStates m ≤ 400 * (m + 1))
    rwa [Nat.mul_left_comm (m + 1), ← Nat.pow_two] at ha
  have h2 : m * (17500 * (m + 1) ^ 2) ≤ 17500 * (m + 1) ^ 3 := by
    have hb := Nat.mul_le_mul_right (17500 * (m + 1) ^ 2) (Nat.le_succ m)
    rwa [Nat.mul_left_comm (m + 1), ← Nat.pow_succ'] at hb
  have hpow : (m + 1) ^ 2 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_succ 2)
  omega

/-- Correctness and polynomial gate bound for `restrictDAG`: computes the exact output length and bits of `restrictWord xs bit` for all `xs` of length `m`. -/
theorem restrictDAG_spec {m fWire tWire : Nat} (bit : Bool) {gs₀ : List BGate}
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length) (ht : tWire < m + gs₀.length) :
    let res := restrictDAG m fWire tWire bit gs₀
    ExtendsDAG m gs₀ res.1 ∧
      res.2.1.length = m ∧ res.2.2.length = m ∧
      (∀ u ∈ res.2.1, u < m + res.1.length) ∧
      (∀ u ∈ res.2.2, u < m + res.1.length) ∧
      res.1.length ≤ gs₀.length + 18000 * (m + 1) ^ 3 ∧
      ∀ w : Word, w.length = m →
        wireVal (evalDAG w gs₀) fWire = false →
        wireVal (evalDAG w gs₀) tWire = true →
        (restrictWord w bit).length < m →
        (∀ L < m, wireVal (evalDAG w res.1) (wireAt res.2.1 fWire L) =
          decide (L = (restrictWord w bit).length)) ∧
        ((res.2.2.take (restrictWord w bit).length).map
          (fun u => wireVal (evalDAG w res.1) u) = restrictWord w bit) := by
  set sW0 := tWire :: List.replicate (restStates m - 1) fWire
  set bitW0 := List.replicate (4 * m) fWire
  set stepGateBnd := 17500 * (m + 1) ^ 2
  have hsW0_mem : ∀ u ∈ sW0, u < m + gs₀.length := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hrep
    · exact ht
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrep
      exact hf
  have hbitW0_mem : ∀ u ∈ bitW0, u < m + gs₀.length := by
    intro u hu
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hu
    exact hf
  have hloop : ∀ k ≤ m,
      let st := restrictLoopDAG m fWire bit (gs₀, (sW0, bitW0)) k
      ExtendsDAG m gs₀ st.1 ∧
        st.2.1.length = restStates m ∧ st.2.2.length = 4 * m ∧
        (∀ u ∈ st.2.1, u < m + st.1.length) ∧
        (∀ u ∈ st.2.2, u < m + st.1.length) ∧
        st.1.length ≤ gs₀.length + k * stepGateBnd ∧
        ∀ w : Word, w.length = m →
          wireVal (evalDAG w gs₀) fWire = false →
          wireVal (evalDAG w gs₀) tWire = true →
          let rs := (w.take k).foldl (restStep bit) (0, [])
          rs.1 ≤ 8 ∧ rs.2.length ≤ 4 * k ∧
            (∀ i < restStates m, wireVal (evalDAG w st.1) (wireAt st.2.1 fWire i) =
              decide (i = packRest m rs.1 rs.2.length)) ∧
            (∀ p < 4 * m, wireVal (evalDAG w st.1) (wireAt st.2.2 fWire p) =
              (rs.2[p]?.getD false)) := by
    intro k hk
    induction k with
    | zero =>
        dsimp only [restrictLoopDAG]
        have hpos : 0 < restStates m := by dsimp only [restStates, restCap]; omega
        refine ⟨uExt_refl hwf₀, by simp only [sW0, List.length_cons, List.length_replicate]; omega,
          by simp only [bitW0, List.length_replicate], hsW0_mem, hbitW0_mem,
          Nat.le_add_right _ _, fun w _ hf_v ht_v => ⟨Nat.zero_le 8, Nat.zero_le _, fun i hi => ?_, fun p hp => ?_⟩⟩
        · rcases i with _ | i
          · simp only [sW0, wireAt, List.getElem?_cons_zero, Option.getD_some, ht_v, packRest, List.take_zero,
              List.foldl_nil, List.length_nil, Nat.zero_min, Nat.zero_mul, Nat.add_zero]; rfl
          · have hi' : i < restStates m - 1 := by omega
            simp only [sW0, wireAt, List.getElem?_cons_succ, List.getElem?_replicate, hi', ↓reduceIte, Option.getD_some,
              hf_v, packRest, List.take_zero, List.foldl_nil, List.length_nil, Nat.zero_min, Nat.zero_mul, Nat.add_zero]; rfl
        · simp only [bitW0, wireAt, List.getElem?_replicate, hp, ↓reduceIte, Option.getD_some, hf_v,
            List.take_zero, List.foldl_nil]; rfl
    | succ t ih =>
        obtain ⟨hext0, hs_len, hb_len, hs_mem, hb_mem, hcnt0, hinv0⟩ := ih (Nat.le_of_lt hk)
        set prev := restrictLoopDAG m fWire bit (gs₀, (sW0, bitW0)) t
        have hf_p : fWire < m + prev.1.length :=
          Nat.lt_of_lt_of_le hf (Nat.add_le_add_left hext0.len_le m)
        have ht_wire : t < m + prev.1.length := by omega
        -- Emit the `4 * m` updated bit wires:
        have hbits_spec := uEmitMapRange_spec (C := 22 * restStates m + 5) (k := 4 * m)
          (step := fun (ctx : Nat × (Nat × (Nat × (Bool × (List Nat × List Nat)))))
              (acc : List BGate × Nat) =>
            restBitStep ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2.1 ctx.2.2.2.2.2 acc.1 acc.2)
          (ctx := (m, (fWire, (t, (bit, (prev.2.1, prev.2.2))))))
          (valFn := fun w p =>
            let tk := restKeepTbl m bit p
            let ts := restSetTbl m bit p
            let bVal := wireVal (evalDAG w prev.1) t
            let keepV := wireVal (evalDAG w prev.1) fWire ||
              (List.range (restStates m)).any fun s =>
                let pr := tk[s]?.getD (false, false)
                if bVal then
                  if pr.2 then wireVal (evalDAG w prev.1) (wireAt prev.2.1 fWire s)
                  else wireVal (evalDAG w prev.1) fWire
                else
                  if pr.1 then wireVal (evalDAG w prev.1) (wireAt prev.2.1 fWire s)
                  else wireVal (evalDAG w prev.1) fWire
            let setV := wireVal (evalDAG w prev.1) fWire ||
              (List.range (restStates m)).any fun s =>
                let pr := ts[s]?.getD (false, false)
                if bVal then
                  if pr.2 then wireVal (evalDAG w prev.1) (wireAt prev.2.1 fWire s)
                  else wireVal (evalDAG w prev.1) fWire
                else
                  if pr.1 then wireVal (evalDAG w prev.1) (wireAt prev.2.1 fWire s)
                  else wireVal (evalDAG w prev.1) fWire
            (keepV && wireVal (evalDAG w prev.1) (wireAt prev.2.2 fWire p)) || setV)
          hext0.wf
          fun gs p hext_b _ => by
            have hf_g := uLt_ext hext_b hf_p
            have ht_g := uLt_ext hext_b ht_wire
            have hs_g := uMem_ext hext_b hs_mem
            obtain ⟨ek, lk, ck, vk⟩ := emitOneHotPred_raw_spec hext_b.wf hf_g ht_g hs_g
              (tbl := restKeepTbl m bit p)
            set rKeep := emitOneHotPred m fWire (restKeepTbl m bit p) gs prev.2.1 t
            obtain ⟨es, ls, cs, vs⟩ := emitOneHotPred_raw_spec ek.wf
              (uLt_ext ek hf_g) (uLt_ext ek ht_g) (uMem_ext ek hs_g) (tbl := restSetTbl m bit p)
            set rSet := emitOneHotPred m fWire (restSetTbl m bit p) rKeep.1 prev.2.1 t
            have hob0 : wireAt prev.2.2 fWire p < m + prev.1.length := uWireAt_lt hf_p hb_mem p
            have e_bks := uExt_trans hext_b (uExt_trans ek es)
            obtain ⟨ea, la, ca, va⟩ := uEmitAnd_spec es.wf (uLt_ext es lk) (uLt_ext e_bks hob0)
            obtain ⟨eo, lo, co, vo⟩ := uEmitOr_spec ea.wf la (uLt_ext ea ls)
            have hk_tbl : (restKeepTbl m bit p).length = restStates m := by simp only [restKeepTbl, List.length_map, List.length_range]
            have hs_tbl : (restSetTbl m bit p).length = restStates m := by simp only [restSetTbl, List.length_map, List.length_range]
            refine ⟨uExt_trans ek (uExt_trans es (uExt_trans ea eo)), lo, ?_, fun w hw => ?_⟩
            · dsimp only [restBitStep]; rw [co, ca]; rw [hk_tbl] at ck; rw [hs_tbl] at cs; omega
            · dsimp only [restBitStep]
              have e_bk := uExt_trans hext_b ek
              rw [vo w hw, va w hw, ea.preserves w hw _ ls, es.preserves w hw _ lk,
                e_bks.preserves w hw _ hob0, vk w hw, vs w hw,
                hext_b.preserves w hw fWire hf_p, hext_b.preserves w hw t ht_wire,
                e_bk.preserves w hw fWire hf_p, e_bk.preserves w hw t ht_wire]
              simp only [hk_tbl, hs_tbl]
              exact congrArg₂ Bool.or
                (congrArg (· && wireVal (evalDAG w prev.1) (wireAt prev.2.2 fWire p))
                  (congrArg (wireVal (evalDAG w prev.1) fWire || ·)
                    (uAny_range_congr fun s _ => by rw [hext_b.preserves w hw _ (uWireAt_lt hf_p hs_mem s)])))
                (congrArg (wireVal (evalDAG w prev.1) fWire || ·)
                  (uAny_range_congr fun s _ => by rw [e_bk.preserves w hw _ (uWireAt_lt hf_p hs_mem s)]))
        obtain ⟨eb_all, hb_len', hb_mem', hb_cnt, hb_ev⟩ := hbits_spec
        set rBits := emitMapRange
          (fun (ctx : Nat × (Nat × (Nat × (Bool × (List Nat × List Nat)))))
              (acc : List BGate × Nat) =>
            restBitStep ctx.1 ctx.2.1 ctx.2.2.1 ctx.2.2.2.1 ctx.2.2.2.2.1 ctx.2.2.2.2.2 acc.1 acc.2)
          (m, (fWire, (t, (bit, (prev.2.1, prev.2.2))))) prev.1 (4 * m)
        have hf_rb := uLt_ext eb_all hf_p
        obtain ⟨es_all, hs_len', hs_mem', hs_cnt, hs_ev⟩ :=
          emitOneHotTrans_spec eb_all.wf hf_rb (uLt_ext eb_all ht_wire) (uMem_ext eb_all hs_mem)
            (K' := restStates m) (transTbl := restTransTbl m bit)
        set rS := emitOneHotTrans m fWire (restStates m) (restTransTbl m bit) rBits.1 prev.2.1 t
        have htot := uExt_trans hext0 (uExt_trans eb_all es_all)
        have hb_mem_final := uMem_ext es_all hb_mem'
        have htr_len : (restTransTbl m bit).length = restStates m := by simp only [restTransTbl, List.length_map, List.length_range]
        have hstep_le : rS.1.length ≤ prev.1.length + stepGateBnd :=
          uRest_step_bound hb_cnt (htr_len ▸ hs_cnt)
        refine ⟨htot, hs_len', hb_len', hs_mem', hb_mem_final, ?_, fun w hw hf_v ht_v => ?_⟩
        · change rS.1.length ≤ gs₀.length + (t + 1) * stepGateBnd
          rw [Nat.succ_mul, ← Nat.add_assoc]
          exact Nat.le_trans hstep_le (Nat.add_le_add_right hcnt0 stepGateBnd)
        · obtain ⟨hq_le, hlen_le, hoh_prev, hbits_prev⟩ := hinv0 w hw hf_v ht_v
          have ht_wl : t < w.length := hw ▸ hk
          set rs := (w.take t).foldl (restStep bit) (0, [])
          set bCur := w[t]'ht_wl
          have htake_succ : w.take (t + 1) = w.take t ++ [bCur] := List.take_succ_eq_append_getElem ht_wl
          have hbw_prev : wireVal (evalDAG w prev.1) t = bCur := by
            rw [evalDAG_prefix w prev.1 ht_wl]; simp only [wireVal, List.getElem?_eq_getElem ht_wl, Option.getD_some, bCur]
          have hbw_rb : wireVal (evalDAG w rBits.1) t = bCur :=
            (eb_all.preserves w hw t ht_wire).trans hbw_prev
          have hf_prev : wireVal (evalDAG w prev.1) fWire = false :=
            (hext0.preserves w hw fWire hf).trans hf_v
          have hf_rb_v : wireVal (evalDAG w rBits.1) fWire = false :=
            (eb_all.preserves w hw fWire hf_p).trans hf_prev
          have hrs_next : (w.take (t + 1)).foldl (restStep bit) (0, []) =
              restStep bit (rs.1, rs.2) bCur := by
            rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hq_next : (restStep bit (rs.1, rs.2) bCur).1 ≤ 8 := by
            rw [restStep_decomp]; exact restNextQ_le rs.1 bCur
          have hlen_next : (restStep bit (rs.1, rs.2) bCur).2.length ≤ 4 * (t + 1) := by
            rw [restStep_decomp, List.length_append]
            have hc_le := restChunk_len_le bit rs.1 bCur
            cases (restChunk bit rs.1 bCur).1 <;>
              (simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]; omega)
          set sCur := packRest m rs.1 rs.2.length
          have hsCur_lt : sCur < restStates m := packRest_lt m rs.1 rs.2.length
          obtain ⟨hdiv_s, hmod_s⟩ := packRest_div_mod hq_le
            (Nat.le_trans hlen_le (Nat.mul_le_mul_left 4 (Nat.le_of_lt hk)))
          have hoh_rb : ∀ i < (restTransTbl m bit).length,
              wireVal (evalDAG w rBits.1) (wireAt prev.2.1 fWire i) = decide (i = sCur) := by
            rw [htr_len]; intro i hi
            exact (eb_all.preserves w hw _ (uWireAt_lt hf_p hs_mem i)).trans (hoh_prev i hi)
          set trTbl := restTransTbl m bit
          have hnext_entry : (if wireVal (evalDAG w rBits.1) t then
              (trTbl[sCur]?.getD (0, 0)).2
            else (trTbl[sCur]?.getD (0, 0)).1) =
              packRest m (restStep bit (rs.1, rs.2) bCur).1
                (restStep bit (rs.1, rs.2) bCur).2.length := by
            have hget_tr : trTbl[sCur]? =
                some (restTransEntry m bit sCur false, restTransEntry m bit sCur true) := by
              simp only [trTbl, restTransTbl, List.getElem?_map, List.getElem?_range hsCur_lt, Option.map_some]
            rw [hbw_rb, hget_tr, restStep_decomp, List.length_append]
            cases bCur <;>
              (simp only [↓reduceIte, Bool.false_eq_true, Option.getD_some, restTransEntry, sCur, hdiv_s, hmod_s]
               cases (restChunk bit rs.1 _).1 <;> rfl)
          refine ⟨hrs_next ▸ hq_next, hrs_next ▸ hlen_next, fun i hi => ?_, fun p hp => ?_⟩
          · change wireVal (evalDAG w rS.1) (wireAt rS.2 fWire i) = _
            rw [hrs_next, ← hnext_entry]
            exact hs_ev w sCur hw hf_rb_v (htr_len ▸ hsCur_lt) hoh_rb i hi
          · change wireVal (evalDAG w rS.1) (wireAt rBits.2 fWire p) = _
            have hwp_lt : wireAt rBits.2 fWire p < m + rBits.1.length :=
              uWireAt_lt hf_rb hb_mem' p
            rw [es_all.preserves w hw _ hwp_lt, hb_ev w hw p hp fWire]
            dsimp only
            rw [hf_prev, Bool.false_or, Bool.false_or, hbw_prev, hbits_prev p hp, hrs_next,
              restStep_decomp]
            set tkp := restKeepTbl m bit p
            set tsp := restSetTbl m bit p
            rw [uCollapse_onehot_tbl (tbl := tkp) hsCur_lt hoh_prev,
              uCollapse_onehot_tbl (tbl := tsp) hsCur_lt hoh_prev]
            have hgk : tkp[sCur]? =
                some ((restChunk bit rs.1 false).1 && decide (p < rs.2.length),
                      (restChunk bit rs.1 true).1 && decide (p < rs.2.length)) := by
              simp only [tkp, restKeepTbl, List.getElem?_map, List.getElem?_range hsCur_lt,
                Option.map_some, sCur, hdiv_s, hmod_s]
            have hgs_p : tsp[sCur]? =
                some ((restChunk bit rs.1 false).1 && decide (rs.2.length ≤ p) &&
                        ((restChunk bit rs.1 false).2[p - rs.2.length]?.getD false),
                      (restChunk bit rs.1 true).1 && decide (rs.2.length ≤ p) &&
                        ((restChunk bit rs.1 true).2[p - rs.2.length]?.getD false)) := by
              simp only [tsp, restSetTbl, List.getElem?_map, List.getElem?_range hsCur_lt,
                Option.map_some, sCur, hdiv_s, hmod_s]
            rw [hgk, hgs_p]
            dsimp only [Option.getD_some]
            have hb_split :
                (if bCur = true then (restChunk bit rs.1 true).1 && decide (p < rs.2.length)
                 else (restChunk bit rs.1 false).1 && decide (p < rs.2.length)) =
                ((restChunk bit rs.1 bCur).1 && decide (p < rs.2.length)) := by
              cases bCur <;> rfl
            have hs_split :
                (if bCur = true then
                   (restChunk bit rs.1 true).1 && decide (rs.2.length ≤ p) &&
                     ((restChunk bit rs.1 true).2[p - rs.2.length]?.getD false)
                 else
                   (restChunk bit rs.1 false).1 && decide (rs.2.length ≤ p) &&
                     ((restChunk bit rs.1 false).2[p - rs.2.length]?.getD false)) =
                ((restChunk bit rs.1 bCur).1 && decide (rs.2.length ≤ p) &&
                  ((restChunk bit rs.1 bCur).2[p - rs.2.length]?.getD false)) := by
              cases bCur <;> rfl
            rw [hb_split, hs_split]
            set ch := restChunk bit rs.1 bCur
            cases hc1 : ch.1
            · have hnil : ch.2 = [] := restChunk_false_nil bit rs.1 bCur hc1
              simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hnil,
                List.nil_append, List.getElem?_nil, Option.getD_none]
            · simp only [Bool.true_and, ↓reduceIte]
              by_cases hplt : p < rs.2.length
              · have hnle : ¬(rs.2.length ≤ p) := Nat.not_le_of_gt hplt
                simp only [hplt, hnle, decide_true, decide_false, Bool.true_and, Bool.false_and,
                  Bool.or_false, List.getElem?_append_left hplt]
              · have hle : rs.2.length ≤ p := Nat.le_of_not_lt hplt
                simp only [hplt, hle, decide_false, decide_true, Bool.false_and, Bool.true_and,
                  Bool.false_or, List.getElem?_append_right hle]
  obtain ⟨hext_f, hs_len_f, hb_len_f, hs_mem_f, hb_mem_f, hcnt_f, hinv_f⟩ :=
    hloop m (Nat.le_refl m)
  set fin := restrictLoopDAG m fWire bit (gs₀, (sW0, bitW0)) m
  have hf_fin := uLt_ext hext_f hf
  have hlen_spec := uEmitMapRange_spec (C := 11 * restStates m) (k := m)
    (step := fun (ctx : Nat × (Nat × List Nat)) (acc : List BGate × Nat) =>
      emitOneHotPred ctx.1 ctx.2.1 (restLenTbl ctx.1 acc.2) acc.1 ctx.2.2 ctx.2.1)
    (ctx := (m, (fWire, fin.2.1)))
    (valFn := fun w L =>
      wireVal (evalDAG w fin.1) fWire ||
        (List.range (restStates m)).any fun s =>
          let eqL := s % restCap m == L
          if wireVal (evalDAG w fin.1) fWire then
            if eqL then wireVal (evalDAG w fin.1) (wireAt fin.2.1 fWire s)
            else wireVal (evalDAG w fin.1) fWire
          else
            if eqL then wireVal (evalDAG w fin.1) (wireAt fin.2.1 fWire s)
            else wireVal (evalDAG w fin.1) fWire)
    hext_f.wf
    fun gs L hext_l _ => by
      obtain ⟨el, ll, cl, vl⟩ := emitOneHotPred_raw_spec hext_l.wf
        (uLt_ext hext_l hf_fin) (uLt_ext hext_l hf_fin) (uMem_ext hext_l hs_mem_f) (tbl := restLenTbl m L)
      have htbl_len : (restLenTbl m L).length = restStates m := by simp only [restLenTbl, List.length_map, List.length_range]
      refine ⟨el, ll, htbl_len ▸ cl, fun w hw => ?_⟩
      dsimp only
      rw [vl w hw, hext_l.preserves w hw fWire hf_fin, htbl_len]
      exact congrArg _ (uAny_range_congr fun s hs => by
        simp only [restLenTbl, List.getElem?_map, List.getElem?_range hs, Option.map_some,
          Option.getD_some, hext_l.preserves w hw _ (uWireAt_lt hf_fin hs_mem_f s)])
  obtain ⟨el_all, hl_len, hl_mem, hl_cnt, hl_ev⟩ := hlen_spec
  set rLen := emitMapRange
    (fun (ctx : Nat × (Nat × List Nat)) (acc : List BGate × Nat) =>
      emitOneHotPred ctx.1 ctx.2.1 (restLenTbl ctx.1 acc.2) acc.1 ctx.2.2 ctx.2.1)
    (m, (fWire, fin.2.1)) fin.1 m
  have hout_len : (fin.2.2.take m).length = m := List.length_take_of_le (by omega)
  have hout_mem : ∀ u ∈ fin.2.2.take m, u < m + rLen.1.length := fun u hu =>
    uLt_ext el_all (hb_mem_f u (List.mem_of_mem_take hu))
  have htot_cnt : rLen.1.length ≤ gs₀.length + 18000 * (m + 1) ^ 3 :=
    uRest_tot_bound hcnt_f hl_cnt
  refine ⟨uExt_trans hext_f el_all, hl_len, hout_len, hl_mem, hout_mem, htot_cnt,
    fun w hw hf_v ht_v hrest_lt => ?_⟩
  obtain ⟨hq_m, hlen_m, hoh_m, hbits_m⟩ := hinv_f w hw hf_v ht_v
  have htake_all : w.take m = w := List.take_of_length_le (by omega)
  simp only [htake_all] at hq_m hlen_m hoh_m hbits_m
  have hrest_eq : (w.foldl (restStep bit) (0, [])).2 = restrictWord w bit := rfl
  set qFin := (w.foldl (restStep bit) (0, [])).1
  set sFin := packRest m qFin (restrictWord w bit).length
  have hsFin_lt : sFin < restStates m := packRest_lt m qFin (restrictWord w bit).length
  obtain ⟨_, hmod_fin⟩ := packRest_div_mod hq_m (by omega : (restrictWord w bit).length ≤ 4 * m)
  have hf_fin_v : wireVal (evalDAG w fin.1) fWire = false :=
    (hext_f.preserves w hw fWire hf).trans hf_v
  constructor
  · intro L hL
    change wireVal (evalDAG w rLen.1) (wireAt rLen.2 fWire L) = _
    rw [hl_ev w hw L hL fWire]
    dsimp only
    rw [hf_fin_v, Bool.false_or]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_range, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨s, hs, htr⟩
      by_cases heqL : (s % restCap m == L) = true
      · simp only [heqL, ↓reduceIte, hoh_m s hs, hrest_eq, decide_eq_true_eq] at htr
        subst htr
        rw [beq_iff_eq] at heqL
        rw [← heqL, hmod_fin]; exact decide_eq_true rfl
      · simp only [heqL, Bool.false_eq_true, ↓reduceIte] at htr
    · intro hL_eq
      rw [decide_eq_true_eq] at hL_eq
      refine ⟨sFin, hsFin_lt, ?_⟩
      subst hL_eq
      simp only [hmod_fin, beq_self_eq_true, ↓reduceIte, hoh_m sFin hsFin_lt, hrest_eq, sFin, qFin, decide_true]
  · change ((fin.2.2.take m).take (restrictWord w bit).length).map
      (fun u => wireVal (evalDAG w rLen.1) u) = restrictWord w bit
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hrest_lt)]
    refine List.ext_getElem (by simp only [List.length_map, List.length_take, hb_len_f]; omega) fun j hj1 hj2 => ?_
    simp only [List.getElem_map, List.getElem_take]
    have hj4 : j < 4 * m := by omega
    have hj_fb : j < fin.2.2.length := hb_len_f ▸ hj4
    have hu_lt : fin.2.2[j]'hj_fb < m + fin.1.length := hb_mem_f _ (List.getElem_mem hj_fb)
    have hw_at : wireAt fin.2.2 fWire j = fin.2.2[j]'hj_fb := by
      simp only [wireAt, List.getElem?_eq_getElem hj_fb, Option.getD_some]
    rw [el_all.preserves w hw _ hu_lt, ← hw_at, hbits_m j hj4, hrest_eq,
      List.getElem?_eq_getElem hj2]
    rfl

attribute [irreducible] restrictDAG

/-! ### `evalZeroDAG`: Polynomial-Size `evalFormulaNat _ 0` Sub-Circuit -/

/-- Capacity `m + 1` for unary variable-count and index registers in the formula-tokenizer DAG. -/
def tokCap (m : Nat) : Nat := m + 1
/-- Total number of packed `(phase, varCount, curVar)` states in the formula-tokenizer automaton for width `m`. -/
def tokStates (m : Nat) : Nat := 7 * (tokCap m * tokCap m)

/-- Packs tokenizer phase `ph ∈ [0, 6]`, declared variable count `n ≤ m`, and current variable index `cur ≤ m` into a state index below `tokStates m`. -/
def packTok (m ph n cur : Nat) : Nat :=
  (min ph 6 * tokCap m + min n m) * tokCap m + min cur m

private theorem packTok_lt (m ph n cur : Nat) : packTok m ph n cur < tokStates m := by
  have hp : min ph 6 ≤ 6 := Nat.min_le_right _ _
  have hn : min n m < tokCap m := by have := Nat.min_le_right n m; dsimp only [tokCap]; omega
  have hc : min cur m < tokCap m := by have := Nat.min_le_right cur m; dsimp only [tokCap]; omega
  have h1 : min ph 6 * tokCap m + min n m + 1 ≤ 7 * tokCap m := by
    have := Nat.mul_le_mul_right (tokCap m) hp; omega
  have h2 : (min ph 6 * tokCap m + min n m + 1) * tokCap m ≤ (7 * tokCap m) * tokCap m :=
    Nat.mul_le_mul_right (tokCap m) h1
  dsimp only [packTok, tokStates]
  rw [Nat.succ_mul, Nat.mul_assoc] at h2
  omega

private theorem packTok_unpack {m ph n cur : Nat}
    (hp : ph ≤ 6) (hn : n ≤ m) (hc : cur ≤ m) :
    (packTok m ph n cur) % tokCap m = cur ∧
      ((packTok m ph n cur) / tokCap m) % tokCap m = n ∧
      ((packTok m ph n cur) / tokCap m) / tokCap m = ph := by
  have hpos : 0 < tokCap m := by dsimp only [tokCap]; omega
  have hn_lt : n < tokCap m := by dsimp only [tokCap]; omega
  have hc_lt : cur < tokCap m := by dsimp only [tokCap]; omega
  dsimp only [packTok]
  rw [Nat.min_eq_left hp, Nat.min_eq_left hn, Nat.min_eq_left hc]
  have hd1 : ((ph * tokCap m + n) * tokCap m + cur) / tokCap m = ph * tokCap m + n := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc_lt, Nat.zero_add]
  have hm1 : ((ph * tokCap m + n) * tokCap m + cur) % tokCap m = cur := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc_lt]
  refine ⟨hm1, ?_, ?_⟩
  · rw [hd1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hn_lt]
  · rw [hd1, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hn_lt, Nat.zero_add]

/-- Control-state transition `(ph, n, cur) ↦ (ph', n', cur')` of the formula-encoding lexer on input bit `b`. -/
def tokPureNext (ph n cur : Nat) (b : Bool) : Nat × (Nat × Nat) :=
  match ph with
  | 0 => if b then (0, (n + 1, 0)) else (1, (n, 0))
  | 1 => if b then (3, (n, 0)) else (2, (n, 0))
  | 2 => (1, (n, 0))
  | 3 => if b then (4, (n, 0)) else (1, (n, 0))
  | 4 => if b then (5, (n, 0)) else (6, (0, 0))
  | 5 => if b then (5, (n, cur + 1)) else if cur < n then (1, (n, 0)) else (6, (0, 0))
  | _ => (6, (0, 0))

/-- Stack action code (`0`=nop, `1`=push `false`, `2`=push `true`, `3`=negate, `4`=conjoin) emitted by the formula lexer on input bit `b`. -/
def tokAct (ph n cur : Nat) (b : Bool) : Nat :=
  match ph with
  | 2 => if b then 2 else 1
  | 3 => if b then 0 else 3
  | 5 => if !b && decide (cur < n) then 1 else 0
  | _ => 0

/-- Applies a single reverse-Polish evaluation action code to the `(valid, stack)` state when evaluating a formula under the all-`false` assignment. -/
def applyAct (st : Bool × List Bool) (act : Nat) : Bool × List Bool :=
  if !st.1 then (false, [])
  else match act with
  | 0 => st
  | 1 => (true, false :: st.2)
  | 2 =>
      match st.2 with
      | b :: tl => (true, (!b) :: tl)
      | [] => (false, [])
  | _ =>
      match st.2 with
      | b₁ :: b₂ :: tl => (true, (b₁ && b₂) :: tl)
      | _ => (false, [])

/-- Forward fold step recording the reversed stream of lexer action codes alongside the tokenizer state. -/
def tokActFoldStep (st : (Nat × (Nat × Nat)) × List Nat) (b : Bool) :
    (Nat × (Nat × Nat)) × List Nat :=
  (tokPureNext st.1.1 st.1.2.1 st.1.2.2 b, tokAct st.1.1 st.1.2.1 st.1.2.2 b :: st.2)

private theorem applyAct_wf {st : Bool × List Bool} (h : st.1 = false → st.2 = []) (act : Nat) :
    (applyAct st act).1 = false → (applyAct st act).2 = [] := by
  rcases st with ⟨false | true, stk⟩
  · simp [applyAct]
  · match act with
    | 0 => intro hf; cases hf
    | 1 => intro hf; cases hf
    | 2 => rcases stk with _ | ⟨b, tl⟩ <;> simp [applyAct]
    | _ + 3 => rcases stk with _ | ⟨b₁, _ | ⟨b₂, tl⟩⟩ <;> simp [applyAct]

private theorem applyAct_zero {st : Bool × List Bool} (h : st.1 = false → st.2 = []) :
    applyAct st 0 = st := by
  rcases st with ⟨false | true, stk⟩
  · dsimp only at h
    simp [applyAct, h rfl]
  · rfl

private theorem applyAct_len_le (st : Bool × List Bool) (act : Nat) :
    (applyAct st act).2.length ≤ st.2.length + 1 := by
  rcases st with ⟨false | true, stk⟩
  · simp [applyAct]
  · match act with
    | 0 => simp [applyAct]
    | 1 => simp [applyAct]
    | 2 => rcases stk with _ | ⟨b, tl⟩ <;> simp [applyAct]
    | _ + 3 => rcases stk with _ | ⟨b₁, _ | ⟨b₂, tl⟩⟩ <;> simp [applyAct]

private theorem foldl_applyAct_inv (acts : List Nat) :
    ((acts.foldl applyAct (true, [])).1 = false → (acts.foldl applyAct (true, [])).2 = []) ∧
      (acts.foldl applyAct (true, [])).2.length ≤ acts.length := by
  refine List.reverseRecOn acts ⟨(fun h => by cases h), by simp⟩ fun ys a ih => ?_
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
    List.length_singleton]
  exact ⟨applyAct_wf ih.1 a, Nat.le_trans (applyAct_len_le _ a) (Nat.add_le_add_right ih.2 1)⟩

private theorem tokActFold_corresponds (xs : Word) :
    let ts := xs.foldl tokStep (0, (0, (0, [])))
    let as := xs.foldl tokActFoldStep ((0, (0, 0)), [])
    as.1 = (ts.1, (ts.2.1, ts.2.2.1)) ∧
      as.1.1 ≤ 6 ∧ as.1.2.1 ≤ xs.length ∧ as.1.2.2 ≤ xs.length ∧
      as.2.length = xs.length ∧
      (∀ a ∈ as.2, a ≤ 3) ∧
      (ts.1 = 0 → ts.2.2.2 = []) ∧
      (ts.1 ≠ 6 → ∀ r : Bool × List Bool, (r.1 = false → r.2 = []) →
        ts.2.2.2.foldl (rpnStep 0) r = as.2.foldl applyAct r) := by
  refine List.reverseRecOn xs
    ⟨rfl, Nat.zero_le 6, Nat.zero_le 0, Nat.zero_le 0, rfl, (fun _ h => by cases h), fun _ => rfl, fun _ _ _ => rfl⟩
    fun ys b ih => ?_
  obtain ⟨heq, hph, hn, hcur, hlen, hact, hph0, hrpn⟩ := ih
  set ts0 := ys.foldl tokStep (0, (0, (0, [])))
  set as0 := ys.foldl tokActFoldStep ((0, (0, 0)), [])
  dsimp only
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
    List.length_singleton]
  have h1_eq : as0.1.1 = ts0.1 := congrArg Prod.fst heq
  have h2_eq : as0.1.2.1 = ts0.2.1 := congrArg (fun p => p.2.1) heq
  have h3_eq : as0.1.2.2 = ts0.2.2.1 := congrArg (fun p => p.2.2) heq
  have hstep_fst : tokPureNext as0.1.1 as0.1.2.1 as0.1.2.2 b =
      ((tokStep ts0 b).1, ((tokStep ts0 b).2.1, (tokStep ts0 b).2.2.1)) := by
    rw [h1_eq, h2_eq, h3_eq]
    rcases ts0 with ⟨ph, nv, curv, rev⟩
    match ph with
    | 0 | 1 | 2 | 3 | 4 | _ + 6 => cases b <;> rfl
    | 5 =>
        cases b with
        | true => rfl
        | false => dsimp only [tokPureNext, tokStep]; split_ifs <;> rfl
  have hbnds : (tokPureNext as0.1.1 as0.1.2.1 as0.1.2.2 b).1 ≤ 6 ∧
      (tokPureNext as0.1.1 as0.1.2.1 as0.1.2.2 b).2.1 ≤ ys.length + 1 ∧
      (tokPureNext as0.1.1 as0.1.2.1 as0.1.2.2 b).2.2 ≤ ys.length + 1 := by
    rcases h_as : as0.1 with ⟨ph, nv, curv⟩
    rw [h_as] at hph hn hcur
    dsimp only at hph hn hcur ⊢
    match ph with
    | 0 => cases b with
        | false => exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_succ_of_le hn, Nat.zero_le _⟩
        | true => exact ⟨Nat.le_of_ble_eq_true rfl, Nat.succ_le_succ hn, Nat.zero_le _⟩
    | 1 | 2 | 3 => cases b <;> exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_succ_of_le hn, Nat.zero_le _⟩
    | 4 => cases b with
        | false => exact ⟨Nat.le_of_ble_eq_true rfl, Nat.zero_le _, Nat.zero_le _⟩
        | true => exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_succ_of_le hn, Nat.zero_le _⟩
    | 5 =>
        cases b with
        | true => exact ⟨Nat.le_of_ble_eq_true rfl, Nat.le_succ_of_le hn, Nat.succ_le_succ hcur⟩
        | false =>
            by_cases hc : curv < nv <;>
              (simp only [tokPureNext, hc, Bool.false_eq_true, ↓reduceIte];
               exact ⟨Nat.le_of_ble_eq_true rfl, by omega, Nat.zero_le _⟩)
    | _ + 6 => exact ⟨Nat.le_refl 6, Nat.zero_le _, Nat.zero_le _⟩
  have hact_le : tokAct as0.1.1 as0.1.2.1 as0.1.2.2 b ≤ 3 := by
    match as0.1.1 with
    | 2 | 3 => cases b <;> exact Nat.le_of_ble_eq_true rfl
    | 5 => cases b with | true => exact Nat.le_of_ble_eq_true rfl | false => dsimp only [tokAct]; split_ifs <;> exact Nat.le_of_ble_eq_true rfl
    | 0 | 1 | 4 | _ + 6 => exact Nat.le_of_ble_eq_true rfl
  refine ⟨hstep_fst, hbnds.1, hbnds.2.1, hbnds.2.2,
    by dsimp only [tokActFoldStep, List.length_cons]; rw [hlen], ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | hmem
    · exact hact_le
    · exact hact a hmem
  · intro h0
    change (tokStep ts0 b).1 = 0 at h0
    change (tokStep ts0 b).2.2.2 = []
    rcases hts : ts0 with ⟨ph, nv, curv, rev⟩
    rw [hts] at h0
    match ph with
    | 0 => cases b <;> rfl
    | 1 | 2 | 3 | 4 | _ + 6 => cases b <;> cases h0
    | 5 =>
        cases b with
        | true => cases h0
        | false => by_cases hc : curv < nv <;> simp only [tokStep, hc, Bool.false_eq_true, ↓reduceIte] at h0 <;> cases h0
  · intro hne6 r hr
    change (tokStep ts0 b).1 ≠ 6 at hne6
    change (tokStep ts0 b).2.2.2.foldl (rpnStep 0) r =
      (tokActFoldStep as0 b).2.foldl applyAct r
    dsimp only [tokActFoldStep]
    rw [h1_eq, h2_eq, h3_eq]
    have hts0_ne6 : ts0.1 ≠ 6 := by
      intro h6
      rcases hts : ts0 with ⟨ph, nv, curv, rev⟩
      rw [hts] at h6 hne6
      dsimp only at h6; subst h6
      exact hne6 rfl
    rcases hts0 : ts0 with ⟨ph, nv, curv, rev⟩
    rw [hts0] at hph0 hts0_ne6 hrpn hne6
    dsimp only at hph0 hts0_ne6 hrpn ⊢
    match ph with
    | 0 =>
        have hrev : rev = [] := hph0 rfl
        subst hrev
        have hnil := hrpn hts0_ne6 r hr
        simp only [List.foldl_nil] at hnil
        cases b <;> (simp only [tokStep, tokAct, Bool.false_eq_true, ↓reduceIte, List.foldl_cons, List.foldl_nil]; rw [applyAct_zero hr, ← hnil])
    | 1 =>
        cases b <;>
          (simp only [tokStep, Bool.false_eq_true, ↓reduceIte, tokAct, List.foldl_cons,
            applyAct_zero hr]
           exact hrpn hts0_ne6 r hr)
    | 2 =>
        cases b with
        | false =>
            have hr1 : rpnStep 0 r 0 = applyAct r 1 := by
              rcases r with ⟨false | true, _⟩ <;> rfl
            simp only [tokStep, Bool.false_eq_true, ↓reduceIte, tokAct, List.foldl_cons, hr1]
            exact hrpn hts0_ne6 _ (applyAct_wf hr 1)
        | true =>
            have hr2 : rpnStep 0 r 1 = applyAct r 2 := by
              rcases r with ⟨false | true, _ | ⟨_, _⟩⟩ <;> rfl
            simp only [tokStep, ↓reduceIte, tokAct, List.foldl_cons, hr2]
            exact hrpn hts0_ne6 _ (applyAct_wf hr 2)
    | 3 =>
        cases b with
        | false =>
            have hr3 : rpnStep 0 r 2 = applyAct r 3 := by
              rcases r with ⟨false | true, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
            simp only [tokStep, Bool.false_eq_true, ↓reduceIte, tokAct, List.foldl_cons, hr3]
            exact hrpn hts0_ne6 _ (applyAct_wf hr 3)
        | true =>
            simp only [tokStep, ↓reduceIte, tokAct, List.foldl_cons, applyAct_zero hr]
            exact hrpn hts0_ne6 r hr
    | 4 =>
        cases b with
        | false => exact False.elim (hne6 rfl)
        | true =>
            simp only [tokStep, ↓reduceIte, tokAct, List.foldl_cons, applyAct_zero hr]
            exact hrpn hts0_ne6 r hr
    | 5 =>
        cases b with
        | true =>
            simp only [tokStep, ↓reduceIte, tokAct, Bool.not_true, Bool.false_and,
              Bool.false_eq_true, List.foldl_cons, applyAct_zero hr]
            exact hrpn hts0_ne6 r hr
        | false =>
            by_cases hc : curv < nv
            · have hr5 : rpnStep 0 r (curv + 3) = applyAct r 1 := by
                rcases r with ⟨false | true, _⟩ <;>
                  simp only [rpnStep, applyAct, Nat.zero_testBit, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
              simp only [tokStep, Bool.false_eq_true, ↓reduceIte, hc, tokAct, Bool.not_false,
                decide_true, Bool.and_self, List.foldl_cons, hr5]
              exact hrpn hts0_ne6 _ (applyAct_wf hr 1)
            · simp only [tokStep, hc, Bool.false_eq_true, ↓reduceIte] at hne6; exact False.elim (hne6 rfl)
    | _ + 6 => exact False.elim (hne6 rfl)

/-- Packed transition function advancing tokenizer state index `s` on input bit `b`. -/
def tokTransEntry (m s : Nat) (b : Bool) : Nat :=
  let cur := s % tokCap m
  let n := (s / tokCap m) % tokCap m
  let ph := (s / tokCap m) / tokCap m
  let nx := tokPureNext ph n cur b
  packTok m nx.1 nx.2.1 nx.2.2

/-- Full `(false, true)` transition table of length `tokStates m` for compiling the formula tokenizer into a DAG. -/
def tokTransTbl (m : Nat) : List (Nat × Nat) :=
  (List.range (tokStates m)).map fun s => (tokTransEntry m s false, tokTransEntry m s true)

/-- One-hot table indicating whether tokenizer state `s` emits action code `code` on input bit `false` or `true`. -/
def tokActTbl (m code : Nat) : List (Bool × Bool) :=
  (List.range (tokStates m)).map fun s =>
    let cur := s % tokCap m
    let n := (s / tokCap m) % tokCap m
    let ph := (s / tokCap m) / tokCap m
    (tokAct ph n cur false == code, tokAct ph n cur true == code)

/-- One-hot table testing whether the tokenizer finishes in accepting body-parse phase `1`. -/
def tokPhOneTbl (m : Nat) : List (Bool × Bool) :=
  (List.range (tokStates m)).map fun s =>
    let eq1 := (s / tokCap m) / tokCap m == 1
    (eq1, eq1)

/-- Forward DAG step reading input wire `t`, advancing the tokenizer one-hot state, and recording the action-code indicator wires. -/
def tokFwdStep (m fWire t : Nat)
    (st : List BGate × (List Nat × List (Nat × (Nat × Nat)))) :
    List BGate × (List Nat × List (Nat × (Nat × Nat))) :=
  let gs := st.1
  let sW := st.2.1
  let revE := st.2.2
  let rP := emitOneHotPred m fWire (tokActTbl m 1) gs sW t
  let rN := emitOneHotPred m fWire (tokActTbl m 2) rP.1 sW t
  let rC := emitOneHotPred m fWire (tokActTbl m 3) rN.1 sW t
  let rS := emitOneHotTrans m fWire (tokStates m) (tokTransTbl m) rC.1 sW t
  (rS.1, (rS.2, (rP.2, (rN.2, rC.2)) :: revE))

/-- Unrolls `tokFwdStep` across the first `t` input bits of the formula word. -/
def tokFwdLoop (m fWire : Nat)
    (init : List BGate × (List Nat × List (Nat × (Nat × Nat)))) :
    Nat → List BGate × (List Nat × List (Nat × (Nat × Nat)))
  | 0 => init
  | t + 1 => tokFwdStep m fWire t (tokFwdLoop m fWire init t)

/-- Packs RPN stack validity `ok` and stack depth `len ≤ m` into an index in `[0, m + 1]` (`0` denotes failure). -/
def packRpn (m : Nat) (ok : Bool) (len : Nat) : Nat :=
  if ok then min len m + 1 else 0

/-- One-hot stack-depth wire vector after pushing a Boolean value onto the RPN evaluation stack. -/
def rpnPushWires (m fWire : Nat) (rpnW : List Nat) : List Nat :=
  (List.range (m + 2)).map fun k =>
    if k = 0 then wireAt rpnW fWire 0
    else if k = 1 then fWire
    else wireAt rpnW fWire (k - 1)

/-- Value-stack wire vector after pushing `false` (`fWire`) onto the top of `stkW`. -/
def stkPushWires (m fWire : Nat) (stkW : List Nat) : List Nat :=
  (fWire :: stkW).take m

/-- One-hot stack-depth wire vector after executing a unary negation action (failing on empty stack). -/
def rpnNegWires (m fWire wFailNeg : Nat) (rpnW : List Nat) : List Nat :=
  (List.range (m + 2)).map fun k =>
    if k = 0 then wFailNeg
    else if k = 1 then fWire
    else wireAt rpnW fWire k

/-- Value-stack wire vector after replacing the top element with its negation `wNot0`. -/
def stkNegWires (m wNot0 : Nat) (stkW : List Nat) : List Nat :=
  (wNot0 :: stkW.tail).take m

/-- One-hot stack-depth wire vector after executing a binary conjunction action (popping two entries and pushing one). -/
def rpnConjWires (m fWire wFailConj : Nat) (rpnW : List Nat) : List Nat :=
  (List.range (m + 2)).map fun k =>
    if k = 0 then wFailConj
    else if k = 1 then fWire
    else if k = m + 1 then fWire
    else wireAt rpnW fWire (k + 1)

/-- Value-stack wire vector after replacing the top two elements with their conjunction `wAnd01`. -/
def stkConjWires (m fWire wAnd01 : Nat) (stkW : List Nat) : List Nat :=
  (wAnd01 :: (stkW.tail.tail ++ [fWire])).take m

/-- Backward DAG step applying the `j`-th reversed lexer action to the RPN stack depth and value wires. -/
def rpnBwdStep (m fWire : Nat) (revE : List (Nat × (Nat × Nat))) (j : Nat)
    (st : List BGate × (List Nat × List Nat)) : List BGate × (List Nat × List Nat) :=
  let gs0 := st.1
  let rpnW := st.2.1
  let stkW := st.2.2
  let e := (revE[j]?).getD (fWire, (fWire, fWire))
  let wPush := e.1; let wNeg := e.2.1; let wConj := e.2.2
  let rFN := emitOr m gs0 (wireAt rpnW fWire 0) (wireAt rpnW fWire 1)
  let rNot0 := emitNot m rFN.1 (wireAt stkW fWire 0)
  let rFC1 := emitOr m rNot0.1 rFN.2 (wireAt rpnW fWire 2)
  let rAnd01 := emitAnd m rFC1.1 (wireAt stkW fWire 0) (wireAt stkW fWire 1)
  let m1R := emitMuxVec m fWire wConj (rpnConjWires m fWire rFC1.2 rpnW) rpnW rAnd01.1 (m + 2)
  let m1S := emitMuxVec m fWire wConj (stkConjWires m fWire rAnd01.2 stkW) stkW m1R.1 m
  let m2R := emitMuxVec m fWire wNeg (rpnNegWires m fWire rFN.2 rpnW) m1R.2 m1S.1 (m + 2)
  let m2S := emitMuxVec m fWire wNeg (stkNegWires m rNot0.2 stkW) m1S.2 m2R.1 m
  let m3R := emitMuxVec m fWire wPush (rpnPushWires m fWire rpnW) m2R.2 m2S.1 (m + 2)
  let m3S := emitMuxVec m fWire wPush (stkPushWires m fWire stkW) m2S.2 m3R.1 m
  (m3S.1, (m3R.2, m3S.2))

/-- Unrolls `rpnBwdStep` over `j` reversed lexer actions to evaluate the parsed formula bottom-up. -/
def rpnBwdLoop (m fWire : Nat) (revE : List (Nat × (Nat × Nat)))
    (init : List BGate × (List Nat × List Nat)) :
    Nat → List BGate × (List Nat × List Nat)
  | 0 => init
  | j + 1 => rpnBwdStep m fWire revE j (rpnBwdLoop m fWire revE init j)

/-- Compiles formula-validity checking and all-`false` evaluation (`evalZeroWord`) on `m`-bit inputs into a Boolean DAG returning `(validWire, valWire)`. -/
def evalZeroDAG (m fWire tWire : Nat) (gs₀ : List BGate) : List BGate × (Nat × Nat) :=
  let sW0 := tWire :: List.replicate (tokStates m - 1) fWire
  let fwd := tokFwdLoop m fWire (gs₀, (sW0, [])) m
  let rPh1 := emitOneHotPred m fWire (tokPhOneTbl m) fwd.1 fwd.2.1 fWire
  let rpnW0 := fWire :: tWire :: List.replicate m fWire
  let stkW0 := List.replicate m fWire
  let bwd := rpnBwdLoop m fWire fwd.2.2 (rPh1.1, (rpnW0, stkW0)) m
  let rValid := emitAnd m bwd.1 rPh1.2 (wireAt bwd.2.1 fWire 2)
  (rValid.1, (rValid.2, wireAt bwd.2.2 fWire 0))

private theorem tokPureNext_primrec :
    Primrec (fun p : (Nat × (Nat × Nat)) × Bool => tokPureNext p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let Dom := (Nat × (Nat × Nat)) × Bool
  let _ : Primcodable Dom := inferInstance
  have ph : Primrec (fun p : Dom => p.1.1) := Primrec.fst.comp Primrec.fst
  have n : Primrec (fun p : Dom => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have cur : Primrec (fun p : Dom => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have b : Primrec (fun p : Dom => p.2) := Primrec.snd
  have mk3 (a c d : Dom → Nat) (ha : Primrec a) (hc : Primrec c) (hd : Primrec d) :
      Primrec (fun p : Dom => (a p, (c p, d p))) := ha.pair (hc.pair hd)
  have err := mk3 _ _ _ (Primrec.const 6) (Primrec.const 0) (Primrec.const 0)
  have br0 := Primrec.cond b
    (mk3 _ _ _ (Primrec.const 0) (Primrec.succ.comp n) (Primrec.const 0))
    (mk3 _ _ _ (Primrec.const 1) n (Primrec.const 0))
  have br1 := Primrec.cond b
    (mk3 _ _ _ (Primrec.const 3) n (Primrec.const 0))
    (mk3 _ _ _ (Primrec.const 2) n (Primrec.const 0))
  have br2 := mk3 _ _ _ (Primrec.const 1) n (Primrec.const 0)
  have br3 := Primrec.cond b
    (mk3 _ _ _ (Primrec.const 4) n (Primrec.const 0))
    (mk3 _ _ _ (Primrec.const 1) n (Primrec.const 0))
  have br4 := Primrec.cond b (mk3 _ _ _ (Primrec.const 5) n (Primrec.const 0)) err
  have br5 := Primrec.cond b
    (mk3 _ _ _ (Primrec.const 5) n (Primrec.succ.comp cur))
    (Primrec.ite (Primrec.nat_lt.comp cur n)
      (mk3 _ _ _ (Primrec.const 1) n (Primrec.const 0)) err)
  refine (Primrec.ite (Primrec.eq.comp ph (Primrec.const 0)) br0 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 1)) br1 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 2)) br2 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 3)) br3 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 4)) br4 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 5)) br5 err).of_eq fun ⟨⟨phv, nv, curv⟩, bv⟩ => ?_
  match phv with
  | 0 | 1 | 2 | 3 | 4 => cases bv <;> rfl
  | 5 =>
      cases bv with
      | true => rfl
      | false => by_cases hc : curv < nv <;> (change (if curv < nv then _ else _) = _; simp only [tokPureNext, hc, ↓reduceIte]; rfl)
  | k + 6 =>
      have h : k + 6 ≠ 0 ∧ k + 6 ≠ 1 ∧ k + 6 ≠ 2 ∧ k + 6 ≠ 3 ∧ k + 6 ≠ 4 ∧ k + 6 ≠ 5 := by omega
      simp only [h, ↓reduceIte, tokPureNext]

private theorem tokAct_primrec :
    Primrec (fun p : (Nat × (Nat × Nat)) × Bool => tokAct p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  let Dom := (Nat × (Nat × Nat)) × Bool
  let _ : Primcodable Dom := inferInstance
  have ph : Primrec (fun p : Dom => p.1.1) := Primrec.fst.comp Primrec.fst
  have n : Primrec (fun p : Dom => p.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have cur : Primrec (fun p : Dom => p.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have b : Primrec (fun p : Dom => p.2) := Primrec.snd
  have br2 := Primrec.cond b (Primrec.const 2) (Primrec.const 1)
  have br3 := Primrec.cond b (Primrec.const 0) (Primrec.const 3)
  have br5 := Primrec.cond
    (Primrec.and.comp (Primrec.not.comp b) (Primrec.nat_lt.comp cur n).decide)
    (Primrec.const 1) (Primrec.const 0)
  refine (Primrec.ite (Primrec.eq.comp ph (Primrec.const 2)) br2 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 3)) br3 <|
    Primrec.ite (Primrec.eq.comp ph (Primrec.const 5)) br5 (Primrec.const 0)).of_eq
      fun ⟨⟨phv, nv, curv⟩, bv⟩ => ?_
  match phv with
  | 0 | 1 | 2 | 3 | 4 => cases bv <;> rfl
  | 5 =>
      cases bv with
      | true => rfl
      | false => by_cases hc : curv < nv <;> (change (cond (decide (curv < nv)) 1 0) = _; simp only [tokAct, hc, Bool.not_false, decide_true, decide_false, Bool.and_self, Bool.and_false, ↓reduceIte]; rfl)
  | k + 6 =>
      have h : k + 6 ≠ 2 ∧ k + 6 ≠ 3 ∧ k + 6 ≠ 5 := by omega
      simp only [h, ↓reduceIte, tokAct]

private theorem evalZeroDAG_prim {α : Type} [Primcodable α]
    {m fW tW : α → Nat} {gs₀ : α → List BGate}
    (hm : Primrec m) (hfW : Primrec fW) (htW : Primrec tW) (hgs : Primrec gs₀) :
    Primrec (fun a => evalZeroDAG (m a) (fW a) (tW a) (gs₀ a)) := by
  have tCap : ∀ {β : Type} [Primcodable β] {fm : β → Nat}, Primrec fm →
      Primrec (fun b => tokCap (fm b)) := fun h => Primrec.succ.comp h
  have tSt : ∀ {β : Type} [Primcodable β] {fm : β → Nat}, Primrec fm →
      Primrec (fun b => tokStates (fm b)) := fun h =>
    Primrec.nat_mul.comp (Primrec.const 7) (Primrec.nat_mul.comp (tCap h) (tCap h))
  have hTransTbl : ∀ {β : Type} [Primcodable β] {fm : β → Nat}, Primrec fm →
      Primrec (fun b => tokTransTbl (fm b)) := fun {β _ fm} hfm => by
    let MDom := β × Nat
    let _ : Primcodable MDom := inferInstance
    have bm : Primrec (fun x : MDom => fm x.1) := hfm.comp Primrec.fst
    have bs : Primrec (fun x : MDom => x.2) := Primrec.snd
    have cap := tCap bm
    have cur := Primrec.nat_mod.comp bs cap
    have q1 := Primrec.nat_div.comp bs cap
    have nv := Primrec.nat_mod.comp q1 cap
    have ph := Primrec.nat_div.comp q1 cap
    have mkE (bv : Bool) : Primrec (fun x : MDom => tokTransEntry (fm x.1) x.2 bv) := by
      have nx := tokPureNext_primrec.comp ((ph.pair (nv.pair cur)).pair (Primrec.const bv))
      have nph := Primrec.nat_min.comp (Primrec.fst.comp nx) (Primrec.const 6)
      have nn := Primrec.nat_min.comp (Primrec.fst.comp (Primrec.snd.comp nx)) bm
      have ncur := Primrec.nat_min.comp (Primrec.snd.comp (Primrec.snd.comp nx)) bm
      exact Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp nph cap) nn) cap)
        ncur
    exact Primrec.list_map (Primrec.list_range.comp (tSt hfm))
      ((mkE false).pair (mkE true)).to₂
  have hActTbl (code : Nat) : ∀ {β : Type} [Primcodable β] {fm : β → Nat}, Primrec fm →
      Primrec (fun b => tokActTbl (fm b) code) := fun {β _ fm} hfm => by
    let MDom := β × Nat
    let _ : Primcodable MDom := inferInstance
    have bm : Primrec (fun x : MDom => fm x.1) := hfm.comp Primrec.fst
    have bs : Primrec (fun x : MDom => x.2) := Primrec.snd
    have cap := tCap bm
    have cur := Primrec.nat_mod.comp bs cap
    have q1 := Primrec.nat_div.comp bs cap
    have nv := Primrec.nat_mod.comp q1 cap
    have ph := Primrec.nat_div.comp q1 cap
    have aF := Primrec.beq.comp
      (tokAct_primrec.comp ((ph.pair (nv.pair cur)).pair (Primrec.const false)))
      (Primrec.const code)
    have aT := Primrec.beq.comp
      (tokAct_primrec.comp ((ph.pair (nv.pair cur)).pair (Primrec.const true)))
      (Primrec.const code)
    exact Primrec.list_map (Primrec.list_range.comp (tSt hfm)) (aF.pair aT).to₂
  have hPhOneTbl : Primrec (fun a => tokPhOneTbl (m a)) := by
    let MDom := α × Nat
    let _ : Primcodable MDom := inferInstance
    have km : Primrec (fun x : MDom => m x.1) := hm.comp Primrec.fst
    have cap := tCap km
    have ph := Primrec.nat_div.comp (Primrec.nat_div.comp Primrec.snd cap) cap
    have eq1 := Primrec.beq.comp ph (Primrec.const 1)
    exact Primrec.list_map (Primrec.list_range.comp (tSt hm)) (eq1.pair eq1).to₂
  -- Forward loop `Primrec`:
  let FDom := α × (Nat × (List BGate × (List Nat × List (Nat × (Nat × Nat)))))
  let _ : Primcodable FDom := inferInstance
  have fwdStepP : Primrec (fun x : FDom => tokFwdStep (m x.1) (fW x.1) x.2.1 x.2.2) := by
    have fm : Primrec (fun x : FDom => m x.1) := hm.comp Primrec.fst
    have ffW : Primrec (fun x : FDom => fW x.1) := hfW.comp Primrec.fst
    have ft : Primrec (fun x : FDom => x.2.1) := Primrec.fst.comp Primrec.snd
    have fgs : Primrec (fun x : FDom => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have fsW : Primrec (fun x : FDom => x.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have frev : Primrec (fun x : FDom => x.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have rP := emitOneHotPred_prim fm ffW (hActTbl 1 fm) fgs fsW ft
    have rN := emitOneHotPred_prim fm ffW (hActTbl 2 fm) (Primrec.fst.comp rP) fsW ft
    have rC := emitOneHotPred_prim fm ffW (hActTbl 3 fm) (Primrec.fst.comp rN) fsW ft
    have rS := emitOneHotTrans_prim fm ffW (tSt fm) (hTransTbl fm) (Primrec.fst.comp rC) fsW ft
    have trip := (Primrec.snd.comp rP).pair ((Primrec.snd.comp rN).pair (Primrec.snd.comp rC))
    exact (Primrec.fst.comp rS).pair
      ((Primrec.snd.comp rS).pair (Primrec.list_cons.comp trip frev))
  have repF (cnt : α → Nat) (hcnt : Primrec cnt) :
      Primrec (fun a => List.replicate (cnt a) (fW a)) := by
    let PDom := α × Nat
    let _ : Primcodable PDom := inferInstance
    have pa : Primrec (fun z : PDom => fW z.1) := hfW.comp Primrec.fst
    exact (Primrec.list_map (Primrec.list_range.comp hcnt) pa.to₂).of_eq fun a => by simp
  have sW0 := Primrec.list_cons.comp htW
    (repF _ (Primrec.nat_sub.comp (tSt hm) (Primrec.const 1)))
  have fwd : Primrec (fun a =>
      tokFwdLoop (m a) (fW a)
        (gs₀ a, (tW a :: List.replicate (tokStates (m a) - 1) (fW a), [])) (m a)) := by
    refine (Primrec.nat_rec' hm
      (hgs.pair (sW0.pair (Primrec.const ([] : List (Nat × (Nat × Nat))))))
      fwdStepP.to₂).of_eq fun a => ?_
    suffices ∀ k,
        Nat.rec (motive := fun _ => List BGate × (List Nat × List (Nat × (Nat × Nat))))
          (gs₀ a, (tW a :: List.replicate (tokStates (m a) - 1) (fW a), []))
          (fun t st => tokFwdStep (m a) (fW a) t st) k =
        tokFwdLoop (m a) (fW a)
          (gs₀ a, (tW a :: List.replicate (tokStates (m a) - 1) (fW a), [])) k from this (m a)
    intro k; induction k with | zero => rfl | succ k ih => simp [tokFwdLoop, ← ih]
  have rPh1 := emitOneHotPred_prim hm hfW hPhOneTbl (Primrec.fst.comp fwd)
    (Primrec.fst.comp (Primrec.snd.comp fwd)) hfW
  have rpnW0 := Primrec.list_cons.comp hfW (Primrec.list_cons.comp htW (repF _ hm))
  have stkW0 := repF _ hm
  -- Backward RPN loop `Primrec`:
  let BDom := α × (Nat × (List BGate × (List Nat × List Nat)))
  let _ : Primcodable BDom := inferInstance
  have bwdStepP : Primrec (fun x : BDom =>
      rpnBwdStep (m x.1) (fW x.1)
        (tokFwdLoop (m x.1) (fW x.1)
          (gs₀ x.1, (tW x.1 :: List.replicate (tokStates (m x.1) - 1) (fW x.1), []))
          (m x.1)).2.2
        x.2.1 x.2.2) := by
    have bm : Primrec (fun x : BDom => m x.1) := hm.comp Primrec.fst
    have bfW : Primrec (fun x : BDom => fW x.1) := hfW.comp Primrec.fst
    have bj : Primrec (fun x : BDom => x.2.1) := Primrec.fst.comp Primrec.snd
    have bgs : Primrec (fun x : BDom => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have brpnW : Primrec (fun x : BDom => x.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have bstkW : Primrec (fun x : BDom => x.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have ba : Primrec (fun x : BDom => x.1) := Primrec.fst
    have brevE := Primrec.snd.comp (Primrec.snd.comp (fwd.comp ba))
    have defE := bfW.pair (bfW.pair bfW)
    have e := Primrec.option_getD.comp (Primrec.list_getElem?.comp brevE bj) defE
    have wPush := Primrec.fst.comp e
    have wNeg := Primrec.fst.comp (Primrec.snd.comp e)
    have wConj := Primrec.snd.comp (Primrec.snd.comp e)
    have rpnAt (idx : BDom → Nat) (hidx : Primrec idx) :
        Primrec (fun x : BDom => wireAt x.2.2.2.1 (fW x.1) (idx x)) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp brpnW hidx) bfW
    have stkAt (idx : BDom → Nat) (hidx : Primrec idx) :
        Primrec (fun x : BDom => wireAt x.2.2.2.2 (fW x.1) (idx x)) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp bstkW hidx) bfW
    have rFN := uEmitOr_primrec.comp
      (bm.pair (bgs.pair ((rpnAt _ (Primrec.const 0)).pair (rpnAt _ (Primrec.const 1)))))
    have rNot0 := uEmitNot_primrec.comp
      (bm.pair ((Primrec.fst.comp rFN).pair (stkAt _ (Primrec.const 0))))
    have rFC1 := uEmitOr_primrec.comp
      (bm.pair ((Primrec.fst.comp rNot0).pair ((Primrec.snd.comp rFN).pair (rpnAt _ (Primrec.const 2)))))
    have rAnd01 := uEmitAnd_primrec.comp
      (bm.pair ((Primrec.fst.comp rFC1).pair
        ((stkAt _ (Primrec.const 0)).pair (stkAt _ (Primrec.const 1)))))
    have bm2 := Primrec.nat_add.comp bm (Primrec.const 2)
    have pushR : Primrec (fun x : BDom => rpnPushWires (m x.1) (fW x.1) x.2.2.2.1) := by
      let KDom := BDom × Nat
      let _ : Primcodable KDom := inferInstance
      have kb : Primrec (fun z : KDom => z.1) := Primrec.fst
      have kfW := bfW.comp kb
      have krpn := brpnW.comp kb
      have kk : Primrec (fun z : KDom => z.2) := Primrec.snd
      have w0 := Primrec.option_getD.comp (Primrec.list_getElem?.comp krpn (Primrec.const 0)) kfW
      have wk1 := Primrec.option_getD.comp
        (Primrec.list_getElem?.comp krpn (Primrec.nat_sub.comp kk (Primrec.const 1))) kfW
      exact Primrec.list_map (Primrec.list_range.comp bm2)
        (Primrec.ite (Primrec.eq.comp kk (Primrec.const 0)) w0
          (Primrec.ite (Primrec.eq.comp kk (Primrec.const 1)) kfW wk1)).to₂
    have pushS : Primrec (fun x : BDom => stkPushWires (m x.1) (fW x.1) x.2.2.2.2) :=
      Primrec.list_take.comp bm (Primrec.list_cons.comp bfW bstkW)
    have negR : Primrec (fun x : BDom =>
        rpnNegWires (m x.1) (fW x.1)
          (emitOr (m x.1) x.2.2.1 (wireAt x.2.2.2.1 (fW x.1) 0) (wireAt x.2.2.2.1 (fW x.1) 1)).2
          x.2.2.2.1) := by
      let KDom := BDom × Nat
      let _ : Primcodable KDom := inferInstance
      have kb : Primrec (fun z : KDom => z.1) := Primrec.fst
      have kfW := bfW.comp kb
      have krpn := brpnW.comp kb
      have kfn := (Primrec.snd.comp rFN).comp kb
      have kk : Primrec (fun z : KDom => z.2) := Primrec.snd
      have wk := Primrec.option_getD.comp (Primrec.list_getElem?.comp krpn kk) kfW
      exact Primrec.list_map (Primrec.list_range.comp bm2)
        (Primrec.ite (Primrec.eq.comp kk (Primrec.const 0)) kfn
          (Primrec.ite (Primrec.eq.comp kk (Primrec.const 1)) kfW wk)).to₂
    have negS : Primrec (fun x : BDom =>
        stkNegWires (m x.1)
          (emitNot (m x.1)
            (emitOr (m x.1) x.2.2.1 (wireAt x.2.2.2.1 (fW x.1) 0) (wireAt x.2.2.2.1 (fW x.1) 1)).1
            (wireAt x.2.2.2.2 (fW x.1) 0)).2
          x.2.2.2.2) :=
      Primrec.list_take.comp bm
        (Primrec.list_cons.comp (Primrec.snd.comp rNot0) (Primrec.list_tail.comp bstkW))
    have conjR : Primrec (fun x : BDom =>
        rpnConjWires (m x.1) (fW x.1)
          (emitOr (m x.1)
            (emitNot (m x.1)
              (emitOr (m x.1) x.2.2.1 (wireAt x.2.2.2.1 (fW x.1) 0) (wireAt x.2.2.2.1 (fW x.1) 1)).1
              (wireAt x.2.2.2.2 (fW x.1) 0)).1
            (emitOr (m x.1) x.2.2.1 (wireAt x.2.2.2.1 (fW x.1) 0) (wireAt x.2.2.2.1 (fW x.1) 1)).2
            (wireAt x.2.2.2.1 (fW x.1) 2)).2
          x.2.2.2.1) := by
      let KDom := BDom × Nat
      let _ : Primcodable KDom := inferInstance
      have kb : Primrec (fun z : KDom => z.1) := Primrec.fst
      have km := bm.comp kb
      have kfW := bfW.comp kb
      have krpn := brpnW.comp kb
      have kfc := (Primrec.snd.comp rFC1).comp kb
      have kk : Primrec (fun z : KDom => z.2) := Primrec.snd
      have wkp1 := Primrec.option_getD.comp
        (Primrec.list_getElem?.comp krpn (Primrec.succ.comp kk)) kfW
      exact Primrec.list_map (Primrec.list_range.comp bm2)
        (Primrec.ite (Primrec.eq.comp kk (Primrec.const 0)) kfc
          (Primrec.ite (Primrec.eq.comp kk (Primrec.const 1)) kfW
            (Primrec.ite (Primrec.eq.comp kk (Primrec.succ.comp km)) kfW wkp1))).to₂
    have conjS : Primrec (fun x : BDom =>
        stkConjWires (m x.1) (fW x.1)
          (emitAnd (m x.1)
            (emitOr (m x.1)
              (emitNot (m x.1)
                (emitOr (m x.1) x.2.2.1 (wireAt x.2.2.2.1 (fW x.1) 0)
                  (wireAt x.2.2.2.1 (fW x.1) 1)).1
                (wireAt x.2.2.2.2 (fW x.1) 0)).1
              (emitOr (m x.1) x.2.2.1 (wireAt x.2.2.2.1 (fW x.1) 0)
                (wireAt x.2.2.2.1 (fW x.1) 1)).2
              (wireAt x.2.2.2.1 (fW x.1) 2)).1
            (wireAt x.2.2.2.2 (fW x.1) 0) (wireAt x.2.2.2.2 (fW x.1) 1)).2
          x.2.2.2.2) :=
      Primrec.list_take.comp bm
        (Primrec.list_cons.comp (Primrec.snd.comp rAnd01)
          (Primrec.list_append.comp (Primrec.list_tail.comp (Primrec.list_tail.comp bstkW))
            (Primrec.list_cons.comp bfW (Primrec.const ([] : List Nat)))))
    have m1R := emitMuxVec_prim bm bfW wConj conjR brpnW (Primrec.fst.comp rAnd01) bm2
    have m1S := emitMuxVec_prim bm bfW wConj conjS bstkW (Primrec.fst.comp m1R) bm
    have m2R := emitMuxVec_prim bm bfW wNeg negR (Primrec.snd.comp m1R) (Primrec.fst.comp m1S) bm2
    have m2S := emitMuxVec_prim bm bfW wNeg negS (Primrec.snd.comp m1S) (Primrec.fst.comp m2R) bm
    have m3R := emitMuxVec_prim bm bfW wPush pushR (Primrec.snd.comp m2R) (Primrec.fst.comp m2S) bm2
    have m3S := emitMuxVec_prim bm bfW wPush pushS (Primrec.snd.comp m2S) (Primrec.fst.comp m3R) bm
    exact (Primrec.fst.comp m3S).pair ((Primrec.snd.comp m3R).pair (Primrec.snd.comp m3S))
  have bwd : Primrec (fun a =>
      rpnBwdLoop (m a) (fW a)
        (tokFwdLoop (m a) (fW a)
          (gs₀ a, (tW a :: List.replicate (tokStates (m a) - 1) (fW a), [])) (m a)).2.2
        ((emitOneHotPred (m a) (fW a) (tokPhOneTbl (m a))
            (tokFwdLoop (m a) (fW a)
              (gs₀ a, (tW a :: List.replicate (tokStates (m a) - 1) (fW a), [])) (m a)).1
            (tokFwdLoop (m a) (fW a)
              (gs₀ a, (tW a :: List.replicate (tokStates (m a) - 1) (fW a), [])) (m a)).2.1
            (fW a)).1,
          (fW a :: tW a :: List.replicate (m a) (fW a), List.replicate (m a) (fW a)))
        (m a)) := by
    refine (Primrec.nat_rec' hm
      ((Primrec.fst.comp rPh1).pair (rpnW0.pair stkW0)) bwdStepP.to₂).of_eq fun a => ?_
    let fwdA := tokFwdLoop (m a) (fW a) (gs₀ a, (tW a :: List.replicate (tokStates (m a) - 1) (fW a), [])) (m a)
    let init := ((emitOneHotPred (m a) (fW a) (tokPhOneTbl (m a)) fwdA.1 fwdA.2.1 (fW a)).1,
      (fW a :: tW a :: List.replicate (m a) (fW a), List.replicate (m a) (fW a)))
    suffices ∀ k, Nat.rec (motive := fun _ => List BGate × (List Nat × List Nat))
        init (fun j st => rpnBwdStep (m a) (fW a) fwdA.2.2 j st) k =
        rpnBwdLoop (m a) (fW a) fwdA.2.2 init k from this (m a)
    intro k; induction k with | zero => rfl | succ k ih => simp [rpnBwdLoop, ← ih]
  have wRpn2 := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp bwd)) (Primrec.const 2)) hfW
  have rValid := uEmitAnd_primrec.comp
    (hm.pair ((Primrec.fst.comp bwd).pair ((Primrec.snd.comp rPh1).pair wRpn2)))
  have wStk0 := Primrec.option_getD.comp
    (Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp bwd)) (Primrec.const 0)) hfW
  exact (Primrec.fst.comp rValid).pair ((Primrec.snd.comp rValid).pair wStk0)

private theorem tail_getElem? {α : Type _} (l : List α) (i : Nat) : l.tail[i]? = l[i + 1]? := by
  cases l <;> rfl

private theorem uTokFwd_step_bound {m p a b c s : Nat}
    (h1 : a ≤ p + 11 * tokStates m) (h2 : b ≤ a + 11 * tokStates m)
    (h3 : c ≤ b + 11 * tokStates m) (h4 : s ≤ c + tokStates m * (11 * tokStates m)) :
    s ≤ p + 770 * (m + 1) ^ 4 := by
  have hts : tokStates m = 7 * (m + 1) ^ 2 := by dsimp only [tokStates, tokCap]; rw [Nat.pow_two]
  have hpow24 : (m + 1) ^ 2 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_add_right 2 2)
  have hlin : 33 * tokStates m ≤ 231 * (m + 1) ^ 4 := by
    rw [hts, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left 231 hpow24
  have hquad : tokStates m * (11 * tokStates m) = 539 * (m + 1) ^ 4 := by
    rw [hts]
    calc (7 * (m + 1) ^ 2) * (11 * (7 * (m + 1) ^ 2))
        = (7 * 11 * 7) * ((m + 1) ^ 2 * (m + 1) ^ 2) := by ac_rfl
      _ = 539 * (m + 1) ^ 4 := by rw [← Nat.pow_add]
  omega

private theorem tokFwdLoop_spec {m fWire tWire : Nat} {gs₀ : List BGate}
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length) (ht : tWire < m + gs₀.length) :
    let sW0 := tWire :: List.replicate (tokStates m - 1) fWire
    ∀ k ≤ m,
      let st := tokFwdLoop m fWire (gs₀, (sW0, [])) k
      ExtendsDAG m gs₀ st.1 ∧
        st.2.1.length = tokStates m ∧ st.2.2.length = k ∧
        (∀ u ∈ st.2.1, u < m + st.1.length) ∧
        (∀ e ∈ st.2.2, e.1 < m + st.1.length ∧ e.2.1 < m + st.1.length ∧ e.2.2 < m + st.1.length) ∧
        st.1.length ≤ gs₀.length + k * (770 * (m + 1) ^ 4) ∧
        ∀ w : Word, w.length = m →
          wireVal (evalDAG w gs₀) fWire = false →
          wireVal (evalDAG w gs₀) tWire = true →
          let as := (w.take k).foldl tokActFoldStep ((0, (0, 0)), [])
          (∀ i < tokStates m, wireVal (evalDAG w st.1) (wireAt st.2.1 fWire i) =
            decide (i = packTok m as.1.1 as.1.2.1 as.1.2.2)) ∧
          (∀ j < k,
            let e := (st.2.2[j]?).getD (fWire, (fWire, fWire))
            let code := (as.2[j]?).getD 0
            wireVal (evalDAG w st.1) e.1 = (code == 1) ∧
              wireVal (evalDAG w st.1) e.2.1 = (code == 2) ∧
              wireVal (evalDAG w st.1) e.2.2 = (code == 3)) := by
  intro sW0 k hk
  set fwdStepBnd := 770 * (m + 1) ^ 4
  have hsW0_mem : ∀ u ∈ sW0, u < m + gs₀.length := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hrep
    · exact ht
    · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrep; exact hf
  induction k with
  | zero =>
      dsimp only [tokFwdLoop]
      have hpos : 0 < tokStates m := by dsimp only [tokStates, tokCap]; exact Nat.mul_pos (Nat.zero_lt_succ 6) (Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos m))
      refine ⟨uExt_refl hwf₀, by simp only [sW0, List.length_cons, List.length_replicate]; omega,
        rfl, hsW0_mem, (fun _ h => by cases h), Nat.le_add_right _ _,
        fun w _ hf_v ht_v => ⟨fun i hi => ?_, fun _ hj => by cases hj⟩⟩
      rcases i with _ | i
      · simp only [sW0, wireAt, List.getElem?_cons_zero, Option.getD_some, ht_v, packTok, List.take_zero,
          List.foldl_nil, Nat.zero_min, Nat.zero_mul, Nat.add_zero, decide_true]
      · have hi' : i < tokStates m - 1 := by omega
        simp only [sW0, wireAt, List.getElem?_cons_succ, List.getElem?_replicate, hi', ↓reduceIte, Option.getD_some,
          hf_v, packTok, List.take_zero, List.foldl_nil, Nat.zero_min, Nat.zero_mul, Nat.add_zero,
          Nat.succ_ne_zero, decide_false]
  | succ t ih =>
      obtain ⟨hext0, hs_len, he_len, hs_mem, he_mem, hcnt0, hinv0⟩ := ih (Nat.le_of_lt hk)
      set prev := tokFwdLoop m fWire (gs₀, (sW0, [])) t
      have hf_p := uLt_ext hext0 hf
      have ht_w : t < m + prev.1.length := Nat.lt_of_lt_of_le hk (Nat.le_add_right m _)
      obtain ⟨ep, lp, cp, vp⟩ := emitOneHotPred_spec hext0.wf hf_p ht_w hs_mem (tbl := tokActTbl m 1)
      set rP := emitOneHotPred m fWire (tokActTbl m 1) prev.1 prev.2.1 t
      have hf_1 := uLt_ext ep hf_p; have ht_1 := uLt_ext ep ht_w; have hs_1 := uMem_ext ep hs_mem
      obtain ⟨en, ln, cn, vn⟩ := emitOneHotPred_spec ep.wf hf_1 ht_1 hs_1 (tbl := tokActTbl m 2)
      set rN := emitOneHotPred m fWire (tokActTbl m 2) rP.1 prev.2.1 t
      have hf_2 := uLt_ext en hf_1; have ht_2 := uLt_ext en ht_1; have hs_2 := uMem_ext en hs_1
      obtain ⟨ec, lc, cc, vc⟩ := emitOneHotPred_spec en.wf hf_2 ht_2 hs_2 (tbl := tokActTbl m 3)
      set rC := emitOneHotPred m fWire (tokActTbl m 3) rN.1 prev.2.1 t
      obtain ⟨es, ls_len, ls_mem, cs, vs⟩ := emitOneHotTrans_spec ec.wf
        (uLt_ext ec hf_2) (uLt_ext ec ht_2) (uMem_ext ec hs_2) (K' := tokStates m) (transTbl := tokTransTbl m)
      set rS := emitOneHotTrans m fWire (tokStates m) (tokTransTbl m) rC.1 prev.2.1 t
      have epnc := uExt_trans ep (uExt_trans en ec)
      have epncs := uExt_trans epnc es
      have htot := uExt_trans hext0 epncs
      have ht1_len : (tokActTbl m 1).length = tokStates m := by simp only [tokActTbl, List.length_map, List.length_range]
      have ht2_len : (tokActTbl m 2).length = tokStates m := by simp only [tokActTbl, List.length_map, List.length_range]
      have ht3_len : (tokActTbl m 3).length = tokStates m := by simp only [tokActTbl, List.length_map, List.length_range]
      have htr_len : (tokTransTbl m).length = tokStates m := by simp only [tokTransTbl, List.length_map, List.length_range]
      have he_mem' : ∀ e ∈ (rP.2, (rN.2, rC.2)) :: prev.2.2,
          e.1 < m + rS.1.length ∧ e.2.1 < m + rS.1.length ∧ e.2.2 < m + rS.1.length := by
        intro e he
        rcases List.mem_cons.mp he with rfl | hmem
        · exact ⟨uLt_ext (uExt_trans en (uExt_trans ec es)) lp, uLt_ext (uExt_trans ec es) ln, uLt_ext es lc⟩
        · obtain ⟨h1, h2, h3⟩ := he_mem e hmem
          exact ⟨uLt_ext epncs h1, uLt_ext epncs h2, uLt_ext epncs h3⟩
      have hstep_cnt : rS.1.length ≤ prev.1.length + fwdStepBnd :=
        uTokFwd_step_bound (ht1_len ▸ cp) (ht2_len ▸ cn) (ht3_len ▸ cc) (htr_len ▸ cs)
      have hprev_e_len : prev.2.2.length = t := he_len
      refine ⟨htot, ls_len, by dsimp only [tokFwdLoop, tokFwdStep, List.length_cons]; rw [hprev_e_len],
        ls_mem, he_mem', ?_, fun w hw hf_v ht_v => ?_⟩
      · change rS.1.length ≤ gs₀.length + (t + 1) * fwdStepBnd
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact Nat.le_trans hstep_cnt (Nat.add_le_add_right hcnt0 fwdStepBnd)
      · obtain ⟨hoh0, he0⟩ := hinv0 w hw hf_v ht_v
        have ht_wl : t < w.length := hw ▸ hk
        have hm_t : t ≤ m := Nat.le_of_lt hk
        obtain ⟨_, hph_le, hn_le, hcur_le, _, _, _, _⟩ := tokActFold_corresponds (w.take t)
        have htake_len : (w.take t).length = t := List.length_take_of_le (Nat.le_of_lt ht_wl)
        rw [htake_len] at hn_le hcur_le
        obtain ⟨hu_cur, hu_n, hu_ph⟩ :=
          packTok_unpack (m := m) hph_le (Nat.le_trans hn_le hm_t) (Nat.le_trans hcur_le hm_t)
        set as0 := (w.take t).foldl tokActFoldStep ((0, (0, 0)), [])
        set sCur := packTok m as0.1.1 as0.1.2.1 as0.1.2.2
        have hsCur_lt : sCur < tokStates m := packTok_lt m as0.1.1 as0.1.2.1 as0.1.2.2
        set bCur := w[t]'ht_wl
        have htake_succ : w.take (t + 1) = w.take t ++ [bCur] := List.take_succ_eq_append_getElem ht_wl
        have has_succ : (w.take (t + 1)).foldl tokActFoldStep ((0, (0, 0)), []) =
            tokActFoldStep as0 bCur := by
          rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hbw0 : wireVal (evalDAG w prev.1) t = bCur := by
          rw [evalDAG_prefix w prev.1 ht_wl]
          simp only [wireVal, List.getElem?_eq_getElem ht_wl, Option.getD_some, bCur]
        have hf0_v : wireVal (evalDAG w prev.1) fWire = false :=
          (hext0.preserves w hw fWire hf).trans hf_v
        have evalActCode (code : Nat) {gsA : List BGate} (hextA : ExtendsDAG m prev.1 gsA) :
            wireVal (evalDAG w (emitOneHotPred m fWire (tokActTbl m code) gsA prev.2.1 t).1)
              (emitOneHotPred m fWire (tokActTbl m code) gsA prev.2.1 t).2 =
            (tokAct as0.1.1 as0.1.2.1 as0.1.2.2 bCur == code) := by
          obtain ⟨_, _, _, hvA⟩ := emitOneHotPred_spec hextA.wf
            (uLt_ext hextA hf_p) (uLt_ext hextA ht_w) (uMem_ext hextA hs_mem) (tbl := tokActTbl m code)
          have htbl_c : (tokActTbl m code).length = tokStates m := by simp only [tokActTbl, List.length_map, List.length_range]
          have hohA : ∀ i < (tokActTbl m code).length,
              wireVal (evalDAG w gsA) (wireAt prev.2.1 fWire i) = decide (i = sCur) := by
            rw [htbl_c]; intro i hi
            exact (hextA.preserves w hw _ (uWireAt_lt hf_p hs_mem i)).trans (hoh0 i hi)
          rw [hvA w sCur hw ((hextA.preserves w hw fWire hf_p).trans hf0_v)
            (htbl_c ▸ hsCur_lt) hohA, (hextA.preserves w hw t ht_w).trans hbw0]
          set tblC := tokActTbl m code
          have hgetC : tblC[sCur]? =
              some (tokAct as0.1.1 as0.1.2.1 as0.1.2.2 false == code,
                    tokAct as0.1.1 as0.1.2.1 as0.1.2.2 true == code) := by
            simp only [tblC, tokActTbl, List.getElem?_map, List.getElem?_range hsCur_lt,
              Option.map_some, hu_cur, hu_n, hu_ph]
          rw [hgetC]; cases bCur <;> rfl
        have hoh_c : ∀ i < (tokTransTbl m).length,
            wireVal (evalDAG w rC.1) (wireAt prev.2.1 fWire i) = decide (i = sCur) := by
          rw [htr_len]; intro i hi
          exact (epnc.preserves w hw _ (uWireAt_lt hf_p hs_mem i)).trans (hoh0 i hi)
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · change wireVal (evalDAG w rS.1) (wireAt rS.2 fWire i) = _
          rw [has_succ, vs w sCur hw ((epnc.preserves w hw fWire hf_p).trans hf0_v)
            (htr_len ▸ hsCur_lt) hoh_c i hi, (epnc.preserves w hw t ht_w).trans hbw0]
          set trT := tokTransTbl m
          have hgetT : trT[sCur]? =
              some (tokTransEntry m sCur false, tokTransEntry m sCur true) := by
            simp only [trT, tokTransTbl, List.getElem?_map, List.getElem?_range hsCur_lt, Option.map_some]
          rw [hgetT]
          cases bCur <;> (simp only [Option.getD_some, tokTransEntry, tokActFoldStep, hu_cur, hu_n, hu_ph]; try rfl)
        · rw [has_succ]
          rcases j with _ | j
          · change wireVal (evalDAG w rS.1) rP.2 = _ ∧
              wireVal (evalDAG w rS.1) rN.2 = _ ∧
              wireVal (evalDAG w rS.1) rC.2 = _
            simp only [tokActFoldStep, List.getElem?_cons_zero, Option.getD_some]
            refine ⟨?_, ?_, ?_⟩
            · rw [(uExt_trans en (uExt_trans ec es)).preserves w hw rP.2 lp]
              exact evalActCode 1 (uExt_refl hext0.wf)
            · rw [(uExt_trans ec es).preserves w hw rN.2 ln]
              exact evalActCode 2 ep
            · rw [es.preserves w hw rC.2 lc]
              exact evalActCode 3 (uExt_trans ep en)
          · have hj_prev : j < t := by omega
            change wireVal (evalDAG w rS.1) ((prev.2.2[j]?).getD (fWire, (fWire, fWire))).1 = _ ∧
              wireVal (evalDAG w rS.1) ((prev.2.2[j]?).getD (fWire, (fWire, fWire))).2.1 = _ ∧
              wireVal (evalDAG w rS.1) ((prev.2.2[j]?).getD (fWire, (fWire, fWire))).2.2 = _
            simp only [tokActFoldStep, List.getElem?_cons_succ]
            have he_lt : ((prev.2.2[j]?).getD (fWire, (fWire, fWire))).1 < m + prev.1.length ∧
                ((prev.2.2[j]?).getD (fWire, (fWire, fWire))).2.1 < m + prev.1.length ∧
                ((prev.2.2[j]?).getD (fWire, (fWire, fWire))).2.2 < m + prev.1.length := by
              have hget : prev.2.2[j]? = some (prev.2.2[j]'(by omega)) :=
                List.getElem?_eq_getElem (by omega)
              simpa [hget] using he_mem _ (List.getElem_mem _)
            rw [epncs.preserves w hw _ he_lt.1, epncs.preserves w hw _ he_lt.2.1,
              epncs.preserves w hw _ he_lt.2.2]
            exact he0 j hj_prev

private theorem rpn_if_0 {α : Type} (a b c d : α) :
    (if (0 : Nat) == 1 then a else if (0 : Nat) == 2 then b else if (0 : Nat) == 3 then c else d) = d := rfl
private theorem rpn_if_1 {α : Type} (a b c d : α) :
    (if (1 : Nat) == 1 then a else if (1 : Nat) == 2 then b else if (1 : Nat) == 3 then c else d) = a := rfl
private theorem rpn_if_2 {α : Type} (a b c d : α) :
    (if (2 : Nat) == 1 then a else if (2 : Nat) == 2 then b else if (2 : Nat) == 3 then c else d) = b := rfl
private theorem rpn_if_3 {α : Type} (a b c d : α) :
    (if (3 : Nat) == 1 then a else if (3 : Nat) == 2 then b else if (3 : Nat) == 3 then c else d) = c := rfl

private theorem wireAt_rpnPush {m fWire s : Nat} {rpn0 : List Nat} (hs : s < m + 2) :
    wireAt (rpnPushWires m fWire rpn0) fWire s =
      if s = 0 then wireAt rpn0 fWire 0 else if s = 1 then fWire else wireAt rpn0 fWire (s - 1) := by
  simp only [wireAt, rpnPushWires, List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.getD_some]

private theorem wireAt_rpnNeg {m fWire wFN s : Nat} {rpn0 : List Nat} (hs : s < m + 2) :
    wireAt (rpnNegWires m fWire wFN rpn0) fWire s =
      if s = 0 then wFN else if s = 1 then fWire else wireAt rpn0 fWire s := by
  simp only [wireAt, rpnNegWires, List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.getD_some]

private theorem wireAt_rpnConj {m fWire wFC1 s : Nat} {rpn0 : List Nat} (hs : s < m + 2) :
    wireAt (rpnConjWires m fWire wFC1 rpn0) fWire s =
      if s = 0 then wFC1 else if s = 1 then fWire else if s = m + 1 then fWire else wireAt rpn0 fWire (s + 1) := by
  simp only [wireAt, rpnConjWires, List.getElem?_map, List.getElem?_range hs, Option.map_some, Option.getD_some]

private theorem rpn_push_onehot (s k : Nat) :
    (if s = 0 then decide (0 = k) else if s = 1 then false else decide (s - 1 = k)) =
      decide (s = if k = 0 then 0 else k + 1) := by
  rcases k with _ | k' <;> rcases s with _ | _ | s'
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · change decide (s' + 1 = k' + 1) = decide (s' + 2 = k' + 2)
    simp only [Nat.add_right_cancel_iff]

private theorem rpn_neg_onehot (s k : Nat) :
    (if s = 0 then (decide (0 = k) || decide (1 = k)) else if s = 1 then false else decide (s = k)) =
      decide (s = if k ≤ 1 then 0 else k) := by
  rcases k with _ | _ | k' <;> rcases s with _ | _ | s' <;> rfl

private theorem rpn_conj_onehot {m s k : Nat} (hk : k ≤ m + 1) :
    (if s = 0 then ((decide (0 = k) || decide (1 = k)) || decide (2 = k))
     else if s = 1 then false else if s = m + 1 then false else decide (s + 1 = k)) =
      decide (s = if k ≤ 2 then 0 else k - 1) := by
  rcases k with _ | _ | _ | k' <;> rcases s with _ | _ | s'
  · rfl
  · rfl
  · change (if s' + 2 = m + 1 then false else false) = false; split_ifs <;> rfl
  · rfl
  · rfl
  · change (if s' + 2 = m + 1 then false else false) = false; split_ifs <;> rfl
  · rfl
  · rfl
  · change (if s' + 2 = m + 1 then false else false) = false; split_ifs <;> rfl
  · rfl
  · rfl
  · change (if s' + 2 = m + 1 then false else decide (s' + 3 = k' + 3)) = decide (s' + 2 = k' + 2)
    split_ifs
    · exact (decide_eq_false (by omega)).symm
    · simp only [Nat.add_right_cancel_iff]

private theorem rpnBwdStep_core {m fWire wFN wFC1 wNot0 wAnd01 code : Nat} {vals0 valsA : Word}
    {rpn0 stk0 : List Nat} {rs0 : Bool × List Bool}
    (hs_lenB : stk0.length = m) (hcode_le : code ≤ 3) (hf_a_v : wireVal valsA fWire = false)
    (hrs0_wf : rs0.1 = false → rs0.2 = []) (hrs0_lt : rs0.2.length < m)
    (hoh_r0 : ∀ s < m + 2, wireVal vals0 (wireAt rpn0 fWire s) = decide (s = packRpn m rs0.1 rs0.2.length))
    (hstk_r0 : rs0.1 = true → ∀ i < m, wireVal vals0 (wireAt stk0 fWire i) = (rs0.2[i]?.getD false))
    (hpresR : ∀ s < m + 2, wireVal valsA (wireAt rpn0 fWire s) = wireVal vals0 (wireAt rpn0 fWire s))
    (hpresS : ∀ i < m, wireVal valsA (wireAt stk0 fWire i) = wireVal vals0 (wireAt stk0 fWire i))
    (hvFN_a : wireVal valsA wFN = (wireVal vals0 (wireAt rpn0 fWire 0) || wireVal vals0 (wireAt rpn0 fWire 1)))
    (hvFC1_a : wireVal valsA wFC1 =
      ((wireVal vals0 (wireAt rpn0 fWire 0) || wireVal vals0 (wireAt rpn0 fWire 1)) ||
        wireVal vals0 (wireAt rpn0 fWire 2)))
    (hvNot0_a : wireVal valsA wNot0 = !(wireVal vals0 (wireAt stk0 fWire 0)))
    (hvAnd_a : wireVal valsA wAnd01 = (wireVal vals0 (wireAt stk0 fWire 0) && wireVal vals0 (wireAt stk0 fWire 1))) :
    let rs1 := applyAct rs0 code
    (∀ s < m + 2,
      (if code == 1 then wireVal valsA (wireAt (rpnPushWires m fWire rpn0) fWire s)
       else if code == 2 then wireVal valsA (wireAt (rpnNegWires m fWire wFN rpn0) fWire s)
       else if code == 3 then wireVal valsA (wireAt (rpnConjWires m fWire wFC1 rpn0) fWire s)
       else wireVal vals0 (wireAt rpn0 fWire s)) = decide (s = packRpn m rs1.1 rs1.2.length)) ∧
    (rs1.1 = true → ∀ i < m,
      (if code == 1 then wireVal valsA (wireAt (stkPushWires m fWire stk0) fWire i)
       else if code == 2 then wireVal valsA (wireAt (stkNegWires m wNot0 stk0) fWire i)
       else if code == 3 then wireVal valsA (wireAt (stkConjWires m fWire wAnd01 stk0) fWire i)
       else wireVal vals0 (wireAt stk0 fWire i)) = (rs1.2[i]?.getD false)) := by
  set k := packRpn m rs0.1 rs0.2.length
  have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hrs0_lt
  have h0lt : 0 < m + 2 := Nat.zero_lt_succ _
  have h1lt : 1 < m + 2 := Nat.succ_lt_succ (Nat.zero_lt_succ _)
  have h2lt : 2 < m + 2 := Nat.add_lt_add_right hm0 2
  refine ⟨fun s hs => ?_, fun hok_next i hi => ?_⟩
  · match code with
    | 0 => rw [rpn_if_0, applyAct_zero hrs0_wf, hoh_r0 s hs]
    | 1 =>
        have hk1 : packRpn m (applyAct rs0 1).1 (applyAct rs0 1).2.length = if k = 0 then 0 else k + 1 := by
          rcases rs0 with ⟨_ | _, stk⟩
          · rfl
          · change min (stk.length + 1) m + 1 = if min stk.length m + 1 = 0 then 0 else min stk.length m + 1 + 1
            dsimp only at hrs0_lt
            rw [Nat.min_eq_left (Nat.le_of_lt hrs0_lt), Nat.min_eq_left hrs0_lt]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [rpn_if_1, wireAt_rpnPush hs, hk1, ← rpn_push_onehot s k]
        split_ifs with hs0 hs1
        · rw [hpresR 0 h0lt, hoh_r0 0 h0lt]
        · exact hf_a_v
        · have hsm1 : s - 1 < m + 2 := by omega
          rw [hpresR (s - 1) hsm1, hoh_r0 (s - 1) hsm1]
    | 2 =>
        have hk2 : packRpn m (applyAct rs0 2).1 (applyAct rs0 2).2.length = if k ≤ 1 then 0 else k := by
          rcases rs0 with ⟨_ | _, stk⟩
          · rfl
          · rcases stk with _ | ⟨b0, tl⟩
            · rfl
            · change min (tl.length + 1) m + 1 = if min (tl.length + 1) m + 1 ≤ 1 then 0 else min (tl.length + 1) m + 1
              dsimp only [List.length_cons] at hrs0_lt
              rw [Nat.min_eq_left (Nat.le_of_lt hrs0_lt)]
              simp only [show ¬(tl.length + 1 + 1 ≤ 1) by omega, ↓reduceIte]
        rw [rpn_if_2, wireAt_rpnNeg hs, hk2, ← rpn_neg_onehot s k]
        split_ifs with hs0 hs1
        · rw [hvFN_a, hoh_r0 0 h0lt, hoh_r0 1 h1lt]
        · exact hf_a_v
        · rw [hpresR s hs, hoh_r0 s hs]
    | 3 =>
        have hk_le : k ≤ m + 1 := by
          dsimp only [k, packRpn]; split_ifs
          · exact Nat.add_le_add_right (Nat.min_le_right _ _) 1
          · exact Nat.zero_le _
        have hk3 : packRpn m (applyAct rs0 3).1 (applyAct rs0 3).2.length = if k ≤ 2 then 0 else k - 1 := by
          rcases rs0 with ⟨_ | _, stk⟩
          · rfl
          · rcases stk with _ | ⟨b₁, _ | ⟨b₂, tl⟩⟩
            · rfl
            · change 0 = if min 1 m + 1 ≤ 2 then 0 else min 1 m + 1 - 1
              dsimp only [List.length_cons, List.length_nil] at hrs0_lt
              rw [Nat.min_eq_left (Nat.le_of_lt hrs0_lt)]; rfl
            · change min (tl.length + 1) m + 1 = if min (tl.length + 2) m + 1 ≤ 2 then 0 else min (tl.length + 2) m + 1 - 1
              dsimp only [List.length_cons] at hrs0_lt
              rw [Nat.min_eq_left (Nat.le_of_lt hrs0_lt), Nat.min_eq_left (by omega : tl.length + 1 ≤ m)]
              simp only [show ¬(tl.length + 2 + 1 ≤ 2) by omega, ↓reduceIte, Nat.add_sub_cancel]
        rw [rpn_if_3, wireAt_rpnConj hs, hk3, ← rpn_conj_onehot hk_le]
        split_ifs with hs0 hs1 hsm
        · rw [hvFC1_a, hoh_r0 0 h0lt, hoh_r0 1 h1lt, hoh_r0 2 h2lt]
        · exact hf_a_v
        · exact hf_a_v
        · have hsp1 : s + 1 < m + 2 := by omega
          rw [hpresR (s + 1) hsp1, hoh_r0 (s + 1) hsp1]
    | _ + 4 => omega
  · obtain ⟨stk, hrs0_eq⟩ : ∃ stk, rs0 = (true, stk) := by
      rcases rs0 with ⟨_ | _, s⟩
      · cases hok_next
      · exact ⟨s, rfl⟩
    subst hrs0_eq; dsimp only at hrs0_lt
    match code with
    | 0 => rw [rpn_if_0]; rw [applyAct_zero hrs0_wf] at hok_next ⊢; exact hstk_r0 hok_next i hi
    | 1 =>
        rw [rpn_if_1]
        rcases i with _ | i
        · simp only [wireAt, stkPushWires, List.getElem?_take_of_lt hi, List.getElem?_cons_zero, Option.getD_some, hf_a_v]; rfl
        · rw [show wireAt (stkPushWires m fWire stk0) fWire (i + 1) = wireAt stk0 fWire i from by
              simp only [wireAt, stkPushWires, List.getElem?_take_of_lt hi, List.getElem?_cons_succ],
            hpresS i (Nat.lt_of_succ_lt hi)]
          exact hstk_r0 rfl i (Nat.lt_of_succ_lt hi)
    | 2 =>
        rw [rpn_if_2]; rcases stk with _ | ⟨b0, tl⟩
        · cases hok_next
        · rcases i with _ | i
          · simp only [wireAt, stkNegWires, List.getElem?_take_of_lt hi, List.getElem?_cons_zero, Option.getD_some]
            rw [hvNot0_a, hstk_r0 rfl 0 hi]; rfl
          · rw [show wireAt (stkNegWires m wNot0 stk0) fWire (i + 1) = wireAt stk0 fWire (i + 1) from by
                simp only [wireAt, stkNegWires, List.getElem?_take_of_lt hi, List.getElem?_cons_succ, tail_getElem?],
              hpresS (i + 1) hi, hstk_r0 rfl (i + 1) hi]; rfl
    | 3 =>
        rw [rpn_if_3]; rcases stk with _ | ⟨b₁, _ | ⟨b₂, tl⟩⟩
        · cases hok_next
        · cases hok_next
        · dsimp only [List.length_cons] at hrs0_lt
          rcases i with _ | i
          · simp only [wireAt, stkConjWires, List.getElem?_take_of_lt hi, List.getElem?_cons_zero, Option.getD_some]
            rw [hvAnd_a, hstk_r0 rfl 0 hi, hstk_r0 rfl 1 (by omega)]; rfl
          · by_cases hi2 : i + 2 < m
            · have hi_tl : i < stk0.tail.tail.length := by simp only [List.length_tail, hs_lenB]; omega
              rw [show wireAt (stkConjWires m fWire wAnd01 stk0) fWire (i + 1) = wireAt stk0 fWire (i + 2) from by
                  simp only [wireAt, stkConjWires, List.getElem?_take_of_lt hi, List.getElem?_cons_succ,
                    List.getElem?_append_left hi_tl, tail_getElem?],
                hpresS (i + 2) hi2, hstk_r0 rfl (i + 2) hi2]; rfl
            · have hle_t : stk0.tail.tail.length ≤ i := by simp only [List.length_tail, hs_lenB]; omega
              have hsub : i - stk0.tail.tail.length = 0 := by simp only [List.length_tail, hs_lenB]; omega
              rw [show wireAt (stkConjWires m fWire wAnd01 stk0) fWire (i + 1) = fWire from by
                  simp only [wireAt, stkConjWires, List.getElem?_take_of_lt hi, List.getElem?_cons_succ,
                    List.getElem?_append_right hle_t, hsub, List.getElem?_cons_zero, Option.getD_some],
                hf_a_v]
              change false = tl[i]?.getD false
              rw [List.getElem?_eq_none (by omega : tl.length ≤ i)]; rfl
    | _ + 4 => omega

private theorem uRpnStep_len_bound {p a b c d e f g h i j m : Nat}
    (h1 : a = p + 4) (h2 : b = a + 1) (h3 : c = b + 4) (h4 : d = c + 1)
    (h5 : e ≤ d + 7 * (m + 2)) (h6 : f ≤ e + 7 * m)
    (h7 : g ≤ f + 7 * (m + 2)) (h8 : h ≤ g + 7 * m)
    (h9 : i ≤ h + 7 * (m + 2)) (h10 : j ≤ i + 7 * m) :
    j ≤ p + 52 * (m + 1) := by omega

private theorem rpnBwdStep_spec {m fWire : Nat}
    {revE : List (Nat × (Nat × Nat))} {j : Nat}
    {prev : List BGate × (List Nat × List Nat)}
    (hwf_prev : wfDAG m prev.1)
    (hf_b : fWire < m + prev.1.length)
    (_hr_len : prev.2.1.length = m + 2)
    (hs_lenB : prev.2.2.length = m)
    (hr_mem : ∀ u ∈ prev.2.1, u < m + prev.1.length)
    (hs_memB : ∀ u ∈ prev.2.2, u < m + prev.1.length)
    (hej_lt :
      let ej := (revE[j]?).getD (fWire, (fWire, fWire))
      ej.1 < m + prev.1.length ∧ ej.2.1 < m + prev.1.length ∧ ej.2.2 < m + prev.1.length) :
    let next := rpnBwdStep m fWire revE j prev
    ExtendsDAG m prev.1 next.1 ∧
      next.2.1.length = m + 2 ∧ next.2.2.length = m ∧
      (∀ u ∈ next.2.1, u < m + next.1.length) ∧
      (∀ u ∈ next.2.2, u < m + next.1.length) ∧
      next.1.length ≤ prev.1.length + 52 * (m + 1) ∧
      ∀ (w : Word) (code : Nat) (rs0 : Bool × List Bool),
        w.length = m → code ≤ 3 →
        wireVal (evalDAG w prev.1) fWire = false →
        (rs0.1 = false → rs0.2 = []) →
        rs0.2.length < m →
        wireVal (evalDAG w prev.1) ((revE[j]?).getD (fWire, (fWire, fWire))).1 = (code == 1) →
        wireVal (evalDAG w prev.1) ((revE[j]?).getD (fWire, (fWire, fWire))).2.1 = (code == 2) →
        wireVal (evalDAG w prev.1) ((revE[j]?).getD (fWire, (fWire, fWire))).2.2 = (code == 3) →
        (∀ s < m + 2, wireVal (evalDAG w prev.1) (wireAt prev.2.1 fWire s) =
          decide (s = packRpn m rs0.1 rs0.2.length)) →
        (rs0.1 = true → ∀ i < m, wireVal (evalDAG w prev.1) (wireAt prev.2.2 fWire i) =
          (rs0.2[i]?.getD false)) →
        let rs1 := applyAct rs0 code
        (∀ s < m + 2, wireVal (evalDAG w next.1) (wireAt next.2.1 fWire s) =
          decide (s = packRpn m rs1.1 rs1.2.length)) ∧
        (rs1.1 = true → ∀ i < m, wireVal (evalDAG w next.1) (wireAt next.2.2 fWire i) =
          (rs1.2[i]?.getD false)) := by
  set ej := (revE[j]?).getD (fWire, (fWire, fWire))
  obtain ⟨eFN, lFN, cFN, vFN⟩ := uEmitOr_spec hwf_prev
    (uWireAt_lt hf_b hr_mem 0) (uWireAt_lt hf_b hr_mem 1)
  set rFN := emitOr m prev.1 (wireAt prev.2.1 fWire 0) (wireAt prev.2.1 fWire 1)
  obtain ⟨eNot0, lNot0, cNot0, vNot0⟩ := uEmitNot_spec eFN.wf (uLt_ext eFN (uWireAt_lt hf_b hs_memB 0))
  set rNot0 := emitNot m rFN.1 (wireAt prev.2.2 fWire 0)
  obtain ⟨eFC1, lFC1, cFC1, vFC1⟩ :=
    uEmitOr_spec eNot0.wf (uLt_ext eNot0 lFN) (uLt_ext (uExt_trans eFN eNot0) (uWireAt_lt hf_b hr_mem 2))
  set rFC1 := emitOr m rNot0.1 rFN.2 (wireAt prev.2.1 fWire 2)
  have ePre3 := uExt_trans eFN (uExt_trans eNot0 eFC1)
  obtain ⟨eAnd, lAnd, cAnd, vAnd⟩ :=
    uEmitAnd_spec eFC1.wf (uLt_ext ePre3 (uWireAt_lt hf_b hs_memB 0)) (uLt_ext ePre3 (uWireAt_lt hf_b hs_memB 1))
  set rAnd01 := emitAnd m rFC1.1 (wireAt prev.2.2 fWire 0) (wireAt prev.2.2 fWire 1)
  have ePre := uExt_trans ePre3 eAnd
  have hf_a := uLt_ext ePre hf_b
  have hr_a := uMem_ext ePre hr_mem
  have hs_a := uMem_ext ePre hs_memB
  have lFC1_a := uLt_ext eAnd lFC1
  have lFN_a := uLt_ext (uExt_trans eNot0 (uExt_trans eFC1 eAnd)) lFN
  have lNot0_a := uLt_ext (uExt_trans eFC1 eAnd) lNot0
  have hconjR_mem : ∀ u ∈ rpnConjWires m fWire rFC1.2 prev.2.1, u < m + rAnd01.1.length := by
    simp only [rpnConjWires, List.mem_map, List.mem_range]; rintro _ ⟨s, _, rfl⟩
    split_ifs <;> first | exact lFC1_a | exact hf_a | exact uWireAt_lt hf_a hr_a (s + 1)
  have hconjS_mem : ∀ u ∈ stkConjWires m fWire rAnd01.2 prev.2.2, u < m + rAnd01.1.length := by
    intro u hu
    have hmem := List.mem_of_mem_take hu
    rcases List.mem_cons.mp hmem with rfl | hrest
    · exact lAnd
    · rcases List.mem_append.mp hrest with htt | hsing
      · exact hs_a u (List.mem_of_mem_tail (List.mem_of_mem_tail htt))
      · obtain rfl := List.mem_singleton.mp hsing; exact hf_a
  have hnegR_mem : ∀ u ∈ rpnNegWires m fWire rFN.2 prev.2.1, u < m + rAnd01.1.length := by
    simp only [rpnNegWires, List.mem_map, List.mem_range]; rintro _ ⟨s, _, rfl⟩
    split_ifs <;> first | exact lFN_a | exact hf_a | exact uWireAt_lt hf_a hr_a s
  have hnegS_mem : ∀ u ∈ stkNegWires m rNot0.2 prev.2.2, u < m + rAnd01.1.length := by
    intro u hu
    rcases List.mem_cons.mp (List.mem_of_mem_take hu) with rfl | htl
    · exact lNot0_a
    · exact hs_a u (List.mem_of_mem_tail htl)
  have hpushR_mem : ∀ u ∈ rpnPushWires m fWire prev.2.1, u < m + rAnd01.1.length := by
    simp only [rpnPushWires, List.mem_map, List.mem_range]; rintro _ ⟨s, _, rfl⟩
    split_ifs <;> first | exact uWireAt_lt hf_a hr_a _ | exact hf_a
  have hpushS_mem : ∀ u ∈ stkPushWires m fWire prev.2.2, u < m + rAnd01.1.length := by
    intro u hu
    rcases List.mem_cons.mp (List.mem_of_mem_take hu) with rfl | hmem
    · exact hf_a
    · exact hs_a u hmem
  have hwConj_a := uLt_ext ePre hej_lt.2.2
  obtain ⟨em1R, lm1R, mm1R, cm1R, vm1R⟩ :=
    emitMuxVec_spec eAnd.wf hf_a hwConj_a hconjR_mem hr_a (W := m + 2)
  set m1R := emitMuxVec m fWire ej.2.2 (rpnConjWires m fWire rFC1.2 prev.2.1) prev.2.1 rAnd01.1 (m + 2)
  have hf_m1R := uLt_ext em1R hf_a
  obtain ⟨em1S, lm1S, mm1S, cm1S, vm1S⟩ := emitMuxVec_spec em1R.wf
    hf_m1R (uLt_ext em1R hwConj_a) (uMem_ext em1R hconjS_mem) (uMem_ext em1R hs_a) (W := m)
  set m1S := emitMuxVec m fWire ej.2.2 (stkConjWires m fWire rAnd01.2 prev.2.2) prev.2.2 m1R.1 m
  have e1 := uExt_trans em1R em1S
  have hf_m1S := uLt_ext e1 hf_a
  have hwNeg_1 := uLt_ext (uExt_trans ePre e1) hej_lt.2.1
  obtain ⟨em2R, lm2R, mm2R, cm2R, vm2R⟩ := emitMuxVec_spec em1S.wf
    hf_m1S hwNeg_1 (uMem_ext e1 hnegR_mem) (uMem_ext em1S mm1R) (W := m + 2)
  set m2R := emitMuxVec m fWire ej.2.1 (rpnNegWires m fWire rFN.2 prev.2.1) m1R.2 m1S.1 (m + 2)
  have e1_2R := uExt_trans e1 em2R
  have hf_m2R := uLt_ext e1_2R hf_a
  obtain ⟨em2S, lm2S, mm2S, cm2S, vm2S⟩ := emitMuxVec_spec em2R.wf
    hf_m2R (uLt_ext em2R hwNeg_1) (uMem_ext e1_2R hnegS_mem) (uMem_ext em2R mm1S) (W := m)
  set m2S := emitMuxVec m fWire ej.2.1 (stkNegWires m rNot0.2 prev.2.2) m1S.2 m2R.1 m
  have e2 := uExt_trans e1 (uExt_trans em2R em2S)
  have hf_m2S := uLt_ext e2 hf_a
  have hwPush_2 := uLt_ext (uExt_trans ePre e2) hej_lt.1
  obtain ⟨em3R, lm3R, mm3R, cm3R, vm3R⟩ := emitMuxVec_spec em2S.wf
    hf_m2S hwPush_2 (uMem_ext e2 hpushR_mem) (uMem_ext em2S mm2R) (W := m + 2)
  set m3R := emitMuxVec m fWire ej.1 (rpnPushWires m fWire prev.2.1) m2R.2 m2S.1 (m + 2)
  have e2_3R := uExt_trans e2 em3R
  have hf_m3R := uLt_ext e2_3R hf_a
  obtain ⟨em3S, lm3S, mm3S, cm3S, vm3S⟩ := emitMuxVec_spec em3R.wf
    hf_m3R (uLt_ext em3R hwPush_2) (uMem_ext e2_3R hpushS_mem) (uMem_ext em3R mm2S) (W := m)
  set m3S := emitMuxVec m fWire ej.1 (stkPushWires m fWire prev.2.2) m2S.2 m3R.1 m
  have eAll := uExt_trans ePre (uExt_trans e2 (uExt_trans em3R em3S))
  refine ⟨eAll, lm3R, lm3S, uMem_ext em3S mm3R, mm3S,
    uRpnStep_len_bound cFN cNot0 cFC1 cAnd cm1R cm1S cm2R cm2S cm3R cm3S,
    fun w code rs0 hw hcode_le hf_prev_v hrs0_wf hrs0_lt hp_code hn_code hc_code hoh_r0 hstk_r0 => ?_⟩
  · have hp_v2 : wireVal (evalDAG w m2S.1) ej.1 = (code == 1) :=
      ((uExt_trans ePre e2).preserves w hw ej.1 hej_lt.1).trans hp_code
    have hp_v3 : wireVal (evalDAG w m3R.1) ej.1 = (code == 1) :=
      (em3R.preserves w hw ej.1 hwPush_2).trans hp_v2
    have hn_v1 : wireVal (evalDAG w m1S.1) ej.2.1 = (code == 2) :=
      ((uExt_trans ePre e1).preserves w hw ej.2.1 hej_lt.2.1).trans hn_code
    have hn_v2 : wireVal (evalDAG w m2R.1) ej.2.1 = (code == 2) :=
      (em2R.preserves w hw ej.2.1 hwNeg_1).trans hn_v1
    have hc_v0 : wireVal (evalDAG w rAnd01.1) ej.2.2 = (code == 3) :=
      (ePre.preserves w hw ej.2.2 hej_lt.2.2).trans hc_code
    have hc_v1 : wireVal (evalDAG w m1R.1) ej.2.2 = (code == 3) :=
      (em1R.preserves w hw ej.2.2 hwConj_a).trans hc_v0
    have hvFN_a : wireVal (evalDAG w rAnd01.1) rFN.2 =
        (wireVal (evalDAG w prev.1) (wireAt prev.2.1 fWire 0) ||
         wireVal (evalDAG w prev.1) (wireAt prev.2.1 fWire 1)) := by
      rw [(uExt_trans eNot0 (uExt_trans eFC1 eAnd)).preserves w hw rFN.2 lFN, vFN w hw]
    have hvNot0_a : wireVal (evalDAG w rAnd01.1) rNot0.2 =
        !(wireVal (evalDAG w prev.1) (wireAt prev.2.2 fWire 0)) := by
      rw [(uExt_trans eFC1 eAnd).preserves w hw rNot0.2 lNot0, vNot0 w hw,
        eFN.preserves w hw _ (uWireAt_lt hf_b hs_memB 0)]
    have hvFC1_a : wireVal (evalDAG w rAnd01.1) rFC1.2 =
        ((wireVal (evalDAG w prev.1) (wireAt prev.2.1 fWire 0) ||
          wireVal (evalDAG w prev.1) (wireAt prev.2.1 fWire 1)) ||
         wireVal (evalDAG w prev.1) (wireAt prev.2.1 fWire 2)) := by
      rw [eAnd.preserves w hw rFC1.2 lFC1, vFC1 w hw,
        eNot0.preserves w hw rFN.2 lFN, vFN w hw,
        (uExt_trans eFN eNot0).preserves w hw _ (uWireAt_lt hf_b hr_mem 2)]
    have hvAnd_a : wireVal (evalDAG w rAnd01.1) rAnd01.2 =
        (wireVal (evalDAG w prev.1) (wireAt prev.2.2 fWire 0) &&
         wireVal (evalDAG w prev.1) (wireAt prev.2.2 fWire 1)) := by
      rw [vAnd w hw, ePre3.preserves w hw _ (uWireAt_lt hf_b hs_memB 0),
        ePre3.preserves w hw _ (uWireAt_lt hf_b hs_memB 1)]
    have hmuxR : ∀ s < m + 2,
        wireVal (evalDAG w m3S.1) (wireAt m3R.2 fWire s) =
          if code == 1 then
            wireVal (evalDAG w rAnd01.1) (wireAt (rpnPushWires m fWire prev.2.1) fWire s)
          else if code == 2 then
            wireVal (evalDAG w rAnd01.1) (wireAt (rpnNegWires m fWire rFN.2 prev.2.1) fWire s)
          else if code == 3 then
            wireVal (evalDAG w rAnd01.1) (wireAt (rpnConjWires m fWire rFC1.2 prev.2.1) fWire s)
          else wireVal (evalDAG w prev.1) (wireAt prev.2.1 fWire s) := by
      intro s hs
      rw [em3S.preserves w hw _ (uWireAt_lt hf_m3R mm3R s),
        vm3R w hw s hs fWire, hp_v2,
        e2.preserves w hw _ (uWireAt_lt hf_a hpushR_mem s),
        em2S.preserves w hw _ (uWireAt_lt hf_m2R mm2R s),
        vm2R w hw s hs fWire, hn_v1,
        e1.preserves w hw _ (uWireAt_lt hf_a hnegR_mem s),
        em1S.preserves w hw _ (uWireAt_lt hf_m1R mm1R s),
        vm1R w hw s hs fWire, hc_v0,
        ePre.preserves w hw _ (uWireAt_lt hf_b hr_mem s)]
    have hmuxS : ∀ i < m,
        wireVal (evalDAG w m3S.1) (wireAt m3S.2 fWire i) =
          if code == 1 then
            wireVal (evalDAG w rAnd01.1) (wireAt (stkPushWires m fWire prev.2.2) fWire i)
          else if code == 2 then
            wireVal (evalDAG w rAnd01.1) (wireAt (stkNegWires m rNot0.2 prev.2.2) fWire i)
          else if code == 3 then
            wireVal (evalDAG w rAnd01.1) (wireAt (stkConjWires m fWire rAnd01.2 prev.2.2) fWire i)
          else wireVal (evalDAG w prev.1) (wireAt prev.2.2 fWire i) := by
      intro i hi
      rw [vm3S w hw i hi fWire, hp_v3,
        e2_3R.preserves w hw _ (uWireAt_lt hf_a hpushS_mem i),
        em3R.preserves w hw _ (uWireAt_lt hf_m2S mm2S i),
        vm2S w hw i hi fWire, hn_v2,
        e1_2R.preserves w hw _ (uWireAt_lt hf_a hnegS_mem i),
        em2R.preserves w hw _ (uWireAt_lt hf_m1S mm1S i),
        vm1S w hw i hi fWire, hc_v1,
        em1R.preserves w hw _ (uWireAt_lt hf_a hconjS_mem i),
        (uExt_trans ePre em1R).preserves w hw _ (uWireAt_lt hf_b hs_memB i)]
    have hf_a_v : wireVal (evalDAG w rAnd01.1) fWire = false :=
      (ePre.preserves w hw fWire hf_b).trans hf_prev_v
    have hcore := rpnBwdStep_core hs_lenB hcode_le hf_a_v hrs0_wf hrs0_lt hoh_r0 hstk_r0
      (fun s' _ => ePre.preserves w hw _ (uWireAt_lt hf_b hr_mem s'))
      (fun i' _ => ePre.preserves w hw _ (uWireAt_lt hf_b hs_memB i'))
      hvFN_a hvFC1_a hvNot0_a hvAnd_a
    exact ⟨fun s hs => by change wireVal (evalDAG w m3S.1) (wireAt m3R.2 fWire s) = _; rw [hmuxR s hs]; exact hcore.1 s hs,
      fun hok i hi => by change wireVal (evalDAG w m3S.1) (wireAt m3S.2 fWire i) = _; rw [hmuxS i hi]; exact hcore.2 hok i hi⟩

private theorem rpnBwdLoop_spec {m fWire tWire : Nat} {gs₀ gsP : List BGate}
    {revE : List (Nat × (Nat × Nat))}
    (hextP : ExtendsDAG m gs₀ gsP)
    (hf : fWire < m + gs₀.length) (ht : tWire < m + gs₀.length)
    (hrev_len : revE.length = m)
    (hrev_mem : ∀ e ∈ revE, e.1 < m + gsP.length ∧ e.2.1 < m + gsP.length ∧ e.2.2 < m + gsP.length)
    (hrev_eval : ∀ w : Word, w.length = m →
      wireVal (evalDAG w gs₀) fWire = false →
      wireVal (evalDAG w gs₀) tWire = true →
      ∀ j < m,
        let e := (revE[j]?).getD (fWire, (fWire, fWire))
        let code := ((w.foldl tokActFoldStep ((0, (0, 0)), [])).2[j]?).getD 0
        wireVal (evalDAG w gsP) e.1 = (code == 1) ∧
          wireVal (evalDAG w gsP) e.2.1 = (code == 2) ∧
          wireVal (evalDAG w gsP) e.2.2 = (code == 3)) :
    let rpnW0 := fWire :: tWire :: List.replicate m fWire
    let stkW0 := List.replicate m fWire
    ∀ k ≤ m,
      let st := rpnBwdLoop m fWire revE (gsP, (rpnW0, stkW0)) k
      ExtendsDAG m gsP st.1 ∧
        st.2.1.length = m + 2 ∧ st.2.2.length = m ∧
        (∀ u ∈ st.2.1, u < m + st.1.length) ∧
        (∀ u ∈ st.2.2, u < m + st.1.length) ∧
        st.1.length ≤ gsP.length + k * (52 * (m + 1)) ∧
        ∀ w : Word, w.length = m →
          wireVal (evalDAG w gs₀) fWire = false →
          wireVal (evalDAG w gs₀) tWire = true →
          let acts := (w.foldl tokActFoldStep ((0, (0, 0)), [])).2
          let rs := (acts.take k).foldl applyAct (true, [])
          (∀ s < m + 2, wireVal (evalDAG w st.1) (wireAt st.2.1 fWire s) =
            decide (s = packRpn m rs.1 rs.2.length)) ∧
          (rs.1 = true → ∀ i < m,
            wireVal (evalDAG w st.1) (wireAt st.2.2 fWire i) = (rs.2[i]?.getD false)) := by
  intro rpnW0 stkW0 k hk
  have hf_P := uLt_ext hextP hf; have ht_P := uLt_ext hextP ht
  have hrpnW0_mem : ∀ u ∈ rpnW0, u < m + gsP.length := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h1
    · exact hf_P
    · rcases List.mem_cons.mp h1 with rfl | hrep
      · exact ht_P
      · obtain ⟨_, rfl⟩ := List.mem_replicate.mp hrep; exact hf_P
  have hstkW0_mem : ∀ u ∈ stkW0, u < m + gsP.length := by
    intro u hu; obtain ⟨_, rfl⟩ := List.mem_replicate.mp hu; exact hf_P
  induction k with
  | zero =>
      dsimp only [rpnBwdLoop]
      refine ⟨uExt_refl hextP.wf, by simp only [rpnW0, List.length_cons, List.length_replicate],
        by simp only [stkW0, List.length_replicate], hrpnW0_mem, hstkW0_mem,
        Nat.le_add_right _ _, fun w hw hf_v ht_v => ?_⟩
      have hf_p1 : wireVal (evalDAG w gsP) fWire = false :=
        (hextP.preserves w hw fWire hf).trans hf_v
      have ht_p1 : wireVal (evalDAG w gsP) tWire = true :=
        (hextP.preserves w hw tWire ht).trans ht_v
      refine ⟨fun s hs => ?_, fun _ i hi => ?_⟩
      · rcases s with _ | _ | s
        · simp only [rpnW0, wireAt, List.getElem?_cons_zero, Option.getD_some, hf_p1, packRpn, List.take_zero,
            List.foldl_nil, List.length_nil, Nat.zero_min]; rfl
        · simp only [rpnW0, wireAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, ht_p1,
            packRpn, List.take_zero, List.foldl_nil, List.length_nil, Nat.zero_min]; rfl
        · have hs' : s < m := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hs)
          simp only [rpnW0, wireAt, List.getElem?_cons_succ, List.getElem?_replicate, hs', ↓reduceIte,
            Option.getD_some, hf_p1, packRpn, List.take_zero, List.foldl_nil, List.length_nil, Nat.zero_min]; rfl
      · simp only [stkW0, wireAt, List.getElem?_replicate, hi, ↓reduceIte, Option.getD_some, hf_p1,
          List.take_zero, List.foldl_nil]; rfl
  | succ j ih =>
      obtain ⟨hextB, hr_len, hs_lenB, hr_mem, hs_memB, hcntB, hinvB⟩ := ih (Nat.le_of_lt hk)
      set prev := rpnBwdLoop m fWire revE (gsP, (rpnW0, stkW0)) j
      have hf_b := uLt_ext hextB hf_P
      have hj_lt : j < revE.length := by omega
      have hej_P : ((revE[j]?).getD (fWire, (fWire, fWire))).1 < m + gsP.length ∧
          ((revE[j]?).getD (fWire, (fWire, fWire))).2.1 < m + gsP.length ∧
          ((revE[j]?).getD (fWire, (fWire, fWire))).2.2 < m + gsP.length := by
        rw [List.getElem?_eq_getElem hj_lt]; exact hrev_mem _ (List.getElem_mem hj_lt)
      have hej_lt :
          let ej := (revE[j]?).getD (fWire, (fWire, fWire))
          ej.1 < m + prev.1.length ∧ ej.2.1 < m + prev.1.length ∧ ej.2.2 < m + prev.1.length :=
        ⟨uLt_ext hextB hej_P.1, uLt_ext hextB hej_P.2.1, uLt_ext hextB hej_P.2.2⟩
      obtain ⟨eStep, lr_s, ls_s, hr_s, hs_s, hcnt_s, hwf_s⟩ :=
        rpnBwdStep_spec hextB.wf hf_b hr_len hs_lenB hr_mem hs_memB hej_lt
      refine ⟨uExt_trans hextB eStep, lr_s, ls_s, hr_s, hs_s, ?_, fun w hw hf_v ht_v => ?_⟩
      · change (rpnBwdStep m fWire revE j prev).1.length ≤ gsP.length + (j + 1) * (52 * (m + 1))
        rw [Nat.succ_mul, ← Nat.add_assoc]
        exact Nat.le_trans hcnt_s (Nat.add_le_add_right hcntB (52 * (m + 1)))
      · obtain ⟨hoh_r0, hstk_r0⟩ := hinvB w hw hf_v ht_v
        obtain ⟨_, _, _, _, hacts_len, hacts_le, _, _⟩ := tokActFold_corresponds w
        set acts := (w.foldl tokActFoldStep ((0, (0, 0)), [])).2
        have hj_acts : j < acts.length := by rw [hacts_len, hw]; exact hk
        set code := acts[j]
        have hcode_le : code ≤ 3 := hacts_le code (List.getElem_mem hj_acts)
        obtain ⟨hrs0_wf, hrs0_len⟩ := foldl_applyAct_inv (acts.take j)
        have htake_j_len : (acts.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj_acts)
        rw [htake_j_len] at hrs0_len
        have hrs0_lt : ((acts.take j).foldl applyAct (true, [])).2.length < m := Nat.lt_of_le_of_lt hrs0_len hk
        have hrs_succ : (acts.take (j + 1)).foldl applyAct (true, []) =
            applyAct ((acts.take j).foldl applyAct (true, [])) code := by
          rw [List.take_succ_eq_append_getElem hj_acts, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨hp_P, hn_P, hc_P⟩ := hrev_eval w hw hf_v ht_v j hk
        have hacts_get : (acts[j]?).getD 0 = code := by
          simp only [List.getElem?_eq_getElem hj_acts, Option.getD_some, code]
        rw [hacts_get] at hp_P hn_P hc_P
        have hf_prev_v : wireVal (evalDAG w prev.1) fWire = false :=
          ((uExt_trans hextP hextB).preserves w hw fWire hf).trans hf_v
        have hp_prev : wireVal (evalDAG w prev.1) ((revE[j]?).getD (fWire, (fWire, fWire))).1 =
            (code == 1) := (hextB.preserves w hw _ hej_P.1).trans hp_P
        have hn_prev : wireVal (evalDAG w prev.1) ((revE[j]?).getD (fWire, (fWire, fWire))).2.1 =
            (code == 2) := (hextB.preserves w hw _ hej_P.2.1).trans hn_P
        have hc_prev : wireVal (evalDAG w prev.1) ((revE[j]?).getD (fWire, (fWire, fWire))).2.2 =
            (code == 3) := (hextB.preserves w hw _ hej_P.2.2).trans hc_P
        dsimp only [rpnBwdLoop]
        rw [hrs_succ]
        exact hwf_s w code _ hw hcode_le hf_prev_v hrs0_wf hrs0_lt
          hp_prev hn_prev hc_prev hoh_r0 hstk_r0

attribute [irreducible] tokFwdLoop rpnBwdLoop

private theorem uEvalZero_len_bound {m g f p b v : Nat}
    (hf : f ≤ g + m * (770 * (m + 1) ^ 4))
    (hp : p ≤ f + 11 * tokStates m)
    (hb : b ≤ p + m * (52 * (m + 1)))
    (hv : v = b + 1) :
    v ≤ g + 950 * (m + 1) ^ 5 := by
  have hts : tokStates m = 7 * (m + 1) ^ 2 := by dsimp only [tokStates, tokCap]; rw [Nat.pow_two]
  have hp5 : 1 ≤ (m + 1) ^ 5 := Nat.one_le_pow 5 (m + 1) (Nat.succ_pos m)
  have h25 : (m + 1) ^ 2 ≤ (m + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos m) (Nat.le_add_right 2 3)
  have h1 : m * (770 * (m + 1) ^ 4) ≤ 770 * (m + 1) ^ 5 := by
    have := Nat.mul_le_mul_right (770 * (m + 1) ^ 4) (Nat.le_succ m)
    rwa [Nat.mul_left_comm (m + 1), ← Nat.pow_succ'] at this
  have h2 : 11 * tokStates m = 77 * (m + 1) ^ 2 := by rw [hts]; omega
  have h3 : m * (52 * (m + 1)) ≤ 52 * (m + 1) ^ 2 := by
    have := Nat.mul_le_mul_right (52 * (m + 1)) (Nat.le_succ m)
    rwa [Nat.mul_left_comm (m + 1), ← Nat.pow_two] at this
  omega

/-- Correctness and polynomial gate bound for `evalZeroDAG`: computes `(isValid, evalAllFalse)` matching `decodeFormula` and `Formula.eval` on every `m`-bit word. -/
theorem evalZeroDAG_spec {m fWire tWire : Nat} {gs₀ : List BGate}
    (hwf₀ : wfDAG m gs₀) (hf : fWire < m + gs₀.length) (ht : tWire < m + gs₀.length) :
    let res := evalZeroDAG m fWire tWire gs₀
    ExtendsDAG m gs₀ res.1 ∧
      res.2.1 < m + res.1.length ∧ res.2.2 < m + res.1.length ∧
      res.1.length ≤ gs₀.length + 950 * (m + 1) ^ 5 ∧
      ∀ w : Word, w.length = m →
        wireVal (evalDAG w gs₀) fWire = false →
        wireVal (evalDAG w gs₀) tWire = true →
        wireVal (evalDAG w res.1) res.2.1 = (evalFormulaNat w 0).isSome ∧
          (∀ b0 : Bool, evalFormulaNat w 0 = some b0 →
            wireVal (evalDAG w res.1) res.2.2 = b0) := by
  set sW0 := tWire :: List.replicate (tokStates m - 1) fWire
  obtain ⟨hext_fwd, hs_len_m, he_len_m, hs_mem_m, he_mem_m, hcnt_fwd, hinv_fwd⟩ :=
    tokFwdLoop_spec hwf₀ hf ht m (Nat.le_refl m)
  set fwd := tokFwdLoop m fWire (gs₀, (sW0, [])) m
  have hf_fwd := uLt_ext hext_fwd hf
  obtain ⟨eph1, lph1, cph1, vph1⟩ :=
    emitOneHotPred_spec hext_fwd.wf hf_fwd hf_fwd hs_mem_m (tbl := tokPhOneTbl m)
  set rPh1 := emitOneHotPred m fWire (tokPhOneTbl m) fwd.1 fwd.2.1 fWire
  have hph1_tbl : (tokPhOneTbl m).length = tokStates m := by simp only [tokPhOneTbl, List.length_map, List.length_range]
  set rpnW0 := fWire :: tWire :: List.replicate m fWire
  set stkW0 := List.replicate m fWire
  have hf_ph1 := uLt_ext eph1 hf_fwd
  have he_mem_rph1 : ∀ e ∈ fwd.2.2,
      e.1 < m + rPh1.1.length ∧ e.2.1 < m + rPh1.1.length ∧ e.2.2 < m + rPh1.1.length := fun e he => by
    obtain ⟨h1, h2, h3⟩ := he_mem_m e he
    exact ⟨uLt_ext eph1 h1, uLt_ext eph1 h2, uLt_ext eph1 h3⟩
  have hrev_eval_rph1 : ∀ w : Word, w.length = m →
      wireVal (evalDAG w gs₀) fWire = false →
      wireVal (evalDAG w gs₀) tWire = true →
      ∀ j < m,
        let e := (fwd.2.2[j]?).getD (fWire, (fWire, fWire))
        let code := ((w.foldl tokActFoldStep ((0, (0, 0)), [])).2[j]?).getD 0
        wireVal (evalDAG w rPh1.1) e.1 = (code == 1) ∧
          wireVal (evalDAG w rPh1.1) e.2.1 = (code == 2) ∧
          wireVal (evalDAG w rPh1.1) e.2.2 = (code == 3) := by
    intro w hw hf_v ht_v j hj
    have he_m := (hinv_fwd w hw hf_v ht_v).2
    rw [List.take_of_length_le (Nat.le_of_eq hw)] at he_m
    obtain ⟨h1, h2, h3⟩ := he_m j hj
    have hj_l : j < fwd.2.2.length := he_len_m ▸ hj
    have he_j : fwd.2.2[j]? = some (fwd.2.2[j]'hj_l) := List.getElem?_eq_getElem hj_l
    obtain ⟨m1, m2, m3⟩ := he_mem_m _ (List.getElem_mem hj_l)
    have hm_e : ((fwd.2.2[j]?).getD (fWire, (fWire, fWire))).1 < m + fwd.1.length ∧
        ((fwd.2.2[j]?).getD (fWire, (fWire, fWire))).2.1 < m + fwd.1.length ∧
        ((fwd.2.2[j]?).getD (fWire, (fWire, fWire))).2.2 < m + fwd.1.length := by
      rw [he_j]; exact ⟨m1, m2, m3⟩
    exact ⟨(eph1.preserves w hw _ hm_e.1).trans h1,
      (eph1.preserves w hw _ hm_e.2.1).trans h2,
      (eph1.preserves w hw _ hm_e.2.2).trans h3⟩
  obtain ⟨hext_bwd, hr_len_m, hs_len_m, hr_mem_m, hs_mem_m_bwd, hcnt_bwd, hinv_bwd⟩ :=
    rpnBwdLoop_spec (uExt_trans hext_fwd eph1) hf ht he_len_m he_mem_rph1 hrev_eval_rph1 m (Nat.le_refl m)
  set bwd := rpnBwdLoop m fWire fwd.2.2 (rPh1.1, (rpnW0, stkW0)) m
  have hf_bwd := uLt_ext hext_bwd hf_ph1
  obtain ⟨eVal, lVal, cVal, vVal⟩ :=
    uEmitAnd_spec hext_bwd.wf (uLt_ext hext_bwd lph1) (uWireAt_lt hf_bwd hr_mem_m 2)
  set rValid := emitAnd m bwd.1 rPh1.2 (wireAt bwd.2.1 fWire 2)
  have hs0_val := uLt_ext eVal (uWireAt_lt hf_bwd hs_mem_m_bwd 0)
  have htot_cnt : rValid.1.length ≤ gs₀.length + 950 * (m + 1) ^ 5 :=
    uEvalZero_len_bound hcnt_fwd (hph1_tbl ▸ cph1) hcnt_bwd cVal
  have hez_eq : evalZeroDAG m fWire tWire gs₀ = (rValid.1, (rValid.2, wireAt bwd.2.2 fWire 0)) := rfl
  change let res := evalZeroDAG m fWire tWire gs₀; _
  rw [hez_eq]
  dsimp only
  refine ⟨uExt_trans hext_fwd (uExt_trans eph1 (uExt_trans hext_bwd eVal)),
    lVal, hs0_val, htot_cnt, fun w hw hf_v ht_v => ?_⟩
  obtain ⟨hoh_fwd_m, _⟩ := hinv_fwd w hw hf_v ht_v
  obtain ⟨hoh_bwd_m, hstk_bwd_m⟩ := hinv_bwd w hw hf_v ht_v
  have htake_w : w.take m = w := List.take_of_length_le (Nat.le_of_eq hw)
  simp only [htake_w] at hoh_fwd_m
  obtain ⟨has_eq, hph_m, hn_m, hcur_m, hacts_len_m, _, _, hrpn_corr⟩ := tokActFold_corresponds w
  rw [hw] at hn_m hcur_m hacts_len_m
  set as_m := w.foldl tokActFoldStep ((0, (0, 0)), [])
  have htake_acts : as_m.2.take m = as_m.2 := List.take_of_length_le (Nat.le_of_eq hacts_len_m)
  simp only [htake_acts] at hoh_bwd_m hstk_bwd_m
  obtain ⟨_, _, hu_ph_m⟩ := packTok_unpack hph_m hn_m hcur_m
  set sFin := packTok m as_m.1.1 as_m.1.2.1 as_m.1.2.2
  have hsFin_lt : sFin < tokStates m := packTok_lt m as_m.1.1 as_m.1.2.1 as_m.1.2.2
  have hf_fwd_v : wireVal (evalDAG w fwd.1) fWire = false :=
    (hext_fwd.preserves w hw fWire hf).trans hf_v
  have hph1_val : wireVal (evalDAG w bwd.1) rPh1.2 = ((tokenize w).1 == 1) := by
    rw [hext_bwd.preserves w hw rPh1.2 lph1,
      vph1 w sFin hw hf_fwd_v (hph1_tbl ▸ hsFin_lt) (hph1_tbl ▸ hoh_fwd_m), hf_fwd_v]
    set phT := tokPhOneTbl m
    have hgetP : phT[sFin]? = some (as_m.1.1 == 1, as_m.1.1 == 1) := by
      simp only [phT, tokPhOneTbl, List.getElem?_map, List.getElem?_range hsFin_lt, Option.map_some, hu_ph_m]
    have hph_tok : as_m.1.1 = (tokenize w).1 := congrArg Prod.fst has_eq
    rw [hgetP, hph_tok]; rfl
  have hval_wire : wireVal (evalDAG w rValid.1) rValid.2 =
      (((tokenize w).1 == 1) && wireVal (evalDAG w bwd.1) (wireAt bwd.2.1 fWire 2)) := by
    rw [vVal w hw, hph1_val]
  by_cases htok1 : (tokenize w).1 = 1
  · have hm_pos : 0 < m := by
      rcases m with _ | m'
      · obtain rfl : w = [] := List.eq_nil_of_length_eq_zero hw
        cases htok1
      · exact Nat.succ_pos m'
    have hne6 : (tokenize w).1 ≠ 6 := htok1 ▸ by decide
    have hrpn_eq : (tokenize w).2.2.2.foldl (rpnStep 0) (true, []) =
        as_m.2.foldl applyAct (true, []) :=
      hrpn_corr hne6 (true, []) (fun h => by cases h)
    obtain ⟨_, hrs_m_len⟩ := foldl_applyAct_inv as_m.2
    rw [hacts_len_m] at hrs_m_len
    set rs_m := as_m.2.foldl applyAct (true, [])
    have hr2_val : wireVal (evalDAG w bwd.1) (wireAt bwd.2.1 fWire 2) =
        decide (2 = packRpn m rs_m.1 rs_m.2.length) := hoh_bwd_m 2 (Nat.add_lt_add_right hm_pos 2)
    unfold evalFormulaNat
    simp only [htok1, ↓reduceIte, hrpn_eq]
    rw [hval_wire, hr2_val, beq_iff_eq.mpr htok1, Bool.true_and]
    rcases hrs_eq : rs_m with ⟨_ | _, stk⟩
    · exact ⟨rfl, fun _ h => by cases h⟩
    · rcases stk with _ | ⟨b0, _ | ⟨b1, tl⟩⟩
      · exact ⟨rfl, fun _ h => by cases h⟩
      · constructor
        · simp only [packRpn, ↓reduceIte, List.length_cons, List.length_nil, Nat.min_eq_left hm_pos, decide_true, Option.isSome_some]
        · intro b0' hb0'
          injection hb0' with hb_eq; subst hb_eq
          rw [eVal.preserves w hw _ (uWireAt_lt hf_bwd hs_mem_m_bwd 0)]
          have h0 := hstk_bwd_m (congrArg Prod.fst hrs_eq) 0 hm_pos
          simpa only [hrs_eq, List.getElem?_cons_zero, Option.getD_some] using h0
      · rw [hrs_eq] at hrs_m_len
        dsimp only [List.length_cons] at hrs_m_len
        have hne2 : 2 ≠ tl.length + 2 + 1 := by omega
        exact ⟨by simp only [packRpn, ↓reduceIte, List.length_cons, Nat.min_eq_left hrs_m_len,
          decide_eq_false hne2, Option.isSome_none], fun _ h => by cases h⟩
  · have hnone : evalFormulaNat w 0 = none := by simp only [evalFormulaNat, htok1, ↓reduceIte]
    have hbeq_f : ((tokenize w).1 == 1) = false := beq_eq_false_iff_ne.mpr htok1
    rw [hval_wire, hbeq_f, Bool.false_and, hnone]
    exact ⟨rfl, fun _ h => by cases h⟩

attribute [irreducible] evalZeroDAG

/-! ### 4.5 Polynomial-Size `defectDAG`, `defectFormulaWord`, and Unconditional GST Refuter -/

/-- Decodes the `BinaryMachine.Program` component of clocked candidate index `w`. -/
def defectProg (w : Nat) : PNP.BinaryMachine.Program :=
  PNP.BinaryMachine.decodeProgram (CodedClockedFamily.enumerate w).1

/-- Extracts the polynomial clock coefficient `c` of clocked candidate index `w`. -/
def defectCoeff (w : Nat) : Nat :=
  (CodedClockedFamily.enumerate w).2.1

/-- Extracts the polynomial clock exponent `k` of clocked candidate index `w`. -/
def defectExp (w : Nat) : Nat :=
  (CodedClockedFamily.enumerate w).2.2

private theorem run_eq_evaluate_defect (w : Nat) (ys : Word) :
    CodedClockedFamily.run w ys =
      PNP.BinaryMachine.evaluate (defectProg w) ys
        (defectCoeff w * (ys.length + 1) ^ defectExp w) := by
  dsimp only [CodedClockedFamily.run, withClocks, suppliedClock,
    PNP.BinaryMachine.evalCode, defectProg, defectCoeff, defectExp]

private theorem restrictWord_length_lt_of_evalZero_head {xs : Word} {b0 : Bool}
    (hev : evalFormulaNat xs 0 = some b0) (hhd : (xs.head? == some true) = true) (bit : Bool) :
    (restrictWord xs bit).length < xs.length := by
  rw [evalFormulaNat_eq] at hev
  rcases hd : decodeFormula xs with _ | ⟨n, f⟩
  · simp [hd] at hev
  · obtain rfl := decodeFormula_sound hd
    cases n with
    | zero => simp [encodeFormula, unary] at hhd
    | succ n =>
        rw [restrictWord_encodeFormula]
        exact encodeFormula_restrict_length_lt f bit

/-- Combines validity, base evaluation, and candidate acceptance/rejection wires on `xs`, `restrictWord xs false`, and `restrictWord xs true` into a single `hasLocalDefect w xs` output wire. -/
def emitDefectCombiner (m headWire wValid wVal0 wSelfT wSelfF wR0T wR0F wR1T wR1F : Nat)
    (gs₀ : List BGate) : List BGate × Nat :=
  let rDefMal := emitNot m gs₀ wSelfF
  let rAgree0 := emitMux m rDefMal.1 wVal0 wSelfT wSelfF
  let rDef0 := emitNot m rAgree0.1 rAgree0.2
  let rR0H := emitOr m rDef0.1 wR0T wR0F
  let rR1H := emitOr m rR0H.1 wR1T wR1F
  let rBothH := emitAnd m rR1H.1 rR0H.2 rR1H.2
  let rOrC := emitOr m rBothH.1 wR0T wR1T
  let rNotOrC := emitNot m rOrC.1 rOrC.2
  let rCaseT := emitAnd m rNotOrC.1 wSelfT rOrC.2
  let rCaseF := emitAnd m rCaseT.1 wSelfF rNotOrC.2
  let rEqC := emitOr m rCaseF.1 rCaseT.2 rCaseF.2
  let rOkS := emitAnd m rEqC.1 rBothH.2 rEqC.2
  let rDefS := emitNot m rOkS.1 rOkS.2
  let rDefForm := emitMux m rDefS.1 headWire rDefS.2 rDef0.2
  emitMux m rDefForm.1 wValid rDefForm.2 rDefMal.2

private theorem emitDefectCombiner_prim {α : Type} [Primcodable α]
    {m hd val v0 sT sF r0T r0F r1T r1F : α → Nat} {gs₀ : α → List BGate}
    (hm : Primrec m) (hhd : Primrec hd) (hval : Primrec val) (hv0 : Primrec v0)
    (hsT : Primrec sT) (hsF : Primrec sF)
    (hr0T : Primrec r0T) (hr0F : Primrec r0F) (hr1T : Primrec r1T) (hr1F : Primrec r1F)
    (hgs : Primrec gs₀) :
    Primrec (fun a => emitDefectCombiner (m a) (hd a) (val a) (v0 a)
      (sT a) (sF a) (r0T a) (r0F a) (r1T a) (r1F a) (gs₀ a)) := by
  have rDefMal := uEmitNot_primrec.comp (hm.pair (hgs.pair hsF))
  have rAgree0 := uEmitMux_primrec.comp
    (hm.pair ((Primrec.fst.comp rDefMal).pair (hv0.pair (hsT.pair hsF))))
  have rDef0 := uEmitNot_primrec.comp
    (hm.pair ((Primrec.fst.comp rAgree0).pair (Primrec.snd.comp rAgree0)))
  have rR0H := uEmitOr_primrec.comp
    (hm.pair ((Primrec.fst.comp rDef0).pair (hr0T.pair hr0F)))
  have rR1H := uEmitOr_primrec.comp
    (hm.pair ((Primrec.fst.comp rR0H).pair (hr1T.pair hr1F)))
  have rBothH := uEmitAnd_primrec.comp
    (hm.pair ((Primrec.fst.comp rR1H).pair ((Primrec.snd.comp rR0H).pair (Primrec.snd.comp rR1H))))
  have rOrC := uEmitOr_primrec.comp
    (hm.pair ((Primrec.fst.comp rBothH).pair (hr0T.pair hr1T)))
  have rNotOrC := uEmitNot_primrec.comp
    (hm.pair ((Primrec.fst.comp rOrC).pair (Primrec.snd.comp rOrC)))
  have rCaseT := uEmitAnd_primrec.comp
    (hm.pair ((Primrec.fst.comp rNotOrC).pair (hsT.pair (Primrec.snd.comp rOrC))))
  have rCaseF := uEmitAnd_primrec.comp
    (hm.pair ((Primrec.fst.comp rCaseT).pair (hsF.pair (Primrec.snd.comp rNotOrC))))
  have rEqC := uEmitOr_primrec.comp
    (hm.pair ((Primrec.fst.comp rCaseF).pair ((Primrec.snd.comp rCaseT).pair (Primrec.snd.comp rCaseF))))
  have rOkS := uEmitAnd_primrec.comp
    (hm.pair ((Primrec.fst.comp rEqC).pair ((Primrec.snd.comp rBothH).pair (Primrec.snd.comp rEqC))))
  have rDefS := uEmitNot_primrec.comp
    (hm.pair ((Primrec.fst.comp rOkS).pair (Primrec.snd.comp rOkS)))
  have rDefForm := uEmitMux_primrec.comp
    (hm.pair ((Primrec.fst.comp rDefS).pair
      (hhd.pair ((Primrec.snd.comp rDefS).pair (Primrec.snd.comp rDef0)))))
  exact uEmitMux_primrec.comp
    (hm.pair ((Primrec.fst.comp rDefForm).pair
      (hval.pair ((Primrec.snd.comp rDefForm).pair (Primrec.snd.comp rDefMal)))))

private theorem emitDefectCombiner_spec
    {m headWire wValid wVal0 wSelfT wSelfF wR0T wR0F wR1T wR1F : Nat}
    {gs₀ : List BGate} (hwf₀ : wfDAG m gs₀)
    (hhd : headWire < m + gs₀.length) (hval : wValid < m + gs₀.length)
    (hv0 : wVal0 < m + gs₀.length)
    (hsT : wSelfT < m + gs₀.length) (hsF : wSelfF < m + gs₀.length)
    (hr0T : wR0T < m + gs₀.length) (hr0F : wR0F < m + gs₀.length)
    (hr1T : wR1T < m + gs₀.length) (hr1F : wR1F < m + gs₀.length) :
    let r := emitDefectCombiner m headWire wValid wVal0 wSelfT wSelfF wR0T wR0F wR1T wR1F gs₀
    ExtendsDAG m gs₀ r.1 ∧ r.2 < m + r.1.length ∧ r.1.length = gs₀.length + 45 ∧
      ∀ xs : Word, xs.length = m →
        let ev := fun u => wireVal (evalDAG xs gs₀) u
        wireVal (evalDAG xs r.1) r.2 =
          if ev wValid then
            if ev headWire then
              !((ev wR0T || ev wR0F) && (ev wR1T || ev wR1F) &&
                ((ev wSelfT && (ev wR0T || ev wR1T)) ||
                 (ev wSelfF && !(ev wR0T || ev wR1T))))
            else !(if ev wVal0 then ev wSelfT else ev wSelfF)
          else !(ev wSelfF) := by
  obtain ⟨e1, l1, c1, v1⟩ := uEmitNot_spec hwf₀ hsF
  set r1 := emitNot m gs₀ wSelfF
  obtain ⟨e2, l2, c2, v2⟩ := uEmitMux_spec e1.wf (uLt_ext e1 hv0) (uLt_ext e1 hsT) (uLt_ext e1 hsF)
  set r2 := emitMux m r1.1 wVal0 wSelfT wSelfF
  obtain ⟨e3, l3, c3, v3⟩ := uEmitNot_spec e2.wf l2
  set r3 := emitNot m r2.1 r2.2
  have e03 := uExt_trans e1 (uExt_trans e2 e3)
  obtain ⟨e4, l4, c4, v4⟩ := uEmitOr_spec e3.wf (uLt_ext e03 hr0T) (uLt_ext e03 hr0F)
  set r4 := emitOr m r3.1 wR0T wR0F
  have e04 := uExt_trans e03 e4
  obtain ⟨e5, l5, c5, v5⟩ := uEmitOr_spec e4.wf (uLt_ext e04 hr1T) (uLt_ext e04 hr1F)
  set r5 := emitOr m r4.1 wR1T wR1F
  obtain ⟨e6, l6, c6, v6⟩ := uEmitAnd_spec e5.wf (uLt_ext e5 l4) l5
  set r6 := emitAnd m r5.1 r4.2 r5.2
  have e06 := uExt_trans e04 (uExt_trans e5 e6)
  obtain ⟨e7, l7, c7, v7⟩ := uEmitOr_spec e6.wf (uLt_ext e06 hr0T) (uLt_ext e06 hr1T)
  set r7 := emitOr m r6.1 wR0T wR1T
  obtain ⟨e8, l8, c8, v8⟩ := uEmitNot_spec e7.wf l7
  set r8 := emitNot m r7.1 r7.2
  have e08 := uExt_trans e06 (uExt_trans e7 e8)
  obtain ⟨e9, l9, c9, v9⟩ := uEmitAnd_spec e8.wf (uLt_ext e08 hsT) (uLt_ext e8 l7)
  set r9 := emitAnd m r8.1 wSelfT r7.2
  have e09 := uExt_trans e08 e9
  obtain ⟨e10, l10, c10, v10⟩ := uEmitAnd_spec e9.wf (uLt_ext e09 hsF) (uLt_ext e9 l8)
  set r10 := emitAnd m r9.1 wSelfF r8.2
  obtain ⟨e11, l11, c11, v11⟩ := uEmitOr_spec e10.wf (uLt_ext e10 l9) l10
  set r11 := emitOr m r10.1 r9.2 r10.2
  have e6_11 := uExt_trans e7 (uExt_trans e8 (uExt_trans e9 (uExt_trans e10 e11)))
  obtain ⟨e12, l12, c12, v12⟩ := uEmitAnd_spec e11.wf (uLt_ext e6_11 l6) l11
  set r12 := emitAnd m r11.1 r6.2 r11.2
  obtain ⟨e13, l13, c13, v13⟩ := uEmitNot_spec e12.wf l12
  set r13 := emitNot m r12.1 r12.2
  have e0_13 := uExt_trans e06 (uExt_trans e6_11 (uExt_trans e12 e13))
  have e3_13 := uExt_trans e4 (uExt_trans e5 (uExt_trans e6 (uExt_trans e6_11 (uExt_trans e12 e13))))
  obtain ⟨e14, l14, c14, v14⟩ := uEmitMux_spec e13.wf (uLt_ext e0_13 hhd) l13 (uLt_ext e3_13 l3)
  set r14 := emitMux m r13.1 headWire r13.2 r3.2
  have e0_14 := uExt_trans e0_13 e14
  have e1_14 := uExt_trans e2 (uExt_trans e3 (uExt_trans e3_13 e14))
  obtain ⟨e15, l15, c15, v15⟩ := uEmitMux_spec e14.wf (uLt_ext e0_14 hval) l14 (uLt_ext e1_14 l1)
  refine ⟨uExt_trans e0_14 e15, l15, ?_, fun xs hxs => ?_⟩
  · change (emitMux m r14.1 wValid r14.2 r1.2).1.length = gs₀.length + 45
    rw [c15, c14, c13, c12, c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]
  · change wireVal (evalDAG xs (emitMux m r14.1 wValid r14.2 r1.2).1)
      (emitMux m r14.1 wValid r14.2 r1.2).2 = _
    rw [v15 xs hxs,
      e0_14.preserves xs hxs wValid hval,
      e1_14.preserves xs hxs r1.2 l1, v1 xs hxs,
      v14 xs hxs, e0_13.preserves xs hxs headWire hhd,
      e3_13.preserves xs hxs r3.2 l3, v3 xs hxs, v2 xs hxs,
      e1.preserves xs hxs wVal0 hv0, e1.preserves xs hxs wSelfT hsT, e1.preserves xs hxs wSelfF hsF,
      v13 xs hxs, v12 xs hxs,
      e6_11.preserves xs hxs r6.2 l6, v6 xs hxs,
      e5.preserves xs hxs r4.2 l4, v4 xs hxs,
      e03.preserves xs hxs wR0T hr0T, e03.preserves xs hxs wR0F hr0F,
      v5 xs hxs, e04.preserves xs hxs wR1T hr1T, e04.preserves xs hxs wR1F hr1F,
      v11 xs hxs,
      e10.preserves xs hxs r9.2 l9, v9 xs hxs,
      e08.preserves xs hxs wSelfT hsT,
      e8.preserves xs hxs r7.2 l7,
      v10 xs hxs, e09.preserves xs hxs wSelfF hsF,
      e9.preserves xs hxs r8.2 l8, v8 xs hxs,
      v7 xs hxs, e06.preserves xs hxs wR0T hr0T, e06.preserves xs hxs wR1T hr1T,
      Bool.and_assoc]

attribute [irreducible] emitDefectCombiner

/-- Polynomial-size Boolean DAG on `m` input wires computing `hasLocalDefect w xs` for `|xs| = m`. -/
def defectDAG (w m : Nat) : List BGate × Nat :=
  let p := defectProg w
  let c := defectCoeff w
  let k := defectExp w
  let cF := emitConst m [] false
  let cT := emitConst m cF.1 true
  let rZ := evalZeroDAG m cF.2 cT.2 cT.1
  let rR0 := restrictDAG m cF.2 cT.2 false rZ.1
  let rR1 := restrictDAG m cF.2 cT.2 true rR0.1
  let rSelf := evalClockedFixedDAG m p c k rR1.1 (List.range m)
  let rV0 := evalClockedVarLenDAG m cF.2 p c k rSelf.1 rR0.2.1 rR0.2.2 m
  let rV1 := evalClockedVarLenDAG m cF.2 p c k rV0.1 rR1.2.1 rR1.2.2 m
  let headWire := if 0 < m then 0 else cF.2
  emitDefectCombiner m headWire rZ.2.1 rZ.2.2 rSelf.2.1 rSelf.2.2 rV0.2.1 rV0.2.2 rV1.2.1 rV1.2.2
    rV1.1

/-- Explicit polynomial leading coefficient bounding the gate count of `defectDAG w m` as a function of candidate `w`. -/
def defectGateCoeff (w : Nat) : Nat :=
  45000 * ((defectProg w).length + defectCoeff w + 4) ^ 3

/-- The local-defect Boolean DAG compiler `defectDAG` is primitive recursive in `(w, m)`. -/
theorem defectDAG_primrec : Primrec₂ defectDAG := by
  let Dom := Nat × Nat
  let _ : Primcodable Dom := inferInstance
  have pw : Primrec (fun a : Dom => a.1) := Primrec.fst
  have pm : Primrec (fun a : Dom => a.2) := Primrec.snd
  have enum := CodedClockedFamily.enumerate_primrec.comp pw
  have prog : Primrec (fun a : Dom => defectProg a.1) :=
    PNP.BinaryMachine.decodeProgram_primrec.comp (Primrec.fst.comp enum)
  have coeff : Primrec (fun a : Dom => defectCoeff a.1) :=
    Primrec.fst.comp (Primrec.snd.comp enum)
  have dexp : Primrec (fun a : Dom => defectExp a.1) :=
    Primrec.snd.comp (Primrec.snd.comp enum)
  have cF := uEmitConst_primrec.comp
    (pm.pair ((Primrec.const ([] : List BGate)).pair (Primrec.const false)))
  have cT := uEmitConst_primrec.comp
    (pm.pair ((Primrec.fst.comp cF).pair (Primrec.const true)))
  have fW := Primrec.snd.comp cF
  have tW := Primrec.snd.comp cT
  have rZ := evalZeroDAG_prim pm fW tW (Primrec.fst.comp cT)
  have rR0 := restrictDAG_prim false pm fW tW (Primrec.fst.comp rZ)
  have rR1 := restrictDAG_prim true pm fW tW (Primrec.fst.comp rR0)
  have rSelf := evalClockedFixedDAG_prim pm prog coeff dexp
    (Primrec.fst.comp rR1) (Primrec.list_range.comp pm)
  have rV0 := evalClockedVarLenDAG_prim pm fW prog coeff dexp
    (Primrec.fst.comp rSelf)
    (Primrec.fst.comp (Primrec.snd.comp rR0))
    (Primrec.snd.comp (Primrec.snd.comp rR0)) pm
  have rV1 := evalClockedVarLenDAG_prim pm fW prog coeff dexp
    (Primrec.fst.comp rV0)
    (Primrec.fst.comp (Primrec.snd.comp rR1))
    (Primrec.snd.comp (Primrec.snd.comp rR1)) pm
  have hdW := Primrec.ite (Primrec.nat_lt.comp (Primrec.const 0) pm) (Primrec.const 0) fW
  exact (emitDefectCombiner_prim pm hdW
    (Primrec.fst.comp (Primrec.snd.comp rZ))
    (Primrec.snd.comp (Primrec.snd.comp rZ))
    (Primrec.fst.comp (Primrec.snd.comp rSelf))
    (Primrec.snd.comp (Primrec.snd.comp rSelf))
    (Primrec.fst.comp (Primrec.snd.comp rV0))
    (Primrec.snd.comp (Primrec.snd.comp rV0))
    (Primrec.fst.comp (Primrec.snd.comp rV1))
    (Primrec.snd.comp (Primrec.snd.comp rV1))
    (Primrec.fst.comp rV1)).to₂

private theorem uDefect_dag_len_bound {pLen c k m n1 n2 n3 n4 n5 n6 n7 n8 n9 : Nat}
    (h1 : n1 = 1) (h2 : n2 = n1 + 1)
    (h3 : n3 ≤ n2 + 950 * (m + 1) ^ 5)
    (h4 : n4 ≤ n3 + 18000 * (m + 1) ^ 3)
    (h5 : n5 ≤ n4 + 18000 * (m + 1) ^ 3)
    (h6 : n6 ≤ n5 + 2640 * (pLen + m + c * (m + 1) ^ k + 3) ^ 3)
    (h7 : n7 ≤ n6 + m * (2640 * (pLen + m + c * (m + 1) ^ k + 3) ^ 3 + 10))
    (h8 : n8 ≤ n7 + m * (2640 * (pLen + m + c * (m + 1) ^ k + 3) ^ 3 + 10))
    (h9 : n9 = n8 + 45) :
    n9 ≤ 45000 * (pLen + c + 4) ^ 3 * (m + 1) ^ (3 * k + 5) := by
  have h19 : n9 ≤ (2 + 950 * (m + 1) ^ 5 + 36000 * (m + 1) ^ 3 + 45) +
      2640 * (pLen + m + c * (m + 1) ^ k + 3) ^ 3 +
      m * (2640 * (pLen + m + c * (m + 1) ^ k + 3) ^ 3 + 10) +
      m * (2640 * (pLen + m + c * (m + 1) ^ k + 3) ^ 3 + 10) := by omega
  clear h1 h2 h3 h4 h5 h6 h7 h8 h9
  set S := m + 1; set B := pLen + c + 4
  have hS1 : 1 ≤ S := Nat.succ_pos m
  have hB1 : 1 ≤ B := Nat.succ_pos _
  have harg_le : pLen + m + c * S ^ k + 3 ≤ B * S ^ (k + 1) := by
    have hp_b := Nat.mul_le_mul_left (pLen + 3) (Nat.one_le_pow (k + 1) S hS1)
    have hS_le := Nat.le_self_pow (by omega : k + 1 ≠ 0) S
    have hc_b := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hS1 (by omega : k ≤ k + 1))
    have hB_eq : B * S ^ (k + 1) = (pLen + 3) * S ^ (k + 1) + S ^ (k + 1) + c * S ^ (k + 1) := by
      dsimp only [B]; simp only [Nat.add_mul]; omega
    omega
  have hcube : (pLen + m + c * S ^ k + 3) ^ 3 ≤ B ^ 3 * S ^ (3 * k + 3) := by
    have h3p := Nat.pow_le_pow_left harg_le 3
    have hrw : (B * S ^ (k + 1)) ^ 3 = B ^ 3 * S ^ (3 * k + 3) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, show (k + 1) * 3 = 3 * k + 3 by omega]
    exact hrw ▸ h3p
  have hB3_pos : 1 ≤ B ^ 3 := Nat.one_le_pow 3 B hB1
  have hself_b : 2640 * (pLen + m + c * S ^ k + 3) ^ 3 ≤ 2640 * B ^ 3 * S ^ (3 * k + 5) := by
    have ha := Nat.mul_le_mul_left 2640 hcube
    rw [← Nat.mul_assoc] at ha
    exact Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (Nat.le_add_right _ 2)))
  have hvar_b : m * (2640 * (pLen + m + c * S ^ k + 3) ^ 3 + 10) ≤ 2650 * B ^ 3 * S ^ (3 * k + 5) := by
    have hm1 := Nat.mul_le_mul_left 2640 hcube
    have h1_3k3 := Nat.mul_le_mul hB3_pos (Nat.one_le_pow (3 * k + 3) S hS1)
    have hm_le := Nat.mul_le_mul (Nat.le_succ m)
      (by clear h19 harg_le hcube hself_b; omega : 2640 * (pLen + m + c * S ^ k + 3) ^ 3 + 10 ≤ 2650 * (B ^ 3 * S ^ (3 * k + 3)))
    have hrw : S * (2650 * (B ^ 3 * S ^ (3 * k + 3))) = 2650 * B ^ 3 * (S ^ (3 * k + 3) * S) := by ac_rfl
    rw [hrw, ← Nat.pow_succ] at hm_le
    exact Nat.le_trans hm_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (Nat.le_succ _)))
  have hbase_b : 2 + 950 * S ^ 5 + 36000 * S ^ 3 + 45 ≤ 37000 * B ^ 3 * S ^ (3 * k + 5) := by
    have h950 := Nat.mul_le_mul_left 950 (Nat.pow_le_pow_right hS1 (Nat.le_add_left 5 (3 * k)))
    have h36000 := Nat.mul_le_mul_left 36000 (Nat.pow_le_pow_right hS1 (by clear h19 harg_le hcube hself_b hvar_b; omega : 3 ≤ 3 * k + 5))
    have h1_5 := Nat.one_le_pow (3 * k + 5) S hS1
    have h37 := Nat.mul_le_mul_left 37000 (Nat.mul_le_mul_right (S ^ (3 * k + 5)) hB3_pos)
    rw [Nat.one_mul, ← Nat.mul_assoc] at h37
    clear h19 harg_le hcube hself_b hvar_b; omega
  have hsum := Nat.le_trans h19 (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hbase_b hself_b) hvar_b) hvar_b)
  have hmul := Nat.mul_le_mul_right (S ^ (3 * k + 5))
    (by clear h19 harg_le hcube hself_b hvar_b hbase_b hsum; omega :
      37000 * B ^ 3 + 2640 * B ^ 3 + 2650 * B ^ 3 + 2650 * B ^ 3 ≤ 45000 * B ^ 3)
  simp only [Nat.add_mul] at hmul
  exact Nat.le_trans hsum hmul

private theorem uDefect_dag_bool (a b c : Option Bool) :
    (!((decide (b = some true) || decide (b = some false)) &&
       (decide (c = some true) || decide (c = some false)) &&
       ((decide (a = some true) && (decide (b = some true) || decide (c = some true))) ||
        (decide (a = some false) && !(decide (b = some true) || decide (c = some true)))))) =
      match a, b, c with | some x, some r0, some r1 => x != (r0 || r1) | _, _, _ => true := by
  rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> rcases c with _ | _ | _ <;> rfl

/-- Specification of `defectDAG w m`: well-formed, polynomial-size DAG on `m` inputs evaluating to `hasLocalDefect w xs` on every length-`m` word `xs`. -/
theorem defectDAG_spec (w m : Nat) :
    let dag := defectDAG w m
    wfDAG m dag.1 ∧ dag.2 < m + dag.1.length ∧
      dag.1.length ≤ defectGateCoeff w * (m + 1) ^ (3 * defectExp w + 5) ∧
      ∀ xs : Word, xs.length = m →
        wireVal (evalDAG xs dag.1) dag.2 = hasLocalDefect w xs := by
  set p := defectProg w
  set c := defectCoeff w
  set k := defectExp w
  have hwf0 : wfDAG m ([] : List BGate) := trivial
  obtain ⟨ecF, lcF, ccF, vcF⟩ := uEmitConst_spec hwf0 false
  set cF := emitConst m [] false
  obtain ⟨ecT, lcT, ccT, vcT⟩ := uEmitConst_spec ecF.wf true
  set cT := emitConst m cF.1 true
  have lcF_T := uLt_ext ecT lcF
  obtain ⟨eZ, lZ1, lZ2, cZ, vZ⟩ := evalZeroDAG_spec ecT.wf lcF_T lcT
  set rZ := evalZeroDAG m cF.2 cT.2 cT.1
  have lcF_Z := uLt_ext eZ lcF_T; have lcT_Z := uLt_ext eZ lcT
  obtain ⟨eR0, lenR0_1, lenR0_2, memR0_1, memR0_2, cR0, vR0⟩ :=
    restrictDAG_spec false eZ.wf lcF_Z lcT_Z
  set rR0 := restrictDAG m cF.2 cT.2 false rZ.1
  have lcF_R0 := uLt_ext eR0 lcF_Z; have lcT_R0 := uLt_ext eR0 lcT_Z
  obtain ⟨eR1, lenR1_1, lenR1_2, memR1_1, memR1_2, cR1, vR1⟩ :=
    restrictDAG_spec true eR0.wf lcF_R0 lcT_R0
  set rR1 := restrictDAG m cF.2 cT.2 true rR0.1
  have hrange_mem : ∀ u ∈ List.range m, u < m + rR1.1.length := fun u hu =>
    Nat.lt_of_lt_of_le (List.mem_range.mp hu) (Nat.le_add_right m _)
  obtain ⟨eSelf, lSelf1, lSelf2, cSelf, vSelf⟩ :=
    evalClockedFixedDAG_spec (p := p) (c := c) (k := k) eR1.wf hrange_mem
  set rSelf := evalClockedFixedDAG m p c k rR1.1 (List.range m)
  have eR0_Self := uExt_trans eR1 eSelf
  have eZ_Self := uExt_trans eR0 eR0_Self
  have lcF_Self := uLt_ext eZ_Self lcF_Z
  obtain ⟨eV0, lV0_1, lV0_2, cV0, vV0⟩ :=
    evalClockedVarLenDAG_spec (bound := m) (p := p) (c := c) (k := k)
      eSelf.wf lcF_Self (uMem_ext eR0_Self memR0_1) (uMem_ext eR0_Self memR0_2) (Nat.le_of_eq lenR0_2.symm)
  set rV0 := evalClockedVarLenDAG m cF.2 p c k rSelf.1 rR0.2.1 rR0.2.2 m
  have eR1_V0 := uExt_trans eSelf eV0
  have lcF_V0 := uLt_ext eV0 lcF_Self
  obtain ⟨eV1, lV1_1, lV1_2, cV1, vV1⟩ :=
    evalClockedVarLenDAG_spec (bound := m) (p := p) (c := c) (k := k)
      eV0.wf lcF_V0 (uMem_ext eR1_V0 memR1_1) (uMem_ext eR1_V0 memR1_2) (Nat.le_of_eq lenR1_2.symm)
  set rV1 := evalClockedVarLenDAG m cF.2 p c k rV0.1 rR1.2.1 rR1.2.2 m
  have eSelf_V1 := uExt_trans eV0 eV1
  have eZ_V1 := uExt_trans eZ_Self eSelf_V1
  have eT_V1 := uExt_trans eZ eZ_V1
  set headWire := if 0 < m then 0 else cF.2
  have lcF_V1 := uLt_ext eV1 lcF_V0
  have hhd_lt : headWire < m + rV1.1.length := by
    dsimp only [headWire]; split_ifs with hm0
    · exact Nat.lt_of_lt_of_le hm0 (Nat.le_add_right m _)
    · exact lcF_V1
  obtain ⟨eComb, lComb, cComb, vComb⟩ := emitDefectCombiner_spec
    eV1.wf hhd_lt (uLt_ext eZ_V1 lZ1) (uLt_ext eZ_V1 lZ2)
    (uLt_ext eSelf_V1 lSelf1) (uLt_ext eSelf_V1 lSelf2)
    (uLt_ext eV1 lV0_1) (uLt_ext eV1 lV0_2) lV1_1 lV1_2
  set rComb := emitDefectCombiner m headWire rZ.2.1 rZ.2.2 rSelf.2.1 rSelf.2.2
    rV0.2.1 rV0.2.2 rV1.2.1 rV1.2.2 rV1.1
  have hdag_eq : defectDAG w m = rComb := rfl
  have eFull := uExt_trans ecF (uExt_trans ecT (uExt_trans eT_V1 eComb))
  change let dag := defectDAG w m; _
  rw [hdag_eq]
  dsimp only
  refine ⟨eFull.wf, lComb,
    uDefect_dag_len_bound (by simpa only [List.length_nil] using ccF) ccT cZ cR0 cR1
      (by simpa only [List.length_range] using cSelf) cV0 cV1 cComb,
    fun xs hxs => ?_⟩
  · -- Functional correctness: `wireVal = hasLocalDefect w xs`
    have hf_cT : wireVal (evalDAG xs cT.1) cF.2 = false :=
      (ecT.preserves xs hxs cF.2 lcF).trans (vcF xs hxs)
    have ht_cT : wireVal (evalDAG xs cT.1) cT.2 = true := vcT xs hxs
    have hf_rZ : wireVal (evalDAG xs rZ.1) cF.2 = false :=
      (eZ.preserves xs hxs cF.2 lcF_T).trans hf_cT
    have ht_rZ : wireVal (evalDAG xs rZ.1) cT.2 = true :=
      (eZ.preserves xs hxs cT.2 lcT).trans ht_cT
    have hf_rR0 : wireVal (evalDAG xs rR0.1) cF.2 = false :=
      (eR0.preserves xs hxs cF.2 lcF_Z).trans hf_rZ
    have ht_rR0 : wireVal (evalDAG xs rR0.1) cT.2 = true :=
      (eR0.preserves xs hxs cT.2 lcT_Z).trans ht_rZ
    have hf_rSelf : wireVal (evalDAG xs rSelf.1) cF.2 = false :=
      (eZ_Self.preserves xs hxs cF.2 lcF_Z).trans hf_rZ
    have hf_rV0 : wireVal (evalDAG xs rV0.1) cF.2 = false :=
      (eV0.preserves xs hxs cF.2 lcF_Self).trans hf_rSelf
    have hf_rV1 : wireVal (evalDAG xs rV1.1) cF.2 = false :=
      (eV1.preserves xs hxs cF.2 lcF_V0).trans hf_rV0
    obtain ⟨hvValid, hvVal0⟩ := vZ xs hxs hf_cT ht_cT
    have hvValid_V1 : wireVal (evalDAG xs rV1.1) rZ.2.1 = (evalFormulaNat xs 0).isSome :=
      (eZ_V1.preserves xs hxs rZ.2.1 lZ1).trans hvValid
    have hmap_xs : ((List.range m).map fun u => wireVal (evalDAG xs rR1.1) u) = xs := by
      refine List.ext_getElem (by simp [hxs]) fun i hi1 hi2 => ?_
      simp only [List.getElem_map, List.getElem_range]
      rw [evalDAG_prefix xs rR1.1 (by omega)]
      simp [wireVal, List.getElem?_eq_getElem hi2]
    obtain ⟨hvSelfT0, hvSelfF0⟩ := vSelf xs hxs
    simp only [hmap_xs, List.length_range] at hvSelfT0 hvSelfF0
    have hvSelfT_V1 : wireVal (evalDAG xs rV1.1) rSelf.2.1 =
        decide (CodedClockedFamily.run w xs = some true) := by
      rw [eSelf_V1.preserves xs hxs rSelf.2.1 lSelf1, hvSelfT0, run_eq_evaluate_defect, hxs]
    have hvSelfF_V1 : wireVal (evalDAG xs rV1.1) rSelf.2.2 =
        decide (CodedClockedFamily.run w xs = some false) := by
      rw [eSelf_V1.preserves xs hxs rSelf.2.2 lSelf2, hvSelfF0, run_eq_evaluate_defect, hxs]
    have hhd_V1 : wireVal (evalDAG xs rV1.1) headWire = (xs.head? == some true) := by
      dsimp only [headWire]
      rcases xs with _ | ⟨b_hd, tl_xs⟩
      · simp [List.length_nil] at hxs; subst hxs; simp [hf_rV1]
      · have hm_pos : 0 < m := by simp at hxs; omega
        simp only [hm_pos, ↓reduceIte, List.head?_cons]
        rw [evalDAG_prefix (b_hd :: tl_xs) rV1.1 (by simp)]
        cases b_hd <;> rfl
    dsimp only [rComb]
    rw [vComb xs hxs]
    dsimp only
    simp only [hvValid_V1, hhd_V1, hvSelfT_V1, hvSelfF_V1]
    rw [hasLocalDefect_eq]
    rcases hev0 : evalFormulaNat xs 0 with _ | b0
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rcases CodedClockedFamily.run w xs with _ | false | true <;> rfl
    · simp only [Option.isSome_some, ↓reduceIte]
      by_cases hhd_eq : (xs.head? == some true) = true
      · simp only [hhd_eq, ↓reduceIte]
        have hlt0 : (restrictWord xs false).length < m :=
          hxs ▸ restrictWord_length_lt_of_evalZero_head hev0 hhd_eq false
        have hlt1 : (restrictWord xs true).length < m :=
          hxs ▸ restrictWord_length_lt_of_evalZero_head hev0 hhd_eq true
        obtain ⟨hoh0_rR0, hbits0_rR0⟩ := vR0 xs hxs hf_rZ ht_rZ hlt0
        obtain ⟨hoh1_rR1, hbits1_rR1⟩ := vR1 xs hxs hf_rR0 ht_rR0 hlt1
        have hoh0_S : ∀ L < m, wireVal (evalDAG xs rSelf.1) (wireAt rR0.2.1 cF.2 L) =
            decide (L = (restrictWord xs false).length) := fun L hL =>
          (eR0_Self.preserves xs hxs _ (uWireAt_lt lcF_R0 memR0_1 L)).trans (hoh0_rR0 L hL)
        have hbits0_S : ((rR0.2.2.take (restrictWord xs false).length).map
            fun u => wireVal (evalDAG xs rSelf.1) u) = restrictWord xs false := by
          refine (List.map_congr_left fun u hu =>
            eR0_Self.preserves xs hxs u (memR0_2 u (List.mem_of_mem_take hu))).trans hbits0_rR0
        obtain ⟨hvV0_T, hvV0_F⟩ := vV0 xs (restrictWord xs false) hxs hf_rSelf hlt0 hoh0_S hbits0_S
        have hoh1_V0 : ∀ L < m, wireVal (evalDAG xs rV0.1) (wireAt rR1.2.1 cF.2 L) =
            decide (L = (restrictWord xs true).length) := fun L hL =>
          (eR1_V0.preserves xs hxs _ (uWireAt_lt (uLt_ext eR1 lcF_R0) memR1_1 L)).trans (hoh1_rR1 L hL)
        have hbits1_V0 : ((rR1.2.2.take (restrictWord xs true).length).map
            fun u => wireVal (evalDAG xs rV0.1) u) = restrictWord xs true := by
          refine (List.map_congr_left fun u hu =>
            eR1_V0.preserves xs hxs u (memR1_2 u (List.mem_of_mem_take hu))).trans hbits1_rR1
        obtain ⟨hvV1_T, hvV1_F⟩ := vV1 xs (restrictWord xs true) hxs hf_rV0 hlt1 hoh1_V0 hbits1_V0
        have hrun_def (ys : Word) :
            PNP.BinaryMachine.evaluate p ys (c * (ys.length + 1) ^ k) =
              CodedClockedFamily.run w ys := (run_eq_evaluate_defect w ys).symm
        simp only [eV1.preserves xs hxs rV0.2.1 lV0_1, eV1.preserves xs hxs rV0.2.2 lV0_2,
          hvV0_T, hvV0_F, hvV1_T, hvV1_F, hrun_def]
        exact uDefect_dag_bool _ _ _
      · simp only [hhd_eq, Bool.false_eq_true, ↓reduceIte]
        have hv0_V1 : wireVal (evalDAG xs rV1.1) rZ.2.2 = b0 :=
          (eZ_V1.preserves xs hxs rZ.2.2 lZ2).trans (hvVal0 b0 hev0)
        simp only [hv0_V1]
        cases b0 <;> rcases CodedClockedFamily.run w xs with _ | false | true <;> rfl

attribute [irreducible] defectDAG

/-- Number of variables in the Tseitin-compiled defect formula `defectFormula w m`. -/
def defectVarCount (w m : Nat) : Nat :=
  m + (defectDAG w m).1.length + 1

/-- Propositional formula satisfiable iff `∃ xs` of length `m` with `hasLocalDefect w xs = true`. -/
def defectFormula (w m : Nat) : Formula (defectVarCount w m) :=
  compileDAG m (defectDAG w m).1 (defectDAG w m).2

/-- Direct `Word`-level Tseitin encoding of `defectFormula w m`. -/
def defectFormulaWord (w m : Nat) : Word :=
  encodeDAGWord m (defectDAG w m).1 (defectDAG w m).2

/-- `defectFormulaWord w m` is identically the canonical bit encoding `encodeFormula (defectFormula w m)`. -/
theorem defectFormulaWord_eq (w m : Nat) :
    defectFormulaWord w m = encodeFormula (defectFormula w m) :=
  encodeDAGWord_eq m (defectDAG w m).1 (defectDAG w m).2

/-- Constructing the encoded local-defect formula `defectFormulaWord w m` is primitive recursive in `(w, m)`. -/
theorem defectFormulaWord_primrec : Primrec₂ defectFormulaWord :=
  (encodeDAGWord_primrec.comp (Primrec.snd.pair defectDAG_primrec)).to₂

/-- The variable count of `defectFormula w m` is strictly less than the bit-length of `defectFormulaWord w m`. -/
theorem defectVarCount_lt_defectFormulaWord_length (w m : Nat) :
    defectVarCount w m < (defectFormulaWord w m).length := by
  rw [defectFormulaWord_eq]
  have hb := encodeBody_length_ge_two (defectFormula w m)
  simp only [encodeFormula, List.length_append, unary_length]
  omega

/-- Explicit polynomial leading coefficient bounding `(defectFormulaWord w m).length`. -/
def defectPolyCoeff (w : Nat) : Nat :=
  52 * (defectGateCoeff w + 2) ^ 2

/-- Explicit polynomial degree `6 * defectExp w + 10` bounding `(defectFormulaWord w m).length` as a function of `m + 1`. -/
def defectPolyExp (w : Nat) : Nat :=
  6 * defectExp w + 10

/-- Polynomial bit-length upper bound `(defectFormulaWord w m).length ≤ defectPolyCoeff w * (m + 1) ^ defectPolyExp w`. -/
theorem defectFormulaWord_length_le (w m : Nat) :
    (defectFormulaWord w m).length ≤ defectPolyCoeff w * (m + 1) ^ defectPolyExp w := by
  obtain ⟨_, _, hgs, _⟩ := defectDAG_spec w m
  have henc := encodeDAGWord_length_le m (defectDAG w m).1 (defectDAG w m).2
  set S := m + 1
  set E := 3 * defectExp w + 5
  have hS_le : S ≤ S ^ E := Nat.le_self_pow (by omega) S
  have hN : m + (defectDAG w m).1.length + 1 ≤ (defectGateCoeff w + 2) * S ^ E := by
    have hrw : (defectGateCoeff w + 2) * S ^ E = defectGateCoeff w * S ^ E + 2 * S ^ E :=
      Nat.add_mul _ _ _
    omega
  have hsq : (m + (defectDAG w m).1.length + 1) ^ 2 ≤ ((defectGateCoeff w + 2) * S ^ E) ^ 2 :=
    Nat.pow_le_pow_left hN 2
  have hmul := Nat.mul_le_mul_left 52 hsq
  have hexp : E * 2 = defectPolyExp w := by dsimp only [E, defectPolyExp]; omega
  have hrw2 : 52 * ((defectGateCoeff w + 2) * S ^ E) ^ 2 =
      defectPolyCoeff w * S ^ defectPolyExp w := by
    rw [Nat.mul_pow, ← Nat.pow_mul, hexp, ← Nat.mul_assoc]
    rfl
  rw [hrw2] at hmul
  exact Nat.le_trans henc hmul

/-- `defectFormulaWord w m` is satisfiable iff candidate `w` has a local Bellman or malformedness defect at input length `m`. -/
theorem satWord_defectFormulaWord_iff (w m : Nat) :
    satWord (defectFormulaWord w m) = true ↔
      ∃ xs : Word, xs.length = m ∧ hasLocalDefect w xs = true := by
  obtain ⟨hwf, hout, _, hev⟩ := defectDAG_spec w m
  rw [defectFormulaWord_eq, satWord_encodeFormula_iff]
  exact (satisfiable_compileDAG_iff hwf hout).trans
    (exists_congr fun xs => and_congr_right fun hxs => by rw [hev xs hxs])

/-- Concrete strengthening of the 1-query impossibility on the candidate's own defect formula:
`alwaysTrueCand` has a genuine defect at `m = 0` (`[]`), so `defectFormulaWord alwaysTrueCand 0`
is satisfiable, and `alwaysTrueCand` outputs `some true = some (satWord Ψ)` on its own defect
Tseitin formula `Ψ`! -/
theorem alwaysTrueCand_agrees_on_own_defect_formula :
    let Ψ := defectFormulaWord alwaysTrueCand 0
    hasLocalDefect alwaysTrueCand [] = true ∧
      satWord Ψ = true ∧
      CodedClockedFamily.run alwaysTrueCand Ψ = some (satWord Ψ) := by
  have hdef : hasLocalDefect alwaysTrueCand [] = true := alwaysTrueCand_defect_nil
  have hsat : satWord (defectFormulaWord alwaysTrueCand 0) = true :=
    (satWord_defectFormulaWord_iff alwaysTrueCand 0).mpr ⟨[], rfl, hdef⟩
  exact ⟨hdef, hsat, alwaysTrueCand_agrees_on_satisfiable hsat⟩

/-- Explicit `Primrec` polynomial-size Gutfreund–Shaltiel–Ta-Shma refuter candidate list for
candidate `w` at defect length `m`: runs `selfReduceWord` for `defectVarCount w m` (`< |Ψ(w, m)|`)
queries on `Ψ(w, m) := defectFormulaWord w m`, then appends `defectCandidates (assign.take m)`. -/
def gstRefuterCandidates (w m : Nat) : List Word :=
  let Ψ := defectFormulaWord w m
  let res := selfReduceWord w (defectVarCount w m) Ψ
  res.2 ++ defectCandidates (res.1.take m)

/-- The GST refuter candidate generator `gstRefuterCandidates` is primitive recursive in `(w, m)`. -/
theorem gstRefuterCandidates_primrec : Primrec₂ gstRefuterCandidates := by
  let Dom := Nat × Nat
  let _ : Primcodable Dom := inferInstance
  have pw : Primrec (fun a : Dom => a.1) := Primrec.fst
  have pm : Primrec (fun a : Dom => a.2) := Primrec.snd
  have dvc : Primrec (fun a : Dom => defectVarCount a.1 a.2) :=
    Primrec.succ.comp (Primrec.nat_add.comp pm
      (Primrec.list_length.comp (Primrec.fst.comp defectDAG_primrec)))
  have psi := defectFormulaWord_primrec.comp pw pm
  have sr := selfReduceWord_primrec.comp (pw.pair (dvc.pair psi))
  have takeM := Primrec.list_take.comp pm (Primrec.fst.comp sr)
  exact (Primrec.list_append.comp (Primrec.snd.comp sr)
    (defectCandidates_primrec.comp takeM)).to₂

/-- `gstRefuterCandidates w m` outputs at most `(defectFormulaWord w m).length + 2` candidate counterexample words. -/
theorem gstRefuterCandidates_length_le (w m : Nat) :
    (gstRefuterCandidates w m).length ≤ (defectFormulaWord w m).length + 2 := by
  have hlt := defectVarCount_lt_defectFormulaWord_length w m
  have hdc := defectCandidates_length_le_three
    ((selfReduceWord w (defectVarCount w m) (defectFormulaWord w m)).1.take m)
  simp only [gstRefuterCandidates, List.length_append, selfReduceWord_visited_length]
  omega

/-- Every candidate counterexample emitted by `gstRefuterCandidates w m` has bit-length at most `(defectFormulaWord w m).length`. -/
theorem gstRefuterCandidates_mem_length_le (w m : Nat) :
    ∀ y ∈ gstRefuterCandidates w m, y.length ≤ (defectFormulaWord w m).length := by
  intro y hy
  have hm_lt : m < (defectFormulaWord w m).length :=
    Nat.lt_trans (by dsimp only [defectVarCount]; omega)
      (defectVarCount_lt_defectFormulaWord_length w m)
  simp only [gstRefuterCandidates, defectFormulaWord_eq, selfReduceWord_encodeFormula,
    List.mem_append] at hy
  rcases hy with hvis | hcand
  · rw [defectFormulaWord_eq]
    exact Nat.le_of_lt (candidateSelfReduce_visited_length_lt w (defectFormula w m) y hvis)
  · have hlen_le := defectCandidates_mem_length_le hcand
    have htake_le : ((candidateSelfReduce w (defectFormula w m)).1.take m).length ≤ m :=
      List.length_take_le _ _
    omega

/-- **Unconditional GST Self-Reduction Refuter (`gst_self_reduction_refuter`):**
Whenever candidate `w` has a local defect of length `m`, the explicit polynomial-size `Primrec`
list `gstRefuterCandidates w m` (computed using `defectVarCount w m < |defectFormulaWord w m|`
calls to `CodedClockedFamily.run w`) contains an explicit word `y` of length
`≤ |defectFormulaWord w m|` on which `CodedClockedFamily.run w y ≠ some (satWord y)`. -/
theorem gst_self_reduction_refuter {w m : Nat}
    (hdef : ∃ xs : Word, xs.length = m ∧ hasLocalDefect w xs = true) :
    ∃ y ∈ gstRefuterCandidates w m,
      y.length ≤ (defectFormulaWord w m).length ∧
        CodedClockedFamily.run w y ≠ some (satWord y) := by
  have hsatW : satWord (defectFormulaWord w m) = true :=
    (satWord_defectFormulaWord_iff w m).mpr hdef
  rw [defectFormulaWord_eq, satWord_encodeFormula] at hsatW
  rcases selfReduce_dichotomy w (defectFormula w m) hsatW with heval | ⟨y, hy, hlen, hne⟩
  · obtain ⟨hwf, hout, _, hspec⟩ := defectDAG_spec w m
    obtain ⟨htake, hwire⟩ := compileDAG_eval_extract_take hwf hout
      (candidateSelfReduce_assign_length w (defectFormula w m)) heval
    rw [hspec _ htake] at hwire
    obtain ⟨y, hy, _, hne⟩ := defect_yields_explicit_counterexample hwire
    have hmem : y ∈ gstRefuterCandidates w m := by
      simp only [gstRefuterCandidates, defectFormulaWord_eq, selfReduceWord_encodeFormula]
      exact List.mem_append_right _ hy
    exact ⟨y, hmem, gstRefuterCandidates_mem_length_le w m y hmem, hne⟩
  · have hmem : y ∈ gstRefuterCandidates w m := by
      simp only [gstRefuterCandidates, defectFormulaWord_eq, selfReduceWord_encodeFormula]
      exact List.mem_append_left _ hy
    exact ⟨y, hmem, defectFormulaWord_eq w m ▸ hlen, hne⟩

/-- Language `L` belongs to `InP` iff some clocked candidate index `w` satisfies `CorrectWithinClock CodedClockedFamily.run L w`. -/
theorem inP_iff_exists_correctWithinClock (L : Word → Bool) :
    InP L ↔ ∃ w : Nat, CorrectWithinClock CodedClockedFamily.run L w := by
  constructor
  · rintro ⟨p, c, k, hp⟩
    refine ⟨CodedClockedFamily.index (Encodable.encode p) c k, fun xs => ?_⟩
    simpa [CodedClockedFamily.run_index, PNP.BinaryMachine.evalCode_encode] using hp xs
  · rintro ⟨w, hw⟩
    exact ⟨defectProg w, defectCoeff w, defectExp w, fun xs => (run_eq_evaluate_defect w xs) ▸ hw xs⟩

/-- **Exact Uniform Refuter Equivalence (`not_inP_satWord_iff_gst_refuter`):**
`satWord ∉ InP` if and only if for every packed polynomial-time candidate `w : Nat`, there is a
defect length `m : Nat` such that `gstRefuterCandidates w m` contains an explicit counterexample
`y` refuting `CodedClockedFamily.run w y = some (satWord y)`. -/
theorem not_inP_satWord_iff_gst_refuter :
    ¬InP satWord ↔
      ∀ w : Nat, ∃ m : Nat, ∃ y ∈ gstRefuterCandidates w m,
        CodedClockedFamily.run w y ≠ some (satWord y) := by
  rw [inP_iff_exists_correctWithinClock]
  constructor
  · intro hnot w
    have hnw : ¬CorrectWithinClock CodedClockedFamily.run satWord w := fun hc => hnot ⟨w, hc⟩
    obtain ⟨xs, hdef⟩ := (not_correctWithinClock_iff_exists_defect w).mp hnw
    obtain ⟨y, hy, _, hne⟩ := gst_self_reduction_refuter ⟨xs, rfl, hdef⟩
    exact ⟨xs.length, y, hy, hne⟩
  · rintro hall ⟨w, hw⟩
    obtain ⟨m, y, _, hne⟩ := hall w
    exact hne (hw y)

/-- Length-bounded alias of `not_inP_satWord_iff_gst_refuter`. -/
theorem not_inP_iff_uniform_self_reduction_refuter :
    ¬InP satWord ↔
      ∀ w : Nat, ∃ m : Nat, ∃ y ∈ gstRefuterCandidates w m,
        y.length ≤ (defectFormulaWord w m).length ∧
          CodedClockedFamily.run w y ≠ some (satWord y) := by
  rw [not_inP_satWord_iff_gst_refuter]
  constructor
  · intro hall w
    obtain ⟨m, y, hy, hne⟩ := hall w
    exact ⟨m, y, hy, gstRefuterCandidates_mem_length_le w m y hy, hne⟩
  · intro hall w
    obtain ⟨m, y, hy, _, hne⟩ := hall w
    exact ⟨m, y, hy, hne⟩

end PNP.UniformSATRefuter
