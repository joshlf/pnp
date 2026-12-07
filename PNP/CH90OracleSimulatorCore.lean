/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CH90LucasBinomialAndModPCore

/-!
# Cai–Hemachandra (1990): Oracle-Free Memoized Simulator for Clocked `OracleProg`

This module provides the universal oracle-free compilation infrastructure required for the
Papadimitriou–Zachos / Cai–Hemachandra oracle self-closure theorems `Mod_p P^{Mod_p P} = Mod_p P`
and `⊕P^{⊕P} = ⊕P` in Jin-Yi Cai and Lane A. Hemachandra, *On the Power of Parity Polynomial Time*,
Mathematical Systems Theory 23(2):95–106, 1990 (`doi:10.1007/bf02090768`; 6th STACS '89,
LNCS 349, pp. 229–240, `doi:10.1007/bfb0028987`).

## Main Results

1. **Deduplicated Query-Answer Log (`encLog`, `lookupLog`, `oracleOfLog`, `lookupLogProg`):**
   Self-delimiting encoding of a `Nodup`-keyed oracle query log `List (Bool × Word)` together with
   an oracle-free polynomial-time lookup program `lookupLogProg`.
2. **Universal Oracle-Free Compilation (`compileOracleSim`, `simEval`, `runProg_compileOracleSim_val`):**
   Compiles any clocked `OracleProg` `p` (with arbitrary nested `.query` instructions) into an
   oracle-free program `compileOracleSim p` that answers each fresh oracle query from a guessed
   answer stream `ans` and memoizes repeated queries from the log.
3. **Soundness & True-Oracle Uniqueness (`simEval_sound`, `simEval_true_oracle_unique`):**
   Every simulated execution induces a genuine functional oracle `oracleOfLog log'` agreeing with
   the entire final log; moreover, for any true oracle `A` and sufficiently long answer stream `ans`,
   there is a unique prefix `trueAns` consistent with `A`, reproducing the exact output of
   `runProg p A x`.
4. **Universal Polynomial Step Bound (`compileOracleSim_steps_le`):**
   For every program `p : OracleProg`, there exist constants `C, d : ℕ` such that on every valid
   log-consistent state bounded by potential `U`, `compileOracleSim p` executes in at most
   `C * (runProg p A x).steps * U ^ d` steps.
-/

namespace PNP.CH90OracleSimulatorCore

open PNP.CH90LucasBinomialAndModPCore

/-- `runIter` output `.val` depends only on `acc.val`, not on `acc.steps` or `acc.queries`. -/
theorem runIter_val_congr_acc (runStep : Word → ProgResult) (x : Word) :
    ∀ (k : Nat) (a₁ a₂ : ProgResult), a₁.val = a₂.val →
      (runIter runStep x k a₁).val = (runIter runStep x k a₂).val
  | 0, _, _, h => h
  | k + 1, a₁, a₂, h => by
      simp only [runIter]
      exact runIter_val_congr_acc runStep x k _ _ (by simp [h])

/-! ## Section 3: Papadimitriou–Zachos / Cai–Hemachandra Oracle Self-Closure (`⊕P^{⊕P} = ⊕P`) -/

/-- Self-delimiting encoding of a deduplicated oracle query-answer log `List (Bool × Word)`. -/
def encLog : List (Bool × Word) → Word
  | [] => []
  | (a, u) :: rest => pairWord (a :: u) (encLog rest)

/-- Looks up query `u` in a query-answer log, returning its recorded answer bit if present. -/
def lookupLog (u : Word) : List (Bool × Word) → Option Bool
  | [] => none
  | (a, v) :: rest => if v == u then some a else lookupLog u rest

/-- Length of `encLog` satisfies a simple additive recursion. -/
@[simp] theorem encLog_cons_length (a : Bool) (u : Word) (rest : List (Bool × Word)) :
    (encLog ((a, u) :: rest)).length = 2 * u.length + (encLog rest).length + 4 := by
  simp only [encLog, pairWord_length, List.length_cons]
  omega

/-- Length of `encLog (pref ++ base)` equals `(encLog pref).length + (encLog base).length`. -/
theorem encLog_append_length (pref base : List (Bool × Word)) :
    (encLog (pref ++ base)).length = (encLog pref).length + (encLog base).length := by
  induction pref with
  | nil => simp [encLog]
  | cons e rest ih =>
      rcases e with ⟨a, u⟩
      simp only [List.cons_append, encLog_cons_length, ih]
      omega

/-- If every query in `pref` has length at most `M`, then `(encLog pref).length ≤ pref.length * (2 * M + 4)`. -/
theorem encLog_length_le_mul (pref : List (Bool × Word)) (M : Nat)
    (hM : ∀ e ∈ pref, e.2.length ≤ M) :
    (encLog pref).length ≤ pref.length * (2 * M + 4) := by
  induction pref with
  | nil => simp [encLog]
  | cons e rest ih =>
      rcases e with ⟨a, u⟩
      have hu : u.length ≤ M := hM (a, u) (List.mem_cons_self ..)
      have hrest : (encLog rest).length ≤ rest.length * (2 * M + 4) :=
        ih fun e' he' => hM e' (List.mem_cons_of_mem _ he')
      simp only [encLog_cons_length, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Looking up a query in a `Nodup`-keyed log finds the exact bit of any entry in the log. -/
theorem lookupLog_of_mem_nodup : ∀ {log : List (Bool × Word)} {a : Bool} {u : Word},
    (log.map Prod.snd).Nodup → (a, u) ∈ log → lookupLog u log = some a
  | [], _, _, _, hmem => by cases hmem
  | (b, v) :: rest, a, u, hnd, hmem => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hmem with heq | htail
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        simp [lookupLog]
      · have hne : v ≠ u := fun h => hnd.1 (List.mem_map.mpr ⟨(a, u), htail, h.symm⟩)
        have hbeq : (v == u) = false := beq_eq_false_iff_ne.mpr hne
        simp only [lookupLog, hbeq, Bool.false_eq_true, ↓reduceIte]
        exact lookupLog_of_mem_nodup hnd.2 htail

/-- If `lookupLog u log = some a`, then `(a, u) ∈ log`. -/
theorem mem_of_lookupLog_eq_some : ∀ {log : List (Bool × Word)} {u : Word} {a : Bool},
    lookupLog u log = some a → (a, u) ∈ log
  | [], _, _, h => by simp [lookupLog] at h
  | (b, v) :: rest, u, a, h => by
      simp only [lookupLog] at h
      split_ifs at h with hvu
      · have heq : v = u := beq_iff_eq.mp hvu
        have ha : b = a := Option.some.inj h
        subst heq; subst ha
        exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (mem_of_lookupLog_eq_some h)

/-- `lookupLog u log = none` iff `u ∉ log.map Prod.snd`. -/
theorem lookupLog_eq_none_iff (u : Word) : ∀ (log : List (Bool × Word)),
    lookupLog u log = none ↔ u ∉ log.map Prod.snd
  | [] => by simp [lookupLog]
  | (b, v) :: rest => by
      simp only [lookupLog, List.map_cons, List.mem_cons, not_or]
      by_cases hvu : v = u
      · subst hvu; simp
      · have hbeq : (v == u) = false := beq_eq_false_iff_ne.mpr hvu
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, lookupLog_eq_none_iff u rest]
        exact ⟨fun h => ⟨Ne.symm hvu, h⟩, fun h => h.2⟩

/-- Canonical functional oracle extracted from a final deduplicated query log `log`. -/
def oracleOfLog (log : List (Bool × Word)) : Lang :=
  fun u => (lookupLog u log).getD false

/-- `oracleOfLog log` agrees with every entry in a `Nodup`-keyed log `log`. -/
theorem oracleOfLog_agrees {log : List (Bool × Word)} (hnd : (log.map Prod.snd).Nodup) :
    ∀ e ∈ log, oracleOfLog log e.2 = e.1 := by
  rintro ⟨a, u⟩ hmem
  simp [oracleOfLog, lookupLog_of_mem_nodup hnd hmem]

/-- Step body of `lookupLogProg`: scans `encLog` for key `u`.
Outer input: `env = pairWord u logW`. Acc: `pairWord found (pairWord ans cur)`. -/
def lookupLogStep : OracleProg :=
  let u := OracleProg.fst (.fst .id)
  let acc := OracleProg.snd .id
  let found := OracleProg.fst acc
  let cur := OracleProg.snd (.snd acc)
  let e := OracleProg.fst cur
  let rest := OracleProg.snd cur
  .ite found acc
    (.ite (.isPair cur)
      (.ite (.eqWord (.tail e) u)
        (.pair (.const [true]) (.pair (.head e) rest))
        (.pair (.const [false]) (.pair (.const [false]) rest)))
      acc)

/-- Oracle-free `OracleProg` implementing `lookupLog`: on `pairWord u (encLog log)`, returns
`pairWord [true] [a]` if `lookupLog u log = some a`, else `pairWord [false] [false]`. -/
def lookupLogProg : OracleProg :=
  let logW := OracleProg.snd .id
  let initAcc := OracleProg.pair (.const [false]) (.pair (.const [false]) logW)
  let res := OracleProg.iter logW initAcc lookupLogStep
  .pair (.fst res) (.fst (.snd res))

/-- `lookupLogProg` is oracle-free. -/
theorem lookupLogProg_isOracleFree : lookupLogProg.isOracleFree = true := rfl

/-- `lookupLogProg` runs in polynomial time on every input word. -/
theorem polyTimeProg_lookupLogProg : ∃ T, PolyTimeProg lookupLogProg T := by
  obtain ⟨Tstep, hstep⟩ : ∃ Ts, PolyTimeProg lookupLogStep Ts := by
    obtain ⟨Tid, hid⟩ := polyTimeProg_id
    obtain ⟨Tenv, henv⟩ := polyTimeProg_fst hid
    obtain ⟨Tu, hu⟩ := polyTimeProg_fst henv
    obtain ⟨Tacc, hacc⟩ := polyTimeProg_snd hid
    obtain ⟨Tf, hf⟩ := polyTimeProg_fst hacc
    obtain ⟨Ta1, ha1⟩ := polyTimeProg_snd hacc
    obtain ⟨Tcur, hcur⟩ := polyTimeProg_snd ha1
    obtain ⟨Tip, hip⟩ := polyTimeProg_isPair hcur
    obtain ⟨Te, he⟩ := polyTimeProg_fst hcur
    obtain ⟨Tr, hr⟩ := polyTimeProg_snd hcur
    obtain ⟨Th, hh⟩ := polyTimeProg_head he
    obtain ⟨Ttl, htl⟩ := polyTimeProg_tail he
    obtain ⟨Teq, heq⟩ := polyTimeProg_eqWord htl hu
    obtain ⟨Tct, hct⟩ := polyTimeProg_const [true]
    obtain ⟨Tcf, hcf⟩ := polyTimeProg_const [false]
    obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair hh hr
    obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair hct hp1
    obtain ⟨Tq1, hq1⟩ := polyTimeProg_pair hcf hr
    obtain ⟨Tq2, hq2⟩ := polyTimeProg_pair hcf hq1
    obtain ⟨Ti1, hi1⟩ := polyTimeProg_ite heq hp2 hq2
    obtain ⟨Ti2, hi2⟩ := polyTimeProg_ite hip hi1 hacc
    exact polyTimeProg_ite hf hacc hi2
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tlw, hlw⟩ := polyTimeProg_snd hid
  obtain ⟨Tcf, hcf⟩ := polyTimeProg_const [false]
  obtain ⟨Ti1, hi1⟩ := polyTimeProg_pair hcf hlw
  obtain ⟨Tini, hini⟩ := polyTimeProg_pair hcf hi1
  let inB : PolyBound := (PolyBound.linear.scale 3).add (PolyBound.const 12)
  let Sb : PolyBound := Tstep.comp inB
  let perIt : PolyBound := Sb.add ((PolyBound.linear.scale 3).add (PolyBound.const 16))
  let resB : PolyBound := ((Tlw.add Tini).add (PolyBound.linear.mul perIt)).add (PolyBound.const 20)
  refine ⟨(resB.scale 12).add (PolyBound.const 20), lookupLogProg_isOracleFree, fun z => ?_⟩
  have hlw_le : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hstepInv : ∀ acc : Word,
      acc.length ≤ z.length + 10 →
      (sndWord (sndWord acc)).length ≤ z.length →
      (runProg lookupLogStep emptyOracle (pairWord z acc)).steps ≤ Sb.eval z.length ∧
      (runProg lookupLogStep emptyOracle (pairWord z acc)).val.length ≤ z.length + 10 ∧
      (sndWord (sndWord (runProg lookupLogStep emptyOracle (pairWord z acc)).val)).length ≤ z.length := by
    intro acc hacc hcur
    have hpairLen : (pairWord z acc).length ≤ inB.eval z.length := by
      rw [pairWord_length]
      have h1 := PolyBound.le_eval_add (PolyBound.linear.scale 3) (PolyBound.const 12) z.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at h1
      dsimp only [inB]; omega
    have hS : (runProg lookupLogStep emptyOracle (pairWord z acc)).steps ≤ Sb.eval z.length :=
      Nat.le_trans (hstep.2 _)
        (Nat.le_trans (Tstep.eval_mono hpairLen) (PolyBound.le_eval_comp Tstep inB z.length))
    refine ⟨hS, ?_⟩
    simp only [lookupLogStep, runProg, fstWord_pairWord, sndWord_pairWord]
    cases hf' : wordToBool (fstWord acc)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hip' : isPairWord (sndWord (sndWord acc))
      · simp only [wordToBool_singleton, Bool.false_eq_true, ↓reduceIte]; exact ⟨hacc, hcur⟩
      · simp only [wordToBool_singleton, ↓reduceIte]
        have hrle : (sndWord (sndWord (sndWord acc))).length ≤ z.length :=
          Nat.le_trans (sndWord_length_le _) hcur
        cases heq' : ((fstWord (sndWord (sndWord acc))).tail == fstWord z)
        · simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_singleton,
            sndWord_pairWord]; omega
        · simp only [↓reduceIte, pairWord_length, List.length_singleton, sndWord_pairWord]; omega
    · simp only [↓reduceIte]; exact ⟨hacc, hcur⟩
  have hiterBound : ∀ (k : Nat) (acc : ProgResult),
      acc.val.length ≤ z.length + 10 →
      (sndWord (sndWord acc.val)).length ≤ z.length →
      (runIter (runProg lookupLogStep emptyOracle) z k acc).steps ≤
        acc.steps + k * (Sb.eval z.length + 3 * z.length + 13) := by
    intro k
    induction k with
    | zero => intro acc _ _; simp [runIter]
    | succ k ihk =>
        intro acc ha hc
        obtain ⟨hS, ha', hc'⟩ := hstepInv acc.val ha hc
        let nextAcc : ProgResult :=
          ⟨(runProg lookupLogStep emptyOracle (pairWord z acc.val)).val,
            acc.steps + (runProg lookupLogStep emptyOracle (pairWord z acc.val)).steps +
              2 * z.length + acc.val.length + 3,
            acc.queries ++ (runProg lookupLogStep emptyOracle (pairWord z acc.val)).queries⟩
        have hrec := ihk nextAcc ha' hc'
        change (runIter (runProg lookupLogStep emptyOracle) z k nextAcc).steps ≤ _
        calc (runIter (runProg lookupLogStep emptyOracle) z k nextAcc).steps
            ≤ nextAcc.steps + k * (Sb.eval z.length + 3 * z.length + 13) := hrec
          _ ≤ acc.steps + (k + 1) * (Sb.eval z.length + 3 * z.length + 13) := by
              dsimp only [nextAcc]
              have hm : (k + 1) * (Sb.eval z.length + 3 * z.length + 13) =
                  k * (Sb.eval z.length + 3 * z.length + 13) +
                  (Sb.eval z.length + 3 * z.length + 13) := by rw [Nat.add_mul, Nat.one_mul]
              rw [hm]; omega
  let resP : OracleProg :=
    .iter (.snd .id) (.pair (.const [false]) (.pair (.const [false]) (.snd .id))) lookupLogStep
  have hresSteps : (runProg resP emptyOracle z).steps ≤ resB.eval z.length := by
    let initAcc : ProgResult :=
      ⟨(runProg (.pair (.const [false]) (.pair (.const [false]) (.snd .id))) emptyOracle z).val,
        (runProg (.snd .id) emptyOracle z).steps +
          (runProg (.pair (.const [false]) (.pair (.const [false]) (.snd .id))) emptyOracle z).steps + 1,
        (runProg (.snd .id) emptyOracle z).queries ++
          (runProg (.pair (.const [false]) (.pair (.const [false]) (.snd .id))) emptyOracle z).queries⟩
    have hinitVal : initAcc.val = pairWord [false] (pairWord [false] (sndWord z)) := by
      simp [initAcc, runProg]
    have hinitLen : initAcc.val.length ≤ z.length + 10 := by
      rw [hinitVal]; simp only [pairWord_length, List.length_singleton]; omega
    have hinitCur : (sndWord (sndWord initAcc.val)).length ≤ z.length := by
      rw [hinitVal]; simp only [sndWord_pairWord]; exact hlw_le
    have hres := hiterBound (runProg (.snd .id) emptyOracle z).val.length initAcc hinitLen hinitCur
    have hper : Sb.eval z.length + 3 * z.length + 13 ≤ perIt.eval z.length := by
      have hp1 := PolyBound.le_eval_add Sb ((PolyBound.linear.scale 3).add (PolyBound.const 16)) z.length
      have hp2 := PolyBound.le_eval_add (PolyBound.linear.scale 3) (PolyBound.const 16) z.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at hp1 hp2
      dsimp only [perIt]; omega
    have hloop : (runProg (.snd .id) emptyOracle z).val.length *
        (Sb.eval z.length + 3 * z.length + 13) ≤ (PolyBound.linear.mul perIt).eval z.length := by
      have hll : (runProg (.snd .id) emptyOracle z).val.length = (sndWord z).length := by simp [runProg]
      rw [hll]; simp only [PolyBound.eval_mul, PolyBound.eval_linear]
      exact Nat.mul_le_mul (by omega) hper
    have h1 := hlw.2 z
    have h2 := hini.2 z
    have ha1 := PolyBound.le_eval_add Tlw Tini z.length
    have ha2 := PolyBound.le_eval_add (Tlw.add Tini) (PolyBound.linear.mul perIt) z.length
    have ha3 := PolyBound.le_eval_add ((Tlw.add Tini).add (PolyBound.linear.mul perIt))
      (PolyBound.const 20) z.length
    simp only [PolyBound.eval_const] at ha3
    change (runIter (runProg lookupLogStep emptyOracle) z (runProg (.snd .id) emptyOracle z).val.length
      initAcc).steps ≤ resB.eval z.length
    have hinitS : initAcc.steps = (runProg (.snd .id) emptyOracle z).steps +
        (runProg (.pair (.const [false]) (.pair (.const [false]) (.snd .id))) emptyOracle z).steps + 1 := rfl
    rw [hinitS] at hres
    dsimp only [resB]; omega
  have hresLen : (runProg resP emptyOracle z).val.length ≤ (runProg resP emptyOracle z).steps :=
    runProg_val_length_le_steps resP emptyOracle z
  have hfin : (runProg lookupLogProg emptyOracle z).steps ≤ 12 * resB.eval z.length + 20 := by
    change (runProg (.pair (.fst resP) (.fst (.snd resP))) emptyOracle z).steps ≤ _
    simp only [runProg]
    have hf1 := fstWord_length_le (runProg resP emptyOracle z).val
    have hs1 := sndWord_length_le (runProg resP emptyOracle z).val
    have hf2 := fstWord_length_le (sndWord (runProg resP emptyOracle z).val)
    omega
  have ha := PolyBound.le_eval_add (resB.scale 12) (PolyBound.const 20) z.length
  simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha
  omega

/-- Exact specification of `lookupLogProg` on `pairWord u (encLog log)`. -/
theorem runProg_lookupLogProg_val (u : Word) (log : List (Bool × Word)) :
    (runProg lookupLogProg emptyOracle (pairWord u (encLog log))).val =
    match lookupLog u log with
    | some a => pairWord [true] [a]
    | none => pairWord [false] [false] := by
  let env := pairWord u (encLog log)
  have hstay : ∀ (t : Nat) (b : Bool) (cur : Word),
      (runIter (runProg lookupLogStep emptyOracle) env t
        ⟨pairWord [true] (pairWord [b] cur), 1, []⟩).val =
      pairWord [true] (pairWord [b] cur) := by
    intro t
    induction t with
    | zero => intro b cur; rfl
    | succ t iht =>
        intro b cur
        let accW := pairWord [true] (pairWord [b] cur)
        have hst : (runProg lookupLogStep emptyOracle (pairWord env accW)).val = accW := by
          simp [lookupLogStep, accW, runProg, fstWord_pairWord, sndWord_pairWord]
        dsimp only [runIter]
        have hc := runIter_val_congr_acc (runProg lookupLogStep emptyOracle) env t
          ⟨(runProg lookupLogStep emptyOracle (pairWord env accW)).val,
            1 + (runProg lookupLogStep emptyOracle (pairWord env accW)).steps +
              2 * env.length + accW.length + 3,
            [] ++ (runProg lookupLogStep emptyOracle (pairWord env accW)).queries⟩
          ⟨accW, 1, []⟩ hst
        dsimp only [accW] at hc
        rw [hc]
        exact iht b cur
  have hscan : ∀ (t : Nat) (curLog : List (Bool × Word)),
      curLog.length ≤ t →
      let out := (runIter (runProg lookupLogStep emptyOracle) env t
        ⟨pairWord [false] (pairWord [false] (encLog curLog)), 1, []⟩).val
      pairWord (fstWord out) (fstWord (sndWord out)) =
        match lookupLog u curLog with
        | some a => pairWord [true] [a]
        | none => pairWord [false] [false] := by
    intro t
    induction t with
    | zero =>
        intro curLog hle
        cases curLog with
        | nil => simp [runIter, lookupLog, fstWord_pairWord, sndWord_pairWord]
        | cons _ _ => simp at hle
    | succ t iht =>
        intro curLog hle
        cases curLog with
        | nil =>
            let accW := pairWord [false] (pairWord [false] [])
            have hst : (runProg lookupLogStep emptyOracle (pairWord env accW)).val = accW := by
              simp [lookupLogStep, accW, runProg, fstWord_pairWord, sndWord_pairWord, isPairWord,
                unpairWord]
            dsimp only [runIter, encLog]
            have hc := runIter_val_congr_acc (runProg lookupLogStep emptyOracle) env t
              ⟨(runProg lookupLogStep emptyOracle (pairWord env accW)).val,
                1 + (runProg lookupLogStep emptyOracle (pairWord env accW)).steps +
                  2 * env.length + accW.length + 3,
                [] ++ (runProg lookupLogStep emptyOracle (pairWord env accW)).queries⟩
              ⟨accW, 1, []⟩ hst
            dsimp only [accW] at hc
            rw [hc]
            exact iht [] (Nat.zero_le t)
        | cons e rest =>
            rcases e with ⟨b, v⟩
            let accW := pairWord [false] (pairWord [false] (pairWord (b :: v) (encLog rest)))
            dsimp only [runIter, encLog, lookupLog]
            by_cases hvu : (v == u) = true
            · have hst : (runProg lookupLogStep emptyOracle (pairWord env accW)).val =
                  pairWord [true] (pairWord [b] (encLog rest)) := by
                simp [lookupLogStep, accW, env, runProg, fstWord_pairWord, sndWord_pairWord,
                  isPairWord_pairWord, hvu]
              have hc := runIter_val_congr_acc (runProg lookupLogStep emptyOracle) env t
                ⟨(runProg lookupLogStep emptyOracle (pairWord env accW)).val,
                  1 + (runProg lookupLogStep emptyOracle (pairWord env accW)).steps +
                    2 * env.length + accW.length + 3,
                  [] ++ (runProg lookupLogStep emptyOracle (pairWord env accW)).queries⟩
                ⟨pairWord [true] (pairWord [b] (encLog rest)), 1, []⟩ hst
              dsimp only [accW] at hc
              rw [hc, hstay]
              simp [hvu, fstWord_pairWord, sndWord_pairWord]
            · have hst : (runProg lookupLogStep emptyOracle (pairWord env accW)).val =
                  pairWord [false] (pairWord [false] (encLog rest)) := by
                simp [lookupLogStep, accW, env, runProg, fstWord_pairWord, sndWord_pairWord,
                  isPairWord_pairWord, hvu]
              have hc := runIter_val_congr_acc (runProg lookupLogStep emptyOracle) env t
                ⟨(runProg lookupLogStep emptyOracle (pairWord env accW)).val,
                  1 + (runProg lookupLogStep emptyOracle (pairWord env accW)).steps +
                    2 * env.length + accW.length + 3,
                  [] ++ (runProg lookupLogStep emptyOracle (pairWord env accW)).queries⟩
                ⟨pairWord [false] (pairWord [false] (encLog rest)), 1, []⟩ hst
              dsimp only [accW] at hc
              rw [hc]
              simp only [hvu]
              exact iht rest (by simp at hle; omega)
  have hlogLen : ∀ l : List (Bool × Word), l.length ≤ (encLog l).length := by
    intro l
    induction l with
    | nil => simp [encLog]
    | cons e rest ih =>
        rcases e with ⟨a, v⟩
        rw [encLog_cons_length]; simp only [List.length_cons]; omega
  have hcongr : ∀ (s : Nat) (qs : List Word),
      (runIter (runProg lookupLogStep emptyOracle) env (encLog log).length
        ⟨pairWord [false] (pairWord [false] (encLog log)), s, qs⟩).val =
      (runIter (runProg lookupLogStep emptyOracle) env (encLog log).length
        ⟨pairWord [false] (pairWord [false] (encLog log)), 1, []⟩).val :=
    fun _ _ => runIter_val_congr_acc _ env _ _ _ rfl
  simp only [lookupLogProg, runProg, sndWord_pairWord]
  dsimp only [env] at hcongr hscan
  rw [hcongr]
  exact hscan (encLog log).length log (hlogLen log)

/-! ### Oracle-Free Simulator Compilation (`compileOracleSim`, `simEval`) -/

/-- Unary state-threading combinator for `compileOracleSim`: executes `sp` once and applies `op`
to the returned value while preserving `(ansRem, log)`. -/
def simUnary (op : OracleProg → OracleProg) (sp : OracleProg) : OracleProg :=
  .comp (.pair (op (.fst .id)) (.snd .id)) sp

/-- Binary state-threading combinator for `compileOracleSim`: executes `sp` once, then `sq` once
on the updated `(ansRem, log)`, and combines the two outputs with `op`. -/
def simBinary (op : OracleProg → OracleProg → OracleProg) (sp sq : OracleProg) : OracleProg :=
  let s1 := OracleProg.pair (.fst .id) sp
  let s2 := OracleProg.pair (.fst (.snd .id))
    (.comp sq (.pair (.fst .id) (.snd (.snd .id))))
  let s3 := OracleProg.pair (op (.fst .id) (.fst (.snd .id))) (.snd (.snd .id))
  .comp s3 (.comp s2 s1)

/-- Compiles any `OracleProg` `p` into an oracle-free `OracleProg` executing `p` against a guessed
answer-bit stream `ansRem` and a deduplicated query-answer log `logW`.
Input: `pairWord x (pairWord ansRem logW)`. Output: `pairWord val (pairWord ansRem' logW')`. -/
def compileOracleSim : OracleProg → OracleProg
  | .const w => .pair (.const w) (.snd .id)
  | .id => .pair (.fst .id) (.snd .id)
  | .cons b p => simUnary (.cons b) (compileOracleSim p)
  | .isNil p => simUnary .isNil (compileOracleSim p)
  | .head p => simUnary .head (compileOracleSim p)
  | .tail p => simUnary .tail (compileOracleSim p)
  | .lenUnary p => simUnary .lenUnary (compileOracleSim p)
  | .zeros p => simUnary .zeros (compileOracleSim p)
  | .append p q => simBinary .append (compileOracleSim p) (compileOracleSim q)
  | .take n p => simBinary .take (compileOracleSim n) (compileOracleSim p)
  | .drop n p => simBinary .drop (compileOracleSim n) (compileOracleSim p)
  | .pair p q => simBinary .pair (compileOracleSim p) (compileOracleSim q)
  | .fst p => simUnary .fst (compileOracleSim p)
  | .snd p => simUnary .snd (compileOracleSim p)
  | .isPair p => simUnary .isPair (compileOracleSim p)
  | .eqWord p q => simBinary .eqWord (compileOracleSim p) (compileOracleSim q)
  | .ltWord p q => simBinary .ltWord (compileOracleSim p) (compileOracleSim q)
  | .lenLe p q => simBinary .lenLe (compileOracleSim p) (compileOracleSim q)
  | .notB p => simUnary .notB (compileOracleSim p)
  | .andB p q => simBinary .andB (compileOracleSim p) (compileOracleSim q)
  | .comp g f => .comp (compileOracleSim g) (compileOracleSim f)
  | .ite c t e =>
      let s1 := OracleProg.pair (.fst .id) (compileOracleSim c)
      let arg := OracleProg.pair (.fst .id) (.snd (.snd .id))
      .comp (.ite (.fst (.snd .id)) (.comp (compileOracleSim t) arg) (.comp (compileOracleSim e) arg)) s1
  | .iter b i s =>
      let s1 := OracleProg.pair (.fst .id) (compileOracleSim b)
      let s2 := OracleProg.pair (.fst .id)
        (.pair (.fst (.snd .id))
          (.comp (compileOracleSim i) (.pair (.fst .id) (.snd (.snd .id)))))
      let loopStep := OracleProg.comp (compileOracleSim s)
        (.pair (.pair (.fst (.fst .id)) (.fst (.snd .id))) (.snd (.snd .id)))
      .comp (.iter (.fst (.snd .id)) (.snd (.snd .id)) loopStep) (.comp s2 s1)
  | .query arg =>
      let s1 := compileOracleSim arg
      let s2 := OracleProg.pair .id (.comp lookupLogProg (.pair (.fst .id) (.snd (.snd .id))))
      let u := OracleProg.fst (.fst .id)
      let st := OracleProg.snd (.fst .id)
      let ans := OracleProg.fst st
      let logW := OracleProg.snd st
      let res := OracleProg.snd .id
      let found := OracleProg.fst res
      let bit := OracleProg.snd res
      let newBit := OracleProg.head ans
      let newEntry := OracleProg.ite newBit (.cons true u) (.cons false u)
      let miss := OracleProg.pair newBit (.pair (.tail ans) (.pair newEntry logW))
      .comp (.ite found (.pair bit st) miss) (.comp s2 s1)

/-- `compileOracleSim p` is ALWAYS oracle-free, even when `p` contains `.query` nodes. -/
theorem compileOracleSim_isOracleFree (p : OracleProg) :
    (compileOracleSim p).isOracleFree = true := by
  induction p with
  | const _ | id => rfl
  | cons _ _ ih | isNil _ ih | head _ ih | tail _ ih | lenUnary _ ih | zeros _ ih
  | fst _ ih | snd _ ih | isPair _ ih | notB _ ih =>
      simp [compileOracleSim, simUnary, OracleProg.isOracleFree, ih]
  | append _ _ ihp ihq | take _ _ ihp ihq | drop _ _ ihp ihq | pair _ _ ihp ihq
  | eqWord _ _ ihp ihq | ltWord _ _ ihp ihq | lenLe _ _ ihp ihq | andB _ _ ihp ihq =>
      simp [compileOracleSim, simBinary, OracleProg.isOracleFree, ihp, ihq]
  | comp _ _ ihg ihf => simp [compileOracleSim, OracleProg.isOracleFree, ihg, ihf]
  | ite _ _ _ ihc iht ihe => simp [compileOracleSim, OracleProg.isOracleFree, ihc, iht, ihe]
  | iter _ _ _ ihb ihi ihs => simp [compileOracleSim, OracleProg.isOracleFree, ihb, ihi, ihs]
  | query _ ih =>
      simp [compileOracleSim, OracleProg.isOracleFree, ih, lookupLogProg_isOracleFree]

/-- Pure mathematical iteration helper mirroring `compileOracleSim (.iter ...)`. -/
def simIter (f : Word → Word → List (Bool × Word) → Word × Word × List (Bool × Word))
    (x : Word) : Nat → Word → Word → List (Bool × Word) → Word × Word × List (Bool × Word)
  | 0, acc, ans, log => (acc, ans, log)
  | k + 1, acc, ans, log =>
      let r := f (pairWord x acc) ans log
      simIter f x k r.1 r.2.1 r.2.2

/-- Pure mathematical trace semantics of `compileOracleSim p`: returns `(val, ansRem', log')`.
Uses explicit tuple projections so every component reduces definitionally without stuck matches. -/
def simEval : OracleProg → Word → Word → List (Bool × Word) → Word × Word × List (Bool × Word)
  | .const w, _, ans, log => (w, ans, log)
  | .id, x, ans, log => (x, ans, log)
  | .cons b p, x, ans, log =>
      let r := simEval p x ans log; (b :: r.1, r.2.1, r.2.2)
  | .isNil p, x, ans, log =>
      let r := simEval p x ans log; ([r.1.isEmpty], r.2.1, r.2.2)
  | .head p, x, ans, log =>
      let r := simEval p x ans log; ([r.1.headD false], r.2.1, r.2.2)
  | .tail p, x, ans, log =>
      let r := simEval p x ans log; (r.1.tail, r.2.1, r.2.2)
  | .lenUnary p, x, ans, log =>
      let r := simEval p x ans log; (List.replicate r.1.length true, r.2.1, r.2.2)
  | .zeros p, x, ans, log =>
      let r := simEval p x ans log; (List.replicate r.1.length false, r.2.1, r.2.2)
  | .append p q, x, ans, log =>
      let r1 := simEval p x ans log; let r2 := simEval q x r1.2.1 r1.2.2
      (r1.1 ++ r2.1, r2.2.1, r2.2.2)
  | .take n p, x, ans, log =>
      let r1 := simEval n x ans log; let r2 := simEval p x r1.2.1 r1.2.2
      (r2.1.take r1.1.length, r2.2.1, r2.2.2)
  | .drop n p, x, ans, log =>
      let r1 := simEval n x ans log; let r2 := simEval p x r1.2.1 r1.2.2
      (r2.1.drop r1.1.length, r2.2.1, r2.2.2)
  | .pair p q, x, ans, log =>
      let r1 := simEval p x ans log; let r2 := simEval q x r1.2.1 r1.2.2
      (pairWord r1.1 r2.1, r2.2.1, r2.2.2)
  | .fst p, x, ans, log =>
      let r := simEval p x ans log; (fstWord r.1, r.2.1, r.2.2)
  | .snd p, x, ans, log =>
      let r := simEval p x ans log; (sndWord r.1, r.2.1, r.2.2)
  | .isPair p, x, ans, log =>
      let r := simEval p x ans log; ([isPairWord r.1], r.2.1, r.2.2)
  | .eqWord p q, x, ans, log =>
      let r1 := simEval p x ans log; let r2 := simEval q x r1.2.1 r1.2.2
      ([r1.1 == r2.1], r2.2.1, r2.2.2)
  | .ltWord p q, x, ans, log =>
      let r1 := simEval p x ans log; let r2 := simEval q x r1.2.1 r1.2.2
      ([wordLt r1.1 r2.1], r2.2.1, r2.2.2)
  | .lenLe p q, x, ans, log =>
      let r1 := simEval p x ans log; let r2 := simEval q x r1.2.1 r1.2.2
      ([decide (r1.1.length ≤ r2.1.length)], r2.2.1, r2.2.2)
  | .notB p, x, ans, log =>
      let r := simEval p x ans log; ([!wordToBool r.1], r.2.1, r.2.2)
  | .andB p q, x, ans, log =>
      let r1 := simEval p x ans log; let r2 := simEval q x r1.2.1 r1.2.2
      ([wordToBool r1.1 && wordToBool r2.1], r2.2.1, r2.2.2)
  | .comp g f, x, ans, log =>
      let r1 := simEval f x ans log; simEval g r1.1 r1.2.1 r1.2.2
  | .ite c t e, x, ans, log =>
      let r1 := simEval c x ans log
      if wordToBool r1.1 then simEval t x r1.2.1 r1.2.2 else simEval e x r1.2.1 r1.2.2
  | .iter b i s, x, ans, log =>
      let rb := simEval b x ans log; let ri := simEval i x rb.2.1 rb.2.2
      simIter (simEval s) x rb.1.length ri.1 ri.2.1 ri.2.2
  | .query arg, x, ans, log =>
      let r1 := simEval arg x ans log
      match lookupLog r1.1 r1.2.2 with
      | some a => ([a], r1.2.1, r1.2.2)
      | none => ([r1.2.1.headD false], r1.2.1.tail, (r1.2.1.headD false, r1.1) :: r1.2.2)


/-- Exact correspondence between `runProg (compileOracleSim p)` and `simEval p`. -/
theorem runProg_compileOracleSim_val (p : OracleProg) :
    ∀ (x ans : Word) (log : List (Bool × Word)),
      let r := simEval p x ans log
      (runProg (compileOracleSim p) emptyOracle (pairWord x (pairWord ans (encLog log)))).val =
      pairWord r.1 (pairWord r.2.1 (encLog r.2.2)) := by
  induction p with
  | const w => intro x ans log; simp [compileOracleSim, simEval, runProg, sndWord_pairWord]
  | id => intro x ans log; simp [compileOracleSim, simEval, runProg, fstWord_pairWord, sndWord_pairWord]
  | cons _ _ ih | isNil _ ih | head _ ih | tail _ ih | lenUnary _ ih | zeros _ ih
  | fst _ ih | snd _ ih | isPair _ ih | notB _ ih =>
      intro x ans log; simp only [compileOracleSim, simUnary, simEval, runProg]
      rw [ih x ans log]; simp [fstWord_pairWord, sndWord_pairWord]
  | append p _ ihp ihq | take p _ ihp ihq | drop p _ ihp ihq | pair p _ ihp ihq
  | eqWord p _ ihp ihq | ltWord p _ ihp ihq | lenLe p _ ihp ihq | andB p _ ihp ihq =>
      intro x ans log; simp only [compileOracleSim, simBinary, simEval, runProg, fstWord_pairWord]
      rw [ihp x ans log]; simp only [fstWord_pairWord, sndWord_pairWord]
      rw [ihq x (simEval p x ans log).2.1 (simEval p x ans log).2.2]
      simp [fstWord_pairWord, sndWord_pairWord]
  | comp _ f ihg ihf =>
      intro x ans log; simp only [compileOracleSim, simEval, runProg]
      rw [ihf x ans log]
      exact ihg (simEval f x ans log).1 (simEval f x ans log).2.1 (simEval f x ans log).2.2
  | ite c _ _ ihc iht ihe =>
      intro x ans log; simp only [compileOracleSim, simEval, runProg, fstWord_pairWord]
      rw [ihc x ans log]; simp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · exact iht x (simEval c x ans log).2.1 (simEval c x ans log).2.2
      · exact ihe x (simEval c x ans log).2.1 (simEval c x ans log).2.2
  | iter b i s ihb ihi ihs =>
      intro x ans log
      simp only [compileOracleSim, simEval, runProg, fstWord_pairWord]
      rw [ihb x ans log]; simp only [fstWord_pairWord, sndWord_pairWord]
      rw [ihi x (simEval b x ans log).2.1 (simEval b x ans log).2.2]
      let loopStep := OracleProg.comp (compileOracleSim s)
        (.pair (.pair (.fst (.fst .id)) (.fst (.snd .id))) (.snd (.snd .id)))
      let rb := simEval b x ans log
      let ri := simEval i x rb.2.1 rb.2.2
      let outerEnv := pairWord x (pairWord rb.1 (pairWord ri.1 (pairWord ri.2.1 (encLog ri.2.2))))
      have hloop : ∀ (k : Nat) (accW ansW : Word) (logL : List (Bool × Word))
          (st : Nat) (qs : List Word),
          (runIter (runProg loopStep emptyOracle) outerEnv k
            ⟨pairWord accW (pairWord ansW (encLog logL)), st, qs⟩).val =
          let r := simIter (simEval s) x k accW ansW logL
          pairWord r.1 (pairWord r.2.1 (encLog r.2.2)) := by
        intro k
        induction k with
        | zero => intro _ _ _ _ _; rfl
        | succ k ihk =>
            intro accW ansW logL _ _
            dsimp only [runIter, simIter]
            have hstepV : (runProg loopStep emptyOracle
                (pairWord outerEnv (pairWord accW (pairWord ansW (encLog logL))))).val =
                let r1 := simEval s (pairWord x accW) ansW logL
                pairWord r1.1 (pairWord r1.2.1 (encLog r1.2.2)) := by
              simp only [loopStep, outerEnv, runProg, fstWord_pairWord, sndWord_pairWord]
              exact ihs (pairWord x accW) ansW logL
            rw [hstepV]
            exact ihk _ _ _ _ _
      exact hloop _ _ _ _ _ _
  | query arg ih =>
      intro x ans log
      let r1 := simEval arg x ans log
      have h1 : (runProg (compileOracleSim arg) emptyOracle
          (pairWord x (pairWord ans (encLog log)))).val =
          pairWord r1.1 (pairWord r1.2.1 (encLog r1.2.2)) := ih x ans log
      have h2 : (runProg lookupLogProg emptyOracle (pairWord r1.1 (encLog r1.2.2))).val =
          match lookupLog r1.1 r1.2.2 with
          | some a => pairWord [true] [a]
          | none => pairWord [false] [false] := runProg_lookupLogProg_val r1.1 r1.2.2
      dsimp only [compileOracleSim]
      have hcompVal : ∀ g f z, (runProg (.comp g f) emptyOracle z).val =
          (runProg g emptyOracle (runProg f emptyOracle z).val).val := fun _ _ _ => rfl
      rw [hcompVal, hcompVal, h1]
      have hs2 : (runProg (OracleProg.pair .id
          (.comp lookupLogProg (.pair (.fst .id) (.snd (.snd .id))))) emptyOracle
          (pairWord r1.1 (pairWord r1.2.1 (encLog r1.2.2)))).val =
          pairWord (pairWord r1.1 (pairWord r1.2.1 (encLog r1.2.2)))
            (match lookupLog r1.1 r1.2.2 with
             | some a => pairWord [true] [a]
             | none => pairWord [false] [false]) := by
        simp only [runProg, fstWord_pairWord, sndWord_pairWord, h2]
      rw [hs2]
      cases hlu : lookupLog r1.1 r1.2.2 with
      | some a =>
          simp [simEval, r1, hlu, runProg, fstWord_pairWord, sndWord_pairWord]
      | none =>
          simp only [simEval, r1, hlu, runProg, fstWord_pairWord, sndWord_pairWord,
            wordToBool_singleton, Bool.false_eq_true, ↓reduceIte]
          cases r1.2.1.headD false <;> simp [encLog]

/-- Monotonic log extension soundness for `simEval`: every execution extends a `Nodup`-keyed log
by fresh distinct queries, never lengthens `ans`, and agrees with any oracle consistent with the
final log `r.2.2`. -/
theorem simEval_sound (p : OracleProg) :
    ∀ (x ans : Word) (log : List (Bool × Word)),
      (log.map Prod.snd).Nodup →
      let r := simEval p x ans log
      ∃ pref : List (Bool × Word),
        r.2.2 = pref ++ log ∧
        (r.2.2.map Prod.snd).Nodup ∧
        r.2.1.length ≤ ans.length ∧
        ∀ (A : Lang), (∀ e ∈ r.2.2, A e.2 = e.1) →
          r.1 = (runProg p A x).val ∧
          (∀ e ∈ pref, e.2 ∈ (runProg p A x).queries) ∧
          pref.length ≤ (runProg p A x).queries.length := by
  induction p with
  | const _ | id =>
      intro _ _ _ hnd
      exact ⟨[], rfl, hnd, le_rfl, fun _ _ => ⟨rfl, by simp, Nat.zero_le _⟩⟩
  | cons _ _ ih | isNil _ ih | head _ ih | tail _ ih | lenUnary _ ih | zeros _ ih
  | fst _ ih | snd _ ih | isPair _ ih | notB _ ih =>
      intro x ans log hnd
      obtain ⟨pref, hlog, hnd', hlen, hA⟩ := ih x ans log hnd
      refine ⟨pref, hlog, hnd', hlen, fun A hAg => ?_⟩
      obtain ⟨hv, hq, hql⟩ := hA A hAg
      exact ⟨by simp [simEval, runProg, hv], hq, hql⟩
  | append p _ ihp ihq | take p _ ihp ihq | drop p _ ihp ihq | pair p _ ihp ihq
  | eqWord p _ ihp ihq | ltWord p _ ihp ihq | lenLe p _ ihp ihq | andB p _ ihp ihq =>
      intro x ans log hnd
      obtain ⟨p1, hlog1, hnd1, hlen1, hA1⟩ := ihp x ans log hnd
      obtain ⟨p2, hlog2, hnd2, hlen2, hA2⟩ :=
        ihq x (simEval p x ans log).2.1 (simEval p x ans log).2.2 hnd1
      refine ⟨p2 ++ p1, by dsimp only [simEval]; rw [hlog2, hlog1, List.append_assoc], hnd2,
        Nat.le_trans hlen2 hlen1, fun A hAg => ?_⟩
      have hAg1 : ∀ e ∈ (simEval p x ans log).2.2, A e.2 = e.1 := fun e he =>
        hAg e (by dsimp only [simEval]; rw [hlog2]; exact List.mem_append.mpr (Or.inr he))
      obtain ⟨hv1, hq1, hql1⟩ := hA1 A hAg1
      obtain ⟨hv2, hq2, hql2⟩ := hA2 A hAg
      refine ⟨by simp [simEval, runProg, hv1, hv2], fun e he => ?_, ?_⟩
      · simp only [runProg, List.mem_append]
        rcases List.mem_append.mp he with h2 | h1
        · exact Or.inr (hq2 e h2)
        · exact Or.inl (hq1 e h1)
      · simp only [runProg, List.length_append]; omega
  | comp _ f ihg ihf =>
      intro x ans log hnd
      obtain ⟨p1, hlog1, hnd1, hlen1, hA1⟩ := ihf x ans log hnd
      obtain ⟨p2, hlog2, hnd2, hlen2, hA2⟩ :=
        ihg (simEval f x ans log).1 (simEval f x ans log).2.1 (simEval f x ans log).2.2 hnd1
      refine ⟨p2 ++ p1, by dsimp only [simEval]; rw [hlog2, hlog1, List.append_assoc], hnd2,
        Nat.le_trans hlen2 hlen1, fun A hAg => ?_⟩
      have hAg1 : ∀ e ∈ (simEval f x ans log).2.2, A e.2 = e.1 := fun e he =>
        hAg e (by dsimp only [simEval]; rw [hlog2]; exact List.mem_append.mpr (Or.inr he))
      obtain ⟨hv1, hq1, hql1⟩ := hA1 A hAg1
      obtain ⟨hv2, hq2, hql2⟩ := hA2 A hAg
      refine ⟨by dsimp only [simEval, runProg]; rw [← hv1]; exact hv2, fun e he => ?_, ?_⟩
      · simp only [runProg, List.mem_append]
        rcases List.mem_append.mp he with h2 | h1
        · exact Or.inr (by rw [← hv1]; exact hq2 e h2)
        · exact Or.inl (hq1 e h1)
      · simp only [runProg, List.length_append, ← hv1]; omega
  | ite c t e ihc iht ihe =>
      intro x ans log hnd
      obtain ⟨p1, hlog1, hnd1, hlen1, hA1⟩ := ihc x ans log hnd
      let rc := simEval c x ans log
      have hbr : ∀ (b : Bool) (br : OracleProg), wordToBool rc.1 = b →
          (∀ (hb : b = true), (simEval (.ite c t e) x ans log = simEval br x rc.2.1 rc.2.2) ∧
            ∀ A, wordToBool (runProg c A x).val = true →
              runProg (.ite c t e) A x =
              ⟨(runProg br A x).val, (runProg c A x).steps + (runProg br A x).steps + 1,
                (runProg c A x).queries ++ (runProg br A x).queries⟩) →
          (∀ (hb : b = false), (simEval (.ite c t e) x ans log = simEval br x rc.2.1 rc.2.2) ∧
            ∀ A, wordToBool (runProg c A x).val = false →
              runProg (.ite c t e) A x =
              ⟨(runProg br A x).val, (runProg c A x).steps + (runProg br A x).steps + 1,
                (runProg c A x).queries ++ (runProg br A x).queries⟩) →
          (∀ x' a' l', (l'.map Prod.snd).Nodup →
            let r := simEval br x' a' l'
            ∃ pref, r.2.2 = pref ++ l' ∧ (r.2.2.map Prod.snd).Nodup ∧ r.2.1.length ≤ a'.length ∧
              ∀ A, (∀ u ∈ r.2.2, A u.2 = u.1) →
                r.1 = (runProg br A x').val ∧ (∀ u ∈ pref, u.2 ∈ (runProg br A x').queries) ∧
                pref.length ≤ (runProg br A x').queries.length) →
          let r := simEval (.ite c t e) x ans log
          ∃ pref, r.2.2 = pref ++ log ∧ (r.2.2.map Prod.snd).Nodup ∧ r.2.1.length ≤ ans.length ∧
            ∀ A, (∀ u ∈ r.2.2, A u.2 = u.1) →
              r.1 = (runProg (.ite c t e) A x).val ∧
              (∀ u ∈ pref, u.2 ∈ (runProg (.ite c t e) A x).queries) ∧
              pref.length ≤ (runProg (.ite c t e) A x).queries.length := by
        intro b br hb hT hF ihbr
        obtain ⟨hsim, hrun⟩ : simEval (.ite c t e) x ans log = simEval br x rc.2.1 rc.2.2 ∧
            ∀ A, wordToBool (runProg c A x).val = b →
              runProg (.ite c t e) A x =
              ⟨(runProg br A x).val, (runProg c A x).steps + (runProg br A x).steps + 1,
                (runProg c A x).queries ++ (runProg br A x).queries⟩ := by
          cases b
          · exact hF rfl
          · exact hT rfl
        obtain ⟨p2, hlog2, hnd2, hlen2, hA2⟩ := ihbr x rc.2.1 rc.2.2 hnd1
        refine ⟨p2 ++ p1, by rw [hsim, hlog2, hlog1, List.append_assoc], by rw [hsim]; exact hnd2,
          by rw [hsim]; exact Nat.le_trans hlen2 hlen1, fun A hAg => ?_⟩
        rw [hsim] at hAg ⊢
        have hAg1 : ∀ u ∈ rc.2.2, A u.2 = u.1 := fun u hu =>
          hAg u (by rw [hlog2]; exact List.mem_append.mpr (Or.inr hu))
        obtain ⟨hv1, hq1, hql1⟩ := hA1 A hAg1
        obtain ⟨hv2, hq2, hql2⟩ := hA2 A hAg
        have hrunA := hrun A (by rw [← hv1]; exact hb)
        refine ⟨by rw [hrunA]; exact hv2, fun u hu => ?_, ?_⟩
        · rw [hrunA]; simp only [List.mem_append]
          rcases List.mem_append.mp hu with h2 | h1
          · exact Or.inr (hq2 u h2)
          · exact Or.inl (hq1 u h1)
        · rw [hrunA]; simp only [List.length_append]; omega
      cases hc : wordToBool rc.1 with
      | true =>
          exact hbr true t hc (fun _ => ⟨by simp [simEval, rc, hc], fun A hA => by simp [runProg, hA]⟩)
            (fun h => by cases h) iht
      | false =>
          exact hbr false e hc (fun h => by cases h)
            (fun _ => ⟨by simp [simEval, rc, hc], fun A hA => by simp [runProg, hA]⟩) ihe
  | iter b i s ihb ihi ihs =>
      intro x ans log hnd
      obtain ⟨pb, hlogb, hndb, hlenb, hAb⟩ := ihb x ans log hnd
      obtain ⟨pi, hlogi, hndi, hleni, hAi⟩ :=
        ihi x (simEval b x ans log).2.1 (simEval b x ans log).2.2 hndb
      have hmemQ : ∀ (A : Lang) (t : Nat) (a0 : ProgResult) (q : Word),
          q ∈ a0.queries → q ∈ (runIter (runProg s A) x t a0).queries := by
        intro A t; induction t with
        | zero => intro _ _ hq; exact hq
        | succ t iht => intro _ _ hq; exact iht _ _ (List.mem_append.mpr (Or.inl hq))
      have hloop : ∀ (k : Nat) (accW ansW : Word) (logL : List (Bool × Word)),
          (logL.map Prod.snd).Nodup →
          let r := simIter (simEval s) x k accW ansW logL
          ∃ pl : List (Bool × Word),
            r.2.2 = pl ++ logL ∧ (r.2.2.map Prod.snd).Nodup ∧ r.2.1.length ≤ ansW.length ∧
            ∀ (A : Lang) (st : Nat) (qs : List Word), (∀ e ∈ r.2.2, A e.2 = e.1) →
              r.1 = (runIter (runProg s A) x k ⟨accW, st, qs⟩).val ∧
              (∀ e ∈ pl, e.2 ∈ (runIter (runProg s A) x k ⟨accW, st, qs⟩).queries) ∧
              qs.length + pl.length ≤ (runIter (runProg s A) x k ⟨accW, st, qs⟩).queries.length := by
        intro k; induction k with
        | zero =>
            intro _ _ _ hndL
            exact ⟨[], rfl, hndL, le_rfl, fun _ _ _ _ => ⟨rfl, by simp, by simp [runIter]⟩⟩
        | succ k ihk =>
            intro accW ansW logL hndL
            obtain ⟨ps1, hlogs1, hnds1, hlens1, hAs1⟩ := ihs (pairWord x accW) ansW logL hndL
            let r1 := simEval s (pairWord x accW) ansW logL
            obtain ⟨pl2, hlogl2, hndl2, hlenl2, hAl2⟩ := ihk r1.1 r1.2.1 r1.2.2 hnds1
            refine ⟨pl2 ++ ps1, by dsimp only [simIter]; rw [hlogl2, hlogs1, List.append_assoc],
              hndl2, Nat.le_trans hlenl2 hlens1, fun A st qs hAg => ?_⟩
            have hAg1 : ∀ e ∈ r1.2.2, A e.2 = e.1 := fun e he =>
              hAg e (by dsimp only [simIter]; rw [hlogl2]; exact List.mem_append.mpr (Or.inr he))
            obtain ⟨hv1, hq1, hql1⟩ := hAs1 A hAg1
            let qs' := qs ++ (runProg s A (pairWord x accW)).queries
            let st' := st + (runProg s A (pairWord x accW)).steps + 2 * x.length + accW.length + 3
            obtain ⟨hv2, hq2, hql2⟩ := hAl2 A st' qs' hAg
            refine ⟨by simpa [runIter, simIter, r1, hv1] using hv2, fun e he => ?_, ?_⟩
            · dsimp only [runIter]; rw [← hv1]
              rcases List.mem_append.mp he with h2 | h1
              · exact hq2 e h2
              · exact hmemQ A k _ e.2 (List.mem_append.mpr (Or.inr (hq1 e h1)))
            · dsimp only [runIter]; rw [← hv1]
              dsimp only [r1, st', qs'] at hql2 ⊢
              simp only [List.length_append] at hql2 ⊢; omega
      let rb := simEval b x ans log
      let ri := simEval i x rb.2.1 rb.2.2
      obtain ⟨pl, hlogl, hndl, hlenl, hAl⟩ := hloop rb.1.length ri.1 ri.2.1 ri.2.2 hndi
      refine ⟨pl ++ pi ++ pb,
        by dsimp only [simEval]; rw [hlogl, hlogi, hlogb, List.append_assoc, List.append_assoc],
        hndl, Nat.le_trans hlenl (Nat.le_trans hleni hlenb), fun A hAg => ?_⟩
      have hAgi : ∀ e ∈ ri.2.2, A e.2 = e.1 := fun e he =>
        hAg e (by dsimp only [simEval]; rw [hlogl]; exact List.mem_append.mpr (Or.inr he))
      have hAgb : ∀ e ∈ rb.2.2, A e.2 = e.1 := fun e he =>
        hAgi e (by dsimp only [ri]; rw [hlogi]; exact List.mem_append.mpr (Or.inr he))
      obtain ⟨hvb, hqb, hqlb⟩ := hAb A hAgb
      obtain ⟨hvi, hqi, hqli⟩ := hAi A hAgi
      let initQ := (runProg b A x).queries ++ (runProg i A x).queries
      let initS := (runProg b A x).steps + (runProg i A x).steps + 1
      obtain ⟨hvl, hql, hqll⟩ := hAl A initS initQ hAg
      refine ⟨by simpa [simEval, runProg, rb, ri, hvb, hvi] using hvl, fun e he => ?_, ?_⟩
      · simp only [runProg, ← hvb, ← hvi]
        rcases List.mem_append.mp he with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hql e h1
          · exact hmemQ A rb.1.length _ e.2 (List.mem_append.mpr (Or.inr (hqi e h2)))
        · exact hmemQ A rb.1.length _ e.2 (List.mem_append.mpr (Or.inl (hqb e h3)))
      · simp only [runProg, ← hvb, ← hvi]
        dsimp only [rb, ri, initS, initQ] at hqll ⊢
        simp only [List.length_append] at hqll ⊢; omega
  | query arg ih =>
      intro x ans log hnd
      obtain ⟨p1, hlog1, hnd1, hlen1, hA1⟩ := ih x ans log hnd
      let r1 := simEval arg x ans log
      cases hlu : lookupLog r1.1 r1.2.2 with
      | some a =>
          refine ⟨p1, by simpa [simEval, r1, hlu] using hlog1, by simpa [simEval, r1, hlu] using hnd1,
            by simpa [simEval, r1, hlu] using hlen1, fun A hAg => ?_⟩
          have hAg1 : ∀ e ∈ r1.2.2, A e.2 = e.1 := by simpa [simEval, r1, hlu] using hAg
          obtain ⟨hv1, hq1, hql1⟩ := hA1 A hAg1
          have haA : A r1.1 = a := hAg1 (a, r1.1) (mem_of_lookupLog_eq_some hlu)
          refine ⟨by simp [simEval, runProg, r1, hlu, ← hv1, haA],
            fun e he => by simp only [runProg, List.mem_append]; exact Or.inl (hq1 e he),
            by simp only [runProg, List.length_append, List.length_singleton]; omega⟩
      | none =>
          let a := r1.2.1.headD false
          have hnd2 : (((a, r1.1) :: r1.2.2).map Prod.snd).Nodup := by
            simp only [List.map_cons, List.nodup_cons]
            exact ⟨(lookupLog_eq_none_iff r1.1 r1.2.2).mp hlu, hnd1⟩
          have hsimEq : simEval (.query arg) x ans log =
              ([a], r1.2.1.tail, (a, r1.1) :: r1.2.2) := by simp [simEval, r1, hlu, a]
          refine ⟨(a, r1.1) :: p1,
            by rw [hsimEq]; exact congrArg (List.cons (a, r1.1)) hlog1,
            by rw [hsimEq]; exact hnd2,
            by rw [hsimEq]; dsimp only [r1]; simp only [List.length_tail]; omega, fun A hAg => ?_⟩
          rw [hsimEq] at hAg ⊢
          have haA : A r1.1 = a := hAg (a, r1.1) (List.mem_cons_self ..)
          have hAg1 : ∀ e ∈ r1.2.2, A e.2 = e.1 := fun e he => hAg e (List.mem_cons_of_mem _ he)
          obtain ⟨hv1, hq1, hql1⟩ := hA1 A hAg1
          refine ⟨by dsimp only [runProg]; rw [← hv1, haA], fun e he => ?_, ?_⟩
          · simp only [runProg, List.mem_append, List.mem_singleton]
            rcases List.mem_cons.mp he with rfl | htail
            · exact Or.inr hv1
            · exact Or.inl (hq1 e htail)
          · simp only [runProg, List.length_append, List.length_cons]; omega

/-- Uniqueness & existence of the true-oracle answer prefix for `simEval`. -/
theorem simEval_true_oracle_unique (p : OracleProg) (A : Lang) :
    ∀ (x : Word) (log : List (Bool × Word)),
      (log.map Prod.snd).Nodup →
      (∀ e ∈ log, A e.2 = e.1) →
      ∃ (trueAns : Word) (log' : List (Bool × Word)),
        trueAns.length ≤ (runProg p A x).queries.length ∧
        (log'.map Prod.snd).Nodup ∧
        (∀ e ∈ log', A e.2 = e.1) ∧
        (∀ tail : Word, simEval p x (trueAns ++ tail) log = ((runProg p A x).val, tail, log')) ∧
        (∀ (ans : Word), (runProg p A x).queries.length ≤ ans.length →
          (∀ e ∈ (simEval p x ans log).2.2, A e.2 = e.1) →
          ans = trueAns ++ (simEval p x ans log).2.1 ∧
          (simEval p x ans log).1 = (runProg p A x).val ∧
          (simEval p x ans log).2.2 = log') := by
  induction p with
  | const _ | id =>
      intro _ log hnd hAg
      exact ⟨[], log, Nat.zero_le _, hnd, hAg, fun _ => rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
  | cons _ _ ih | isNil _ ih | head _ ih | tail _ ih | lenUnary _ ih | zeros _ ih
  | fst _ ih | snd _ ih | isPair _ ih | notB _ ih =>
      intro x log hnd hAg
      obtain ⟨ta, l', hlen, hnd', hAg', hrun, huniq⟩ := ih x log hnd hAg
      refine ⟨ta, l', hlen, hnd', hAg', fun tail => by simp [simEval, runProg, hrun tail],
        fun ans ha hA' => ?_⟩
      obtain ⟨h1, h2, h3⟩ := huniq ans ha hA'
      exact ⟨h1, by simp [simEval, runProg, h2], h3⟩
  | append p q ihp ihq | take p q ihp ihq | drop p q ihp ihq | pair p q ihp ihq
  | eqWord p q ihp ihq | ltWord p q ihp ihq | lenLe p q ihp ihq | andB p q ihp ihq =>
      intro x log hnd hAg
      obtain ⟨ta1, l1, hlen1, hnd1, hAg1, hrun1, huniq1⟩ := ihp x log hnd hAg
      obtain ⟨ta2, l2, hlen2, hnd2, hAg2, hrun2, huniq2⟩ := ihq x l1 hnd1 hAg1
      refine ⟨ta1 ++ ta2, l2, by simp [runProg]; omega, hnd2, hAg2, fun tail => ?_,
        fun ans ha hA' => ?_⟩
      · dsimp only [simEval, runProg]; rw [List.append_assoc, hrun1 (ta2 ++ tail), hrun2 tail]
      · obtain ⟨_, _, hndp1, _, _⟩ := simEval_sound p x ans log hnd
        obtain ⟨_, hlog2, _, _, _⟩ := simEval_sound q x (simEval p x ans log).2.1
          (simEval p x ans log).2.2 hndp1
        have hA1 : ∀ e ∈ (simEval p x ans log).2.2, A e.2 = e.1 := fun e he =>
          hA' e (by dsimp only [simEval]; rw [hlog2]; exact List.mem_append.mpr (Or.inr he))
        simp only [runProg, List.length_append] at ha
        obtain ⟨h1a, h1v, h1l⟩ := huniq1 ans (by omega) hA1
        have hrem1Len : (runProg q A x).queries.length ≤ (simEval p x ans log).2.1.length := by
          have := congrArg List.length h1a; simp at this; omega
        have hA2 : ∀ e ∈ (simEval q x (simEval p x ans log).2.1 l1).2.2, A e.2 = e.1 := by
          simpa [simEval, h1l] using hA'
        obtain ⟨h2a, h2v, h2l⟩ := huniq2 (simEval p x ans log).2.1 hrem1Len hA2
        have haEq : ans = (ta1 ++ ta2) ++ (simEval q x (simEval p x ans log).2.1 l1).2.1 :=
          h1a.trans ((congrArg (ta1 ++ ·) h2a).trans (List.append_assoc _ _ _).symm)
        dsimp only [simEval]; rw [h1l]
        exact ⟨haEq, by simp [runProg, h1v, h2v], h2l⟩
  | comp g f ihg ihf =>
      intro x log hnd hAg
      obtain ⟨ta1, l1, hlen1, hnd1, hAg1, hrun1, huniq1⟩ := ihf x log hnd hAg
      obtain ⟨ta2, l2, hlen2, hnd2, hAg2, hrun2, huniq2⟩ := ihg (runProg f A x).val l1 hnd1 hAg1
      refine ⟨ta1 ++ ta2, l2, by simp [runProg]; omega, hnd2, hAg2, fun tail => ?_,
        fun ans ha hA' => ?_⟩
      · dsimp only [simEval, runProg]; rw [List.append_assoc, hrun1 (ta2 ++ tail), hrun2 tail]
      · obtain ⟨_, _, hndp1, _, _⟩ := simEval_sound f x ans log hnd
        obtain ⟨_, hlog2, _, _, _⟩ := simEval_sound g (simEval f x ans log).1
          (simEval f x ans log).2.1 (simEval f x ans log).2.2 hndp1
        have hA1 : ∀ e ∈ (simEval f x ans log).2.2, A e.2 = e.1 := fun e he =>
          hA' e (by dsimp only [simEval]; rw [hlog2]; exact List.mem_append.mpr (Or.inr he))
        simp only [runProg, List.length_append] at ha
        obtain ⟨h1a, h1v, h1l⟩ := huniq1 ans (by omega) hA1
        have hrem1Len : (runProg g A (runProg f A x).val).queries.length ≤
            (simEval f x ans log).2.1.length := by
          have := congrArg List.length h1a; simp at this; omega
        have hA2 : ∀ e ∈ (simEval g (runProg f A x).val (simEval f x ans log).2.1 l1).2.2,
            A e.2 = e.1 := by
          simpa [simEval, h1v, h1l] using hA'
        obtain ⟨h2a, h2v, h2l⟩ := huniq2 (simEval f x ans log).2.1 hrem1Len hA2
        have haEq : ans = (ta1 ++ ta2) ++
            (simEval g (runProg f A x).val (simEval f x ans log).2.1 l1).2.1 :=
          h1a.trans ((congrArg (ta1 ++ ·) h2a).trans (List.append_assoc _ _ _).symm)
        dsimp only [simEval, runProg]; rw [h1v, h1l]
        exact ⟨haEq, h2v, h2l⟩
  | ite c t e ihc iht ihe =>
      intro x log hnd hAg
      obtain ⟨ta1, l1, hlen1, hnd1, hAg1, hrun1, huniq1⟩ := ihc x log hnd hAg
      have hA1_of : ∀ (ans : Word), (∀ u ∈ (simEval (.ite c t e) x ans log).2.2, A u.2 = u.1) →
          ∀ u ∈ (simEval c x ans log).2.2, A u.2 = u.1 := by
        intro ans hA' u hu
        obtain ⟨_, _, hndp1, _, _⟩ := simEval_sound c x ans log hnd
        cases hcb : wordToBool (simEval c x ans log).1 with
        | true =>
            obtain ⟨_, hlog2, _, _, _⟩ := simEval_sound t x (simEval c x ans log).2.1
              (simEval c x ans log).2.2 hndp1
            exact hA' u (by simp only [simEval, hcb, ↓reduceIte]; rw [hlog2]; exact List.mem_append.mpr (Or.inr hu))
        | false =>
            obtain ⟨_, hlog2, _, _, _⟩ := simEval_sound e x (simEval c x ans log).2.1
              (simEval c x ans log).2.2 hndp1
            exact hA' u (by
              simp only [simEval, hcb, Bool.false_eq_true, ↓reduceIte]
              rw [hlog2]; exact List.mem_append.mpr (Or.inr hu))
      have hbr : ∀ (br : OracleProg) (b : Bool), wordToBool (runProg c A x).val = b →
          (∀ ans, wordToBool (simEval c x ans log).1 = b →
            simEval (.ite c t e) x ans log =
              simEval br x (simEval c x ans log).2.1 (simEval c x ans log).2.2) →
          runProg (.ite c t e) A x =
            ⟨(runProg br A x).val, (runProg c A x).steps + (runProg br A x).steps + 1,
              (runProg c A x).queries ++ (runProg br A x).queries⟩ →
          (∃ ta2 l2, ta2.length ≤ (runProg br A x).queries.length ∧
            (l2.map Prod.snd).Nodup ∧ (∀ u ∈ l2, A u.2 = u.1) ∧
            (∀ tail, simEval br x (ta2 ++ tail) l1 = ((runProg br A x).val, tail, l2)) ∧
            (∀ ans, (runProg br A x).queries.length ≤ ans.length →
              (∀ u ∈ (simEval br x ans l1).2.2, A u.2 = u.1) →
              ans = ta2 ++ (simEval br x ans l1).2.1 ∧
              (simEval br x ans l1).1 = (runProg br A x).val ∧
              (simEval br x ans l1).2.2 = l2)) →
          ∃ trueAns log', trueAns.length ≤ (runProg (.ite c t e) A x).queries.length ∧
            (log'.map Prod.snd).Nodup ∧ (∀ u ∈ log', A u.2 = u.1) ∧
            (∀ tail, simEval (.ite c t e) x (trueAns ++ tail) log =
              ((runProg (.ite c t e) A x).val, tail, log')) ∧
            (∀ ans, (runProg (.ite c t e) A x).queries.length ≤ ans.length →
              (∀ u ∈ (simEval (.ite c t e) x ans log).2.2, A u.2 = u.1) →
              ans = trueAns ++ (simEval (.ite c t e) x ans log).2.1 ∧
              (simEval (.ite c t e) x ans log).1 = (runProg (.ite c t e) A x).val ∧
              (simEval (.ite c t e) x ans log).2.2 = log') := by
        intro br b hcb hsimEq hrunEq ⟨ta2, l2, hlen2, hnd2, hAg2, hrun2, huniq2⟩
        refine ⟨ta1 ++ ta2, l2, by rw [hrunEq]; simp only [List.length_append]; omega,
          hnd2, hAg2, fun tail => ?_, fun ans ha hA' => ?_⟩
        · have h1 := hrun1 (ta2 ++ tail)
          have hcb' : wordToBool (simEval c x ((ta1 ++ ta2) ++ tail) log).1 = b := by
            rw [List.append_assoc, h1]; exact hcb
          rw [hsimEq _ hcb', List.append_assoc, h1, hrunEq]
          exact hrun2 tail
        · rw [hrunEq] at ha ⊢; simp only [List.length_append] at ha
          obtain ⟨h1a, h1v, h1l⟩ := huniq1 ans (by omega) (hA1_of ans hA')
          have hcb' : wordToBool (simEval c x ans log).1 = b := by rw [h1v]; exact hcb
          have hsE := hsimEq ans hcb'
          rw [hsE, h1l] at hA' ⊢
          have hrem1Len : (runProg br A x).queries.length ≤ (simEval c x ans log).2.1.length := by
            have := congrArg List.length h1a; simp at this; omega
          obtain ⟨h2a, h2v, h2l⟩ := huniq2 (simEval c x ans log).2.1 hrem1Len hA'
          exact ⟨h1a.trans ((congrArg (ta1 ++ ·) h2a).trans (List.append_assoc _ _ _).symm), h2v, h2l⟩
      cases hc : wordToBool (runProg c A x).val with
      | true => exact hbr t true hc (fun _ h => by simp [simEval, h]) (by simp [runProg, hc]) (iht x l1 hnd1 hAg1)
      | false => exact hbr e false hc (fun _ h => by simp [simEval, h]) (by simp [runProg, hc]) (ihe x l1 hnd1 hAg1)
  | iter b i s ihb ihi ihs =>
      intro x log hnd hAg
      obtain ⟨tab, lb, hlenb, hndb, hAgb, hrunb, huniqb⟩ := ihb x log hnd hAg
      obtain ⟨tai, li, hleni, hndi, hAgi, hruni, huniqi⟩ := ihi x lb hndb hAgb
      have hqMono : ∀ (t : Nat) (a0 : ProgResult),
          a0.queries.length ≤ (runIter (runProg s A) x t a0).queries.length := by
        intro t; induction t with
        | zero => intro _; exact le_rfl
        | succ t iht =>
            intro a0
            have := iht ⟨(runProg s A (pairWord x a0.val)).val,
              a0.steps + (runProg s A (pairWord x a0.val)).steps + 2 * x.length + a0.val.length + 3,
              a0.queries ++ (runProg s A (pairWord x a0.val)).queries⟩
            simp only [List.length_append] at this
            exact Nat.le_trans (Nat.le_add_right _ _) this
      have hExt : ∀ (t : Nat) (aW bW : Word) (lW : List (Bool × Word)),
          (lW.map Prod.snd).Nodup → ∃ p', (simIter (simEval s) x t aW bW lW).2.2 = p' ++ lW := by
        intro t; induction t with
        | zero => intro _ _ _ _; exact ⟨[], rfl⟩
        | succ t iht =>
            intro aW bW lW hndW
            obtain ⟨p1, hl1, hnd1', _, _⟩ := simEval_sound s (pairWord x aW) bW lW hndW
            obtain ⟨p2, hl2⟩ := iht _ _ _ hnd1'
            exact ⟨p2 ++ p1, by dsimp only [simIter]; rw [hl2, hl1, List.append_assoc]⟩
      have hloop : ∀ (k : Nat) (accW : Word) (logL : List (Bool × Word)) (st : Nat) (qs : List Word),
          (logL.map Prod.snd).Nodup → (∀ e ∈ logL, A e.2 = e.1) →
          ∃ (tal : Word) (lfin : List (Bool × Word)),
            qs.length + tal.length ≤ (runIter (runProg s A) x k ⟨accW, st, qs⟩).queries.length ∧
            (lfin.map Prod.snd).Nodup ∧ (∀ e ∈ lfin, A e.2 = e.1) ∧
            (∀ tail : Word, simIter (simEval s) x k accW (tal ++ tail) logL =
              ((runIter (runProg s A) x k ⟨accW, st, qs⟩).val, tail, lfin)) ∧
            (∀ (ans : Word),
              (runIter (runProg s A) x k ⟨accW, st, qs⟩).queries.length - qs.length ≤ ans.length →
              (∀ e ∈ (simIter (simEval s) x k accW ans logL).2.2, A e.2 = e.1) →
              ans = tal ++ (simIter (simEval s) x k accW ans logL).2.1 ∧
              (simIter (simEval s) x k accW ans logL).1 = (runIter (runProg s A) x k ⟨accW, st, qs⟩).val ∧
              (simIter (simEval s) x k accW ans logL).2.2 = lfin) := by
        intro k; induction k with
        | zero =>
            intro _ logL _ _ hndL hAgL
            exact ⟨[], logL, by simp [runIter], hndL, hAgL, fun _ => rfl,
              fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩
        | succ k ihk =>
            intro accW logL st qs hndL hAgL
            obtain ⟨ta1, l1, hlen1, hnd1, hAg1, hrun1, huniq1⟩ := ihs (pairWord x accW) logL hndL hAgL
            let acc1 := (runProg s A (pairWord x accW)).val
            let qs1 := qs ++ (runProg s A (pairWord x accW)).queries
            let st1 := st + (runProg s A (pairWord x accW)).steps + 2 * x.length + accW.length + 3
            obtain ⟨ta2, l2, hlen2, hnd2, hAg2, hrun2, huniq2⟩ := ihk acc1 l1 st1 qs1 hnd1 hAg1
            have hq1_le : qs.length + (runProg s A (pairWord x accW)).queries.length ≤
                (runIter (runProg s A) x k ⟨acc1, st1, qs1⟩).queries.length := by
              simpa [qs1, List.length_append] using hqMono k ⟨acc1, st1, qs1⟩
            have hqEq : (runIter (runProg s A) x (k + 1) ⟨accW, st, qs⟩).queries.length =
                (runIter (runProg s A) x k ⟨acc1, st1, qs1⟩).queries.length := rfl
            refine ⟨ta1 ++ ta2, l2, ?_, hnd2, hAg2, fun tail => ?_, fun ans ha hA' => ?_⟩
            · rw [hqEq]; dsimp only [qs1] at hlen2 ⊢; simp only [List.length_append] at hlen2 ⊢; omega
            · dsimp only [simIter, runIter]; rw [List.append_assoc, hrun1 (ta2 ++ tail)]; exact hrun2 tail
            · obtain ⟨_, _, hnds1, _, _⟩ := simEval_sound s (pairWord x accW) ans logL hndL
              obtain ⟨pRest, hpRest⟩ := hExt k (simEval s (pairWord x accW) ans logL).1
                (simEval s (pairWord x accW) ans logL).2.1 (simEval s (pairWord x accW) ans logL).2.2 hnds1
              have hA1 : ∀ e ∈ (simEval s (pairWord x accW) ans logL).2.2, A e.2 = e.1 := fun e he =>
                hA' e (by dsimp only [simIter]; rw [hpRest]; exact List.mem_append.mpr (Or.inr he))
              rw [hqEq] at ha
              obtain ⟨h1a, h1v, h1l⟩ := huniq1 ans (by omega) hA1
              have hrem1Len : (runIter (runProg s A) x k ⟨acc1, st1, qs1⟩).queries.length - qs1.length ≤
                  (simEval s (pairWord x accW) ans logL).2.1.length := by
                have hlenA := congrArg List.length h1a
                have hqs1L : qs1.length = qs.length + (runProg s A (pairWord x accW)).queries.length :=
                  List.length_append
                simp only [List.length_append] at hlenA; omega
              obtain ⟨h2a, h2v, h2l⟩ := huniq2 _ hrem1Len
                (by simpa [simIter, h1v, h1l, acc1] using hA')
              have haEq : ans = (ta1 ++ ta2) ++
                  (simIter (simEval s) x k acc1 (simEval s (pairWord x accW) ans logL).2.1 l1).2.1 :=
                h1a.trans ((congrArg (ta1 ++ ·) h2a).trans (List.append_assoc _ _ _).symm)
              dsimp only [simIter, runIter]; rw [h1v, h1l]
              exact ⟨haEq, h2v, h2l⟩
      let initQ := (runProg b A x).queries ++ (runProg i A x).queries
      let initS := (runProg b A x).steps + (runProg i A x).steps + 1
      obtain ⟨tal, lfin, hlenl, hndl, hAgl, hrunl, huniql⟩ :=
        hloop (runProg b A x).val.length (runProg i A x).val li initS initQ hndi hAgi
      have hinitQ_le : initQ.length ≤ (runIter (runProg s A) x (runProg b A x).val.length
          ⟨(runProg i A x).val, initS, initQ⟩).queries.length :=
        hqMono (runProg b A x).val.length ⟨(runProg i A x).val, initS, initQ⟩
      have hinitQLen : initQ.length = (runProg b A x).queries.length + (runProg i A x).queries.length :=
        List.length_append
      have hqTopEq : (runProg (.iter b i s) A x).queries.length =
          (runIter (runProg s A) x (runProg b A x).val.length
            ⟨(runProg i A x).val, initS, initQ⟩).queries.length := rfl
      refine ⟨tab ++ tai ++ tal, lfin, ?_, hndl, hAgl, fun tail => ?_, fun ans ha hA' => ?_⟩
      · rw [hqTopEq]; simp only [List.length_append]; omega
      · dsimp only [simEval, runProg]
        rw [List.append_assoc, List.append_assoc, hrunb (tai ++ (tal ++ tail)),
          hruni (tal ++ tail), hrunl tail]
      · obtain ⟨_, _, hndpb, _, _⟩ := simEval_sound b x ans log hnd
        obtain ⟨_, hlogi', hndpi, _, _⟩ := simEval_sound i x (simEval b x ans log).2.1
          (simEval b x ans log).2.2 hndpb
        let rb := simEval b x ans log
        let ri := simEval i x rb.2.1 rb.2.2
        obtain ⟨pLoop, hpLoop⟩ := hExt rb.1.length ri.1 ri.2.1 ri.2.2 hndpi
        have hAi' : ∀ e ∈ ri.2.2, A e.2 = e.1 := fun e he =>
          hA' e (by dsimp only [simEval]; rw [hpLoop]; exact List.mem_append.mpr (Or.inr he))
        have hAb' : ∀ e ∈ rb.2.2, A e.2 = e.1 := fun e he =>
          hAi' e (by dsimp only [ri]; rw [hlogi']; exact List.mem_append.mpr (Or.inr he))
        rw [hqTopEq] at ha
        obtain ⟨hba, hbv, hbl⟩ := huniqb ans (by omega) hAb'
        have hrembLen : (runProg i A x).queries.length ≤ (simEval b x ans log).2.1.length := by
          have := congrArg List.length hba; simp only [List.length_append] at this; omega
        have hAi'' : ∀ e ∈ (simEval i x (simEval b x ans log).2.1 lb).2.2, A e.2 = e.1 := by
          simpa [ri, rb, hbl] using hAi'
        obtain ⟨hia, hiv, hil⟩ := huniqi (simEval b x ans log).2.1 hrembLen hAi''
        have hremiLen :
            (runIter (runProg s A) x (runProg b A x).val.length
              ⟨(runProg i A x).val, initS, initQ⟩).queries.length - initQ.length ≤
            (simEval i x (simEval b x ans log).2.1 lb).2.1.length := by
          have h1 := congrArg List.length hba; have h2 := congrArg List.length hia
          simp only [List.length_append] at h1 h2; omega
        obtain ⟨hla, hlv, hll⟩ := huniql _ hremiLen
          (by simpa [simEval, rb, hbv, hbl, hiv, hil] using hA')
        have haEq : ans = (tab ++ tai ++ tal) ++
            (simIter (simEval s) x (runProg b A x).val.length (runProg i A x).val
              (simEval i x (simEval b x ans log).2.1 lb).2.1 li).2.1 := by
          have step2 : (simEval b x ans log).2.1 = (tai ++ tal) ++
              (simIter (simEval s) x (runProg b A x).val.length (runProg i A x).val
                (simEval i x (simEval b x ans log).2.1 lb).2.1 li).2.1 :=
            hia.trans ((congrArg (tai ++ ·) hla).trans (List.append_assoc _ _ _).symm)
          have step1 := hba.trans ((congrArg (tab ++ ·) step2).trans (List.append_assoc _ _ _).symm)
          simpa [List.append_assoc] using step1
        dsimp only [simEval, runProg]
        rw [hbv, hbl, hiv, hil]
        exact ⟨haEq, hlv, hll⟩
  | query arg ih =>
      intro x log hnd hAg
      obtain ⟨ta1, l1, hlen1, hnd1, hAg1, hrun1, huniq1⟩ := ih x log hnd hAg
      let u := (runProg arg A x).val
      have hA1_of : ∀ (ans : Word), (∀ e ∈ (simEval (.query arg) x ans log).2.2, A e.2 = e.1) →
          ∀ e ∈ (simEval arg x ans log).2.2, A e.2 = e.1 := by
        intro ans hA' e he
        cases hlu' : lookupLog (simEval arg x ans log).1 (simEval arg x ans log).2.2 with
        | some _ => exact hA' e (by simpa [simEval, hlu'] using he)
        | none => exact hA' e (by simp only [simEval, hlu']; exact List.mem_cons_of_mem _ he)
      cases hlu : lookupLog u l1 with
      | some a =>
          have haA : A u = a := hAg1 (a, u) (mem_of_lookupLog_eq_some hlu)
          refine ⟨ta1, l1, by simp [runProg]; omega, hnd1, hAg1,
            fun tail => by simp [simEval, runProg, hrun1 tail, u, hlu, haA],
            fun ans ha hA' => ?_⟩
          simp only [runProg, List.length_append, List.length_singleton] at ha
          obtain ⟨h1a, h1v, h1l⟩ := huniq1 ans (by omega) (hA1_of ans hA')
          dsimp only [simEval, runProg]; rw [h1v, h1l]
          dsimp only [u] at hlu haA
          rw [hlu]
          exact ⟨h1a, by rw [haA], rfl⟩
      | none =>
          have hnd2 : (((A u, u) :: l1).map Prod.snd).Nodup := by
            simp only [List.map_cons, List.nodup_cons]
            exact ⟨(lookupLog_eq_none_iff u l1).mp hlu, hnd1⟩
          have hAg2 : ∀ e ∈ (A u, u) :: l1, A e.2 = e.1 := fun e he => by
            rcases List.mem_cons.mp he with hEq | ht
            · cases hEq; rfl
            · exact hAg1 e ht
          refine ⟨ta1 ++ [A u], (A u, u) :: l1, by simp [runProg]; omega, hnd2, hAg2,
            fun tail => by simp [simEval, runProg, List.append_assoc, hrun1 (A u :: tail), u, hlu],
            fun ans ha hA' => ?_⟩
          simp only [runProg, List.length_append, List.length_singleton] at ha
          obtain ⟨h1a, h1v, h1l⟩ := huniq1 ans (by omega) (hA1_of ans hA')
          have hremPos : 1 ≤ (simEval arg x ans log).2.1.length := by
            have := congrArg List.length h1a; simp at this; omega
          cases hrem : (simEval arg x ans log).2.1 with
          | nil => simp [hrem] at hremPos
          | cons b bs =>
              have hA2 : ∀ e ∈ (b, u) :: l1, A e.2 = e.1 := by
                simpa [simEval, h1v, h1l, u, hlu, hrem] using hA'
              have hbEq : b = A u := (hA2 (b, u) (List.mem_cons_self ..)).symm
              subst hbEq
              have haEq : ans = (ta1 ++ [A u]) ++ bs := by
                rw [hrem] at h1a; simpa [List.append_assoc] using h1a
              dsimp only [simEval, runProg]; rw [h1v, h1l, hrem]
              dsimp only [u] at hlu haEq ⊢
              rw [hlu]
              exact ⟨haEq, by simp, by simp⟩

/-- Helper lemma: bounding `(encLog r.2.2).length` and output word length of `compileOracleSim q`
linearly in the invariant potential `U`. -/
private theorem compileOracleSim_outLen_le (q : OracleProg) (x ans : Word)
    (log : List (Bool × Word)) (A : Lang) (U : Nat)
    (hnd : (log.map Prod.snd).Nodup)
    (hAg : ∀ e ∈ (simEval q x ans log).2.2, A e.2 = e.1)
    (hU : (encLog log).length + (runProg q A x).steps * (2 * (runProg q A x).steps + 6) +
      x.length + ans.length + 1 ≤ U) :
    let r := simEval q x ans log
    r.1.length ≤ (runProg q A x).steps ∧
    r.2.1.length ≤ ans.length ∧
    (encLog r.2.2).length ≤ (encLog log).length +
      (runProg q A x).steps * (2 * (runProg q A x).steps + 4) ∧
    (runProg (compileOracleSim q) emptyOracle (pairWord x (pairWord ans (encLog log)))).val.length ≤
      5 * U := by
  obtain ⟨pref, hlog, _, hlen, hA⟩ := simEval_sound q x ans log hnd
  obtain ⟨hv, hq, hql⟩ := hA A hAg
  have hS : (runProg q A x).val.length ≤ (runProg q A x).steps := runProg_val_length_le_steps q A x
  have hqS : (runProg q A x).queries.length ≤ (runProg q A x).steps :=
    runProg_queries_length_le_steps q A x
  have hqLen : ∀ e ∈ pref, e.2.length ≤ (runProg q A x).steps := fun e he =>
    runProg_mem_queries_length_le_steps q A x e.2 (hq e he)
  have hprefEnc : (encLog pref).length ≤ (runProg q A x).steps * (2 * (runProg q A x).steps + 4) :=
    Nat.le_trans (encLog_length_le_mul pref _ hqLen)
      (Nat.mul_le_mul_right _ (Nat.le_trans hql hqS))
  have hlogEnc : (encLog (simEval q x ans log).2.2).length ≤
      (encLog log).length + (runProg q A x).steps * (2 * (runProg q A x).steps + 4) := by
    rw [hlog, encLog_append_length]; omega
  refine ⟨by rw [hv]; exact hS, hlen, hlogEnc, ?_⟩
  rw [runProg_compileOracleSim_val]
  simp only [pairWord_length]
  rw [hv]
  have h6S : 6 * (runProg q A x).steps ≤ (runProg q A x).steps * (2 * (runProg q A x).steps + 6) := by nlinarith
  have h46 : (runProg q A x).steps * (2 * (runProg q A x).steps + 4) ≤
      (runProg q A x).steps * (2 * (runProg q A x).steps + 6) := by nlinarith
  omega

/-- Inductive step-bound predicate for `compileOracleSim p`. -/
private def SimStepsBound (p : OracleProg) (C d : Nat) : Prop :=
  ∀ (x ans : Word) (log : List (Bool × Word)) (A : Lang) (U : Nat),
    (log.map Prod.snd).Nodup →
    (∀ e ∈ (simEval p x ans log).2.2, A e.2 = e.1) →
    (encLog log).length + (runProg p A x).steps * (2 * (runProg p A x).steps + 6) +
      x.length + ans.length + 1 ≤ U →
    (runProg (compileOracleSim p) emptyOracle (pairWord x (pairWord ans (encLog log)))).steps ≤
      C * (runProg p A x).steps * U ^ d

/-- Arithmetic helper: combines up to two recursive step bounds and a linear overhead `K * U`. -/
private theorem simSteps_combine {steps C₁ S₁ d₁ C₂ S₂ d₂ K S U dm : Nat}
    (h1 : steps ≤ C₁ * S₁ * U ^ d₁ + C₂ * S₂ * U ^ d₂ + K * U)
    (hS : S₁ + S₂ ≤ S) (hSpos : 1 ≤ S) (hU1 : 1 ≤ U)
    (hd1 : d₁ ≤ dm) (hd2 : d₂ ≤ dm) (hdm : 1 ≤ dm) :
    steps ≤ (max C₁ C₂ + K) * S * U ^ dm := by
  have hp1 : U ^ d₁ ≤ U ^ dm := Nat.pow_le_pow_right hU1 hd1
  have hp2 : U ^ d₂ ≤ U ^ dm := Nat.pow_le_pow_right hU1 hd2
  have hpU : U ≤ U ^ dm := by simpa [Nat.pow_one] using Nat.pow_le_pow_right hU1 hdm
  have ha : C₁ * S₁ * U ^ d₁ ≤ max C₁ C₂ * S₁ * U ^ dm :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) hp1
  have hb : C₂ * S₂ * U ^ d₂ ≤ max C₁ C₂ * S₂ * U ^ dm :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)) hp2
  have hSU : U ≤ S * U ^ dm := Nat.le_trans hpU (Nat.le_mul_of_pos_left _ hSpos)
  have hc : K * U ≤ K * S * U ^ dm := by
    calc K * U ≤ K * (S * U ^ dm) := Nat.mul_le_mul_left K hSU
      _ = K * S * U ^ dm := by ring
  have hsum : max C₁ C₂ * S₁ * U ^ dm + max C₁ C₂ * S₂ * U ^ dm ≤ max C₁ C₂ * S * U ^ dm := by
    calc max C₁ C₂ * S₁ * U ^ dm + max C₁ C₂ * S₂ * U ^ dm
        = max C₁ C₂ * (S₁ + S₂) * U ^ dm := by ring
      _ ≤ max C₁ C₂ * S * U ^ dm := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hS)
  have hlin : (max C₁ C₂ + K) * S * U ^ dm = max C₁ C₂ * S * U ^ dm + K * S * U ^ dm := by ring
  omega

/-- Helper step bound for all 10 unary constructors of `compileOracleSim`. -/
private theorem simSteps_unary (op : OracleProg → OracleProg) (q : OracleProg) {Cq dq : Nat}
    (hcomp : compileOracleSim (op q) = simUnary op (compileOracleSim q))
    (hop : ∀ w : Word, (runProg (op (.fst .id)) emptyOracle w).steps ≤ 12 * w.length + 20 ∧
      (runProg (op (.fst .id)) emptyOracle w).val.length ≤ 4 * w.length + 20)
    (hCq : SimStepsBound q Cq dq)
    (hSge : ∀ A x, (runProg q A x).steps + 1 ≤ (runProg (op q) A x).steps)
    (hlogEq : ∀ x ans log, (simEval (op q) x ans log).2.2 = (simEval q x ans log).2.2) :
    ∃ C d, SimStepsBound (op q) C d := by
  refine ⟨max Cq 0 + 300, max dq 1, fun x ans log A U hnd hAg hU => ?_⟩
  have hAgq : ∀ e ∈ (simEval q x ans log).2.2, A e.2 = e.1 := fun e he => hAg e (hlogEq x ans log ▸ he)
  have hSq : (runProg q A x).steps + 1 ≤ (runProg (op q) A x).steps := hSge A x
  have hUq : (encLog log).length + (runProg q A x).steps * (2 * (runProg q A x).steps + 6) +
      x.length + ans.length + 1 ≤ U := by nlinarith
  have h1 := hCq x ans log A U hnd hAgq hUq
  obtain ⟨_, _, _, houtW⟩ := compileOracleSim_outLen_le q x ans log A U hnd hAgq hUq
  rw [hcomp]; simp only [simUnary, runProg]
  set outW := (runProg (compileOracleSim q) emptyOracle (pairWord x (pairWord ans (encLog log)))).val
  obtain ⟨hopS, hopV⟩ := hop outW
  have hsnd := sndWord_length_le outW
  have htot : (runProg (compileOracleSim q) emptyOracle (pairWord x (pairWord ans (encLog log)))).steps +
      ((runProg (op (.fst .id)) emptyOracle outW).steps + (outW.length + 1 + outW.length + 1) +
        2 * (runProg (op (.fst .id)) emptyOracle outW).val.length + (sndWord outW).length + 3) + 1 ≤
      Cq * (runProg q A x).steps * U ^ dq + 0 * 0 * U ^ 0 + 300 * U := by omega
  exact simSteps_combine htot (by omega) (by omega) (by omega)
    (Nat.le_max_left _ _) (Nat.zero_le _) (Nat.le_max_right _ _)

/-- Helper step bound for all 8 binary constructors of `compileOracleSim`. -/
private theorem simSteps_binary (op : OracleProg → OracleProg → OracleProg) (q₁ q₂ : OracleProg)
    {C₁ d₁ C₂ d₂ : Nat}
    (hcomp : compileOracleSim (op q₁ q₂) = simBinary op (compileOracleSim q₁) (compileOracleSim q₂))
    (hop : ∀ w : Word,
      (runProg (op (.fst .id) (.fst (.snd .id))) emptyOracle w).steps ≤ 20 * w.length + 30 ∧
      (runProg (op (.fst .id) (.fst (.snd .id))) emptyOracle w).val.length ≤ 4 * w.length + 20)
    (hC₁ : SimStepsBound q₁ C₁ d₁) (hC₂ : SimStepsBound q₂ C₂ d₂)
    (hSge : ∀ A x, (runProg q₁ A x).steps + (runProg q₂ A x).steps + 1 ≤ (runProg (op q₁ q₂) A x).steps)
    (hlogEq : ∀ x ans log, (simEval (op q₁ q₂) x ans log).2.2 =
      (simEval q₂ x (simEval q₁ x ans log).2.1 (simEval q₁ x ans log).2.2).2.2) :
    ∃ C d, SimStepsBound (op q₁ q₂) C d := by
  let dm := max (max d₁ d₂) 1
  refine ⟨max C₁ C₂ + 2000, dm, fun x ans log A U hnd hAg hU => ?_⟩
  obtain ⟨_, _, hnd1, _, _⟩ := simEval_sound q₁ x ans log hnd
  let r1 := simEval q₁ x ans log
  obtain ⟨_, hlog2, _, _, _⟩ := simEval_sound q₂ x r1.2.1 r1.2.2 hnd1
  have hAg2 : ∀ e ∈ (simEval q₂ x r1.2.1 r1.2.2).2.2, A e.2 = e.1 := fun e he => hAg e (hlogEq x ans log ▸ he)
  have hAg1 : ∀ e ∈ r1.2.2, A e.2 = e.1 := fun e he => hAg2 e (by rw [hlog2]; exact List.mem_append.mpr (Or.inr he))
  have hS12 := hSge A x
  have hUq1 : (encLog log).length + (runProg q₁ A x).steps * (2 * (runProg q₁ A x).steps + 6) +
      x.length + ans.length + 1 ≤ U := by nlinarith
  obtain ⟨hr1v, hr1a, hr1l, hout1⟩ := compileOracleSim_outLen_le q₁ x ans log A U hnd hAg1 hUq1
  have hUq2 : (encLog r1.2.2).length + (runProg q₂ A x).steps * (2 * (runProg q₂ A x).steps + 6) +
      x.length + r1.2.1.length + 1 ≤ U := by nlinarith
  obtain ⟨_, _, _, hout2⟩ := compileOracleSim_outLen_le q₂ x r1.2.1 r1.2.2 A U hnd1 hAg2 hUq2
  have hs1 := hC₁ x ans log A U hnd hAg1 hUq1
  have hs2 := hC₂ x r1.2.1 r1.2.2 A U hnd1 hAg2 hUq2
  have htot : (runProg (compileOracleSim (op q₁ q₂)) emptyOracle
      (pairWord x (pairWord ans (encLog log)))).steps ≤
      C₁ * (runProg q₁ A x).steps * U ^ d₁ + C₂ * (runProg q₂ A x).steps * U ^ d₂ + 2000 * U := by
    rw [hcomp]; simp only [simBinary, runProg, fstWord_pairWord]
    rw [runProg_compileOracleSim_val q₁ x ans log]
    simp only [fstWord_pairWord, sndWord_pairWord]
    dsimp only [r1] at hr1v hout2 hs2
    set inW := pairWord x (pairWord ans (encLog log))
    set w1 := pairWord (simEval q₁ x ans log).1
      (pairWord (simEval q₁ x ans log).2.1 (encLog (simEval q₁ x ans log).2.2))
    set w2 := (runProg (compileOracleSim q₂) emptyOracle
      (pairWord x (pairWord (simEval q₁ x ans log).2.1 (encLog (simEval q₁ x ans log).2.2)))).val
    set s2Out := pairWord (simEval q₁ x ans log).1 w2
    have hw1Len : w1.length ≤ 5 * U := by
      dsimp only [w1]; rw [← runProg_compileOracleSim_val q₁ x ans log]; exact hout1
    have hw2Len : w2.length ≤ 5 * U := hout2
    have hinLen : inW.length ≤ 4 * U := by simp only [inW, pairWord_length]; omega
    have hS1_U : (runProg q₁ A x).steps ≤ U := by
      have : (runProg q₁ A x).steps ≤ (runProg q₁ A x).steps * (2 * (runProg q₁ A x).steps + 6) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hpair1 : (pairWord x w1).length ≤ 8 * U := by simp only [pairWord_length]; omega
    have hws2 : (pairWord (simEval q₁ x ans log).2.1 (encLog (simEval q₁ x ans log).2.2)).length ≤ 5 * U := by
      simp only [w1, pairWord_length] at hw1Len ⊢; omega
    have hpair2 :
        (pairWord x (pairWord (simEval q₁ x ans log).2.1 (encLog (simEval q₁ x ans log).2.2))).length ≤ 8 * U := by
      rw [pairWord_length]; omega
    have hs2Len : s2Out.length ≤ 10 * U := by simp only [s2Out, pairWord_length]; omega
    obtain ⟨hopS, hopV⟩ := hop s2Out
    have hss := sndWord_length_le s2Out
    have hss2 := sndWord_length_le (sndWord s2Out)
    have hw2s := sndWord_length_le w2
    omega
  exact simSteps_combine htot (by omega) (by omega) (by omega)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_right _ _)

/-- Helper step bound for `.comp g f`. -/
private theorem simSteps_comp {g f : OracleProg} {Cg dg Cf df : Nat}
    (hCg : SimStepsBound g Cg dg) (hCf : SimStepsBound f Cf df) :
    ∃ C d, SimStepsBound (.comp g f) C d := by
  let dm := max (max dg df) 1
  refine ⟨max Cg Cf + 5, dm, fun x ans log A U hnd hAg hU => ?_⟩
  obtain ⟨_, _, hnd1, _, hAf⟩ := simEval_sound f x ans log hnd
  let rf := simEval f x ans log
  obtain ⟨_, hlogg, _, _, _⟩ := simEval_sound g rf.1 rf.2.1 rf.2.2 hnd1
  have hAgf : ∀ e ∈ rf.2.2, A e.2 = e.1 := fun e he =>
    hAg e (by dsimp only [simEval]; rw [hlogg]; exact List.mem_append.mpr (Or.inr he))
  have hvf : rf.1 = (runProg f A x).val := (hAf A hAgf).1
  have hScomp : (runProg (.comp g f) A x).steps = (runProg f A x).steps + (runProg g A rf.1).steps + 1 := by
    simp [runProg, hvf]
  have hUf : (encLog log).length + (runProg f A x).steps * (2 * (runProg f A x).steps + 6) +
      x.length + ans.length + 1 ≤ U := by nlinarith
  obtain ⟨hrfv, hrfa, hrfl, _⟩ := compileOracleSim_outLen_le f x ans log A U hnd hAgf hUf
  have hUg : (encLog rf.2.2).length + (runProg g A rf.1).steps * (2 * (runProg g A rf.1).steps + 6) +
      rf.1.length + rf.2.1.length + 1 ≤ U := by nlinarith
  have h1 := hCf x ans log A U hnd hAgf hUf
  have h2 := hCg rf.1 rf.2.1 rf.2.2 A U hnd1 hAg hUg
  have htot : (runProg (compileOracleSim (.comp g f)) emptyOracle
      (pairWord x (pairWord ans (encLog log)))).steps ≤
      Cg * (runProg g A rf.1).steps * U ^ dg + Cf * (runProg f A x).steps * U ^ df + 5 * U := by
    simp only [compileOracleSim, runProg]; rw [runProg_compileOracleSim_val f x ans log]
    dsimp only [rf] at h2 ⊢; omega
  exact simSteps_combine htot (by omega) (by omega) (by omega)
    (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_right _ _)

/-- Helper step bound for `.ite c t e` (factors the true/false branches once). -/
private theorem simSteps_ite {c t e : OracleProg} {Cc dc Ct dt Ce de : Nat}
    (hCc : SimStepsBound c Cc dc) (hCt : SimStepsBound t Ct dt) (hCe : SimStepsBound e Ce de) :
    ∃ C d, SimStepsBound (.ite c t e) C d := by
  let dm := max (max dc (max dt de)) 1
  refine ⟨max Cc (max Ct Ce) + 500, dm, fun x ans log A U hnd hAg hU => ?_⟩
  obtain ⟨_, _, hndc, _, hAc⟩ := simEval_sound c x ans log hnd
  let rc := simEval c x ans log
  have hbr : ∀ (br : OracleProg) (Cbr dbr : Nat) (b : Bool),
      wordToBool rc.1 = b → SimStepsBound br Cbr dbr → Cbr ≤ max Ct Ce → dbr ≤ dm →
      simEval (.ite c t e) x ans log = simEval br x rc.2.1 rc.2.2 →
      (wordToBool (runProg c A x).val = b →
        (runProg (.ite c t e) A x).steps = (runProg c A x).steps + (runProg br A x).steps + 1) →
      (runProg (compileOracleSim (.ite c t e)) emptyOracle
          (pairWord x (pairWord ans (encLog log)))).steps ≤
        (runProg (compileOracleSim c) emptyOracle (pairWord x (pairWord ans (encLog log)))).steps +
        (runProg (compileOracleSim br) emptyOracle (pairWord x (pairWord rc.2.1 (encLog rc.2.2)))).steps +
        400 * U →
      (runProg (compileOracleSim (.ite c t e)) emptyOracle
          (pairWord x (pairWord ans (encLog log)))).steps ≤
        (max Cc (max Ct Ce) + 500) * (runProg (.ite c t e) A x).steps * U ^ dm := by
    intro br Cbr dbr b hb hCbr hCle hdle hsimEq hrunS hstepTot
    obtain ⟨_, hlogb, _, _, _⟩ := simEval_sound br x rc.2.1 rc.2.2 hndc
    have hAgb : ∀ u ∈ (simEval br x rc.2.1 rc.2.2).2.2, A u.2 = u.1 := by rw [← hsimEq]; exact hAg
    have hAgc : ∀ u ∈ rc.2.2, A u.2 = u.1 := fun u hu => hAgb u (by rw [hlogb]; exact List.mem_append.mpr (Or.inr hu))
    have hSite := hrunS (by rw [← (hAc A hAgc).1]; exact hb)
    have hUc : (encLog log).length + (runProg c A x).steps * (2 * (runProg c A x).steps + 6) +
        x.length + ans.length + 1 ≤ U := by nlinarith
    obtain ⟨_, hrca, hrcl, _⟩ := compileOracleSim_outLen_le c x ans log A U hnd hAgc hUc
    have hUb : (encLog rc.2.2).length + (runProg br A x).steps * (2 * (runProg br A x).steps + 6) +
        x.length + rc.2.1.length + 1 ≤ U := by nlinarith
    have h1 := hCc x ans log A U hnd hAgc hUc
    have h2 := hCbr x rc.2.1 rc.2.2 A U hndc hAgb hUb
    have h2' : (runProg (compileOracleSim br) emptyOracle
        (pairWord x (pairWord rc.2.1 (encLog rc.2.2)))).steps ≤
        max Ct Ce * (runProg br A x).steps * U ^ dbr :=
      Nat.le_trans h2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCle))
    have hcomb : (runProg (compileOracleSim (.ite c t e)) emptyOracle
        (pairWord x (pairWord ans (encLog log)))).steps ≤
        Cc * (runProg c A x).steps * U ^ dc + max Ct Ce * (runProg br A x).steps * U ^ dbr + 500 * U := by
      omega
    exact simSteps_combine hcomb (by omega) (by omega) (by omega)
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hdle (Nat.le_max_right _ _)
  have houtc_of : ∀ (S : Nat),
      S * (2 * S + 6) ≤ (runProg (.ite c t e) A x).steps * (2 * (runProg (.ite c t e) A x).steps + 6) →
      (runProg c A x).steps ≤ S →
      (∀ u ∈ rc.2.2, A u.2 = u.1) →
      (pairWord rc.1 (pairWord rc.2.1 (encLog rc.2.2))).length ≤ 5 * U := by
    intro S hSS hle hAgc
    have hUc : (encLog log).length + (runProg c A x).steps * (2 * (runProg c A x).steps + 6) +
        x.length + ans.length + 1 ≤ U := by nlinarith
    have := (compileOracleSim_outLen_le c x ans log A U hnd hAgc hUc).2.2.2
    rwa [runProg_compileOracleSim_val c x ans log] at this
  cases hc : wordToBool rc.1 with
  | true =>
      refine hbr t Ct dt true hc hCt (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _))
        (by simp [simEval, rc, hc]) (fun hA => by simp [runProg, hA]) ?_
      obtain ⟨_, hlogt, _, _, _⟩ := simEval_sound t x rc.2.1 rc.2.2 hndc
      have hAgc : ∀ u ∈ rc.2.2, A u.2 = u.1 := fun u hu =>
        hAg u (by simp only [simEval, rc, hc, ↓reduceIte]; rw [hlogt]; exact List.mem_append.mpr (Or.inr hu))
      have hvc : rc.1 = (runProg c A x).val := (hAc A hAgc).1
      have hrcLen : (pairWord rc.1 (pairWord rc.2.1 (encLog rc.2.2))).length ≤ 5 * U :=
        houtc_of (runProg (.ite c t e) A x).steps le_rfl (by simp [runProg, ← hvc, hc]; omega) hAgc
      simp only [compileOracleSim, runProg, fstWord_pairWord]
      rw [runProg_compileOracleSim_val c x ans log]
      dsimp only [rc] at hc hrcLen ⊢
      simp only [fstWord_pairWord, sndWord_pairWord, hc, ↓reduceIte, pairWord_length] at hrcLen ⊢; omega
  | false =>
      refine hbr e Ce de false hc hCe (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _))
        (by simp [simEval, rc, hc]) (fun hA => by simp [runProg, hA]) ?_
      obtain ⟨_, hloge, _, _, _⟩ := simEval_sound e x rc.2.1 rc.2.2 hndc
      have hAgc : ∀ u ∈ rc.2.2, A u.2 = u.1 := fun u hu =>
        hAg u (by
          simp only [simEval, rc, hc, Bool.false_eq_true, ↓reduceIte]
          rw [hloge]; exact List.mem_append.mpr (Or.inr hu))
      have hvc : rc.1 = (runProg c A x).val := (hAc A hAgc).1
      have hrcLen : (pairWord rc.1 (pairWord rc.2.1 (encLog rc.2.2))).length ≤ 5 * U :=
        houtc_of (runProg (.ite c t e) A x).steps le_rfl (by simp [runProg, ← hvc, hc]; omega) hAgc
      simp only [compileOracleSim, runProg, fstWord_pairWord]
      rw [runProg_compileOracleSim_val c x ans log]
      dsimp only [rc] at hc hrcLen ⊢
      simp only [fstWord_pairWord, sndWord_pairWord, hc, Bool.false_eq_true, ↓reduceIte,
        pairWord_length] at hrcLen ⊢; omega

/-- Helper: `runIter` step count shifts additively with `a0.steps` and is independent of `a0.queries`. -/
private theorem runIter_steps_shift (step : Word → ProgResult) (x : Word) :
    ∀ (t : Nat) (v : Word) (s0 : Nat) (q1 q2 : List Word),
      (runIter step x t ⟨v, s0, q1⟩).steps = s0 + (runIter step x t ⟨v, 0, q2⟩).steps := by
  intro t; induction t with
  | zero => intro _ _ _ _; simp [runIter]
  | succ t iht =>
      intro v s0 q1 q2; dsimp only [runIter]
      rw [iht _ _ _ []]
      conv_rhs => rw [iht _ _ _ []]
      omega

/-- Helper: `simIter` log monotonically extends its initial log. -/
private theorem simIter_log_ext (s : OracleProg) (x : Word) :
    ∀ (t : Nat) (aW bW : Word) (lW : List (Bool × Word)),
      (lW.map Prod.snd).Nodup → ∃ p', (simIter (simEval s) x t aW bW lW).2.2 = p' ++ lW := by
  intro t; induction t with
  | zero => intro _ _ _ _; exact ⟨[], rfl⟩
  | succ t iht =>
      intro aW bW lW hndW
      obtain ⟨p1, hl1, hnd1', _, _⟩ := simEval_sound s (pairWord x aW) bW lW hndW
      obtain ⟨p2, hl2⟩ := iht _ _ _ hnd1'
      exact ⟨p2 ++ p1, by dsimp only [simIter]; rw [hl2, hl1, List.append_assoc]⟩

/-- Arithmetic helper: monotonicity of `s ↦ s * (2 * s + 6)`. -/
private theorem quad_mono {a b : Nat} (h : a ≤ b) :
    a * (2 * a + 6) ≤ b * (2 * b + 6) := by nlinarith

/-- Arithmetic helper: sub-additivity of `s * (2 * s + 4)` + `t * (2 * t + 6)`. -/
private theorem quad_add_le {a b c : Nat} (h : a + b ≤ c) :
    a * (2 * a + 4) + b * (2 * b + 6) ≤ c * (2 * c + 6) := by nlinarith

/-- Arithmetic helper: absorbing `p` into `s * (2 * s + 6)` when `s + p ≤ r`. -/
private theorem quad_step_in_le {s p r : Nat} (h : s + p ≤ r) :
    s * (2 * s + 6) + p ≤ r * (2 * r + 6) := by nlinarith

/-- Helper step bound for `.iter b i s`. -/
private theorem simSteps_iter {b i s : OracleProg} {Cb db Ci di Cs ds : Nat}
    (hCb : SimStepsBound b Cb db) (hCi : SimStepsBound i Ci di) (hCs : SimStepsBound s Cs ds) :
    ∃ C d, SimStepsBound (.iter b i s) C d := by
  let Cm := max Cb (max Ci Cs)
  let dm := max (max db (max di ds)) 1
  refine ⟨Cm + 2000, dm, fun x ans log A U hnd hAg hU => ?_⟩
  obtain ⟨_, _, hndb, _, hAb⟩ := simEval_sound b x ans log hnd
  let rb := simEval b x ans log
  obtain ⟨_, hlogi, hndi, _, hAi⟩ := simEval_sound i x rb.2.1 rb.2.2 hndb
  let ri := simEval i x rb.2.1 rb.2.2
  obtain ⟨pLoop, hpLoop⟩ := simIter_log_ext s x rb.1.length ri.1 ri.2.1 ri.2.2 hndi
  have hAgi : ∀ e ∈ ri.2.2, A e.2 = e.1 := fun e he =>
    hAg e (by dsimp only [simEval]; rw [hpLoop]; exact List.mem_append.mpr (Or.inr he))
  have hAgb : ∀ e ∈ rb.2.2, A e.2 = e.1 := fun e he =>
    hAgi e (by dsimp only [ri]; rw [hlogi]; exact List.mem_append.mpr (Or.inr he))
  have hvb : rb.1 = (runProg b A x).val := (hAb A hAgb).1
  have hvi : ri.1 = (runProg i A x).val := (hAi A hAgi).1
  have hIterBase : (runProg (.iter b i s) A x).steps =
      (runProg b A x).steps + (runProg i A x).steps + 1 +
        (runIter (runProg s A) x rb.1.length ⟨ri.1, 0, []⟩).steps := by
    simp only [runProg, ← hvb, ← hvi]
    exact runIter_steps_shift (runProg s A) x rb.1.length ri.1 _ _ []
  have hU1 : 1 ≤ U := by omega
  have hpb : U ^ db ≤ U ^ dm := Nat.pow_le_pow_right hU1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
  have hpi : U ^ di ≤ U ^ dm := Nat.pow_le_pow_right hU1
    (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _))
  have hps : U ^ ds ≤ U ^ dm := Nat.pow_le_pow_right hU1
    (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _))
  have hpU : U ≤ U ^ dm := calc
    U = U ^ 1 := (Nat.pow_one U).symm
    _ ≤ U ^ dm := Nat.pow_le_pow_right hU1 (Nat.le_max_right _ _)
  have hUb : (encLog log).length + (runProg b A x).steps * (2 * (runProg b A x).steps + 6) +
      x.length + ans.length + 1 ≤ U := by
    have := quad_mono (a := (runProg b A x).steps) (b := (runProg (.iter b i s) A x).steps) (by omega)
    omega
  obtain ⟨_, hrba, hrbl, houtb⟩ := compileOracleSim_outLen_le b x ans log A U hnd hAgb hUb
  have hUi : (encLog rb.2.2).length + (runProg i A x).steps * (2 * (runProg i A x).steps + 6) +
      x.length + rb.2.1.length + 1 ≤ U := by
    have := quad_add_le (a := (runProg b A x).steps) (b := (runProg i A x).steps)
      (c := (runProg (.iter b i s) A x).steps) (by omega)
    dsimp only [rb]; omega
  obtain ⟨_, hria, hril, houti⟩ := compileOracleSim_outLen_le i x rb.2.1 rb.2.2 A U hndb hAgi hUi
  let loopStep := OracleProg.comp (compileOracleSim s)
    (.pair (.pair (.fst (.fst .id)) (.fst (.snd .id))) (.snd (.snd .id)))
  let outerEnv := pairWord x (pairWord rb.1 (pairWord ri.1 (pairWord ri.2.1 (encLog ri.2.2))))
  have hrbOut : (pairWord rb.1 (pairWord rb.2.1 (encLog rb.2.2))).length ≤ 5 * U := by
    rw [← runProg_compileOracleSim_val b x ans log]; exact houtb
  have hriOut : (pairWord ri.1 (pairWord ri.2.1 (encLog ri.2.2))).length ≤ 5 * U := by
    rw [← runProg_compileOracleSim_val i x rb.2.1 rb.2.2]; exact houti
  have hOuterLen : outerEnv.length ≤ 14 * U := by
    simp only [outerEnv, pairWord_length] at hrbOut hriOut ⊢; omega
  have hOuterFst : fstWord outerEnv = x := fstWord_pairWord _ _
  have hLoopSteps : ∀ (k : Nat) (accW ansW : Word) (logL : List (Bool × Word))
      (st : Nat) (qs : List Word),
      (logL.map Prod.snd).Nodup →
      (∀ e ∈ (simIter (simEval s) x k accW ansW logL).2.2, A e.2 = e.1) →
      (encLog logL).length + (runIter (runProg s A) x k ⟨accW, 0, []⟩).steps *
        (2 * (runIter (runProg s A) x k ⟨accW, 0, []⟩).steps + 6) +
        x.length + ansW.length + 1 ≤ U →
      accW.length ≤ U →
      (runIter (runProg loopStep emptyOracle) outerEnv k
        ⟨pairWord accW (pairWord ansW (encLog logL)), st, qs⟩).steps ≤
        st + (Cm + 1000) * (runIter (runProg s A) x k ⟨accW, 0, []⟩).steps * U ^ dm := by
    intro k; induction k with
    | zero => intro _ _ _ _ _ _ _ _ _; simp [runIter]
    | succ k ihk =>
        intro accW ansW logL st qs hndL hAgL hUL haccU
        let Sstep := (runProg s A (pairWord x accW)).steps
        let acc1 := (runProg s A (pairWord x accW)).val
        let stepCost := Sstep + 2 * x.length + accW.length + 3
        let Srest := (runIter (runProg s A) x k ⟨acc1, 0, []⟩).steps
        have hSremEq : (runIter (runProg s A) x (k + 1) ⟨accW, 0, []⟩).steps = stepCost + Srest := by
          dsimp only [runIter]
          simpa [stepCost, acc1, Sstep, Srest] using runIter_steps_shift (runProg s A) x k acc1 stepCost _ []
        obtain ⟨_, _, hnds1, _, hAs1⟩ := simEval_sound s (pairWord x accW) ansW logL hndL
        let r1 := simEval s (pairWord x accW) ansW logL
        obtain ⟨pRest, hpRest⟩ := simIter_log_ext s x k r1.1 r1.2.1 r1.2.2 hnds1
        have hAg1 : ∀ e ∈ r1.2.2, A e.2 = e.1 := fun e he =>
          hAgL e (by dsimp only [simIter]; rw [hpRest]; exact List.mem_append.mpr (Or.inr he))
        have hr1vEq : r1.1 = acc1 := (hAs1 A hAg1).1
        have hUs : (encLog logL).length + Sstep * (2 * Sstep + 6) +
            (pairWord x accW).length + ansW.length + 1 ≤ U := by
          have hpl : (pairWord x accW).length = 2 * x.length + accW.length + 2 := pairWord_length x accW
          have hq := quad_step_in_le (s := Sstep) (p := (pairWord x accW).length)
            (r := stepCost + Srest) (by omega)
          rw [hSremEq] at hUL; omega
        obtain ⟨hr1v, hr1a, hr1l, _⟩ :=
          compileOracleSim_outLen_le s (pairWord x accW) ansW logL A U hndL hAg1 hUs
        have hUrest : (encLog r1.2.2).length + Srest * (2 * Srest + 6) +
            x.length + r1.2.1.length + 1 ≤ U := by
          have hq := quad_add_le (a := Sstep) (b := Srest) (c := stepCost + Srest) (by omega)
          rw [hSremEq] at hUL; dsimp only [r1, Sstep] at hq hr1a hr1l ⊢; omega
        have hacc1U : r1.1.length ≤ U := by
          have : Sstep ≤ Sstep * (2 * Sstep + 6) := Nat.le_mul_of_pos_right _ (by omega)
          dsimp only [r1, Sstep] at hr1v ⊢; omega
        have hstepVal : (runProg loopStep emptyOracle
            (pairWord outerEnv (pairWord accW (pairWord ansW (encLog logL))))).val =
            pairWord r1.1 (pairWord r1.2.1 (encLog r1.2.2)) := by
          simp only [loopStep, runProg, fstWord_pairWord, sndWord_pairWord, hOuterFst]
          exact runProg_compileOracleSim_val s (pairWord x accW) ansW logL
        have hsCall' : (runProg (compileOracleSim s) emptyOracle
            (pairWord (pairWord x accW) (pairWord ansW (encLog logL)))).steps ≤
            Cm * Sstep * U ^ dm :=
          Nat.le_trans (hCs (pairWord x accW) ansW logL A U hndL hAg1 hUs)
            (Nat.mul_le_mul (Nat.mul_le_mul_right _
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hps)
        have haccLen : (pairWord accW (pairWord ansW (encLog logL))).length ≤ 6 * U := by
          simp only [pairWord_length]; omega
        have hstepWrap : (runProg loopStep emptyOracle
            (pairWord outerEnv (pairWord accW (pairWord ansW (encLog logL))))).steps ≤
            Cm * Sstep * U ^ dm + 500 * U := by
          simp only [loopStep, runProg, fstWord_pairWord, sndWord_pairWord, hOuterFst]
          set pOut := pairWord outerEnv (pairWord accW (pairWord ansW (encLog logL)))
          have hpOutLen : pOut.length ≤ 36 * U := by dsimp only [pOut]; rw [pairWord_length]; omega
          have hp2Len : (pairWord (pairWord x accW) (pairWord ansW (encLog logL))).length ≤ 10 * U := by
            simp only [pairWord_length]; omega
          have hpairXa : (pairWord x accW).length ≤ 4 * U := by simp only [pairWord_length]; omega
          have hpairAL : (pairWord ansW (encLog logL)).length ≤ 4 * U := by simp only [pairWord_length]; omega
          omega
        rw [hSremEq]
        dsimp only [runIter]; rw [hstepVal]
        have hrec := ihk r1.1 r1.2.1 r1.2.2
          (st + (runProg loopStep emptyOracle
            (pairWord outerEnv (pairWord accW (pairWord ansW (encLog logL))))).steps +
            2 * outerEnv.length + (pairWord accW (pairWord ansW (encLog logL))).length + 3)
          (qs ++ (runProg loopStep emptyOracle
            (pairWord outerEnv (pairWord accW (pairWord ansW (encLog logL))))).queries)
          hnds1 (by simpa [simIter, r1] using hAgL) (by simpa [hr1vEq] using hUrest) hacc1U
        conv_rhs at hrec => rw [hr1vEq]
        have h1000 : 500 * U + 2 * outerEnv.length +
            (pairWord accW (pairWord ansW (encLog logL))).length + 3 ≤
            1000 * stepCost * U ^ dm := by
          have h1 : 500 * U + 2 * outerEnv.length +
              (pairWord accW (pairWord ansW (encLog logL))).length + 3 ≤ 1000 * U := by omega
          have h2 : U ≤ stepCost * U ^ dm := Nat.le_trans hpU (Nat.le_mul_of_pos_left _ (by omega))
          calc _ ≤ 1000 * U := h1
            _ ≤ 1000 * (stepCost * U ^ dm) := Nat.mul_le_mul_left 1000 h2
            _ = 1000 * stepCost * U ^ dm := by ring
        have hCmStep : Cm * Sstep * U ^ dm ≤ Cm * stepCost * U ^ dm :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        have hlin : (Cm + 1000) * (stepCost + Srest) * U ^ dm =
            Cm * stepCost * U ^ dm + 1000 * stepCost * U ^ dm +
            (Cm + 1000) * Srest * U ^ dm := by ring
        dsimp only [Srest] at hlin ⊢
        omega
  have hUloop : (encLog ri.2.2).length +
      (runIter (runProg s A) x rb.1.length ⟨ri.1, 0, []⟩).steps *
        (2 * (runIter (runProg s A) x rb.1.length ⟨ri.1, 0, []⟩).steps + 6) +
      x.length + ri.2.1.length + 1 ≤ U := by
    have hq2 := quad_add_le (a := (runProg b A x).steps + (runProg i A x).steps)
      (b := (runIter (runProg s A) x rb.1.length ⟨ri.1, 0, []⟩).steps)
      (c := (runProg (.iter b i s) A x).steps) (by omega)
    have h46b : (runProg b A x).steps * (2 * (runProg b A x).steps + 4) +
        (runProg i A x).steps * (2 * (runProg i A x).steps + 4) ≤
        ((runProg b A x).steps + (runProg i A x).steps) *
          (2 * ((runProg b A x).steps + (runProg i A x).steps) + 4) := by
      have : (runProg b A x).steps * (runProg i A x).steps ≥ 0 := Nat.zero_le _
      nlinarith
    dsimp only [rb, ri] at hq2 hrba hrbl hria hril ⊢; omega
  have hriU : ri.1.length ≤ U := by
    have : (runProg i A x).steps ≤ (runProg i A x).steps * (2 * (runProg i A x).steps + 6) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have : ri.1.length ≤ (runProg i A x).steps := (compileOracleSim_outLen_le i x rb.2.1 rb.2.2 A U hndb hAgi hUi).1
    omega
  have hbCall' : (runProg (compileOracleSim b) emptyOracle
      (pairWord x (pairWord ans (encLog log)))).steps ≤ Cm * (runProg b A x).steps * U ^ dm :=
    Nat.le_trans (hCb x ans log A U hnd hAgb hUb)
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)) hpb)
  have hiCall' : (runProg (compileOracleSim i) emptyOracle
      (pairWord x (pairWord rb.2.1 (encLog rb.2.2)))).steps ≤ Cm * (runProg i A x).steps * U ^ dm :=
    Nat.le_trans (hCi x rb.2.1 rb.2.2 A U hndb hAgi hUi)
      (Nat.mul_le_mul (Nat.mul_le_mul_right _
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))) hpi)
  have htotal : (runProg (compileOracleSim (.iter b i s)) emptyOracle
      (pairWord x (pairWord ans (encLog log)))).steps ≤
      Cm * (runProg b A x).steps * U ^ dm + Cm * (runProg i A x).steps * U ^ dm +
      (Cm + 1000) * (runIter (runProg s A) x rb.1.length ⟨ri.1, 0, []⟩).steps * U ^ dm + 500 * U := by
    simp only [compileOracleSim, runProg, fstWord_pairWord]
    rw [runProg_compileOracleSim_val b x ans log]
    simp only [fstWord_pairWord, sndWord_pairWord]
    rw [runProg_compileOracleSim_val i x rb.2.1 rb.2.2]
    have hshift := runIter_steps_shift (runProg loopStep emptyOracle) outerEnv rb.1.length
      (pairWord ri.1 (pairWord ri.2.1 (encLog ri.2.2)))
    have hloop := hLoopSteps rb.1.length ri.1 ri.2.1 ri.2.2 0 [] hndi
      (by simpa [simEval, rb, ri] using hAg) hUloop hriU
    dsimp only [loopStep, outerEnv, rb, ri] at hrbOut hriOut hshift hloop hiCall' ⊢
    simp only [runProg] at hshift hloop
    rw [hshift _ _ []]
    simp only [Nat.zero_add, pairWord_length, List.nil_append] at hrbOut hriOut hloop ⊢; omega
  have h500 : 500 * U ≤ 1000 * (runProg (.iter b i s) A x).steps * U ^ dm := by
    have hSU : U ≤ (runProg (.iter b i s) A x).steps * U ^ dm :=
      Nat.le_trans hpU (Nat.le_mul_of_pos_left _ (by omega))
    calc 500 * U ≤ 1000 * U := by omega
      _ ≤ 1000 * ((runProg (.iter b i s) A x).steps * U ^ dm) := Nat.mul_le_mul_left 1000 hSU
      _ = 1000 * (runProg (.iter b i s) A x).steps * U ^ dm := by ring
  have hlin : (Cm + 2000) * (runProg (.iter b i s) A x).steps * U ^ dm =
      Cm * (runProg (.iter b i s) A x).steps * U ^ dm +
      1000 * (runProg (.iter b i s) A x).steps * U ^ dm +
      1000 * (runProg (.iter b i s) A x).steps * U ^ dm := by ring
  have hpart : Cm * (runProg b A x).steps * U ^ dm + Cm * (runProg i A x).steps * U ^ dm +
      (Cm + 1000) * (runIter (runProg s A) x rb.1.length ⟨ri.1, 0, []⟩).steps * U ^ dm ≤
      Cm * (runProg (.iter b i s) A x).steps * U ^ dm +
      1000 * (runProg (.iter b i s) A x).steps * U ^ dm := by
    have hl1 : Cm * (runProg b A x).steps * U ^ dm + Cm * (runProg i A x).steps * U ^ dm +
        (Cm + 1000) * (runIter (runProg s A) x rb.1.length ⟨ri.1, 0, []⟩).steps * U ^ dm =
        Cm * ((runProg b A x).steps + (runProg i A x).steps +
          (runIter (runProg s A) x rb.1.length ⟨ri.1, 0, []⟩).steps) * U ^ dm +
        1000 * (runIter (runProg s A) x rb.1.length ⟨ri.1, 0, []⟩).steps * U ^ dm := by ring
    have hm1 : Cm * ((runProg b A x).steps + (runProg i A x).steps +
        (runIter (runProg s A) x rb.1.length ⟨ri.1, 0, []⟩).steps) * U ^ dm ≤
        Cm * (runProg (.iter b i s) A x).steps * U ^ dm :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have hm2 : 1000 * (runIter (runProg s A) x rb.1.length ⟨ri.1, 0, []⟩).steps * U ^ dm ≤
        1000 * (runProg (.iter b i s) A x).steps * U ^ dm :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    omega
  omega

/-- Helper step bound for `.query arg`. -/
private theorem simSteps_query {arg : OracleProg} {Ca da : Nat} (hCa : SimStepsBound arg Ca da) :
    ∃ C d, SimStepsBound (.query arg) C d := by
  obtain ⟨Tlu, hlu⟩ := polyTimeProg_lookupLogProg
  let dm := max (max da Tlu.deg) 1
  let Clu := Tlu.coeff * 10 ^ Tlu.deg
  refine ⟨Ca + Clu + 800, dm, fun x ans log A U hnd hAg hU => ?_⟩
  let r1 := simEval arg x ans log
  have hAg1 : ∀ e ∈ r1.2.2, A e.2 = e.1 := fun e he => by
    cases hlu' : lookupLog r1.1 r1.2.2 with
    | some _ => exact hAg e (by simpa [simEval, r1, hlu'] using he)
    | none => exact hAg e (by simp only [simEval, r1, hlu']; exact List.mem_cons_of_mem _ he)
  have hSq : (runProg (.query arg) A x).steps = (runProg arg A x).steps + (runProg arg A x).val.length + 1 := rfl
  have hU1 : 1 ≤ U := by omega
  have hUa : (encLog log).length + (runProg arg A x).steps * (2 * (runProg arg A x).steps + 6) +
      x.length + ans.length + 1 ≤ U := by nlinarith
  obtain ⟨hr1v, hr1a, hr1l, hout1⟩ := compileOracleSim_outLen_le arg x ans log A U hnd hAg1 hUa
  have h1 := hCa x ans log A U hnd hAg1 hUa
  have hluSteps : (runProg lookupLogProg emptyOracle (pairWord r1.1 (encLog r1.2.2))).steps ≤ Clu * U ^ dm := by
    have hS_U : (runProg arg A x).steps ≤ U := by
      have : (runProg arg A x).steps ≤ (runProg arg A x).steps * (2 * (runProg arg A x).steps + 6) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h46 : (runProg arg A x).steps * (2 * (runProg arg A x).steps + 4) ≤
        (runProg arg A x).steps * (2 * (runProg arg A x).steps + 6) := by nlinarith
    have hbase : (pairWord r1.1 (encLog r1.2.2)).length + 1 ≤ 10 * U := by
      dsimp only [r1]; simp only [pairWord_length]; omega
    calc (runProg lookupLogProg emptyOracle (pairWord r1.1 (encLog r1.2.2))).steps
        ≤ Tlu.coeff * ((pairWord r1.1 (encLog r1.2.2)).length + 1) ^ Tlu.deg := hlu.2 _
      _ ≤ Tlu.coeff * (10 * U) ^ Tlu.deg := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
      _ = Clu * U ^ Tlu.deg := by rw [Nat.mul_pow, ← Nat.mul_assoc]
      _ ≤ Clu * U ^ dm := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right hU1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)))
  have htotal : (runProg (compileOracleSim (.query arg)) emptyOracle
      (pairWord x (pairWord ans (encLog log)))).steps ≤
      (runProg (compileOracleSim arg) emptyOracle (pairWord x (pairWord ans (encLog log)))).steps +
      (runProg lookupLogProg emptyOracle (pairWord r1.1 (encLog r1.2.2))).steps + 700 * U := by
    have hr1Out : (pairWord r1.1 (pairWord r1.2.1 (encLog r1.2.2))).length ≤ 5 * U := by
      rw [← runProg_compileOracleSim_val arg x ans log]; exact hout1
    have hcompS : ∀ g f z, (runProg (.comp g f) emptyOracle z).steps =
        (runProg f emptyOracle z).steps + (runProg g emptyOracle (runProg f emptyOracle z).val).steps + 1 :=
      fun _ _ _ => rfl
    have hcompV : ∀ g f z, (runProg (.comp g f) emptyOracle z).val =
        (runProg g emptyOracle (runProg f emptyOracle z).val).val := fun _ _ _ => rfl
    dsimp only [compileOracleSim]
    rw [hcompS, hcompS, hcompV, runProg_compileOracleSim_val arg x ans log]
    set s1V := pairWord r1.1 (pairWord r1.2.1 (encLog r1.2.2))
    have hs2V : (runProg (OracleProg.pair .id (.comp lookupLogProg (.pair (.fst .id) (.snd (.snd .id)))))
        emptyOracle s1V).val =
        pairWord s1V (match lookupLog r1.1 r1.2.2 with
          | some a => pairWord [true] [a]
          | none => pairWord [false] [false]) := by
      simp only [runProg, s1V, fstWord_pairWord, sndWord_pairWord, runProg_lookupLogProg_val]
    rw [hs2V]
    simp only [runProg, s1V, fstWord_pairWord, sndWord_pairWord, runProg_lookupLogProg_val]
    have hs1Len : (pairWord r1.1 (pairWord r1.2.1 (encLog r1.2.2))).length ≤ 5 * U := hr1Out
    simp only [pairWord_length] at hs1Len
    cases lookupLog r1.1 r1.2.2 with
    | some a =>
        simp only [fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, ↓reduceIte,
          pairWord_length, List.length_singleton]
        omega
    | none =>
        simp only [fstWord_pairWord, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte]
        cases r1.2.1.headD false
        · simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_cons,
            List.length_tail, List.length_nil]; omega
        · simp only [↓reduceIte, pairWord_length, List.length_cons, List.length_tail,
            List.length_nil]; omega
  have h1' : (runProg (compileOracleSim arg) emptyOracle (pairWord x (pairWord ans (encLog log)))).steps ≤
      Ca * (runProg (.query arg) A x).steps * U ^ dm :=
    Nat.le_trans h1 (Nat.mul_le_mul (Nat.mul_le_mul_left Ca (by omega))
      (Nat.pow_le_pow_right hU1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))))
  have h2' : Clu * U ^ dm ≤ Clu * (runProg (.query arg) A x).steps * U ^ dm := by
    simpa [Nat.mul_one] using Nat.mul_le_mul_right (U ^ dm)
      (Nat.mul_le_mul_left Clu (show 1 ≤ (runProg (.query arg) A x).steps by omega))
  have hpU : U ≤ U ^ dm := calc
    U = U ^ 1 := (Nat.pow_one U).symm
    _ ≤ U ^ dm := Nat.pow_le_pow_right hU1 (Nat.le_max_right _ _)
  have h3' : 700 * U ≤ 800 * (runProg (.query arg) A x).steps * U ^ dm := by
    have hSU : U ≤ (runProg (.query arg) A x).steps * U ^ dm := Nat.le_trans hpU (Nat.le_mul_of_pos_left _ (by omega))
    calc 700 * U ≤ 800 * U := by omega
      _ ≤ 800 * ((runProg (.query arg) A x).steps * U ^ dm) := Nat.mul_le_mul_left 800 hSU
      _ = 800 * (runProg (.query arg) A x).steps * U ^ dm := by ring
  have hexp : (Ca + Clu + 800) * (runProg (.query arg) A x).steps * U ^ dm =
      Ca * (runProg (.query arg) A x).steps * U ^ dm + Clu * (runProg (.query arg) A x).steps * U ^ dm +
      800 * (runProg (.query arg) A x).steps * U ^ dm := by ring
  omega

/-- Universal polynomial step bound for `compileOracleSim p`: for every `p : OracleProg`, there is
a fixed constant `C` and degree `d` such that on any valid `(x, ans, encLog log)` with
`(log.map Prod.snd).Nodup`, `∀ e ∈ (simEval p x ans log).2.2, A e.2 = e.1`, and invariant bound
`U ≥ |encLog log| + S*(2*S + 6) + |x| + |ans| + 1`, the step count is at most `C * S * U ^ d`. -/
theorem compileOracleSim_steps_le (p : OracleProg) :
    ∃ (C d : Nat), ∀ (x ans : Word) (log : List (Bool × Word)) (A : Lang) (U : Nat),
      (log.map Prod.snd).Nodup →
      (∀ e ∈ (simEval p x ans log).2.2, A e.2 = e.1) →
      (encLog log).length + (runProg p A x).steps * (2 * (runProg p A x).steps + 6) +
        x.length + ans.length + 1 ≤ U →
      (runProg (compileOracleSim p) emptyOracle (pairWord x (pairWord ans (encLog log)))).steps ≤
        C * (runProg p A x).steps * U ^ d := by
  suffices h : ∃ C d, SimStepsBound p C d from h
  induction p with
  | const w =>
      refine ⟨40, 1, fun x ans log A U _ _ hU => ?_⟩
      simp only [compileOracleSim, runProg, sndWord_pairWord, pairWord_length, Nat.pow_one]
      have hU1 : 1 ≤ U := by omega
      have hSU : w.length + 1 ≤ (w.length + 1) * U := Nat.le_mul_of_pos_right _ hU1
      have hU' : U ≤ (w.length + 1) * U := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
  | id =>
      refine ⟨40, 1, fun x ans log A U _ _ hU => ?_⟩
      simp only [compileOracleSim, runProg, fstWord_pairWord, sndWord_pairWord, pairWord_length, Nat.pow_one]
      have hU' : U ≤ (x.length + 1) * U := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
  | cons b q ih =>
      obtain ⟨Cq, dq, hCq⟩ := ih
      exact simSteps_unary (.cons b) q rfl
        (fun w => by simp only [runProg, List.length_cons]; have := fstWord_length_le w; omega)
        hCq (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | isNil q ih =>
      obtain ⟨Cq, dq, hCq⟩ := ih
      exact simSteps_unary .isNil q rfl
        (fun w => by simp only [runProg, List.length_singleton]; have := fstWord_length_le w; omega)
        hCq (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | head q ih =>
      obtain ⟨Cq, dq, hCq⟩ := ih
      exact simSteps_unary .head q rfl
        (fun w => by simp only [runProg, List.length_singleton]; have := fstWord_length_le w; omega)
        hCq (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | tail q ih =>
      obtain ⟨Cq, dq, hCq⟩ := ih
      exact simSteps_unary .tail q rfl
        (fun w => by simp only [runProg, List.length_tail]; have := fstWord_length_le w; omega)
        hCq (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | lenUnary q ih =>
      obtain ⟨Cq, dq, hCq⟩ := ih
      exact simSteps_unary .lenUnary q rfl
        (fun w => by simp only [runProg, List.length_replicate]; have := fstWord_length_le w; omega)
        hCq (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | zeros q ih =>
      obtain ⟨Cq, dq, hCq⟩ := ih
      exact simSteps_unary .zeros q rfl
        (fun w => by simp only [runProg, List.length_replicate]; have := fstWord_length_le w; omega)
        hCq (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | fst q ih =>
      obtain ⟨Cq, dq, hCq⟩ := ih
      exact simSteps_unary .fst q rfl
        (fun w => by simp only [runProg]; have := fstWord_length_le w; have := fstWord_length_le (fstWord w); omega)
        hCq (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | snd q ih =>
      obtain ⟨Cq, dq, hCq⟩ := ih
      exact simSteps_unary .snd q rfl
        (fun w => by simp only [runProg]; have := fstWord_length_le w; have := sndWord_length_le (fstWord w); omega)
        hCq (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | isPair q ih =>
      obtain ⟨Cq, dq, hCq⟩ := ih
      exact simSteps_unary .isPair q rfl
        (fun w => by simp only [runProg, List.length_singleton]; have := fstWord_length_le w; omega)
        hCq (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | notB q ih =>
      obtain ⟨Cq, dq, hCq⟩ := ih
      exact simSteps_unary .notB q rfl
        (fun w => by simp only [runProg, List.length_singleton]; have := fstWord_length_le w; omega)
        hCq (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | append p q ihp ihq =>
      obtain ⟨C₁, d₁, hC₁⟩ := ihp; obtain ⟨C₂, d₂, hC₂⟩ := ihq
      exact simSteps_binary .append p q rfl
        (fun w => by
          simp only [runProg, List.length_append]
          have := fstWord_length_le w; have := sndWord_length_le w
          have := fstWord_length_le (sndWord w); omega)
        hC₁ hC₂ (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | take n q ihn ihq =>
      obtain ⟨C₁, d₁, hC₁⟩ := ihn; obtain ⟨C₂, d₂, hC₂⟩ := ihq
      exact simSteps_binary .take n q rfl
        (fun w => by
          simp only [runProg, List.length_take]
          have := fstWord_length_le w; have := sndWord_length_le w
          have := fstWord_length_le (sndWord w); omega)
        hC₁ hC₂ (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | drop n q ihn ihq =>
      obtain ⟨C₁, d₁, hC₁⟩ := ihn; obtain ⟨C₂, d₂, hC₂⟩ := ihq
      exact simSteps_binary .drop n q rfl
        (fun w => by
          simp only [runProg, List.length_drop]
          have := fstWord_length_le w; have := sndWord_length_le w
          have := fstWord_length_le (sndWord w); omega)
        hC₁ hC₂ (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | pair p q ihp ihq =>
      obtain ⟨C₁, d₁, hC₁⟩ := ihp; obtain ⟨C₂, d₂, hC₂⟩ := ihq
      exact simSteps_binary .pair p q rfl
        (fun w => by
          simp only [runProg, pairWord_length]
          have := fstWord_length_le w; have := sndWord_length_le w
          have := fstWord_length_le (sndWord w); omega)
        hC₁ hC₂ (fun _ _ => by simp [runProg]; omega) (fun _ _ _ => rfl)
  | eqWord p q ihp ihq =>
      obtain ⟨C₁, d₁, hC₁⟩ := ihp; obtain ⟨C₂, d₂, hC₂⟩ := ihq
      exact simSteps_binary .eqWord p q rfl
        (fun w => by
          simp only [runProg, List.length_singleton]
          have := fstWord_length_le w; have := sndWord_length_le w
          have := fstWord_length_le (sndWord w); omega)
        hC₁ hC₂ (fun _ _ => by simp [runProg]; omega) (fun _ _ _ => rfl)
  | ltWord p q ihp ihq =>
      obtain ⟨C₁, d₁, hC₁⟩ := ihp; obtain ⟨C₂, d₂, hC₂⟩ := ihq
      exact simSteps_binary .ltWord p q rfl
        (fun w => by
          simp only [runProg, List.length_singleton]
          have := fstWord_length_le w; have := sndWord_length_le w
          have := fstWord_length_le (sndWord w); omega)
        hC₁ hC₂ (fun _ _ => by simp [runProg]; omega) (fun _ _ _ => rfl)
  | lenLe p q ihp ihq =>
      obtain ⟨C₁, d₁, hC₁⟩ := ihp; obtain ⟨C₂, d₂, hC₂⟩ := ihq
      exact simSteps_binary .lenLe p q rfl
        (fun w => by
          simp only [runProg, List.length_singleton]
          have := fstWord_length_le w; have := sndWord_length_le w
          have := fstWord_length_le (sndWord w); omega)
        hC₁ hC₂ (fun _ _ => by simp [runProg]; omega) (fun _ _ _ => rfl)
  | andB p q ihp ihq =>
      obtain ⟨C₁, d₁, hC₁⟩ := ihp; obtain ⟨C₂, d₂, hC₂⟩ := ihq
      exact simSteps_binary .andB p q rfl
        (fun w => by
          simp only [runProg, List.length_singleton]
          have := fstWord_length_le w; have := sndWord_length_le w
          have := fstWord_length_le (sndWord w); omega)
        hC₁ hC₂ (fun _ _ => by simp [runProg]) (fun _ _ _ => rfl)
  | comp _ _ ihg ihf =>
      obtain ⟨Cg, dg, hCg⟩ := ihg; obtain ⟨Cf, df, hCf⟩ := ihf; exact simSteps_comp hCg hCf
  | ite _ _ _ ihc iht ihe =>
      obtain ⟨Cc, dc, hCc⟩ := ihc; obtain ⟨Ct, dt, hCt⟩ := iht; obtain ⟨Ce, de, hCe⟩ := ihe
      exact simSteps_ite hCc hCt hCe
  | iter _ _ _ ihb ihi ihs =>
      obtain ⟨Cb, db, hCb⟩ := ihb; obtain ⟨Ci, di, hCi⟩ := ihi; obtain ⟨Cs, ds, hCs⟩ := ihs
      exact simSteps_iter hCb hCi hCs
  | query _ ih =>
      obtain ⟨Ca, da, hCa⟩ := ih; exact simSteps_query hCa

end PNP.CH90OracleSimulatorCore
