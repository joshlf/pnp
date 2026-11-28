import PNP.ClockedAlternationEvaluators

/-!
# Clocked `BinaryMachine` Evaluators for Pure Circuits and Truth Tables

Builds on `ClockedAlternationCore`, `ClockedAlternationHierarchy`, and `ClockedAlternationEvaluators`
to implement polynomial-time `BinaryMachine.Program` evaluators (`InBM_P`, choice-free) for:

1. **Pure Boolean Circuit Evaluation (`evalPure_inBM_P`):** Decodes `OracleCircuit.Circuit`
   packets `(xs, z)`, checks gate and output well-formedness over `z` with empty oracle, and
   evaluates `ConstructiveKarpLipton.evalPure c z` in cubic `StackBlock` transitions.
2. **Truth-Table Consistency (`computesTableBool_inBM_P`):** Verifies `|T| = 2^m` via
   `sbCheckPow2`, increments `m`-bit assignment counters in LSB order via `sbIncBin`, and checks
   every truth-table row against `evalPure` in quartic `StackBlock` transitions.
-/

namespace PNP.ClockedAlternationPureTables

open PNP.OracleCircuit hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.ClockedSearch
open PNP.BinaryBlock
open PNP.SATCertificate hiding Word
open PNP.OptimalProofSystems
open PNP.ConstructiveKarpLipton hiding Word
open PNP.KannanTheorem hiding Word
open PNP.ClockedAlternationCore
open PNP.ClockedAlternationHierarchy
open PNP.ClockedAlternationEvaluators

/-! ## Section 4B: Clocked `evalPure` and `computesTableBool` -/

/-- Canonical packet encoding `(xs, z)` for `ConstructiveKarpLipton.evalPure`:
returns `evalPure c z` when `OracleCircuit.parse xs = some c`, and `false` otherwise. -/
def evalPurePacket (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (xs, z) =>
      match OracleCircuit.parse xs with
      | none => false
      | some c => ConstructiveKarpLipton.evalPure c z

/-- On well-formed `bmTuple2 (OracleCircuit.encode C) z` packets, `evalPurePacket`
computes `ConstructiveKarpLipton.evalPure C z` (and `false` if `C` is ill-formed). -/
@[simp] theorem evalPurePacket_bmTuple2 (C : OracleCircuit.Circuit) (z : Word) :
    evalPurePacket (bmTuple2 (OracleCircuit.encode C) z) =
      if C.WellFormed then ConstructiveKarpLipton.evalPure C z else false := by
  simp only [evalPurePacket, bmTuple2, unpackPairProof_pairProof]
  by_cases hwf : C.WellFormed
  · simp [OracleCircuit.parse_encode C hwf, hwf]
  · simp [OracleCircuit.parse, OracleCircuit.parseRaw_encode C, hwf]

private def evalGatesChecked (vc : Nat) (z : Word) :
    Nat → Word → List Bool → Option (List Bool × Word)
  | 0, xs, vals => some (vals, xs)
  | n + 1, xs, vals => do
      let (g, tail) ← OracleCircuit.parseGate xs
      if g.valid vc vals.length then
        evalGatesChecked vc z n tail (vals ++ [g.eval emptyOracle z vals])
      else none

private theorem evalGatesChecked_eq (vc : Nat) (z : Word) :
    ∀ (n : Nat) (xs : Word) (vals : List Bool),
      match OracleCircuit.parseGates n xs with
      | none => evalGatesChecked vc z n xs vals = none
      | some (gs, rest) =>
          evalGatesChecked vc z n xs vals =
            if ∀ (j : Nat) (hj : j < gs.length), gs[j].valid vc (vals.length + j) = true then
              some (OracleCircuit.evalGates emptyOracle z gs vals, rest)
            else none := by
  intro n; induction n with
  | zero =>
      intro xs vals
      simp [OracleCircuit.parseGates, evalGatesChecked, OracleCircuit.evalGates]
  | succ n ih =>
      intro xs vals
      cases hpg : OracleCircuit.parseGate xs with
      | none =>
          simp [OracleCircuit.parseGates, hpg, evalGatesChecked]
      | some gt =>
          obtain ⟨g, tail⟩ := gt
          simp only [OracleCircuit.parseGates, hpg, Option.bind_eq_bind, Option.bind_some, evalGatesChecked]
          cases hps : OracleCircuit.parseGates n tail with
          | none =>
              have hih := ih tail (vals ++ [g.eval emptyOracle z vals])
              rw [hps] at hih
              simp only [Option.bind]
              by_cases hgv : g.valid vc vals.length = true
              · simp [hgv, hih]
              · simp [hgv]
          | some gr =>
              obtain ⟨gs, rest⟩ := gr
              have hih := ih tail (vals ++ [g.eval emptyOracle z vals])
              rw [hps] at hih
              simp only [List.length_append, List.length_singleton] at hih ⊢
              dsimp only [bind, pure, Option.bind]
              let ggs := g :: gs
              by_cases hgv : g.valid vc vals.length = true
              · simp only [hgv, ↓reduceIte, hih, OracleCircuit.evalGates]
                by_cases h₁ :
                    ∀ (j : Nat) (hj : j < gs.length), gs[j].valid vc (vals.length + 1 + j) = true
                · by_cases h₂ :
                      ∀ (j : Nat) (hj : j < ggs.length), ggs[j].valid vc (vals.length + j) = true
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true h₁), ite_eq_left_of_eq_true _ _ (eq_true h₂)]
                  · exfalso; apply h₂; intro j hj
                    cases j with
                    | zero => simpa [ggs] using hgv
                    | succ j' =>
                        have hj' : j' < gs.length := by simp only [ggs, List.length_cons] at hj; omega
                        have hidx : vals.length + (j' + 1) = vals.length + 1 + j' := by omega
                        simpa [ggs, hidx] using h₁ j' hj'
                · by_cases h₂ :
                      ∀ (j : Nat) (hj : j < ggs.length), ggs[j].valid vc (vals.length + j) = true
                  · exfalso; apply h₁; intro j hj
                    have hj' : j + 1 < ggs.length := by simp only [ggs, List.length_cons]; omega
                    have hidx : vals.length + (j + 1) = vals.length + 1 + j := by omega
                    simpa [ggs, hidx] using h₂ (j + 1) hj'
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false h₁), ite_eq_right_of_eq_false _ _ (eq_false h₂)]
              · simp only [hgv, Bool.false_eq_true, ↓reduceIte]
                by_cases h₂ :
                    ∀ (j : Nat) (hj : j < ggs.length), ggs[j].valid vc (vals.length + j) = true
                · exfalso; apply hgv
                  have h0 := h₂ 0 (by simp [ggs])
                  simpa [ggs] using h0
                · rw [ite_eq_right_of_eq_false _ _ (eq_false h₂)]

private theorem evalPure_parse_eq_evalGatesChecked (xs z : Word) :
    (match OracleCircuit.parse xs with
     | none => false
     | some c => ConstructiveKarpLipton.evalPure c z) =
    match OracleCircuit.parseUnary xs with
    | some (vc, t1) =>
        match OracleCircuit.parseUnary t1 with
        | some (ng, t2) =>
            match OracleCircuit.parseUnary t2 with
            | some (outIdx, t3) =>
                match evalGatesChecked vc z ng t3 [] with
                | some (vals, []) => if outIdx < vals.length then vals.getD outIdx false else false
                | _ => false
            | none => false
        | none => false
    | none => false := by
  dsimp only [OracleCircuit.parse, OracleCircuit.parseRaw]
  cases hu1 : OracleCircuit.parseUnary xs with
  | none => dsimp only [bind, Option.bind]
  | some p1 =>
      obtain ⟨vc, t1⟩ := p1
      dsimp only [bind, Option.bind]
      cases hu2 : OracleCircuit.parseUnary t1 with
      | none => dsimp only [bind, Option.bind]
      | some p2 =>
          obtain ⟨ng, t2⟩ := p2
          dsimp only [bind, Option.bind]
          cases hu3 : OracleCircuit.parseUnary t2 with
          | none => dsimp only [bind, Option.bind]
          | some p3 =>
              obtain ⟨outIdx, t3⟩ := p3
              dsimp only [bind, Option.bind]
              have heq := evalGatesChecked_eq vc z ng t3 []
              cases hpg : OracleCircuit.parseGates ng t3 with
              | none =>
                  rw [hpg] at heq
                  rw [heq]
              | some gr =>
                  obtain ⟨gs, rest⟩ := gr
                  rw [hpg] at heq
                  simp only [List.length_nil, Nat.zero_add] at heq
                  rw [heq]
                  dsimp only [bind, pure, Option.bind]
                  cases rest with
                  | cons b tl =>
                      simp only [List.cons_ne_nil, ↓reduceIte]
                      split_ifs <;> rfl
                  | nil =>
                      simp only [↓reduceIte]
                      have hlen_eval : (OracleCircuit.evalGates emptyOracle z gs []).length = gs.length := by
                        have hgen : ∀ (glist : List OracleCircuit.Gate) (acc : List Bool),
                            (OracleCircuit.evalGates emptyOracle z glist acc).length = acc.length + glist.length := by
                          intro glist; induction glist with
                          | nil => intro acc; simp [OracleCircuit.evalGates]
                          | cons hd tl ihg =>
                              intro acc
                              simp only [OracleCircuit.evalGates, ihg, List.length_append, List.length_cons,
                                List.length_nil]
                              omega
                        simpa using hgen gs []
                      by_cases hwf : ({ varCount := vc, gates := gs, output := outIdx } :
                          OracleCircuit.Circuit).WellFormed
                      · by_cases hall : ∀ (j : Nat) (hj : j < gs.length), gs[j].valid vc j = true
                        · rw [ite_eq_left_of_eq_true _ _ (eq_true hwf), ite_eq_left_of_eq_true _ _ (eq_true hall)]
                          dsimp only
                          rw [ite_eq_left_of_eq_true _ _ (eq_true (by rw [hlen_eval]; exact hwf.1))]
                          simp only [ConstructiveKarpLipton.evalPure, OracleCircuit.evaluate,
                            OracleCircuit.lookup, List.getD_eq_getElem?_getD]
                        · exact absurd (fun j hj => hwf.2 ⟨j, hj⟩) hall
                      · by_cases hall : ∀ (j : Nat) (hj : j < gs.length), gs[j].valid vc j = true
                        · rw [ite_eq_right_of_eq_false _ _ (eq_false hwf), ite_eq_left_of_eq_true _ _ (eq_true hall)]
                          dsimp only
                          split_ifs with hout
                          · exact absurd ⟨by rw [← hlen_eval]; exact hout, fun i => hall i.val i.isLt⟩ hwf
                          · rfl
                        · rw [ite_eq_right_of_eq_false _ _ (eq_false hwf), ite_eq_right_of_eq_false _ _ (eq_false hall)]

private def checkOracleFields (i : Nat) : Nat → Word → Option Word
  | 0, xs => some xs
  | n + 1, xs => do
      let (idx, tail) ← OracleCircuit.parseUnary xs
      if idx < i then checkOracleFields i n tail else none

private theorem checkOracleFields_iff (i n : Nat) (xs rest : Word) :
    checkOracleFields i n xs = some rest ↔
      ∃ is, OracleCircuit.parseFields n xs = some (is, rest) ∧
        is.all (fun j => decide (j < i)) = true := by
  induction n generalizing xs with
  | zero =>
      simp only [checkOracleFields, OracleCircuit.parseFields, Option.some.injEq]
      constructor
      · intro h; exact ⟨[], h ▸ rfl, rfl⟩
      · rintro ⟨is, his, _⟩; simp only [Prod.mk.injEq] at his; exact his.2
  | succ n ih =>
      dsimp only [checkOracleFields, OracleCircuit.parseFields]
      cases hpu : OracleCircuit.parseUnary xs with
      | none => simp
      | some p =>
          obtain ⟨idx, tail⟩ := p
          dsimp only [bind, pure, Option.bind]
          by_cases hlt : idx < i
          · simp only [hlt, ↓reduceIte, ih tail]
            constructor
            · rintro ⟨is, his, hall⟩
              exact ⟨idx :: is, by rw [his], by simp [hlt, hall]⟩
            · rintro ⟨is, his, hall⟩
              cases hpf : OracleCircuit.parseFields n tail with
              | none => rw [hpf] at his; simp at his
              | some pr =>
                  obtain ⟨is', rest'⟩ := pr
                  rw [hpf] at his
                  simp only [Option.some.injEq, Prod.mk.injEq] at his
                  obtain ⟨rfl, rfl⟩ := his
                  simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
                  exact ⟨is', rfl, hall.2⟩
          · simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff]
            rintro ⟨is, his, hall⟩
            cases hpf : OracleCircuit.parseFields n tail with
            | none => rw [hpf] at his; simp at his
            | some pr =>
                obtain ⟨is', rest'⟩ := pr
                rw [hpf] at his
                simp only [Option.some.injEq, Prod.mk.injEq] at his
                obtain ⟨rfl, _⟩ := his
                simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hall
                exact hlt hall.1

private def sbOracleLoop (k : Nat) (reg : Fin 14 → Fin k) : StackBlock k 2 :=
  let step : StackBlock k 2 :=
    sbIfPop (reg 7) (sbRet 0)
      (sbSeq2 (sbParseUnary k (reg 0) (reg 6) (reg 13))
        (sbSeq2 (sbGetNth k (reg 5) (reg 6) (reg 8) (reg 12) (reg 13))
          (sbIfPop (reg 8) (sbRet 1) (sbRet 1) (sbRet 1))
          (sbSeq1 (.push (reg 13) true) (sbRet 0)))
        (sbSeq1 (.push (reg 13) true) (sbRet 0)))
      (sbSeq2 (sbParseUnary k (reg 0) (reg 6) (reg 13))
        (sbSeq2 (sbGetNth k (reg 5) (reg 6) (reg 8) (reg 12) (reg 13))
          (sbIfPop (reg 8) (sbRet 1) (sbRet 1) (sbRet 1))
          (sbSeq1 (.push (reg 13) true) (sbRet 0)))
        (sbSeq1 (.push (reg 13) true) (sbRet 0)))
  sbSeq1 (.loop step) (sbIfPop (reg 13) (sbRet 0) (sbRet 1) (sbRet 1))

private theorem sb_oracleLoop {k : Nat} {reg : Fin 14 → Fin k} (hinj : Function.Injective reg)
    (cnt : Nat) (xs : Word) (st : SBState k)
    (h0 : st (reg 0) = xs) (h6 : st (reg 6) = []) (h7 : st (reg 7) = List.replicate cnt true)
    (h8 : st (reg 8) = []) (h12 : st (reg 12) = []) (h13 : st (reg 13) = []) :
    ∃ st', SB (sbOracleLoop k reg) st
      (match checkOracleFields (st (reg 5)).length cnt xs with | some _ => 0 | none => 1)
      st' ((cnt + 1) * (3 * (st (reg 5)).length + 26) + 9 * xs.length + 4) ∧
      (∀ rest, checkOracleFields (st (reg 5)).length cnt xs = some rest →
        st' (reg 0) = rest ∧ st' (reg 6) = [] ∧ st' (reg 7) = [] ∧ st' (reg 8) = [] ∧
        st' (reg 12) = [] ∧ st' (reg 13) = [] ∧
        ∀ r, r ≠ reg 0 → r ≠ reg 6 → r ≠ reg 7 → r ≠ reg 8 → r ≠ reg 12 → r ≠ reg 13 → st' r = st r) := by
  let step : StackBlock k 2 :=
    sbIfPop (reg 7) (sbRet 0)
      (sbSeq2 (sbParseUnary k (reg 0) (reg 6) (reg 13))
        (sbSeq2 (sbGetNth k (reg 5) (reg 6) (reg 8) (reg 12) (reg 13))
          (sbIfPop (reg 8) (sbRet 1) (sbRet 1) (sbRet 1))
          (sbSeq1 (.push (reg 13) true) (sbRet 0)))
        (sbSeq1 (.push (reg 13) true) (sbRet 0)))
      (sbSeq2 (sbParseUnary k (reg 0) (reg 6) (reg 13))
        (sbSeq2 (sbGetNth k (reg 5) (reg 6) (reg 8) (reg 12) (reg 13))
          (sbIfPop (reg 8) (sbRet 1) (sbRet 1) (sbRet 1))
          (sbSeq1 (.push (reg 13) true) (sbRet 0)))
        (sbSeq1 (.push (reg 13) true) (sbRet 0)))
  let iv := (st (reg 5)).length
  have hloop : ∀ (c : Nat) (w : Word) (s0 : SBState k),
      s0 (reg 5) = st (reg 5) → s0 (reg 0) = w → s0 (reg 6) = [] →
      s0 (reg 7) = List.replicate c true → s0 (reg 8) = [] → s0 (reg 12) = [] → s0 (reg 13) = [] →
      ∃ s1, SB (.loop step) s0 0 s1 ((c + 1) * (3 * iv + 26) + 9 * w.length + 1) ∧
        (match checkOracleFields iv c w with
         | some rest => s1 (reg 0) = rest ∧ s1 (reg 6) = [] ∧ s1 (reg 7) = [] ∧ s1 (reg 8) = [] ∧
             s1 (reg 12) = [] ∧ s1 (reg 13) = [] ∧
             ∀ r, r ≠ reg 0 → r ≠ reg 6 → r ≠ reg 7 → r ≠ reg 8 → r ≠ reg 12 → r ≠ reg 13 → s1 r = s0 r
         | none => ∃ tl, s1 (reg 13) = true :: tl) := by
    intro c; induction c with
    | zero =>
        intro w s0 _ hw h6' h7' h8' h12' h13'
        simp only [checkOracleFields]
        exact ⟨s0, sb_weaken (sb_loop_exit (sb_ifPop_empty h7' (sb_ret (0 : Fin 2) s0))) (by omega),
          hw, h6', h7', h8', h12', h13', fun _ _ _ _ _ _ _ => rfl⟩
    | succ c ih =>
        intro w s0 h5' hw h6' h7' h8' h12' h13'
        let s1 := sbUpd s0 (reg 7) (List.replicate c true)
        have hs1_7 : s0 (reg 7) = true :: List.replicate c true := by rw [h7', List.replicate_succ]
        have hs1_0 : s1 (reg 0) = w := by dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide))]; exact hw
        have hs1_5 : s1 (reg 5) = st (reg 5) := by dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide))]; exact h5'
        have hs1_6 : s1 (reg 6) = [] := by dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide))]; exact h6'
        have hs1_8 : s1 (reg 8) = [] := by dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide))]; exact h8'
        have hs1_12 : s1 (reg 12) = [] := by dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide))]; exact h12'
        have hs1_13 : s1 (reg 13) = [] := by dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide))]; exact h13'
        cases hpu : OracleCircuit.parseUnary w with
        | none =>
            have hpu_sat : SATCertificate.parseUnary (s1 (reg 0)) = none := by
              rw [hs1_0, ← parseUnary_oracle_eq_sat, hpu]
            obtain ⟨s2, hs2, h2pres⟩ := @sb_parseUnary_none k (reg 0) (reg 6) (reg 13)
              (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) s1 hpu_sat hs1_13
            let s3 := sbUpd s2 (reg 13) (true :: s2 (reg 13))
            have ep : SB (.push (reg 13) true) s2 0 s3 1 := sb_push (reg 13) true s2
            have estep : SB step s0 0 s3 (4 * w.length + 8) :=
              sb_weaken (sb_ifPop_true hs1_7 (sb_seq2_1 hs2 (sb_seq1 ep (sb_ret (0 : Fin 2) s3))))
                (by rw [hs1_0]; omega)
            have hcf : checkOracleFields iv (c + 1) w = none := by
              dsimp only [checkOracleFields]; rw [hpu]; rfl
            rw [hcf]
            have hmul : 52 ≤ (c + 1 + 1) * (3 * iv + 26) := by nlinarith
            exact ⟨s3, sb_weaken (sb_loop_exit estep) (by omega), ⟨s2 (reg 13), by dsimp only [s3]; rw [sbUpd_self]⟩⟩
        | some pr =>
            obtain ⟨idx, tail⟩ := pr
            have hw_eq : w = SATCertificate.unary idx ++ tail :=
              SATCertificate.parseUnary_sound (by rw [← parseUnary_oracle_eq_sat]; exact hpu)
            have hlen_w : w.length = idx + 1 + tail.length := by
              rw [hw_eq, List.length_append, SATCertificate.unary_length]
            have epu := @sb_parseUnary_some k (reg 0) (reg 6) (reg 13)
              (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
              idx tail s1 (by rw [hs1_0]; exact hw_eq) hs1_13
            let s2 := sbUpd (sbUpd s1 (reg 0) tail) (reg 6) (List.replicate idx true ++ s1 (reg 6))
            have hs2_5 : s2 (reg 5) = st (reg 5) := by
              dsimp only [s2]; rw [sbUpd_ne _ (hinj.ne (by decide)), sbUpd_ne _ (hinj.ne (by decide))]; exact hs1_5
            have hs2_6 : s2 (reg 6) = List.replicate idx true := by
              dsimp only [s2]; rw [sbUpd_self, hs1_6, List.append_nil]
            have hs2_12 : s2 (reg 12) = [] := by
              dsimp only [s2]; rw [sbUpd_ne _ (hinj.ne (by decide)), sbUpd_ne _ (hinj.ne (by decide))]; exact hs1_12
            have hs2_13 : s2 (reg 13) = [] := by
              dsimp only [s2]; rw [sbUpd_ne _ (hinj.ne (by decide)), sbUpd_ne _ (hinj.ne (by decide))]; exact hs1_13
            have eg := @sb_getNth k (reg 5) (reg 6) (reg 8) (reg 12) (reg 13)
              (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
              (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
              (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) s2 hs2_12 hs2_13
            have hlen_6 : (s2 (reg 6)).length = idx := by rw [hs2_6, List.length_replicate]
            have hlen_5 : (s2 (reg 5)).length = iv := by rw [hs2_5]
            rw [hlen_6, hlen_5] at eg
            by_cases hlt : idx < iv
            · simp only [hlt, ↓reduceIte] at eg
              let bit := (s2 (reg 5)).getD idx false
              let s3 := sbUpd (sbUpd s2 (reg 6) []) (reg 8) (bit :: s2 (reg 8))
              let s4 := sbUpd s3 (reg 8) (s2 (reg 8))
              have ebit : SB (sbIfPop (reg 8) (sbRet (1 : Fin 2))
                  (sbRet (1 : Fin 2)) (sbRet (1 : Fin 2))) s3 1 s4 2 := by
                have hs3_8 : s3 (reg 8) = bit :: s2 (reg 8) := by dsimp only [s3]; rw [sbUpd_self]
                cases hbit : bit
                · rw [hbit] at hs3_8; exact sb_ifPop_false hs3_8 (sb_ret (1 : Fin 2) s4)
                · rw [hbit] at hs3_8; exact sb_ifPop_true hs3_8 (sb_ret (1 : Fin 2) s4)
              have estep : SB step s0 1 s4 (9 * idx + 3 * iv + 24) := by
                refine sb_weaken (sb_ifPop_true hs1_7 (sb_seq2_0 epu (sb_seq2_0 eg ebit))) ?_
                omega
              have hs4_0 : s4 (reg 0) = tail := by
                dsimp only [s4, s3, s2]
                rw [sbUpd_ne _ (hinj.ne (by decide : (0 : Fin 14) ≠ 8)),
                  sbUpd_ne _ (hinj.ne (by decide : (0 : Fin 14) ≠ 8)),
                  sbUpd_ne _ (hinj.ne (by decide : (0 : Fin 14) ≠ 6)),
                  sbUpd_ne _ (hinj.ne (by decide : (0 : Fin 14) ≠ 6)), sbUpd_self]
              have hs4_5 : s4 (reg 5) = st (reg 5) := by
                dsimp only [s4, s3]; rw [sbUpd_ne _ (hinj.ne (by decide)), sbUpd_ne _ (hinj.ne (by decide)),
                  sbUpd_ne _ (hinj.ne (by decide))]; exact hs2_5
              have hs4_6 : s4 (reg 6) = [] := by
                dsimp only [s4, s3]; rw [sbUpd_ne _ (hinj.ne (by decide)), sbUpd_ne _ (hinj.ne (by decide)), sbUpd_self]
              have hs4_7 : s4 (reg 7) = List.replicate c true := by
                dsimp only [s4, s3, s2, s1]
                rw [sbUpd_ne _ (hinj.ne (by decide : (7 : Fin 14) ≠ 8)),
                  sbUpd_ne _ (hinj.ne (by decide : (7 : Fin 14) ≠ 8)),
                  sbUpd_ne _ (hinj.ne (by decide : (7 : Fin 14) ≠ 6)),
                  sbUpd_ne _ (hinj.ne (by decide : (7 : Fin 14) ≠ 6)),
                  sbUpd_ne _ (hinj.ne (by decide : (7 : Fin 14) ≠ 0)), sbUpd_self]
              have hs4_8 : s4 (reg 8) = [] := by
                dsimp only [s4, s3, s2]
                rw [sbUpd_self, sbUpd_ne _ (hinj.ne (by decide)),
                  sbUpd_ne _ (hinj.ne (by decide))]
                exact hs1_8
              have hs4_12 : s4 (reg 12) = [] := by
                dsimp only [s4, s3]; rw [sbUpd_ne _ (hinj.ne (by decide)), sbUpd_ne _ (hinj.ne (by decide)),
                  sbUpd_ne _ (hinj.ne (by decide))]; exact hs2_12
              have hs4_13 : s4 (reg 13) = [] := by
                dsimp only [s4, s3]; rw [sbUpd_ne _ (hinj.ne (by decide)), sbUpd_ne _ (hinj.ne (by decide)),
                  sbUpd_ne _ (hinj.ne (by decide))]; exact hs2_13
              obtain ⟨sf, hsf, hprop⟩ := ih tail s4 hs4_5 hs4_0 hs4_6 hs4_7 hs4_8 hs4_12 hs4_13
              have hcf : checkOracleFields iv (c + 1) w = checkOracleFields iv c tail := by
                dsimp only [checkOracleFields]; rw [hpu]; simp [hlt]
              rw [hcf]
              refine ⟨sf, sb_weaken (sb_loop_step estep hsf) ?_, ?_⟩
              · rw [hlen_w]; nlinarith
              · cases hct : checkOracleFields iv c tail with
                | none => rw [hct] at hprop; exact hprop
                | some rest =>
                    rw [hct] at hprop
                    obtain ⟨h0r, h6r, h7r, h8r, h12r, h13r, hpres⟩ := hprop
                    refine ⟨h0r, h6r, h7r, h8r, h12r, h13r, fun r hr0 hr6 hr7 hr8 hr12 hr13 => ?_⟩
                    rw [hpres r hr0 hr6 hr7 hr8 hr12 hr13]
                    dsimp only [s4, s3, s2, s1]
                    rw [sbUpd_ne _ hr8, sbUpd_ne _ hr8, sbUpd_ne _ hr6, sbUpd_ne _ hr6, sbUpd_ne _ hr0,
                      sbUpd_ne _ hr7]
            · simp only [hlt, ↓reduceIte] at eg
              let s3 := sbUpd s2 (reg 6) []
              let s4 := sbUpd s3 (reg 13) (true :: s3 (reg 13))
              have ep : SB (.push (reg 13) true) s3 0 s4 1 := sb_push (reg 13) true s3
              have estep : SB step s0 0 s4 (9 * idx + 3 * iv + 23) := by
                refine sb_weaken
                  (sb_ifPop_true hs1_7 (sb_seq2_0 epu (sb_seq2_1 eg (sb_seq1 ep (sb_ret (0 : Fin 2) s4))))) ?_
                omega
              have hcf : checkOracleFields iv (c + 1) w = none := by
                dsimp only [checkOracleFields]; rw [hpu]; simp [hlt]
              rw [hcf]
              refine ⟨s4, sb_weaken (sb_loop_exit estep) ?_, ⟨s3 (reg 13), by dsimp only [s4]; rw [sbUpd_self]⟩⟩
              rw [hlen_w]; nlinarith
  obtain ⟨s1, hs1, hprop⟩ := hloop cnt xs st rfl h0 h6 h7 h8 h12 h13
  cases hcf : checkOracleFields (st (reg 5)).length cnt xs with
  | some rest =>
      rw [hcf] at hprop
      obtain ⟨h0r, h6r, h7r, h8r, h12r, h13r, hpres⟩ := hprop
      have epost : SB (sbIfPop (reg 13) (sbRet 0) (sbRet 1) (sbRet 1)) s1 0 s1 2 :=
        sb_ifPop_empty h13r (sb_ret (0 : Fin 2) s1)
      dsimp only [iv] at hs1
      refine ⟨s1, sb_weaken (sb_seq1 hs1 epost) (by omega), fun rest' hrest' => ?_⟩
      simp only [Option.some.injEq] at hrest'
      subst hrest'
      exact ⟨h0r, h6r, h7r, h8r, h12r, h13r, hpres⟩
  | none =>
      rw [hcf] at hprop
      obtain ⟨tl, h13tl⟩ := hprop
      let s2 := sbUpd s1 (reg 13) tl
      have epost : SB (sbIfPop (reg 13) (sbRet 0) (sbRet 1) (sbRet 1)) s1 1 s2 2 :=
        sb_ifPop_true h13tl (sb_ret (1 : Fin 2) s2)
      dsimp only [iv] at hs1
      exact ⟨s2, sb_weaken (sb_seq1 hs1 epost) (by omega), fun rest h => by simp at h⟩

/-! ## Section 4B (Part 2b): Gate Evaluators and `evalPure_inBM_P` -/

private theorem sbUpd_reg_ne {k n : Nat} {reg : Fin n → Fin k} (hinj : Function.Injective reg)
    (st : SBState k) {i j : Fin n} (v : Word) (h : i ≠ j) :
    sbUpd st (reg j) v (reg i) = st (reg i) :=
  sbUpd_ne st (hinj.ne h) v

private theorem sbUpd_ne_ge6 {k : Nat} {reg : Fin 14 → Fin k} {r : Fin k}
    (hrc : ∀ j : Fin 14, 6 ≤ j.val → r ≠ reg j)
    (st : SBState k) (j : Fin 14) (v : Word) (hj : 6 ≤ j.val) :
    sbUpd st (reg j) v r = st r :=
  sbUpd_ne st (hrc j hj) v

local macro "sb_reg_peel" h:ident : tactic =>
  `(tactic| repeat (first
    | rw [sbUpd_self]
    | (rw [sbUpd_reg_ne $h] <;> [skip; decide])
    | rw [sbUpd_ne _ (by assumption)]
    | rw [sbUpd_ne _ (Ne.symm (by assumption))]))

local macro "sb_nonscratch_peel" hr0:ident hr5:ident hrc:ident : tactic =>
  `(tactic| repeat (first
    | rw [sbUpd_ne _ $hr0]
    | rw [sbUpd_ne _ $hr5]
    | (rw [sbUpd_ne_ge6 $hrc] <;> [skip; decide])))

private def RegsClean {k : Nat} (reg : Fin 14 → Fin k) (st : SBState k) : Prop :=
  ∀ j : Fin 14, 6 ≤ j.val → st (reg j) = []

private theorem regsClean_upd0 {k : Nat} {reg : Fin 14 → Fin k} (hinj : Function.Injective reg)
    {st : SBState k} (hc : RegsClean reg st) (w : Word) : RegsClean reg (sbUpd st (reg 0) w) :=
  fun j hj => by
    rw [sbUpd_ne _ (hinj.ne (by intro h; have hv := congrArg Fin.val h; simp at hv; omega))]
    exact hc j hj

private theorem regsClean_upd5 {k : Nat} {reg : Fin 14 → Fin k} (hinj : Function.Injective reg)
    {st : SBState k} (hc : RegsClean reg st) (w : Word) : RegsClean reg (sbUpd st (reg 5) w) :=
  fun j hj => by
    rw [sbUpd_ne _ (hinj.ne (by intro h; have hv := congrArg Fin.val h; simp at hv; omega))]
    exact hc j hj

private theorem regsClean_of_cases {k : Nat} {reg : Fin 14 → Fin k} (st : SBState k)
    (h6 : st (reg 6) = []) (h7 : st (reg 7) = []) (h8 : st (reg 8) = []) (h9 : st (reg 9) = [])
    (h10 : st (reg 10) = []) (h11 : st (reg 11) = []) (h12 : st (reg 12) = []) (h13 : st (reg 13) = []) :
    RegsClean reg st := by
  intro j hj
  rcases j with ⟨jv, _⟩
  have h6le : 6 ≤ jv := hj
  have hv : jv = 6 ∨ jv = 7 ∨ jv = 8 ∨ jv = 9 ∨ jv = 10 ∨ jv = 11 ∨ jv = 12 ∨ jv = 13 := by omega
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private def NonScratchEq {k : Nat} (reg : Fin 14 → Fin k) (st st' : SBState k) : Prop :=
  ∀ r, r ≠ reg 0 → r ≠ reg 5 → (∀ j : Fin 14, 6 ≤ j.val → r ≠ reg j) → st' r = st r

private theorem sb_parseUnary_some_reg {k : Nat} {reg : Fin 14 → Fin k}
    (hinj : Function.Injective reg) (iIn iOut iErr : Fin 14)
    {m : Nat} {rest : Word} (st : SBState k)
    (hin : st (reg iIn) = SATCertificate.unary m ++ rest) (herr : st (reg iErr) = [])
    (h12 : iIn ≠ iOut := by decide) (h13 : iIn ≠ iErr := by decide) (h23 : iOut ≠ iErr := by decide) :
    SB (sbParseUnary k (reg iIn) (reg iOut) (reg iErr)) st 0
      (sbUpd (sbUpd st (reg iIn) rest) (reg iOut) (List.replicate m true ++ st (reg iOut)))
      (4 * m + 5) :=
  sb_parseUnary_some (hinj.ne h12) (hinj.ne h13) (hinj.ne h23) st hin herr

private theorem sb_parseUnary_none_reg {k : Nat} {reg : Fin 14 → Fin k}
    (hinj : Function.Injective reg) (iIn iOut iErr : Fin 14)
    (st : SBState k) (hnone : SATCertificate.parseUnary (st (reg iIn)) = none)
    (herr : st (reg iErr) = [])
    (h12 : iIn ≠ iOut := by decide) (h13 : iIn ≠ iErr := by decide) (h23 : iOut ≠ iErr := by decide) :
    ∃ st', SB (sbParseUnary k (reg iIn) (reg iOut) (reg iErr)) st 1 st'
      (4 * (st (reg iIn)).length + 5) ∧
      ∀ r, r ≠ reg iIn → r ≠ reg iOut → r ≠ reg iErr → st' r = st r :=
  sb_parseUnary_none (hinj.ne h12) (hinj.ne h13) (hinj.ne h23) st hnone herr

private theorem sb_copyWord_reg {k : Nat} {reg : Fin 14 → Fin k}
    (hinj : Function.Injective reg) (iSrc iDst iScr : Fin 14)
    (st : SBState k) (hscr : st (reg iScr) = [])
    (h12 : iSrc ≠ iDst := by decide) (h13 : iSrc ≠ iScr := by decide)
    (h23 : iDst ≠ iScr := by decide) :
    SB (sbCopyWord k (reg iSrc) (reg iDst) (reg iScr)) st 0
      (sbUpd st (reg iDst) (st (reg iSrc) ++ st (reg iDst)))
      (7 * (st (reg iSrc)).length + 5) :=
  sb_copyWord (hinj.ne h12) (hinj.ne h13) (hinj.ne h23) st hscr

private theorem sb_ltLen_reg {k : Nat} {reg : Fin 14 → Fin k}
    (hinj : Function.Injective reg) (iA iB iErr : Fin 14)
    (st : SBState k) (herr : st (reg iErr) = [])
    (h12 : iA ≠ iB := by decide) (h13 : iA ≠ iErr := by decide) (h23 : iB ≠ iErr := by decide) :
    SB (sbLtLen k (reg iA) (reg iB) (reg iErr)) st
      (if (st (reg iA)).length < (st (reg iB)).length then 0 else 1)
      (sbUpd (sbUpd (sbUpd st (reg iA) []) (reg iB) []) (reg iErr) [])
      (2 * ((st (reg iA)).length + (st (reg iB)).length) + 8) :=
  sb_ltLen (hinj.ne h12) (hinj.ne h13) (hinj.ne h23) st herr

private theorem sb_getNth_reg {k : Nat} {reg : Fin 14 → Fin k}
    (hinj : Function.Injective reg) (iList iIdx iOut iScr iFlag : Fin 14)
    (st : SBState k) (hscr : st (reg iScr) = []) (hfl : st (reg iFlag) = [])
    (h12 : iList ≠ iIdx := by decide) (h13 : iList ≠ iOut := by decide)
    (h14 : iList ≠ iScr := by decide) (h15 : iList ≠ iFlag := by decide)
    (h23 : iIdx ≠ iOut := by decide) (h24 : iIdx ≠ iScr := by decide)
    (h25 : iIdx ≠ iFlag := by decide) (h34 : iOut ≠ iScr := by decide)
    (h35 : iOut ≠ iFlag := by decide) (h45 : iScr ≠ iFlag := by decide) :
    SB (sbGetNth k (reg iList) (reg iIdx) (reg iOut) (reg iScr) (reg iFlag)) st
      (if (st (reg iIdx)).length < (st (reg iList)).length then 0 else 1)
      (if (st (reg iIdx)).length < (st (reg iList)).length then
        sbUpd (sbUpd st (reg iIdx) []) (reg iOut)
          ((st (reg iList)).getD (st (reg iIdx)).length false :: st (reg iOut))
      else sbUpd st (reg iIdx) [])
      (5 * (st (reg iIdx)).length + 3 * (st (reg iList)).length + 15) :=
  sb_getNth (hinj.ne h12) (hinj.ne h13) (hinj.ne h14) (hinj.ne h15)
    (hinj.ne h23) (hinj.ne h24) (hinj.ne h25) (hinj.ne h34) (hinj.ne h35) (hinj.ne h45)
    st hscr hfl

private theorem sb_pushBottom_reg {k : Nat} {reg : Fin 14 → Fin k}
    (hinj : Function.Injective reg) (iDst iScr : Fin 14) (b : Bool)
    (st : SBState k) (hscr : st (reg iScr) = [])
    (hne : iDst ≠ iScr := by decide) :
    SB (sbPushBottom k (reg iDst) (reg iScr) b) st 0
      (sbUpd st (reg iDst) (st (reg iDst) ++ [b])) (6 * (st (reg iDst)).length + 7) :=
  sb_pushBottom (hinj.ne hne) b st hscr

private def sbGateInput (k : Nat) (reg : Fin 14 → Fin k) : StackBlock k 2 :=
  sbSeq2 (sbParseUnary k (reg 0) (reg 6) (reg 13))
    (sbSeq1 (sbCopyWord k (reg 6) (reg 7) (reg 8))
      (sbSeq1 (sbCopyWord k (reg 1) (reg 10) (reg 8))
        (sbSeq2 (sbLtLen k (reg 7) (reg 10) (reg 13))
          (sbSeq2 (sbGetNth k (reg 4) (reg 6) (reg 8) (reg 12) (reg 13))
            (sbIfPop (reg 8)
              (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet 0))
              (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet 0))
              (sbSeq1 (sbPushBottom k (reg 5) (reg 6) true) (sbRet 0)))
            (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet 0)))
          (sbRet 1))))
    (sbRet 1)

private theorem sb_gateInput {k : Nat} {reg : Fin 14 → Fin k} (hinj : Function.Injective reg)
    (vc : Nat) (xs z : Word) (vals : List Bool) (st : SBState k)
    (h0 : st (reg 0) = xs) (h1 : st (reg 1) = List.replicate vc true)
    (h4 : st (reg 4) = z) (h5 : st (reg 5) = vals) (hclean : RegsClean reg st) :
    match OracleCircuit.parseUnary xs with
    | none =>
        ∃ st', SB (sbGateInput k reg) st 1 st'
          (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length)
    | some (i, tail) =>
        if i < vc then
          ∃ st', SB (sbGateInput k reg) st 0 st'
            (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length) ∧
            st' (reg 0) = tail ∧ st' (reg 5) = vals ++ [OracleCircuit.lookup z i] ∧
            RegsClean reg st' ∧ NonScratchEq reg st st'
        else
          ∃ st', SB (sbGateInput k reg) st 1 st'
            (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length) := by
  have h13 : st (reg 13) = [] := hclean 13 (by decide)
  cases hpu : OracleCircuit.parseUnary xs with
  | none =>
      have hpu_sat : SATCertificate.parseUnary (st (reg 0)) = none := by
        rw [h0, ← parseUnary_oracle_eq_sat, hpu]
      obtain ⟨s1, hs1, _⟩ := sb_parseUnary_none_reg hinj 0 6 13 st hpu_sat h13
      refine ⟨s1, sb_weaken (sb_seq2_1 hs1 (sb_ret (1 : Fin 2) s1)) ?_⟩
      rw [h0]
      have hg3 : 3 ≤ vals.length + 3 := by omega
      nlinarith
  | some p =>
      obtain ⟨i, tail⟩ := p
      dsimp only
      have hxs_eq : xs = SATCertificate.unary i ++ tail := OracleCircuit.parseUnary_sound xs i tail hpu
      have hxs_len : xs.length = i + 1 + tail.length := by
        rw [hxs_eq, List.length_append, SATCertificate.unary_length]
      have e1 := sb_parseUnary_some_reg hinj 0 6 13 st (h0.trans hxs_eq) h13
      let s1 := sbUpd (sbUpd st (reg 0) tail) (reg 6) (List.replicate i true ++ st (reg 6))
      have hs1_6 : s1 (reg 6) = List.replicate i true := by
        dsimp only [s1]; rw [sbUpd_self, hclean 6 (by decide), List.append_nil]
      have hs1_1 : s1 (reg 1) = List.replicate vc true := by
        dsimp only [s1]; sb_reg_peel hinj; exact h1
      have hs1_4 : s1 (reg 4) = z := by
        dsimp only [s1]; sb_reg_peel hinj; exact h4
      have hs1_5 : s1 (reg 5) = vals := by
        dsimp only [s1]; sb_reg_peel hinj; exact h5
      have hs1_8 : s1 (reg 8) = [] := by
        dsimp only [s1]; sb_reg_peel hinj; exact hclean 8 (by decide)
      have e2 := sb_copyWord_reg hinj 6 7 8 s1 hs1_8
      let s2 := sbUpd s1 (reg 7) (s1 (reg 6) ++ s1 (reg 7))
      have hs2_7 : s2 (reg 7) = List.replicate i true := by
        dsimp only [s2]; rw [sbUpd_self, hs1_6]; dsimp only [s1]; sb_reg_peel hinj
        rw [hclean 7 (by decide), List.append_nil]
      have hs2_1 : s2 (reg 1) = List.replicate vc true := by
        dsimp only [s2]; sb_reg_peel hinj; exact hs1_1
      have hs2_8 : s2 (reg 8) = [] := by
        dsimp only [s2]; sb_reg_peel hinj; exact hs1_8
      have e3 := sb_copyWord_reg hinj 1 10 8 s2 hs2_8
      let s3 := sbUpd s2 (reg 10) (s2 (reg 1) ++ s2 (reg 10))
      have hs3_7 : s3 (reg 7) = List.replicate i true := by
        dsimp only [s3]; sb_reg_peel hinj; exact hs2_7
      have hs3_10 : s3 (reg 10) = List.replicate vc true := by
        dsimp only [s3]; rw [sbUpd_self, hs2_1]; dsimp only [s2, s1]; sb_reg_peel hinj
        rw [hclean 10 (by decide), List.append_nil]
      have hs3_13 : s3 (reg 13) = [] := by
        dsimp only [s3, s2, s1]; sb_reg_peel hinj; exact h13
      have e4 := sb_ltLen_reg hinj 7 10 13 s3 hs3_13
      rw [hs3_7, hs3_10, List.length_replicate, List.length_replicate] at e4
      let s4 := sbUpd (sbUpd (sbUpd s3 (reg 7) []) (reg 10) []) (reg 13) []
      by_cases hivc : i < vc
      · simp only [hivc, ↓reduceIte] at e4 ⊢
        have hs4_4 : s4 (reg 4) = z := by
          dsimp only [s4, s3, s2]; sb_reg_peel hinj; exact hs1_4
        have hs4_5 : s4 (reg 5) = vals := by
          dsimp only [s4, s3, s2]; sb_reg_peel hinj; exact hs1_5
        have hs4_6 : s4 (reg 6) = List.replicate i true := by
          dsimp only [s4, s3, s2]; sb_reg_peel hinj; exact hs1_6
        have hs4_8 : s4 (reg 8) = [] := by
          dsimp only [s4, s3, s2]; sb_reg_peel hinj; exact hs1_8
        have hs4_12 : s4 (reg 12) = [] := by
          dsimp only [s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 12 (by decide)
        have hs4_13 : s4 (reg 13) = [] := by dsimp only [s4]; rw [sbUpd_self]
        have e5 := sb_getNth_reg hinj 4 6 8 12 13 s4 hs4_12 hs4_13
        rw [hs4_4, hs4_6, List.length_replicate] at e5
        by_cases hiz : i < z.length
        · simp only [hiz, ↓reduceIte] at e5
          let b := z.getD i false
          let s5 := sbUpd (sbUpd s4 (reg 6) []) (reg 8) (b :: s4 (reg 8))
          have hs5_8 : s5 (reg 8) = b :: [] := by
            dsimp only [s5]; rw [sbUpd_self, hs4_8]
          have hs5_5 : s5 (reg 5) = vals := by
            dsimp only [s5]; sb_reg_peel hinj; exact hs4_5
          have hs5_6 : s5 (reg 6) = [] := by
            dsimp only [s5]; sb_reg_peel hinj
          let s6 := sbUpd s5 (reg 8) []
          have hs6_5 : s6 (reg 5) = vals := by
            dsimp only [s6]; sb_reg_peel hinj; exact hs5_5
          have hs6_6 : s6 (reg 6) = [] := by
            dsimp only [s6]; sb_reg_peel hinj; exact hs5_6
          have ep := sb_pushBottom_reg hinj 5 6 b s6 hs6_6
          let s7 := sbUpd s6 (reg 5) (s6 (reg 5) ++ [b])
          have ebranch : SB (sbIfPop (reg 8)
              (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet (0 : Fin 2)))
              (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet (0 : Fin 2)))
              (sbSeq1 (sbPushBottom k (reg 5) (reg 6) true) (sbRet (0 : Fin 2))))
              s5 0 s7 (6 * vals.length + 9) := by
            cases hb : b
            · simp only [hb] at hs5_8
              have hs7' : s7 = sbUpd s6 (reg 5) (s6 (reg 5) ++ [false]) := by simp [s7, hb]
              rw [hs7']
              exact sb_weaken (sb_ifPop_false hs5_8
                (sb_seq1 (sb_pushBottom_reg hinj 5 6 false s6 hs6_6) (sb_ret (0 : Fin 2) _))) (by rw [hs6_5]; omega)
            · simp only [hb] at hs5_8
              have hs7' : s7 = sbUpd s6 (reg 5) (s6 (reg 5) ++ [true]) := by simp [s7, hb]
              rw [hs7']
              exact sb_weaken (sb_ifPop_true hs5_8
                (sb_seq1 (sb_pushBottom_reg hinj 5 6 true s6 hs6_6) (sb_ret (0 : Fin 2) _))) (by rw [hs6_5]; omega)
          refine ⟨s7, sb_weaken (sb_seq2_0 e1 (sb_seq1 e2 (sb_seq1 e3
              (sb_seq2_0 e4 (sb_seq2_0 e5 ebranch))))) ?_, ?_, ?_, ?_, ?_⟩
          · rw [hs1_6, hs2_1, List.length_replicate, List.length_replicate]
            have hi_le : i ≤ xs.length := by omega
            nlinarith
          · dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj
          · dsimp only [s7]; rw [sbUpd_self, hs6_5]
            simp only [b, OracleCircuit.lookup, List.getD_eq_getElem?_getD]
          · exact regsClean_of_cases s7
              (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
              (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
              (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
              (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 9 (by decide))
              (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
              (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 11 (by decide))
              (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 12 (by decide))
              (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
          · intro r hr0 hr5 hrc
            dsimp only [s7, s6, s5, s4, s3, s2, s1]
            sb_nonscratch_peel hr0 hr5 hrc
        · repeat rw [ite_eq_right_of_eq_false _ _ (eq_false hiz)] at e5
          let s5 := sbUpd s4 (reg 6) []
          have hs5_5 : s5 (reg 5) = vals := by
            dsimp only [s5]; sb_reg_peel hinj; exact hs4_5
          have hs5_6 : s5 (reg 6) = [] := by dsimp only [s5]; rw [sbUpd_self]
          have ep := sb_pushBottom_reg hinj 5 6 false s5 hs5_6
          let s6 := sbUpd s5 (reg 5) (s5 (reg 5) ++ [false])
          refine ⟨s6, sb_weaken (sb_seq2_0 e1 (sb_seq1 e2 (sb_seq1 e3
              (sb_seq2_0 e4 (sb_seq2_1 e5 (sb_seq1 ep (sb_ret (0 : Fin 2) s6))))))) ?_, ?_, ?_, ?_, ?_⟩
          · rw [hs1_6, hs2_1, hs5_5, List.length_replicate, List.length_replicate]
            have hi_le : i ≤ xs.length := by omega
            nlinarith
          · dsimp only [s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj
          · dsimp only [s6]; rw [sbUpd_self, hs5_5]
            have hnone : z[i]? = none := List.getElem?_eq_none (by omega)
            simp [OracleCircuit.lookup, hnone]
          · exact regsClean_of_cases s6
              (by dsimp only [s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
              (by dsimp only [s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
              (by dsimp only [s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 8 (by decide))
              (by dsimp only [s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 9 (by decide))
              (by dsimp only [s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
              (by dsimp only [s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 11 (by decide))
              (by dsimp only [s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 12 (by decide))
              (by dsimp only [s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
          · intro r hr0 hr5 hrc
            dsimp only [s6, s5, s4, s3, s2, s1]
            sb_nonscratch_peel hr0 hr5 hrc
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hivc)] at e4 ⊢
        refine ⟨s4, sb_weaken (sb_seq2_0 e1 (sb_seq1 e2 (sb_seq1 e3
            (sb_seq2_1 e4 (sb_ret (1 : Fin 2) s4))))) ?_⟩
        rw [hs1_6, hs2_1, List.length_replicate, List.length_replicate]
        have hi_le : i ≤ xs.length := by omega
        nlinarith

private def sbGateNeg (k : Nat) (reg : Fin 14 → Fin k) : StackBlock k 2 :=
  sbSeq2 (sbParseUnary k (reg 0) (reg 6) (reg 13))
    (sbSeq2 (sbGetNth k (reg 5) (reg 6) (reg 8) (reg 12) (reg 13))
      (sbIfPop (reg 8) (sbRet 1)
        (sbSeq1 (sbPushBottom k (reg 5) (reg 6) true) (sbRet 0))
        (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet 0)))
      (sbRet 1))
    (sbRet 1)

private theorem sb_gateNeg {k : Nat} {reg : Fin 14 → Fin k} (hinj : Function.Injective reg)
    (vc : Nat) (xs z : Word) (vals : List Bool) (st : SBState k)
    (h0 : st (reg 0) = xs) (h5 : st (reg 5) = vals) (hclean : RegsClean reg st) :
    match OracleCircuit.parseUnary xs with
    | none =>
        ∃ st', SB (sbGateNeg k reg) st 1 st'
          (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length)
    | some (i, tail) =>
        if i < vals.length then
          ∃ st', SB (sbGateNeg k reg) st 0 st'
            (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length) ∧
            st' (reg 0) = tail ∧ st' (reg 5) = vals ++ [!OracleCircuit.lookup vals i] ∧
            RegsClean reg st' ∧ NonScratchEq reg st st'
        else
          ∃ st', SB (sbGateNeg k reg) st 1 st'
            (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length) := by
  have h13 : st (reg 13) = [] := hclean 13 (by decide)
  cases hpu : OracleCircuit.parseUnary xs with
  | none =>
      have hpu_sat : SATCertificate.parseUnary (st (reg 0)) = none := by
        rw [h0, ← parseUnary_oracle_eq_sat, hpu]
      obtain ⟨s1, hs1, _⟩ := sb_parseUnary_none_reg hinj 0 6 13 st hpu_sat h13
      refine ⟨s1, sb_weaken (sb_seq2_1 hs1 (sb_ret (1 : Fin 2) s1)) ?_⟩
      rw [h0]; nlinarith
  | some p =>
      obtain ⟨i, tail⟩ := p
      dsimp only
      have hxs_eq : xs = SATCertificate.unary i ++ tail := OracleCircuit.parseUnary_sound xs i tail hpu
      have hxs_len : xs.length = i + 1 + tail.length := by
        rw [hxs_eq, List.length_append, SATCertificate.unary_length]
      have e1 := sb_parseUnary_some_reg hinj 0 6 13 st (h0.trans hxs_eq) h13
      let s1 := sbUpd (sbUpd st (reg 0) tail) (reg 6) (List.replicate i true ++ st (reg 6))
      have hs1_5 : s1 (reg 5) = vals := by dsimp only [s1]; sb_reg_peel hinj; exact h5
      have hs1_6 : s1 (reg 6) = List.replicate i true := by
        dsimp only [s1]; rw [sbUpd_self, hclean 6 (by decide), List.append_nil]
      have hs1_8 : s1 (reg 8) = [] := by
        dsimp only [s1]; sb_reg_peel hinj; exact hclean 8 (by decide)
      have hs1_12 : s1 (reg 12) = [] := by
        dsimp only [s1]; sb_reg_peel hinj; exact hclean 12 (by decide)
      have hs1_13 : s1 (reg 13) = [] := by
        dsimp only [s1]; sb_reg_peel hinj; exact h13
      have e2 := sb_getNth_reg hinj 5 6 8 12 13 s1 hs1_12 hs1_13
      rw [hs1_5, hs1_6, List.length_replicate] at e2
      by_cases hiv : i < vals.length
      · simp only [hiv, ↓reduceIte] at e2 ⊢
        let b := vals.getD i false
        let s2 := sbUpd (sbUpd s1 (reg 6) []) (reg 8) (b :: s1 (reg 8))
        have hs2_8 : s2 (reg 8) = b :: [] := by dsimp only [s2]; rw [sbUpd_self, hs1_8]
        let s3 := sbUpd s2 (reg 8) []
        have hs3_5 : s3 (reg 5) = vals := by dsimp only [s3, s2]; sb_reg_peel hinj; exact hs1_5
        have hs3_6 : s3 (reg 6) = [] := by dsimp only [s3, s2]; sb_reg_peel hinj
        have ep := sb_pushBottom_reg hinj 5 6 (!b) s3 hs3_6
        let s4 := sbUpd s3 (reg 5) (s3 (reg 5) ++ [!b])
        have ebranch : SB (sbIfPop (reg 8) (sbRet (1 : Fin 2))
            (sbSeq1 (sbPushBottom k (reg 5) (reg 6) true) (sbRet (0 : Fin 2)))
            (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet (0 : Fin 2))))
            s2 0 s4 (6 * vals.length + 9) := by
          cases hb : b
          · simp only [hb] at hs2_8
            have hs4' : s4 = sbUpd s3 (reg 5) (s3 (reg 5) ++ [true]) := by simp [s4, hb]
            rw [hs4']
            exact sb_weaken (sb_ifPop_false hs2_8
              (sb_seq1 (sb_pushBottom_reg hinj 5 6 true s3 hs3_6) (sb_ret (0 : Fin 2) _))) (by rw [hs3_5]; omega)
          · simp only [hb] at hs2_8
            have hs4' : s4 = sbUpd s3 (reg 5) (s3 (reg 5) ++ [false]) := by simp [s4, hb]
            rw [hs4']
            exact sb_weaken (sb_ifPop_true hs2_8
              (sb_seq1 (sb_pushBottom_reg hinj 5 6 false s3 hs3_6) (sb_ret (0 : Fin 2) _))) (by rw [hs3_5]; omega)
        refine ⟨s4, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 ebranch)) ?_, ?_, ?_, ?_, ?_⟩
        · have hi_le : i ≤ xs.length := by omega
          nlinarith
        · dsimp only [s4, s3, s2, s1]; sb_reg_peel hinj
        · dsimp only [s4]; rw [sbUpd_self, hs3_5]
          simp only [b, OracleCircuit.lookup, List.getD_eq_getElem?_getD]
        · exact regsClean_of_cases s4
            (by dsimp only [s4, s3, s2, s1]; sb_reg_peel hinj)
            (by dsimp only [s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 7 (by decide))
            (by dsimp only [s4, s3, s2, s1]; sb_reg_peel hinj)
            (by dsimp only [s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 9 (by decide))
            (by dsimp only [s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 10 (by decide))
            (by dsimp only [s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 11 (by decide))
            (by dsimp only [s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 12 (by decide))
            (by dsimp only [s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 13 (by decide))
        · intro r hr0 hr5 hrc
          dsimp only [s4, s3, s2, s1]
          sb_nonscratch_peel hr0 hr5 hrc
      · repeat rw [ite_eq_right_of_eq_false _ _ (eq_false hiv)] at e2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hiv)]
        let s2 := sbUpd s1 (reg 6) []
        refine ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (1 : Fin 2) s2))) ?_⟩
        have hi_le : i ≤ xs.length := by omega
        nlinarith

private def sbGateConj (k : Nat) (reg : Fin 14 → Fin k) : StackBlock k 2 :=
  sbSeq2 (sbParseUnary k (reg 0) (reg 6) (reg 13))
    (sbSeq2 (sbParseUnary k (reg 0) (reg 7) (reg 13))
      (sbSeq2 (sbGetNth k (reg 5) (reg 6) (reg 8) (reg 12) (reg 13))
        (sbSeq2 (sbGetNth k (reg 5) (reg 7) (reg 9) (reg 12) (reg 13))
          (sbIfPop (reg 8) (sbRet 1)
            (sbIfPop (reg 9) (sbRet 1)
              (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet 0))
              (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet 0)))
            (sbIfPop (reg 9) (sbRet 1)
              (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet 0))
              (sbSeq1 (sbPushBottom k (reg 5) (reg 6) true) (sbRet 0))))
          (sbRet 1))
        (sbRet 1))
      (sbRet 1))
    (sbRet 1)

private theorem sb_gateConj {k : Nat} {reg : Fin 14 → Fin k} (hinj : Function.Injective reg)
    (vc : Nat) (xs z : Word) (vals : List Bool) (st : SBState k)
    (h0 : st (reg 0) = xs) (h5 : st (reg 5) = vals) (hclean : RegsClean reg st) :
    match OracleCircuit.parseUnary xs with
    | none =>
        ∃ st', SB (sbGateConj k reg) st 1 st'
          (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length)
    | some (i, t1) =>
        match OracleCircuit.parseUnary t1 with
        | none =>
            ∃ st', SB (sbGateConj k reg) st 1 st'
              (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length)
        | some (j, tail) =>
            if i < vals.length ∧ j < vals.length then
              ∃ st', SB (sbGateConj k reg) st 0 st'
                (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length) ∧
                st' (reg 0) = tail ∧
                st' (reg 5) = vals ++ [OracleCircuit.lookup vals i && OracleCircuit.lookup vals j] ∧
                RegsClean reg st' ∧ NonScratchEq reg st st'
            else
              ∃ st', SB (sbGateConj k reg) st 1 st'
                (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length) := by
  have h13 : st (reg 13) = [] := hclean 13 (by decide)
  cases hpu1 : OracleCircuit.parseUnary xs with
  | none =>
      have hpu_sat : SATCertificate.parseUnary (st (reg 0)) = none := by
        rw [h0, ← parseUnary_oracle_eq_sat, hpu1]
      obtain ⟨s1, hs1, _⟩ := sb_parseUnary_none_reg hinj 0 6 13 st hpu_sat h13
      refine ⟨s1, sb_weaken (sb_seq2_1 hs1 (sb_ret (1 : Fin 2) s1)) ?_⟩
      rw [h0]; nlinarith
  | some p1 =>
      obtain ⟨i, t1⟩ := p1
      dsimp only
      have hxs_eq : xs = SATCertificate.unary i ++ t1 := OracleCircuit.parseUnary_sound xs i t1 hpu1
      have hxs_len : xs.length = i + 1 + t1.length := by
        rw [hxs_eq, List.length_append, SATCertificate.unary_length]
      have e1 := sb_parseUnary_some_reg hinj 0 6 13 st (h0.trans hxs_eq) h13
      let s1 := sbUpd (sbUpd st (reg 0) t1) (reg 6) (List.replicate i true ++ st (reg 6))
      have hs1_0 : s1 (reg 0) = t1 := by dsimp only [s1]; sb_reg_peel hinj
      have hs1_5 : s1 (reg 5) = vals := by dsimp only [s1]; sb_reg_peel hinj; exact h5
      have hs1_6 : s1 (reg 6) = List.replicate i true := by
        dsimp only [s1]; rw [sbUpd_self, hclean 6 (by decide), List.append_nil]
      have hs1_7 : s1 (reg 7) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact hclean 7 (by decide)
      have hs1_8 : s1 (reg 8) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact hclean 8 (by decide)
      have hs1_9 : s1 (reg 9) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact hclean 9 (by decide)
      have hs1_12 : s1 (reg 12) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact hclean 12 (by decide)
      have hs1_13 : s1 (reg 13) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact h13
      cases hpu2 : OracleCircuit.parseUnary t1 with
      | none =>
          dsimp only
          have hpu_sat : SATCertificate.parseUnary (s1 (reg 0)) = none := by
            rw [hs1_0, ← parseUnary_oracle_eq_sat, hpu2]
          obtain ⟨s2, hs2, _⟩ := sb_parseUnary_none_reg hinj 0 7 13 s1 hpu_sat hs1_13
          refine ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 hs2 (sb_ret (1 : Fin 2) s2))) ?_⟩
          rw [hs1_0]
          have hle : i + t1.length ≤ xs.length := by omega
          nlinarith
      | some p2 =>
          obtain ⟨j, tail⟩ := p2
          dsimp only
          have ht1_eq : t1 = SATCertificate.unary j ++ tail := OracleCircuit.parseUnary_sound t1 j tail hpu2
          have ht1_len : t1.length = j + 1 + tail.length := by
            rw [ht1_eq, List.length_append, SATCertificate.unary_length]
          have e2 := sb_parseUnary_some_reg hinj 0 7 13 s1 (hs1_0.trans ht1_eq) hs1_13
          let s2 := sbUpd (sbUpd s1 (reg 0) tail) (reg 7) (List.replicate j true ++ s1 (reg 7))
          have hs2_5 : s2 (reg 5) = vals := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_5
          have hs2_6 : s2 (reg 6) = List.replicate i true := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_6
          have hs2_7 : s2 (reg 7) = List.replicate j true := by
            dsimp only [s2]; rw [sbUpd_self, hs1_7, List.append_nil]
          have hs2_8 : s2 (reg 8) = [] := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_8
          have hs2_9 : s2 (reg 9) = [] := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_9
          have hs2_12 : s2 (reg 12) = [] := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_12
          have hs2_13 : s2 (reg 13) = [] := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_13
          have e3 := sb_getNth_reg hinj 5 6 8 12 13 s2 hs2_12 hs2_13
          rw [hs2_5, hs2_6, List.length_replicate] at e3
          by_cases hiv : i < vals.length
          · repeat rw [ite_eq_left_of_eq_true _ _ (eq_true hiv)] at e3
            let bi := vals.getD i false
            let s3 := sbUpd (sbUpd s2 (reg 6) []) (reg 8) (bi :: s2 (reg 8))
            have hs3_5 : s3 (reg 5) = vals := by dsimp only [s3]; sb_reg_peel hinj; exact hs2_5
            have hs3_7 : s3 (reg 7) = List.replicate j true := by dsimp only [s3]; sb_reg_peel hinj; exact hs2_7
            have hs3_8 : s3 (reg 8) = [bi] := by dsimp only [s3]; rw [sbUpd_self, hs2_8]
            have hs3_9 : s3 (reg 9) = [] := by dsimp only [s3]; sb_reg_peel hinj; exact hs2_9
            have hs3_12 : s3 (reg 12) = [] := by dsimp only [s3]; sb_reg_peel hinj; exact hs2_12
            have hs3_13 : s3 (reg 13) = [] := by dsimp only [s3]; sb_reg_peel hinj; exact hs2_13
            have e4 := sb_getNth_reg hinj 5 7 9 12 13 s3 hs3_12 hs3_13
            rw [hs3_5, hs3_7, List.length_replicate] at e4
            by_cases hjv : j < vals.length
            · have hboth : i < vals.length ∧ j < vals.length := ⟨hiv, hjv⟩
              repeat rw [ite_eq_left_of_eq_true _ _ (eq_true hjv)] at e4
              rw [ite_eq_left_of_eq_true _ _ (eq_true hboth)]
              let bj := vals.getD j false
              let s4 := sbUpd (sbUpd s3 (reg 7) []) (reg 9) (bj :: s3 (reg 9))
              have hs4_8 : s4 (reg 8) = [bi] := by dsimp only [s4]; sb_reg_peel hinj; exact hs3_8
              have hs4_9 : s4 (reg 9) = [bj] := by dsimp only [s4]; rw [sbUpd_self, hs3_9]
              let s5 := sbUpd s4 (reg 8) []
              have hs5_9 : s5 (reg 9) = [bj] := by dsimp only [s5]; sb_reg_peel hinj; exact hs4_9
              let s6 := sbUpd s5 (reg 9) []
              have hs6_5 : s6 (reg 5) = vals := by
                dsimp only [s6, s5, s4]; sb_reg_peel hinj; exact hs3_5
              have hs6_6 : s6 (reg 6) = [] := by
                dsimp only [s6, s5, s4, s3]; sb_reg_peel hinj
              have ep := sb_pushBottom_reg hinj 5 6 (bi && bj) s6 hs6_6
              let s7 := sbUpd s6 (reg 5) (s6 (reg 5) ++ [bi && bj])
              have ebranch : SB (sbIfPop (reg 8) (sbRet (1 : Fin 2))
                  (sbIfPop (reg 9) (sbRet (1 : Fin 2))
                    (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet (0 : Fin 2)))
                    (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet (0 : Fin 2))))
                  (sbIfPop (reg 9) (sbRet (1 : Fin 2))
                    (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet (0 : Fin 2)))
                    (sbSeq1 (sbPushBottom k (reg 5) (reg 6) true) (sbRet (0 : Fin 2)))))
                  s4 0 s7 (6 * vals.length + 11) := by
                cases hbi : bi <;> cases hbj : bj
                · simp only [hbi, hbj] at hs4_8 hs5_9
                  have hs7' : s7 = sbUpd s6 (reg 5) (s6 (reg 5) ++ [false]) := by simp [s7, hbi, hbj]
                  rw [hs7']
                  exact sb_weaken (sb_ifPop_false hs4_8 (sb_ifPop_false hs5_9
                    (sb_seq1 (sb_pushBottom_reg hinj 5 6 false s6 hs6_6) (sb_ret (0 : Fin 2) _))))
                    (by rw [hs6_5]; omega)
                · simp only [hbi, hbj] at hs4_8 hs5_9
                  have hs7' : s7 = sbUpd s6 (reg 5) (s6 (reg 5) ++ [false]) := by simp [s7, hbi, hbj]
                  rw [hs7']
                  exact sb_weaken (sb_ifPop_false hs4_8 (sb_ifPop_true hs5_9
                    (sb_seq1 (sb_pushBottom_reg hinj 5 6 false s6 hs6_6) (sb_ret (0 : Fin 2) _))))
                    (by rw [hs6_5]; omega)
                · simp only [hbi, hbj] at hs4_8 hs5_9
                  have hs7' : s7 = sbUpd s6 (reg 5) (s6 (reg 5) ++ [false]) := by simp [s7, hbi, hbj]
                  rw [hs7']
                  exact sb_weaken (sb_ifPop_true hs4_8 (sb_ifPop_false hs5_9
                    (sb_seq1 (sb_pushBottom_reg hinj 5 6 false s6 hs6_6) (sb_ret (0 : Fin 2) _))))
                    (by rw [hs6_5]; omega)
                · simp only [hbi, hbj] at hs4_8 hs5_9
                  have hs7' : s7 = sbUpd s6 (reg 5) (s6 (reg 5) ++ [true]) := by simp [s7, hbi, hbj]
                  rw [hs7']
                  exact sb_weaken (sb_ifPop_true hs4_8 (sb_ifPop_true hs5_9
                    (sb_seq1 (sb_pushBottom_reg hinj 5 6 true s6 hs6_6) (sb_ret (0 : Fin 2) _))))
                    (by rw [hs6_5]; omega)
              refine ⟨s7, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_0 e4 ebranch)))) ?_,
                  ?_, ?_, ?_, ?_⟩
              · have hij_le : i + j ≤ xs.length := by omega
                nlinarith
              · dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj
              · dsimp only [s7]; rw [sbUpd_self, hs6_5]
                simp only [bi, bj, OracleCircuit.lookup, List.getD_eq_getElem?_getD]
              · exact regsClean_of_cases s7
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj)
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 10 (by decide))
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 11 (by decide))
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 12 (by decide))
                  (by dsimp only [s7, s6, s5, s4, s3, s2, s1]; sb_reg_peel hinj; exact hclean 13 (by decide))
              · intro r hr0 hr5 hrc
                dsimp only [s7, s6, s5, s4, s3, s2, s1]
                sb_nonscratch_peel hr0 hr5 hrc
            · have hnboth : ¬ (i < vals.length ∧ j < vals.length) := fun h => hjv h.2
              repeat rw [ite_eq_right_of_eq_false _ _ (eq_false hjv)] at e4
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnboth)]
              let s4 := sbUpd s3 (reg 7) []
              refine ⟨s4, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                  (sb_seq2_1 e4 (sb_ret (1 : Fin 2) s4))))) ?_⟩
              have hij_le : i + j ≤ xs.length := by omega
              nlinarith
          · have hnboth : ¬ (i < vals.length ∧ j < vals.length) := fun h => hiv h.1
            repeat rw [ite_eq_right_of_eq_false _ _ (eq_false hiv)] at e3
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnboth)]
            let s3 := sbUpd s2 (reg 6) []
            refine ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 e3 (sb_ret (1 : Fin 2) s3)))) ?_⟩
            have hij_le : i + j ≤ xs.length := by omega
            nlinarith

private def sbGateOracle (k : Nat) (reg : Fin 14 → Fin k) : StackBlock k 2 :=
  sbSeq2 (sbParseUnary k (reg 0) (reg 7) (reg 13))
    (sbSeq2 (sbOracleLoop k reg)
      (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet 0))
      (sbRet 1))
    (sbRet 1)

private theorem sb_gateOracle {k : Nat} {reg : Fin 14 → Fin k} (hinj : Function.Injective reg)
    (vc : Nat) (xs z : Word) (vals : List Bool) (st : SBState k)
    (h0 : st (reg 0) = xs) (h5 : st (reg 5) = vals) (hclean : RegsClean reg st) :
    match OracleCircuit.parseUnary xs with
    | none =>
        ∃ st', SB (sbGateOracle k reg) st 1 st'
          (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length)
    | some (cnt, t1) =>
        match checkOracleFields vals.length cnt t1 with
        | none =>
            ∃ st', SB (sbGateOracle k reg) st 1 st'
              (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length)
        | some rest =>
            ∃ st', SB (sbGateOracle k reg) st 0 st'
              (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length) ∧
              st' (reg 0) = rest ∧ st' (reg 5) = vals ++ [false] ∧
              RegsClean reg st' ∧ NonScratchEq reg st st' := by
  have h13 : st (reg 13) = [] := hclean 13 (by decide)
  cases hpu : OracleCircuit.parseUnary xs with
  | none =>
      have hpu_sat : SATCertificate.parseUnary (st (reg 0)) = none := by
        rw [h0, ← parseUnary_oracle_eq_sat, hpu]
      obtain ⟨s1, hs1, _⟩ := sb_parseUnary_none_reg hinj 0 7 13 st hpu_sat h13
      refine ⟨s1, sb_weaken (sb_seq2_1 hs1 (sb_ret (1 : Fin 2) s1)) ?_⟩
      rw [h0]; nlinarith
  | some p =>
      obtain ⟨cnt, t1⟩ := p
      dsimp only
      have hxs_eq : xs = SATCertificate.unary cnt ++ t1 := OracleCircuit.parseUnary_sound xs cnt t1 hpu
      have hxs_len : xs.length = cnt + 1 + t1.length := by
        rw [hxs_eq, List.length_append, SATCertificate.unary_length]
      have e1 := sb_parseUnary_some_reg hinj 0 7 13 st (h0.trans hxs_eq) h13
      let s1 := sbUpd (sbUpd st (reg 0) t1) (reg 7) (List.replicate cnt true ++ st (reg 7))
      have hs1_0 : s1 (reg 0) = t1 := by dsimp only [s1]; sb_reg_peel hinj
      have hs1_5 : s1 (reg 5) = vals := by dsimp only [s1]; sb_reg_peel hinj; exact h5
      have hs1_6 : s1 (reg 6) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact hclean 6 (by decide)
      have hs1_7 : s1 (reg 7) = List.replicate cnt true := by
        dsimp only [s1]; rw [sbUpd_self, hclean 7 (by decide), List.append_nil]
      have hs1_8 : s1 (reg 8) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact hclean 8 (by decide)
      have hs1_12 : s1 (reg 12) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact hclean 12 (by decide)
      have hs1_13 : s1 (reg 13) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact h13
      obtain ⟨s2, hs2, hs2_prop⟩ :=
        sb_oracleLoop hinj cnt t1 s1 hs1_0 hs1_6 hs1_7 hs1_8 hs1_12 hs1_13
      rw [hs1_5] at hs2 hs2_prop
      have hloop_bd : 4 * cnt + 5 + ((cnt + 1) * (3 * vals.length + 26) + 9 * t1.length + 4) +
          (6 * vals.length + 8) ≤ 20 * (vals.length + 3) * (xs.length + 1) := by
        have hcnt : cnt + 1 ≤ xs.length := by omega
        have ht1 : t1.length ≤ xs.length := by omega
        have hm : (cnt + 1) * (3 * vals.length + 26) ≤ xs.length * (3 * vals.length + 26) :=
          Nat.mul_le_mul_right _ hcnt
        nlinarith
      cases hcf : checkOracleFields vals.length cnt t1 with
      | none =>
          rw [hcf] at hs2
          dsimp only
          refine ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 hs2 (sb_ret (1 : Fin 2) s2))) ?_⟩
          omega
      | some rest =>
          rw [hcf] at hs2
          dsimp only
          obtain ⟨hs2_0, hs2_6, hs2_7, hs2_8, hs2_12, hs2_13, hs2_pres⟩ := hs2_prop rest hcf
          have hs2_5 : s2 (reg 5) = vals := by
            rw [hs2_pres (reg 5) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
              (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
            exact hs1_5
          have ep := sb_pushBottom_reg hinj 5 6 false s2 hs2_6
          let s3 := sbUpd s2 (reg 5) (s2 (reg 5) ++ [false])
          refine ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 hs2 (sb_seq1 ep (sb_ret (0 : Fin 2) s3)))) ?_,
              ?_, ?_, ?_, ?_⟩
          · rw [hs2_5]; omega
          · dsimp only [s3]; sb_reg_peel hinj; exact hs2_0
          · dsimp only [s3]; rw [sbUpd_self, hs2_5]
          · exact regsClean_of_cases s3
              (by dsimp only [s3]; sb_reg_peel hinj; exact hs2_6)
              (by dsimp only [s3]; sb_reg_peel hinj; exact hs2_7)
              (by dsimp only [s3]; sb_reg_peel hinj; exact hs2_8)
              (by dsimp only [s3]; sb_reg_peel hinj
                  rw [hs2_pres (reg 9) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
                    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
                  dsimp only [s1]; sb_reg_peel hinj; exact hclean 9 (by decide))
              (by dsimp only [s3]; sb_reg_peel hinj
                  rw [hs2_pres (reg 10) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
                    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
                  dsimp only [s1]; sb_reg_peel hinj; exact hclean 10 (by decide))
              (by dsimp only [s3]; sb_reg_peel hinj
                  rw [hs2_pres (reg 11) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
                    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
                  dsimp only [s1]; sb_reg_peel hinj; exact hclean 11 (by decide))
              (by dsimp only [s3]; sb_reg_peel hinj; exact hs2_12)
              (by dsimp only [s3]; sb_reg_peel hinj; exact hs2_13)
          · intro r hr0 hr5 hrc
            dsimp only [s3]; rw [sbUpd_ne _ hr5]
            rw [hs2_pres r hr0 (hrc 6 (by decide)) (hrc 7 (by decide))
              (hrc 8 (by decide)) (hrc 12 (by decide)) (hrc 13 (by decide))]
            dsimp only [s1]; sb_nonscratch_peel hr0 hr5 hrc

private def sbStepGate (k : Nat) (reg : Fin 14 → Fin k) : StackBlock k 2 :=
  sbIfPop (reg 0) (sbRet 1)
    (sbIfPop (reg 0) (sbRet 1)
      (sbIfPop (reg 0) (sbRet 1)
        (sbSeq1 (sbPushBottom k (reg 5) (reg 6) false) (sbRet 0))
        (sbSeq1 (sbPushBottom k (reg 5) (reg 6) true) (sbRet 0)))
      (sbIfPop (reg 0) (sbRet 1)
        (sbGateInput k reg)
        (sbGateNeg k reg)))
    (sbIfPop (reg 0) (sbRet 1)
      (sbIfPop (reg 0) (sbRet 1)
        (sbGateConj k reg)
        (sbGateOracle k reg))
      (sbRet 1))

private theorem sb_stepGate {k : Nat} {reg : Fin 14 → Fin k} (hinj : Function.Injective reg)
    (vc : Nat) (xs z : Word) (vals : List Bool) (st : SBState k)
    (h0 : st (reg 0) = xs) (h1 : st (reg 1) = List.replicate vc true)
    (h4 : st (reg 4) = z) (h5 : st (reg 5) = vals) (hclean : RegsClean reg st) :
    match OracleCircuit.parseGate xs with
    | none =>
        ∃ st', SB (sbStepGate k reg) st 1 st'
          (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length)
    | some (g, tail) =>
        if g.valid vc vals.length then
          ∃ st', SB (sbStepGate k reg) st 0 st'
            (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length) ∧
            st' (reg 0) = tail ∧
            st' (reg 5) = vals ++ [g.eval emptyOracle z vals] ∧
            RegsClean reg st' ∧ NonScratchEq reg st st'
        else
          ∃ st', SB (sbStepGate k reg) st 1 st'
            (20 * (vals.length + 3) * (xs.length + 1) + 9 * vc + 3 * z.length) := by
  have hbig0 : 6 * vals.length + 12 ≤ 20 * (vals.length + 3) * (xs.length + 1) := by
    have h2 : 20 * (vals.length + 3) * (xs.length + 1) =
        20 * vals.length * xs.length + 20 * vals.length + 60 * xs.length + 60 := by ring
    omega
  cases xs with
  | nil =>
      simp only [OracleCircuit.parseGate]
      exact ⟨st, sb_weaken (sb_ifPop_empty h0 (sb_ret (1 : Fin 2) st)) (by omega)⟩
  | cons b1 xs1 =>
      let s1 := sbUpd st (reg 0) xs1
      have hs1_1 : s1 (reg 1) = List.replicate vc true := by dsimp only [s1]; sb_reg_peel hinj; exact h1
      have hs1_4 : s1 (reg 4) = z := by dsimp only [s1]; sb_reg_peel hinj; exact h4
      have hs1_5 : s1 (reg 5) = vals := by dsimp only [s1]; sb_reg_peel hinj; exact h5
      have hs1_c : RegsClean reg s1 := regsClean_upd0 hinj hclean xs1
      cases xs1 with
      | nil =>
          cases b1 <;> simp only [OracleCircuit.parseGate]
          · exact ⟨s1, sb_weaken (sb_ifPop_false h0 (sb_ifPop_empty (sbUpd_self _ _ _) (sb_ret (1 : Fin 2) s1)))
              (by omega)⟩
          · exact ⟨s1, sb_weaken (sb_ifPop_true h0 (sb_ifPop_empty (sbUpd_self _ _ _) (sb_ret (1 : Fin 2) s1)))
              (by omega)⟩
      | cons b2 xs2 =>
          let s2 := sbUpd s1 (reg 0) xs2
          have hs2_0 : s2 (reg 0) = xs2 := sbUpd_self _ _ _
          have hs2_1 : s2 (reg 1) = List.replicate vc true := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_1
          have hs2_4 : s2 (reg 4) = z := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_4
          have hs2_5 : s2 (reg 5) = vals := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_5
          have hs2_c : RegsClean reg s2 := regsClean_upd0 hinj hs1_c xs2
          cases b1 with
          | true =>
              cases b2 with
              | true =>
                  simp only [OracleCircuit.parseGate]
                  exact ⟨s2, sb_weaken (sb_ifPop_true h0 (sb_ifPop_true (sbUpd_self _ _ _)
                    (sb_ret (1 : Fin 2) s2))) (by omega)⟩
              | false =>
                  cases xs2 with
                  | nil =>
                      simp only [OracleCircuit.parseGate]
                      exact ⟨s2, sb_weaken (sb_ifPop_true h0 (sb_ifPop_false (sbUpd_self _ _ _)
                        (sb_ifPop_empty hs2_0 (sb_ret (1 : Fin 2) s2)))) (by omega)⟩
                  | cons b3 tail =>
                      let s3 := sbUpd s2 (reg 0) tail
                      have hs3_0 : s3 (reg 0) = tail := sbUpd_self _ _ _
                      have hs3_5 : s3 (reg 5) = vals := by dsimp only [s3]; sb_reg_peel hinj; exact hs2_5
                      have hs3_c : RegsClean reg s3 := regsClean_upd0 hinj hs2_c tail
                      have hbd_step : 1 + (1 + (1 + (20 * (vals.length + 3) * (tail.length + 1) +
                          9 * vc + 3 * z.length))) ≤
                          20 * (vals.length + 3) * ((true :: false :: b3 :: tail).length + 1) + 9 * vc +
                          3 * z.length := by
                        have hmul : 20 * (vals.length + 3) * (tail.length + 1) + 3 * (20 * (vals.length + 3)) ≤
                            20 * (vals.length + 3) * ((true :: false :: b3 :: tail).length + 1) := by
                          have heq : (true :: false :: b3 :: tail).length + 1 = tail.length + 4 := by
                            simp only [List.length_cons]
                          rw [heq]; nlinarith
                        have hpos : 3 ≤ 3 * (20 * (vals.length + 3)) := by omega
                        omega
                      cases b3 with
                      | false =>
                          simp only [OracleCircuit.parseGate, bind, pure, Option.bind]
                          have hgc := sb_gateConj hinj vc tail z vals s3 hs3_0 hs3_5 hs3_c
                          cases h1 : OracleCircuit.parseUnary tail with
                          | none =>
                              dsimp only [bind, pure, Option.bind]
                              rw [h1] at hgc; dsimp only at hgc
                              obtain ⟨st', hsb'⟩ := hgc
                              exact ⟨st', sb_weaken (sb_ifPop_true h0 (sb_ifPop_false (sbUpd_self _ _ _)
                                (sb_ifPop_false hs2_0 hsb'))) hbd_step⟩
                          | some p1 =>
                              obtain ⟨i, t1⟩ := p1
                              dsimp only [bind, pure, Option.bind]
                              rw [h1] at hgc; dsimp only at hgc
                              cases h2 : OracleCircuit.parseUnary t1 with
                              | none =>
                                  dsimp only [bind, pure, Option.bind]
                                  rw [h2] at hgc; dsimp only at hgc
                                  obtain ⟨st', hsb'⟩ := hgc
                                  exact ⟨st', sb_weaken (sb_ifPop_true h0 (sb_ifPop_false (sbUpd_self _ _ _)
                                    (sb_ifPop_false hs2_0 hsb'))) hbd_step⟩
                              | some p2 =>
                                  obtain ⟨j, rest⟩ := p2
                                  dsimp only [bind, pure, Option.bind]
                                  rw [h2] at hgc; dsimp only at hgc
                                  by_cases hv : i < vals.length ∧ j < vals.length
                                  · have hvb : (OracleCircuit.Gate.conj i j).valid vc vals.length = true :=
                                      decide_eq_true hv
                                    rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at hgc
                                    rw [hvb]
                                    simp only [↓reduceIte, OracleCircuit.Gate.eval]
                                    obtain ⟨st', hsb', hst0, hst5, hstc, hstn⟩ := hgc
                                    refine ⟨st', sb_weaken (sb_ifPop_true h0 (sb_ifPop_false (sbUpd_self _ _ _)
                                      (sb_ifPop_false hs2_0 hsb'))) hbd_step, hst0, hst5, hstc, fun r hr0 hr5 hrc => ?_⟩
                                    rw [hstn r hr0 hr5 hrc]
                                    dsimp only [s3, s2, s1]; sb_nonscratch_peel hr0 hr5 hrc
                                  · have hvb : (OracleCircuit.Gate.conj i j).valid vc vals.length = false :=
                                      decide_eq_false hv
                                    rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at hgc
                                    rw [hvb]
                                    simp only [Bool.false_eq_true, ↓reduceIte]
                                    obtain ⟨st', hsb'⟩ := hgc
                                    exact ⟨st', sb_weaken (sb_ifPop_true h0 (sb_ifPop_false (sbUpd_self _ _ _)
                                      (sb_ifPop_false hs2_0 hsb'))) hbd_step⟩
                      | true =>
                          simp only [OracleCircuit.parseGate, bind, pure, Option.bind]
                          have hgo := sb_gateOracle hinj vc tail z vals s3 hs3_0 hs3_5 hs3_c
                          cases h1 : OracleCircuit.parseUnary tail with
                          | none =>
                              dsimp only [bind, pure, Option.bind]
                              rw [h1] at hgo; dsimp only at hgo
                              obtain ⟨st', hsb'⟩ := hgo
                              exact ⟨st', sb_weaken (sb_ifPop_true h0 (sb_ifPop_false (sbUpd_self _ _ _)
                                (sb_ifPop_true hs2_0 hsb'))) hbd_step⟩
                          | some p1 =>
                              obtain ⟨cnt, t1⟩ := p1
                              dsimp only [bind, pure, Option.bind]
                              rw [h1] at hgo; dsimp only at hgo
                              have hcf_iff := checkOracleFields_iff vals.length cnt t1
                              cases h2 : checkOracleFields vals.length cnt t1 with
                              | none =>
                                  rw [h2] at hgo; dsimp only at hgo
                                  have hpf_none : ∀ is rest, OracleCircuit.parseFields cnt t1 = some (is, rest) →
                                      is.all (fun i => decide (i < vals.length)) = false := by
                                    intro is rest hpf
                                    cases hall : is.all (fun i => decide (i < vals.length)) with
                                    | false => rfl
                                    | true =>
                                        have hsome := (hcf_iff rest).mpr ⟨is, hpf, hall⟩
                                        rw [h2] at hsome; contradiction
                                  cases hpf : OracleCircuit.parseFields cnt t1 with
                                  | none =>
                                      dsimp only
                                      obtain ⟨st', hsb'⟩ := hgo
                                      exact ⟨st', sb_weaken (sb_ifPop_true h0 (sb_ifPop_false (sbUpd_self _ _ _)
                                        (sb_ifPop_true hs2_0 hsb'))) hbd_step⟩
                                  | some pr =>
                                      obtain ⟨is, rest⟩ := pr
                                      dsimp only
                                      have hvb : (OracleCircuit.Gate.oracle is).valid vc vals.length = false :=
                                        hpf_none is rest hpf
                                      rw [hvb]
                                      simp only [Bool.false_eq_true, ↓reduceIte]
                                      obtain ⟨st', hsb'⟩ := hgo
                                      exact ⟨st', sb_weaken (sb_ifPop_true h0 (sb_ifPop_false (sbUpd_self _ _ _)
                                        (sb_ifPop_true hs2_0 hsb'))) hbd_step⟩
                              | some rest =>
                                  rw [h2] at hgo; dsimp only at hgo
                                  obtain ⟨is, hpf, hall⟩ := (hcf_iff rest).mp h2
                                  rw [hpf]
                                  dsimp only
                                  have hvb : (OracleCircuit.Gate.oracle is).valid vc vals.length = true := hall
                                  rw [hvb]
                                  simp only [↓reduceIte, OracleCircuit.Gate.eval, emptyOracle]
                                  obtain ⟨st', hsb', hst0, hst5, hstc, hstn⟩ := hgo
                                  refine ⟨st', sb_weaken (sb_ifPop_true h0 (sb_ifPop_false (sbUpd_self _ _ _)
                                    (sb_ifPop_true hs2_0 hsb'))) hbd_step, hst0, hst5, hstc, fun r hr0 hr5 hrc => ?_⟩
                                  rw [hstn r hr0 hr5 hrc]
                                  dsimp only [s3, s2, s1]; sb_nonscratch_peel hr0 hr5 hrc
          | false =>
              cases xs2 with
              | nil =>
                  cases b2 <;> simp only [OracleCircuit.parseGate]
                  · exact ⟨s2, sb_weaken (sb_ifPop_false h0 (sb_ifPop_false (sbUpd_self _ _ _)
                      (sb_ifPop_empty hs2_0 (sb_ret (1 : Fin 2) s2)))) (by omega)⟩
                  · exact ⟨s2, sb_weaken (sb_ifPop_false h0 (sb_ifPop_true (sbUpd_self _ _ _)
                      (sb_ifPop_empty hs2_0 (sb_ret (1 : Fin 2) s2)))) (by omega)⟩
              | cons b3 tail =>
                  let s3 := sbUpd s2 (reg 0) tail
                  have hs3_0 : s3 (reg 0) = tail := sbUpd_self _ _ _
                  have hs3_1 : s3 (reg 1) = List.replicate vc true := by dsimp only [s3]; sb_reg_peel hinj; exact hs2_1
                  have hs3_4 : s3 (reg 4) = z := by dsimp only [s3]; sb_reg_peel hinj; exact hs2_4
                  have hs3_5 : s3 (reg 5) = vals := by dsimp only [s3]; sb_reg_peel hinj; exact hs2_5
                  have hs3_c : RegsClean reg s3 := regsClean_upd0 hinj hs2_c tail
                  have hbd_step : 1 + (1 + (1 + (20 * (vals.length + 3) * (tail.length + 1) + 9 * vc + 3 * z.length))) ≤
                      20 * (vals.length + 3) * ((false :: b2 :: b3 :: tail).length + 1) + 9 * vc +
                      3 * z.length := by
                    have hmul : 20 * (vals.length + 3) * (tail.length + 1) + 3 * (20 * (vals.length + 3)) ≤
                        20 * (vals.length + 3) * ((false :: b2 :: b3 :: tail).length + 1) := by
                      have heq : (false :: b2 :: b3 :: tail).length + 1 = tail.length + 4 := by
                        simp only [List.length_cons]
                      rw [heq]; nlinarith
                    have hpos : 3 ≤ 3 * (20 * (vals.length + 3)) := by omega
                    omega
                  cases b2 with
                  | false =>
                      have hs3_6' : s3 (reg 6) = [] := hs3_c 6 (by decide)
                      cases b3 with
                      | false =>
                          simp only [OracleCircuit.parseGate, OracleCircuit.Gate.valid, OracleCircuit.Gate.eval,
                            ↓reduceIte]
                          have ep := sb_pushBottom_reg hinj 5 6 false s3 hs3_6'
                          let s4 := sbUpd s3 (reg 5) (s3 (reg 5) ++ [false])
                          refine ⟨s4, sb_weaken (sb_ifPop_false h0 (sb_ifPop_false (sbUpd_self _ _ _)
                              (sb_ifPop_false hs2_0 (sb_seq1 ep (sb_ret (0 : Fin 2) s4))))) ?_,
                              ?_, ?_, regsClean_upd5 hinj hs3_c _, ?_⟩
                          · rw [hs3_5]; omega
                          · dsimp only [s4]; sb_reg_peel hinj; exact hs3_0
                          · dsimp only [s4]; rw [sbUpd_self, hs3_5]
                          · intro r hr0 hr5 hrc; dsimp only [s4, s3, s2, s1]; sb_nonscratch_peel hr0 hr5 hrc
                      | true =>
                          simp only [OracleCircuit.parseGate, OracleCircuit.Gate.valid, OracleCircuit.Gate.eval,
                            ↓reduceIte]
                          have ep := sb_pushBottom_reg hinj 5 6 true s3 hs3_6'
                          let s4 := sbUpd s3 (reg 5) (s3 (reg 5) ++ [true])
                          refine ⟨s4, sb_weaken (sb_ifPop_false h0 (sb_ifPop_false (sbUpd_self _ _ _)
                              (sb_ifPop_true hs2_0 (sb_seq1 ep (sb_ret (0 : Fin 2) s4))))) ?_,
                              ?_, ?_, regsClean_upd5 hinj hs3_c _, ?_⟩
                          · rw [hs3_5]; omega
                          · dsimp only [s4]; sb_reg_peel hinj; exact hs3_0
                          · dsimp only [s4]; rw [sbUpd_self, hs3_5]
                          · intro r hr0 hr5 hrc; dsimp only [s4, s3, s2, s1]; sb_nonscratch_peel hr0 hr5 hrc
                  | true =>
                      cases b3 with
                      | false =>
                          simp only [OracleCircuit.parseGate]
                          have hgi := sb_gateInput hinj vc tail z vals s3 hs3_0 hs3_1 hs3_4 hs3_5 hs3_c
                          cases h1 : OracleCircuit.parseUnary tail with
                          | none =>
                              dsimp only [Option.map]
                              rw [h1] at hgi; dsimp only at hgi
                              obtain ⟨st', hsb'⟩ := hgi
                              exact ⟨st', sb_weaken (sb_ifPop_false h0 (sb_ifPop_true (sbUpd_self _ _ _)
                                (sb_ifPop_false hs2_0 hsb'))) hbd_step⟩
                          | some p1 =>
                              obtain ⟨i, rest⟩ := p1
                              dsimp only [Option.map]
                              rw [h1] at hgi; dsimp only at hgi
                              by_cases hv : i < vc
                              · have hvb : (OracleCircuit.Gate.input i).valid vc vals.length = true :=
                                  decide_eq_true hv
                                rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at hgi
                                rw [hvb]
                                simp only [↓reduceIte, OracleCircuit.Gate.eval]
                                obtain ⟨st', hsb', hst0, hst5, hstc, hstn⟩ := hgi
                                refine ⟨st', sb_weaken (sb_ifPop_false h0 (sb_ifPop_true (sbUpd_self _ _ _)
                                  (sb_ifPop_false hs2_0 hsb'))) hbd_step, hst0, hst5, hstc,
                                  fun r hr0 hr5 hrc => ?_⟩
                                rw [hstn r hr0 hr5 hrc]
                                dsimp only [s3, s2, s1]; sb_nonscratch_peel hr0 hr5 hrc
                              · have hvb : (OracleCircuit.Gate.input i).valid vc vals.length = false :=
                                  decide_eq_false hv
                                rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at hgi
                                rw [hvb]
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                obtain ⟨st', hsb'⟩ := hgi
                                exact ⟨st', sb_weaken (sb_ifPop_false h0 (sb_ifPop_true (sbUpd_self _ _ _)
                                  (sb_ifPop_false hs2_0 hsb'))) hbd_step⟩
                      | true =>
                          simp only [OracleCircuit.parseGate]
                          have hgn := sb_gateNeg hinj vc tail z vals s3 hs3_0 hs3_5 hs3_c
                          cases h1 : OracleCircuit.parseUnary tail with
                          | none =>
                              dsimp only [Option.map]
                              rw [h1] at hgn; dsimp only at hgn
                              obtain ⟨st', hsb'⟩ := hgn
                              exact ⟨st', sb_weaken (sb_ifPop_false h0 (sb_ifPop_true (sbUpd_self _ _ _)
                                (sb_ifPop_true hs2_0 hsb'))) hbd_step⟩
                          | some p1 =>
                              obtain ⟨i, rest⟩ := p1
                              dsimp only [Option.map]
                              rw [h1] at hgn; dsimp only at hgn
                              by_cases hv : i < vals.length
                              · have hvb : (OracleCircuit.Gate.neg i).valid vc vals.length = true :=
                                  decide_eq_true hv
                                rw [ite_eq_left_of_eq_true _ _ (eq_true hv)] at hgn
                                rw [hvb]
                                simp only [↓reduceIte, OracleCircuit.Gate.eval]
                                obtain ⟨st', hsb', hst0, hst5, hstc, hstn⟩ := hgn
                                refine ⟨st', sb_weaken (sb_ifPop_false h0 (sb_ifPop_true (sbUpd_self _ _ _)
                                  (sb_ifPop_true hs2_0 hsb'))) hbd_step, hst0, hst5, hstc,
                                  fun r hr0 hr5 hrc => ?_⟩
                                rw [hstn r hr0 hr5 hrc]
                                dsimp only [s3, s2, s1]; sb_nonscratch_peel hr0 hr5 hrc
                              · have hvb : (OracleCircuit.Gate.neg i).valid vc vals.length = false :=
                                  decide_eq_false hv
                                rw [ite_eq_right_of_eq_false _ _ (eq_false hv)] at hgn
                                rw [hvb]
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                obtain ⟨st', hsb'⟩ := hgn
                                exact ⟨st', sb_weaken (sb_ifPop_false h0 (sb_ifPop_true (sbUpd_self _ _ _)
                                  (sb_ifPop_true hs2_0 hsb'))) hbd_step⟩

private theorem parseFields_tail_le :
    ∀ (n : Nat) (xs : Word) {is : List Nat} {tail : Word},
      OracleCircuit.parseFields n xs = some (is, tail) → tail.length ≤ xs.length := by
  intro n; induction n with
  | zero =>
      intro xs is tail h
      simp only [OracleCircuit.parseFields, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.2]
  | succ n ih =>
      intro xs is tail h
      dsimp only [OracleCircuit.parseFields] at h
      cases hp : OracleCircuit.parseUnary xs with
      | none => rw [hp] at h; simp at h
      | some p1 =>
          obtain ⟨v, t1⟩ := p1
          rw [hp] at h
          dsimp only [bind, pure, Option.bind] at h
          cases hf : OracleCircuit.parseFields n t1 with
          | none => rw [hf] at h; simp at h
          | some p2 =>
              obtain ⟨vs, t2⟩ := p2
              rw [hf] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              have hx := OracleCircuit.parseUnary_sound xs v t1 hp
              have hxl : xs.length = v + 1 + t1.length := by
                rw [hx, List.length_append, OracleCircuit.unary_length]
              have hih := ih t1 hf
              rw [← h.2]; omega

private theorem parseRaw_of_eq {xs t1 t2 t3 rest : Word} {vc ng outIdx : Nat}
    {gs : List OracleCircuit.Gate}
    (hu1 : OracleCircuit.parseUnary xs = some (vc, t1))
    (hu2 : OracleCircuit.parseUnary t1 = some (ng, t2))
    (hu3 : OracleCircuit.parseUnary t2 = some (outIdx, t3))
    (hpg : OracleCircuit.parseGates ng t3 = some (gs, rest)) :
    OracleCircuit.parseRaw xs =
      if rest = [] then some ⟨vc, gs, outIdx⟩ else none := by
  dsimp only [OracleCircuit.parseRaw]
  rw [hu1]; dsimp only [bind, Option.bind]
  rw [hu2]; dsimp only [bind, Option.bind]
  rw [hu3]; dsimp only [bind, Option.bind]
  rw [hpg]

private theorem parseGate_tail_le {w : Word} {g : OracleCircuit.Gate} {tail : Word}
    (h : OracleCircuit.parseGate w = some (g, tail)) : tail.length ≤ w.length := by
  rcases w with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩
  · simp [OracleCircuit.parseGate] at h
  · cases b1 <;> simp [OracleCircuit.parseGate] at h
  · cases b1 <;> cases b2 <;> simp [OracleCircuit.parseGate] at h
  · cases b1 <;> cases b2 <;> cases b3 <;>
      simp only [OracleCircuit.parseGate, bind, pure, Option.bind] at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp only [List.length_cons]; omega
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2]; simp only [List.length_cons]; omega
    · cases hp : OracleCircuit.parseUnary rest with
      | none => rw [hp] at h; simp at h
      | some p =>
          obtain ⟨i, t1⟩ := p
          rw [hp] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          have hr := OracleCircuit.parseUnary_sound rest i t1 hp
          have hrl : rest.length = i + 1 + t1.length := by
            rw [hr, List.length_append, OracleCircuit.unary_length]
          rw [← h.2]; simp only [List.length_cons]; omega
    · cases hp : OracleCircuit.parseUnary rest with
      | none => rw [hp] at h; simp at h
      | some p =>
          obtain ⟨i, t1⟩ := p
          rw [hp] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          have hr := OracleCircuit.parseUnary_sound rest i t1 hp
          have hrl : rest.length = i + 1 + t1.length := by
            rw [hr, List.length_append, OracleCircuit.unary_length]
          rw [← h.2]; simp only [List.length_cons]; omega
    · cases hp1 : OracleCircuit.parseUnary rest with
      | none => rw [hp1] at h; simp at h
      | some p1 =>
          obtain ⟨i, t1⟩ := p1
          rw [hp1] at h; dsimp only at h
          cases hp2 : OracleCircuit.parseUnary t1 with
          | none => rw [hp2] at h; simp at h
          | some p2 =>
              obtain ⟨j, t2⟩ := p2
              rw [hp2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              have hr := OracleCircuit.parseUnary_sound rest i t1 hp1
              have ht := OracleCircuit.parseUnary_sound t1 j t2 hp2
              have hrl : rest.length = i + 1 + (j + 1 + t2.length) := by
                rw [hr, ht, List.length_append, List.length_append, OracleCircuit.unary_length,
                  OracleCircuit.unary_length]
              rw [← h.2]; simp only [List.length_cons]; omega
    · cases hp1 : OracleCircuit.parseUnary rest with
      | none => rw [hp1] at h; simp at h
      | some p1 =>
          obtain ⟨cnt, t1⟩ := p1
          rw [hp1] at h; dsimp only at h
          cases hf : OracleCircuit.parseFields cnt t1 with
          | none => rw [hf] at h; simp at h
          | some p2 =>
              obtain ⟨is, t2⟩ := p2
              rw [hf] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              have hr := OracleCircuit.parseUnary_sound rest cnt t1 hp1
              have hrl : rest.length = cnt + 1 + t1.length := by
                rw [hr, List.length_append, OracleCircuit.unary_length]
              have htl := parseFields_tail_le cnt t1 hf
              rw [← h.2]; simp only [List.length_cons]; omega
    · simp at h
    · simp at h

private def sbEvalGatesLoop (k : Nat) (reg : Fin 14 → Fin k) : StackBlock k 2 :=
  let step : StackBlock k 2 :=
    sbIfPop (reg 2) (sbRet 0)
      (sbSeq2 (sbStepGate k reg) (sbRet 1) (sbSeq1 (.push (reg 13) true) (sbRet 0)))
      (sbSeq2 (sbStepGate k reg) (sbRet 1) (sbSeq1 (.push (reg 13) true) (sbRet 0)))
  sbSeq1 (.loop step) (sbIfPop (reg 13) (sbRet 0) (sbRet 1) (sbRet 1))

private theorem sb_evalGatesLoop {k : Nat} {reg : Fin 14 → Fin k} (hinj : Function.Injective reg)
    (vc ng : Nat) (xs z : Word) (vals : List Bool) (st : SBState k)
    (h0 : st (reg 0) = xs) (h1 : st (reg 1) = List.replicate vc true)
    (h2 : st (reg 2) = List.replicate ng true) (h4 : st (reg 4) = z)
    (h5 : st (reg 5) = vals) (hclean : RegsClean reg st) :
    ∃ st', SB (sbEvalGatesLoop k reg) st
      (match evalGatesChecked vc z ng xs vals with | some _ => 0 | none => 1) st'
      ((ng + 1) * (20 * (vals.length + ng + 3) * (xs.length + 1) + 9 * vc + 3 * z.length + 5) + 2) ∧
      (∀ vals' rest, evalGatesChecked vc z ng xs vals = some (vals', rest) →
        st' (reg 0) = rest ∧ st' (reg 1) = List.replicate vc true ∧ st' (reg 2) = [] ∧
        st' (reg 3) = st (reg 3) ∧ st' (reg 4) = z ∧ st' (reg 5) = vals' ∧
        RegsClean reg st' ∧
        ∀ r, (∀ j : Fin 14, r ≠ reg j) → st' r = st r) := by
  let step : StackBlock k 2 :=
    sbIfPop (reg 2) (sbRet 0)
      (sbSeq2 (sbStepGate k reg) (sbRet 1) (sbSeq1 (.push (reg 13) true) (sbRet 0)))
      (sbSeq2 (sbStepGate k reg) (sbRet 1) (sbSeq1 (.push (reg 13) true) (sbRet 0)))
  have hloop : ∀ (c : Nat) (w : Word) (vls : List Bool) (s0 : SBState k),
      s0 (reg 0) = w → s0 (reg 1) = List.replicate vc true → s0 (reg 2) = List.replicate c true →
      s0 (reg 4) = z → s0 (reg 5) = vls → RegsClean reg s0 →
      ∃ s1, SB (.loop step) s0 0 s1
        ((c + 1) * (20 * (vls.length + c + 3) * (w.length + 1) + 9 * vc + 3 * z.length + 5)) ∧
        match evalGatesChecked vc z c w vls with
        | some (vf, rt) =>
            s1 (reg 0) = rt ∧ s1 (reg 1) = List.replicate vc true ∧ s1 (reg 2) = [] ∧
            s1 (reg 3) = s0 (reg 3) ∧ s1 (reg 4) = z ∧ s1 (reg 5) = vf ∧
            RegsClean reg s1 ∧ (∀ r, (∀ j : Fin 14, r ≠ reg j) → s1 r = s0 r)
        | none => ∃ tl, s1 (reg 13) = true :: tl := by
    intro c; induction c with
    | zero =>
        intro w vls s0 hw h1' h2' h4' h5' hcl'
        simp only [evalGatesChecked]
        refine ⟨s0, sb_weaken (sb_loop_exit (sb_ifPop_empty h2' (sb_ret (0 : Fin 2) s0))) ?_,
          hw, h1', h2', rfl, h4', h5', hcl', fun _ _ => rfl⟩
        have hpos : 1 ≤ 20 * (vls.length + 0 + 3) * (w.length + 1) := by nlinarith
        omega
    | succ c ih =>
        intro w vls s0 hw h1' h2' h4' h5' hcl'
        let s1 := sbUpd s0 (reg 2) (List.replicate c true)
        have hs1_2p : s0 (reg 2) = true :: List.replicate c true := by rw [h2', List.replicate_succ]
        have hs1_0 : s1 (reg 0) = w := by dsimp only [s1]; sb_reg_peel hinj; exact hw
        have hs1_1 : s1 (reg 1) = List.replicate vc true := by dsimp only [s1]; sb_reg_peel hinj; exact h1'
        have hs1_2 : s1 (reg 2) = List.replicate c true := sbUpd_self _ _ _
        have hs1_3 : s1 (reg 3) = s0 (reg 3) := by
          dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide : (3 : Fin 14) ≠ 2))]
        have hs1_4 : s1 (reg 4) = z := by dsimp only [s1]; sb_reg_peel hinj; exact h4'
        have hs1_5 : s1 (reg 5) = vls := by dsimp only [s1]; sb_reg_peel hinj; exact h5'
        have hs1_c : RegsClean reg s1 := fun j hj => by
          dsimp only [s1]
          rw [sbUpd_ne _ (hinj.ne (by intro h; have hv := congrArg Fin.val h; simp at hv; omega))]
          exact hcl' j hj
        have hsg := sb_stepGate hinj vc w z vls s1 hs1_0 hs1_1 hs1_4 hs1_5 hs1_c
        let A := 20 * (vls.length + (c + 1) + 3) * (w.length + 1) + 9 * vc + 3 * z.length + 5
        have hstep_le : 20 * (vls.length + 3) * (w.length + 1) + 9 * vc + 3 * z.length + 3 ≤ A := by
          have hle1 : vls.length + 3 ≤ vls.length + (c + 1) + 3 := by omega
          have hm : 20 * (vls.length + 3) * (w.length + 1) ≤
              20 * (vls.length + (c + 1) + 3) * (w.length + 1) := by nlinarith
          dsimp only [A]; omega
        cases hpg : OracleCircuit.parseGate w with
        | none =>
            rw [hpg] at hsg; dsimp only at hsg
            obtain ⟨s2, hs2⟩ := hsg
            let s3 := sbUpd s2 (reg 13) (true :: s2 (reg 13))
            have estep : SB step s0 0 s3
                (1 + (20 * (vls.length + 3) * (w.length + 1) + 9 * vc + 3 * z.length + 2)) :=
              sb_weaken (sb_ifPop_true hs1_2p (sb_seq2_1 hs2
                (sb_seq1 (sb_push (reg 13) true s2) (sb_ret (0 : Fin 2) s3)))) (by omega)
            simp only [evalGatesChecked, hpg, bind, Option.bind]
            refine ⟨s3, sb_weaken (sb_loop_exit estep) ?_, s2 (reg 13), sbUpd_self _ _ _⟩
            have hA : A ≤ (c + 1 + 1) * A := Nat.le_mul_of_pos_left A (by omega)
            dsimp only [A] at *; omega
        | some p =>
            obtain ⟨g, tail⟩ := p
            rw [hpg] at hsg; dsimp only at hsg
            by_cases hgv : g.valid vc vls.length = true
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hgv)] at hsg
              obtain ⟨s2, hs2, hs2_0, hs2_5, hs2_c, hs2_n⟩ := hsg
              have hs2_1 : s2 (reg 1) = List.replicate vc true := by
                rw [hs2_n (reg 1) (hinj.ne (by decide)) (hinj.ne (by decide))
                  (fun j hj => hinj.ne (by intro h; have hv := congrArg Fin.val h; simp at hv; omega))]
                exact hs1_1
              have hs2_2 : s2 (reg 2) = List.replicate c true := by
                rw [hs2_n (reg 2) (hinj.ne (by decide)) (hinj.ne (by decide))
                  (fun j hj => hinj.ne (by intro h; have hv := congrArg Fin.val h; simp at hv; omega))]
                exact hs1_2
              have hs2_3 : s2 (reg 3) = s0 (reg 3) := by
                rw [hs2_n (reg 3) (hinj.ne (by decide)) (hinj.ne (by decide))
                  (fun j hj => hinj.ne (by intro h; have hv := congrArg Fin.val h; simp at hv; omega))]
                exact hs1_3
              have hs2_4 : s2 (reg 4) = z := by
                rw [hs2_n (reg 4) (hinj.ne (by decide)) (hinj.ne (by decide))
                  (fun j hj => hinj.ne (by intro h; have hv := congrArg Fin.val h; simp at hv; omega))]
                exact hs1_4
              let vls' := vls ++ [g.eval emptyOracle z vls]
              have hvls' : vls'.length = vls.length + 1 := by simp [vls']
              have htail_le : tail.length ≤ w.length := parseGate_tail_le hpg
              obtain ⟨sf, hsf, hprop⟩ := ih tail vls' s2 hs2_0 hs2_1 hs2_2 hs2_4 hs2_5 hs2_c
              have estep : SB step s0 1 s2
                  (1 + (20 * (vls.length + 3) * (w.length + 1) + 9 * vc + 3 * z.length + 1)) :=
                sb_weaken (sb_ifPop_true hs1_2p (sb_seq2_0 hs2 (sb_ret (1 : Fin 2) s2))) (by omega)
              have hB_le : 20 * (vls'.length + c + 3) * (tail.length + 1) + 9 * vc + 3 * z.length + 5 ≤ A := by
                rw [hvls']
                have hceq : vls.length + 1 + c + 3 = vls.length + (c + 1) + 3 := by omega
                rw [hceq]
                have hm : 20 * (vls.length + (c + 1) + 3) * (tail.length + 1) ≤
                    20 * (vls.length + (c + 1) + 3) * (w.length + 1) := by nlinarith
                dsimp only [A]; omega
              have hrec_le : (c + 1) * (20 * (vls'.length + c + 3) * (tail.length + 1) +
                  9 * vc + 3 * z.length + 5) ≤ (c + 1) * A :=
                Nat.mul_le_mul_left (c + 1) hB_le
              simp only [evalGatesChecked, hpg, bind, Option.bind, hgv, ↓reduceIte]
              refine ⟨sf, sb_weaken (sb_loop_step estep hsf) ?_, ?_⟩
              · change _ ≤ (c + 1 + 1) * A
                have heq : (c + 1 + 1) * A = A + (c + 1) * A := by ring
                rw [heq]; omega
              · cases hegc : evalGatesChecked vc z c tail vls' with
                | none => rw [hegc] at hprop; exact hprop
                | some res =>
                    rw [hegc] at hprop
                    obtain ⟨vf, rt⟩ := res
                    obtain ⟨hf0, hf1, hf2, hf3, hf4, hf5, hfc, hfn⟩ := hprop
                    refine ⟨hf0, hf1, hf2, hf3.trans hs2_3, hf4, hf5, hfc, fun r hr => ?_⟩
                    rw [hfn r hr]
                    rw [hs2_n r (hr 0) (hr 5) (fun j hj => hr j)]
                    dsimp only [s1]; rw [sbUpd_ne _ (hr 2)]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hgv)] at hsg
              obtain ⟨s2, hs2⟩ := hsg
              let s3 := sbUpd s2 (reg 13) (true :: s2 (reg 13))
              have estep : SB step s0 0 s3
                  (1 + (20 * (vls.length + 3) * (w.length + 1) + 9 * vc + 3 * z.length + 2)) :=
                sb_weaken (sb_ifPop_true hs1_2p (sb_seq2_1 hs2
                  (sb_seq1 (sb_push (reg 13) true s2) (sb_ret (0 : Fin 2) s3)))) (by omega)
              simp only [evalGatesChecked, hpg, bind, Option.bind, hgv, Bool.false_eq_true, ↓reduceIte]
              refine ⟨s3, sb_weaken (sb_loop_exit estep) ?_, s2 (reg 13), sbUpd_self _ _ _⟩
              have hA : A ≤ (c + 1 + 1) * A := Nat.le_mul_of_pos_left A (by omega)
              dsimp only [A] at *; omega
  obtain ⟨s1, hs1, hprop⟩ := hloop ng xs vals st h0 h1 h2 h4 h5 hclean
  cases hegc : evalGatesChecked vc z ng xs vals with
  | none =>
      rw [hegc] at hprop
      obtain ⟨tl, h13⟩ := hprop
      let s2 := sbUpd s1 (reg 13) tl
      exact ⟨s2, sb_weaken (sb_seq1 hs1 (sb_ifPop_true h13 (sb_ret (1 : Fin 2) s2))) (by omega),
        fun _ _ h => by simp at h⟩
  | some res =>
      rw [hegc] at hprop
      obtain ⟨vals', rest'⟩ := res
      obtain ⟨hs1_0, hs1_1, hs1_2, hs1_3, hs1_4, hs1_5, hs1_c, hs1_n⟩ := hprop
      have hs1_13 : s1 (reg 13) = [] := hs1_c 13 (by decide)
      refine ⟨s1, sb_weaken (sb_seq1 hs1 (sb_ifPop_empty hs1_13 (sb_ret (0 : Fin 2) s1))) (by omega),
        fun v' r' h => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hs1_0, hs1_1, hs1_2, hs1_3, hs1_4, hs1_5, hs1_c, hs1_n⟩

private def sbEvalPureWord (k : Nat) (reg : Fin 14 → Fin k) : StackBlock k 2 :=
  sbSeq2 (sbParseUnary k (reg 0) (reg 1) (reg 13))
    (sbSeq2 (sbParseUnary k (reg 0) (reg 2) (reg 13))
      (sbSeq2 (sbParseUnary k (reg 0) (reg 3) (reg 13))
        (sbSeq2 (sbEvalGatesLoop k reg)
          (sbIfPop (reg 0)
            (sbSeq2 (sbGetNth k (reg 5) (reg 3) (reg 8) (reg 12) (reg 13))
              (sbRet 0) (sbRet 1))
            (sbRet 1) (sbRet 1))
          (sbRet 1))
        (sbRet 1))
      (sbRet 1))
    (sbRet 1)

private theorem sb_evalPureWord {k : Nat} {reg : Fin 14 → Fin k} (hinj : Function.Injective reg)
    (xs z : Word) (st : SBState k)
    (h0 : st (reg 0) = xs) (h1 : st (reg 1) = []) (h2 : st (reg 2) = []) (h3 : st (reg 3) = [])
    (h4 : st (reg 4) = z) (h5 : st (reg 5) = []) (hclean : RegsClean reg st) :
    match OracleCircuit.parse xs with
    | none =>
        ∃ st', SB (sbEvalPureWord k reg) st 1 st'
          (35 * (xs.length + 2) ^ 3 + 15 * (xs.length + 1) * (z.length + 1))
    | some c =>
        ∃ st', SB (sbEvalPureWord k reg) st 0 st'
          (35 * (xs.length + 2) ^ 3 + 15 * (xs.length + 1) * (z.length + 1)) ∧
          st' (reg 0) = [] ∧ st' (reg 1) = List.replicate c.varCount true ∧
          st' (reg 2) = [] ∧ st' (reg 3) = [] ∧ st' (reg 4) = z ∧
          st' (reg 5) = OracleCircuit.evalGates emptyOracle z c.gates [] ∧
          st' (reg 8) = [ConstructiveKarpLipton.evalPure c z] ∧
          (∀ j : Fin 14, 6 ≤ j.val → j.val ≠ 8 → st' (reg j) = []) ∧
          (∀ r, (∀ j : Fin 14, r ≠ reg j) → st' r = st r) := by
  have h13 : st (reg 13) = [] := hclean 13 (by decide)
  have hcube : (xs.length + 2) ^ 3 = xs.length ^ 3 + 6 * xs.length ^ 2 + 12 * xs.length + 8 := by ring
  cases hu1 : OracleCircuit.parseUnary xs with
  | none =>
      have hparse_none : OracleCircuit.parse xs = none := by
        dsimp only [OracleCircuit.parse, OracleCircuit.parseRaw]; rw [hu1]; rfl
      rw [hparse_none]; dsimp only
      have hpu_sat : SATCertificate.parseUnary (st (reg 0)) = none := by
        rw [h0, ← parseUnary_oracle_eq_sat, hu1]
      obtain ⟨s1, hs1, _⟩ := sb_parseUnary_none_reg hinj 0 1 13 st hpu_sat h13
      refine ⟨s1, sb_weaken (sb_seq2_1 hs1 (sb_ret (1 : Fin 2) s1)) ?_⟩
      rw [h0]; nlinarith
  | some p1 =>
      obtain ⟨vc, t1⟩ := p1
      have hxs_eq : xs = SATCertificate.unary vc ++ t1 := OracleCircuit.parseUnary_sound xs vc t1 hu1
      have hxs_len : xs.length = vc + 1 + t1.length := by
        rw [hxs_eq, List.length_append, SATCertificate.unary_length]
      have e1 := sb_parseUnary_some_reg hinj 0 1 13 st (h0.trans hxs_eq) h13
      let s1 := sbUpd (sbUpd st (reg 0) t1) (reg 1) (List.replicate vc true ++ st (reg 1))
      have hs1_0 : s1 (reg 0) = t1 := by dsimp only [s1]; sb_reg_peel hinj
      have hs1_1 : s1 (reg 1) = List.replicate vc true := by
        dsimp only [s1]; rw [sbUpd_self, h1, List.append_nil]
      have hs1_2 : s1 (reg 2) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact h2
      have hs1_3 : s1 (reg 3) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact h3
      have hs1_4 : s1 (reg 4) = z := by dsimp only [s1]; sb_reg_peel hinj; exact h4
      have hs1_5 : s1 (reg 5) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact h5
      have hs1_13 : s1 (reg 13) = [] := by dsimp only [s1]; sb_reg_peel hinj; exact h13
      cases hu2 : OracleCircuit.parseUnary t1 with
      | none =>
          have hparse_none : OracleCircuit.parse xs = none := by
            dsimp only [OracleCircuit.parse, OracleCircuit.parseRaw]
            rw [hu1]; dsimp only [bind, Option.bind]; rw [hu2]
          rw [hparse_none]; dsimp only
          have hpu_sat : SATCertificate.parseUnary (s1 (reg 0)) = none := by
            rw [hs1_0, ← parseUnary_oracle_eq_sat, hu2]
          obtain ⟨s2, hs2, _⟩ := sb_parseUnary_none_reg hinj 0 2 13 s1 hpu_sat hs1_13
          refine ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 hs2 (sb_ret (1 : Fin 2) s2))) ?_⟩
          rw [hs1_0]; have hle : vc + t1.length ≤ xs.length := by omega
          nlinarith
      | some p2 =>
          obtain ⟨ng, t2⟩ := p2
          have ht1_eq : t1 = SATCertificate.unary ng ++ t2 := OracleCircuit.parseUnary_sound t1 ng t2 hu2
          have ht1_len : t1.length = ng + 1 + t2.length := by
            rw [ht1_eq, List.length_append, SATCertificate.unary_length]
          have e2 := sb_parseUnary_some_reg hinj 0 2 13 s1 (hs1_0.trans ht1_eq) hs1_13
          let s2 := sbUpd (sbUpd s1 (reg 0) t2) (reg 2) (List.replicate ng true ++ s1 (reg 2))
          have hs2_0 : s2 (reg 0) = t2 := by dsimp only [s2]; sb_reg_peel hinj
          have hs2_1 : s2 (reg 1) = List.replicate vc true := by
            dsimp only [s2]; sb_reg_peel hinj; exact hs1_1
          have hs2_2 : s2 (reg 2) = List.replicate ng true := by
            dsimp only [s2]; rw [sbUpd_self, hs1_2, List.append_nil]
          have hs2_3 : s2 (reg 3) = [] := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_3
          have hs2_4 : s2 (reg 4) = z := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_4
          have hs2_5 : s2 (reg 5) = [] := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_5
          have hs2_13 : s2 (reg 13) = [] := by dsimp only [s2]; sb_reg_peel hinj; exact hs1_13
          cases hu3 : OracleCircuit.parseUnary t2 with
          | none =>
              have hparse_none : OracleCircuit.parse xs = none := by
                dsimp only [OracleCircuit.parse, OracleCircuit.parseRaw]
                rw [hu1]; dsimp only [bind, Option.bind]; rw [hu2]
                dsimp only [bind, Option.bind]; rw [hu3]
              rw [hparse_none]; dsimp only
              have hpu_sat : SATCertificate.parseUnary (s2 (reg 0)) = none := by
                rw [hs2_0, ← parseUnary_oracle_eq_sat, hu3]
              obtain ⟨s3, hs3, _⟩ := sb_parseUnary_none_reg hinj 0 3 13 s2 hpu_sat hs2_13
              refine ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 hs3 (sb_ret (1 : Fin 2) s3)))) ?_⟩
              rw [hs2_0]; have hle : vc + ng + t2.length ≤ xs.length := by omega
              nlinarith
          | some p3 =>
              obtain ⟨outIdx, t3⟩ := p3
              have ht2_eq : t2 = SATCertificate.unary outIdx ++ t3 :=
                OracleCircuit.parseUnary_sound t2 outIdx t3 hu3
              have ht2_len : t2.length = outIdx + 1 + t3.length := by
                rw [ht2_eq, List.length_append, SATCertificate.unary_length]
              have e3 := sb_parseUnary_some_reg hinj 0 3 13 s2 (hs2_0.trans ht2_eq) hs2_13
              let s3 := sbUpd (sbUpd s2 (reg 0) t3) (reg 3) (List.replicate outIdx true ++ s2 (reg 3))
              have hs3_0 : s3 (reg 0) = t3 := by dsimp only [s3]; sb_reg_peel hinj
              have hs3_1 : s3 (reg 1) = List.replicate vc true := by
                dsimp only [s3]; sb_reg_peel hinj; exact hs2_1
              have hs3_2 : s3 (reg 2) = List.replicate ng true := by
                dsimp only [s3]; sb_reg_peel hinj; exact hs2_2
              have hs3_3 : s3 (reg 3) = List.replicate outIdx true := by
                dsimp only [s3]; rw [sbUpd_self, hs2_3, List.append_nil]
              have hs3_4 : s3 (reg 4) = z := by dsimp only [s3]; sb_reg_peel hinj; exact hs2_4
              have hs3_5 : s3 (reg 5) = [] := by dsimp only [s3]; sb_reg_peel hinj; exact hs2_5
              have hs3_c : RegsClean reg s3 := fun j hj => by
                have hj0 : j.val ≠ 0 := by omega
                have hj1 : j.val ≠ 1 := by omega
                have hj2 : j.val ≠ 2 := by omega
                have hj3 : j.val ≠ 3 := by omega
                dsimp only [s3, s2, s1]
                rw [sbUpd_ne _ (hinj.ne (Fin.ne_of_val_ne hj3)),
                  sbUpd_ne _ (hinj.ne (Fin.ne_of_val_ne hj0)),
                  sbUpd_ne _ (hinj.ne (Fin.ne_of_val_ne hj2)),
                  sbUpd_ne _ (hinj.ne (Fin.ne_of_val_ne hj0)),
                  sbUpd_ne _ (hinj.ne (Fin.ne_of_val_ne hj1)),
                  sbUpd_ne _ (hinj.ne (Fin.ne_of_val_ne hj0))]
                exact hclean j hj
              obtain ⟨s4, hs4, hs4_prop⟩ := sb_evalGatesLoop hinj vc ng t3 z [] s3
                hs3_0 hs3_1 hs3_2 hs3_4 hs3_5 hs3_c
              have hpart1 : ng + 1 ≤ xs.length + 1 := by omega
              have hpart2 : 20 * (([] : Word).length + ng + 3) * (t3.length + 1) + 9 * vc +
                  3 * z.length + 5 ≤
                  20 * (xs.length + 2) * (xs.length + 1) + 9 * xs.length + 3 * z.length + 5 := by
                have hng : ng + 3 ≤ xs.length + 2 := by omega
                have hm :
                    20 * (ng + 3) * (t3.length + 1) ≤ 20 * (xs.length + 2) * (xs.length + 1) := by
                  have ht3 : t3.length + 1 ≤ xs.length + 1 := by omega
                  exact Nat.mul_le_mul (Nat.mul_le_mul_left 20 hng) ht3
                simp only [List.length_nil, Nat.zero_add]; omega
              have hmul :
                  (ng + 1) * (20 * (([] : Word).length + ng + 3) * (t3.length + 1) +
                    9 * vc + 3 * z.length + 5) ≤
                  (xs.length + 1) * (20 * (xs.length + 2) * (xs.length + 1) +
                    9 * xs.length + 3 * z.length + 5) :=
                Nat.mul_le_mul hpart1 hpart2
              have hpoly_fail : 4 * vc + 5 + (4 * ng + 5) + (4 * outIdx + 5) +
                  ((ng + 1) * (20 * (([] : Word).length + ng + 3) * (t3.length + 1) +
                    9 * vc + 3 * z.length + 5) + 2) + 5 ≤
                  35 * (xs.length + 2) ^ 3 + 15 * (xs.length + 1) * (z.length + 1) := by
                have h3 : (xs.length + 1) * (20 * (xs.length + 2) * (xs.length + 1) +
                    9 * xs.length + 3 * z.length + 5) ≤
                    20 * (xs.length + 2) ^ 3 + 12 * (xs.length + 1) ^ 2 + 3 * (xs.length + 1) * (z.length + 1) := by
                  nlinarith
                have hvno : 4 * vc + 4 * ng + 4 * outIdx ≤ 4 * xs.length := by omega
                nlinarith
              have heq_parse := evalGatesChecked_eq vc z ng t3 []
              cases hpg : OracleCircuit.parseGates ng t3 with
              | none =>
                  have hparse_none : OracleCircuit.parse xs = none := by
                    dsimp only [OracleCircuit.parse, OracleCircuit.parseRaw]
                    rw [hu1]; dsimp only [bind, Option.bind]
                    rw [hu2]; dsimp only [bind, Option.bind]
                    rw [hu3]; dsimp only [bind, Option.bind]
                    rw [hpg]
                  rw [hparse_none]; dsimp only
                  rw [hpg] at heq_parse
                  rw [heq_parse] at hs4
                  refine ⟨s4, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                    (sb_seq2_1 hs4 (sb_ret (1 : Fin 2) s4))))) ?_⟩
                  omega
              | some gr =>
                  obtain ⟨gs, rest⟩ := gr
                  rw [hpg] at heq_parse
                  simp only [List.length_nil, Nat.zero_add] at heq_parse
                  by_cases hall : ∀ (j : Nat) (hj : j < gs.length), gs[j].valid vc j = true
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)] at heq_parse
                    rw [heq_parse] at hs4
                    let vals := OracleCircuit.evalGates emptyOracle z gs []
                    obtain ⟨hs4_0, hs4_1, hs4_2, hs4_3, hs4_4, hs4_5, hs4_c, hs4_n⟩ :=
                      hs4_prop vals rest heq_parse
                    have hs4_3' : s4 (reg 3) = List.replicate outIdx true := hs4_3.trans hs3_3
                    have hvals_len : vals.length = gs.length := by
                      have hgen : ∀ (glist : List OracleCircuit.Gate) (acc : List Bool),
                          (OracleCircuit.evalGates emptyOracle z glist acc).length = acc.length + glist.length := by
                        intro glist; induction glist with
                        | nil => intro acc; simp [OracleCircuit.evalGates]
                        | cons hd tl ihg =>
                            intro acc
                            simp only [OracleCircuit.evalGates, ihg, List.length_append, List.length_cons,
                              List.length_nil]
                            omega
                      simpa [vals] using hgen gs []
                    have hgs_len : gs.length = ng := by
                      have hlen : ∀ n xs' gs' r', OracleCircuit.parseGates n xs' = some (gs', r') →
                          gs'.length = n := by
                        intro n; induction n with
                        | zero =>
                            intro _ _ _ h
                            obtain ⟨rfl, _⟩ := by simpa [OracleCircuit.parseGates] using h
                            rfl
                        | succ n ihn =>
                            intro xs' gs' r' h
                            dsimp only [OracleCircuit.parseGates] at h
                            cases h1 : OracleCircuit.parseGate xs' with
                            | none => rw [h1] at h; simp at h
                            | some p =>
                                obtain ⟨_, tl⟩ := p; rw [h1] at h; dsimp only [bind, pure, Option.bind] at h
                                cases h2 : OracleCircuit.parseGates n tl with
                                | none => rw [h2] at h; simp at h
                                | some p2 =>
                                    obtain ⟨gs0, r0⟩ := p2; rw [h2] at h
                                    simp only [Option.some.injEq, Prod.mk.injEq] at h
                                    rw [← h.1, List.length_cons, ihn tl gs0 r0 h2]
                      exact hlen ng t3 gs rest hpg
                    cases rest with
                    | cons b tl =>
                        have hparse_none : OracleCircuit.parse xs = none := by
                          dsimp only [OracleCircuit.parse]
                          rw [parseRaw_of_eq hu1 hu2 hu3 hpg]; simp
                        rw [hparse_none]; dsimp only
                        let s5 := sbUpd s4 (reg 0) tl
                        have epost : SB (sbIfPop (reg 0)
                            (sbSeq2 (sbGetNth k (reg 5) (reg 3) (reg 8) (reg 12) (reg 13))
                              (sbRet (0 : Fin 2)) (sbRet (1 : Fin 2)))
                            (sbRet (1 : Fin 2)) (sbRet (1 : Fin 2))) s4 1 s5 2 := by
                          cases b
                          · exact sb_ifPop_false hs4_0 (sb_ret (1 : Fin 2) s5)
                          · exact sb_ifPop_true hs4_0 (sb_ret (1 : Fin 2) s5)
                        refine ⟨s5, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                          (sb_seq2_0 hs4 epost)))) ?_⟩
                        omega
                    | nil =>
                        let c : OracleCircuit.Circuit := ⟨vc, gs, outIdx⟩
                        have hraw : OracleCircuit.parseRaw xs = some c := by
                          simpa [c] using parseRaw_of_eq hu1 hu2 hu3 hpg
                        have hwf_iff : c.WellFormed ↔ outIdx < vals.length := by
                          rw [hvals_len]
                          constructor
                          · intro h; exact h.1
                          · intro h; exact ⟨h, fun i => hall i.val i.isLt⟩
                        have egn := sb_getNth_reg hinj 5 3 8 12 13 s4 (hs4_c 12 (by decide)) (hs4_c 13 (by decide))
                        rw [hs4_5, hs4_3', List.length_replicate] at egn
                        have hgn_bd : 5 * outIdx + 3 * vals.length + 15 ≤ 8 * xs.length + 15 := by omega
                        by_cases hout : outIdx < vals.length
                        · have hwf : c.WellFormed := hwf_iff.mpr hout
                          have hparse_some : OracleCircuit.parse xs = some c := by
                            simp [OracleCircuit.parse, hraw, hwf]
                          rw [hparse_some]; dsimp only
                          repeat rw [ite_eq_left_of_eq_true _ _ (eq_true hout)] at egn
                          let bit := vals.getD outIdx false
                          let s5 := sbUpd (sbUpd s4 (reg 3) []) (reg 8) (bit :: s4 (reg 8))
                          have heval : ConstructiveKarpLipton.evalPure c z = bit := by
                            simp only [ConstructiveKarpLipton.evalPure, OracleCircuit.evaluate,
                              OracleCircuit.lookup, bit, List.getD_eq_getElem?_getD, c, vals]
                          refine ⟨s5, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                              (sb_seq2_0 hs4 (sb_ifPop_empty hs4_0 (sb_seq2_0 egn (sb_ret (0 : Fin 2) s5))))))) ?_,
                              ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                          · have hsum_le : 4 * vc + 5 + (4 * ng + 5) + (4 * outIdx + 5) +
                                ((ng + 1) * (20 * (([] : Word).length + ng + 3) *
                                  (t3.length + 1) + 9 * vc + 3 * z.length + 5) + 2) +
                                (1 + (5 * outIdx + 3 * vals.length + 15 + 1)) ≤
                                35 * (xs.length + 2) ^ 3 + 15 * (xs.length + 1) * (z.length + 1) := by
                              have hvno : 4 * vc + 4 * ng + 4 * outIdx + 5 * outIdx + 3 * vals.length ≤
                                  12 * xs.length := by omega
                              have h3 : (xs.length + 1) * (20 * (xs.length + 2) * (xs.length + 1) +
                                  9 * xs.length + 3 * z.length + 5) ≤
                                  20 * (xs.length + 2) ^ 3 + 12 * (xs.length + 1) ^ 2 +
                                    3 * (xs.length + 1) * (z.length + 1) := by
                                nlinarith
                              nlinarith
                            exact Nat.le_trans (by omega) hsum_le
                          · dsimp only [s5]; sb_reg_peel hinj; exact hs4_0
                          · dsimp only [s5]; sb_reg_peel hinj; exact hs4_1
                          · dsimp only [s5]; sb_reg_peel hinj; exact hs4_2
                          · dsimp only [s5]; sb_reg_peel hinj
                          · dsimp only [s5]; sb_reg_peel hinj; exact hs4_4
                          · dsimp only [s5]; sb_reg_peel hinj; exact hs4_5
                          · dsimp only [s5]; rw [sbUpd_self, hs4_c 8 (by decide), heval]
                          · intro j hj6 hj8
                            dsimp only [s5]
                            rw [sbUpd_ne _ (hinj.ne (by
                                  intro h; have hv := congrArg Fin.val h; simp at hv; exact hj8 hv)),
                              sbUpd_ne _ (hinj.ne (by
                                  intro h; have hv := congrArg Fin.val h; simp at hv; omega))]
                            exact hs4_c j hj6
                          · intro r hr
                            dsimp only [s5]
                            rw [sbUpd_ne _ (hr 8), sbUpd_ne _ (hr 3), hs4_n r hr]
                            dsimp only [s3, s2, s1]
                            repeat rw [sbUpd_ne _ (hr _)]
                        · have hnwf : ¬ c.WellFormed := fun h => hout (hwf_iff.mp h)
                          have hparse_none : OracleCircuit.parse xs = none := by
                            simp [OracleCircuit.parse, hraw, hnwf]
                          rw [hparse_none]; dsimp only
                          repeat rw [ite_eq_right_of_eq_false _ _ (eq_false hout)] at egn
                          let s5 := sbUpd s4 (reg 3) []
                          refine ⟨s5, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                              (sb_seq2_0 hs4 (sb_ifPop_empty hs4_0 (sb_seq2_1 egn (sb_ret (1 : Fin 2) s5))))))) ?_⟩
                          have hvno : 4 * vc + 4 * ng + 4 * outIdx + 5 * outIdx + 3 * vals.length ≤
                              12 * xs.length := by omega
                          have h3 : (xs.length + 1) * (20 * (xs.length + 2) * (xs.length + 1) +
                              9 * xs.length + 3 * z.length + 5) ≤
                              20 * (xs.length + 2) ^ 3 + 12 * (xs.length + 1) ^ 2 +
                                3 * (xs.length + 1) * (z.length + 1) := by
                            nlinarith
                          nlinarith
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)] at heq_parse
                    rw [heq_parse] at hs4
                    have hparse_none : OracleCircuit.parse xs = none := by
                      dsimp only [OracleCircuit.parse]
                      rw [parseRaw_of_eq hu1 hu2 hu3 hpg]
                      cases rest with
                      | cons _ _ => rfl
                      | nil =>
                          have hnwf : ¬ (⟨vc, gs, outIdx⟩ : OracleCircuit.Circuit).WellFormed :=
                            fun ⟨_, hg⟩ => hall fun j hj => hg ⟨j, hj⟩
                          simp [hnwf]
                    rw [hparse_none]; dsimp only
                    refine ⟨s4, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                      (sb_seq2_1 hs4 (sb_ret (1 : Fin 2) s4))))) ?_⟩
                    omega

private theorem unpackPairProof_sound {z x u : Word}
    (h : unpackPairProof z = some (x, u)) : z = pairProof x u := by
  simp only [unpackPairProof, bind, Option.bind] at h
  cases hp : SATCertificate.parseUnary z with
  | none => simp [hp] at h
  | some p =>
      obtain ⟨n, rest⟩ := p
      simp only [hp] at h
      split_ifs at h with hle
      cases h
      have hz := SATCertificate.parseUnary_sound hp
      have htake : (rest.take n).length = n := List.length_take_of_le hle
      simp only [pairProof, htake, List.append_assoc, List.take_append_drop]
      exact hz

private def sbEvalPure : StackBlock 14 2 :=
  sbSeq2 (sbUnpackPair 14 0 10 4 13)
    (sbSeq1 (sbRevInto 14 10 6)
      (sbSeq1 (sbRevInto 14 6 0)
        (sbSeq2 (sbEvalPureWord 14 id)
          (sbIfPop 8 (sbRet 0) (sbRet 0) (sbRet 1))
          (sbRet 0))))
    (sbRet 0)

/-- Clocked uniform decidability of `evalPurePacket` in `InBM_P` (`[propext, Quot.sound]`). -/
theorem evalPure_inBM_P : InBM_P evalPurePacket := by
  have hp : ∃ (p : Program) (ct kt : Nat),
      ∀ pkt : Word, bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some (evalPurePacket pkt) := by
    refine sb_poly (by omega : 0 < 14) sbEvalPure evalPurePacket 55 3 fun pkt => ?_
    let st0 : SBState 14 := fun i => if i.val = 0 then pkt else []
    have hst0 : ∀ i : Fin 14, i.val ≠ 0 → st0 i = [] := fun i hi => by
      dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
    have hcube : (pkt.length + 2) ^ 3 =
        pkt.length ^ 3 + 6 * pkt.length ^ 2 + 12 * pkt.length + 8 := by ring
    cases hunp : unpackPairProof pkt with
    | none =>
        simp only [evalPurePacket, hunp, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨st1, hsb1, _⟩ := @sb_unpackPair_none 14 0 10 4 13
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          pkt st0 rfl (hst0 10 (by decide)) (hst0 4 (by decide)) (hst0 13 (by decide)) hunp
        refine ⟨st1, sb_weaken (sb_seq2_1 hsb1 (sb_ret (0 : Fin 2) st1)) ?_⟩
        nlinarith
    | some p =>
        obtain ⟨xs, z⟩ := p
        have hpkt_eq : pkt = pairProof xs z := unpackPairProof_sound hunp
        have hlen : xs.length + z.length ≤ pkt.length := by
          rw [hpkt_eq]; simp only [pairProof, List.length_append, SATCertificate.unary_length]; omega
        have e1 := @sb_unpackPair_some 14 0 10 4 13
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          xs z st0 hpkt_eq (hst0 10 (by decide)) (hst0 4 (by decide)) (hst0 13 (by decide))
        rw [← hpkt_eq] at e1
        let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 10 xs) 4 z
        have hs1_10 : s1 10 = xs := by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_self]
        have hs1_6 : s1 6 = [] := by
          dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide)]
          exact hst0 6 (by decide)
        have e2 := sb_revInto (by decide : (10 : Fin 14) ≠ 6) s1
        rw [hs1_10] at e2
        let s2 := sbUpd (sbUpd s1 10 []) 6 ((s1 10).reverse ++ s1 6)
        have hs2_0 : s2 0 = [] := by
          dsimp only [s2, s1]
          rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
            sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
        have hs2_6_len : (s2 6).length = xs.length := by
          dsimp only [s2]; rw [sbUpd_self, hs1_10, hs1_6, List.append_nil, List.length_reverse]
        have e3 := sb_revInto (by decide : (6 : Fin 14) ≠ 0) s2
        rw [hs2_6_len] at e3
        let s3 := sbUpd (sbUpd s2 6 []) 0 ((s2 6).reverse ++ s2 0)
        have hs3_0 : s3 0 = xs := by
          dsimp only [s3]; rw [sbUpd_self, hs2_0, List.append_nil]
          dsimp only [s2]; rw [sbUpd_self, hs1_10, hs1_6, List.append_nil, List.reverse_reverse]
        have hs3_4 : s3 4 = z := by
          dsimp only [s3, s2, s1]
          rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
            sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_self]
        have hs3_zero : ∀ j : Fin 14, j.val ≠ 0 → j.val ≠ 4 → s3 j = [] := fun j hj0 hj4 => by
          simp only [s3, s2, s1, sbUpd, Fin.ext_iff, st0]
          split_ifs <;> simp_all
        have hepw := sb_evalPureWord (reg := id) Function.injective_id xs z s3
          hs3_0 (hs3_zero 1 (by decide) (by decide)) (hs3_zero 2 (by decide) (by decide))
          (hs3_zero 3 (by decide) (by decide)) hs3_4 (hs3_zero 5 (by decide) (by decide))
          (fun j hj => hs3_zero j (by omega) (by omega))
        have hstep_bd : 6 * pkt.length + 10 + (3 * xs.length + 2 + (3 * xs.length + 2)) +
            (35 * (xs.length + 2) ^ 3 + 15 * (xs.length + 1) * (z.length + 1) + 2) ≤
            55 * (pkt.length + 2) ^ 3 := by
          have h1 : (xs.length + 2) ^ 3 ≤ (pkt.length + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h2 : (xs.length + 1) * (z.length + 1) ≤ (pkt.length + 2) ^ 2 := by nlinarith
          have h3 : (pkt.length + 2) ^ 2 ≤ (pkt.length + 2) ^ 3 := by nlinarith
          nlinarith
        cases hpc : OracleCircuit.parse xs with
        | none =>
            rw [hpc] at hepw; dsimp only at hepw
            simp only [evalPurePacket, hunp, hpc, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨s4, hs4⟩ := hepw
            refine ⟨s4, sb_weaken
              (sb_seq2_0 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq2_1 hs4 (sb_ret (0 : Fin 2) s4))))) ?_⟩
            omega
        | some c =>
            rw [hpc] at hepw; dsimp only at hepw
            simp only [evalPurePacket, hunp, hpc]
            obtain ⟨s4, hs4, _, _, _, _, _, _, hs4_8, _, _⟩ := hepw
            cases hev : ConstructiveKarpLipton.evalPure c z
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hev] at hs4_8
              let s5 := sbUpd s4 8 []
              refine ⟨s5, sb_weaken (sb_seq2_0 e1 (sb_seq1 e2 (sb_seq1 e3
                (sb_seq2_0 hs4 (sb_ifPop_false hs4_8 (sb_ret (0 : Fin 2) s5)))))) ?_⟩
              omega
            · simp only [↓reduceIte]
              rw [hev] at hs4_8
              let s5 := sbUpd s4 8 []
              refine ⟨s5, sb_weaken (sb_seq2_0 e1 (sb_seq1 e2 (sb_seq1 e3
                (sb_seq2_0 hs4 (sb_ifPop_true hs4_8 (sb_ret (1 : Fin 2) s5)))))) ?_⟩
              omega
  exact hp

/-! ### Binary Counter Utilities and `computesTableBool` Decider -/

private theorem evalGates_length (A : Word → Bool) (z : Word)
    (gs : List OracleCircuit.Gate) (acc : List Bool) :
    (OracleCircuit.evalGates A z gs acc).length = acc.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp [OracleCircuit.evalGates]
  | cons g tl ih =>
      simp only [OracleCircuit.evalGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

private theorem parseGates_length {n : Nat} {xs : Word}
    {gs : List OracleCircuit.Gate} {rest : Word}
    (h : OracleCircuit.parseGates n xs = some (gs, rest)) : gs.length = n := by
  induction n generalizing xs gs rest with
  | zero =>
      obtain ⟨rfl, _⟩ := by simpa [OracleCircuit.parseGates] using h
      rfl
  | succ n ih =>
      dsimp only [OracleCircuit.parseGates] at h
      cases h1 : OracleCircuit.parseGate xs with
      | none => rw [h1] at h; simp at h
      | some p1 =>
          obtain ⟨g, tl⟩ := p1
          rw [h1] at h
          dsimp only [bind, pure, Option.bind] at h
          cases h2 : OracleCircuit.parseGates n tl with
          | none => rw [h2] at h; simp at h
          | some p2 =>
              obtain ⟨gs0, r0⟩ := p2
              rw [h2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rw [← h.1, List.length_cons, ih h2]

private theorem parse_lengths_le {xs : Word} {c : OracleCircuit.Circuit}
    (h : OracleCircuit.parse xs = some c) :
    c.varCount ≤ xs.length ∧ c.gates.length ≤ xs.length := by
  dsimp only [OracleCircuit.parse, OracleCircuit.parseRaw] at h
  cases hu1 : OracleCircuit.parseUnary xs with
  | none => rw [hu1] at h; simp at h
  | some p1 =>
      obtain ⟨vc, t1⟩ := p1
      rw [hu1] at h; dsimp only [bind, Option.bind] at h
      have hx1 := OracleCircuit.parseUnary_sound xs vc t1 hu1
      have hl1 : xs.length = vc + 1 + t1.length := by
        rw [hx1, List.length_append, OracleCircuit.unary_length]
      cases hu2 : OracleCircuit.parseUnary t1 with
      | none => rw [hu2] at h; simp at h
      | some p2 =>
          obtain ⟨ng, t2⟩ := p2
          rw [hu2] at h; dsimp only [bind, Option.bind] at h
          have hx2 := OracleCircuit.parseUnary_sound t1 ng t2 hu2
          have hl2 : t1.length = ng + 1 + t2.length := by
            rw [hx2, List.length_append, OracleCircuit.unary_length]
          cases hu3 : OracleCircuit.parseUnary t2 with
          | none => rw [hu3] at h; simp at h
          | some p3 =>
              obtain ⟨outIdx, t3⟩ := p3
              rw [hu3] at h; dsimp only [bind, Option.bind] at h
              cases hpg : OracleCircuit.parseGates ng t3 with
              | none => rw [hpg] at h; simp at h
              | some p4 =>
                  obtain ⟨gs, rest⟩ := p4
                  rw [hpg] at h; dsimp only [bind, pure, Option.bind] at h
                  have hgs := parseGates_length hpg
                  by_cases hrest : rest = []
                  · rw [ite_eq_left_of_eq_true _ _ (eq_true hrest)] at h
                    dsimp only at h
                    by_cases hwf :
                        ({ varCount := vc, gates := gs, output := outIdx } : OracleCircuit.Circuit).WellFormed
                    · rw [ite_eq_left_of_eq_true _ _ (eq_true hwf), Option.some.injEq] at h
                      cases h; simp only; omega
                    · rw [ite_eq_right_of_eq_false _ _ (eq_false hwf)] at h
                      cases h
                  · rw [ite_eq_right_of_eq_false _ _ (eq_false hrest)] at h
                    cases h

/-- Length-`m` binary representation of `i` in least-significant-bit-first order
(for stack increment `sbIncBin`). -/
private def natToWordLSB : Nat → Nat → Word
  | 0, _ => []
  | m + 1, i => decide (i % 2 = 1) :: natToWordLSB m (i / 2)

private theorem natToWordLSB_zero (m : Nat) :
    natToWordLSB m 0 = List.replicate m false := by
  induction m with
  | zero => rfl
  | succ m ih => simp [natToWordLSB, ih, List.replicate_succ]

private theorem natToWordLSB_reverse_cons (m i : Nat) (hi : i < 2 ^ (m + 1)) :
    (natToWordLSB (m + 1) i).reverse =
      decide (2 ^ m ≤ i) :: (natToWordLSB m (i % 2 ^ m)).reverse := by
  induction m generalizing i with
  | zero =>
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> rfl
  | succ m ih =>
      have hi2 : i / 2 < 2 ^ (m + 1) := by
        rw [Nat.pow_succ'] at hi; omega
      have hsub := ih (i / 2) hi2
      have hrev : (natToWordLSB (m + 2) i).reverse =
          (natToWordLSB (m + 1) (i / 2)).reverse ++ [decide (i % 2 = 1)] := by
        simp [natToWordLSB]
      rw [hrev, hsub, List.cons_append]
      have hhead : decide (2 ^ m ≤ i / 2) = decide (2 ^ (m + 1) ≤ i) := by
        rw [Nat.pow_succ]; exact decide_eq_decide.mpr (by omega)
      have hdiv : (i % 2 ^ (m + 1)) / 2 = (i / 2) % 2 ^ m := by
        rw [Nat.pow_succ, Nat.mod_mul_left_div_self]
      have hmod : (i % 2 ^ (m + 1)) % 2 = i % 2 := by
        have hd : 2 ∣ 2 ^ (m + 1) := dvd_pow_self 2 (Nat.succ_ne_zero m)
        exact Nat.mod_mod_of_dvd i hd
      have hrhs : (natToWordLSB (m + 1) (i % 2 ^ (m + 1))).reverse =
          (natToWordLSB m ((i / 2) % 2 ^ m)).reverse ++ [decide (i % 2 = 1)] := by
        simp only [natToWordLSB, List.reverse_cons, hdiv, hmod]
      rw [hhead, hrhs]

private theorem wordsOfLen_getElem_eq_natToWordLSB_reverse (m : Nat)
    (i : Nat) (hi : i < (wordsOfLen m).length) :
    getElem (wordsOfLen m) i hi = (natToWordLSB m i).reverse := by
  induction m generalizing i with
  | zero =>
      simp only [ConstructiveKarpLipton.wordsOfLen_length, Nat.pow_zero] at hi
      have : i = 0 := by omega
      subst this; rfl
  | succ m ih =>
      have hi_pow : i < 2 ^ (m + 1) := by
        simpa [ConstructiveKarpLipton.wordsOfLen_length] using hi
      rw [natToWordLSB_reverse_cons m i hi_pow]
      by_cases hlt : i < 2 ^ m
      · have hlenL : i < ((wordsOfLen m).map (false :: ·)).length := by
          simp [ConstructiveKarpLipton.wordsOfLen_length, hlt]
        have hnot : ¬ (2 ^ m ≤ i) := by omega
        simp only [wordsOfLen, List.getElem_append_left hlenL, List.getElem_map,
          decide_eq_false hnot]
        congr 1
        rw [ih i (by simp [ConstructiveKarpLipton.wordsOfLen_length, hlt]),
          Nat.mod_eq_of_lt hlt]
      · have hlenL : ((wordsOfLen m).map (false :: ·)).length ≤ i := by
          simp [ConstructiveKarpLipton.wordsOfLen_length]; omega
        have hge : 2 ^ m ≤ i := by omega
        have hsub : i - 2 ^ m < 2 ^ m := by rw [Nat.pow_succ] at hi_pow; omega
        have hmod : i % 2 ^ m = i - 2 ^ m := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hsub]
        simp only [wordsOfLen, List.getElem_append_right hlenL, List.length_map,
          ConstructiveKarpLipton.wordsOfLen_length, List.getElem_map, decide_eq_true hge, hmod]
        congr 1
        exact ih (i - 2 ^ m) (by simp [ConstructiveKarpLipton.wordsOfLen_length, hsub])

private def incWordLSB : Word → Word
  | [] => []
  | false :: bs => true :: bs
  | true :: bs => false :: incWordLSB bs

private theorem natToWordLSB_succ (m i : Nat) :
    natToWordLSB m (i + 1) = incWordLSB (natToWordLSB m i) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
      dsimp only [natToWordLSB]
      by_cases hp : i % 2 = 1
      · have h1 : (i + 1) % 2 = 0 := by omega
        have h2 : (i + 1) / 2 = i / 2 + 1 := by omega
        simp [hp, h1, h2, incWordLSB, ih]
      · have h0 : i % 2 = 0 := by omega
        have h1 : (i + 1) % 2 = 1 := by omega
        have h2 : (i + 1) / 2 = i / 2 := by omega
        simp [h0, h1, h2, incWordLSB]

private def incTailLSB : Word → Word
  | [] => []
  | false :: tl => true :: tl
  | true :: tl => incTailLSB tl

private def leadingTrueCount : Word → Nat
  | true :: tl => leadingTrueCount tl + 1
  | _ => 0

private theorem replicate_append_incTailLSB (w : Word) :
    List.replicate (leadingTrueCount w) false ++ incTailLSB w = incWordLSB w := by
  induction w with
  | nil => rfl
  | cons b tl ih =>
      cases b with
      | false => rfl
      | true => simp [leadingTrueCount, incTailLSB, incWordLSB, List.replicate_succ, ih]

/-- Stack-block binary increment on LSB-first words: transforms `rN` into `incWordLSB (st rN)`
using empty scratch register `rScr` in `≤ 7 * |st rN| + 7` transitions. -/
private def sbIncBin (k : Nat) (rN rScr : Fin k) : StackBlock k 1 :=
  sbSeq1
    (StackBlock.loop (sbIfPop rN (sbRet 0)
      (sbSeq1 (StackBlock.push rN true) (sbRet 0))
      (sbSeq1 (StackBlock.push rScr false) (sbRet 1))))
    (sbRevInto k rScr rN)

private theorem sb_incBin {k : Nat} {rN rScr : Fin k} (hne : rN ≠ rScr)
    (st : SBState k) (hscr : st rScr = []) :
    SB (sbIncBin k rN rScr) st 0 (sbUpd st rN (incWordLSB (st rN)))
      (7 * (st rN).length + 7) := by
  have hloop : ∀ (w : Word) (c : Nat) (s0 : SBState k),
      s0 rN = w → s0 rScr = List.replicate c false →
      SB (StackBlock.loop (sbIfPop rN (sbRet 0)
          (sbSeq1 (StackBlock.push rN true) (sbRet 0))
          (sbSeq1 (StackBlock.push rScr false) (sbRet 1))))
        s0 0 (sbUpd (sbUpd s0 rN (incTailLSB w)) rScr
          (List.replicate (c + leadingTrueCount w) false)) (4 * w.length + 4) := by
    intro w
    induction w with
    | nil =>
        intro c s0 hn hs
        have heq : sbUpd (sbUpd s0 rN (incTailLSB [])) rScr
            (List.replicate (c + leadingTrueCount []) false) = s0 := by
          funext i
          by_cases hi1 : i = rScr <;> by_cases hi2 : i = rN <;>
            simp [sbUpd, hi1, hi2, hn, hs, incTailLSB, leadingTrueCount, hne]
        rw [heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hn (sb_ret (0 : Fin 2) s0))) (by omega)
    | cons b tl ih =>
        intro c s0 hn hs
        cases b with
        | false =>
            let s1 := sbUpd s0 rN tl
            let s2 := sbUpd s1 rN (true :: s1 rN)
            have hstep := sb_ifPop_false (B0 := sbRet 0)
              (Bt := sbSeq1 (StackBlock.push rScr false) (sbRet 1)) hn
              (sb_seq1 (sb_push rN true s1) (sb_ret (0 : Fin 2) s2))
            have heq : sbUpd (sbUpd s0 rN (incTailLSB (false :: tl))) rScr
                (List.replicate (c + leadingTrueCount (false :: tl)) false) = s2 := by
              funext i
              by_cases hi1 : i = rScr
              · subst i
                simp only [s2, s1, sbUpd, hne.symm, ↓reduceIte, hs, leadingTrueCount, Nat.add_zero]
              · by_cases hi2 : i = rN
                · subst i; simp only [s2, s1, sbUpd, hne, ↓reduceIte, incTailLSB]
                · simp only [s2, s1, sbUpd, hi1, hi2, ↓reduceIte]
            rw [heq]
            exact sb_weaken (sb_loop_exit hstep) (by simp only [List.length_cons]; omega)
        | true =>
            let s1 := sbUpd s0 rN tl
            let s2 := sbUpd s1 rScr (false :: s1 rScr)
            have hstep := sb_ifPop_true (B0 := sbRet 0)
              (Bf := sbSeq1 (StackBlock.push rN true) (sbRet 0)) hn
              (sb_seq1 (sb_push rScr false s1) (sb_ret (1 : Fin 2) s2))
            have hs2_n : s2 rN = tl := by
              dsimp only [s2, s1]; rw [sbUpd_ne _ hne, sbUpd_self]
            have hs2_s : s2 rScr = List.replicate (c + 1) false := by
              dsimp only [s2, s1]; rw [sbUpd_self, sbUpd_ne _ hne.symm, hs, List.replicate_succ]
            have hih := ih (c + 1) s2 hs2_n hs2_s
            have heq : sbUpd (sbUpd s2 rN (incTailLSB tl)) rScr
                  (List.replicate (c + 1 + leadingTrueCount tl) false) =
                sbUpd (sbUpd s0 rN (incTailLSB (true :: tl))) rScr
                  (List.replicate (c + leadingTrueCount (true :: tl)) false) := by
              funext i
              by_cases hi1 : i = rScr
              · subst i; simp only [sbUpd, ↓reduceIte, leadingTrueCount, Nat.add_assoc, Nat.add_comm 1]
              · by_cases hi2 : i = rN
                · subst i; simp only [sbUpd, hne, ↓reduceIte, incTailLSB]
                · simp only [s2, s1, sbUpd, hi1, hi2, ↓reduceIte]
            rw [heq] at hih
            exact sb_weaken (sb_loop_step hstep hih) (by simp only [List.length_cons]; omega)
  have e1 := hloop (st rN) 0 st rfl (by simp [hscr])
  let s1 := sbUpd (sbUpd st rN (incTailLSB (st rN))) rScr
    (List.replicate (0 + leadingTrueCount (st rN)) false)
  have e2 := sb_revInto hne.symm s1
  have hcomb := sb_seq1 e1 e2
  have hs1_scr : s1 rScr = List.replicate (leadingTrueCount (st rN)) false := by
    simp [s1]
  have hs1_len : (s1 rScr).length ≤ (st rN).length := by
    have hl : ∀ w : Word, leadingTrueCount w ≤ w.length := by
      intro w; induction w with
      | nil => simp [leadingTrueCount]
      | cons b tl iht =>
          cases b with
          | false => simp [leadingTrueCount]
          | true => simp [leadingTrueCount]; omega
    rw [hs1_scr, List.length_replicate]; exact hl (st rN)
  have heq : sbUpd (sbUpd s1 rScr []) rN ((s1 rScr).reverse ++ s1 rN) =
      sbUpd st rN (incWordLSB (st rN)) := by
    funext i
    by_cases hi1 : i = rN
    · subst i; simp only [s1, sbUpd, hne, ↓reduceIte, List.reverse_replicate,
        Nat.zero_add, replicate_append_incTailLSB]
    · by_cases hi2 : i = rScr
      · subst i; simp only [s1, sbUpd, hne.symm, ↓reduceIte, hscr]
      · simp only [s1, sbUpd, hi1, hi2, ↓reduceIte]
  rw [heq] at hcomb
  exact sb_weaken hcomb (by omega)

/-- Pushes `|st src|` copies of `false` onto `st dst`, preserving `src` (`scr = []`). -/
private def sbPushLenFalses (k : Nat) (src dst scr : Fin k) : StackBlock k 1 :=
  sbSeq1
    (StackBlock.loop (sbIfPop src (sbRet 0)
      (sbSeq1 (StackBlock.push dst false) (sbSeq1 (StackBlock.push scr false) (sbRet 1)))
      (sbSeq1 (StackBlock.push dst false) (sbSeq1 (StackBlock.push scr true) (sbRet 1)))))
    (sbRevInto k scr src)

private theorem sb_pushLenFalses {k : Nat} {src dst scr : Fin k}
    (h12 : src ≠ dst) (h13 : src ≠ scr) (h23 : dst ≠ scr)
    (st : SBState k) (hscr : st scr = []) :
    SB (sbPushLenFalses k src dst scr) st 0
      (sbUpd st dst (List.replicate (st src).length false ++ st dst))
      (7 * (st src).length + 7) := by
  have hloop : ∀ (u : Word) (s0 : SBState k), s0 src = u →
      SB (StackBlock.loop (sbIfPop src (sbRet 0)
          (sbSeq1 (StackBlock.push dst false) (sbSeq1 (StackBlock.push scr false) (sbRet 1)))
          (sbSeq1 (StackBlock.push dst false) (sbSeq1 (StackBlock.push scr true) (sbRet 1)))))
        s0 0 (sbUpd (sbUpd (sbUpd s0 src []) dst (List.replicate u.length false ++ s0 dst))
          scr (u.reverse ++ s0 scr)) (4 * u.length + 2) := by
    intro u
    induction u with
    | nil =>
        intro s0 hu
        have heq : sbUpd (sbUpd (sbUpd s0 src []) dst
            (List.replicate ([] : Word).length false ++ s0 dst)) scr
            (([] : Word).reverse ++ s0 scr) = s0 := by
          funext i
          by_cases h1 : i = scr <;> by_cases h2 : i = dst <;> by_cases h3 : i = src <;>
            simp [sbUpd, h1, h2, h3, hu, h12, h13, h23]
        rw [heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hu (sb_ret (0 : Fin 2) s0))) (by omega)
    | cons b tl ih =>
        intro s0 hu
        let s1 := sbUpd s0 src tl
        let s2 := sbUpd s1 dst (false :: s1 dst)
        let s3 := sbUpd s2 scr (b :: s2 scr)
        have hstep := sb_seq1 (sb_push dst false s1) (sb_seq1 (sb_push scr b s2) (sb_ret (1 : Fin 2) s3))
        have hs3_src : s3 src = tl := by
          dsimp only [s3, s2, s1]
          rw [sbUpd_ne _ h13, sbUpd_ne _ h12, sbUpd_self]
        have hih := ih s3 hs3_src
        have heq : sbUpd (sbUpd (sbUpd s3 src []) dst (List.replicate tl.length false ++ s3 dst))
              scr (tl.reverse ++ s3 scr) =
            sbUpd (sbUpd (sbUpd s0 src []) dst (List.replicate (b :: tl).length false ++ s0 dst))
              scr ((b :: tl).reverse ++ s0 scr) := by
          funext i
          by_cases h1 : i = scr <;> by_cases h2 : i = dst <;> by_cases h3 : i = src <;>
            simp [s3, s2, s1, sbUpd, h1, h2, h3, h12, h13, h23, h12.symm, h13.symm, h23.symm,
              List.replicate_succ', List.append_assoc]
        rw [heq] at hih
        cases b
        · exact sb_weaken (sb_loop_step (sb_ifPop_false hu hstep) hih)
            (by simp only [List.length_cons]; omega)
        · exact sb_weaken (sb_loop_step (sb_ifPop_true hu hstep) hih)
            (by simp only [List.length_cons]; omega)
  have e1 := hloop (st src) st rfl
  let s1 := sbUpd (sbUpd (sbUpd st src []) dst (List.replicate (st src).length false ++ st dst))
    scr ((st src).reverse ++ st scr)
  have e2 := sb_revInto h13.symm s1
  have hs1_scr : (s1 scr).length = (st src).length := by simp [s1, hscr]
  have hcomb := sb_seq1 e1 e2
  have heq : sbUpd (sbUpd s1 scr []) src ((s1 scr).reverse ++ s1 src) =
      sbUpd st dst (List.replicate (st src).length false ++ st dst) := by
    funext i
    by_cases h1 : i = src <;> by_cases h2 : i = dst <;> by_cases h3 : i = scr <;>
      simp [s1, sbUpd, h1, h2, h3, hscr, h12, h13, h23, h12.symm, h13.symm, h23.symm]
  rw [heq, hs1_scr] at hcomb
  exact sb_weaken hcomb (by omega)

/-- Canonical packet encoding `(m, xs, T)` for `KannanTheorem.computesTableBool`:
returns `computesTableBool m xs T` on `bmTuple3 (SATCertificate.unary m) xs T`,
and `false` on malformed packets. -/
def computesTableBoolPacket (pkt : Word) : Bool :=
  match unpackPairProof pkt with
  | none => false
  | some (mu, xt) =>
      match SATCertificate.parseUnary mu with
      | some (m, []) =>
          match unpackPairProof xt with
          | none => false
          | some (xs, T) => KannanTheorem.computesTableBool m xs T
      | _ => false

/-- On well-formed `bmTuple3 (SATCertificate.unary m) xs T` packets,
`computesTableBoolPacket` agrees with `KannanTheorem.computesTableBool m xs T`. -/
@[simp] theorem computesTableBoolPacket_bmTuple3 (m : Nat) (xs T : Word) :
    computesTableBoolPacket (bmTuple3 (SATCertificate.unary m) xs T) =
      KannanTheorem.computesTableBool m xs T := by
  simp only [computesTableBoolPacket, bmTuple3, unpackPairProof_pairProof]
  have hp : SATCertificate.parseUnary (SATCertificate.unary m ++ []) = some (m, []) :=
    SATCertificate.parseUnary_append m []
  rw [List.append_nil] at hp
  simp [hp]

private def remMatches (m : Nat) (C : OracleCircuit.Circuit) : Nat → Word → Bool
  | _, [] => true
  | i, b :: rem => (ConstructiveKarpLipton.evalPure C (natToWordLSB m i).reverse == b) &&
      remMatches m C (i + 1) rem

private theorem remMatches_iff (m : Nat) (C : OracleCircuit.Circuit) :
    ∀ (i : Nat) (rem : Word),
      remMatches m C i rem = true ↔
        ∀ (j : Nat) (hj : j < rem.length),
          ConstructiveKarpLipton.evalPure C (natToWordLSB m (i + j)).reverse = rem[j]'hj
  | _, [] => by simp [remMatches]
  | i, b :: rem => by
      have ih := remMatches_iff m C (i + 1) rem
      simp only [remMatches, Bool.and_eq_true, beq_iff_eq, ih]
      constructor
      · rintro ⟨h0, hrest⟩ j hj
        cases j with
        | zero => simpa using h0
        | succ j =>
            have hjt : j < rem.length := Nat.lt_of_succ_lt_succ hj
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hrest j hjt
      · intro hall
        refine ⟨by simpa using hall 0 (Nat.zero_lt_succ _), fun j hj => ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hall (j + 1) (Nat.succ_lt_succ hj)

private theorem remMatches_zero_iff_circuitTable {m : Nat} {C : OracleCircuit.Circuit}
    {T : Word} (hT : T.length = 2 ^ m) :
    remMatches m C 0 T = true ↔ ConstructiveKarpLipton.circuitTable m C = T := by
  rw [remMatches_iff]
  constructor
  · intro h
    refine List.ext_getElem (by simp [hT]) fun i hi1 hi2 => ?_
    have hi_w : i < (ConstructiveKarpLipton.wordsOfLen m).length := by
      simpa only [ConstructiveKarpLipton.circuitTable, List.length_map] using hi1
    have heq : getElem (ConstructiveKarpLipton.circuitTable m C) i hi1 =
        ConstructiveKarpLipton.evalPure C (getElem (ConstructiveKarpLipton.wordsOfLen m) i hi_w) :=
      List.getElem_map ..
    rw [heq, wordsOfLen_getElem_eq_natToWordLSB_reverse m i hi_w]
    simpa only [Nat.zero_add] using h i hi2
  · intro h i hi
    have hi_w : i < (ConstructiveKarpLipton.wordsOfLen m).length := by
      rw [ConstructiveKarpLipton.wordsOfLen_length, ← hT]; exact hi
    have he := congrArg (fun xs => xs[i]?) h
    have hi_c : i < (ConstructiveKarpLipton.circuitTable m C).length := by
      rw [ConstructiveKarpLipton.circuitTable_length, ← hT]; exact hi
    rw [List.getElem?_eq_getElem hi_c, List.getElem?_eq_getElem hi, Option.some.injEq] at he
    have heq : getElem (ConstructiveKarpLipton.circuitTable m C) i hi_c =
        ConstructiveKarpLipton.evalPure C (getElem (ConstructiveKarpLipton.wordsOfLen m) i hi_w) :=
      List.getElem_map ..
    rw [heq, wordsOfLen_getElem_eq_natToWordLSB_reverse m i hi_w] at he
    simpa only [Nat.zero_add] using he

private def sbComputesTableStep (k : Nat) (reg : Fin 20 → Fin k) : StackBlock k 2 :=
  let reg14 : Fin 14 → Fin k := fun j => reg (Fin.castLE (by decide) j)
  sbSeq1 (sbCopyWord k (reg 18) (reg 0) (reg 13))
    (sbSeq1 (sbCopyWord k (reg 16) (reg 17) (reg 13))
      (sbSeq1 (sbRevInto k (reg 17) (reg 4))
        (sbSeq2 (sbEvalPureWord k reg14)
          (sbSeq1 (sbClear k (reg 4))
            (sbSeq1 (sbClear k (reg 5))
              (sbSeq1 (sbCopyWord k (reg 19) (reg 17) (reg 13))
                (sbSeq2 (sbEqLen k (reg 1) (reg 17) (reg 12))
                  (sbIfPop (reg 8) (sbRet 0)
                    (sbIfPop (reg 15) (sbRet 0)
                      (sbSeq1 (sbIncBin k (reg 16) (reg 13)) (sbRet 1))
                      (sbSeq1 (StackBlock.push (reg 12) true) (sbRet 0)))
                    (sbIfPop (reg 15) (sbRet 0)
                      (sbSeq1 (StackBlock.push (reg 12) true) (sbRet 0))
                      (sbSeq1 (sbIncBin k (reg 16) (reg 13)) (sbRet 1))))
                  (sbSeq1 (StackBlock.push (reg 12) true) (sbRet 0))))))
          (sbSeq1 (StackBlock.push (reg 12) true) (sbRet 0)))))

private theorem sb_computesTableStep {k : Nat} {reg : Fin 20 → Fin k}
    (hinj : Function.Injective reg)
    (xs mOnes rem' : Word) (i : Nat) (b : Bool) (st : SBState k)
    (h013 : ∀ j : Fin 14, st (reg (Fin.castLE (by decide) j)) = [])
    (h14 : st (reg 14) = rem')
    (h15 : st (reg 15) = [b])
    (h16 : st (reg 16) = natToWordLSB mOnes.length i)
    (h17 : st (reg 17) = [])
    (h18 : st (reg 18) = xs)
    (h19 : st (reg 19) = mOnes) :
    let bd := 65 * (xs.length + mOnes.length + 2) ^ 3
    match OracleCircuit.parse xs with
    | some c =>
        if c.varCount = mOnes.length ∧
            ConstructiveKarpLipton.evalPure c (natToWordLSB mOnes.length i).reverse = b then
          ∃ st', SB (sbComputesTableStep k reg) st 1 st' bd ∧
            (∀ j : Fin 14, st' (reg (Fin.castLE (by decide) j)) = []) ∧
            st' (reg 14) = rem' ∧ st' (reg 15) = [] ∧
            st' (reg 16) = natToWordLSB mOnes.length (i + 1) ∧
            st' (reg 17) = [] ∧ st' (reg 18) = xs ∧ st' (reg 19) = mOnes
        else
          ∃ st', SB (sbComputesTableStep k reg) st 0 st' bd ∧ ∃ tl, st' (reg 12) = true :: tl
    | none =>
        ∃ st', SB (sbComputesTableStep k reg) st 0 st' bd ∧ ∃ tl, st' (reg 12) = true :: tl := by
  intro bd
  let reg14 : Fin 14 → Fin k := fun j => reg (Fin.castLE (by decide) j)
  have hinj14 : Function.Injective reg14 :=
    hinj.comp fun a b h => Fin.ext (by simpa using Fin.val_eq_of_eq h)
  let M := xs.length + mOnes.length + 2
  have hM2 : 4 ≤ M ^ 2 := by
    change 2 ^ 2 ≤ M ^ 2
    exact Nat.pow_le_pow_left (by dsimp only [M]; omega) 2
  have hM3 : 8 ≤ M ^ 3 := by
    change 2 ^ 3 ≤ M ^ 3
    exact Nat.pow_le_pow_left (by dsimp only [M]; omega) 3
  have hcube_M : (xs.length + 2) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by dsimp only [M]; omega) 3
  have hm_len : (natToWordLSB mOnes.length i).length = mOnes.length := by
    have hg : ∀ m j, (natToWordLSB m j).length = m := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m ihm => intro j; simp [natToWordLSB, ihm]
    exact hg mOnes.length i
  have hprod_M : (xs.length + 1) * ((natToWordLSB mOnes.length i).reverse.length + 1) ≤ M ^ 3 := by
    rw [List.length_reverse, hm_len]
    have hsq : (xs.length + 1) * (mOnes.length + 1) ≤ M ^ 2 := by dsimp only [M]; nlinarith
    have hm23 : M ^ 2 ≤ M ^ 3 := by dsimp only [M]; nlinarith
    omega
  have e1 := sb_copyWord (hinj.ne (by decide : (18 : Fin 20) ≠ 0))
    (hinj.ne (by decide : (18 : Fin 20) ≠ 13)) (hinj.ne (by decide : (0 : Fin 20) ≠ 13))
    st (h013 13)
  let s1 := sbUpd st (reg 0) (st (reg 18) ++ st (reg 0))
  have hs1_13 : s1 (reg 13) = [] := by
    dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide : (13 : Fin 20) ≠ 0))]; exact h013 13
  have hs1_16 : s1 (reg 16) = natToWordLSB mOnes.length i := by
    dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide : (16 : Fin 20) ≠ 0))]; exact h16
  have hs1_17 : s1 (reg 17) = [] := by
    dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide : (17 : Fin 20) ≠ 0))]; exact h17
  have e2 := sb_copyWord (hinj.ne (by decide : (16 : Fin 20) ≠ 17))
    (hinj.ne (by decide : (16 : Fin 20) ≠ 13)) (hinj.ne (by decide : (17 : Fin 20) ≠ 13))
    s1 hs1_13
  let s2 := sbUpd s1 (reg 17) (s1 (reg 16) ++ s1 (reg 17))
  have hs2_4 : s2 (reg 4) = [] := by
    dsimp only [s2, s1]
    rw [sbUpd_ne _ (hinj.ne (by decide : (4 : Fin 20) ≠ 17)),
      sbUpd_ne _ (hinj.ne (by decide : (4 : Fin 20) ≠ 0))]
    exact h013 4
  have e3 := sb_revInto (hinj.ne (by decide : (17 : Fin 20) ≠ 4)) s2
  let s3 := sbUpd (sbUpd s2 (reg 17) []) (reg 4) ((s2 (reg 17)).reverse ++ s2 (reg 4))
  have hz_eq : s3 (reg 4) = (natToWordLSB mOnes.length i).reverse := by
    dsimp only [s3]
    rw [sbUpd_self, hs2_4, List.append_nil]
    dsimp only [s2]
    rw [sbUpd_self, hs1_16, hs1_17, List.append_nil]
  have hs3_zero : ∀ j : Fin 14, j.val ≠ 0 → j.val ≠ 4 → s3 (reg14 j) = [] := fun j hj0 hj4 => by
    dsimp only [s3, s2, s1, reg14]
    rw [sbUpd_ne _ (hinj.ne (by intro h; have hv := congrArg Fin.val h; exact hj4 hv)),
      sbUpd_ne _ (hinj.ne (by intro h; have hv := congrArg Fin.val h; have hj := j.isLt; simp at hv; omega)),
      sbUpd_ne _ (hinj.ne (by intro h; have hv := congrArg Fin.val h; have hj := j.isLt; simp at hv; omega)),
      sbUpd_ne _ (hinj.ne (by intro h; have hv := congrArg Fin.val h; exact hj0 hv))]
    exact h013 j
  have hs3_0 : s3 (reg14 0) = xs := by
    change s3 (reg 0) = xs
    have h0 : st (reg 0) = [] := h013 0
    dsimp only [s3, s2, s1]
    rw [sbUpd_ne _ (hinj.ne (by decide : (0 : Fin 20) ≠ 4)),
      sbUpd_ne _ (hinj.ne (by decide : (0 : Fin 20) ≠ 17)),
      sbUpd_ne _ (hinj.ne (by decide : (0 : Fin 20) ≠ 17)),
      sbUpd_self, h18, h0, List.append_nil]
  have hs3_c : RegsClean reg14 s3 := fun j hj => hs3_zero j (by omega) (by omega)
  have hep := sb_evalPureWord hinj14 xs (natToWordLSB mOnes.length i).reverse s3
    hs3_0 (hs3_zero 1 (by decide) (by decide)) (hs3_zero 2 (by decide) (by decide))
    (hs3_zero 3 (by decide) (by decide)) hz_eq (hs3_zero 5 (by decide) (by decide)) hs3_c
  have hs18_len : (st (reg 18)).length = xs.length := by rw [h18]
  have hs1_16_len : (s1 (reg 16)).length = mOnes.length := by rw [hs1_16, hm_len]
  have hs2_17_len : (s2 (reg 17)).length = mOnes.length := by
    dsimp only [s2]; rw [sbUpd_self, hs1_16, hs1_17, List.append_nil, hm_len]
  have hs3_above : ∀ a : Fin 20, 14 ≤ a.val → a.val ≠ 17 → s3 (reg a) = st (reg a) := by
    intro a ha ha17
    dsimp only [s3, s2, s1]
    rw [sbUpd_ne _ (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega)),
      sbUpd_ne _ (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; exact ha17 this)),
      sbUpd_ne _ (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; exact ha17 this)),
      sbUpd_ne _ (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega))]
  have hs3_17 : s3 (reg 17) = [] := by
    dsimp only [s3]; rw [sbUpd_ne _ (hinj.ne (by decide : (17 : Fin 20) ≠ 4)), sbUpd_self]
  cases hpc : OracleCircuit.parse xs with
  | none =>
      rw [hpc] at hep; dsimp only at hep
      obtain ⟨s4, hs4⟩ := hep
      let s5 := sbUpd s4 (reg 12) (true :: s4 (reg 12))
      have he4 : SB (sbSeq1 (StackBlock.push (reg 12) true) (sbRet (0 : Fin 2))) s4 0 s5 2 :=
        sb_seq1 (sb_push (reg 12) true s4) (sb_ret (0 : Fin 2) s5)
      refine ⟨s5, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq2_1 hs4 he4)))) ?_,
        s4 (reg 12), sbUpd_self _ _ _⟩
      rw [hs18_len, hs1_16_len, hs2_17_len]
      have hlin : 7 * xs.length + 10 * mOnes.length + 14 ≤ 10 * M := by dsimp only [M]; omega
      have hM3_eq : M ^ 3 = M * M ^ 2 := by ring
      have hM_le : 10 * M ≤ 10 * M ^ 3 := by
        have hm13 : M ≤ M ^ 3 := by nlinarith [hM2, hM3_eq]
        omega
      dsimp only [bd]; change _ ≤ 65 * M ^ 3; linarith [hlin, hM_le, hcube_M, hprod_M, hM3]
  | some c =>
      rw [hpc] at hep; dsimp only at hep
      obtain ⟨s4, hs4, hs4_0, hs4_1, hs4_2, hs4_3, hs4_4, hs4_5, hs4_8, hs4_c, hs4_n⟩ := hep
      obtain ⟨hvc_le, hgs_le⟩ := parse_lengths_le hpc
      have hs4_above : ∀ a : Fin 20, 14 ≤ a.val → s4 (reg a) = s3 (reg a) := fun a ha =>
        hs4_n (reg a) fun j => hinj.ne (by
          have h1 := j.isLt; intro h; have h3 := congrArg Fin.val h; change a.val = j.val at h3; omega)
      have hs4_17 : s4 (reg 17) = [] := (hs4_above 17 (by decide)).trans hs3_17
      have hs4_19 : s4 (reg 19) = mOnes :=
        (hs4_above 19 (by decide)).trans ((hs3_above 19 (by decide) (by decide)).trans h19)
      have hs4_14 : s4 (reg 14) = rem' :=
        (hs4_above 14 (by decide)).trans ((hs3_above 14 (by decide) (by decide)).trans h14)
      have hs4_15 : s4 (reg 15) = [b] :=
        (hs4_above 15 (by decide)).trans ((hs3_above 15 (by decide) (by decide)).trans h15)
      have hs4_16 : s4 (reg 16) = natToWordLSB mOnes.length i :=
        (hs4_above 16 (by decide)).trans ((hs3_above 16 (by decide) (by decide)).trans h16)
      have hs4_18 : s4 (reg 18) = xs :=
        (hs4_above 18 (by decide)).trans ((hs3_above 18 (by decide) (by decide)).trans h18)
      have e4 := sb_clear (reg 4) s4
      let s5 := sbUpd s4 (reg 4) []
      have hs5_5 : s5 (reg 5) = OracleCircuit.evalGates emptyOracle
          (natToWordLSB mOnes.length i).reverse c.gates [] := by
        dsimp only [s5]; rw [sbUpd_ne _ (hinj.ne (by decide : (5 : Fin 20) ≠ 4))]; exact hs4_5
      have e5 := sb_clear (reg 5) s5
      let s6 := sbUpd s5 (reg 5) []
      have hs6_13 : s6 (reg 13) = [] := by
        dsimp only [s6, s5]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
        exact hs4_c 13 (by decide) (by decide)
      have hs6_19 : s6 (reg 19) = mOnes := by
        dsimp only [s6, s5]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
        exact hs4_19
      have hs6_17 : s6 (reg 17) = [] := by
        dsimp only [s6, s5]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
        exact hs4_17
      have e6 := sb_copyWord (hinj.ne (by decide : (19 : Fin 20) ≠ 17))
        (hinj.ne (by decide : (19 : Fin 20) ≠ 13)) (hinj.ne (by decide : (17 : Fin 20) ≠ 13)) s6 hs6_13
      let s7 := sbUpd s6 (reg 17) (s6 (reg 19) ++ s6 (reg 17))
      have hs7_1 : s7 (reg 1) = List.replicate c.varCount true := by
        dsimp only [s7, s6, s5]
        rw [sbUpd_ne _ (hinj.ne (by decide : (1 : Fin 20) ≠ 17)),
          sbUpd_ne _ (hinj.ne (by decide : (1 : Fin 20) ≠ 5)),
          sbUpd_ne _ (hinj.ne (by decide : (1 : Fin 20) ≠ 4))]
        exact hs4_1
      have hs7_17 : s7 (reg 17) = mOnes := by dsimp only [s7]; rw [sbUpd_self, hs6_19, hs6_17, List.append_nil]
      have hs7_12 : s7 (reg 12) = [] := by
        dsimp only [s7, s6, s5]
        rw [sbUpd_ne _ (hinj.ne (by decide : (12 : Fin 20) ≠ 17)),
          sbUpd_ne _ (hinj.ne (by decide : (12 : Fin 20) ≠ 5)),
          sbUpd_ne _ (hinj.ne (by decide : (12 : Fin 20) ≠ 4))]
        exact hs4_c 12 (by decide) (by decide)
      have e7 := sb_eqLen (hinj.ne (by decide : (1 : Fin 20) ≠ 17))
        (hinj.ne (by decide : (1 : Fin 20) ≠ 12)) (hinj.ne (by decide : (17 : Fin 20) ≠ 12))
        s7 hs7_12
      let s8 := sbUpd (sbUpd (sbUpd s7 (reg 1) []) (reg 17) []) (reg 12) []
      have hs4_4_len : (s4 (reg 4)).length = mOnes.length := by
        change (s4 (reg14 4)).length = mOnes.length
        rw [hs4_4, List.length_reverse, hm_len]
      have hs5_5_len : (s5 (reg 5)).length = c.gates.length := by
        rw [hs5_5, evalGates_length, List.length_nil, Nat.zero_add]
      have hs7_1_len : (s7 (reg 1)).length = c.varCount := by rw [hs7_1, List.length_replicate]
      have hs7_17_len : (s7 (reg 17)).length = mOnes.length := by rw [hs7_17]
      have hcost_pre : (7 * (st (reg 18)).length + 5) + ((7 * (s1 (reg 16)).length + 5) +
          ((3 * (s2 (reg 17)).length + 2) +
          (35 * (xs.length + 2) ^ 3 + 15 * (xs.length + 1) *
            ((natToWordLSB mOnes.length i).reverse.length + 1) +
          ((2 * (s4 (reg 4)).length + 2) + ((2 * (s5 (reg 5)).length + 2) +
          ((7 * (s6 (reg 19)).length + 5) + (2 * ((s7 (reg 1)).length + (s7 (reg 17)).length) + 8))))))) ≤
          56 * M ^ 3 := by
        rw [hs18_len, hs1_16_len, hs2_17_len, hs4_4_len, hs5_5_len, hs6_19, hs7_1_len, hs7_17_len]
        have hlin : 7 * xs.length + 21 * mOnes.length + 2 * c.gates.length + 2 * c.varCount + 29 ≤
            21 * M := by
          have : M = xs.length + mOnes.length + 2 := rfl
          omega
        have hM3_eq : M ^ 3 = M * M ^ 2 := by ring
        have hM4 : 4 * M ≤ M ^ 3 := by nlinarith only [hM2, hM3_eq]
        have hlin3 : 21 * M ≤ 6 * M ^ 3 := by omega
        linarith only [hlin, hlin3, hcube_M, hprod_M]
      by_cases hvc : c.varCount = mOnes.length
      · have he7' : SB (sbEqLen k (reg 1) (reg 17) (reg 12)) s7 0 s8
            (2 * ((s7 (reg 1)).length + (s7 (reg 17)).length) + 8) := by
          simpa [hs7_1_len, hs7_17_len, hvc] using e7
        have hs8_13 : s8 (reg 13) = [] := by
          dsimp only [s8, s7, s6, s5]
          rw [sbUpd_ne _ (hinj.ne (by decide : (13 : Fin 20) ≠ 12)),
            sbUpd_ne _ (hinj.ne (by decide : (13 : Fin 20) ≠ 17)),
            sbUpd_ne _ (hinj.ne (by decide : (13 : Fin 20) ≠ 1)),
            sbUpd_ne _ (hinj.ne (by decide : (13 : Fin 20) ≠ 17)),
            sbUpd_ne _ (hinj.ne (by decide : (13 : Fin 20) ≠ 5)),
            sbUpd_ne _ (hinj.ne (by decide : (13 : Fin 20) ≠ 4))]
          exact hs4_c 13 (by decide) (by decide)
        have hs8_8 : s8 (reg 8) = [ConstructiveKarpLipton.evalPure c
            (natToWordLSB mOnes.length i).reverse] := by
          dsimp only [s8, s7, s6, s5]
          rw [sbUpd_ne _ (hinj.ne (by decide : (8 : Fin 20) ≠ 12)),
            sbUpd_ne _ (hinj.ne (by decide : (8 : Fin 20) ≠ 17)),
            sbUpd_ne _ (hinj.ne (by decide : (8 : Fin 20) ≠ 1)),
            sbUpd_ne _ (hinj.ne (by decide : (8 : Fin 20) ≠ 17)),
            sbUpd_ne _ (hinj.ne (by decide : (8 : Fin 20) ≠ 5)),
            sbUpd_ne _ (hinj.ne (by decide : (8 : Fin 20) ≠ 4))]
          exact hs4_8
        have hs8_15 : s8 (reg 15) = [b] := by
          dsimp only [s8, s7, s6, s5]
          rw [sbUpd_ne _ (hinj.ne (by decide : (15 : Fin 20) ≠ 12)),
            sbUpd_ne _ (hinj.ne (by decide : (15 : Fin 20) ≠ 17)),
            sbUpd_ne _ (hinj.ne (by decide : (15 : Fin 20) ≠ 1)),
            sbUpd_ne _ (hinj.ne (by decide : (15 : Fin 20) ≠ 17)),
            sbUpd_ne _ (hinj.ne (by decide : (15 : Fin 20) ≠ 5)),
            sbUpd_ne _ (hinj.ne (by decide : (15 : Fin 20) ≠ 4))]
          exact hs4_15
        have hs8_013 : ∀ j : Fin 14, j.val ≠ 8 → s8 (reg (Fin.castLE (by decide) j)) = [] := by
          intro j hj8
          dsimp only [s8, s7, s6, s5]
          by_cases h12 : (Fin.castLE (by decide) j : Fin 20) = 12
          · rw [h12, sbUpd_self]
          · rw [sbUpd_ne _ (hinj.ne h12)]
            by_cases h17 : (Fin.castLE (by decide) j : Fin 20) = 17
            · rw [h17, sbUpd_self]
            · rw [sbUpd_ne _ (hinj.ne h17)]
              by_cases h1 : (Fin.castLE (by decide) j : Fin 20) = 1
              · rw [h1, sbUpd_self]
              · rw [sbUpd_ne _ (hinj.ne h1), sbUpd_ne _ (hinj.ne h17)]
                by_cases h5 : (Fin.castLE (by decide) j : Fin 20) = 5
                · rw [h5, sbUpd_self]
                · rw [sbUpd_ne _ (hinj.ne h5)]
                  by_cases h4 : (Fin.castLE (by decide) j : Fin 20) = 4
                  · rw [h4, sbUpd_self]
                  · rw [sbUpd_ne _ (hinj.ne h4)]
                    have hne1 : j.val ≠ 1 := fun h => h1 (Fin.ext h)
                    have hne4 : j.val ≠ 4 := fun h => h4 (Fin.ext h)
                    have hne5 : j.val ≠ 5 := fun h => h5 (Fin.ext h)
                    by_cases h6 : 6 ≤ j.val
                    · exact hs4_c j h6 hj8
                    · have hlt : j.val < 6 := by omega
                      rcases (show j.val = 0 ∨ j.val = 2 ∨ j.val = 3 by omega) with hjv | hjv | hjv
                      · have hj0 : j = 0 := Fin.ext hjv; rw [hj0]; exact hs4_0
                      · have hj2 : j = 2 := Fin.ext hjv; rw [hj2]; exact hs4_2
                      · have hj3 : j = 3 := Fin.ext hjv; rw [hj3]; exact hs4_3
        let bodyCmp : StackBlock k 2 := sbIfPop (reg 8) (sbRet (0 : Fin 2))
          (sbIfPop (reg 15) (sbRet (0 : Fin 2))
            (sbSeq1 (sbIncBin k (reg 16) (reg 13)) (sbRet (1 : Fin 2)))
            (sbSeq1 (StackBlock.push (reg 12) true) (sbRet (0 : Fin 2))))
          (sbIfPop (reg 15) (sbRet (0 : Fin 2))
            (sbSeq1 (StackBlock.push (reg 12) true) (sbRet (0 : Fin 2)))
            (sbSeq1 (sbIncBin k (reg 16) (reg 13)) (sbRet (1 : Fin 2))))
        have hcmp_eq : ∃ q st', SB bodyCmp s8 q st' (7 * mOnes.length + 10) ∧
            q = (if ConstructiveKarpLipton.evalPure c (natToWordLSB mOnes.length i).reverse = b
              then (1 : Fin 2) else 0) ∧
            (ConstructiveKarpLipton.evalPure c (natToWordLSB mOnes.length i).reverse = b →
              (∀ j : Fin 14, st' (reg (Fin.castLE (by decide) j)) = []) ∧
              st' (reg 14) = rem' ∧ st' (reg 15) = [] ∧
              st' (reg 16) = natToWordLSB mOnes.length (i + 1) ∧
              st' (reg 17) = [] ∧ st' (reg 18) = xs ∧ st' (reg 19) = mOnes) ∧
            (ConstructiveKarpLipton.evalPure c (natToWordLSB mOnes.length i).reverse ≠ b →
              ∃ tl, st' (reg 12) = true :: tl) := by
          let s9 := sbUpd s8 (reg 8) []
          let s10 := sbUpd s9 (reg 15) []
          have hs9_15 : s9 (reg 15) = [b] := by
            dsimp only [s9]; rw [sbUpd_ne _ (hinj.ne (by decide : (15 : Fin 20) ≠ 8))]; exact hs8_15
          have hs10_13 : s10 (reg 13) = [] := by
            dsimp only [s10, s9]
            rw [sbUpd_ne _ (hinj.ne (by decide : (13 : Fin 20) ≠ 15)),
              sbUpd_ne _ (hinj.ne (by decide : (13 : Fin 20) ≠ 8))]
            exact hs8_13
          have hs10_16 : s10 (reg 16) = natToWordLSB mOnes.length i := by
            dsimp only [s10, s9, s8, s7, s6, s5]
            repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
            exact hs4_16
          let s11_inc := sbUpd s10 (reg 16) (natToWordLSB mOnes.length (i + 1))
          have hs11_pres : (∀ j : Fin 14, s11_inc (reg (Fin.castLE (by decide) j)) = []) ∧
              s11_inc (reg 14) = rem' ∧ s11_inc (reg 15) = [] ∧
              s11_inc (reg 16) = natToWordLSB mOnes.length (i + 1) ∧
              s11_inc (reg 17) = [] ∧ s11_inc (reg 18) = xs ∧ s11_inc (reg 19) = mOnes := by
            refine ⟨fun j => ?_, ?_, ?_, sbUpd_self _ _ _, ?_, ?_, ?_⟩
            · have hj14 : j.val < 14 := j.isLt
              dsimp only [s11_inc, s10, s9]
              rw [sbUpd_ne _ (hinj.ne (show Fin.castLE (by decide) j ≠ (16 : Fin 20) by
                    intro h; have hv := congrArg Fin.val h; change j.val = 16 at hv; omega)),
                  sbUpd_ne _ (hinj.ne (show Fin.castLE (by decide) j ≠ (15 : Fin 20) by
                    intro h; have hv := congrArg Fin.val h; change j.val = 15 at hv; omega))]
              by_cases hj8 : j.val = 8
              · rw [show Fin.castLE (by decide) j = (8 : Fin 20) from Fin.ext hj8]; exact sbUpd_self _ _ _
              · rw [sbUpd_ne _ (hinj.ne (show Fin.castLE (by decide) j ≠ (8 : Fin 20) by
                      intro h; have := congrArg Fin.val h; exact hj8 this))]
                exact hs8_013 j hj8
            · dsimp only [s11_inc, s10, s9, s8, s7, s6, s5]
              repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
              exact hs4_14
            · dsimp only [s11_inc]; rw [sbUpd_ne _ (hinj.ne (by decide : (15 : Fin 20) ≠ 16))]
              exact sbUpd_self _ _ _
            · dsimp only [s11_inc, s10, s9, s8, s7, s6, s5]
              rw [sbUpd_ne _ (hinj.ne (by decide : (17 : Fin 20) ≠ 16)),
                sbUpd_ne _ (hinj.ne (by decide : (17 : Fin 20) ≠ 15)),
                sbUpd_ne _ (hinj.ne (by decide : (17 : Fin 20) ≠ 8)),
                sbUpd_ne _ (hinj.ne (by decide : (17 : Fin 20) ≠ 12)),
                sbUpd_self]
            · dsimp only [s11_inc, s10, s9, s8, s7, s6, s5]
              repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
              exact hs4_18
            · dsimp only [s11_inc, s10, s9, s8, s7, s6, s5]
              repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
              exact hs4_19
          cases hev : ConstructiveKarpLipton.evalPure c (natToWordLSB mOnes.length i).reverse <;>
            rw [hev] at hs8_8 <;> cases b
          · have einc := sb_incBin (hinj.ne (by decide : (16 : Fin 20) ≠ 13)) s10 hs10_13
            rw [hs10_16, hm_len, ← natToWordLSB_succ] at einc
            exact ⟨1, s11_inc, sb_weaken (sb_ifPop_false hs8_8
              (sb_ifPop_false hs9_15 (sb_seq1 einc (sb_ret (1 : Fin 2) s11_inc)))) (by omega),
              rfl, fun _ => hs11_pres, fun h => absurd rfl h⟩
          · let s11 := sbUpd s10 (reg 12) (true :: s10 (reg 12))
            refine ⟨0, s11, sb_weaken (sb_ifPop_false hs8_8
              (sb_ifPop_true hs9_15 (sb_seq1 (sb_push (reg 12) true s10)
                (sb_ret (0 : Fin 2) s11)))) (by omega),
              rfl, fun h => by simp at h, fun _ => ⟨s10 (reg 12), sbUpd_self _ _ _⟩⟩
          · let s11 := sbUpd s10 (reg 12) (true :: s10 (reg 12))
            refine ⟨0, s11, sb_weaken (sb_ifPop_true hs8_8
              (sb_ifPop_false hs9_15 (sb_seq1 (sb_push (reg 12) true s10)
                (sb_ret (0 : Fin 2) s11)))) (by omega),
              rfl, fun h => by simp at h, fun _ => ⟨s10 (reg 12), sbUpd_self _ _ _⟩⟩
          · have einc := sb_incBin (hinj.ne (by decide : (16 : Fin 20) ≠ 13)) s10 hs10_13
            rw [hs10_16, hm_len, ← natToWordLSB_succ] at einc
            exact ⟨1, s11_inc, sb_weaken (sb_ifPop_true hs8_8
              (sb_ifPop_true hs9_15 (sb_seq1 einc (sb_ret (1 : Fin 2) s11_inc)))) (by omega),
              rfl, fun _ => hs11_pres, fun h => absurd rfl h⟩
        obtain ⟨q, sfinal, hcmp_sb, hq, hpos, hneg⟩ := hcmp_eq
        have hfull : SB (sbComputesTableStep k reg) st q sfinal bd := by
          refine sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq2_0 hs4
            (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6 (sb_seq2_0 he7' hcmp_sb)))))))) ?_
          have hlin7 : 7 * mOnes.length + 10 ≤ 7 * M := by
            have : M = xs.length + mOnes.length + 2 := rfl; omega
          have h7M3 : 7 * M ≤ 2 * M ^ 3 := by
            have hM3_eq : M ^ 3 = M * M ^ 2 := by ring
            have : 4 * M ≤ M ^ 3 := by nlinarith only [hM2, hM3_eq]
            omega
          dsimp only [bd]; change _ ≤ 65 * M ^ 3
          linarith only [hcost_pre, hlin7, h7M3]
        by_cases hev_eq : ConstructiveKarpLipton.evalPure c (natToWordLSB mOnes.length i).reverse = b
        · simp only [hvc, hev_eq, and_self, ↓reduceIte]
          rw [hq, ite_eq_left_of_eq_true _ _ (eq_true hev_eq)] at hfull
          exact ⟨sfinal, hfull, hpos hev_eq⟩
        · simp only [hvc, hev_eq, and_false, ↓reduceIte]
          rw [hq, ite_eq_right_of_eq_false _ _ (eq_false hev_eq)] at hfull
          exact ⟨sfinal, hfull, hneg hev_eq⟩
      · have he7' : SB (sbEqLen k (reg 1) (reg 17) (reg 12)) s7 1 s8
            (2 * ((s7 (reg 1)).length + (s7 (reg 17)).length) + 8) := by
          simpa [hs7_1_len, hs7_17_len, hvc] using e7
        simp only [hvc, false_and, ↓reduceIte]
        let s9 := sbUpd s8 (reg 12) (true :: s8 (reg 12))
        have he8 : SB (sbSeq1 (StackBlock.push (reg 12) true) (sbRet (0 : Fin 2))) s8 0 s9 2 :=
          sb_seq1 (sb_push (reg 12) true s8) (sb_ret (0 : Fin 2) s9)
        refine ⟨s9, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq2_0 hs4
          (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6 (sb_seq2_1 he7' he8)))))))) ?_,
          s8 (reg 12), sbUpd_self _ _ _⟩
        have hcst : 52 ≤ 13 * M ^ 3 := by linarith [hM3]
        dsimp only [bd] at *; change _ ≤ 65 * M ^ 3; linarith [hcost_pre, hcst]

private def sbComputesTableCore (k : Nat) (reg : Fin 20 → Fin k) : StackBlock k 2 :=
  let loopBlock : StackBlock k 1 :=
    StackBlock.loop (sbIfPop (reg 14) (sbRet 0)
      (sbSeq1 (StackBlock.push (reg 15) false) (sbComputesTableStep k reg))
      (sbSeq1 (StackBlock.push (reg 15) true) (sbComputesTableStep k reg)))
  sbSeq1 (sbCopyWord k (reg 15) (reg 19) (reg 13))
    (sbSeq1 (sbPushLenOnes k (reg 14) (reg 17) (reg 13))
      (sbSeq2 (sbCheckPow2 k (reg 15) (reg 17) (reg 13) (reg 12))
        (sbSeq1 (sbCopyWord k (reg 0) (reg 18) (reg 13))
          (sbSeq1 (sbClear k (reg 0))
            (sbSeq1 (sbPushLenFalses k (reg 19) (reg 16) (reg 13))
              (sbSeq1 loopBlock (sbIfPop (reg 12) (sbRet 1) (sbRet 0) (sbRet 0))))))
        (sbRet 0)))

private theorem sb_computesTableCore {k : Nat} {reg : Fin 20 → Fin k}
    (hinj : Function.Injective reg)
    (xs T mOnes : Word) (st : SBState k)
    (h0 : st (reg 0) = xs) (h14 : st (reg 14) = T) (h15 : st (reg 15) = mOnes)
    (hclr : ∀ j : Fin 20, j.val ≠ 0 → j.val ≠ 14 → j.val ≠ 15 → st (reg j) = []) :
    let bd := 80 * (xs.length + T.length + mOnes.length + 2) ^ 4
    ∃ st', SB (sbComputesTableCore k reg) st
      (if KannanTheorem.computesTableBool mOnes.length xs T then 1 else 0) st' bd := by
  intro bd
  let loopBody : StackBlock k 2 := sbIfPop (reg 14) (sbRet 0)
    (sbSeq1 (StackBlock.push (reg 15) false) (sbComputesTableStep k reg))
    (sbSeq1 (StackBlock.push (reg 15) true) (sbComputesTableStep k reg))
  have e1 := sb_copyWord (hinj.ne (by decide : (15 : Fin 20) ≠ 19))
    (hinj.ne (by decide : (15 : Fin 20) ≠ 13)) (hinj.ne (by decide : (19 : Fin 20) ≠ 13))
    st (hclr 13 (by decide) (by decide) (by decide))
  let s1 := sbUpd st (reg 19) (st (reg 15) ++ st (reg 19))
  have hs1_14 : s1 (reg 14) = T := by
    dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide))]; exact h14
  have hs1_13 : s1 (reg 13) = [] := by
    dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide))]; exact hclr 13 (by decide) (by decide) (by decide)
  have e2 := sb_pushLenOnes (hinj.ne (by decide : (14 : Fin 20) ≠ 17))
    (hinj.ne (by decide : (14 : Fin 20) ≠ 13)) (hinj.ne (by decide : (17 : Fin 20) ≠ 13)) s1 hs1_13
  let s2 := sbUpd s1 (reg 17) (List.replicate (s1 (reg 14)).length true ++ s1 (reg 17))
  have hs2_15 : s2 (reg 15) = mOnes := by
    dsimp only [s2, s1]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
    exact h15
  have hs2_17_len : (s2 (reg 17)).length = T.length := by
    dsimp only [s2]; rw [sbUpd_self, List.length_append, List.length_replicate, hs1_14]
    have h17 : s1 (reg 17) = [] := by
      dsimp only [s1]; rw [sbUpd_ne _ (hinj.ne (by decide))]; exact hclr 17 (by decide) (by decide) (by decide)
    rw [h17, List.length_nil, Nat.add_zero]
  have e3 := sb_checkPow2 (hinj.ne (by decide : (15 : Fin 20) ≠ 17))
    (hinj.ne (by decide : (15 : Fin 20) ≠ 13)) (hinj.ne (by decide : (15 : Fin 20) ≠ 12))
    (hinj.ne (by decide : (17 : Fin 20) ≠ 13)) (hinj.ne (by decide : (17 : Fin 20) ≠ 12))
    (hinj.ne (by decide : (13 : Fin 20) ≠ 12)) s2
    (by dsimp only [s2, s1]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
        exact hclr 13 (by decide) (by decide) (by decide))
    (by dsimp only [s2, s1]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
        exact hclr 12 (by decide) (by decide) (by decide))
  obtain ⟨s3, hs3_sb, hs3_15, hs3_17, hs3_13, hs3_12, hs3_n⟩ := e3
  rw [hs2_15, hs2_17_len] at hs3_sb
  let P := xs.length + T.length + mOnes.length + 2
  have hP2 : 4 ≤ P ^ 2 := by change 2 ^ 2 ≤ P ^ 2; exact Nat.pow_le_pow_left (by dsimp only [P]; omega) 2
  have hP3 : 8 ≤ P ^ 3 := by change 2 ^ 3 ≤ P ^ 3; exact Nat.pow_le_pow_left (by dsimp only [P]; omega) 3
  have hP4 : 16 ≤ P ^ 4 := by change 2 ^ 4 ≤ P ^ 4; exact Nat.pow_le_pow_left (by dsimp only [P]; omega) 4
  by_cases hpow : T.length = 2 ^ mOnes.length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpow)] at hs3_sb
    have hm_le_T : mOnes.length ≤ T.length := by rw [hpow]; exact Nat.le_of_lt Nat.lt_two_pow_self
    have hs3_0 : s3 (reg 0) = xs := by
      rw [hs3_n _ (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
      dsimp only [s2, s1]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
      exact h0
    have hs3_18 : s3 (reg 18) = [] := by
      rw [hs3_n _ (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
      dsimp only [s2, s1]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
      exact hclr 18 (by decide) (by decide) (by decide)
    have e4 := sb_copyWord (hinj.ne (by decide : (0 : Fin 20) ≠ 18))
      (hinj.ne (by decide : (0 : Fin 20) ≠ 13)) (hinj.ne (by decide : (18 : Fin 20) ≠ 13)) s3 hs3_13
    let s4 := sbUpd s3 (reg 18) (s3 (reg 0) ++ s3 (reg 18))
    have e5 := sb_clear (reg 0) s4
    let s5 := sbUpd s4 (reg 0) []
    have hs5_13 : s5 (reg 13) = [] := by
      dsimp only [s5, s4]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
      exact hs3_13
    have hs5_16 : s5 (reg 16) = [] := by
      dsimp only [s5, s4]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
      rw [hs3_n _ (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
      dsimp only [s2, s1]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
      exact hclr 16 (by decide) (by decide) (by decide)
    have hs5_19 : s5 (reg 19) = mOnes := by
      dsimp only [s5, s4]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
      rw [hs3_n _ (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
      dsimp only [s2, s1]; rw [sbUpd_ne _ (hinj.ne (by decide)), sbUpd_self, h15,
        hclr 19 (by decide) (by decide) (by decide), List.append_nil]
    have e6 := sb_pushLenFalses (hinj.ne (by decide : (19 : Fin 20) ≠ 16))
      (hinj.ne (by decide : (19 : Fin 20) ≠ 13)) (hinj.ne (by decide : (16 : Fin 20) ≠ 13)) s5 hs5_13
    let s6 := sbUpd s5 (reg 16) (List.replicate (s5 (reg 19)).length false ++ s5 (reg 16))
    have hloop : ∀ (rem : Word) (i : Nat) (sa : SBState k),
        (∀ j : Fin 14, sa (reg (Fin.castLE (by decide) j)) = []) →
        sa (reg 14) = rem → sa (reg 15) = [] →
        sa (reg 16) = natToWordLSB mOnes.length i →
        sa (reg 17) = [] → sa (reg 18) = xs → sa (reg 19) = mOnes →
        ∃ sf, SB (StackBlock.loop loopBody) sa 0 sf
            ((rem.length + 1) * (65 * (xs.length + mOnes.length + 2) ^ 3 + 2)) ∧
          match rem with
          | [] => sf (reg 12) = []
          | _ :: _ =>
              match OracleCircuit.parse xs with
              | some C =>
                  if C.varCount = mOnes.length ∧ remMatches mOnes.length C i rem then
                    sf (reg 12) = []
                  else
                    ∃ tl, sf (reg 12) = true :: tl
              | none => ∃ tl, sf (reg 12) = true :: tl := by
      intro rem
      induction rem with
      | nil =>
          intro i sa ha0 ha14 _ _ _ _ _
          exact ⟨sa, sb_weaken (sb_loop_exit (sb_ifPop_empty ha14 (sb_ret (0 : Fin 2) sa)))
            (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; exact Nat.le_add_left 2 _),
            ha0 12⟩
      | cons b rem' ih =>
          intro i sa ha0 ha14 ha15 ha16 ha17 ha18 ha19
          let sa1 := sbUpd sa (reg 14) rem'
          let sa2 := sbUpd sa1 (reg 15) (b :: sa1 (reg 15))
          have hsa2_013 : ∀ j : Fin 14, sa2 (reg (Fin.castLE (by decide) j)) = [] := fun j => by
            dsimp only [sa2, sa1]; have hj := j.isLt
            rw [sbUpd_ne _ (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega)),
              sbUpd_ne _ (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega))]
            exact ha0 j
          have hsa2_14 : sa2 (reg 14) = rem' := by
            dsimp only [sa2, sa1]; rw [sbUpd_ne _ (hinj.ne (by decide : (14 : Fin 20) ≠ 15)), sbUpd_self]
          have hsa2_15 : sa2 (reg 15) = [b] := by
            dsimp only [sa2, sa1]; rw [sbUpd_self, sbUpd_ne _ (hinj.ne (by decide : (15 : Fin 20) ≠ 14)), ha15]
          have hsa2_16 : sa2 (reg 16) = natToWordLSB mOnes.length i := by
            dsimp only [sa2, sa1]; (repeat rw [sbUpd_ne _ (hinj.ne (by decide))]); exact ha16
          have hsa2_17 : sa2 (reg 17) = [] := by
            dsimp only [sa2, sa1]; (repeat rw [sbUpd_ne _ (hinj.ne (by decide))]); exact ha17
          have hsa2_18 : sa2 (reg 18) = xs := by
            dsimp only [sa2, sa1]; (repeat rw [sbUpd_ne _ (hinj.ne (by decide))]); exact ha18
          have hsa2_19 : sa2 (reg 19) = mOnes := by
            dsimp only [sa2, sa1]; (repeat rw [sbUpd_ne _ (hinj.ne (by decide))]); exact ha19
          have hstep := sb_computesTableStep hinj xs mOnes rem' i b sa2
            hsa2_013 hsa2_14 hsa2_15 hsa2_16 hsa2_17 hsa2_18 hsa2_19
          have hbody_wrap : ∀ {q : Fin 2} {st' : SBState k} {b0 : Nat},
              SB (sbComputesTableStep k reg) sa2 q st' b0 → SB loopBody sa q st' (b0 + 2) := by
            intro q st' b0 hsb; cases b
            · exact sb_weaken (sb_ifPop_false ha14 (sb_seq1 (sb_push (reg 15) false sa1) hsb)) (by omega)
            · exact sb_weaken (sb_ifPop_true ha14 (sb_seq1 (sb_push (reg 15) true sa1) hsb)) (by omega)
          cases hpc : OracleCircuit.parse xs with
          | none =>
              rw [hpc] at hstep; dsimp only at hstep; obtain ⟨sf, hsf, hsf12⟩ := hstep
              refine ⟨sf, sb_weaken (sb_loop_exit (hbody_wrap hsf)) ?_, hsf12⟩
              have h1 : 1 ≤ (rem'.length + 1 + 1) := by omega
              have h2 := Nat.le_mul_of_pos_left (65 * (xs.length + mOnes.length + 2) ^ 3 + 2) h1
              simp only [List.length_cons]; omega
          | some C =>
              rw [hpc] at hstep; dsimp only at hstep
              by_cases hcnd : C.varCount = mOnes.length ∧
                  ConstructiveKarpLipton.evalPure C (natToWordLSB mOnes.length i).reverse = b
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hcnd)] at hstep
                obtain ⟨s_nxt, hs_nxt, h0n, h14n, h15n, h16n, h17n, h18n, h19n⟩ := hstep
                obtain ⟨sf, hsf, hsf12⟩ := ih (i + 1) s_nxt h0n h14n h15n h16n h17n h18n h19n
                refine ⟨sf, sb_weaken (sb_loop_step (hbody_wrap hs_nxt) hsf) ?_, ?_⟩
                · simp only [List.length_cons]
                  have he : (rem'.length + 1 + 1) * (65 * (xs.length + mOnes.length + 2) ^ 3 + 2) =
                      65 * (xs.length + mOnes.length + 2) ^ 3 + 2 +
                      (rem'.length + 1) * (65 * (xs.length + mOnes.length + 2) ^ 3 + 2) := by ring
                  omega
                · cases rem' with
                  | nil => simp [remMatches, hcnd.1, hcnd.2, hsf12]
                  | cons b' rem'' =>
                      have heq_cond : (C.varCount = mOnes.length ∧
                          remMatches mOnes.length C i (b :: b' :: rem'') = true) ↔
                          (C.varCount = mOnes.length ∧
                            remMatches mOnes.length C (i + 1) (b' :: rem'') = true) := by
                        simp only [remMatches, hcnd.2, beq_self_eq_true, Bool.true_and]
                      rw [hpc] at hsf12; dsimp only at hsf12 ⊢
                      simp only [heq_cond]; exact hsf12
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hcnd)] at hstep
                obtain ⟨sf, hsf, hsf12⟩ := hstep
                refine ⟨sf, sb_weaken (sb_loop_exit (hbody_wrap hsf)) ?_, ?_⟩
                · have h1 : 1 ≤ (rem'.length + 1 + 1) := by omega
                  have h2 := Nat.le_mul_of_pos_left (65 * (xs.length + mOnes.length + 2) ^ 3 + 2) h1
                  simp only [List.length_cons]; omega
                · have hnot : ¬ (C.varCount = mOnes.length ∧
                      remMatches mOnes.length C i (b :: rem') = true) := by
                    rintro ⟨hv, hm⟩; simp only [remMatches, Bool.and_eq_true, beq_iff_eq] at hm
                    exact hcnd ⟨hv, hm.1⟩
                  dsimp only; rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]; exact hsf12
    have hs6_013 : ∀ j : Fin 14, s6 (reg (Fin.castLE (by decide) j)) = [] := by
      intro j
      dsimp only [s6, s5, s4]
      have hj := j.isLt
      rw [sbUpd_ne _ (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega))]
      by_cases hj0 : j.val = 0
      · have hj' : (Fin.castLE (by decide : 14 ≤ 20) j : Fin 20) = 0 := Fin.ext hj0
        rw [hj']; exact sbUpd_self _ _ _
      · rw [sbUpd_ne _ (hinj.ne (by intro h; have hv := congrArg Fin.val h; exact hj0 hv))]
        rw [sbUpd_ne _ (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega))]
        by_cases hj12 : j.val = 12
        · have hj' : (Fin.castLE (by decide : 14 ≤ 20) j : Fin 20) = 12 := Fin.ext hj12
          rw [hj']; exact hs3_12
        · by_cases hj13 : j.val = 13
          · have hj' : (Fin.castLE (by decide : 14 ≤ 20) j : Fin 20) = 13 := Fin.ext hj13
            rw [hj']; exact hs3_13
          · rw [hs3_n _ (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega))
              (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega))
              (hinj.ne (by intro h; have hv := congrArg Fin.val h; exact hj13 hv))
              (hinj.ne (by intro h; have hv := congrArg Fin.val h; exact hj12 hv))]
            dsimp only [s2, s1]
            rw [sbUpd_ne _ (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega)),
              sbUpd_ne _ (hinj.ne (by intro h; have := congrArg Fin.val h; simp at this; omega))]
            exact hclr (Fin.castLE (by decide) j) hj0
              (by intro h; simp at h; omega) (by intro h; simp at h; omega)
    have hs6_14 : s6 (reg 14) = T := by
      dsimp only [s6, s5, s4]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
      rw [hs3_n _ (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
      dsimp only [s2]; rw [sbUpd_ne _ (hinj.ne (by decide))]; exact hs1_14
    have hs6_15 : s6 (reg 15) = [] := by
      dsimp only [s6, s5, s4]; (repeat rw [sbUpd_ne _ (hinj.ne (by decide))]); exact hs3_15
    have hs6_16 : s6 (reg 16) = natToWordLSB mOnes.length 0 := by
      dsimp only [s6]; rw [sbUpd_self, hs5_16, hs5_19, List.append_nil, natToWordLSB_zero]
    have hs6_17 : s6 (reg 17) = [] := by
      dsimp only [s6, s5, s4]; (repeat rw [sbUpd_ne _ (hinj.ne (by decide))]); exact hs3_17
    have hs6_18 : s6 (reg 18) = xs := by
      dsimp only [s6, s5, s4]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
      rw [sbUpd_self, hs3_0, hs3_18, List.append_nil]
    have hs6_19 : s6 (reg 19) = mOnes := by
      dsimp only [s6, s5, s4]; repeat rw [sbUpd_ne _ (hinj.ne (by decide))]
      rw [hs3_n _ (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))]
      dsimp only [s2, s1]; rw [sbUpd_ne _ (hinj.ne (by decide)), sbUpd_self, h15,
        hclr 19 (by decide) (by decide) (by decide), List.append_nil]
    obtain ⟨sf, hsf_sb, hsf_12⟩ := hloop T 0 s6 hs6_013 hs6_14 hs6_15 hs6_16 hs6_17 hs6_18 hs6_19
    have hT_pos : 1 ≤ T.length := by rw [hpow]; exact Nat.one_le_two_pow
    have hP_pos : 3 ≤ P := by dsimp only [P]; omega
    have hbd_pow : 7 * (st (reg 15)).length + 5 + (7 * (s1 (reg 14)).length + 7 +
        (mOnes.length + 1) * (9 * T.length + 24) + (7 * (s3 (reg 0)).length + 5 +
          (2 * (s4 (reg 0)).length + 2 + (7 * (s5 (reg 19)).length + 7 +
            ((T.length + 1) * (65 * (xs.length + mOnes.length + 2) ^ 3 + 2) + (1 + 1)))))) ≤ bd := by
      rw [h15, hs1_14, hs3_0, hs5_19]
      have hs4_0_len : (s4 (reg 0)).length = xs.length := by
        dsimp only [s4]; rw [sbUpd_ne _ (hinj.ne (by decide : (0 : Fin 20) ≠ 18)), hs3_0]
      rw [hs4_0_len]
      have hloop_bd : (T.length + 1) * (65 * (xs.length + mOnes.length + 2) ^ 3 + 2) ≤
          65 * P ^ 4 + 2 * P := by
        have h1 : T.length + 1 ≤ P := by dsimp only [P]; omega
        have h2 : xs.length + mOnes.length + 2 ≤ P := by dsimp only [P]; omega
        have hm1 : (T.length + 1) * (65 * (xs.length + mOnes.length + 2) ^ 3) ≤ P * (65 * P ^ 3) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul_left 65 (Nat.pow_le_pow_left h2 3))
        have hm2 : (T.length + 1) * 2 ≤ P * 2 := Nat.mul_le_mul_right 2 h1
        rw [show P * (65 * P ^ 3) = 65 * P ^ 4 by ring] at hm1; rw [Nat.mul_add]; omega
      have hpre_bd : (mOnes.length + 1) * (9 * T.length + 24) ≤ 24 * P ^ 2 := by
        have h1 : mOnes.length + 1 ≤ P := by dsimp only [P]; omega
        have h2 : 9 * T.length + 24 ≤ 24 * P := by dsimp only [P]; omega
        have hm := Nat.mul_le_mul h1 h2; rw [show P * (24 * P) = 24 * P ^ 2 by ring] at hm; exact hm
      have hP2_9 : 9 ≤ P ^ 2 := Nat.pow_le_pow_left hP_pos 2
      have hP4_sq : P ^ 4 = P ^ 2 * P ^ 2 := by ring
      have hP2_P4 : 24 * P ^ 2 ≤ 3 * P ^ 4 := by nlinarith [hP2_9, hP4_sq]
      have h9P : 9 * P ≤ P ^ 3 := by nlinarith [hP2_9, show P ^ 3 = P * P ^ 2 by ring]
      have h27P : 27 * P ≤ P ^ 4 := by nlinarith [h9P, hP_pos, show P ^ 4 = P * P ^ 3 by ring]
      have h81_P4 : 81 ≤ P ^ 4 := by nlinarith [hP2_9, hP4_sq]
      have hlin_P4 : 20 * P + 50 ≤ 12 * P ^ 4 := by linarith [h27P, h81_P4]
      have hlin_parts : 7 * mOnes.length + 5 + (7 * T.length + 7 + (7 * xs.length + 5 +
          (2 * xs.length + 2 + (7 * mOnes.length + 7 + (2 * P + (1 + 1)))))) ≤ 20 * P + 50 := by
        dsimp only [P]; omega
      dsimp only [bd]; change _ ≤ 80 * P ^ 4; linarith [hloop_bd, hpre_bd, hP2_P4, hlin_P4, hlin_parts]
    obtain ⟨_, _, hT_c⟩ : ∃ hd tl, T = hd :: tl := match T, hT_pos with
      | hd :: tl, _ => ⟨hd, tl, rfl⟩
    rw [hT_c] at hsf_12; dsimp only at hsf_12
    rw [← hT_c] at hsf_12
    cases hpc : OracleCircuit.parse xs with
    | none =>
        rw [hpc] at hsf_12; dsimp only at hsf_12
        simp only [KannanTheorem.computesTableBool, hpc, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨tl, htl⟩ := hsf_12
        let sf' := sbUpd sf (reg 12) tl
        exact ⟨sf', sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 hs3_sb (sb_seq1 e4
          (sb_seq1 e5 (sb_seq1 e6 (sb_seq1 hsf_sb (sb_ifPop_true htl (sb_ret (0 : Fin 2) sf')))))))))
          (by linarith [hbd_pow])⟩
    | some C =>
        rw [hpc] at hsf_12; dsimp only at hsf_12
        have hct_iff : KannanTheorem.computesTableBool mOnes.length xs T = true ↔
            (C.varCount = mOnes.length ∧ remMatches mOnes.length C 0 T = true) := by
          simp only [KannanTheorem.computesTableBool, hpc, Bool.and_eq_true, decide_eq_true_eq,
            remMatches_zero_iff_circuitTable hpow]
        by_cases hcond : C.varCount = mOnes.length ∧ remMatches mOnes.length C 0 T = true
        · have hct_t : KannanTheorem.computesTableBool mOnes.length xs T = true := hct_iff.mpr hcond
          rw [hct_t]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)] at hsf_12
          exact ⟨sf, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 hs3_sb (sb_seq1 e4
            (sb_seq1 e5 (sb_seq1 e6 (sb_seq1 hsf_sb (sb_ifPop_empty hsf_12 (sb_ret (1 : Fin 2) sf)))))))))
            (by linarith [hbd_pow])⟩
        · have hct_f : KannanTheorem.computesTableBool mOnes.length xs T = false :=
            Bool.eq_false_iff.mpr fun h => hcond (hct_iff.mp h)
          rw [hct_f]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)] at hsf_12
          obtain ⟨tl, htl⟩ := hsf_12
          let sf' := sbUpd sf (reg 12) tl
          exact ⟨sf', sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_0 hs3_sb (sb_seq1 e4
            (sb_seq1 e5 (sb_seq1 e6 (sb_seq1 hsf_sb (sb_ifPop_true htl (sb_ret (0 : Fin 2) sf')))))))))
            (by linarith [hbd_pow])⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpow)] at hs3_sb
    have hct_false : KannanTheorem.computesTableBool mOnes.length xs T = false := by
      cases hpc : OracleCircuit.parse xs with
      | none => simp [KannanTheorem.computesTableBool, hpc]
      | some c =>
          simp only [KannanTheorem.computesTableBool, hpc, Bool.and_eq_false_iff, decide_eq_false_iff_not]
          right
          intro heq
          apply hpow
          rw [← heq, ConstructiveKarpLipton.circuitTable_length]
    rw [hct_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨s3, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq2_1 hs3_sb (sb_ret (0 : Fin 2) s3)))) ?_⟩
    rw [h15, hs1_14]
    have hm1 : 7 * mOnes.length + 5 ≤ 7 * P := by dsimp only [P]; omega
    have hm2 : 7 * T.length + 7 ≤ 7 * P := by dsimp only [P]; omega
    have hm3 : (mOnes.length + 1) * (9 * T.length + 24) ≤ 24 * P ^ 2 := by
      have h1 : mOnes.length + 1 ≤ P := by dsimp only [P]; omega
      have h2 : 9 * T.length + 24 ≤ 24 * P := by dsimp only [P]; omega
      have hm := Nat.mul_le_mul h1 h2
      rw [show P * (24 * P) = 24 * P ^ 2 by ring] at hm
      exact hm
    have hP_2 : 2 ≤ P := by dsimp only [P]; omega
    have hP4_sq : P ^ 4 = P ^ 2 * P ^ 2 := by ring
    have hP4_3 : P ^ 4 = P * P ^ 3 := by ring
    have h8P : 8 * P ≤ P ^ 4 := by nlinarith [hP3, hP_2, hP4_3]
    have hP2_P4 : 24 * P ^ 2 ≤ 6 * P ^ 4 := by nlinarith [hP2, hP4_sq]
    have hlin_P4 : 14 * P + 1 ≤ 2 * P ^ 4 := by linarith [h8P, hP_2]
    dsimp only [bd]; change _ ≤ 80 * P ^ 4; linarith [hm1, hm2, hm3, hP2_P4, hlin_P4]

private def sbComputesTablePacket : StackBlock 20 2 :=
  sbSeq2 (sbUnpackPair 20 0 15 18 13)
    (sbSeq2 (sbParseUnary 20 15 19 13)
      (sbIfPop 15
        (sbSeq1 (sbRevInto 20 19 15)
          (sbSeq2 (sbUnpackPair 20 18 19 14 13)
            (sbSeq1 (sbRevInto 20 19 13)
              (sbSeq1 (sbRevInto 20 13 0)
                (sbComputesTableCore 20 id)))
            (sbRet 0)))
        (sbRet 0) (sbRet 0))
      (sbRet 0))
    (sbRet 0)

/-- Clocked uniform decidability of `computesTableBoolPacket` in `InBM_P` (`[propext, Quot.sound]`). -/
theorem computesTableBool_inBM_P : InBM_P computesTableBoolPacket := by
  refine sb_poly (by omega : 0 < 20) sbComputesTablePacket computesTableBoolPacket 85 4 fun pkt => ?_
  let st0 : SBState 20 := fun i => if i.val = 0 then pkt else []
  have hst0 : ∀ i : Fin 20, i.val ≠ 0 → st0 i = [] := fun i hi => by
    dsimp only [st0]; exact ite_eq_right_iff.mpr fun h => absurd h hi
  have hP2 : 4 ≤ (pkt.length + 2) ^ 2 := by change 2 ^ 2 ≤ _; exact Nat.pow_le_pow_left (by omega) 2
  have hP4 : 16 ≤ (pkt.length + 2) ^ 4 := by change 2 ^ 4 ≤ _; exact Nat.pow_le_pow_left (by omega) 4
  cases hunp1 : unpackPairProof pkt with
  | none =>
      simp only [computesTableBoolPacket, hunp1, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨st1, hsb1, _⟩ := @sb_unpackPair_none 20 0 15 18 13
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        pkt st0 rfl (hst0 15 (by decide)) (hst0 18 (by decide)) (hst0 13 (by decide)) hunp1
      refine ⟨st1, sb_weaken (sb_seq2_1 hsb1 (sb_ret (0 : Fin 2) st1)) ?_⟩
      nlinarith
  | some p1 =>
      obtain ⟨mu, xt⟩ := p1
      have hpkt_eq : pkt = pairProof mu xt := unpackPairProof_sound hunp1
      have hlen1 : mu.length + xt.length ≤ pkt.length := by
        rw [hpkt_eq]; simp only [pairProof, List.length_append, SATCertificate.unary_length]; omega
      have e1 := @sb_unpackPair_some 20 0 15 18 13
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        mu xt st0 hpkt_eq (hst0 15 (by decide)) (hst0 18 (by decide)) (hst0 13 (by decide))
      rw [← hpkt_eq] at e1
      let s1 := sbUpd (sbUpd (sbUpd st0 0 []) 15 mu) 18 xt
      have hs1_15 : s1 15 = mu := by dsimp only [s1]; rw [sbUpd_ne _ (by decide), sbUpd_self]
      have hs1_13 : s1 13 = [] := by
        dsimp only [s1]; repeat rw [sbUpd_ne _ (by decide)]
        exact hst0 13 (by decide)
      cases hpu : SATCertificate.parseUnary mu with
      | none =>
          simp only [computesTableBoolPacket, hunp1, hpu, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s2, hs2, _⟩ := @sb_parseUnary_none 20 15 19 13
            (by decide) (by decide) (by decide) s1 (by rw [hs1_15, hpu]) hs1_13
          refine ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 hs2 (sb_ret (0 : Fin 2) s2))) ?_⟩
          have hlin : 6 * pkt.length + 10 + (4 * (s1 15).length + 5 + 1) ≤
              85 * (pkt.length + 2) ^ 4 := by
            rw [hs1_15]; nlinarith
          exact hlin
      | some p2 =>
          obtain ⟨m, rem⟩ := p2
          have hmu_eq : mu = SATCertificate.unary m ++ rem := SATCertificate.parseUnary_sound hpu
          have hmu_len : mu.length = m + 1 + rem.length := by
            rw [hmu_eq, List.length_append, SATCertificate.unary_length]
          have e2 := sb_parseUnary_some (by decide : (15 : Fin 20) ≠ 19)
            (by decide : (15 : Fin 20) ≠ 13) (by decide : (19 : Fin 20) ≠ 13)
            s1 (by rw [hs1_15]; exact hmu_eq) hs1_13
          let s2 := sbUpd (sbUpd s1 15 rem) 19 (List.replicate m true ++ s1 19)
          have hs2_15 : s2 15 = rem := by dsimp only [s2]; rw [sbUpd_ne _ (by decide), sbUpd_self]
          cases rem with
          | cons b tl =>
              simp only [computesTableBoolPacket, hunp1, hpu, Bool.false_eq_true, ↓reduceIte]
              let s3 := sbUpd s2 15 tl
              have hpop : SB (sbIfPop 15 (sbSeq1 (sbRevInto 20 19 15) (sbSeq2 (sbUnpackPair 20 18 19 14 13)
                    (sbSeq1 (sbRevInto 20 19 13) (sbSeq1 (sbRevInto 20 13 0) (sbComputesTableCore 20 id)))
                    (sbRet 0))) (sbRet 0) (sbRet 0)) s2 0 s3 2 := by
                cases b
                · exact sb_ifPop_false hs2_15 (sb_ret (0 : Fin 2) s3)
                · exact sb_ifPop_true hs2_15 (sb_ret (0 : Fin 2) s3)
              refine ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 hpop)) ?_⟩
              nlinarith
          | nil =>
              have hs2_19 : s2 19 = List.replicate m true := by
                dsimp only [s2, s1]
                rw [sbUpd_self, sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                  hst0 19 (by decide), List.append_nil]
              have hs2_18 : s2 18 = xt := by
                dsimp only [s2, s1]; (repeat rw [sbUpd_ne _ (by decide)]); exact sbUpd_self _ _ _
              have hs2_13 : s2 13 = [] := by
                dsimp only [s2, s1]; (repeat rw [sbUpd_ne _ (by decide)]); exact hst0 13 (by decide)
              have e3 := sb_revInto (by decide : (19 : Fin 20) ≠ 15) s2
              let s3 := sbUpd (sbUpd s2 19 []) 15 ((s2 19).reverse ++ s2 15)
              have hs3_18 : s3 18 = xt := by dsimp only [s3]; (repeat rw [sbUpd_ne _ (by decide)]); exact hs2_18
              have hs3_19 : s3 19 = [] := by dsimp only [s3]; rw [sbUpd_ne _ (by decide), sbUpd_self]
              have hs3_14 : s3 14 = [] := by
                dsimp only [s3, s2, s1]; (repeat rw [sbUpd_ne _ (by decide)]); exact hst0 14 (by decide)
              have hs3_13 : s3 13 = [] := by dsimp only [s3]; (repeat rw [sbUpd_ne _ (by decide)]); exact hs2_13
              cases hunp2 : unpackPairProof xt with
              | none =>
                  simp only [computesTableBoolPacket, hunp1, hpu, hunp2, Bool.false_eq_true, ↓reduceIte]
                  obtain ⟨s4, hs4, _⟩ := @sb_unpackPair_none 20 18 19 14 13
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    xt s3 hs3_18 hs3_19 hs3_14 hs3_13 hunp2
                  refine ⟨s4, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2
                    (sb_ifPop_empty hs2_15 (sb_seq1 e3 (sb_seq2_1 hs4 (sb_ret (0 : Fin 2) s4)))))) ?_⟩
                  rw [hs2_19, List.length_replicate]; nlinarith
              | some p3 =>
                  obtain ⟨xs, T⟩ := p3
                  have hxt_eq : xt = pairProof xs T := unpackPairProof_sound hunp2
                  have hlen2 : xs.length + T.length ≤ xt.length := by
                    rw [hxt_eq]; simp only [pairProof, List.length_append, SATCertificate.unary_length]; omega
                  have e4 := @sb_unpackPair_some 20 18 19 14 13
                    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    xs T s3 (hs3_18.trans hxt_eq) hs3_19 hs3_14 hs3_13
                  rw [← hxt_eq, ← hs3_18] at e4
                  let s4 := sbUpd (sbUpd (sbUpd s3 18 []) 19 xs) 14 T
                  have hs4_19 : s4 19 = xs := by dsimp only [s4]; rw [sbUpd_ne _ (by decide), sbUpd_self]
                  have hs4_13 : s4 13 = [] := by
                    dsimp only [s4]; (repeat rw [sbUpd_ne _ (by decide)]); exact hs3_13
                  have hs4_0 : s4 0 = [] := by
                    dsimp only [s4, s3, s2, s1]; (repeat rw [sbUpd_ne _ (by decide)]); exact sbUpd_self _ _ _
                  have e5 := sb_revInto (by decide : (19 : Fin 20) ≠ 13) s4
                  let s5 := sbUpd (sbUpd s4 19 []) 13 ((s4 19).reverse ++ s4 13)
                  have hs5_13 : s5 13 = xs.reverse := by
                    dsimp only [s5]; rw [sbUpd_self, hs4_19, hs4_13, List.append_nil]
                  have e6 := sb_revInto (by decide : (13 : Fin 20) ≠ 0) s5
                  let s6 := sbUpd (sbUpd s5 13 []) 0 ((s5 13).reverse ++ s5 0)
                  have hs6_0 : s6 0 = xs := by
                    dsimp only [s6]; rw [sbUpd_self, hs5_13, List.reverse_reverse]
                    have hs5_0 : s5 0 = [] := by
                      dsimp only [s5]; (repeat rw [sbUpd_ne _ (by decide)]); exact hs4_0
                    rw [hs5_0, List.append_nil]
                  have hs6_14 : s6 14 = T := by
                    dsimp only [s6, s5, s4]; (repeat rw [sbUpd_ne _ (by decide)]); exact sbUpd_self _ _ _
                  have hs6_15 : s6 15 = List.replicate m true := by
                    dsimp only [s6, s5, s4, s3]; repeat rw [sbUpd_ne _ (by decide)]
                    rw [sbUpd_self, hs2_19, List.reverse_replicate, hs2_15, List.append_nil]
                  have hs6_clr : ∀ j : Fin 20, j.val ≠ 0 → j.val ≠ 14 → j.val ≠ 15 → s6 j = [] := by
                    intro j hj0 hj14 hj15
                    by_cases hj13 : j.val = 13
                    · have : j = 13 := Fin.ext hj13
                      rw [this]; dsimp only [s6]; rw [sbUpd_ne _ (by decide), sbUpd_self]
                    · by_cases hj19 : j.val = 19
                      · have : j = 19 := Fin.ext hj19
                        rw [this]; dsimp only [s6, s5]; repeat rw [sbUpd_ne _ (by decide)]
                        exact sbUpd_self _ _ _
                      · by_cases hj18 : j.val = 18
                        · have : j = 18 := Fin.ext hj18
                          rw [this]; dsimp only [s6, s5, s4]; repeat rw [sbUpd_ne _ (by decide)]
                          exact sbUpd_self _ _ _
                        · dsimp only [s6, s5, s4, s3, s2, s1]
                          repeat rw [sbUpd_ne _ (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)]
                          exact hst0 j hj0
                  obtain ⟨sf, hsf⟩ := sb_computesTableCore (k := 20) (reg := id) Function.injective_id
                    xs T (List.replicate m true) s6 hs6_0 hs6_14 hs6_15 hs6_clr
                  rw [List.length_replicate] at hsf
                  simp only [computesTableBoolPacket, hunp1, hpu, hunp2]
                  refine ⟨sf, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_ifPop_empty hs2_15
                    (sb_seq1 e3 (sb_seq2_0 e4 (sb_seq1 e5 (sb_seq1 e6 hsf))))))) ?_⟩
                  rw [hs2_19, List.length_replicate, hs3_18, hs4_19, hs5_13, List.length_reverse]
                  have hsum_le : xs.length + T.length + m + 2 ≤ pkt.length + 2 := by omega
                  have hpow_le : (xs.length + T.length + m + 2) ^ 4 ≤ (pkt.length + 2) ^ 4 :=
                    Nat.pow_le_pow_left hsum_le 4
                  have hlin : 6 * pkt.length + 10 + (4 * m + 5 + (1 + (3 * m + 2 +
                      (6 * xt.length + 10 + (3 * xs.length + 2 + (3 * xs.length + 2)))))) ≤
                      5 * (pkt.length + 2) ^ 4 := by
                    nlinarith
                  omega

end PNP.ClockedAlternationPureTables
