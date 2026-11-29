import PNP.ProofAutomatabilityCore
import PNP.EFAutomatabilityBarrier
import PNP.DAGResolutionWidthSize
import PNP.BinarySATCodecBridge
import PNP.DAGResolutionWordCore
import PNP.DAGResolutionVerifier
import PNP.RRefReflectionCore
import PNP.RRefWidthLowerBound

/-!
# Atserias–Müller (2020) Exponential `RREF(F, s)` Resolution Lower Bound

This module formalizes the core Atserias–Müller (2020) exponential general DAG Resolution lower
bound on `RREF(F, s)` (`rref_unsat_size_lower_bound`) and its polynomial-size satisfiability
verifier upper bound (`rref_sat_poly_dagResVerifier`), used by
`PNP.ResolutionAutomatabilityHardness`:

1. **Section 1 (Partial Restrictions, `RREF → REF` Projection & Bit-Mask Counting):**
   Formalizes simultaneous restriction and variable renaming (`restrictRenameProof`) on general
   `DAGResProof`s, the `rrefRestrictToRef` embedding from `rrefCNF F s` into `refCNF F |S|`
   for any `S ⊆ Fin s` containing `s - 1`, and elementary finite `Nat.testBit` variance and
   product-sum lemmas over `Finset.range (2 ^ M)`.
2. **Section 2 (Atserias–Müller 2020 Lemma 10 — Exponential Size Lower Bound for `RREF`):**
   Proves `rref_unsat_size_lower_bound`: for any `n, w ≥ 1`, `24 * n * w ≤ s ≤ 2 ^ n`, and
   unsatisfiable `F : CNF n`, every `DAGResProof (rrefCNF F s)` satisfies
   `4 ^ (w - 1) ≤ 2 * 3 ^ (w - 1) * π.size`. Pairs this with `rref_sat_poly_dagResVerifier`
   from `RRefReflectionCore.rref_sat_upper_bound` and `DAGResolutionVerifier.dagResVerifier_complete_cnf`.
-/

namespace PNP.RRefExponentialLowerBound

open PNP.SATCertificate
open PNP.FiniteSearch (Formula)
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.EFAutomatabilityBarrier
open PNP.DAGResolutionWidthSize
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.BinarySATCodecBridge
open PNP.DAGResolutionWordCore
open PNP.DAGResolutionVerifier
open PNP.RRefReflectionCore
open PNP.RRefWidthLowerBound
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord unpairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le unpairWord_pairWord)

/-! ## Section 1: Simultaneous Restriction-Renaming Proofs and `RREF → REF` Projection -/

section RestrictionAndCounting

/-- Boolean predicate checking whether clause `c` contains a literal satisfied by partial
assignment `ρ : Fin N → Option Bool`. -/
def clauseSat {N : Nat} (ρ : Fin N → Option Bool) (c : Clause N) : Bool :=
  c.any (fun lt => ρ lt.var == some lt.sign)

private theorem clauseSat_eq_true_iff {N : Nat} (ρ : Fin N → Option Bool) (c : Clause N) :
    clauseSat ρ c = true ↔ ∃ lt ∈ c, ρ lt.var = some lt.sign := by
  simp only [clauseSat, List.any_eq_true, beq_iff_eq]

/-- Restrict and rename a single literal under `(ρ, ren)`, dropping literals on variables
already assigned by `ρ`. -/
def restrictLit {N N' : Nat} (ρ : Fin N → Option Bool) (ren : Fin N → Option (Fin N'))
    (lt : Lit N) : Option (Lit N') :=
  match ρ lt.var, ren lt.var with
  | none, some y => some ⟨y, lt.sign⟩
  | _, _ => none

/-- Restrict and rename every surviving literal in clause `c`. -/
def restrictClause {N N' : Nat} (ρ : Fin N → Option Bool) (ren : Fin N → Option (Fin N'))
    (c : Clause N) : Clause N' :=
  c.filterMap (restrictLit ρ ren)

private theorem mem_restrictClause_iff {N N' : Nat} (ρ : Fin N → Option Bool)
    (ren : Fin N → Option (Fin N')) (c : Clause N) (lt' : Lit N') :
    lt' ∈ restrictClause ρ ren c ↔
      ∃ lt ∈ c, ρ lt.var = none ∧ ren lt.var = some lt'.var ∧ lt.sign = lt'.sign := by
  simp only [restrictClause, List.mem_filterMap]
  constructor
  · rintro ⟨lt, hlt, hl⟩
    dsimp only [restrictLit] at hl
    cases hρ : ρ lt.var with
    | some _ => simp [hρ] at hl
    | none =>
        cases hr : ren lt.var with
        | none => simp [hρ, hr] at hl
        | some y =>
            simp only [hρ, hr, Option.some.injEq] at hl
            exact ⟨lt, hlt, hρ, by rw [← hl]; exact hr, by rw [← hl]⟩
  · rintro ⟨lt, hlt, hρ, hr, hs⟩
    refine ⟨lt, hlt, ?_⟩
    dsimp only [restrictLit]
    rw [hρ, hr]
    rcases lt' with ⟨v', s'⟩
    dsimp only at hs
    subst hs
    rfl

private theorem restrictClause_nil {N N' : Nat} (ρ : Fin N → Option Bool)
    (ren : Fin N → Option (Fin N')) :
    restrictClause ρ ren [] = [] := rfl

private theorem clauseSat_nil {N : Nat} (ρ : Fin N → Option Bool) :
    clauseSat ρ [] = false := rfl

private theorem restrictClause_subset {N N' : Nat} (ρ : Fin N → Option Bool)
    (ren : Fin N → Option (Fin N')) {c₁ c₂ : Clause N} (h : ∀ lt ∈ c₁, lt ∈ c₂) :
    ∀ lt' ∈ restrictClause ρ ren c₁, lt' ∈ restrictClause ρ ren c₂ := by
  intro lt' hlt'
  obtain ⟨lt, hlt, hρ, hr, hs⟩ := (mem_restrictClause_iff ρ ren c₁ lt').mp hlt'
  exact (mem_restrictClause_iff ρ ren c₂ lt').mpr ⟨lt, h lt hlt, hρ, hr, hs⟩

private theorem restrictClause_mono_step {N N' : Nat} (ρ : Fin N → Option Bool)
    (ren : Fin N → Option (Fin N')) (x : Fin N) (y : Fin N') (hrx : ren x = some y)
    (bx : Bool) {cL c : Clause N} (h : ∀ lt ∈ cL, lt = ⟨x, bx⟩ ∨ lt ∈ c) :
    ∀ lt' ∈ restrictClause ρ ren cL, lt' = ⟨y, bx⟩ ∨ lt' ∈ restrictClause ρ ren c := by
  intro lt' hlt'
  obtain ⟨lt, hlt, hρ, hr, hs⟩ := (mem_restrictClause_iff ρ ren cL lt').mp hlt'
  rcases h lt hlt with rfl | hinc
  · rw [hrx, Option.some.injEq] at hr
    rcases lt' with ⟨v', s'⟩
    dsimp only at hr hs
    subst hr hs
    exact Or.inl rfl
  · exact Or.inr ((mem_restrictClause_iff ρ ren c lt').mpr ⟨lt, hinc, hρ, hr, hs⟩)

private def rrEmit {N N' : Nat} (ρ : Fin N → Option Bool) (ren : Fin N → Option (Fin N'))
    (_origPrev : List (Clause N)) (mapped : List (Option Nat)) (s : DAGResStep N) :
    DAGResStep N' :=
  let c' := restrictClause ρ ren s.clause
  match s with
  | .axiomClause _ => .axiomClause c'
  | .weaken idx _ =>
      match mapped[idx]? with
      | some (some j) => .weaken j c'
      | _ => .weaken 0 c'
  | .resolve x iL iR _ =>
      match ρ x, ren x with
      | none, some y =>
          match mapped[iL]?, mapped[iR]? with
          | some (some jL), some (some jR) => .resolve y jL jR c'
          | _, _ => .weaken 0 c'
      | some true, _ =>
          match mapped[iR]? with
          | some (some jR) => .weaken jR c'
          | _ => .weaken 0 c'
      | some false, _ =>
          match mapped[iL]? with
          | some (some jL) => .weaken jL c'
          | _ => .weaken 0 c'
      | _, _ => .weaken 0 c'

@[simp] private theorem rrEmit_clause {N N' : Nat} (ρ : Fin N → Option Bool)
    (ren : Fin N → Option (Fin N')) (origPrev : List (Clause N))
    (mapped : List (Option Nat)) (s : DAGResStep N) :
    (rrEmit ρ ren origPrev mapped s).clause = restrictClause ρ ren s.clause := by
  cases s with
  | axiomClause c => rfl
  | weaken idx c =>
      dsimp only [rrEmit]
      cases mapped[idx]? with
      | none => rfl
      | some o => cases o <;> rfl
  | resolve x iL iR c =>
      dsimp only [rrEmit]
      cases ρ x with
      | none =>
          cases ren x with
          | none => rfl
          | some y =>
              cases mapped[iL]? with
              | none => rfl
              | some oL =>
                  cases oL with
                  | none => rfl
                  | some jL =>
                      cases mapped[iR]? with
                      | none => rfl
                      | some oR => cases oR <;> rfl
      | some b =>
          cases b with
          | false =>
              cases mapped[iL]? with
              | none => rfl
              | some oL => cases oL <;> rfl
          | true =>
              cases mapped[iR]? with
              | none => rfl
              | some oR => cases oR <;> rfl

private def rrStepsAux {N N' : Nat} (ρ : Fin N → Option Bool) (ren : Fin N → Option (Fin N')) :
    List (Clause N) → List (Option Nat) → List (DAGResStep N') →
    List (DAGResStep N) → List (DAGResStep N')
  | _, _, acc, [] => acc
  | origPrev, mapped, acc, s :: ss =>
      if clauseSat ρ s.clause then
        rrStepsAux ρ ren (origPrev ++ [s.clause]) (mapped ++ [none]) acc ss
      else
        let newStep := rrEmit ρ ren origPrev mapped s
        rrStepsAux ρ ren (origPrev ++ [s.clause]) (mapped ++ [some acc.length])
          (acc ++ [newStep]) ss

private theorem rrStepsAux_clauses {N N' : Nat} (ρ : Fin N → Option Bool)
    (ren : Fin N → Option (Fin N')) :
    ∀ (origPrev : List (Clause N)) (mapped : List (Option Nat))
      (acc : List (DAGResStep N')) (ss : List (DAGResStep N)),
      (rrStepsAux ρ ren origPrev mapped acc ss).map DAGResStep.clause =
        acc.map DAGResStep.clause ++
          (ss.filter (fun s => !(clauseSat ρ s.clause))).map
            (fun s => restrictClause ρ ren s.clause) := by
  intro origPrev mapped acc ss
  induction ss generalizing origPrev mapped acc with
  | nil => exact (List.append_nil _).symm
  | cons s ss ih =>
      dsimp only [rrStepsAux]
      by_cases hsat : clauseSat ρ s.clause = true
      · simp only [hsat, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.filter_cons, ih]
      · have hsat_f : clauseSat ρ s.clause = false := Bool.eq_false_iff.mpr hsat
        simp only [hsat_f, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.filter_cons,
          List.map_cons]
        rw [ih]
        simp only [List.map_append, List.map_cons, List.map_nil, rrEmit_clause, List.append_assoc,
          List.cons_append, List.nil_append]

private def RRInv {N N' : Nat} (ρ : Fin N → Option Bool) (ren : Fin N → Option (Fin N'))
    (origPrev : List (Clause N)) (mapped : List (Option Nat))
    (acc : List (DAGResStep N')) : Prop :=
  mapped.length = origPrev.length ∧
  ∀ i (hi : i < origPrev.length),
    match mapped[i]? with
    | some none => clauseSat ρ origPrev[i] = true
    | some (some j) =>
        j < acc.length ∧ clauseSat ρ origPrev[i] = false ∧
        (acc[j]?.map DAGResStep.clause) = some (restrictClause ρ ren origPrev[i])
    | none => False

private theorem rrEmit_valid {N N' : Nat} {cnf : CNF N} {cnf' : CNF N'}
    (ρ : Fin N → Option Bool) (ren : Fin N → Option (Fin N'))
    (htot : ∀ x, ρ x = none → (ren x).isSome = true)
    (hax : ∀ c ∈ cnf, clauseSat ρ c = true ∨ restrictClause ρ ren c ∈ cnf')
    {origPrev : List (Clause N)} {mapped : List (Option Nat)} {acc : List (DAGResStep N')}
    {s : DAGResStep N}
    (hinv : RRInv ρ ren origPrev mapped acc)
    (hs : s.isValid cnf origPrev = true)
    (hnsat : clauseSat ρ s.clause = false) :
    (rrEmit ρ ren origPrev mapped s).isValid cnf' (acc.map DAGResStep.clause) = true := by
  let accP := acc.map DAGResStep.clause
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hs
      rcases hax c hc with hsat | hmem
      · dsimp only [DAGResStep.clause] at hnsat
        rw [hsat] at hnsat; cases hnsat
      · exact decide_eq_true hmem
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hs
      rcases hget : origPrev[idx]? with _ | c₀
      · rw [hget] at hs; cases hs
      · rw [hget] at hs
        have hlt : idx < origPrev.length := (List.getElem?_eq_some_iff.mp hget).1
        have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt0 =>
          of_decide_eq_true (List.all_eq_true.mp hs lt hlt0)
        have hc₀_eq : origPrev[idx] = c₀ := (List.getElem?_eq_some_iff.mp hget).2
        have hi := hinv.2 idx hlt
        rw [hc₀_eq] at hi
        rcases hm : mapped[idx]? with _ | o
        · rw [hm] at hi; cases hi
        · rw [hm] at hi
          rcases o with _ | j
          · exfalso
            obtain ⟨lt, hlt0, hρ⟩ := (clauseSat_eq_true_iff ρ c₀).mp hi
            have hsatc : clauseSat ρ c = true :=
              (clauseSat_eq_true_iff ρ c).mpr ⟨lt, hsub lt hlt0, hρ⟩
            dsimp only [DAGResStep.clause] at hnsat
            rw [hsatc] at hnsat; cases hnsat
          · obtain ⟨_, _, hacc⟩ := hi
            dsimp only [rrEmit]
            rw [hm]
            dsimp only [DAGResStep.isValid]
            rw [List.getElem?_map, hacc]
            exact List.all_eq_true.mpr fun lt' hlt' =>
              decide_eq_true (restrictClause_subset ρ ren hsub lt' hlt')
  | resolve x iL iR c =>
      dsimp only [DAGResStep.isValid] at hs
      rcases hL : origPrev[iL]? with _ | cL
      · rw [hL] at hs; cases hs
      · rcases hR : origPrev[iR]? with _ | cR
        · rw [hL, hR] at hs; cases hs
        · rw [hL, hR] at hs
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            Bool.or_eq_true] at hs
          rcases hs with ⟨⟨⟨hpL, hpR⟩, hsubL⟩, hsubR⟩
          have hltL : iL < origPrev.length := (List.getElem?_eq_some_iff.mp hL).1
          have hltR : iR < origPrev.length := (List.getElem?_eq_some_iff.mp hR).1
          have hcL_eq : origPrev[iL] = cL := (List.getElem?_eq_some_iff.mp hL).2
          have hcR_eq : origPrev[iR] = cR := (List.getElem?_eq_some_iff.mp hR).2
          have hiL := hinv.2 iL hltL; rw [hcL_eq] at hiL
          have hiR := hinv.2 iR hltR; rw [hcR_eq] at hiR
          dsimp only [DAGResStep.clause] at hnsat
          rcases hρx : ρ x with _ | bx
          · have hren_some : (ren x).isSome = true := htot x hρx
            obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hren_some
            have hnSatL : clauseSat ρ cL = false := Bool.eq_false_iff.mpr fun ht => by
              obtain ⟨lt, hlt, hρ⟩ := (clauseSat_eq_true_iff ρ cL).mp ht
              rcases hsubL lt hlt with rfl | hinc
              · simp [hρx] at hρ
              · have hsc : clauseSat ρ c = true :=
                  (clauseSat_eq_true_iff ρ c).mpr ⟨lt, hinc, hρ⟩
                rw [hsc] at hnsat; cases hnsat
            have hnSatR : clauseSat ρ cR = false := Bool.eq_false_iff.mpr fun ht => by
              obtain ⟨lt, hlt, hρ⟩ := (clauseSat_eq_true_iff ρ cR).mp ht
              rcases hsubR lt hlt with rfl | hinc
              · simp [hρx] at hρ
              · have hsc : clauseSat ρ c = true :=
                  (clauseSat_eq_true_iff ρ c).mpr ⟨lt, hinc, hρ⟩
                rw [hsc] at hnsat; cases hnsat
            rcases hmL : mapped[iL]? with _ | oL <;> [ (rw [hmL] at hiL; cases hiL); skip ]
            rcases oL with _ | jL
            · rw [hmL] at hiL; rw [hiL] at hnSatL; cases hnSatL
            · rcases hmR : mapped[iR]? with _ | oR <;> [ (rw [hmR] at hiR; cases hiR); skip ]
              rcases oR with _ | jR
              · rw [hmR] at hiR; rw [hiR] at hnSatR; cases hnSatR
              · rw [hmL] at hiL; rw [hmR] at hiR
                obtain ⟨_, _, haccL⟩ := hiL
                obtain ⟨_, _, haccR⟩ := hiR
                dsimp only [rrEmit]
                rw [hρx, hy, hmL, hmR]
                dsimp only [DAGResStep.isValid]
                rw [List.getElem?_map, List.getElem?_map, haccL, haccR]
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true]
                refine ⟨⟨⟨(mem_restrictClause_iff ρ ren cL ⟨y, true⟩).mpr
                      ⟨⟨x, true⟩, hpL, hρx, hy, rfl⟩,
                    (mem_restrictClause_iff ρ ren cR ⟨y, false⟩).mpr
                      ⟨⟨x, false⟩, hpR, hρx, hy, rfl⟩⟩, ?_⟩, ?_⟩
                · exact restrictClause_mono_step ρ ren x y hy true hsubL
                · exact restrictClause_mono_step ρ ren x y hy false hsubR
          · cases bx with
            | false =>
                have hnSatL : clauseSat ρ cL = false := Bool.eq_false_iff.mpr fun ht => by
                  obtain ⟨lt, hlt, hρ⟩ := (clauseSat_eq_true_iff ρ cL).mp ht
                  rcases hsubL lt hlt with rfl | hinc
                  · simp [hρx] at hρ
                  · have hsc : clauseSat ρ c = true :=
                      (clauseSat_eq_true_iff ρ c).mpr ⟨lt, hinc, hρ⟩
                    rw [hsc] at hnsat; cases hnsat
                rcases hmL : mapped[iL]? with _ | oL <;> [ (rw [hmL] at hiL; cases hiL); skip ]
                rcases oL with _ | jL
                · rw [hmL] at hiL; rw [hiL] at hnSatL; cases hnSatL
                · rw [hmL] at hiL
                  obtain ⟨_, _, haccL⟩ := hiL
                  dsimp only [rrEmit]
                  rw [hρx, hmL]
                  dsimp only [DAGResStep.isValid]
                  rw [List.getElem?_map, haccL]
                  exact List.all_eq_true.mpr fun lt' hlt' => decide_eq_true (by
                    obtain ⟨lt, hlt, hρ, hr, hs'⟩ := (mem_restrictClause_iff ρ ren cL lt').mp hlt'
                    rcases hsubL lt hlt with rfl | hinc
                    · simp [hρx] at hρ
                    · exact (mem_restrictClause_iff ρ ren c lt').mpr ⟨lt, hinc, hρ, hr, hs'⟩)
            | true =>
                have hnSatR : clauseSat ρ cR = false := Bool.eq_false_iff.mpr fun ht => by
                  obtain ⟨lt, hlt, hρ⟩ := (clauseSat_eq_true_iff ρ cR).mp ht
                  rcases hsubR lt hlt with rfl | hinc
                  · simp [hρx] at hρ
                  · have hsc : clauseSat ρ c = true :=
                      (clauseSat_eq_true_iff ρ c).mpr ⟨lt, hinc, hρ⟩
                    rw [hsc] at hnsat; cases hnsat
                rcases hmR : mapped[iR]? with _ | oR <;> [ (rw [hmR] at hiR; cases hiR); skip ]
                rcases oR with _ | jR
                · rw [hmR] at hiR; rw [hiR] at hnSatR; cases hnSatR
                · rw [hmR] at hiR
                  obtain ⟨_, _, haccR⟩ := hiR
                  dsimp only [rrEmit]
                  rw [hρx, hmR]
                  dsimp only [DAGResStep.isValid]
                  rw [List.getElem?_map, haccR]
                  exact List.all_eq_true.mpr fun lt' hlt' => decide_eq_true (by
                    obtain ⟨lt, hlt, hρ, hr, hs'⟩ := (mem_restrictClause_iff ρ ren cR lt').mp hlt'
                    rcases hsubR lt hlt with rfl | hinc
                    · simp [hρx] at hρ
                    · exact (mem_restrictClause_iff ρ ren c lt').mpr ⟨lt, hinc, hρ, hr, hs'⟩)

private theorem rr_dagStepsValid_append {N : Nat} (cnf : CNF N) :
    ∀ (prev : List (Clause N)) (a b : List (DAGResStep N)),
      dagStepsValid cnf prev (a ++ b) =
        (dagStepsValid cnf prev a && dagStepsValid cnf (prev ++ a.map DAGResStep.clause) b)
  | prev, [], b => by simp [dagStepsValid]
  | prev, st :: as, b => by
      simp only [List.cons_append, List.map_cons, dagStepsValid, Bool.and_assoc]
      rw [rr_dagStepsValid_append cnf (prev ++ [st.clause]) as b, List.append_assoc]
      rfl

private theorem rrStepsAux_valid {N N' : Nat} {cnf : CNF N} {cnf' : CNF N'}
    (ρ : Fin N → Option Bool) (ren : Fin N → Option (Fin N'))
    (htot : ∀ x, ρ x = none → (ren x).isSome = true)
    (hax : ∀ c ∈ cnf, clauseSat ρ c = true ∨ restrictClause ρ ren c ∈ cnf') :
    ∀ (ss : List (DAGResStep N)) (origPrev : List (Clause N)) (mapped : List (Option Nat))
      (acc : List (DAGResStep N')),
      RRInv ρ ren origPrev mapped acc →
      dagStepsValid cnf' [] acc = true →
      dagStepsValid cnf origPrev ss = true →
      dagStepsValid cnf' [] (rrStepsAux ρ ren origPrev mapped acc ss) = true := by
  intro ss
  induction ss with
  | nil => intro _ _ _ _ hacc _; exact hacc
  | cons s ss ih =>
      intro origPrev mapped acc hinv hacc hss
      simp only [dagStepsValid, Bool.and_eq_true] at hss
      dsimp only [rrStepsAux]
      cases hsat : clauseSat ρ s.clause
      · let newStep := rrEmit ρ ren origPrev mapped s
        have hsv := rrEmit_valid ρ ren htot hax hinv hss.1 hsat
        have hacc' : dagStepsValid cnf' [] (acc ++ [newStep]) = true := by
          rw [rr_dagStepsValid_append, List.nil_append, Bool.and_eq_true]
          exact ⟨hacc, by dsimp only [dagStepsValid]; rw [hsv]; rfl⟩
        refine ih (origPrev ++ [s.clause]) (mapped ++ [some acc.length]) (acc ++ [newStep])
          ?_ hacc' hss.2
        refine ⟨by rw [List.length_append, List.length_append, List.length_singleton,
          List.length_singleton, hinv.1], fun i hi => ?_⟩
        rw [List.length_append, List.length_singleton] at hi
        let orig' := origPrev ++ [s.clause]
        let map' := mapped ++ [some acc.length]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · have hp_i : orig'[i] = origPrev[i] := List.getElem_append_left hlt
          have hm_i : map'[i]? = mapped[i]? := List.getElem?_append_left (by rw [hinv.1]; exact hlt)
          change (match map'[i]? with
            | some none => clauseSat ρ orig'[i] = true
            | some (some j) => _ | none => False)
          rw [hm_i, hp_i]
          have hi0 := hinv.2 i hlt
          rcases hm0 : mapped[i]? with _ | o <;> [ (rw [hm0] at hi0; cases hi0); skip ]
          rw [hm0] at hi0
          rcases o with _ | j
          · exact hi0
          · obtain ⟨hj, hns, hacc_j⟩ := hi0
            refine ⟨by rw [List.length_append, List.length_singleton]; omega, hns, ?_⟩
            rw [List.getElem?_append_left hj]; exact hacc_j
        · subst heq
          have hm_i : map'[origPrev.length]? = some (some acc.length) := by
            dsimp only [map']
            rw [List.getElem?_append_right (by rw [hinv.1]), hinv.1, Nat.sub_self]; rfl
          have hp_i : orig'[origPrev.length] = s.clause := by
            dsimp only [orig']
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
          change (match map'[origPrev.length]? with
            | some none => clauseSat ρ orig'[origPrev.length] = true
            | some (some j) => _ | none => False)
          rw [hm_i, hp_i]
          refine ⟨by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _,
            hsat, ?_⟩
          rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
          dsimp only [List.getElem?_cons_zero, Option.map_some, newStep]
          exact congrArg some (rrEmit_clause ρ ren origPrev mapped s)
      · refine ih (origPrev ++ [s.clause]) (mapped ++ [none]) acc ?_ hacc hss.2
        refine ⟨by rw [List.length_append, List.length_append, List.length_singleton,
          List.length_singleton, hinv.1], fun i hi => ?_⟩
        rw [List.length_append, List.length_singleton] at hi
        let orig' := origPrev ++ [s.clause]
        let map' := mapped ++ [none]
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · have hp_i : orig'[i] = origPrev[i] := List.getElem_append_left hlt
          have hm_i : map'[i]? = mapped[i]? := List.getElem?_append_left (by rw [hinv.1]; exact hlt)
          change (match map'[i]? with
            | some none => clauseSat ρ orig'[i] = true
            | some (some j) => _ | none => False)
          rw [hm_i, hp_i]; exact hinv.2 i hlt
        · subst heq
          have hm_i : map'[origPrev.length]? = some none := by
            dsimp only [map']
            rw [List.getElem?_append_right (by rw [hinv.1]), hinv.1, Nat.sub_self]; rfl
          have hp_i : orig'[origPrev.length] = s.clause := by
            dsimp only [orig']
            rw [List.getElem_append_right (Nat.le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
          change (match map'[origPrev.length]? with
            | some none => clauseSat ρ orig'[origPrev.length] = true
            | some (some j) => _ | none => False)
          rw [hm_i, hp_i]; exact hsat

/-- Construct a `DAGResProof cnf'` from `π : DAGResProof cnf` under simultaneous partial
assignment `ρ` and renaming `ren`, preserving size `≤ π.size` and projecting clauses. -/
def restrictRenameProof {N N' : Nat} {cnf : CNF N} {cnf' : CNF N'}
    (ρ : Fin N → Option Bool) (ren : Fin N → Option (Fin N'))
    (htot : ∀ x, ρ x = none → (ren x).isSome = true)
    (hax : ∀ c ∈ cnf, clauseSat ρ c = true ∨ restrictClause ρ ren c ∈ cnf')
    (π : DAGResProof cnf) :
    { π' : DAGResProof cnf' // π'.size ≤ π.size ∧
      ∀ st' ∈ π'.steps, ∃ st ∈ π.steps,
        clauseSat ρ st.clause = false ∧ st'.clause = restrictClause ρ ren st.clause } := by
  let outSteps := rrStepsAux ρ ren [] [] [] π.steps
  have hcl : outSteps.map DAGResStep.clause =
      (π.steps.filter (fun s => !(clauseSat ρ s.clause))).map
        (fun s => restrictClause ρ ren s.clause) :=
    rrStepsAux_clauses ρ ren [] [] [] π.steps
  have hvalid : dagStepsValid cnf' [] outSteps = true :=
    rrStepsAux_valid ρ ren htot hax π.steps [] [] [] ⟨rfl, fun _ hi => by cases hi⟩ rfl π.valid
  have hlast_mem : π.steps.getLast π.nonempty ∈
      π.steps.filter (fun s => !(clauseSat ρ s.clause)) :=
    List.mem_filter.mpr ⟨List.getLast_mem π.nonempty,
      by rw [π.last_nil]; rfl⟩
  have hne : outSteps ≠ [] := by
    intro hemp
    have hmap := congrArg (List.map DAGResStep.clause) hemp
    rw [hcl, List.map_nil] at hmap
    have hm : restrictClause ρ ren (π.steps.getLast π.nonempty).clause ∈
        (π.steps.filter (fun s => !(clauseSat ρ s.clause))).map
          (fun s => restrictClause ρ ren s.clause) :=
      List.mem_map.mpr ⟨π.steps.getLast π.nonempty, hlast_mem, rfl⟩
    rw [hmap] at hm; cases hm
  have hlast : (outSteps.getLast hne).clause = [] := by
    let fl := π.steps.filter (fun s => !(clauseSat ρ s.clause))
    have hfl_ne : fl ≠ [] := List.ne_nil_of_mem hlast_mem
    have hfl_last : fl.getLast hfl_ne = π.steps.getLast π.nonempty := by
      have h_eq : ∀ (xs : List (DAGResStep N)) (p : DAGResStep N → Bool) (hne' : xs ≠ [])
          (hp : p (xs.getLast hne') = true) (hf : xs.filter p ≠ []),
          (xs.filter p).getLast hf = xs.getLast hne' := by
        intro xs p
        induction xs with
        | nil => intro hne' _ _; exact False.elim (hne' rfl)
        | cons y ys ih =>
            intro hne' hp hf
            cases ys with
            | nil =>
                have hpy : p y = true := hp
                have hfilt : [y].filter p = [y] := by
                  simp only [List.filter_cons, List.filter_nil, hpy, ↓reduceIte]
                have hf1 : [y] ≠ [] := List.cons_ne_nil _ _
                calc ([y].filter p).getLast hf = [y].getLast hf1 := by congr 1
                  _ = y := rfl
            | cons z zs =>
                have hne'' : z :: zs ≠ [] := List.cons_ne_nil _ _
                have hp' : p ((z :: zs).getLast hne'') = true := by
                  rwa [← List.getLast_cons hne'']
                have hmem' : (z :: zs).getLast hne'' ∈ (z :: zs).filter p :=
                  List.mem_filter.mpr ⟨List.getLast_mem hne'', hp'⟩
                have hf' : (z :: zs).filter p ≠ [] := List.ne_nil_of_mem hmem'
                have ih' := ih hne'' hp' hf'
                rw [List.getLast_cons hne'']
                cases hpy : p y
                · have hfilt : (y :: z :: zs).filter p = (z :: zs).filter p := by
                    simp only [List.filter_cons, hpy, Bool.false_eq_true, ↓reduceIte]
                  calc ((y :: z :: zs).filter p).getLast hf =
                      ((z :: zs).filter p).getLast hf' := by congr 1
                    _ = (z :: zs).getLast hne'' := ih'
                · have hfilt : (y :: z :: zs).filter p = y :: (z :: zs).filter p := by
                    simp only [List.filter_cons, hpy, ↓reduceIte]
                  calc ((y :: z :: zs).filter p).getLast hf =
                      (y :: (z :: zs).filter p).getLast (List.cons_ne_nil _ _) := by congr 1
                    _ = ((z :: zs).filter p).getLast hf' := List.getLast_cons hf'
                    _ = (z :: zs).getLast hne'' := ih'
      exact h_eq π.steps _ π.nonempty (by rw [π.last_nil]; rfl) hfl_ne
    have hmap_ne : fl.map (fun s : DAGResStep N => restrictClause ρ ren s.clause) ≠ [] :=
      mt (List.map_eq_nil_iff (f := fun s : DAGResStep N => restrictClause ρ ren s.clause)).mp hfl_ne
    have hout_map_ne : outSteps.map DAGResStep.clause ≠ [] :=
      mt (List.map_eq_nil_iff (f := DAGResStep.clause)).mp hne
    have hgl : (outSteps.map DAGResStep.clause).getLast hout_map_ne =
        (outSteps.getLast hne).clause :=
      List.getLast_map (l := outSteps) (f := DAGResStep.clause) hout_map_ne
    have hgr : (fl.map (fun s => restrictClause ρ ren s.clause)).getLast hmap_ne =
        restrictClause ρ ren (DAGResStep.clause (fl.getLast hfl_ne)) :=
      List.getLast_map (l := fl)
        (f := fun s : DAGResStep N => restrictClause ρ ren s.clause) hmap_ne
    have heq_l : (outSteps.map DAGResStep.clause).getLast hout_map_ne =
        (fl.map (fun s => restrictClause ρ ren s.clause)).getLast hmap_ne := by
      congr 1
    rw [hgl, hgr, hfl_last, π.last_nil, restrictClause_nil] at heq_l
    exact heq_l
  have hlen : outSteps.length ≤ π.steps.length := by
    have h1 := congrArg List.length hcl
    simp only [List.length_map] at h1
    rw [h1]
    exact List.length_filter_le _ _
  refine ⟨⟨outSteps, hvalid, hne, hlast⟩, hlen, fun st' hst' => ?_⟩
  have hcmem : st'.clause ∈ outSteps.map DAGResStep.clause := List.mem_map.mpr ⟨st', hst', rfl⟩
  rw [hcl] at hcmem
  obtain ⟨st, hst_f, heq_c⟩ := List.mem_map.mp hcmem
  obtain ⟨hst, hns⟩ := List.mem_filter.mp hst_f
  exact ⟨st, hst, Bool.eq_false_iff.mpr (fun ht => by simp [ht] at hns), heq_c.symm⟩

private theorem invEmb_e {s' s : Nat} (e : Fin s' ↪o Fin s) (u' : Fin s') :
    (List.finRange s').find? (fun k => decide (e k = e u')) = some u' := by
  have hnd : (List.finRange s').Nodup := List.nodup_finRange s'
  rcases hfd : (List.finRange s').find? (fun k => decide (e k = e u')) with _ | k
  · exfalso
    have hnone := List.find?_eq_none.mp hfd u' (List.mem_finRange u')
    simp at hnone
  · have hpred := List.find?_some hfd
    simp only [decide_eq_true_eq] at hpred
    exact congrArg some (e.inj' hpred)

private theorem e_invEmb {s' s : Nat} (e : Fin s' ↪o Fin s) {u : Fin s} {u' : Fin s'}
    (h : (List.finRange s').find? (fun k => decide (e k = u)) = some u') :
    e u' = u := by
  have hpred := List.find?_some h
  simp only [decide_eq_true_eq] at hpred
  exact hpred

private theorem invEmb_none_of_not_mem {s' s : Nat} (e : Fin s' ↪o Fin s) {u : Fin s}
    (h : ∀ u' : Fin s', e u' ≠ u) :
    (List.finRange s').find? (fun k => decide (e k = u)) = none := by
  apply List.find?_eq_none.mpr
  intro k _
  simp [h k]

private noncomputable def rrefEmb {s : Nat} (S : Finset (Fin s)) :
    Fin S.card ↪o Fin s :=
  S.orderEmbOfFin rfl

private theorem rrefEmb_mem {s : Nat} (S : Finset (Fin s)) (u' : Fin S.card) :
    rrefEmb S u' ∈ S :=
  Finset.orderEmbOfFin_mem S rfl u'

private theorem rrefEmb_last {s : Nat} (hs : 0 < s) (S : Finset (Fin s))
    (hlast : (⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : Fin s) ∈ S) (hpos : 0 < S.card) :
    rrefEmb S ⟨S.card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ =
      ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ := by
  have hmem : (⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : Fin s) ∈
      Set.range (rrefEmb S) := by
    rw [rrefEmb, Finset.range_orderEmbOfFin]
    exact hlast
  obtain ⟨k, hk⟩ := hmem
  by_cases heq : k = ⟨S.card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩
  · rwa [← heq]
  · exfalso
    have hkne : k.val ≠ S.card - 1 := fun hv => heq (Fin.ext hv)
    have hk_lt : k.val < S.card - 1 := by have := k.isLt; omega
    have hlt : k < ⟨S.card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := Fin.lt_def.mpr hk_lt
    have hlt_e := (rrefEmb S).lt_iff_lt.mpr hlt
    have hk_v : (rrefEmb S k).val = s - 1 := congrArg Fin.val hk
    have hlt_s := (rrefEmb S ⟨S.card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩).isLt
    have hlt_v : (rrefEmb S k).val < (rrefEmb S ⟨S.card - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩).val :=
      Fin.lt_def.mp hlt_e
    omega

private noncomputable def invS {s : Nat} (S : Finset (Fin s)) (u : Fin s) : Option (Fin S.card) :=
  (List.finRange S.card).find? (fun k => decide (rrefEmb S k = u))

private theorem invS_mem_iff {s : Nat} (S : Finset (Fin s)) (u : Fin s) :
    (invS S u).isSome = true ↔ u ∈ S := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp h
    rw [← e_invEmb (rrefEmb S) hk]
    exact rrefEmb_mem S k
  · intro hu
    have hrange : u ∈ Set.range (rrefEmb S) := by
      rw [rrefEmb, Finset.range_orderEmbOfFin]; exact hu
    obtain ⟨k, rfl⟩ := hrange
    rw [invS, invEmb_e]; rfl

private theorem invS_emb {s : Nat} (S : Finset (Fin s)) (k : Fin S.card) :
    invS S (rrefEmb S k) = some k :=
  invEmb_e (rrefEmb S) k

private theorem emb_invS {s : Nat} (S : Finset (Fin s)) {u : Fin s} {k : Fin S.card}
    (h : invS S u = some k) : rrefEmb S k = u :=
  e_invEmb (rrefEmb S) h

private def symToRef {n m s' : Nat} : RRefSym n m s' → Option (Fin (refVarCount n m s'))
  | .d u i b => some (refVarD u i b)
  | .v u i => some (refVarV u i)
  | .ax u j => some (refVarI u j)
  | .l u v => some (refVarL u v)
  | .r u v => some (refVarR u v)
  | .p _ => none

private theorem liftRefVar_symToRef {n m s' : Nat} (sym : RRefSym n m s') {v : Fin (refVarCount n m s')}
    (h : symToRef sym = some v) :
    liftRefVar v = encodeRRefSym sym := by
  cases sym with
  | d u i b => cases h; rfl
  | v u i => cases h; rfl
  | ax u j => cases h; rfl
  | l u v' => cases h; rfl
  | r u v' => cases h; rfl
  | p u => cases h

private noncomputable def rrefRho {n m s : Nat} (S : Finset (Fin s))
    (σ : Fin (rrefVarCount n m s) → Bool) (x : Fin (rrefVarCount n m s)) : Option Bool :=
  match decodeRRefSym x with
  | .p u => some (decide (u ∈ S))
  | .d u _ _ => if u ∈ S then none else some (σ x)
  | .v u _ => if u ∈ S then none else some (σ x)
  | .ax u _ => if u ∈ S then none else some (σ x)
  | .l u v =>
      if u ∈ S then
        if hv0 : v.val = 0 then none
        else if (⟨v.val - 1, by omega⟩ : Fin s) ∈ S then none else some false
      else some (σ x)
  | .r u v =>
      if u ∈ S then
        if hv0 : v.val = 0 then none
        else if (⟨v.val - 1, by omega⟩ : Fin s) ∈ S then none else some false
      else some (σ x)

private noncomputable def rrefRen {n m s : Nat} (S : Finset (Fin s))
    (x : Fin (rrefVarCount n m s)) : Option (Fin (refVarCount n m S.card)) :=
  match decodeRRefSym x with
  | .p _ => none
  | .d u i b => (invS S u).map fun u' => refVarD u' i b
  | .v u i => (invS S u).map fun u' => refVarV u' i
  | .ax u j => (invS S u).map fun u' => refVarI u' j
  | .l u v =>
      match invS S u with
      | none => none
      | some u' =>
          if hv0 : v.val = 0 then some (refVarL u' 0)
          else (invS S ⟨v.val - 1, by omega⟩).map fun v' => refVarL u' ⟨v'.val + 1, by omega⟩
  | .r u v =>
      match invS S u with
      | none => none
      | some u' =>
          if hv0 : v.val = 0 then some (refVarR u' 0)
          else (invS S ⟨v.val - 1, by omega⟩).map fun v' => refVarR u' ⟨v'.val + 1, by omega⟩

private theorem rrefRho_tot {n m s : Nat} (S : Finset (Fin s))
    (σ : Fin (rrefVarCount n m s) → Bool) (x : Fin (rrefVarCount n m s))
    (h : rrefRho S σ x = none) : (rrefRen S x).isSome = true := by
  cases hsym : decodeRRefSym x with
  | p u =>
      simp only [rrefRho, hsym] at h
      cases h
  | d u i b =>
      simp only [rrefRho, rrefRen, hsym] at h ⊢
      by_cases hu : u ∈ S
      · obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
        simp [hu']
      · simp [hu] at h
  | v u i =>
      simp only [rrefRho, rrefRen, hsym] at h ⊢
      by_cases hu : u ∈ S
      · obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
        simp [hu']
      · simp [hu] at h
  | ax u j =>
      simp only [rrefRho, rrefRen, hsym] at h ⊢
      by_cases hu : u ∈ S
      · obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
        simp [hu']
      · simp [hu] at h
  | l u v =>
      simp only [rrefRho, rrefRen, hsym] at h ⊢
      by_cases hu : u ∈ S
      · obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
        by_cases hv0 : v.val = 0
        · simp [hu', hv0]
        · by_cases hv1 : (⟨v.val - 1, by omega⟩ : Fin s) ∈ S
          · obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S _).mpr hv1)
            simp [hu', hv0, hv']
          · simp [hu, hv0, hv1] at h
      · simp [hu] at h
  | r u v =>
      simp only [rrefRho, rrefRen, hsym] at h ⊢
      by_cases hu : u ∈ S
      · obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
        by_cases hv0 : v.val = 0
        · simp [hu', hv0]
        · by_cases hv1 : (⟨v.val - 1, by omega⟩ : Fin s) ∈ S
          · obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S _).mpr hv1)
            simp [hu', hv0, hv']
          · simp [hu, hv0, hv1] at h
      · simp [hu] at h

private theorem rrefMention_of_ren {n m s : Nat} (S : Finset (Fin s))
    {x : Fin (rrefVarCount n m s)} {y : Fin (refVarCount n m S.card)}
    (h : rrefRen S x = some y) :
    rrefEmb S (refMentionIndex y) = rrefMentionIndex x := by
  dsimp only [rrefRen] at h
  dsimp only [rrefMentionIndex, RRefSym.idx]
  cases hsym : decodeRRefSym x with
  | p u => rw [hsym] at h; cases h
  | d u i b =>
      rw [hsym] at h
      obtain ⟨u', hu', hy⟩ := Option.map_eq_some_iff.mp h
      subst hy
      rw [refMentionIndex_refVarD, emb_invS S hu']
  | v u i =>
      rw [hsym] at h
      obtain ⟨u', hu', hy⟩ := Option.map_eq_some_iff.mp h
      subst hy
      rw [refMentionIndex_refVarV, emb_invS S hu']
  | ax u j =>
      rw [hsym] at h
      obtain ⟨u', hu', hy⟩ := Option.map_eq_some_iff.mp h
      subst hy
      rw [refMentionIndex_refVarI, emb_invS S hu']
  | l u v =>
      rw [hsym] at h
      rcases hu' : invS S u with _ | u'
      · simp [hu'] at h
      · simp only [hu'] at h
        split_ifs at h with hv0
        · rw [← Option.some.inj h, refMentionIndex_refVarL, emb_invS S hu']
        · obtain ⟨v', _, hy⟩ := Option.map_eq_some_iff.mp h
          subst hy
          rw [refMentionIndex_refVarL, emb_invS S hu']
  | r u v =>
      rw [hsym] at h
      rcases hu' : invS S u with _ | u'
      · simp [hu'] at h
      · simp only [hu'] at h
        split_ifs at h with hv0
        · rw [← Option.some.inj h, refMentionIndex_refVarR, emb_invS S hu']
        · obtain ⟨v', _, hy⟩ := Option.map_eq_some_iff.mp h
          subst hy
          rw [refMentionIndex_refVarR, emb_invS S hu']

private theorem rrefRho_p_true {n m s : Nat} (S : Finset (Fin s))
    (σ : Fin (rrefVarCount n m s) → Bool) (u : Fin s) :
    rrefRho S σ (rrefVarP u) = some (decide (u ∈ S)) := by
  dsimp only [rrefRho]
  have hsym : decodeRRefSym (n := n) (m := m) (s := s) (rrefVarP u) = .p u :=
    decodeRRefSym_encodeRRefSym (.p u)
  rw [hsym]

private theorem rrefLit_eval_d {n m s : Nat} (S : Finset (Fin s))
    (σ : Fin (rrefVarCount n m s) → Bool) {u : Fin s} (hu : u ∈ S)
    (i : Fin n) (b : Bool) (sign : Bool) :
    restrictLit (rrefRho S σ) (rrefRen S) ⟨rrefVarD u i b, sign⟩ =
      (invS S u).map fun u' => ⟨refVarD u' i b, sign⟩ := by
  dsimp only [restrictLit, rrefRho, rrefRen]
  have hsym : decodeRRefSym (n := n) (m := m) (s := s) (rrefVarD u i b) = .d u i b :=
    decodeRRefSym_encodeRRefSym (.d u i b)
  simp only [hsym, hu, ↓reduceIte]
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
  simp [hu']

private theorem rrefLit_eval_v {n m s : Nat} (S : Finset (Fin s))
    (σ : Fin (rrefVarCount n m s) → Bool) {u : Fin s} (hu : u ∈ S)
    (i : Fin (n + 1)) (sign : Bool) :
    restrictLit (rrefRho S σ) (rrefRen S) ⟨rrefVarV u i, sign⟩ =
      (invS S u).map fun u' => ⟨refVarV u' i, sign⟩ := by
  dsimp only [restrictLit, rrefRho, rrefRen]
  have hsym : decodeRRefSym (n := n) (m := m) (s := s) (rrefVarV u i) = .v u i :=
    decodeRRefSym_encodeRRefSym (.v u i)
  simp only [hsym, hu, ↓reduceIte]
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
  simp [hu']

private theorem rrefLit_eval_i {n m s : Nat} (S : Finset (Fin s))
    (σ : Fin (rrefVarCount n m s) → Bool) {u : Fin s} (hu : u ∈ S)
    (j : Fin (m + 1)) (sign : Bool) :
    restrictLit (rrefRho S σ) (rrefRen S) ⟨rrefVarI u j, sign⟩ =
      (invS S u).map fun u' => ⟨refVarI u' j, sign⟩ := by
  dsimp only [restrictLit, rrefRho, rrefRen]
  have hsym : decodeRRefSym (n := n) (m := m) (s := s) (rrefVarI u j) = .ax u j :=
    decodeRRefSym_encodeRRefSym (.ax u j)
  simp only [hsym, hu, ↓reduceIte]
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
  simp [hu']

private theorem rrefLit_eval_l0 {n m s : Nat} (S : Finset (Fin s))
    (σ : Fin (rrefVarCount n m s) → Bool) {u : Fin s} (hu : u ∈ S) (sign : Bool) :
    restrictLit (rrefRho S σ) (rrefRen S) ⟨rrefVarL u 0, sign⟩ =
      (invS S u).map fun u' => ⟨refVarL u' 0, sign⟩ := by
  dsimp only [restrictLit, rrefRho, rrefRen]
  have hsym : decodeRRefSym (n := n) (m := m) (s := s) (rrefVarL u 0) = .l u 0 :=
    decodeRRefSym_encodeRRefSym (.l u 0)
  rw [hsym]
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
  simp [hu, hu']

private theorem rrefLit_eval_r0 {n m s : Nat} (S : Finset (Fin s))
    (σ : Fin (rrefVarCount n m s) → Bool) {u : Fin s} (hu : u ∈ S) (sign : Bool) :
    restrictLit (rrefRho S σ) (rrefRen S) ⟨rrefVarR u 0, sign⟩ =
      (invS S u).map fun u' => ⟨refVarR u' 0, sign⟩ := by
  dsimp only [restrictLit, rrefRho, rrefRen]
  have hsym : decodeRRefSym (n := n) (m := m) (s := s) (rrefVarR u 0) = .r u 0 :=
    decodeRRefSym_encodeRRefSym (.r u 0)
  rw [hsym]
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
  simp [hu, hu']

private theorem rrefLit_eval_lsucc {n m s : Nat} (S : Finset (Fin s))
    (σ : Fin (rrefVarCount n m s) → Bool) {u v : Fin s} (hu : u ∈ S) (hv : v ∈ S) (sign : Bool) :
    restrictLit (rrefRho S σ) (rrefRen S) ⟨rrefVarL u v.succ, sign⟩ =
      match invS S u, invS S v with
      | some u', some v' => some ⟨refVarL u' v'.succ, sign⟩
      | _, _ => none := by
  dsimp only [restrictLit, rrefRho, rrefRen]
  have hsym : decodeRRefSym (n := n) (m := m) (s := s) (rrefVarL u v.succ) = .l u v.succ :=
    decodeRRefSym_encodeRRefSym (.l u v.succ)
  rw [hsym]
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S v).mpr hv)
  simp [hu, hv, hu', hv', Fin.succ]

private theorem rrefLit_eval_rsucc {n m s : Nat} (S : Finset (Fin s))
    (σ : Fin (rrefVarCount n m s) → Bool) {u v : Fin s} (hu : u ∈ S) (hv : v ∈ S) (sign : Bool) :
    restrictLit (rrefRho S σ) (rrefRen S) ⟨rrefVarR u v.succ, sign⟩ =
      match invS S u, invS S v with
      | some u', some v' => some ⟨refVarR u' v'.succ, sign⟩
      | _, _ => none := by
  dsimp only [restrictLit, rrefRho, rrefRen]
  have hsym : decodeRRefSym (n := n) (m := m) (s := s) (rrefVarR u v.succ) = .r u v.succ :=
    decodeRRefSym_encodeRRefSym (.r u v.succ)
  rw [hsym]
  obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
  obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S v).mpr hv)
  simp [hu, hv, hu', hv', Fin.succ]

private theorem finRange_succ_filterMap_emb {α : Type _} {s : Nat} (S : Finset (Fin s))
    (f : Fin (s + 1) → Option α) (g0 : α) (gS : Fin S.card → α)
    (hf0 : f 0 = some g0)
    (hfS : ∀ v : Fin s, f v.succ = (invS S v).map gS) :
    (List.finRange (s + 1)).filterMap f = g0 :: (List.finRange S.card).map gS := by
  have h0 : (List.finRange (s + 1)) = 0 :: (List.finRange s).map Fin.succ := List.finRange_succ
  rw [h0, List.filterMap_cons, hf0]
  dsimp only
  congr 1
  rw [List.filterMap_map]
  simp only [Function.comp_def, hfS]
  have hdrop : ∀ (k a b : Nat) (hk : a + k = s) (hb : b ≤ S.card)
      (hprev : ∀ j : Fin S.card, j.val < b → (rrefEmb S j).val < a)
      (hnext : ∀ j : Fin S.card, b ≤ j.val → a ≤ (rrefEmb S j).val),
      ((List.finRange s).drop a).filterMap (fun v => (invS S v).map gS) =
        ((List.finRange S.card).drop b).map gS := by
    intro k
    induction k with
    | zero =>
        intro a b hk hb hprev hnext
        have has : a = s := by omega
        subst has
        have hbs : b = S.card := by
          by_contra hne
          have hlt : b < S.card := Nat.lt_of_le_of_ne hb hne
          have h1 := hnext ⟨b, hlt⟩ (le_refl b)
          have h2 := (rrefEmb S ⟨b, hlt⟩).isLt
          omega
        subst hbs
        rw [List.drop_eq_nil_iff.mpr (by simp), List.drop_eq_nil_iff.mpr (by simp)]
        simp
    | succ k ih =>
        intro a b hk hb hprev hnext
        have ha : a < s := by omega
        have hdropA : (List.finRange s).drop a =
            ⟨a, ha⟩ :: (List.finRange s).drop (a + 1) := by
          rw [List.drop_eq_getElem_cons (by simp; exact ha)]
          simp
        rw [hdropA, List.filterMap_cons]
        rcases hinv : invS S ⟨a, ha⟩ with _ | jb
        · have hne : ∀ j : Fin S.card, rrefEmb S j ≠ ⟨a, ha⟩ := by
            intro j heq
            have h1 := invS_emb S j
            rw [heq, hinv] at h1; cases h1
          have hprev' : ∀ j : Fin S.card, j.val < b → (rrefEmb S j).val < a + 1 :=
            fun j hj => Nat.lt_succ_of_lt (hprev j hj)
          have hnext' : ∀ j : Fin S.card, b ≤ j.val → a + 1 ≤ (rrefEmb S j).val := by
            intro j hj
            have h1 := hnext j hj
            have h2 : (rrefEmb S j).val ≠ a := fun hv => hne j (Fin.ext hv)
            omega
          simpa [hinv] using ih (a + 1) b (by omega) hb hprev' hnext'
        · have hemb : rrefEmb S jb = ⟨a, ha⟩ := emb_invS S hinv
          have hjb_ge : b ≤ jb.val := by
            by_contra hlt
            have h1 := hprev jb (Nat.lt_of_not_le hlt)
            rw [hemb] at h1; exact Nat.lt_irrefl a h1
          have hjb_eq : jb.val = b := by
            by_contra hne
            have hlt : b < jb.val := Nat.lt_of_le_of_ne hjb_ge (Ne.symm hne)
            have hblt : b < S.card := Nat.lt_trans hlt jb.isLt
            have h1 := hnext ⟨b, hblt⟩ (le_refl b)
            have h2 := (rrefEmb S).lt_iff_lt.mpr (Fin.lt_def.mpr hlt : ⟨b, hblt⟩ < jb)
            rw [hemb] at h2
            have h2' : (rrefEmb S ⟨b, hblt⟩).val < a := Fin.lt_def.mp h2
            omega
          have hblt : b < S.card := by rw [← hjb_eq]; exact jb.isLt
          have hjb_fin : jb = ⟨b, hblt⟩ := Fin.ext hjb_eq
          subst hjb_fin
          have hdropB : (List.finRange S.card).drop b =
              ⟨b, hblt⟩ :: (List.finRange S.card).drop (b + 1) := by
            rw [List.drop_eq_getElem_cons (by simp; exact hblt)]
            simp
          have hprev' : ∀ j : Fin S.card, j.val < b + 1 → (rrefEmb S j).val < a + 1 := by
            intro j hj
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
            · exact Nat.lt_succ_of_lt (hprev j hlt)
            · have hj_eq : j = ⟨b, hblt⟩ := Fin.ext heq
              rw [hj_eq, hemb]; exact Nat.lt_succ_self a
          have hnext' : ∀ j : Fin S.card, b + 1 ≤ j.val → a + 1 ≤ (rrefEmb S j).val := by
            intro j hj
            have hlt_j : ⟨b, hblt⟩ < j := Fin.lt_def.mpr hj
            have hlt_e := (rrefEmb S).lt_iff_lt.mpr hlt_j
            rw [hemb] at hlt_e
            exact Fin.lt_def.mp hlt_e
          simp only [Option.map_some, hdropB, List.map_cons]
          congr 1
          exact ih (a + 1) (b + 1) (by omega) hblt hprev' hnext'
  simpa using hdrop s 0 0 (Nat.zero_add s) (Nat.zero_le _)
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ _ => Nat.zero_le _)

private theorem restrictClause_append {N N' : Nat} (ρ : Fin N → Option Bool)
    (ren : Fin N → Option (Fin N')) (c₁ c₂ : Clause N) :
    restrictClause ρ ren (c₁ ++ c₂) = restrictClause ρ ren c₁ ++ restrictClause ρ ren c₂ :=
  List.filterMap_append

private theorem restrictClause_map_lift {N N' : Nat} (ρ : Fin N → Option Bool)
    (ren : Fin N → Option (Fin N')) {α : Type _} (xs : List α) (f : α → Lit N) :
    restrictClause ρ ren (xs.map f) = xs.filterMap (fun a => restrictLit ρ ren (f a)) :=
  List.filterMap_map

private theorem rrefRestrict_base_axiom {n : Nat} (F : CNF n) {s : Nat} (hs : 0 < s)
    (S : Finset (Fin s)) (hlast : (⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : Fin s) ∈ S)
    (hSpos : 0 < S.card) (σ : Fin (rrefVarCount n F.length s) → Bool)
    (k : Fin 21) {c : Clause (refVarCount n F.length s)} (hc : c ∈ refBlock F s hs k) :
    clauseSat (rrefRho S σ) (relativizeClause c) = true ∨
      restrictClause (rrefRho S σ) (rrefRen S) (relativizeClause c) ∈ refCNF F S.card := by
  let ρ := rrefRho S σ
  let ren := rrefRen (n := n) (m := F.length) S
  by_cases hAll : ∀ u ∈ refClauseIndices c, u ∈ S
  · have hp_drop : restrictClause ρ ren ((refClauseIndices c).map (fun u => ⟨rrefVarP u, false⟩)) =
        [] := by
      rw [restrictClause_map_lift]
      apply List.filterMap_eq_nil_iff.mpr
      intro u _
      dsimp only [restrictLit, ρ, rrefRho]
      have hsym : decodeRRefSym (n := n) (m := F.length) (s := s) (rrefVarP u) = .p u :=
        decodeRRefSym_encodeRRefSym (.p u)
      rw [hsym]
    have hlt_inS : ∀ lt ∈ c, refMentionIndex lt.var ∈ S := fun lt hlt =>
      hAll _ (refClauseIndices_mem.mpr ⟨lt, hlt, rfl⟩)
    have hpre_eq : restrictClause ρ ren (relativizeClause c) =
        restrictClause ρ ren (c.map (fun lt => ⟨liftRefVar lt.var, lt.sign⟩)) := by
      dsimp only [relativizeClause]
      rw [restrictClause_append, hp_drop, List.nil_append]
    have hsat_or : clauseSat ρ (c.map (fun lt => ⟨liftRefVar lt.var, lt.sign⟩)) = true →
        clauseSat ρ (relativizeClause c) = true := by
      intro ht
      obtain ⟨lt, hlt, hρ⟩ := (clauseSat_eq_true_iff ρ _).mp ht
      exact (clauseSat_eq_true_iff ρ _).mpr ⟨lt, List.mem_append_right _ hlt, hρ⟩
    fin_cases k <;> simp only [refBlock] at hc
    · -- k = 0: V-totality
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
      have hu : u ∈ S := by
        simpa [refMentionIndex_refVarV] using
          hlt_inS ⟨refVarV u 0, true⟩ (List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩)
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
      right; rw [hpre_eq, restrictClause_map_lift, List.filterMap_map]
      refine mem_refCNF_of_block hSpos 0 (List.mem_map.mpr ⟨u', List.mem_finRange u', ?_⟩)
      symm
      rw [← List.filterMap_some (l := List.map _ _), List.filterMap_map]
      congr 1; funext i; dsimp only [Function.comp_def]
      rw [show liftRefVar (refVarV u i) = rrefVarV u i from rfl, rrefLit_eval_v S σ hu, hu']
      rfl
    · -- k = 1: I-totality
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
      have hu : u ∈ S := by
        simpa [refMentionIndex_refVarI] using
          hlt_inS ⟨refVarI u 0, true⟩ (List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩)
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
      right; rw [hpre_eq, restrictClause_map_lift, List.filterMap_map]
      refine mem_refCNF_of_block hSpos 1 (List.mem_map.mpr ⟨u', List.mem_finRange u', ?_⟩)
      symm
      rw [← List.filterMap_some (l := List.map _ _), List.filterMap_map]
      congr 1; funext j; dsimp only [Function.comp_def]
      rw [show liftRefVar (refVarI u j) = rrefVarI u j from rfl, rrefLit_eval_i S σ hu, hu']
      rfl
    · -- k = 2: L-totality
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
      have hu : u ∈ S := by
        simpa [refMentionIndex_refVarL] using
          hlt_inS ⟨refVarL u 0, true⟩ (List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩)
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
      right; rw [hpre_eq, restrictClause_map_lift, List.filterMap_map]
      refine mem_refCNF_of_block hSpos 2 (List.mem_map.mpr ⟨u', List.mem_finRange u', ?_⟩)
      dsimp only [Function.comp_def]
      have hfm := finRange_succ_filterMap_emb S
        (fun v => restrictLit ρ ren ⟨liftRefVar (refVarL u v), true⟩)
        (⟨refVarL u' 0, true⟩ : Lit _) (fun v' => ⟨refVarL u' v'.succ, true⟩)
        (by rw [show liftRefVar (refVarL u 0) = rrefVarL u 0 from rfl,
          rrefLit_eval_l0 S σ hu, hu']; rfl)
        (fun v => by
          dsimp only [restrictLit, ρ, rrefRho, ren, rrefRen]
          have hsym : decodeRRefSym (n := n) (m := F.length) (s := s)
              (liftRefVar (refVarL u v.succ)) =
              .l u v.succ := decodeRRefSym_encodeRRefSym (.l u v.succ)
          have hne0 : v.succ.val ≠ 0 := Nat.succ_ne_zero v.val
          simp only [hsym, hu, ↓reduceIte, hne0, ↓reduceDIte]
          have hpred : (⟨v.succ.val - 1, by omega⟩ : Fin s) = v := by apply Fin.ext; simp
          rw [hpred]
          by_cases hv : v ∈ S
          · obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S v).mpr hv)
            simp [hv, hu', hv', Fin.succ]
          · have hnone : invS S v = none := by
              cases hinv : invS S v with
              | none => rfl
              | some v' => exact absurd ((invS_mem_iff S v).mp (by rw [hinv]; rfl)) hv
            simp [hv, hnone])
      rw [hfm]
      have h0' : (List.finRange (S.card + 1)) = 0 :: (List.finRange S.card).map Fin.succ :=
        List.finRange_succ
      rw [h0', List.map_cons, List.map_map]; rfl
    · -- k = 3: R-totality
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
      have hu : u ∈ S := by
        simpa [refMentionIndex_refVarR] using
          hlt_inS ⟨refVarR u 0, true⟩ (List.mem_map.mpr ⟨0, List.mem_finRange _, rfl⟩)
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr hu)
      right; rw [hpre_eq, restrictClause_map_lift, List.filterMap_map]
      refine mem_refCNF_of_block hSpos 3 (List.mem_map.mpr ⟨u', List.mem_finRange u', ?_⟩)
      dsimp only [Function.comp_def]
      have hfm := finRange_succ_filterMap_emb S
        (fun v => restrictLit ρ ren ⟨liftRefVar (refVarR u v), true⟩)
        (⟨refVarR u' 0, true⟩ : Lit _) (fun v' => ⟨refVarR u' v'.succ, true⟩)
        (by rw [show liftRefVar (refVarR u 0) = rrefVarR u 0 from rfl,
          rrefLit_eval_r0 S σ hu, hu']; rfl)
        (fun v => by
          dsimp only [restrictLit, ρ, rrefRho, ren, rrefRen]
          have hsym : decodeRRefSym (n := n) (m := F.length) (s := s)
              (liftRefVar (refVarR u v.succ)) =
              .r u v.succ := decodeRRefSym_encodeRRefSym (.r u v.succ)
          have hne0 : v.succ.val ≠ 0 := Nat.succ_ne_zero v.val
          simp only [hsym, hu, ↓reduceIte, hne0, ↓reduceDIte]
          have hpred : (⟨v.succ.val - 1, by omega⟩ : Fin s) = v := by apply Fin.ext; simp
          rw [hpred]
          by_cases hv : v ∈ S
          · obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S v).mpr hv)
            simp [hv, hu', hv', Fin.succ]
          · have hnone : invS S v = none := by
              cases hinv : invS S v with
              | none => rfl
              | some v' => exact absurd ((invS_mem_iff S v).mp (by rw [hinv]; rfl)) hv
            simp [hv, hnone])
      rw [hfm]
      have h0' : (List.finRange (S.card + 1)) = 0 :: (List.finRange S.card).map Fin.succ :=
        List.finRange_succ
      rw [h0', List.map_cons, List.map_map]; rfl
    · -- k = 4: V-unique
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hc
      obtain ⟨pr, hpr, hp⟩ := List.mem_filterMap.mp hu
      split_ifs at hp with hne; cases hp
      have huS : u ∈ S := by
        simpa [refMentionIndex_refVarV] using hlt_inS ⟨refVarV u pr.1, false⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr huS)
      right; rw [hpre_eq, restrictClause_map_lift]
      refine mem_refCNF_of_block hSpos 4 (List.mem_flatMap.mpr ⟨u', List.mem_finRange u',
        List.mem_filterMap.mpr ⟨pr, hpr, ?_⟩⟩)
      have hne_eq : (pr.1 ≠ pr.2) = True := eq_true hne
      simp only [hne_eq, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
      rw [show liftRefVar (refVarV u pr.1) = rrefVarV u pr.1 from rfl,
        show liftRefVar (refVarV u pr.2) = rrefVarV u pr.2 from rfl,
        rrefLit_eval_v S σ huS, rrefLit_eval_v S σ huS, hu']
      rfl
    · -- k = 5: I-unique
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hc
      obtain ⟨pr, hpr, hp⟩ := List.mem_filterMap.mp hu
      split_ifs at hp with hne; cases hp
      have huS : u ∈ S := by
        simpa [refMentionIndex_refVarI] using hlt_inS ⟨refVarI u pr.1, false⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr huS)
      right; rw [hpre_eq, restrictClause_map_lift]
      refine mem_refCNF_of_block hSpos 5 (List.mem_flatMap.mpr ⟨u', List.mem_finRange u',
        List.mem_filterMap.mpr ⟨pr, hpr, ?_⟩⟩)
      have hne_eq : (pr.1 ≠ pr.2) = True := eq_true hne
      simp only [hne_eq, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
      rw [show liftRefVar (refVarI u pr.1) = rrefVarI u pr.1 from rfl,
        show liftRefVar (refVarI u pr.2) = rrefVarI u pr.2 from rfl,
        rrefLit_eval_i S σ huS, rrefLit_eval_i S σ huS, hu']
      rfl
    · -- k = 6: L-unique
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hc
      obtain ⟨pr, hpr, hp⟩ := List.mem_filterMap.mp hu
      split_ifs at hp with hne; cases hp
      have huS : u ∈ S := by
        simpa [refMentionIndex_refVarL] using hlt_inS ⟨refVarL u pr.1, false⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr huS)
      let mapV (v : Fin (s + 1)) : Option (Fin (S.card + 1)) :=
        if hv0 : v.val = 0 then some 0
        else (invS S ⟨v.val - 1, by omega⟩).map fun v' => v'.succ
      have hl_sat : ∀ (v : Fin (s + 1)), mapV v = none →
          ρ (rrefVarL u v) = some false := by
        intro v hnone
        dsimp only [mapV] at hnone
        split_ifs at hnone with hv0
        have hv_notin : (⟨v.val - 1, by omega⟩ : Fin s) ∉ S := fun hm => by
          obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S _).mpr hm)
          simp [hv'] at hnone
        dsimp only [ρ, rrefRho]
        have hsym : decodeRRefSym (n := n) (m := F.length) (s := s) (rrefVarL u v) = .l u v :=
          decodeRRefSym_encodeRRefSym (.l u v)
        simp [hsym, huS, hv0, hv_notin]
      cases hm1 : mapV pr.1 with
      | none =>
          left; apply hsat_or
          exact (clauseSat_eq_true_iff ρ _).mpr
            ⟨⟨rrefVarL u pr.1, false⟩, List.mem_cons_self, hl_sat pr.1 hm1⟩
      | some v1' =>
          cases hm2 : mapV pr.2 with
          | none =>
              left; apply hsat_or
              exact (clauseSat_eq_true_iff ρ _).mpr
                ⟨⟨rrefVarL u pr.2, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, hl_sat pr.2 hm2⟩
          | some v2' =>
              have hne' : v1' ≠ v2' := fun heq => by
                apply hne
                dsimp only [mapV] at hm1 hm2
                split_ifs at hm1 with h1 <;> split_ifs at hm2 with h2
                · apply Fin.ext; omega
                · obtain ⟨b, _, hb⟩ := Option.map_eq_some_iff.mp hm2
                  cases hm1; rw [← hb] at heq; cases heq
                · obtain ⟨a, _, ha⟩ := Option.map_eq_some_iff.mp hm1
                  cases hm2; rw [← ha] at heq; cases heq
                · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hm1
                  obtain ⟨b, hb, hbeq⟩ := Option.map_eq_some_iff.mp hm2
                  have hab : a = b := Fin.succ_injective S.card (heq.trans hbeq.symm)
                  subst hab
                  have he1 := emb_invS S ha; have he2 := emb_invS S hb
                  rw [he1] at he2
                  have hv_eq := congrArg Fin.val he2
                  dsimp only at hv_eq
                  apply Fin.ext; omega
              have hlit_eval : ∀ v v', mapV v = some v' →
                  restrictLit ρ ren ⟨rrefVarL u v, false⟩ = some ⟨refVarL u' v', false⟩ := by
                intro v v' hm
                dsimp only [mapV] at hm
                split_ifs at hm with hv0
                · cases hm
                  have hv_zero : v = 0 := Fin.ext hv0
                  subst hv_zero
                  rw [rrefLit_eval_l0 S σ huS, hu']; rfl
                · obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hm
                  have hv_eq : (⟨v.val - 1, by omega⟩ : Fin s).succ = v := by
                    apply Fin.ext; simp; omega
                  have hvS : (⟨v.val - 1, by omega⟩ : Fin s) ∈ S :=
                    (invS_mem_iff S _).mp (by rw [hk']; rfl)
                  rw [← hv_eq, rrefLit_eval_lsucc S σ huS hvS, hu', hk']
              right; rw [hpre_eq, restrictClause_map_lift]
              refine mem_refCNF_of_block hSpos 6 (List.mem_flatMap.mpr ⟨u', List.mem_finRange u',
                List.mem_filterMap.mpr ⟨(v1', v2'), mem_mkPairs _, ?_⟩⟩)
              have hne_eq : (v1' ≠ v2') = True := eq_true hne'
              simp only [hne_eq, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
              rw [show liftRefVar (refVarL u pr.1) = rrefVarL u pr.1 from rfl,
                show liftRefVar (refVarL u pr.2) = rrefVarL u pr.2 from rfl,
                hlit_eval pr.1 v1' hm1, hlit_eval pr.2 v2' hm2]
    · -- k = 7: R-unique
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hc
      obtain ⟨pr, hpr, hp⟩ := List.mem_filterMap.mp hu
      split_ifs at hp with hne; cases hp
      have huS : u ∈ S := by
        simpa [refMentionIndex_refVarR] using hlt_inS ⟨refVarR u pr.1, false⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr huS)
      let mapV (v : Fin (s + 1)) : Option (Fin (S.card + 1)) :=
        if hv0 : v.val = 0 then some 0
        else (invS S ⟨v.val - 1, by omega⟩).map fun v' => v'.succ
      have hr_sat : ∀ (v : Fin (s + 1)), mapV v = none →
          ρ (rrefVarR u v) = some false := by
        intro v hnone
        dsimp only [mapV] at hnone
        split_ifs at hnone with hv0
        have hv_notin : (⟨v.val - 1, by omega⟩ : Fin s) ∉ S := fun hm => by
          obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S _).mpr hm)
          simp [hv'] at hnone
        dsimp only [ρ, rrefRho]
        have hsym : decodeRRefSym (n := n) (m := F.length) (s := s) (rrefVarR u v) = .r u v :=
          decodeRRefSym_encodeRRefSym (.r u v)
        simp [hsym, huS, hv0, hv_notin]
      cases hm1 : mapV pr.1 with
      | none =>
          left; apply hsat_or
          exact (clauseSat_eq_true_iff ρ _).mpr
            ⟨⟨rrefVarR u pr.1, false⟩, List.mem_cons_self, hr_sat pr.1 hm1⟩
      | some v1' =>
          cases hm2 : mapV pr.2 with
          | none =>
              left; apply hsat_or
              exact (clauseSat_eq_true_iff ρ _).mpr
                ⟨⟨rrefVarR u pr.2, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, hr_sat pr.2 hm2⟩
          | some v2' =>
              have hne' : v1' ≠ v2' := fun heq => by
                apply hne
                dsimp only [mapV] at hm1 hm2
                split_ifs at hm1 with h1 <;> split_ifs at hm2 with h2
                · apply Fin.ext; omega
                · obtain ⟨b, _, hb⟩ := Option.map_eq_some_iff.mp hm2
                  cases hm1; rw [← hb] at heq; cases heq
                · obtain ⟨a, _, ha⟩ := Option.map_eq_some_iff.mp hm1
                  cases hm2; rw [← ha] at heq; cases heq
                · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp hm1
                  obtain ⟨b, hb, hbeq⟩ := Option.map_eq_some_iff.mp hm2
                  have hab : a = b := Fin.succ_injective S.card (heq.trans hbeq.symm)
                  subst hab
                  have he1 := emb_invS S ha; have he2 := emb_invS S hb
                  rw [he1] at he2
                  have hv_eq := congrArg Fin.val he2
                  dsimp only at hv_eq
                  apply Fin.ext; omega
              have hlit_eval : ∀ v v', mapV v = some v' →
                  restrictLit ρ ren ⟨rrefVarR u v, false⟩ = some ⟨refVarR u' v', false⟩ := by
                intro v v' hm
                dsimp only [mapV] at hm
                split_ifs at hm with hv0
                · cases hm
                  have hv_zero : v = 0 := Fin.ext hv0
                  subst hv_zero
                  rw [rrefLit_eval_r0 S σ huS, hu']; rfl
                · obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.mp hm
                  have hv_eq : (⟨v.val - 1, by omega⟩ : Fin s).succ = v := by
                    apply Fin.ext; simp; omega
                  have hvS : (⟨v.val - 1, by omega⟩ : Fin s) ∈ S :=
                    (invS_mem_iff S _).mp (by rw [hk']; rfl)
                  rw [← hv_eq, rrefLit_eval_rsucc S σ huS hvS, hu', hk']
              right; rw [hpre_eq, restrictClause_map_lift]
              refine mem_refCNF_of_block hSpos 7 (List.mem_flatMap.mpr ⟨u', List.mem_finRange u',
                List.mem_filterMap.mpr ⟨(v1', v2'), mem_mkPairs _, ?_⟩⟩)
              have hne_eq : (v1' ≠ v2') = True := eq_true hne'
              simp only [hne_eq, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
              rw [show liftRefVar (refVarR u pr.1) = rrefVarR u pr.1 from rfl,
                show liftRefVar (refVarR u pr.2) = rrefVarR u pr.2 from rfl,
                hlit_eval pr.1 v1' hm1, hlit_eval pr.2 v2' hm2]
    · -- k = 8: ¬I[u,0] ∨ ¬V[u,0]
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
      have huS : u ∈ S := by
        simpa [refMentionIndex_refVarI] using hlt_inS ⟨refVarI u 0, false⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr huS)
      right; rw [hpre_eq, restrictClause_map_lift]
      refine mem_refCNF_of_block hSpos 8 (List.mem_map.mpr ⟨u', List.mem_finRange u', ?_⟩)
      simp only [List.filterMap_cons, List.filterMap_nil]
      rw [show liftRefVar (refVarI u 0) = rrefVarI u 0 from rfl,
        show liftRefVar (refVarV u 0) = rrefVarV u 0 from rfl,
        rrefLit_eval_i S σ huS, rrefLit_eval_v S σ huS, hu']; rfl
    · -- k = 9: I[u,0] ∨ V[u,0]
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
      have huS : u ∈ S := by
        simpa [refMentionIndex_refVarI] using hlt_inS ⟨refVarI u 0, true⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr huS)
      right; rw [hpre_eq, restrictClause_map_lift]
      refine mem_refCNF_of_block hSpos 9 (List.mem_map.mpr ⟨u', List.mem_finRange u', ?_⟩)
      simp only [List.filterMap_cons, List.filterMap_nil]
      rw [show liftRefVar (refVarI u 0) = rrefVarI u 0 from rfl,
        show liftRefVar (refVarV u 0) = rrefVarV u 0 from rfl,
        rrefLit_eval_i S σ huS, rrefLit_eval_v S σ huS, hu']; rfl
    · -- k = 10: ¬I[u,0] ∨ ¬L[u,0]
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
      have huS : u ∈ S := by
        simpa [refMentionIndex_refVarI] using hlt_inS ⟨refVarI u 0, false⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr huS)
      right; rw [hpre_eq, restrictClause_map_lift]
      refine mem_refCNF_of_block hSpos 10 (List.mem_map.mpr ⟨u', List.mem_finRange u', ?_⟩)
      simp only [List.filterMap_cons, List.filterMap_nil]
      rw [show liftRefVar (refVarI u 0) = rrefVarI u 0 from rfl,
        show liftRefVar (refVarL u 0) = rrefVarL u 0 from rfl,
        rrefLit_eval_i S σ huS, rrefLit_eval_l0 S σ huS, hu']; rfl
    · -- k = 11: ¬I[u,0] ∨ ¬R[u,0]
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
      have huS : u ∈ S := by
        simpa [refMentionIndex_refVarI] using hlt_inS ⟨refVarI u 0, false⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr huS)
      right; rw [hpre_eq, restrictClause_map_lift]
      refine mem_refCNF_of_block hSpos 11 (List.mem_map.mpr ⟨u', List.mem_finRange u', ?_⟩)
      simp only [List.filterMap_cons, List.filterMap_nil]
      rw [show liftRefVar (refVarI u 0) = rrefVarI u 0 from rfl,
        show liftRefVar (refVarR u 0) = rrefVarR u 0 from rfl,
        rrefLit_eval_i S σ huS, rrefLit_eval_r0 S σ huS, hu']; rfl
    · -- k = 12: ¬L[u, v+1] for u ≤ v
      obtain ⟨pr, hpr, hp⟩ := List.mem_filterMap.mp hc
      split_ifs at hp with hle; cases hp
      have huS : pr.1 ∈ S := by
        simpa [refMentionIndex_refVarL] using
          hlt_inS ⟨refVarL pr.1 pr.2.succ, false⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S pr.1).mpr huS)
      by_cases hvS : pr.2 ∈ S
      · obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S pr.2).mpr hvS)
        have hle' : u'.val ≤ v'.val := by
          have he1 := emb_invS S hu'; have he2 := emb_invS S hv'
          have hle_emb : rrefEmb S u' ≤ rrefEmb S v' := by rw [he1, he2]; exact hle
          exact Fin.le_iff_val_le_val.mp ((rrefEmb S).le_iff_le.mp hle_emb)
        right; rw [hpre_eq, restrictClause_map_lift]
        refine mem_refCNF_of_block hSpos 12 (List.mem_filterMap.mpr ⟨(u', v'), mem_mkPairs _, ?_⟩)
        · have hle_eq : (u'.val ≤ v'.val) = True := eq_true hle'
          simp only [hle_eq, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
          rw [show liftRefVar (refVarL pr.1 ⟨pr.2.val + 1, by omega⟩) =
              rrefVarL pr.1 pr.2.succ from rfl,
            rrefLit_eval_lsucc S σ huS hvS, hu', hv']
          rfl
      · left; apply hsat_or
        refine (clauseSat_eq_true_iff ρ _).mpr ⟨⟨rrefVarL pr.1 pr.2.succ, false⟩,
          List.mem_cons_self, ?_⟩
        dsimp only [ρ, rrefRho]
        have hsym : decodeRRefSym (n := n) (m := F.length) (s := s) (rrefVarL pr.1 pr.2.succ) =
            .l pr.1 pr.2.succ := decodeRRefSym_encodeRRefSym (.l pr.1 pr.2.succ)
        simp [hsym, huS, hvS]
    · -- k = 13: ¬R[u, v+1] for u ≤ v
      obtain ⟨pr, hpr, hp⟩ := List.mem_filterMap.mp hc
      split_ifs at hp with hle; cases hp
      have huS : pr.1 ∈ S := by
        simpa [refMentionIndex_refVarR] using
          hlt_inS ⟨refVarR pr.1 pr.2.succ, false⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S pr.1).mpr huS)
      by_cases hvS : pr.2 ∈ S
      · obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S pr.2).mpr hvS)
        have hle' : u'.val ≤ v'.val := by
          have he1 := emb_invS S hu'; have he2 := emb_invS S hv'
          have hle_emb : rrefEmb S u' ≤ rrefEmb S v' := by rw [he1, he2]; exact hle
          exact Fin.le_iff_val_le_val.mp ((rrefEmb S).le_iff_le.mp hle_emb)
        right; rw [hpre_eq, restrictClause_map_lift]
        refine mem_refCNF_of_block hSpos 13 (List.mem_filterMap.mpr ⟨(u', v'), mem_mkPairs _, ?_⟩)
        · have hle_eq : (u'.val ≤ v'.val) = True := eq_true hle'
          simp only [hle_eq, ↓reduceIte, List.filterMap_cons, List.filterMap_nil]
          rw [show liftRefVar (refVarR pr.1 ⟨pr.2.val + 1, by omega⟩) =
              rrefVarR pr.1 pr.2.succ from rfl,
            rrefLit_eval_rsucc S σ huS hvS, hu', hv']
          rfl
      · left; apply hsat_or
        refine (clauseSat_eq_true_iff ρ _).mpr ⟨⟨rrefVarR pr.1 pr.2.succ, false⟩,
          List.mem_cons_self, ?_⟩
        dsimp only [ρ, rrefRho]
        have hsym : decodeRRefSym (n := n) (m := F.length) (s := s) (rrefVarR pr.1 pr.2.succ) =
            .r pr.1 pr.2.succ := decodeRRefSym_encodeRRefSym (.r pr.1 pr.2.succ)
        simp [hsym, huS, hvS]
    · -- k = 14: L child pivot
      obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp huv
      have huS : uv.1 ∈ S := by
        simpa [refMentionIndex_refVarL] using
          hlt_inS ⟨refVarL uv.1 uv.2.succ, false⟩ List.mem_cons_self
      have hvS : uv.2 ∈ S := by
        simpa [refMentionIndex_refVarD] using hlt_inS ⟨refVarD uv.2 i false, true⟩
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S uv.1).mpr huS)
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S uv.2).mpr hvS)
      right; rw [hpre_eq, restrictClause_map_lift]
      refine mem_refCNF_of_block hSpos 14 (List.mem_flatMap.mpr ⟨(u', v'), mem_mkPairs _,
        List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩⟩)
      simp only [List.filterMap_cons, List.filterMap_nil]
      rw [show liftRefVar (refVarL uv.1 ⟨uv.2.val + 1, by omega⟩) =
          rrefVarL uv.1 uv.2.succ from rfl,
        show liftRefVar (refVarV uv.1 ⟨i.val + 1, by omega⟩) =
          rrefVarV uv.1 ⟨i.val + 1, by omega⟩ from rfl,
        show liftRefVar (refVarD uv.2 i false) = rrefVarD uv.2 i false from rfl,
        rrefLit_eval_lsucc S σ huS hvS, rrefLit_eval_v S σ huS, rrefLit_eval_d S σ hvS, hu', hv']
      rfl
    · -- k = 15: R child pivot
      obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hc
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp huv
      have huS : uv.1 ∈ S := by
        simpa [refMentionIndex_refVarR] using
          hlt_inS ⟨refVarR uv.1 uv.2.succ, false⟩ List.mem_cons_self
      have hvS : uv.2 ∈ S := by
        simpa [refMentionIndex_refVarD] using hlt_inS ⟨refVarD uv.2 i true, true⟩
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S uv.1).mpr huS)
      obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S uv.2).mpr hvS)
      right; rw [hpre_eq, restrictClause_map_lift]
      refine mem_refCNF_of_block hSpos 15 (List.mem_flatMap.mpr ⟨(u', v'), mem_mkPairs _,
        List.mem_map.mpr ⟨i, List.mem_finRange i, ?_⟩⟩)
      simp only [List.filterMap_cons, List.filterMap_nil]
      rw [show liftRefVar (refVarR uv.1 ⟨uv.2.val + 1, by omega⟩) =
          rrefVarR uv.1 uv.2.succ from rfl,
        show liftRefVar (refVarV uv.1 ⟨i.val + 1, by omega⟩) =
          rrefVarV uv.1 ⟨i.val + 1, by omega⟩ from rfl,
        show liftRefVar (refVarD uv.2 i true) = rrefVarD uv.2 i true from rfl,
        rrefLit_eval_rsucc S σ huS hvS, rrefLit_eval_v S σ huS, rrefLit_eval_d S σ hvS, hu', hv']
      rfl
    · -- k = 16: L non-pivot inheritance
      obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hc
      obtain ⟨ii', _, hii'⟩ := List.mem_flatMap.mp huv
      split_ifs at hii' with hne
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hii'
        have huS : uv.1 ∈ S := by
          simpa [refMentionIndex_refVarL] using
            hlt_inS ⟨refVarL uv.1 uv.2.succ, false⟩ List.mem_cons_self
        have hvS : uv.2 ∈ S := by
          simpa [refMentionIndex_refVarD] using hlt_inS ⟨refVarD uv.2 ii'.2 b, false⟩
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S uv.1).mpr huS)
        obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S uv.2).mpr hvS)
        right; rw [hpre_eq, restrictClause_map_lift]
        refine mem_refCNF_of_block hSpos 16 (List.mem_flatMap.mpr ⟨(u', v'), mem_mkPairs _,
          List.mem_flatMap.mpr ⟨ii', mem_mkPairs _, ?_⟩⟩)
        have hne_eq : (ii'.1 ≠ ii'.2) = True := eq_true hne
        simp only [hne_eq, ↓reduceIte]
        refine List.mem_map.mpr ⟨b, hb, ?_⟩
        simp only [List.filterMap_cons, List.filterMap_nil]
        rw [show liftRefVar (refVarL uv.1 ⟨uv.2.val + 1, by omega⟩) =
            rrefVarL uv.1 uv.2.succ from rfl,
          show liftRefVar (refVarV uv.1 ⟨ii'.1.val + 1, by omega⟩) =
            rrefVarV uv.1 ⟨ii'.1.val + 1, by omega⟩ from rfl,
          show liftRefVar (refVarD uv.2 ii'.2 b) = rrefVarD uv.2 ii'.2 b from rfl,
          show liftRefVar (refVarD uv.1 ii'.2 b) = rrefVarD uv.1 ii'.2 b from rfl,
          rrefLit_eval_lsucc S σ huS hvS, rrefLit_eval_v S σ huS, rrefLit_eval_d S σ hvS,
          rrefLit_eval_d S σ huS, hu', hv']
        rfl
      · cases hii'
    · -- k = 17: R non-pivot inheritance
      obtain ⟨uv, _, huv⟩ := List.mem_flatMap.mp hc
      obtain ⟨ii', _, hii'⟩ := List.mem_flatMap.mp huv
      split_ifs at hii' with hne
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hii'
        have huS : uv.1 ∈ S := by
          simpa [refMentionIndex_refVarR] using
            hlt_inS ⟨refVarR uv.1 uv.2.succ, false⟩ List.mem_cons_self
        have hvS : uv.2 ∈ S := by
          simpa [refMentionIndex_refVarD] using hlt_inS ⟨refVarD uv.2 ii'.2 b, false⟩
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S uv.1).mpr huS)
        obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S uv.2).mpr hvS)
        right; rw [hpre_eq, restrictClause_map_lift]
        refine mem_refCNF_of_block hSpos 17 (List.mem_flatMap.mpr ⟨(u', v'), mem_mkPairs _,
          List.mem_flatMap.mpr ⟨ii', mem_mkPairs _, ?_⟩⟩)
        have hne_eq : (ii'.1 ≠ ii'.2) = True := eq_true hne
        simp only [hne_eq, ↓reduceIte]
        refine List.mem_map.mpr ⟨b, hb, ?_⟩
        simp only [List.filterMap_cons, List.filterMap_nil]
        rw [show liftRefVar (refVarR uv.1 ⟨uv.2.val + 1, by omega⟩) =
            rrefVarR uv.1 uv.2.succ from rfl,
          show liftRefVar (refVarV uv.1 ⟨ii'.1.val + 1, by omega⟩) =
            rrefVarV uv.1 ⟨ii'.1.val + 1, by omega⟩ from rfl,
          show liftRefVar (refVarD uv.2 ii'.2 b) = rrefVarD uv.2 ii'.2 b from rfl,
          show liftRefVar (refVarD uv.1 ii'.2 b) = rrefVarD uv.1 ii'.2 b from rfl,
          rrefLit_eval_rsucc S σ huS hvS, rrefLit_eval_v S σ huS, rrefLit_eval_d S σ hvS,
          rrefLit_eval_d S σ huS, hu', hv']
        rfl
      · cases hii'
    · -- k = 18: Leaf falsified clause
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hc
      obtain ⟨j, hj, hju⟩ := List.mem_flatMap.mp hu
      obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hju
      have huS : u ∈ S := by
        simpa [refMentionIndex_refVarI] using
          hlt_inS ⟨refVarI u ⟨j.val + 1, by omega⟩, false⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr huS)
      right; rw [hpre_eq, restrictClause_map_lift]
      refine mem_refCNF_of_block hSpos 18 (List.mem_flatMap.mpr ⟨u', List.mem_finRange u',
        List.mem_flatMap.mpr ⟨j, hj, List.mem_map.mpr ⟨lt, hlt, ?_⟩⟩⟩)
      simp only [List.filterMap_cons, List.filterMap_nil]
      rw [show liftRefVar (refVarI u ⟨j.val + 1, by omega⟩) = rrefVarI u ⟨j.val + 1, by omega⟩ from rfl,
        show liftRefVar (refVarD u lt.var lt.sign) = rrefVarD u lt.var lt.sign from rfl,
        rrefLit_eval_i S σ huS, rrefLit_eval_d S σ huS, hu']
      rfl
    · -- k = 19: D consistency
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
      have huS : u ∈ S := by
        simpa [refMentionIndex_refVarD] using hlt_inS ⟨refVarD u i false, false⟩ List.mem_cons_self
      obtain ⟨u', hu'⟩ := Option.isSome_iff_exists.mp ((invS_mem_iff S u).mpr huS)
      right; rw [hpre_eq, restrictClause_map_lift]
      refine mem_refCNF_of_block hSpos 19 (List.mem_flatMap.mpr ⟨u', List.mem_finRange u',
        List.mem_map.mpr ⟨i, hi, ?_⟩⟩)
      simp only [List.filterMap_cons, List.filterMap_nil]
      rw [show liftRefVar (refVarD u i false) = rrefVarD u i false from rfl,
        show liftRefVar (refVarD u i true) = rrefVarD u i true from rfl,
        rrefLit_eval_d S σ huS, rrefLit_eval_d S σ huS, hu']
      rfl
    · -- k = 20: Empty clause at lastU
      obtain ⟨i, hi, hbi⟩ := List.mem_flatMap.mp hc
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hbi
      let lastU : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
      let lastU' : Fin S.card := ⟨S.card - 1, Nat.sub_lt hSpos Nat.zero_lt_one⟩
      have hinv_last : invS S lastU = some lastU' := by
        have he : rrefEmb S lastU' = lastU := rrefEmb_last hs S hlast hSpos
        rw [← he]; exact invS_emb S lastU'
      right; rw [hpre_eq, restrictClause_map_lift]
      refine mem_refCNF_of_block hSpos 20 (List.mem_flatMap.mpr ⟨i, hi,
        List.mem_map.mpr ⟨b, hb, ?_⟩⟩)
      simp only [List.filterMap_cons, List.filterMap_nil]
      rw [show liftRefVar (refVarD lastU i b) = rrefVarD lastU i b from rfl,
        rrefLit_eval_d S σ hlast, hinv_last]
      rfl
  · left
    rw [not_forall] at hAll
    obtain ⟨u, hu⟩ := hAll
    rw [not_imp] at hu
    refine (clauseSat_eq_true_iff ρ _).mpr ⟨⟨rrefVarP u, false⟩,
      List.mem_append_left _ (List.mem_map.mpr ⟨u, hu.1, rfl⟩), ?_⟩
    dsimp only [ρ]
    rw [rrefRho_p_true, decide_eq_false hu.2]

private noncomputable def rrefRestrictToRef {n : Nat} (F : CNF n) {s : Nat} (hs : 0 < s)
    (S : Finset (Fin s)) (hlast : (⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : Fin s) ∈ S)
    (σ : Fin (rrefVarCount n F.length s) → Bool) (π : DAGResProof (rrefCNF F s)) :
    { π' : DAGResProof (refCNF F S.card) // π'.size ≤ π.size ∧
      ∀ st' ∈ π'.steps, ∃ st ∈ π.steps,
        clauseSat (rrefRho S σ) st.clause = false ∧
        st'.clause = restrictClause (rrefRho S σ) (rrefRen S) st.clause } := by
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩, hlast⟩
  refine restrictRenameProof (rrefRho S σ) (rrefRen S) (rrefRho_tot S σ) (fun c hc => ?_) π
  dsimp only [rrefCNF] at hc
  simp only [hs, ↓reduceDIte] at hc
  rcases List.mem_append.mp hc with h123 | ha24
  · rcases List.mem_append.mp h123 with h12 | ha23
    · rcases List.mem_append.mp h12 with hbase | ha22
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hbase
        dsimp only [refCNF] at hc₀
        simp only [hs, ↓reduceDIte] at hc₀
        obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hc₀
        exact rrefRestrict_base_axiom F hs S hlast hSpos σ k hk
      · obtain ⟨uv, _, rfl⟩ := List.mem_map.mp ha22
        left
        by_cases h1 : uv.1 ∈ S
        · by_cases h2 : uv.2 ∈ S
          · exact (clauseSat_eq_true_iff (rrefRho S σ) _).mpr
              ⟨⟨rrefVarP uv.2, true⟩, by simp, by rw [rrefRho_p_true, decide_eq_true h2]⟩
          · refine (clauseSat_eq_true_iff (rrefRho S σ) _).mpr
              ⟨⟨rrefVarL uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩, by simp, ?_⟩
            dsimp only [rrefRho]
            have hsym : decodeRRefSym (n := n) (m := F.length) (s := s)
                (rrefVarL uv.1 ⟨uv.2.val + 1, by omega⟩) = .l uv.1 ⟨uv.2.val + 1, by omega⟩ :=
              decodeRRefSym_encodeRRefSym (.l uv.1 ⟨uv.2.val + 1, by omega⟩)
            have hpred : (⟨uv.2.val + 1 - 1, by omega⟩ : Fin s) = uv.2 := by apply Fin.ext; simp
            simp only [hsym, h1, ↓reduceIte, Nat.succ_ne_zero, ↓reduceDIte, hpred, h2]
        · exact (clauseSat_eq_true_iff (rrefRho S σ) _).mpr
            ⟨⟨rrefVarP uv.1, false⟩, by simp, by rw [rrefRho_p_true, decide_eq_false h1]⟩
    · obtain ⟨uv, _, rfl⟩ := List.mem_map.mp ha23
      left
      by_cases h1 : uv.1 ∈ S
      · by_cases h2 : uv.2 ∈ S
        · exact (clauseSat_eq_true_iff (rrefRho S σ) _).mpr
            ⟨⟨rrefVarP uv.2, true⟩, by simp, by rw [rrefRho_p_true, decide_eq_true h2]⟩
        · refine (clauseSat_eq_true_iff (rrefRho S σ) _).mpr
            ⟨⟨rrefVarR uv.1 ⟨uv.2.val + 1, by omega⟩, false⟩, by simp, ?_⟩
          dsimp only [rrefRho]
          have hsym : decodeRRefSym (n := n) (m := F.length) (s := s)
              (rrefVarR uv.1 ⟨uv.2.val + 1, by omega⟩) = .r uv.1 ⟨uv.2.val + 1, by omega⟩ :=
            decodeRRefSym_encodeRRefSym (.r uv.1 ⟨uv.2.val + 1, by omega⟩)
          have hpred : (⟨uv.2.val + 1 - 1, by omega⟩ : Fin s) = uv.2 := by apply Fin.ext; simp
          simp only [hsym, h1, ↓reduceIte, Nat.succ_ne_zero, ↓reduceDIte, hpred, h2]
      · exact (clauseSat_eq_true_iff (rrefRho S σ) _).mpr
          ⟨⟨rrefVarP uv.1, false⟩, by simp, by rw [rrefRho_p_true, decide_eq_false h1]⟩
  · simp only [List.mem_singleton] at ha24
    subst ha24
    left
    exact (clauseSat_eq_true_iff (rrefRho S σ) _).mpr
      ⟨⟨rrefVarP ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩, true⟩, by simp,
        by rw [rrefRho_p_true, decide_eq_true hlast]⟩

private theorem restrictClause_refIndexWidth_le {n m s : Nat} (S : Finset (Fin s))
    (σ : Fin (rrefVarCount n m s) → Bool) (c : Clause (rrefVarCount n m s)) :
    refClauseIndexWidth (restrictClause (rrefRho S σ) (rrefRen S) c) ≤ rrefClauseIndexWidth c := by
  classical
  dsimp only [refClauseIndexWidth, rrefClauseIndexWidth, refClauseIndices]
  let c' := restrictClause (rrefRho S σ) (rrefRen S) c
  let s1 := (c'.map (fun lt => refMentionIndex lt.var)).dedup.toFinset
  let s2 := (c.map (fun lt => rrefMentionIndex lt.var)).dedup.toFinset
  have hlen1 : (c'.map (fun lt => refMentionIndex lt.var)).dedup.length = s1.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_dedup _)]
  have hlen2 : (c.map (fun lt => rrefMentionIndex lt.var)).dedup.length = s2.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_dedup _)]
  rw [hlen1, hlen2]
  refine Finset.card_le_card_of_injOn (rrefEmb S) ?_ (fun x _ y _ h => (rrefEmb S).inj' h)
  intro u' hu'
  have hu_mem : u' ∈ c'.map (fun lt => refMentionIndex lt.var) :=
    List.mem_dedup.mp (List.mem_toFinset.mp hu')
  obtain ⟨lt', hlt', rfl⟩ := List.mem_map.mp hu_mem
  obtain ⟨lt, hlt, _, hr, _⟩ := (mem_restrictClause_iff (rrefRho S σ) (rrefRen S) c lt').mp hlt'
  rw [rrefMention_of_ren S hr]
  exact List.mem_toFinset.mpr (List.mem_dedup.mpr (List.mem_map.mpr ⟨lt, hlt, rfl⟩))

private theorem sum_range_two_mul_gen {α : Type _} [AddCommMonoid α] (m : Nat) (f : Nat → α) :
    ∑ a ∈ Finset.range (2 * m), f a =
      ∑ q ∈ Finset.range m, (f (2 * q) + f (2 * q + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [add_assoc]

private theorem sum_range_two_pow_succ {α : Type _} [AddCommMonoid α] (n : Nat) (f : Nat → α) :
    ∑ a ∈ Finset.range (2 ^ (n + 1)), f a =
      ∑ q ∈ Finset.range (2 ^ n), (f (2 * q) + f (2 * q + 1)) := by
  rw [Nat.pow_succ', sum_range_two_mul_gen]

private theorem testBit_two_mul_zero (q : Nat) :
    Nat.testBit (2 * q) 0 = false ∧ Nat.testBit (2 * q + 1) 0 = true := by
  constructor
  · simp [Nat.testBit]
  · simp [Nat.testBit, Nat.add_mod]

private theorem testBit_two_mul_succ (q k : Nat) :
    Nat.testBit (2 * q) (k + 1) = Nat.testBit q k ∧
      Nat.testBit (2 * q + 1) (k + 1) = Nat.testBit q k := by
  have hd0 : (2 * q) / 2 ^ (k + 1) = q / 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]; simp
  have hd1 : (2 * q + 1) / 2 ^ (k + 1) = q / 2 ^ k := by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
    have hdiv : (2 * q + 1) / 2 = q := by omega
    rw [hdiv]
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hd0, hd1]

private def bitPopcount (n a : Nat) : Nat :=
  ((List.range n).filter (fun i => a.testBit i)).length

private theorem bitPopcount_two_mul (n q : Nat) :
    bitPopcount (n + 1) (2 * q) = bitPopcount n q ∧
      bitPopcount (n + 1) (2 * q + 1) = bitPopcount n q + 1 := by
  dsimp only [bitPopcount]
  rw [List.range_succ_eq_map, List.filter_cons, List.filter_cons]
  have hz := testBit_two_mul_zero q
  simp only [hz.1, hz.2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
  have hf0 : (List.map Nat.succ (List.range n)).filter (fun i => (2 * q).testBit i) =
      List.map Nat.succ ((List.range n).filter (fun k => q.testBit k)) := by
    rw [List.filter_map]; congr 2; ext k; exact (testBit_two_mul_succ q k).1
  have hf1 : (List.map Nat.succ (List.range n)).filter (fun i => (2 * q + 1).testBit i) =
      List.map Nat.succ ((List.range n).filter (fun k => q.testBit k)) := by
    rw [List.filter_map]; congr 2; ext k; exact (testBit_two_mul_succ q k).2
  rw [hf0, hf1, List.length_map]
  exact ⟨rfl, rfl⟩

private theorem bitPopcount_moments (n : Nat) :
    (∑ a ∈ Finset.range (2 ^ n), (2 * (bitPopcount n a : Int) - (n : Int)) = 0) ∧
    (∑ a ∈ Finset.range (2 ^ n), (2 * (bitPopcount n a : Int) - (n : Int)) ^ 2 =
      (n : Int) * ((2 ^ n : Nat) : Int)) := by
  induction n with
  | zero => simp [bitPopcount]
  | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      constructor
      · rw [sum_range_two_pow_succ]
        have hstep : ∀ q : Nat,
            (2 * (bitPopcount (n + 1) (2 * q) : Int) - ((n + 1 : Nat) : Int)) +
              (2 * (bitPopcount (n + 1) (2 * q + 1) : Int) - ((n + 1 : Nat) : Int)) =
            2 * (2 * (bitPopcount n q : Int) - (n : Int)) := by
          intro q
          obtain ⟨h0, h1⟩ := bitPopcount_two_mul n q
          rw [h0, h1]
          push_cast; ring
        simp_rw [hstep, ← Finset.mul_sum, ih1, mul_zero]
      · rw [sum_range_two_pow_succ]
        have hstep : ∀ q : Nat,
            (2 * (bitPopcount (n + 1) (2 * q) : Int) - ((n + 1 : Nat) : Int)) ^ 2 +
              (2 * (bitPopcount (n + 1) (2 * q + 1) : Int) - ((n + 1 : Nat) : Int)) ^ 2 =
            2 * (2 * (bitPopcount n q : Int) - (n : Int)) ^ 2 + 2 := by
          intro q
          obtain ⟨h0, h1⟩ := bitPopcount_two_mul n q
          rw [h0, h1]
          push_cast; ring
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ih2, Finset.sum_const,
          Finset.card_range, Int.nsmul_eq_mul]
        push_cast [Nat.pow_succ]; ring

private theorem bitPopcount_low_tail {n : Nat} (hn : 19 ≤ n) :
    2 * ((Finset.range (2 ^ n)).filter (fun a => decide (3 * bitPopcount n a < n))).card <
      2 ^ n := by
  let B := (Finset.range (2 ^ n)).filter (fun a => decide (3 * bitPopcount n a < n))
  have hsq_le : ∀ a ∈ B, (n : Int) ^ 2 ≤ 9 * (2 * (bitPopcount n a : Int) - (n : Int)) ^ 2 := by
    intro a ha
    have hlt : 3 * bitPopcount n a < n := of_decide_eq_true (Finset.mem_filter.mp ha).2
    have h1 : (n : Int) ≤ 3 * ((n : Int) - 2 * (bitPopcount n a : Int)) := by omega
    have h2 : (n : Int) ^ 2 ≤ (3 * ((n : Int) - 2 * (bitPopcount n a : Int))) ^ 2 := by
      nlinarith
    calc (n : Int) ^ 2 ≤ (3 * ((n : Int) - 2 * (bitPopcount n a : Int))) ^ 2 := h2
      _ = 9 * (2 * (bitPopcount n a : Int) - (n : Int)) ^ 2 := by ring
  have hsum1 : (B.card : Int) * (n : Int) ^ 2 ≤
      ∑ a ∈ B, 9 * (2 * (bitPopcount n a : Int) - (n : Int)) ^ 2 := by
    calc (B.card : Int) * (n : Int) ^ 2 = ∑ _ ∈ B, (n : Int) ^ 2 := by simp
      _ ≤ ∑ a ∈ B, 9 * (2 * (bitPopcount n a : Int) - (n : Int)) ^ 2 := Finset.sum_le_sum hsq_le
  have hsum2 : ∑ a ∈ B, 9 * (2 * (bitPopcount n a : Int) - (n : Int)) ^ 2 ≤
      ∑ a ∈ Finset.range (2 ^ n), 9 * (2 * (bitPopcount n a : Int) - (n : Int)) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
  have hmom := (bitPopcount_moments n).2
  have hsum3 : ∑ a ∈ Finset.range (2 ^ n), 9 * (2 * (bitPopcount n a : Int) - (n : Int)) ^ 2 =
      9 * (n : Int) * ((2 ^ n : Nat) : Int) := by
    rw [← Finset.mul_sum, hmom]; ring
  have htot : (B.card : Int) * (n : Int) ^ 2 ≤ 9 * (n : Int) * ((2 ^ n : Nat) : Int) :=
    le_trans hsum1 (le_trans hsum2 (le_of_eq hsum3))
  have hnat : B.card * n ^ 2 ≤ 9 * n * 2 ^ n := by exact_mod_cast htot
  have hn_pos : 0 < n := by omega
  have hdiv : B.card * n ≤ 9 * 2 ^ n := by
    have : B.card * n * n ≤ 9 * 2 ^ n * n := by
      calc B.card * n * n = B.card * n ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
        _ ≤ 9 * n * 2 ^ n := hnat
        _ = 9 * 2 ^ n * n := by ac_rfl
    exact Nat.le_of_mul_le_mul_right this hn_pos
  have h2pow : 0 < 2 ^ n := Nat.pow_pos (by omega)
  have h19 : 19 * B.card ≤ B.card * n := by
    calc 19 * B.card = B.card * 19 := Nat.mul_comm _ _
      _ ≤ B.card * n := Nat.mul_le_mul_left _ hn
  have h19_le : 19 * B.card ≤ 9 * 2 ^ n := le_trans h19 hdiv
  change 2 * B.card < 2 ^ n
  omega

private theorem weighted_prod_sum_eq (n : Nat) (f : Nat → Bool → Nat) :
    ∑ a ∈ Finset.range (2 ^ n), (∏ u ∈ Finset.range n, f u (a.testBit u)) =
      ∏ u ∈ Finset.range n, (f u false + f u true) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
      rw [sum_range_two_pow_succ]
      have hterm : ∀ q : Nat,
          (∏ u ∈ Finset.range (n + 1), f u ((2 * q).testBit u)) +
            (∏ u ∈ Finset.range (n + 1), f u ((2 * q + 1).testBit u)) =
          (f 0 false + f 0 true) * ∏ u ∈ Finset.range n, f (u + 1) (q.testBit u) := by
        intro q
        rw [Finset.prod_range_succ', Finset.prod_range_succ']
        have hz := testBit_two_mul_zero q
        simp only [hz.1, hz.2]
        have hp0 : (∏ k ∈ Finset.range n, f (k + 1) ((2 * q).testBit (k + 1))) =
            ∏ k ∈ Finset.range n, f (k + 1) (q.testBit k) :=
          Finset.prod_congr rfl fun k _ => by rw [(testBit_two_mul_succ q k).1]
        have hp1 : (∏ k ∈ Finset.range n, f (k + 1) ((2 * q + 1).testBit (k + 1))) =
            ∏ k ∈ Finset.range n, f (k + 1) (q.testBit k) :=
          Finset.prod_congr rfl fun k _ => by rw [(testBit_two_mul_succ q k).2]
        rw [hp0, hp1]; ring
      simp_rw [hterm, ← Finset.mul_sum, ih (fun u b => f (u + 1) b), Finset.prod_range_succ']
      rw [Nat.mul_comm]

private theorem req_bit_count (M : Nat) (req : List (Nat × Bool))
    (hnd : (req.map Prod.fst).Nodup) (hlt : ∀ p ∈ req, p.1 < M) :
    ((Finset.range (2 ^ M)).filter (fun b => req.all (fun p => b.testBit p.1 == p.2))).card *
      2 ^ req.length = 2 ^ M := by
  let g (i : Nat) (bit : Bool) : Nat :=
    match req.find? (fun p => decide (p.1 = i)) with
    | none => 1
    | some p => if bit == p.2 then 2 else 0
  have hfind : ∀ p ∈ req, req.find? (fun q => decide (q.1 = p.1)) = some p := by
    intro p hp
    rcases hf : req.find? (fun q => decide (q.1 = p.1)) with _ | q
    · exfalso; have h := List.find?_eq_none.mp hf p hp; simp at h
    · have hq_mem := List.mem_of_find?_eq_some hf
      have hq_eq : q.1 = p.1 := by
        have hpred := List.find?_some hf
        simp only [decide_eq_true_eq] at hpred
        exact hpred
      have hinj : ∀ a ∈ req, ∀ b ∈ req, a.1 = b.1 → a = b := by
        clear * - hnd
        induction req with
        | nil => intro a ha; cases ha
        | cons x xs ih =>
            intro a ha b hb hab
            simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
            rcases List.mem_cons.mp ha with rfl | ha' <;>
              rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact absurd ⟨b, hb', hab.symm⟩ hnd.1
            · exact absurd ⟨a, ha', hab⟩ hnd.1
            · exact ih hnd.2 a ha' b hb' hab
      have heq := hinj q hq_mem p hp hq_eq
      subst heq
      exact hf
  have hsum_g : ∀ i, g i false + g i true = 2 := by
    intro i
    dsimp only [g]
    cases req.find? (fun p => decide (p.1 = i)) with
    | none => rfl
    | some p => rcases p with ⟨_, false | true⟩ <;> simp
  have hprod_eq : ∀ b : Nat,
      (∏ i ∈ Finset.range M, g i (b.testBit i)) =
        if req.all (fun p => b.testBit p.1 == p.2) then 2 ^ req.length else 0 := by
    intro b
    let Sreq : Finset Nat := (req.map Prod.fst).toFinset
    have hSsub : Sreq ⊆ Finset.range M := fun i hi => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact Finset.mem_range.mpr (hlt p hp)
    have hScard : Sreq.card = req.length := by
      rw [List.toFinset_card_of_nodup hnd, List.length_map]
    rw [← Finset.prod_sdiff hSsub]
    have hrest : ∏ i ∈ Finset.range M \ Sreq, g i (b.testBit i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hni : i ∉ req.map Prod.fst := fun hm =>
        (Finset.mem_sdiff.mp hi).2 (List.mem_toFinset.mpr hm)
      have hfn : req.find? (fun p => decide (p.1 = i)) = none :=
        List.find?_eq_none.mpr fun p hp => by
          simp; intro heq; exact hni (List.mem_map.mpr ⟨p, hp, heq⟩)
      dsimp only [g]; rw [hfn]
    rw [hrest, Nat.one_mul]
    by_cases hall : req.all (fun p => b.testBit p.1 == p.2) = true
    · simp only [hall, ↓reduceIte]
      have htwo : ∏ i ∈ Sreq, g i (b.testBit i) = ∏ _ ∈ Sreq, 2 := by
        apply Finset.prod_congr rfl
        intro i hi
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
        have hsat := List.all_eq_true.mp hall p hp
        dsimp only [g]; simp only [hfind p hp, hsat, ↓reduceIte]
      rw [htwo, Finset.prod_const, hScard]
    · have hall_f : req.all (fun p => b.testBit p.1 == p.2) = false :=
        Bool.eq_false_iff.mpr hall
      simp only [hall_f, Bool.false_eq_true, ↓reduceIte]
      have hne_all : ¬ req.all (fun p => b.testBit p.1 == p.2) = true := hall
      rw [List.all_eq_true, not_forall] at hne_all
      obtain ⟨p, hp⟩ := hne_all
      rw [not_imp] at hp
      obtain ⟨hp_mem, hbad⟩ := hp
      have hbad_f : (b.testBit p.1 == p.2) = false := Bool.eq_false_iff.mpr hbad
      refine Finset.prod_eq_zero (i := p.1)
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp_mem, rfl⟩)) ?_
      dsimp only [g]
      have hfp := hfind p hp_mem
      simp only [hfp, hbad_f, Bool.false_eq_true, ↓reduceIte]
  have h1 := weighted_prod_sum_eq M g
  simp_rw [hprod_eq, hsum_g, Finset.prod_const, Finset.card_range] at h1
  have hsum_ite : ∑ b ∈ Finset.range (2 ^ M),
      (if req.all (fun p => b.testBit p.1 == p.2) then 2 ^ req.length else 0) =
      ((Finset.range (2 ^ M)).filter (fun b => req.all (fun p => b.testBit p.1 == p.2))).card *
        2 ^ req.length := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Nat.nsmul_eq_mul,
      mul_comm]
  rw [hsum_ite] at h1
  exact h1

private noncomputable def setOfBits {s : Nat} (_hs : 0 < s) (a : Nat) : Finset (Fin s) :=
  Finset.univ.filter fun u => if u.val = s - 1 then true else a.testBit u.val

private theorem lastU_mem_setOfBits {s : Nat} (hs : 0 < s) (a : Nat) :
    (⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : Fin s) ∈ setOfBits hs a := by
  simp [setOfBits]

private theorem card_setOfBits_ge {s : Nat} (hs : 0 < s) (a : Nat) :
    bitPopcount (s - 1) a + 1 ≤ (setOfBits hs a).card := by
  let f : Nat → Fin s := fun i => if hi : i < s then ⟨i, hi⟩ else ⟨0, hs⟩
  let A0 := (Finset.range (s - 1)).filter (fun i => a.testBit i)
  have hinj : Set.InjOn f A0 := fun x hx y hy hxy => by
    have hx' : x < s := Nat.lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      (Nat.sub_le s 1)
    have hy' : y < s := Nat.lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
      (Nat.sub_le s 1)
    simp only [f, hx', hy', ↓reduceDIte, Fin.mk.injEq] at hxy
    exact hxy
  have hsub : insert (⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : Fin s) (A0.image f) ⊆
      setOfBits hs a := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | himg
    · exact lastU_mem_setOfBits hs a
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp himg
      obtain ⟨hir, hit⟩ := Finset.mem_filter.mp hi
      have hlt_s1 : i < s - 1 := Finset.mem_range.mp hir
      have hlt_s : i < s := by omega
      have hne : i ≠ s - 1 := by omega
      simp only [setOfBits, Finset.mem_filter, Finset.mem_univ, true_and, f, hlt_s, ↓reduceDIte,
        hne, ↓reduceIte, hit]
  have hnot : (⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ : Fin s) ∉ A0.image f := by
    intro himg
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp himg
    have hlt_s1 : i < s - 1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hlt_s : i < s := by omega
    simp only [f, hlt_s, ↓reduceDIte, Fin.mk.injEq] at heq
    omega
  have hcardA0 : A0.card = bitPopcount (s - 1) a := by
    dsimp only [A0, bitPopcount]
    have hndA : ((List.range (s - 1)).filter (fun i => a.testBit i)).Nodup :=
      (List.nodup_range (n := s - 1)).filter _
    rw [← List.toFinset_card_of_nodup hndA]
    congr 1; ext i; simp
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj, hcardA0] at hle
  exact hle

private def sigmaOfBits (M b : Nat) (x : Fin M) : Bool :=
  b.testBit x.val

private theorem decodeRRefSym_eq_p_imp {n m s : Nat} {x : Fin (rrefVarCount n m s)} {u : Fin s}
    (h : decodeRRefSym x = .p u) : x = rrefVarP u := by
  dsimp only [decodeRRefSym] at h
  split_ifs at h with h0 h1 h2 h3 h4 h5
  all_goals cases h
  apply Fin.ext
  dsimp only [rrefVarP]
  have h5' : ¬ x.val < refVarCount n m s := h5
  omega

private theorem nodup_map_fst_of_inj {α : Type _} (l : List α) (f : α → Nat × Bool)
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, (f x).1 = (f y).1 → x = y) :
    ((l.map f).map Prod.fst).Nodup := by
  rw [List.map_map]
  induction l with
  | nil => simp
  | cons u us ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, Function.comp_def] at hnd ⊢
      refine ⟨?_, ih hnd.2 fun a ha b hb =>
        hinj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)⟩
      rintro ⟨v, hv, hveq⟩
      have hu_eq : v = u :=
        hinj v (List.mem_cons_of_mem _ hv) u List.mem_cons_self hveq
      subst hu_eq; exact hnd.1 hv

private theorem clause_fail_count_le {n m s k : Nat} (hs : 0 < s)
    (C : Clause (rrefVarCount n m s)) (uList : List (Fin (s - 1)))
    (hnd : uList.Nodup) (hlen : uList.length = k)
    (hmem : ∀ u ∈ uList, ∃ lt ∈ C, rrefMentionIndex lt.var = ⟨u.val, by omega⟩) :
    4 ^ k * ((Finset.range (2 ^ (s - 1)) ×ˢ Finset.range (2 ^ rrefVarCount n m s)).filter
      (fun ab => !(clauseSat (rrefRho (setOfBits hs ab.1)
        (sigmaOfBits (rrefVarCount n m s) ab.2)) C))).card ≤
      3 ^ k * 2 ^ ((s - 1) + rrefVarCount n m s) := by
  classical
  let M := rrefVarCount n m s
  let s0 := s - 1
  let pick (u : Fin s0) : Lit M :=
    if h : u ∈ uList then Classical.choose (hmem u h)
    else ⟨⟨0, by dsimp [M, rrefVarCount, refVarCount]; omega⟩, false⟩
  have hpick_spec : ∀ u ∈ uList, pick u ∈ C ∧ rrefMentionIndex (pick u).var = ⟨u.val, by omega⟩ := by
    intro u hu
    dsimp only [pick]
    simp only [hu, ↓reduceDIte]
    exact Classical.choose_spec (hmem u hu)
  let reqOf (a : Nat) : Option (List (Nat × Bool)) :=
    if hP : ∃ u ∈ uList, (pick u).var = rrefVarP ⟨u.val, by omega⟩ ∧
        (a.testBit u.val == (pick u).sign) then none
    else some ((uList.filter (fun u =>
        !decide ((pick u).var = rrefVarP ⟨u.val, by omega⟩) && !(a.testBit u.val))).map
      fun u => ((pick u).var.val, !(pick u).sign))
  have hbad_sub : ∀ (a : Nat),
      ((Finset.range (2 ^ M)).filter (fun b => !(clauseSat (rrefRho (setOfBits hs a)
        (sigmaOfBits M b)) C))).card * 2 ^ k ≤
        (match reqOf a with
         | none => 0
         | some req => 2 ^ M * 2 ^ (k - req.length)) := by
    intro a
    cases hreq : reqOf a with
    | none =>
        have hP : ∃ u ∈ uList, (pick u).var = rrefVarP ⟨u.val, by omega⟩ ∧
            (a.testBit u.val == (pick u).sign) := by
          dsimp only [reqOf] at hreq
          by_cases h : ∃ u ∈ uList, (pick u).var = rrefVarP ⟨u.val, by omega⟩ ∧
              (a.testBit u.val == (pick u).sign)
          · exact h
          · simp only [h, ↓reduceDIte] at hreq; cases hreq
        obtain ⟨u, hu, hvar, hbit⟩ := hP
        have hsatC : ∀ b, clauseSat (rrefRho (setOfBits hs a) (sigmaOfBits M b)) C = true := by
          intro b
          refine (clauseSat_eq_true_iff _ C).mpr ⟨pick u, (hpick_spec u hu).1, ?_⟩
          rw [hvar, rrefRho_p_true]
          have hmemS : (⟨u.val, by omega⟩ : Fin s) ∈ setOfBits hs a ↔ a.testBit u.val = true := by
            simp [setOfBits, show u.val ≠ s - 1 by omega]
          have hdec : decide ((⟨u.val, by omega⟩ : Fin s) ∈ setOfBits hs a) = a.testBit u.val := by
            by_cases hb : a.testBit u.val <;> simp [hmemS, hb]
          rw [hdec, eq_of_beq hbit]
        have hemp : ((Finset.range (2 ^ M)).filter (fun b => !(clauseSat (rrefRho (setOfBits hs a)
            (sigmaOfBits M b)) C))) = ∅ := by
          ext b; simp [hsatC b]
        rw [hemp]; simp
    | some req =>
        dsimp only [reqOf] at hreq
        by_cases hP : ∃ u ∈ uList, (pick u).var = rrefVarP ⟨u.val, by omega⟩ ∧
            (a.testBit u.val == (pick u).sign)
        · simp only [hP, ↓reduceDIte] at hreq; cases hreq
        · simp only [hP, ↓reduceDIte, Option.some.injEq] at hreq
          subst hreq
          dsimp only
          let uf := uList.filter (fun u =>
            !decide ((pick u).var = rrefVarP ⟨u.val, by omega⟩) && !(a.testBit u.val))
          have huf_nd : uf.Nodup := hnd.filter _
          have huf_len : uf.length ≤ k := by rw [← hlen]; exact List.length_filter_le _ _
          have hvar_inj : ∀ u1 ∈ uf, ∀ u2 ∈ uf, (pick u1).var = (pick u2).var → u1 = u2 := by
            intro u1 h1 u2 h2 heqv
            have hm1 := (hpick_spec u1 (List.mem_filter.mp h1).1).2
            have hm2 := (hpick_spec u2 (List.mem_filter.mp h2).1).2
            rw [heqv, hm2] at hm1
            exact Fin.ext (congrArg Fin.val hm1).symm
          have hreq_nd : ((((uf.map fun u => ((pick u).var.val, !(pick u).sign))).map Prod.fst)).Nodup :=
            nodup_map_fst_of_inj uf (fun u => ((pick u).var.val, !(pick u).sign)) huf_nd
              fun u1 h1 u2 h2 heq => hvar_inj u1 h1 u2 h2 (Fin.ext heq)
          have hreq_lt : ∀ p ∈ uf.map (fun u => ((pick u).var.val, !(pick u).sign)), p.1 < M := by
            intro p hp; obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp; exact (pick u).var.isLt
          have hsub : (Finset.range (2 ^ M)).filter (fun b =>
                !(clauseSat (rrefRho (setOfBits hs a) (sigmaOfBits M b)) C)) ⊆
              (Finset.range (2 ^ M)).filter (fun b =>
                (uf.map fun u => ((pick u).var.val, !(pick u).sign)).all
                  (fun p => b.testBit p.1 == p.2)) := by
            intro b hb
            obtain ⟨hbr, hbsat⟩ := Finset.mem_filter.mp hb
            refine Finset.mem_filter.mpr ⟨hbr, List.all_eq_true.mpr fun p hp => ?_⟩
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
            obtain ⟨hu_in, hcond⟩ := List.mem_filter.mp hu
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
            have hmem_notin : (⟨u.val, by omega⟩ : Fin s) ∉ setOfBits hs a := by
              simp [setOfBits, show u.val ≠ s - 1 by omega, hcond.2]
            have hρ_val : rrefRho (setOfBits hs a) (sigmaOfBits M b) (pick u).var =
                some (b.testBit (pick u).var.val) := by
              dsimp only [rrefRho, sigmaOfBits]
              have hidx := (hpick_spec u hu_in).2
              dsimp only [rrefMentionIndex] at hidx
              rcases hsym : decodeRRefSym (pick u).var with
                ⟨u0, i0, b0⟩ | ⟨u0, i0⟩ | ⟨u0, j0⟩ | ⟨u0, v0⟩ | ⟨u0, v0⟩ | ⟨u0⟩
              · rw [hsym] at hidx; change u0 = ⟨u.val, by omega⟩ at hidx; rw [hidx]
                simp only [hmem_notin, ↓reduceIte]
              · rw [hsym] at hidx; change u0 = ⟨u.val, by omega⟩ at hidx; rw [hidx]
                simp only [hmem_notin, ↓reduceIte]
              · rw [hsym] at hidx; change u0 = ⟨u.val, by omega⟩ at hidx; rw [hidx]
                simp only [hmem_notin, ↓reduceIte]
              · rw [hsym] at hidx; change u0 = ⟨u.val, by omega⟩ at hidx; rw [hidx]
                simp only [hmem_notin, ↓reduceIte]
              · rw [hsym] at hidx; change u0 = ⟨u.val, by omega⟩ at hidx; rw [hidx]
                simp only [hmem_notin, ↓reduceIte]
              · exfalso; apply hcond.1
                rw [hsym] at hidx; change u0 = ⟨u.val, by omega⟩ at hidx
                rw [decodeRRefSym_eq_p_imp hsym, hidx]
            have hnot_sat : (rrefRho (setOfBits hs a) (sigmaOfBits M b) (pick u).var ==
                some (pick u).sign) = false := by
              by_contra ht
              have ht' : clauseSat (rrefRho (setOfBits hs a) (sigmaOfBits M b)) C = true :=
                (clauseSat_eq_true_iff _ C).mpr
                  ⟨pick u, (hpick_spec u hu_in).1, beq_iff_eq.mp (Bool.eq_true_of_not_eq_false ht)⟩
              rw [ht'] at hbsat; cases hbsat
            rw [hρ_val] at hnot_sat
            cases hsgn : (pick u).sign <;> cases hbt : b.testBit (pick u).var.val <;>
              simp_all
          have hcnt := req_bit_count M _ hreq_nd hreq_lt
          rw [List.length_map] at hcnt
          have hcard_le := Finset.card_le_card hsub
          calc ((Finset.range (2 ^ M)).filter _).card * 2 ^ k
              ≤ ((Finset.range (2 ^ M)).filter (fun b =>
                  (uf.map fun u => ((pick u).var.val, !(pick u).sign)).all
                    (fun p => b.testBit p.1 == p.2))).card *
                  (2 ^ uf.length * 2 ^ (k - uf.length)) := by
                rw [← Nat.pow_add, Nat.add_sub_cancel' huf_len]
                exact Nat.mul_le_mul_right _ hcard_le
            _ = (((Finset.range (2 ^ M)).filter _).card * 2 ^ uf.length) * 2 ^ (k - uf.length) := by
                ring
            _ = 2 ^ M * 2 ^ (k - uf.length) := by rw [hcnt]
            _ = 2 ^ M * 2 ^ (k - (uf.map fun u => ((pick u).var.val, !(pick u).sign)).length) := by
                rw [List.length_map]
  -- Now express the bound cleanly via `weighted_prod_sum_eq`:
  let weight (u : Nat) (bit : Bool) : Nat :=
    if hu : u < s0 then
      if hmem : (⟨u, hu⟩ : Fin s0) ∈ uList then
        if (pick ⟨u, hu⟩).var = rrefVarP ⟨u, by omega⟩ then
          if bit == (pick ⟨u, hu⟩).sign then 0 else 2
        else if bit then 2 else 1
      else 2
    else 2
  have hweight_sum : ∀ u, weight u false + weight u true ≤ 4 := fun u => by
    dsimp only [weight]
    split_ifs <;> omega
  have hweight_in : ∀ u : Fin s0, u ∈ uList → weight u.val false + weight u.val true ≤ 3 := by
    intro u hu
    dsimp only [weight]
    simp only [u.isLt, ↓reduceDIte, hu]
    by_cases hp : (pick u).var = rrefVarP ⟨u.val, by omega⟩
    · simp only [hp, ↓reduceIte]; cases (pick u).sign <;> decide
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]; simp
  have hmatch_a : ∀ a : Nat,
      (match reqOf a with
       | none => 0
       | some req => 2 ^ M * 2 ^ (k - req.length)) * 2 ^ s0 ≤
      2 ^ M * 2 ^ k * ∏ u ∈ Finset.range s0, weight u (a.testBit u) := by
    intro a
    cases hreq : reqOf a with
    | none => simp
    | some req =>
        dsimp only [reqOf] at hreq
        by_cases hP : ∃ u ∈ uList, (pick u).var = rrefVarP ⟨u.val, by omega⟩ ∧
            (a.testBit u.val == (pick u).sign)
        · simp only [hP, ↓reduceDIte] at hreq; cases hreq
        · simp only [hP, ↓reduceDIte, Option.some.injEq] at hreq
          subst hreq
          dsimp only
          let uf := uList.filter (fun u =>
            !decide ((pick u).var = rrefVarP ⟨u.val, by omega⟩) && !(a.testBit u.val))
          have huf_le : uf.length ≤ k := by rw [← hlen]; exact List.length_filter_le _ _
          -- Factor `∏ u ∈ range s0, weight u` over `uList.map Fin.val` vs complement:
          let U : Finset Nat := (uList.map Fin.val).toFinset
          have hU_sub : U ⊆ Finset.range s0 := fun i hi => by
            obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
            exact Finset.mem_range.mpr u.isLt
          have hU_nd : (uList.map Fin.val).Nodup := hnd.map Fin.val_injective
          have hU_card : U.card = k := by
            rw [List.toFinset_card_of_nodup hU_nd, List.length_map, hlen]
          have hprod_split := Finset.prod_sdiff hU_sub (f := fun u => weight u (a.testBit u))
          have hsdiff_card : (Finset.range s0 \ U).card = s0 - k := by
            have h_c := Finset.card_sdiff_add_card_eq_card hU_sub
            rw [Finset.card_range, hU_card] at h_c
            omega
          have hsdiff_prod : ∏ u ∈ Finset.range s0 \ U, weight u (a.testBit u) = 2 ^ (s0 - k) := by
            have h2 : ∀ u ∈ Finset.range s0 \ U, weight u (a.testBit u) = 2 := by
              intro u hu
              obtain ⟨hur, hun⟩ := Finset.mem_sdiff.mp hu
              have hu_lt := Finset.mem_range.mp hur
              have hnot : (⟨u, hu_lt⟩ : Fin s0) ∉ uList := fun hm =>
                hun (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hm, rfl⟩))
              dsimp only [weight]; simp only [hu_lt, ↓reduceDIte, hnot]
            rw [Finset.prod_congr rfl h2, Finset.prod_const, hsdiff_card]
          let UF : Finset Nat := (uf.map Fin.val).toFinset
          have hUF_sub : UF ⊆ U := fun i hi => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
            exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, (List.mem_filter.mp hu).1, rfl⟩)
          have hUF_card : UF.card = uf.length := by
            rw [List.toFinset_card_of_nodup ((hnd.filter _).map Fin.val_injective), List.length_map]
          have hU_split := Finset.prod_sdiff hUF_sub (f := fun u => weight u (a.testBit u))
          have hUF_prod : ∏ u ∈ UF, weight u (a.testBit u) = 1 := by
            apply Finset.prod_eq_one
            intro i hi
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
            obtain ⟨hu_in, hcond⟩ := List.mem_filter.mp hu
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hcond
            dsimp only [weight]
            simp only [u.isLt, ↓reduceDIte, hu_in, hcond.1, Bool.false_eq_true, ↓reduceIte, hcond.2]
          have hUdiff_prod : ∏ u ∈ U \ UF, weight u (a.testBit u) = 2 ^ (k - uf.length) := by
            have h2 : ∀ i ∈ U \ UF, weight i (a.testBit i) = 2 := by
              intro i hi
              obtain ⟨hiU, hiUF⟩ := Finset.mem_sdiff.mp hi
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hiU)
              have hnot_uf : u ∉ uf := fun hm =>
                hiUF (List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hm, rfl⟩))
              have hbit_or : (pick u).var = rrefVarP ⟨u.val, by omega⟩ ∨ a.testBit u.val = true := by
                by_contra hn
                rw [not_or] at hn
                apply hnot_uf
                exact List.mem_filter.mpr ⟨hu, by simp [hn.1, hn.2]⟩
              dsimp only [weight]
              have hlt_u : u.val < s0 := u.isLt
              have hu_u : (⟨u.val, hlt_u⟩ : Fin s0) ∈ uList := by simpa using hu
              simp only [hlt_u, ↓reduceDIte, hu_u]
              rcases hbit_or with hp | ht
              · have hp' : (pick ⟨u.val, hlt_u⟩).var = rrefVarP ⟨u.val, by omega⟩ := by simpa using hp
                simp only [hp', ↓reduceIte]
                have hne : (a.testBit u.val == (pick u).sign) = false :=
                  Bool.eq_false_iff.mpr fun hb => hP ⟨u, hu, hp, hb⟩
                simpa using hne
              · simp only [ht, ↓reduceIte]
                split_ifs with hp heq
                · exact absurd heq (fun hb => hP ⟨u, hu, by simpa using hp, by simpa [ht] using hb⟩)
                · rfl
                · rfl
            have hU_diff_c : (U \ UF).card = k - uf.length := by
              have h_c := Finset.card_sdiff_add_card_eq_card hUF_sub
              rw [hU_card, hUF_card] at h_c
              omega
            rw [Finset.prod_congr rfl h2, Finset.prod_const, hU_diff_c]
          have hprod_val : (∏ u ∈ Finset.range s0, weight u (a.testBit u)) =
              2 ^ (k - uf.length) * 2 ^ (s0 - k) := by
            rw [← hprod_split, hsdiff_prod, ← hU_split, hUF_prod, Nat.mul_one, hUdiff_prod,
              Nat.mul_comm]
          have hk_le : k ≤ s0 := by
            rw [← hU_card]
            calc U.card ≤ (Finset.range s0).card := Finset.card_le_card hU_sub
              _ = s0 := Finset.card_range s0
          rw [List.length_map, hprod_val]
          have hpow_s0 : 2 ^ s0 = 2 ^ k * 2 ^ (s0 - k) := by
            rw [← Nat.pow_add, Nat.add_sub_cancel' hk_le]
          rw [hpow_s0]
          change (2 ^ M * 2 ^ (k - uf.length)) * (2 ^ k * 2 ^ (s0 - k)) ≤
            2 ^ M * 2 ^ k * (2 ^ (k - uf.length) * 2 ^ (s0 - k))
          exact Nat.le_of_eq (by ac_rfl)
  have hsum_ab : ((Finset.range (2 ^ s0) ×ˢ Finset.range (2 ^ M)).filter
      (fun ab => !(clauseSat (rrefRho (setOfBits hs ab.1) (sigmaOfBits M ab.2)) C))).card *
        2 ^ k * 2 ^ s0 ≤
      2 ^ M * 2 ^ k * ∑ a ∈ Finset.range (2 ^ s0), ∏ u ∈ Finset.range s0, weight u (a.testBit u) := by
    have hcard_sum : ((Finset.range (2 ^ s0) ×ˢ Finset.range (2 ^ M)).filter
        (fun ab => !(clauseSat (rrefRho (setOfBits hs ab.1) (sigmaOfBits M ab.2)) C))).card =
        ∑ a ∈ Finset.range (2 ^ s0), ((Finset.range (2 ^ M)).filter (fun b =>
          !(clauseSat (rrefRho (setOfBits hs a) (sigmaOfBits M b)) C))).card := by
      rw [Finset.card_filter, Finset.sum_product]
      congr 1; ext a
      rw [← Finset.card_filter]
    rw [hcard_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    have h1 := Nat.mul_le_mul_right (2 ^ s0) (hbad_sub a)
    have h2 := hmatch_a a
    calc ((Finset.range (2 ^ M)).filter (fun b =>
            !(clauseSat (rrefRho (setOfBits hs a) (sigmaOfBits M b)) C))).card * 2 ^ k * 2 ^ s0
        ≤ (match reqOf a with
            | none => 0
            | some req => 2 ^ M * 2 ^ (k - req.length)) * 2 ^ s0 := h1
      _ ≤ 2 ^ M * 2 ^ k * ∏ u ∈ Finset.range s0, weight u (a.testBit u) := h2
  have hw_sum : ∑ a ∈ Finset.range (2 ^ s0), ∏ u ∈ Finset.range s0, weight u (a.testBit u) ≤
      4 ^ (s0 - k) * 3 ^ k := by
    rw [weighted_prod_sum_eq]
    let U : Finset Nat := (uList.map Fin.val).toFinset
    have hU_sub : U ⊆ Finset.range s0 := fun i hi => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact Finset.mem_range.mpr u.isLt
    have hU_nd : (uList.map Fin.val).Nodup := hnd.map Fin.val_injective
    have hU_card : U.card = k := by
      rw [List.toFinset_card_of_nodup hU_nd, List.length_map, hlen]
    rw [← Finset.prod_sdiff hU_sub]
    have hsdiff_card' : (Finset.range s0 \ U).card = s0 - k := by
      have h_c := Finset.card_sdiff_add_card_eq_card hU_sub
      rw [Finset.card_range, hU_card] at h_c
      omega
    have hcomp : ∏ u ∈ Finset.range s0 \ U, (weight u false + weight u true) ≤ 4 ^ (s0 - k) := by
      calc ∏ u ∈ Finset.range s0 \ U, (weight u false + weight u true)
          ≤ ∏ _ ∈ Finset.range s0 \ U, 4 :=
            Finset.prod_le_prod fun u _ => hweight_sum u
        _ = 4 ^ (Finset.range s0 \ U).card := Finset.prod_const _
        _ = 4 ^ (s0 - k) := by rw [hsdiff_card']
    have hin : ∏ u ∈ U, (weight u false + weight u true) ≤ 3 ^ k := by
      calc ∏ u ∈ U, (weight u false + weight u true)
          ≤ ∏ _ ∈ U, 3 := by
            refine Finset.prod_le_prod fun i hi => ?_
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
            exact hweight_in u hu
        _ = 3 ^ U.card := Finset.prod_const _
        _ = 3 ^ k := by rw [hU_card]
    exact Nat.mul_le_mul hcomp hin
  let U : Finset Nat := (uList.map Fin.val).toFinset
  have hk_le : k ≤ s0 := by
    have hU_sub : U ⊆ Finset.range s0 := fun i hi => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact Finset.mem_range.mpr u.isLt
    have hU_card : U.card = k := by
      rw [List.toFinset_card_of_nodup (hnd.map Fin.val_injective), List.length_map, hlen]
    rw [← hU_card]; exact le_trans (Finset.card_le_card hU_sub) (by rw [Finset.card_range])
  have hmul_k := Nat.mul_le_mul_right (2 ^ k) (le_trans hsum_ab (Nat.mul_le_mul_left _ hw_sum))
  have h4k_lhs :
      ((Finset.range (2 ^ s0) ×ˢ Finset.range (2 ^ M)).filter
        (fun ab => !(clauseSat (rrefRho (setOfBits hs ab.1) (sigmaOfBits M ab.2)) C))).card *
          2 ^ k * 2 ^ s0 * 2 ^ k =
      4 ^ k * ((Finset.range (2 ^ s0) ×ˢ Finset.range (2 ^ M)).filter
        (fun ab => !(clauseSat (rrefRho (setOfBits hs ab.1) (sigmaOfBits M ab.2)) C))).card *
          2 ^ s0 := by
    have h4 : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← Nat.mul_pow]
    calc _ = ((Finset.range (2 ^ s0) ×ˢ Finset.range (2 ^ M)).filter
              (fun ab => !(clauseSat (rrefRho (setOfBits hs ab.1) (sigmaOfBits M ab.2)) C))).card *
              (2 ^ k * 2 ^ k) * 2 ^ s0 := by ac_rfl
      _ = _ := by rw [h4]; ac_rfl
  have h4s_rhs :
      2 ^ M * 2 ^ k * (4 ^ (s0 - k) * 3 ^ k) * 2 ^ k =
      3 ^ k * 2 ^ (s0 + M) * 2 ^ s0 := by
    have h4k : 2 ^ k * 2 ^ k = 4 ^ k := by rw [← Nat.mul_pow]
    have h4s : 4 ^ k * 4 ^ (s0 - k) = 4 ^ s0 := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hk_le]
    have h2s : 4 ^ s0 = 2 ^ s0 * 2 ^ s0 := by rw [← Nat.mul_pow]
    calc 2 ^ M * 2 ^ k * (4 ^ (s0 - k) * 3 ^ k) * 2 ^ k
        = 2 ^ M * ((2 ^ k * 2 ^ k) * 4 ^ (s0 - k)) * 3 ^ k := by ac_rfl
      _ = 2 ^ M * (4 ^ s0) * 3 ^ k := by rw [h4k, h4s]
      _ = 2 ^ M * (2 ^ s0 * 2 ^ s0) * 3 ^ k := by rw [h2s]
      _ = 3 ^ k * (2 ^ s0 * 2 ^ M) * 2 ^ s0 := by ac_rfl
      _ = 3 ^ k * 2 ^ (s0 + M) * 2 ^ s0 := by rw [Nat.pow_add]
  exact Nat.le_of_mul_le_mul_right (by rw [← h4k_lhs, ← h4s_rhs]; exact hmul_k)
    (Nat.pow_pos (by omega))

end RestrictionAndCounting

/-! ## Section 2: Atserias–Müller (2020) Lemma 10 (`RREF` Exponential Size Lower Bound) & Lemma 11 Wrapper -/

section RRefSizeLowerBound

private def rrefIndicesLt {n m s : Nat} (c : Clause (rrefVarCount n m s)) : List (Fin (s - 1)) :=
  ((c.map (fun lt => rrefMentionIndex lt.var)).dedup).filterMap fun u =>
    if hu : u.val < s - 1 then some ⟨u.val, hu⟩ else none

private theorem rrefIndicesLt_nodup {n m s : Nat} (c : Clause (rrefVarCount n m s)) :
    (rrefIndicesLt c).Nodup := by
  dsimp only [rrefIndicesLt]
  have hgen : ∀ l : List (Fin s), l.Nodup →
      (l.filterMap fun u => if hu : u.val < s - 1 then some (⟨u.val, hu⟩ : Fin (s - 1)) else none).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons u us ih =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.filterMap_cons]
        split_ifs with hu
        · simp only [List.nodup_cons]
          refine ⟨fun hm => ?_, ih hnd.2⟩
          obtain ⟨v, hv, hveq⟩ := List.mem_filterMap.mp hm
          split_ifs at hveq with hvlt
          · have h1 : (⟨v.val, hvlt⟩ : Fin (s - 1)) = ⟨u.val, hu⟩ := Option.some.inj hveq
            have : v = u := Fin.ext (congrArg (Fin.val (n := s - 1)) h1)
            exact hnd.1 (this ▸ hv)
        · exact ih hnd.2
  exact hgen _ (List.nodup_dedup _)

private theorem rrefIndicesLt_length_ge {n m s : Nat} (hs : 0 < s)
    (c : Clause (rrefVarCount n m s)) :
    rrefClauseIndexWidth c ≤ (rrefIndicesLt c).length + 1 := by
  classical
  dsimp only [rrefClauseIndexWidth, rrefIndicesLt]
  let ds := (c.map (fun lt => rrefMentionIndex lt.var)).dedup
  let f : Fin s → Option (Fin (s - 1)) := fun u =>
    if hu : u.val < s - 1 then some ⟨u.val, hu⟩ else none
  have hsub : ds.toFinset ⊆
      insert ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
        ((ds.filterMap f).toFinset.image (fun u => ⟨u.val, by omega⟩)) := by
    intro u hu
    by_cases hlt : u.val < s - 1
    · refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨u.val, hlt⟩, ?_, Fin.ext rfl⟩)
      exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨u, List.mem_toFinset.mp hu,
        by simp only [f, hlt, ↓reduceDIte]⟩)
    · have hu_val : u.val = s - 1 := by have := u.isLt; omega
      have heq : u = ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩ := Fin.ext hu_val
      rw [heq]; exact Finset.mem_insert_self _ _
  have hle := Finset.card_le_card hsub
  have h1 : ds.length = ds.toFinset.card :=
    (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm
  have h2 : ((ds.filterMap f).toFinset.image (fun u : Fin (s - 1) =>
      (⟨u.val, by omega⟩ : Fin s))).card ≤ (ds.filterMap f).length :=
    le_trans Finset.card_image_le (List.toFinset_card_le _)
  have h3 : (insert ⟨s - 1, Nat.sub_lt hs Nat.zero_lt_one⟩
      ((ds.filterMap f).toFinset.image (fun u : Fin (s - 1) =>
        (⟨u.val, by omega⟩ : Fin s)))).card ≤
      ((ds.filterMap f).toFinset.image (fun u : Fin (s - 1) =>
        (⟨u.val, by omega⟩ : Fin s))).card + 1 :=
    Finset.card_insert_le _ _
  change ds.length ≤ (ds.filterMap f).length + 1
  rw [h1]; omega

private theorem rrefIndicesLt_mem {n m s : Nat} (c : Clause (rrefVarCount n m s))
    {u : Fin (s - 1)} (hu : u ∈ rrefIndicesLt c) :
    ∃ lt ∈ c, rrefMentionIndex lt.var = ⟨u.val, by omega⟩ := by
  dsimp only [rrefIndicesLt] at hu
  obtain ⟨u0, hu0, hfe⟩ := List.mem_filterMap.mp hu
  split_ifs at hfe with hlt
  cases hfe
  obtain ⟨lt, hlt_c, hme⟩ := List.mem_map.mp (List.mem_dedup.mp hu0)
  exact ⟨lt, hlt_c, by rw [hme]⟩

/-- **Atserias–Müller (2020) Lemma 10 (`rref_unsat_size_lower_bound`):**
Whenever `F : CNF n` is unsatisfiable and `1 ≤ n`, `1 ≤ w`, `24 * n * w ≤ s ≤ 2 ^ n`, every
general DAG Resolution refutation `π : DAGResProof (rrefCNF F s)` satisfies the exponential
size bound `4 ^ (w - 1) ≤ 2 * 3 ^ (w - 1) * π.size`. -/
theorem rref_unsat_size_lower_bound {n s w : Nat}
    (hn : 1 ≤ n) (hw : 1 ≤ w) (hs1 : 24 * n * w ≤ s) (hs2 : s ≤ 2 ^ n)
    (F : CNF n) (hunsat : CNF.Unsatisfiable F)
    (π : DAGResProof (rrefCNF F s)) :
    4 ^ (w - 1) ≤ 2 * 3 ^ (w - 1) * π.size := by
  classical
  by_contra hsmall
  have hlt_small : 2 * 3 ^ (w - 1) * π.size < 4 ^ (w - 1) := Nat.lt_of_not_le hsmall
  have hs0_pos : 0 < s := by
    have : 24 ≤ 24 * n * w := by nlinarith
    omega
  let s0 := s - 1
  have hs0_19 : 19 ≤ s0 := by
    have : 24 ≤ 24 * n * w := by nlinarith
    omega
  let M := rrefVarCount n F.length s
  let Ω := Finset.range (2 ^ s0) ×ˢ Finset.range (2 ^ M)
  have hΩ_card : Ω.card = 2 ^ (s0 + M) := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.pow_add]
  let Bad1 := Ω.filter (fun ab => decide (3 * bitPopcount s0 ab.1 < s0))
  have hBad1_card : 2 * Bad1.card < 2 ^ (s0 + M) := by
    let B0 := (Finset.range (2 ^ s0)).filter (fun a => decide (3 * bitPopcount s0 a < s0))
    have hB_eq : Bad1 = B0 ×ˢ Finset.range (2 ^ M) := by
      ext ab; simp [Bad1, B0, Ω, Finset.mem_filter, Finset.mem_product]; tauto
    have hlow := bitPopcount_low_tail hs0_19
    rw [hB_eq, Finset.card_product, Finset.card_range, Nat.pow_add]
    calc 2 * (B0.card * 2 ^ M) = (2 * B0.card) * 2 ^ M := by ac_rfl
      _ < 2 ^ s0 * 2 ^ M := Nat.mul_lt_mul_of_pos_right hlow (Nat.pow_pos (by omega))
  let badForStep (st : DAGResStep M) : Finset (Nat × Nat) :=
    if w ≤ rrefClauseIndexWidth st.clause then
      Ω.filter (fun ab =>
        !(clauseSat (rrefRho (setOfBits hs0_pos ab.1) (sigmaOfBits M ab.2)) st.clause))
    else ∅
  let wideSteps := π.steps.filter (fun st => decide (w ≤ rrefClauseIndexWidth st.clause))
  let Bad2 := wideSteps.toFinset.biUnion badForStep
  have hBad2_step : ∀ st ∈ wideSteps, 4 ^ (w - 1) * (badForStep st).card ≤
      3 ^ (w - 1) * 2 ^ (s0 + M) := by
    intro st hst
    have hw_st : w ≤ rrefClauseIndexWidth st.clause :=
      of_decide_eq_true (List.mem_filter.mp hst).2
    dsimp only [badForStep]
    simp only [hw_st, ↓reduceIte]
    have hge_len := rrefIndicesLt_length_ge hs0_pos st.clause
    have hge_w1 : w - 1 ≤ (rrefIndicesLt st.clause).length := by omega
    let uList := (rrefIndicesLt st.clause).take (w - 1)
    have hnd : uList.Nodup := (rrefIndicesLt_nodup st.clause).sublist (List.take_sublist _ _)
    have hlen : uList.length = w - 1 := by
      dsimp only [uList]; rw [List.length_take, Nat.min_eq_left hge_w1]
    have hmem : ∀ u ∈ uList, ∃ lt ∈ st.clause, rrefMentionIndex lt.var = ⟨u.val, by omega⟩ :=
      fun u hu => rrefIndicesLt_mem st.clause (List.mem_of_mem_take hu)
    exact clause_fail_count_le hs0_pos st.clause uList hnd hlen hmem
  have hBad2_card : 4 ^ (w - 1) * Bad2.card ≤ wideSteps.length * (3 ^ (w - 1) * 2 ^ (s0 + M)) := by
    calc 4 ^ (w - 1) * Bad2.card
        ≤ 4 ^ (w - 1) * ∑ st ∈ wideSteps.toFinset, (badForStep st).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ st ∈ wideSteps.toFinset, 4 ^ (w - 1) * (badForStep st).card := Finset.mul_sum ..
      _ ≤ ∑ _ ∈ wideSteps.toFinset, (3 ^ (w - 1) * 2 ^ (s0 + M)) :=
          Finset.sum_le_sum fun st hst => hBad2_step st (List.mem_toFinset.mp hst)
      _ = wideSteps.toFinset.card * (3 ^ (w - 1) * 2 ^ (s0 + M)) := by
          rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ wideSteps.length * (3 ^ (w - 1) * 2 ^ (s0 + M)) :=
          Nat.mul_le_mul_right _ (List.toFinset_card_le _)
  have hBad2_half : 2 * Bad2.card < 2 ^ (s0 + M) := by
    have hwide_le : wideSteps.length ≤ π.size := by
      dsimp only [wideSteps, DAGResProof.size]
      exact List.length_filter_le _ _
    have h1 : 4 ^ (w - 1) * (2 * Bad2.card) ≤
        (2 * 3 ^ (w - 1) * wideSteps.length) * 2 ^ (s0 + M) := by
      calc 4 ^ (w - 1) * (2 * Bad2.card) = 2 * (4 ^ (w - 1) * Bad2.card) := by ac_rfl
        _ ≤ 2 * (wideSteps.length * (3 ^ (w - 1) * 2 ^ (s0 + M))) :=
            Nat.mul_le_mul_left 2 hBad2_card
        _ = (2 * 3 ^ (w - 1) * wideSteps.length) * 2 ^ (s0 + M) := by ac_rfl
    have h2 : (2 * 3 ^ (w - 1) * wideSteps.length) * 2 ^ (s0 + M) <
        4 ^ (w - 1) * 2 ^ (s0 + M) := by
      refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.pow_pos (by omega))
      calc 2 * 3 ^ (w - 1) * wideSteps.length ≤ 2 * 3 ^ (w - 1) * π.size :=
            Nat.mul_le_mul_left _ hwide_le
        _ < 4 ^ (w - 1) := hlt_small
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
  have hUnion_lt : (Bad1 ∪ Bad2).card < Ω.card := by
    have hle := Finset.card_union_le Bad1 Bad2
    rw [hΩ_card]; omega
  have hsub_union : Bad1 ∪ Bad2 ⊆ Ω := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.biUnion_subset.mpr fun st _ => by
      dsimp only [badForStep]; split_ifs; exact Finset.filter_subset _ _; exact Finset.empty_subset _)
  obtain ⟨⟨a, b⟩, hab_mem, hab_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hUnion_lt
  rw [Finset.mem_union, not_or] at hab_not
  have hnot1 : ¬ (3 * bitPopcount s0 a < s0) := fun hlt =>
    hab_not.1 (Finset.mem_filter.mpr ⟨hab_mem, decide_eq_true hlt⟩)
  let S := setOfBits hs0_pos a
  have hS_last := lastU_mem_setOfBits hs0_pos a
  have hS_hs1 : 6 * n * w ≤ S.card := by
    have hcard := card_setOfBits_ge hs0_pos a
    have hpop : s0 ≤ 3 * bitPopcount s0 a := Nat.le_of_not_lt hnot1
    have h3 : 3 * S.card ≥ s := by
      calc 3 * S.card ≥ 3 * (bitPopcount s0 a + 1) := Nat.mul_le_mul_left 3 hcard
        _ ≥ s0 + 3 := by omega
        _ ≥ s := by omega
    have h4 : 24 * n * w ≤ 3 * S.card := le_trans hs1 h3
    have h4' : 4 * (6 * n * w) = 24 * n * w := by ring
    omega
  have hS_hs2 : S.card ≤ 2 ^ n := by
    have hcard_le : S.card ≤ s := by
      calc S.card ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_univ _
        _ = s := Finset.card_fin s
    exact le_trans hcard_le hs2
  let π' := rrefRestrictToRef F hs0_pos S hS_last (sigmaOfBits M b) π
  have href_w : ∀ st' ∈ π'.1.steps, refClauseIndexWidth st'.clause < w := by
    intro st' hst'
    obtain ⟨st, hst, hnsat, hcl⟩ := π'.2.2 st' hst'
    have hlt_st : rrefClauseIndexWidth st.clause < w := by
      by_contra hnot_lt
      have hw_st : w ≤ rrefClauseIndexWidth st.clause := Nat.le_of_not_lt hnot_lt
      have hmem_w : st ∈ wideSteps := List.mem_filter.mpr ⟨hst, decide_eq_true hw_st⟩
      apply hab_not.2
      refine Finset.mem_biUnion.mpr ⟨st, List.mem_toFinset.mpr hmem_w, ?_⟩
      dsimp only [badForStep]; simp only [hw_st, ↓reduceIte]
      exact Finset.mem_filter.mpr ⟨hab_mem, by dsimp only [S] at hnsat; simp [hnsat]⟩
    rw [hcl]
    exact lt_of_le_of_lt (restrictClause_refIndexWidth_le S (sigmaOfBits M b) st.clause) hlt_st
  obtain ⟨st', hst', hge_w⟩ :=
    ref_unsat_index_width_lower_bound hn hw hS_hs1 hS_hs2 F hunsat π'.1
  exact absurd (lt_of_le_of_lt hge_w (href_w st' hst')) (Nat.lt_irrefl _)

/-- **Satisfiable `RREF(F, s)` Verifier Acceptance Upper Bound (`rref_sat_poly_dagResVerifier`):**
whenever `F : CNF n` is satisfied by `α`, `dagResVerifier` accepts `encodeFormula (rrefCNF F s).toFormula`
with a concrete proof word `pf` whose bit-length is explicitly bounded polynomially in `(n, m, s)`. -/
theorem rref_sat_poly_dagResVerifier {n : Nat} (F : CNF n) (α : Fin n → Bool)
    (hsat : PigeonholeTreeResolution.CNF.eval F α = true) (s : Nat) :
    ∃ pf : BWord,
      pf.length ≤ 8 * (encodePairList ((rref_sat_upper_bound F α hsat s).choose.steps.map
        encodeStepW)).length + 8 * (encodeCNFW (rrefCNF F s)).length +
        4 * rrefVarCount n F.length s + 32 ∧
      dagResVerifier.accepts (encodeFormula (rrefCNF F s).toFormula) pf = true := by
  exact dagResVerifier_complete_cnf (rrefCNF F s) (rref_sat_upper_bound F α hsat s).choose

end RRefSizeLowerBound

end PNP.RRefExponentialLowerBound
