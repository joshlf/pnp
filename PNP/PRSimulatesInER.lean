/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ExtendedResEquivEF

/-!
# Polynomial Simulation of Propagation Redundancy in Extended Resolution (`prToER`)

This module constructs the explicit computable clausal compiler `prToER` translating any
Heule–Biere–Wetzler (2017) Propagation Redundancy refutation (`PRProof cnf`) into a Tseitin (1968)
Extended Resolution refutation (`ERProof cnf`) of cubic size
`(prToER π).size ≤ 27 * (π.size + cnfSize cnf + n + 2)^3`, establishing `er_p_simulates_pr`.

At each `PR` line `(C, ω)` over active wire map `vm`, `prToER` allocates a fresh selector extension
variable `s ↔ ¬C` via Tseitin AND-chain gates and repaired variable wires `x' ↔ ite s ω(x) x` for
`x ∈ dom(ω)`, then replays `C(vm')` and every active clause `D(vm')` (`D ∈ F`) in `RUP` before
compiling the resulting `RUPProof` to `DAGResProof` via `rupToDAGRes`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.ExtendedResAndPR

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP

private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)
private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl
private theorem dite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : p) : (if h : p then a h else b h) = a hp := by
  cases inst with
  | isTrue _ => rfl
  | isFalse hnp => exact False.elim (hnp hp)
private theorem dite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : ¬p) : (if h : p then a h else b h) = b hp := by
  cases inst with
  | isTrue hp' => exact False.elim (hp hp')
  | isFalse _ => rfl

/-! ## Section 2: Theorem 3a — `ER` `p`-Simulates `PR` (`prToER`, `er_p_simulates_pr`) -/
private theorem unitPropChain_step_nf {N : Nat} {G : CNF N} {ρ : PartialAssign N}
    {E : Clause N} {u : Lit N} {rest : List (Clause N × Lit N)}
    (hMem : E ∈ G) (huE : u ∈ E)
    (hOther : ∀ l ∈ E, l = u ∨ l.falsifiedBy ρ = true)
    (hnf : u.falsifiedBy ρ = false) :
    ∃ ρ1 : PartialAssign N,
      ρ1 u.var = some u.sign ∧
      (∀ v b, ρ v = some b → ρ1 v = some b) ∧
      (∀ v, v ≠ u.var → ρ1 v = ρ v) ∧
      unitPropChain G ρ ((E, u) :: rest) = unitPropChain G ρ1 rest := by
  have hEG : memBool E G = true := memBool_iff.mpr hMem
  have hUnit : isUnitClauseUnder ρ E u = true := by
    dsimp only [isUnitClauseUnder]
    refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr huE, List.all_eq_true.mpr fun l hl => ?_⟩
    rcases hOther l hl with rfl | hf
    · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true rfl))
    · exact Bool.or_eq_true_iff.mpr (Or.inr hf)
  dsimp only [unitPropChain]
  rw [hEG, hUnit, Bool.and_self, ite_pos_eq rfl]
  cases hru : ρ u.var with
  | none =>
      exact ⟨assignSet ρ u.var u.sign, assignSet_self _ _ _,
        (fun v b hv => by
          have hvu : v ≠ u.var := fun e => by subst e; rw [hru] at hv; cases hv
          rw [assignSet_ne _ hvu]; exact hv),
        (fun v hvu => assignSet_ne ρ hvu u.sign), rfl⟩
  | some bu =>
      have hbs : bu = u.sign := by
        dsimp only [Lit.falsifiedBy] at hnf
        rw [hru] at hnf
        cases bu <;> cases hs : u.sign <;> rw [hs] at hnf <;> first | rfl | cases hnf
      subst hbs
      dsimp only
      have hbeq : (u.sign == u.sign) = true := by cases u.sign <;> rfl
      rw [hbeq, ite_pos_eq rfl]
      exact ⟨ρ, hru, (fun _ _ h => h), (fun _ _ => rfl), rfl⟩
private theorem unitPropChain_append {N : Nat} {G : CNF N} :
    ∀ (s1 s2 : List (Clause N × Lit N)) (ρ : PartialAssign N),
      unitPropChain G ρ (s1 ++ s2) =
        match unitPropChain G ρ s1 with
        | none => none
        | some ρ1 => unitPropChain G ρ1 s2
  | [], _, _ => rfl
  | (E, u) :: rest, s2, ρ => by
      dsimp only [List.cons_append, unitPropChain]
      cases memBool E G && isUnitClauseUnder ρ E u with
      | false => rfl
      | true =>
          rw [ite_pos_eq rfl, ite_pos_eq rfl]
          cases ρ u.var with
          | none => exact unitPropChain_append rest s2 _
          | some b =>
              dsimp only
              cases b == u.sign with
              | false => rfl
              | true =>
                  rw [ite_pos_eq rfl, ite_pos_eq rfl]
                  exact unitPropChain_append rest s2 ρ
private theorem isTautClause_canonClause {n : Nat} (C : Clause n) :
    isTautClause (canonClause C) = isTautClause C := by
  dsimp only [isTautClause]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, memBool_iff]
  exact ⟨fun ⟨l, hl, hnl⟩ => ⟨l, (mem_canonClause C l).mp hl, (mem_canonClause C l.neg).mp hnl⟩,
         fun ⟨l, hl, hnl⟩ => ⟨l, (mem_canonClause C l).mpr hl, (mem_canonClause C l.neg).mpr hnl⟩⟩
private theorem falsifiedBy_canonClause {n : Nat} (ρ : PartialAssign n) (E : Clause n) :
    (canonClause E).falsifiedBy ρ = E.falsifiedBy ρ := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.falsifiedBy_iff, Clause.falsifiedBy_iff]
  exact ⟨fun h l hl => h l ((mem_canonClause E l).mpr hl),
         fun h l hl => h l ((mem_canonClause E l).mp hl)⟩
private theorem isUnitClauseUnder_canonClause {n : Nat} (ρ : PartialAssign n)
    (E : Clause n) (u : Lit n) :
    isUnitClauseUnder ρ (canonClause E) u = isUnitClauseUnder ρ E u := by
  dsimp only [isUnitClauseUnder]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, memBool_iff, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨hu, hall⟩ => ⟨(mem_canonClause E u).mp hu,
           fun l hl => hall l ((mem_canonClause E l).mpr hl)⟩,
         fun ⟨hu, hall⟩ => ⟨(mem_canonClause E u).mpr hu,
           fun l hl => hall l ((mem_canonClause E l).mp hl)⟩⟩
private theorem assignNegClause_canonClause_of_not_taut {n : Nat} {C : Clause n}
    (hnt : isTautClause C = false) :
    assignNegClause (canonClause C) = assignNegClause C := by
  have hntC : isTautClause (canonClause C) = false := by
    rw [isTautClause_canonClause]; exact hnt
  funext v
  cases h1 : assignNegClause (canonClause C) v with
  | some b =>
      have hm2 : (⟨v, !b⟩ : Lit n) ∈ C := (mem_canonClause C _).mp (assignNegClause_some_mem h1)
      have hf2 := assignNegClause_falsifies_of_not_taut hnt ⟨v, !b⟩ hm2
      rw [Bool.not_not] at hf2; exact hf2.symm
  | none =>
      cases h2 : assignNegClause C v with
      | none => rfl
      | some b =>
          have hm1 : (⟨v, !b⟩ : Lit n) ∈ canonClause C :=
            (mem_canonClause C _).mpr (assignNegClause_some_mem h2)
          have hf1 := assignNegClause_falsifies_of_not_taut hntC ⟨v, !b⟩ hm1
          rw [Bool.not_not, h1] at hf1; cases hf1
private def renLitFin {n N : Nat} (f : Fin n → Fin N) (l : Lit n) : Lit N :=
  ⟨f l.var, l.sign⟩
private def renClauseFin {n N : Nat} (f : Fin n → Fin N) (C : Clause n) : Clause N :=
  C.map (renLitFin f)
private theorem isTautClause_renClauseFin {n N : Nat} {f : Fin n → Fin N}
    (hf : ∀ u v, f u = f v → u = v) (C : Clause n) :
    isTautClause (renClauseFin f C) = isTautClause C := by
  dsimp only [isTautClause]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, memBool_iff]
  constructor
  · rintro ⟨l', hl', hnl'⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
    obtain ⟨m, hm, hmEq⟩ := List.mem_map.mp hnl'
    have hveq : m.var = l.var := hf _ _ (congrArg Lit.var hmEq)
    have hseq : m.sign = !l.sign := congrArg Lit.sign hmEq
    have hmNeg : m = l.neg := by
      rcases m with ⟨vm, sm⟩; rcases l with ⟨vl, sl⟩
      dsimp only [Lit.neg] at hveq hseq ⊢
      subst hveq; subst hseq; rfl
    exact ⟨l, hl, hmNeg ▸ hm⟩
  · rintro ⟨l, hl, hnl⟩
    exact ⟨renLitFin f l, List.mem_map.mpr ⟨l, hl, rfl⟩,
      List.mem_map.mpr ⟨l.neg, hnl, rfl⟩⟩
private theorem assignNegClause_renClauseFin {n N : Nat} {f : Fin n → Fin N}
    (hf : ∀ u v, f u = f v → u = v) :
    ∀ (C : Clause n) (v : Fin n),
      assignNegClause (renClauseFin f C) (f v) = assignNegClause C v
  | [], _ => rfl
  | l :: ls, v => by
      rw [renClauseFin, List.map_cons]
      dsimp only [assignNegClause, renLitFin]
      refine if hvl : v = l.var then ?_ else ?_
      · subst hvl; rw [assignSet_self, assignSet_self]
      · have hfv : f v ≠ f l.var := fun e => hvl (hf _ _ e)
        rw [assignSet_ne _ hfv, assignSet_ne _ hvl]
        exact assignNegClause_renClauseFin hf ls v
private def cleanAndRenRUPCert {n N : Nat} (f : Fin n → Fin N) : RUPCert n → RUPCert N
  | .taut l => .taut (renLitFin f l)
  | .chain steps conf =>
      .chain
        ((steps.filter fun p => !isTautClause p.1).map fun p =>
          (renClauseFin f (canonClause p.1), renLitFin f p.2))
        (renClauseFin f (canonClause conf))
private theorem cleanAndRenRUPCert_size_le {n N : Nat} (f : Fin n → Fin N) (cert : RUPCert n) :
    (cleanAndRenRUPCert f cert).size ≤ cert.size := by
  cases cert with
  | taut _ => rfl
  | chain steps _ =>
      dsimp only [cleanAndRenRUPCert, RUPCert.size]
      rw [List.length_map]
      exact Nat.add_le_add_right (List.length_filter_le _ _) 1
private theorem unitPropChain_cleanAndRen {n N : Nat} {f : Fin n → Fin N}
    (hf : ∀ u v, f u = f v → u = v) {F : CNF n} {F_cur : CNF N}
    (hAvail : ∀ E ∈ F, isTautClause E = true ∨ renClauseFin f (canonClause E) ∈ F_cur) :
    ∀ {steps : List (Clause n × Lit n)} {ρ ρ' : PartialAssign n} {ρN : PartialAssign N},
      (∀ v : Fin n, ρN (f v) = ρ v) →
      unitPropChain F ρ steps = some ρ' →
      ∃ ρN' : PartialAssign N,
        (∀ v : Fin n, ρN' (f v) = ρ' v) ∧
        unitPropChain F_cur ρN
          ((steps.filter fun p => !isTautClause p.1).map fun p =>
            (renClauseFin f (canonClause p.1), renLitFin f p.2)) = some ρN'
  | [], _, _, ρN, hAg, h => by
      injection h with heq; subst heq; exact ⟨ρN, hAg, rfl⟩
  | (E, u) :: rest, ρ, ρ', ρN, hAg, h => by
      dsimp only [unitPropChain] at h
      cases hok : (memBool E F && isUnitClauseUnder ρ E u) with
      | false => rw [hok] at h; cases h
      | true =>
          rw [hok, ite_pos_eq rfl] at h
          obtain ⟨hEF_b, hUnit_b⟩ := Bool.and_eq_true_iff.mp hok
          have hEF : E ∈ F := memBool_iff.mp hEF_b
          simp only [isUnitClauseUnder, Bool.and_eq_true, memBool_iff, List.all_eq_true,
            Bool.or_eq_true, decide_eq_true_eq] at hUnit_b
          cases ht : isTautClause E with
          | true =>
              obtain ⟨l, hl, hnl_b⟩ := List.any_eq_true.mp ht
              have hnl : l.neg ∈ E := memBool_iff.mp hnl_b
              have hru_eq : ρ u.var = some u.sign := by
                rcases hUnit_b.2 l hl with hlu | hfl
                · subst hlu
                  rcases hUnit_b.2 l.neg hnl with hneg_eq | hfn
                  · exact False.elim (lit_neg_ne_self l hneg_eq)
                  · have hfn' := beq_iff_eq.mp hfn
                    change ρ l.var = some (!(!l.sign)) at hfn'
                    rwa [Bool.not_not] at hfn'
                · rcases hUnit_b.2 l.neg hnl with hneg_eq | hfn
                  · rw [← hneg_eq]
                    exact beq_iff_eq.mp hfl
                  · have h1 := beq_iff_eq.mp hfl
                    have h2 := beq_iff_eq.mp hfn
                    change ρ l.var = some (!(!l.sign)) at h2
                    rw [h1, Bool.not_not] at h2
                    injection h2 with hs
                    cases hs_b : l.sign <;> rw [hs_b] at hs <;> cases hs
              rw [hru_eq] at h
              dsimp only at h
              have hbeq : (u.sign == u.sign) = true := by cases u.sign <;> rfl
              rw [hbeq, ite_pos_eq rfl] at h
              rw [List.filter_cons, ht, Bool.not_true, ite_neg_eq Bool.false_ne_true]
              exact unitPropChain_cleanAndRen hf hAvail hAg h
          | false =>
              rw [List.filter_cons, ht, Bool.not_false, ite_pos_eq rfl, List.map_cons]
              have hEcur : renClauseFin f (canonClause E) ∈ F_cur := by
                rcases hAvail E hEF with ht' | hm
                · rw [ht] at ht'; cases ht'
                · exact hm
              have huRen : renLitFin f u ∈ renClauseFin f (canonClause E) :=
                List.mem_map.mpr ⟨u, (mem_canonClause E u).mpr hUnit_b.1, rfl⟩
              have hOtherRen : ∀ m' ∈ renClauseFin f (canonClause E),
                  m' = renLitFin f u ∨ m'.falsifiedBy ρN = true := by
                intro m' hm'
                obtain ⟨m, hmCan, rfl⟩ := List.mem_map.mp hm'
                rcases hUnit_b.2 m ((mem_canonClause E m).mp hmCan) with rfl | hfm
                · exact Or.inl rfl
                · right
                  dsimp only [Lit.falsifiedBy, renLitFin] at hfm ⊢
                  rw [hAg m.var]; exact hfm
              cases hru : ρ u.var with
              | none =>
                  rw [hru] at h
                  have hnfRen : (renLitFin f u).falsifiedBy ρN = false := by
                    dsimp only [Lit.falsifiedBy, renLitFin]
                    rw [hAg u.var, hru]; rfl
                  obtain ⟨ρN1, hu1, _, hfr1, hstep⟩ :=
                    unitPropChain_step_nf hEcur huRen hOtherRen hnfRen
                  rw [hstep]
                  refine unitPropChain_cleanAndRen hf hAvail (fun v => ?_) h
                  refine if hvu : v = u.var then ?_ else ?_
                  · subst hvu; rw [assignSet_self]; exact hu1
                  · rw [assignSet_ne _ hvu, hfr1 (f v) (fun e => hvu (hf _ _ e))]
                    exact hAg v
              | some bu =>
                  rw [hru] at h; dsimp only at h
                  cases hbs : (bu == u.sign) with
                  | false => rw [hbs] at h; cases h
                  | true =>
                      rw [hbs, ite_pos_eq rfl] at h
                      have hbu : bu = u.sign := beq_iff_eq.mp hbs
                      subst hbu
                      have hnfRen : (renLitFin f u).falsifiedBy ρN = false := by
                        dsimp only [Lit.falsifiedBy, renLitFin]
                        rw [hAg u.var, hru]
                        cases u.sign <;> rfl
                      obtain ⟨ρN1, hu1, _, hfr1, hstep⟩ :=
                        unitPropChain_step_nf hEcur huRen hOtherRen hnfRen
                      rw [hstep]
                      refine unitPropChain_cleanAndRen hf hAvail (fun v => ?_) h
                      refine if hvu : v = u.var then ?_ else ?_
                      · subst hvu; rw [hru]; exact hu1
                      · rw [hfr1 (f v) (fun e => hvu (hf _ _ e))]; exact hAg v
private theorem cleanAndRenRUPCert_valid {n N : Nat} {f : Fin n → Fin N}
    (hf : ∀ u v, f u = f v → u = v) {F : CNF n} {F_cur : CNF N}
    (hAvail : ∀ E ∈ F, isTautClause E = true ∨ renClauseFin f (canonClause E) ∈ F_cur)
    {X : Clause n} (hntX : isTautClause X = false) {cert : RUPCert n}
    (hv : cert.isValid F X = true) :
    (cleanAndRenRUPCert f cert).isValid F_cur (renClauseFin f (canonClause X)) = true := by
  cases cert with
  | taut l =>
      simp only [RUPCert.isValid, Bool.and_eq_true, memBool_iff] at hv
      have ht : isTautClause X = true := List.any_eq_true.mpr ⟨l, hv.1, memBool_iff.mpr hv.2⟩
      rw [hntX] at ht; cases ht
  | chain steps conf =>
      dsimp only [RUPCert.isValid] at hv
      cases hch : unitPropChain F (assignNegClause X) steps with
      | none => rw [hch] at hv; cases hv
      | some ρ' =>
          rw [hch] at hv
          obtain ⟨hConfF_b, hConfFal⟩ := Bool.and_eq_true_iff.mp hv
          have hConfF : conf ∈ F := memBool_iff.mp hConfF_b
          have hntConf : isTautClause conf = false := by
            cases htc : isTautClause conf with
            | false => rfl
            | true =>
                obtain ⟨l, hl, hnl_b⟩ := List.any_eq_true.mp htc
                have h1 := (Clause.falsifiedBy_iff ρ' conf).mp hConfFal l hl
                have h2 :=
                  (Clause.falsifiedBy_iff ρ' conf).mp hConfFal l.neg (memBool_iff.mp hnl_b)
                change ρ' l.var = some (!(!l.sign)) at h2
                rw [h1, Bool.not_not] at h2
                injection h2 with hs
                cases hs_b : l.sign <;> rw [hs_b] at hs <;> cases hs
          have hConfCur : renClauseFin f (canonClause conf) ∈ F_cur := by
            rcases hAvail conf hConfF with htc | hm
            · rw [hntConf] at htc; cases htc
            · exact hm
          have hAg0 : ∀ v : Fin n,
              assignNegClause (renClauseFin f (canonClause X)) (f v) = assignNegClause X v := by
            intro v
            rw [assignNegClause_renClauseFin hf (canonClause X) v,
                assignNegClause_canonClause_of_not_taut hntX]
          obtain ⟨ρN', hAg', hchRen⟩ := unitPropChain_cleanAndRen hf hAvail hAg0 hch
          dsimp only [cleanAndRenRUPCert, RUPCert.isValid]
          rw [hchRen]
          refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hConfCur, ?_⟩
          refine (Clause.falsifiedBy_iff _ _).mpr fun m' hm' => ?_
          obtain ⟨m, hmCan, rfl⟩ := List.mem_map.mp hm'
          have hmConf : m ∈ conf := (mem_canonClause conf m).mp hmCan
          have hf_m := (Clause.falsifiedBy_iff ρ' conf).mp hConfFal m hmConf
          change ρN' (f m.var) = some (!m.sign)
          rw [hAg' m.var]; exact hf_m
private theorem rawListValid_of_getElem {n : Nat} :
    ∀ (idx : Nat) (gs : List RawGate),
      (∀ i (hi : i < gs.length),
        (gs[i]'hi).1.1 < n + (idx + i) ∧ (gs[i]'hi).2.1 < n + (idx + i)) →
      rawListValid n idx gs = true
  | _, [], _ => rfl
  | idx, g :: gs, h => by
      simp only [rawListValid, rawGateValid, Bool.and_eq_true, decide_eq_true_eq]
      have h0 := h 0 (Nat.succ_pos gs.length)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h0
      refine ⟨h0, rawListValid_of_getElem (idx + 1) gs fun i hi => ?_⟩
      have hi1 := h (i + 1) (Nat.succ_lt_succ hi)
      simpa only [List.getElem_cons_succ, show idx + (i + 1) = idx + 1 + i by omega] using hi1
private theorem gate_tseitin_mem {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) {idx : Nat} (hIdx : idx < K) {g : RawGate}
    (hget : rawF[idx]? = some g) :
    let hN := Nat.add_pos_left hn K
    let z : Fin (n + K) := ⟨n + idx, Nat.add_lt_add_left hIdx n⟩
    let G_ext := erExtendedCNF cnf (rawF.map (rawGateToERDef hN))
    [⟨z, false⟩, rawWireToLit hN g.1] ∈ G_ext ∧
    [⟨z, false⟩, rawWireToLit hN g.2] ∈ G_ext ∧
    [⟨z, true⟩, (rawWireToLit hN g.1).neg, (rawWireToLit hN g.2).neg] ∈ G_ext := by
  intro hN z G_ext
  let defs := rawF.map (rawGateToERDef hN)
  have hgetD : defs[idx]? = some (rawGateToERDef hN g) := by
    dsimp only [defs]; rw [List.getElem?_map, hget]; rfl
  have hLenD : 0 + defs.length ≤ K := by
    dsimp only [defs]; rw [Nat.zero_add, List.length_map, hLenK]
  have hmem : ∀ c ∈ tseitinAndClauses z (rawGateToERDef hN g), c ∈ G_ext := by
    intro c hc
    refine List.mem_append_right _ ?_
    have hc0 : c ∈ tseitinAndClauses ⟨n + (0 + idx), by omega⟩ (rawGateToERDef hN g) := by
      simpa only [Nat.zero_add] using hc
    exact tseitin_sub_erAllExtClauses 0 idx defs (rawGateToERDef hN g) hLenD hgetD c hc0
  exact ⟨hmem _ List.mem_cons_self,
         hmem _ (List.mem_cons_of_mem _ List.mem_cons_self),
         hmem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩
private def allocSelTailGates {n : Nat} (vm : Fin n → Nat) :
    Nat → List (Lit n) → List RawGate
  | _, [] => []
  | prevVar, l :: ls =>
      ((prevVar, true), (vm l.var, !l.sign)) :: allocSelTailGates vm (prevVar + 1) ls
private theorem allocSelTailGates_length {n : Nat} (vm : Fin n → Nat) :
    ∀ (prevVar : Nat) (ls : List (Lit n)),
      (allocSelTailGates vm prevVar ls).length = ls.length
  | _, [] => rfl
  | prevVar, _ :: ls => by
      dsimp only [allocSelTailGates, List.length_cons]
      rw [allocSelTailGates_length vm (prevVar + 1) ls]
private theorem allocSelTailGates_getElem {n : Nat} (vm : Fin n → Nat) :
    ∀ (prevVar : Nat) (ls : List (Lit n)) (k : Nat) (hk : k < ls.length),
      let gs := allocSelTailGates vm prevVar ls
      gs[k]? = some ((prevVar + k, true), (vm (ls.get ⟨k, hk⟩).var, !(ls.get ⟨k, hk⟩).sign))
  | _, [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | prevVar, _ :: _, 0, _ => by
      dsimp only [allocSelTailGates, List.getElem?_cons_zero, List.get]
      rw [Nat.add_zero]
  | prevVar, _ :: ls, k + 1, hk => by
      dsimp only [allocSelTailGates, List.getElem?_cons_succ, List.get]
      have h2 := allocSelTailGates_getElem vm (prevVar + 1) ls k (Nat.lt_of_succ_lt_succ hk)
      dsimp only at h2
      rw [h2, show prevVar + 1 + k = prevVar + (k + 1) by omega]
private theorem allocSelTailGates_valid {n : Nat} (vm : Fin n → Nat) :
    ∀ (idx prevVar : Nat) (ls : List (Lit n)),
      prevVar < n + idx →
      (∀ v, vm v < n + idx) →
      rawListValid n idx (allocSelTailGates vm prevVar ls) = true
  | _, _, [], _, _ => rfl
  | idx, prevVar, l :: ls, hp, hvm => by
      simp only [allocSelTailGates, rawListValid, rawGateValid, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hp, hvm l.var⟩,
        allocSelTailGates_valid vm (idx + 1) (prevVar + 1) ls (by omega)
          (fun v => Nat.lt_trans (hvm v) (by omega))⟩
private def repPair {n : Nat} (base sIdx : Nat) (vm : Fin n → Nat)
    (ω : PartialAssign n) (v : Fin n) : RawGate × RawGate :=
  match ω v with
  | some true =>
      (((sIdx, false), (vm v, false)),
       ((n + (base + 2 * v.val), false), (n + (base + 2 * v.val), false)))
  | some false =>
      (((sIdx, false), (vm v, true)),
       ((sIdx, false), (vm v, true)))
  | none =>
      (((sIdx, false), (vm v, true)),
       ((sIdx, false), (vm v, true)))
private def allocRepGates {n : Nat} (base sIdx : Nat) (vm : Fin n → Nat)
    (ω : PartialAssign n) : List RawGate :=
  (List.finRange n).flatMap fun v =>
    let p := repPair base sIdx vm ω v
    [p.1, p.2]
private def nextVM {n : Nat} (base : Nat) (vm : Fin n → Nat)
    (ω : PartialAssign n) (v : Fin n) : Nat :=
  match ω v with
  | none => vm v
  | some _ => n + (base + 2 * v.val + 1)
private theorem flatMap_two_len {α β : Type} (f : α → β × β) :
    ∀ (xs : List α), (xs.flatMap fun x => [(f x).1, (f x).2]).length = 2 * xs.length
  | [] => rfl
  | _ :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
      have ih := flatMap_two_len f xs
      omega
private theorem flatMap_two_getElem {α β : Type} (f : α → β × β) :
    ∀ (xs : List α) (k : Nat) (hk : k < xs.length),
      let g := xs.flatMap fun x => [(f x).1, (f x).2]
      g[2 * k]? = some (f (xs.get ⟨k, hk⟩)).1 ∧
      g[2 * k + 1]? = some (f (xs.get ⟨k, hk⟩)).2
  | [], _, hk => False.elim (Nat.not_lt_zero _ hk)
  | _ :: _, 0, _ => ⟨rfl, rfl⟩
  | x :: xs, k + 1, hk => by
      have hk' : k < xs.length := by rw [List.length_cons] at hk; omega
      obtain ⟨h1, h2⟩ := flatMap_two_getElem f xs k hk'
      dsimp only [List.get]
      have hfm : (x :: xs).flatMap (fun y => [(f y).1, (f y).2]) =
          (f x).1 :: (f x).2 :: xs.flatMap (fun y => [(f y).1, (f y).2]) := rfl
      refine ⟨?_, ?_⟩
      · rw [hfm, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact h1
      · rw [hfm, show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega,
            List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact h2
private theorem allocRepGates_length {n : Nat} (base sIdx : Nat) (vm : Fin n → Nat)
    (ω : PartialAssign n) :
    (allocRepGates base sIdx vm ω).length = 2 * n := by
  dsimp only [allocRepGates]
  rw [flatMap_two_len, @List.length_finRange n]
private theorem allocRepGates_getElem {n : Nat} (base sIdx : Nat) (vm : Fin n → Nat)
    (ω : PartialAssign n) (v : Fin n) :
    let g := allocRepGates base sIdx vm ω
    g[2 * v.val]? = some (repPair base sIdx vm ω v).1 ∧
    g[2 * v.val + 1]? = some (repPair base sIdx vm ω v).2 := by
  have hk : v.val < (List.finRange n).length := by rw [@List.length_finRange n]; exact v.isLt
  obtain ⟨h1, h2⟩ := flatMap_two_getElem (repPair base sIdx vm ω) (List.finRange n) v.val hk
  have hfin : (List.finRange n).get ⟨v.val, hk⟩ = v := by simp [List.getElem_finRange]
  rw [hfin] at h1 h2
  exact ⟨h1, h2⟩
private theorem allocRepGates_spec {n : Nat} (base sIdx : Nat)
    (vm : Fin n → Nat) (ω : PartialAssign n)
    (hS : sIdx < n + base)
    (hvm : ∀ v, vm v < n + base)
    (hInj : ∀ u v, vm u = vm v → u = v) :
    let rep := allocRepGates base sIdx vm ω
    let vm' := nextVM base vm ω
    rawListValid n base rep = true ∧
    (∀ v, vm' v < n + (base + 2 * n)) ∧
    (∀ u v, vm' u = vm' v → u = v) := by
  let rep := allocRepGates base sIdx vm ω
  have hlen : rep.length = 2 * n := allocRepGates_length base sIdx vm ω
  refine ⟨?_, ?_, ?_⟩
  · refine rawListValid_of_getElem base rep fun i hi => ?_
    have hi2n : i < 2 * n := by rwa [hlen] at hi
    let v : Fin n := ⟨i / 2, by omega⟩
    obtain ⟨hg0, hg1⟩ := allocRepGates_getElem base sIdx vm ω v
    have hrem : i = 2 * v.val ∨ i = 2 * v.val + 1 := by dsimp only [v]; omega
    rcases hrem with heq0 | heq1
    · have hgi : rep[i]? = some (repPair base sIdx vm ω v).1 := heq0 ▸ hg0
      rw [List.getElem?_eq_getElem hi] at hgi
      injection hgi with hgi'; rw [hgi']
      dsimp only [repPair]
      cases ω v with
      | none => dsimp only; exact ⟨by omega, by have := hvm v; omega⟩
      | some b => cases b <;> dsimp only <;> exact ⟨by omega, by have := hvm v; omega⟩
    · have hgi : rep[i]? = some (repPair base sIdx vm ω v).2 := heq1 ▸ hg1
      rw [List.getElem?_eq_getElem hi] at hgi
      injection hgi with hgi'; rw [hgi']
      dsimp only [repPair]
      cases ω v with
      | none => dsimp only; exact ⟨by omega, by have := hvm v; omega⟩
      | some b =>
          cases b with
          | false => dsimp only; exact ⟨by omega, by have := hvm v; omega⟩
          | true => dsimp only [v]; exact ⟨by omega, by omega⟩
  · intro v
    dsimp only [nextVM]
    cases ω v with
    | none => dsimp only; have := hvm v; omega
    | some _ => dsimp only; have := v.isLt; omega
  · intro u v huv
    dsimp only [nextVM] at huv
    cases hu : ω u with
    | none =>
        rw [hu] at huv; dsimp only at huv
        cases hv : ω v with
        | none => rw [hv] at huv; dsimp only at huv; exact hInj u v huv
        | some _ => rw [hv] at huv; dsimp only at huv; have := hvm u; omega
    | some _ =>
        rw [hu] at huv; dsimp only at huv
        cases hv : ω v with
        | none => rw [hv] at huv; dsimp only at huv; have := hvm v; omega
        | some _ => rw [hv] at huv; dsimp only at huv; exact Fin.ext (by omega)
private def allocPRLine {n : Nat} (vm : Fin n → Nat) (raw : List RawGate) :
    PRLine n → (Fin n → Nat) × List RawGate
  | .rup _ _ => (vm, raw)
  | .pr C ω _ =>
      if isTautClause C = true then (vm, raw)
      else
        match canonClause C with
        | [] => (vm, raw)
        | l0 :: ls =>
            let selGates := ((vm l0.var, !l0.sign), (vm l0.var, !l0.sign)) ::
              allocSelTailGates vm (n + raw.length) ls
            let base := raw.length + selGates.length
            let sIdx := n + raw.length + ls.length
            let rep := allocRepGates base sIdx vm ω
            (nextVM base vm ω, raw ++ (selGates ++ rep))
private theorem allocPRLine_spec {n : Nat} (vm : Fin n → Nat) (raw : List RawGate)
    (L : PRLine n) (hVal : rawListValid n 0 raw = true)
    (hvm : ∀ v, vm v < n + raw.length)
    (hInj : ∀ u v, vm u = vm v → u = v) :
    let res := allocPRLine vm raw L
    (∃ sfx, res.2 = raw ++ sfx ∧ sfx.length ≤ 4 * n) ∧
    rawListValid n 0 res.2 = true ∧
    (∀ v, res.1 v < n + res.2.length) ∧
    (∀ u v, res.1 u = res.1 v → u = v) := by
  cases L with
  | rup _ _ => exact ⟨⟨[], (List.append_nil raw).symm, Nat.zero_le _⟩, hVal, hvm, hInj⟩
  | pr C ω _ =>
      dsimp only [allocPRLine]
      refine if ht : isTautClause C = true then ?_ else ?_
      · rw [ite_pos_eq ht]
        exact ⟨⟨[], (List.append_nil raw).symm, Nat.zero_le _⟩, hVal, hvm, hInj⟩
      · rw [ite_neg_eq ht]
        have hcanLen := canonClause_length_le C
        cases hcan : canonClause C with
        | nil => exact ⟨⟨[], (List.append_nil raw).symm, Nat.zero_le _⟩, hVal, hvm, hInj⟩
        | cons l0 ls =>
            rw [hcan, List.length_cons] at hcanLen
            let g0 : RawGate := ((vm l0.var, !l0.sign), (vm l0.var, !l0.sign))
            let selGates := g0 :: allocSelTailGates vm (n + raw.length) ls
            let base := raw.length + selGates.length
            let sIdx := n + raw.length + ls.length
            let rep := allocRepGates base sIdx vm ω
            have hSelLen : selGates.length = ls.length + 1 := by
              dsimp only [selGates]; rw [List.length_cons, allocSelTailGates_length]
            have hRepLen : rep.length = 2 * n := allocRepGates_length base sIdx vm ω
            have hSelValid : rawListValid n raw.length selGates = true := by
              dsimp only [selGates, rawListValid, rawGateValid]
              rw [decide_eq_true (hvm l0.var), Bool.true_and, Bool.true_and]
              exact allocSelTailGates_valid vm (raw.length + 1) (n + raw.length) ls
                (by omega) (fun v => Nat.lt_trans (hvm v) (by omega))
            have hS_lt : sIdx < n + base := by
              dsimp only [sIdx, base]; rw [hSelLen]; omega
            have hvm_base : ∀ v, vm v < n + base :=
              fun v => Nat.lt_of_lt_of_le (hvm v) (by dsimp only [base]; omega)
            obtain ⟨hRepValid, hvm', hInj'⟩ :=
              allocRepGates_spec base sIdx vm ω hS_lt hvm_base hInj
            dsimp only
            refine ⟨⟨selGates ++ rep, rfl, ?_⟩, ?_, ?_, hInj'⟩
            · rw [List.length_append, hSelLen, hRepLen]; omega
            · rw [rawListValid_append, hVal, Bool.true_and, Nat.zero_add,
                  rawListValid_append, hSelValid, Bool.true_and]
              exact hRepValid
            · intro v
              have hv := hvm' v
              rw [List.length_append, List.length_append]
              change nextVM (raw.length + selGates.length) vm ω v <
                n + (raw.length + (selGates.length + rep.length))
              rw [hRepLen]
              dsimp only [base] at hv
              omega
private def allocPRLines {n : Nat} :
    (Fin n → Nat) → List RawGate → List (PRLine n) → (Fin n → Nat) × List RawGate
  | vm, raw, [] => (vm, raw)
  | vm, raw, L :: Ls =>
      let r1 := allocPRLine vm raw L
      allocPRLines r1.1 r1.2 Ls
private theorem allocPRLines_spec {n : Nat} :
    ∀ (vm : Fin n → Nat) (raw : List RawGate) (Ls : List (PRLine n)),
      rawListValid n 0 raw = true →
      (∀ v, vm v < n + raw.length) →
      (∀ u v, vm u = vm v → u = v) →
      let res := allocPRLines vm raw Ls
      (∃ sfx, res.2 = raw ++ sfx ∧ sfx.length ≤ Ls.length * (4 * n)) ∧
      rawListValid n 0 res.2 = true ∧
      (∀ v, res.1 v < n + res.2.length) ∧
      (∀ u v, res.1 u = res.1 v → u = v)
  | _, raw, [], hVal, hvm, hInj =>
      ⟨⟨[], (List.append_nil raw).symm, Nat.zero_le _⟩, hVal, hvm, hInj⟩
  | vm, raw, L :: Ls, hVal, hvm, hInj => by
      dsimp only [allocPRLines]
      obtain ⟨⟨s1, hs1, hl1⟩, hVal1, hvm1, hInj1⟩ := allocPRLine_spec vm raw L hVal hvm hInj
      let r1 := allocPRLine vm raw L
      obtain ⟨⟨s2, hs2, hl2⟩, hVal2, hvm2, hInj2⟩ :=
        allocPRLines_spec r1.1 r1.2 Ls hVal1 hvm1 hInj1
      refine ⟨⟨s1 ++ s2, by rw [hs2, hs1, List.append_assoc], ?_⟩, hVal2, hvm2, hInj2⟩
      rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
private def vmF {n N : Nat} (vm : Fin n → Nat) (hvm : ∀ v, vm v < N) : Fin n → Fin N :=
  fun v => ⟨vm v, hvm v⟩
private theorem vmF_inj {n N : Nat} {vm : Fin n → Nat} (hvm : ∀ v, vm v < N)
    (hInj : ∀ u v, vm u = vm v → u = v) :
    ∀ u v, vmF vm hvm u = vmF vm hvm v → u = v :=
  fun u v h => hInj u v (congrArg Fin.val h)
private theorem rawWireToLit_vm_neg {n N : Nat} (hN : 0 < N) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < N) (l : Lit n) :
    rawWireToLit hN (vm l.var, !l.sign) = (renLitFin (vmF vm hvm) l).neg :=
  rawWireToLit_eq_of_lt hN (vm l.var, !l.sign) (hvm l.var)
private theorem rawWireToLit_vm_pos {n N : Nat} (hN : 0 < N) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < N) (l : Lit n) :
    rawWireToLit hN (vm l.var, l.sign) = renLitFin (vmF vm hvm) l :=
  rawWireToLit_eq_of_lt hN (vm l.var, l.sign) (hvm l.var)
private theorem rupStepsValid_append {N : Nat} :
    ∀ (s1 s2 : List (Clause N × RUPCert N)) (F : CNF N),
      rupStepsValid F s1 = true →
      rupStepsValid (F ++ s1.map Prod.fst) s2 = true →
      rupStepsValid F (s1 ++ s2) = true
  | [], _, F, _, h2 => by rwa [List.map_nil, List.append_nil] at h2
  | p :: s1, s2, F, h1, h2 => by
      simp only [rupStepsValid, Bool.and_eq_true] at h1
      simp only [List.cons_append, rupStepsValid, Bool.and_eq_true]
      refine ⟨h1.1, rupStepsValid_append s1 s2 (F ++ [p.1]) h1.2 ?_⟩
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using h2
private theorem rupSteps_foldl_shift {N : Nat} :
    ∀ (ss : List (Clause N × RUPCert N)) (init : Nat),
      ss.foldl (fun acc p => acc + p.2.size) init =
        init + ss.foldl (fun acc p => acc + p.2.size) 0
  | [], init => (Nat.add_zero init).symm
  | p :: ss, init => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [rupSteps_foldl_shift ss (init + p.2.size), rupSteps_foldl_shift ss p.2.size, Nat.add_assoc]
private theorem rupSteps_foldl_append {N : Nat} (s1 s2 : List (Clause N × RUPCert N)) :
    (s1 ++ s2).foldl (fun acc p => acc + p.2.size) 0 =
      s1.foldl (fun acc p => acc + p.2.size) 0 + s2.foldl (fun acc p => acc + p.2.size) 0 := by
  induction s1 with
  | nil => dsimp only [List.nil_append, List.foldl_nil]; omega
  | cons p s1 ih =>
      simp only [List.cons_append, List.foldl_cons, Nat.zero_add]
      rw [rupSteps_foldl_shift (s1 ++ s2) p.2.size, rupSteps_foldl_shift s1 p.2.size, ih,
          Nat.add_assoc]
private theorem assignNegClause_none_of_not_mem {N : Nat} {C : Clause N} {w : Fin N}
    (hnot : ∀ l ∈ C, l.var ≠ w) : assignNegClause C w = none := by
  cases hx : assignNegClause C w with
  | none => rfl
  | some b => exact False.elim (hnot _ (assignNegClause_some_mem hx) rfl)
private theorem selGate0_clauses {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (hvm : ∀ v, vm v < n + K)
    (raw0 : List RawGate) (l0 : Lit n) (ls : List (Lit n)) (rep tailSfx : List RawGate)
    (hEqF : rawF = raw0 ++ (((((vm l0.var, !l0.sign), (vm l0.var, !l0.sign)) ::
      allocSelTailGates vm (n + raw0.length) ls) ++ rep)) ++ tailSfx) :
    let hN := Nat.add_pos_left hn K
    let G_ext := erExtendedCNF cnf (rawF.map (rawGateToERDef hN))
    have hlt0 : raw0.length < K := by
      have hl := congrArg List.length hEqF
      rw [hLenK, List.length_append, List.length_append, List.length_append, List.length_cons] at hl
      omega
    let z0 : Fin (n + K) := ⟨n + raw0.length, Nat.add_lt_add_left hlt0 n⟩
    [⟨z0, false⟩, (renLitFin (vmF vm hvm) l0).neg] ∈ G_ext ∧
    [⟨z0, true⟩, renLitFin (vmF vm hvm) l0, renLitFin (vmF vm hvm) l0] ∈ G_ext := by
  intro hN G_ext hlt0 z0
  let g0 : RawGate := ((vm l0.var, !l0.sign), (vm l0.var, !l0.sign))
  have hget : rawF[raw0.length]? = some g0 := by
    rw [hEqF, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  obtain ⟨hc1, _, hc3⟩ := gate_tseitin_mem cnf rawF hn hLenK hlt0 hget
  have hw : rawWireToLit hN (vm l0.var, !l0.sign) = (renLitFin (vmF vm hvm) l0).neg :=
    rawWireToLit_vm_neg hN vm hvm l0
  have hw_neg : (rawWireToLit hN (vm l0.var, !l0.sign)).neg = renLitFin (vmF vm hvm) l0 := by
    rw [hw, lit_neg_neg]
  dsimp only [g0] at hc1 hc3
  rw [hw] at hc1
  rw [hw_neg] at hc3
  exact ⟨hc1, hc3⟩
private theorem selTailHead_clauses {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (hvm : ∀ v, vm v < n + K)
    (pref : List RawGate) (prevVar : Nat) (hpv : prevVar < n + K)
    (m1 : Lit n) (ms : List (Lit n)) (suf : List RawGate)
    (hEqF : rawF = pref ++ (allocSelTailGates vm prevVar (m1 :: ms) ++ suf)) :
    let hN := Nat.add_pos_left hn K
    let G_ext := erExtendedCNF cnf (rawF.map (rawGateToERDef hN))
    have hltNext : pref.length < K := by
      have hl := congrArg List.length hEqF
      rw [hLenK, List.length_append, List.length_append, allocSelTailGates, List.length_cons] at hl
      omega
    let zPrev : Fin (n + K) := ⟨prevVar, hpv⟩
    let zNext : Fin (n + K) := ⟨n + pref.length, Nat.add_lt_add_left hltNext n⟩
    [⟨zNext, false⟩, ⟨zPrev, true⟩] ∈ G_ext ∧
    [⟨zNext, false⟩, (renLitFin (vmF vm hvm) m1).neg] ∈ G_ext ∧
    [⟨zNext, true⟩, ⟨zPrev, false⟩, renLitFin (vmF vm hvm) m1] ∈ G_ext := by
  intro hN G_ext hltNext zPrev zNext
  let g1 : RawGate := ((prevVar, true), (vm m1.var, !m1.sign))
  have hget : rawF[pref.length]? = some g1 := by
    rw [hEqF, allocSelTailGates, List.cons_append,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  obtain ⟨hc1, hc2, hc3⟩ := gate_tseitin_mem cnf rawF hn hLenK hltNext hget
  have hw1 : rawWireToLit hN (prevVar, true) = ⟨zPrev, true⟩ :=
    rawWireToLit_eq_of_lt hN _ hpv
  have hw2 : rawWireToLit hN (vm m1.var, !m1.sign) = (renLitFin (vmF vm hvm) m1).neg :=
    rawWireToLit_vm_neg hN vm hvm m1
  have hw2_neg : (rawWireToLit hN (vm m1.var, !m1.sign)).neg = renLitFin (vmF vm hvm) m1 := by
    rw [hw2, lit_neg_neg]
  dsimp only [g1] at hc1 hc2 hc3
  rw [hw1] at hc1 hc3
  rw [hw2] at hc2
  rw [hw2_neg] at hc3
  exact ⟨hc1, hc2, hc3⟩
private def selUpAux {n K : Nat} (hN : 0 < n + K) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < n + K) :
    Nat → List (Lit n) → List (Clause (n + K) × Lit (n + K)) × Clause (n + K)
  | _, [] => ([], [])
  | pLen, [lm] =>
      let zPrev := rawWireToLit hN (n + pLen - 1, false)
      let zNext := rawWireToLit hN (n + pLen, true)
      ([], [zNext, zPrev, renLitFin (vmF vm hvm) lm])
  | pLen, m1 :: m2 :: ms =>
      let zPrev := rawWireToLit hN (n + pLen - 1, false)
      let zNext := rawWireToLit hN (n + pLen, true)
      let c : Clause (n + K) := [zNext, zPrev, renLitFin (vmF vm hvm) m1]
      let r := selUpAux hN vm hvm (pLen + 1) (m2 :: ms)
      ((c, zNext) :: r.1, r.2)
private theorem selUpAux_spec {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (hvm : ∀ v, vm v < n + K)
    {F_cur : CNF (n + K)}
    (hGsub : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef (Nat.add_pos_left hn K))),
      c ∈ F_cur)
    (suf : List RawGate) :
    ∀ (pref : List RawGate) (ms : List (Lit n))
      (hne : ms ≠ []) (_hpPos : 1 ≤ pref.length),
      rawF = pref ++ (allocSelTailGates vm (n + pref.length - 1) ms ++ suf) →
      ∀ (hle : pref.length + ms.length ≤ K)
      (ρ : PartialAssign (n + K)),
      ρ ⟨n + pref.length - 1, by omega⟩ = some true →
      ρ ⟨n + (pref.length + ms.length - 1), by
        have : ms.length ≥ 1 := List.length_pos_iff.mpr hne; omega⟩ = some false →
      (∀ w : Fin (n + K), pref.length ≤ w.val - n →
        w.val < n + (pref.length + ms.length - 1) → n ≤ w.val → ρ w = none) →
      (∀ m ∈ ms, (renLitFin (vmF vm hvm) m).falsifiedBy ρ = true) →
      let out := selUpAux (Nat.add_pos_left hn K) vm hvm pref.length ms
      out.1.length + 1 = ms.length ∧
      ∃ ρ' : PartialAssign (n + K),
        unitPropChain F_cur ρ out.1 = some ρ' ∧
        out.2 ∈ F_cur ∧
        out.2.falsifiedBy ρ' = true
  | _, [], hne, _, _, _, _, _, _, _, _ => False.elim (hne rfl)
  | pref, [lm], _, hpPos, hEqF, hle, ρ, hzPrev, hzEnd, _, hLits => by
      let hN := Nat.add_pos_left hn K
      dsimp only [selUpAux]
      have hlt : pref.length < K := by simp only [List.length_singleton] at hle; omega
      have hCl := selTailHead_clauses cnf rawF hn hLenK vm hvm pref
        (n + pref.length - 1) (by omega) lm [] suf hEqF
      have hwP : rawWireToLit hN (n + pref.length - 1, false) = ⟨⟨n + pref.length - 1, by omega⟩, false⟩ :=
        rawWireToLit_eq_of_lt hN _ (by omega)
      have hwN : rawWireToLit hN (n + pref.length, true) =
          ⟨⟨n + pref.length, Nat.add_lt_add_left hlt n⟩, true⟩ :=
        rawWireToLit_eq_of_lt hN _ (Nat.add_lt_add_left hlt n)
      rw [hwP, hwN]
      refine ⟨rfl, ρ, rfl, hGsub _ hCl.2.2, ?_⟩
      refine (Clause.falsifiedBy_iff _ _).mpr fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx1
      · have hfin : (⟨n + pref.length, Nat.add_lt_add_left hlt n⟩ : Fin (n + K)) =
            ⟨n + (pref.length + [lm].length - 1), by simp only [List.length_singleton]; omega⟩ :=
          Fin.ext (by dsimp only [List.length_singleton]; omega)
        rw [hfin]; exact hzEnd
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact hzPrev
        · obtain rfl := List.mem_singleton.mp hx2
          exact beq_iff_eq.mp (hLits lm List.mem_cons_self)
  | pref, m1 :: m2 :: ms, _, hpPos, hEqF, hle, ρ, hzPrev, hzEnd, hMidNone, hLits => by
      let hN := Nat.add_pos_left hn K
      dsimp only [selUpAux]
      have hlt : pref.length < K := by simp only [List.length_cons] at hle; omega
      have hCl := selTailHead_clauses cnf rawF hn hLenK vm hvm pref
        (n + pref.length - 1) (by omega) m1 (m2 :: ms) suf hEqF
      let zPrev : Fin (n + K) := ⟨n + pref.length - 1, by omega⟩
      let zNext : Fin (n + K) := ⟨n + pref.length, Nat.add_lt_add_left hlt n⟩
      have hwP : rawWireToLit hN (n + pref.length - 1, false) = ⟨zPrev, false⟩ :=
        rawWireToLit_eq_of_lt hN _ (by omega)
      have hwN : rawWireToLit hN (n + pref.length, true) = ⟨zNext, true⟩ :=
        rawWireToLit_eq_of_lt hN _ (Nat.add_lt_add_left hlt n)
      rw [hwP, hwN]
      let c : Clause (n + K) := [⟨zNext, true⟩, ⟨zPrev, false⟩, renLitFin (vmF vm hvm) m1]
      have hcMem : c ∈ F_cur := hGsub _ hCl.2.2
      have hzNextNone : ρ zNext = none := by
        refine hMidNone zNext (by dsimp only [zNext]; omega) ?_ (by dsimp only [zNext]; omega)
        dsimp only [zNext]; simp only [List.length_cons]; omega
      have hOther : ∀ x ∈ c, x = ⟨zNext, true⟩ ∨ x.falsifiedBy ρ = true := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact Or.inr (beq_iff_eq.mpr hzPrev)
          · obtain rfl := List.mem_singleton.mp hx2
            exact Or.inr (hLits m1 List.mem_cons_self)
      have hnf : (⟨zNext, true⟩ : Lit (n + K)).falsifiedBy ρ = false := by
        dsimp only [Lit.falsifiedBy]; rw [hzNextNone]; rfl
      let r := selUpAux hN vm hvm (pref.length + 1) (m2 :: ms)
      obtain ⟨ρ1, hz1, hExt1, hFr1, hStep⟩ :=
        unitPropChain_step_nf (rest := r.1) hcMem List.mem_cons_self hOther hnf
      let g1 : RawGate := ((n + pref.length - 1, true), (vm m1.var, !m1.sign))
      let pref1 := pref ++ [g1]
      have hp1Len : pref1.length = pref.length + 1 := by
        dsimp only [pref1]; rw [List.length_append, List.length_singleton]
      have hEqF1 : rawF = pref1 ++ (allocSelTailGates vm (n + pref1.length - 1) (m2 :: ms) ++ suf) := by
        dsimp only [pref1, g1]
        rw [hp1Len, show n + (pref.length + 1) - 1 = n + pref.length by omega,
            List.append_assoc, List.singleton_append]
        rw [allocSelTailGates, List.cons_append,
            show n + pref.length - 1 + 1 = n + pref.length by omega] at hEqF
        exact hEqF
      have hle1 : pref1.length + (m2 :: ms).length ≤ K := by
        rw [hp1Len]; simp only [List.length_cons] at hle ⊢; omega
      have hzPrev1 : ρ1 ⟨n + pref1.length - 1, by omega⟩ = some true := by
        have hfin : (⟨n + pref1.length - 1, by omega⟩ : Fin (n + K)) = zNext :=
          Fin.ext (by dsimp only [zNext]; rw [hp1Len]; omega)
        rw [hfin]; exact hz1
      have hzEnd1 : ρ1 ⟨n + (pref1.length + (m2 :: ms).length - 1), by
          rw [hp1Len]; simp only [List.length_cons] at hle ⊢; omega⟩ = some false := by
        have hfin : (⟨n + (pref1.length + (m2 :: ms).length - 1), by
              rw [hp1Len]; simp only [List.length_cons] at hle ⊢; omega⟩ : Fin (n + K)) =
            ⟨n + (pref.length + (m1 :: m2 :: ms).length - 1), by
              simp only [List.length_cons] at hle ⊢; omega⟩ :=
          Fin.ext (by dsimp only; rw [hp1Len]; simp only [List.length_cons]; omega)
        rw [hfin]
        exact hExt1 _ _ hzEnd
      have hMidNone1 : ∀ w : Fin (n + K), pref1.length ≤ w.val - n →
          w.val < n + (pref1.length + (m2 :: ms).length - 1) → n ≤ w.val → ρ1 w = none := by
        intro w hw1 hw2 hnw
        rw [hp1Len] at hw1 hw2
        have hw_ne : w ≠ zNext := fun e => by subst e; dsimp only [zNext] at hw1; omega
        rw [hFr1 w hw_ne]
        refine hMidNone w (by omega) ?_ hnw
        simp only [List.length_cons] at hw2 ⊢; omega
      have hLits1 : ∀ m ∈ m2 :: ms, (renLitFin (vmF vm hvm) m).falsifiedBy ρ1 = true :=
        fun m hm => beq_iff_eq.mpr (hExt1 _ _ (beq_iff_eq.mp (hLits m (List.mem_cons_of_mem _ hm))))
      have hpPos1 : 1 ≤ pref1.length := by rw [hp1Len]; omega
      obtain ⟨hlenR, ρ', hchR, hmemR, hfalR⟩ :=
        selUpAux_spec cnf rawF hn hLenK vm hvm hGsub suf pref1 (m2 :: ms)
          (List.cons_ne_nil _ _) hpPos1 hEqF1 hle1 ρ1 hzPrev1 hzEnd1 hMidNone1 hLits1
      have hr_eq : r = selUpAux hN vm hvm pref1.length (m2 :: ms) := by
        dsimp only [r]; rw [hp1Len]
      refine ⟨?_, ρ', ?_, ?_, ?_⟩
      · rw [List.length_cons, show (selUpAux hN vm hvm (pref.length + 1) (m2 :: ms)).1 = r.1 from rfl,
            hr_eq, hlenR]
        rfl
      · rw [hStep, hr_eq]; exact hchR
      · rw [show (selUpAux hN vm hvm (pref.length + 1) (m2 :: ms)).2 = r.2 from rfl, hr_eq]
        exact hmemR
      · rw [show (selUpAux hN vm hvm (pref.length + 1) (m2 :: ms)).2 = r.2 from rfl, hr_eq]
        exact hfalR
private def mkSelOrCcanCert {n K : Nat} (hN : 0 < n + K) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < n + K) (b0 : Nat) (l0 : Lit n) (ls : List (Lit n)) : RUPCert (n + K) :=
  let z0 := rawWireToLit hN (n + b0, true)
  let c0 : Clause (n + K) := [z0, renLitFin (vmF vm hvm) l0, renLitFin (vmF vm hvm) l0]
  match ls with
  | [] => .chain [] c0
  | m1 :: ms =>
      let r := selUpAux hN vm hvm (b0 + 1) (m1 :: ms)
      .chain ((c0, z0) :: r.1) r.2
private theorem mkSelOrCcanCert_spec {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (hvm : ∀ v, vm v < n + K)
    (hInj : ∀ u v, vm u = vm v → u = v)
    (raw0 : List RawGate) (hvm0 : ∀ v, vm v < n + raw0.length)
    (l0 : Lit n) (ls : List (Lit n)) (hnt : isTautClause (l0 :: ls) = false)
    (rep tailSfx : List RawGate)
    (hEqF : rawF = raw0 ++ (((((vm l0.var, !l0.sign), (vm l0.var, !l0.sign)) ::
      allocSelTailGates vm (n + raw0.length) ls) ++ rep)) ++ tailSfx)
    {F_cur : CNF (n + K)}
    (hGsub : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef (Nat.add_pos_left hn K))),
      c ∈ F_cur) :
    let hN := Nat.add_pos_left hn K
    have hb : raw0.length + 1 + ls.length ≤ K := by
      have hl := congrArg List.length hEqF
      rw [hLenK, List.length_append, List.length_append, List.length_append,
          List.length_cons, allocSelTailGates_length] at hl
      omega
    let sVar : Fin (n + K) := ⟨n + raw0.length + ls.length, by omega⟩
    let cert := mkSelOrCcanCert hN vm hvm raw0.length l0 ls
    let target := ⟨sVar, true⟩ :: renClauseFin (vmF vm hvm) (l0 :: ls)
    cert.size ≤ (l0 :: ls).length + 1 ∧
    cert.isValid F_cur target = true := by
  intro hN hb sVar cert target
  have hntTarget : isTautClause target = false := by
    have hntRen : isTautClause (renClauseFin (vmF vm hvm) (l0 :: ls)) = false := by
      rw [isTautClause_renClauseFin (vmF_inj hvm hInj)]; exact hnt
    cases htt : isTautClause target with
    | false => rfl
    | true =>
        obtain ⟨x, hx, hnx_b⟩ := List.any_eq_true.mp htt
        have hnx := memBool_iff.mp hnx_b
        have hnotS : ∀ y ∈ renClauseFin (vmF vm hvm) (l0 :: ls), y.var ≠ sVar := by
          intro y hy e
          obtain ⟨m, _, rfl⟩ := List.mem_map.mp hy
          have hv := congrArg Fin.val e
          dsimp only [renLitFin, vmF, sVar] at hv
          have := hvm0 m.var; omega
        rcases List.mem_cons.mp hx with rfl | hxR
        · rcases List.mem_cons.mp hnx with h1 | hnxR
          · cases h1
          · exact False.elim (hnotS _ hnxR rfl)
        · rcases List.mem_cons.mp hnx with h1 | hnxR
          · exact False.elim (hnotS x hxR (congrArg Lit.var h1))
          · have ht' : isTautClause (renClauseFin (vmF vm hvm) (l0 :: ls)) = true :=
              List.any_eq_true.mpr ⟨x, hxR, memBool_iff.mpr hnxR⟩
            rw [hntRen] at ht'; cases ht'
  have hfalT := assignNegClause_falsifies_of_not_taut hntTarget
  have hsFal : assignNegClause target sVar = some false := hfalT ⟨sVar, true⟩ List.mem_cons_self
  obtain ⟨_, hc0_ext⟩ := selGate0_clauses cnf rawF hn hLenK vm hvm raw0 l0 ls rep tailSfx hEqF
  have hz0_eq : rawWireToLit hN (n + raw0.length, true) = ⟨⟨n + raw0.length, by omega⟩, true⟩ :=
    rawWireToLit_eq_of_lt hN _ (by omega)
  have hc0Mem : [⟨⟨n + raw0.length, by omega⟩, true⟩,
      renLitFin (vmF vm hvm) l0, renLitFin (vmF vm hvm) l0] ∈ F_cur := hGsub _ hc0_ext
  cases ls with
  | nil =>
      refine ⟨by dsimp only [cert, mkSelOrCcanCert, RUPCert.size, List.length_nil, List.length_cons]; omega, ?_⟩
      dsimp only [cert, mkSelOrCcanCert, RUPCert.isValid, unitPropChain]
      rw [hz0_eq]
      refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hc0Mem, ?_⟩
      refine (Clause.falsifiedBy_iff _ _).mpr fun x hx => ?_
      rcases List.mem_cons.mp hx with rfl | hx1
      · have hfin : (⟨n + raw0.length, by omega⟩ : Fin (n + K)) = sVar :=
          Fin.ext (by dsimp only [sVar, List.length_nil, Nat.add_zero])
        rw [hfin]; exact hsFal
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact hfalT _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · obtain rfl := List.mem_singleton.mp hx2
          exact hfalT _ (List.mem_cons_of_mem _ List.mem_cons_self)
  | cons m1 ms =>
      let z0 : Fin (n + K) := ⟨n + raw0.length, by omega⟩
      let c0 : Clause (n + K) := [⟨z0, true⟩, renLitFin (vmF vm hvm) l0, renLitFin (vmF vm hvm) l0]
      have hz0None : assignNegClause target z0 = none := by
        refine assignNegClause_none_of_not_mem fun x hx e => ?_
        rcases List.mem_cons.mp hx with rfl | hxR
        · have hv := congrArg Fin.val e
          dsimp only [sVar, z0, List.length_cons] at hv; omega
        · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hxR
          have hv := congrArg Fin.val e
          dsimp only [renLitFin, vmF, z0] at hv
          have := hvm0 m.var; omega
      have hOther0 : ∀ x ∈ c0, x = ⟨z0, true⟩ ∨ x.falsifiedBy (assignNegClause target) = true := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact Or.inl rfl
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact Or.inr (beq_iff_eq.mpr (hfalT _ (List.mem_cons_of_mem _ List.mem_cons_self)))
          · obtain rfl := List.mem_singleton.mp hx2
            exact Or.inr (beq_iff_eq.mpr (hfalT _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      have hnf0 : (⟨z0, true⟩ : Lit (n + K)).falsifiedBy (assignNegClause target) = false := by
        dsimp only [Lit.falsifiedBy]; rw [hz0None]; rfl
      let r := selUpAux hN vm hvm (raw0.length + 1) (m1 :: ms)
      obtain ⟨ρ1, hz1, hExt1, hFr1, hStep0⟩ :=
        unitPropChain_step_nf (rest := r.1) hc0Mem List.mem_cons_self hOther0 hnf0
      let g0 : RawGate := ((vm l0.var, !l0.sign), (vm l0.var, !l0.sign))
      let pref1 := raw0 ++ [g0]
      have hp1Len : pref1.length = raw0.length + 1 := by
        dsimp only [pref1]; rw [List.length_append, List.length_singleton]
      have hEqF1 : rawF = pref1 ++
          (allocSelTailGates vm (n + pref1.length - 1) (m1 :: ms) ++ (rep ++ tailSfx)) := by
        dsimp only [pref1, g0]
        rw [hp1Len, show n + (raw0.length + 1) - 1 = n + raw0.length by omega]
        simp only [List.append_assoc, List.singleton_append, List.cons_append]
        simp only [List.append_assoc, List.cons_append] at hEqF
        exact hEqF
      have hle1 : pref1.length + (m1 :: ms).length ≤ K := by rw [hp1Len]; exact hb
      have hzPrev1 : ρ1 ⟨n + pref1.length - 1, by omega⟩ = some true := by
        have hfin : (⟨n + pref1.length - 1, by omega⟩ : Fin (n + K)) = z0 :=
          Fin.ext (by dsimp only [z0]; rw [hp1Len]; omega)
        rw [hfin]; exact hz1
      have hzEnd1 : ρ1 ⟨n + (pref1.length + (m1 :: ms).length - 1), by
          rw [hp1Len]; simp only [List.length_cons] at hb ⊢; omega⟩ = some false := by
        have hfin : (⟨n + (pref1.length + (m1 :: ms).length - 1), by
              rw [hp1Len]; simp only [List.length_cons] at hb ⊢; omega⟩ : Fin (n + K)) = sVar :=
          Fin.ext (by dsimp only [sVar]; rw [hp1Len]; simp only [List.length_cons]; omega)
        rw [hfin]; exact hExt1 _ _ hsFal
      have hMidNone1 : ∀ w : Fin (n + K), pref1.length ≤ w.val - n →
          w.val < n + (pref1.length + (m1 :: ms).length - 1) → n ≤ w.val → ρ1 w = none := by
        intro w hw1 hw2 hnw
        rw [hp1Len] at hw1 hw2
        have hw_ne : w ≠ z0 := fun e => by subst e; dsimp only [z0] at hw1; omega
        rw [hFr1 w hw_ne]
        refine assignNegClause_none_of_not_mem fun y hy ey => ?_
        rcases List.mem_cons.mp hy with rfl | hyR
        · have hv := congrArg Fin.val ey
          dsimp only [sVar] at hv; omega
        · obtain ⟨m, _, rfl⟩ := List.mem_map.mp hyR
          have hv := congrArg Fin.val ey
          dsimp only [renLitFin, vmF] at hv
          have := hvm0 m.var; omega
      have hLits1 : ∀ m ∈ m1 :: ms, (renLitFin (vmF vm hvm) m).falsifiedBy ρ1 = true := by
        intro m hm
        exact beq_iff_eq.mpr
          (hExt1 _ _ (hfalT _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, List.mem_cons_of_mem _ hm, rfl⟩))))
      obtain ⟨hlenR, ρ', hchR, hmemR, hfalR⟩ :=
        selUpAux_spec cnf rawF hn hLenK vm hvm hGsub (rep ++ tailSfx) pref1 (m1 :: ms)
          (List.cons_ne_nil _ _) (by rw [hp1Len]; omega) hEqF1 hle1 ρ1 hzPrev1 hzEnd1 hMidNone1 hLits1
      have hr_eq : r = selUpAux hN vm hvm pref1.length (m1 :: ms) := by
        dsimp only [r]; rw [hp1Len]
      refine ⟨?_, ?_⟩
      · dsimp only [cert, mkSelOrCcanCert, RUPCert.size]
        rw [List.length_cons,
            show (selUpAux hN vm hvm (raw0.length + 1) (m1 :: ms)).1 = r.1 from rfl,
            hr_eq, hlenR]
        simp only [List.length_cons]
        omega
      · dsimp only [cert, mkSelOrCcanCert, RUPCert.isValid]
        rw [hz0_eq]
        dsimp only [r, c0, z0] at hStep0
        rw [hStep0, ← hp1Len, hchR]
        exact Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hmemR, hfalR⟩
private theorem rawWireToLit_false {N : Nat} (hN : 0 < N) (k : Nat) :
    rawWireToLit hN (k, false) = (rawWireToLit hN (k, true)).neg :=
  rawWireToLit_neg hN (k, true)
private theorem repGate_true_clauses {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (ω : PartialAssign n)
    (pref suf : List RawGate) (sIdx : Nat) (v : Fin n) (hω : ω v = some true)
    (hEqF : rawF = pref ++ (allocRepGates pref.length sIdx vm ω ++ suf)) :
    let hN := Nat.add_pos_left hn K
    let G_ext := erExtendedCNF cnf (rawF.map (rawGateToERDef hN))
    let sLit := rawWireToLit hN (sIdx, true)
    let xLit := rawWireToLit hN (vm v, true)
    let uLit := rawWireToLit hN (n + (pref.length + 2 * v.val), true)
    let xpLit := rawWireToLit hN (n + (pref.length + 2 * v.val + 1), true)
    [uLit.neg, sLit.neg] ∈ G_ext ∧
    [uLit.neg, xLit.neg] ∈ G_ext ∧
    [uLit, sLit, xLit] ∈ G_ext ∧
    [xpLit.neg, uLit.neg] ∈ G_ext ∧
    [xpLit, uLit, uLit] ∈ G_ext := by
  intro hN G_ext sLit xLit uLit xpLit
  have hleK : pref.length + 2 * n ≤ K := by
    have hl := congrArg List.length hEqF
    rw [hLenK, List.length_append, List.length_append, allocRepGates_length] at hl
    omega
  have hlt0 : pref.length + 2 * v.val < K := by have := v.isLt; omega
  have hlt1 : pref.length + 2 * v.val + 1 < K := by have := v.isLt; omega
  obtain ⟨hg0, hg1⟩ := allocRepGates_getElem pref.length sIdx vm ω v
  have hget0 : rawF[pref.length + 2 * v.val]? = some (repPair pref.length sIdx vm ω v).1 := by
    rw [hEqF, List.getElem?_append_right (by omega),
        show pref.length + 2 * v.val - pref.length = 2 * v.val by omega,
        List.getElem?_append_left (by rw [allocRepGates_length]; have := v.isLt; omega)]
    exact hg0
  have hget1 : rawF[pref.length + 2 * v.val + 1]? = some (repPair pref.length sIdx vm ω v).2 := by
    rw [hEqF, List.getElem?_append_right (by omega),
        show pref.length + 2 * v.val + 1 - pref.length = 2 * v.val + 1 by omega,
        List.getElem?_append_left (by rw [allocRepGates_length]; have := v.isLt; omega)]
    exact hg1
  obtain ⟨hu1, hu2, hu3⟩ := gate_tseitin_mem cnf rawF hn hLenK hlt0 hget0
  obtain ⟨hxp1, _, hxp3⟩ := gate_tseitin_mem cnf rawF hn hLenK hlt1 hget1
  dsimp only [repPair] at hu1 hu2 hu3 hxp1 hxp3
  rw [hω] at hu1 hu2 hu3 hxp1 hxp3
  dsimp only at hu1 hu2 hu3 hxp1 hxp3
  have huLit_eq : uLit = ⟨⟨n + (pref.length + 2 * v.val), Nat.add_lt_add_left hlt0 n⟩, true⟩ :=
    rawWireToLit_eq_of_lt hN _ (Nat.add_lt_add_left hlt0 n)
  have hxpLit_eq : xpLit =
      ⟨⟨n + (pref.length + 2 * v.val + 1), Nat.add_lt_add_left hlt1 n⟩, true⟩ :=
    rawWireToLit_eq_of_lt hN _ (Nat.add_lt_add_left hlt1 n)
  have hsNeg : rawWireToLit hN (sIdx, false) = sLit.neg := rawWireToLit_false hN sIdx
  have hxNeg : rawWireToLit hN (vm v, false) = xLit.neg := rawWireToLit_false hN (vm v)
  have huNeg : rawWireToLit hN (n + (pref.length + 2 * v.val), false) = uLit.neg :=
    rawWireToLit_false hN _
  rw [hsNeg] at hu1
  rw [hsNeg, lit_neg_neg] at hu3
  rw [hxNeg] at hu2
  rw [hxNeg, lit_neg_neg] at hu3
  rw [huNeg] at hxp1
  rw [huNeg, lit_neg_neg] at hxp3
  rw [← huLit_eq] at hu3
  have huNegL : (⟨⟨n + (pref.length + 2 * v.val), Nat.add_lt_add_left hlt0 n⟩, false⟩ : Lit (n + K)) =
      uLit.neg := by rw [huLit_eq]; rfl
  have hxpNegL :
      (⟨⟨n + (pref.length + 2 * v.val + 1), Nat.add_lt_add_left hlt1 n⟩, false⟩ : Lit (n + K)) =
      xpLit.neg := by rw [hxpLit_eq]; rfl
  rw [huNegL] at hu1 hu2
  rw [hxpNegL] at hxp1
  rw [← hxpLit_eq] at hxp3
  exact ⟨hu1, hu2, hu3, hxp1, hxp3⟩
private theorem repGate_false_clauses {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (ω : PartialAssign n)
    (pref suf : List RawGate) (sIdx : Nat) (v : Fin n) (hω : ω v = some false)
    (hEqF : rawF = pref ++ (allocRepGates pref.length sIdx vm ω ++ suf)) :
    let hN := Nat.add_pos_left hn K
    let G_ext := erExtendedCNF cnf (rawF.map (rawGateToERDef hN))
    let sLit := rawWireToLit hN (sIdx, true)
    let xLit := rawWireToLit hN (vm v, true)
    let xpLit := rawWireToLit hN (n + (pref.length + 2 * v.val + 1), true)
    [xpLit.neg, sLit.neg] ∈ G_ext ∧
    [xpLit.neg, xLit] ∈ G_ext ∧
    [xpLit, sLit, xLit.neg] ∈ G_ext := by
  intro hN G_ext sLit xLit xpLit
  have hleK : pref.length + 2 * n ≤ K := by
    have hl := congrArg List.length hEqF
    rw [hLenK, List.length_append, List.length_append, allocRepGates_length] at hl
    omega
  have hlt1 : pref.length + 2 * v.val + 1 < K := by have := v.isLt; omega
  obtain ⟨_, hg1⟩ := allocRepGates_getElem pref.length sIdx vm ω v
  have hget1 : rawF[pref.length + 2 * v.val + 1]? = some (repPair pref.length sIdx vm ω v).2 := by
    rw [hEqF, List.getElem?_append_right (by omega),
        show pref.length + 2 * v.val + 1 - pref.length = 2 * v.val + 1 by omega,
        List.getElem?_append_left (by rw [allocRepGates_length]; have := v.isLt; omega)]
    exact hg1
  obtain ⟨hxp1, hxp2, hxp3⟩ := gate_tseitin_mem cnf rawF hn hLenK hlt1 hget1
  dsimp only [repPair] at hxp1 hxp2 hxp3
  rw [hω] at hxp1 hxp2 hxp3
  dsimp only at hxp1 hxp2 hxp3
  have hxpLit_eq : xpLit =
      ⟨⟨n + (pref.length + 2 * v.val + 1), Nat.add_lt_add_left hlt1 n⟩, true⟩ :=
    rawWireToLit_eq_of_lt hN _ (Nat.add_lt_add_left hlt1 n)
  have hsNeg : rawWireToLit hN (sIdx, false) = sLit.neg := rawWireToLit_false hN sIdx
  rw [hsNeg] at hxp1
  rw [hsNeg, lit_neg_neg] at hxp3
  have hxpNegL :
      (⟨⟨n + (pref.length + 2 * v.val + 1), Nat.add_lt_add_left hlt1 n⟩, false⟩ : Lit (n + K)) =
      xpLit.neg := by rw [hxpLit_eq]; rfl
  rw [hxpNegL] at hxp1 hxp2
  rw [← hxpLit_eq] at hxp3
  exact ⟨hxp1, hxp2, hxp3⟩
private def shiftNotSStep {n K : Nat} (hN : 0 < n + K) (base sIdx : Nat)
    (vm : Fin n → Nat) (ω : PartialAssign n) (l : Lit n) :
    List (Clause (n + K) × Lit (n + K)) :=
  let v := l.var
  let sLit := rawWireToLit hN (sIdx, true)
  let xLit := rawWireToLit hN (vm v, true)
  let uLit := rawWireToLit hN (n + (base + 2 * v.val), true)
  let xpLit := rawWireToLit hN (n + (base + 2 * v.val + 1), true)
  match ω v with
  | none => []
  | some true =>
      if l.sign then [([xpLit, uLit, uLit], uLit), ([uLit.neg, xLit.neg], xLit.neg)]
      else [([xpLit.neg, uLit.neg], uLit.neg), ([uLit, sLit, xLit], xLit)]
  | some false =>
      if l.sign then [([xpLit, sLit, xLit.neg], xLit.neg)]
      else [([xpLit.neg, xLit], xLit)]
private def mkShiftNotSCert {n K : Nat} (hN : 0 < n + K) (base sIdx : Nat)
    (vm : Fin n → Nat) (ω : PartialAssign n) (Xcan : Clause n) (conf : Clause (n + K)) :
    RUPCert (n + K) :=
  .chain (Xcan.flatMap (shiftNotSStep hN base sIdx vm ω)) conf
private theorem not_taut_cons_lit {N : Nat} {sLit : Lit N} {C : Clause N}
    (hnt : isTautClause C = false) (hnot : ∀ y ∈ C, y.var ≠ sLit.var) :
    isTautClause (sLit :: C) = false := by
  cases htt : isTautClause (sLit :: C) with
  | false => rfl
  | true =>
      obtain ⟨x, hx, hnx_b⟩ := List.any_eq_true.mp htt
      have hnx := memBool_iff.mp hnx_b
      rcases List.mem_cons.mp hx with rfl | hxR
      · rcases List.mem_cons.mp hnx with h1 | hnxR
        · exact False.elim (lit_neg_ne_self x h1)
        · exact False.elim (hnot x.neg hnxR rfl)
      · rcases List.mem_cons.mp hnx with h1 | hnxR
        · have hv : x.neg.var = sLit.var := congrArg Lit.var h1
          exact False.elim (hnot x hxR hv)
        · have ht' : isTautClause C = true := List.any_eq_true.mpr ⟨x, hxR, memBool_iff.mpr hnxR⟩
          rw [hnt] at ht'; cases ht'
private theorem nextVM_ne_sIdx {n : Nat} {b0 base sIdx : Nat} {vm : Fin n → Nat}
    {ω : PartialAssign n} (hvm0 : ∀ v, vm v < n + b0) (hsLo : n + b0 ≤ sIdx)
    (hsHi : sIdx < n + base) (v : Fin n) :
    nextVM base vm ω v ≠ sIdx := by
  dsimp only [nextVM]
  cases ω v with
  | none => dsimp only; have := hvm0 v; omega
  | some _ => dsimp only; omega
private theorem shiftNotSStep_spec {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (hvm : ∀ v, vm v < n + K)
    (hInj : ∀ u v, vm u = vm v → u = v)
    (ω : PartialAssign n) (pref suf : List RawGate)
    (b0 sIdx : Nat) (hvm0 : ∀ v, vm v < n + b0) (hsLo : n + b0 ≤ sIdx)
    (hsHi : sIdx < n + pref.length)
    (hEqF : rawF = pref ++ (allocRepGates pref.length sIdx vm ω ++ suf))
    (hvm' : ∀ v, nextVM pref.length vm ω v < n + K)
    {F_cur : CNF (n + K)}
    (hGsub : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef (Nat.add_pos_left hn K))),
      c ∈ F_cur)
    {Xcan : Clause n} (hntX : isTautClause Xcan = false)
    {l : Lit n} (hlX : l ∈ Xcan) (ρ : PartialAssign (n + K))
    (hS : ρ ⟨sIdx, by
      have hl := congrArg List.length hEqF
      rw [hLenK, List.length_append, List.length_append, allocRepGates_length] at hl
      omega⟩ = some false)
    (hXp : ∀ m ∈ Xcan, ρ (vmF (nextVM pref.length vm ω) hvm' m.var) = some (!m.sign))
    (hU : ∀ (v : Fin n) b, ω v = some b → ∀ bu,
      ρ ⟨n + (pref.length + 2 * v.val), by
        have hl := congrArg List.length hEqF
        rw [hLenK, List.length_append, List.length_append, allocRepGates_length] at hl
        have := v.isLt; omega⟩ = some bu →
      ∃ m ∈ Xcan, m.var = v ∧ bu = m.sign)
    (hX : ∀ (v : Fin n) b, ω v = some b → ∀ bx,
      ρ (vmF vm hvm v) = some bx → ∃ m ∈ Xcan, m.var = v ∧ bx = !m.sign) :
    let hN := Nat.add_pos_left hn K
    let st := shiftNotSStep hN pref.length sIdx vm ω l
    st.length ≤ 2 ∧
    ∃ ρ1 : PartialAssign (n + K),
      unitPropChain F_cur ρ st = some ρ1 ∧
      (∀ w b, ρ w = some b → ρ1 w = some b) ∧
      ρ1 (vmF vm hvm l.var) = some (!l.sign) ∧
      ρ1 ⟨sIdx, by
        have hl := congrArg List.length hEqF
        rw [hLenK, List.length_append, List.length_append, allocRepGates_length] at hl
        omega⟩ = some false ∧
      (∀ m ∈ Xcan, ρ1 (vmF (nextVM pref.length vm ω) hvm' m.var) = some (!m.sign)) ∧
      (∀ (v : Fin n) b, ω v = some b → ∀ bu,
        ρ1 ⟨n + (pref.length + 2 * v.val), by
          have hl := congrArg List.length hEqF
          rw [hLenK, List.length_append, List.length_append, allocRepGates_length] at hl
          have := v.isLt; omega⟩ = some bu →
        ∃ m ∈ Xcan, m.var = v ∧ bu = m.sign) ∧
      (∀ (v : Fin n) b, ω v = some b → ∀ bx,
        ρ1 (vmF vm hvm v) = some bx → ∃ m ∈ Xcan, m.var = v ∧ bx = !m.sign) := by
  intro hN st
  have hleK : pref.length + 2 * n ≤ K := by
    have hl := congrArg List.length hEqF
    rw [hLenK, List.length_append, List.length_append, allocRepGates_length] at hl
    omega
  let v := l.var
  have hSameSign : ∀ m ∈ Xcan, m.var = v → m.sign = l.sign := fun m hm hmv => by
    cases hms : (m.sign == l.sign) with
    | true => exact beq_iff_eq.mp hms
    | false =>
        have hmNeg : m = l.neg := by
          rcases m with ⟨ vm1, sm1 ⟩; rcases l with ⟨ vl1, sl1 ⟩
          dsimp only [v, Lit.neg] at hmv hms ⊢
          subst hmv
          have : sm1 = !sl1 := by cases sm1 <;> cases sl1 <;> first | rfl | cases hms
          subst this; rfl
        have ht : isTautClause Xcan = true :=
          List.any_eq_true.mpr ⟨l, hlX, memBool_iff.mpr (hmNeg ▸ hm)⟩
        rw [hntX] at ht; cases ht
  dsimp only [st, shiftNotSStep]
  cases hωv : ω v with
  | none =>
      refine ⟨Nat.zero_le 2, ρ, rfl, (fun _ _ h => h), ?_, hS, hXp, hU, hX⟩
      have hvmEq : vmF (nextVM pref.length vm ω) hvm' v = vmF vm hvm v := by
        apply Fin.ext; dsimp only [vmF, nextVM]; rw [hωv]
      rw [← hvmEq]; exact hXp l hlX
  | some bv =>
      let sLit := rawWireToLit hN (sIdx, true)
      let xLit := rawWireToLit hN (vm v, true)
      let uLit := rawWireToLit hN (n + (pref.length + 2 * v.val), true)
      let xpLit := rawWireToLit hN (n + (pref.length + 2 * v.val + 1), true)
      have hsVar : rawWireToLit hN (sIdx, true) = ⟨⟨sIdx, by omega⟩, true⟩ :=
        rawWireToLit_eq_of_lt hN _ (by omega)
      have hxVar : rawWireToLit hN (vm v, true) = ⟨vmF vm hvm v, true⟩ :=
        rawWireToLit_eq_of_lt hN _ (hvm v)
      have huVar : rawWireToLit hN (n + (pref.length + 2 * v.val), true) =
          ⟨⟨n + (pref.length + 2 * v.val), by have := v.isLt; omega⟩, true⟩ :=
        rawWireToLit_eq_of_lt hN _ (by have := v.isLt; omega)
      have hxpVar : rawWireToLit hN (n + (pref.length + 2 * v.val + 1), true) =
          ⟨vmF (nextVM pref.length vm ω) hvm' v, true⟩ := by
        have hlt : n + (pref.length + 2 * v.val + 1) < n + K := by have := v.isLt; omega
        rw [rawWireToLit_eq_of_lt hN (n + (pref.length + 2 * v.val + 1), true) hlt]
        congr 1; apply Fin.ext; dsimp only [vmF, nextVM]; rw [hωv]
      have hxpRho : ρ xpLit.var = some (!l.sign) := by dsimp only [xpLit]; rw [hxpVar]; exact hXp l hlX
      have hsRho : ρ sLit.var = some false := by dsimp only [sLit]; rw [hsVar]; exact hS
      cases bv with
      | true =>
          obtain ⟨_, hc_ux, hc_usx, hc_xpu, hc_xpuu⟩ :=
            repGate_true_clauses cnf rawF hn hLenK vm ω pref suf sIdx v hωv hEqF
          cases hls : l.sign with
          | true =>
              rw [ite_pos_eq rfl]
              have hnfU : uLit.falsifiedBy ρ = false := by
                cases hf : uLit.falsifiedBy ρ with
                | false => rfl
                | true =>
                    have h1 : ρ uLit.var = some false := by
                      have h2 := beq_iff_eq.mp hf
                      dsimp only [uLit] at h2 ⊢; rw [huVar] at h2 ⊢; exact h2
                    dsimp only [uLit] at h1; rw [huVar] at h1
                    obtain ⟨m, hm, hmv, hms⟩ := hU v true hωv false h1
                    have := hSameSign m hm hmv; rw [hls, ← hms] at this; cases this
              have hOth1 : ∀ y ∈ ([xpLit, uLit, uLit] : Clause (n + K)),
                  y = uLit ∨ y.falsifiedBy ρ = true := by
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy1
                · right; dsimp only [Lit.falsifiedBy]; rw [hxpRho]; dsimp only [xpLit]; rw [hxpVar, hls]; rfl
                · rcases List.mem_cons.mp hy1 with rfl | hy2
                  · exact Or.inl rfl
                  · exact Or.inl (List.mem_singleton.mp hy2)
              obtain ⟨ρa, hua, hExta, hFra, hStepa⟩ :=
                unitPropChain_step_nf (rest := [([uLit.neg, xLit.neg], xLit.neg)])
                  (hGsub _ hc_xpuu) (List.mem_cons_of_mem _ List.mem_cons_self) hOth1 hnfU
              have hnfX : xLit.neg.falsifiedBy ρa = false := by
                cases hf : xLit.neg.falsifiedBy ρa with
                | false => rfl
                | true =>
                    have h1 : ρa xLit.var = some true := by
                      have h2 := beq_iff_eq.mp hf
                      dsimp only [xLit] at h2 ⊢; rw [hxVar] at h2 ⊢; exact h2
                    have hne : xLit.var ≠ uLit.var := by
                      intro e; have hv := congrArg Fin.val e
                      dsimp only [xLit, uLit] at hv
                      rw [hxVar, huVar] at hv; dsimp only [vmF] at hv; have := hvm0 v; omega
                    rw [hFra _ hne] at h1; dsimp only [xLit] at h1; rw [hxVar] at h1
                    obtain ⟨m, hm, hmv, hms⟩ := hX v true hωv true h1
                    have := hSameSign m hm hmv; rw [hls] at this; rw [this] at hms; cases hms
              have hOth2 : ∀ y ∈ ([uLit.neg, xLit.neg] : Clause (n + K)),
                  y = xLit.neg ∨ y.falsifiedBy ρa = true := by
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy1
                · right; dsimp only [Lit.falsifiedBy, Lit.neg, uLit]; rw [hua, huVar]; rfl
                · exact Or.inl (List.mem_singleton.mp hy1)
              obtain ⟨ρb, hxb, hExtb, hFrb, hStepb⟩ :=
                unitPropChain_step_nf (rest := []) (hGsub _ hc_ux)
                  (List.mem_cons_of_mem _ List.mem_cons_self) hOth2 hnfX
              refine ⟨Nat.le_refl 2, ρb, by rw [hStepa, hStepb]; rfl,
                fun w b hw => hExtb w b (hExta w b hw),
                by rw [hxVar] at hxb; exact hxb,
                hExtb _ _ (hExta _ _ hS),
                fun m hm => hExtb _ _ (hExta _ _ (hXp m hm)), ?_, ?_⟩
              · intro w bw hωw bu hbu
                have hne_x : (⟨n + (pref.length + 2 * w.val), by have := w.isLt; omega⟩ : Fin (n + K)) ≠
                    xLit.neg.var := by
                  intro e; have hv := congrArg Fin.val e
                  dsimp only [xLit] at hv
                  rw [hxVar] at hv; dsimp only [Lit.neg, vmF] at hv; have := hvm0 v; omega
                rw [hFrb _ hne_x] at hbu
                by_cases hwu : w = v
                · subst hwu
                  have hfin : (⟨n + (pref.length + 2 * v.val), by have := v.isLt; omega⟩ : Fin (n + K)) =
                      uLit.var := by dsimp only [uLit]; rw [huVar]
                  rw [hfin] at hbu; dsimp only [uLit] at hbu; rw [hua, huVar] at hbu
                  injection hbu with hbu'; exact ⟨l, hlX, rfl, hbu'.symm.trans hls.symm⟩
                · have hne_u : (⟨n + (pref.length + 2 * w.val), by have := w.isLt; omega⟩ : Fin (n + K)) ≠
                      uLit.var := by
                    intro e; have hv := congrArg Fin.val e; dsimp only [uLit] at hv; rw [huVar] at hv
                    dsimp only at hv; exact hwu (Fin.ext (by omega))
                  rw [hFra _ hne_u] at hbu; exact hU w bw hωw bu hbu
              · intro w bw hωw bx hbx
                by_cases hwu : w = v
                · subst hwu
                  have hfin : vmF vm hvm v = xLit.neg.var := by dsimp only [xLit]; rw [hxVar]; rfl
                  rw [hfin] at hbx; dsimp only [xLit] at hbx; rw [hxb, hxVar] at hbx
                  injection hbx with hbx'; exact ⟨l, hlX, rfl, hbx'.symm.trans (by rw [hls]; rfl)⟩
                · have hne1 : vmF vm hvm w ≠ xLit.neg.var := by
                    intro e; dsimp only [xLit] at e; rw [hxVar] at e; exact hwu (vmF_inj hvm hInj _ _ e)
                  have hne2 : vmF vm hvm w ≠ uLit.var := by
                    intro e; have hv := congrArg Fin.val e; dsimp only [uLit] at hv; rw [huVar] at hv
                    dsimp only [vmF] at hv; have := hvm0 w; omega
                  rw [hFrb _ hne1, hFra _ hne2] at hbx; exact hX w bw hωw bx hbx
          | false =>
              rw [ite_neg_eq Bool.false_ne_true]
              have hnfU : uLit.neg.falsifiedBy ρ = false := by
                cases hf : uLit.neg.falsifiedBy ρ with
                | false => rfl
                | true =>
                    have h1 : ρ uLit.var = some true := by
                      have h2 := beq_iff_eq.mp hf
                      dsimp only [uLit] at h2 ⊢; rw [huVar] at h2 ⊢; exact h2
                    dsimp only [uLit] at h1; rw [huVar] at h1
                    obtain ⟨m, hm, hmv, hms⟩ := hU v true hωv true h1
                    have := hSameSign m hm hmv; rw [hls, ← hms] at this; cases this
              have hOth1 : ∀ y ∈ ([xpLit.neg, uLit.neg] : Clause (n + K)),
                  y = uLit.neg ∨ y.falsifiedBy ρ = true := by
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy1
                · right; dsimp only [Lit.falsifiedBy, Lit.neg]; rw [hxpRho]; dsimp only [xpLit]; rw [hxpVar, hls]; rfl
                · exact Or.inl (List.mem_singleton.mp hy1)
              obtain ⟨ρa, hua, hExta, hFra, hStepa⟩ :=
                unitPropChain_step_nf (rest := [([uLit, sLit, xLit], xLit)])
                  (hGsub _ hc_xpu) (List.mem_cons_of_mem _ List.mem_cons_self) hOth1 hnfU
              have hnfX : xLit.falsifiedBy ρa = false := by
                cases hf : xLit.falsifiedBy ρa with
                | false => rfl
                | true =>
                    have h1 : ρa xLit.var = some false := by
                      have h2 := beq_iff_eq.mp hf
                      dsimp only [xLit] at h2 ⊢; rw [hxVar] at h2 ⊢; exact h2
                    have hne : xLit.var ≠ uLit.neg.var := by
                      intro e; have hv := congrArg Fin.val e
                      dsimp only [xLit, uLit] at hv
                      rw [hxVar, huVar] at hv; dsimp only [Lit.neg, vmF] at hv; have := hvm0 v; omega
                    rw [hFra _ hne] at h1; dsimp only [xLit] at h1; rw [hxVar] at h1
                    obtain ⟨m, hm, hmv, hms⟩ := hX v true hωv false h1
                    have := hSameSign m hm hmv; rw [hls] at this; rw [this] at hms; cases hms
              have hOth2 : ∀ y ∈ ([uLit, sLit, xLit] : Clause (n + K)),
                  y = xLit ∨ y.falsifiedBy ρa = true := by
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy1
                · right; dsimp only [Lit.falsifiedBy, uLit]
                  rw [huVar] at hua ⊢; dsimp only [Lit.neg] at hua; rw [hua]; rfl
                · rcases List.mem_cons.mp hy1 with rfl | hy2
                  · right; dsimp only [Lit.falsifiedBy]; rw [hExta _ _ hsRho]; dsimp only [sLit]; rw [hsVar]; rfl
                  · exact Or.inl (List.mem_singleton.mp hy2)
              obtain ⟨ρb, hxb, hExtb, hFrb, hStepb⟩ :=
                unitPropChain_step_nf (rest := []) (hGsub _ hc_usx)
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hOth2 hnfX
              refine ⟨Nat.le_refl 2, ρb, by rw [hStepa, hStepb]; rfl,
                fun w b hw => hExtb w b (hExta w b hw),
                by rw [hxVar] at hxb; exact hxb,
                hExtb _ _ (hExta _ _ hS),
                fun m hm => hExtb _ _ (hExta _ _ (hXp m hm)), ?_, ?_⟩
              · intro w bw hωw bu hbu
                have hne_x : (⟨n + (pref.length + 2 * w.val), by have := w.isLt; omega⟩ : Fin (n + K)) ≠
                    xLit.var := by
                  intro e; have hv := congrArg Fin.val e
                  dsimp only [xLit] at hv
                  rw [hxVar] at hv; dsimp only [vmF] at hv; have := hvm0 v; omega
                rw [hFrb _ hne_x] at hbu
                by_cases hwu : w = v
                · subst hwu
                  have hfin : (⟨n + (pref.length + 2 * v.val), by have := v.isLt; omega⟩ : Fin (n + K)) =
                      uLit.neg.var := by dsimp only [uLit]; rw [huVar]; rfl
                  rw [hfin] at hbu; dsimp only [uLit] at hbu; rw [hua, huVar] at hbu
                  injection hbu with hbu'; exact ⟨l, hlX, rfl, hbu'.symm.trans hls.symm⟩
                · have hne_u : (⟨n + (pref.length + 2 * w.val), by have := w.isLt; omega⟩ : Fin (n + K)) ≠
                      uLit.neg.var := by
                    intro e; have hv := congrArg Fin.val e; dsimp only [uLit] at hv; rw [huVar] at hv
                    dsimp only [Lit.neg] at hv; exact hwu (Fin.ext (by omega))
                  rw [hFra _ hne_u] at hbu; exact hU w bw hωw bu hbu
              · intro w bw hωw bx hbx
                by_cases hwu : w = v
                · subst hwu
                  have hfin : vmF vm hvm v = xLit.var := by dsimp only [xLit]; rw [hxVar]
                  rw [hfin] at hbx; dsimp only [xLit] at hbx; rw [hxb, hxVar] at hbx
                  injection hbx with hbx'; exact ⟨l, hlX, rfl, hbx'.symm.trans (by rw [hls]; rfl)⟩
                · have hne1 : vmF vm hvm w ≠ xLit.var := by
                    intro e; dsimp only [xLit] at e; rw [hxVar] at e; exact hwu (vmF_inj hvm hInj _ _ e)
                  have hne2 : vmF vm hvm w ≠ uLit.neg.var := by
                    intro e; have hv := congrArg Fin.val e; dsimp only [uLit] at hv; rw [huVar] at hv
                    dsimp only [Lit.neg, vmF] at hv; have := hvm0 w; omega
                  rw [hFrb _ hne1, hFra _ hne2] at hbx; exact hX w bw hωw bx hbx
      | false =>
          obtain ⟨_, hc_xpx, hc_xpsx⟩ :=
            repGate_false_clauses cnf rawF hn hLenK vm ω pref suf sIdx v hωv hEqF
          cases hls : l.sign with
          | true =>
              rw [ite_pos_eq rfl]
              have hnfX : xLit.neg.falsifiedBy ρ = false := by
                cases hf : xLit.neg.falsifiedBy ρ with
                | false => rfl
                | true =>
                    have h1 : ρ xLit.var = some true := by
                      have h2 := beq_iff_eq.mp hf
                      dsimp only [xLit] at h2 ⊢; rw [hxVar] at h2 ⊢; exact h2
                    dsimp only [xLit] at h1; rw [hxVar] at h1
                    obtain ⟨m, hm, hmv, hms⟩ := hX v false hωv true h1
                    have := hSameSign m hm hmv; rw [hls] at this; rw [this] at hms; cases hms
              have hOth : ∀ y ∈ ([xpLit, sLit, xLit.neg] : Clause (n + K)),
                  y = xLit.neg ∨ y.falsifiedBy ρ = true := by
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy1
                · right; dsimp only [Lit.falsifiedBy]; rw [hxpRho]; dsimp only [xpLit]; rw [hxpVar, hls]; rfl
                · rcases List.mem_cons.mp hy1 with rfl | hy2
                  · right; dsimp only [Lit.falsifiedBy]; rw [hsRho]; dsimp only [sLit]; rw [hsVar]; rfl
                  · exact Or.inl (List.mem_singleton.mp hy2)
              obtain ⟨ρa, hxa, hExta, hFra, hStepa⟩ :=
                unitPropChain_step_nf (rest := []) (hGsub _ hc_xpsx)
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) hOth hnfX
              refine ⟨by rw [ite_pos_eq rfl]; dsimp only [List.length_cons, List.length_nil]; omega,
                ρa, hStepa, hExta,
                by rw [hxVar] at hxa; exact hxa,
                hExta _ _ hS,
                fun m hm => hExta _ _ (hXp m hm), ?_, ?_⟩
              · intro w bw hωw bu hbu
                have hne : (⟨n + (pref.length + 2 * w.val), by have := w.isLt; omega⟩ : Fin (n + K)) ≠
                    xLit.neg.var := by
                  intro e; have hv := congrArg Fin.val e
                  dsimp only [xLit] at hv
                  rw [hxVar] at hv; dsimp only [Lit.neg, vmF] at hv; have := hvm0 v; omega
                rw [hFra _ hne] at hbu; exact hU w bw hωw bu hbu
              · intro w bw hωw bx hbx
                by_cases hwu : w = v
                · subst hwu
                  have hfin : vmF vm hvm v = xLit.neg.var := by dsimp only [xLit]; rw [hxVar]; rfl
                  rw [hfin] at hbx; dsimp only [xLit] at hbx; rw [hxa, hxVar] at hbx
                  injection hbx with hbx'; exact ⟨l, hlX, rfl, hbx'.symm.trans (by rw [hls]; rfl)⟩
                · have hne : vmF vm hvm w ≠ xLit.neg.var := by
                    intro e; dsimp only [xLit] at e; rw [hxVar] at e; exact hwu (vmF_inj hvm hInj _ _ e)
                  rw [hFra _ hne] at hbx; exact hX w bw hωw bx hbx
          | false =>
              rw [ite_neg_eq Bool.false_ne_true]
              have hnfX : xLit.falsifiedBy ρ = false := by
                cases hf : xLit.falsifiedBy ρ with
                | false => rfl
                | true =>
                    have h1 : ρ xLit.var = some false := by
                      have h2 := beq_iff_eq.mp hf
                      dsimp only [xLit] at h2 ⊢; rw [hxVar] at h2 ⊢; exact h2
                    dsimp only [xLit] at h1; rw [hxVar] at h1
                    obtain ⟨m, hm, hmv, hms⟩ := hX v false hωv false h1
                    have := hSameSign m hm hmv; rw [hls] at this; rw [this] at hms; cases hms
              have hOth : ∀ y ∈ ([xpLit.neg, xLit] : Clause (n + K)),
                  y = xLit ∨ y.falsifiedBy ρ = true := by
                intro y hy
                rcases List.mem_cons.mp hy with rfl | hy1
                · right; dsimp only [Lit.falsifiedBy, Lit.neg]; rw [hxpRho]; dsimp only [xpLit]; rw [hxpVar, hls]; rfl
                · exact Or.inl (List.mem_singleton.mp hy1)
              obtain ⟨ρa, hxa, hExta, hFra, hStepa⟩ :=
                unitPropChain_step_nf (rest := []) (hGsub _ hc_xpx)
                  (List.mem_cons_of_mem _ List.mem_cons_self) hOth hnfX
              refine ⟨by rw [ite_neg_eq Bool.false_ne_true]; dsimp only [List.length_cons, List.length_nil]; omega,
                ρa, hStepa, hExta,
                by rw [hxVar] at hxa; exact hxa,
                hExta _ _ hS,
                fun m hm => hExta _ _ (hXp m hm), ?_, ?_⟩
              · intro w bw hωw bu hbu
                have hne : (⟨n + (pref.length + 2 * w.val), by have := w.isLt; omega⟩ : Fin (n + K)) ≠
                    xLit.var := by
                  intro e; have hv := congrArg Fin.val e
                  dsimp only [xLit] at hv
                  rw [hxVar] at hv; dsimp only [vmF] at hv; have := hvm0 v; omega
                rw [hFra _ hne] at hbu; exact hU w bw hωw bu hbu
              · intro w bw hωw bx hbx
                by_cases hwu : w = v
                · subst hwu
                  have hfin : vmF vm hvm v = xLit.var := by dsimp only [xLit]; rw [hxVar]
                  rw [hfin] at hbx; dsimp only [xLit] at hbx; rw [hxa, hxVar] at hbx
                  injection hbx with hbx'; exact ⟨l, hlX, rfl, hbx'.symm.trans (by rw [hls]; rfl)⟩
                · have hne : vmF vm hvm w ≠ xLit.var := by
                    intro e; dsimp only [xLit] at e; rw [hxVar] at e; exact hwu (vmF_inj hvm hInj _ _ e)
                  rw [hFra _ hne] at hbx; exact hX w bw hωw bx hbx
private theorem mkShiftNotSCert_spec {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (hvm : ∀ v, vm v < n + K)
    (hInj : ∀ u v, vm u = vm v → u = v)
    (ω : PartialAssign n) (pref suf : List RawGate)
    (b0 sIdx : Nat) (hvm0 : ∀ v, vm v < n + b0) (hsLo : n + b0 ≤ sIdx)
    (hsHi : sIdx < n + pref.length)
    (hEqF : rawF = pref ++ (allocRepGates pref.length sIdx vm ω ++ suf))
    (hvm' : ∀ v, nextVM pref.length vm ω v < n + K)
    (hInj' : ∀ u v, nextVM pref.length vm ω u = nextVM pref.length vm ω v → u = v)
    {F_cur : CNF (n + K)}
    (hGsub : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef (Nat.add_pos_left hn K))),
      c ∈ F_cur)
    {Xcan : Clause n} (hntX : isTautClause Xcan = false)
    {conf : Clause (n + K)} (hConfMem : conf ∈ F_cur)
    (hConfSub : ∀ y ∈ conf,
      y = rawWireToLit (Nat.add_pos_left hn K) (sIdx, true) ∨
      y ∈ renClauseFin (vmF vm hvm) Xcan) :
    let hN := Nat.add_pos_left hn K
    let sLit := rawWireToLit hN (sIdx, true)
    let target := sLit :: renClauseFin (vmF (nextVM pref.length vm ω) hvm') Xcan
    let cert := mkShiftNotSCert hN pref.length sIdx vm ω Xcan conf
    cert.size ≤ 2 * Xcan.length + 1 ∧
    cert.isValid F_cur target = true := by
  intro hN sLit target cert
  have hleK : pref.length + 2 * n ≤ K := by
    have hl := congrArg List.length hEqF
    rw [hLenK, List.length_append, List.length_append, allocRepGates_length] at hl
    omega
  have hsLit_eq : rawWireToLit hN (sIdx, true) = ⟨⟨sIdx, by omega⟩, true⟩ :=
    rawWireToLit_eq_of_lt hN _ (by omega)
  have hntRen : isTautClause (renClauseFin (vmF (nextVM pref.length vm ω) hvm') Xcan) = false := by
    rw [isTautClause_renClauseFin (vmF_inj hvm' hInj')]; exact hntX
  have hntT : isTautClause target = false := by
    refine not_taut_cons_lit hntRen fun y hy e => ?_
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hy
    have hv := congrArg Fin.val e
    dsimp only [sLit] at hv; rw [hsLit_eq] at hv; dsimp only [renLitFin, vmF] at hv
    exact nextVM_ne_sIdx hvm0 hsLo hsHi m.var hv
  have hfalT := assignNegClause_falsifies_of_not_taut hntT
  have hS0 : assignNegClause target ⟨sIdx, by omega⟩ = some false := by
    have := hfalT sLit List.mem_cons_self
    dsimp only [sLit] at this; rw [hsLit_eq] at this; exact this
  have hXp0 : ∀ m ∈ Xcan,
      assignNegClause target (vmF (nextVM pref.length vm ω) hvm' m.var) = some (!m.sign) :=
    fun m hm => hfalT _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, hm, rfl⟩))
  have hU0 : ∀ (v : Fin n) b, ω v = some b → ∀ bu,
      assignNegClause target ⟨n + (pref.length + 2 * v.val), by have := v.isLt; omega⟩ = some bu →
      ∃ m ∈ Xcan, m.var = v ∧ bu = m.sign := by
    intro v _ _ bu hbu
    exfalso
    have hmT := assignNegClause_some_mem hbu
    rcases List.mem_cons.mp hmT with hsEq | hmemR
    · have hv := congrArg (fun x : Lit (n + K) => x.var.val) hsEq
      dsimp only [sLit] at hv; rw [hsLit_eq] at hv; dsimp only at hv; omega
    · obtain ⟨m, _, hmEq⟩ := List.mem_map.mp hmemR
      have hv := congrArg (fun x : Lit (n + K) => x.var.val) hmEq
      dsimp only [renLitFin, vmF, nextVM] at hv
      cases hωm : ω m.var with
      | none => rw [hωm] at hv; dsimp only at hv; have := hvm0 m.var; omega
      | some _ => rw [hωm] at hv; dsimp only at hv; omega
  have hX0 : ∀ (v : Fin n) b, ω v = some b → ∀ bx,
      assignNegClause target (vmF vm hvm v) = some bx →
      ∃ m ∈ Xcan, m.var = v ∧ bx = !m.sign := by
    intro v b hωv bx hbx
    exfalso
    have hmT := assignNegClause_some_mem hbx
    rcases List.mem_cons.mp hmT with hsEq | hmemR
    · have hv := congrArg (fun x : Lit (n + K) => x.var.val) hsEq
      dsimp only [sLit] at hv; rw [hsLit_eq] at hv; dsimp only [vmF] at hv; have := hvm0 v; omega
    · obtain ⟨m, _, hmEq⟩ := List.mem_map.mp hmemR
      have hv := congrArg (fun x : Lit (n + K) => x.var.val) hmEq
      dsimp only [renLitFin, vmF, nextVM] at hv
      cases hωm : ω m.var with
      | none =>
          rw [hωm] at hv; dsimp only at hv
          have heq := hInj m.var v hv; subst heq; rw [hωv] at hωm; cases hωm
      | some _ => rw [hωm] at hv; dsimp only at hv; have := hvm0 v; omega
  have hloop : ∀ (rem : List (Lit n)), (∀ m ∈ rem, m ∈ Xcan) →
      ∀ (ρ : PartialAssign (n + K)),
      ρ ⟨sIdx, by omega⟩ = some false →
      (∀ m ∈ Xcan, ρ (vmF (nextVM pref.length vm ω) hvm' m.var) = some (!m.sign)) →
      (∀ (v : Fin n) b, ω v = some b → ∀ bu,
        ρ ⟨n + (pref.length + 2 * v.val), by have := v.isLt; omega⟩ = some bu →
        ∃ m ∈ Xcan, m.var = v ∧ bu = m.sign) →
      (∀ (v : Fin n) b, ω v = some b → ∀ bx,
        ρ (vmF vm hvm v) = some bx → ∃ m ∈ Xcan, m.var = v ∧ bx = !m.sign) →
      (rem.flatMap (shiftNotSStep hN pref.length sIdx vm ω)).length ≤ 2 * rem.length ∧
      ∃ ρ' : PartialAssign (n + K),
        unitPropChain F_cur ρ (rem.flatMap (shiftNotSStep hN pref.length sIdx vm ω)) = some ρ' ∧
        (∀ w b, ρ w = some b → ρ' w = some b) ∧
        (∀ m ∈ rem, ρ' (vmF vm hvm m.var) = some (!m.sign)) := by
    intro rem
    induction rem with
    | nil =>
        intro _ ρ _ _ _ _
        exact ⟨Nat.zero_le _, ρ, rfl, (fun _ _ h => h), fun _ hm => False.elim (by cases hm)⟩
    | cons l ls ih =>
        intro hSub ρ hS hXp hU hX
        obtain ⟨hlen1, ρ1, hch1, hExt1, hl1, hS1, hXp1, hU1, hX1⟩ :=
          shiftNotSStep_spec cnf rawF hn hLenK vm hvm hInj ω pref suf b0 sIdx
            hvm0 hsLo hsHi hEqF hvm' hGsub hntX (hSub l List.mem_cons_self) ρ hS hXp hU hX
        obtain ⟨hlen2, ρ', hch2, hExt2, hRem2⟩ :=
          ih (fun m hm => hSub m (List.mem_cons_of_mem _ hm)) ρ1 hS1 hXp1 hU1 hX1
        refine ⟨?_, ρ', ?_, fun w b hw => hExt2 w b (hExt1 w b hw), ?_⟩
        · rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
          omega
        · rw [List.flatMap_cons, unitPropChain_append, hch1]; exact hch2
        · intro m hm
          rcases List.mem_cons.mp hm with rfl | hmR
          · exact hExt2 _ _ hl1
          · exact hRem2 m hmR
  obtain ⟨hlenAll, ρ_end, hchAll, hExtAll, hAllX⟩ :=
    hloop Xcan (fun _ hm => hm) (assignNegClause target) hS0 hXp0 hU0 hX0
  refine ⟨by dsimp only [cert, mkShiftNotSCert, RUPCert.size]; omega, ?_⟩
  dsimp only [cert, mkShiftNotSCert, RUPCert.isValid]
  rw [hchAll]
  refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hConfMem, ?_⟩
  refine (Clause.falsifiedBy_iff _ _).mpr fun y hy => ?_
  rcases hConfSub y hy with rfl | hyR
  · rw [hsLit_eq]; exact hExtAll _ _ hS0
  · obtain ⟨m, hmX, rfl⟩ := List.mem_map.mp hyR
    exact hAllX m hmX
private def mkSatLitCertC {n K : Nat} (hN : 0 < n + K) (base sIdx : Nat)
    (m : Lit n) (sPosC : Clause (n + K)) : RUPCert (n + K) :=
  let v := m.var
  let sLit := rawWireToLit hN (sIdx, true)
  let uLit := rawWireToLit hN (n + (base + 2 * v.val), true)
  let xpLit := rawWireToLit hN (n + (base + 2 * v.val + 1), true)
  if m.sign then
    .chain [([xpLit, uLit, uLit], uLit), ([uLit.neg, sLit.neg], sLit.neg)] sPosC
  else
    .chain [([xpLit.neg, sLit.neg], sLit.neg)] sPosC
private theorem mkSatLitCertC_spec {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat)
    (ω : PartialAssign n) (pref suf : List RawGate)
    (b0 sIdx : Nat) (hvm0 : ∀ v, vm v < n + b0) (hsLo : n + b0 ≤ sIdx)
    (hsHi : sIdx < n + pref.length)
    (hEqF : rawF = pref ++ (allocRepGates pref.length sIdx vm ω ++ suf))
    (hvm' : ∀ v, nextVM pref.length vm ω v < n + K)
    (hInj' : ∀ u v, nextVM pref.length vm ω u = nextVM pref.length vm ω v → u = v)
    {F_cur : CNF (n + K)}
    (hGsub : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef (Nat.add_pos_left hn K))),
      c ∈ F_cur)
    {Ccan : Clause n} (hntC : isTautClause Ccan = false)
    {m : Lit n} (hmC : m ∈ Ccan) (hωm : ω m.var = some m.sign)
    (hsPosMem : rawWireToLit (Nat.add_pos_left hn K) (sIdx, true) ::
      renClauseFin (vmF (nextVM pref.length vm ω) hvm') Ccan ∈ F_cur) :
    let hN := Nat.add_pos_left hn K
    let target := renClauseFin (vmF (nextVM pref.length vm ω) hvm') Ccan
    let sPosC := rawWireToLit hN (sIdx, true) :: target
    let cert := mkSatLitCertC hN pref.length sIdx m sPosC
    cert.size ≤ 3 ∧ cert.isValid F_cur target = true := by
  intro hN target sPosC cert
  have hleK : pref.length + 2 * n ≤ K := by
    have hl := congrArg List.length hEqF
    rw [hLenK, List.length_append, List.length_append, allocRepGates_length] at hl
    omega
  let v := m.var
  let sLit := rawWireToLit hN (sIdx, true)
  let uLit := rawWireToLit hN (n + (pref.length + 2 * v.val), true)
  let xpLit := rawWireToLit hN (n + (pref.length + 2 * v.val + 1), true)
  have hsVar : rawWireToLit hN (sIdx, true) = ⟨⟨sIdx, by omega⟩, true⟩ :=
    rawWireToLit_eq_of_lt hN _ (by omega)
  have huVar : rawWireToLit hN (n + (pref.length + 2 * v.val), true) =
      ⟨⟨n + (pref.length + 2 * v.val), by have := v.isLt; omega⟩, true⟩ :=
    rawWireToLit_eq_of_lt hN _ (by have := v.isLt; omega)
  have hxpVar : rawWireToLit hN (n + (pref.length + 2 * v.val + 1), true) =
      ⟨vmF (nextVM pref.length vm ω) hvm' v, true⟩ := by
    have hlt : n + (pref.length + 2 * v.val + 1) < n + K := by have := v.isLt; omega
    rw [rawWireToLit_eq_of_lt hN (n + (pref.length + 2 * v.val + 1), true) hlt]
    congr 1; apply Fin.ext; dsimp only [vmF, nextVM]; rw [hωm]
  have hntT : isTautClause target = false := by
    rw [isTautClause_renClauseFin (vmF_inj hvm' hInj')]; exact hntC
  have hfalT := assignNegClause_falsifies_of_not_taut hntT
  have hxpRho : assignNegClause target xpLit.var = some (!m.sign) := by
    dsimp only [xpLit]; rw [hxpVar]; exact hfalT _ (List.mem_map.mpr ⟨m, hmC, rfl⟩)
  have hsNone : assignNegClause target sLit.var = none := by
    refine assignNegClause_none_of_not_mem fun y hy e => ?_
    obtain ⟨m0, _, rfl⟩ := List.mem_map.mp hy
    have hv := congrArg Fin.val e
    dsimp only [sLit] at hv; rw [hsVar] at hv; dsimp only [renLitFin, vmF] at hv
    exact nextVM_ne_sIdx hvm0 hsLo hsHi m0.var hv
  have huNone : assignNegClause target uLit.var = none := by
    refine assignNegClause_none_of_not_mem fun y hy e => ?_
    obtain ⟨m0, _, rfl⟩ := List.mem_map.mp hy
    have hv := congrArg Fin.val e
    dsimp only [uLit] at hv; rw [huVar] at hv; dsimp only [renLitFin, vmF, nextVM] at hv
    cases hω0 : ω m0.var with
    | none => rw [hω0] at hv; dsimp only at hv; have := hvm0 m0.var; omega
    | some _ => rw [hω0] at hv; dsimp only at hv; omega
  dsimp only [cert, mkSatLitCertC]
  cases hms : m.sign with
  | true =>
      rw [ite_pos_eq rfl]
      have hωt : ω v = some true := hωm.trans (congrArg some hms)
      obtain ⟨hc_us, _, _, _, hc_xpuu⟩ :=
        repGate_true_clauses cnf rawF hn hLenK vm ω pref suf sIdx v hωt hEqF
      have hnfU : uLit.falsifiedBy (assignNegClause target) = false := by
        dsimp only [Lit.falsifiedBy]; rw [huNone]; rfl
      have hOth1 : ∀ y ∈ ([xpLit, uLit, uLit] : Clause (n + K)),
          y = uLit ∨ y.falsifiedBy (assignNegClause target) = true := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy1
        · right; dsimp only [Lit.falsifiedBy]; rw [hxpRho]; dsimp only [xpLit]; rw [hxpVar, hms]; rfl
        · rcases List.mem_cons.mp hy1 with rfl | hy2
          · exact Or.inl rfl
          · exact Or.inl (List.mem_singleton.mp hy2)
      obtain ⟨ρ1, hu1, hExt1, hFr1, hStep1⟩ :=
        unitPropChain_step_nf (rest := [([uLit.neg, sLit.neg], sLit.neg)])
          (hGsub _ hc_xpuu) (List.mem_cons_of_mem _ List.mem_cons_self) hOth1 hnfU
      have hsNone1 : ρ1 sLit.neg.var = none := by
        have hne : sLit.neg.var ≠ uLit.var := by
          intro e; have hv := congrArg Fin.val e
          dsimp only [sLit, uLit] at hv; rw [hsVar, huVar] at hv
          dsimp only [Lit.neg] at hv; omega
        rw [hFr1 _ hne]; exact hsNone
      have hnfS : sLit.neg.falsifiedBy ρ1 = false := by
        dsimp only [Lit.falsifiedBy]; rw [hsNone1]; rfl
      have hOth2 : ∀ y ∈ ([uLit.neg, sLit.neg] : Clause (n + K)),
          y = sLit.neg ∨ y.falsifiedBy ρ1 = true := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy1
        · right; dsimp only [Lit.falsifiedBy, Lit.neg, uLit]; rw [hu1, huVar]; rfl
        · exact Or.inl (List.mem_singleton.mp hy1)
      obtain ⟨ρ2, hs2, hExt2, _, hStep2⟩ :=
        unitPropChain_step_nf (rest := []) (hGsub _ hc_us)
          (List.mem_cons_of_mem _ List.mem_cons_self) hOth2 hnfS
      refine ⟨Nat.le_refl 3, ?_⟩
      dsimp only [RUPCert.isValid]
      dsimp only [v, sLit, uLit, xpLit] at hStep1 hStep2
      rw [hStep1, hStep2]; dsimp only [unitPropChain]
      refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hsPosMem, ?_⟩
      refine (Clause.falsifiedBy_iff _ _).mpr fun y hy => ?_
      rcases List.mem_cons.mp hy with rfl | hyR
      · rw [hsVar] at hs2 ⊢; exact hs2
      · exact hExt2 _ _ (hExt1 _ _ (hfalT y hyR))
  | false =>
      rw [ite_neg_eq Bool.false_ne_true]
      have hωf : ω v = some false := hωm.trans (congrArg some hms)
      obtain ⟨hc_xps, _, _⟩ :=
        repGate_false_clauses cnf rawF hn hLenK vm ω pref suf sIdx v hωf hEqF
      have hnfS : sLit.neg.falsifiedBy (assignNegClause target) = false := by
        dsimp only [Lit.falsifiedBy, Lit.neg]; rw [hsNone]; rfl
      have hOth1 : ∀ y ∈ ([xpLit.neg, sLit.neg] : Clause (n + K)),
          y = sLit.neg ∨ y.falsifiedBy (assignNegClause target) = true := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy1
        · right; dsimp only [Lit.falsifiedBy, Lit.neg]; rw [hxpRho]; dsimp only [xpLit]; rw [hxpVar, hms]; rfl
        · exact Or.inl (List.mem_singleton.mp hy1)
      obtain ⟨ρ1, hs1, hExt1, _, hStep1⟩ :=
        unitPropChain_step_nf (rest := []) (hGsub _ hc_xps)
          (List.mem_cons_of_mem _ List.mem_cons_self) hOth1 hnfS
      refine ⟨by dsimp only [RUPCert.size, List.length_cons, List.length_nil]; omega, ?_⟩
      dsimp only [RUPCert.isValid]
      dsimp only [v, sLit, xpLit] at hStep1
      rw [hStep1]; dsimp only [unitPropChain]
      refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hsPosMem, ?_⟩
      refine (Clause.falsifiedBy_iff _ _).mpr fun y hy => ?_
      rcases List.mem_cons.mp hy with rfl | hyR
      · rw [hsVar] at hs1 ⊢; exact hs1
      · exact hExt1 _ _ (hfalT y hyR)

private def mkSatLitCertD {n K : Nat} (hN : 0 < n + K) (base sIdx : Nat)
    (m : Lit n) : RUPCert (n + K) :=
  let v := m.var
  let sLit := rawWireToLit hN (sIdx, true)
  let uLit := rawWireToLit hN (n + (base + 2 * v.val), true)
  let xpLit := rawWireToLit hN (n + (base + 2 * v.val + 1), true)
  if m.sign then
    .chain [([xpLit, uLit, uLit], uLit)] [uLit.neg, sLit.neg]
  else
    .chain [] [xpLit.neg, sLit.neg]

private theorem mkSatLitCertD_spec {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat)
    (ω : PartialAssign n) (pref suf : List RawGate)
    (b0 sIdx : Nat) (hvm0 : ∀ v, vm v < n + b0) (hsLo : n + b0 ≤ sIdx)
    (hsHi : sIdx < n + pref.length)
    (hEqF : rawF = pref ++ (allocRepGates pref.length sIdx vm ω ++ suf))
    (hvm' : ∀ v, nextVM pref.length vm ω v < n + K)
    (hInj' : ∀ u v, nextVM pref.length vm ω u = nextVM pref.length vm ω v → u = v)
    {F_cur : CNF (n + K)}
    (hGsub : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef (Nat.add_pos_left hn K))),
      c ∈ F_cur)
    {Dcan : Clause n} (hntD : isTautClause Dcan = false)
    {m : Lit n} (hmD : m ∈ Dcan) (hωm : ω m.var = some m.sign) :
    let hN := Nat.add_pos_left hn K
    let sLit := rawWireToLit hN (sIdx, true)
    let target := sLit.neg :: renClauseFin (vmF (nextVM pref.length vm ω) hvm') Dcan
    let cert := mkSatLitCertD hN pref.length sIdx m
    cert.size ≤ 2 ∧ cert.isValid F_cur target = true := by
  intro hN sLit target cert
  have hleK : pref.length + 2 * n ≤ K := by
    have hl := congrArg List.length hEqF
    rw [hLenK, List.length_append, List.length_append, allocRepGates_length] at hl
    omega
  let v := m.var
  let uLit := rawWireToLit hN (n + (pref.length + 2 * v.val), true)
  let xpLit := rawWireToLit hN (n + (pref.length + 2 * v.val + 1), true)
  have hsVar : rawWireToLit hN (sIdx, true) = ⟨⟨sIdx, by omega⟩, true⟩ :=
    rawWireToLit_eq_of_lt hN _ (by omega)
  have huVar : rawWireToLit hN (n + (pref.length + 2 * v.val), true) =
      ⟨⟨n + (pref.length + 2 * v.val), by have := v.isLt; omega⟩, true⟩ :=
    rawWireToLit_eq_of_lt hN _ (by have := v.isLt; omega)
  have hxpVar : rawWireToLit hN (n + (pref.length + 2 * v.val + 1), true) =
      ⟨vmF (nextVM pref.length vm ω) hvm' v, true⟩ := by
    have hlt : n + (pref.length + 2 * v.val + 1) < n + K := by have := v.isLt; omega
    rw [rawWireToLit_eq_of_lt hN (n + (pref.length + 2 * v.val + 1), true) hlt]
    congr 1; apply Fin.ext; dsimp only [vmF, nextVM]; rw [hωm]
  have hntRen : isTautClause (renClauseFin (vmF (nextVM pref.length vm ω) hvm') Dcan) = false := by
    rw [isTautClause_renClauseFin (vmF_inj hvm' hInj')]; exact hntD
  have hntT : isTautClause target = false := by
    refine not_taut_cons_lit hntRen fun y hy e => ?_
    obtain ⟨m0, _, rfl⟩ := List.mem_map.mp hy
    have hv := congrArg Fin.val e
    dsimp only [sLit] at hv; rw [hsVar] at hv; dsimp only [renLitFin, vmF, Lit.neg] at hv
    exact nextVM_ne_sIdx hvm0 hsLo hsHi m0.var hv
  have hfalT := assignNegClause_falsifies_of_not_taut hntT
  have hsRho : assignNegClause target sLit.var = some true := by
    have := hfalT sLit.neg List.mem_cons_self
    dsimp only [sLit] at this ⊢; rw [hsVar] at this ⊢; exact this
  have hxpRho : assignNegClause target xpLit.var = some (!m.sign) := by
    dsimp only [xpLit]; rw [hxpVar]
    exact hfalT _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, hmD, rfl⟩))
  have huNone : assignNegClause target uLit.var = none := by
    refine assignNegClause_none_of_not_mem fun y hy e => ?_
    rcases List.mem_cons.mp hy with rfl | hyR
    · have hv := congrArg Fin.val e
      dsimp only [sLit, uLit] at hv; rw [hsVar, huVar] at hv
      dsimp only [Lit.neg] at hv; omega
    · obtain ⟨m0, _, rfl⟩ := List.mem_map.mp hyR
      have hv := congrArg Fin.val e
      dsimp only [uLit] at hv; rw [huVar] at hv; dsimp only [renLitFin, vmF, nextVM] at hv
      cases hω0 : ω m0.var with
      | none => rw [hω0] at hv; dsimp only at hv; have := hvm0 m0.var; omega
      | some _ => rw [hω0] at hv; dsimp only at hv; omega
  dsimp only [cert, mkSatLitCertD]
  cases hms : m.sign with
  | true =>
      rw [ite_pos_eq rfl]
      have hωt : ω v = some true := hωm.trans (congrArg some hms)
      obtain ⟨hc_us, _, _, _, hc_xpuu⟩ :=
        repGate_true_clauses cnf rawF hn hLenK vm ω pref suf sIdx v hωt hEqF
      have hnfU : uLit.falsifiedBy (assignNegClause target) = false := by
        dsimp only [Lit.falsifiedBy]; rw [huNone]; rfl
      have hOth : ∀ y ∈ ([xpLit, uLit, uLit] : Clause (n + K)),
          y = uLit ∨ y.falsifiedBy (assignNegClause target) = true := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy1
        · right; dsimp only [Lit.falsifiedBy]; rw [hxpRho]; dsimp only [xpLit]; rw [hxpVar, hms]; rfl
        · rcases List.mem_cons.mp hy1 with rfl | hy2
          · exact Or.inl rfl
          · exact Or.inl (List.mem_singleton.mp hy2)
      obtain ⟨ρ1, hu1, hExt1, _, hStep1⟩ :=
        unitPropChain_step_nf (rest := []) (hGsub _ hc_xpuu)
          (List.mem_cons_of_mem _ List.mem_cons_self) hOth hnfU
      refine ⟨Nat.le_refl 2, ?_⟩
      dsimp only [RUPCert.isValid]
      dsimp only [v, uLit, xpLit] at hStep1
      rw [hStep1]; dsimp only [unitPropChain]
      refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr (hGsub _ hc_us), ?_⟩
      refine (Clause.falsifiedBy_iff _ _).mpr fun y hy => ?_
      rcases List.mem_cons.mp hy with rfl | hy1
      · dsimp only [v] at huVar; rw [huVar] at hu1 ⊢; exact hu1
      · obtain rfl := List.mem_singleton.mp hy1
        have hs1 := hExt1 _ _ hsRho
        dsimp only [sLit] at hs1; rw [hsVar] at hs1 ⊢; exact hs1
  | false =>
      rw [ite_neg_eq Bool.false_ne_true]
      have hωf : ω v = some false := hωm.trans (congrArg some hms)
      obtain ⟨hc_xps, _, _⟩ :=
        repGate_false_clauses cnf rawF hn hLenK vm ω pref suf sIdx v hωf hEqF
      refine ⟨by dsimp only [RUPCert.size, List.length_nil]; omega, ?_⟩
      dsimp only [RUPCert.isValid, unitPropChain]
      refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr (hGsub _ hc_xps), ?_⟩
      refine (Clause.falsifiedBy_iff _ _).mpr fun y hy => ?_
      rcases List.mem_cons.mp hy with rfl | hy1
      · dsimp only [xpLit] at hxpRho
        dsimp only [v] at hxpVar
        rw [hxpVar, hms] at hxpRho; rw [hxpVar]; exact hxpRho
      · obtain rfl := List.mem_singleton.mp hy1
        dsimp only [sLit] at hsRho; rw [hsVar] at hsRho ⊢; exact hsRho

private def selDownZSteps {n K : Nat} (hN : 0 < n + K) (nBase : Nat) :
    Nat → List (Clause (n + K) × Lit (n + K))
  | 0 => []
  | j + 1 =>
      let zHi := rawWireToLit hN (nBase + (j + 1), false)
      let zLo := rawWireToLit hN (nBase + j, true)
      ([zHi, zLo], zLo) :: selDownZSteps hN nBase j

private theorem selDownZSteps_spec {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat)
    (raw0 : List RawGate) (l0 : Lit n) (ls : List (Lit n)) (rep tailSfx : List RawGate)
    (hEqF : rawF = raw0 ++ (((((vm l0.var, !l0.sign), (vm l0.var, !l0.sign)) ::
      allocSelTailGates vm (n + raw0.length) ls) ++ rep)) ++ tailSfx)
    {F_cur : CNF (n + K)}
    (hGsub : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef (Nat.add_pos_left hn K))),
      c ∈ F_cur) :
    let hN := Nat.add_pos_left hn K
    let nBase := n + raw0.length
    ∀ (m : Nat), m ≤ ls.length →
      ∀ (ρ : PartialAssign (n + K)),
        ρ (rawWireToLit hN (nBase + m, true)).var = some true →
        (∀ k < m, ρ (rawWireToLit hN (nBase + k, true)).var = none) →
        (selDownZSteps hN nBase m).length = m ∧
        ∃ ρ' : PartialAssign (n + K),
          unitPropChain F_cur ρ (selDownZSteps hN nBase m) = some ρ' ∧
          (∀ k ≤ m, ρ' (rawWireToLit hN (nBase + k, true)).var = some true) ∧
          (∀ w : Fin (n + K), (w.val < nBase ∨ nBase + m ≤ w.val) → ρ' w = ρ w) := by
  intro hN nBase m
  have hb : raw0.length + 1 + ls.length ≤ K := by
    have hl := congrArg List.length hEqF
    rw [hLenK, List.length_append, List.length_append, List.length_append,
        List.length_cons, allocSelTailGates_length] at hl
    omega
  induction m with
  | zero =>
      intro _ ρ hTop _
      refine ⟨rfl, ρ, rfl,
        (fun k hk => by cases k with | zero => exact hTop | succ _ => omega),
        fun _ _ => rfl⟩
  | succ j ih =>
      intro hm ρ hTop hLow
      have hjLt : j < ls.length := by omega
      have hIdxLt : raw0.length + 1 + j < K := by omega
      have hgetTail := allocSelTailGates_getElem vm nBase ls j hjLt
      have hgetF : rawF[raw0.length + 1 + j]? =
          some ((nBase + j, true), (vm (ls.get ⟨j, hjLt⟩).var, !(ls.get ⟨j, hjLt⟩).sign)) := by
        rw [hEqF, List.append_assoc, List.getElem?_append_right (by omega),
            show raw0.length + 1 + j - raw0.length = j + 1 by omega,
            List.cons_append, List.cons_append, List.getElem?_cons_succ, List.append_assoc,
            List.getElem?_append_left (by rw [allocSelTailGates_length]; exact hjLt)]
        exact hgetTail
      obtain ⟨hc1, _, _⟩ := gate_tseitin_mem cnf rawF hn hLenK hIdxLt hgetF
      let zHi := rawWireToLit hN (nBase + (j + 1), false)
      let zLo := rawWireToLit hN (nBase + j, true)
      have hIdxEq : nBase + (j + 1) = n + (raw0.length + 1 + j) := by dsimp only [nBase]; omega
      have hzHi_eq : zHi = ⟨⟨n + (raw0.length + 1 + j), Nat.add_lt_add_left hIdxLt n⟩, false⟩ := by
        dsimp only [zHi]; rw [hIdxEq]
        exact rawWireToLit_eq_of_lt hN (n + (raw0.length + 1 + j), false)
          (Nat.add_lt_add_left hIdxLt n)
      have hcMem : [zHi, zLo] ∈ F_cur := by
        rw [hzHi_eq]; exact hGsub _ hc1
      have hzHiT : rawWireToLit hN (nBase + (j + 1), true) =
          ⟨⟨n + (raw0.length + 1 + j), Nat.add_lt_add_left hIdxLt n⟩, true⟩ := by
        rw [hIdxEq]
        exact rawWireToLit_eq_of_lt hN (n + (raw0.length + 1 + j), true)
          (Nat.add_lt_add_left hIdxLt n)
      have hzLo_eq : rawWireToLit hN (nBase + j, true) =
          ⟨⟨nBase + j, by dsimp only [nBase]; omega⟩, true⟩ :=
        rawWireToLit_eq_of_lt hN (nBase + j, true) (by dsimp only [nBase]; omega)
      have hzLoNone : ρ zLo.var = none := hLow j (Nat.lt_succ_self j)
      have hnfLo : zLo.falsifiedBy ρ = false := by
        dsimp only [Lit.falsifiedBy]; rw [hzLoNone]; rfl
      have hOth : ∀ y ∈ ([zHi, zLo] : Clause (n + K)),
          y = zLo ∨ y.falsifiedBy ρ = true := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy1
        · right
          dsimp only [Lit.falsifiedBy]
          have hvEq : zHi.var = (rawWireToLit hN (nBase + (j + 1), true)).var := by
            rw [hzHi_eq, hzHiT]
          rw [hvEq, hTop, hzHi_eq]; rfl
        · exact Or.inl (List.mem_singleton.mp hy1)
      obtain ⟨ρ1, hz1, _, hFr1, hStep⟩ :=
        unitPropChain_step_nf (rest := selDownZSteps hN nBase j)
          hcMem (List.mem_cons_of_mem _ List.mem_cons_self) hOth hnfLo
      have hz1' : ρ1 (rawWireToLit hN (nBase + j, true)).var = some true := by
        dsimp only [zLo] at hz1
        have hsign : (rawWireToLit hN (nBase + j, true)).sign = true := by rw [hzLo_eq]
        rw [hsign] at hz1; exact hz1
      have hLow1 : ∀ k < j, ρ1 (rawWireToLit hN (nBase + k, true)).var = none := by
        intro k hk
        have hwk : rawWireToLit hN (nBase + k, true) =
            ⟨⟨nBase + k, by dsimp only [nBase]; omega⟩, true⟩ :=
          rawWireToLit_eq_of_lt hN (nBase + k, true) (by dsimp only [nBase]; omega)
        have hne : (rawWireToLit hN (nBase + k, true)).var ≠ zLo.var := by
          intro e; have hv := congrArg Fin.val e
          dsimp only [zLo] at hv; rw [hwk, hzLo_eq] at hv; dsimp only at hv; omega
        rw [hFr1 _ hne]; exact hLow k (Nat.lt_trans hk (Nat.lt_succ_self j))
      obtain ⟨hlenJ, ρ', hchJ, hAllJ, hOutJ⟩ := ih (by omega) ρ1 hz1' hLow1
      refine ⟨by dsimp only [selDownZSteps, List.length_cons]; rw [hlenJ], ρ', ?_, ?_, ?_⟩
      · dsimp only [selDownZSteps]; rw [hStep]; exact hchJ
      · intro k hk
        by_cases hkj : k ≤ j
        · exact hAllJ k hkj
        · have hkeq : k = j + 1 := by omega
          subst hkeq
          have hout := hOutJ (rawWireToLit hN (nBase + (j + 1), true)).var
            (Or.inr (by rw [hzHiT]; dsimp only [nBase]; omega))
          have hne : (rawWireToLit hN (nBase + (j + 1), true)).var ≠ zLo.var := by
            intro e; have hv := congrArg Fin.val e
            dsimp only [zLo] at hv; rw [hzHiT, hzLo_eq] at hv; dsimp only [nBase] at hv; omega
          rw [hout, hFr1 _ hne]; exact hTop
      · intro w hw
        have hout := hOutJ w (by
          rcases hw with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by omega))
        have hne : w ≠ zLo.var := by
          intro e; have hv := congrArg Fin.val e
          dsimp only [zLo] at hv; rw [hzLo_eq] at hv; dsimp only at hv
          rcases hw with h1 | h2 <;> omega
        rw [hout, hFr1 _ hne]

private def selLitBinStep {n K : Nat} (hN : 0 < n + K) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < n + K) (nBase idx : Nat) (l : Lit n) :
    Clause (n + K) × Lit (n + K) :=
  let zNeg := rawWireToLit hN (nBase + idx, false)
  let u := (renLitFin (vmF vm hvm) l).neg
  ([zNeg, u], u)

private def selLitBinSteps {n K : Nat} (hN : 0 < n + K) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < n + K) (nBase : Nat) (l0 : Lit n) (ls : List (Lit n)) :
    List (Clause (n + K) × Lit (n + K)) :=
  selLitBinStep hN vm hvm nBase 0 l0 ::
    (List.finRange ls.length).map (fun j => selLitBinStep hN vm hvm nBase (j.val + 1) (ls.get j))

private theorem selLitBinSteps_props {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (hvm : ∀ v, vm v < n + K)
    (raw0 : List RawGate) (l0 : Lit n) (ls : List (Lit n)) (rep tailSfx : List RawGate)
    (hEqF : rawF = raw0 ++ (((((vm l0.var, !l0.sign), (vm l0.var, !l0.sign)) ::
      allocSelTailGates vm (n + raw0.length) ls) ++ rep)) ++ tailSfx) :
    let hN := Nat.add_pos_left hn K
    let G_ext := erExtendedCNF cnf (rawF.map (rawGateToERDef hN))
    let bSteps := selLitBinSteps hN vm hvm (n + raw0.length) l0 ls
    bSteps.length = (l0 :: ls).length ∧
    (∀ p ∈ bSteps, p.1 ∈ G_ext ∧
      ∃ idx ≤ ls.length, ∃ l ∈ l0 :: ls,
        p.2 = (renLitFin (vmF vm hvm) l).neg ∧
        p.1 = [rawWireToLit hN (n + raw0.length + idx, false), p.2]) ∧
    (∀ l ∈ l0 :: ls, ∃ p ∈ bSteps, p.2 = (renLitFin (vmF vm hvm) l).neg) := by
  intro hN G_ext bSteps
  have hb : raw0.length + 1 + ls.length ≤ K := by
    have hl := congrArg List.length hEqF
    rw [hLenK, List.length_append, List.length_append, List.length_append,
        List.length_cons, allocSelTailGates_length] at hl
    omega
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [bSteps, selLitBinSteps, List.length_cons]
    rw [List.length_map, @List.length_finRange ls.length]
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hpTail
    · obtain ⟨hc0, _⟩ := selGate0_clauses cnf rawF hn hLenK vm hvm raw0 l0 ls rep tailSfx hEqF
      have hz0 : rawWireToLit hN (n + raw0.length + 0, false) =
          ⟨⟨n + raw0.length, by omega⟩, false⟩ :=
        rawWireToLit_eq_of_lt hN (n + raw0.length + 0, false) (by omega)
      refine ⟨by dsimp only [selLitBinStep]; rw [hz0]; exact hc0,
        0, Nat.zero_le _, l0, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hpTail
      have hIdxLt : raw0.length + 1 + j.val < K := by have := j.isLt; omega
      have hgetTail := allocSelTailGates_getElem vm (n + raw0.length) ls j.val j.isLt
      have hgetF : rawF[raw0.length + 1 + j.val]? =
          some ((n + raw0.length + j.val, true), (vm (ls.get j).var, !(ls.get j).sign)) := by
        rw [hEqF, List.append_assoc, List.getElem?_append_right (by omega),
            show raw0.length + 1 + j.val - raw0.length = j.val + 1 by omega,
            List.cons_append, List.cons_append, List.getElem?_cons_succ, List.append_assoc,
            List.getElem?_append_left (by rw [allocSelTailGates_length]; exact j.isLt)]
        exact hgetTail
      obtain ⟨_, hc2, _⟩ := gate_tseitin_mem cnf rawF hn hLenK hIdxLt hgetF
      have hw2 : rawWireToLit hN (vm (ls.get j).var, !(ls.get j).sign) =
          (renLitFin (vmF vm hvm) (ls.get j)).neg :=
        rawWireToLit_vm_neg hN vm hvm (ls.get j)
      have hzJ : rawWireToLit hN (n + raw0.length + (j.val + 1), false) =
          ⟨⟨n + (raw0.length + 1 + j.val), Nat.add_lt_add_left hIdxLt n⟩, false⟩ := by
        rw [show n + raw0.length + (j.val + 1) = n + (raw0.length + 1 + j.val) by omega]
        exact rawWireToLit_eq_of_lt hN (n + (raw0.length + 1 + j.val), false)
          (Nat.add_lt_add_left hIdxLt n)
      refine ⟨?_, j.val + 1, j.isLt, ls.get j, List.mem_cons_of_mem _ (List.get_mem ls j), rfl, rfl⟩
      dsimp only [selLitBinStep]
      rw [hzJ, ← hw2]
      exact hc2
  · intro l hl
    rcases List.mem_cons.mp hl with rfl | hlTail
    · exact ⟨selLitBinStep hN vm hvm (n + raw0.length) 0 l, List.mem_cons_self, rfl⟩
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hlTail
      exact ⟨selLitBinStep hN vm hvm (n + raw0.length) (j.val + 1) (ls.get j),
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩), rfl⟩

private def emitUnsatD_PR {n K : Nat} (hN : 0 < n + K) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < n + K) (vm' : Fin n → Nat) (hvm' : ∀ v, vm' v < n + K)
    (b0 : Nat) (C : Clause n) (l0 : Lit n) (ls : List (Lit n))
    (D' Dcan : Clause n) (cert : RUPCert n) :
    List (Clause (n + K) × RUPCert (n + K)) :=
  let sLit := rawWireToLit hN (n + b0 + ls.length, true)
  let sNegD := sLit.neg :: renClauseFin (vmF vm' hvm') Dcan
  let zSteps := selDownZSteps hN (n + b0) ls.length
  let bSteps := selLitBinSteps hN vm hvm (n + b0) l0 ls
  match bSteps.find? (fun p => p.2.falsifiedBy (assignNegClause sNegD)) with
  | some p =>
      [(sNegD, .chain zSteps p.1)]
  | none =>
      let renCD := renClauseFin (vmF vm hvm) (canonClause (C ++ D'))
      [(renCD, cleanAndRenRUPCert (vmF vm hvm) cert),
       (sNegD, .chain (zSteps ++ bSteps) renCD)]

private theorem emitUnsatD_PR_spec {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (hvm : ∀ v, vm v < n + K)
    (hInj : ∀ u v, vm u = vm v → u = v)
    (ω : PartialAssign n) (raw0 tailSfx : List RawGate) (hvm0 : ∀ v, vm v < n + raw0.length)
    (C : Clause n) (hntC : isTautClause C = false)
    (l0 : Lit n) (ls : List (Lit n)) (hcanC : canonClause C = l0 :: ls)
    (hEqF : rawF = raw0 ++ (((((vm l0.var, !l0.sign), (vm l0.var, !l0.sign)) ::
      allocSelTailGates vm (n + raw0.length) ls) ++
      allocRepGates (raw0.length + (ls.length + 1)) (n + raw0.length + ls.length) vm ω)) ++ tailSfx)
    (hvm' : ∀ v, nextVM (raw0.length + (ls.length + 1)) vm ω v < n + K)
    (hInj' : ∀ u v, nextVM (raw0.length + (ls.length + 1)) vm ω u =
      nextVM (raw0.length + (ls.length + 1)) vm ω v → u = v)
    {F : CNF n} {F_cur : CNF (n + K)}
    (hGsub : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef (Nat.add_pos_left hn K))),
      c ∈ F_cur)
    (hAvail : ∀ E ∈ F, isTautClause E = true ∨ renClauseFin (vmF vm hvm) (canonClause E) ∈ F_cur)
    {D : Clause n} (hntD : isTautClause D = false)
    (hNoSatD : ∀ m ∈ D, ω m.var ≠ some m.sign)
    {cert : RUPCert n}
    (hCert : cert.isValid F (C ++ D.filter (fun m => !(m.falsifiedBy ω))) = true) :
    let hN := Nat.add_pos_left hn K
    let vm' := nextVM (raw0.length + (ls.length + 1)) vm ω
    let D' := D.filter (fun m => !(m.falsifiedBy ω))
    let Dcan := canonClause D
    let sLit := rawWireToLit hN (n + raw0.length + ls.length, true)
    let sNegD := sLit.neg :: renClauseFin (vmF vm' hvm') Dcan
    let steps := emitUnsatD_PR hN vm hvm vm' hvm' raw0.length C l0 ls D' Dcan cert
    rupStepsValid F_cur steps = true ∧
    sNegD ∈ F_cur ++ steps.map Prod.fst ∧
    steps.foldl (fun acc q => acc + q.2.size) 0 ≤ cert.size + 4 * n + 2 := by
  intro hN vm' D' Dcan sLit sNegD steps
  let base := raw0.length + (ls.length + 1)
  let sIdx := n + raw0.length + ls.length
  have hleK : base + 2 * n ≤ K := by
    have hl := congrArg List.length hEqF
    rw [hLenK, List.length_append, List.length_append, List.length_append,
        List.length_cons, allocSelTailGates_length, allocRepGates_length] at hl
    dsimp only [base]; omega
  have hcanLen : (l0 :: ls).length ≤ 2 * n := by rw [← hcanC]; exact canonClause_length_le C
  have hntCcan : isTautClause (l0 :: ls) = false := by
    rw [← hcanC, isTautClause_canonClause]; exact hntC
  have hntDcan : isTautClause Dcan = false := by
    dsimp only [Dcan]; rw [isTautClause_canonClause]; exact hntD
  have hsVar : rawWireToLit hN (sIdx, true) =
      ⟨⟨sIdx, by dsimp only [sIdx, base] at hleK ⊢; omega⟩, true⟩ :=
    rawWireToLit_eq_of_lt hN (sIdx, true) (by dsimp only [sIdx, base] at hleK ⊢; omega)
  have hntRenD : isTautClause (renClauseFin (vmF vm' hvm') Dcan) = false := by
    rw [isTautClause_renClauseFin (vmF_inj hvm' hInj')]; exact hntDcan
  have hntSNeg : isTautClause sNegD = false := by
    refine not_taut_cons_lit hntRenD fun y hy e => ?_
    obtain ⟨m0, _, rfl⟩ := List.mem_map.mp hy
    have hv := congrArg Fin.val e
    dsimp only [sLit] at hv; rw [hsVar] at hv; dsimp only [renLitFin, vmF, Lit.neg] at hv
    exact nextVM_ne_sIdx hvm0 (by dsimp only [sIdx]; omega) (by dsimp only [sIdx, base]; omega)
      m0.var hv
  have hfal0 := assignNegClause_falsifies_of_not_taut hntSNeg
  have hsTop0 :
      (assignNegClause sNegD) (rawWireToLit hN ((n + raw0.length) + ls.length, true)).var =
      some true := by
    have h1 := hfal0 sLit.neg List.mem_cons_self
    dsimp only [sLit] at h1; rw [hsVar] at h1 ⊢; exact h1
  have hLow0 : ∀ k < ls.length,
      (assignNegClause sNegD) (rawWireToLit hN ((n + raw0.length) + k, true)).var = none := by
    intro k hk
    have hwk : rawWireToLit hN ((n + raw0.length) + k, true) =
        ⟨⟨(n + raw0.length) + k, by dsimp only [base] at hleK; omega⟩, true⟩ :=
      rawWireToLit_eq_of_lt hN ((n + raw0.length) + k, true) (by dsimp only [base] at hleK; omega)
    refine assignNegClause_none_of_not_mem fun y hy e => ?_
    rcases List.mem_cons.mp hy with rfl | hyR
    · have hv := congrArg Fin.val e
      dsimp only [sLit] at hv; rw [hsVar, hwk] at hv; dsimp only [Lit.neg, sIdx] at hv; omega
    · obtain ⟨m0, _, rfl⟩ := List.mem_map.mp hyR
      have hv := congrArg Fin.val e
      rw [hwk] at hv; dsimp only [renLitFin, vmF, vm', nextVM] at hv
      cases hω0 : ω m0.var with
      | none => rw [hω0] at hv; dsimp only at hv; have := hvm0 m0.var; omega
      | some _ => rw [hω0] at hv; dsimp only [base] at hv; omega
  have hD'_none : ∀ m ∈ D', ω m.var = none := by
    intro m hm
    obtain ⟨hmD, hnf_b⟩ := List.mem_filter.mp hm
    cases hωm : ω m.var with
    | none => rfl
    | some bm =>
        cases hbs : (bm == m.sign) with
        | true => exact False.elim (hNoSatD m hmD (hωm.trans (congrArg some (beq_iff_eq.mp hbs))))
        | false =>
            have hbm : bm = !m.sign := by
              cases bm <;> cases hs : m.sign <;> rw [hs] at hbs <;> first | rfl | cases hbs
            have hf : m.falsifiedBy ω = true := by
              dsimp only [Lit.falsifiedBy]; rw [hωm, hbm]; cases m.sign <;> rfl
            rw [hf] at hnf_b; cases hnf_b
  have hD'_fal0 : ∀ m ∈ D', assignNegClause sNegD (vmF vm hvm m.var) = some (!m.sign) := by
    intro m hm
    have hωn := hD'_none m hm
    have hmDcan : m ∈ Dcan := (mem_canonClause D m).mpr (List.mem_filter.mp hm).1
    have hfin : vmF vm hvm m.var = vmF vm' hvm' m.var := by
      apply Fin.ext; dsimp only [vmF, vm', nextVM]; rw [hωn]
    rw [hfin]
    exact hfal0 _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m, hmDcan, rfl⟩))
  obtain ⟨hbLen, hbMem, hbAll⟩ :=
    selLitBinSteps_props cnf rawF hn hLenK vm hvm raw0 l0 ls
      (allocRepGates base sIdx vm ω) tailSfx hEqF
  dsimp only [steps, emitUnsatD_PR]
  let bSteps := selLitBinSteps hN vm hvm (n + raw0.length) l0 ls
  cases hfind : bSteps.find? (fun p => p.2.falsifiedBy (assignNegClause sNegD)) with
  | some p =>
      have hpMem : p ∈ bSteps := List.mem_of_find?_eq_some hfind
      have hpFal : p.2.falsifiedBy (assignNegClause sNegD) = true :=
        List.find?_some (p := fun q : Clause (n + K) × Lit (n + K) =>
          q.2.falsifiedBy (assignNegClause sNegD)) hfind
      obtain ⟨hp1G, idx, hidx, l, _, hp2Eq, hp1Eq⟩ := hbMem p hpMem
      obtain ⟨hzLen, ρz, hchZ, hAllZ, hOutZ⟩ :=
        selDownZSteps_spec cnf rawF hn hLenK vm raw0 l0 ls
          (allocRepGates base sIdx vm ω) tailSfx hEqF hGsub
          ls.length (Nat.le_refl _) (assignNegClause sNegD) hsTop0 hLow0
      have hvVal : p.2.var < n + raw0.length := by
        rw [hp2Eq]; dsimp only [renLitFin, Lit.neg, vmF]; exact hvm0 l.var
      have hp2FalZ : p.2.falsifiedBy ρz = true := by
        dsimp only [Lit.falsifiedBy] at hpFal ⊢
        rw [hOutZ p.2.var (Or.inl hvVal)]; exact hpFal
      have hzFalZ : (rawWireToLit hN (n + raw0.length + idx, false)).falsifiedBy ρz = true := by
        have hzF : rawWireToLit hN (n + raw0.length + idx, false) =
            ⟨⟨n + raw0.length + idx, by dsimp only [base] at hleK; omega⟩, false⟩ :=
          rawWireToLit_eq_of_lt hN (n + raw0.length + idx, false)
            (by dsimp only [base] at hleK; omega)
        have hzT : rawWireToLit hN ((n + raw0.length) + idx, true) =
            ⟨⟨n + raw0.length + idx, by dsimp only [base] at hleK; omega⟩, true⟩ :=
          rawWireToLit_eq_of_lt hN ((n + raw0.length) + idx, true)
            (by dsimp only [base] at hleK; omega)
        have h1 := hAllZ idx hidx
        rw [hzT] at h1; rw [hzF]; dsimp only [Lit.falsifiedBy]; rw [h1]; rfl
      have hValidP : (RUPCert.chain (selDownZSteps hN (n + raw0.length) ls.length) p.1).isValid
          F_cur sNegD = true := by
        dsimp only [RUPCert.isValid]
        rw [hchZ]
        refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr (hGsub _ hp1G), ?_⟩
        rw [hp1Eq]
        refine (Clause.falsifiedBy_iff _ _).mpr fun y hy => ?_
        rcases List.mem_cons.mp hy with rfl | hy1
        · exact beq_iff_eq.mp hzFalZ
        · obtain rfl := List.mem_singleton.mp hy1
          exact beq_iff_eq.mp hp2FalZ
      refine ⟨?_, List.mem_append_right _ List.mem_cons_self, ?_⟩
      · dsimp only [rupStepsValid]; rw [hValidP]; rfl
      · dsimp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, RUPCert.size]
        rw [hzLen]; dsimp only [List.length_cons] at hcanLen; omega
  | none =>
      have hNoFal0 : ∀ l ∈ l0 :: ls,
          (renLitFin (vmF vm hvm) l).neg.falsifiedBy (assignNegClause sNegD) = false := by
        intro l hl
        obtain ⟨p, hpB, hp2⟩ := hbAll l hl
        have hfn := List.find?_eq_none.mp hfind p hpB
        rw [hp2] at hfn
        exact Bool.eq_false_iff.mpr hfn
      have hntCD : isTautClause (C ++ D') = false := by
        cases htt : isTautClause (C ++ D') with
        | false => rfl
        | true =>
            obtain ⟨x, hx, hnx_b⟩ := List.any_eq_true.mp htt
            have hnx := memBool_iff.mp hnx_b
            rcases List.mem_append.mp hx with hxC | hxD
            · rcases List.mem_append.mp hnx with hnxC | hnxD
              · have ht' : isTautClause C = true :=
                  List.any_eq_true.mpr ⟨x, hxC, memBool_iff.mpr hnxC⟩
                rw [hntC] at ht'; cases ht'
              · have hxCan : x ∈ l0 :: ls := hcanC ▸ (mem_canonClause C x).mpr hxC
                have hfalNx := hD'_fal0 x.neg hnxD
                have hnf := hNoFal0 x hxCan
                dsimp only [Lit.falsifiedBy, renLitFin, Lit.neg] at hfalNx hnf
                have hbt : (assignNegClause sNegD (vmF vm hvm x.var) == some (!(!x.sign))) = true :=
                  beq_iff_eq.mpr hfalNx
                rw [hbt] at hnf; cases hnf
            · rcases List.mem_append.mp hnx with hnxC | hnxD
              · have hnxCan : x.neg ∈ l0 :: ls := hcanC ▸ (mem_canonClause C x.neg).mpr hnxC
                have hfalX := hD'_fal0 x hxD
                have hnf := hNoFal0 x.neg hnxCan
                dsimp only [Lit.falsifiedBy, renLitFin, Lit.neg] at hfalX hnf
                rw [Bool.not_not] at hnf
                have hbt : (assignNegClause sNegD (vmF vm hvm x.var) == some (!x.sign)) = true :=
                  beq_iff_eq.mpr hfalX
                rw [hbt] at hnf; cases hnf
              · have ht' : isTautClause D = true :=
                  List.any_eq_true.mpr ⟨x, (List.mem_filter.mp hxD).1,
                    memBool_iff.mpr (List.mem_filter.mp hnxD).1⟩
                rw [hntD] at ht'; cases ht'
      let renCD := renClauseFin (vmF vm hvm) (canonClause (C ++ D'))
      have hStep1Val : (cleanAndRenRUPCert (vmF vm hvm) cert).isValid F_cur renCD = true :=
        cleanAndRenRUPCert_valid (vmF_inj hvm hInj) hAvail hntCD hCert
      let F_cur1 := F_cur ++ [renCD]
      have hGsub1 : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef hN)), c ∈ F_cur1 :=
        fun c hc => List.mem_append_left _ (hGsub c hc)
      obtain ⟨hzLen, ρz, hchZ, hAllZ, hOutZ⟩ :=
        selDownZSteps_spec cnf rawF hn hLenK vm raw0 l0 ls
          (allocRepGates base sIdx vm ω) tailSfx hEqF hGsub1
          ls.length (Nat.le_refl _) (assignNegClause sNegD) hsTop0 hLow0
      have hInvZ : ∀ l ∈ l0 :: ls, ∀ b, ρz (vmF vm hvm l.var) = some b → b = !l.sign := by
        intro l hl b hb_eq
        rw [hOutZ _ (Or.inl (hvm0 l.var))] at hb_eq
        have hnf := hNoFal0 l hl
        dsimp only [Lit.falsifiedBy, renLitFin, Lit.neg] at hnf
        rw [Bool.not_not, hb_eq] at hnf
        cases b <;> cases hs : l.sign <;> rw [hs] at hnf <;> first | rfl | cases hnf
      have hLoopB : ∀ (ps : List (Clause (n + K) × Lit (n + K))),
          (∀ p ∈ ps, p ∈ bSteps) →
          ∀ (ρ : PartialAssign (n + K)),
          (∀ idx ≤ ls.length, ρ (rawWireToLit hN (n + raw0.length + idx, true)).var = some true) →
          (∀ l ∈ l0 :: ls, ∀ b, ρ (vmF vm hvm l.var) = some b → b = !l.sign) →
          ∃ ρ' : PartialAssign (n + K),
            unitPropChain F_cur1 ρ ps = some ρ' ∧
            (∀ w b, ρ w = some b → ρ' w = some b) ∧
            (∀ p ∈ ps, ρ' p.2.var = some p.2.sign) := by
        intro ps
        induction ps with
        | nil =>
            intro _ ρ _ _
            exact ⟨ρ, rfl, (fun _ _ h => h), fun _ hp => False.elim (by cases hp)⟩
        | cons p rest ih =>
            intro hSub ρ hZ hInv
            obtain ⟨hp1G, idx, hidx, l, hlC, hp2Eq, hp1Eq⟩ := hbMem p (hSub p List.mem_cons_self)
            have hnfP : p.2.falsifiedBy ρ = false := by
              cases hf : p.2.falsifiedBy ρ with
              | false => rfl
              | true =>
                  have h1 := beq_iff_eq.mp hf
                  rw [hp2Eq] at h1
                  dsimp only [renLitFin, Lit.neg] at h1
                  rw [Bool.not_not] at h1
                  have hb_eq := hInv l hlC l.sign h1
                  cases hs : l.sign <;> rw [hs] at hb_eq <;> cases hb_eq
            have hOthP : ∀ y ∈ p.1, y = p.2 ∨ y.falsifiedBy ρ = true := by
              intro y hy
              rw [hp1Eq] at hy
              rcases List.mem_cons.mp hy with rfl | hy1
              · right
                have hzF : rawWireToLit hN (n + raw0.length + idx, false) =
                    ⟨⟨n + raw0.length + idx, by dsimp only [base] at hleK; omega⟩, false⟩ :=
                  rawWireToLit_eq_of_lt hN (n + raw0.length + idx, false)
                    (by dsimp only [base] at hleK; omega)
                have hzT : rawWireToLit hN (n + raw0.length + idx, true) =
                    ⟨⟨n + raw0.length + idx, by dsimp only [base] at hleK; omega⟩, true⟩ :=
                  rawWireToLit_eq_of_lt hN (n + raw0.length + idx, true)
                    (by dsimp only [base] at hleK; omega)
                have h1 := hZ idx hidx
                rw [hzT] at h1; rw [hzF]; dsimp only [Lit.falsifiedBy]; rw [h1]; rfl
              · exact Or.inl (List.mem_singleton.mp hy1)
            have hp2Mem : p.2 ∈ p.1 := by rw [hp1Eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
            obtain ⟨ρ1, hp1, hExt1, hFr1, hStepP⟩ :=
              unitPropChain_step_nf (rest := rest) (hGsub1 _ hp1G) hp2Mem hOthP hnfP
            have hInv1 : ∀ l' ∈ l0 :: ls, ∀ b, ρ1 (vmF vm hvm l'.var) = some b → b = !l'.sign := by
              intro l' hl' b hb1
              by_cases hlv : l'.var = l.var
              · have hp2v : vmF vm hvm l'.var = p.2.var := by rw [hp2Eq, hlv]; rfl
                rw [hp2v, hp1, hp2Eq] at hb1
                dsimp only [renLitFin, Lit.neg] at hb1
                injection hb1 with hb1'
                cases hls_eq : (l'.sign == l.sign) with
                | true => rw [beq_iff_eq.mp hls_eq]; exact hb1'.symm
                | false =>
                    have hneg : l' = l.neg := by
                      rcases l' with ⟨vl', sl'⟩; rcases l with ⟨vl, sl⟩
                      dsimp only [Lit.neg] at hlv hls_eq ⊢
                      subst hlv
                      have : sl' = !sl := by cases sl' <;> cases sl <;> first | rfl | cases hls_eq
                      subst this; rfl
                    have ht : isTautClause (l0 :: ls) = true :=
                      List.any_eq_true.mpr ⟨l, hlC, memBool_iff.mpr (hneg ▸ hl')⟩
                    rw [hntCcan] at ht; cases ht
              · have hne : vmF vm hvm l'.var ≠ p.2.var := by
                  rw [hp2Eq]; dsimp only [renLitFin, Lit.neg]
                  exact fun e => hlv (vmF_inj hvm hInj _ _ e)
                rw [hFr1 _ hne] at hb1
                exact hInv l' hl' b hb1
            obtain ⟨ρ', hchR, hExtR, hAllR⟩ :=
              ih (fun q hq => hSub q (List.mem_cons_of_mem _ hq)) ρ1
                (fun i hi => hExt1 _ _ (hZ i hi)) hInv1
            refine ⟨ρ', by rw [hStepP]; exact hchR, fun w b hw => hExtR w b (hExt1 w b hw), ?_⟩
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hqR
            · exact hExtR _ _ hp1
            · exact hAllR q hqR
      obtain ⟨ρ_end, hchB, hExtB, hAllB⟩ :=
        hLoopB bSteps (fun _ h => h) ρz hAllZ hInvZ
      have hStep2Val : (RUPCert.chain (selDownZSteps hN (n + raw0.length) ls.length ++ bSteps)
          renCD).isValid F_cur1 sNegD = true := by
        dsimp only [RUPCert.isValid]
        rw [unitPropChain_append, hchZ]; dsimp only; rw [hchB]
        refine Bool.and_eq_true_iff.mpr
          ⟨memBool_iff.mpr (List.mem_append_right _ List.mem_cons_self), ?_⟩
        refine (Clause.falsifiedBy_iff _ _).mpr fun y hy => ?_
        obtain ⟨x, hxCan, rfl⟩ := List.mem_map.mp hy
        rcases List.mem_append.mp ((mem_canonClause (C ++ D') x).mp hxCan) with hxC | hxD'
        · have hxL : x ∈ l0 :: ls := hcanC ▸ (mem_canonClause C x).mpr hxC
          obtain ⟨p, hpB, hp2⟩ := hbAll x hxL
          have hpEnd := hAllB p hpB
          rw [hp2] at hpEnd; exact hpEnd
        · have h1 := hD'_fal0 x hxD'
          rw [← hOutZ _ (Or.inl (hvm0 x.var))] at h1
          exact hExtB _ _ h1
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [rupStepsValid]
        rw [hStep1Val, Bool.true_and, hStep2Val]; rfl
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · dsimp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
        have hcs := cleanAndRenRUPCert_size_le (vmF vm hvm) cert
        have h2sz : (RUPCert.chain (selDownZSteps hN (n + raw0.length) ls.length ++ bSteps)
            renCD).size = ls.length + (l0 :: ls).length + 1 := by
          dsimp only [RUPCert.size]; rw [List.length_append, hzLen, hbLen]
        rw [h2sz]
        dsimp only [List.length_cons] at hcanLen ⊢
        omega

private theorem subst_nextVM_base {n N : Nat} {α : Type} {vm : Fin n → Nat}
    {ω : PartialAssign n} {b1 b2 : Nat} (hb : b1 = b2)
    (P : (b : Nat) → (∀ v, nextVM b vm ω v < N) → α)
    (h1 : ∀ v, nextVM b1 vm ω v < N) (h2 : ∀ v, nextVM b2 vm ω v < N) :
    P b1 h1 = P b2 h2 := by
  subst hb; rfl

private theorem resolveS_cert_valid {N : Nat} {F_cur : CNF N} {sLit : Lit N} {X : Clause N}
    (hntX : isTautClause X = false) (hnot : ∀ y ∈ X, y.var ≠ sLit.var)
    (hPos : sLit :: X ∈ F_cur) (hNeg : sLit.neg :: X ∈ F_cur) :
    (RUPCert.chain [(sLit :: X, sLit)] (sLit.neg :: X)).isValid F_cur X = true := by
  have hfalX := assignNegClause_falsifies_of_not_taut hntX
  have hsNone : assignNegClause X sLit.var = none :=
    assignNegClause_none_of_not_mem hnot
  have hnfS : sLit.falsifiedBy (assignNegClause X) = false := by
    dsimp only [Lit.falsifiedBy]; rw [hsNone]; rfl
  have hOth : ∀ y ∈ sLit :: X, y = sLit ∨ y.falsifiedBy (assignNegClause X) = true := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hyX
    · exact Or.inl rfl
    · exact Or.inr (beq_iff_eq.mpr (hfalX y hyX))
  obtain ⟨ρ1, hs1, hExt1, _, hStep⟩ :=
    unitPropChain_step_nf (rest := []) hPos List.mem_cons_self hOth hnfS
  dsimp only [RUPCert.isValid]
  rw [hStep]; dsimp only [unitPropChain]
  refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hNeg, ?_⟩
  refine (Clause.falsifiedBy_iff _ _).mpr fun y hy => ?_
  rcases List.mem_cons.mp hy with rfl | hyX
  · dsimp only [Lit.neg]; rw [Bool.not_not]; exact hs1
  · exact hExt1 _ _ (hfalX y hyX)

private def emitMidD_PR {n K : Nat} (hN : 0 < n + K) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < n + K) (vm' : Fin n → Nat) (hvm' : ∀ v, vm' v < n + K)
    (b0 : Nat) (F : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) (l0 : Lit n) (ls : List (Lit n))
    (D : Clause n) : List (Clause (n + K) × RUPCert (n + K)) :=
  let base := b0 + (ls.length + 1)
  let sIdx := n + b0 + ls.length
  let sLit := rawWireToLit hN (sIdx, true)
  let Dcan := canonClause D
  let sNegD := sLit.neg :: renClauseFin (vmF vm' hvm') Dcan
  match Dcan.find? (fun m => ω m.var == some m.sign) with
  | some mD => [(sNegD, mkSatLitCertD hN base sIdx mD)]
  | none =>
      let D' := D.filter (fun m => !(Lit.falsifiedBy ω m))
      let cert :=
        match certs.find? (fun q => decide (q.1 = D') && q.2.isValid F (C ++ D')) with
        | some q => q.2
        | none => .chain [] []
      emitUnsatD_PR hN vm hvm vm' hvm' b0 C l0 ls D' Dcan cert

private def emitSingleD_PR {n K : Nat} (hN : 0 < n + K) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < n + K) (vm' : Fin n → Nat) (hvm' : ∀ v, vm' v < n + K)
    (b0 : Nat) (F : CNF n) (C : Clause n) (ω : PartialAssign n)
    (certs : List (Clause n × RUPCert n)) (l0 : Lit n) (ls : List (Lit n))
    (D : Clause n) : List (Clause (n + K) × RUPCert (n + K)) :=
  if isTautClause D = true then []
  else
    let base := b0 + (ls.length + 1)
    let sIdx := n + b0 + ls.length
    let sLit := rawWireToLit hN (sIdx, true)
    let Dcan := canonClause D
    let X := renClauseFin (vmF vm' hvm') Dcan
    let sPosD := sLit :: X
    let sNegD := sLit.neg :: X
    let stepPos := (sPosD, mkShiftNotSCert hN base sIdx vm ω Dcan (renClauseFin (vmF vm hvm) Dcan))
    let midSteps := emitMidD_PR hN vm hvm vm' hvm' b0 F C ω certs l0 ls D
    let stepRes := (X, RUPCert.chain [(sPosD, sLit)] sNegD)
    ([stepPos] ++ midSteps) ++ [stepRes]

private theorem cert_mem_size_le {n : Nat} {q : Clause n × RUPCert n}
    {certs : List (Clause n × RUPCert n)} (hq : q ∈ certs) :
    q.2.size ≤ certsSize certs := by
  induction certs with
  | nil => cases hq
  | cons x xs ih =>
      rw [certsSize_cons]
      rcases List.mem_cons.mp hq with rfl | hr
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih hr) (Nat.le_add_left _ _)

private theorem emitSingleD_PR_spec {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (hvm : ∀ v, vm v < n + K)
    (hInj : ∀ u v, vm u = vm v → u = v)
    (ω : PartialAssign n) (raw0 tailSfx : List RawGate) (hvm0 : ∀ v, vm v < n + raw0.length)
    (F : CNF n) (C : Clause n) (certs : List (Clause n × RUPCert n))
    (hntC : isTautClause C = false)
    (l0 : Lit n) (ls : List (Lit n)) (hcanC : canonClause C = l0 :: ls)
    (hRedAll : (reduceCNF ω F).all (fun D' =>
      certs.any (fun p => decide (p.1 = D') && p.2.isValid F (C ++ D'))) = true)
    (hEqF : rawF = raw0 ++ (((((vm l0.var, !l0.sign), (vm l0.var, !l0.sign)) ::
      allocSelTailGates vm (n + raw0.length) ls) ++
      allocRepGates (raw0.length + (ls.length + 1)) (n + raw0.length + ls.length) vm ω)) ++ tailSfx)
    (hvm' : ∀ v, nextVM (raw0.length + (ls.length + 1)) vm ω v < n + K)
    (hInj' : ∀ u v, nextVM (raw0.length + (ls.length + 1)) vm ω u =
      nextVM (raw0.length + (ls.length + 1)) vm ω v → u = v)
    {F_cur : CNF (n + K)}
    (hGsub : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef (Nat.add_pos_left hn K))),
      c ∈ F_cur)
    (hAvail : ∀ E ∈ F, isTautClause E = true ∨ renClauseFin (vmF vm hvm) (canonClause E) ∈ F_cur)
    {D : Clause n} (hDF : D ∈ F) :
    let hN := Nat.add_pos_left hn K
    let vm' := nextVM (raw0.length + (ls.length + 1)) vm ω
    let out := emitSingleD_PR hN vm hvm vm' hvm' raw0.length F C ω certs l0 ls D
    rupStepsValid F_cur out = true ∧
    (isTautClause D = true ∨
      renClauseFin (vmF vm' hvm') (canonClause D) ∈ F_cur ++ out.map Prod.fst) ∧
    out.foldl (fun acc q => acc + q.2.size) 0 ≤ certsSize certs + 8 * n + 5 := by
  intro hN vm' out
  dsimp only [out, emitSingleD_PR]
  refine if htD : isTautClause D = true then ?_ else ?_
  · rw [ite_pos_eq htD]
    exact ⟨rfl, Or.inl htD, Nat.zero_le _⟩
  · rw [ite_neg_eq htD]
    have hntD : isTautClause D = false := Bool.eq_false_iff.mpr htD
    let base := raw0.length + (ls.length + 1)
    let sIdx := n + raw0.length + ls.length
    let pref := raw0 ++ (((vm l0.var, !l0.sign), (vm l0.var, !l0.sign)) ::
      allocSelTailGates vm (n + raw0.length) ls)
    have hprefLen : pref.length = base := by
      dsimp only [pref, base]
      rw [List.length_append, List.length_cons, allocSelTailGates_length]
    have hEqPref : rawF = pref ++ (allocRepGates pref.length sIdx vm ω ++ tailSfx) := by
      rw [hprefLen]; dsimp only [pref, base, sIdx]
      simp only [List.append_assoc] at hEqF ⊢; exact hEqF
    have hleK : base + 2 * n ≤ K := by
      have hl := congrArg List.length hEqF
      rw [hLenK, List.length_append, List.length_append, List.length_append,
          List.length_cons, allocSelTailGates_length, allocRepGates_length] at hl
      dsimp only [base]; omega
    have hntDcan : isTautClause (canonClause D) = false := by
      rw [isTautClause_canonClause]; exact hntD
    have hDcur : renClauseFin (vmF vm hvm) (canonClause D) ∈ F_cur := by
      rcases hAvail D hDF with h1 | h2
      · rw [hntD] at h1; cases h1
      · exact h2
    have hvm'P : ∀ v, nextVM pref.length vm ω v < n + K := by rw [hprefLen]; exact hvm'
    have hInj'P : ∀ u v, nextVM pref.length vm ω u = nextVM pref.length vm ω v → u = v := by
      rw [hprefLen]; exact hInj'
    obtain ⟨hPosSz, hPosValP⟩ :=
      mkShiftNotSCert_spec cnf rawF hn hLenK vm hvm hInj ω pref tailSfx raw0.length sIdx
        hvm0 (by dsimp only [sIdx]; omega) (by rw [hprefLen]; dsimp only [sIdx, base]; omega)
        hEqPref hvm'P hInj'P hGsub hntDcan hDcur (fun y hy => Or.inr hy)
    rw [hprefLen] at hPosSz
    have hPosVal : (mkShiftNotSCert hN base sIdx vm ω (canonClause D)
        (renClauseFin (vmF vm hvm) (canonClause D))).isValid F_cur
        (rawWireToLit hN (sIdx, true) :: renClauseFin (vmF vm' hvm') (canonClause D)) = true := by
      rw [← subst_nextVM_base hprefLen
        (fun b hb => (mkShiftNotSCert hN b sIdx vm ω (canonClause D)
          (renClauseFin (vmF vm hvm) (canonClause D))).isValid F_cur
          (rawWireToLit hN (sIdx, true) :: renClauseFin (vmF (nextVM b vm ω) hb) (canonClause D)))
        hvm'P hvm']
      exact hPosValP
    let sLit := rawWireToLit hN (sIdx, true)
    let X := renClauseFin (vmF vm' hvm') (canonClause D)
    let sPosD := sLit :: X
    let sNegD := sLit.neg :: X
    let stepPos := (sPosD, mkShiftNotSCert hN base sIdx vm ω (canonClause D)
      (renClauseFin (vmF vm hvm) (canonClause D)))
    have hStep1Valid : rupStepsValid F_cur [stepPos] = true := by
      dsimp only [rupStepsValid]; rw [hPosVal]; rfl
    have hPosSzLe : stepPos.2.size ≤ 4 * n + 1 := by
      dsimp only [stepPos]; have := canonClause_length_le D; omega
    let F_cur1 := F_cur ++ [stepPos].map Prod.fst
    have hGsub1 : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef hN)), c ∈ F_cur1 :=
      fun c hc => List.mem_append_left _ (hGsub c hc)
    have hAvail1 : ∀ E ∈ F, isTautClause E = true ∨
        renClauseFin (vmF vm hvm) (canonClause E) ∈ F_cur1 := by
      intro E hE
      rcases hAvail E hE with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_append_left _ h2)
    let midSteps := emitMidD_PR hN vm hvm vm' hvm' raw0.length F C ω certs l0 ls D
    have hMidSpec :
        rupStepsValid F_cur1 midSteps = true ∧
        sNegD ∈ F_cur1 ++ midSteps.map Prod.fst ∧
        midSteps.foldl (fun acc q => acc + q.2.size) 0 ≤ certsSize certs + 4 * n + 2 := by
      dsimp only [midSteps, emitMidD_PR]
      cases hfd : (canonClause D).find? (fun m => ω m.var == some m.sign) with
      | some mD =>
          dsimp only
          have hmD : mD ∈ canonClause D := List.mem_of_find?_eq_some hfd
          have hωm : ω mD.var = some mD.sign :=
            beq_iff_eq.mp (List.find?_some (p := fun m : Lit n => ω m.var == some m.sign) hfd)
          obtain ⟨hSatSz, hSatValP⟩ :=
            mkSatLitCertD_spec cnf rawF hn hLenK vm ω pref tailSfx raw0.length sIdx
              hvm0 (by dsimp only [sIdx]; omega) (by rw [hprefLen]; dsimp only [sIdx, base]; omega)
              hEqPref hvm'P hInj'P hGsub1 hntDcan hmD hωm
          rw [hprefLen] at hSatSz
          have hSatVal : (mkSatLitCertD hN base sIdx mD).isValid F_cur1 sNegD = true := by
            rw [← subst_nextVM_base hprefLen
              (fun b hb => (mkSatLitCertD hN b sIdx mD).isValid F_cur1
                (sLit.neg :: renClauseFin (vmF (nextVM b vm ω) hb) (canonClause D)))
              hvm'P hvm']
            exact hSatValP
          refine ⟨by dsimp only [rupStepsValid]; rw [hSatVal]; rfl,
            List.mem_append_right _ List.mem_cons_self,
            by dsimp only [base, sIdx] at hSatSz; simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]; omega⟩
      | none =>
          dsimp only
          have hNoSatD : ∀ m ∈ D, ω m.var ≠ some m.sign := by
            intro m hm heq
            have hfn := List.find?_eq_none.mp hfd m ((mem_canonClause D m).mpr hm)
            exact hfn (beq_iff_eq.mpr heq)
          have hEvalNot : (evalClausePartial ω D == some true) = false := by
            cases hev : (evalClausePartial ω D == some true) with
            | false => rfl
            | true =>
                obtain ⟨m, hm, hωm⟩ :=
                  (evalClausePartial_eq_some_true_iff ω D).mp (beq_iff_eq.mp hev)
                exact False.elim (hNoSatD m hm hωm)
          let D' := D.filter (fun m => !(Lit.falsifiedBy ω m))
          have hD'mem : D' ∈ reduceCNF ω F := by
            dsimp only [reduceCNF]
            refine List.mem_filterMap.mpr ⟨D, hDF, ?_⟩
            dsimp only [reduceClause]; rw [hEvalNot]; rfl
          have hAnyCert := (List.all_eq_true.mp hRedAll) D' hD'mem
          obtain ⟨q0, hq0Mem, hq0Ok⟩ := List.any_eq_true.mp hAnyCert
          cases hfq : certs.find? (fun q => decide (q.1 = D') && q.2.isValid F (C ++ D')) with
          | none =>
              exact False.elim ((List.find?_eq_none.mp hfq q0 hq0Mem) hq0Ok)
          | some q =>
              dsimp only
              have hqMem : q ∈ certs := List.mem_of_find?_eq_some hfq
              have hqOk := List.find?_some
                (p := fun r : Clause n × RUPCert n => decide (r.1 = D') && r.2.isValid F (C ++ D')) hfq
              obtain ⟨_, hqVal⟩ := Bool.and_eq_true_iff.mp hqOk
              have hqSz : q.2.size ≤ certsSize certs := cert_mem_size_le hqMem
              obtain ⟨hUnVal, hUnMem, hUnSz⟩ :=
                emitUnsatD_PR_spec cnf rawF hn hLenK vm hvm hInj ω raw0 tailSfx hvm0 C hntC
                  l0 ls hcanC hEqF hvm' hInj' hGsub1 hAvail1 hntD hNoSatD hqVal
              exact ⟨hUnVal, hUnMem, by dsimp only [vm']; omega⟩
    obtain ⟨hMidVal, hsNegMem, hMidSz⟩ := hMidSpec
    let F_cur2 := F_cur1 ++ midSteps.map Prod.fst
    have hsPosMem2 : sPosD ∈ F_cur2 :=
      List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    have hntX : isTautClause X = false := by
      rw [isTautClause_renClauseFin (vmF_inj hvm' hInj')]; exact hntDcan
    have hsVar : rawWireToLit hN (sIdx, true) =
        ⟨⟨sIdx, by dsimp only [sIdx, base] at hleK ⊢; omega⟩, true⟩ :=
      rawWireToLit_eq_of_lt hN (sIdx, true) (by dsimp only [sIdx, base] at hleK ⊢; omega)
    have hnotX : ∀ y ∈ X, y.var ≠ sLit.var := by
      intro y hy e
      obtain ⟨m0, _, rfl⟩ := List.mem_map.mp hy
      have hv := congrArg Fin.val e
      dsimp only [sLit] at hv; rw [hsVar] at hv; dsimp only [renLitFin, vmF] at hv
      exact nextVM_ne_sIdx hvm0 (by dsimp only [sIdx]; omega) (by dsimp only [sIdx, base]; omega)
        m0.var hv
    have hResVal : (RUPCert.chain [(sPosD, sLit)] sNegD).isValid F_cur2 X = true :=
      resolveS_cert_valid hntX hnotX hsPosMem2 hsNegMem
    let stepRes := (X, RUPCert.chain [(sPosD, sLit)] sNegD)
    have hStep12Valid : rupStepsValid F_cur ([stepPos] ++ midSteps) = true :=
      rupStepsValid_append [stepPos] midSteps F_cur hStep1Valid hMidVal
    have hStep123Valid : rupStepsValid F_cur (([stepPos] ++ midSteps) ++ [stepRes]) = true := by
      refine rupStepsValid_append ([stepPos] ++ midSteps) [stepRes] F_cur hStep12Valid ?_
      have heqF2 : F_cur ++ ([stepPos] ++ midSteps).map Prod.fst = F_cur2 := by
        dsimp only [F_cur2, F_cur1]; rw [List.map_append, List.append_assoc]
      rw [heqF2]
      dsimp only [rupStepsValid]; rw [hResVal]; rfl
    change rupStepsValid F_cur (([stepPos] ++ midSteps) ++ [stepRes]) = true ∧
      (isTautClause D = true ∨ X ∈ F_cur ++ (([stepPos] ++ midSteps) ++ [stepRes]).map Prod.fst) ∧
      (([stepPos] ++ midSteps) ++ [stepRes]).foldl (fun acc q => acc + q.2.size) 0 ≤
        certsSize certs + 8 * n + 5
    refine ⟨hStep123Valid, ?_, ?_⟩
    · right
      rw [List.map_append, List.map_append]
      exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
    · rw [rupSteps_foldl_append, rupSteps_foldl_append]
      have h1 : [stepPos].foldl (fun acc q => acc + q.2.size) 0 = stepPos.2.size := by
        simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
      have h3 : [stepRes].foldl (fun acc q => acc + q.2.size) 0 = 2 := rfl
      rw [h1, h3]
      omega

private def emitPRStepCons {n K : Nat} (hN : 0 < n + K) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < n + K) (raw0 : List RawGate) (F : CNF n)
    (C : Clause n) (ω : PartialAssign n) (certs : List (Clause n × RUPCert n))
    (l0 : Lit n) (ls : List (Lit n))
    (hvm' : ∀ v, nextVM (raw0.length + (ls.length + 1)) vm ω v < n + K) :
    List (Clause (n + K) × RUPCert (n + K)) :=
  let base := raw0.length + (ls.length + 1)
  let sIdx := n + raw0.length + ls.length
  let vm' := nextVM base vm ω
  let Ccan := l0 :: ls
  let sLit := rawWireToLit hN (sIdx, true)
  let sPosC0 := sLit :: renClauseFin (vmF vm hvm) Ccan
  let sPosC1 := sLit :: renClauseFin (vmF vm' hvm') Ccan
  let targetC := renClauseFin (vmF vm' hvm') Ccan
  let mC := match Ccan.find? (fun m => ω m.var == some m.sign) with
    | some m => m
    | none => l0
  let phase1 : List (Clause (n + K) × RUPCert (n + K)) :=
    [(sPosC0, mkSelOrCcanCert hN vm hvm raw0.length l0 ls),
     (sPosC1, mkShiftNotSCert hN base sIdx vm ω Ccan sPosC0),
     (targetC, mkSatLitCertC hN base sIdx mC sPosC1)]
  let phase2 := F.flatMap (emitSingleD_PR hN vm hvm vm' hvm' raw0.length F C ω certs l0 ls)
  phase1 ++ phase2

private def emitPRLineRUP {n K : Nat} (hN : 0 < n + K) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < n + K) (raw0 : List RawGate) (F : CNF n) :
    (L : PRLine n) → (∀ v, (allocPRLine vm raw0 L).1 v < n + K) →
    List (Clause (n + K) × RUPCert (n + K))
  | .rup C cert, _ =>
      if isTautClause C = true then []
      else [(renClauseFin (vmF vm hvm) (canonClause C), cleanAndRenRUPCert (vmF vm hvm) cert)]
  | .pr C ω certs, hv' =>
      if ht : isTautClause C = true then []
      else
        match hcan : canonClause C with
        | [] => []
        | l0 :: ls =>
            have hvm' : ∀ v, nextVM (raw0.length + (ls.length + 1)) vm ω v < n + K := fun v => by
              have h := hv' v
              dsimp only [allocPRLine] at h
              rw [ite_neg_eq ht, hcan] at h
              simpa only [List.length_cons, allocSelTailGates_length] using h
            emitPRStepCons hN vm hvm raw0 F C ω certs l0 ls hvm'

private theorem emitPRLineRUP_pr_cons {n K : Nat} (hN : 0 < n + K) (vm : Fin n → Nat)
    (hvm : ∀ v, vm v < n + K) (raw0 : List RawGate) (F : CNF n)
    (C : Clause n) (ω : PartialAssign n) (certs : List (Clause n × RUPCert n))
    (hv' : ∀ v, (allocPRLine vm raw0 (.pr C ω certs)).1 v < n + K)
    (ht : ¬ isTautClause C = true) (l0 : Lit n) (ls : List (Lit n))
    (hcan : canonClause C = l0 :: ls)
    (hvm' : ∀ v, nextVM (raw0.length + (ls.length + 1)) vm ω v < n + K) :
    emitPRLineRUP hN vm hvm raw0 F (.pr C ω certs) hv' =
      emitPRStepCons hN vm hvm raw0 F C ω certs l0 ls hvm' := by
  dsimp only [emitPRLineRUP]
  rw [dite_neg_eq ht]
  split
  · rename_i heq; rw [hcan] at heq; cases heq
  · rename_i l0' ls' heq
    rw [hcan] at heq; injection heq with hl0 hls; subst hl0; subst hls; rfl

private theorem emitPRLineRUP_spec {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (vm : Fin n → Nat) (hvm : ∀ v, vm v < n + K)
    (hInj : ∀ u v, vm u = vm v → u = v)
    (raw0 tailSfx : List RawGate) (hvm0 : ∀ v, vm v < n + raw0.length)
    (F : CNF n) (L : PRLine n) (hvL : L.isValid F = true)
    (hEqLine : rawF = (allocPRLine vm raw0 L).2 ++ tailSfx)
    (hvm1 : ∀ v, (allocPRLine vm raw0 L).1 v < n + K)
    (hInj1 : ∀ u v, (allocPRLine vm raw0 L).1 u = (allocPRLine vm raw0 L).1 v → u = v)
    {F_cur : CNF (n + K)}
    (hGsub : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef (Nat.add_pos_left hn K))),
      c ∈ F_cur)
    (hAvail : ∀ E ∈ F, isTautClause E = true ∨ renClauseFin (vmF vm hvm) (canonClause E) ∈ F_cur) :
    let hN := Nat.add_pos_left hn K
    let steps := emitPRLineRUP hN vm hvm raw0 F L hvm1
    rupStepsValid F_cur steps = true ∧
    (∀ E ∈ F ++ [L.clause],
      isTautClause E = true ∨
      renClauseFin (vmF (allocPRLine vm raw0 L).1 hvm1) (canonClause E) ∈
        F_cur ++ steps.map Prod.fst) ∧
    steps.foldl (fun acc q => acc + q.2.size) 0 ≤ (F.length + 1) * (L.size + 8 * n + 5) := by
  intro hN steps
  cases L with
  | rup C cert =>
      dsimp only [PRLine.isValid] at hvL
      dsimp only [steps, emitPRLineRUP, allocPRLine, PRLine.clause, PRLine.size]
      refine if ht : isTautClause C = true then ?_ else ?_
      · rw [ite_pos_eq ht]
        refine ⟨rfl, ?_, Nat.zero_le _⟩
        intro E hE
        rcases List.mem_append.mp hE with hEF | hEC
        · rcases hAvail E hEF with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_append_left _ h2)
        · obtain rfl := List.mem_singleton.mp hEC; exact Or.inl ht
      · rw [ite_neg_eq ht]
        have hntC : isTautClause C = false := Bool.eq_false_iff.mpr ht
        have hVal := cleanAndRenRUPCert_valid (vmF_inj hvm hInj) hAvail hntC hvL
        have hSz := cleanAndRenRUPCert_size_le (vmF vm hvm) cert
        refine ⟨by dsimp only [rupStepsValid]; rw [hVal]; rfl, ?_, ?_⟩
        · intro E hE
          rcases List.mem_append.mp hE with hEF | hEC
          · rcases hAvail E hEF with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (List.mem_append_left _ h2)
          · obtain rfl := List.mem_singleton.mp hEC
            exact Or.inr (List.mem_append_right _ List.mem_cons_self)
        · simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]
          calc (cleanAndRenRUPCert (vmF vm hvm) cert).size
              ≤ cert.size := hSz
            _ ≤ 1 * (cert.size + 8 * n + 5) := by rw [Nat.one_mul]; omega
            _ ≤ (F.length + 1) * (cert.size + 8 * n + 5) :=
                Nat.mul_le_mul_right _ (Nat.succ_pos _)
  | pr C ω certs =>
      dsimp only [PRLine.isValid] at hvL
      obtain ⟨hSatC_b, hRedAll⟩ := Bool.and_eq_true_iff.mp hvL
      have hSatC : evalClausePartial ω C = some true := beq_iff_eq.mp hSatC_b
      obtain ⟨m0, hm0C, hωm0⟩ := (evalClausePartial_eq_some_true_iff ω C).mp hSatC
      dsimp only [steps]
      refine if ht : isTautClause C = true then ?_ else ?_
      · dsimp only [emitPRLineRUP]
        rw [dite_pos_eq ht]
        have hvmEq : (allocPRLine vm raw0 (.pr C ω certs)).1 = vm := by
          dsimp only [allocPRLine]; rw [ite_pos_eq ht]
        refine ⟨rfl, ?_, Nat.zero_le _⟩
        intro E hE
        rcases List.mem_append.mp hE with hEF | hEC
        · rcases hAvail E hEF with h1 | h2
          · exact Or.inl h1
          · right
            have hfn : vmF (allocPRLine vm raw0 (.pr C ω certs)).1 hvm1 = vmF vm hvm := by
              funext u; apply Fin.ext; dsimp only [vmF]; rw [hvmEq]
            rw [hfn]; exact List.mem_append_left _ h2
        · obtain rfl := List.mem_singleton.mp hEC; exact Or.inl ht
      · have hntC : isTautClause C = false := Bool.eq_false_iff.mpr ht
        cases hcan : canonClause C with
        | nil =>
            exfalso
            have hmCan : m0 ∈ canonClause C := (mem_canonClause C m0).mpr hm0C
            rw [hcan] at hmCan; cases hmCan
        | cons l0 ls =>
            have hcanLen : (l0 :: ls).length ≤ 2 * n := by rw [← hcan]; exact canonClause_length_le C
            have hntCcan : isTautClause (l0 :: ls) = false := by
              rw [← hcan, isTautClause_canonClause]; exact hntC
            let base := raw0.length + (ls.length + 1)
            let sIdx := n + raw0.length + ls.length
            let vm' := nextVM base vm ω
            have hallocEq : allocPRLine vm raw0 (.pr C ω certs) =
                (vm', raw0 ++ ((((vm l0.var, !l0.sign), (vm l0.var, !l0.sign)) ::
                  allocSelTailGates vm (n + raw0.length) ls) ++ allocRepGates base sIdx vm ω)) := by
              dsimp only [allocPRLine]; rw [ite_neg_eq ht, hcan]
              dsimp only [base, sIdx, vm']
              simp only [List.length_cons, allocSelTailGates_length]
            have hEqF : rawF = raw0 ++ (((((vm l0.var, !l0.sign), (vm l0.var, !l0.sign)) ::
                allocSelTailGates vm (n + raw0.length) ls) ++ allocRepGates base sIdx vm ω)) ++
                tailSfx := by
              rw [hallocEq, List.append_assoc] at hEqLine
              simp only [List.append_assoc] at hEqLine ⊢; exact hEqLine
            have hvm' : ∀ v, vm' v < n + K := fun v => by rw [hallocEq] at hvm1; exact hvm1 v
            have hInj' : ∀ u v, vm' u = vm' v → u = v := by rw [hallocEq] at hInj1; exact hInj1
            rw [emitPRLineRUP_pr_cons hN vm hvm raw0 F C ω certs hvm1 ht l0 ls hcan hvm']
            dsimp only [emitPRStepCons]
            let pref := raw0 ++ (((vm l0.var, !l0.sign), (vm l0.var, !l0.sign)) ::
              allocSelTailGates vm (n + raw0.length) ls)
            have hprefLen : pref.length = base := by
              dsimp only [pref, base]
              rw [List.length_append, List.length_cons, allocSelTailGates_length]
            have hEqPref : rawF = pref ++ (allocRepGates pref.length sIdx vm ω ++ tailSfx) := by
              rw [hprefLen]; dsimp only [pref, base, sIdx]
              simp only [List.append_assoc] at hEqF ⊢; exact hEqF
            have hleK : base + 2 * n ≤ K := by
              have hl := congrArg List.length hEqF
              rw [hLenK, List.length_append, List.length_append, List.length_append,
                  List.length_cons, allocSelTailGates_length, allocRepGates_length] at hl
              dsimp only [base]; omega
            obtain ⟨hSz1, hVal1⟩ :=
              mkSelOrCcanCert_spec cnf rawF hn hLenK vm hvm hInj raw0 hvm0 l0 ls hntCcan
                (allocRepGates base sIdx vm ω) tailSfx hEqF hGsub
            let sLit := rawWireToLit hN (sIdx, true)
            have hsVar : rawWireToLit hN (sIdx, true) =
                ⟨⟨n + raw0.length + ls.length, by dsimp only [base] at hleK; omega⟩, true⟩ :=
              rawWireToLit_eq_of_lt hN (sIdx, true) (by dsimp only [sIdx, base] at hleK ⊢; omega)
            let sPosC0 := sLit :: renClauseFin (vmF vm hvm) (l0 :: ls)
            have hVal1' : (mkSelOrCcanCert hN vm hvm raw0.length l0 ls).isValid F_cur sPosC0 = true := by
              dsimp only [sPosC0, sLit]; rw [hsVar]; exact hVal1
            let F1 := F_cur ++ [sPosC0]
            have hGsub1 : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef hN)), c ∈ F1 :=
              fun c hc => List.mem_append_left _ (hGsub c hc)
            have hvm'P : ∀ v, nextVM pref.length vm ω v < n + K := by rw [hprefLen]; exact hvm'
            have hInj'P : ∀ u v, nextVM pref.length vm ω u = nextVM pref.length vm ω v → u = v := by
              rw [hprefLen]; exact hInj'
            obtain ⟨hSz2, hVal2P⟩ :=
              mkShiftNotSCert_spec cnf rawF hn hLenK vm hvm hInj ω pref tailSfx raw0.length sIdx
                hvm0 (by dsimp only [sIdx]; omega) (by rw [hprefLen]; dsimp only [sIdx, base]; omega)
                hEqPref hvm'P hInj'P hGsub1 hntCcan
                (List.mem_append_right _ List.mem_cons_self)
                (fun y hy => List.mem_cons.mp hy)
            rw [hprefLen] at hSz2
            let sPosC1 := sLit :: renClauseFin (vmF vm' hvm') (l0 :: ls)
            have hVal2 : (mkShiftNotSCert hN base sIdx vm ω (l0 :: ls) sPosC0).isValid F1 sPosC1 = true := by
              rw [← subst_nextVM_base hprefLen
                (fun b hb => (mkShiftNotSCert hN b sIdx vm ω (l0 :: ls) sPosC0).isValid F1
                  (sLit :: renClauseFin (vmF (nextVM b vm ω) hb) (l0 :: ls)))
                hvm'P hvm']
              exact hVal2P
            let F2 := F1 ++ [sPosC1]
            have hGsub2 : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef hN)), c ∈ F2 :=
              fun c hc => List.mem_append_left _ (hGsub1 c hc)
            have hm0Can : m0 ∈ l0 :: ls := hcan ▸ (mem_canonClause C m0).mpr hm0C
            let mC := match (l0 :: ls).find? (fun m => ω m.var == some m.sign) with
              | some m => m
              | none => l0
            have hmCSpec : mC ∈ l0 :: ls ∧ ω mC.var = some mC.sign := by
              dsimp only [mC]
              cases hfc : (l0 :: ls).find? (fun m => ω m.var == some m.sign) with
              | none => exact False.elim ((List.find?_eq_none.mp hfc m0 hm0Can) (beq_iff_eq.mpr hωm0))
              | some m =>
                  exact ⟨List.mem_of_find?_eq_some hfc,
                    beq_iff_eq.mp (List.find?_some (p := fun x : Lit n => ω x.var == some x.sign) hfc)⟩
            have hsPos1MemP : rawWireToLit hN (sIdx, true) ::
                renClauseFin (vmF (nextVM pref.length vm ω) hvm'P) (l0 :: ls) ∈ F2 := by
              rw [subst_nextVM_base hprefLen
                (fun b hb => rawWireToLit hN (sIdx, true) ::
                  renClauseFin (vmF (nextVM b vm ω) hb) (l0 :: ls) ∈ F2)
                hvm'P hvm']
              exact List.mem_append_right _ List.mem_cons_self
            obtain ⟨hSz3, hVal3P⟩ :=
              mkSatLitCertC_spec cnf rawF hn hLenK vm ω pref tailSfx raw0.length sIdx
                hvm0 (by dsimp only [sIdx]; omega) (by rw [hprefLen]; dsimp only [sIdx, base]; omega)
                hEqPref hvm'P hInj'P hGsub2 hntCcan hmCSpec.1 hmCSpec.2 hsPos1MemP
            have hSz3' : (mkSatLitCertC hN base sIdx mC sPosC1).size ≤ 3 := by
              rw [← subst_nextVM_base hprefLen
                (fun b hb => (mkSatLitCertC hN b sIdx mC
                  (rawWireToLit hN (sIdx, true) ::
                    renClauseFin (vmF (nextVM b vm ω) hb) (l0 :: ls))).size ≤ 3)
                hvm'P hvm']
              exact hSz3
            let targetC := renClauseFin (vmF vm' hvm') (l0 :: ls)
            have hVal3 : (mkSatLitCertC hN base sIdx mC sPosC1).isValid F2 targetC = true := by
              rw [← subst_nextVM_base hprefLen
                (fun b hb => (mkSatLitCertC hN b sIdx mC
                  (rawWireToLit hN (sIdx, true) ::
                    renClauseFin (vmF (nextVM b vm ω) hb) (l0 :: ls))).isValid F2
                  (renClauseFin (vmF (nextVM b vm ω) hb) (l0 :: ls)))
                hvm'P hvm']
              exact hVal3P
            let phase1 : List (Clause (n + K) × RUPCert (n + K)) :=
              [(sPosC0, mkSelOrCcanCert hN vm hvm raw0.length l0 ls),
               (sPosC1, mkShiftNotSCert hN base sIdx vm ω (l0 :: ls) sPosC0),
               (targetC, mkSatLitCertC hN base sIdx mC sPosC1)]
            have hPhase1Val : rupStepsValid F_cur phase1 = true := by
              dsimp only [phase1, rupStepsValid]
              rw [hVal1', Bool.true_and, hVal2, Bool.true_and, hVal3]; rfl
            have hPhase1Sz : phase1.foldl (fun acc q => acc + q.2.size) 0 ≤ 6 * n + 5 := by
              dsimp only [phase1, List.foldl_cons, List.foldl_nil, Nat.zero_add]
              omega
            let F3 := F_cur ++ phase1.map Prod.fst
            have hTargetCMem3 : targetC ∈ F3 :=
              List.mem_append_right _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            have hGsub3 : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef hN)), c ∈ F3 :=
              fun c hc => List.mem_append_left _ (hGsub c hc)
            have hAvail3 : ∀ E ∈ F, isTautClause E = true ∨
                renClauseFin (vmF vm hvm) (canonClause E) ∈ F3 := by
              intro E hE
              rcases hAvail E hE with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (List.mem_append_left _ h2)
            have hLoopF : ∀ (Ds : List (Clause n)), (∀ D ∈ Ds, D ∈ F) →
                ∀ (Fc : CNF (n + K)),
                (∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef hN)), c ∈ Fc) →
                (∀ E ∈ F, isTautClause E = true ∨ renClauseFin (vmF vm hvm) (canonClause E) ∈ Fc) →
                let p2 := Ds.flatMap
                  (emitSingleD_PR hN vm hvm vm' hvm' raw0.length F C ω certs l0 ls)
                rupStepsValid Fc p2 = true ∧
                (∀ D ∈ Ds, isTautClause D = true ∨
                  renClauseFin (vmF vm' hvm') (canonClause D) ∈ Fc ++ p2.map Prod.fst) ∧
                p2.foldl (fun acc q => acc + q.2.size) 0 ≤
                  Ds.length * (certsSize certs + 8 * n + 5) := by
              intro Ds
              induction Ds with
              | nil =>
                  intro _ Fc _ _
                  exact ⟨rfl, (fun _ h => False.elim (by cases h)), Nat.zero_le _⟩
              | cons D Ds' ih =>
                  intro hSubD Fc hGFc hAvFc
                  obtain ⟨hValD, hMemD, hSzD⟩ :=
                    emitSingleD_PR_spec cnf rawF hn hLenK vm hvm hInj ω raw0 tailSfx hvm0
                      F C certs hntC l0 ls hcan hRedAll hEqF hvm' hInj' hGFc hAvFc
                      (hSubD D List.mem_cons_self)
                  let outD := emitSingleD_PR hN vm hvm vm' hvm' raw0.length F C ω certs l0 ls D
                  let Fc' := Fc ++ outD.map Prod.fst
                  obtain ⟨hValDs, hMemDs, hSzDs⟩ :=
                    ih (fun X hX => hSubD X (List.mem_cons_of_mem _ hX)) Fc'
                      (fun c hc => List.mem_append_left _ (hGFc c hc))
                      (fun E hE => by
                        rcases hAvFc E hE with h1 | h2
                        · exact Or.inl h1
                        · exact Or.inr (List.mem_append_left _ h2))
                  refine ⟨?_, ?_, ?_⟩
                  · rw [List.flatMap_cons]
                    exact rupStepsValid_append outD _ Fc hValD hValDs
                  · intro X hX
                    rw [List.flatMap_cons, List.map_append, ← List.append_assoc]
                    rcases List.mem_cons.mp hX with rfl | hX'
                    · rcases hMemD with h1 | h2
                      · exact Or.inl h1
                      · exact Or.inr (List.mem_append_left _ h2)
                    · exact hMemDs X hX'
                  · rw [List.flatMap_cons, rupSteps_foldl_append, List.length_cons,
                        Nat.add_mul, Nat.one_mul]
                    dsimp only [vm', base] at hSzD hSzDs ⊢
                    omega
            obtain ⟨hPhase2Val, hPhase2Mem, hPhase2Sz⟩ :=
              hLoopF F (fun _ h => h) F3 hGsub3 hAvail3
            let phase2 := F.flatMap
              (emitSingleD_PR hN vm hvm vm' hvm' raw0.length F C ω certs l0 ls)
            have hvmFn : vmF (allocPRLine vm raw0 (.pr C ω certs)).1 hvm1 = vmF vm' hvm' := by
              funext u; apply Fin.ext; dsimp only [vmF]; rw [hallocEq]
            change rupStepsValid F_cur (phase1 ++ phase2) = true ∧
              (∀ E ∈ F ++ [(PRLine.pr C ω certs).clause],
                isTautClause E = true ∨
                renClauseFin (vmF (allocPRLine vm raw0 (.pr C ω certs)).1 hvm1) (canonClause E) ∈
                  F_cur ++ (phase1 ++ phase2).map Prod.fst) ∧
              (phase1 ++ phase2).foldl (fun acc q => acc + q.2.size) 0 ≤
                (F.length + 1) * ((PRLine.pr C ω certs).size + 8 * n + 5)
            refine ⟨rupStepsValid_append phase1 phase2 F_cur hPhase1Val hPhase2Val, ?_, ?_⟩
            · intro E hE
              rw [hvmFn, List.map_append, ← List.append_assoc]
              rcases List.mem_append.mp hE with hEF | hEC
              · exact hPhase2Mem E hEF
              · obtain rfl := List.mem_singleton.mp hEC
                right
                rw [hcan]
                exact List.mem_append_left _ hTargetCMem3
            · rw [rupSteps_foldl_append]
              dsimp only [PRLine.size]
              rw [Nat.add_mul, Nat.one_mul]
              have hP2_le : F.length * (certsSize certs + 8 * n + 5) ≤
                  F.length * (certsSize certs + 1 + 8 * n + 5) :=
                Nat.mul_le_mul_left F.length (by omega)
              dsimp only [phase2] at hPhase2Sz ⊢
              omega

private def replayPRLinesRUP {n K : Nat} (hN : 0 < n + K) (Ls : List (PRLine n)) :
    (vm : Fin n → Nat) → (hvm : ∀ v, vm v < n + K) →
    (raw0 : List RawGate) → (F : CNF n) →
    (hLenAll : (allocPRLines vm raw0 Ls).2.length ≤ K) →
    (rawListValid n 0 raw0 = true) →
    (∀ v, vm v < n + raw0.length) →
    (∀ u v, vm u = vm v → u = v) →
    List (Clause (n + K) × RUPCert (n + K)) :=
  match Ls with
  | [] => fun _ _ _ _ _ _ _ _ => []
  | L :: Ls => fun vm hvm raw0 F hLenAll hVal0 hvm0 hInj0 =>
      have hSpec1 := allocPRLine_spec vm raw0 L hVal0 hvm0 hInj0
      let r1 := allocPRLine vm raw0 L
      have hSpecRest := allocPRLines_spec r1.1 r1.2 Ls hSpec1.2.1 hSpec1.2.2.1 hSpec1.2.2.2
      have hvm1 : ∀ v, r1.1 v < n + K := fun v => by
        obtain ⟨sfx, hsfx, _⟩ := hSpecRest.1
        have h1 := hSpec1.2.2.1 v
        dsimp only [allocPRLines] at hLenAll
        dsimp only [r1] at hsfx hLenAll ⊢
        rw [hsfx, List.length_append] at hLenAll
        omega
      let s1 := emitPRLineRUP hN vm hvm raw0 F L hvm1
      let s2 := replayPRLinesRUP hN Ls r1.1 hvm1 r1.2 (F ++ [L.clause])
        hLenAll hSpec1.2.1 hSpec1.2.2.1 hSpec1.2.2.2
      s1 ++ s2

private theorem prLines_foldl_shift {n : Nat} :
    ∀ (Ls : List (PRLine n)) (init : Nat),
      Ls.foldl (fun acc l => acc + l.size) init =
        init + Ls.foldl (fun acc l => acc + l.size) 0
  | [], init => (Nat.add_zero init).symm
  | l :: Ls, init => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [prLines_foldl_shift Ls (init + l.size), prLines_foldl_shift Ls l.size, Nat.add_assoc]

private theorem prLines_len_le_size {n : Nat} (Ls : List (PRLine n)) :
    Ls.length ≤ Ls.foldl (fun acc l => acc + l.size) 0 := by
  have h1 : ∀ l : PRLine n, 1 ≤ l.size := fun l => by
    cases l with
    | rup _ c => cases c <;> dsimp only [PRLine.size, RUPCert.size] <;> omega
    | pr _ _ _ => dsimp only [PRLine.size]; omega
  induction Ls with
  | nil => exact Nat.zero_le _
  | cons l Ls ih =>
      simp only [List.length_cons, List.foldl_cons, Nat.zero_add]
      rw [prLines_foldl_shift Ls l.size]
      have hl := h1 l
      omega

private theorem replayPRLinesRUP_spec {n K : Nat} (cnf : CNF n) (rawF : List RawGate)
    (hn : 0 < n) (hLenK : rawF.length = K) (cap : Nat) (Ls : List (PRLine n)) :
    ∀ (vm : Fin n → Nat) (hvm : ∀ v, vm v < n + K)
      (raw0 tailSfx : List RawGate) (F : CNF n)
      (_ : prLinesValid F Ls = true)
      (_ : rawF = (allocPRLines vm raw0 Ls).2 ++ tailSfx)
      (hAllVm : ∀ v, (allocPRLines vm raw0 Ls).1 v < n + K)
      (hLenAll : (allocPRLines vm raw0 Ls).2.length ≤ K)
      (hVal0 : rawListValid n 0 raw0 = true)
      (hvm0 : ∀ v, vm v < n + raw0.length)
      (hInj0 : ∀ u v, vm u = vm v → u = v)
      (_ : F.length + Ls.length + 1 ≤ cap)
      {F_cur : CNF (n + K)}
      (_ : ∀ c ∈ erExtendedCNF cnf (rawF.map (rawGateToERDef (Nat.add_pos_left hn K))),
        c ∈ F_cur)
      (_ : ∀ E ∈ F, isTautClause E = true ∨ renClauseFin (vmF vm hvm) (canonClause E) ∈ F_cur),
      let hN := Nat.add_pos_left hn K
      let out := replayPRLinesRUP hN Ls vm hvm raw0 F hLenAll hVal0 hvm0 hInj0
      rupStepsValid F_cur out = true ∧
      (∀ E ∈ F ++ Ls.map PRLine.clause,
        isTautClause E = true ∨
        renClauseFin (vmF (allocPRLines vm raw0 Ls).1 hAllVm) (canonClause E) ∈
          F_cur ++ out.map Prod.fst) ∧
      out.foldl (fun acc q => acc + q.2.size) 0 ≤
        cap * (Ls.foldl (fun acc l => acc + l.size) 0 + Ls.length * (8 * n + 5)) := by
  induction Ls with
  | nil =>
      intro vm hvm raw0 _ F _ _ hAllVm _ _ _ _ _ F_cur _ hAvail
      refine ⟨rfl, ?_, Nat.zero_le _⟩
      intro E hE
      rw [List.map_nil, List.append_nil] at hE
      dsimp only [replayPRLinesRUP, List.map_nil, List.append_nil]
      rcases hAvail E hE with h1 | h2
      · exact Or.inl h1
      · right
        have hfn : vmF (allocPRLines vm raw0 []).1 hAllVm = vmF vm hvm := rfl
        rw [hfn]; exact List.mem_append_left _ h2
  | cons L Ls ih =>
      intro vm hvm raw0 tailSfx F hvLs hEqAll hAllVm hLenAll hVal0 hvm0 hInj0
        hFcap F_cur hGsub hAvail
      let hN := Nat.add_pos_left hn K
      simp only [prLinesValid, Bool.and_eq_true] at hvLs
      have hSpec1 := allocPRLine_spec vm raw0 L hVal0 hvm0 hInj0
      let r1 := allocPRLine vm raw0 L
      have hSpecRest := allocPRLines_spec r1.1 r1.2 Ls hSpec1.2.1 hSpec1.2.2.1 hSpec1.2.2.2
      obtain ⟨sfxRest, hsfxRest, _⟩ := hSpecRest.1
      have hEqLine : rawF = r1.2 ++ (sfxRest ++ tailSfx) := by
        dsimp only [allocPRLines] at hEqAll
        rw [hsfxRest, List.append_assoc] at hEqAll
        exact hEqAll
      have hvm1 : ∀ v, r1.1 v < n + K := fun v => by
        have h1 := hSpec1.2.2.1 v
        dsimp only [allocPRLines] at hLenAll
        dsimp only [r1] at hsfxRest hLenAll ⊢
        rw [hsfxRest, List.length_append] at hLenAll
        omega
      obtain ⟨hValS1, hAvS1, hSzS1⟩ :=
        emitPRLineRUP_spec cnf rawF hn hLenK vm hvm hInj0 raw0 (sfxRest ++ tailSfx) hvm0
          F L hvLs.1 hEqLine hvm1 hSpec1.2.2.2 hGsub hAvail
      let s1 := emitPRLineRUP hN vm hvm raw0 F L hvm1
      have hFcap1 : (F ++ [L.clause]).length + Ls.length + 1 ≤ cap := by
        rw [List.length_append, List.length_singleton]
        rw [List.length_cons] at hFcap
        omega
      obtain ⟨hValS2, hAvS2, hSzS2⟩ :=
        ih r1.1 hvm1 r1.2 tailSfx
          (F ++ [L.clause]) hvLs.2 hEqAll hAllVm hLenAll hSpec1.2.1 hSpec1.2.2.1 hSpec1.2.2.2
          hFcap1 (fun c hc => List.mem_append_left _ (hGsub c hc)) hAvS1
      let s2 := replayPRLinesRUP hN Ls r1.1 hvm1 r1.2 (F ++ [L.clause])
        hLenAll hSpec1.2.1 hSpec1.2.2.1 hSpec1.2.2.2
      refine ⟨rupStepsValid_append s1 s2 F_cur hValS1 hValS2, ?_, ?_⟩
      · intro E hE
        dsimp only [replayPRLinesRUP]
        rw [List.map_append, ← List.append_assoc]
        have hE' : E ∈ (F ++ [L.clause]) ++ Ls.map PRLine.clause := by
          simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hE
        exact hAvS2 E hE'
      · dsimp only [replayPRLinesRUP]
        rw [rupSteps_foldl_append, List.foldl_cons, Nat.zero_add, prLines_foldl_shift Ls L.size,
            List.length_cons, Nat.add_mul, Nat.one_mul]
        have hFle : F.length + 1 ≤ cap := by rw [List.length_cons] at hFcap; omega
        have hSz1Cap : s1.foldl (fun acc q => acc + q.2.size) 0 ≤ cap * (L.size + 8 * n + 5) :=
          Nat.le_trans hSzS1 (Nat.mul_le_mul_right _ hFle)
        have hSum := Nat.add_le_add hSz1Cap hSzS2
        rw [← Nat.mul_add] at hSum
        exact Nat.le_trans hSum (Nat.mul_le_mul_left cap (by omega))

private def initCanonSteps {n K : Nat} (cnf : CNF n) :
    List (Clause (n + K) × RUPCert (n + K)) :=
  (cnf.filter fun E => !isTautClause E).map fun E =>
    (liftClause K (canonClause E), .chain [] (liftClause K E))

private theorem initCanonSteps_spec {n K : Nat} (cnf : CNF n)
    (defs : List (ERExtDef (n + K))) :
    let G_ext := erExtendedCNF cnf defs
    let initS := initCanonSteps (K := K) cnf
    rupStepsValid G_ext initS = true ∧
    (∀ E ∈ cnf, isTautClause E = true ∨
      liftClause K (canonClause E) ∈ G_ext ++ initS.map Prod.fst) ∧
    initS.foldl (fun acc q => acc + q.2.size) 0 ≤ cnf.length := by
  intro G_ext initS
  have hcastInj : ∀ u v : Fin n, Fin.castAdd K u = Fin.castAdd K v → u = v :=
    fun _ _ h => Fin.ext (congrArg (fun x : Fin (n + K) => x.val) h)
  have hOne : ∀ E ∈ cnf, isTautClause E = false →
      (RUPCert.chain [] (liftClause K E)).isValid G_ext (liftClause K (canonClause E)) = true := by
    intro E hE hntE
    have hRenEq : ∀ X : Clause n, liftClause K X = renClauseFin (Fin.castAdd K) X := fun _ => rfl
    have hntT : isTautClause (liftClause K (canonClause E)) = false := by
      rw [hRenEq, isTautClause_renClauseFin hcastInj, isTautClause_canonClause]; exact hntE
    have hfalT := assignNegClause_falsifies_of_not_taut hntT
    have hMemG : liftClause K E ∈ G_ext :=
      List.mem_append_left _ (List.mem_map.mpr ⟨E, hE, rfl⟩)
    dsimp only [RUPCert.isValid, unitPropChain]
    refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hMemG, ?_⟩
    refine (Clause.falsifiedBy_iff _ _).mpr fun y hy => ?_
    obtain ⟨m, hmE, rfl⟩ := List.mem_map.mp hy
    exact hfalT (liftLit K m) (List.mem_map.mpr ⟨m, (mem_canonClause E m).mpr hmE, rfl⟩)
  have hLoop : ∀ (es : List (Clause n)),
      (∀ E ∈ es, E ∈ cnf ∧ isTautClause E = false) →
      ∀ (Fc : CNF (n + K)), (∀ c ∈ G_ext, c ∈ Fc) →
      let st := es.map fun E => (liftClause K (canonClause E), RUPCert.chain [] (liftClause K E))
      rupStepsValid Fc st = true ∧
      st.foldl (fun acc q => acc + q.2.size) 0 = es.length := by
    intro es
    induction es with
    | nil => intro _ _ _; exact ⟨rfl, rfl⟩
    | cons E es' ih =>
        intro hSub Fc hGFc
        obtain ⟨hEcnf, hntE⟩ := hSub E List.mem_cons_self
        have hv0 := hOne E hEcnf hntE
        have hvFc : (RUPCert.chain [] (liftClause K E)).isValid Fc
            (liftClause K (canonClause E)) = true := by
          dsimp only [RUPCert.isValid, unitPropChain] at hv0 ⊢
          obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hv0
          exact Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr (hGFc _ (memBool_iff.mp h1)), h2⟩
        obtain ⟨hvRest, hszRest⟩ :=
          ih (fun X hX => hSub X (List.mem_cons_of_mem _ hX))
            (Fc ++ [liftClause K (canonClause E)])
            (fun c hc => List.mem_append_left _ (hGFc c hc))
        refine ⟨by simp only [List.map_cons, rupStepsValid]; rw [hvFc, Bool.true_and]; exact hvRest,
          ?_⟩
        simp only [List.map_cons, List.foldl_cons, Nat.zero_add]
        rw [rupSteps_foldl_shift _ _, hszRest]
        dsimp only [RUPCert.size, List.length_nil, List.length_cons]
        omega
  obtain ⟨hvAll, hszAll⟩ :=
    hLoop (cnf.filter fun E => !isTautClause E)
      (fun E hE => by
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hE
        exact ⟨h1, Bool.eq_false_iff.mpr fun ht => by rw [ht] at h2; cases h2⟩)
      G_ext (fun _ h => h)
  refine ⟨hvAll, ?_, ?_⟩
  · intro E hE
    cases ht : isTautClause E with
    | true => exact Or.inl rfl
    | false =>
        right
        refine List.mem_append_right _ ?_
        dsimp only [initS, initCanonSteps]
        rw [List.map_map]
        exact List.mem_map.mpr
          ⟨E, List.mem_filter.mpr ⟨hE, by rw [ht]; rfl⟩, rfl⟩
  · dsimp only [initS, initCanonSteps]
    rw [hszAll]
    exact List.length_filter_le _ _

private def prToERWithBounds {n : Nat} {cnf : CNF n} (π : PRProof cnf) :
    { π' : ERProof cnf //
      π'.size ≤ 27 * (π.size + cnfSize cnf + n + 2) ^ 3 } :=
  if hn : 0 < n then
    let vm0 : Fin n → Nat := fun v => v.val
    have hVal0 : rawListValid n 0 [] = true := rfl
    have hvm0 : ∀ v : Fin n, vm0 v < n + ([] : List RawGate).length :=
      fun v => by rw [List.length_nil, Nat.add_zero]; exact v.isLt
    have hInj0 : ∀ u v : Fin n, vm0 u = vm0 v → u = v :=
      fun _ _ h => Fin.ext h
    let allocAll := allocPRLines vm0 [] π.lines
    have hAllocSpec := allocPRLines_spec vm0 [] π.lines hVal0 hvm0 hInj0
    let rawF := allocAll.2
    let K := rawF.length
    have hN : 0 < n + K := Nat.add_pos_left hn K
    let erDefs := rawF.map (rawGateToERDef hN)
    have hExtLen : erDefs.length = K := List.length_map _
    have hExtVal : erExtDefsValid n K 0 erDefs = true :=
      rawListValid_to_erExtDefsValid hN 0 rawF (by omega) hAllocSpec.2.1
    let G_ext := erExtendedCNF cnf erDefs
    let initS := initCanonSteps (K := K) cnf
    have hInitSpec := initCanonSteps_spec cnf erDefs
    have hvm0K : ∀ v : Fin n, vm0 v < n + K :=
      fun v => Nat.lt_of_lt_of_le v.isLt (Nat.le_add_right n K)
    have hAllVm : ∀ v : Fin n, allocAll.1 v < n + K := hAllocSpec.2.2.1
    let Z := π.size + cnfSize cnf + n + 2
    have hM_le : π.lines.length ≤ π.size := prLines_len_le_size π.lines
    have hCnf_le : cnf.length ≤ cnfSize cnf := cnf_length_le_cnfSize cnf
    have hFcap0 : cnf.length + π.lines.length + 1 ≤ Z := by dsimp only [Z]; omega
    let repS := replayPRLinesRUP hN π.lines vm0 hvm0K [] cnf (Nat.le_refl K) hVal0 hvm0 hInj0
    have hRepSpec :=
      replayPRLinesRUP_spec cnf rawF hn rfl Z π.lines vm0 hvm0K [] [] cnf π.valid
        (List.append_nil rawF).symm hAllVm (Nat.le_refl K) hVal0 hvm0 hInj0 hFcap0
        (fun c hc => List.mem_append_left _ hc) hInitSpec.2.1
    let finStep : Clause (n + K) × RUPCert (n + K) := ([], .chain [] [])
    let allSteps := (initS ++ repS) ++ [finStep]
    have hBotMem : ([] : Clause (n + K)) ∈ G_ext ++ (initS ++ repS).map Prod.fst := by
      have hLastMem : ([] : Clause n) ∈ cnf ++ π.lines.map PRLine.clause := by
        refine List.mem_append_right _ ?_
        rw [← π.last_nil]
        exact List.mem_map.mpr ⟨π.lines.getLast π.nonempty, List.getLast_mem π.nonempty, rfl⟩
      have hAv := hRepSpec.2.1 [] hLastMem
      rw [List.map_append, ← List.append_assoc]
      rcases hAv with ht | hm
      · cases ht
      · simpa only [canonClause_nil, renClauseFin, List.map_nil] using hm
    have hAllVal : rupStepsValid G_ext allSteps = true := by
      have h12 : rupStepsValid G_ext (initS ++ repS) = true :=
        rupStepsValid_append initS repS G_ext hInitSpec.1 hRepSpec.1
      refine rupStepsValid_append (initS ++ repS) [finStep] G_ext h12 ?_
      dsimp only [finStep, rupStepsValid, RUPCert.isValid, unitPropChain]
      rw [Bool.and_true]
      exact Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hBotMem, rfl⟩
    have hAllNe : allSteps ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hAllLast : (allSteps.getLast hAllNe).1 = [] := by
      dsimp only [allSteps]
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil finStep []), List.getLast_singleton]
    let rupPrf : RUPProof G_ext :=
      { steps := allSteps
        valid := hAllVal
        nonempty := hAllNe
        last_nil := hAllLast }
    let π' : ERProof cnf :=
      { extCount := K
        extDefs := erDefs
        extLen := hExtLen
        extValid := hExtVal
        resProof := rupToDAGRes rupPrf }
    ⟨π', by
      have hZ_pos : 1 ≤ Z := by dsimp only [Z]; omega
      have hZZ_pos : 1 ≤ Z * Z := Nat.mul_le_mul hZ_pos hZ_pos
      have hZ3_eq : Z ^ 3 = Z * (Z * Z) := by
        rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm (Z * Z) Z]
      have hK_le : K ≤ 4 * (Z * Z) := by
        obtain ⟨sfx, hsfx, hlSfx⟩ := hAllocSpec.1
        dsimp only [K, rawF, allocAll] at hsfx ⊢
        rw [hsfx, List.nil_append]
        have h1 : π.lines.length ≤ Z := by dsimp only [Z]; omega
        have h2 : 4 * n ≤ 4 * Z := by dsimp only [Z]; omega
        calc sfx.length ≤ π.lines.length * (4 * n) := hlSfx
          _ ≤ Z * (4 * Z) := Nat.mul_le_mul h1 h2
          _ = 4 * (Z * Z) := by rw [Nat.mul_left_comm]
      have hKZ3 : K ≤ 4 * (Z * (Z * Z)) := by
        calc K ≤ 4 * (Z * Z) := hK_le
          _ = 4 * (1 * (Z * Z)) := by rw [Nat.one_mul]
          _ ≤ 4 * (Z * (Z * Z)) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ hZ_pos)
      have hRepSz : repS.foldl (fun acc q => acc + q.2.size) 0 ≤ 9 * (Z * (Z * Z)) := by
        have h1 := hRepSpec.2.2
        have hPsz : π.lines.foldl (fun acc l => acc + l.size) 0 ≤ Z := by
          change π.size ≤ Z; dsimp only [Z]; omega
        have h8n : 8 * n + 5 ≤ 8 * Z := by dsimp only [Z]; omega
        have hM8 : π.lines.length * (8 * n + 5) ≤ 8 * (Z * Z) := by
          have hMZ : π.lines.length ≤ Z := by dsimp only [Z]; omega
          calc π.lines.length * (8 * n + 5) ≤ Z * (8 * Z) := Nat.mul_le_mul hMZ h8n
            _ = 8 * (Z * Z) := by rw [Nat.mul_left_comm]
        have hInner : π.lines.foldl (fun acc l => acc + l.size) 0 +
            π.lines.length * (8 * n + 5) ≤ 9 * (Z * Z) := by
          have hZ_le_ZZ : Z ≤ Z * Z := by
            calc Z = Z * 1 := (Nat.mul_one Z).symm
              _ ≤ Z * Z := Nat.mul_le_mul_left Z hZ_pos
          omega
        calc repS.foldl (fun acc q => acc + q.2.size) 0
            ≤ Z * (9 * (Z * Z)) := Nat.le_trans h1 (Nat.mul_le_mul_left Z hInner)
          _ = 9 * (Z * (Z * Z)) := by rw [Nat.mul_left_comm]
      have hRupSz : rupPrf.size ≤ 11 * (Z * (Z * Z)) := by
        dsimp only [rupPrf, RUPProof.size, allSteps]
        rw [rupSteps_foldl_append, rupSteps_foldl_append]
        have hInitLe : initS.foldl (fun acc q => acc + q.2.size) 0 ≤ Z * (Z * Z) := by
          calc initS.foldl (fun acc q => acc + q.2.size) 0
              ≤ cnf.length := hInitSpec.2.2
            _ ≤ Z := by dsimp only [Z]; omega
            _ = Z * 1 := (Nat.mul_one Z).symm
            _ ≤ Z * (Z * Z) := Nat.mul_le_mul_left Z hZZ_pos
        have hFinSz : [finStep].foldl (fun acc q => acc + q.2.size) 0 = 1 := rfl
        have h1_le : 1 ≤ Z * (Z * Z) := Nat.mul_le_mul hZ_pos hZZ_pos
        rw [hFinSz]
        omega
      have hDagSz := rupToDAGRes_size rupPrf
      have h1_le : 1 ≤ Z * (Z * Z) := Nat.mul_le_mul hZ_pos hZZ_pos
      dsimp only [π', ERProof.size]
      rw [hZ3_eq]
      omega⟩
  else by
    have hn0 : n = 0 := by omega
    subst hn0
    have hUnsat : cnf.Unsatisfiable := prProof_sound π
    have hNilMem : ([] : Clause 0) ∈ cnf := by
      cases cnf with
      | nil =>
          have hSat : (CNF.eval ([] : CNF 0) (fun v => Fin.elim0 v)) = true := rfl
          exact False.elim (by rw [hUnsat (fun v => Fin.elim0 v)] at hSat; cases hSat)
      | cons c cs =>
          have hc0 : c = [] := by
            cases c with
            | nil => rfl
            | cons l _ => exact Fin.elim0 l.var
          rw [hc0]; exact List.mem_cons_self
    have hAxVal : (DAGResStep.axiomClause ([] : Clause (0 + 0))).isValid
        (erExtendedCNF cnf []) [] = true := by
      dsimp only [DAGResStep.isValid, erExtendedCNF]
      exact decide_eq_true (List.mem_append_left _ (List.mem_map.mpr ⟨([] : Clause 0), hNilMem, rfl⟩))
    let π' : ERProof cnf :=
      { extCount := 0
        extDefs := []
        extLen := rfl
        extValid := rfl
        resProof :=
          { steps := [.axiomClause []]
            valid := by dsimp only [dagStepsValid]; rw [hAxVal]; rfl
            nonempty := List.cons_ne_nil _ _
            last_nil := rfl } }
    exact ⟨π', by
      dsimp only [π', ERProof.size, DAGResProof.size, List.length_cons, List.length_nil]
      let Z := π.size + cnfSize cnf + 0 + 2
      have hZ : 1 ≤ Z := by dsimp only [Z]; omega
      have hZ3 : 1 ≤ Z ^ 3 := Nat.one_le_pow 3 Z hZ
      change 0 + 1 ≤ 27 * Z ^ 3
      omega⟩

/-- **Theorem 3a — Constructive `PR → ER` Compiler (`prToER`):**
compiles any propagation-redundancy refutation `PRProof cnf` into a Tseitin Extended Resolution
refutation `ERProof cnf` of cubic size `≤ 27 * (π.size + cnfSize cnf + n + 2)^3` by introducing a
fresh selector variable `s ↔ ¬C` and witness-repaired variables `x' := ite s ω(x) x` at each `PR`
step. -/
def prToER {n : Nat} {cnf : CNF n} (π : PRProof cnf) : ERProof cnf :=
  (prToERWithBounds π).1

/-- Explicit cubic size bound for `prToER`. -/
theorem prToER_size_le {n : Nat} {cnf : CNF n} (π : PRProof cnf) :
    (prToER π).size ≤ 27 * (π.size + cnfSize cnf + n + 2) ^ 3 :=
  (prToERWithBounds π).2

/-- **Polynomial Simulation `ER` `p`-Simulates `PR` (`er_p_simulates_pr`):**
Tseitin Extended Resolution `p`-simulates Heule–Biere–Wetzler Propagation Redundancy (`prSystem`). -/
theorem er_p_simulates_pr : PSimulates erSystem prSystem :=
  ⟨27, 3, fun π => ⟨prToER π, prToER_size_le π⟩⟩

end PNP.ExtendedResAndPR
