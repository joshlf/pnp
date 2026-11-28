import PNP.CircuitClosureOracle
import PNP.OracleOneQueryApplication
import PNP.OracleFiniteSchedule
import PNP.OracleCircuitFresh

/-! Standard-model linear-time circuit-SAT collapse for every reserved finite
extension of `CircuitClosureOracle.bstar` via the verified physical one-query
machine (`#64`), instantiation of `OracleFiniteSchedule.uniform_finite_family`,
and unconditional `O09` all-clock solver non-uniformity across collapsing
oracles on `OracleCircuit.Sat` (`#74`). -/
namespace PNP.CircuitClosureCollapse
open PNP.OracleCircuit PNP.OracleTapeMachine PNP.HFSWordTable PNP.CircuitClosureOracle
set_option maxHeartbeats 1600000

/-- Numerical program code of the 1-query solver for `finiteOracle bstar S`. -/
def solverCode (S : List Word) : Nat := OracleOneQueryReduction.code (encodeTableNat S) 0 0

/-- Linear transition-budget coefficient `3 * encodeTableNat S + 31`. -/
def solverCoeff (S : List Word) : Nat := 3 * encodeTableNat S + 31

open Primrec in
theorem solverCoeff_primrec : Primrec solverCoeff :=
  nat_add.comp (nat_mul.comp (const 3) encodeTableNat_primrec) (const 31)

private def syms : List Symbol := [none, some false, some true]
private def mkRow (f : Symbol → Symbol → Instruction) : List Instruction := syms.flatMap fun w => syms.map fun q => f w q
private def jumpRow (t op : Nat) : List Instruction := List.replicate 9 (t, t, op)
private def shiftRow (b : Nat) (r : List Instruction) : List Instruction := r.map fun i => (b + i.1, b + i.2.1, i.2.2)

private def fixedRows0 : Program :=
  [mkRow fun w _ => if w = none then (3, 3, 9) else (1, 1, 10),
   jumpRow 2 7, jumpRow 0 2, jumpRow 4 7, jumpRow 5 1,
   mkRow fun w _ => if w = none then (6, 6, 2) else (5, 5, 1),
   mkRow fun w _ => match w with | none => (9, 9, 1) | some z => (7, 7, if z then 10 else 9),
   jumpRow 8 7, jumpRow 6 2,
   mkRow fun w _ => if w = none then (10, 10, 2) else (9, 9, 1),
   mkRow fun w _ => if w = none then (11, 11, 9) else (10, 10, 2),
   jumpRow 12 7, jumpRow 13 6,
   mkRow fun _ q => if q = none then (14, 14, 7) else (13, 13, 6),
   mkRow fun _ _ => (15, 16, 11),
   jumpRow 17 4, jumpRow 17 5, jumpRow 17 0]

private def explicitProgram (e : Nat) : Program :=
  ((List.range (e + 2)).flatMap fun i =>
    [jumpRow (2 * i + 1) (if 0 < i ∧ i ≤ e then 10 else 9), jumpRow (2 * i + 2) 7]) ++
  fixedRows0.map (shiftRow (2 * e + 4))

open Primrec in
private theorem jumpRow_primrec : Primrec₂ jumpRow :=
  (list_map (const (List.range 9)) ((fst.comp fst).pair ((fst.comp fst).pair (snd.comp fst))).to₂).of_eq fun ⟨_, _⟩ => rfl

open Primrec in
private theorem explicitProgram_primrec : Primrec explicitProgram := by
  have h2i1 := succ.comp (nat_mul.comp (const 2) (snd (α := Nat) (β := Nat)))
  have hop := ite ((nat_lt.comp (const 0) snd).and (nat_le.comp snd fst)) (const 10) (const 9)
  have hpair := list_cons.comp (jumpRow_primrec.comp h2i1 hop) (list_cons.comp (jumpRow_primrec.comp (succ.comp h2i1) (const 7)) (const []))
  have hins : Primrec (fun p : Nat × Instruction => (p.1 + p.2.1, p.1 + p.2.2.1, p.2.2.2)) :=
    (nat_add.comp fst (fst.comp snd)).pair ((nat_add.comp fst (fst.comp (snd.comp snd))).pair (snd.comp (snd.comp snd)))
  have hrow := list_map (snd (α := Nat) (β := List Instruction)) (hins.comp ((fst.comp fst).pair snd)).to₂
  exact list_append.comp (list_flatMap (list_range.comp (succ.comp succ)) hpair.to₂)
    ((list_map (const fixedRows0) hrow.to₂).comp (nat_add.comp (nat_mul.comp (const 2) Primrec.id) (const 4)))

private theorem lt2 {i n} (h : i < n) : 2 * i + 1 < 2 * n := by omega

section ProgramEq
open OneQueryCandidate (Node address node jump emit)
open OneQueryTableFacts

private theorem address_eq_of_name_getElem? {ns : List Node} (hn : (ns.map Node.name).Nodup) {k : Nat} {s : String}
    (hk : GetElem?.getElem? (ns.map Node.name) k = some s) : address ns s = k := by
  let nm := ns.map Node.name; change nm[k]? = some s at hk
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map (f := Node.name)).symm.trans hk)
  have ha : nm[address ns z.name]? = some z.name := by
    dsimp only [nm]; rw [List.getElem?_map, address_get ns hn z (List.mem_of_getElem? hz)]; rfl
  exact (List.Nodup.getElem_inj_iff hn).mp <| Option.some.inj <| by
    rw [← List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp ha).1, ← List.getElem?_eq_getElem (List.getElem?_eq_some_iff.mp hk).1, ha, hk]

private theorem pairs_front_length : ∀ n : Nat, (pairs .front (List.range n)).length = 2 * n
  | 0 => rfl
  | n + 1 => by
    have ih := pairs_front_length n
    have hprod : (List.range (n + 1)).product [false, true] = (List.range n).product [false, true] ++ [(n, false), (n, true)] := by simp [List.product, List.range_succ]
    simp only [pairs] at ih; simp only [pairs, hprod, List.map_append, List.length_append, ih]; exact (Nat.mul_succ 2 n).symm

private theorem pairs_front_getElem (n i : Nat) (hi : i < n) :
    GetElem?.getElem? (pairs .front (List.range n)) (2 * i) = some ("prefix" ++ toString i) ∧
    GetElem?.getElem? (pairs .front (List.range n)) (2 * i + 1) = some ("prefix" ++ toString i ++ "R") := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    have hprod : (List.range (n + 1)).product [false, true] = (List.range n).product [false, true] ++ [(n, false), (n, true)] := by simp [List.product, List.range_succ]
    have hml := pairs_front_length n; simp only [pairs] at hml
    simp only [pairs, hprod, List.map_append]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · obtain ⟨h0, h1⟩ := ih hlt; simp only [pairs] at h0 h1
      rw [List.getElem?_append_left (hml.symm ▸ Nat.lt_of_succ_lt (lt2 hlt)), List.getElem?_append_left (hml.symm ▸ lt2 hlt)]; exact ⟨h0, h1⟩
    · rw [List.getElem?_append_right (hml.symm ▸ Nat.le_refl _), List.getElem?_append_right (hml.symm ▸ Nat.le_succ _), hml]
      simp [OneQueryNames.indexed, OneQueryNames.stem]

private def suffixNames : List String :=
  ["count", "countQR", "countWR", "countEndR", "restore1", "restore1Scan",
   "copy", "copyQR", "copyWR", "restore2Scan", "exp",
   "expEndR", "queryBack", "queryBackScan", "ask", "false", "true", "halt"]

private def compileNode (a : String → Nat) (s : Node) : List Instruction :=
  mkRow fun w q => let r := s.instruction w q; (a r.1, a r.2.1, r.2.2)

private theorem cn_node {a : String → Nat} {b n f g}
    (h : ∀ w q, let r := f w q; let i := g w q; (a r.1, a r.2.1, r.2.2) = (b + i.1, b + i.2.1, i.2.2)) :
    compileNode a (node n f) = shiftRow b (mkRow g) := by
  simp only [compileNode, node, shiftRow, mkRow, List.map_flatMap, List.map_map, Function.comp_def]
  exact congrArg (List.flatMap · syms) (funext fun w => congrArg (List.map · syms) (funext fun q => h w q))

private theorem cn_jump {a : String → Nat} {b n t k o} (h : a t = b + k) :
    compileNode a (jump n t o) = shiftRow b (jumpRow k o) := by change jumpRow (a t) o = _; simp [shiftRow, jumpRow, h]

private theorem program_eq_explicitProgram (e : Nat) : OneQueryCandidate.program e 0 0 = explicitProgram e := by
  unfold OneQueryCandidate.program explicitProgram; dsimp only
  set ns := OneQueryCandidate.nodes e 0 0 with hns_def
  let pf := pairs .front (List.range (e + 2))
  have hnodup := names_nodup e 0 0
  have hnames : ns.map Node.name = pf ++ suffixNames := by
    rw [hns_def, names_eq]
    have hsuf : coreNames ++ pairs .beta (List.range 0) ++ expNames 0 ++ tailNames = suffixNames := by decide
    simpa [pf, List.append_assoc] using hsuf
  have hplen : pf.length = 2 * e + 4 := (pairs_front_length (e + 2)).trans (Nat.mul_add 2 e 2)
  have haddr_suf (s : String) (hs : s ∈ suffixNames := by decide) : address ns s = (2 * e + 4) + suffixNames.idxOf s := by
    apply address_eq_of_name_getElem? hnodup
    rw [hnames, List.getElem?_append_right (hplen.symm ▸ Nat.le_add_right _ _), hplen, Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hs), List.getElem_idxOf]
  have haddr_pre (i : Nat) (hi : i < e + 2) :
      address ns ("prefix" ++ toString i ++ "R") = 2 * i + 1 ∧
      address ns (if i + 1 = e + 2 then "count" else "prefix" ++ toString (i + 1)) = 2 * i + 2 := by
    refine ⟨address_eq_of_name_getElem? hnodup (by rw [hnames]; exact (List.getElem?_append_left (by rw [pairs_front_length]; exact lt2 hi)).trans (pairs_front_getElem (e + 2) i hi).2), ?_⟩
    by_cases hlast : i + 1 = e + 2
    · simp only [hlast, ↓reduceIte]; have hc := haddr_suf "count"
      change address ns "count" = (2 * e + 4) + 0 at hc
      rw [hc, Nat.add_zero, ← Nat.mul_add 2 e 2, ← hlast, Nat.mul_add]
    · simp only [hlast, ↓reduceIte]; apply address_eq_of_name_getElem? hnodup; rw [hnames]
      have hlt1 := Nat.lt_of_le_of_ne hi hlast
      exact (List.getElem?_append_left (by rw [pairs_front_length]; exact Nat.mul_add 2 i 1 ▸ Nat.lt_of_succ_lt (lt2 hlt1))).trans
        (Nat.mul_add 2 i 1 ▸ (pairs_front_getElem (e + 2) (i + 1) hlt1).1)
  let xs : Word := [false] ++ List.replicate e true ++ [false]
  have hxs_get (i : Nat) (hi : i < e + 2) : (xs[i]?.getD false) = decide (0 < i ∧ i ≤ e) := by
    cases i with
    | zero => rfl
    | succ k =>
      simp only [xs, List.cons_append, List.nil_append, List.getElem?_cons_succ]
      by_cases hk : k < e
      · rw [List.getElem?_append_left (by simp [hk]), List.getElem?_replicate]; simp [hk, Nat.succ_le_of_lt hk]
      · have hke : k = e := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hi)) (Nat.le_of_not_lt hk)
        subst hke; rw [List.getElem?_append_right (by simp)]; simp
  change ns.map (compileNode (address ns)) = _
  conv_lhs => arg 2; rw [hns_def]
  have hempty : emit "beta" (List.replicate 0 true) "exp" = [] := rfl
  simp only [OneQueryCandidate.nodes, hempty, ↓reduceIte, List.append_nil, List.append_assoc, List.map_append]
  congr 1
  · unfold emit
    have hxs_len : ([false] ++ (List.replicate e true ++ [false])).length = e + 2 := by simp
    rw [hxs_len, List.map_flatMap]
    apply List.flatMap_congr fun i hi => ?_
    have hi' := List.mem_range.mp hi; obtain ⟨ha1, ha2⟩ := haddr_pre i hi'; have hxg := hxs_get i hi'
    simp only [xs, List.append_assoc] at hxg
    simp only [List.map_cons, List.map_nil, compileNode, jump, node, ha1, ha2, hxg, decide_eq_true_eq]; rfl
  · have a5 := haddr_suf "restore1Scan"; have a6 := haddr_suf "copy"; have a9 := haddr_suf "restore2Scan"
    have a10 := haddr_suf "exp"; have a13 := haddr_suf "queryBackScan"; have a17 := haddr_suf "halt"
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, fixedRows0, List.cons.injEq, and_true]
    exact ⟨cn_node fun w _ => by split_ifs <;> simp only [haddr_suf "countEndR", haddr_suf "countQR"] <;> rfl,
      cn_jump (haddr_suf "countWR"), cn_jump (haddr_suf "count"), cn_jump (haddr_suf "restore1"), cn_jump a5,
      cn_node fun w _ => by split_ifs <;> simp only [a6, a5] <;> rfl,
      cn_node fun w _ => by cases w <;> simp only [a9, haddr_suf "copyQR"] <;> rfl,
      cn_jump (haddr_suf "copyWR"), cn_jump a6,
      cn_node fun w _ => by split_ifs <;> simp only [a10, a9] <;> rfl,
      cn_node fun w _ => by split_ifs <;> simp only [haddr_suf "expEndR", a10] <;> rfl,
      cn_jump (haddr_suf "queryBack"), cn_jump a13,
      cn_node fun _ q => by split_ifs <;> simp only [haddr_suf "ask", a13] <;> rfl,
      cn_node fun _ _ => by simp only [haddr_suf "false", haddr_suf "true"]; rfl,
      cn_jump a17, cn_jump a17, cn_jump a17⟩
end ProgramEq

theorem oneQueryCode_zero_primrec : Primrec (fun e : Nat => OracleOneQueryReduction.code e 0 0) :=
  (Primrec.encode.comp explicitProgram_primrec).of_eq fun e => by simp [OracleOneQueryReduction.code, program_eq_explicitProgram]

theorem solverCode_primrec : Primrec solverCode := oneQueryCode_zero_primrec.comp encodeTableNat_primrec

private theorem coeff_eq (S : List Word) : OracleOneQueryReduction.coefficient (encodeTableNat S) 0 0 = solverCoeff S := by
  simp [OracleOneQueryReduction.coefficient, solverCoeff]

theorem solver_eval (S : List Word) (hS : ∀ q ∈ S, ∃ z, q = true :: z) (x : Word) :
    evalCode (solverCode S) (finiteOracle bstar S) x (solverCoeff S * (x.length + 1)) = some (satBool (finiteOracle bstar S) x) := by
  have hans : finiteOracle bstar S (BoundedAcceptance.encode (encodeTableNat S) x 0) = satBool (finiteOracle bstar S) x := by
    simp [finiteOracle, bstar_packet, show BoundedAcceptance.encode (encodeTableNat S) x 0 ∉ S from fun hm => (hS _ hm).elim fun _ hz => by simp [BoundedAcceptance.encode] at hz]
  simpa only [solverCode, coeff_eq, Nat.zero_mul, Nat.add_zero, hans] using
    (OracleOneQueryApplication.arbitrary_oracle (encodeTableNat S) 0 0 (finiteOracle bstar S) x).1

theorem solver_transcript (S : List Word) (x : Word) :
    transcriptCode (solverCode S) (finiteOracle bstar S) x (solverCoeff S * (x.length + 1)) = [BoundedAcceptance.encode (encodeTableNat S) x 0] := by
  simpa only [solverCode, coeff_eq, Nat.zero_mul, Nat.add_zero] using
    (OracleOneQueryApplication.arbitrary_oracle (encodeTableNat S) 0 0 (finiteOracle bstar S) x).2

theorem solver_decides_sat (S : List Word) (hS : ∀ q ∈ S, ∃ z, q = true :: z) (x : Word) :
    evalCode (solverCode S) (finiteOracle bstar S) x (solverCoeff S * (x.length + 1)) = some (satBool (finiteOracle bstar S) x) ∧
    (satBool (finiteOracle bstar S) x = true ↔ Sat (finiteOracle bstar S) x) := ⟨solver_eval S hS x, satBool_iff_sat _ _⟩

open OracleFiniteSchedule in
/-- `#64`: `bstar` instantiates `OracleFiniteSchedule.uniform_finite_family`. -/
theorem bstar_uniform_finite_family :
    Primrec₂ (family bstar) ∧ (∀ p : Nat, (state bstar p p).1.length ≤ p) ∧
    (∀ (p : Nat) (q : Word), q.length < p → family bstar p q = bstar q) ∧
    (∀ p i : Nat, i < p → ¬ Correct (family bstar p) i) :=
  uniform_finite_family bstar bstar_primrec bstar_prefix_one

theorem bstar_family_defeats_program_and_bound (e c k p : Nat) (hi : CodedClockedFamily.index e c k < p) :
    ¬ ∀ xs : Word, ∃ b : Bool, evalCode e (OracleFiniteSchedule.family bstar p) xs (c * (xs.length + 1) ^ k) = some b ∧
      (b = true ↔ Sat (OracleFiniteSchedule.family bstar p) xs) :=
  OracleFiniteSchedule.family_defeats_program_and_bound bstar bstar_prefix_one e c k p hi

/-- Oracles `A` for which `OracleCircuit.Sat A` is decided by an `OracleTapeMachine`
within an explicit polynomial transition budget `c * (|x| + 1)^k`. -/
def CollapsingOracle (A : Word → Bool) : Prop :=
  ∃ e c k : Nat, ∀ x : Word, ∃ b : Bool, evalCode e A x (c * (x.length + 1) ^ k) = some b ∧ (b = true ↔ Sat A x)

theorem finiteOracle_bstar_collapsing (S : List Word) (hS : ∀ q ∈ S, ∃ z, q = true :: z) :
    CollapsingOracle (finiteOracle bstar S) :=
  ⟨solverCode S, solverCoeff S, 1, fun x => let ⟨h1, h2⟩ := solver_decides_sat S hS x; ⟨satBool (finiteOracle bstar S) x, by simpa using h1, h2⟩⟩

theorem bstar_collapsing : CollapsingOracle bstar := by
  have h : finiteOracle bstar [] = bstar := by funext q; simp [finiteOracle]
  simpa only [h] using finiteOracle_bstar_collapsing [] (by simp)

theorem bstar_family_collapsing (p : Nat) : CollapsingOracle (OracleFiniteSchedule.family bstar p) :=
  finiteOracle_bstar_collapsing _ fun q hq => ((OracleFiniteSchedule.state_structural bstar p p).2.1 q hq).1

open OracleCircuitFresh in
/-- `#74` (`O09` on `OracleCircuit.Sat`): No single oracle machine `e` solves
`OracleCircuit.Sat A` across all collapsing oracles `A`, even when the polynomial
clock parameters `(c, k)` are allowed to depend arbitrarily on `A`. -/
theorem no_uniform_collapsing_solver :
    ¬ ∃ e : Nat, ∀ A : Word → Bool, CollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool, evalCode e A x (c * (x.length + 1) ^ k) = some b ∧ (b = true ↔ Sat A x) := by
  rintro ⟨e, he⟩; let A₀ := finiteOracle bstar []
  obtain ⟨c₀, k₀, hc₀⟩ := he A₀ (finiteOracle_bstar_collapsing [] (by simp))
  let n₀ := freshLength c₀ k₀ 0 0; let t₀ := fuel c₀ k₀ n₀; let xs₀ := input n₀
  obtain ⟨b₀, hb₀_eval, hb₀_iff⟩ := hc₀ xs₀
  cases b₀
  · obtain ⟨q, hq_c⟩ := FreshBlock.choose_exists n₀ t₀ (transcriptCode e A₀ xs₀ t₀) (freshLength_spec c₀ k₀ 0 0).2.2 (transcriptCode_length_le _ _ _ _)
    obtain ⟨hq_cand, _, hq_un⟩ := FreshBlock.choose_sound n₀ t₀ _ q hq_c
    obtain ⟨z, hz_len, hq_eq⟩ := FreshBlock.candidate_in_block n₀ t₀ q hq_cand
    let A₁ := finiteOracle bstar [q]
    obtain ⟨c₁, k₁, hc₁⟩ := he A₁ (finiteOracle_bstar_collapsing [q] fun w hw => by simp at hw; subst w; exact ⟨z, hq_eq⟩)
    obtain ⟨b₁, hb₁_eval, hb₁_iff⟩ := hc₁ xs₀
    have := hb₁_iff.mpr <| (testCircuit_sat A₁ n₀).mpr ⟨z, hz_len, by simp [A₁, finiteOracle, ← hq_eq]⟩; subst this
    have hs : evalCode e A₁ xs₀ t₀ = evalCode e A₀ xs₀ t₀ := by
      rw [evalCode_corresponds, evalCode_corresponds]
      refine OracleFuel.eval_eq_of_transcript_agreement _ _ _ _ _ fun w hw => ?_
      simp [A₁, A₀, finiteOracle, show w ≠ q from fun h => hq_un (h ▸ by simpa [transcriptCode_corresponds] using hw)]
    exact Bool.noConfusion (evalCode_unique hb₁_eval (hs.trans hb₀_eval))
  · exact ((testCircuit_sat A₀ n₀).mp (hb₀_iff.mp rfl)).elim fun _ hz => by have h := hz.2; simp [A₀, finiteOracle] at h

end PNP.CircuitClosureCollapse
