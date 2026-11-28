import PNP.SymmetricAlternationKannan

/-!
# Uniform Clocked `BinaryMachine` Core Definitions, Circuit Evaluator, and `SAT` Self-Reducer

Core definitions and polynomial-time `BinaryBlock` subroutines shared by
`PNP.UniformOMCollapse`:

1. **Section 1 — Uniform Clocked `BinaryMachine` Input-Oblivious Classes & Codecs:**
   Self-delimiting packet encodings (`pairPacket`, `triplePacket`, `encodeWordList`) and
   uniform clocked `BinaryMachine` classes (`InBM_ONP`, `InBM_prONP`, `InBM_prOMA`,
   `InBM_OMA`, `InBM_OMIN`, `InBM_OM`, `InBM_OM_OGTD`, `InBM_O2P_Uniform`,
   `InBM_ONP_prONP`, `InBM_SigmaK`, `InBM_PH`).
2. **Section 2 — Reusable `BinaryBlock` Subroutines, Circuit Evaluator, and `SAT` Self-Reducer:**
   Concrete polynomial-time `BinaryBlock` gadgets on `encodeFields` tapes, the direct pure
   circuit evaluator (`evalCircuitProg`), and the downward `SAT` self-reduction verifier
   (`satSelfReduceProg`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UniformOMCollapse

open PNP.OracleCircuit
open PNP.FiniteSearch
open PNP.BinaryMachine
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.ConstructiveKarpLipton
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.KannanTheorem
open PNP.SymmetricAlternationKannan

/-- Binary words `List Bool`, matching `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Uniform Clocked `BinaryMachine` Input-Oblivious Classes & Codecs -/

section PacketCodecs

/-- Self-delimiting two-word packet `1^{|x|} 0 ++ x ++ w`, reusing
`OptimalProofSystems.pairProof`. -/
abbrev pairPacket (x w : Word) : Word :=
  OptimalProofSystems.pairProof x w

/-- Self-delimiting three-word packet `pairPacket x (pairPacket g v)`. -/
def triplePacket (x g v : Word) : Word :=
  pairPacket x (pairPacket g v)

/-- Exact bit-length of `triplePacket x g v`. -/
@[simp] theorem triplePacket_length (x g v : Word) :
    (triplePacket x g v).length = 2 * x.length + 2 * g.length + v.length + 2 := by
  simp only [triplePacket, OptimalProofSystems.pairProof_length]; omega

/-- Self-delimiting tagged binary list encoding: `[]` encodes to `[false]`, and
`w :: ws` encodes to `true :: 1^{|w|} 0 ++ w ++ encodeWordList ws`. -/
def encodeWordList : List Word → Word
  | [] => [false]
  | w :: ws => true :: OracleCircuit.unary w.length ++ w ++ encodeWordList ws

/-- Total `n`-th element extractor for `encodeWordList`-formatted words. -/
def nthWordList : Nat → Word → Option Word
  | 0, true :: rest =>
      match OracleCircuit.parseUnary rest with
      | some (len, tail) =>
          if len ≤ tail.length then some (tail.take len) else none
      | none => none
  | k + 1, true :: rest =>
      match OracleCircuit.parseUnary rest with
      | some (len, tail) =>
          if len ≤ tail.length then nthWordList k (tail.drop len) else none
      | none => none
  | _, _ => none

/-- Roundtrip specification: `nthWordList i (encodeWordList ws) = ws[i]?`. -/
theorem nthWordList_encodeWordList :
    ∀ (ws : List Word) (i : Nat), nthWordList i (encodeWordList ws) = ws[i]?
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | w :: ws, 0 => by
      have hlen : w.length ≤ (w ++ encodeWordList ws).length := by
        simp only [List.length_append, Nat.le_add_right]
      simp only [encodeWordList, List.cons_append, List.append_assoc, nthWordList,
        OracleCircuit.parseUnary_append, hlen, ↓reduceIte, List.take_left,
        List.getElem?_cons_zero]
  | w :: ws, k + 1 => by
      have hlen : w.length ≤ (w ++ encodeWordList ws).length := by
        simp only [List.length_append, Nat.le_add_right]
      simp only [encodeWordList, List.cons_append, List.append_assoc, nthWordList,
        OracleCircuit.parseUnary_append, hlen, ↓reduceIte, List.drop_left,
        List.getElem?_cons_succ]
      exact nthWordList_encodeWordList ws k

/-- Length upper bound for `encodeWordList ws` when every element has length `≤ B`. -/
theorem encodeWordList_length_le (B : Nat) :
    ∀ ws : List Word, (∀ w ∈ ws, w.length ≤ B) →
      (encodeWordList ws).length ≤ ws.length * (2 * B + 2) + 1
  | [], _ => by simp [encodeWordList]
  | w :: ws, hall => by
      have hw : w.length ≤ B := hall w List.mem_cons_self; have ih := encodeWordList_length_le B ws fun u hu => hall u (List.mem_cons_of_mem _ hu)
      simp only [encodeWordList, List.cons_append, List.length_cons, List.length_append,
        OracleCircuit.unary_length, Nat.succ_mul] at ih ⊢
      omega

/-- Exact polynomial-budget clock `c * (pkt.length + 2) ^ k` used uniformly across all
clocked `BinaryMachine` verifiers in this module. -/
abbrev bmClock (c k : Nat) (pkt : Word) : Nat :=
  c * (pkt.length + 2) ^ k

end PacketCodecs

section UniformBMClasses

/-- Uniform clocked `BinaryMachine` input-oblivious nondeterministic polynomial time (`ONP`).
A single concrete `BinaryMachine.Program` `p` runs in `bmClock ct kt (pairPacket x w)` steps;
at each input length `n`, a single oblivious witness `w_n` (`|w_n| ≤ cw * (n + 1)^kw`) makes
`p` output `some true` on all YES instances of length `n`, while every bounded witness yields
`some false` on every NO instance of length `n`. -/
def InBM_ONP (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (cw kw ct kt : Nat),
    ∀ n : Nat, ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n →
        (L x = true →
          BinaryMachine.evaluate p (pairPacket x w) (bmClock ct kt (pairPacket x w)) = some true) ∧
        (L x = false → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
          BinaryMachine.evaluate p (pairPacket x w') (bmClock ct kt (pairPacket x w')) = some false)

/-- Uniform clocked `BinaryMachine` promise `prONP`: a disjoint promise pair `(O_yes, O_no)`
decided by a single concrete `BinaryMachine.Program` `p` with length-only witness `w_m`. -/
def InBM_prONP (O_yes O_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
  ∃ (p : BinaryMachine.Program) (cw kw ct kt : Nat),
    ∀ m : Nat, ∃ w : Word, w.length ≤ cw * (m + 1) ^ kw ∧
      ∀ q : Word, q.length = m →
        (O_yes q = true →
          BinaryMachine.evaluate p (pairPacket q w) (bmClock ct kt (pairPacket q w)) = some true) ∧
        (O_no q = true → ∀ w' : Word, w'.length ≤ cw * (m + 1) ^ kw →
          BinaryMachine.evaluate p (pairPacket q w') (bmClock ct kt (pairPacket q w')) = some false)

/-- Uniform clocked `BinaryMachine` promise oblivious Merlin–Arthur (`prOMA`): a single
concrete `BinaryMachine.Program` `p` receives `triplePacket x w r`, achieving acceptance
fraction `≥ 2/3` on `O_yes` with an oblivious witness `w_n` and `≤ 1/3` against every
bounded witness `w'` on `O_no`. -/
def InBM_prOMA (O_yes O_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
  ∃ (p : BinaryMachine.Program) (cw kw cr kr ct kt : Nat),
    ∀ n : Nat,
      let mr := cr * (n + 1) ^ kr
      ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
        ∀ x : Word, x.length = n →
          (O_yes x = true →
            2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter fun r =>
              decide (BinaryMachine.evaluate p (triplePacket x w r)
                (bmClock ct kt (triplePacket x w r)) = some true)).length) ∧
          (O_no x = true → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
            3 * ((wordsOfLen mr).filter fun r =>
              decide (BinaryMachine.evaluate p (triplePacket x w' r)
                (bmClock ct kt (triplePacket x w' r)) = some true)).length ≤ 2 ^ mr)

/-- Uniform clocked `BinaryMachine` total oblivious Merlin–Arthur (`OMA = BP · prONP`). -/
def InBM_OMA (L : Word → Bool) : Prop :=
  InBM_prOMA L (fun x => !L x)

/-- Uniform clocked `BinaryMachine` oblivious local-minimum class (`OMIN = OL_2^p`):
a single decoder machine `p_D` decides `L` on `{0,1}^n` using an oblivious generator `g_n`,
while a single tester machine `p_T` accepts `(x, g_n, v')` against all bounded refuters on
YES instances and admits an `x`-dependent refuter `v` rejecting all bounded generators on
NO instances. -/
def InBM_OMIN (L : Word → Bool) : Prop :=
  ∃ (p_D p_T : BinaryMachine.Program) (cg kg cv kv cd kd ct kt : Nat),
    ∀ n : Nat, ∃ g : Word, g.length ≤ cg * (n + 1) ^ kg ∧
      ∀ x : Word, x.length = n →
        BinaryMachine.evaluate p_D (pairPacket x g) (bmClock cd kd (pairPacket x g)) = some (L x) ∧
        (L x = true → ∀ v' : Word, v'.length ≤ cv * (n + 1) ^ kv →
          BinaryMachine.evaluate p_T (triplePacket x g v') (bmClock ct kt (triplePacket x g v')) =
            some true) ∧
        (L x = false → ∃ v : Word, v.length ≤ cv * (n + 1) ^ kv ∧
          ∀ g' : Word, g'.length ≤ cg * (n + 1) ^ kg →
            BinaryMachine.evaluate p_T (triplePacket x g' v) (bmClock ct kt (triplePacket x g' v)) =
              some false)

/-- Uniform clocked `BinaryMachine` Hirsch–Volkovich symmetric oblivious class (`OM`):
both the decoder witness `g_n` and refutation witness `v_n` depend ONLY on `n = |x|`,
a single uniform decoder `p_D` computes `L x` from `pairPacket x g_n`, and a single uniform
tester `p_T` separates YES from NO instances via the oblivious game `(g_n, v_n)`. -/
def InBM_OM (L : Word → Bool) : Prop :=
  ∃ (p_D p_T : BinaryMachine.Program) (cg kg cv kv cd kd ct kt : Nat),
    ∀ n : Nat, ∃ g v : Word,
      g.length ≤ cg * (n + 1) ^ kg ∧ v.length ≤ cv * (n + 1) ^ kv ∧
      ∀ x : Word, x.length = n →
        BinaryMachine.evaluate p_D (pairPacket x g) (bmClock cd kd (pairPacket x g)) = some (L x) ∧
        (L x = true → ∀ v' : Word, v'.length ≤ cv * (n + 1) ^ kv →
          BinaryMachine.evaluate p_T (triplePacket x g v') (bmClock ct kt (triplePacket x g v')) =
            some true) ∧
        (L x = false → ∀ g' : Word, g'.length ≤ cg * (n + 1) ^ kg →
          BinaryMachine.evaluate p_T (triplePacket x g' v) (bmClock ct kt (triplePacket x g' v)) =
            some false)

/-- Deterministic word generated bit-by-bit by a uniform clocked `BinaryMachine` `p_G`
on unary length `1^n`, random tape `r`, and bit indices `0, ..., mg - 1`. -/
def bmGenWord (p_G : BinaryMachine.Program) (cG kG mg n : Nat) (r : Word) : Word :=
  (List.range mg).map fun i =>
    let pkt := triplePacket (List.replicate n false) r (List.replicate i true)
    decide (BinaryMachine.evaluate p_G pkt (bmClock cG kG pkt) = some true)

/-- Output length of `bmGenWord` equals the requested bit count `mg`. -/
@[simp] theorem bmGenWord_length (p_G : BinaryMachine.Program) (cG kG mg n : Nat) (r : Word) :
    (bmGenWord p_G cG kG mg n r).length = mg := by
  simp only [bmGenWord, List.length_map, List.length_range]

/-- Uniform clocked `BinaryMachine` three-stage randomized Generator–Tester–Decoder class
(`OM_OGTD`, Hirsch–Volkovich `TR26-328`): three concrete polynomial-time `BinaryMachine`
programs `(p_D, p_T1, p_G)` where `p_G` generates an `mg`-bit string `g = bmGenWord p_G ... n r`
that passes the `x`-independent Stage-1 tester `p_T1(0^n, g, v')` and decodes `L` on `{0,1}^n`
for at least `2/3` of coin strings `r`, while an oblivious refuter `v_n` makes `p_T1(0^n, g', v_n)`
reject every erroneous generator `g'`. -/
def InBM_OM_OGTD (L : Word → Bool) : Prop :=
  ∃ (p_D p_T1 p_G : BinaryMachine.Program) (isGoodR : Nat → Word → Bool)
    (cg kg cv kv cr kr cd kd ct kt cG kG : Nat),
    ∀ n : Nat,
      let mr := cr * (n + 1) ^ kr
      let mg := cg * (n + 1) ^ kg
      let mv := cv * (n + 1) ^ kv
      ∃ v : Word, v.length ≤ mv ∧
        (∀ r : Word, r.length = mr → isGoodR n r = true →
          let g := bmGenWord p_G cG kG mg n r
          (∀ v' : Word, v'.length ≤ mv →
            BinaryMachine.evaluate p_T1 (triplePacket (List.replicate n false) g v')
              (bmClock ct kt (triplePacket (List.replicate n false) g v')) = some true) ∧
          (∀ x : Word, x.length = n →
            BinaryMachine.evaluate p_D (pairPacket x g)
              (bmClock cd kd (pairPacket x g)) = some (L x))) ∧
        (∀ g' : Word, g'.length ≤ mg →
          (∃ x : Word, x.length = n ∧
            BinaryMachine.evaluate p_D (pairPacket x g')
              (bmClock cd kd (pairPacket x g')) ≠ some (L x)) →
          BinaryMachine.evaluate p_T1 (triplePacket (List.replicate n false) g' v)
            (bmClock ct kt (triplePacket (List.replicate n false) g' v)) = some false) ∧
        2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter (isGoodR n)).length

/-- Uniform clocked `BinaryMachine` oblivious symmetric alternation (`O_2^p`) on
self-delimiting `triplePacket x u v` packets. -/
def InBM_O2P_Uniform (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ n : Nat, ∃ u v : Word,
      u.length ≤ c₁ * (n + 1) ^ k₁ ∧ v.length ≤ c₂ * (n + 1) ^ k₂ ∧
      ∀ x : Word, x.length = n →
        (L x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ →
          BinaryMachine.evaluate p (triplePacket x u v') (bmClock ct kt (triplePacket x u v')) =
            some true) ∧
        (L x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ →
          BinaryMachine.evaluate p (triplePacket x u' v) (bmClock ct kt (triplePacket x u' v)) =
            some false)

/-- Oracle validity predicate for a promise pair `(O_yes, O_no)`. -/
def PromiseValid (O_yes O_no O : Word → Bool) : Prop :=
  ∀ q : Word, (O_yes q = true → O q = true) ∧ (O_no q = true → O q = false)

/-- Adaptive polynomial-length query generator over uniform clocked `BinaryMachine.Program`s
`(p_qcont, p_qbit)`: across bit indices `j ∈ {0, ..., L_q - 1}`, emits bit `p_qbit(pkt, ans, 1^j)`
whenever `p_qcont(pkt, ans, 1^j) = some true`. -/
def bmBuildQuery (p_qcont p_qbit : BinaryMachine.Program) (cq kq L_q : Nat)
    (pkt ans : Word) : Word :=
  (List.range L_q).filterMap fun j =>
    let qpkt := triplePacket pkt ans (List.replicate j true)
    if BinaryMachine.evaluate p_qcont qpkt (bmClock cq kq qpkt) = some true then
      some (decide (BinaryMachine.evaluate p_qbit qpkt (bmClock cq kq qpkt) = some true))
    else none

/-- Adaptive `r`-round oracle answer transcript over oracle `O`: round `r` generates query
`q_r := bmBuildQuery p_qcont p_qbit cq kq L_q pkt ans_r` and appends `O q_r`. -/
def bmOracleAnswers (p_qcont p_qbit : BinaryMachine.Program) (cq kq L_q : Nat)
    (O : Word → Bool) (pkt : Word) : Nat → Word
  | 0 => []
  | r + 1 =>
      let ans := bmOracleAnswers p_qcont p_qbit cq kq L_q O pkt r
      ans ++ [O (bmBuildQuery p_qcont p_qbit cq kq L_q pkt ans)]

/-- Final decision of an adaptive uniform clocked `BinaryMachine` oracle verifier
`(p_qcont, p_qbit, p_dec)` making `Q` adaptive queries of length `≤ L_q` to oracle `O`. -/
def bmOracleEval (p_qcont p_qbit p_dec : BinaryMachine.Program)
    (cq kq cd kd Q L_q : Nat) (O : Word → Bool) (pkt : Word) : Option Bool :=
  let ans := bmOracleAnswers p_qcont p_qbit cq kq L_q O pkt Q
  BinaryMachine.evaluate p_dec (pairPacket pkt ans) (bmClock cd kd (pairPacket pkt ans))

/-- Uniform clocked `ONP^{prONP}` over adaptive polynomial-query clocked `BinaryMachine` verifiers
`(p_qcont, p_qbit, p_dec)` querying any valid realization `O` of a uniform `InBM_prONP` promise
oracle `(O_yes, O_no)`. -/
def InBM_ONP_prONP (L : Word → Bool) : Prop :=
  ∃ (O_yes O_no : Word → Bool) (p_qcont p_qbit p_dec : BinaryMachine.Program)
    (cu ku cQ kQ cL kL cq kq cd kd : Nat),
    InBM_prONP O_yes O_no ∧
    ∀ n : Nat, ∃ u : Word, u.length ≤ cu * (n + 1) ^ ku ∧
      ∀ (O : Word → Bool), PromiseValid O_yes O_no O →
        ∀ x : Word, x.length = n →
          (L x = true →
            let pkt := pairPacket x u
            bmOracleEval p_qcont p_qbit p_dec cq kq cd kd
              (cQ * (pkt.length + 1) ^ kQ) (cL * (pkt.length + 1) ^ kL) O pkt = some true) ∧
          (L x = false → ∀ u' : Word, u'.length ≤ cu * (n + 1) ^ ku →
            let pkt := pairPacket x u'
            bmOracleEval p_qcont p_qbit p_dec cq kq cd kd
              (cQ * (pkt.length + 1) ^ kQ) (cL * (pkt.length + 1) ^ kL) O pkt = some false)

/-- Inductive uniform `BinaryMachine` Polynomial Hierarchy `Σ_k^p`:
- `k = 0`: `SATCertificate.InP L`,
- `k = 1`: `SATCertificate.InNP L`,
- `k = 2`: `KannanTheorem.InBM_Sigma2P L`,
- `k + 3`: existential polynomial-length witness quantified over the complement of a
  `InBM_SigmaK (k + 2)` language on `pairPacket x u`. -/
def InBM_SigmaK : Nat → (Word → Bool) → Prop
  | 0, L => SATCertificate.InP L
  | 1, L => SATCertificate.InNP L
  | 2, L => KannanTheorem.InBM_Sigma2P L
  | k + 3, L =>
      ∃ (L' : Word → Bool) (c d : Nat),
        InBM_SigmaK (k + 2) L' ∧
        ∀ x : Word, L x = true ↔
          ∃ u : Word, u.length = c * (x.length + 1) ^ d ∧ L' (pairPacket x u) = false

/-- Uniform `BinaryMachine` Polynomial Hierarchy `PH = ⋃_k Σ_k^p`. -/
def InBM_PH (L : Word → Bool) : Prop :=
  ∃ k : Nat, InBM_SigmaK k L

/-! ### Immediate Structural Inclusions (Zero Machine Recompilation) -/

/-- Uniform inclusion `InBM_OM ⊆ InBM_OMIN`: ignoring obliviousness of `v_n` yields `OMIN`. -/
theorem inBM_OM_implies_inBM_OMIN {L : Word → Bool} (h : InBM_OM L) :
    InBM_OMIN L := by
  rcases h with ⟨p_D, p_T, cg, kg, cv, kv, cd, kd, ct, kt, hOM⟩
  refine ⟨p_D, p_T, cg, kg, cv, kv, cd, kd, ct, kt, fun n => ?_⟩
  obtain ⟨g, v, hg, hv, hspec⟩ := hOM n
  exact ⟨g, hg, fun x hx =>
    ⟨(hspec x hx).1, (hspec x hx).2.1, fun hLf => ⟨v, hv, (hspec x hx).2.2 hLf⟩⟩⟩

/-- Uniform inclusion `InBM_OM ⊆ InBM_O2P_Uniform`: the `OM` tester `p_T` directly witnesses
`O_2^p`. -/
theorem inBM_OM_implies_inBM_O2P_Uniform {L : Word → Bool} (h : InBM_OM L) :
    InBM_O2P_Uniform L := by
  rcases h with ⟨_, p_T, cg, kg, cv, kv, _, _, ct, kt, hOM⟩
  refine ⟨p_T, cg, kg, cv, kv, ct, kt, fun n => ?_⟩
  obtain ⟨g, v, hg, hv, hspec⟩ := hOM n; exact ⟨g, v, hg, hv, fun x hx => ⟨(hspec x hx).2.1, (hspec x hx).2.2⟩⟩

/-- Every total `InBM_ONP` language satisfies promise `InBM_prONP L (!L)`. -/
theorem inBM_ONP_implies_inBM_prONP {L : Word → Bool} (h : InBM_ONP L) :
    InBM_prONP L (fun x => !L x) := by
  rcases h with ⟨p, cw, kw, ct, kt, hONP⟩
  refine ⟨fun q ⟨h1, h2⟩ => by simp [h1] at h2, p, cw, kw, ct, kt, fun n => ?_⟩
  obtain ⟨w, hw, hspec⟩ := hONP n
  exact ⟨w, hw, fun x hx => ⟨(hspec x hx).1, fun hno =>
    (hspec x hx).2 (by simpa only [Bool.not_eq_true'] using hno)⟩⟩

end UniformBMClasses

/-! ## Section 2: Reusable `BinaryBlock` Subroutines, Circuit Evaluator, and `SAT` Self-Reducer -/

section CoreBinaryBlockGadgets

/-- Associativity helper for `encodeFields` concatenation with a trailing tape suffix. -/
theorem ef_app (xs ys : List Word) (tl : List Symbol) :
    encodeFields xs ++ (encodeFields ys ++ tl) = encodeFields (xs ++ ys) ++ tl := by
  rw [← List.append_assoc, ← encodeFields_append]

/-- Identity `flatMap` over singleton bit wrappers. -/
theorem flatMap_id_word (w : Word) : w.flatMap (fun b => [b]) = w := by
  induction w with
  | nil => rfl
  | cons b tl ih => simp only [List.flatMap_cons, List.singleton_append, ih]

/-- Constant-`true` `flatMap` produces `List.replicate w.length true`. -/
theorem flatMap_const_true_word (w : Word) :
    w.flatMap (fun _ => [true]) = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons _ tl ih =>
      simp only [List.flatMap_cons, List.singleton_append, ih, List.length_cons,
        ← List.replicate_succ]

/-- Constant-`false` `flatMap` produces `List.replicate w.length false`. -/
theorem flatMap_const_false_word (w : Word) :
    w.flatMap (fun _ => [false]) = List.replicate w.length false := by
  induction w with
  | nil => rfl
  | cons _ tl ih =>
      simp only [List.flatMap_cons, List.singleton_append, ih, List.length_cons,
        ← List.replicate_succ]

/-- Monotonicity helper `a ^ m ≤ a ^ n` for `1 ≤ a` and `m ≤ n`. -/
theorem pow_le_pow_mono {S a b : Nat} (hS : 1 ≤ S) (hab : a ≤ b) : S ^ a ≤ S ^ b :=
  Nat.pow_le_pow_right hS hab

/-- Bound a product `a * b ≤ c * S ^ 2` from linear bounds `a ≤ S` and `b ≤ c * S`. -/
theorem mul_le_mul_sq {a b c S : Nat} (ha : a ≤ S) (hb : b ≤ c * S) : a * b ≤ c * S ^ 2 := by
  calc a * b ≤ S * (c * S) := Nat.mul_le_mul ha hb
    _ = c * S ^ 2 := by rw [Nat.mul_left_comm, ← Nat.pow_two]

/-- Monotonicity helper `a ≤ a ^ k` for `1 ≤ a` and `1 ≤ k`. -/
theorem self_le_pow {S d : Nat} (hS : 1 ≤ S) (hd : 1 ≤ d) : S ≤ S ^ d := by
  simpa only [Nat.pow_one] using Nat.pow_le_pow_right hS hd

/-- Shift `k` consecutive `encodeFields` words left by one blank cell. -/
def shiftManyAcrossBlank : Nat → Block 1
  | 0 => Block.nop
  | k + 1 => shiftAcrossBlank.seq (acrossFields1 1 (shiftManyAcrossBlank k))

private theorem shiftManyAcrossBlank_exec {p : Program} :
    ∀ (k : Nat) (ws : List Word), ws.length = k →
      ∀ {base : Nat} {exits : Fin 1 → Nat},
        Installed (shiftManyAcrossBlank k) p base exits →
        ∀ (L R : List Symbol),
          ∃ t ≤ 8 * fieldsCost ws,
            Executes (step p) (entry (shiftManyAcrossBlank k) base exits, L, none,
                none :: (encodeFields ws ++ R))
              t (exits 0, L, none, encodeFields ws ++ (none :: R))
  | 0, [], _, _, exits, _, L, R =>
      ⟨0, Nat.zero_le _, by
        simpa only [shiftManyAcrossBlank, entry_nop, encodeFields, List.nil_append] using
          (Executes.refl (step := step p) (exits 0, L, none, none :: R))⟩
  | k + 1, w :: ws, hlen, base, exits, h, L, R => by
      have hws : ws.length = k := Nat.succ.inj hlen; unfold shiftManyAcrossBlank at h ⊢; have i1 := h.seq_left (Or.inl Nat.zero_lt_one); have i2 := h.seq_right
      have s1 := shiftAcrossBlank_exec i1 w L (encodeFields ws ++ R)
      rw [entry_seq, entry_of_pos (by simp [shiftAcrossBlank_len])]; rw [exits1_app] at s1
      obtain ⟨t2, R2, ht2, rfl, e2⟩ := acrossFields1_exists [w] i2
        (L := L) (R := none :: (encodeFields ws ++ R))
        (P := fun R' => R' = encodeFields ws ++ (none :: R))
        (Bnd := 8 * fieldsCost ws)
        (fun hi => by
          obtain ⟨ti, hti, exi⟩ := shiftManyAcrossBlank_exec k ws hws hi _ R
          exact ⟨ti, _, hti, rfl, exi⟩)
      have heq_in : w.map some ++ none :: none :: (encodeFields ws ++ R) =
          encodeFields [w] ++ (none :: (encodeFields ws ++ R)) := by
        simp [encodeFields, List.append_assoc]
      have heq_out : encodeFields [w] ++ (encodeFields ws ++ (none :: R)) =
          encodeFields (w :: ws) ++ (none :: R) := by
        simp [encodeFields, List.append_assoc]
      have heq_start : none :: (encodeFields (w :: ws) ++ R) =
          none :: (w.map some ++ none :: (encodeFields ws ++ R)) := by
        simp [encodeFields, List.append_assoc]
      rw [heq_in] at s1; rw [heq_out] at e2; rw [heq_start]
      have hcost : (6 * w.length + 6) + t2 ≤ 8 * fieldsCost (w :: ws) := by
        simp only [fieldsCost] at ht2 ⊢; omega
      exact ⟨(6 * w.length + 6) + t2, hcost, execComp s1 e2⟩

/-- Drop the leading field `u` from `encodeFields (u :: ws) ++ blanks M` when `ws.length = k`,
shifting all `k` trailing fields left cleanly and preserving `blanks`. -/
def dropFirstAt (k : Nat) : Block 1 :=
  (Block.loop
    (((Block.atom 2).seq (Block.branch3 (0, 1) (1, 3) (1, 3))).seq2
      (Block.nop.retarget (fun _ => (0 : Fin 2)))
      (((Block.atom 1).seq (shiftManyAcrossBlank (k + 1))).retarget (fun _ => (1 : Fin 2))))).seq
    ((shiftManyAcrossBlank k).seq (passJump (0 : Fin 1)))

/-- `dropFirstAt` has positive instruction length. -/
theorem dropFirstAt_len_pos (k : Nat) : 0 < (dropFirstAt k).len := by
  simp only [dropFirstAt, Block.seq_len, Block.loop_len, Block.seq2_len, Block.atom_len,
    Block.branch3_len, Block.retarget_len, Block.nop_len]
  omega

/-- Execution and quadratic time bound for `dropFirstAt`. -/
theorem dropFirstAt_exec {p : Program} (k : Nat) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (dropFirstAt k) p base exits) (u : Word) (ws : List Word)
    (hws : ws.length = k) (L : List Symbol) (M : Nat) :
    let S := u.length + fieldsCost ws + k + 10
    ∃ t M', t ≤ 25 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields (u :: ws) ++ blanks M)
        t (exits 0, L, none, encodeFields ws ++ blanks M') := by
  dsimp only; set S := u.length + fieldsCost ws + k + 10
  set body : Block 2 :=
    ((Block.atom 2).seq (Block.branch3 (0, 1) (1, 3) (1, 3))).seq2
      (Block.nop.retarget (fun _ => (0 : Fin 2)))
      (((Block.atom 1).seq (shiftManyAcrossBlank (k + 1))).retarget (fun _ => (1 : Fin 2)))
  have hbody_pos : 0 < body.len := by simp [body]
  have htail_pos : 0 < ((shiftManyAcrossBlank k).seq (passJump (0 : Fin 1))).len := by
    simp [Block.seq_len, passJump]
  have iL := (h.seq_left (Or.inl Nat.zero_lt_one)).loop hbody_pos; have iTail := h.seq_right; have iFinShift := iTail.seq_left (Or.inl Nat.zero_lt_one)
  have iFinJump := iTail.seq_right
  obtain ⟨hHead, _, hStep⟩ := iL.seq2_parts (Or.inl (by decide)) (Or.inl (by decide)); have ha_peek := hHead.seq_left (Or.inl (by decide))
  have hb_peek := hHead.seq_right; set stepCap := 10 * S
  have hloop : ∀ (u_cur : Word) (Mc : Nat), u_cur.length ≤ u.length →
      ∃ tl M', tl ≤ u_cur.length * stepCap + 2 ∧
        Executes (step p) (base, L, none, encodeFields (u_cur :: ws) ++ blanks Mc)
          tl (entry ((shiftManyAcrossBlank k).seq (passJump (0 : Fin 1))) (base + body.len) exits,
              L, none, none :: (encodeFields ws ++ blanks M')) := by
    intro u_cur
    induction u_cur with
    | nil =>
        intro Mc _
        have s1 := Block.atom_exec ha_peek
          (t := (L, none, none :: (encodeFields ws ++ blanks Mc)))
          (t' := right (L, none, none :: (encodeFields ws ++ blanks Mc))) rfl
        have s2 := Block.branch3_exec hb_peek
          (t := (none :: L, none, encodeFields ws ++ blanks Mc))
          (t' := left (none :: L, none, encodeFields ws ++ blanks Mc)) rfl
        rw [exits1_app, entry_of_pos (by simp [Block.branch3_len])] at s1
        have h2 : Executes (step p) (base, L, none, none :: (encodeFields ws ++ blanks Mc)) 2
            (entry ((shiftManyAcrossBlank k).seq (passJump (k := 1) 0)) (base + body.len) exits,
              L, none, none :: (encodeFields ws ++ blanks Mc)) := by
          have hex : ∀ b e, entry (Block.nop.retarget (fun _ => (0 : Fin 2))) b e = e 0 := fun _ _ => rfl
          simpa only [exits2_zero, exits1_app, hex, body, Block.loop_len, left, right, List.head?_cons,
            Option.getD_some, List.tail_cons] using execComp s1 s2
        exact ⟨2, Mc, by omega, by simpa only [encodeFields, List.map_nil, List.nil_append, List.cons_append] using h2⟩
    | cons b tl ih =>
        intro Mc hlen
        have s1 := Block.atom_exec ha_peek
          (t := (L, none, (b :: tl).map some ++ none :: (encodeFields ws ++ blanks Mc)))
          (t' := right (L, none, (b :: tl).map some ++ none :: (encodeFields ws ++ blanks Mc))) rfl
        have hact : action 3 (none :: L, some b, tl.map some ++ none :: (encodeFields ws ++ blanks Mc)) =
            some (none :: L, none, tl.map some ++ none :: (encodeFields ws ++ blanks Mc)) := rfl
        have s2 := Block.branch3_exec hb_peek
          (t := (none :: L, some b, tl.map some ++ none :: (encodeFields ws ++ blanks Mc)))
          (t' := (none :: L, none, tl.map some ++ none :: (encodeFields ws ++ blanks Mc)))
          (by cases b <;> exact hact)
        have hstep_inst := hStep.retarget; have iLeft := hstep_inst.seq_left (Or.inl Nat.zero_lt_one); have iSh := hstep_inst.seq_right
        have s3 := Block.atom_exec iLeft
          (t := (none :: L, none, tl.map some ++ none :: (encodeFields ws ++ blanks Mc)))
          (t' := left (none :: L, none, tl.map some ++ none :: (encodeFields ws ++ blanks Mc))) rfl
        obtain ⟨tsh, htsh, s4⟩ := shiftManyAcrossBlank_exec (k + 1) (tl :: ws)
          (by simp [hws]) iSh L (blanks Mc)
        have heq_sh_in : none :: (encodeFields (tl :: ws) ++ blanks Mc) =
            none :: (tl.map some ++ none :: (encodeFields ws ++ blanks Mc)) := by
          simp [encodeFields, List.append_assoc]
        have heq_sh_out : encodeFields (tl :: ws) ++ (none :: blanks Mc) =
            encodeFields (tl :: ws) ++ blanks (Mc + 1) := by
          simp [blanks, List.replicate_succ]
        rw [heq_sh_in, heq_sh_out] at s4
        have hpos_step : 0 < ((Block.atom 1).seq (shiftManyAcrossBlank (k + 1))).len := by
          simp [Block.seq_len, Block.atom_len]
        rw [exits1_app, entry_of_pos (by simp [Block.branch3_len])] at s1; have s2' : Executes (step p)
            (base + (Block.atom 2).len, none :: L, some b, tl.map some ++ none :: (encodeFields ws ++ blanks Mc))
            1
            (base + ((Block.atom 2).seq (Block.branch3 ((0 : Fin 2), 1) ((1 : Fin 2), 3) ((1 : Fin 2), 3))).len + (Block.nop.retarget (fun _ => (0 : Fin 2))).len,
              none :: L, none, tl.map some ++ none :: (encodeFields ws ++ blanks Mc)) := by
          cases b <;> (rw [exits2_one, entry_of_pos (by simp [Block.retarget_len, hpos_step])] at s2; exact s2)
        simp only [exits1_app, left, List.head?_cons, Option.getD_some, List.tail_cons] at s3; simp only [exits2_one] at s4
        have hstep_exec : Executes (step p) (base, L, none, encodeFields ((b :: tl) :: ws) ++ blanks Mc)
            (1 + (1 + (1 + tsh))) (base, L, none, encodeFields (tl :: ws) ++ blanks (Mc + 1)) := by
          have s1' : Executes (step p) (base, L, none, encodeFields ((b :: tl) :: ws) ++ blanks Mc) 1
              (base + (Block.atom 2).len, none :: L, some b, tl.map some ++ none :: (encodeFields ws ++ blanks Mc)) := by
            simpa only [encodeFields, List.map_cons, List.cons_append, List.append_assoc,
              right, List.head?_cons, Option.getD_some, List.tail_cons] using s1
          have s12 := execComp s1' s2'; have s34 : Executes (step p)
              (base + ((Block.atom 2).seq (Block.branch3 ((0 : Fin 2), 1) ((1 : Fin 2), 3) ((1 : Fin 2), 3))).len + (Block.nop.retarget (fun _ => (0 : Fin 2))).len,
                none :: L, none, tl.map some ++ none :: (encodeFields ws ++ blanks Mc))
              (1 + tsh) (base, L, none, encodeFields (tl :: ws) ++ blanks (Mc + 1)) :=
            execComp s3 s4
          simpa only [Nat.add_assoc] using execComp s12 s34
        obtain ⟨trest, M', htrest, erest⟩ := ih (Mc + 1) (by simp at hlen; omega)
        have htsh_le : 1 + (1 + (1 + tsh)) ≤ stepCap := by
          simp only [fieldsCost] at htsh; simp only [List.length_cons] at hlen; dsimp only [stepCap, S]; omega
        refine ⟨(1 + (1 + (1 + tsh))) + trest, M', ?_, execComp hstep_exec erest⟩
        rw [List.length_cons, Nat.succ_mul]; omega
  obtain ⟨tl, M1, htl, eloop⟩ := hloop u M (Nat.le_refl _); obtain ⟨tfin, htfin, efin⟩ := shiftManyAcrossBlank_exec k ws hws iFinShift L (blanks M1)
  have heq_f : encodeFields ws ++ (none :: blanks M1) = encodeFields ws ++ blanks (M1 + 1) := by
    simp [blanks, List.replicate_succ]
  rw [heq_f] at efin; rw [entry_seq] at eloop; rw [exits1_app, entry_of_pos (passJump_len_pos (0 : Fin 1))] at efin
  have ejump := passJump_exec iFinJump (L, none, encodeFields ws ++ blanks (M1 + 1)); have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow hS1 (by decide)
  have hmul : u.length * stepCap ≤ 10 * S ^ 2 := by
    calc u.length * stepCap ≤ S * (10 * S) := Nat.mul_le_mul (by dsimp only [S]; omega) (Nat.le_refl _)
      _ = 10 * S ^ 2 := by rw [Nat.mul_left_comm, ← Nat.pow_two]
  have hS_def : u.length + fieldsCost ws + k + 10 = S := rfl; have htot : tl + (tfin + 1) ≤ 25 * S ^ 2 := by omega
  have hefin_j : Executes (step p)
      (entry (shiftManyAcrossBlank k) (base + body.len)
        (exits1 (base + body.len + (shiftManyAcrossBlank k).len)),
        L, none, none :: (encodeFields ws ++ blanks M1))
      (tfin + 1) (exits 0, L, none, encodeFields ws ++ blanks (M1 + 1)) := by
    have h1 := execComp efin ejump; simpa only [body, Block.loop_len] using h1
  rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at eloop; exact ⟨tl + (tfin + 1), M1 + 1, htot, execComp eloop hefin_j⟩

attribute [irreducible] shiftManyAcrossBlank dropFirstAt

/-- Append `pairPacket a b = 1^{|a|} 0 ++ a ++ b` onto `encodeFields (pre ++ [a, b]) ++ blanks M`. -/
def packPairBlock (k_pre : Nat) : Block 1 :=
  (pushFieldIrred (k_pre + 2)).seq
    ((mapScanIrred k_pre 1 (fun _ => [true])).seq
      ((appendConstIrred (k_pre + 2) [false]).seq
        ((mapScanIrred k_pre 1 (fun b => [b])).seq
          (mapScanIrred (k_pre + 1) 0 (fun b => [b])))))

/-- `packPairBlock` has positive instruction length. -/
theorem packPairBlock_len_pos (k_pre : Nat) : 0 < (packPairBlock k_pre).len := by
  simp [packPairBlock, pushFieldIrred_len_pos]

/-- Execution and quadratic time bound for `packPairBlock`. -/
theorem packPairBlock_exec {p : Program} (pre : List Word) {k_pre : Nat}
    (hk : pre.length = k_pre) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (packPairBlock k_pre) p base exits) (a b : Word) (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + a.length + b.length + 10
    ∃ t M', t ≤ 80 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields (pre ++ [a, b]) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ [a, b, pairPacket a b]) ++ blanks M') := by
  subst hk; dsimp only; set S := fieldsCost pre + a.length + b.length + 10; unfold packPairBlock at h; have i1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have i2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one); have i4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i5 := h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec (pre ++ [a, b]) (by simp) i1 L M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec pre [b] (fun _ => [true]) a [] rfl rfl i2 L M1
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec (pre ++ [a, b]) (List.replicate a.length true) [false] (by simp) i3 L M2
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec pre [b] (fun bit => [bit]) a (OracleCircuit.unary a.length) rfl rfl i4 L M3
  obtain ⟨t5, M5, ht5, e5⟩ := mapScanIrred_exec (pre ++ [a]) [] (fun bit => [bit]) b (OracleCircuit.unary a.length ++ a) (by simp) rfl i5 L M4
  rw [List.nil_append, flatMap_const_true_word] at e2; rw [flatMap_id_word] at e4 e5
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1; rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e3; rw [exits1_app, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e4
  have h12 : encodeFields ((pre ++ [a, b]) ++ [[]]) ++ blanks M1 =
      encodeFields (pre ++ a :: ([b] ++ [[]])) ++ blanks M1 := by simp [List.append_assoc]
  have h23 : encodeFields (pre ++ a :: ([b] ++ [List.replicate a.length true])) ++ blanks M2 =
      encodeFields ((pre ++ [a, b]) ++ [List.replicate a.length true]) ++ blanks M2 := by simp [List.append_assoc]
  have h34 : encodeFields ((pre ++ [a, b]) ++ [List.replicate a.length true ++ [false]]) ++ blanks M3 =
      encodeFields (pre ++ a :: ([b] ++ [OracleCircuit.unary a.length])) ++ blanks M3 := by
    simp [OracleCircuit.unary, List.append_assoc]
  have h45 : encodeFields (pre ++ a :: ([b] ++ [OracleCircuit.unary a.length ++ a])) ++ blanks M4 =
      encodeFields ((pre ++ [a]) ++ b :: ([] ++ [OracleCircuit.unary a.length ++ a])) ++ blanks M4 := by
    simp [List.append_assoc]
  have h5f : encodeFields ((pre ++ [a]) ++ b :: ([] ++ [OracleCircuit.unary a.length ++ a ++ b])) ++ blanks M5 =
      encodeFields (pre ++ [a, b, pairPacket a b]) ++ blanks M5 := by
    simp [pairPacket, pairProof, OracleCircuit.unary, SATCertificate.unary, List.append_assoc]
  rw [h12] at e1; rw [h23] at e2; rw [h34] at e3; rw [h45] at e4; rw [h5f] at e5; have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow hS1 (by decide)
  have hb2 : t2 ≤ 12 * S ^ 2 := by
    simp only [fieldsCost_append, fieldsCost, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht2
    have hmul : (a.length + 1) * (2 * a.length + 2 * (b.length + 2) + 2 * (0 + a.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 10 * S ^ 2 :=
      mul_le_mul_sq (by dsimp only [S]; omega) (by dsimp only [S]; omega)
    have hpre : fieldsCost pre ≤ S := by dsimp only [S]; omega
    omega
  have hb4 : t4 ≤ 16 * S ^ 2 := by
    simp only [fieldsCost_append, fieldsCost, OracleCircuit.unary_length, List.length_singleton, max_self, Nat.add_zero] at ht4
    have hmul : (a.length + 1) * (2 * a.length + 2 * (b.length + 2) + 2 * (a.length + 1 + a.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 14 * S ^ 2 :=
      mul_le_mul_sq (by dsimp only [S]; omega) (by dsimp only [S]; omega)
    have hpre : fieldsCost pre ≤ S := by dsimp only [S]; omega
    omega
  have hb5 : t5 ≤ 18 * S ^ 2 := by
    simp only [fieldsCost_append, fieldsCost, List.length_append, OracleCircuit.unary_length, List.length_singleton, max_self, Nat.add_zero] at ht5
    have hmul : (b.length + 1) * (2 * b.length + 2 * 0 + 2 * (a.length + 1 + a.length + b.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 16 * S ^ 2 :=
      mul_le_mul_sq (by dsimp only [S]; omega) (by dsimp only [S]; omega)
    have hpre : fieldsCost pre + a.length + 2 ≤ S := by dsimp only [S]; omega
    omega
  have htot : t1 + (t2 + (t3 + (t4 + t5))) ≤ 80 * S ^ 2 := by
    simp only [fieldsCost_append, fieldsCost, List.length_replicate, List.length_singleton] at ht1 ht3; have hlin : t1 + t3 ≤ 10 * S := by dsimp only [S]; omega
    omega
  exact ⟨t1 + (t2 + (t3 + (t4 + t5))), M5, htot, execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))⟩

attribute [irreducible] packPairBlock

/-- Helper finishing `unpackPairRelocBlock` once `n ≤ tail.length` is verified on
`pre ++ [pkt, 1^n, tail, 1^n, 1^|tail|]`, producing `pre ++ [pkt, tail.take n, tail.drop n]`. -/
def unpackPairExtractBlock (k_pre : Nat) : Block 1 :=
  (wipeFieldsIrred (k_pre + 3) 2).seq
    ((pushFieldIrred (k_pre + 3)).seq
      ((acrossFields1_irred (k_pre + 1) takeFromAtUnary).seq
        ((pushFieldIrred (k_pre + 4)).seq
          ((mapScanIrred (k_pre + 1) 2 (fun _ => [true])).seq
            ((pushFieldIrred (k_pre + 5)).seq
              ((mapScanIrred (k_pre + 2) 2 (fun bit => [bit])).seq
                ((acrossFields1_irred (k_pre + 4) dropSelfAtUnary).seq
                  ((acrossFields1_irred (k_pre + 4) dropFirstField).seq
                    ((acrossFields1_irred (k_pre + 1) (dropFirstAt 3)).seq
                      (acrossFields1_irred (k_pre + 1) (dropFirstAt 2)))))))))))

private theorem unpackPairExtractBlock_len_pos (k_pre : Nat) : 0 < (unpackPairExtractBlock k_pre).len := by
  simp [unpackPairExtractBlock, wipeFieldsIrred_len_pos]

/-- Relocatable `tailAfterZero` block: given `encodeFields (src :: mid) ++ blanks M` at ANY
left tape `L` where `src = 1^n 0 ++ q`, appends `q` as a new trailing field. -/
def tailAfterZeroRelocBlock (k_mid : Nat) : Block 1 :=
  (pushFieldIrred (k_mid + 1)).seq
    ((streamTransduceWord tailAfterZeroStep k_mid).retarget (fun _ => (0 : Fin 1)))

private theorem tailAfterZeroRelocBlock_len_pos (k_mid : Nat) : 0 < (tailAfterZeroRelocBlock k_mid).len := by
  simp [tailAfterZeroRelocBlock, pushFieldIrred_len_pos]

private theorem foldl_tailAfterZero_aux : ∀ (n : Nat) (q acc : Word),
    (List.replicate n true ++ false :: q).foldl (streamFoldStep tailAfterZeroStep) (⟨0, by decide⟩, acc) =
      (⟨1, by decide⟩, acc ++ q)
  | 0, q, acc => by
      have h1 : ∀ (w a : Word), w.foldl (streamFoldStep tailAfterZeroStep) (⟨1, by decide⟩, a) = (⟨1, by decide⟩, a ++ w) := by
        intro w; induction w with
        | nil => intro a; simp
        | cons b tl ih => intro a; simpa [streamFoldStep, tailAfterZeroStep, List.append_assoc] using ih (a ++ [b])
      simpa [streamFoldStep, tailAfterZeroStep] using h1 q acc
  | n + 1, q, acc => by
      simpa [List.replicate_succ, streamFoldStep, tailAfterZeroStep] using foldl_tailAfterZero_aux n q acc

private theorem tailAfterZeroRelocBlock_exec {p : Program} (mid : List Word) {k_mid : Nat}
    (hmid : mid.length = k_mid) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (tailAfterZeroRelocBlock k_mid) p base exits)
    (n : Nat) (q : Word) (L : List Symbol) (M : Nat) :
    let src := List.replicate n true ++ false :: q
    let S := src.length + fieldsCost mid + 10
    ∃ t M', t ≤ 40 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields (src :: mid) ++ blanks M)
        t (exits 0, L, none, encodeFields (src :: (mid ++ [q])) ++ blanks M') := by
  subst hmid; dsimp only; set src := List.replicate n true ++ false :: q; set S := src.length + fieldsCost mid + 10; unfold tailAfterZeroRelocBlock at h
  have i1 := h.seq_left (Or.inl Nat.zero_lt_one); have i2 := h.seq_right.retarget
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec (src :: mid) (by simp) i1 L M; rw [exits1_app, entry_of_pos (by simp [Block.retarget_len, streamTransduceWord])] at e1
  have hmB : ∀ (s : Fin 2) (b : Bool), (tailAfterZeroStep s b).2.length ≤ 1 := by
    intro s b; unfold tailAfterZeroStep; split <;> try cases b <;> simp
  obtain ⟨t2, M2, ht2, e2⟩ := streamTransduceWord_exec (by decide) tailAfterZeroStep mid hmB i2 src [] L M1
  have hfold : (src.foldl (streamFoldStep tailAfterZeroStep) (⟨0, by decide⟩, [])).2 = q := by
    dsimp only [src]; rw [foldl_tailAfterZero_aux n q []]; rfl
  rw [hfold] at e2; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide)
  have htot : t1 + t2 ≤ 40 * S ^ 2 := by
    simp only [fieldsCost, List.length_nil] at ht1 ht2
    have hmul : (src.length + 1) * (2 * src.length + 2 * fieldsCost mid + 2 * (0 + src.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 10 * S ^ 2 :=
      mul_le_mul_sq (by dsimp only [S]; omega) (by dsimp only [S]; omega)
    have ht1' : t1 ≤ 4 * S := by dsimp only [S]; omega
    omega
  exact ⟨t1 + t2, M2, htot, by simpa only [List.cons_append, List.nil_append] using execComp e1 e2⟩

attribute [irreducible] tailAfterZeroRelocBlock

/-- Corrected relocatable `pairPacket` unpacker leaving `pre ++ [pkt, a, b]` on exit `1`
and `pre ++ [pkt]` on exit `0`. -/
def unpackPairRelocBlock (k_pre : Nat) : Block 2 :=
  (acrossFields2_irred k_pre headerGenBlock).seq2
    ((wipeFieldsIrred (k_pre + 1) 1).retarget (fun _ => 0))
    ((acrossFields1_irred k_pre (tailAfterZeroRelocBlock 1)).seq
      ((pushFieldIrred (k_pre + 3)).seq
        ((mapScanIrred (k_pre + 1) 1 (fun _ => [true])).seq
          ((pushFieldIrred (k_pre + 4)).seq
            ((mapScanIrred (k_pre + 2) 1 (fun _ => [true])).seq
              (seq3 (acrossFields3_irred (k_pre + 3) unaryCompareBlock)
                ((unpackPairExtractBlock k_pre).retarget (fun _ => 1))
                ((unpackPairExtractBlock k_pre).retarget (fun _ => 1))
                ((wipeFieldsIrred (k_pre + 1) 4).retarget (fun _ => 0))))))))

/-- `unpackPairRelocBlock` has positive instruction length. -/
theorem unpackPairRelocBlock_len_pos (k_pre : Nat) : 0 < (unpackPairRelocBlock k_pre).len := by
  simp [unpackPairRelocBlock, acrossFields2_irred_len_pos]

private theorem unpackPairExtractBlock_exec {p : Program} (pre : List Word) {k_pre : Nat}
    (hk : pre.length = k_pre) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (unpackPairExtractBlock k_pre) p base exits)
    (pkt tail : Word) (n : Nat) (hn : n ≤ tail.length) (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + pkt.length + tail.length + 10
    ∃ t M', t ≤ 2200 * S ^ 3 ∧
      Executes (step p) (base, L, none,
          encodeFields (pre ++ [pkt, List.replicate n true, tail, List.replicate n true,
            List.replicate tail.length true]) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ [pkt, tail.take n, tail.drop n]) ++ blanks M') := by
  subst hk; dsimp only; set S := fieldsCost pre + pkt.length + tail.length + 10; set un := List.replicate n true; have hun_len : un.length = n := List.length_replicate
  unfold unpackPairExtractBlock at h
  have i1 := h.seq_left (Or.inl Nat.zero_lt_one); have i2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one); have i4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i9 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i10 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i11 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  -- Step 1: wipe the two comparison copies
  obtain ⟨t1, M1, ht1, e1⟩ := wipeFieldsIrred_exec (pre ++ [pkt, un, tail]) [un, List.replicate tail.length true] (by simp) rfl i1 L M
  -- Step 2: push empty field for `tail.take n`
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec (pre ++ [pkt, un, tail]) (by simp) i2 L M1
  -- Step 3: `takeFromAtUnary` computes `tail.take n`
  have hpre1 : (pre ++ [pkt]).length = pre.length + 1 := by simp
  obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields1_irred_exec (pre ++ [pkt]) (hpre1.symm ▸ i3)
    (L := L) (R := encodeFields [un, tail, []] ++ blanks M2)
    (P := fun R => ∃ M3, R = encodeFields [un, tail, tail.take n] ++ blanks M3)
    (Bnd := 80 * (n + tail.length + 10) ^ 3)
    (fun hi => by
      obtain ⟨ta, Ma, hta, exa⟩ := takeFromAtUnary_exec hi n tail _ M2
      exact ⟨ta, _, hta, ⟨Ma, rfl⟩, by rwa [entry_of_pos takeFromAtUnary_len_pos]⟩)
  -- Step 4-5: copy `un` to end
  obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec (pre ++ [pkt, un, tail, tail.take n]) (by simp) i4 L M3
  obtain ⟨t5, M5, ht5, e5⟩ := mapScanIrred_exec (pre ++ [pkt]) [tail, tail.take n] (fun _ => [true]) un [] (by simp) rfl i5 L M4
  rw [List.nil_append, flatMap_const_true_word, hun_len] at e5
  -- Step 6-7: copy `tail` to end
  obtain ⟨t6, M6, ht6, e6⟩ := pushFieldIrred_exec (pre ++ [pkt, un, tail, tail.take n, un]) (by simp) i6 L M5
  obtain ⟨t7, M7, ht7, e7⟩ := mapScanIrred_exec (pre ++ [pkt, un]) [tail.take n, un] (fun bit => [bit]) tail [] (by simp) rfl i7 L M6
  rw [List.nil_append, flatMap_id_word] at e7
  -- Step 8: `dropSelfAtUnary` computes `tail.drop n`
  have hpre4 : (pre ++ [pkt, un, tail, tail.take n]).length = pre.length + 4 := by simp
  obtain ⟨t8, R8, ht8, ⟨M8, rfl⟩, e8⟩ := acrossFields1_irred_exec (pre ++ [pkt, un, tail, tail.take n]) (hpre4.symm ▸ i8)
    (L := L) (R := encodeFields [un, tail] ++ blanks M7)
    (P := fun R => ∃ M8, R = encodeFields [un, tail.drop n] ++ blanks M8)
    (Bnd := 60 * (n + tail.length + 10) ^ 3)
    (fun hi => by
      obtain ⟨td, Md, htd, exd⟩ := dropSelfAtUnary_exec hi n tail _ M7
      exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos dropSelfAtUnary_len_pos]⟩)
  -- Step 9: drop copy of `un` before `tail.drop n`
  obtain ⟨t9, R9, ht9, ⟨M9, rfl⟩, e9⟩ := acrossFields1_irred_exec (pre ++ [pkt, un, tail, tail.take n]) (hpre4.symm ▸ i9)
    (L := L) (R := encodeFields [un, tail.drop n] ++ blanks M8)
    (P := fun R => ∃ M9, R = encodeFields [tail.drop n] ++ blanks M9)
    (Bnd := (un.length + 2) * (8 * un.length + 6 * (tail.drop n).length + 24))
    (fun hi => by
      obtain ⟨td, Md, htd, exd⟩ := dropFirstField_exec hi un (tail.drop n) _ M8
      exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (by simp [dropFirstField, shiftAcrossBlank])]⟩)
  -- Step 10: drop `un` before `[tail, tail.take n, tail.drop n]`
  obtain ⟨t10, R10, ht10, ⟨M10, rfl⟩, e10⟩ := acrossFields1_irred_exec (pre ++ [pkt]) (hpre1.symm ▸ i10)
    (L := L) (R := encodeFields [un, tail, tail.take n, tail.drop n] ++ blanks M9)
    (P := fun R => ∃ M10, R = encodeFields [tail, tail.take n, tail.drop n] ++ blanks M10)
    (Bnd := 25 * (un.length + fieldsCost [tail, tail.take n, tail.drop n] + 3 + 10) ^ 2)
    (fun hi => by
      obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 3 hi un [tail, tail.take n, tail.drop n] rfl _ M9
      exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 3)]⟩)
  -- Step 11: drop `tail` before `[tail.take n, tail.drop n]`
  obtain ⟨t11, R11, ht11, ⟨M11, rfl⟩, e11⟩ := acrossFields1_irred_exec (pre ++ [pkt]) (hpre1.symm ▸ i11)
    (L := L) (R := encodeFields [tail, tail.take n, tail.drop n] ++ blanks M10)
    (P := fun R => ∃ M11, R = encodeFields [tail.take n, tail.drop n] ++ blanks M11)
    (Bnd := 25 * (tail.length + fieldsCost [tail.take n, tail.drop n] + 2 + 10) ^ 2)
    (fun hi => by
      obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 2 hi tail [tail.take n, tail.drop n] rfl _ M10
      exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 2)]⟩)
  -- Connect all 11 segments
  rw [hpre1] at e3 e10 e11; rw [hpre4] at e8 e9; rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e3; rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e5; rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e6
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e7
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e8; rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e9
  rw [exits1_app, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e10
  have he1 : encodeFields ((pre ++ [pkt, un, tail]) ++ [un, List.replicate tail.length true]) ++ blanks M =
      encodeFields (pre ++ [pkt, un, tail, un, List.replicate tail.length true]) ++ blanks M := by simp [List.append_assoc]
  have he2 : encodeFields ((pre ++ [pkt, un, tail]) ++ [[]]) ++ blanks M2 =
      encodeFields (pre ++ [pkt]) ++ (encodeFields [un, tail, []] ++ blanks M2) := by
    rw [ef_app]; simp [List.append_assoc]
  have he3 : encodeFields (pre ++ [pkt]) ++ (encodeFields [un, tail, tail.take n] ++ blanks M3) =
      encodeFields (pre ++ [pkt, un, tail, tail.take n]) ++ blanks M3 := by
    rw [ef_app]; simp [List.append_assoc]
  have he4 : encodeFields ((pre ++ [pkt, un, tail, tail.take n]) ++ [[]]) ++ blanks M4 =
      encodeFields ((pre ++ [pkt]) ++ un :: ([tail, tail.take n] ++ [[]])) ++ blanks M4 := by simp [List.append_assoc]
  have he5 : encodeFields ((pre ++ [pkt]) ++ un :: ([tail, tail.take n] ++ [un])) ++ blanks M5 =
      encodeFields (pre ++ [pkt, un, tail, tail.take n, un]) ++ blanks M5 := by simp [List.append_assoc]
  have he6 : encodeFields ((pre ++ [pkt, un, tail, tail.take n, un]) ++ [[]]) ++ blanks M6 =
      encodeFields ((pre ++ [pkt, un]) ++ tail :: ([tail.take n, un] ++ [[]])) ++ blanks M6 := by simp [List.append_assoc]
  have he7 : encodeFields ((pre ++ [pkt, un]) ++ tail :: ([tail.take n, un] ++ [tail])) ++ blanks M7 =
      encodeFields (pre ++ [pkt, un, tail, tail.take n]) ++ (encodeFields [un, tail] ++ blanks M7) := by
    rw [ef_app]; simp [List.append_assoc]
  have he9 : encodeFields (pre ++ [pkt, un, tail, tail.take n]) ++ (encodeFields [tail.drop n] ++ blanks M9) =
      encodeFields (pre ++ [pkt]) ++ (encodeFields [un, tail, tail.take n, tail.drop n] ++ blanks M9) := by
    rw [ef_app, ef_app]; simp [List.append_assoc]
  have he11 : encodeFields (pre ++ [pkt]) ++ (encodeFields [tail.take n, tail.drop n] ++ blanks M11) =
      encodeFields (pre ++ [pkt, tail.take n, tail.drop n]) ++ blanks M11 := by
    rw [ef_app]; simp [List.append_assoc]
  rw [he1] at e1; rw [he2] at e2; rw [he3] at e3; rw [he4] at e4; rw [he5] at e5; rw [he6] at e6; rw [he7] at e7; rw [he9] at e9; rw [he11] at e11
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide); have hS_cu : S ≤ S ^ 3 := self_le_pow (by omega) (by decide)
  have hS2_cu : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide)
  have htk : (tail.take n).length ≤ tail.length := List.length_take_le' n tail; have hdr : (tail.drop n).length ≤ tail.length := by simp
  -- Bound all 11 step counts cleanly by `2200 * S ^ 3`
  have hpreS : fieldsCost pre + pkt.length + tail.length + 10 = S := rfl
  have hb3 : t3 ≤ 650 * S ^ 3 := by
    have h2 : (n + tail.length + 10) ^ 3 ≤ (2 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3; rw [Nat.mul_pow] at h2
    simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at ht3; omega
  have hb8 : t8 ≤ 500 * S ^ 3 := by
    have h2 : (n + tail.length + 10) ^ 3 ≤ (2 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3; rw [Nat.mul_pow] at h2
    simp only [fieldsCost_append, fieldsCost, hun_len, Nat.add_zero] at ht8; omega
  have hb5 : t5 ≤ 30 * S ^ 2 := by
    simp only [fieldsCost_append, fieldsCost, hun_len, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht5
    have hmul : (n + 1) * (2 * n + 2 * (tail.length + 2 + ((tail.take n).length + 2)) + 2 * (0 + n * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 20 * S ^ 2 :=
      mul_le_mul_sq (by omega) (by omega)
    omega
  have hb7 : t7 ≤ 30 * S ^ 2 := by
    simp only [fieldsCost_append, fieldsCost, hun_len, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht7
    have hmul : (tail.length + 1) * (2 * tail.length + 2 * ((tail.take n).length + 2 + (n + 2)) + 2 * (0 + tail.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 20 * S ^ 2 :=
      mul_le_mul_sq (by omega) (by omega)
    omega
  have hb9 : t9 ≤ 30 * S ^ 2 := by
    simp only [fieldsCost_append, fieldsCost, hun_len, Nat.add_zero] at ht9
    have hmul : (n + 2) * (8 * n + 6 * (tail.drop n).length + 24) ≤ 20 * S ^ 2 := mul_le_mul_sq (by omega) (by omega)
    omega
  have hb10 : t10 ≤ 450 * S ^ 2 := by
    simp only [fieldsCost_append, fieldsCost, hun_len] at ht10
    have hsq : (n + (tail.length + 2 + ((tail.take n).length + 2 + ((tail.drop n).length + 2 + 0))) + 3 + 10) ^ 2 ≤ (4 * S) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    rw [Nat.mul_pow] at hsq; omega
  have hb11 : t11 ≤ 300 * S ^ 2 := by
    simp only [fieldsCost_append, fieldsCost] at ht11
    have hsq : (tail.length + ((tail.take n).length + 2 + ((tail.drop n).length + 2 + 0)) + 2 + 10) ^ 2 ≤ (3 * S) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    rw [Nat.mul_pow] at hsq; omega
  have hb_lin : t1 + t2 + t4 + t6 ≤ 60 * S := by
    simp only [fieldsCost_append, fieldsCost, hun_len, List.length_replicate, List.length_nil] at ht1 ht2 ht4 ht6; omega
  have htot : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + t11))))))))) ≤ 2200 * S ^ 3 := by
    omega
  exact ⟨_, M11, htot, execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5
    (execComp e6 (execComp e7 (execComp e8 (execComp e9 (execComp e10 e11)))))))))⟩

/-- Execution and cubic time bound for `unpackPairRelocBlock`. -/
theorem unpackPairRelocBlock_exec {p : Program} (pre : List Word) {k_pre : Nat}
    (hk : pre.length = k_pre) {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (unpackPairRelocBlock k_pre) p base exits) (pkt : Word) (M : Nat) :
    let S := fieldsCost pre + pkt.length + 10
    match unpackPairProof pkt with
    | none =>
        ∃ t M', t ≤ 20000 * S ^ 3 ∧
          Executes (step p) (base, [], none, encodeFields (pre ++ [pkt]) ++ blanks M)
            t (exits 0, [], none, encodeFields (pre ++ [pkt]) ++ blanks M')
    | some (a, b) =>
        pkt = pairPacket a b ∧
        ∃ t M', t ≤ 20000 * S ^ 3 ∧
          Executes (step p) (base, [], none, encodeFields (pre ++ [pkt]) ++ blanks M)
            t (exits 1, [], none, encodeFields (pre ++ [pkt, a, b]) ++ blanks M') := by
  subst hk; dsimp only; set S := fieldsCost pre + pkt.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide); have hS2_cu : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide); unfold unpackPairRelocBlock at h
  obtain ⟨iHdr, iBad0, iRest⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  cases hp : SATCertificate.parseUnary pkt with
  | none =>
      simp only [unpackPairProof, hp, bind, Option.bind_none]
      obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields2_irred_exec pre iHdr
        (L := []) (R := encodeFields [pkt] ++ blanks M)
        (P := fun R => ∃ M1, R = encodeFields [pkt, List.replicate pkt.length true] ++ blanks M1)
        (Bnd := 40 * (pkt.length + 10) ^ 2) (ei := 0)
        (fun hi => by
          have hh := headerGenBlock_exec hi pkt (leftStack pre []) M; rw [hp] at hh; obtain ⟨tf, M1, htf, hex⟩ := hh
          exact ⟨tf, _, htf, ⟨M1, rfl⟩, hex⟩)
      rw [exits2_zero, entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := wipeFieldsIrred_exec (pre ++ [pkt]) [List.replicate pkt.length true] (by simp) rfl iBad0.retarget [] M1
      simp only [ef_app, List.append_assoc, List.cons_append, List.nil_append] at e1 e2
      have htot : t1 + t2 ≤ 20000 * S ^ 3 := by
        simp only [fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero] at ht1 ht2
        have hsq : (pkt.length + 10) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by dsimp only [S]; omega) 2; have hpre : fieldsCost pre + pkt.length + 10 = S := rfl; omega
      exact ⟨t1 + t2, M2, htot, execComp e1 e2⟩
  | some nq =>
      rcases nq with ⟨n, q⟩
      obtain ⟨t1, R1, ht1, ⟨hpkt, M1, rfl⟩, e1⟩ := acrossFields2_irred_exec pre iHdr
        (L := []) (R := encodeFields [pkt] ++ blanks M)
        (P := fun R => pkt = List.replicate n true ++ false :: q ∧
          ∃ M1, R = encodeFields [pkt, List.replicate n true] ++ blanks M1)
        (Bnd := 40 * (pkt.length + 10) ^ 2) (ei := 1)
        (fun hi => by
          have hh := headerGenBlock_exec hi pkt (leftStack pre []) M; rw [hp] at hh; obtain ⟨hpkt, tf, M1, htf, hex⟩ := hh
          exact ⟨tf, _, htf, ⟨hpkt, M1, rfl⟩, hex⟩)
      have hnq_len : n + q.length + 1 = pkt.length := by
        rw [hpkt]; simp [List.length_append, List.length_replicate]; omega
      rw [exits2_one, entry_of_pos (by simp [Block.seq_len, acrossFields1_irred_len_pos])] at e1; have iTail := iRest.seq_left (Or.inl (by decide))
      have iP3 := iRest.seq_right.seq_left (Or.inl (by decide)); have iM1 := iRest.seq_right.seq_right.seq_left (Or.inl (by decide))
      have iP4 := iRest.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
      have iM2 := iRest.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
      obtain ⟨iCmp, iC0, iC1, iC2⟩ := SATUniversalSearch.seq3_parts
        iRest.seq_right.seq_right.seq_right.seq_right.seq_right
        (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
      -- Run `tailAfterZeroRelocBlock 1` at `pre`
      obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields1_irred_exec pre iTail
        (L := []) (R := encodeFields [pkt, List.replicate n true] ++ blanks M1)
        (P := fun R => ∃ M2, R = encodeFields [pkt, List.replicate n true, q] ++ blanks M2)
        (Bnd := 40 * (pkt.length + fieldsCost [List.replicate n true] + 10) ^ 2)
        (fun hi => by
          have ht := tailAfterZeroRelocBlock_exec [List.replicate n true] rfl hi n q (leftStack pre []) M1; rw [← hpkt] at ht; obtain ⟨tt, Mt, htt, ext⟩ := ht
          exact ⟨tt, _, htt, ⟨Mt, rfl⟩, by rwa [entry_of_pos (tailAfterZeroRelocBlock_len_pos 1)]⟩)
      -- Push copies of `1^n` and `1^|q|`
      obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec (pre ++ [pkt, List.replicate n true, q]) (by simp) iP3 [] M2
      obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec (pre ++ [pkt]) [q] (fun _ => [true]) (List.replicate n true) [] (by simp) rfl iM1 [] M3
      rw [List.nil_append, flatMap_const_true_word, List.length_replicate] at e4
      obtain ⟨t5, M5, ht5, e5⟩ := pushFieldIrred_exec (pre ++ [pkt, List.replicate n true, q, List.replicate n true]) (by simp) iP4 [] M4
      obtain ⟨t6, M6, ht6, e6⟩ := mapScanIrred_exec (pre ++ [pkt, List.replicate n true]) [List.replicate n true] (fun _ => [true]) q [] (by simp) rfl iM2 [] M5
      rw [List.nil_append, flatMap_const_true_word] at e6
      -- Compare `1^n` vs `1^|q|`
      have hpre3 : (pre ++ [pkt, List.replicate n true, q]).length = pre.length + 3 := by simp
      obtain ⟨t7, ht7, e7⟩ := acrossFields3_irred_exec (pre ++ [pkt, List.replicate n true, q]) (hpre3.symm ▸ iCmp)
        (L := []) (R := encodeFields [List.replicate n true, List.replicate q.length true] ++ blanks M6)
        (R' := encodeFields [List.replicate n true, List.replicate q.length true] ++ blanks M6)
        (Bnd := 4 * (n + q.length + 2) ^ 2 + 1)
        (ei := cmpExit n q.length)
        (fun hi => by
          obtain ⟨tc, htc, exc⟩ := unaryCompareBlock_exec hi n q.length _ (blanks M6)
          exact ⟨tc, htc, exc⟩)
      rw [hpre3] at e7; rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e2
      rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e3; rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e4
      rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e5; rw [exits1_app, entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e6
      have he23 : encodeFields pre ++ (encodeFields [pkt, List.replicate n true, q] ++ blanks M2) =
          encodeFields (pre ++ [pkt, List.replicate n true, q]) ++ blanks M2 := ef_app _ _ _
      have he34 : encodeFields ((pre ++ [pkt, List.replicate n true, q]) ++ [[]]) ++ blanks M3 =
          encodeFields ((pre ++ [pkt]) ++ List.replicate n true :: ([q] ++ [[]])) ++ blanks M3 := by simp [List.append_assoc]
      have he45 : encodeFields ((pre ++ [pkt]) ++ List.replicate n true :: ([q] ++ [List.replicate n true])) ++ blanks M4 =
          encodeFields (pre ++ [pkt, List.replicate n true, q, List.replicate n true]) ++ blanks M4 := by simp [List.append_assoc]
      have he56 : encodeFields ((pre ++ [pkt, List.replicate n true, q, List.replicate n true]) ++ [[]]) ++ blanks M5 =
          encodeFields ((pre ++ [pkt, List.replicate n true]) ++ q :: ([List.replicate n true] ++ [[]])) ++ blanks M5 := by simp [List.append_assoc]
      have he67 : encodeFields ((pre ++ [pkt, List.replicate n true]) ++ q :: ([List.replicate n true] ++ [List.replicate q.length true])) ++ blanks M6 =
          encodeFields (pre ++ [pkt, List.replicate n true, q]) ++ (encodeFields [List.replicate n true, List.replicate q.length true] ++ blanks M6) := by
        rw [ef_app]; simp [List.append_assoc]
      rw [he23] at e2; rw [he34] at e3; rw [he45] at e4; rw [he56] at e5; rw [he67] at e6
      have e_pre := execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 e7))))); have hS_def : fieldsCost pre + pkt.length + 10 = S := rfl
      have ht_pre : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) ≤ 600 * S ^ 2 := by
        simp only [fieldsCost_append, fieldsCost, List.length_replicate, List.length_nil,
          List.length_singleton, max_self, Nat.add_zero] at ht1 ht2 ht3 ht4 ht5 ht6 ht7
        have h1 : (pkt.length + 10) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : (pkt.length + (n + 2) + 10) ^ 2 ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2; rw [Nat.mul_pow] at h2
        have h4 : (n + 1) * (2 * n + 2 * (q.length + 2) + 2 * (0 + n * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 12 * S ^ 2 := mul_le_mul_sq (by omega) (by omega)
        have h6 : (q.length + 1) * (2 * q.length + 2 * (n + 2) + 2 * (0 + q.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 12 * S ^ 2 := mul_le_mul_sq (by omega) (by omega)
        have h7 : (n + q.length + 2) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
      by_cases hle : n ≤ q.length
      · have hpair : pkt = pairPacket (q.take n) (q.drop n) := by
          simp only [pairPacket, pairProof, SATCertificate.unary, List.length_take_of_le hle,
            List.append_assoc, List.cons_append, List.take_append_drop]
          exact hpkt
        simp only [unpackPairProof, hp, bind, Option.bind_some, hle, ↓reduceIte]
        have hS8 : (fieldsCost pre + pkt.length + q.length + 10) ^ 3 ≤ 8 * S ^ 3 := by
          have h := Nat.pow_le_pow_left (by omega : fieldsCost pre + pkt.length + q.length + 10 ≤ 2 * S) 3
          rwa [Nat.mul_pow] at h
        by_cases hlt : n < q.length
        · have hc : cmpExit n q.length = 0 := by simp [cmpExit, hlt]
          rw [hc, exits3_zero, entry_of_pos (by simp [Block.retarget_len, unpackPairExtractBlock_len_pos])] at e_pre
          obtain ⟨t8, M8, ht8, e8⟩ := unpackPairExtractBlock_exec pre rfl iC0.retarget pkt q n hle [] M6
          exact ⟨hpair, t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) + t8, M8, by omega,
            execComp (by simpa only [ef_app, List.append_assoc, List.cons_append, List.nil_append] using e_pre)
              (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e8)⟩
        · have heq : n = q.length := by omega
          have hc : cmpExit n q.length = 1 := by simp [cmpExit, hlt, heq]
          rw [hc, exits3_one, entry_of_pos (by simp [Block.retarget_len, unpackPairExtractBlock_len_pos])] at e_pre
          obtain ⟨t8, M8, ht8, e8⟩ := unpackPairExtractBlock_exec pre rfl iC1.retarget pkt q n hle [] M6
          exact ⟨hpair, t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) + t8, M8, by omega,
            execComp (by simpa only [ef_app, List.append_assoc, List.cons_append, List.nil_append] using e_pre)
              (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e8)⟩
      · have hgt : q.length < n := by omega
        have hc : cmpExit n q.length = 2 := by
          simp [cmpExit, show ¬ n < q.length by omega, show n ≠ q.length by omega]
        simp only [unpackPairProof, hp, bind, Option.bind_some, hle, ↓reduceIte]
        rw [hc, exits3_two, entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_pre
        obtain ⟨t8, M8, ht8, e8⟩ := wipeFieldsIrred_exec (pre ++ [pkt])
          [List.replicate n true, q, List.replicate n true, List.replicate q.length true]
          (by simp) rfl iC2.retarget [] M6
        have htot : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) + t8 ≤ 20000 * S ^ 3 := by
          simp only [fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero] at ht8; omega
        exact ⟨_, M8, htot, execComp (by simpa only [ef_app, List.append_assoc, List.cons_append, List.nil_append] using e_pre)
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e8)⟩

attribute [irreducible] unpackPairExtractBlock unpackPairRelocBlock

/-! ### Reusable Universal Program-Call Block (`callProgWithLenBlock`, `callProgAtBlock`) -/

/-- Step-cost coefficient for `callProgWithLenBlock`. -/
def callProgCost (e c k : Nat) : Nat :=
  10 ^ 12 * 10 ^ 10 * (e + c + 4) ^ 10 + pushPolyUnaryCost c k * 3 ^ (2 * k + 4) +
    5000 * (e + c + 4) ^ 2

/-- Simulate `BinaryMachine.evalCode e q (c * (lenSrc.length + 1) ^ k)` on
`encodeFields (pre ++ [q]) ++ blanks M` where `pre = preL ++ lenSrc :: preR`
(`preL.length = idx_len`, `preR.length = k_mid_len`, `pre.length = k_pre`),
preserving `pre ++ [q]` intact and wiping all scratch fields.
Exits `1` iff `evalCode e q t = some true`, else `0`. -/
def callProgWithLenBlock (e c k idx_len k_mid_len k_pre : Nat) : Block 2 :=
  (pushPolyUnaryBlock c k idx_len (k_mid_len + 1)).seq
    ((pushFieldIrred (k_pre + 2)).seq
      ((appendConstIrred (k_pre + 2) (List.replicate e true)).seq
        ((mapScanIrred (k_pre + 1) 0 (fun _ => [true])).seq
          ((pushFieldIrred (k_pre + 3)).seq
            ((appendConstIrred (k_pre + 3) (List.replicate e true)).seq
              ((pushFieldIrred (k_pre + 4)).seq
                ((mapScanIrred (k_pre + 1) 2 (fun _ => [true])).seq
                  ((pushFieldIrred (k_pre + 5)).seq
                    ((mapScanIrred k_pre 4 (fun b => [b])).seq
                      ((acrossFields2_irred (k_pre + 2) (simCallBlock 0 0 0)).seq2
                        ((wipeFieldsIrred (k_pre + 1) 5).retarget (fun _ => (0 : Fin 2)))
                        ((wipeFieldsIrred (k_pre + 1) 5).retarget (fun _ => (1 : Fin 2)))))))))))))

/-- `callProgWithLenBlock` has positive instruction length. -/
theorem callProgWithLenBlock_len_pos (e c k idx_len k_mid_len k_pre : Nat) :
    0 < (callProgWithLenBlock e c k idx_len k_mid_len k_pre).len := by
  simp [callProgWithLenBlock, pushPolyUnaryBlock_len_pos]

/-- Execution and polynomial time bound for `callProgWithLenBlock`. -/
theorem callProgWithLenBlock_exec {p : Program} (e c k : Nat)
    (preL preR : List Word) (lenSrc q : Word) {idx_len k_mid_len k_pre : Nat}
    (hL : preL.length = idx_len) (hR : preR.length = k_mid_len)
    (hpre : (preL ++ lenSrc :: preR).length = k_pre)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (callProgWithLenBlock e c k idx_len k_mid_len k_pre) p base exits) (M : Nat) :
    let pre := preL ++ lenSrc :: preR
    let t_sim := c * (lenSrc.length + 1) ^ k
    let ans := decide (BinaryMachine.evalCode e q t_sim = some true)
    let S := fieldsCost pre + q.length + 10
    ∃ tf M', tf ≤ callProgCost e c k * S ^ (10 * k + 14) ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [q]) ++ blanks M)
        tf (exits (if ans then 1 else 0), [], none, encodeFields (pre ++ [q]) ++ blanks M') := by
  subst hL; subst hR; subst hpre; dsimp only; set pre := preL ++ lenSrc :: preR; set t_sim := c * (lenSrc.length + 1) ^ k
  set ans := decide (BinaryMachine.evalCode e q t_sim = some true); set S := fieldsCost pre + q.length + 10; set u_t := List.replicate t_sim true
  set u_e := List.replicate e true; set u_s := List.replicate (e + t_sim) true
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hk_mid : (preR ++ [q]).length = preR.length + 1 := by simp
  have hpre_q : preL ++ lenSrc :: (preR ++ [q]) = pre ++ [q] := by simp [pre, List.append_assoc]
  unfold callProgWithLenBlock at h; have i1 := h.seq_left (Or.inl (by decide)); have i2 := h.seq_right.seq_left (Or.inl (by decide))
  have i3 := h.seq_right.seq_right.seq_left (Or.inl (by decide)); have i4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have i5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have i8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have i9 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have i10 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨iSim, iW0, iW1⟩ :=
    h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq2_parts
      (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := pushPolyUnaryBlock_exec c k preL (preR ++ [q]) lenSrc rfl hk_mid i1 M; rw [hpre_q] at e1 ht1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec (pre ++ [q, u_t]) (by simp) i2 [] M1
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec (pre ++ [q, u_t]) [] u_e (by simp) i3 [] M2
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec (pre ++ [q]) [] (fun _ => [true]) u_t u_e (by simp) rfl i4 [] M3
  have hue_ut : u_e ++ u_t.flatMap (fun _ => [true]) = u_s := by
    rw [flatMap_const_true_word, List.length_replicate, ← List.replicate_add]
  rw [List.nil_append] at e3; rw [hue_ut] at e4; obtain ⟨t5, M5, ht5, e5⟩ := pushFieldIrred_exec (pre ++ [q, u_t, u_s]) (by simp) i5 [] M4
  obtain ⟨t6, M6, ht6, e6⟩ := appendConstIrred_exec (pre ++ [q, u_t, u_s]) [] u_e (by simp) i6 [] M5
  rw [List.nil_append] at e6; obtain ⟨t7, M7, ht7, e7⟩ := pushFieldIrred_exec (pre ++ [q, u_t, u_s, u_e]) (by simp) i7 [] M6
  obtain ⟨t8, M8, ht8, e8⟩ := mapScanIrred_exec (pre ++ [q]) [u_s, u_e] (fun _ => [true]) u_t [] (by simp) rfl i8 [] M7
  rw [List.nil_append, flatMap_const_true_word, List.length_replicate] at e8
  obtain ⟨t9, M9, ht9, e9⟩ := pushFieldIrred_exec (pre ++ [q, u_t, u_s, u_e, u_t]) (by simp) i9 [] M8
  obtain ⟨t10, M10, ht10, e10⟩ := mapScanIrred_exec pre [u_t, u_s, u_e, u_t] (fun b => [b]) q [] rfl rfl i10 [] M9; rw [List.nil_append, flatMap_id_word] at e10
  have hpre2 : (pre ++ [q, u_t]).length = pre.length + 2 := by simp
  obtain ⟨t11, R11, ht11, ⟨M11, rfl⟩, e11⟩ := acrossFields2_irred_exec (pre ++ [q, u_t]) (hpre2.symm ▸ iSim)
    (L := []) (R := encodeFields [u_s, u_e, u_t, q] ++ blanks M10)
    (P := fun R => ∃ M11, R = encodeFields [u_s, u_e, u_t, q] ++ blanks M11)
    (Bnd := 10 ^ 12 * (fieldsCost [u_s, u_e, u_t, q] + (e + t_sim) + 20) ^ 10)
    (ei := if ans then 1 else 0)
    (fun hi => by
      obtain ⟨ts, Ms, hts, exs⟩ := simCallBlock_exec (e + t_sim) e t_sim [] [] [] q (by omega) (by omega) hi _ M10
      exact ⟨ts, _, hts, ⟨Ms, rfl⟩, exs⟩)
  rw [hpre2] at e11
  -- Chain steps 1..11
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e1; rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e3; rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos _ _)] at e5; rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e6
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e7; rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e8
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e9
  rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, acrossFields2_irred_len_pos])] at e10
  have h12 : encodeFields ((pre ++ [q]) ++ [u_t]) ++ blanks M1 = encodeFields (pre ++ [q, u_t]) ++ blanks M1 := by simp [List.append_assoc]
  have h34 : encodeFields ((pre ++ [q, u_t]) ++ [u_e]) ++ blanks M3 = encodeFields ((pre ++ [q]) ++ u_t :: ([] ++ [u_e])) ++ blanks M3 := by simp [List.append_assoc]
  have h45 : encodeFields ((pre ++ [q]) ++ u_t :: ([] ++ [u_s])) ++ blanks M4 = encodeFields (pre ++ [q, u_t, u_s]) ++ blanks M4 := by simp [List.append_assoc]
  have h67 : encodeFields ((pre ++ [q, u_t, u_s]) ++ [u_e]) ++ blanks M6 = encodeFields (pre ++ [q, u_t, u_s, u_e]) ++ blanks M6 := by simp [List.append_assoc]
  have h78 : encodeFields ((pre ++ [q, u_t, u_s, u_e]) ++ [[]]) ++ blanks M7 = encodeFields ((pre ++ [q]) ++ u_t :: ([u_s, u_e] ++ [[]])) ++ blanks M7 := by simp [List.append_assoc]
  have h89 : encodeFields ((pre ++ [q]) ++ u_t :: ([u_s, u_e] ++ [u_t])) ++ blanks M8 = encodeFields (pre ++ [q, u_t, u_s, u_e, u_t]) ++ blanks M8 := by simp [List.append_assoc]
  have h910 : encodeFields ((pre ++ [q, u_t, u_s, u_e, u_t]) ++ [[]]) ++ blanks M9 = encodeFields (pre ++ q :: ([u_t, u_s, u_e, u_t] ++ [[]])) ++ blanks M9 := by simp [List.append_assoc]
  have h1011 : encodeFields (pre ++ q :: ([u_t, u_s, u_e, u_t] ++ [q])) ++ blanks M10 = encodeFields (pre ++ [q, u_t]) ++ (encodeFields [u_s, u_e, u_t, q] ++ blanks M10) := by
    rw [ef_app]; simp [List.append_assoc]
  have h11f : encodeFields (pre ++ [q, u_t]) ++ (encodeFields [u_s, u_e, u_t, q] ++ blanks M11) = encodeFields ((pre ++ [q]) ++ [u_t, u_s, u_e, u_t, q]) ++ blanks M11 := by
    rw [ef_app]; simp [List.append_assoc]
  rw [h12] at e1; rw [h34] at e3; rw [h45] at e4; rw [h67] at e6; rw [h78] at e7; rw [h89] at e8; rw [h910] at e9; rw [h1011] at e10; rw [h11f] at e11
  have e_pre := execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5
    (execComp e6 (execComp e7 (execComp e8 (execComp e9 (execComp e10 e11)))))))))
  -- Bound total time cleanly via `A := (e + c + 4) * S ^ (k + 1)`
  have hlenSrc_le : lenSrc.length + 1 ≤ S := by
    have : lenSrc.length + 2 ≤ fieldsCost pre := by
      simp only [pre, fieldsCost_append, fieldsCost]; omega
    dsimp only [S]; omega
  have ht_sim_le : t_sim ≤ c * S ^ k :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left hlenSrc_le k)
  have hS_pow : ∀ a b, a ≤ b → S ^ a ≤ S ^ b := fun a b hab => Nat.pow_le_pow_right hS1 hab; have hSk_le : S ≤ S ^ (k + 1) := self_le_pow hS1 (by omega)
  set A := (e + c + 4) * S ^ (k + 1); have hA1 : 1 ≤ A := Nat.mul_pos (by omega) (Nat.one_le_pow _ S hS1)
  have hS_A : S ≤ A := Nat.le_trans hSk_le (Nat.le_mul_of_pos_left _ (by omega))
  have he_A : e ≤ A := Nat.le_trans (Nat.le_mul_of_pos_right e (Nat.one_le_pow _ S hS1))
    (Nat.mul_le_mul_right _ (by omega))
  have ht_A : t_sim ≤ A := Nat.le_trans ht_sim_le (Nat.mul_le_mul (by omega) (hS_pow k (k + 1) (Nat.le_succ k)))
  have hfc_pre : fieldsCost pre ≤ S := by dsimp only [S]; omega
  have hq_S : q.length ≤ S := by dsimp only [S]; omega
  have h12_wipe : ∀ {t12 : Nat},
      t12 ≤ 2 * fieldsCost (pre ++ [q]) + 3 * fieldsCost [u_t, u_s, u_e, u_t, q] + 1 →
      t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + (t10 + t11))))))))) + t12 ≤
        callProgCost e c k * S ^ (10 * k + 14) := by
    intro t12 ht12
    have hB4 : fieldsCost [u_s, u_e, u_t, q] + (e + t_sim) + 20 ≤ 10 * A := by
      simp only [fieldsCost, u_s, u_e, u_t, List.length_replicate]; omega
    have h4A10 : (10 * A) ^ 10 = 10 ^ 10 * (e + c + 4) ^ 10 * S ^ (10 * k + 10) := by
      dsimp only [A]
      rw [Nat.mul_pow 10, Nat.mul_pow (e + c + 4), ← Nat.pow_mul, Nat.mul_assoc,
        show (k + 1) * 10 = 10 * k + 10 by omega]
    have hA2 : A ^ 2 = (e + c + 4) ^ 2 * S ^ (2 * k + 2) := by
      dsimp only [A]; rw [Nat.mul_pow, ← Nat.pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
    have hS1_14 : S ^ (10 * k + 10) ≤ S ^ (10 * k + 14) := hS_pow _ _ (by omega); have hS2_14 : S ^ (2 * k + 2) ≤ S ^ (10 * k + 14) := hS_pow _ _ (by omega)
    have hS2k4_14 : S ^ (2 * k + 4) ≤ S ^ (10 * k + 14) := hS_pow _ _ (by omega); have hA_A2 : A ≤ A ^ 2 := self_le_pow hA1 (by decide)
    have ht11_b : t11 ≤ 10 * A + 10 ^ 12 * 10 ^ 10 * (e + c + 4) ^ 10 * S ^ (10 * k + 14) := by
      have hp := Nat.pow_le_pow_left hB4 10; rw [h4A10] at hp; have hm := Nat.mul_le_mul_left (10 ^ 12) (Nat.le_trans hp (Nat.mul_le_mul_left _ hS1_14))
      rw [← Nat.mul_assoc, ← Nat.mul_assoc] at hm
      have hfc11 : fieldsCost (pre ++ [q, u_t]) ≤ S + t_sim + 4 := by
        simp only [fieldsCost_append, fieldsCost, u_t, List.length_replicate, Nat.add_zero]; omega
      omega
    have ht1_b : t1 ≤ pushPolyUnaryCost c k * 3 ^ (2 * k + 4) * S ^ (10 * k + 14) := by
      have hS1_le : fieldsCost (pre ++ [q]) + (lenSrc.length + 1) + 10 ≤ 3 * S := by
        simp only [fieldsCost_append, fieldsCost]; dsimp only [S] at hlenSrc_le ⊢; omega
      have hp := Nat.pow_le_pow_left hS1_le (2 * k + 4); rw [Nat.mul_pow] at hp
      have hm := Nat.mul_le_mul_left (pushPolyUnaryCost c k) (Nat.le_trans hp (Nat.mul_le_mul_left _ hS2k4_14)); rw [← Nat.mul_assoc] at hm; exact Nat.le_trans ht1 hm
    have hquad : t4 + t8 + t10 ≤ 1000 * A ^ 2 := by
      simp only [fieldsCost_append, fieldsCost, u_t, u_s, u_e, List.length_replicate,
        List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht4 ht8 ht10
      have hm4 : (t_sim + 1) * (2 * t_sim + 2 * 0 + 2 * (e + t_sim * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 100 * A ^ 2 := by
        calc _ ≤ (2 * A) * (50 * A) := Nat.mul_le_mul (by omega) (by omega)
          _ = 100 * A ^ 2 := by rw [Nat.mul_assoc, Nat.mul_left_comm A 50 A, ← Nat.pow_two, ← Nat.mul_assoc]
      have hm8 : (t_sim + 1) * (2 * t_sim + 2 * (e + t_sim + 2 + (e + 2)) + 2 * (0 + t_sim * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 100 * A ^ 2 := by
        calc _ ≤ (2 * A) * (50 * A) := Nat.mul_le_mul (by omega) (by omega)
          _ = 100 * A ^ 2 := by rw [Nat.mul_assoc, Nat.mul_left_comm A 50 A, ← Nat.pow_two, ← Nat.mul_assoc]
      have hm10 : (q.length + 1) * (2 * q.length + 2 * (t_sim + 2 + (e + t_sim + 2 + (e + 2 + (t_sim + 2)))) + 2 * (0 + q.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 200 * A ^ 2 := by
        calc _ ≤ (2 * A) * (100 * A) := Nat.mul_le_mul (by omega) (by omega)
          _ = 200 * A ^ 2 := by rw [Nat.mul_assoc, Nat.mul_left_comm A 100 A, ← Nat.pow_two, ← Nat.mul_assoc]
      omega
    have hlin : t2 + t3 + t5 + t6 + t7 + t9 + t12 ≤ 500 * A := by
      simp only [fieldsCost_append, fieldsCost, u_t, u_s, u_e, List.length_replicate,
        List.length_nil, Nat.add_zero] at ht2 ht3 ht5 ht6 ht7 ht9 ht12
      omega
    have hA2_bnd : 5000 * A ^ 2 ≤ 5000 * (e + c + 4) ^ 2 * S ^ (10 * k + 14) := by
      rw [hA2, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hS2_14
    dsimp only [callProgCost]; rw [Nat.add_mul, Nat.add_mul]; omega
  cases hans : ans
  · simp only [hans, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e_pre ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_pre
    obtain ⟨t12, M12, ht12, e12⟩ := wipeFieldsIrred_exec (pre ++ [q]) [u_t, u_s, u_e, u_t, q] (by simp) rfl iW0.retarget [] M11
    exact ⟨_, M12, h12_wipe ht12, execComp e_pre e12⟩
  · simp only [hans, ↓reduceIte, exits2_one] at e_pre ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_pre
    obtain ⟨t12, M12, ht12, e12⟩ := wipeFieldsIrred_exec (pre ++ [q]) [u_t, u_s, u_e, u_t, q] (by simp) rfl iW1.retarget [] M11
    exact ⟨_, M12, h12_wipe ht12, execComp e_pre e12⟩

attribute [irreducible] callProgWithLenBlock

/-- Simulate `BinaryMachine.evalCode e q (bmClock ct kt q)` on `encodeFields (pre ++ [q]) ++ blanks M`
(where `bmClock ct kt q = ct * (q.length + 2) ^ kt`), preserving `pre ++ [q]` cleanly. -/
def callProgAtBlock (e ct kt k_pre : Nat) : Block 2 :=
  (copyLastFieldIrred k_pre).seq
    ((appendConstIrred (k_pre + 1) [false]).seq
      ((pushFieldIrred (k_pre + 2)).seq
        ((mapScanIrred k_pre 1 (fun b => [b])).seq
          ((callProgWithLenBlock e ct kt (k_pre + 1) 0 (k_pre + 2)).seq2
            ((wipeFieldsIrred (k_pre + 1) 2).retarget (fun _ => (0 : Fin 2)))
            ((wipeFieldsIrred (k_pre + 1) 2).retarget (fun _ => (1 : Fin 2)))))))

/-- `callProgAtBlock` has positive instruction length. -/
theorem callProgAtBlock_len_pos (e ct kt k_pre : Nat) : 0 < (callProgAtBlock e ct kt k_pre).len := by
  simp [callProgAtBlock, copyLastFieldIrred_len_pos]

/-- Cost coefficient for `callProgAtBlock`. -/
def callProgAtCost (e ct kt : Nat) : Nat :=
  callProgCost e ct kt * 4 ^ (10 * kt + 14) + 500

/-- Execution and polynomial time bound for `callProgAtBlock`. -/
theorem callProgAtBlock_exec {p : Program} (e ct kt : Nat)
    (pre : List Word) {k_pre : Nat} (hk : pre.length = k_pre)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (callProgAtBlock e ct kt k_pre) p base exits) (q : Word) (M : Nat) :
    let ans := decide (BinaryMachine.evalCode e q (bmClock ct kt q) = some true)
    let S := fieldsCost pre + q.length + 10
    ∃ tf M', tf ≤ callProgAtCost e ct kt * S ^ (10 * kt + 14) ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [q]) ++ blanks M)
        tf (exits (if ans then 1 else 0), [], none, encodeFields (pre ++ [q]) ++ blanks M') := by
  subst hk; dsimp only; set q1 := q ++ [false]; have hq1_len : q1.length + 1 = q.length + 2 := by simp [q1]
  have hclk : ct * (q1.length + 1) ^ kt = bmClock ct kt q := by rw [hq1_len]
  set ans := decide (BinaryMachine.evalCode e q (bmClock ct kt q) = some true); set S := fieldsCost pre + q.length + 10; have hS1 : 1 ≤ S := by dsimp only [S]; omega
  unfold callProgAtBlock at h; have i1 := h.seq_left (Or.inl (by decide)); have i2 := h.seq_right.seq_left (Or.inl (by decide))
  have i3 := h.seq_right.seq_right.seq_left (Or.inl (by decide)); have i4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨iCall, iW0, iW1⟩ := h.seq_right.seq_right.seq_right.seq_right.seq2_parts
    (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := copyLastFieldIrred_exec pre q rfl i1 [] M; obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec (pre ++ [q]) q [false] (by simp) i2 [] M1
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec (pre ++ [q, q1]) (by simp) i3 [] M2
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec pre [q1] (fun b => [b]) q [] rfl rfl i4 [] M3; rw [List.nil_append, flatMap_id_word] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := callProgWithLenBlock_exec e ct kt (pre ++ [q]) [] q1 q (by simp) rfl (by simp) iCall M4
  rw [hclk, show decide (BinaryMachine.evalCode e q (bmClock ct kt q) = some true) = ans from rfl] at e5
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos _ _)] at e1; rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e3
  rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, callProgWithLenBlock_len_pos])] at e4
  have h12 : encodeFields (pre ++ [q, q]) ++ blanks M1 = encodeFields ((pre ++ [q]) ++ [q]) ++ blanks M1 := by simp [List.append_assoc]
  have h23 : encodeFields ((pre ++ [q]) ++ [q1]) ++ blanks M2 = encodeFields (pre ++ [q, q1]) ++ blanks M2 := by simp [List.append_assoc]
  have h34 : encodeFields ((pre ++ [q, q1]) ++ [[]]) ++ blanks M3 = encodeFields (pre ++ q :: ([q1] ++ [[]])) ++ blanks M3 := by simp [List.append_assoc]
  have h45 : encodeFields (pre ++ q :: ([q1] ++ [q])) ++ blanks M4 = encodeFields (((pre ++ [q]) ++ q1 :: []) ++ [q]) ++ blanks M4 := by simp [List.append_assoc]
  have h5f : encodeFields (((pre ++ [q]) ++ q1 :: []) ++ [q]) ++ blanks M5 = encodeFields ((pre ++ [q]) ++ [q1, q]) ++ blanks M5 := by simp [List.append_assoc]
  rw [h12] at e1; rw [h23] at e2; rw [h34] at e3; rw [h45] at e4; rw [h5f] at e5; have e_pre := execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))
  have hS5 : fieldsCost ((pre ++ [q]) ++ q1 :: []) + q.length + 10 ≤ 4 * S := by
    simp only [fieldsCost_append, fieldsCost, q1, List.length_append, List.length_singleton]; dsimp only [S]; omega
  have ht5_b : t5 ≤ callProgCost e ct kt * 4 ^ (10 * kt + 14) * S ^ (10 * kt + 14) := by
    have hp := Nat.pow_le_pow_left hS5 (10 * kt + 14); rw [Nat.mul_pow] at hp; have hm := Nat.mul_le_mul_left (callProgCost e ct kt) hp; rw [← Nat.mul_assoc] at hm
    exact Nat.le_trans ht5 hm
  have hS_sq : S ≤ S ^ 2 := self_le_pow hS1 (by decide); have hS2_14 : S ^ 2 ≤ S ^ (10 * kt + 14) := pow_le_pow_mono hS1 (by omega)
  have hS_def : fieldsCost pre + q.length + 10 = S := rfl
  have hpre_bnd : ∀ {t6 : Nat}, t6 ≤ 2 * fieldsCost (pre ++ [q]) + 3 * fieldsCost [q1, q] + 1 →
      t1 + (t2 + (t3 + (t4 + t5))) + t6 ≤ callProgAtCost e ct kt * S ^ (10 * kt + 14) := by
    intro t6 ht6
    simp only [fieldsCost_append, fieldsCost, q1, List.length_append, List.length_singleton,
      List.length_nil, max_self, Nat.add_zero] at ht1 ht2 ht3 ht4 ht6
    have hm1 : (q.length + 3) * (6 * q.length + 28) ≤ 30 * S ^ 2 := mul_le_mul_sq (by omega) (by omega)
    have hm4 : (q.length + 1) * (2 * q.length + 2 * (q.length + 3) + 2 * (0 + q.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 30 * S ^ 2 := mul_le_mul_sq (by omega) (by omega)
    dsimp only [callProgAtCost]; rw [Nat.add_mul]; omega
  cases hans : ans
  · simp only [hans, Bool.false_eq_true, ↓reduceIte, exits2_zero] at e_pre ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_pre
    obtain ⟨t6, M6, ht6, e6⟩ := wipeFieldsIrred_exec (pre ++ [q]) [q1, q] (by simp) rfl iW0.retarget [] M5; exact ⟨_, M6, hpre_bnd ht6, execComp e_pre e6⟩
  · simp only [hans, ↓reduceIte, exits2_one] at e_pre ⊢
    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_pre
    obtain ⟨t6, M6, ht6, e6⟩ := wipeFieldsIrred_exec (pre ++ [q]) [q1, q] (by simp) rfl iW1.retarget [] M5; exact ⟨_, M6, hpre_bnd ht6, execComp e_pre e6⟩

attribute [irreducible] callProgAtBlock

/-! ### Bit-Popping, Word-List Indexing, Pure Circuit Evaluation, and `SAT` Self-Reduction -/

/-- Pop the leading bit from the rightmost field `encodeFields [w] ++ blanks M` at any `L`:
- Exit `0`: `w = []` (leaves `[[]]`),
- Exit `1`: `w = false :: tl` (leaves `[tl]`),
- Exit `2`: `w = true :: tl` (leaves `[tl]`). -/
def popBitBlock : Block 3 :=
  (Block.atom 2).seq
    (seq3 (Block.branch3 ((0 : Fin 3), 1) ((1 : Fin 3), 1) ((2 : Fin 3), 1))
      (passJump (k := 3) 0)
      (dropStepInner.retarget (fun _ => (1 : Fin 3)))
      (dropStepInner.retarget (fun _ => (2 : Fin 3))))

private theorem popBitBlock_len_pos : 0 < popBitBlock.len := by
  simp [popBitBlock]

/-- 3-way exit code for `w.head?`. -/
def headBitExit : Option Bool → Fin 3
  | none => 0
  | some false => 1
  | some true => 2

/-- Execution and quadratic time bound for `popBitBlock`. -/
theorem popBitBlock_exec {p : Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed popBitBlock p base exits) (w : Word) (L : List Symbol) (M : Nat) :
    let S := w.length + 10
    ∃ t M', t ≤ 35 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [w] ++ blanks M)
        t (exits (headBitExit w.head?), L, none, encodeFields [w.tail] ++ blanks M') := by
  dsimp only; set S := w.length + 10; have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow hS1 (by decide); unfold popBitBlock at h; have i1 := h.seq_left (Or.inl (by decide))
  obtain ⟨iBr, i0, i1b, i2b⟩ := SATUniversalSearch.seq3_parts h.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have s1 := Block.atom_exec i1
    (t := (L, none, encodeFields [w] ++ blanks M))
    (t' := right (L, none, encodeFields [w] ++ blanks M)) rfl
  rw [exits1_app, entry_of_pos (by simp [seq3_len, Block.branch3_len])] at s1
  have hdrop : ∀ {bD : Nat} {eD : Fin 3 → Nat} {dst : Fin 3} (b : Bool) (tl : Word),
      Installed (dropStepInner.retarget (fun _ => dst)) p bD eD →
      ∃ td Md, td ≤ 30 * (tl.length + 11) ^ 2 ∧
        Executes (step p) (bD, L, none, encodeFields [b :: tl] ++ blanks M)
          td (eD dst, L, none, encodeFields [tl] ++ blanks Md) := by
    intro bD eD dst b tl hi; have hi' := hi.retarget; unfold dropStepInner at hi'; have j1 := hi'.seq_left (Or.inl Nat.zero_lt_one)
    have j2 := hi'.seq_right.seq_left (Or.inl Nat.zero_lt_one); have j3 := hi'.seq_right.seq_right
    obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields1_exists [b :: tl] j1
      (L := L) (R := blanks M) (P := fun R => ∃ M1, R = encodeFields [[]] ++ blanks M1)
      (Bnd := 2)
      (fun hip => ⟨2, _, le_rfl, ⟨M - 1, rfl⟩, by simpa [pushEmptyField, entry] using pushEmptyField_exec hip _ M⟩)
    obtain ⟨t2, M2, ht2, e2⟩ := mapTailWord_exec [] (fun c => [c]) j2 (b :: tl) [] L M1; rw [List.nil_append, flatMap_id_word] at e2
    obtain ⟨t3, M3, ht3, e3⟩ := dropFirstField_exec j3 (b :: tl) tl L M2
    rw [entry_of_pos (by simp [acrossFields1])] at e1; rw [exits1_app, entry_seq, entry_of_pos (by simp [mapTailWord])] at e1
    rw [exits1_app, entry_of_pos (by simp [dropFirstField, shiftAcrossBlank])] at e2
    have he12 : encodeFields [b :: tl] ++ (encodeFields [[]] ++ blanks M1) =
        encodeFields [b :: tl, []] ++ blanks M1 := by rw [ef_app]; rfl
    rw [he12] at e1; set Sd := tl.length + 11; have hSd_sq : Sd ≤ Sd ^ 2 := self_le_pow (by dsimp only [Sd]; omega) (by decide)
    have ht2' : t2 ≤ 10 * Sd ^ 2 := by
      simp only [fieldsCost, List.length_cons, List.length_nil, List.length_singleton, max_self, Nat.zero_add] at ht2
      have hmul : (tl.length + 1 + 1) * (2 * (tl.length + 1) + 2 * 0 + 2 * ((tl.length + 1) * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 8 * Sd ^ 2 :=
        mul_le_mul_sq (by dsimp only [Sd]; omega) (by dsimp only [Sd]; omega)
      omega
    have ht3' : t3 ≤ 16 * Sd ^ 2 := by
      simp only [List.length_cons] at ht3
      have hmul : (tl.length + 1 + 2) * (8 * (tl.length + 1) + 6 * tl.length + 24) ≤ 16 * Sd ^ 2 := mul_le_mul_sq (by dsimp only [Sd]; omega) (by dsimp only [Sd]; omega)
      omega
    have ht1' : t1 ≤ 4 * Sd := by simp only [fieldsCost, List.length_cons] at ht1; dsimp only [Sd]; omega
    exact ⟨t1 + (t2 + t3), M3, by omega, execComp e1 (execComp e2 e3)⟩
  cases w with
  | nil =>
      simp only [encodeFields, List.map_nil, List.nil_append, right, List.head?_cons,
        Option.getD_some, List.tail_cons] at s1
      have s2 := Block.branch3_exec iBr
        (t := (none :: L, none, blanks M)) (t' := left (none :: L, none, blanks M)) rfl
      rw [exits3_zero, entry_of_pos (passJump_len_pos (0 : Fin 3))] at s2; have s3 := passJump_exec i0 (L, none, none :: blanks M)
      exact ⟨1 + (1 + 1), M, by omega,
        by simpa only [headBitExit, List.head?_nil, List.tail_nil, encodeFields, List.map_nil,
          List.nil_append, List.cons_append, left, List.head?_cons, Option.getD_some,
          List.tail_cons] using execComp s1 (execComp s2 s3)⟩
  | cons b tl =>
      simp only [encodeFields, List.map_cons, List.cons_append, List.append_assoc, right,
        List.head?_cons, Option.getD_some, List.tail_cons] at s1
      have s2 := Block.branch3_exec iBr
        (t := (none :: L, some b, tl.map some ++ none :: blanks M))
        (t' := left (none :: L, some b, tl.map some ++ none :: blanks M)) (by cases b <;> rfl)
      have hs2_eq : left (none :: L, some b, tl.map some ++ none :: blanks M) =
          (L, none, encodeFields [b :: tl] ++ blanks M) := by
        simp [left, encodeFields, List.append_assoc]
      rw [hs2_eq] at s2; have hS_eq : tl.length + 11 = S := rfl
      cases b
      · rw [exits3_one, entry_of_pos (by simp [Block.retarget_len, dropStepInner_len_pos])] at s2
        obtain ⟨td, Md, htd, ed⟩ := hdrop false tl i1b; rw [hS_eq] at htd
        exact ⟨1 + (1 + td), Md, by omega,
          by simpa only [headBitExit, List.head?_cons, List.tail_cons, encodeFields, List.map_cons,
            List.cons_append, List.append_assoc] using execComp s1 (execComp s2 ed)⟩
      · rw [exits3_two, entry_of_pos (by simp [Block.retarget_len, dropStepInner_len_pos])] at s2
        obtain ⟨td, Md, htd, ed⟩ := hdrop true tl i2b; rw [hS_eq] at htd
        exact ⟨1 + (1 + td), Md, by omega,
          by simpa only [headBitExit, List.head?_cons, List.tail_cons, encodeFields, List.map_cons,
            List.cons_append, List.append_assoc] using execComp s1 (execComp s2 ed)⟩

attribute [irreducible] popBitBlock

/-- Functional single-step skip over one item of an `encodeWordList`-formatted word. -/
def skipWordListItem : Word → Word
  | true :: rest =>
      match unpackPairProof rest with
      | some (_, tl) => tl
      | none => []
  | _ => []

/-- Functional head-item extraction from an `encodeWordList`-formatted word. -/
def headWordListItem : Word → Option Word
  | true :: rest => (unpackPairProof rest).map Prod.fst
  | _ => none

private theorem skipWordListItem_length_le (w : Word) : (skipWordListItem w).length ≤ w.length := by
  cases w with
  | nil => exact Nat.le_refl 0
  | cons b rest =>
      cases b
      · exact Nat.zero_le _
      · dsimp only [skipWordListItem]
        cases hu : unpackPairProof rest with
        | none => exact Nat.zero_le _
        | some ab =>
            rcases ab with ⟨a, tl⟩; dsimp only [unpackPairProof] at hu
            cases hp : SATCertificate.parseUnary rest with
            | none => simp [hp] at hu
            | some nq =>
                rcases nq with ⟨n, q⟩; simp only [hp, bind, Option.bind_some] at hu
                split_ifs at hu with hle
                have htl : tl = q.drop n := (Prod.mk.inj (Option.some.inj hu)).2.symm
                have hrest : rest = SATCertificate.unary n ++ q := SATCertificate.parseUnary_sound hp
                rw [htl, hrest, List.length_drop, List.length_cons, List.length_append, SATCertificate.unary_length]; omega

private theorem skipWordListItem_iter_nil (m : Nat) : skipWordListItem^[m] [] = [] := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply]; simpa [skipWordListItem] using ih

private theorem nthWordList_eq_head_iterate :
    ∀ (idx : Nat) (w : Word), nthWordList idx w = headWordListItem (skipWordListItem^[idx] w)
  | 0, w => by
      cases w with
      | nil => rfl
      | cons b rest =>
          cases b
          · rfl
          · dsimp only [Function.iterate_zero, id_eq, nthWordList, headWordListItem, unpackPairProof]
            have hpu : OracleCircuit.parseUnary rest = SATCertificate.parseUnary rest := by
              induction rest with
              | nil => rfl
              | cons c cs ih => cases c <;> simp [OracleCircuit.parseUnary, SATCertificate.parseUnary, ih]
            rw [hpu]
            cases SATCertificate.parseUnary rest with
            | none => rfl
            | some lt =>
                rcases lt with ⟨len, tail⟩; dsimp only [bind, Option.bind]
                split_ifs <;> rfl
  | k + 1, w => by
      rw [Function.iterate_succ_apply]
      cases w with
      | nil => simp [nthWordList, skipWordListItem, skipWordListItem_iter_nil, headWordListItem]
      | cons b rest =>
          cases b
          · simp [nthWordList, skipWordListItem, skipWordListItem_iter_nil, headWordListItem]
          · dsimp only [nthWordList, skipWordListItem, unpackPairProof]
            have hpu : OracleCircuit.parseUnary rest = SATCertificate.parseUnary rest := by
              induction rest with
              | nil => rfl
              | cons c cs ih => cases c <;> simp [OracleCircuit.parseUnary, SATCertificate.parseUnary, ih]
            rw [hpu]
            cases SATCertificate.parseUnary rest with
            | none => simp [skipWordListItem_iter_nil, headWordListItem]
            | some lt =>
                rcases lt with ⟨len, tail⟩; dsimp only [bind, Option.bind]
                split_ifs
                · exact nthWordList_eq_head_iterate k (tail.drop len)
                · simp [skipWordListItem_iter_nil, headWordListItem]

/-- Replace `encodeFields (pre ++ [cur]) ++ blanks M` with
`encodeFields (pre ++ [skipWordListItem cur]) ++ blanks M'`. -/
def skipWordListStepBlock (k_pre : Nat) : Block 1 :=
  seq3 (acrossFields3_irred k_pre popBitBlock)
    (passJump (k := 1) 0)
    ((wipeFieldsIrred k_pre 1).seq (pushFieldIrred k_pre))
    ((unpackPairRelocBlock k_pre).seq2
      ((wipeFieldsIrred k_pre 1).seq (pushFieldIrred k_pre))
      ((acrossFields1_irred k_pre (dropFirstAt 2)).seq
        (acrossFields1_irred k_pre dropFirstField)))

private theorem skipWordListStepBlock_len_pos (k_pre : Nat) : 0 < (skipWordListStepBlock k_pre).len := by
  simp [skipWordListStepBlock, seq3_len, acrossFields3_irred_len_pos]

private theorem skipWordListStepBlock_exec {p : Program} (pre : List Word) {k_pre : Nat}
    (hk : pre.length = k_pre) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (skipWordListStepBlock k_pre) p base exits) (cur : Word) (M : Nat) :
    let S := fieldsCost pre + cur.length + 10
    ∃ t M', t ≤ 25000 * S ^ 3 ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [cur]) ++ blanks M)
        t (exits 0, [], none, encodeFields (pre ++ [skipWordListItem cur]) ++ blanks M') := by
  subst hk; dsimp only; set S := fieldsCost pre + cur.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide); have hS2_cu : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide)
  have hS_def : fieldsCost pre + cur.length + 10 = S := rfl; unfold skipWordListStepBlock at h
  obtain ⟨iPop, i0, i1, i2⟩ := SATUniversalSearch.seq3_parts h
    (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
  obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields3_irred_exec_P pre iPop
    (L := []) (R := encodeFields [cur] ++ blanks M)
    (P := fun R => ∃ M1, R = encodeFields [cur.tail] ++ blanks M1)
    (Bnd := 35 * (cur.length + 10) ^ 2) (ei := headBitExit cur.head?)
    (fun hi => by
      obtain ⟨tp, Mp, htp, exP⟩ := popBitBlock_exec hi cur _ M
      exact ⟨tp, _, htp, ⟨Mp, rfl⟩, exP⟩)
  have ht1_b : t1 ≤ 40 * S ^ 2 := by
    have hsq : (cur.length + 10) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2; omega
  cases cur with
  | nil =>
      simp only [headBitExit, List.head?_nil, List.tail_nil, exits3_zero, skipWordListItem] at e1 ⊢; rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at e1
      have e2 := passJump_exec i0 ([], none, encodeFields (pre ++ [[]]) ++ blanks M1)
      exact ⟨t1 + 1, M1, by omega, execComp (by simpa only [ef_app] using e1) e2⟩
  | cons b rest =>
      cases b
      · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_one, skipWordListItem] at e1 ⊢
        rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e1
        obtain ⟨t2, M2, ht2, e2⟩ := wipeFieldsIrred_exec pre [rest] rfl rfl (i1.seq_left (Or.inl Nat.zero_lt_one)) [] M1
        obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec pre rfl i1.seq_right [] M2; rw [exits1_app, entry_of_pos (pushFieldIrred_len_pos _)] at e2
        have htot : t1 + (t2 + t3) ≤ 25000 * S ^ 3 := by
          simp only [fieldsCost, List.length_cons, Nat.add_zero] at ht2 ht3 hS_def; omega
        exact ⟨_, M3, htot, execComp (by simpa only [ef_app] using e1) (execComp e2 e3)⟩
      · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_two, skipWordListItem] at e1 ⊢
        rw [entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e1
        obtain ⟨iUnp, iBad, iGood⟩ := i2.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one); have hu := unpackPairRelocBlock_exec pre rfl iUnp rest M1
        have hSrest : fieldsCost pre + rest.length + 10 ≤ S := by simp only [List.length_cons] at hS_def; omega
        have hSrest3 : (fieldsCost pre + rest.length + 10) ^ 3 ≤ S ^ 3 := Nat.pow_le_pow_left hSrest 3
        cases hup : unpackPairProof rest with
        | none =>
            rw [hup] at hu; obtain ⟨t2, M2, ht2, e2⟩ := hu; rw [exits2_zero, entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e2
            obtain ⟨t3, M3, ht3, e3⟩ := wipeFieldsIrred_exec pre [rest] rfl rfl (iBad.seq_left (Or.inl Nat.zero_lt_one)) [] M2
            obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec pre rfl iBad.seq_right [] M3
            rw [exits1_app, entry_of_pos (pushFieldIrred_len_pos _)] at e3
            have htot : t1 + (t2 + (t3 + t4)) ≤ 25000 * S ^ 3 := by
              simp only [fieldsCost, List.length_cons, Nat.add_zero] at ht3 ht4; omega
            exact ⟨_, M4, htot, execComp (by simpa only [ef_app] using e1) (execComp e2 (execComp e3 e4))⟩
        | some ab =>
            rcases ab with ⟨a, tl⟩; rw [hup] at hu; obtain ⟨hrp, t2, M2, ht2, e2⟩ := hu
            have hlen_at : a.length + tl.length ≤ rest.length := by
              rw [hrp, pairProof_length]; omega
            rw [exits2_one, entry_of_pos (by simp [Block.seq_len, acrossFields1_irred_len_pos])] at e2
            obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields1_irred_exec pre (iGood.seq_left (Or.inl Nat.zero_lt_one))
              (L := []) (R := encodeFields [rest, a, tl] ++ blanks M2)
              (P := fun R => ∃ M3, R = encodeFields [a, tl] ++ blanks M3)
              (Bnd := 25 * (rest.length + fieldsCost [a, tl] + 2 + 10) ^ 2)
              (fun hi => by
                obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 2 hi rest [a, tl] rfl _ M2
                exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 2)]⟩)
            obtain ⟨t4, R4, ht4, ⟨M4, rfl⟩, e4⟩ := acrossFields1_irred_exec pre iGood.seq_right
              (L := []) (R := encodeFields [a, tl] ++ blanks M3)
              (P := fun R => ∃ M4, R = encodeFields [tl] ++ blanks M4)
              (Bnd := (a.length + 2) * (8 * a.length + 6 * tl.length + 24))
              (fun hi => by
                obtain ⟨td, Md, htd, exd⟩ := dropFirstField_exec hi a tl _ M3
                exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (by simp [dropFirstField, shiftAcrossBlank])]⟩)
            rw [exits1_app, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e3
            have ht3_b : t3 ≤ 300 * S ^ 2 := by
              have hsq : (rest.length + fieldsCost [a, tl] + 2 + 10) ^ 2 ≤ (3 * S) ^ 2 :=
                Nat.pow_le_pow_left (by simp only [fieldsCost, List.length_cons] at hS_def ⊢; omega) 2
              rw [Nat.mul_pow] at hsq; omega
            have ht4_b : t4 ≤ 40 * S ^ 2 := by
              have hmul : (a.length + 2) * (8 * a.length + 6 * tl.length + 24) ≤ 20 * S ^ 2 := by
                calc _ ≤ S * (20 * S) := Nat.mul_le_mul (by simp only [List.length_cons] at hS_def; omega)
                      (by simp only [List.length_cons] at hS_def; omega)
                  _ = 20 * S ^ 2 := by rw [Nat.mul_left_comm, ← Nat.pow_two]
              omega
            exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega,
              execComp (by simpa only [ef_app] using e1)
                (execComp e2 (execComp (by simpa only [ef_app] using e3) (by simpa only [ef_app] using e4)))⟩

attribute [irreducible] skipWordListStepBlock

/-- Extract `nthWordList idx listW` from `encodeFields (pre ++ [listW, 1^idx]) ++ blanks M`:
- Exit `0` (`nthWordList idx listW = none`): leaves `pre ++ [listW, 1^idx]` intact.
- Exit `1` (`nthWordList idx listW = some item`): leaves `pre ++ [listW, 1^idx, item]`. -/
def nthWordListAtBlock (k_pre : Nat) : Block 2 :=
  (pushFieldIrred (k_pre + 2)).seq
    ((mapScanIrred k_pre 1 (fun b => [b])).seq
      ((runWheelAt (k_pre + 1) (skipWordListStepBlock (k_pre + 2))).seq
        (seq3 (acrossFields3_irred (k_pre + 2) popBitBlock)
          ((wipeFieldsIrred (k_pre + 2) 1).retarget (fun _ => (0 : Fin 2)))
          ((wipeFieldsIrred (k_pre + 2) 1).retarget (fun _ => (0 : Fin 2)))
          ((unpackPairRelocBlock (k_pre + 2)).seq2
            ((wipeFieldsIrred (k_pre + 2) 1).retarget (fun _ => (0 : Fin 2)))
            (((wipeFieldsIrred (k_pre + 4) 1).seq
              (acrossFields1_irred (k_pre + 2) dropFirstField)).retarget (fun _ => (1 : Fin 2)))))))

/-- `nthWordListAtBlock` has positive instruction length. -/
theorem nthWordListAtBlock_len_pos (k_pre : Nat) : 0 < (nthWordListAtBlock k_pre).len := by
  simp [nthWordListAtBlock, pushFieldIrred_len_pos]

/-- Execution and quartic time bound for `nthWordListAtBlock`. -/
theorem nthWordListAtBlock_exec {p : Program} (pre : List Word) {k_pre : Nat}
    (hk : pre.length = k_pre) {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (nthWordListAtBlock k_pre) p base exits)
    (listW : Word) (idx : Nat) (M : Nat) :
    let S := fieldsCost pre + listW.length + idx + 10
    match nthWordList idx listW with
    | none =>
        ∃ t M', t ≤ 500000 * S ^ 4 ∧
          Executes (step p) (base, [], none,
              encodeFields (pre ++ [listW, List.replicate idx true]) ++ blanks M)
            t (exits 0, [], none,
              encodeFields (pre ++ [listW, List.replicate idx true]) ++ blanks M')
    | some item =>
        item.length ≤ listW.length ∧
        ∃ t M', t ≤ 500000 * S ^ 4 ∧
          Executes (step p) (base, [], none,
              encodeFields (pre ++ [listW, List.replicate idx true]) ++ blanks M)
            t (exits 1, [], none,
              encodeFields (pre ++ [listW, List.replicate idx true, item]) ++ blanks M') := by
  subst hk; dsimp only; set S := fieldsCost pre + listW.length + idx + 10; set ui := List.replicate idx true; have hui_len : ui.length = idx := List.length_replicate
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide); have hS2_cu : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide)
  have hS3_4 : S ^ 3 ≤ S ^ 4 := pow_le_pow_mono (by omega) (by decide); have hS_def : fieldsCost pre + listW.length + idx + 10 = S := rfl
  have hiter_len : ∀ j, (skipWordListItem^[j] listW).length ≤ listW.length := fun j => by
    induction j with
    | zero => exact Nat.le_refl _
    | succ j ih => rw [Function.iterate_succ_apply']; exact Nat.le_trans (skipWordListItem_length_le _) ih
  unfold nthWordListAtBlock at h; have i1 := h.seq_left (Or.inl (by decide)); have i2 := h.seq_right.seq_left (Or.inl (by decide))
  have i3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨iPop, iP0, iP1, iP2⟩ := SATUniversalSearch.seq3_parts h.seq_right.seq_right.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec (pre ++ [listW, ui]) (by simp) i1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec pre [ui] (fun b => [b]) listW [] rfl rfl i2 [] M1; rw [List.nil_append, flatMap_id_word] at e2
  have hpre1 : (pre ++ [listW]).length = pre.length + 1 := by simp
  let Rel (j : Nat) (R_cur : List Symbol) : Prop :=
    ∃ Mc, R_cur = encodeFields [skipWordListItem^[j] listW] ++ blanks Mc
  let Bnd := 25000 * (2 * S) ^ 3
  obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := runWheelAt_exec (skipWordListStepBlock_len_pos (pre.length + 2))
    (pre ++ [listW]) idx Rel Bnd
    (fun j {bI eI} _ hiI w_st R_in hw_st ⟨Mc, hRin⟩ => by
      subst hRin
      obtain ⟨ts, Ms, hts, exs⟩ := skipWordListStepBlock_exec (pre ++ [listW, w_st])
        (by simp) hiI (skipWordListItem^[j] listW) Mc
      have hSs : fieldsCost (pre ++ [listW, w_st]) + (skipWordListItem^[j] listW).length + 10 ≤ 2 * S := by
        have := hiter_len j; simp only [fieldsCost_append, fieldsCost, hw_st, Nat.add_zero]; omega
      have hts' : ts ≤ Bnd :=
        Nat.le_trans hts (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSs 3))
      have heq_in : encodeFields ((pre ++ [listW, w_st]) ++ [skipWordListItem^[j] listW]) ++ blanks Mc =
          encodeFields (pre ++ [listW]) ++ (w_st.map some ++ none :: (encodeFields [skipWordListItem^[j] listW] ++ blanks Mc)) := by
        simp [encodeFields_append, encodeFields, List.append_assoc]
      have heq_out : encodeFields ((pre ++ [listW, w_st]) ++ [skipWordListItem (skipWordListItem^[j] listW)]) ++ blanks Ms =
          encodeFields (pre ++ [listW]) ++ (w_st.map some ++ none :: (encodeFields [skipWordListItem^[j + 1] listW] ++ blanks Ms)) := by
        rw [Function.iterate_succ_apply']; simp [encodeFields_append, encodeFields, List.append_assoc]
      rw [heq_in, heq_out] at exs
      exact ⟨ts, _, hts', ⟨Ms, rfl⟩, exs⟩)
    (hpre1.symm ▸ i3) (encodeFields [listW] ++ blanks M2) ⟨M2, rfl⟩
  rw [hpre1] at e3; set cur := skipWordListItem^[idx] listW; have hcur_le : cur.length ≤ listW.length := hiter_len idx
  have hpre2 : (pre ++ [listW, ui]).length = pre.length + 2 := by simp
  obtain ⟨t4, R4, ht4, ⟨M4, rfl⟩, e4⟩ := acrossFields3_irred_exec_P (pre ++ [listW, ui]) (hpre2.symm ▸ iPop)
    (L := []) (R := encodeFields [cur] ++ blanks M3)
    (P := fun R => ∃ M4, R = encodeFields [cur.tail] ++ blanks M4)
    (Bnd := 35 * (cur.length + 10) ^ 2) (ei := headBitExit cur.head?)
    (fun hi => by
      obtain ⟨tp, Mp, htp, exP⟩ := popBitBlock_exec hi cur _ M3
      exact ⟨tp, _, htp, ⟨Mp, rfl⟩, exP⟩)
  rw [hpre2] at e4; rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1; rw [exits1_app, entry_seq, entry_of_pos (by simp [runWheelAt])] at e2
  rw [exits1_app, entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e3
  have h12 : encodeFields ((pre ++ [listW, ui]) ++ [[]]) ++ blanks M1 =
      encodeFields (pre ++ listW :: ([ui] ++ [[]])) ++ blanks M1 := by simp [List.append_assoc]
  have h23 : encodeFields (pre ++ listW :: ([ui] ++ [listW])) ++ blanks M2 =
      encodeFields (pre ++ [listW]) ++ (encodeFields [ui] ++ (encodeFields [listW] ++ blanks M2)) := by
    rw [ef_app, ef_app]; simp [List.append_assoc]
  have h34 : encodeFields (pre ++ [listW]) ++ (encodeFields [ui] ++ (encodeFields [cur] ++ blanks M3)) =
      encodeFields (pre ++ [listW, ui]) ++ (encodeFields [cur] ++ blanks M3) := by
    rw [ef_app, ef_app, ef_app]; simp [List.append_assoc]
  rw [h12] at e1; rw [h23] at e2; rw [h34] at e3; have e_pre := execComp e1 (execComp e2 (execComp e3 e4))
  have ht_pre : t1 + (t2 + (t3 + t4)) ≤ 300000 * S ^ 4 := by
    have hBnd : Bnd = 200000 * S ^ 3 := by dsimp only [Bnd]; rw [Nat.mul_pow]; ring
    have ht3_b : t3 ≤ 250000 * S ^ 4 := by
      have hfc : fieldsCost (pre ++ [listW]) ≤ S := by simp only [fieldsCost_append, fieldsCost]; omega
      have hstep : 2 * fieldsCost (pre ++ [listW]) + (3 * idx + 4) + 1 + Bnd ≤ 250000 * S ^ 3 := by omega
      have hmul : (idx + 1) * (2 * fieldsCost (pre ++ [listW]) + (3 * idx + 4) + 1 + Bnd) ≤ 250000 * S ^ 4 := by
        calc _ ≤ S * (250000 * S ^ 3) := Nat.mul_le_mul (by omega) hstep
          _ = 250000 * S ^ 4 := by rw [Nat.mul_left_comm, Nat.mul_comm S (S ^ 3), ← Nat.pow_succ]
      exact Nat.le_trans ht3 hmul
    have ht2_b : t2 ≤ 30 * S ^ 2 := by
      simp only [fieldsCost, hui_len, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht2
      have hmul : (listW.length + 1) * (2 * listW.length + 2 * (idx + 2) + 2 * (0 + listW.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 20 * S ^ 2 :=
        mul_le_mul_sq (by omega) (by omega)
      omega
    have ht4_b : t4 ≤ 40 * S ^ 2 := by
      have hsq : (cur.length + 10) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2; simp only [fieldsCost_append, fieldsCost, hui_len, Nat.add_zero] at ht4; omega
    have ht1_b : t1 ≤ 4 * S := by simp only [fieldsCost_append, fieldsCost, hui_len, Nat.add_zero] at ht1; omega
    omega
  rw [nthWordList_eq_head_iterate]; change match headWordListItem cur with | none => _ | some item => _
  cases hcur : cur with
  | nil =>
      simp only [headWordListItem]; simp only [hcur, headBitExit, List.head?_nil, List.tail_nil, exits3_zero] at e_pre
      rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_pre
      obtain ⟨t5, M5, ht5, e5⟩ := wipeFieldsIrred_exec (pre ++ [listW, ui]) [[]] (by simp) rfl iP0.retarget [] M4
      have ht5_b : t5 ≤ 10 * S := by simp only [fieldsCost_append, fieldsCost, hui_len, List.length_nil, Nat.add_zero] at ht5; omega
      exact ⟨t1 + (t2 + (t3 + t4)) + t5, M5, by omega, execComp (by simpa only [ef_app] using e_pre) e5⟩
  | cons b rest =>
      cases b
      · simp only [headWordListItem]
        simp only [hcur, headBitExit, List.head?_cons, List.tail_cons, exits3_one] at e_pre
        rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_pre
        obtain ⟨t5, M5, ht5, e5⟩ := wipeFieldsIrred_exec (pre ++ [listW, ui]) [rest] (by simp) rfl iP1.retarget [] M4
        have ht5_b : t5 ≤ 20 * S := by
          simp only [fieldsCost_append, fieldsCost, hui_len, Nat.add_zero] at ht5; have : rest.length ≤ listW.length := by rw [hcur] at hcur_le; simp at hcur_le; omega
          omega
        exact ⟨t1 + (t2 + (t3 + t4)) + t5, M5, by omega, execComp (by simpa only [ef_app] using e_pre) e5⟩
      · simp only [headWordListItem]
        simp only [hcur, headBitExit, List.head?_cons, List.tail_cons, exits3_two] at e_pre
        rw [entry_of_pos (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])] at e_pre
        obtain ⟨iUnp, iBad, iGood⟩ := iP2.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
        have hu := unpackPairRelocBlock_exec (pre ++ [listW, ui]) (by simp) iUnp rest M4
        have hrest_le : rest.length ≤ listW.length := by rw [hcur] at hcur_le; simp at hcur_le; omega
        have hS5 : (fieldsCost (pre ++ [listW, ui]) + rest.length + 10) ^ 3 ≤ 8 * S ^ 3 := by
          have h : (fieldsCost (pre ++ [listW, ui]) + rest.length + 10) ^ 3 ≤ (2 * S) ^ 3 :=
            Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, hui_len, Nat.add_zero]; omega) 3
          rwa [Nat.mul_pow] at h
        cases hup : unpackPairProof rest with
        | none =>
            rw [hup] at hu; dsimp only [Option.map]; obtain ⟨t5, M5, ht5, e5⟩ := hu
            rw [exits2_zero, entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e5
            obtain ⟨t6, M6, ht6, e6⟩ := wipeFieldsIrred_exec (pre ++ [listW, ui]) [rest] (by simp) rfl iBad.retarget [] M5
            have ht6_b : t6 ≤ 20 * S := by simp only [fieldsCost_append, fieldsCost, hui_len, Nat.add_zero] at ht6; omega
            exact ⟨t1 + (t2 + (t3 + t4)) + (t5 + t6), M6, by omega, execComp (by simpa only [ef_app] using e_pre) (execComp e5 e6)⟩
        | some ab =>
            rcases ab with ⟨item, tl⟩; rw [hup] at hu; dsimp only [Option.map]; obtain ⟨hrp, t5, M5, ht5, e5⟩ := hu
            have hitem_le : item.length + tl.length ≤ rest.length := by rw [hrp, pairProof_length]; omega
            rw [exits2_one, entry_of_pos (by simp [Block.retarget_len, Block.seq_len, wipeFieldsIrred_len_pos])] at e5; have ig := iGood.retarget
            obtain ⟨t6, M6, ht6, e6⟩ := wipeFieldsIrred_exec (pre ++ [listW, ui, rest, item]) [tl] (by simp) rfl (ig.seq_left (Or.inl Nat.zero_lt_one)) [] M5
            obtain ⟨t7, R7, ht7, ⟨M7, rfl⟩, e7⟩ := acrossFields1_irred_exec (pre ++ [listW, ui]) (hpre2.symm ▸ ig.seq_right)
              (L := []) (R := encodeFields [rest, item] ++ blanks M6)
              (P := fun R => ∃ M7, R = encodeFields [item] ++ blanks M7)
              (Bnd := (rest.length + 2) * (8 * rest.length + 6 * item.length + 24))
              (fun hi => by
                obtain ⟨td, Md, htd, exd⟩ := dropFirstField_exec hi rest item _ M6
                exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (by simp [dropFirstField, shiftAcrossBlank])]⟩)
            rw [hpre2] at e7; rw [exits1_app, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e6
            have ht6_b : t6 ≤ 20 * S := by simp only [fieldsCost_append, fieldsCost, hui_len, Nat.add_zero] at ht6; omega
            have ht7_b : t7 ≤ 40 * S ^ 2 := by
              simp only [fieldsCost_append, fieldsCost, hui_len, Nat.add_zero] at ht7
              have hmul : (rest.length + 2) * (8 * rest.length + 6 * item.length + 24) ≤ 20 * S ^ 2 := mul_le_mul_sq (by omega) (by omega)
              omega
            refine ⟨by omega, t1 + (t2 + (t3 + t4)) + (t5 + (t6 + t7)), M7, by omega, ?_⟩
            have he56 : encodeFields ((pre ++ [listW, ui]) ++ [rest, item, tl]) ++ blanks M5 =
                encodeFields ((pre ++ [listW, ui, rest, item]) ++ [tl]) ++ blanks M5 := by simp [List.append_assoc]
            have he67 : encodeFields (pre ++ [listW, ui, rest, item]) ++ blanks M6 =
                encodeFields (pre ++ [listW, ui]) ++ (encodeFields [rest, item] ++ blanks M6) := by
              rw [ef_app]; simp [List.append_assoc]
            have he7f : encodeFields (pre ++ [listW, ui]) ++ (encodeFields [item] ++ blanks M7) =
                encodeFields (pre ++ [listW, ui, item]) ++ blanks M7 := by
              rw [ef_app]; simp [List.append_assoc]
            rw [he56] at e5; rw [he67] at e6; rw [he7f] at e7; exact execComp (by simpa only [ef_app] using e_pre) (execComp e5 (execComp e6 e7))

attribute [irreducible] nthWordListAtBlock

/-! ### Program Wrapper and Uniform Circuit Evaluation (`evalCircuitProg`) -/

/-- Compile a 2-exit `BinaryBlock` (expecting non-empty input encoded as one field) into a total
`BinaryMachine.Program` that returns `emptyAns` on `[]` and routes exit `0`/`1` to `false`/`true`. -/
def blockToProg (B : Block 2) (emptyAns : Bool) : Program :=
  ((Block.branch3 ((0 : Fin 2), 3) (1, 1) (1, 1)).seq2
    (Block.haltBool emptyAns)
    (B.seq2 (Block.haltBool false) (Block.haltBool true))).toProgram

/-- Polynomial-time clock conversion: any `Block 2` deciding `f : Word → Bool` on non-empty words
within `C * (xs.length + 10) ^ K` steps compiles to `blockToProg B (f [])` running within
`bmClock (C * 5 ^ K + 3) K xs` on every word `xs : Word`. -/
theorem blockToProg_bmClock (B : Block 2) (hB : 0 < B.len) (f : Word → Bool) (C K : Nat)
    (hExec : ∀ {p : Program} {base : Nat} {exits : Fin 2 → Nat},
      Installed B p base exits → ∀ (xs : Word), xs ≠ [] →
        ∃ t L_out R_out, t ≤ C * (xs.length + 10) ^ K ∧
          Executes (step p) (base, [], none, encodeFields [xs] ++ blanks 0)
            t (exits (if f xs then 1 else 0), L_out, none, R_out)) :
    ∀ xs : Word, BinaryMachine.evaluate (blockToProg B (f [])) xs
        (bmClock (C * 5 ^ K + 3) K xs) = some (f xs) := by
  intro xs; set p := blockToProg B (f [])
  have hclk : C * (xs.length + 10) ^ K + 2 ≤ bmClock (C * 5 ^ K + 3) K xs := by
    dsimp only [bmClock]
    have h5 : (xs.length + 10) ^ K ≤ 5 ^ K * (xs.length + 2) ^ K := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) K
    have hpow : 1 ≤ (xs.length + 2) ^ K := Nat.one_le_pow K _ (by omega)
    have hmul : C * (xs.length + 10) ^ K ≤ C * 5 ^ K * (xs.length + 2) ^ K := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C h5
    rw [Nat.add_mul]; omega
  let blk : Block 0 := (Block.branch3 ((0 : Fin 2), 3) (1, 1) (1, 1)).seq2
    (Block.haltBool (f [])) (B.seq2 (Block.haltBool false) (Block.haltBool true))
  obtain ⟨iBr, iEmpty, iBody⟩ := (Installed.toProgram blk).seq2_parts
    (Or.inr (by simp)) (Or.inr (by simp [Block.seq2_len, hB]))
  cases xs with
  | nil =>
      have s1 := Block.branch3_exec iBr (t := ([], none, [])) (t' := ([], none, [])) rfl; dsimp only [exits2_zero] at s1; rw [entry_of_pos (by simp)] at s1
      obtain ⟨s2, ho⟩ := Block.haltBool_exec (f []) iEmpty ([], none, [])
      exact (BinaryMachine.evaluate_spec p [] _ (f [])).mpr
        ⟨1 + 1, by omega, _, by simpa [p, blockToProg, blk, initial] using execComp s1 s2, ho⟩
  | cons b₀ tl =>
      obtain ⟨iB, iH0, iH1⟩ := iBody.seq2_parts (Or.inr (by simp)) (Or.inr (by simp))
      have s1 : Executes (step p) (initial (b₀ :: tl)) 1
          (0 + (Block.branch3 ((0 : Fin 2), 3) (1, 1) (1, 1)).len + (Block.haltBool (f [])).len,
            [], none, (b₀ :: tl).map some) := by
        have hs := Block.branch3_exec iBr (t := ([], some b₀, tl.map some))
          (t' := left ([], some b₀, tl.map some)) (by cases b₀ <;> simp [action])
        cases b₀ <;> (
          dsimp only [exits2_one, left, List.head?_nil, Option.getD_none, List.tail_nil] at hs; rw [entry_of_pos (by simp [Block.seq2_len, hB])] at hs
          simpa [p, blockToProg, blk, initial] using hs)
      obtain ⟨t, L_out, R_out, ht, hex⟩ := hExec iB (b₀ :: tl) (by simp)
      cases hfx : f (b₀ :: tl)
      · simp only [hfx, Bool.false_eq_true, ↓reduceIte, exits2_zero] at hex
        rw [entry_of_pos (by simp)] at hex; obtain ⟨eh, ho⟩ := Block.haltBool_exec false iH0 (L_out, none, R_out)
        obtain ⟨fin', hex', hcfg⟩ := PNP.BinaryTapeCongruence.executes p (execComp hex eh)
          (by simpa [encodeFields, blanks] using PNP.BinaryTapeCongruence.padding _ [] ((b₀ :: tl).map some) none 0 1)
        exact (BinaryMachine.evaluate_spec p (b₀ :: tl) _ false).mpr
          ⟨1 + (t + 1), by omega, fin', execComp s1 hex', (PNP.BinaryTapeCongruence.observation p hcfg).symm.trans ho⟩
      · simp only [hfx, ↓reduceIte, exits2_one] at hex
        rw [entry_of_pos (by simp)] at hex; obtain ⟨eh, ho⟩ := Block.haltBool_exec true iH1 (L_out, none, R_out)
        obtain ⟨fin', hex', hcfg⟩ := PNP.BinaryTapeCongruence.executes p (execComp hex eh)
          (by simpa [encodeFields, blanks] using PNP.BinaryTapeCongruence.padding _ [] ((b₀ :: tl).map some) none 0 1)
        exact (BinaryMachine.evaluate_spec p (b₀ :: tl) _ true).mpr
          ⟨1 + (t + 1), by omega, fin', execComp s1 hex', (PNP.BinaryTapeCongruence.observation p hcfg).symm.trans ho⟩

/-- Read bit `src[i]?` from field `src` at position `k_src` using trailing unary index `1^i`
at position `k_src + 1 + k_mid`, preserving all fields and exiting with `optBoolExit src[i]?`. -/
def indexedReadAtBlock (k_src k_mid : Nat) : Block 3 :=
  (pushFieldIrred (k_src + 1 + k_mid + 1)).seq
    ((pushFieldIrred (k_src + 1 + k_mid + 2)).seq
      ((mapScanIrred k_src (k_mid + 2) (fun b => [b])).seq
        (seq3 (acrossFields3_irred (k_src + 1 + k_mid) indexedReadBlock)
          ((wipeFieldsIrred (k_src + 1 + k_mid + 1) 2).retarget (fun _ => (0 : Fin 3)))
          ((wipeFieldsIrred (k_src + 1 + k_mid + 1) 2).retarget (fun _ => (1 : Fin 3)))
          ((wipeFieldsIrred (k_src + 1 + k_mid + 1) 2).retarget (fun _ => (2 : Fin 3))))))

/-- `indexedReadAtBlock` has positive instruction length. -/
theorem indexedReadAtBlock_len_pos (k_src k_mid : Nat) : 0 < (indexedReadAtBlock k_src k_mid).len := by
  simp [indexedReadAtBlock, pushFieldIrred_len_pos]

/-- Execution and quadratic time bound for `indexedReadAtBlock`. -/
theorem indexedReadAtBlock_exec {p : Program} (pre mid : List Word) {k_src k_mid : Nat}
    (hpre : pre.length = k_src) (hmid : mid.length = k_mid)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (indexedReadAtBlock k_src k_mid) p base exits)
    (src : Word) (i : Nat) (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + src.length + fieldsCost mid + i + 10
    ∃ t M', t ≤ 80 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields (pre ++ [src] ++ mid ++ [List.replicate i true]) ++ blanks M)
        t (exits (optBoolExit src[i]?), L, none,
          encodeFields (pre ++ [src] ++ mid ++ [List.replicate i true]) ++ blanks M') := by
  subst hpre hmid; dsimp only; set ui := List.replicate i true; have hui : ui.length = i := List.length_replicate; set ws := pre ++ [src] ++ mid ++ [ui]
  set S := fieldsCost pre + src.length + fieldsCost mid + i + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide); have hws_len : ws.length = pre.length + 1 + mid.length + 1 := by simp [ws]; omega
  have hws_fc : fieldsCost ws ≤ S := by
    simp only [ws, fieldsCost_append, fieldsCost, hui, Nat.add_zero]; dsimp only [S]; omega
  unfold indexedReadAtBlock at h; have i1 := h.seq_left (Or.inl (by decide)); have i2 := h.seq_right.seq_left (Or.inl (by decide))
  have i3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨iRd, iW0, iW1, iW2⟩ := SATUniversalSearch.seq3_parts h.seq_right.seq_right.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws hws_len i1 L M; obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec (ws ++ [[]]) (by simp [hws_len]) i2 L M1
  obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec pre (mid ++ [ui, []]) (fun b => [b]) src [] rfl (by simp) i3 L M2; rw [List.nil_append, flatMap_id_word] at e3
  have hpreM : (pre ++ [src] ++ mid).length = pre.length + 1 + mid.length := by simp; omega
  obtain ⟨t4, R4, ht4, hR4, e4⟩ := acrossFields3_irred_exec_P (pre ++ [src] ++ mid) (hpreM.symm ▸ iRd)
    (L := L) (R := encodeFields [ui, [], src] ++ blanks M3)
    (P := fun R => R = encodeFields [ui, [], src] ++ blanks M3)
    (Bnd := 8 * (i + 2) ^ 2 + 1) (ei := optBoolExit src[i]?)
    (fun hi => by
      obtain ⟨tr, htr, exr⟩ := indexedReadBlock_exec hi i src _ (blanks M3)
      have heq : List.replicate i (some true) ++ [none, none] ++ src.map some ++ [none] ++ blanks M3 =
          encodeFields [ui, [], src] ++ blanks M3 := by
        simp [ui, encodeFields, List.map_replicate, List.append_assoc]
      rw [heq] at exr
      exact ⟨tr, _, htr, rfl, exr⟩)
  rw [hR4] at e4; rw [hpreM] at e4; rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e2
  rw [exits1_app, entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e3
  have h12 : encodeFields ((ws ++ [[]]) ++ [[]]) ++ blanks M2 =
      encodeFields (pre ++ src :: ((mid ++ [ui, []]) ++ [[]])) ++ blanks M2 := by simp [ws, List.append_assoc]
  have h23 : encodeFields (pre ++ src :: ((mid ++ [ui, []]) ++ [src])) ++ blanks M3 =
      encodeFields (pre ++ [src] ++ mid) ++ (encodeFields [ui, [], src] ++ blanks M3) := by
    rw [ef_app]; simp [List.append_assoc]
  have h4w : encodeFields (pre ++ [src] ++ mid) ++ (encodeFields [ui, [], src] ++ blanks M3) =
      encodeFields (ws ++ [[], src]) ++ blanks M3 := by
    rw [ef_app]; simp [ws, List.append_assoc]
  rw [h12] at e2; rw [h23] at e3; have e14 := execComp e1 (execComp e2 (execComp e3 e4)); rw [h4w] at e14
  have ht3_b : t3 ≤ 30 * S ^ 2 := by
    simp only [fieldsCost_append, fieldsCost, hui, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht3
    have hmul : (src.length + 1) * (2 * src.length + 2 * (fieldsCost mid + (i + 2 + 2)) + 2 * (0 + src.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 25 * S ^ 2 :=
      mul_le_mul_sq (by dsimp only [S]; omega) (by dsimp only [S]; omega)
    omega
  have ht4_b : t4 ≤ 20 * S ^ 2 := by
    have hsq : (i + 2) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by dsimp only [S]; omega) 2; simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at ht4
    dsimp only [S] at *; omega
  have ht12_b : t1 + t2 ≤ 6 * S := by
    simp only [fieldsCost_append, fieldsCost, List.length_nil, Nat.add_zero] at ht1 ht2; omega
  have hfin : ∀ {bW : Nat} {eW : Fin 3 → Nat} {dst : Fin 3},
      Installed ((wipeFieldsIrred (pre.length + 1 + mid.length + 1) 2).retarget (fun _ => dst)) p bW eW →
      ∃ tw Mw, tw ≤ 10 * S ∧
        Executes (step p) (bW, L, none, encodeFields (ws ++ [[], src]) ++ blanks M3)
          tw (eW dst, L, none, encodeFields ws ++ blanks Mw) := by
    intro bW eW dst hiW; obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec ws [[], src] hws_len rfl hiW.retarget L M3
    have htw_b : tw ≤ 10 * S := by
      simp only [fieldsCost, List.length_nil, Nat.add_zero] at htw; dsimp only [S] at *; omega
    exact ⟨tw, Mw, htw_b, ew⟩
  cases hs : src[i]? with
  | none =>
      simp only [hs, optBoolExit, exits3_zero] at e14 ⊢; rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e14
      obtain ⟨tw, Mw, htw, ew⟩ := hfin iW0; exact ⟨t1 + (t2 + (t3 + t4)) + tw, Mw, by omega, execComp e14 ew⟩
  | some b =>
      cases b
      · simp only [hs, optBoolExit, exits3_one] at e14 ⊢
        rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e14; obtain ⟨tw, Mw, htw, ew⟩ := hfin iW1
        exact ⟨t1 + (t2 + (t3 + t4)) + tw, Mw, by omega, execComp e14 ew⟩
      · simp only [hs, optBoolExit, exits3_two] at e14 ⊢
        rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e14; obtain ⟨tw, Mw, htw, ew⟩ := hfin iW2
        exact ⟨t1 + (t2 + (t3 + t4)) + tw, Mw, by omega, execComp e14 ew⟩

attribute [irreducible] indexedReadAtBlock

private theorem parseUnary_oc_eq_sc (w : Word) :
    OracleCircuit.parseUnary w = SATCertificate.parseUnary w := by
  induction w with
  | nil => rfl
  | cons b tl ih => cases b <;> simp [OracleCircuit.parseUnary, SATCertificate.parseUnary, ih]

/-- Split a leading unary prefix `1^n 0` from the trailing field `w`:
- Exit `0` (`parseUnary w = none`): leaves `pre ++ [w]` intact.
- Exit `1` (`parseUnary w = some (n, rest)`): replaces `w` with `[rest, 1^n]`. -/
def splitUnaryRelocBlock (k_pre : Nat) : Block 2 :=
  (acrossFields2_irred k_pre headerGenBlock).seq2
    ((wipeFieldsIrred (k_pre + 1) 1).retarget (fun _ => (0 : Fin 2)))
    (((acrossFields1_irred k_pre (tailAfterZeroRelocBlock 1)).seq
      ((pushFieldIrred (k_pre + 3)).seq
        ((mapScanIrred (k_pre + 1) 1 (fun _ => [true])).seq
          ((acrossFields1_irred k_pre (dropFirstAt 3)).seq
            (acrossFields1_irred k_pre (dropFirstAt 2)))))).retarget (fun _ => (1 : Fin 2)))

private theorem splitUnaryRelocBlock_len_pos (k_pre : Nat) : 0 < (splitUnaryRelocBlock k_pre).len := by
  simp [splitUnaryRelocBlock, acrossFields2_irred_len_pos]

private theorem splitUnaryRelocBlock_exec {p : Program} (pre : List Word) {k_pre : Nat}
    (hk : pre.length = k_pre) {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (splitUnaryRelocBlock k_pre) p base exits) (w : Word) (M : Nat) :
    let S := fieldsCost pre + w.length + 10
    match OracleCircuit.parseUnary w with
    | none =>
        ∃ t M', t ≤ 800 * S ^ 2 ∧
          Executes (step p) (base, [], none, encodeFields (pre ++ [w]) ++ blanks M)
            t (exits 0, [], none, encodeFields (pre ++ [w]) ++ blanks M')
    | some (n, rest) =>
        w = List.replicate n true ++ false :: rest ∧
        ∃ t M', t ≤ 800 * S ^ 2 ∧
          Executes (step p) (base, [], none, encodeFields (pre ++ [w]) ++ blanks M)
            t (exits 1, [], none, encodeFields (pre ++ [rest, List.replicate n true]) ++ blanks M') := by
  subst hk; dsimp only; set S := fieldsCost pre + w.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide); unfold splitUnaryRelocBlock at h
  obtain ⟨iHdr, iBad, iGood⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide)); rw [parseUnary_oc_eq_sc]
  cases hp : SATCertificate.parseUnary w with
  | none =>
      obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields2_irred_exec pre iHdr
        (L := []) (R := encodeFields [w] ++ blanks M)
        (P := fun R => ∃ M1, R = encodeFields [w, List.replicate w.length true] ++ blanks M1)
        (Bnd := 40 * (w.length + 10) ^ 2) (ei := 0)
        (fun hi => by
          have hh := headerGenBlock_exec hi w (leftStack pre []) M; rw [hp] at hh; obtain ⟨tf, M1, htf, hex⟩ := hh
          exact ⟨tf, _, htf, ⟨M1, rfl⟩, hex⟩)
      rw [exits2_zero, entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := wipeFieldsIrred_exec (pre ++ [w]) [List.replicate w.length true] (by simp) rfl iBad.retarget [] M1
      have hsq : (w.length + 10) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by dsimp only [S]; omega) 2
      simp only [fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero] at ht1 ht2; have hS_def : fieldsCost pre + w.length + 10 = S := rfl
      exact ⟨t1 + t2, M2, by omega, execComp (by simpa only [ef_app, List.append_assoc, List.cons_append, List.nil_append] using e1) e2⟩
  | some nq =>
      rcases nq with ⟨n, rest⟩
      obtain ⟨t1, R1, ht1, ⟨hw, M1, rfl⟩, e1⟩ := acrossFields2_irred_exec pre iHdr
        (L := []) (R := encodeFields [w] ++ blanks M)
        (P := fun R => w = List.replicate n true ++ false :: rest ∧
          ∃ M1, R = encodeFields [w, List.replicate n true] ++ blanks M1)
        (Bnd := 40 * (w.length + 10) ^ 2) (ei := 1)
        (fun hi => by
          have hh := headerGenBlock_exec hi w (leftStack pre []) M; rw [hp] at hh; obtain ⟨hw, tf, M1, htf, hex⟩ := hh
          exact ⟨tf, _, htf, ⟨hw, M1, rfl⟩, hex⟩)
      have hnr : n + rest.length + 1 = w.length := by
        rw [hw]; simp [List.length_append, List.length_replicate]; omega
      set un := List.replicate n true; have hun : un.length = n := List.length_replicate
      rw [exits2_one, entry_of_pos (by simp [Block.retarget_len, Block.seq_len, acrossFields1_irred_len_pos])] at e1; have ig := iGood.retarget
      have i2 := ig.seq_left (Or.inl (by decide)); have i3 := ig.seq_right.seq_left (Or.inl (by decide)); have i4 := ig.seq_right.seq_right.seq_left (Or.inl (by decide))
      have i5 := ig.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
      have i6 := ig.seq_right.seq_right.seq_right.seq_right
      obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields1_irred_exec pre i2
        (L := []) (R := encodeFields [w, un] ++ blanks M1)
        (P := fun R => ∃ M2, R = encodeFields [w, un, rest] ++ blanks M2)
        (Bnd := 40 * (w.length + fieldsCost [un] + 10) ^ 2)
        (fun hi => by
          obtain ⟨tt, Mt, htt, ext⟩ := tailAfterZeroRelocBlock_exec [un] rfl hi n rest _ M1; rw [← hw] at htt ext
          exact ⟨tt, _, htt, ⟨Mt, rfl⟩, by rwa [entry_of_pos (tailAfterZeroRelocBlock_len_pos 1)]⟩)
      obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec (pre ++ [w, un, rest]) (by simp) i3 [] M2
      obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec (pre ++ [w]) [rest] (fun _ => [true]) un [] (by simp) rfl i4 [] M3
      rw [List.nil_append, flatMap_const_true_word, hun] at e4
      obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields1_irred_exec pre i5
        (L := []) (R := encodeFields [w, un, rest, un] ++ blanks M4)
        (P := fun R => ∃ M5, R = encodeFields [un, rest, un] ++ blanks M5)
        (Bnd := 25 * (w.length + fieldsCost [un, rest, un] + 3 + 10) ^ 2)
        (fun hi => by
          obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 3 hi w [un, rest, un] rfl _ M4
          exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 3)]⟩)
      obtain ⟨t6, R6, ht6, ⟨M6, rfl⟩, e6⟩ := acrossFields1_irred_exec pre i6
        (L := []) (R := encodeFields [un, rest, un] ++ blanks M5)
        (P := fun R => ∃ M6, R = encodeFields [rest, un] ++ blanks M6)
        (Bnd := 25 * (un.length + fieldsCost [rest, un] + 2 + 10) ^ 2)
        (fun hi => by
          obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 2 hi un [rest, un] rfl _ M5
          exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 2)]⟩)
      rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e2; rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e3
      rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e4
      rw [exits1_app, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e5
      have h23 : encodeFields pre ++ (encodeFields [w, un, rest] ++ blanks M2) =
          encodeFields (pre ++ [w, un, rest]) ++ blanks M2 := by rw [ef_app]
      have h34 : encodeFields ((pre ++ [w, un, rest]) ++ [[]]) ++ blanks M3 =
          encodeFields ((pre ++ [w]) ++ un :: ([rest] ++ [[]])) ++ blanks M3 := by simp [List.append_assoc]
      have h45 : encodeFields ((pre ++ [w]) ++ un :: ([rest] ++ [un])) ++ blanks M4 =
          encodeFields pre ++ (encodeFields [w, un, rest, un] ++ blanks M4) := by
        rw [ef_app]; simp [List.append_assoc]
      rw [h23] at e2; rw [h34] at e3; rw [h45] at e4; have hS_def : fieldsCost pre + w.length + 10 = S := rfl
      have ht1_b : t1 ≤ 50 * S ^ 2 := by
        have := Nat.pow_le_pow_left (by omega : w.length + 10 ≤ S) 2; omega
      have ht2_b : t2 ≤ 170 * S ^ 2 := by
        have h2 : (w.length + fieldsCost [un] + 10) ^ 2 ≤ (2 * S) ^ 2 :=
          Nat.pow_le_pow_left (by simp only [fieldsCost, hun, Nat.add_zero]; omega) 2
        rw [Nat.mul_pow] at h2; omega
      have ht3_b : t3 ≤ 10 * S := by simp only [fieldsCost_append, fieldsCost, hun, Nat.add_zero] at ht3; omega
      have ht4_b : t4 ≤ 30 * S ^ 2 := by
        simp only [fieldsCost_append, fieldsCost, hun, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht4
        have hmul : (n + 1) * (2 * n + 2 * (rest.length + 2) + 2 * (0 + n * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 20 * S ^ 2 := mul_le_mul_sq (by omega) (by omega)
        omega
      have ht5_b : t5 ≤ 250 * S ^ 2 := by
        have h2 : (w.length + fieldsCost [un, rest, un] + 3 + 10) ^ 2 ≤ (3 * S) ^ 2 :=
          Nat.pow_le_pow_left (by simp only [fieldsCost, hun, Nat.add_zero]; omega) 2
        rw [Nat.mul_pow] at h2; omega
      have ht6_b : t6 ≤ 150 * S ^ 2 := by
        have h2 : (un.length + fieldsCost [rest, un] + 2 + 10) ^ 2 ≤ (2 * S) ^ 2 :=
          Nat.pow_le_pow_left (by simp only [fieldsCost, hun, Nat.add_zero]; omega) 2
        rw [Nat.mul_pow] at h2; omega
      exact ⟨hw, t1 + (t2 + (t3 + (t4 + (t5 + t6)))), M6, by omega,
        by simpa only [ef_app] using execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))⟩

attribute [irreducible] splitUnaryRelocBlock

/-- Append a constant bit `b` to the penultimate field `vals`, turning `pre ++ [vals, rest]`
into `pre ++ [vals ++ [b], rest]`. -/
def appendBitToPrevBlock (k_vals : Nat) (b : Bool) : Block 1 :=
  (pushFieldIrred (k_vals + 2)).seq
    ((mapScanIrred k_vals 1 (fun c => [c])).seq
      ((appendConstIrred (k_vals + 2) [b]).seq
        ((pushFieldIrred (k_vals + 3)).seq
          ((mapScanIrred (k_vals + 1) 1 (fun c => [c])).seq
            ((acrossFields1_irred k_vals (dropFirstAt 3)).seq
              (acrossFields1_irred k_vals (dropFirstAt 2)))))))

/-- `appendBitToPrevBlock` has positive instruction length. -/
theorem appendBitToPrevBlock_len_pos (k_vals : Nat) (b : Bool) :
    0 < (appendBitToPrevBlock k_vals b).len := by
  simp [appendBitToPrevBlock, pushFieldIrred_len_pos]

/-- Execution and quadratic time bound for `appendBitToPrevBlock`. -/
theorem appendBitToPrevBlock_exec {p : Program} (pre : List Word) {k_vals : Nat}
    (hk : pre.length = k_vals) (b : Bool) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (appendBitToPrevBlock k_vals b) p base exits)
    (vals rest : Word) (M : Nat) :
    let S := fieldsCost pre + vals.length + rest.length + 10
    ∃ t M', t ≤ 600 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [vals, rest]) ++ blanks M)
        t (exits 0, [], none, encodeFields (pre ++ [vals ++ [b], rest]) ++ blanks M') := by
  subst hk; dsimp only; set S := fieldsCost pre + vals.length + rest.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide); have hS_def : fieldsCost pre + vals.length + rest.length + 10 = S := rfl; unfold appendBitToPrevBlock at h
  have i1 := h.seq_left (Or.inl Nat.zero_lt_one); have i2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one); have i4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec (pre ++ [vals, rest]) (by simp) i1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec pre [rest] (fun c => [c]) vals [] rfl rfl i2 [] M1; rw [List.nil_append, flatMap_id_word] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec (pre ++ [vals, rest]) vals [b] (by simp) i3 [] M2
  obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec (pre ++ [vals, rest, vals ++ [b]]) (by simp) i4 [] M3
  obtain ⟨t5, M5, ht5, e5⟩ := mapScanIrred_exec (pre ++ [vals]) [vals ++ [b]] (fun c => [c]) rest [] (by simp) rfl i5 [] M4; rw [List.nil_append, flatMap_id_word] at e5
  obtain ⟨t6, R6, ht6, ⟨M6, rfl⟩, e6⟩ := acrossFields1_irred_exec pre i6
    (L := []) (R := encodeFields [vals, rest, vals ++ [b], rest] ++ blanks M5)
    (P := fun R => ∃ M6, R = encodeFields [rest, vals ++ [b], rest] ++ blanks M6)
    (Bnd := 25 * (vals.length + fieldsCost [rest, vals ++ [b], rest] + 3 + 10) ^ 2)
    (fun hi => by
      obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 3 hi vals [rest, vals ++ [b], rest] rfl _ M5
      exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 3)]⟩)
  obtain ⟨t7, R7, ht7, ⟨M7, rfl⟩, e7⟩ := acrossFields1_irred_exec pre i7
    (L := []) (R := encodeFields [rest, vals ++ [b], rest] ++ blanks M6)
    (P := fun R => ∃ M7, R = encodeFields [vals ++ [b], rest] ++ blanks M7)
    (Bnd := 25 * (rest.length + fieldsCost [vals ++ [b], rest] + 2 + 10) ^ 2)
    (fun hi => by
      obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 2 hi rest [vals ++ [b], rest] rfl _ M6
      exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 2)]⟩)
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1; rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e4; rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e5
  rw [exits1_app, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e6
  have h12 : encodeFields ((pre ++ [vals, rest]) ++ [[]]) ++ blanks M1 =
      encodeFields (pre ++ vals :: ([rest] ++ [[]])) ++ blanks M1 := by simp [List.append_assoc]
  have h23 : encodeFields (pre ++ vals :: ([rest] ++ [vals])) ++ blanks M2 =
      encodeFields ((pre ++ [vals, rest]) ++ [vals]) ++ blanks M2 := by simp [List.append_assoc]
  have h34 : encodeFields ((pre ++ [vals, rest]) ++ [vals ++ [b]]) ++ blanks M3 =
      encodeFields (pre ++ [vals, rest, vals ++ [b]]) ++ blanks M3 := by simp [List.append_assoc]
  have h45 : encodeFields ((pre ++ [vals, rest, vals ++ [b]]) ++ [[]]) ++ blanks M4 =
      encodeFields ((pre ++ [vals]) ++ rest :: ([vals ++ [b]] ++ [[]])) ++ blanks M4 := by simp [List.append_assoc]
  have h56 : encodeFields ((pre ++ [vals]) ++ rest :: ([vals ++ [b]] ++ [rest])) ++ blanks M5 =
      encodeFields pre ++ (encodeFields [vals, rest, vals ++ [b], rest] ++ blanks M5) := by
    rw [ef_app]; simp [List.append_assoc]
  rw [h12] at e1; rw [h23] at e2; rw [h34] at e3; rw [h45] at e4; rw [h56] at e5
  have ht2_b : t2 ≤ 30 * S ^ 2 := by
    simp only [fieldsCost, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht2
    have hmul : (vals.length + 1) * (2 * vals.length + 2 * (rest.length + 2) + 2 * (0 + vals.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 20 * S ^ 2 :=
      mul_le_mul_sq (by omega) (by omega)
    omega
  have ht5_b : t5 ≤ 30 * S ^ 2 := by
    simp only [fieldsCost_append, fieldsCost, List.length_append, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht5
    have hmul : (rest.length + 1) * (2 * rest.length + 2 * (vals.length + 3) + 2 * (0 + rest.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 20 * S ^ 2 :=
      mul_le_mul_sq (by omega) (by omega)
    omega
  have ht6_b : t6 ≤ 250 * S ^ 2 := by
    have h2 : (vals.length + fieldsCost [rest, vals ++ [b], rest] + 3 + 10) ^ 2 ≤ (3 * S) ^ 2 :=
      Nat.pow_le_pow_left (by simp only [fieldsCost, List.length_append, List.length_singleton, Nat.add_zero]; omega) 2
    rw [Nat.mul_pow] at h2; omega
  have ht7_b : t7 ≤ 250 * S ^ 2 := by
    have h2 : (rest.length + fieldsCost [vals ++ [b], rest] + 2 + 10) ^ 2 ≤ (3 * S) ^ 2 :=
      Nat.pow_le_pow_left (by simp only [fieldsCost, List.length_append, List.length_singleton, Nat.add_zero]; omega) 2
    rw [Nat.mul_pow] at h2; omega
  have ht134 : t1 + t3 + t4 ≤ 30 * S := by
    simp only [fieldsCost_append, fieldsCost, List.length_append, List.length_singleton, Nat.add_zero] at ht1 ht3 ht4; omega
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))), M7, by omega,
    by simpa only [ef_app] using execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 e7)))))⟩

attribute [irreducible] appendBitToPrevBlock

/-- Replace `.oracle` gates with `.falsum` (preserving `evalPure`, `WellFormed`, `varCount`,
and never increasing bit-encoding length). -/
def purifyGate : OracleCircuit.Gate → OracleCircuit.Gate
  | .oracle _ => .falsum
  | g => g

/-- Pure-gate projection of a circuit `C` with identical `evalPure` semantics. -/
def purifyCircuit (C : OracleCircuit.Circuit) : OracleCircuit.Circuit :=
  ⟨C.varCount, C.gates.map purifyGate, C.output⟩

/-- `purifyCircuit C` agrees with `C` on every assignment under `emptyOracle`. -/
theorem evalPure_purifyCircuit (C : OracleCircuit.Circuit) (z : Word) :
    evalPure (purifyCircuit C) z = evalPure C z := by
  have hgs : ∀ (gs : List OracleCircuit.Gate) (vals : Word),
      OracleCircuit.evalGates emptyOracle z (gs.map purifyGate) vals =
        OracleCircuit.evalGates emptyOracle z gs vals := by
    intro gs; induction gs with
    | nil => intro vals; rfl
    | cons g gs ih =>
        intro vals; simp only [List.map_cons, OracleCircuit.evalGates]
        have hg : (purifyGate g).eval emptyOracle z vals = g.eval emptyOracle z vals := by
          cases g <;> rfl
        rw [hg]; exact ih _
  simp only [evalPure, OracleCircuit.evaluate, purifyCircuit, hgs]

/-- `purifyCircuit C` never increases circuit bit-encoding length. -/
theorem encode_purifyCircuit_length_le (C : OracleCircuit.Circuit) :
    (OracleCircuit.encode (purifyCircuit C)).length ≤ (OracleCircuit.encode C).length := by
  have hgs : ∀ gs : List OracleCircuit.Gate,
      (OracleCircuit.encodeGates (gs.map purifyGate)).length ≤ (OracleCircuit.encodeGates gs).length := by
    intro gs; induction gs with
    | nil => exact Nat.le_refl 0
    | cons g gs ih =>
        simp only [List.map_cons, OracleCircuit.encodeGates, List.flatMap_cons, List.length_append] at ih ⊢
        have hg : (OracleCircuit.encodeGate (purifyGate g)).length ≤ (OracleCircuit.encodeGate g).length := by
          cases g <;> simp [purifyGate, OracleCircuit.encodeGate]
        omega
  simp only [OracleCircuit.encode, purifyCircuit, List.length_append, List.length_map]; have := hgs C.gates; omega

/-- A circuit is pure if none of its gates are `.oracle` gates. -/
def IsPureCircuit (C : OracleCircuit.Circuit) : Prop :=
  ∀ g ∈ C.gates, match g with | .oracle _ => False | _ => True

/-- `purifyCircuit` always produces a pure (oracle-free) circuit. -/
theorem purifyCircuit_isPure (C : OracleCircuit.Circuit) : IsPureCircuit (purifyCircuit C) := by
  intro g hg; rcases List.mem_map.mp hg with ⟨g0, _, rfl⟩; cases g0 <;> trivial

/-- Functional single-gate evaluator matching `OracleCircuit.Gate.eval emptyOracle` on all pure
gates and halting safely with bounded tape growth on arbitrary malformed words. -/
def evalGateStepFn (z vals rest : Word) : Word × Word :=
  match rest with
  | false :: false :: false :: tl => (vals ++ [false], tl)
  | false :: false :: true :: tl => (vals ++ [true], tl)
  | false :: true :: false :: tl =>
      match OracleCircuit.parseUnary tl with
      | some (i, r) => (vals ++ [OracleCircuit.lookup z i], r)
      | none => (vals, tl)
  | false :: true :: true :: tl =>
      match OracleCircuit.parseUnary tl with
      | some (i, r) => (vals ++ [!OracleCircuit.lookup vals i], r)
      | none => (vals, tl)
  | true :: false :: false :: tl =>
      match OracleCircuit.parseUnary tl with
      | some (i, r1) =>
          match OracleCircuit.parseUnary r1 with
          | some (j, r2) => (vals ++ [OracleCircuit.lookup vals i && OracleCircuit.lookup vals j], r2)
          | none => (vals, r1)
      | none => (vals, tl)
  | _ :: _ :: _ :: tl => (vals, tl)
  | _ => (vals, [])

private theorem evalGateStepFn_encodeGate (z vals tl : Word) (g : OracleCircuit.Gate)
    (hg : match g with | .oracle _ => False | _ => True) :
    evalGateStepFn z vals (OracleCircuit.encodeGate g ++ tl) =
      (vals ++ [g.eval emptyOracle z vals], tl) := by
  cases g with
  | falsum | verum => rfl
  | input i | neg i | conj i j =>
      simp [evalGateStepFn, OracleCircuit.encodeGate, OracleCircuit.Gate.eval, List.append_assoc]
  | oracle _ => exact hg.elim

private theorem evalGateStepFn_bounds (z vals rest : Word) :
    (evalGateStepFn z vals rest).1.length ≤ vals.length + 1 ∧
      (evalGateStepFn z vals rest).2.length ≤ rest.length := by
  have hpu : ∀ {w : Word} {n : Nat} {r : Word}, OracleCircuit.parseUnary w = some (n, r) →
      r.length ≤ w.length := fun {w n r} h => by
    rw [parseUnary_oc_eq_sc] at h; have hw := SATCertificate.parseUnary_sound h; rw [hw, List.length_append, SATCertificate.unary_length]; omega
  match rest with
  | false :: false :: false :: tl | false :: false :: true :: tl => simp [evalGateStepFn]; omega
  | false :: true :: false :: tl | false :: true :: true :: tl =>
      dsimp only [evalGateStepFn]; cases hp : OracleCircuit.parseUnary tl with
      | none => simp; omega
      | some ir => rcases ir with ⟨i, r⟩; have := hpu hp; simp; omega
  | true :: false :: false :: tl =>
      dsimp only [evalGateStepFn]; cases hp1 : OracleCircuit.parseUnary tl with
      | none => simp; omega
      | some ir1 =>
          rcases ir1 with ⟨i, r1⟩; have h1 := hpu hp1
          cases hp2 : OracleCircuit.parseUnary r1 with
          | none => simp [hp2]; omega
          | some jr2 => rcases jr2 with ⟨j, r2⟩; have h2 := hpu hp2; simp [hp2]; omega
  | true :: false :: true :: tl | true :: true :: _ :: tl => simp [evalGateStepFn]; omega
  | [] | [_] | [_, _] => simp [evalGateStepFn]

/-- Total computable circuit evaluator mirroring `evalPure C z` on every pure circuit encoding. -/
def evalCircuitFn (c_enc z : Word) : Bool :=
  match OracleCircuit.parseUnary c_enc with
  | none => false
  | some (_, r1) =>
      match OracleCircuit.parseUnary r1 with
      | none => false
      | some (ng, r2) =>
          match OracleCircuit.parseUnary r2 with
          | none => false
          | some (out, r3) =>
              OracleCircuit.lookup ((fun p : Word × Word => evalGateStepFn z p.1 p.2)^[ng] ([], r3)).1 out

/-- Exact agreement of `evalCircuitFn` with `ConstructiveKarpLipton.evalPure` on every encoded
pure `OracleCircuit.Circuit`. -/
theorem evalCircuitFn_encode {C : OracleCircuit.Circuit} (hPure : IsPureCircuit C) (z : Word) :
    evalCircuitFn (OracleCircuit.encode C) z = evalPure C z := by
  have hloop : ∀ (gs : List OracleCircuit.Gate) (vals : Word),
      (∀ g ∈ gs, match g with | .oracle _ => False | _ => True) →
      ((fun p : Word × Word => evalGateStepFn z p.1 p.2)^[gs.length] (vals, OracleCircuit.encodeGates gs)).1 =
        OracleCircuit.evalGates emptyOracle z gs vals := by
    intro gs; induction gs with
    | nil => intro vals _; rfl
    | cons g gs ih =>
        intro vals hgs; rw [List.length_cons, Function.iterate_succ_apply]
        simp only [OracleCircuit.encodeGates, List.flatMap_cons,
          evalGateStepFn_encodeGate _ _ _ g (hgs g (by simp)), OracleCircuit.evalGates]
        exact ih _ (fun g' hg' => hgs g' (by simp [hg']))
  simp only [evalCircuitFn, OracleCircuit.encode, List.append_assoc,
    OracleCircuit.parseUnary_append, evalPure, OracleCircuit.evaluate]
  rw [hloop C.gates [] hPure]

/-- Helper block: split `1^i` from trailing `rest`, read `src[i]?.getD false` (negated if `neg`),
wipe `1^i`, and append the bit to `vals` at position `k_v`. -/
private def readIdxAppendBlock (k_src k_mid k_v : Nat) (neg : Bool) : Block 1 :=
  (splitUnaryRelocBlock (k_v + 1)).seq2
    (passJump 0)
    (seq3 (indexedReadAtBlock k_src k_mid)
      ((wipeFieldsIrred (k_v + 2) 1).seq (appendBitToPrevBlock k_v neg))
      ((wipeFieldsIrred (k_v + 2) 1).seq (appendBitToPrevBlock k_v neg))
      ((wipeFieldsIrred (k_v + 2) 1).seq (appendBitToPrevBlock k_v (!neg))))

private theorem readIdxAppendBlock_len_pos (k_src k_mid k_v : Nat) (neg : Bool) :
    0 < (readIdxAppendBlock k_src k_mid k_v neg).len := by
  simp [readIdxAppendBlock, splitUnaryRelocBlock_len_pos]

private theorem readIdxAppendBlock_exec {p : Program} (pre preS midS : List Word)
    (src vals rest : Word) {k_src k_mid k_v : Nat} (neg : Bool)
    (hsplit : pre ++ [vals] = preS ++ [src] ++ midS)
    (h1 : preS.length = k_src) (h2 : midS.length + 1 = k_mid) (h3 : pre.length = k_v)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (readIdxAppendBlock k_src k_mid k_v neg) p base exits) (M : Nat) :
    let S := fieldsCost pre + vals.length + rest.length + 10
    let res := match OracleCircuit.parseUnary rest with
      | some (i, r) => (vals ++ [if neg then !OracleCircuit.lookup src i else OracleCircuit.lookup src i], r)
      | none => (vals, rest)
    ∃ t M', t ≤ 5000 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [vals, rest]) ++ blanks M)
        t (exits 0, [], none, encodeFields (pre ++ [res.1, res.2]) ++ blanks M') := by
  subst h1 h2 h3; dsimp only; set S := fieldsCost pre + vals.length + rest.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide)
  have hfc_split : fieldsCost preS + src.length + fieldsCost midS ≤ fieldsCost pre + vals.length + 2 := by
    have := congrArg fieldsCost hsplit; simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at this; omega
  have hlen_split : preS.length + 1 + midS.length = pre.length + 1 := by
    have := congrArg List.length hsplit; simp at this; omega
  unfold readIdxAppendBlock at h; obtain ⟨iSp, i0, i1⟩ := h.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
  have hsp := splitUnaryRelocBlock_exec (pre ++ [vals]) (by simp) iSp rest M
  have hS_sp : (fieldsCost (pre ++ [vals]) + rest.length + 10) ^ 2 ≤ (2 * S) ^ 2 :=
    Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) 2
  rw [Nat.mul_pow] at hS_sp
  cases hp : OracleCircuit.parseUnary rest with
  | none =>
      rw [hp] at hsp; obtain ⟨t1, M1, ht1, e1⟩ := hsp; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 1))] at e1
      have e2 := passJump_exec i0 ([], none, encodeFields ((pre ++ [vals]) ++ [rest]) ++ blanks M1)
      exact ⟨t1 + 1, M1, by omega, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using execComp e1 e2⟩
  | some ir =>
      rcases ir with ⟨i, r⟩; rw [hp] at hsp; obtain ⟨hrest, t1, M1, ht1, e1⟩ := hsp; have hir : i + r.length + 1 = rest.length := by rw [hrest]; simp; omega
      rw [exits2_one, entry_of_pos (by simp [seq3_len, indexedReadAtBlock_len_pos])] at e1
      obtain ⟨iRd, iB0, iB1, iB2⟩ := SATUniversalSearch.seq3_parts i1
        (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
      obtain ⟨t2, M2, ht2, e2⟩ := indexedReadAtBlock_exec preS (midS ++ [r]) rfl (by simp) iRd src i [] M1
      have h12 : encodeFields ((pre ++ [vals]) ++ [r, List.replicate i true]) ++ blanks M1 =
          encodeFields (preS ++ [src] ++ (midS ++ [r]) ++ [List.replicate i true]) ++ blanks M1 := by
        rw [hsplit]; simp [List.append_assoc]
      have h23 : encodeFields (preS ++ [src] ++ (midS ++ [r]) ++ [List.replicate i true]) ++ blanks M2 =
          encodeFields ((pre ++ [vals, r]) ++ [List.replicate i true]) ++ blanks M2 := by
        have : preS ++ [src] ++ (midS ++ [r]) = (preS ++ [src] ++ midS) ++ [r] := by simp [List.append_assoc]
        rw [this, ← hsplit]; simp [List.append_assoc]
      rw [h12] at e1; rw [h23] at e2
      have ht2_b : t2 ≤ 400 * S ^ 2 := by
        have hsq : (fieldsCost preS + src.length + fieldsCost (midS ++ [r]) + i + 10) ^ 2 ≤ (2 * S) ^ 2 :=
          Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) 2
        rw [Nat.mul_pow] at hsq; omega
      have hfin : ∀ (bit : Bool) {bF : Nat} {eF : Fin 1 → Nat},
          Installed ((wipeFieldsIrred (pre.length + 2) 1).seq
            (appendBitToPrevBlock pre.length bit)) p bF eF →
          ∃ tf Mf, tf ≤ 1000 * S ^ 2 ∧
            Executes (step p) (bF, [], none, encodeFields ((pre ++ [vals, r]) ++ [List.replicate i true]) ++ blanks M2)
              tf (eF 0, [], none, encodeFields (pre ++ [vals ++ [bit], r]) ++ blanks Mf) := by
        intro bit bF eF hiF
        obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec (pre ++ [vals, r]) [List.replicate i true]
          (by simp) rfl (hiF.seq_left (Or.inl Nat.zero_lt_one)) [] M2
        obtain ⟨ta, Ma, hta, ea⟩ := appendBitToPrevBlock_exec pre rfl bit hiF.seq_right vals r Mw; rw [exits1_app, entry_of_pos (appendBitToPrevBlock_len_pos _ _)] at ew
        have htw_b : tw ≤ 20 * S := by
          simp only [fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero] at htw; dsimp only [S] at *; omega
        have hta_b : ta ≤ 600 * S ^ 2 :=
          Nat.le_trans hta (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2))
        exact ⟨tw + ta, Ma, by omega, execComp ew ea⟩
      have hpre_eq : encodeFields ((pre ++ [vals]) ++ [rest]) ++ blanks M =
          encodeFields (pre ++ [vals, rest]) ++ blanks M := by simp [List.append_assoc]
      rw [hpre_eq] at e1
      cases hs : src[i]? with
      | none =>
          simp only [hs, optBoolExit, exits3_zero, OracleCircuit.lookup, Option.getD_none, Bool.not_false] at e2 ⊢
          rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e2; obtain ⟨tf, Mf, htf, ef⟩ := hfin neg iB0
          have hbit : (if neg then true else false) = neg := by cases neg <;> rfl
          rw [hbit]; exact ⟨t1 + (t2 + tf), Mf, by omega, execComp e1 (execComp e2 ef)⟩
      | some b =>
          cases b
          · simp only [hs, optBoolExit, exits3_one, OracleCircuit.lookup, Option.getD_some, Bool.not_false] at e2 ⊢
            rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e2; obtain ⟨tf, Mf, htf, ef⟩ := hfin neg iB1
            have hbit : (if neg then true else false) = neg := by cases neg <;> rfl
            rw [hbit]; exact ⟨t1 + (t2 + tf), Mf, by omega, execComp e1 (execComp e2 ef)⟩
          · simp only [hs, optBoolExit, exits3_two, OracleCircuit.lookup, Option.getD_some, Bool.not_true] at e2 ⊢
            rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e2; obtain ⟨tf, Mf, htf, ef⟩ := hfin (!neg) iB2
            have hbit : (if neg then false else true) = !neg := by cases neg <;> rfl
            rw [hbit]; exact ⟨t1 + (t2 + tf), Mf, by omega, execComp e1 (execComp e2 ef)⟩

/-- Helper block for pure gate evaluation on `pre ++ [z, out_u, w_st, vals, rest]`
(`k0 = pre.length`, `k_v = k0 + 3`, `k_r = k0 + 4`). -/
private def evalGateStepBlock (k0 : Nat) : Block 1 :=
  let k_v := k0 + 3
  let k_r := k0 + 4
  let popR : Block 3 := acrossFields3_irred k_r popBitBlock
  let conjBlk : Block 1 :=
    (splitUnaryRelocBlock k_r).seq2 (passJump 0)
      (seq3 (indexedReadAtBlock k_v 1)
        ((wipeFieldsIrred (k_r + 1) 1).seq
          ((splitUnaryRelocBlock k_r).seq2 (passJump 0)
            ((wipeFieldsIrred (k_r + 1) 1).seq (appendBitToPrevBlock k_v false))))
        ((wipeFieldsIrred (k_r + 1) 1).seq
          ((splitUnaryRelocBlock k_r).seq2 (passJump 0)
            ((wipeFieldsIrred (k_r + 1) 1).seq (appendBitToPrevBlock k_v false))))
        ((wipeFieldsIrred (k_r + 1) 1).seq (readIdxAppendBlock k_v 1 k_v false)))
  seq3 popR (passJump 0)
    (seq3 popR (passJump 0)
      (seq3 popR (passJump 0) (appendBitToPrevBlock k_v false) (appendBitToPrevBlock k_v true))
      (seq3 popR (passJump 0)
        (readIdxAppendBlock k0 4 k_v false)
        (readIdxAppendBlock k_v 1 k_v true)))
    (seq3 popR (passJump 0)
      (seq3 popR (passJump 0) conjBlk (passJump 0))
      (seq3 popR (passJump 0) (passJump 0) (passJump 0)))

private theorem evalGateStepBlock_len_pos (k0 : Nat) : 0 < (evalGateStepBlock k0).len := by
  simp [evalGateStepBlock, seq3_len, acrossFields3_irred_len_pos]

private theorem evalGateStepBlock_exec {p : Program} (pre : List Word) {k0 : Nat}
    (hk0 : pre.length = k0) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (evalGateStepBlock k0) p base exits)
    (z out_u w_st vals rest : Word) (M : Nat) :
    let preF := pre ++ [z, out_u, w_st]
    let S := fieldsCost preF + vals.length + rest.length + 10
    ∃ t M', t ≤ 20000 * S ^ 2 ∧
      Executes (step p) (base, [], none, encodeFields (preF ++ [vals, rest]) ++ blanks M)
        t (exits 0, [], none,
          encodeFields (preF ++ [(evalGateStepFn z vals rest).1, (evalGateStepFn z vals rest).2]) ++ blanks M') := by
  subst hk0; dsimp only; set preF := pre ++ [z, out_u, w_st]; set k_v := pre.length + 3; set k_r := pre.length + 4
  set S := fieldsCost preF + vals.length + rest.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide); have hS2_cu : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide)
  have hpreF_len : preF.length = k_v := by simp [preF, k_v]
  have hpreV_len : (preF ++ [vals]).length = k_r := by simp [preF, k_r]
  have hpop : ∀ {bP : Nat} {eP : Fin 3 → Nat} (w : Word) (Mw : Nat),
      w.length ≤ rest.length →
      Installed (acrossFields3_irred k_r popBitBlock) p bP eP →
      ∃ t Mp, t ≤ 40 * S ^ 2 ∧
        Executes (step p) (bP, [], none, encodeFields (preF ++ [vals, w]) ++ blanks Mw)
          t (eP (headBitExit w.head?), [], none, encodeFields (preF ++ [vals, w.tail]) ++ blanks Mp) := by
    intro bP eP w Mw hw hiP
    obtain ⟨tp, R1, htp, ⟨Mp, rfl⟩, ep⟩ := acrossFields3_irred_exec_P (preF ++ [vals]) (hpreV_len.symm ▸ hiP)
      (L := []) (R := encodeFields [w] ++ blanks Mw)
      (P := fun R => ∃ Mp, R = encodeFields [w.tail] ++ blanks Mp)
      (Bnd := 35 * (w.length + 10) ^ 2) (ei := headBitExit w.head?)
      (fun hi => by obtain ⟨t0, M0, ht0, ex0⟩ := popBitBlock_exec hi w _ Mw; exact ⟨t0, _, ht0, ⟨M0, rfl⟩, ex0⟩)
    have hsq : (w.length + 10) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by dsimp only [S]; omega) 2; simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at htp
    exact ⟨tp, Mp, by dsimp only [S] at *; omega, by simpa only [ef_app, List.append_assoc, List.cons_append, List.nil_append] using ep⟩
  unfold evalGateStepBlock at h
  obtain ⟨iP1, iNil1, i0_, i1_⟩ := SATUniversalSearch.seq3_parts h
    (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
  obtain ⟨t1, M1, ht1, e1⟩ := hpop rest M (Nat.le_refl _) iP1
  cases rest with
  | nil =>
      simp only [headBitExit, List.head?_nil, List.tail_nil, exits3_zero, evalGateStepFn] at e1 ⊢; rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at e1
      exact ⟨t1 + 1, M1, by omega, execComp e1 (passJump_exec iNil1 _)⟩
  | cons b1 r1 =>
      have hr1 : r1.length ≤ (b1 :: r1).length := by simp
      cases b1
      · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_one] at e1
        rw [entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e1
        obtain ⟨iP2, iNil2, i00_, i01_⟩ := SATUniversalSearch.seq3_parts i0_
          (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
        obtain ⟨t2, M2, ht2, e2⟩ := hpop r1 M1 hr1 iP2
        cases r1 with
        | nil =>
            simp only [headBitExit, List.head?_nil, List.tail_nil, exits3_zero, evalGateStepFn] at e2 ⊢; rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at e2
            exact ⟨t1 + (t2 + 1), M2, by omega, execComp e1 (execComp e2 (passJump_exec iNil2 _))⟩
        | cons b2 r2 =>
            have hr2 : r2.length ≤ (false :: b2 :: r2).length := by simp; omega
            cases b2
            · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_one] at e2
              rw [entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e2
              obtain ⟨iP3, iNil3, i000, i001⟩ := SATUniversalSearch.seq3_parts i00_
                (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
              obtain ⟨t3, M3, ht3, e3⟩ := hpop r2 M2 hr2 iP3
              cases r2 with
              | nil =>
                  simp only [headBitExit, List.head?_nil, List.tail_nil, exits3_zero, evalGateStepFn] at e3 ⊢; rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at e3
                  exact ⟨t1 + (t2 + (t3 + 1)), M3, by omega, execComp e1 (execComp e2 (execComp e3 (passJump_exec iNil3 _)))⟩
              | cons b3 tl =>
                  have htl : tl.length ≤ (false :: false :: b3 :: tl).length := by simp; omega
                  cases b3
                  · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_one, evalGateStepFn] at e3 ⊢
                    rw [entry_of_pos (appendBitToPrevBlock_len_pos _ _)] at e3; obtain ⟨t4, M4, ht4, e4⟩ := appendBitToPrevBlock_exec preF hpreF_len false i000 vals tl M3
                    have h4 : t4 ≤ 600 * S ^ 2 := Nat.le_trans ht4 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2))
                    exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp e2 (execComp e3 e4))⟩
                  · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_two, evalGateStepFn] at e3 ⊢
                    rw [entry_of_pos (appendBitToPrevBlock_len_pos _ _)] at e3; obtain ⟨t4, M4, ht4, e4⟩ := appendBitToPrevBlock_exec preF hpreF_len true i001 vals tl M3
                    have h4 : t4 ≤ 600 * S ^ 2 := Nat.le_trans ht4 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2))
                    exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp e2 (execComp e3 e4))⟩
            · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_two] at e2
              rw [entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e2
              obtain ⟨iP3, iNil3, i010, i011⟩ := SATUniversalSearch.seq3_parts i01_
                (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
              obtain ⟨t3, M3, ht3, e3⟩ := hpop r2 M2 hr2 iP3
              cases r2 with
              | nil =>
                  simp only [headBitExit, List.head?_nil, List.tail_nil, exits3_zero, evalGateStepFn] at e3 ⊢; rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at e3
                  exact ⟨t1 + (t2 + (t3 + 1)), M3, by omega, execComp e1 (execComp e2 (execComp e3 (passJump_exec iNil3 _)))⟩
              | cons b3 tl =>
                  have htl : tl.length ≤ (false :: true :: b3 :: tl).length := by simp; omega
                  cases b3
                  · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_one, evalGateStepFn] at e3 ⊢
                    rw [entry_of_pos (readIdxAppendBlock_len_pos _ _ _ _)] at e3
                    obtain ⟨t4, M4, ht4, e4⟩ := readIdxAppendBlock_exec preF pre [out_u, w_st, vals] z vals tl false
                      (by simp [preF, List.append_assoc]) rfl rfl hpreF_len i010 M3
                    have h4 : t4 ≤ 5000 * S ^ 2 := Nat.le_trans ht4 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2))
                    exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp e2 (execComp e3 (by simpa only [Bool.false_eq_true, ↓reduceIte] using e4)))⟩
                  · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_two, evalGateStepFn] at e3 ⊢
                    rw [entry_of_pos (readIdxAppendBlock_len_pos _ _ _ _)] at e3
                    obtain ⟨t4, M4, ht4, e4⟩ := readIdxAppendBlock_exec preF preF [] vals vals tl true
                      (by simp) hpreF_len rfl hpreF_len i011 M3
                    have h4 : t4 ≤ 5000 * S ^ 2 := Nat.le_trans ht4 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2))
                    exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp e2 (execComp e3 (by simpa only [↓reduceIte] using e4)))⟩
      · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_two] at e1
        rw [entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e1
        obtain ⟨iP2, iNil2, i10_, i11_⟩ := SATUniversalSearch.seq3_parts i1_
          (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
        obtain ⟨t2, M2, ht2, e2⟩ := hpop r1 M1 hr1 iP2
        cases r1 with
        | nil =>
            simp only [headBitExit, List.head?_nil, List.tail_nil, exits3_zero, evalGateStepFn] at e2 ⊢; rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at e2
            exact ⟨t1 + (t2 + 1), M2, by omega, execComp e1 (execComp e2 (passJump_exec iNil2 _))⟩
        | cons b2 r2 =>
            have hr2 : r2.length ≤ (true :: b2 :: r2).length := by simp; omega
            cases b2
            · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_one] at e2
              rw [entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e2
              obtain ⟨iP3, iNil3, iConj, iOrc⟩ := SATUniversalSearch.seq3_parts i10_
                (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
              obtain ⟨t3, M3, ht3, e3⟩ := hpop r2 M2 hr2 iP3
              cases r2 with
              | nil =>
                  simp only [headBitExit, List.head?_nil, List.tail_nil, exits3_zero, evalGateStepFn] at e3 ⊢; rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at e3
                  exact ⟨t1 + (t2 + (t3 + 1)), M3, by omega, execComp e1 (execComp e2 (execComp e3 (passJump_exec iNil3 _)))⟩
              | cons b3 tl =>
                  have htl : tl.length ≤ (true :: false :: b3 :: tl).length := by simp; omega
                  cases b3
                  · -- `.conj i j`
                    simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_one, evalGateStepFn] at e3 ⊢
                    rw [entry_of_pos (by simp [Block.seq2_len, splitUnaryRelocBlock_len_pos])] at e3
                    obtain ⟨iSp1, iCnil, iCrd⟩ := iConj.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
                    have hsp1 := splitUnaryRelocBlock_exec (preF ++ [vals]) hpreV_len iSp1 tl M3
                    have hS_sp1 : (fieldsCost (preF ++ [vals]) + tl.length + 10) ^ 2 ≤ (2 * S) ^ 2 :=
                      Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) 2
                    rw [Nat.mul_pow] at hS_sp1
                    have he3_eq : encodeFields (preF ++ [vals, tl]) ++ blanks M3 =
                        encodeFields ((preF ++ [vals]) ++ [tl]) ++ blanks M3 := by simp [List.append_assoc]
                    rw [he3_eq] at e3
                    cases hp1 : OracleCircuit.parseUnary tl with
                    | none =>
                        rw [hp1] at hsp1; obtain ⟨t4, M4, ht4, e4⟩ := hsp1; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 1))] at e4
                        exact ⟨t1 + (t2 + (t3 + (t4 + 1))), M4, by omega,
                          by simpa only [List.append_assoc, List.cons_append, List.nil_append] using execComp e1 (execComp e2 (execComp e3 (execComp e4 (passJump_exec iCnil _))))⟩
                    | some ir1 =>
                        rcases ir1 with ⟨i, r1'⟩; rw [hp1] at hsp1; obtain ⟨htl_eq, t4, M4, ht4, e4⟩ := hsp1
                        have hir1 : i + r1'.length + 1 = tl.length := by rw [htl_eq]; simp; omega
                        rw [exits2_one, entry_of_pos (by simp [seq3_len, indexedReadAtBlock_len_pos])] at e4
                        obtain ⟨iRd1, iF0, iF1, iT1⟩ := SATUniversalSearch.seq3_parts iCrd
                          (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
                        obtain ⟨t5, M5, ht5, e5⟩ := indexedReadAtBlock_exec preF [r1'] hpreF_len rfl iRd1 vals i [] M4
                        have h45 : encodeFields ((preF ++ [vals]) ++ [r1', List.replicate i true]) ++ blanks M4 =
                            encodeFields (preF ++ [vals] ++ [r1'] ++ [List.replicate i true]) ++ blanks M4 := by simp [List.append_assoc]
                        have h56 : encodeFields (preF ++ [vals] ++ [r1'] ++ [List.replicate i true]) ++ blanks M5 =
                            encodeFields ((preF ++ [vals, r1']) ++ [List.replicate i true]) ++ blanks M5 := by simp [List.append_assoc]
                        rw [h45] at e4; rw [h56] at e5
                        have ht5_b : t5 ≤ 400 * S ^ 2 := by
                          have h2 : (fieldsCost preF + vals.length + fieldsCost [r1'] + i + 10) ^ 2 ≤ (2 * S) ^ 2 :=
                            Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; dsimp only [S]; omega) 2
                          rw [Nat.mul_pow] at h2; omega
                        have hfalseBranch : ∀ {bB : Nat} {eB : Fin 1 → Nat},
                            Installed ((wipeFieldsIrred (k_r + 1) 1).seq
                              ((splitUnaryRelocBlock k_r).seq2 (passJump 0)
                                ((wipeFieldsIrred (k_r + 1) 1).seq (appendBitToPrevBlock k_v false)))) p bB eB →
                            ∃ tb Mb, tb ≤ 5000 * S ^ 2 ∧
                              Executes (step p) (bB, [], none, encodeFields ((preF ++ [vals, r1']) ++ [List.replicate i true]) ++ blanks M5)
                                tb (eB 0, [], none, encodeFields (preF ++ [
                                  (match OracleCircuit.parseUnary r1' with
                                   | some (_, r2') => (vals ++ [false], r2')
                                   | none => (vals, r1')).1,
                                  (match OracleCircuit.parseUnary r1' with
                                   | some (_, r2') => (vals ++ [false], r2')
                                   | none => (vals, r1')).2]) ++ blanks Mb) := by
                          intro bB eB hiB
                          obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec (preF ++ [vals, r1']) [List.replicate i true] (by simp [preF, k_r]) rfl (hiB.seq_left (Or.inl Nat.zero_lt_one)) [] M5
                          rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, splitUnaryRelocBlock_len_pos])] at ew
                          obtain ⟨iSp2, iN2, iG2⟩ := hiB.seq_right.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
                          have hsp2 := splitUnaryRelocBlock_exec (preF ++ [vals]) hpreV_len iSp2 r1' Mw
                          have htw_b : tw ≤ 20 * S := by
                            simp only [fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero] at htw; dsimp only [S] at *; omega
                          have hS_sp2 : (fieldsCost (preF ++ [vals]) + r1'.length + 10) ^ 2 ≤ (2 * S) ^ 2 :=
                            Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S]; omega) 2
                          rw [Nat.mul_pow] at hS_sp2
                          have hew_eq : encodeFields (preF ++ [vals, r1']) ++ blanks Mw =
                              encodeFields ((preF ++ [vals]) ++ [r1']) ++ blanks Mw := by simp [List.append_assoc]
                          rw [hew_eq] at ew
                          cases hp2 : OracleCircuit.parseUnary r1' with
                          | none =>
                              rw [hp2] at hsp2; obtain ⟨ts, Ms, hts, es⟩ := hsp2; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 1))] at es
                              exact ⟨tw + (ts + 1), Ms, by omega, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using execComp ew (execComp es (passJump_exec iN2 _))⟩
                          | some jr2 =>
                              rcases jr2 with ⟨j, r2'⟩; rw [hp2] at hsp2; obtain ⟨hr1_eq, ts, Ms, hts, es⟩ := hsp2
                              have hjr2 : j + r2'.length + 1 = r1'.length := by rw [hr1_eq]; simp; omega
                              rw [exits2_one, entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at es
                              obtain ⟨tw2, Mw2, htw2, ew2⟩ := wipeFieldsIrred_exec (preF ++ [vals, r2']) [List.replicate j true] (by simp [preF, k_r]) rfl (iG2.seq_left (Or.inl Nat.zero_lt_one)) [] Ms
                              obtain ⟨ta, Ma, hta, ea⟩ := appendBitToPrevBlock_exec preF hpreF_len false iG2.seq_right vals r2' Mw2
                              rw [exits1_app, entry_of_pos (appendBitToPrevBlock_len_pos _ _)] at ew2
                              have htw2_b : tw2 ≤ 20 * S := by simp only [fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero] at htw2; dsimp only [S] at *; omega
                              have hta_b : ta ≤ 600 * S ^ 2 := Nat.le_trans hta (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2))
                              exact ⟨tw + (ts + (tw2 + ta)), Ma, by omega,
                                execComp ew (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using es) (execComp ew2 ea))⟩
                        cases hs : vals[i]? with
                        | none =>
                            simp only [hs, optBoolExit, exits3_zero, OracleCircuit.lookup, Option.getD_none, Bool.false_and] at e5 ⊢
                            rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e5; obtain ⟨tb, Mb, htb, eb⟩ := hfalseBranch iF0
                            exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + tb)))), Mb, by omega, execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 eb))))⟩
                        | some bv =>
                            cases bv
                            · simp only [hs, optBoolExit, exits3_one, OracleCircuit.lookup, Option.getD_some, Bool.false_and] at e5 ⊢
                              rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e5; obtain ⟨tb, Mb, htb, eb⟩ := hfalseBranch iF1
                              exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + tb)))), Mb, by omega, execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 eb))))⟩
                            · simp only [hs, optBoolExit, exits3_two, OracleCircuit.lookup, Option.getD_some, Bool.true_and] at e5 ⊢
                              rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e5
                              obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec (preF ++ [vals, r1']) [List.replicate i true] (by simp [preF, k_r]) rfl (iT1.seq_left (Or.inl Nat.zero_lt_one)) [] M5
                              obtain ⟨tr, Mr, htr, er⟩ := readIdxAppendBlock_exec preF preF [] vals vals r1' false (by simp) hpreF_len rfl hpreF_len iT1.seq_right Mw
                              rw [exits1_app, entry_of_pos (readIdxAppendBlock_len_pos _ _ _ _)] at ew
                              have htw_b : tw ≤ 20 * S := by simp only [fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero] at htw; dsimp only [S] at *; omega
                              have htr_b : tr ≤ 5000 * S ^ 2 := Nat.le_trans htr (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S]; omega) 2))
                              exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + (tw + tr))))), Mr, by omega,
                                execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp ew (by simpa only [Bool.false_eq_true, ↓reduceIte, OracleCircuit.lookup] using er))))))⟩
                  · -- Non-pure/oracle tag `101`: no-op leaving `(vals, tl)`
                    simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_two, evalGateStepFn] at e3 ⊢; rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at e3
                    exact ⟨t1 + (t2 + (t3 + 1)), M3, by omega, execComp e1 (execComp e2 (execComp e3 (passJump_exec iOrc _)))⟩
            · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_two] at e2
              rw [entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e2
              obtain ⟨iP3, iNil3, i110, i111⟩ := SATUniversalSearch.seq3_parts i11_
                (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
              obtain ⟨t3, M3, ht3, e3⟩ := hpop r2 M2 hr2 iP3
              cases r2 with
              | nil =>
                  simp only [headBitExit, List.head?_nil, List.tail_nil, exits3_zero, evalGateStepFn] at e3 ⊢; rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at e3
                  exact ⟨t1 + (t2 + (t3 + 1)), M3, by omega, execComp e1 (execComp e2 (execComp e3 (passJump_exec iNil3 _)))⟩
              | cons b3 tl =>
                  cases b3
                  · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_one, evalGateStepFn] at e3 ⊢
                    rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at e3
                    exact ⟨t1 + (t2 + (t3 + 1)), M3, by omega, execComp e1 (execComp e2 (execComp e3 (passJump_exec i110 _)))⟩
                  · simp only [headBitExit, List.head?_cons, List.tail_cons, exits3_two, evalGateStepFn] at e3 ⊢
                    rw [entry_of_pos (passJump_len_pos (0 : Fin 1))] at e3
                    exact ⟨t1 + (t2 + (t3 + 1)), M3, by omega, execComp e1 (execComp e2 (execComp e3 (passJump_exec i111 _)))⟩

attribute [irreducible] evalGateStepBlock

/-- Evaluate `evalCircuitFn c_enc z` on `pre ++ [c_enc, z]` (`pre.length = k0`), restoring
`pre ++ [c_enc, z]` and exiting `1` if `true`, `0` if `false`. -/
def evalPureCircuitAtBlock (k0 : Nat) : Block 2 :=
  let fail1 : Block 2 := (wipeFieldsIrred (k0 + 2) 1).retarget (fun _ => (0 : Fin 2))
  let fail3 : Block 2 := (wipeFieldsIrred (k0 + 2) 3).retarget (fun _ => (0 : Fin 2))
  (pushFieldIrred (k0 + 2)).seq
    ((mapScanIrred k0 1 (fun b => [b])).seq
      ((splitUnaryRelocBlock (k0 + 2)).seq2 fail1
        ((wipeFieldsIrred (k0 + 3) 1).seq
          ((splitUnaryRelocBlock (k0 + 2)).seq2 fail1
            ((pushFieldIrred (k0 + 4)).seq
              ((mapScanIrred (k0 + 2) 1 (fun b => [b])).seq
                ((splitUnaryRelocBlock (k0 + 4)).seq2 fail3
                  ((acrossFields1_irred (k0 + 2) (dropFirstAt 3)).seq
                    ((pushFieldIrred (k0 + 5)).seq
                      ((mapScanIrred (k0 + 2) 2 (fun _ => [true])).seq
                        ((pushFieldIrred (k0 + 6)).seq
                          ((pushFieldIrred (k0 + 7)).seq
                            ((mapScanIrred (k0 + 3) 3 (fun b => [b])).seq
                              ((acrossFields1_irred (k0 + 2) (dropFirstAt 5)).seq
                                ((acrossFields1_irred (k0 + 2) (dropFirstAt 4)).seq
                                  ((runWheelAt (k0 + 3) (evalGateStepBlock (k0 + 1))).seq
                                    ((pushFieldIrred (k0 + 6)).seq
                                      ((mapScanIrred (k0 + 2) 3 (fun _ => [true])).seq
                                        (seq3 (indexedReadAtBlock (k0 + 4) 1)
                                          ((wipeFieldsIrred (k0 + 2) 5).retarget (fun _ => (0 : Fin 2)))
                                          ((wipeFieldsIrred (k0 + 2) 5).retarget (fun _ => (0 : Fin 2)))
                                          ((wipeFieldsIrred (k0 + 2) 5).retarget (fun _ => (1 : Fin 2))))))))))))))))))))))

private theorem evalPureCircuitAtBlock_len_pos (k0 : Nat) : 0 < (evalPureCircuitAtBlock k0).len := by
  simp [evalPureCircuitAtBlock, pushFieldIrred_len_pos]

set_option maxHeartbeats 1600000 in
private theorem evalPureCircuitAtBlock_exec {p : Program} (pre : List Word) {k0 : Nat}
    (hk0 : pre.length = k0) {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (evalPureCircuitAtBlock k0) p base exits) (c_enc z : Word) (M : Nat) :
    let S := fieldsCost pre + c_enc.length + z.length + 10
    ∃ t M', t ≤ 300000 * S ^ 3 ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [c_enc, z]) ++ blanks M)
        t (exits (if evalCircuitFn c_enc z then 1 else 0), [], none,
          encodeFields (pre ++ [c_enc, z]) ++ blanks M') := by
  subst hk0; dsimp only; set S := fieldsCost pre + c_enc.length + z.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide); have hS2_cu : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide)
  have hS_def : fieldsCost pre + c_enc.length + z.length + 10 = S := rfl; set pz := pre ++ [c_enc, z]
  have hpz_len : pz.length = pre.length + 2 := by simp [pz]
  have hpz_fc : fieldsCost pz ≤ S := by simp only [pz, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
  unfold evalPureCircuitAtBlock at h; have i1 := h.seq_left (Or.inl (by decide)); have i2 := h.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨iSp1, iF1, iC1⟩ := h.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec pz hpz_len i1 [] M; obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec pre [z] (fun b => [b]) c_enc [] rfl rfl i2 [] M1
  rw [List.nil_append, flatMap_id_word] at e2; rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1
  rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, splitUnaryRelocBlock_len_pos])] at e2
  have e12 : Executes (step p) (base, [], none, encodeFields pz ++ blanks M) (t1 + t2)
      (_, [], none, encodeFields (pz ++ [c_enc]) ++ blanks M2) :=
    execComp (by simpa only [pz, List.append_assoc, List.cons_append, List.nil_append] using e1)
      (by simpa only [pz, List.append_assoc, List.cons_append, List.nil_append] using e2)
  have ht12 : t1 + t2 ≤ 40 * S ^ 2 := by
    simp only [fieldsCost, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht1 ht2
    have hmul : (c_enc.length + 1) * (2 * c_enc.length + 2 * (z.length + 2) + 2 * (0 + c_enc.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 25 * S ^ 2 :=
      mul_le_mul_sq (by omega) (by omega)
    omega
  have hsp1 := splitUnaryRelocBlock_exec pz hpz_len iSp1 c_enc M2; have hS_sp1 : (fieldsCost pz + c_enc.length + 10) ^ 2 ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  rw [Nat.mul_pow] at hS_sp1; unfold evalCircuitFn
  cases hp1 : OracleCircuit.parseUnary c_enc with
  | none =>
      rw [hp1] at hsp1; obtain ⟨t3, M3, ht3, e3⟩ := hsp1; rw [exits2_zero, entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e3
      obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec pz [c_enc] hpz_len rfl iF1.retarget [] M3
      have htw_b : tw ≤ 10 * S := by simp only [fieldsCost, Nat.add_zero] at htw; omega
      exact ⟨t1 + t2 + (t3 + tw), Mw, by omega, execComp e12 (execComp e3 ew)⟩
  | some vr1 =>
      rcases vr1 with ⟨vc, r1⟩; rw [hp1] at hsp1; obtain ⟨hc_eq, t3, M3, ht3, e3⟩ := hsp1; have hr1_le : vc + r1.length + 1 = c_enc.length := by rw [hc_eq]; simp; omega
      rw [exits2_one, entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e3
      obtain ⟨t4, M4, ht4, e4⟩ := wipeFieldsIrred_exec (pz ++ [r1]) [List.replicate vc true] (by simp [hpz_len]) rfl (iC1.seq_left (Or.inl (by decide))) [] M3
      rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, splitUnaryRelocBlock_len_pos])] at e4
      have ht4_b : t4 ≤ 20 * S := by simp only [fieldsCost_append, fieldsCost, List.length_replicate, Nat.add_zero] at ht4; omega
      obtain ⟨iSp2, iF2, iC2⟩ := iC1.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide)); have hsp2 := splitUnaryRelocBlock_exec pz hpz_len iSp2 r1 M4
      have hS_sp2 : (fieldsCost pz + r1.length + 10) ^ 2 ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2; rw [Nat.mul_pow] at hS_sp2
      cases hp2 : OracleCircuit.parseUnary r1 with
      | none =>
          rw [hp2] at hsp2; obtain ⟨t5, M5, ht5, e5⟩ := hsp2; rw [exits2_zero, entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e5
          obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec pz [r1] hpz_len rfl iF2.retarget [] M5
          have htw_b : tw ≤ 10 * S := by simp only [fieldsCost, Nat.add_zero] at htw; omega
          have he34 : encodeFields (pz ++ [r1, List.replicate vc true]) ++ blanks M3 =
              encodeFields ((pz ++ [r1]) ++ [List.replicate vc true]) ++ blanks M3 := by simp [List.append_assoc]
          rw [he34] at e3; simp only [hp1, hp2, Bool.false_eq_true, ↓reduceIte]
          exact ⟨t1 + t2 + (t3 + (t4 + (t5 + tw))), Mw, by omega,
            execComp e12 (execComp e3 (execComp e4 (execComp e5 ew)))⟩
      | some ngr2 =>
          rcases ngr2 with ⟨ng, r2⟩; rw [hp2] at hsp2; obtain ⟨hr1_eq, t5, M5, ht5, e5⟩ := hsp2
          have hr2_le : ng + r2.length + 1 = r1.length := by rw [hr1_eq]; simp; omega
          set ung := List.replicate ng true; have hung : ung.length = ng := List.length_replicate
          rw [exits2_one, entry_of_pos (by simp [Block.seq_len, pushFieldIrred_len_pos])] at e5
          have j1 := iC2.seq_left (Or.inl (by decide)); have j2 := iC2.seq_right.seq_left (Or.inl (by decide))
          obtain ⟨iSp3, iF3, iC3⟩ := iC2.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
          obtain ⟨t6, M6, ht6, e6⟩ := pushFieldIrred_exec (pz ++ [r2, ung]) (by simp [hpz_len]) j1 [] M5
          obtain ⟨t7, M7, ht7, e7⟩ := mapScanIrred_exec pz [ung] (fun b => [b]) r2 [] hpz_len rfl j2 [] M6
          rw [List.nil_append, flatMap_id_word] at e7; rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e6
          rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, splitUnaryRelocBlock_len_pos])] at e7
          have ht67 : t6 + t7 ≤ 40 * S ^ 2 := by
            simp only [fieldsCost_append, fieldsCost, hung, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht6 ht7
            have hmul : (r2.length + 1) * (2 * r2.length + 2 * (ng + 2) + 2 * (0 + r2.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 25 * S ^ 2 := mul_le_mul_sq (by omega) (by omega)
            omega
          have h34_b : encodeFields (pz ++ [r1, List.replicate vc true]) ++ blanks M3 =
              encodeFields ((pz ++ [r1]) ++ [List.replicate vc true]) ++ blanks M3 := by simp [List.append_assoc]
          have h67_b : encodeFields ((pz ++ [r2, ung]) ++ [[]]) ++ blanks M6 =
              encodeFields (pz ++ r2 :: ([ung] ++ [[]])) ++ blanks M6 := by simp [List.append_assoc]
          have h78_b : encodeFields (pz ++ r2 :: ([ung] ++ [r2])) ++ blanks M7 =
              encodeFields ((pz ++ [r2, ung]) ++ [r2]) ++ blanks M7 := by simp [List.append_assoc]
          rw [h34_b] at e3; rw [h67_b] at e6; rw [h78_b] at e7; have e_mid := execComp (execComp e12 (execComp e3 e4)) (execComp e5 (execComp e6 e7))
          have hsp3 := splitUnaryRelocBlock_exec (pz ++ [r2, ung]) (by simp [hpz_len]) iSp3 r2 M7
          have hS_sp3 : (fieldsCost (pz ++ [r2, ung]) + r2.length + 10) ^ 2 ≤ (3 * S) ^ 2 :=
            Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, hung, Nat.add_zero]; omega) 2
          rw [Nat.mul_pow] at hS_sp3
          cases hp3 : OracleCircuit.parseUnary r2 with
          | none =>
              rw [hp3] at hsp3; obtain ⟨t8, M8, ht8, e8⟩ := hsp3; rw [exits2_zero, entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e8
              obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec pz [r2, ung, r2] hpz_len rfl iF3.retarget [] M8
              have htw_b : tw ≤ 20 * S := by simp only [fieldsCost, hung, Nat.add_zero] at htw; omega
              have h8w : encodeFields ((pz ++ [r2, ung]) ++ [r2]) ++ blanks M8 =
                  encodeFields (pz ++ [r2, ung, r2]) ++ blanks M8 := by simp [List.append_assoc]
              rw [h8w] at e8; simp only [hp1, hp2, hp3, Bool.false_eq_true, ↓reduceIte]
              exact ⟨((t1 + t2 + (t3 + t4)) + (t5 + (t6 + t7))) + (t8 + tw), Mw, by omega, execComp e_mid (execComp e8 ew)⟩
          | some outr3 =>
              rcases outr3 with ⟨out, r3⟩; rw [hp3] at hsp3; obtain ⟨hr2_eq, t8, M8, ht8, e8⟩ := hsp3
              have hr3_le : out + r3.length + 1 = r2.length := by rw [hr2_eq]; simp; omega
              set uout := List.replicate out true; have huout : uout.length = out := List.length_replicate
              rw [exits2_one, entry_of_pos (by simp [Block.seq_len, acrossFields1_irred_len_pos])] at e8; have k1 := iC3.seq_left (Or.inl (by decide))
              have k2 := iC3.seq_right.seq_left (Or.inl (by decide)); have k3 := iC3.seq_right.seq_right.seq_left (Or.inl (by decide))
              have k4 := iC3.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
              have k5 := iC3.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
              have k6 := iC3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
              have k7 := iC3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
              have k8 := iC3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
              have k9 := iC3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
              have k10 := iC3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
              have k11 := iC3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
              obtain ⟨iRd, iW0, iW1, iW2⟩ := SATUniversalSearch.seq3_parts
                iC3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
                (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
              -- Shuffle `[r2, ung, r3, uout]` into `[uout, ung, [], r3]`
              obtain ⟨ta1, R1, hta1, ⟨Ma1, rfl⟩, ea1⟩ := acrossFields1_irred_exec pz (hpz_len.symm ▸ k1)
                (L := []) (R := encodeFields [r2, ung, r3, uout] ++ blanks M8)
                (P := fun R => ∃ Ma1, R = encodeFields [ung, r3, uout] ++ blanks Ma1)
                (Bnd := 25 * (r2.length + fieldsCost [ung, r3, uout] + 3 + 10) ^ 2)
                (fun hi => by obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 3 hi r2 [ung, r3, uout] rfl _ M8; exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 3)]⟩)
              rw [hpz_len] at ea1; obtain ⟨ta2, Ma2, hta2, ea2⟩ := pushFieldIrred_exec (pz ++ [ung, r3, uout]) (by simp [hpz_len]) k2 [] Ma1
              obtain ⟨ta3, Ma3, hta3, ea3⟩ := mapScanIrred_exec pz [r3, uout] (fun _ => [true]) ung [] hpz_len rfl k3 [] Ma2
              rw [List.nil_append, flatMap_const_true_word, hung] at ea3
              obtain ⟨ta4, Ma4, hta4, ea4⟩ := pushFieldIrred_exec (pz ++ [ung, r3, uout, ung]) (by simp [hpz_len]) k4 [] Ma3
              obtain ⟨ta5, Ma5, hta5, ea5⟩ := pushFieldIrred_exec (pz ++ [ung, r3, uout, ung, []]) (by simp [hpz_len]) k5 [] Ma4
              obtain ⟨ta6, Ma6, hta6, ea6⟩ := mapScanIrred_exec (pz ++ [ung]) [uout, ung, []] (fun b => [b]) r3 [] (by simp [hpz_len]) rfl k6 [] Ma5
              rw [List.nil_append, flatMap_id_word] at ea6
              obtain ⟨ta7, R7, hta7, ⟨Ma7, rfl⟩, ea7⟩ := acrossFields1_irred_exec pz (hpz_len.symm ▸ k7)
                (L := []) (R := encodeFields [ung, r3, uout, ung, [], r3] ++ blanks Ma6)
                (P := fun R => ∃ Ma7, R = encodeFields [r3, uout, ung, [], r3] ++ blanks Ma7)
                (Bnd := 25 * (ung.length + fieldsCost [r3, uout, ung, [], r3] + 5 + 10) ^ 2)
                (fun hi => by obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 5 hi ung [r3, uout, ung, [], r3] rfl _ Ma6; exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 5)]⟩)
              rw [hpz_len] at ea7
              obtain ⟨ta8, R8, hta8, ⟨Ma8, rfl⟩, ea8⟩ := acrossFields1_irred_exec pz (hpz_len.symm ▸ k8)
                (L := []) (R := encodeFields [r3, uout, ung, [], r3] ++ blanks Ma7)
                (P := fun R => ∃ Ma8, R = encodeFields [uout, ung, [], r3] ++ blanks Ma8)
                (Bnd := 25 * (r3.length + fieldsCost [uout, ung, [], r3] + 4 + 10) ^ 2)
                (fun hi => by obtain ⟨td, Md, htd, exd⟩ := dropFirstAt_exec 4 hi r3 [uout, ung, [], r3] rfl _ Ma7; exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (dropFirstAt_len_pos 4)]⟩)
              rw [hpz_len] at ea8
              -- Run `ng` gate evaluation steps
              let stepFn := fun p : Word × Word => evalGateStepFn z p.1 p.2
              have hiter_b : ∀ j, (stepFn^[j] ([], r3)).1.length ≤ j ∧ (stepFn^[j] ([], r3)).2.length ≤ r3.length := fun j => by
                induction j with
                | zero => simp
                | succ j ih =>
                    rw [Function.iterate_succ_apply']; have hb := evalGateStepFn_bounds z (stepFn^[j] ([], r3)).1 (stepFn^[j] ([], r3)).2; dsimp only [stepFn] at hb ih ⊢
                    exact ⟨by omega, by omega⟩
              let Rel (j : Nat) (R_cur : List Symbol) : Prop :=
                ∃ Mc, R_cur = encodeFields [(stepFn^[j] ([], r3)).1, (stepFn^[j] ([], r3)).2] ++ blanks Mc
              let Bnd := 20000 * (3 * S) ^ 2
              have hpzu_len : (pz ++ [uout]).length = pre.length + 3 := by simp [hpz_len]
              obtain ⟨ta9, R9, hta9, ⟨Ma9, rfl⟩, ea9⟩ := runWheelAt_exec (evalGateStepBlock_len_pos (pre.length + 1))
                (pz ++ [uout]) ng Rel Bnd
                (fun j {bI eI} hj hiI w_st R_in hw_st ⟨Mc, hRin⟩ => by
                  subst hRin
                  obtain ⟨ts, Ms, hts, exs⟩ := evalGateStepBlock_exec (pre ++ [c_enc]) (by simp) hiI z uout w_st
                    (stepFn^[j] ([], r3)).1 (stepFn^[j] ([], r3)).2 Mc
                  have hb := hiter_b j
                  have hSs : fieldsCost ((pre ++ [c_enc]) ++ [z, uout, w_st]) + (stepFn^[j] ([], r3)).1.length + (stepFn^[j] ([], r3)).2.length + 10 ≤ 3 * S := by
                    simp only [fieldsCost_append, fieldsCost, huout, hw_st, Nat.add_zero]; omega
                  have hts' : ts ≤ Bnd := Nat.le_trans hts (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSs 2))
                  have h_in : encodeFields (((pre ++ [c_enc]) ++ [z, uout, w_st]) ++ [(stepFn^[j] ([], r3)).1, (stepFn^[j] ([], r3)).2]) ++ blanks Mc =
                      encodeFields (pz ++ [uout]) ++ (w_st.map some ++ none :: (encodeFields [(stepFn^[j] ([], r3)).1, (stepFn^[j] ([], r3)).2] ++ blanks Mc)) := by
                    simp [pz, encodeFields_append, encodeFields, List.append_assoc]
                  have h_out : encodeFields (((pre ++ [c_enc]) ++ [z, uout, w_st]) ++ [(evalGateStepFn z (stepFn^[j] ([], r3)).1 (stepFn^[j] ([], r3)).2).1, (evalGateStepFn z (stepFn^[j] ([], r3)).1 (stepFn^[j] ([], r3)).2).2]) ++ blanks Ms =
                      encodeFields (pz ++ [uout]) ++ (w_st.map some ++ none :: (encodeFields [(stepFn^[j + 1] ([], r3)).1, (stepFn^[j + 1] ([], r3)).2] ++ blanks Ms)) := by
                    rw [Function.iterate_succ_apply']; simp [stepFn, pz, encodeFields_append, encodeFields, List.append_assoc]
                  rw [h_in, h_out] at exs
                  exact ⟨ts, _, hts', ⟨Ms, rfl⟩, exs⟩)
                (hpzu_len.symm ▸ k9) (encodeFields [[], r3] ++ blanks Ma8) ⟨Ma8, rfl⟩
              rw [hpzu_len] at ea9; set vals := (stepFn^[ng] ([], r3)).1; set rfin := (stepFn^[ng] ([], r3)).2; obtain ⟨hvl, hrl⟩ := hiter_b ng
              change vals.length ≤ ng at hvl; change rfin.length ≤ r3.length at hrl
              obtain ⟨ta10, Ma10, hta10, ea10⟩ := pushFieldIrred_exec (pz ++ [uout, ung, vals, rfin]) (by simp [hpz_len]) k10 [] Ma9
              obtain ⟨ta11, Ma11, hta11, ea11⟩ := mapScanIrred_exec pz [ung, vals, rfin] (fun _ => [true]) uout [] hpz_len rfl k11 [] Ma10
              rw [List.nil_append, flatMap_const_true_word, huout] at ea11
              obtain ⟨ta12, Ma12, hta12, ea12⟩ := indexedReadAtBlock_exec (pz ++ [uout, ung]) [rfin] (by simp [hpz_len]) rfl iRd vals out [] Ma11
              rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at ea1; rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at ea2
              rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at ea3
              rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at ea4; rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at ea5
              rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at ea6
              rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at ea7; rw [exits1_app, entry_seq, entry_of_pos (by simp [runWheelAt])] at ea8
              rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at ea9
              rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at ea10
              rw [exits1_app, entry_of_pos (by simp [seq3_len, indexedReadAtBlock_len_pos])] at ea11
              have hBnd : Bnd = 180000 * S ^ 2 := by dsimp only [Bnd]; rw [Nat.mul_pow]; ring
              have hta9_b : ta9 ≤ 200000 * S ^ 3 := by
                have hstep : 2 * fieldsCost (pz ++ [uout]) + (3 * ng + 4) + 1 + Bnd ≤ 200000 * S ^ 2 := by
                  simp only [fieldsCost_append, fieldsCost, huout, Nat.add_zero]; omega
                have hmul : (ng + 1) * (2 * fieldsCost (pz ++ [uout]) + (3 * ng + 4) + 1 + Bnd) ≤ 200000 * S ^ 3 := by
                  calc _ ≤ S * (200000 * S ^ 2) := Nat.mul_le_mul (by omega) hstep
                    _ = 200000 * S ^ 3 := by rw [Nat.mul_left_comm, Nat.mul_comm S (S ^ 2), ← Nat.pow_succ]
                exact Nat.le_trans hta9 hmul
              have hta_small : ta1 + ta2 + ta3 + ta4 + ta5 + ta6 + ta7 + ta8 + ta10 + ta11 + ta12 ≤ 20000 * S ^ 2 := by
                have hb1 : ta1 ≤ 500 * S ^ 2 := by
                  have h2 : (r2.length + fieldsCost [ung, r3, uout] + 3 + 10) ^ 2 ≤ (4 * S) ^ 2 :=
                    Nat.pow_le_pow_left (by simp only [fieldsCost, hung, huout, Nat.add_zero]; omega) 2
                  rw [Nat.mul_pow] at h2; omega
                have hb7 : ta7 ≤ 700 * S ^ 2 := by
                  have h2 : (ung.length + fieldsCost [r3, uout, ung, [], r3] + 5 + 10) ^ 2 ≤ (5 * S) ^ 2 :=
                    Nat.pow_le_pow_left (by simp only [fieldsCost, hung, huout, List.length_nil, Nat.add_zero]; omega) 2
                  rw [Nat.mul_pow] at h2; omega
                have hb8 : ta8 ≤ 700 * S ^ 2 := by
                  have h2 : (r3.length + fieldsCost [uout, ung, [], r3] + 4 + 10) ^ 2 ≤ (5 * S) ^ 2 :=
                    Nat.pow_le_pow_left (by simp only [fieldsCost, hung, huout, List.length_nil, Nat.add_zero]; omega) 2
                  rw [Nat.mul_pow] at h2; omega
                have hb12 : ta12 ≤ 4000 * S ^ 2 := by
                  have h2 : (fieldsCost (pz ++ [uout, ung]) + vals.length + fieldsCost [rfin] + out + 10) ^ 2 ≤ (6 * S) ^ 2 :=
                    Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, hung, huout, Nat.add_zero]; omega) 2
                  rw [Nat.mul_pow] at h2; omega
                have hb3 : ta3 ≤ 40 * S ^ 2 := by
                  simp only [fieldsCost_append, fieldsCost, hung, huout, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at hta3
                  have hmul : (ng + 1) * (2 * ng + 2 * (r3.length + 2 + (out + 2)) + 2 * (0 + ng * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 25 * S ^ 2 :=
                    mul_le_mul_sq (by omega) (by omega)
                  omega
                have hb6 : ta6 ≤ 40 * S ^ 2 := by
                  simp only [fieldsCost_append, fieldsCost, hung, huout, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at hta6
                  have hmul : (r3.length + 1) * (2 * r3.length + 2 * (out + 2 + (ng + 2 + 2)) + 2 * (0 + r3.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 25 * S ^ 2 :=
                    mul_le_mul_sq (by omega) (by omega)
                  omega
                have hb11 : ta11 ≤ 40 * S ^ 2 := by
                  simp only [fieldsCost_append, fieldsCost, hung, huout, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at hta11
                  have hmul : (out + 1) * (2 * out + 2 * (ng + 2 + (vals.length + 2 + (rfin.length + 2))) + 2 * (0 + out * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 30 * S ^ 2 :=
                    mul_le_mul_sq (by omega) (by omega)
                  omega
                have hb24510 : ta2 + ta4 + ta5 + ta10 ≤ 50 * S := by
                  simp only [fieldsCost_append, fieldsCost, hung, huout, List.length_nil, Nat.add_zero] at hta2 hta4 hta5 hta10; omega
                omega
              have h89 : encodeFields pz ++ (encodeFields [uout, ung, [], r3] ++ blanks Ma8) =
                  encodeFields (pz ++ [uout]) ++ (encodeFields [ung] ++ (encodeFields [[], r3] ++ blanks Ma8)) := by
                rw [ef_app, ef_app, ef_app]; simp [List.append_assoc]
              have h910 : encodeFields (pz ++ [uout]) ++ (encodeFields [ung] ++ (encodeFields [vals, rfin] ++ blanks Ma9)) =
                  encodeFields (pz ++ [uout, ung, vals, rfin]) ++ blanks Ma9 := by
                rw [ef_app, ef_app]; simp [List.append_assoc]
              have h1112 : encodeFields (pz ++ uout :: ([ung, vals, rfin] ++ [uout])) ++ blanks Ma11 =
                  encodeFields ((pz ++ [uout, ung]) ++ [vals] ++ [rfin] ++ [uout]) ++ blanks Ma11 := by
                simp [List.append_assoc]
              have h8_a1 : encodeFields ((pz ++ [r2, ung]) ++ [r3, uout]) ++ blanks M8 =
                  encodeFields pz ++ (encodeFields [r2, ung, r3, uout] ++ blanks M8) := by rw [ef_app]; simp [List.append_assoc]
              have ha1_a2 : encodeFields pz ++ (encodeFields [ung, r3, uout] ++ blanks Ma1) =
                  encodeFields (pz ++ [ung, r3, uout]) ++ blanks Ma1 := by rw [ef_app]
              have ha2_a3 : encodeFields ((pz ++ [ung, r3, uout]) ++ [[]]) ++ blanks Ma2 =
                  encodeFields (pz ++ ung :: ([r3, uout] ++ [[]])) ++ blanks Ma2 := by simp [List.append_assoc]
              have ha3_a4 : encodeFields (pz ++ ung :: ([r3, uout] ++ [ung])) ++ blanks Ma3 =
                  encodeFields (pz ++ [ung, r3, uout, ung]) ++ blanks Ma3 := by simp [List.append_assoc]
              have ha4_a5 : encodeFields ((pz ++ [ung, r3, uout, ung]) ++ [[]]) ++ blanks Ma4 =
                  encodeFields (pz ++ [ung, r3, uout, ung, []]) ++ blanks Ma4 := by simp [List.append_assoc]
              have ha5_a6 : encodeFields ((pz ++ [ung, r3, uout, ung, []]) ++ [[]]) ++ blanks Ma5 =
                  encodeFields ((pz ++ [ung]) ++ r3 :: ([uout, ung, []] ++ [[]])) ++ blanks Ma5 := by simp [List.append_assoc]
              have ha6_a7 : encodeFields ((pz ++ [ung]) ++ r3 :: ([uout, ung, []] ++ [r3])) ++ blanks Ma6 =
                  encodeFields pz ++ (encodeFields [ung, r3, uout, ung, [], r3] ++ blanks Ma6) := by rw [ef_app]; simp [List.append_assoc]
              have ha10_a11 : encodeFields ((pz ++ [uout, ung, vals, rfin]) ++ [[]]) ++ blanks Ma10 =
                  encodeFields (pz ++ uout :: ([ung, vals, rfin] ++ [[]])) ++ blanks Ma10 := by simp [List.append_assoc]
              rw [h8_a1] at e8; rw [ha1_a2] at ea1; rw [ha2_a3] at ea2; rw [ha3_a4] at ea3; rw [ha4_a5] at ea4; rw [ha5_a6] at ea5; rw [ha6_a7] at ea6; rw [h89] at ea8
              rw [h910] at ea9; rw [ha10_a11] at ea10; rw [h1112] at ea11
              have eA := execComp e_mid (execComp e8 (execComp ea1 (execComp ea2 (execComp ea3 ea4))))
              have eB := execComp ea5 (execComp ea6 (execComp ea7 (execComp ea8 ea9))); have eC := execComp ea10 (execComp ea11 ea12)
              have e_main := execComp eA (execComp eB eC)
              have hfin : ∀ {dst : Fin 2} {bW : Nat} {eW : Fin 2 → Nat},
                  Installed ((wipeFieldsIrred (pre.length + 2) 5).retarget (fun _ => dst)) p bW eW →
                  ∃ tw Mw, tw ≤ 40 * S ∧
                    Executes (step p) (bW, [], none, encodeFields ((pz ++ [uout, ung]) ++ [vals] ++ [rfin] ++ [uout]) ++ blanks Ma12)
                      tw (eW dst, [], none, encodeFields pz ++ blanks Mw) := by
                intro dst bW eW hiW; obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec pz [uout, ung, vals, rfin, uout] hpz_len rfl hiW.retarget [] Ma12
                have htw_b : tw ≤ 40 * S := by simp only [fieldsCost, hung, huout, Nat.add_zero] at htw; omega
                exact ⟨tw, Mw, htw_b, by simpa only [List.append_assoc, List.cons_append, List.nil_append] using ew⟩
              cases hv : vals[out]? with
              | none =>
                  have hv' : ((fun p => evalGateStepFn z p.1 p.2)^[ng] ([], r3)).1[out]? = none := hv
                  simp only [hp1, hp2, hp3, hv', hv, optBoolExit, exits3_zero, OracleCircuit.lookup, Option.getD_none, Bool.false_eq_true, ↓reduceIte] at e_main ⊢
                  rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_main; obtain ⟨tw, Mw, htw, ew⟩ := hfin iW0
                  refine ⟨_, Mw, ?_, execComp e_main ew⟩; omega
              | some bv =>
                  have hv' : ((fun p => evalGateStepFn z p.1 p.2)^[ng] ([], r3)).1[out]? = some bv := hv
                  cases bv
                  · simp only [hp1, hp2, hp3, hv', hv, optBoolExit, exits3_one, OracleCircuit.lookup, Option.getD_some, Bool.false_eq_true, ↓reduceIte] at e_main ⊢
                    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_main; obtain ⟨tw, Mw, htw, ew⟩ := hfin iW1
                    refine ⟨_, Mw, ?_, execComp e_main ew⟩; omega
                  · simp only [hp1, hp2, hp3, hv', hv, optBoolExit, exits3_two, OracleCircuit.lookup, Option.getD_some, ↓reduceIte] at e_main ⊢
                    rw [entry_of_pos (by simp [Block.retarget_len, wipeFieldsIrred_len_pos])] at e_main; obtain ⟨tw, Mw, htw, ew⟩ := hfin iW2
                    refine ⟨_, Mw, ?_, execComp e_main ew⟩; omega

attribute [irreducible] evalPureCircuitAtBlock

/-- Concrete uniform polynomial-time `BinaryMachine.Program` evaluating pure encoded circuits:
on `pairPacket (OracleCircuit.encode C) z`, outputs `some (evalPure C z)` in `O(|pkt|^3)` steps. -/
def evalCircuitProg : BinaryMachine.Program :=
  blockToProg
    ((unpackPairRelocBlock 0).seq2 (passJump (k := 2) 0) (evalPureCircuitAtBlock 1))
    false

/-- Explicit uniform `BinaryMachine` circuit-evaluation theorem: `evalCircuitProg` evaluates
every pure `OracleCircuit.Circuit` on every assignment within a fixed cubic clock. -/
theorem evalCircuitProg_spec (C : OracleCircuit.Circuit) (hPure : IsPureCircuit C) (z : Word) :
    let pkt := pairPacket (OracleCircuit.encode C) z
    BinaryMachine.evaluate evalCircuitProg pkt (bmClock (9000000 * 5 ^ 3 + 3) 3 pkt) =
      some (evalPure C z) := by
  intro pkt
  let f : Word → Bool := fun w =>
    match unpackPairProof w with
    | some (c_enc, arg) => evalCircuitFn c_enc arg
    | none => false
  have hf_pkt : f pkt = evalPure C z := by
    simp only [f, pkt, pairPacket, unpackPairProof_pairProof, evalCircuitFn_encode hPure]
  rw [← hf_pkt]
  refine blockToProg_bmClock _ (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos]) f 9000000 3 ?_ pkt
  intro p base exits hInst xs _; obtain ⟨iU, iN, iE⟩ := hInst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide)); have hu := unpackPairRelocBlock_exec [] rfl iU xs 0
  set S := xs.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 _ (by omega)
  cases hup : unpackPairProof xs with
  | none =>
      rw [hup] at hu; obtain ⟨t1, M1, ht1, e1⟩ := hu; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e1; have hfx : f xs = false := by simp [f, hup]
      rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨t1 + 1, [], _, by simp only [fieldsCost, Nat.zero_add] at ht1; dsimp only [S] at *; omega,
        execComp e1 (passJump_exec iN _)⟩
  | some ab =>
      rcases ab with ⟨c_enc, arg⟩; rw [hup] at hu; obtain ⟨hxs_eq, t1, M1, ht1, e1⟩ := hu
      have hlen : c_enc.length + arg.length ≤ xs.length := by rw [hxs_eq, pairProof_length]; omega
      rw [exits2_one, entry_of_pos (evalPureCircuitAtBlock_len_pos 1)] at e1; obtain ⟨t2, M2, ht2, e2⟩ := evalPureCircuitAtBlock_exec [xs] rfl iE c_enc arg M1
      have hfx : f xs = evalCircuitFn c_enc arg := by simp [f, hup]
      rw [hfx]
      have hS2 : (fieldsCost [xs] + c_enc.length + arg.length + 10) ^ 3 ≤ (3 * S) ^ 3 :=
        Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 3
      rw [Nat.mul_pow] at hS2
      exact ⟨t1 + t2, [], _, by simp only [fieldsCost, Nat.zero_add] at ht1; dsimp only [S] at *; omega,
        execComp (by simpa only [List.nil_append, List.cons_append] using e1) e2⟩

/-! ### Uniform `SAT` Downward Self-Reduction Machine (`satSelfReduceLoopAtBlock`, `satSelfReduceProg`) -/

private theorem testBit_value_eq_lookup : ∀ (w : Word) (i : Nat),
    (PNP.BinaryCounter.value w).testBit i = OracleCircuit.lookup w i
  | [], i => by simp [PNP.BinaryCounter.value, OracleCircuit.lookup]
  | b :: bs, 0 => by cases b <;> simp [PNP.BinaryCounter.value, OracleCircuit.lookup]
  | b :: bs, i + 1 => by
      have ih := testBit_value_eq_lookup bs i
      have hdiv : (PNP.BinaryCounter.value (b :: bs)) / 2 = PNP.BinaryCounter.value bs := by
        cases b <;> simp [PNP.BinaryCounter.value]; omega
      rw [Nat.testBit_succ, hdiv, ih]; rfl

/-- Functional single downward self-reduction step over `(clist, acc, phi)`. -/
def selfReduceStepFn (clist acc phi : Word) : Word × Word :=
  let phi0 := restrictWord false phi
  let bit :=
    match nthWordList phi0.length clist with
    | some c_enc => !evalCircuitFn c_enc phi0
    | none => true
  (acc ++ [bit], restrictWord bit phi)

/-- Iterated `m`-step downward self-reduction function over `(clist, phi)`. -/
def selfReduceLoopFn (clist : Word) (m : Nat) (phi : Word) : Word × Word :=
  (fun p : Word × Word => selfReduceStepFn clist p.1 p.2)^[m] ([], phi)

/-- Encode a list of `OracleCircuit.Circuit`s as pure circuits in `encodeWordList` format. -/
def encodePureCircuitList (Cs : List OracleCircuit.Circuit) : Word :=
  encodeWordList (Cs.map fun C => OracleCircuit.encode (purifyCircuit C))

/-- Exact agreement between `selfReduceLoopFn` on `encodePureCircuitList Cs` and
`ConstructiveKarpLipton.circuitSelfReduce Cs f`. -/
theorem selfReduceLoopFn_encodeFormula (Cs : List OracleCircuit.Circuit) :
    ∀ {m : Nat} (f : FiniteSearch.Formula m) (acc : Word),
      ((fun p : Word × Word => selfReduceStepFn (encodePureCircuitList Cs) p.1 p.2)^[m]
        (acc, SATCertificate.encodeFormula f)).1 =
        acc ++ ConstructiveKarpLipton.circuitSelfReduce Cs f
  | 0, _, acc => by simp [ConstructiveKarpLipton.circuitSelfReduce]
  | m + 1, f, acc => by
      rw [Function.iterate_succ_apply]; set phi := SATCertificate.encodeFormula f; set phi0 := SATCertificate.encodeFormula (f.restrict false)
      have hr0 : restrictWord false phi = phi0 := SATUniversalSearch.restrictWord_encodeFormula f false
      have hq : (match nthWordList phi0.length (encodePureCircuitList Cs) with
          | some c_enc => evalCircuitFn c_enc phi0
          | none => false) = ConstructiveKarpLipton.queryCircuitTable Cs phi0 := by
        simp only [encodePureCircuitList, nthWordList_encodeWordList, List.getElem?_map,
          ConstructiveKarpLipton.queryCircuitTable]
        cases hC : Cs[phi0.length]? with
        | none => rfl
        | some C =>
            simp only [Option.map_some, evalCircuitFn_encode (purifyCircuit_isPure C),
              evalPure_purifyCircuit]
      dsimp only [selfReduceStepFn]; rw [hr0]
      have hbit : (match nthWordList phi0.length (encodePureCircuitList Cs) with
          | some c_enc => !evalCircuitFn c_enc phi0
          | none => true) = !ConstructiveKarpLipton.queryCircuitTable Cs phi0 := by
        rw [← hq]; cases nthWordList phi0.length (encodePureCircuitList Cs) <;> rfl
      rw [hbit, SATUniversalSearch.restrictWord_encodeFormula f]
      cases hqt : ConstructiveKarpLipton.queryCircuitTable Cs phi0
      · simp only [Bool.not_false, ConstructiveKarpLipton.circuitSelfReduce]
        change ((fun p : Word × Word => selfReduceStepFn (encodePureCircuitList Cs) p.1 p.2)^[m] (acc ++ [true], SATCertificate.encodeFormula (f.restrict true))).1 =
          acc ++ if ConstructiveKarpLipton.queryCircuitTable Cs phi0 then false :: ConstructiveKarpLipton.circuitSelfReduce Cs (f.restrict false) else true :: ConstructiveKarpLipton.circuitSelfReduce Cs (f.restrict true)
        rw [hqt]; simp only [Bool.false_eq_true, ↓reduceIte]; simpa [List.append_assoc] using selfReduceLoopFn_encodeFormula Cs (f.restrict true) (acc ++ [true])
      · simp only [Bool.not_true, ConstructiveKarpLipton.circuitSelfReduce]
        change ((fun p : Word × Word => selfReduceStepFn (encodePureCircuitList Cs) p.1 p.2)^[m] (acc ++ [false], SATCertificate.encodeFormula (f.restrict false))).1 =
          acc ++ if ConstructiveKarpLipton.queryCircuitTable Cs phi0 then false :: ConstructiveKarpLipton.circuitSelfReduce Cs (f.restrict false) else true :: ConstructiveKarpLipton.circuitSelfReduce Cs (f.restrict true)
        rw [hqt]; simp only [↓reduceIte]; simpa [List.append_assoc] using selfReduceLoopFn_encodeFormula Cs (f.restrict false) (acc ++ [false])

/-- Single downward self-reduction step block on `pre ++ [clist, w_st, acc, phi]`
(`k0 = pre.length`, `k_acc = k0 + 2`, `k_phi = k0 + 3`). -/
private def satSelfReduceStepBlock (k0 : Nat) : Block 1 :=
  let k_acc := k0 + 2
  let k_phi := k0 + 3
  let finish (wCnt : Nat) (bit : Bool) : Block 1 :=
    (wipeFieldsIrred (k_phi + 1) wCnt).seq
      ((appendBitToPrevBlock k_acc bit).seq (acrossFields1_irred k_phi (restrictQueryBlock bit)))
  (pushFieldIrred (k_phi + 1)).seq
    ((mapScanIrred k_phi 0 (fun b => [b])).seq
      ((acrossFields1_irred (k_phi + 1) (restrictQueryBlock false)).seq
        ((pushFieldIrred (k_phi + 2)).seq
          ((mapScanIrred k0 4 (fun b => [b])).seq
            ((pushFieldIrred (k_phi + 3)).seq
              ((mapScanIrred (k_phi + 1) 1 (fun _ => [true])).seq
                ((nthWordListAtBlock (k_phi + 2)).seq2 (finish 3 true)
                  ((pushFieldIrred (k_phi + 5)).seq
                    ((mapScanIrred (k_phi + 1) 3 (fun b => [b])).seq
                      ((evalPureCircuitAtBlock (k_phi + 4)).seq2 (finish 5 true) (finish 5 false)))))))))))

private theorem satSelfReduceStepBlock_len_pos (k0 : Nat) : 0 < (satSelfReduceStepBlock k0).len := by
  simp [satSelfReduceStepBlock, pushFieldIrred_len_pos]

set_option maxHeartbeats 1200000 in
private theorem satSelfReduceStepBlock_exec {p : Program} (pre : List Word) {k0 : Nat}
    (hk0 : pre.length = k0) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (satSelfReduceStepBlock k0) p base exits)
    (clist w_st acc phi : Word) (M : Nat) :
    let preF := pre ++ [clist, w_st]
    let S := fieldsCost preF + acc.length + phi.length + 10
    ∃ t M', t ≤ 100000000 * S ^ 4 ∧
      Executes (step p) (base, [], none, encodeFields (preF ++ [acc, phi]) ++ blanks M)
        t (exits 0, [], none,
          encodeFields (preF ++ [(selfReduceStepFn clist acc phi).1, (selfReduceStepFn clist acc phi).2]) ++ blanks M') := by
  subst hk0; dsimp only; set preF := pre ++ [clist, w_st]; set k_acc := pre.length + 2; set k_phi := pre.length + 3
  set S := fieldsCost preF + acc.length + phi.length + 10; set phi0 := restrictWord false phi; set u0 := List.replicate phi0.length true
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide); have hS2_cu : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide)
  have hS3_4 : S ^ 3 ≤ S ^ 4 := pow_le_pow_mono (by omega) (by decide)
  have hphi0_le : phi0.length ≤ phi.length + 2 := SATUniversalSearch.restrictWord_length_le false phi; have hu0_len : u0.length = phi0.length := List.length_replicate
  have hcl_le : clist.length ≤ fieldsCost preF := by simp only [preF, fieldsCost_append, fieldsCost, Nat.add_zero]; omega
  have hpreP_len : (preF ++ [acc, phi]).length = k_phi + 1 := by simp [preF, k_phi]
  unfold satSelfReduceStepBlock at h; have i1 := h.seq_left (Or.inl Nat.zero_lt_one); have i2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one); have i5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  obtain ⟨iNth, iN0, iN1⟩ := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec (preF ++ [acc, phi]) hpreP_len i1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec (preF ++ [acc]) [] (fun b => [b]) phi [] (by simp [preF, k_phi]) rfl i2 [] M1
  simp only [List.nil_append, flatMap_id_word] at e2
  obtain ⟨t3, R3, ht3, ⟨M3, rfl⟩, e3⟩ := acrossFields1_irred_exec (preF ++ [acc, phi]) (hpreP_len.symm ▸ i3)
    (L := []) (R := encodeFields [phi] ++ blanks M2) (P := fun R => ∃ M3, R = encodeFields [phi0] ++ blanks M3)
    (Bnd := 80 * (phi.length + 5) ^ 2)
    (fun hi => by obtain ⟨tr, Mr, htr, exr⟩ := restrictQueryBlock_exec false hi phi _ M2; exact ⟨tr, _, htr, ⟨Mr, rfl⟩, by rwa [entry_of_pos (restrictQueryBlock_len_pos false)]⟩)
  rw [hpreP_len] at e3; obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec (preF ++ [acc, phi, phi0]) (by simp [preF, k_phi]) i4 [] M3
  obtain ⟨t5, M5, ht5, e5⟩ := mapScanIrred_exec pre [w_st, acc, phi, phi0] (fun b => [b]) clist [] rfl rfl i5 [] M4
  rw [List.nil_append, flatMap_id_word] at e5; obtain ⟨t6, M6, ht6, e6⟩ := pushFieldIrred_exec (preF ++ [acc, phi, phi0, clist]) (by simp [preF, k_phi]) i6 [] M5
  obtain ⟨t7, M7, ht7, e7⟩ := mapScanIrred_exec (preF ++ [acc, phi]) [clist] (fun _ => [true]) phi0 [] (by simp [preF, k_phi]) rfl i7 [] M6
  rw [List.nil_append, flatMap_const_true_word] at e7
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e1; rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos _ _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e4; rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e5
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e6
  rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, nthWordListAtBlock_len_pos])] at e7
  have h23 : encodeFields ((preF ++ [acc]) ++ phi :: [phi]) ++ blanks M2 =
      encodeFields (preF ++ [acc, phi]) ++ (encodeFields [phi] ++ blanks M2) := by
    rw [ef_app]; simp [List.append_assoc]
  rw [h23] at e2
  have e17 := execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e1)
    (execComp e2
      (execComp (by simpa only [ef_app, List.append_assoc, List.cons_append, List.nil_append] using e3)
        (execComp (by simpa only [preF, List.append_assoc, List.cons_append, List.nil_append] using e4)
          (execComp (by simpa only [preF, List.append_assoc, List.cons_append, List.nil_append] using e5)
            (execComp (by simpa only [preF, List.append_assoc, List.cons_append, List.nil_append] using e6)
              (by simpa only [preF, List.append_assoc, List.cons_append, List.nil_append] using e7))))))
  have ht17 : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) ≤ 1000 * S ^ 2 := by
    have h2 : t2 ≤ 40 * S ^ 2 := by
      simp only [fieldsCost_append, fieldsCost, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht2
      have hmul : (phi.length + 1) * (2 * phi.length + 2 * 0 + 2 * (0 + phi.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 20 * S ^ 2 :=
        mul_le_mul_sq (by dsimp only [S]; omega) (by dsimp only [S]; omega)
      dsimp only [S] at *; omega
    have h5 : t5 ≤ 60 * S ^ 2 := by
      simp only [fieldsCost, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht5
      have hmul : (clist.length + 1) * (2 * clist.length + 2 * (w_st.length + 2 + (acc.length + 2 + (phi.length + 2 + (phi0.length + 2)))) + 2 * (0 + clist.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 40 * S ^ 2 := by
        calc _ ≤ S * (40 * S) := Nat.mul_le_mul (by simp only [S, preF, fieldsCost_append, fieldsCost, Nat.add_zero]; omega) (by simp only [S, preF, fieldsCost_append, fieldsCost, Nat.add_zero]; omega)
          _ = 40 * S ^ 2 := by rw [Nat.mul_left_comm, ← Nat.pow_two]
      simp only [S, preF, fieldsCost_append, fieldsCost, Nat.add_zero] at *; omega
    have h7 : t7 ≤ 60 * S ^ 2 := by
      simp only [fieldsCost_append, fieldsCost, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht7
      have hmul : (phi0.length + 1) * (2 * phi0.length + 2 * (clist.length + 2) + 2 * (0 + phi0.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 40 * S ^ 2 := by
        calc _ ≤ (2 * S) * (20 * S) := Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega)
          _ = 40 * S ^ 2 := by ring
      dsimp only [S] at *; omega
    have h3 : t3 ≤ 100 * S ^ 2 := by
      have := Nat.pow_le_pow_left (by dsimp only [S]; omega : phi.length + 5 ≤ S) 2; simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at ht3; dsimp only [S] at *
      omega
    have h146 : t1 + t4 + t6 ≤ 50 * S := by
      simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at ht1 ht4 ht6; dsimp only [S] at *; omega
    omega
  have hfin : ∀ (ws_tail : List Word) (bit : Bool) {bF : Nat} {eF : Fin 1 → Nat} (Mf : Nat),
      fieldsCost ws_tail ≤ 10 * S →
      Installed ((wipeFieldsIrred (k_phi + 1) ws_tail.length).seq
        ((appendBitToPrevBlock k_acc bit).seq (acrossFields1_irred k_phi (restrictQueryBlock bit)))) p bF eF →
      ∃ tf M_out, tf ≤ 2000 * S ^ 2 ∧
        Executes (step p) (bF, [], none, encodeFields ((preF ++ [acc, phi]) ++ ws_tail) ++ blanks Mf)
          tf (eF 0, [], none, encodeFields (preF ++ [acc ++ [bit], restrictWord bit phi]) ++ blanks M_out) := by
    intro ws_tail bit bF eF Mf hws hiF
    obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec (preF ++ [acc, phi]) ws_tail hpreP_len rfl (hiF.seq_left (Or.inl Nat.zero_lt_one)) [] Mf
    obtain ⟨ta, Ma, hta, ea⟩ := appendBitToPrevBlock_exec preF (by simp [preF, k_acc]) bit (hiF.seq_right.seq_left (Or.inl Nat.zero_lt_one)) acc phi Mw
    have hpa_len : (preF ++ [acc ++ [bit]]).length = k_phi := by simp [preF, k_phi]
    obtain ⟨tr, Rr, htr, ⟨Mr, rfl⟩, er⟩ := acrossFields1_irred_exec (preF ++ [acc ++ [bit]]) (hpa_len.symm ▸ hiF.seq_right.seq_right)
      (L := []) (R := encodeFields [phi] ++ blanks Ma) (P := fun R => ∃ Mr, R = encodeFields [restrictWord bit phi] ++ blanks Mr)
      (Bnd := 80 * (phi.length + 5) ^ 2)
      (fun hi => by obtain ⟨tq, Mq, htq, exq⟩ := restrictQueryBlock_exec bit hi phi _ Ma; exact ⟨tq, _, htq, ⟨Mq, rfl⟩, by rwa [entry_of_pos (restrictQueryBlock_len_pos bit)]⟩)
    rw [hpa_len] at er; rw [exits1_app, entry_seq, entry_of_pos (appendBitToPrevBlock_len_pos _ _)] at ew
    rw [exits1_app, entry_of_pos (acrossFields1_irred_len_pos _ _)] at ea
    have htw_b : tw ≤ 40 * S := by simp only [fieldsCost_append, fieldsCost, Nat.add_zero] at htw; dsimp only [S] at *; omega
    have htr_b : tr ≤ 100 * S ^ 2 := by
      have := Nat.pow_le_pow_left (by dsimp only [S]; omega : phi.length + 5 ≤ S) 2
      simp only [fieldsCost_append, fieldsCost, List.length_append, List.length_singleton, Nat.add_zero] at htr; dsimp only [S] at *; omega
    exact ⟨tw + (ta + tr), Mr, by dsimp only [S] at *; omega,
      execComp ew (execComp (by simpa only [ef_app, List.append_assoc, List.cons_append, List.nil_append] using ea) (by simpa only [ef_app, List.append_assoc, List.cons_append, List.nil_append] using er))⟩
  have hnth := nthWordListAtBlock_exec (preF ++ [acc, phi, phi0]) (by simp [preF, k_phi]) iNth clist phi0.length M7
  have hS_nth : (fieldsCost (preF ++ [acc, phi, phi0]) + clist.length + phi0.length + 10) ^ 4 ≤ (3 * S) ^ 4 :=
    Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S] at hcl_le ⊢; omega) 4
  rw [Nat.mul_pow] at hS_nth; dsimp only [selfReduceStepFn]
  cases hn : nthWordList phi0.length clist with
  | none =>
      rw [hn] at hnth; obtain ⟨t8, M8, ht8, e8⟩ := hnth; rw [exits2_zero, entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e8
      obtain ⟨tf, Mf, htf, ef⟩ := hfin [phi0, clist, u0] true M8 (by simp only [fieldsCost, hu0_len, Nat.add_zero]; dsimp only [S] at hcl_le ⊢; omega) iN0
      refine ⟨_, Mf, ?_, execComp e17 (execComp (by simpa only [preF, u0, List.append_assoc, List.cons_append, List.nil_append] using e8) (by simpa only [preF, u0, List.append_assoc, List.cons_append, List.nil_append] using ef))⟩
      omega
  | some c_enc =>
      rw [hn] at hnth; obtain ⟨hc_le, t8, M8, ht8, e8⟩ := hnth; rw [exits2_one, entry_of_pos (by simp [Block.seq_len, pushFieldIrred_len_pos])] at e8
      have j1 := iN1.seq_left (Or.inl Nat.zero_lt_one); have j2 := iN1.seq_right.seq_left (Or.inl Nat.zero_lt_one)
      obtain ⟨iEv, iE0, iE1⟩ := iN1.seq_right.seq_right.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
      obtain ⟨t9, M9, ht9, e9⟩ := pushFieldIrred_exec (preF ++ [acc, phi, phi0, clist, u0, c_enc]) (by simp [preF, k_phi]) j1 [] M8
      obtain ⟨t10, M10, ht10, e10⟩ := mapScanIrred_exec (preF ++ [acc, phi]) [clist, u0, c_enc] (fun b => [b]) phi0 [] (by simp [preF, k_phi]) rfl j2 [] M9
      rw [List.nil_append, flatMap_id_word] at e10
      obtain ⟨t11, M11, ht11, e11⟩ := evalPureCircuitAtBlock_exec (preF ++ [acc, phi, phi0, clist, u0]) (by simp [preF, k_phi]) iEv c_enc phi0 M10
      rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e9
      rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, evalPureCircuitAtBlock_len_pos])] at e10
      have ht910 : t9 + t10 ≤ 100 * S ^ 2 := by
        simp only [fieldsCost_append, fieldsCost, hu0_len, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht9 ht10
        have hmul : (phi0.length + 1) * (2 * phi0.length + 2 * (clist.length + 2 + (phi0.length + 2 + (c_enc.length + 2))) + 2 * (0 + phi0.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 60 * S ^ 2 := by
          calc _ ≤ (2 * S) * (30 * S) := Nat.mul_le_mul (by dsimp only [S] at hcl_le ⊢; omega) (by dsimp only [S] at hcl_le ⊢; omega)
            _ = 60 * S ^ 2 := by ring
        dsimp only [S] at *; omega
      have ht11_b : t11 ≤ 300000 * (64 * S ^ 3) := by
        have h3 : (fieldsCost (preF ++ [acc, phi, phi0, clist, u0]) + c_enc.length + phi0.length + 10) ^ 3 ≤ (4 * S) ^ 3 :=
          Nat.pow_le_pow_left (by simp only [fieldsCost_append, fieldsCost, hu0_len, Nat.add_zero]; dsimp only [S] at hcl_le ⊢; omega) 3
        rw [Nat.mul_pow] at h3; exact Nat.le_trans ht11 (Nat.mul_le_mul_left _ h3)
      have e_ev := execComp e17 (execComp (by simpa only [preF, u0, List.append_assoc, List.cons_append, List.nil_append] using e8)
        (execComp (by simpa only [preF, u0, List.append_assoc, List.cons_append, List.nil_append] using e9)
          (execComp (by simpa only [preF, u0, List.append_assoc, List.cons_append, List.nil_append] using e10)
            (by simpa only [preF, u0, List.append_assoc, List.cons_append, List.nil_append] using e11))))
      cases hev : evalCircuitFn c_enc phi0
      · simp only [phi0, hev, Bool.false_eq_true, ↓reduceIte, Bool.not_false, exits2_zero] at e_ev ⊢
        rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e_ev
        obtain ⟨tf, Mf, htf, ef⟩ := hfin [phi0, clist, u0, c_enc, phi0] true M11 (by simp only [fieldsCost, hu0_len, Nat.add_zero]; dsimp only [S] at hcl_le ⊢; omega) iE0
        refine ⟨_, Mf, ?_, execComp e_ev (by simpa only [preF, u0, List.append_assoc, List.cons_append, List.nil_append] using ef)⟩; omega
      · simp only [phi0, hev, ↓reduceIte, Bool.not_true, exits2_one] at e_ev ⊢
        rw [entry_of_pos (by simp [Block.seq_len, wipeFieldsIrred_len_pos])] at e_ev
        obtain ⟨tf, Mf, htf, ef⟩ := hfin [phi0, clist, u0, c_enc, phi0] false M11 (by simp only [fieldsCost, hu0_len, Nat.add_zero]; dsimp only [S] at hcl_le ⊢; omega) iE1
        refine ⟨_, Mf, ?_, execComp e_ev (by simpa only [preF, u0, List.append_assoc, List.cons_append, List.nil_append] using ef)⟩; omega

attribute [irreducible] satSelfReduceStepBlock

/-- Run `m` steps of downward self-reduction on `pre ++ [clist, 1^m, [], phi]` (`k0 = pre.length`),
yielding `pre ++ [clist, 1^m, (selfReduceLoopFn clist m phi).1, (selfReduceLoopFn clist m phi).2]`. -/
def satSelfReduceLoopAtBlock (k0 : Nat) : Block 1 :=
  runWheelAt (k0 + 1) (satSelfReduceStepBlock k0)

/-- `satSelfReduceLoopAtBlock` has positive instruction length. -/
theorem satSelfReduceLoopAtBlock_len_pos (k0 : Nat) : 0 < (satSelfReduceLoopAtBlock k0).len := by
  simp [satSelfReduceLoopAtBlock, runWheelAt]

/-- Length bounds for `m` iterations of `selfReduceStepFn`: output accumulator has exact length `m`
and residual formula grows by at most `2 * m` bits. -/
theorem selfReduceLoopFn_bounds (clist : Word) (m : Nat) (phi : Word) :
    (selfReduceLoopFn clist m phi).1.length = m ∧
      (selfReduceLoopFn clist m phi).2.length ≤ phi.length + 2 * m := by
  unfold selfReduceLoopFn
  induction m with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      set cur := (fun p : Word × Word => selfReduceStepFn clist p.1 p.2)^[j] ([], phi)
      have hih1 : cur.1.length = j := ih.1; have hih2 : cur.2.length ≤ phi.length + 2 * j := ih.2
      dsimp only [selfReduceStepFn]
      cases nthWordList (restrictWord false cur.2).length clist with
      | none =>
          have := SATUniversalSearch.restrictWord_length_le true cur.2
          exact ⟨by simp [hih1], by dsimp only; omega⟩
      | some c_enc =>
          have := SATUniversalSearch.restrictWord_length_le (!evalCircuitFn c_enc (restrictWord false cur.2)) cur.2
          exact ⟨by simp [hih1], by dsimp only; omega⟩

/-- Execution and quintic time bound for `satSelfReduceLoopAtBlock`. -/
theorem satSelfReduceLoopAtBlock_exec {p : Program} (pre : List Word) {k0 : Nat}
    (hk0 : pre.length = k0) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (satSelfReduceLoopAtBlock k0) p base exits)
    (clist : Word) (m : Nat) (phi : Word) (M : Nat) :
    let S := fieldsCost pre + clist.length + m + phi.length + 10
    ∃ t M', t ≤ 40000000000 * S ^ 5 ∧
      Executes (step p) (base, [], none, encodeFields (pre ++ [clist, List.replicate m true, [], phi]) ++ blanks M)
        t (exits 0, [], none,
          encodeFields (pre ++ [clist, List.replicate m true,
            (selfReduceLoopFn clist m phi).1, (selfReduceLoopFn clist m phi).2]) ++ blanks M') := by
  subst hk0; dsimp only; set S := fieldsCost pre + clist.length + m + phi.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  let stepFn := fun p : Word × Word => selfReduceStepFn clist p.1 p.2
  let Rel (j : Nat) (R_cur : List Symbol) : Prop :=
    ∃ Mc, R_cur = encodeFields [(stepFn^[j] ([], phi)).1, (stepFn^[j] ([], phi)).2] ++ blanks Mc
  let Bnd := 100000000 * (4 * S) ^ 4
  have hpc_len : (pre ++ [clist]).length = pre.length + 1 := by simp
  unfold satSelfReduceLoopAtBlock at h
  obtain ⟨t, R, ht, ⟨M', rfl⟩, e⟩ := runWheelAt_exec (satSelfReduceStepBlock_len_pos pre.length)
    (pre ++ [clist]) m Rel Bnd
    (fun j {bI eI} hj hiI w_st R_in hw_st ⟨Mc, hRin⟩ => by
      subst hRin
      obtain ⟨ts, Ms, hts, exs⟩ := satSelfReduceStepBlock_exec pre rfl hiI clist w_st
        (stepFn^[j] ([], phi)).1 (stepFn^[j] ([], phi)).2 Mc
      have hb := selfReduceLoopFn_bounds clist j phi
      have hSs : fieldsCost (pre ++ [clist, w_st]) + (stepFn^[j] ([], phi)).1.length + (stepFn^[j] ([], phi)).2.length + 10 ≤ 4 * S := by
        simp only [fieldsCost_append, fieldsCost, hw_st, Nat.add_zero]; dsimp only [S, stepFn, selfReduceLoopFn] at hb ⊢; omega
      have hts' : ts ≤ Bnd := Nat.le_trans hts (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hSs 4))
      have h_in : encodeFields ((pre ++ [clist, w_st]) ++ [(stepFn^[j] ([], phi)).1, (stepFn^[j] ([], phi)).2]) ++ blanks Mc =
          encodeFields (pre ++ [clist]) ++ (w_st.map some ++ none :: (encodeFields [(stepFn^[j] ([], phi)).1, (stepFn^[j] ([], phi)).2] ++ blanks Mc)) := by
        simp [encodeFields_append, encodeFields, List.append_assoc]
      have h_out : encodeFields ((pre ++ [clist, w_st]) ++ [(selfReduceStepFn clist (stepFn^[j] ([], phi)).1 (stepFn^[j] ([], phi)).2).1, (selfReduceStepFn clist (stepFn^[j] ([], phi)).1 (stepFn^[j] ([], phi)).2).2]) ++ blanks Ms =
          encodeFields (pre ++ [clist]) ++ (w_st.map some ++ none :: (encodeFields [(stepFn^[j + 1] ([], phi)).1, (stepFn^[j + 1] ([], phi)).2] ++ blanks Ms)) := by
        rw [Function.iterate_succ_apply']; simp [stepFn, encodeFields_append, encodeFields, List.append_assoc]
      rw [h_in, h_out] at exs; exact ⟨ts, _, hts', ⟨Ms, rfl⟩, exs⟩)
    (hpc_len.symm ▸ h) (encodeFields [[], phi] ++ blanks M) ⟨M, rfl⟩
  have hBnd : Bnd = 25600000000 * S ^ 4 := by dsimp only [Bnd]; rw [Nat.mul_pow]; ring
  have hS_4 : S ≤ S ^ 4 := self_le_pow (by omega) (by decide)
  have hstep : 2 * fieldsCost (pre ++ [clist]) + (3 * m + 4) + 1 + Bnd ≤ 40000000000 * S ^ 4 := by
    simp only [fieldsCost_append, fieldsCost, Nat.add_zero]; dsimp only [S] at *; omega
  have hmul : (m + 1) * (2 * fieldsCost (pre ++ [clist]) + (3 * m + 4) + 1 + Bnd) ≤ 40000000000 * S ^ 5 := by
    calc _ ≤ S * (40000000000 * S ^ 4) := Nat.mul_le_mul (by dsimp only [S]; omega) hstep
      _ = 40000000000 * S ^ 5 := by rw [Nat.mul_left_comm, Nat.mul_comm S (S ^ 4), ← Nat.pow_succ]
  refine ⟨t, M', Nat.le_trans ht hmul, ?_⟩
  simp only [ef_app, encodeFields_append, encodeFields, List.append_assoc, List.cons_append, List.nil_append, selfReduceLoopFn, stepFn] at e ⊢
  exact e

attribute [irreducible] satSelfReduceLoopAtBlock

/-- Concrete uniform polynomial-time `BinaryMachine.Program` that runs downward self-reduction on
`pairPacket phi clist` and directly verifies the extracted assignment against `phi`:
- **Soundness:** returns `some false` on every unsatisfiable or malformed `phi`, for EVERY `clist`.
- **Completeness:** returns `some true` whenever `SATCertificate.satWord phi = true` and `clist`
  encodes pure circuits computing `satWord` on every length `l < phi.length`. -/
def satSelfReduceProg : BinaryMachine.Program :=
  let blk : Block 2 :=
    (unpackPairRelocBlock 0).seq2 (passJump (k := 2) 0)
      ((pushFieldIrred 3).seq
        ((mapScanIrred 1 1 (fun b => [b])).seq
          ((splitUnaryRelocBlock 3).seq2 (passJump (k := 2) 0)
            ((acrossFields1_irred 3 dropFirstField).seq
              ((pushFieldIrred 4).seq
                ((pushFieldIrred 5).seq
                  ((mapScanIrred 1 3 (fun b => [b])).seq
                    ((satSelfReduceLoopAtBlock 2).seq
                      ((wipeFieldsIrred 5 1).seq
                        (seq3 (acrossFields3_irred 1 (verifyFormulaBlock 2))
                          (passJump (k := 2) 0) (passJump (k := 2) 0) (passJump (k := 2) 1)))))))))))
  blockToProg blk false

/-- Total functional specification of `satSelfReduceProg` on raw packet words `w`. -/
def satSelfReduceSpecFn (w : Word) : Bool :=
  match unpackPairProof w with
  | none => false
  | some (phi, clist) =>
      match SATCertificate.decodeFormula phi with
      | none => false
      | some ⟨m, f⟩ =>
          let acc := (selfReduceLoopFn clist m phi).1
          f.eval (fun i => OracleCircuit.lookup acc i.val)

/-- Uniform polynomial-time `BinaryMachine` verification theorem for `satSelfReduceProg`:
runs in fixed quintic clock `O(|pkt|^5)` on every packet, unconditionally sound against arbitrary
adversarial circuit lists, and complete for every `satWord` circuit table. -/
theorem satSelfReduceProg_spec (phi clist : Word) :
    let pkt := pairPacket phi clist
    BinaryMachine.evaluate satSelfReduceProg pkt (bmClock (60000000000000 * 5 ^ 5 + 3) 5 pkt) =
      some (satSelfReduceSpecFn pkt) := by
  intro pkt
  refine blockToProg_bmClock _ (by simp [Block.seq2_len, unpackPairRelocBlock_len_pos])
    satSelfReduceSpecFn 60000000000000 5 ?_ pkt
  intro p base exits hInst xs _; set S := xs.length + 10; have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := self_le_pow (by omega) (by decide); have hS2_3 : S ^ 2 ≤ S ^ 3 := pow_le_pow_mono (by omega) (by decide)
  have hS3_5 : S ^ 3 ≤ S ^ 5 := pow_le_pow_mono (by omega) (by decide)
  obtain ⟨iU, iN0, iBody⟩ := hInst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide)); have hu := unpackPairRelocBlock_exec [] rfl iU xs 0
  cases hup : unpackPairProof xs with
  | none =>
      rw [hup] at hu; obtain ⟨t1, M1, ht1, e1⟩ := hu; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e1
      have hfx : satSelfReduceSpecFn xs = false := by simp [satSelfReduceSpecFn, hup]
      rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨t1 + 1, [], _, by simp only [fieldsCost, Nat.zero_add] at ht1; dsimp only [S] at *; omega,
        execComp e1 (passJump_exec iN0 _)⟩
  | some ab =>
      rcases ab with ⟨ph, cl⟩; rw [hup] at hu; obtain ⟨hxs_eq, t1, M1, ht1, e1⟩ := hu
      have hlen : ph.length + cl.length ≤ xs.length := by rw [hxs_eq, pairProof_length]; omega
      rw [exits2_one, entry_of_pos (by simp [Block.seq_len, pushFieldIrred_len_pos])] at e1; have j1 := iBody.seq_left (Or.inl (by decide))
      have j2 := iBody.seq_right.seq_left (Or.inl (by decide))
      obtain ⟨iSp, iN1, iR⟩ := iBody.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
      obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [xs, ph, cl] rfl j1 [] M1
      obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec [xs] [cl] (fun b => [b]) ph [] rfl rfl j2 [] M2; rw [List.nil_append, flatMap_id_word] at e3
      rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e2
      rw [exits1_app, entry_of_pos (by simp [Block.seq2_len, splitUnaryRelocBlock_len_pos])] at e3; have hsp := splitUnaryRelocBlock_exec [xs, ph, cl] rfl iSp ph M3
      have hS_sp : (fieldsCost [xs, ph, cl] + ph.length + 10) ^ 2 ≤ (3 * S) ^ 2 :=
        Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 2
      rw [Nat.mul_pow] at hS_sp
      have ht13 : t1 + (t2 + t3) ≤ 30000 * S ^ 3 := by
        simp only [fieldsCost, List.length_nil, List.length_singleton, max_self, Nat.zero_add, Nat.add_zero] at ht1 ht2 ht3
        have ht3' : t3 ≤ 2 * (xs.length + 2) + 4 + 25 * S ^ 2 := by
          have hmul : (ph.length + 1) * (2 * ph.length + 2 * (cl.length + 2) + 2 * (ph.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 25 * S ^ 2 :=
            mul_le_mul_sq (by omega) (by omega)
          omega
        have ht1' : t1 ≤ 20000 * S ^ 3 := ht1
        dsimp only [S] at *; omega
      have e13 := execComp (by simpa only [List.nil_append, List.cons_append] using e1)
        (execComp (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e2) (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using e3))
      cases hp : OracleCircuit.parseUnary ph with
      | none =>
          rw [hp] at hsp; obtain ⟨t4, M4, ht4, e4⟩ := hsp; rw [exits2_zero, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e4
          have hdec : SATCertificate.decodeFormula ph = none := by
            unfold SATCertificate.decodeFormula; rw [← parseUnary_oc_eq_sc, hp]; rfl
          have hfx : satSelfReduceSpecFn xs = false := by simp [satSelfReduceSpecFn, hup, hdec]
          rw [hfx]; simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨t1 + (t2 + t3) + (t4 + 1), [], _, by omega, execComp e13 (execComp e4 (passJump_exec iN1 _))⟩
      | some mb =>
          rcases mb with ⟨m, body⟩; rw [hp] at hsp; obtain ⟨hph_eq, t4, M4, ht4, e4⟩ := hsp; have hmb : m + body.length + 1 = ph.length := by rw [hph_eq]; simp; omega
          set um := List.replicate m true; have hum : um.length = m := List.length_replicate
          rw [exits2_one, entry_of_pos (by simp [Block.seq_len, acrossFields1_irred_len_pos])] at e4; have k1 := iR.seq_left (Or.inl (by decide))
          have k2 := iR.seq_right.seq_left (Or.inl (by decide)); have k3 := iR.seq_right.seq_right.seq_left (Or.inl (by decide))
          have k4 := iR.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
          have k5 := iR.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
          have k6 := iR.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
          obtain ⟨iVer, iV0, iV1, iV2⟩ := SATUniversalSearch.seq3_parts iR.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
            (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
          obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields1_irred_exec [xs, ph, cl] k1
            (L := []) (R := encodeFields [body, um] ++ blanks M4) (P := fun R => ∃ M5, R = encodeFields [um] ++ blanks M5)
            (Bnd := (body.length + 2) * (8 * body.length + 6 * um.length + 24))
            (fun hi => by obtain ⟨td, Md, htd, exd⟩ := dropFirstField_exec hi body um _ M4; exact ⟨td, _, htd, ⟨Md, rfl⟩, by rwa [entry_of_pos (by simp [dropFirstField, shiftAcrossBlank])]⟩)
          obtain ⟨t6, M6, ht6, e6⟩ := pushFieldIrred_exec [xs, ph, cl, um] rfl k2 [] M5; obtain ⟨t7, M7, ht7, e7⟩ := pushFieldIrred_exec [xs, ph, cl, um, []] rfl k3 [] M6
          obtain ⟨t8, M8, ht8, e8⟩ := mapScanIrred_exec [xs] [cl, um, []] (fun b => [b]) ph [] rfl rfl k4 [] M7; rw [List.nil_append, flatMap_id_word] at e8
          obtain ⟨t9, M9, ht9, e9⟩ := satSelfReduceLoopAtBlock_exec [xs, ph] rfl k5 cl m ph M8
          set acc := (selfReduceLoopFn cl m ph).1; set phf := (selfReduceLoopFn cl m ph).2
          have hacc_len : acc.length = m := (selfReduceLoopFn_bounds cl m ph).1
          have hphf_le : phf.length ≤ ph.length + 2 * m := (selfReduceLoopFn_bounds cl m ph).2
          obtain ⟨t10, M10, ht10, e10⟩ := wipeFieldsIrred_exec [xs, ph, cl, um, acc] [phf] rfl rfl k6 [] M9
          let outOpt : Option Bool := match SATCertificate.decodeFormula ph with
            | none => none
            | some ⟨_, f⟩ => some (f.eval fun i => (PNP.BinaryCounter.value acc).testBit i.val)
          obtain ⟨t11, R11, ht11, ⟨M11, rfl⟩, e11⟩ := acrossFields3_irred_exec_P [xs] iVer
            (L := []) (R := encodeFields [ph, cl, um, acc] ++ blanks M10)
            (P := fun R => ∃ M11, R = encodeFields [ph, cl, um, acc] ++ blanks M11)
            (Bnd := 500 * (ph.length + fieldsCost [cl, um] + acc.length + 10) ^ 3) (ei := optBoolExit outOpt)
            (fun hi => by
              obtain ⟨tv, Mv, htv, exv⟩ := SATUniversalSearch.verifyFormulaBlock_exec [cl, um] hi body acc _ M10
              have hph_acc : List.replicate acc.length true ++ false :: body = ph := by rw [hacc_len, ← hph_eq]
              simp only [hph_acc] at htv exv
              exact ⟨tv, _, htv, ⟨Mv, rfl⟩, exv⟩)
          rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e5; rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos _)] at e6
          rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos _ _ _)] at e7
          rw [exits1_app, entry_seq, entry_of_pos (satSelfReduceLoopAtBlock_len_pos _)] at e8
          rw [exits1_app, entry_seq, entry_of_pos (wipeFieldsIrred_len_pos _ _)] at e9
          rw [exits1_app, entry_of_pos (by simp [seq3_len, acrossFields3_irred_len_pos])] at e10
          have e_all := execComp e13 (execComp (by simpa only [ef_app, um, List.append_assoc, List.cons_append, List.nil_append] using e4)
            (execComp (by simpa only [ef_app, um, List.append_assoc, List.cons_append, List.nil_append] using e5)
              (execComp (by simpa only [um, List.append_assoc, List.cons_append, List.nil_append] using e6)
                (execComp (by simpa only [um, List.append_assoc, List.cons_append, List.nil_append] using e7)
                  (execComp (by simpa only [um, List.append_assoc, List.cons_append, List.nil_append] using e8)
                    (execComp (by simpa only [um, acc, phf, List.append_assoc, List.cons_append, List.nil_append] using e9)
                      (execComp (by simpa only [ef_app, um, acc, phf, List.append_assoc, List.cons_append, List.nil_append] using e10)
                        (by simpa only [ef_app, um, acc, List.append_assoc, List.cons_append, List.nil_append] using e11))))))))
          have ht9_b : t9 ≤ 40000000000 * (1024 * S ^ 5) := by
            have h5 : (fieldsCost [xs, ph] + cl.length + m + ph.length + 10) ^ 5 ≤ (4 * S) ^ 5 :=
              Nat.pow_le_pow_left (by simp only [fieldsCost, Nat.add_zero]; omega) 5
            rw [Nat.mul_pow] at h5; exact Nat.le_trans ht9 (Nat.mul_le_mul_left _ h5)
          have ht_rest : t4 + t5 + t6 + t7 + t8 + t10 + t11 ≤ 100000 * S ^ 3 := by
            have hb5 : t5 ≤ 50 * S ^ 2 := by
              simp only [fieldsCost, hum, Nat.add_zero] at ht5
              have hmul : (body.length + 2) * (8 * body.length + 6 * m + 24) ≤ 30 * S ^ 2 := mul_le_mul_sq (by omega) (by omega)
              omega
            have hb8 : t8 ≤ 50 * S ^ 2 := by
              simp only [fieldsCost, hum, List.length_nil, List.length_singleton, max_self, Nat.add_zero] at ht8
              have hmul : (ph.length + 1) * (2 * ph.length + 2 * (cl.length + 2 + (m + 2 + 2)) + 2 * (0 + ph.length * (1 + 1)) + 3 * (1 + 1) + 16) ≤ 30 * S ^ 2 :=
                mul_le_mul_sq (by omega) (by omega)
              omega
            have hb11 : t11 ≤ 50000 * S ^ 3 := by
              have h3 : (ph.length + fieldsCost [cl, um] + acc.length + 10) ^ 3 ≤ (4 * S) ^ 3 :=
                Nat.pow_le_pow_left (by simp only [fieldsCost, hum, hacc_len, Nat.add_zero]; omega) 3
              rw [Nat.mul_pow] at h3
              have h11b : 500 * (ph.length + fieldsCost [cl, um] + acc.length + 10) ^ 3 ≤ 500 * (4 ^ 3 * S ^ 3) :=
                Nat.mul_le_mul_left 500 h3
              simp only [fieldsCost, Nat.add_zero] at ht11 h11b; dsimp only [S] at *; omega
            simp only [fieldsCost, hum, hacc_len, List.length_nil, Nat.add_zero] at ht6 ht7 ht10; omega
          cases hdec : SATCertificate.decodeFormula ph with
          | none =>
              have ho : outOpt = none := by simp [outOpt, hdec]
              have hfx : satSelfReduceSpecFn xs = false := by simp [satSelfReduceSpecFn, hup, hdec]
              rw [ho] at e_all; rw [hfx]; simp only [optBoolExit, exits3_zero, Bool.false_eq_true, ↓reduceIte] at e_all ⊢
              rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e_all; exact ⟨_, [], _, by omega, execComp e_all (passJump_exec iV0 _)⟩
          | some mf =>
              rcases mf with ⟨m', f⟩
              have hm_eq : m' = m := by
                have hsound := SATCertificate.decodeFormula_sound hdec
                have hp1 : SATCertificate.parseUnary ph = some (m', SATCertificate.encodeBody f) := by
                  rw [hsound, SATCertificate.encodeFormula, SATCertificate.parseUnary_append]
                rw [← parseUnary_oc_eq_sc, hp] at hp1; exact (Prod.mk.inj (Option.some.inj hp1)).1.symm
              subst hm_eq
              have hev_eq : (f.eval fun i => (PNP.BinaryCounter.value acc).testBit i.val) =
                  (f.eval fun i => OracleCircuit.lookup acc i.val) := by
                congr 1; funext i; exact testBit_value_eq_lookup acc i.val
              have hfx : satSelfReduceSpecFn xs = f.eval (fun i => OracleCircuit.lookup acc i.val) := by
                simp [satSelfReduceSpecFn, hup, hdec, acc]
              have ho : outOpt = some (satSelfReduceSpecFn xs) := by simp [outOpt, hdec, hev_eq, hfx]
              rw [ho] at e_all
              cases hval : satSelfReduceSpecFn xs
              · rw [hval] at e_all
                simp only [optBoolExit, exits3_one, Bool.false_eq_true, ↓reduceIte] at e_all ⊢; rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at e_all
                exact ⟨_, [], _, by omega, execComp e_all (passJump_exec iV1 _)⟩
              · rw [hval] at e_all
                simp only [optBoolExit, exits3_two, ↓reduceIte] at e_all ⊢; rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at e_all
                exact ⟨_, [], _, by omega, execComp e_all (passJump_exec iV2 _)⟩

/-- Soundness and completeness corollary of `satSelfReduceProg_spec`:
1. Unconditional soundness against every adversarial circuit list `clist'`.
2. Completeness for any pure circuit list `Cs` covering `SATCertificate.satWord` on lengths `< |phi|`. -/
theorem satSelfReduceProg_sound_and_complete (phi : Word) :
    (∀ clist' : Word,
      let pkt := pairPacket phi clist'
      BinaryMachine.evaluate satSelfReduceProg pkt (bmClock (60000000000000 * 5 ^ 5 + 3) 5 pkt) = some true →
        SATCertificate.satWord phi = true) ∧
    (∀ Cs : List OracleCircuit.Circuit,
      (∀ l < phi.length, ∃ C, Cs[l]? = some C ∧ ComputesSlice C SATCertificate.satWord l) →
      SATCertificate.satWord phi = true →
      let pkt := pairPacket phi (encodePureCircuitList Cs)
      BinaryMachine.evaluate satSelfReduceProg pkt (bmClock (60000000000000 * 5 ^ 5 + 3) 5 pkt) = some true) := by
  refine ⟨fun clist' htrue => ?_, fun Cs hCs hsat => ?_⟩
  · rw [satSelfReduceProg_spec] at htrue
    have hs := Option.some.inj htrue; simp only [satSelfReduceSpecFn, pairPacket, unpackPairProof_pairProof] at hs
    cases hdec : SATCertificate.decodeFormula phi with
    | none => simp [hdec] at hs
    | some mf =>
        rcases mf with ⟨m, f⟩; simp only [hdec] at hs
        have hsat_f : FiniteSearch.sat f = true :=
          (FiniteSearch.sat_iff_satisfiable f).mpr ⟨fun i => OracleCircuit.lookup (selfReduceLoopFn clist' m phi).1 i.val, hs⟩
        simp [SATCertificate.satWord, hdec, hsat_f]
  · dsimp only; rw [satSelfReduceProg_spec]
    simp only [satSelfReduceSpecFn, pairPacket, unpackPairProof_pairProof]
    cases hdec : SATCertificate.decodeFormula phi with
    | none => simp [SATCertificate.satWord, hdec] at hsat
    | some mf =>
        rcases mf with ⟨m, f⟩; simp only [SATCertificate.satWord, hdec] at hsat
        have hphi : phi = SATCertificate.encodeFormula f := SATCertificate.decodeFormula_sound hdec
        have hacc : (selfReduceLoopFn (encodePureCircuitList Cs) m phi).1 =
            ConstructiveKarpLipton.circuitSelfReduce Cs f := by
          rw [hphi]; simpa [selfReduceLoopFn] using selfReduceLoopFn_encodeFormula Cs f []
        dsimp only; rw [hacc]; have hcomp := ConstructiveKarpLipton.circuitSelfReduce_complete Cs f (hphi ▸ hCs) hsat; simp [hcomp]

end CoreBinaryBlockGadgets

end PNP.UniformOMCollapse
