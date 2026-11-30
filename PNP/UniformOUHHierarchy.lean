import PNP.UniformOUPCore
import PNP.BinarySATCodecBridge

/-!
# Input-Oblivious Unambiguous Hierarchies (`OUH`, `OUH_•`, `OGTD`, `OUM`)

This module extends `PNP.UniformOUPCore` with the full hierarchy, generator–tester–decoder,
dot-operator, and single-query collapse theory of Edward A. Hirsch (*A note on input-oblivious
unambiguous hierarchies*, ECCC TR26-352, 2026) formalized natively on uniform clocked
`BinaryMachine.Program`s and `ClockedOracleMachine`s:

1. **Section 1 — Hierarchy, Generator–Tester–Decoder & Extracted Oracle Gadgets:**
   - Language-oracle hierarchy `InBM_OUSigmaK` / `InBM_OUH`, loose-access promise hierarchy
     `InBM_prOUHK` / `InBM_OUHK` / `InBM_prOUH` / `InBM_OUH_Bullet`, tally `NP` classes
     `InBM_Tally` / `InBM_Tally_NP`, single-query relativizations `InBM_*_OneQuery`,
     generator–tester–decoder classes `InBM_OGTD_*` / `InBM_OUGTD_*`, `InBM_P_OptP`,
     `InBM_sOprMA`, and `InBM_OUM`.
   - Exact-width witness padding (`padExactWidth` / `unpadTail`), prefix-free list encoding
     (`encList`), and parametric `StackBlock` oracle simulation (`sbBuildQuery`, `sbEvalOracle`).
2. **Section 2 — Dot-Operators, Single-Query Promise Reductions & `SOUP` Lowness:**
   - `InBM_OUP ↔ InBM_DotOExists InBM_prP`, `∃_ou · {prP, prOUP, OUP} = OUP`,
     `∃_ou · {co-prOUP, co-OUP} = OUP ∪ co-OUP`, alternating dot-operator collapse,
     single-query reductions `UP^{prUP[1]} = UP^{UP[1]}` and `OUP^{prOUP[1]} = OUP^{OUP[1]}`,
     and `SOUP` self-lowness (`P^{SOUP} ⊆ SOUP`, `OUP^{SOUP} = OUP`, `SOUP^{SOUP} = SOUP`).
3. **Section 3 — Main Theorems of `ECCC TR26-352`:**
   - Tally `NP` parallelization and closure (`P^{TALLY ∩ NP} = P_∥^{TALLY ∩ NP}`, `Lemma 2.7`),
     canonical `NP` generator reduction (`OGTD[NP] = OGTD[ONP] = OUGTD[FP^{ONP}, coONP, P]` and
     `OGTD[NP] = P/OptP`), upper bounds `OUH ⊆ P^{TALLY ∩ NP} ⊆ P_∥^{ONP}`,
     Hartmanis–Hemachandra certified-run simulation `OUH_• ⊆ OGTD[NP]`, and
     `OUH_• ⊆ OUM ∩ P^{ONP}` together with `OUM ⊆ OM ⊆ OMIN ∩ O2P ∩ OMA ⊆ InPPoly`.
4. **Section 4 — Clocked Karp–Lipton / `satWordBin` Bridges & Choice-Free Window Dichotomy:**
   - Unconditional and conditional collapse bridges connecting `OUP` / `OUH` / `OUM` to
     `PNP.UniformOMCollapse` and `PNP.BinarySATCodecBridge.satWordBin`, plus a choice-free
     (`[propext, Quot.sound]`) finite-window constructive dichotomy.
-/

namespace PNP.UniformOUHHierarchy

open PNP.OracleCircuit hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.KannanTheorem hiding Word
open PNP.SymmetricAlternationKannan hiding Word
open PNP.UniformOMCollapse hiding Word
open PNP.ClockedAlternationCore hiding Word
open PNP.ClockedAlternationHierarchy
open PNP.UniformOUP

/-! ## Section 1: Hierarchy Definitions, `OGTD`/`OUM`, and Parametric Oracle Gadgets -/

section HierarchyDefinitions

private theorem mkFin_ne' {k i j : Nat} {hi : i < k} {hj : j < k} (h : i ≠ j) :
    (⟨i, hi⟩ : Fin k) ≠ ⟨j, hj⟩ := fun heq => h (congrArg Fin.val heq)

private theorem bmClock_mono {ct₁ kt₁ ct₂ kt₂ : Nat} (h1 : ct₁ ≤ ct₂) (h2 : kt₁ ≤ kt₂)
    (z : Word) : bmClock ct₁ kt₁ z ≤ bmClock ct₂ kt₂ z := by
  simp only [bmClock]
  exact Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by omega) h2)

/-- Division-free quadratic pairing function on natural numbers. -/
def piPair (a b : Nat) : Nat := (a + b) * (a + b + 1) + a

/-- Polynomial upper bound `piPair a b ≤ (a + b + 1)^2`. -/
theorem piPair_le (a b : Nat) : piPair a b ≤ (a + b + 1) ^ 2 := by
  unfold piPair
  nlinarith

/-- Injectivity of `piPair` on `Nat × Nat`. -/
theorem piPair_inj {a₁ b₁ a₂ b₂ : Nat} (h : piPair a₁ b₁ = piPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold piPair at h
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : a₁ + b₁ + 1 ≤ a₂ + b₂ := hlt
      nlinarith
    · have hle : a₂ + b₂ + 1 ≤ a₁ + b₁ := hgt
      nlinarith
  have ha : a₁ = a₂ := by nlinarith
  exact ⟨ha, by omega⟩

/-- Total injective length pairing for single-query tagging (`Theorem 6.5`):
`tagTotalLen s l = 2 * s + 1 + 4 * piPair s l`. -/
def tagTotalLen (s l : Nat) : Nat := 2 * s + 1 + 4 * piPair s l

/-- Injectivity of `tagTotalLen` in both arguments `(s, l)`. -/
theorem tagTotalLen_inj {s₁ l₁ s₂ l₂ : Nat} (h : tagTotalLen s₁ l₁ = tagTotalLen s₂ l₂) :
    s₁ = s₂ ∧ l₁ = l₂ := by
  unfold tagTotalLen piPair at h
  have hsum : s₁ + l₁ = s₂ + l₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : s₁ + l₁ + 1 ≤ s₂ + l₂ := hlt
      nlinarith
    · have hle : s₂ + l₂ + 1 ≤ s₁ + l₁ := hgt
      nlinarith
  have hs : s₁ = s₂ := by nlinarith
  exact ⟨hs, by omega⟩

/-- Concrete polynomial-time clocked `BinaryMachine` oracle transducer computing an output
word of length `c_out * (|x| + 1)^k_out` bit-by-bit via `mach`. -/
structure ClockedOracleTransducer where
  -- Underlying clocked oracle machine evaluated on `pairPacket x (1^i)` for bit `i`.
  mach : ClockedOracleMachine
  -- Coefficient of the output-length polynomial.
  c_out : Nat
  -- Degree of the output-length polynomial.
  k_out : Nat

/-- Output length produced by `G` on input `x`. -/
def ClockedOracleTransducer.outLen (G : ClockedOracleTransducer) (x : Word) : Nat :=
  G.c_out * (x.length + 1) ^ G.k_out

/-- Evaluates transducer `G` on input `x` with oracle `O`, producing a word of length
`G.outLen x`. -/
def ClockedOracleTransducer.evalWord (G : ClockedOracleTransducer) (O : Word → Bool)
    (x : Word) : Word :=
  (List.range (G.outLen x)).map fun i =>
    decide (G.mach.eval O (pairPacket x (List.replicate i true)) = some true)

/-- Exact bit-length of `G.evalWord O x`. -/
@[simp] theorem ClockedOracleTransducer.evalWord_length (G : ClockedOracleTransducer)
    (O : Word → Bool) (x : Word) : (G.evalWord O x).length = G.outLen x := by
  simp [ClockedOracleTransducer.evalWord]

/-- Predicate asserting that a binary language `T` is a tally language (`T ⊆ {1}^*`). -/
def InBM_Tally (T : Word → Bool) : Prop :=
  ∀ x : Word, T x = true → ∃ m : Nat, x = List.replicate m true

/-- Uniform tally nondeterministic polynomial time (`TALLY ∩ NP`). -/
def InBM_Tally_NP (T : Word → Bool) : Prop :=
  InBM_Tally T ∧ SATCertificate.InNP T

/-- Single-query relativized promise `OUP` (`prOUP^{Π[1]}`): `M.cQ = 1` and `M.kQ = 0`. -/
def InBM_prOUP_OneQuery (O_yes O_no G_yes G_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (G_yes q = true ∧ G_no q = true)) ∧
  ∃ (M : ClockedOracleMachine) (cw kw : Nat),
    M.cQ = 1 ∧ M.kQ = 0 ∧
    ∀ n : Nat, ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n → ∀ O : Word → Bool, PromiseValid O_yes O_no O →
        (G_yes x = true →
          M.eval O (pairPacket x w) = some true ∧
          ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → w' ≠ w →
            M.eval O (pairPacket x w') = some false) ∧
        (G_no x = true → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
          M.eval O (pairPacket x w') = some false)

/-- Single-query relativized `OUP^{A[1]}`. -/
def InBM_OUP_OneQuery (A L : Word → Bool) : Prop :=
  InBM_prOUP_OneQuery A (fun q => !A q) L (fun x => !L x)

/-- Single-query relativized promise `UP` (`prUP^{Π[1]}`). -/
def InBM_prUP_OneQuery (O_yes O_no G_yes G_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (G_yes q = true ∧ G_no q = true)) ∧
  ∃ (M : ClockedOracleMachine) (cw kw : Nat),
    M.cQ = 1 ∧ M.kQ = 0 ∧
    ∀ x : Word,
      let B := cw * (x.length + 1) ^ kw
      (G_yes x = true → ∃ w : Word, w.length ≤ B ∧
        ∀ O : Word → Bool, PromiseValid O_yes O_no O →
          M.eval O (pairPacket x w) = some true ∧
          ∀ w' : Word, w'.length ≤ B → w' ≠ w →
            M.eval O (pairPacket x w') = some false) ∧
      (G_no x = true → ∀ O : Word → Bool, PromiseValid O_yes O_no O →
        ∀ w' : Word, w'.length ≤ B → M.eval O (pairPacket x w') = some false)

/-- Single-query relativized `UP^{A[1]}`. -/
def InBM_UP_OneQuery (A L : Word → Bool) : Prop :=
  InBM_prUP_OneQuery A (fun q => !A q) L (fun x => !L x)

/-- Pads a witness `w` (`|w| + 1 ≤ B`) to exact length `B` with `true :: 0^{B - |w| - 1}`. -/
def padExactWidth (B : Nat) (w : Word) : Word :=
  w ++ [true] ++ List.replicate (B - w.length - 1) false

/-- Exact length of `padExactWidth B w` whenever `w.length + 1 ≤ B`. -/
theorem padExactWidth_length {B : Nat} {w : Word} (h : w.length + 1 ≤ B) :
    (padExactWidth B w).length = B := by
  simp only [padExactWidth, List.length_append, List.length_cons, List.length_nil,
    List.length_replicate]
  omega

/-- Strips the trailing `[true] ++ false^*` marker produced by `padExactWidth`. -/
def unpadTail (u : Word) : Option Word :=
  match u.reverse.dropWhile (fun b => !b) with
  | true :: r => some r.reverse
  | _ => none

private theorem length_dropWhile_le' {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: t => by
      by_cases h : p a = true
      · simp only [List.dropWhile_cons, h, ↓reduceIte, List.length_cons]
        exact Nat.le_trans (length_dropWhile_le' p t) (Nat.le_succ _)
      · simp [h]

/-- Round-trip inversion `unpadTail (w ++ [true] ++ 0^m) = some w`. -/
theorem unpadTail_pad (w : Word) (m : Nat) :
    unpadTail (w ++ [true] ++ List.replicate m false) = some w := by
  unfold unpadTail
  have hrep : (List.replicate m false ++ true :: w.reverse).dropWhile (fun b => !b) =
      true :: w.reverse := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, ih]
  have hrev : (w ++ [true] ++ List.replicate m false).reverse =
      List.replicate m false ++ true :: w.reverse := by
    simp [List.append_assoc]
  rw [hrev, hrep]
  simp

/-- Inverse upper bound: `unpadTail u = some w` implies `w.length + 1 ≤ u.length`. -/
theorem unpadTail_length_le {u w : Word} (h : unpadTail u = some w) :
    w.length + 1 ≤ u.length := by
  unfold unpadTail at h
  cases hdw : u.reverse.dropWhile (fun b => !b) with
  | nil => simp [hdw] at h
  | cons b r =>
      cases b
      · simp [hdw] at h
      · simp only [hdw, Option.some.injEq] at h
        have hlen := length_dropWhile_le' (fun b => !b) u.reverse
        rw [hdw, List.length_cons, List.length_reverse] at hlen
        subst h
        simpa [List.length_reverse] using hlen

/-- Prefix-free injective list encoding of `List Word` using `pairPacket`. -/
def encList : List Word → Word
  | [] => []
  | w :: rest => pairPacket w (encList rest)

/-- Injectivity of `encList`. -/
theorem encList_inj {l₁ l₂ : List Word} (h : encList l₁ = encList l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => rfl
      | cons a rest =>
          exfalso
          have hlen := congrArg List.length h
          simp [encList] at hlen
  | cons a rest₁ ih =>
      cases l₂ with
      | nil =>
          exfalso
          have hlen := congrArg List.length h
          simp [encList] at hlen
      | cons b rest₂ =>
          simp only [encList] at h
          have hunp := congrArg unpackPairProof h
          change unpackPairProof (pairProof a (encList rest₁)) =
            unpackPairProof (pairProof b (encList rest₂)) at hunp
          rw [unpackPairProof_pairProof, unpackPairProof_pairProof] at hunp
          have heq := Option.some.inj hunp
          obtain ⟨rfl, hrest⟩ := Prod.mk.inj heq
          rw [ih hrest]

/-- Polynomial length upper bound on `encList l` when all entries have length at most `B`. -/
theorem encList_length_le (l : List Word) (B : Nat) (hB : ∀ w ∈ l, w.length ≤ B) :
    (encList l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [encList]
  | cons a rest ih =>
      have ha : a.length ≤ B := hB a (by simp)
      have hrest : (encList rest).length ≤ rest.length * (2 * B + 1) :=
        ih (fun w hw => hB w (by simp [hw]))
      change (pairPacket a (encList rest)).length ≤ (rest.length + 1) * (2 * B + 1)
      rw [pairPacket_length, Nat.add_mul, Nat.one_mul]
      omega

/-- Builds `triplePacket (st rA) (st rB) (st rC)` into empty `rOut`, preserving `rA, rB, rC`
(`rTmp = rScr = []`). -/
def sbMakeTriple (k : Nat) (rA rB rC rOut rTmp rScr : Fin k) : StackBlock k 1 :=
  sbSeq1 (sbPackPair k rB rC rTmp rScr)
    (sbSeq1 (sbPackPair k rA rTmp rOut rScr) (sbClear k rTmp))

/-- `SB` specification for `sbMakeTriple`. -/
theorem sb_makeTriple {k : Nat} {rA rB rC rOut rTmp rScr : Fin k}
    (_hAB : rA ≠ rB) (_hAC : rA ≠ rC) (hAO : rA ≠ rOut) (hAT : rA ≠ rTmp) (hAS : rA ≠ rScr)
    (_hBC : rB ≠ rC) (hBO : rB ≠ rOut) (hBT : rB ≠ rTmp) (hBS : rB ≠ rScr)
    (hCO : rC ≠ rOut) (hCT : rC ≠ rTmp) (hCS : rC ≠ rScr)
    (hOT : rOut ≠ rTmp) (hOS : rOut ≠ rScr) (hTS : rTmp ≠ rScr)
    (st : SBState k) (ho : st rOut = []) (ht : st rTmp = []) (hs : st rScr = []) :
    SB (sbMakeTriple k rA rB rC rOut rTmp rScr) st 0
      (sbUpd st rOut (triplePacket (st rA) (st rB) (st rC)))
      (14 * (st rA).length + 34 * (st rB).length + 17 * (st rC).length + 52) := by
  have e1 := sb_packPair hBT hBS hCT hCS hTS st hs
  let s1 := sbUpd st rTmp (pairProof (st rB) (st rC) ++ st rTmp)
  have e2 := sb_packPair hAO hAS hOT.symm hTS hOS s1 (by simp [s1, hs, hTS.symm])
  let s2 := sbUpd s1 rOut (pairProof (s1 rA) (s1 rTmp) ++ s1 rOut)
  have e3 := sb_clear rTmp s2
  let s3 := sbUpd s2 rTmp []
  have hs3 : s3 = sbUpd st rOut (triplePacket (st rA) (st rB) (st rC)) := by
    funext r
    by_cases h_o : r = rOut
    · subst h_o
      simp [s3, s2, s1, sbUpd, hOT, hAT, ht, ho, triplePacket, pairPacket]
    by_cases h_t : r = rTmp
    · subst h_t; simp [s3, s2, s1, sbUpd, hOT.symm, ht]
    simp [s3, s2, s1, sbUpd, h_o, h_t]
  have hcomb := sb_seq1 e1 (sb_seq1 e2 e3)
  change SB _ st 0 s3 _ at hcomb
  rw [hs3] at hcomb
  have la : (s1 rA).length = (st rA).length := by simp [s1, hAT]
  have lt1 : (s1 rTmp).length = 2 * (st rB).length + (st rC).length + 1 := by
    simp [s1, ht]
  have lt2 : (s2 rTmp).length = 2 * (st rB).length + (st rC).length + 1 := by
    simpa [s2, sbUpd, hOT.symm] using lt1
  rw [la, lt1, lt2] at hcomb
  exact sb_weaken hcomb (by omega)

/-- Builds the `bmBuildQuery` query of `M` on `(rPkt = 12, rAns = 13)` (where `rAns` holds
`ans.reverse`) into empty `rQuery = 14`, assuming `15..21` are `[]` and leaving `13` (`rAns`)
unchanged and `15..21` back to `[]`. -/
def sbBuildQuery (M : ClockedOracleMachine) (k : Nat) : StackBlock (k + 23) 1 :=
  let rPkt : Fin (k + 23) := ⟨12, by omega⟩
  let rAns : Fin (k + 23) := ⟨13, by omega⟩
  let rQuery : Fin (k + 23) := ⟨14, by omega⟩
  let rArg : Fin (k + 23) := ⟨15, by omega⟩
  let rJCtr : Fin (k + 23) := ⟨17, by omega⟩
  let rJUn : Fin (k + 23) := ⟨18, by omega⟩
  let rTmp : Fin (k + 23) := ⟨19, by omega⟩
  let rScr1 : Fin (k + 23) := ⟨20, by omega⟩
  let rScr2 : Fin (k + 23) := ⟨21, by omega⟩
  let stepBody : StackBlock (k + 23) 2 :=
    sbSeq1 (sbMakeTriple (k + 23) rPkt rTmp rJUn rArg rScr1 rScr2)
      (sbSeq1
        (sbSeq3 (sbRunClockedBM M.p_qcont M.cq M.kq (k + 11) rArg)
          (sbSeq3 (sbRunClockedBM M.p_qbit M.cq M.kq (k + 11) rArg)
            (.push rQuery true) (.push rQuery false) (.push rQuery false))
          .nop .nop)
        (sbSeq1 (sbClear (k + 23) rArg) (sbSeq1 (.push rJUn true) (sbRet 1))))
  let body : StackBlock (k + 23) 2 := sbIfPop rJCtr (sbRet 0) stepBody stepBody
  sbSeq1 (sbPolyP (k + 23) M.cL M.kL 1 rPkt rJCtr rArg rTmp rScr1 rScr2)
    (sbSeq1 (sbCopyWord (k + 23) rAns rScr1 rArg)
      (sbSeq1 (sbRevInto (k + 23) rScr1 rTmp)
        (sbSeq1 (.loop body)
          (sbSeq1 (sbClear (k + 23) rTmp)
            (sbSeq1 (sbClear (k + 23) rJUn)
              (sbSeq1 (sbRevInto (k + 23) rQuery rTmp)
                (sbMoveWord (k + 23) rTmp rQuery rScr1)))))))

/-- `SB` specification for `sbBuildQuery`: computes `bmBuildQuery` into `rQuery = 14`, preserving
`rPkt`, `rAns`, `0..11`, and `22..k+22` and cleaning `15..21` back to `[]`. -/
theorem sb_buildQuery (M : ClockedOracleMachine) (k : Nat) :
    ∃ C D : Nat, ∀ (st : SBState (k + 23)) (ansFwd : Word),
      st ⟨13, by omega⟩ = ansFwd.reverse →
      (∀ r : Fin (k + 23), r.val < 12 → st r = []) →
      st ⟨14, by omega⟩ = [] → st ⟨15, by omega⟩ = [] →
      st ⟨17, by omega⟩ = [] → st ⟨18, by omega⟩ = [] →
      st ⟨19, by omega⟩ = [] → st ⟨20, by omega⟩ = [] → st ⟨21, by omega⟩ = [] →
      let pkt := st ⟨12, by omega⟩
      let L := M.cL * (pkt.length + 1) ^ M.kL
      SB (sbBuildQuery M k) st 0
        (sbUpd st ⟨14, by omega⟩ (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq L pkt ansFwd))
        (C * (pkt.length + ansFwd.length + 2) ^ D) := by
  let rPkt : Fin (k + 23) := ⟨12, by omega⟩
  let rAns : Fin (k + 23) := ⟨13, by omega⟩
  let rQuery : Fin (k + 23) := ⟨14, by omega⟩
  let rArg : Fin (k + 23) := ⟨15, by omega⟩
  let rJCtr : Fin (k + 23) := ⟨17, by omega⟩
  let rJUn : Fin (k + 23) := ⟨18, by omega⟩
  let rTmp : Fin (k + 23) := ⟨19, by omega⟩
  let rScr1 : Fin (k + 23) := ⟨20, by omega⟩
  let rScr2 : Fin (k + 23) := ⟨21, by omega⟩
  obtain ⟨C1, D1, hP1⟩ := sb_polyP_poly (k := k + 23) M.cL M.kL 1 (by omega)
    (rX := rPkt) (rOut := rJCtr) (rBase := rArg) (rPow := rTmp) (rScr1 := rScr1) (rScr2 := rScr2)
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
  obtain ⟨C2, D2, hBMc⟩ := sb_runClockedBM_poly M.p_qcont M.cq M.kq (k + 11) rArg (by simp [rArg])
  obtain ⟨C3, D3, hBMb⟩ := sb_runClockedBM_poly M.p_qbit M.cq M.kq (k + 11) rArg (by simp [rArg])
  let stepBody : StackBlock (k + 23) 2 :=
    sbSeq1 (sbMakeTriple (k + 23) rPkt rTmp rJUn rArg rScr1 rScr2)
      (sbSeq1
        (sbSeq3 (sbRunClockedBM M.p_qcont M.cq M.kq (k + 11) rArg)
          (sbSeq3 (sbRunClockedBM M.p_qbit M.cq M.kq (k + 11) rArg)
            (.push rQuery true) (.push rQuery false) (.push rQuery false))
          .nop .nop)
        (sbSeq1 (sbClear (k + 23) rArg) (sbSeq1 (.push rJUn true) (sbRet 1))))
  let body : StackBlock (k + 23) 2 := sbIfPop rJCtr (sbRet 0) stepBody stepBody
  -- Exponent & constant for outer wrapper:
  let Kmax := max M.kL 1
  let D_b := max D2 D3
  let D_step := Kmax * D_b + Kmax
  let C_arg := 2 * M.cL + 6
  let C_step :=
    (36 * C_arg + 75) + (C2 * C_arg ^ D_b + C3 * C_arg ^ D_b + 10)
  let D_tot := max D1 (D_step + Kmax) + 1
  let C_tot := C1 + (M.cL + 2) * C_step + 40 * (M.cL + 2) + 40
  refine ⟨C_tot, D_tot, fun st ansFwd hans hclean0 hq h15 h17 h18 h19 h20 h21 => ?_⟩
  set pkt := st rPkt
  set L := M.cL * (pkt.length + 1) ^ M.kL
  set S := pkt.length + ansFwd.length + 2
  have hans' : st rAns = ansFwd.reverse := hans
  have hq' : st rQuery = [] := hq
  have h15' : st rArg = [] := h15
  have h17' : st rJCtr = [] := h17
  have h18' : st rJUn = [] := h18
  have h19' : st rTmp = [] := h19
  have h20' : st rScr1 = [] := h20
  have h21' : st rScr2 = [] := h21
  have hS : 1 ≤ S := by dsimp [S]; omega
  have hL_le : L ≤ M.cL * S ^ Kmax := by
    have h1 : pkt.length + 1 ≤ S := by dsimp [S]; omega
    have h2 : (pkt.length + 1) ^ M.kL ≤ S ^ M.kL := Nat.pow_le_pow_left h1 _
    have h3 : S ^ M.kL ≤ S ^ Kmax := Nat.pow_le_pow_right hS (le_max_left _ _)
    exact Nat.mul_le_mul_left M.cL (le_trans h2 h3)
  have hL_S : L + 1 ≤ (M.cL + 1) * S ^ Kmax := by
    have h1 : 1 ≤ S ^ Kmax := Nat.one_le_pow _ _ hS
    rw [Nat.add_mul, Nat.one_mul]; omega
  have ep1 := hP1 st h17' h15' h19' h20' h21'
  let s1 := sbUpd st rJCtr (List.replicate L true)
  have ec := sb_copyWord (src := rAns) (dst := rScr1) (scr := rArg)
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    s1 (by dsimp [s1]; rw [sbUpd_ne _ (mkFin_ne' (by decide) : rArg ≠ rJCtr)]; exact h15')
  let s2 := sbUpd s1 rScr1 (s1 rAns ++ s1 rScr1)
  have er := sb_revInto (src := rScr1) (dst := rTmp) (mkFin_ne' (by decide)) s2
  let s3 := sbUpd (sbUpd s2 rScr1 []) rTmp ((s2 rScr1).reverse ++ s2 rTmp)
  have hs3_eq : s3 = sbUpd (sbUpd st rJCtr (List.replicate L true)) rTmp ansFwd := by
    funext r
    by_cases h_tmp : r = rTmp
    · subst h_tmp
      simp [s3, s2, s1, sbUpd, rTmp, rScr1, rJCtr, rAns, hans', h19', h20']
    by_cases h_scr1 : r = rScr1
    · subst h_scr1; simp [s3, s2, s1, sbUpd, rTmp, rScr1, rJCtr, h20']
    by_cases h_ctr : r = rJCtr
    · subst h_ctr; simp [s3, s2, s1, sbUpd, rTmp, rScr1, rJCtr]
    simp [s3, s2, s1, sbUpd, h_tmp, h_scr1, h_ctr]
  -- Loop invariant for `j` steps from `0` to `L`:
  let evalBit (j : Nat) : Option Bool :=
    have qpkt := triplePacket pkt ansFwd (List.replicate j true)
    if BinaryMachine.evaluate M.p_qcont qpkt (bmClock M.cq M.kq qpkt) = some true then
      some (decide (BinaryMachine.evaluate M.p_qbit qpkt (bmClock M.cq M.kq qpkt) = some true))
    else none
  have hloop : ∀ (rem j : Nat) (acc : Word) (sa : SBState (k + 23)),
      rem + j = L →
      sa rPkt = pkt → sa rAns = ansFwd.reverse → sa rTmp = ansFwd →
      sa rQuery = acc.reverse → sa rJCtr = List.replicate rem true →
      sa rJUn = List.replicate j true →
      sa rArg = [] → sa rScr1 = [] → sa rScr2 = [] →
      (∀ r : Fin (k + 23), r.val < 12 → sa r = []) →
      (∀ r : Fin (k + 23), r.val = 16 ∨ 22 ≤ r.val → sa r = st r) →
      ∃ sf,
        SB (.loop body) sa 0 sf ((rem + 1) * (C_step * S ^ D_step) + 2) ∧
        sf rQuery = (acc ++ (List.range rem).filterMap (fun off => evalBit (j + off))).reverse ∧
        sf rPkt = pkt ∧ sf rAns = ansFwd.reverse ∧ sf rTmp = ansFwd ∧
        sf rJCtr = [] ∧ (sf rJUn).length = L ∧
        sf rArg = [] ∧ sf rScr1 = [] ∧ sf rScr2 = [] ∧
        (∀ r : Fin (k + 23), r.val < 12 → sf r = []) ∧
        (∀ r : Fin (k + 23), r.val = 16 ∨ 22 ≤ r.val → sf r = st r) := by
    intro rem
    induction rem with
    | zero =>
        intro j acc sa hrem hpkt' hans' htmp' hq' hjc' hju' harg' hs1' hs2' hc0' htail'
        have hj : j = L := by omega
        refine ⟨sa, sb_weaken (sb_loop_exit (sb_ifPop_empty (Bf := stepBody) (Bt := stepBody)
          hjc' (sb_ret (0 : Fin 2) sa))) (by omega), ?_⟩
        refine ⟨by simpa using hq', hpkt', hans', htmp', hjc',
          by simpa [hj] using congrArg List.length hju',
          harg', hs1', hs2', hc0', htail'⟩
    | succ rem ih =>
        intro j acc sa hrem hpkt' hans' htmp' hq' hjc' hju' harg' hs1' hs2' hc0' htail'
        let sb0 := sbUpd sa rJCtr (List.replicate rem true)
        have emt := sb_makeTriple
          (rA := rPkt) (rB := rTmp) (rC := rJUn) (rOut := rArg) (rTmp := rScr1) (rScr := rScr2)
          (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
          (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
          (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
          (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
          (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
          sb0 (by simp [sb0, rArg, rJCtr, harg']) (by simp [sb0, rScr1, rJCtr, hs1'])
          (by simp [sb0, rScr2, rJCtr, hs2'])
        let qpkt := triplePacket pkt ansFwd (List.replicate j true)
        have hsb0_pkt : sb0 rPkt = pkt := by simp [sb0, rPkt, rJCtr, hpkt']
        have hsb0_tmp : sb0 rTmp = ansFwd := by simp [sb0, rTmp, rJCtr, htmp']
        have hsb0_ju : sb0 rJUn = List.replicate j true := by simp [sb0, rJUn, rJCtr, hju']
        let sb1 := sbUpd sb0 rArg qpkt
        have emt' : SB (sbMakeTriple (k + 23) rPkt rTmp rJUn rArg rScr1 rScr2) sb0 0 sb1
            (14 * pkt.length + 34 * ansFwd.length + 17 * j + 52) := by
          simpa [sb1, qpkt, hsb0_pkt, hsb0_tmp, hsb0_ju] using emt
        have hsb1_clean : ∀ r : Fin (k + 23), r.val < 12 → sb1 r = [] := by
          intro r hr; simp [sb1, sb0, sbUpd, show r ≠ rArg by exact mkFin_ne' (by omega),
            show r ≠ rJCtr by exact mkFin_ne' (by omega), hc0' r hr]
        have hsb1_arg : sb1 rArg = qpkt := by simp [sb1]
        have eqc := hBMc sb1 hsb1_clean
        have eqb := hBMb sb1 hsb1_clean
        rw [hsb1_arg] at eqc eqb
        let nextAcc := match evalBit j with | some b => acc ++ [b] | none => acc
        let sb2 := sbUpd sb1 rQuery nextAcc.reverse
        have hcond : SB (sbSeq3 (sbRunClockedBM M.p_qcont M.cq M.kq (k + 11) rArg)
            (sbSeq3 (sbRunClockedBM M.p_qbit M.cq M.kq (k + 11) rArg)
              (.push rQuery true) (.push rQuery false) (.push rQuery false))
            .nop .nop) sb1 0 sb2
            (C2 * (qpkt.length + 2) ^ D2 + C3 * (qpkt.length + 2) ^ D3 + 2) := by
          cases hc : BinaryMachine.evaluate M.p_qcont qpkt (bmClock M.cq M.kq qpkt) with
          | none =>
              rw [hc] at eqc
              have hs_eq : sb2 = sb1 := by
                funext r; by_cases hr : r = rQuery
                · subst hr; simp [sb2, sb1, sb0, nextAcc, evalBit, qpkt, hc, hq', rQuery, rArg, rJCtr]
                · simp [sb2, hr]
              rw [hs_eq]
              exact sb_weaken (sb_seq3_2 eqc (sb_nop sb1)) (by omega)
          | some bc =>
              cases bc
              · rw [hc] at eqc
                have hs_eq : sb2 = sb1 := by
                  funext r; by_cases hr : r = rQuery
                  · subst hr; simp [sb2, sb1, sb0, nextAcc, evalBit, qpkt, hc, hq', rQuery, rArg, rJCtr]
                  · simp [sb2, hr]
                rw [hs_eq]
                exact sb_weaken (sb_seq3_1 eqc (sb_nop sb1)) (by omega)
              · rw [hc] at eqc
                cases hb : BinaryMachine.evaluate M.p_qbit qpkt (bmClock M.cq M.kq qpkt) with
                | none =>
                    rw [hb] at eqb
                    have hp_push := sb_push rQuery false sb1
                    have hs_eq : sbUpd sb1 rQuery (false :: sb1 rQuery) = sb2 := by
                      funext r; by_cases hr : r = rQuery
                      · subst hr; simp [sb2, sb1, sb0, nextAcc, evalBit, qpkt, hc, hb, hq', rQuery, rArg, rJCtr]
                      · simp [sb2, hr]
                    rw [hs_eq] at hp_push
                    exact sb_weaken (sb_seq3_0 eqc (sb_seq3_2 eqb hp_push)) (by omega)
                | some bb =>
                    cases bb
                    · rw [hb] at eqb
                      have hp_push := sb_push rQuery false sb1
                      have hs_eq : sbUpd sb1 rQuery (false :: sb1 rQuery) = sb2 := by
                        funext r; by_cases hr : r = rQuery
                        · subst hr; simp [sb2, sb1, sb0, nextAcc, evalBit, qpkt, hc, hb, hq', rQuery, rArg, rJCtr]
                        · simp [sb2, hr]
                      rw [hs_eq] at hp_push
                      exact sb_weaken (sb_seq3_0 eqc (sb_seq3_1 eqb hp_push)) (by omega)
                    · rw [hb] at eqb
                      have hp_push := sb_push rQuery true sb1
                      have hs_eq : sbUpd sb1 rQuery (true :: sb1 rQuery) = sb2 := by
                        funext r; by_cases hr : r = rQuery
                        · subst hr; simp [sb2, sb1, sb0, nextAcc, evalBit, qpkt, hc, hb, hq', rQuery, rArg, rJCtr]
                        · simp [sb2, hr]
                      rw [hs_eq] at hp_push
                      exact sb_weaken (sb_seq3_0 eqc (sb_seq3_0 eqb hp_push)) (by omega)
        have eclrArg := sb_clear rArg sb2
        let sb3 := sbUpd sb2 rArg []
        have epushJ := sb_push rJUn true sb3
        let sb4 := sbUpd sb3 rJUn (true :: sb3 rJUn)
        have hstep_body := sb_seq1 emt' (sb_seq1 hcond (sb_seq1 eclrArg (sb_seq1 epushJ (sb_ret (1 : Fin 2) sb4))))
        have hstep_if : SB body sa 1 sb4 _ :=
          sb_ifPop_true (by simpa [List.replicate_succ] using hjc') hstep_body
        obtain ⟨sf, hsf, hpost⟩ := ih (j + 1) nextAcc sb4 (by omega)
          (by simp [sb4, sb3, sb2, sb1, sb0, rPkt, rJUn, rArg, rQuery, rJCtr, hpkt'])
          (by simp [sb4, sb3, sb2, sb1, sb0, rAns, rJUn, rArg, rQuery, rJCtr, hans'])
          (by simp [sb4, sb3, sb2, sb1, sb0, rTmp, rJUn, rArg, rQuery, rJCtr, htmp'])
          (by simp [sb4, sb3, sb2, sb1, sb0, rQuery, rJUn, rArg])
          (by simp [sb4, sb3, sb2, sb1, sb0, rJCtr, rJUn, rArg, rQuery])
          (by simp [sb4, sb3, sb2, sb1, sb0, rJUn, rArg, rQuery, rJCtr, hju', List.replicate_succ])
          (by simp [sb4, sb3, sb2, sb1, sb0, rArg, rJUn])
          (by simp [sb4, sb3, sb2, sb1, sb0, rScr1, rJUn, rArg, rQuery, rJCtr, hs1'])
          (by simp [sb4, sb3, sb2, sb1, sb0, rScr2, rJUn, rArg, rQuery, rJCtr, hs2'])
          (fun r hr => by simp [sb4, sb3, sb2, sb1, sb0, sbUpd,
            show r ≠ rJUn by exact mkFin_ne' (by omega),
            show r ≠ rArg by exact mkFin_ne' (by omega),
            show r ≠ rQuery by exact mkFin_ne' (by omega),
            show r ≠ rJCtr by exact mkFin_ne' (by omega), hc0' r hr])
          (fun r hr => by simp [sb4, sb3, sb2, sb1, sb0, sbUpd,
            show r ≠ rJUn by exact mkFin_ne' (by omega),
            show r ≠ rArg by exact mkFin_ne' (by omega),
            show r ≠ rQuery by exact mkFin_ne' (by omega),
            show r ≠ rJCtr by exact mkFin_ne' (by omega), htail' r hr])
        -- Bound one loop step by `C_step * S ^ D_step`:
        have hqpkt_len : qpkt.length + 2 ≤ C_arg * S ^ Kmax := by
          have hj_le : j ≤ L := by omega
          have hj_S : j ≤ M.cL * S ^ Kmax := le_trans hj_le hL_le
          have htri : qpkt.length = 2 * pkt.length + 2 * ansFwd.length + j + 2 := by
            simp [qpkt, triplePacket]; omega
          have h1 : 1 ≤ S ^ Kmax := Nat.one_le_pow _ _ hS
          have hS_pow : S ≤ S ^ Kmax := by
            have := Nat.pow_le_pow_right hS (show 1 ≤ Kmax by dsimp [Kmax]; omega)
            simpa using this
          have hc : C_arg * S ^ Kmax = 2 * (M.cL * S ^ Kmax) + 6 * S ^ Kmax := by
            dsimp [C_arg]; ring
          have hpkt_le : pkt.length ≤ S ^ Kmax := le_trans (by dsimp [S]; omega) hS_pow
          have hans_le : ansFwd.length ≤ S ^ Kmax := le_trans (by dsimp [S]; omega) hS_pow
          rw [hc]
          omega
        have hpow_b : ∀ d, d ≤ D_b → (qpkt.length + 2) ^ d ≤ C_arg ^ D_b * S ^ D_step := by
          intro d hd
          have h1 : (qpkt.length + 2) ^ d ≤ (qpkt.length + 2) ^ D_b :=
            Nat.pow_le_pow_right (by omega) hd
          have h2 : (qpkt.length + 2) ^ D_b ≤ (C_arg * S ^ Kmax) ^ D_b :=
            Nat.pow_le_pow_left hqpkt_len D_b
          rw [Nat.mul_pow, ← Nat.pow_mul] at h2
          have h3 : S ^ (Kmax * D_b) ≤ S ^ D_step :=
            Nat.pow_le_pow_right hS (by dsimp [D_step]; omega)
          calc (qpkt.length + 2) ^ d ≤ C_arg ^ D_b * S ^ (Kmax * D_b) := le_trans h1 h2
            _ ≤ C_arg ^ D_b * S ^ D_step := Nat.mul_le_mul_left _ h3
        have hstep_bd : 1 + ((14 * pkt.length + 34 * ansFwd.length + 17 * j + 52) +
            ((C2 * (qpkt.length + 2) ^ D2 + C3 * (qpkt.length + 2) ^ D3 + 2) +
              ((2 * (sb2 rArg).length + 2) + 2))) ≤ C_step * S ^ D_step := by
          have harg2 : (sb2 rArg).length = qpkt.length := by
            dsimp [sb2, sb1]
            rw [sbUpd_ne _ (mkFin_ne' (by decide) : rArg ≠ rQuery), sbUpd_self]
          rw [harg2]
          have hq_1 : qpkt.length + 2 ≤ C_arg * S ^ D_step := by
            have : S ^ Kmax ≤ S ^ D_step := Nat.pow_le_pow_right hS (by dsimp [D_step]; omega)
            calc qpkt.length + 2 ≤ C_arg * S ^ Kmax := hqpkt_len
              _ ≤ C_arg * S ^ D_step := Nat.mul_le_mul_left _ this
          have hq_2 := hpow_b D2 (le_max_left _ _)
          have hq_3 := hpow_b D3 (le_max_right _ _)
          have h1_pow : 1 ≤ S ^ D_step := Nat.one_le_pow _ _ hS
          have h_lin : 14 * pkt.length + 34 * ansFwd.length + 17 * j + 2 * qpkt.length + 60 ≤
              (36 * C_arg + 75) * S ^ D_step := by
            have hpkt_le : pkt.length ≤ S := by dsimp [S]; omega
            have hans_le : ansFwd.length ≤ S := by dsimp [S]; omega
            have hj_le : j ≤ L := by omega
            have hj_S : j ≤ C_arg * S ^ D_step := by
              have : S ^ Kmax ≤ S ^ D_step := Nat.pow_le_pow_right hS (by dsimp [D_step]; omega)
              have hj2 : j ≤ M.cL * S ^ Kmax := le_trans hj_le hL_le
              calc j ≤ M.cL * S ^ Kmax := hj2
                _ ≤ C_arg * S ^ Kmax := Nat.mul_le_mul_right _ (by dsimp [C_arg]; omega)
                _ ≤ C_arg * S ^ D_step := Nat.mul_le_mul_left _ this
            have hS_pow : S ≤ S ^ D_step := by
              have := Nat.pow_le_pow_right hS (show 1 ≤ D_step by dsimp [D_step, Kmax]; omega)
              simpa using this
            calc 14 * pkt.length + 34 * ansFwd.length + 17 * j + 2 * qpkt.length + 60
              _ ≤ 14 * S ^ D_step + 34 * S ^ D_step + 17 * (C_arg * S ^ D_step) +
                    2 * (C_arg * S ^ D_step) + 60 * S ^ D_step := by omega
              _ = (19 * C_arg + 108) * S ^ D_step := by ring
              _ ≤ (36 * C_arg + 75) * S ^ D_step := by
                  have : 19 * C_arg + 108 ≤ 36 * C_arg + 75 := by dsimp [C_arg]; omega
                  exact Nat.mul_le_mul_right _ this
          have h_bm : C2 * (qpkt.length + 2) ^ D2 + C3 * (qpkt.length + 2) ^ D3 + 2 ≤
              (C2 * C_arg ^ D_b + C3 * C_arg ^ D_b + 10) * S ^ D_step := by
            have hc2 := Nat.mul_le_mul_left C2 hq_2
            have hc3 := Nat.mul_le_mul_left C3 hq_3
            have hadd : (C2 * C_arg ^ D_b + C3 * C_arg ^ D_b + 10) * S ^ D_step =
                C2 * (C_arg ^ D_b * S ^ D_step) + C3 * (C_arg ^ D_b * S ^ D_step) + 10 * S ^ D_step := by ring
            rw [hadd]
            omega
          have hcs : C_step * S ^ D_step =
              (36 * C_arg + 75) * S ^ D_step + (C2 * C_arg ^ D_b + C3 * C_arg ^ D_b + 10) * S ^ D_step := by
            dsimp [C_step]; ring
          rw [hcs]
          omega
        refine ⟨sf, sb_weaken (sb_loop_step hstep_if hsf) (by
          have : (rem + 1 + 1) * (C_step * S ^ D_step) + 2 =
              C_step * S ^ D_step + ((rem + 1) * (C_step * S ^ D_step) + 2) := by ring
          omega), ?_⟩
        rcases hpost with ⟨hqf, hrest⟩
        refine ⟨?_, hrest⟩
        rw [hqf]
        congr 1
        rw [List.range_succ_eq_map, List.filterMap_cons]
        simp only [Nat.add_zero]
        dsimp [nextAcc]
        cases h_ev : evalBit j with
        | none =>
            have hfn : (fun off => evalBit (j + 1 + off)) =
                ((fun off => evalBit (j + off)) ∘ Nat.succ) := by
              funext off; simp [Function.comp, Nat.add_comm, Nat.add_left_comm]
            simp only [List.filterMap_map, hfn]
        | some b =>
            have hfn : (fun off => evalBit (j + 1 + off)) =
                ((fun off => evalBit (j + off)) ∘ Nat.succ) := by
              funext off; simp [Function.comp, Nat.add_comm, Nat.add_left_comm]
            simp only [List.filterMap_map, List.append_assoc, List.singleton_append, hfn]
  obtain ⟨sf, eloop, hqf, hpktf, hansf, htmpf, hjcf, hjuf, hargf, hs1f, hs2f, hc0f, htailf⟩ :=
    hloop L 0 [] s3 (by omega)
      (by simp [hs3_eq, rPkt, rTmp, rJCtr, pkt]) (by simp [hs3_eq, rAns, rTmp, rJCtr, hans'])
      (by simp [hs3_eq, rTmp]) (by simp [hs3_eq, rQuery, rTmp, rJCtr, hq']) (by simp [hs3_eq, rJCtr, rTmp])
      (by simp [hs3_eq, rJUn, rTmp, rJCtr, h18']) (by simp [hs3_eq, rArg, rTmp, rJCtr, h15'])
      (by simp [hs3_eq, rScr1, rTmp, rJCtr, h20']) (by simp [hs3_eq, rScr2, rTmp, rJCtr, h21'])
      (fun r hr => by simp [hs3_eq, sbUpd,
        show r ≠ rTmp by exact mkFin_ne' (by omega),
        show r ≠ rJCtr by exact mkFin_ne' (by omega), hclean0 r hr])
      (fun r hr => by simp [hs3_eq, sbUpd,
        show r ≠ rTmp by exact mkFin_ne' (by omega),
        show r ≠ rJCtr by exact mkFin_ne' (by omega)])
  have e_cl_tmp := sb_clear rTmp sf
  let sf1 := sbUpd sf rTmp []
  have e_cl_ju := sb_clear rJUn sf1
  let sf2 := sbUpd sf1 rJUn []
  have e_rev_q := sb_revInto (src := rQuery) (dst := rTmp) (mkFin_ne' (by decide)) sf2
  let sf3 := sbUpd (sbUpd sf2 rQuery []) rTmp ((sf2 rQuery).reverse ++ sf2 rTmp)
  have e_mv_q := sb_moveWord (src := rTmp) (dst := rQuery) (scr := rScr1)
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    sf3 (by simp [sf3, sf2, sf1, rQuery, rJUn, rTmp]) (by simp [sf3, sf2, sf1, rScr1, rQuery, rJUn, rTmp, hs1f])
  let sf4 := sbUpd (sbUpd sf3 rTmp []) rQuery (sf3 rTmp)
  have hbq_eq : (List.range L).filterMap (fun off => evalBit (0 + off)) =
      bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq L pkt ansFwd := by
    simp [bmBuildQuery, evalBit]
  have hsf4_eq : sf4 = sbUpd st rQuery (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq L pkt ansFwd) := by
    funext r
    by_cases h_q : r = rQuery
    · subst h_q
      have hsf3_tmp : sf3 rTmp = (sf2 rQuery).reverse ++ sf2 rTmp := by
        simp [sf3, rTmp, rQuery]
      have hsf2_q : sf2 rQuery = sf rQuery := by simp [sf2, sf1, rQuery, rJUn, rTmp]
      have hsf2_tmp : sf2 rTmp = [] := by simp [sf2, sf1, rTmp, rJUn]
      simp only [sf4, sbUpd_self]
      rw [hsf3_tmp, hsf2_q, hsf2_tmp, hqf, List.append_nil, List.nil_append,
        List.reverse_reverse, hbq_eq]
    by_cases h_15 : r = rArg; · subst h_15; simp [sf4, sf3, sf2, sf1, rArg, rQuery, rTmp, rJUn, hargf, h15']
    by_cases h_17 : r = rJCtr; · subst h_17; simp [sf4, sf3, sf2, sf1, rJCtr, rQuery, rTmp, rJUn, hjcf, h17']
    by_cases h_18 : r = rJUn; · subst h_18; simp [sf4, sf3, sf2, sf1, rJUn, rQuery, rTmp, h18']
    by_cases h_19 : r = rTmp; · subst h_19; simp [sf4, sf3, sf2, sf1, rTmp, rQuery, h19']
    by_cases h_20 : r = rScr1; · subst h_20; simp [sf4, sf3, sf2, sf1, rScr1, rQuery, rTmp, rJUn, hs1f, h20']
    by_cases h_21 : r = rScr2; · subst h_21; simp [sf4, sf3, sf2, sf1, rScr2, rQuery, rTmp, rJUn, hs2f, h21']
    by_cases h_12 : r = rPkt; · subst h_12; simp [sf4, sf3, sf2, sf1, rPkt, rQuery, rTmp, rJUn, hpktf, pkt]
    by_cases h_13 : r = rAns; · subst h_13; simp [sf4, sf3, sf2, sf1, rAns, rQuery, rTmp, rJUn, hansf, hans']
    by_cases h_0 : r.val < 12
    · have hne_q : r ≠ rQuery := mkFin_ne' (by omega)
      have hne_tmp : r ≠ rTmp := mkFin_ne' (by omega)
      have hne_ju : r ≠ rJUn := mkFin_ne' (by omega)
      simp [sf4, sf3, sf2, sf1, sbUpd, hne_q, hne_tmp, hne_ju, hc0f r h_0, hclean0 r h_0]
    · have htail : r.val = 16 ∨ 22 ≤ r.val := by
        have h12' : r.val ≠ 12 := fun h => h_12 (Fin.ext h)
        have h13' : r.val ≠ 13 := fun h => h_13 (Fin.ext h)
        have h14' : r.val ≠ 14 := fun h => h_q (Fin.ext h)
        have h15' : r.val ≠ 15 := fun h => h_15 (Fin.ext h)
        have h17' : r.val ≠ 17 := fun h => h_17 (Fin.ext h)
        have h18' : r.val ≠ 18 := fun h => h_18 (Fin.ext h)
        have h19' : r.val ≠ 19 := fun h => h_19 (Fin.ext h)
        have h20' : r.val ≠ 20 := fun h => h_20 (Fin.ext h)
        have h21' : r.val ≠ 21 := fun h => h_21 (Fin.ext h)
        omega
      have hne_q : r ≠ rQuery := mkFin_ne' (by omega)
      have hne_tmp : r ≠ rTmp := mkFin_ne' (by omega)
      have hne_ju : r ≠ rJUn := mkFin_ne' (by omega)
      simp [sf4, sf3, sf2, sf1, sbUpd, hne_q, hne_tmp, hne_ju, htailf r htail]
  have htot := sb_seq1 ep1 (sb_seq1 ec (sb_seq1 er (sb_seq1 eloop
    (sb_seq1 e_cl_tmp (sb_seq1 e_cl_ju (sb_seq1 e_rev_q e_mv_q))))))
  change SB _ st 0 sf4 _ at htot
  rw [hsf4_eq] at htot
  -- Finally bound total steps by `C_tot * S ^ D_tot`:
  refine sb_weaken htot ?_
  have h1_D : 1 ≤ S ^ D_tot := Nat.one_le_pow _ _ hS
  have h_ep1 : C1 * (pkt.length + 1) ^ D1 ≤ C1 * S ^ D_tot := by
    have hp1 : (pkt.length + 1) ^ D1 ≤ S ^ D1 := Nat.pow_le_pow_left (by dsimp [S]; omega) D1
    have hp2 : S ^ D1 ≤ S ^ D_tot := Nat.pow_le_pow_right hS (by dsimp [D_tot]; omega)
    exact Nat.mul_le_mul_left C1 (le_trans hp1 hp2)
  have h_loop_bd : (L + 1) * (C_step * S ^ D_step) ≤ (M.cL + 2) * C_step * S ^ D_tot := by
    have hmul : (L + 1) * (C_step * S ^ D_step) ≤ ((M.cL + 1) * S ^ Kmax) * (C_step * S ^ D_step) :=
      Nat.mul_le_mul_right _ hL_S
    have hrw : ((M.cL + 1) * S ^ Kmax) * (C_step * S ^ D_step) =
        (M.cL + 1) * C_step * S ^ (D_step + Kmax) := by
      calc ((M.cL + 1) * S ^ Kmax) * (C_step * S ^ D_step)
        _ = (M.cL + 1) * C_step * (S ^ D_step * S ^ Kmax) := by ring
        _ = (M.cL + 1) * C_step * S ^ (D_step + Kmax) := by rw [← Nat.pow_add]
    have hpow : S ^ (D_step + Kmax) ≤ S ^ D_tot :=
      Nat.pow_le_pow_right hS (by dsimp [D_tot]; omega)
    calc (L + 1) * (C_step * S ^ D_step) ≤ (M.cL + 1) * C_step * S ^ (D_step + Kmax) := by
          rw [← hrw]; exact hmul
      _ ≤ (M.cL + 1) * C_step * S ^ D_tot := Nat.mul_le_mul_left _ hpow
      _ ≤ (M.cL + 2) * C_step * S ^ D_tot := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
  have hq_len : (sf rQuery).length ≤ L := by
    rw [hqf, List.length_reverse, List.nil_append]
    exact le_trans (List.length_filterMap_le _ _) (by simp)
  have l_s1 : (s1 rAns).length = ansFwd.length := by
    simp [s1, rAns, rJCtr, hans']
  have l_s2 : (s2 rScr1).length = ansFwd.length := by
    simp [s2, s1, rScr1, rAns, rJCtr, h20', hans']
  have l_sf1 : (sf1 rJUn).length = L := by simp [sf1, rJUn, rTmp, hjuf]
  have l_sf2 : (sf2 rQuery).length ≤ L := by
    simpa [sf2, sf1, rQuery, rJUn, rTmp] using hq_len
  have l_sf3 : (sf3 rTmp).length ≤ L := by
    have : (sf3 rTmp).length = (sf2 rQuery).length := by
      simp [sf3, sf2, sf1, sbUpd, rTmp, rJUn]
    omega
  have hS_pow : S ≤ S ^ D_tot := by
    have := Nat.pow_le_pow_right hS (show 1 ≤ D_tot by dsimp [D_tot]; omega)
    simpa using this
  have hL_D : L ≤ M.cL * S ^ D_tot := by
    have : S ^ Kmax ≤ S ^ D_tot := Nat.pow_le_pow_right hS (by dsimp [D_tot, D_step]; omega)
    exact le_trans hL_le (Nat.mul_le_mul_left M.cL this)
  have h_ans_D : ansFwd.length ≤ S ^ D_tot := le_trans (by dsimp [S]; omega) hS_pow
  rw [l_s1, l_s2, htmpf, l_sf1]
  have hCtot : C_tot * S ^ D_tot =
      C1 * S ^ D_tot + (M.cL + 2) * C_step * S ^ D_tot +
        (40 * (M.cL + 2) + 40) * S ^ D_tot := by
    dsimp [C_tot]; ring
  rw [hCtot]
  have hrest_bd : (7 * ansFwd.length + 5) + (3 * ansFwd.length + 2) +
      ((2 * ansFwd.length + 2) + (2 * L + 2) + (3 * (sf2 rQuery).length + 2) +
        (6 * (sf3 rTmp).length + 4)) + 2 ≤ (40 * (M.cL + 2) + 40) * S ^ D_tot := by
    have h40 : (40 * (M.cL + 2) + 40) * S ^ D_tot = 40 * (M.cL * S ^ D_tot) + 120 * S ^ D_tot := by
      ring
    rw [h40]
    omega
  change C1 * (pkt.length + 1) ^ D1 + _ ≤ _
  omega

/-- Evaluates a `ClockedOracleMachine` `M` on `rPkt = 12` using `oracleB` on query register
`rQuery = 14` (exiting `0` for `true` and `1` for `false`), returning exit `0` iff
`M.eval O (st rPkt) = some true` while cleaning `0..11, 13..23` back to `[]`. -/
def sbEvalOracle (M : ClockedOracleMachine) (k : Nat) (oracleB : StackBlock (k + 25) 2) :
    StackBlock (k + 25) 2 :=
  let rPkt : Fin (k + 25) := ⟨12, by omega⟩
  let rAns : Fin (k + 25) := ⟨13, by omega⟩
  let rQuery : Fin (k + 25) := ⟨14, by omega⟩
  let rArg : Fin (k + 25) := ⟨15, by omega⟩
  let rTmp : Fin (k + 25) := ⟨19, by omega⟩
  let rScr1 : Fin (k + 25) := ⟨20, by omega⟩
  let rScr2 : Fin (k + 25) := ⟨21, by omega⟩
  let rRoundCtr : Fin (k + 25) := ⟨23, by omega⟩
  let buildQ : StackBlock (k + 25) 1 := sbBuildQuery M (k + 2)
  let decBM : StackBlock (k + 25) 3 := sbRunClockedBM M.p_dec M.cd M.kd (k + 13) rArg
  let stepBody : StackBlock (k + 25) 2 :=
    sbSeq1 buildQ
      (sbSeq1 (sbSeq2 oracleB (.push rAns true) (.push rAns false))
        (sbSeq1 (sbClear (k + 25) rQuery) (sbRet 1)))
  let loopBlk : StackBlock (k + 25) 1 :=
    .loop (sbIfPop rRoundCtr (sbRet 0) stepBody stepBody)
  sbSeq1 (sbPolyP (k + 25) M.cQ M.kQ 1 rPkt rRoundCtr rArg rTmp rScr1 rScr2)
    (sbSeq1 loopBlk
      (sbSeq1 (sbRevInto (k + 25) rAns rTmp)
        (sbSeq1 (sbPackPair (k + 25) rPkt rTmp rArg rScr1)
          (sbSeq1 (sbClear (k + 25) rTmp)
            (sbSeq3 decBM
              (sbSeq1 (sbClear (k + 25) rArg) (sbRet 0))
              (sbSeq1 (sbClear (k + 25) rArg) (sbRet 1))
              (sbSeq1 (sbClear (k + 25) rArg) (sbRet 1)))))))

/-- `SB` specification for `sbEvalOracle`: if `oracleB` decides `O` on `rQuery = 14` while
preserving `st` and running in polynomial time, `sbEvalOracle` evaluates `M.eval O (st rPkt)`
with the exact same preservation guarantees. -/
theorem sb_evalOracle (M : ClockedOracleMachine) (k : Nat) (oracleB : StackBlock (k + 25) 2)
    (O : Word → Bool) (Co Do : Nat) :
    ∃ C D : Nat, ∀ (st : SBState (k + 25)) (auxLen : Nat),
      (∀ r : Fin (k + 25), r.val < 12 → st r = []) →
      (∀ r : Fin (k + 25), 13 ≤ r.val → r.val < 24 → st r = []) →
      (∀ (sa : SBState (k + 25)),
        (∀ r : Fin (k + 25), r.val < 12 → sa r = []) →
        (∀ r : Fin (k + 25), 15 ≤ r.val → r.val < 23 → sa r = []) →
        (∀ r : Fin (k + 25), 24 ≤ r.val → sa r = st r) →
        SB oracleB sa (if O (sa ⟨14, by omega⟩) then 0 else 1) sa
          (Co * ((sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + auxLen + 2) ^ Do)) →
      SB (sbEvalOracle M k oracleB) st
        (if decide (M.eval O (st ⟨12, by omega⟩) = some true) then 0 else 1)
        st (C * ((st ⟨12, by omega⟩).length + auxLen + 2) ^ D) := by
  let rPkt : Fin (k + 25) := ⟨12, by omega⟩
  let rAns : Fin (k + 25) := ⟨13, by omega⟩
  let rQuery : Fin (k + 25) := ⟨14, by omega⟩
  let rArg : Fin (k + 25) := ⟨15, by omega⟩
  let rTmp : Fin (k + 25) := ⟨19, by omega⟩
  let rScr1 : Fin (k + 25) := ⟨20, by omega⟩
  let rScr2 : Fin (k + 25) := ⟨21, by omega⟩
  let rRoundCtr : Fin (k + 25) := ⟨23, by omega⟩
  let buildQ : StackBlock (k + 25) 1 := sbBuildQuery M (k + 2)
  let decBM : StackBlock (k + 25) 3 := sbRunClockedBM M.p_dec M.cd M.kd (k + 13) rArg
  let stepBody : StackBlock (k + 25) 2 :=
    sbSeq1 buildQ
      (sbSeq1 (sbSeq2 oracleB (.push rAns true) (.push rAns false))
        (sbSeq1 (sbClear (k + 25) rQuery) (sbRet 1)))
  let loopBlk : StackBlock (k + 25) 1 :=
    .loop (sbIfPop rRoundCtr (sbRet 0) stepBody stepBody)
  obtain ⟨C1, D1, hP1⟩ := sb_polyP_poly (k := k + 25) M.cQ M.kQ 1 (by omega)
    (rX := rPkt) (rOut := rRoundCtr) (rBase := rArg) (rPow := rTmp) (rScr1 := rScr1) (rScr2 := rScr2)
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
  obtain ⟨Cq, Dq, hBQ⟩ := sb_buildQuery M (k + 2)
  obtain ⟨Cd, Dd, hDec⟩ := sb_runClockedBM_poly M.p_dec M.cd M.kd (k + 13) rArg (by simp [rArg])
  let KQ := max M.kQ 1
  let KL := max M.kL 1
  let C_qarg := M.cQ + 2
  let C_qlen := M.cL + 2
  let D_step := max (KQ * Dq + KQ) (KL * Do + KL)
  let C_step := Cq * C_qarg ^ Dq + Co * C_qlen ^ Do + 2 * M.cL + 8
  let C_dec_arg := 2 + M.cQ + 2
  let D_tot := max D1 (max (D_step + KQ) (KQ * Dd + KQ)) + 1
  let C_tot := C1 + (M.cQ + 2) * C_step + Cd * C_dec_arg ^ Dd + 25 * M.cQ + 60
  refine ⟨C_tot, D_tot, fun st auxLen hclean0 hcleanM horacle => ?_⟩
  set pkt := st rPkt
  set Q := M.cQ * (pkt.length + 1) ^ M.kQ
  set L := M.cL * (pkt.length + 1) ^ M.kL
  set m := pkt.length + auxLen + 2
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hS_Q : Q ≤ M.cQ * m ^ KQ := by
    have h1 : (pkt.length + 1) ^ M.kQ ≤ m ^ M.kQ := Nat.pow_le_pow_left (by dsimp [m]; omega) _
    have h2 : m ^ M.kQ ≤ m ^ KQ := Nat.pow_le_pow_right hm (le_max_left _ _)
    exact Nat.mul_le_mul_left M.cQ (le_trans h1 h2)
  have hS_L : L ≤ M.cL * m ^ KL := by
    have h1 : (pkt.length + 1) ^ M.kL ≤ m ^ M.kL := Nat.pow_le_pow_left (by dsimp [m]; omega) _
    have h2 : m ^ M.kL ≤ m ^ KL := Nat.pow_le_pow_right hm (le_max_left _ _)
    exact Nat.mul_le_mul_left M.cL (le_trans h1 h2)
  have hrAns : st rAns = [] := hcleanM rAns (by simp [rAns]) (by simp [rAns])
  have hrQuery : st rQuery = [] := hcleanM rQuery (by simp [rQuery]) (by simp [rQuery])
  have hrArg : st rArg = [] := hcleanM rArg (by simp [rArg]) (by simp [rArg])
  have hrTmp : st rTmp = [] := hcleanM rTmp (by simp [rTmp]) (by simp [rTmp])
  have hrScr1 : st rScr1 = [] := hcleanM rScr1 (by simp [rScr1]) (by simp [rScr1])
  have hrScr2 : st rScr2 = [] := hcleanM rScr2 (by simp [rScr2]) (by simp [rScr2])
  have hrRound : st rRoundCtr = [] := hcleanM rRoundCtr (by simp [rRoundCtr]) (by simp [rRoundCtr])
  have ep1 := hP1 st hrRound hrArg hrTmp hrScr1 hrScr2
  let s1 := sbUpd st rRoundCtr (List.replicate Q true)
  have hloop : ∀ (rem r : Nat) (sa : SBState (k + 25)),
      rem + r = Q →
      sa = sbUpd (sbUpd st rRoundCtr (List.replicate rem true)) rAns
        (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt r).reverse →
      SB loopBlk sa 0
        (sbUpd st rAns (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt Q).reverse)
        ((rem + 1) * (C_step * m ^ D_step) + 2) := by
    intro rem
    induction rem with
    | zero =>
        intro r sa hrem hsa
        have hr : r = Q := by omega
        have hjc : sa rRoundCtr = [] := by simp [hsa, rRoundCtr, rAns]
        have hs_eq : sa = sbUpd st rAns
            (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt Q).reverse := by
          funext i
          by_cases hi1 : i = rAns; · subst hi1; simp [hsa, hr, rAns, rRoundCtr]
          by_cases hi2 : i = rRoundCtr
          · subst hi2; simp [hsa, hrRound, rRoundCtr, rAns]
          simp [hsa, sbUpd, hi1, hi2]
        rw [← hs_eq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty (Bf := stepBody) (Bt := stepBody)
          hjc (sb_ret (0 : Fin 2) sa))) (by omega)
    | succ rem ih =>
        intro r sa hrem hsa
        set ansF := bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt r
        let sb0 := sbUpd sa rRoundCtr (List.replicate rem true)
        have hsb0_0 : ∀ i : Fin (k + 25), i.val < 12 → sb0 i = [] := by
          intro i hi; simp [sb0, hsa, show i ≠ rRoundCtr by exact mkFin_ne' (by omega),
            show i ≠ rAns by exact mkFin_ne' (by omega), hclean0 i hi]
        have hsb0_clean : ∀ i : Fin (k + 25), 14 ≤ i.val → i.val < 22 → sb0 i = [] := by
          intro i hi1 hi2
          simp [sb0, hsa, show i ≠ rRoundCtr by exact mkFin_ne' (by omega),
            show i ≠ rAns by exact mkFin_ne' (by omega), hcleanM i (by omega) (by omega)]
        have ebq := hBQ sb0 ansF
          (by simp [sb0, hsa, rAns, rRoundCtr])
          hsb0_0 (hsb0_clean ⟨14, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨15, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨17, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨18, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨19, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨20, by omega⟩ (by simp) (by simp))
          (hsb0_clean ⟨21, by omega⟩ (by simp) (by simp))
        have ebq' : SB buildQ sb0 0 (sbUpd sb0 rQuery
            (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq L pkt ansF))
            (Cq * (pkt.length + ansF.length + 2) ^ Dq) := by
          have hpkt0 : sb0 ⟨12, by omega⟩ = pkt := by
            simp [sb0, hsa, rPkt, rAns, rRoundCtr, pkt]
          simpa [buildQ, L, hpkt0] using ebq
        let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq L pkt ansF
        let sb1 := sbUpd sb0 rQuery q
        have hsb1_0 : ∀ i : Fin (k + 25), i.val < 12 → sb1 i = [] := by
          intro i hi; simp [sb1, show i ≠ rQuery by exact mkFin_ne' (by omega), hsb0_0 i hi]
        have hsb1_m : ∀ i : Fin (k + 25), 15 ≤ i.val → i.val < 23 → sb1 i = [] := by
          intro i hi1 hi2
          simp [sb1, sb0, hsa, show i ≠ rQuery by exact mkFin_ne' (by omega),
            show i ≠ rRoundCtr by exact mkFin_ne' (by omega),
            show i ≠ rAns by exact mkFin_ne' (by omega), hcleanM i (by omega) (by omega)]
        have hsb1_t : ∀ i : Fin (k + 25), 24 ≤ i.val → sb1 i = st i := by
          intro i hi1
          simp [sb1, sb0, hsa, show i ≠ rQuery by exact mkFin_ne' (by omega),
            show i ≠ rRoundCtr by exact mkFin_ne' (by omega),
            show i ≠ rAns by exact mkFin_ne' (by omega)]
        have eor := horacle sb1 hsb1_0 hsb1_m hsb1_t
        have hsb1_q : sb1 ⟨14, by omega⟩ = q := by simp [sb1, rQuery]
        have hsb1_p : sb1 ⟨12, by omega⟩ = pkt := by
          simp [sb1, sb0, hsa, rPkt, rQuery, rAns, rRoundCtr, pkt]
        rw [hsb1_q, hsb1_p] at eor
        let sb2 := sbUpd sb1 rAns (O q :: sb1 rAns)
        have epush : SB (sbSeq2 oracleB (.push rAns true) (.push rAns false)) sb1 0 sb2
            (Co * (q.length + pkt.length + auxLen + 2) ^ Do + 1) := by
          cases hOq : O q with
          | true =>
              rw [hOq] at eor
              simpa [sb2, hOq] using sb_seq2_0 eor (sb_push rAns true sb1)
          | false =>
              rw [hOq] at eor
              simpa [sb2, hOq] using sb_seq2_1 eor (sb_push rAns false sb1)
        have eclr := sb_clear rQuery sb2
        let sb3 := sbUpd sb2 rQuery []
        have hsb2_q : (sb2 rQuery).length = q.length := by simp [sb2, sb1, rQuery, rAns]
        have hstep_body := sb_seq1 ebq' (sb_seq1 epush (sb_seq1 eclr (sb_ret (1 : Fin 2) sb3)))
        have hstep_if : SB (sbIfPop rRoundCtr (sbRet 0) stepBody stepBody) sa 1 sb3 _ :=
          sb_ifPop_true (by simp [hsa, rRoundCtr, rAns, List.replicate_succ]) hstep_body
        have hsb3_eq : sb3 = sbUpd (sbUpd st rRoundCtr (List.replicate rem true)) rAns
            (bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt (r + 1)).reverse := by
          funext i
          by_cases h_q : i = rQuery
          · subst h_q; simp [sb3, sb2, sb1, sb0, hsa, hrQuery,
              rQuery, rAns, rRoundCtr]
          by_cases h_a : i = rAns
          · subst h_a; simp [sb3, sb2, sb1, sb0, hsa, rQuery, rAns, rRoundCtr,
              bmOracleAnswers, q, ansF]
          by_cases h_c : i = rRoundCtr
          · subst h_c; simp [sb3, sb2, sb1, sb0, hsa, rQuery, rAns, rRoundCtr]
          simp [sb3, sb2, sb1, sb0, hsa, h_q, h_a, h_c]
        have hsf := ih (r + 1) sb3 (by omega) hsb3_eq
        have h_ans_len : ansF.length = r := bmOracleAnswers_length _ _ _ _ _ _ _ _
        have h_q_len : q.length ≤ L := bmBuildQuery_length_le _ _ _ _ _ _ _
        have hr_le : r ≤ M.cQ * m ^ KQ := le_trans (by omega : r ≤ Q) hS_Q
        have h1_KQ : 1 ≤ m ^ KQ := Nat.one_le_pow _ _ hm
        have h1_KL : 1 ≤ m ^ KL := Nat.one_le_pow _ _ hm
        have hm_KQ : m ≤ m ^ KQ := by
          simpa using Nat.pow_le_pow_right hm (show 1 ≤ KQ by dsimp [KQ]; omega)
        have harg_q : pkt.length + ansF.length + 2 ≤ C_qarg * m ^ KQ := by
          have : C_qarg * m ^ KQ = M.cQ * m ^ KQ + 2 * m ^ KQ := by dsimp [C_qarg]; ring
          rw [this, h_ans_len]
          have : pkt.length + 2 ≤ m := by dsimp [m]; omega
          omega
        have harg_o : q.length + pkt.length + auxLen + 2 ≤ C_qlen * m ^ KL := by
          have : C_qlen * m ^ KL = M.cL * m ^ KL + 2 * m ^ KL := by dsimp [C_qlen]; ring
          rw [this]
          have hm_KL : m ≤ m ^ KL := by
            simpa using Nat.pow_le_pow_right hm (show 1 ≤ KL by dsimp [KL]; omega)
          omega
        have hbd_q : Cq * (pkt.length + ansF.length + 2) ^ Dq ≤
            Cq * C_qarg ^ Dq * m ^ D_step := by
          have hp1 : (pkt.length + ansF.length + 2) ^ Dq ≤ (C_qarg * m ^ KQ) ^ Dq :=
            Nat.pow_le_pow_left harg_q Dq
          rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
          have hp2 : m ^ (KQ * Dq) ≤ m ^ D_step :=
            Nat.pow_le_pow_right hm (le_trans (Nat.le_add_right _ _) (le_max_left _ _))
          have hp3 := Nat.mul_le_mul_left Cq (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
          simpa [Nat.mul_assoc] using hp3
        have hbd_o : Co * (q.length + pkt.length + auxLen + 2) ^ Do ≤
            Co * C_qlen ^ Do * m ^ D_step := by
          have hp1 : (q.length + pkt.length + auxLen + 2) ^ Do ≤ (C_qlen * m ^ KL) ^ Do :=
            Nat.pow_le_pow_left harg_o Do
          rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
          have hp2 : m ^ (KL * Do) ≤ m ^ D_step :=
            Nat.pow_le_pow_right hm (le_trans (Nat.le_add_right _ _) (le_max_right _ _))
          have hp3 := Nat.mul_le_mul_left Co (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
          simpa [Nat.mul_assoc] using hp3
        have h_1D : 1 ≤ m ^ D_step := Nat.one_le_pow _ _ hm
        have h_L_D : L ≤ M.cL * m ^ D_step := by
          have : m ^ KL ≤ m ^ D_step :=
            Nat.pow_le_pow_right hm (le_trans (Nat.le_add_left KL _) (le_max_right _ _))
          exact le_trans hS_L (Nat.mul_le_mul_left M.cL this)
        have hstep_bd : 1 + (Cq * (pkt.length + ansF.length + 2) ^ Dq +
            (Co * (q.length + pkt.length + auxLen + 2) ^ Do + 1 + ((2 * (sb2 rQuery).length + 2) + 1))) ≤
            C_step * m ^ D_step := by
          rw [hsb2_q]
          have hC : C_step * m ^ D_step =
              Cq * C_qarg ^ Dq * m ^ D_step + Co * C_qlen ^ Do * m ^ D_step +
                2 * (M.cL * m ^ D_step) + 8 * m ^ D_step := by
            dsimp [C_step]; ring
          rw [hC]
          omega
        refine sb_weaken (sb_loop_step hstep_if hsf) ?_
        have hmul : (rem + 1 + 1) * (C_step * m ^ D_step) + 2 =
            C_step * m ^ D_step + ((rem + 1) * (C_step * m ^ D_step) + 2) := by ring
        omega
  have eloop := hloop Q 0 s1 (by omega) (by
    funext i
    by_cases hi1 : i = rAns; · subst hi1; simp [s1, sbUpd, hrAns,
      rAns, rRoundCtr, bmOracleAnswers]
    by_cases hi2 : i = rRoundCtr; · subst hi2; simp [s1, sbUpd, rAns, rRoundCtr]
    simp [s1, sbUpd, hi1, hi2])
  set ans := bmOracleAnswers M.p_qcont M.p_qbit M.cq M.kq L O pkt Q
  let s2 := sbUpd st rAns ans.reverse
  have erev := sb_revInto (src := rAns) (dst := rTmp) (mkFin_ne' (by decide : 13 ≠ 19)) s2
  let s3 := sbUpd (sbUpd s2 rAns []) rTmp ((s2 rAns).reverse ++ s2 rTmp)
  have epack := sb_packPair (u := rPkt) (r_v := rTmp) (out := rArg) (scr := rScr1)
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    s3 (by simp [s3, s2, sbUpd, hrScr1, rScr1, rTmp, rAns])
  let s4 := sbUpd s3 rArg (pairProof (s3 rPkt) (s3 rTmp) ++ s3 rArg)
  have eclTmp := sb_clear rTmp s4
  let s5 := sbUpd s4 rTmp []
  have hs5_eq : s5 = sbUpd st rArg (pairPacket pkt ans) := by
    funext i
    by_cases hi1 : i = rArg
    · subst hi1; simp [s5, s4, s3, s2, sbUpd, hrArg,
        hrTmp, rArg, rTmp, rAns, rPkt, pairPacket, pkt]
    by_cases hi2 : i = rTmp
    · subst hi2; simp [s5, s4, s3, s2, sbUpd, hrTmp, rTmp, rAns, rArg]
    by_cases hi3 : i = rAns
    · subst hi3; simp [s5, s4, s3, s2, sbUpd, hrAns, rAns, rTmp, rArg]
    simp [s5, s4, s3, s2, sbUpd, hi1, hi2, hi3]
  have hs5_clean : ∀ i : Fin (k + 13 + 12), i.val < 12 → s5 i = [] := by
    intro i hi
    have hi' : (⟨i.val, by omega⟩ : Fin (k + 25)) ≠ rTmp := mkFin_ne' (by omega)
    have hi'' : (⟨i.val, by omega⟩ : Fin (k + 25)) ≠ rArg := mkFin_ne' (by omega)
    have hi''' : (⟨i.val, by omega⟩ : Fin (k + 25)) ≠ rAns := mkFin_ne' (by omega)
    simp [s5, s4, s3, s2, sbUpd, hi', hi'', hi''', hclean0 ⟨i.val, by omega⟩ hi]
  have edec := hDec s5 hs5_clean
  have hs5_arg : s5 rArg = pairPacket pkt ans := by simp [hs5_eq, rArg]
  rw [hs5_arg] at edec
  have eclArg := sb_clear rArg s5
  have hs_arg_clr : sbUpd s5 rArg [] = st := by
    funext i
    by_cases hi : i = rArg
    · subst hi; simp [sbUpd, hrArg]
    · simp [hs5_eq, sbUpd, hi]
  rw [hs_arg_clr] at eclArg
  have hs_eval : M.eval O (st ⟨12, by omega⟩) =
      BinaryMachine.evaluate M.p_dec (pairPacket pkt ans) (bmClock M.cd M.kd (pairPacket pkt ans)) := by
    rfl
  -- Combine all phases and bound total step count by `C_tot * m ^ D_tot`:
  have hans_len_Q : ans.length = Q := bmOracleAnswers_length _ _ _ _ _ _ _ _
  have h1_Dtot : 1 ≤ m ^ D_tot := Nat.one_le_pow _ _ hm
  have h_ep1 : C1 * (pkt.length + 1) ^ D1 ≤ C1 * m ^ D_tot := by
    have hp1 : (pkt.length + 1) ^ D1 ≤ m ^ D1 := Nat.pow_le_pow_left (by dsimp [m]; omega) _
    have hp2 : m ^ D1 ≤ m ^ D_tot := Nat.pow_le_pow_right hm (by dsimp [D_tot]; omega)
    exact Nat.mul_le_mul_left C1 (le_trans hp1 hp2)
  have h_loop_bd : (Q + 1) * (C_step * m ^ D_step) ≤ (M.cQ + 2) * C_step * m ^ D_tot := by
    have h1_KQ : 1 ≤ m ^ KQ := Nat.one_le_pow _ _ hm
    have hQS : Q + 1 ≤ (M.cQ + 1) * m ^ KQ := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hmul := Nat.mul_le_mul_right (C_step * m ^ D_step) hQS
    have hrw : (M.cQ + 1) * m ^ KQ * (C_step * m ^ D_step) =
        (M.cQ + 1) * C_step * m ^ (D_step + KQ) := by
      calc (M.cQ + 1) * m ^ KQ * (C_step * m ^ D_step)
        _ = (M.cQ + 1) * C_step * (m ^ D_step * m ^ KQ) := by ring
        _ = (M.cQ + 1) * C_step * m ^ (D_step + KQ) := by rw [← Nat.pow_add]
    have hpow : m ^ (D_step + KQ) ≤ m ^ D_tot := Nat.pow_le_pow_right hm (by dsimp [D_tot]; omega)
    calc (Q + 1) * (C_step * m ^ D_step)
      _ ≤ (M.cQ + 1) * C_step * m ^ (D_step + KQ) := by rw [← hrw]; exact hmul
      _ ≤ (M.cQ + 1) * C_step * m ^ D_tot := Nat.mul_le_mul_left _ hpow
      _ ≤ (M.cQ + 2) * C_step * m ^ D_tot := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
  have h_dec_bd : Cd * ((pairPacket pkt ans).length + 2) ^ Dd ≤ Cd * C_dec_arg ^ Dd * m ^ D_tot := by
    have h1_KQ : 1 ≤ m ^ KQ := Nat.one_le_pow _ _ hm
    have hm_KQ : m ≤ m ^ KQ := by
      simpa using Nat.pow_le_pow_right hm (show 1 ≤ KQ by dsimp [KQ]; omega)
    have hpp : (pairPacket pkt ans).length + 2 ≤ C_dec_arg * m ^ KQ := by
      rw [pairPacket_length, hans_len_Q]
      have : C_dec_arg * m ^ KQ = 2 * m ^ KQ + M.cQ * m ^ KQ + 2 * m ^ KQ := by
        dsimp [C_dec_arg]; ring
      rw [this]
      have : pkt.length ≤ m ^ KQ := le_trans (by dsimp [m]; omega) hm_KQ
      omega
    have hp1 : ((pairPacket pkt ans).length + 2) ^ Dd ≤ (C_dec_arg * m ^ KQ) ^ Dd :=
      Nat.pow_le_pow_left hpp Dd
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
    have hp2 : m ^ (KQ * Dd) ≤ m ^ D_tot := Nat.pow_le_pow_right hm (by dsimp [D_tot]; omega)
    have hp3 := Nat.mul_le_mul_left Cd (le_trans hp1 (Nat.mul_le_mul_left _ hp2))
    simpa [Nat.mul_assoc] using hp3
  have hm_Dtot : m ≤ m ^ D_tot := by
    simpa using Nat.pow_le_pow_right hm (show 1 ≤ D_tot by dsimp [D_tot]; omega)
  have hQ_Dtot : Q ≤ M.cQ * m ^ D_tot := by
    have : m ^ KQ ≤ m ^ D_tot := Nat.pow_le_pow_right hm (by dsimp [D_tot]; omega)
    exact le_trans hS_Q (Nat.mul_le_mul_left M.cQ this)
  have hpkt_Dtot : pkt.length ≤ m ^ D_tot := le_trans (by dsimp [m]; omega) hm_Dtot
  have l_s2 : (s2 rAns).length = Q := by simp [s2, rAns, hans_len_Q]
  have l_s3_p : (s3 rPkt).length = pkt.length := by simp [s3, s2, sbUpd, rPkt, rTmp, rAns, pkt]
  have l_s3_t : (s3 rTmp).length = Q := by
    simp [s3, s2, hrTmp, rTmp, rAns, hans_len_Q]
  have l_s4_t : (s4 rTmp).length = Q := by simp [s4, rTmp, rArg, l_s3_t]
  have l_s5_a : (s5 rArg).length = 2 * pkt.length + Q + 1 := by
    rw [hs5_arg, pairPacket_length, hans_len_Q]
  have hCtot : C_tot * m ^ D_tot =
      C1 * m ^ D_tot + (M.cQ + 2) * C_step * m ^ D_tot +
        Cd * C_dec_arg ^ Dd * m ^ D_tot + (25 * M.cQ + 60) * m ^ D_tot := by
    dsimp [C_tot]; ring
  have htail_bd : 2 + (3 * (s2 rAns).length + 2) + (14 * (s3 rPkt).length + 7 * (s3 rTmp).length + 20) +
      (2 * (s4 rTmp).length + 2) + ((2 * (s5 rArg).length + 2) + 1) ≤
      (25 * M.cQ + 60) * m ^ D_tot := by
    rw [l_s2, l_s3_p, l_s3_t, l_s4_t, l_s5_a]
    have h25 : (25 * M.cQ + 60) * m ^ D_tot = 25 * (M.cQ * m ^ D_tot) + 60 * m ^ D_tot := by ring
    rw [h25]
    omega
  have htot_bd :
      C1 * ((st rPkt).length + 1) ^ D1 +
        (((Q + 1) * (C_step * m ^ D_step) + 2) +
          (3 * (s2 rAns).length + 2 +
            (14 * (s3 rPkt).length + 7 * (s3 rTmp).length + 20 +
              (2 * (s4 rTmp).length + 2 +
                (Cd * ((pairPacket pkt ans).length + 2) ^ Dd + (2 * (s5 rArg).length + 2 + 1)))))) ≤
      C_tot * m ^ D_tot := by
    change C1 * (pkt.length + 1) ^ D1 + _ ≤ _
    rw [hCtot]
    omega
  unfold sbEvalOracle
  rw [hs_eval]
  cases hev : BinaryMachine.evaluate M.p_dec (pairPacket pkt ans) (bmClock M.cd M.kd (pairPacket pkt ans)) with
  | none =>
      rw [hev] at edec
      have htot := sb_seq1 ep1 (sb_seq1 eloop (sb_seq1 erev (sb_seq1 epack (sb_seq1 eclTmp
        (sb_seq3_2 (B₀ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 0))
          (B₁ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 1)) edec
          (sb_seq1 eclArg (sb_ret (1 : Fin 2) st)))))))
      simpa [bmClock] using sb_weaken htot htot_bd
  | some b =>
      cases b
      · rw [hev] at edec
        have htot := sb_seq1 ep1 (sb_seq1 eloop (sb_seq1 erev (sb_seq1 epack (sb_seq1 eclTmp
          (sb_seq3_1 (B₀ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 0))
            (B₂ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 1)) edec
            (sb_seq1 eclArg (sb_ret (1 : Fin 2) st)))))))
        simpa [bmClock] using sb_weaken htot htot_bd
      · rw [hev] at edec
        have htot := sb_seq1 ep1 (sb_seq1 eloop (sb_seq1 erev (sb_seq1 epack (sb_seq1 eclTmp
          (sb_seq3_0 (B₁ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 1))
            (B₂ := sbSeq1 (sbClear (k + 25) rArg) (sbRet 1)) edec
            (sb_seq1 eclArg (sb_ret (0 : Fin 2) st)))))))
        simpa [bmClock] using sb_weaken htot htot_bd


/-- `k`-th level of the language-oracle input-oblivious unambiguous hierarchy (`OUΣ_k^P`,
Hirsch `TR26-352` Definition 2.2): `OUΣ_0^P = P` and `OUΣ_{k+1}^P = OUP^{OUΣ_k^P}`. -/
def InBM_OUSigmaK : Nat → (Word → Bool) → Prop
  | 0, L => InBM_P_Clocked L
  | k + 1, L => ∃ A : Word → Bool, InBM_OUSigmaK k A ∧ InBM_OUP_Lang A L

/-- Language-oracle input-oblivious unambiguous hierarchy `OUH = ⋃_k OUΣ_k^P` (`TR26-352`
Definition 2.2). -/
def InBM_OUH (L : Word → Bool) : Prop :=
  ∃ k : Nat, InBM_OUSigmaK k L

/-- `k`-th level of the loose-access promise input-oblivious unambiguous hierarchy (`prOUH_k`,
Hirsch `TR26-352` Definition 2.2). -/
def InBM_prOUHK : Nat → (Word → Bool) → (Word → Bool) → Prop
  | 0, G_yes, G_no => InBM_prP G_yes G_no
  | k + 1, G_yes, G_no => ∃ O_yes O_no : Word → Bool,
      InBM_prOUHK k O_yes O_no ∧ InBM_prOUP_Oracle O_yes O_no G_yes G_no

/-- `k`-th language slice `OUH_{•,k}` of `prOUH_k`. -/
def InBM_OUHK (k : Nat) (L : Word → Bool) : Prop :=
  InBM_prOUHK k L (fun x => !L x)

/-- Full promise loose-access input-oblivious unambiguous hierarchy `prOUH = ⋃_k prOUH_k`. -/
def InBM_prOUH (G_yes G_no : Word → Bool) : Prop :=
  ∃ k : Nat, InBM_prOUHK k G_yes G_no

/-- Language class of the loose oblivious unambiguous hierarchy `OUH_• = ⋃_k OUH_{•,k}`
(`TR26-352` Definition 2.2). -/
def InBM_OUH_Bullet (L : Word → Bool) : Prop :=
  ∃ k : Nat, InBM_OUHK k L

/-- Uniform clocked `BinaryMachine` `OGTD[FP^X, B, C]` class (`TR26-352` Definition 2.4): a
transducer `G` with loose access to promise oracle `(O_yes, O_no) ∈ X` generates outputs of length
`G.outLen (1^n)` accepted by tester `T ∈ B` (`pairPacket (1^n) a`) and every accepted `a` of that
length decodes `L` on `{0,1}^n` via `D ∈ C`. -/
def InBM_OGTD_OracleClass
    (X : (Word → Bool) → (Word → Bool) → Prop)
    (B C : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  ∃ (O_yes O_no : Word → Bool) (G : ClockedOracleTransducer) (T D : Word → Bool),
    (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
    X O_yes O_no ∧ B T ∧ C D ∧
    ∀ n : Nat,
      let len := G.outLen (List.replicate n true)
      (∀ O : Word → Bool, PromiseValid O_yes O_no O →
        T (pairPacket (List.replicate n true) (G.evalWord O (List.replicate n true))) = true) ∧
      (∀ a : Word, a.length = len →
        T (pairPacket (List.replicate n true) a) = true →
        ∀ x : Word, x.length = n → D (pairPacket x a) = L x)

/-- Uniform clocked `BinaryMachine` `OGTD[FP^X, *, C]` without a tester (`TR26-352` Def. 2.4). -/
def InBM_OGTD_NoTester
    (X : (Word → Bool) → (Word → Bool) → Prop)
    (C : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  ∃ (O_yes O_no : Word → Bool) (G : ClockedOracleTransducer) (D : Word → Bool),
    (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
    X O_yes O_no ∧ C D ∧
    ∀ n : Nat, ∀ O : Word → Bool, PromiseValid O_yes O_no O →
      ∀ x : Word, x.length = n →
        D (pairPacket x (G.evalWord O (List.replicate n true))) = L x

/-- Uniform clocked `BinaryMachine` `OUGTD[FP^X, B, C]` requiring a unique accepted advice
string `a_n` of length `G.outLen (1^n)` at every input length `n` (`TR26-352` Definition 2.4). -/
def InBM_OUGTD_OracleClass
    (X : (Word → Bool) → (Word → Bool) → Prop)
    (B C : (Word → Bool) → Prop) (L : Word → Bool) : Prop :=
  ∃ (O_yes O_no : Word → Bool) (G : ClockedOracleTransducer) (T D : Word → Bool),
    (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
    X O_yes O_no ∧ B T ∧ C D ∧
    ∀ n : Nat,
      let len := G.outLen (List.replicate n true)
      (∃! a : Word, a.length = len ∧ T (pairPacket (List.replicate n true) a) = true) ∧
      (∀ O : Word → Bool, PromiseValid O_yes O_no O →
        T (pairPacket (List.replicate n true) (G.evalWord O (List.replicate n true))) = true) ∧
      (∀ a : Word, a.length = len →
        T (pairPacket (List.replicate n true) a) = true →
        ∀ x : Word, x.length = n → D (pairPacket x a) = L x)

/-- `OGTD[NP] := OGTD[FP^{NP}, *, P]` (`TR26-352` Definition 2.4). -/
def InBM_OGTD_NP (L : Word → Bool) : Prop :=
  InBM_OGTD_NoTester (LangClassAsPromise SATCertificate.InNP) InBM_P_Clocked L

/-- `OGTD[ONP] := OGTD[FP^{ONP}, *, P]`. -/
def InBM_OGTD_ONP (L : Word → Bool) : Prop :=
  InBM_OGTD_NoTester (LangClassAsPromise InBM_ONP) InBM_P_Clocked L

/-- `OUGTD[FP^{ONP}, coONP, P]`. -/
def InBM_OUGTD_ONP_coONP (L : Word → Bool) : Prop :=
  InBM_OUGTD_OracleClass (LangClassAsPromise InBM_ONP)
    (fun T => InBM_ONP (fun z => !T z)) InBM_P_Clocked L

/-- Uniform clocked `BinaryMachine` `OptP` advice predicate (`TR26-352` Corollary 3.2):
`h n` is the lexicographically largest word of length `c * (n + 1)^k` accepted by a
polynomial-time verifier `p` on `pairPacket (1^n) a`. -/
def IsBM_OptP_Advice (h : Nat → Word) : Prop :=
  ∃ (p : BinaryMachine.Program) (cw kw ct kt : Nat),
    ∀ n : Nat,
      let len := cw * (n + 1) ^ kw
      (h n).length = len ∧
      BinaryMachine.evaluate p (pairPacket (List.replicate n true) (h n))
        (bmClock ct kt (pairPacket (List.replicate n true) (h n))) = some true ∧
      ∀ b : Word, b.length = len → wordLexLt (h n) b →
        BinaryMachine.evaluate p (pairPacket (List.replicate n true) b)
          (bmClock ct kt (pairPacket (List.replicate n true) b)) = some false

/-- Uniform clocked `BinaryMachine` `P/OptP` class (`TR26-352` Corollary 3.2). -/
def InBM_P_OptP (L : Word → Bool) : Prop :=
  ∃ (D : Word → Bool) (h : Nat → Word),
    InBM_P_Clocked D ∧ IsBM_OptP_Advice h ∧
    ∀ x : Word, D (pairPacket x (h x.length)) = L x

/-- Uniform clocked `BinaryMachine` one-sided subset oblivious promise Merlin–Arthur (`sOprMA`,
Hirsch `TR26-352` Definition 2.5): `V(x, y_n, r) = 1` for all `r` on `O_yes`, `Pr_r[V = 1] < 1/4`
on `O_no`, and `V(x, y, r) = 1 → V(x, y_n, r) = 1`. -/
def InBM_sOprMA (O_yes O_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
  ∃ (p : BinaryMachine.Program) (cw kw cr kr ct kt : Nat),
    ∀ n : Nat,
      let mr := cr * (n + 1) ^ kr
      ∃ yn : Word, yn.length ≤ cw * (n + 1) ^ kw ∧
        ∀ x : Word, x.length = n →
          (O_yes x = true → ∀ r : Word, r.length = mr →
            BinaryMachine.evaluate p (triplePacket x yn r)
              (bmClock ct kt (triplePacket x yn r)) = some true) ∧
          (O_no x = true → ∀ y : Word, y.length ≤ cw * (n + 1) ^ kw →
            4 * ((wordsOfLen mr).filter fun r =>
              decide (BinaryMachine.evaluate p (triplePacket x y r)
                (bmClock ct kt (triplePacket x y r)) = some true)).length < 2 ^ mr) ∧
          (∀ y : Word, y.length ≤ cw * (n + 1) ^ kw → ∀ r : Word, r.length = mr →
            BinaryMachine.evaluate p (triplePacket x y r)
              (bmClock ct kt (triplePacket x y r)) = some true →
            BinaryMachine.evaluate p (triplePacket x yn r)
              (bmClock ct kt (triplePacket x yn r)) = some true)

/-- Uniform clocked `BinaryMachine` `OUM := OUGTD[FP^{sOprMA}, coONP, P]` (`TR26-352`
Definition 2.5). -/
def InBM_OUM (L : Word → Bool) : Prop :=
  InBM_OUGTD_OracleClass InBM_sOprMA (fun T => InBM_ONP (fun z => !T z)) InBM_P_Clocked L

end HierarchyDefinitions

/-! ## Section 2: Dot-Operators, Single-Query Reductions, and `SOUP` Lowness -/

section DotOperatorsAndSOUP

/-- Destructively computes `unpadTail (st rIn)`: exits `0` with `st' rOut = w` when
`unpadTail (st rIn) = some w`, and exits `1` otherwise (`rOut = []`, `rScr = []`). -/
def sbUnpadTail (k : Nat) (rIn rOut rScr : Fin k) : StackBlock k 2 :=
  let dw : StackBlock k 1 :=
    .loop (sbIfPop rScr (sbRet 0) (sbRet 1) (sbSeq1 (.push rScr true) (sbRet 0)))
  sbSeq1 (sbRevInto k rIn rScr)
    (sbSeq1 dw
      (sbIfPop rScr (sbRet 1)
        (sbSeq1 (sbClear k rScr) (sbRet 1))
        (sbSeq1 (sbRevInto k rScr rOut) (sbRet 0))))

/-- `SB` specification for `sbUnpadTail`. -/
theorem sb_unpadTail {k : Nat} {rIn rOut rScr : Fin k}
    (h12 : rIn ≠ rOut) (h13 : rIn ≠ rScr) (h23 : rOut ≠ rScr)
    (st : SBState k) (hOut : st rOut = []) (hScr : st rScr = []) :
    match unpadTail (st rIn) with
    | some w => SB (sbUnpadTail k rIn rOut rScr) st 0
        (sbUpd (sbUpd st rIn []) rOut w) (10 * (st rIn).length + 14)
    | none => SB (sbUnpadTail k rIn rOut rScr) st 1
        (sbUpd st rIn []) (10 * (st rIn).length + 14) := by
  let dwBody : StackBlock k 2 :=
    sbIfPop rScr (sbRet 0) (sbRet 1) (sbSeq1 (.push rScr true) (sbRet 0))
  have hdw : ∀ (u : Word) (s0 : SBState k), s0 rScr = u →
      SB (.loop dwBody) s0 0 (sbUpd s0 rScr (u.dropWhile (fun b => !b)))
        (4 * u.length + 4) := by
    intro u
    induction u with
    | nil =>
        intro s0 hs0
        rw [List.dropWhile_nil]
        have heq : sbUpd s0 rScr [] = s0 := by
          funext r; by_cases hr : r = rScr
          · subst hr; simp [hs0]
          · simp [hr]
        rw [heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hs0 (sb_ret (0 : Fin 2) s0))) (by omega)
    | cons b tl ih =>
        intro s0 hs0
        cases b
        · simp only [List.dropWhile_cons, Bool.not_false, ↓reduceIte]
          have hstep : SB dwBody s0 1 (sbUpd s0 rScr tl) 2 := by
            dsimp [dwBody]; exact sb_ifPop_false hs0 (sb_ret (1 : Fin 2) _)
          have hih := ih (sbUpd s0 rScr tl) (by simp)
          rw [sbUpd_override] at hih
          exact sb_weaken (sb_loop_step hstep hih) (by simp; omega)
        · have hdw_eq : (true :: tl).dropWhile (fun b => !b) = true :: tl := by simp
          rw [hdw_eq]
          have heq : sbUpd s0 rScr (true :: tl) = s0 := by
            funext r; by_cases hr : r = rScr
            · subst hr; simp [hs0]
            · simp [hr]
          rw [heq]
          have hpush := sb_push rScr true (sbUpd s0 rScr tl)
          have heq2 : sbUpd (sbUpd s0 rScr tl) rScr (true :: sbUpd s0 rScr tl rScr) = s0 := by
            funext r; by_cases hr : r = rScr
            · subst hr; simp [hs0]
            · simp [hr]
          rw [heq2] at hpush
          have hstep : SB dwBody s0 0 s0 3 := by
            dsimp [dwBody]; exact sb_ifPop_true hs0 (sb_seq1 hpush (sb_ret (0 : Fin 2) s0))
          exact sb_weaken (sb_loop_exit hstep) (by simp)
  have erev := sb_revInto h13 st
  let s1 := sbUpd (sbUpd st rIn []) rScr ((st rIn).reverse ++ st rScr)
  have hs1scr : s1 rScr = (st rIn).reverse := by simp [s1, hScr]
  have edw := hdw (st rIn).reverse s1 hs1scr
  let s2 := sbUpd s1 rScr ((st rIn).reverse.dropWhile (fun b => !b))
  have hs2out : s2 rOut = [] := by simp [s2, s1, h23.symm, h12.symm, hOut]
  have hs2scr : s2 rScr = (st rIn).reverse.dropWhile (fun b => !b) := by simp [s2]
  have hs2_clr : sbUpd s2 rScr [] = sbUpd st rIn [] := by
    funext r
    by_cases hr3 : r = rScr
    · subst hr3; simp [h13.symm, hScr]
    · by_cases hr1 : r = rIn
      · subst hr1; simp [s2, s1, hr3]
      · simp [s2, s1, hr3, hr1]
  unfold unpadTail
  cases hdrop : (st rIn).reverse.dropWhile (fun b => !b) with
  | nil =>
      have hs2_eq : s2 = sbUpd st rIn [] := by
        rw [← hs2_clr]; funext r; by_cases hr : r = rScr
        · subst hr; rw [hs2scr, hdrop]; simp
        · simp [hr]
      have hpop : SB (sbIfPop rScr (sbRet (1 : Fin 2)) (sbSeq1 (sbClear k rScr) (sbRet 1))
          (sbSeq1 (sbRevInto k rScr rOut) (sbRet 0))) s2 1 (sbUpd st rIn []) 2 := by
        rw [← hs2_eq]
        exact sb_ifPop_empty (by rw [hs2scr, hdrop]) (sb_ret (1 : Fin 2) s2)
      have htot := sb_seq1 erev (sb_seq1 edw hpop)
      simp only [List.length_reverse] at htot
      exact sb_weaken htot (by omega)
  | cons hd tl =>
      cases hd
      · have hclr := sb_clear rScr (sbUpd s2 rScr tl)
        have heqc : sbUpd (sbUpd s2 rScr tl) rScr [] = sbUpd st rIn [] := by rw [sbUpd_override, hs2_clr]
        have hpop : SB (sbIfPop rScr (sbRet (1 : Fin 2)) (sbSeq1 (sbClear k rScr) (sbRet 1))
            (sbSeq1 (sbRevInto k rScr rOut) (sbRet 0))) s2 1 (sbUpd st rIn [])
            (2 * tl.length + 5) := by
          rw [heqc] at hclr
          exact sb_weaken (sb_ifPop_false (by rw [hs2scr, hdrop]) (sb_seq1 hclr (sb_ret (1 : Fin 2) _)))
            (by simp; omega)
        have htllen : tl.length ≤ (st rIn).length := by
          have := length_dropWhile_le' (fun b => !b) (st rIn).reverse
          rw [hdrop, List.length_cons, List.length_reverse] at this
          omega
        have htot := sb_seq1 erev (sb_seq1 edw hpop)
        simp only [List.length_reverse] at htot
        exact sb_weaken htot (by omega)
      · have erev2 := sb_revInto h23.symm (sbUpd s2 rScr tl)
        have hs3_eq : sbUpd (sbUpd (sbUpd s2 rScr tl) rScr []) rOut
            ((sbUpd s2 rScr tl rScr).reverse ++ sbUpd s2 rScr tl rOut) =
            sbUpd (sbUpd st rIn []) rOut tl.reverse := by
          funext r
          by_cases hr2 : r = rOut
          · subst hr2; simp [h23, hs2out]
          · by_cases hr3 : r = rScr
            · subst hr3; simp [h13.symm, h23, hScr]
            · by_cases hr1 : r = rIn
              · subst hr1; simp [s2, s1, hr3, hr2]
              · simp [s2, s1, hr3, hr2, hr1]
        rw [hs3_eq] at erev2
        have htllen : tl.length ≤ (st rIn).length := by
          have := length_dropWhile_le' (fun b => !b) (st rIn).reverse
          rw [hdrop, List.length_cons, List.length_reverse] at this
          omega
        have heq_rev : sbUpd s2 rScr tl rScr = tl := by simp
        have hpop : SB (sbIfPop rScr (sbRet (1 : Fin 2)) (sbSeq1 (sbClear k rScr) (sbRet 1))
            (sbSeq1 (sbRevInto k rScr rOut) (sbRet 0))) s2 0
            (sbUpd (sbUpd st rIn []) rOut tl.reverse) (3 * tl.length + 5) := by
          rw [heq_rev] at erev2
          exact sb_weaken (sb_ifPop_true (by rw [hs2scr, hdrop]) (sb_seq1 erev2 (sb_ret (0 : Fin 2) _)))
            (by omega)
        have htot := sb_seq1 erev (sb_seq1 edw hpop)
        simp only [List.length_reverse] at htot
        exact sb_weaken htot (by omega)

/-- Embedding deterministic clocked `P` into promise clocked `prP`. -/
theorem inBM_P_Clocked_implies_inBM_prP {L : Word → Bool} (h : InBM_P_Clocked L) :
    InBM_prP L (fun x => !L x) := by
  rcases h with ⟨p, ct, kt, hp⟩
  refine ⟨fun q hq => by simp [hq.1] at hq, p, ct, kt, fun q => ⟨fun hq => by simp [hp q, hq],
    fun hq => by dsimp at hq; simp [hp q] at hq ⊢; exact hq⟩⟩

private theorem eq_replicate_false_of_forall {l : List Bool} (h : ∀ b ∈ l, b = false) :
    l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      have ha : a = false := h a (by simp)
      have ht : t = List.replicate t.length false := ih (fun b hb => h b (by simp [hb]))
      rw [ha, List.length_cons, List.replicate_succ]
      exact congrArg (false :: ·) ht

private theorem takeWhile_mem_eq {α : Type} (p : α → Bool) :
    ∀ (l : List α) {x : α}, x ∈ l.takeWhile p → p x = true
  | [], _, hx => by simp at hx
  | a :: t, x, hx => by
      by_cases hp : p a = true
      · simp only [List.takeWhile_cons, hp, ↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hp
        · exact takeWhile_mem_eq p t hx
      · simp [hp] at hx

/-- Two words of the same length with equal `unpadTail = some w` are identical (`padExactWidth`). -/
theorem unpadTail_eq_padExactWidth {u w : Word} {B : Nat}
    (hu : unpadTail u = some w) (hlen : u.length = B) :
    u = padExactWidth B w := by
  unfold unpadTail at hu
  cases hdw : u.reverse.dropWhile (fun b => !b) with
  | nil => simp [hdw] at hu
  | cons b r =>
      cases b
      · simp [hdw] at hu
      · simp only [hdw, Option.some.injEq] at hu
        have hsplit := List.takeWhile_append_dropWhile (p := fun b => !b) (l := u.reverse)
        have htw : u.reverse.takeWhile (fun b => !b) =
            List.replicate (u.reverse.takeWhile (fun b => !b)).length false :=
          eq_replicate_false_of_forall (fun x hx => by
            simpa using takeWhile_mem_eq (fun b => !b) u.reverse hx)
        have hsp : (u.reverse.takeWhile (fun b => !b)) ++ (u.reverse.dropWhile (fun b => !b)) =
            u.reverse := hsplit
        have hr_eq : r = w.reverse := by rw [← hu, List.reverse_reverse]
        rw [hdw, hr_eq, htw] at hsp
        have hlen_tw : (u.reverse.takeWhile (fun b => !b)).length = B - w.length - 1 := by
          have := congrArg List.length hsp
          simp only [List.length_reverse, List.length_append, List.length_replicate,
            List.length_cons, hlen] at this
          omega
        rw [hlen_tw] at hsp
        have hrev := congrArg List.reverse hsp
        simp only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
          List.reverse_replicate, List.append_assoc, List.cons_append, List.nil_append] at hrev
        simpa [padExactWidth, List.append_assoc] using hrev.symm

private theorem parseUnary_length_le_local :
    ∀ {w r : Word} {n : Nat}, SATCertificate.parseUnary w = some (n, r) →
      n + r.length + 1 = w.length
  | [], _, _, h => by simp [SATCertificate.parseUnary] at h
  | false :: t, _, _, h => by
      simp only [SATCertificate.parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
  | true :: t, _, _, h => by
      simp only [SATCertificate.parseUnary] at h
      cases htl : SATCertificate.parseUnary t with
      | none => simp [htl] at h
      | some pr =>
          rcases pr with ⟨m, r'⟩
          simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih := parseUnary_length_le_local htl
          simp; omega

private theorem unpackPairProof_lengths_local {pkt a b : Word}
    (h : unpackPairProof pkt = some (a, b)) : a.length + b.length ≤ pkt.length := by
  simp only [unpackPairProof, bind] at h
  cases hpu : SATCertificate.parseUnary pkt with
  | none => simp [hpu] at h
  | some pr =>
      rcases pr with ⟨n, rest⟩
      simp only [hpu, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlen := parseUnary_length_le_local hpu
        simp; omega
      · simp at h

private theorem parseUnary_some_eq_local :
    ∀ {w r : Word} {n : Nat}, SATCertificate.parseUnary w = some (n, r) →
      w = List.replicate n true ++ false :: r
  | [], _, _, h => by simp [SATCertificate.parseUnary] at h
  | false :: t, _, _, h => by
      simp only [SATCertificate.parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | true :: t, _, _, h => by
      simp only [SATCertificate.parseUnary] at h
      cases htl : SATCertificate.parseUnary t with
      | none => simp [htl] at h
      | some pr =>
          rcases pr with ⟨m, r'⟩
          simp only [htl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; simp [List.replicate_succ, parseUnary_some_eq_local htl]

private theorem unpackPairProof_eq_pairPacket_local {pkt a b : Word}
    (h : unpackPairProof pkt = some (a, b)) : pkt = pairPacket a b := by
  simp only [unpackPairProof, bind] at h
  cases hpu : SATCertificate.parseUnary pkt with
  | none => simp [hpu] at h
  | some pr =>
      rcases pr with ⟨n, rest⟩
      simp only [hpu, Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hpw := parseUnary_some_eq_local hpu
        have hn : (rest.take n).length = n := List.length_take_of_le (by omega)
        simp only [pairPacket, pairProof, SATCertificate.unary, hn]
        rw [hpw]; simp [List.append_assoc, List.take_append_drop]
      · simp at h

/-- Characterization `OUP = ∃_ou · prP` (`TR26-352` Section 6) via exact-width witness padding. -/
theorem inBM_OUP_iff_dotOExists_prP (L : Word → Bool) :
    InBM_OUP L ↔ InBM_DotOExists InBM_prP L := by
  constructor
  · rintro ⟨p, cw, kw, ct, kt, hO⟩
    let cw' := cw + 1
    let rPkt : Fin 25 := ⟨12, by omega⟩
    let rX : Fin 25 := ⟨13, by omega⟩
    let rW : Fin 25 := ⟨14, by omega⟩
    let rSub : Fin 25 := ⟨15, by omega⟩
    let rArg : Fin 25 := ⟨16, by omega⟩
    let rO1 : Fin 25 := ⟨17, by omega⟩
    let rO2 : Fin 25 := ⟨18, by omega⟩
    let rBa : Fin 25 := ⟨19, by omega⟩
    let rPw : Fin 25 := ⟨20, by omega⟩
    let rS1 : Fin 25 := ⟨21, by omega⟩
    let rS2 : Fin 25 := ⟨22, by omega⟩
    let decBody : StackBlock 25 2 :=
      sbSeq2 (sbUnpackPairTotal 25 rPkt rX rSub rS1)
        (sbSeq2 (sbUnpadTail 25 rSub rW rS1)
          (sbSeq2 (sbCheckPolyLen true 25 cw kw rX rW rO1 rO2 rBa rPw rS1 rS2)
            (sbSeq2 (sbCallPairBM p ct kt 13 rX rW rArg rS1) (sbRet 1) (sbRet 0))
            (sbRet 0))
          (sbRet 0))
        (sbRet 0)
    let stInit (pkt : Word) : SBState 25 := fun i => if i.val = 12 then pkt else []
    have hcun := sb_unpackPairTotal (k := 25) (pkt := rPkt) (rU := rX) (rV := rSub) (rScr := rS1)
      (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
      (mkFin_ne' (by decide)) (mkFin_ne' (by decide)) (mkFin_ne' (by decide))
    obtain ⟨CL, DL, hCL⟩ := sb_checkPolyLen true 25 cw kw
      (rX := rX) (rW := rW) (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw)
      (rScr1 := rS1) (rScr2 := rS2) (by decide)
    obtain ⟨CB, DB, hCB⟩ := sb_callPairBM p ct kt 13
      (rA := rX) (rB := rW) (rArg := rArg) (rScr := rS1) (by decide) (by decide)
    let decFn (pkt : Word) : Bool :=
      match unpackPairProof pkt with
      | some (x, u) =>
          match unpadTail u with
          | some w =>
              decide (w.length ≤ cw * (x.length + 1) ^ kw) &&
              decide (BinaryMachine.evaluate p (pairPacket x w)
                (bmClock ct kt (pairPacket x w)) = some true)
          | none => false
      | none => false
    let Dtot := max (max DL DB) 1
    let Ctot := CL + CB + 40
    have hdec : ∀ pkt : Word, ∃ s', SB decBody (stInit pkt) (if decFn pkt then 1 else 0) s'
        (Ctot * (pkt.length + 2) ^ Dtot) := by
      intro pkt
      obtain ⟨s1, eu, hsome, _⟩ := hcun (stInit pkt) rfl rfl rfl
      let m := pkt.length + 2
      have hm : 1 ≤ m := by dsimp [m]; omega
      have h1D : 1 ≤ m ^ Dtot := Nat.one_le_pow _ _ hm
      have hmD : m ≤ m ^ Dtot := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ Dtot by dsimp [Dtot]; omega)
      have h30 : 30 * m ≤ 30 * m ^ Dtot := Nat.mul_le_mul_left 30 hmD
      have hC_eq : Ctot * m ^ Dtot = CL * m ^ Dtot + CB * m ^ Dtot + 40 * m ^ Dtot := by
        dsimp [Ctot]; ring
      cases hup : unpackPairProof pkt with
      | none =>
          have h0 : stInit pkt rPkt = pkt := rfl
          rw [h0, hup] at eu
          have hf : decFn pkt = false := by simp [decFn, hup]
          rw [hf]; exact ⟨s1, sb_weaken (sb_seq2_1 eu (sb_ret (0 : Fin 2) s1)) (by rw [hC_eq]; omega)⟩
      | some pr =>
          rcases pr with ⟨x, u⟩
          have h0 : stInit pkt rPkt = pkt := rfl
          rw [h0, hup] at eu
          have hs1 := hsome x u hup
          have hlen := unpackPairProof_lengths_local hup
          have hrSub1 : s1 rSub = u := by rw [hs1]; simp [sbUpd]
          have hrX1 : s1 rX = x := by rw [hs1]; simp [sbUpd, rX, rSub]
          have hrW1 : s1 rW = [] := by
            rw [hs1]; dsimp [sbUpd, stInit, rW, rSub, rX]; simp
          have hrS1_1 : s1 rS1 = [] := by
            rw [hs1]; dsimp [sbUpd, stInit, rS1, rSub, rX]; simp
          have eun := sb_unpadTail (k := 25) (rIn := rSub) (rOut := rW) (rScr := rS1)
            (by decide) (by decide) (by decide) s1 hrW1 hrS1_1
          rw [hrSub1] at eun
          cases htu : unpadTail u with
          | none =>
              rw [htu] at eun
              have hf : decFn pkt = false := by simp [decFn, hup, htu]
              rw [hf]; exact ⟨_, sb_weaken (sb_seq2_0 eu (sb_seq2_1 eun (sb_ret (0 : Fin 2) _)))
                (by rw [hC_eq]; omega)⟩
          | some w =>
              rw [htu] at eun
              let s2 := sbUpd (sbUpd s1 rSub []) rW w
              have hcl2 : ∀ r : Fin 25, r.val < 12 → s2 r = [] := fun r hr => by
                simp only [s2, hs1, sbUpd, stInit, rW, rSub, rX, rPkt]
                split_ifs with h1 h2 h3 h4 <;> simp only [Fin.ext_iff] at * <;> omega
              have hm2 : ∀ r : Fin 25, 16 ≤ r.val → r.val ≤ 22 → s2 r = [] := fun r h1 h2 => by
                simp only [s2, hs1, sbUpd, stInit, rW, rSub, rX, rPkt]
                split_ifs with ha hb hc hd <;> simp only [Fin.ext_iff] at * <;> omega
              have hrX2 : s2 rX = x := by
                dsimp [s2]; rw [sbUpd_ne _ (by decide : rX ≠ rW), sbUpd_ne _ (by decide : rX ≠ rSub), hrX1]
              have hrW2 : s2 rW = w := by simp [s2]
              have eL := hCL s2 (hm2 rO1 (by decide) (by decide)) (hm2 rO2 (by decide) (by decide))
                (hm2 rBa (by decide) (by decide)) (hm2 rPw (by decide) (by decide))
                (hm2 rS1 (by decide) (by decide)) (hm2 rS2 (by decide) (by decide))
              have eB := hCB s2 hcl2 (hm2 rArg (by decide) (by decide)) (hm2 rS1 (by decide) (by decide))
              rw [hrX2, hrW2] at eL eB
              simp only [↓reduceIte] at eL
              have hwle : w.length + 1 ≤ u.length := unpadTail_length_le htu
              have hxw : x.length + w.length + 2 ≤ m := by dsimp [m]; omega
              have bL : CL * (x.length + w.length + 2) ^ DL ≤ CL * m ^ Dtot :=
                Nat.mul_le_mul_left CL (le_trans (Nat.pow_le_pow_left hxw DL)
                  (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
              have bB : CB * (x.length + w.length + 2) ^ DB ≤ CB * m ^ Dtot :=
                Nat.mul_le_mul_left CB (le_trans (Nat.pow_le_pow_left hxw DB)
                  (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
              cases hbl : decide (w.length ≤ cw * (x.length + 1) ^ kw) with
              | false =>
                  simp only [hbl, Bool.false_eq_true, ↓reduceIte] at eL
                  have hf : decFn pkt = false := by simp [decFn, hup, htu, hbl]
                  rw [hf]; exact ⟨s2, sb_weaken (sb_seq2_0 eu (sb_seq2_0 eun (sb_seq2_1 eL
                    (sb_ret (0 : Fin 2) s2)))) (by rw [hC_eq]; omega)⟩
              | true =>
                  simp only [hbl, ↓reduceIte] at eL
                  cases hbb : decide (BinaryMachine.evaluate p (pairPacket x w)
                      (bmClock ct kt (pairPacket x w)) = some true) with
                  | false =>
                      simp only [hbb, Bool.false_eq_true, ↓reduceIte] at eB
                      have hf : decFn pkt = false := by simp [decFn, hup, htu, hbl, hbb]
                      rw [hf]; exact ⟨s2, sb_weaken (sb_seq2_0 eu (sb_seq2_0 eun (sb_seq2_0 eL
                        (sb_seq2_1 eB (sb_ret (0 : Fin 2) s2))))) (by rw [hC_eq]; omega)⟩
                  | true =>
                      simp only [hbb, ↓reduceIte] at eB
                      have ht : decFn pkt = true := by simp [decFn, hup, htu, hbl, hbb]
                      rw [ht]; exact ⟨s2, sb_weaken (sb_seq2_0 eu (sb_seq2_0 eun (sb_seq2_0 eL
                        (sb_seq2_0 eB (sb_ret (1 : Fin 2) s2))))) (by rw [hC_eq]; omega)⟩
    obtain ⟨p_out, ct_o, kt_o, hspec⟩ := sbCompileDecider 10 decBody decFn Ctot Dtot hdec
    have hP : InBM_P_Clocked decFn := ⟨p_out, ct_o, kt_o, hspec⟩
    refine ⟨decFn, fun z => !decFn z, cw', kw, inBM_P_Clocked_implies_inBM_prP hP, fun n => ?_⟩
    obtain ⟨w, hw, hxw⟩ := hO n
    have hpow : 1 ≤ (n + 1) ^ kw := Nat.one_le_pow _ _ (by omega)
    have hpad_le : w.length + 1 ≤ cw' * (n + 1) ^ kw := by
      dsimp [cw']; rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨padExactWidth (cw' * (n + 1) ^ kw) w, padExactWidth_length hpad_le, fun x hx => ?_⟩
    have hcw_pos : cw' ≠ 0 := by dsimp [cw']; omega
    have h1 := hxw x hx
    constructor
    · intro hLx
      obtain ⟨hT, hU⟩ := h1.1 hLx
      constructor
      · have hup_pad : unpadTail (padExactWidth (cw' * (n + 1) ^ kw) w) = some w := by
          unfold padExactWidth; exact unpadTail_pad w _
        simp [dotWitnessPacket, hcw_pos, decFn, unpackPairProof_pairProof, hup_pad, hx, hw, hT]
      · intro u' hu' hne
        have hnot : decFn (dotWitnessPacket cw' x u') = false := by
          simp only [dotWitnessPacket, hcw_pos, ↓reduceIte, decFn, unpackPairProof_pairProof]
          cases htu : unpadTail u' with
          | none => rfl
          | some w' =>
              by_cases hwl : w'.length ≤ cw * (n + 1) ^ kw
              · have hwne : w' ≠ w := fun heq => by
                  subst heq
                  exact hne (unpadTail_eq_padExactWidth htu hu')
                simp [hx, hwl, hU w' hwl hwne]
              · simp [hx, hwl]
        simp [hnot]
    · intro hLx u' hu'
      have hnot : decFn (dotWitnessPacket cw' x u') = false := by
        simp only [dotWitnessPacket, hcw_pos, ↓reduceIte, decFn, unpackPairProof_pairProof]
        cases htu : unpadTail u' with
        | none => rfl
        | some w' =>
            by_cases hwl : w'.length ≤ cw * (n + 1) ^ kw
            · simp [hx, hwl, h1.2 hLx w' hwl]
            · simp [hx, hwl]
      simp [hnot]
  · rintro ⟨P_yes, P_no, cw, kw, ⟨hdisj, p, ct, kt, hprP⟩, hdot⟩
    by_cases hcw0 : cw = 0
    · have hP : InBM_P_Clocked L := by
        refine ⟨p, ct, kt, fun x => ?_⟩
        obtain ⟨w, hw, hxw⟩ := hdot x.length
        have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by simpa [hcw0] using hw)
        subst hw_nil
        cases hLx : L x
        · exact (hprP x).2 (by simpa [dotWitnessPacket, hcw0] using (hxw x rfl).2 hLx [] (by simp [hcw0]))
        · exact (hprP x).1 (by simpa [dotWitnessPacket, hcw0] using ((hxw x rfl).1 hLx).1)
      exact inBM_P_Clocked_implies_inBM_OUP hP
    · let rX : Fin 25 := ⟨12, by omega⟩
      let rW : Fin 25 := ⟨13, by omega⟩
      let rArg : Fin 25 := ⟨14, by omega⟩
      let rO1 : Fin 25 := ⟨15, by omega⟩
      let rO2 : Fin 25 := ⟨16, by omega⟩
      let rBa : Fin 25 := ⟨17, by omega⟩
      let rPw : Fin 25 := ⟨18, by omega⟩
      let rS1 : Fin 25 := ⟨19, by omega⟩
      let rS2 : Fin 25 := ⟨20, by omega⟩
      let body : StackBlock 25 2 :=
        sbSeq2 (sbCheckPolyLen false 25 cw kw rX rW rO1 rO2 rBa rPw rS1 rS2)
          (sbSeq2 (sbCallPairBM p ct kt 13 rX rW rArg rS1) (sbRet 1) (sbRet 0))
          (sbRet 0)
      let fn (x w : Word) : Bool :=
        decide (w.length = cw * (x.length + 1) ^ kw) &&
        decide (BinaryMachine.evaluate p (pairPacket x w) (bmClock ct kt (pairPacket x w)) = some true)
      obtain ⟨CL, DL, hCL⟩ := sb_checkPolyLen false 25 cw kw
        (rX := rX) (rW := rW) (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw)
        (rScr1 := rS1) (rScr2 := rS2) (by decide)
      obtain ⟨CB, DB, hCB⟩ := sb_callPairBM p ct kt 13
        (rA := rX) (rB := rW) (rArg := rArg) (rScr := rS1) (by decide) (by decide)
      let Dtot := max (max DL DB) 1
      let Ctot := CL + CB + 10
      have hbody : ∀ x w : Word, ∃ st',
          SB body (fun i => if i.val = 12 then x else if i.val = 13 then w else [])
            (if fn x w then 1 else 0) st' (Ctot * (x.length + w.length + 2) ^ Dtot) := fun x w => by
        let st : SBState 25 := fun i => if i.val = 12 then x else if i.val = 13 then w else []
        have hm : 1 ≤ x.length + w.length + 2 := by omega
        have h1D : 1 ≤ (x.length + w.length + 2) ^ Dtot := Nat.one_le_pow _ _ hm
        have hC_eq : Ctot * (x.length + w.length + 2) ^ Dtot =
            CL * (x.length + w.length + 2) ^ Dtot + CB * (x.length + w.length + 2) ^ Dtot +
            10 * (x.length + w.length + 2) ^ Dtot := by dsimp [Ctot]; ring
        have eL := hCL st (by simp [st, rO1]) (by simp [st, rO2]) (by simp [st, rBa])
          (by simp [st, rPw]) (by simp [st, rS1]) (by simp [st, rS2])
        have eB := hCB st (fun r hr => by dsimp [st]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
          (by simp [st, rArg]) (by simp [st, rS1])
        have hrX : st rX = x := by simp [st, rX]
        have hrW : st rW = w := by simp [st, rW]
        rw [hrX, hrW] at eL eB
        simp only [Bool.false_eq_true, ↓reduceIte] at eL
        have bL : CL * (x.length + w.length + 2) ^ DL ≤ CL * (x.length + w.length + 2) ^ Dtot :=
          Nat.mul_le_mul_left CL (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega))
        have bB : CB * (x.length + w.length + 2) ^ DB ≤ CB * (x.length + w.length + 2) ^ Dtot :=
          Nat.mul_le_mul_left CB (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega))
        cases hbl : decide (w.length = cw * (x.length + 1) ^ kw) with
        | false =>
            simp only [hbl, Bool.false_eq_true, ↓reduceIte] at eL
            have hf : fn x w = false := by simp [fn, hbl]
            rw [hf]; exact ⟨st, sb_weaken (sb_seq2_1 eL (sb_ret (0 : Fin 2) st)) (by rw [hC_eq]; omega)⟩
        | true =>
            simp only [hbl, ↓reduceIte] at eL
            cases hbb : decide (BinaryMachine.evaluate p (pairPacket x w)
                (bmClock ct kt (pairPacket x w)) = some true) with
            | false =>
                simp only [hbb, Bool.false_eq_true, ↓reduceIte] at eB
                have hf : fn x w = false := by simp [fn, hbl, hbb]
                rw [hf]; exact ⟨st, sb_weaken (sb_seq2_0 eL (sb_seq2_1 eB (sb_ret (0 : Fin 2) st)))
                  (by rw [hC_eq]; omega)⟩
            | true =>
                simp only [hbb, ↓reduceIte] at eB
                have ht : fn x w = true := by simp [fn, hbl, hbb]
                rw [ht]; exact ⟨st, sb_weaken (sb_seq2_0 eL (sb_seq2_0 eB (sb_ret (1 : Fin 2) st)))
                  (by rw [hC_eq]; omega)⟩
      obtain ⟨p_out, ct_o, kt_o, hspec⟩ := sbCompilePairDecider 10 body fn Ctot Dtot hbody
      refine ⟨p_out, cw, kw, ct_o, kt_o, fun n => ?_⟩
      obtain ⟨w, hw, hxw⟩ := hdot n
      refine ⟨w, le_of_eq hw, fun x hx => ?_⟩
      have h1 := hxw x hx
      constructor
      · intro hLx
        obtain ⟨hPy, hPn⟩ := h1.1 hLx
        have hevT : BinaryMachine.evaluate p (pairPacket x w) (bmClock ct kt (pairPacket x w)) = some true :=
          (hprP _).1 (by simpa [dotWitnessPacket, hcw0] using hPy)
        refine ⟨by simp [hspec, fn, hx, hw, hevT], fun w' hw' hne => ?_⟩
        by_cases hweq : w'.length = cw * (n + 1) ^ kw
        · have hevF : BinaryMachine.evaluate p (pairPacket x w') (bmClock ct kt (pairPacket x w')) = some false :=
            (hprP _).2 (by simpa [dotWitnessPacket, hcw0] using hPn w' hweq hne)
          simp [hspec, fn, hx, hweq, hevF]
        · simp [hspec, fn, hx, hweq]
      · intro hLx w' hw'
        by_cases hweq : w'.length = cw * (n + 1) ^ kw
        · have hevF : BinaryMachine.evaluate p (pairPacket x w') (bmClock ct kt (pairPacket x w')) = some false :=
            (hprP _).2 (by simpa [dotWitnessPacket, hcw0] using h1.2 hLx w' hweq)
          simp [hspec, fn, hx, hweq, hevF]
        · simp [hspec, fn, hx, hweq]

private theorem sb_dotValid_OUP_helper (p : BinaryMachine.Program) (cw kw cw₂ kw₂ ct₂ kt₂ : Nat) :
    ∃ (p_out : BinaryMachine.Program) (ct_o kt_o : Nat),
      ∀ pkt v : Word,
        BinaryMachine.evaluate p_out (pairPacket pkt v) (bmClock ct_o kt_o (pairPacket pkt v)) =
          some (match unpackPairProof pkt with
            | some (x, w) =>
                decide (w.length = cw * (x.length + 1) ^ kw) &&
                decide (v.length ≤ cw₂ * (pkt.length + 1) ^ kw₂) &&
                decide (BinaryMachine.evaluate p (pairPacket pkt v)
                  (bmClock ct₂ kt₂ (pairPacket pkt v)) = some true)
            | none => false) := by
  let rPkt : Fin 26 := ⟨12, by omega⟩
  let rV : Fin 26 := ⟨13, by omega⟩
  let rX : Fin 26 := ⟨14, by omega⟩
  let rW : Fin 26 := ⟨15, by omega⟩
  let rArg : Fin 26 := ⟨16, by omega⟩
  let rO1 : Fin 26 := ⟨17, by omega⟩
  let rO2 : Fin 26 := ⟨18, by omega⟩
  let rBa : Fin 26 := ⟨19, by omega⟩
  let rPw : Fin 26 := ⟨20, by omega⟩
  let rS1 : Fin 26 := ⟨21, by omega⟩
  let rS2 : Fin 26 := ⟨22, by omega⟩
  let rCopy : Fin 26 := ⟨23, by omega⟩
  let body : StackBlock 26 2 :=
    sbSeq1 (sbCopyWord 26 rPkt rCopy rS1)
      (sbSeq2 (sbUnpackPairTotal 26 rCopy rX rW rS1)
        (sbSeq2 (sbCheckPolyLen false 26 cw kw rX rW rO1 rO2 rBa rPw rS1 rS2)
          (sbSeq2 (sbCheckPolyLen true 26 cw₂ kw₂ rPkt rV rO1 rO2 rBa rPw rS1 rS2)
            (sbSeq2 (sbCallPairBM p ct₂ kt₂ 14 rPkt rV rArg rS1) (sbRet 1) (sbRet 0))
            (sbRet 0))
          (sbRet 0))
        (sbRet 0))
  have hcun := sb_unpackPairTotal (k := 26) (pkt := rCopy) (rU := rX) (rV := rW) (rScr := rS1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨CL1, DL1, hCL1⟩ := sb_checkPolyLen false 26 cw kw
    (rX := rX) (rW := rW) (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw)
    (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CL2, DL2, hCL2⟩ := sb_checkPolyLen true 26 cw₂ kw₂
    (rX := rPkt) (rW := rV) (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw)
    (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CB, DB, hCB⟩ := sb_callPairBM p ct₂ kt₂ 14
    (rA := rPkt) (rB := rV) (rArg := rArg) (rScr := rS1) (by decide) (by decide)
  let fn (pkt v : Word) : Bool :=
    match unpackPairProof pkt with
    | some (x, w) =>
        decide (w.length = cw * (x.length + 1) ^ kw) &&
        decide (v.length ≤ cw₂ * (pkt.length + 1) ^ kw₂) &&
        decide (BinaryMachine.evaluate p (pairPacket pkt v)
          (bmClock ct₂ kt₂ (pairPacket pkt v)) = some true)
    | none => false
  let Dtot := max (max DL1 DL2) (max DB 1)
  let Ctot := CL1 + CL2 + CB + 50
  have hbody : ∀ pkt v : Word, ∃ st',
      SB body (fun i : Fin 26 => if i.val = 12 then pkt else if i.val = 13 then v else [])
        (if fn pkt v then 1 else 0) st' (Ctot * (pkt.length + v.length + 2) ^ Dtot) := by
    intro pkt v
    let st0 : SBState 26 := fun i => if i.val = 12 then pkt else if i.val = 13 then v else []
    have ecp := sb_copyWord (by decide : rPkt ≠ rCopy) (by decide : rPkt ≠ rS1)
      (by decide : rCopy ≠ rS1) st0 (by simp [st0, rS1])
    let st1 := sbUpd st0 rCopy (pkt ++ [])
    have hst1_eq : sbUpd st0 rCopy (st0 rPkt ++ st0 rCopy) = st1 := by simp [st1, st0, rPkt, rCopy]
    rw [hst1_eq] at ecp
    have hst1_cp : st1 rCopy = pkt := by simp [st1]
    obtain ⟨st2, eu, hsome, _⟩ := hcun st1 (by simp [st1, st0, rX, rCopy])
      (by simp [st1, st0, rW, rCopy]) (by simp [st1, st0, rS1, rCopy])
    let m := pkt.length + v.length + 2
    have hm : 1 ≤ m := by dsimp [m]; omega
    have h1D : 1 ≤ m ^ Dtot := Nat.one_le_pow _ _ hm
    have hmD : m ≤ m ^ Dtot := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ Dtot by dsimp [Dtot]; omega)
    have h40 : 40 * m ≤ 40 * m ^ Dtot := Nat.mul_le_mul_left 40 hmD
    have hC_eq : Ctot * m ^ Dtot = CL1 * m ^ Dtot + CL2 * m ^ Dtot + CB * m ^ Dtot + 50 * m ^ Dtot := by
      dsimp [Ctot]; ring
    cases hup : unpackPairProof pkt with
    | none =>
        rw [hst1_cp, hup] at eu
        have hf : fn pkt v = false := by simp [fn, hup]
        rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_1 eu (sb_ret (0 : Fin 2) st2)))
          (by rw [hC_eq]; simp [st0, rPkt]; omega)⟩
    | some pr =>
        rcases pr with ⟨x, w⟩
        rw [hst1_cp, hup] at eu
        have hst2 := hsome x w (by simpa [hst1_cp] using hup)
        have hlen := unpackPairProof_lengths_local hup
        have hm2 : ∀ r : Fin 26, r ≠ rCopy → r ≠ rX → r ≠ rW → st2 r = st1 r := fun r h1 h2 h3 => by
          rw [hst2, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_ne _ h1]
        have hcl2 : ∀ r : Fin 26, r.val < 12 → st2 r = [] := fun r hr => by
          rw [hm2 r (fun h => by subst h; dsimp [rCopy] at hr; omega)
            (fun h => by subst h; dsimp [rX] at hr; omega) (fun h => by subst h; dsimp [rW] at hr; omega)]
          dsimp [st1]; rw [sbUpd_ne _ (fun h => by subst h; dsimp [rCopy] at hr; omega)]
          dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
        have hr_emp : ∀ r : Fin 26, 16 ≤ r.val → r.val ≤ 22 → st2 r = [] := fun r h1 h2 => by
          rw [hm2 r (fun h => by subst h; dsimp [rCopy] at h2; omega)
            (fun h => by subst h; dsimp [rX] at h1; omega) (fun h => by subst h; dsimp [rW] at h1; omega)]
          dsimp [st1]; rw [sbUpd_ne _ (fun h => by subst h; dsimp [rCopy] at h2; omega)]
          dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
        have hrP2 : st2 rPkt = pkt := by
          rw [hm2 rPkt (by decide) (by decide) (by decide)]
          dsimp [st1]; rw [sbUpd_ne _ (by decide : rPkt ≠ rCopy)]; simp [st0, rPkt]
        have hrV2 : st2 rV = v := by
          rw [hm2 rV (by decide) (by decide) (by decide)]
          dsimp [st1]; rw [sbUpd_ne _ (by decide : rV ≠ rCopy)]; simp [st0, rV]
        have hrX2 : st2 rX = x := by rw [hst2]; simp [sbUpd, rX, rW]
        have hrW2 : st2 rW = w := by rw [hst2]; simp [sbUpd]
        have eL1 := hCL1 st2 (hr_emp rO1 (by decide) (by decide)) (hr_emp rO2 (by decide) (by decide))
          (hr_emp rBa (by decide) (by decide)) (hr_emp rPw (by decide) (by decide))
          (hr_emp rS1 (by decide) (by decide)) (hr_emp rS2 (by decide) (by decide))
        have eL2 := hCL2 st2 (hr_emp rO1 (by decide) (by decide)) (hr_emp rO2 (by decide) (by decide))
          (hr_emp rBa (by decide) (by decide)) (hr_emp rPw (by decide) (by decide))
          (hr_emp rS1 (by decide) (by decide)) (hr_emp rS2 (by decide) (by decide))
        have eB := hCB st2 hcl2 (hr_emp rArg (by decide) (by decide)) (hr_emp rS1 (by decide) (by decide))
        rw [hrX2, hrW2] at eL1
        rw [hrP2, hrV2] at eL2 eB
        simp only [Bool.false_eq_true, ↓reduceIte] at eL1
        simp only [↓reduceIte] at eL2
        have hxw_m : x.length + w.length + 2 ≤ m := by dsimp [m]; omega
        have bL1 : CL1 * (x.length + w.length + 2) ^ DL1 ≤ CL1 * m ^ Dtot :=
          Nat.mul_le_mul_left CL1 (le_trans (Nat.pow_le_pow_left hxw_m DL1)
            (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
        have bL2 : CL2 * (pkt.length + v.length + 2) ^ DL2 ≤ CL2 * m ^ Dtot :=
          Nat.mul_le_mul_left CL2 (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega))
        have bB : CB * (pkt.length + v.length + 2) ^ DB ≤ CB * m ^ Dtot :=
          Nat.mul_le_mul_left CB (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega))
        cases hb1 : decide (w.length = cw * (x.length + 1) ^ kw) with
        | false =>
            simp only [hb1, Bool.false_eq_true, ↓reduceIte] at eL1
            have hf : fn pkt v = false := by simp [fn, hup, hb1]
            rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_1 eL1 (sb_ret (0 : Fin 2) st2))))
              (by rw [hC_eq]; simp [st0, rPkt]; omega)⟩
        | true =>
            simp only [hb1, ↓reduceIte] at eL1
            cases hb2 : decide (v.length ≤ cw₂ * (pkt.length + 1) ^ kw₂) with
            | false =>
                simp only [hb2, Bool.false_eq_true, ↓reduceIte] at eL2
                have hf : fn pkt v = false := by simp [fn, hup, hb1, hb2]
                rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL1
                  (sb_seq2_1 eL2 (sb_ret (0 : Fin 2) st2))))) (by rw [hC_eq]; simp [st0, rPkt]; omega)⟩
            | true =>
                simp only [hb2, ↓reduceIte] at eL2
                cases hbb : decide (BinaryMachine.evaluate p (pairPacket pkt v)
                    (bmClock ct₂ kt₂ (pairPacket pkt v)) = some true) with
                | false =>
                    simp only [hbb, Bool.false_eq_true, ↓reduceIte] at eB
                    have hf : fn pkt v = false := by simp [fn, hup, hb1, hb2, hbb]
                    rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL1
                      (sb_seq2_0 eL2 (sb_seq2_1 eB (sb_ret (0 : Fin 2) st2))))))
                      (by rw [hC_eq]; simp [st0, rPkt]; omega)⟩
                | true =>
                    simp only [hbb, ↓reduceIte] at eB
                    have ht : fn pkt v = true := by simp [fn, hup, hb1, hb2, hbb]
                    rw [ht]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL1
                      (sb_seq2_0 eL2 (sb_seq2_0 eB (sb_ret (1 : Fin 2) st2))))))
                      (by rw [hC_eq]; simp [st0, rPkt]; omega)⟩
  obtain ⟨p_out, ct_o, kt_o, hspec⟩ := sbCompilePairDecider 11 body fn Ctot Dtot hbody
  exact ⟨p_out, ct_o, kt_o, hspec⟩

/-- `TR26-352` Proposition 6.1(1) for `P`: `∃_ou · prP = ∃_ou · P`. -/
theorem inBM_dotOExists_prP_eq_P (L : Word → Bool) :
    InBM_DotOExists InBM_prP L ↔ InBM_DotOExists (LangClassAsPromise InBM_P_Clocked) L := by
  constructor
  · intro h
    obtain ⟨p, cw, kw, ct, kt, hO⟩ := (inBM_OUP_iff_dotOExists_prP L).mpr h
    obtain ⟨P_yes, P_no, cw', kw', hprP, hdot⟩ := h
    obtain ⟨hdisj, q, ctq, ktq, hq⟩ := hprP
    by_cases hcw0 : cw' = 0
    · refine ⟨P_yes, fun z => !P_yes z, 0, 0, ⟨fun _ => rfl, ?_⟩, fun n => ⟨[], by simp, fun x hx => ?_⟩⟩
      · refine ⟨q, ctq, ktq, fun x => ?_⟩
        obtain ⟨w, hw, hxw⟩ := hdot x.length
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa [hcw0] using hw)
        subst hw0
        cases hLx : L x
        · have hpn := (hxw x rfl).2 hLx [] (by simp [hcw0])
          have hyn : P_yes x = false := by
            cases hy : P_yes x
            · rfl
            · exact absurd ⟨hy, by simpa [dotWitnessPacket, hcw0] using hpn⟩ (hdisj x)
          rw [hyn]; exact (hq x).2 (by simpa [dotWitnessPacket, hcw0] using hpn)
        · have hpy := ((hxw x rfl).1 hLx).1
          have hy : P_yes x = true := by simpa [dotWitnessPacket, hcw0] using hpy
          rw [hy]; exact (hq x).1 hy
      · obtain ⟨w, hw, hxw⟩ := hdot n
        have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa [hcw0] using hw)
        subst hw0
        have h1 := hxw x hx
        constructor
        · intro hLx
          refine ⟨by simpa [dotWitnessPacket, hcw0] using (h1.1 hLx).1, fun w' hw' hne => ?_⟩
          exact absurd (List.eq_nil_of_length_eq_zero (by simpa using hw')) hne
        · intro hLx w' hw'
          have hw'0 : w' = [] := List.eq_nil_of_length_eq_zero (by simpa using hw')
          subst hw'0
          have hpn : P_no x = true := by simpa [dotWitnessPacket, hcw0] using h1.2 hLx [] (by simp [hcw0])
          cases hy : P_yes x
          · simp [dotWitnessPacket, hy]
          · exact absurd ⟨hy, hpn⟩ (hdisj x)
    · let rPkt : Fin 26 := ⟨12, by omega⟩
      let rX : Fin 26 := ⟨13, by omega⟩
      let rW : Fin 26 := ⟨14, by omega⟩
      let rO1 : Fin 26 := ⟨16, by omega⟩
      let rO2 : Fin 26 := ⟨17, by omega⟩
      let rBa : Fin 26 := ⟨18, by omega⟩
      let rPw : Fin 26 := ⟨19, by omega⟩
      let rS1 : Fin 26 := ⟨20, by omega⟩
      let rS2 : Fin 26 := ⟨21, by omega⟩
      let rCopy : Fin 26 := ⟨22, by omega⟩
      let bodyP : StackBlock 26 2 :=
        sbSeq1 (sbCopyWord 26 rPkt rCopy rS1)
          (sbSeq2 (sbUnpackPairTotal 26 rCopy rX rW rS1)
            (sbSeq2 (sbCheckPolyLen false 26 cw' kw' rX rW rO1 rO2 rBa rPw rS1 rS2)
              (sbSeq3 (sbRunClockedBM q ctq ktq 14 rPkt)
                (sbRet 1) (sbRet 0) (sbRet 0))
              (sbRet 0))
            (sbRet 0))
      have hcun := sb_unpackPairTotal (k := 26) (pkt := rCopy) (rU := rX) (rV := rW) (rScr := rS1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨CL, DL, hCL⟩ := sb_checkPolyLen false 26 cw' kw'
        (rX := rX) (rW := rW) (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw)
        (rScr1 := rS1) (rScr2 := rS2) (by decide)
      obtain ⟨CB, DB, hCB⟩ := sb_runClockedBM_poly q ctq ktq 14 rPkt (by decide)
      let R' (pkt : Word) : Bool :=
        match unpackPairProof pkt with
        | some (x, w) =>
            decide (w.length = cw' * (x.length + 1) ^ kw') &&
            decide (BinaryMachine.evaluate q pkt (bmClock ctq ktq pkt) = some true)
        | none => false
      let Dtot := max (max DL DB) 1
      let Ctot := CL + CB + 50
      have hbodyP : ∀ pkt : Word, ∃ st',
          SB bodyP (fun i : Fin 26 => if i.val = 12 then pkt else [])
            (if R' pkt then 1 else 0) st' (Ctot * (pkt.length + 2) ^ Dtot) := by
        intro pkt
        let st0 : SBState 26 := fun i => if i.val = 12 then pkt else []
        have ecp := sb_copyWord (by decide : rPkt ≠ rCopy) (by decide : rPkt ≠ rS1)
          (by decide : rCopy ≠ rS1) st0 (by simp [st0, rS1])
        let st1 := sbUpd st0 rCopy (pkt ++ [])
        have hst1_eq : sbUpd st0 rCopy (st0 rPkt ++ st0 rCopy) = st1 := by simp [st1, st0, rPkt, rCopy]
        rw [hst1_eq] at ecp
        have hst1_cp : st1 rCopy = pkt := by simp [st1]
        obtain ⟨st2, eu, hsome, _⟩ := hcun st1 (by simp [st1, st0, rX, rCopy])
          (by simp [st1, st0, rW, rCopy]) (by simp [st1, st0, rS1, rCopy])
        let m := pkt.length + 2
        have hm : 1 ≤ m := by dsimp [m]; omega
        have h1D : 1 ≤ m ^ Dtot := Nat.one_le_pow _ _ hm
        have hmD : m ≤ m ^ Dtot := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ Dtot by dsimp [Dtot]; omega)
        have h50 : 50 * m ≤ 50 * m ^ Dtot := Nat.mul_le_mul_left 50 hmD
        have hC_eq : Ctot * m ^ Dtot = CL * m ^ Dtot + CB * m ^ Dtot + 50 * m ^ Dtot := by
          dsimp [Ctot]; ring
        cases hup : unpackPairProof pkt with
        | none =>
            rw [hst1_cp, hup] at eu
            have hf : R' pkt = false := by simp [R', hup]
            rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_1 eu (sb_ret (0 : Fin 2) st2)))
              (by rw [hC_eq]; simp [st0, rPkt]; omega)⟩
        | some pr =>
            rcases pr with ⟨x, w⟩
            rw [hst1_cp, hup] at eu
            have hst2 := hsome x w (by simpa [hst1_cp] using hup)
            have hlen := unpackPairProof_lengths_local hup
            have hm2 : ∀ r : Fin 26, r ≠ rCopy → r ≠ rX → r ≠ rW → st2 r = st1 r := fun r h1 h2 h3 => by
              rw [hst2, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_ne _ h1]
            have hcl2 : ∀ r : Fin 26, r.val < 12 → st2 r = [] := fun r hr => by
              rw [hm2 r (fun h => by subst h; dsimp [rCopy] at hr; omega)
                (fun h => by subst h; dsimp [rX] at hr; omega) (fun h => by subst h; dsimp [rW] at hr; omega)]
              dsimp [st1]; rw [sbUpd_ne _ (fun h => by subst h; dsimp [rCopy] at hr; omega)]
              dsimp [st0]; simp [show r.val ≠ 12 by omega]
            have hr_emp : ∀ r : Fin 26, 15 ≤ r.val → r.val ≤ 21 → st2 r = [] := fun r h1 h2 => by
              rw [hm2 r (fun h => by subst h; dsimp [rCopy] at h2; omega)
                (fun h => by subst h; dsimp [rX] at h1; omega) (fun h => by subst h; dsimp [rW] at h1; omega)]
              dsimp [st1]; rw [sbUpd_ne _ (fun h => by subst h; dsimp [rCopy] at h2; omega)]
              dsimp [st0]; simp [show r.val ≠ 12 by omega]
            have hrP2 : st2 rPkt = pkt := by
              rw [hm2 rPkt (by decide) (by decide) (by decide)]
              dsimp [st1]; rw [sbUpd_ne _ (by decide : rPkt ≠ rCopy)]; simp [st0, rPkt]
            have hrX2 : st2 rX = x := by rw [hst2]; simp [sbUpd, rX, rW]
            have hrW2 : st2 rW = w := by rw [hst2]; simp [sbUpd]
            have eL := hCL st2 (hr_emp rO1 (by decide) (by decide)) (hr_emp rO2 (by decide) (by decide))
              (hr_emp rBa (by decide) (by decide)) (hr_emp rPw (by decide) (by decide))
              (hr_emp rS1 (by decide) (by decide)) (hr_emp rS2 (by decide) (by decide))
            have eB := hCB st2 hcl2
            rw [hrX2, hrW2] at eL
            rw [hrP2] at eB
            simp only [Bool.false_eq_true, ↓reduceIte] at eL
            have hxw_m : x.length + w.length + 2 ≤ m := by dsimp [m]; omega
            have bL : CL * (x.length + w.length + 2) ^ DL ≤ CL * m ^ Dtot :=
              Nat.mul_le_mul_left CL (le_trans (Nat.pow_le_pow_left hxw_m DL)
                (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
            have bB : CB * (pkt.length + 2) ^ DB ≤ CB * m ^ Dtot :=
              Nat.mul_le_mul_left CB (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega))
            cases hbl : decide (w.length = cw' * (x.length + 1) ^ kw') with
            | false =>
                simp only [hbl, Bool.false_eq_true, ↓reduceIte] at eL
                have hf : R' pkt = false := by simp [R', hup, hbl]
                rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_1 eL
                  (sb_ret (0 : Fin 2) st2)))) (by rw [hC_eq]; simp [st0, rPkt]; omega)⟩
            | true =>
                simp only [hbl, ↓reduceIte] at eL
                cases hev : BinaryMachine.evaluate q pkt (bmClock ctq ktq pkt) with
                | none =>
                    rw [hev] at eB
                    have hf : R' pkt = false := by simp [R', hup, hbl, hev]
                    rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL
                      (sb_seq3_2 eB (sb_ret (0 : Fin 2) st2))))) (by rw [hC_eq]; simp [st0, rPkt]; omega)⟩
                | some b =>
                    cases b
                    · rw [hev] at eB
                      have hf : R' pkt = false := by simp [R', hup, hbl, hev]
                      rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL
                        (sb_seq3_1 eB (sb_ret (0 : Fin 2) st2))))) (by rw [hC_eq]; simp [st0, rPkt]; omega)⟩
                    · rw [hev] at eB
                      have ht : R' pkt = true := by simp [R', hup, hbl, hev]
                      rw [ht]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL
                        (sb_seq3_0 eB (sb_ret (1 : Fin 2) st2))))) (by rw [hC_eq]; simp [st0, rPkt]; omega)⟩
      obtain ⟨p_outP, ct_oP, kt_oP, hspecP⟩ := sbCompileDecider 11 bodyP R' Ctot Dtot hbodyP
      refine ⟨R', fun z => !R' z, cw', kw', ⟨fun _ => rfl, p_outP, ct_oP, kt_oP, hspecP⟩, fun n => ?_⟩
      obtain ⟨w, hw, hxw⟩ := hdot n
      refine ⟨w, hw, fun x hx => ?_⟩
      have h1 := hxw x hx
      constructor
      · intro hLx
        obtain ⟨hPy, hPn⟩ := h1.1 hLx
        have hqt := (hq _).1 (by simpa [dotWitnessPacket, hcw0] using hPy)
        refine ⟨by simp [dotWitnessPacket, hcw0, R', unpackPairProof_pairProof, hx, hw, hqt],
          fun w' hw' hne => ?_⟩
        have hqf := (hq _).2 (by simpa [dotWitnessPacket, hcw0] using hPn w' hw' hne)
        simp [dotWitnessPacket, hcw0, R', unpackPairProof_pairProof, hx, hw', hqf]
      · intro hLx w' hw'
        have hqf := (hq _).2 (by simpa [dotWitnessPacket, hcw0] using h1.2 hLx w' hw')
        simp [dotWitnessPacket, hcw0, R', unpackPairProof_pairProof, hx, hw', hqf]
  · rintro ⟨P_yes, P_no, cw, kw, ⟨hdisj, hP⟩, hdot⟩
    refine ⟨P_yes, P_no, cw, kw, ?_, hdot⟩
    rcases inBM_P_Clocked_implies_inBM_prP hP with ⟨_, q, ctq, ktq, hq⟩
    refine ⟨fun z hz => by simp [hdisj z, hz.1] at hz, q, ctq, ktq, fun z => ⟨fun hz => (hq z).1 hz,
      fun hz => (hq z).2 (by simpa [hdisj z] using hz)⟩⟩

/-- `TR26-352` Proposition 6.1(1) for `OUP`: `∃_ou · prOUP = ∃_ou · OUP`. -/
theorem inBM_dotOExists_prOUP_eq_OUP_promise (L : Word → Bool) :
    InBM_DotOExists InBM_prOUP L ↔ InBM_DotOExists (LangClassAsPromise InBM_OUP) L := by
  constructor
  · rintro ⟨Q_yes, Q_no, cw, kw, ⟨hdisj, p, cw₂, kw₂, ct₂, kt₂, hpr⟩, hdot⟩
    by_cases hcw0 : cw = 0
    · refine ⟨L, fun z => !L z, 0, 0, ⟨fun _ => rfl, p, cw₂, kw₂, ct₂, kt₂, fun n => ?_⟩,
        fun n => ⟨[], by simp, fun x hx => ⟨fun hLx => ⟨by simp [dotWitnessPacket, hLx],
          fun w' hw' hne => absurd (List.eq_nil_of_length_eq_zero (by simpa using hw')) hne⟩,
          fun hLx w' _ => by simp [dotWitnessPacket, hLx]⟩⟩⟩
      obtain ⟨v, hv, hxv⟩ := hpr n
      refine ⟨v, hv, fun x hx => ?_⟩
      obtain ⟨w, hw, hxw⟩ := hdot n
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa [hcw0] using hw)
      subst hw0
      constructor
      · intro hLx
        have hq : Q_yes x = true := by simpa [dotWitnessPacket, hcw0] using ((hxw x hx).1 hLx).1
        exact (hxv x hx).1 hq
      · intro hLx v' hv'
        have hq : Q_no x = true := by simpa [dotWitnessPacket, hcw0] using (hxw x hx).2 hLx [] (by simp [hcw0])
        exact (hxv x hx).2 hq v' hv'
    · obtain ⟨p_out, ct_o, kt_o, hspec⟩ := sb_dotValid_OUP_helper p cw kw cw₂ kw₂ ct₂ kt₂
      let R (pkt : Word) : Bool :=
        match unpackPairProof pkt with
        | some (x, w) => decide (w.length = cw * (x.length + 1) ^ kw) && Q_yes pkt
        | none => false
      have hRO : InBM_OUP R := by
        refine ⟨p_out, cw₂, kw₂, ct_o, kt_o, fun N => ?_⟩
        obtain ⟨v, hv, hNv⟩ := hpr N
        refine ⟨v, hv, fun pkt hpkt => ?_⟩
        cases hup : unpackPairProof pkt with
        | none =>
            constructor
            · intro hR; simp [R, hup] at hR
            · intro _ v' _; simp [hspec, hup]
        | some pr =>
            rcases pr with ⟨x, w⟩
            by_cases hlen : w.length = cw * (x.length + 1) ^ kw
            · constructor
              · intro hR
                have hQy : Q_yes pkt = true := by simpa [R, hup, hlen] using hR
                obtain ⟨hT, hU⟩ := (hNv pkt hpkt).1 hQy
                have hv_bd : v.length ≤ cw₂ * (pkt.length + 1) ^ kw₂ := by simpa [hpkt] using hv
                exact ⟨by simp [hspec, hup, hlen, hv_bd, hT], fun v' hv' hne => by
                  have hv'_bd : v'.length ≤ cw₂ * (N + 1) ^ kw₂ := by simpa [hpkt] using hv'
                  simp [hspec, hup, hlen, hU v' hv'_bd hne]⟩
              · intro hR v' hv'
                have hQyf : Q_yes pkt = false := by simpa [R, hup, hlen] using hR
                have hpkt_eq : pkt = pairPacket x w := unpackPairProof_eq_pairPacket_local hup
                have hQno : Q_no pkt = true := by
                  obtain ⟨wn, hwn, hxw⟩ := hdot x.length
                  have h1 := hxw x rfl
                  cases hLx : L x
                  · simpa [dotWitnessPacket, hcw0, hpkt_eq] using h1.2 hLx w hlen
                  · by_cases hw_eq : w = wn
                    · exfalso
                      have := (h1.1 hLx).1
                      rw [← hw_eq] at this
                      simp [dotWitnessPacket, hcw0, ← hpkt_eq, hQyf] at this
                    · simpa [dotWitnessPacket, hcw0, hpkt_eq] using (h1.1 hLx).2 w hlen hw_eq
                have hv'_bd : v'.length ≤ cw₂ * (N + 1) ^ kw₂ := by simpa [hpkt] using hv'
                have hF := (hNv pkt hpkt).2 hQno v' hv'_bd
                simp [hspec, hup, hlen, hF]
            · constructor
              · intro hR; simp [R, hup, hlen] at hR
              · intro _ v' _; simp [hspec, hup, hlen]
      refine ⟨R, fun z => !R z, cw, kw, ⟨fun _ => rfl, hRO⟩, fun n => ?_⟩
      obtain ⟨w, hw, hxw⟩ := hdot n
      refine ⟨w, hw, fun x hx => ?_⟩
      have h1 := hxw x hx
      constructor
      · intro hLx
        obtain ⟨hQy, hQn⟩ := h1.1 hLx
        have hQy' : Q_yes (pairPacket x w) = true := by simpa [dotWitnessPacket, hcw0] using hQy
        refine ⟨by simp [dotWitnessPacket, hcw0, R, unpackPairProof_pairProof, hx, hw, hQy'],
          fun w' hw' hne => ?_⟩
        have hdis : Q_yes (pairPacket x w') = false := by
          cases hy : Q_yes (pairPacket x w')
          · rfl
          · exact absurd ⟨hy, by simpa [dotWitnessPacket, hcw0] using hQn w' hw' hne⟩ (hdisj _)
        simp [dotWitnessPacket, hcw0, R, unpackPairProof_pairProof, hx, hw', hdis]
      · intro hLx w' hw'
        have hdis : Q_yes (pairPacket x w') = false := by
          cases hy : Q_yes (pairPacket x w')
          · rfl
          · exact absurd ⟨hy, by simpa [dotWitnessPacket, hcw0] using h1.2 hLx w' hw'⟩ (hdisj _)
        simp [dotWitnessPacket, hcw0, R, unpackPairProof_pairProof, hx, hw', hdis]
  · rintro ⟨R, P_no, cw, kw, ⟨hdisj, p, cw₂, kw₂, ct₂, kt₂, hO⟩, hdot⟩
    refine ⟨R, P_no, cw, kw, ⟨fun q hq => by simp [hdisj q, hq.1] at hq,
      p, cw₂, kw₂, ct₂, kt₂, fun m => ?_⟩, hdot⟩
    obtain ⟨v, hv, hmv⟩ := hO m
    refine ⟨v, hv, fun q hq => ⟨fun hRq => (hmv q hq).1 hRq, fun hNq v' hv' => ?_⟩⟩
    exact (hmv q hq).2 (by simpa [hdisj q] using hNq) v' hv'

/-- `TR26-352` Proposition 6.1(1) for `co-OUP`: `∃_ou · co-prOUP = ∃_ou · co-OUP`. -/
theorem inBM_dotOExists_prCoOUP_eq_coOUP (L : Word → Bool) :
    InBM_DotOExists (PromiseClassCompl InBM_prOUP) L ↔
      InBM_DotOExists (LangClassAsPromise (fun R => InBM_OUP (fun x => !R x))) L := by
  constructor
  · rintro ⟨Q_yes, Q_no, cw, kw, ⟨hdisj, p, cw₂, kw₂, ct₂, kt₂, hpr⟩, hdot⟩
    by_cases hcw0 : cw = 0
    · refine ⟨L, fun z => !L z, 0, 0, ⟨fun _ => rfl, p, cw₂, kw₂, ct₂, kt₂, fun n => ?_⟩,
        fun n => ⟨[], by simp, fun x hx => ⟨fun hLx => ⟨by simp [dotWitnessPacket, hLx],
          fun w' hw' hne => absurd (List.eq_nil_of_length_eq_zero (by simpa using hw')) hne⟩,
          fun hLx w' _ => by simp [dotWitnessPacket, hLx]⟩⟩⟩
      obtain ⟨v, hv, hxv⟩ := hpr n
      refine ⟨v, hv, fun x hx => ?_⟩
      obtain ⟨w, hw, hxw⟩ := hdot n
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa [hcw0] using hw)
      subst hw0
      constructor
      · intro hLx
        have hLxF : L x = false := by simpa using hLx
        have hq : Q_no x = true := by simpa [dotWitnessPacket, hcw0] using (hxw x hx).2 hLxF [] (by simp [hcw0])
        exact (hxv x hx).1 hq
      · intro hLx v' hv'
        have hLxT : L x = true := by simpa using hLx
        have hq : Q_yes x = true := by simpa [dotWitnessPacket, hcw0] using ((hxw x hx).1 hLxT).1
        exact (hxv x hx).2 hq v' hv'
    · obtain ⟨p_out, ct_o, kt_o, hspec⟩ := sb_dotValid_OUP_helper p cw kw cw₂ kw₂ ct₂ kt₂
      let R_no (pkt : Word) : Bool :=
        match unpackPairProof pkt with
        | some (x, w) => decide (w.length = cw * (x.length + 1) ^ kw) && Q_no pkt
        | none => false
      have hRno : InBM_OUP R_no := by
        refine ⟨p_out, cw₂, kw₂, ct_o, kt_o, fun N => ?_⟩
        obtain ⟨v, hv, hNv⟩ := hpr N
        refine ⟨v, hv, fun pkt hpkt => ?_⟩
        cases hup : unpackPairProof pkt with
        | none => exact ⟨fun h => by simp [R_no, hup] at h, fun _ v' _ => by simp [hspec, hup]⟩
        | some pr =>
            rcases pr with ⟨x, w⟩
            by_cases hlen : w.length = cw * (x.length + 1) ^ kw
            · constructor
              · intro hR
                have hQn : Q_no pkt = true := by simpa [R_no, hup, hlen] using hR
                obtain ⟨hT, hU⟩ := (hNv pkt hpkt).1 hQn
                have hv_bd : v.length ≤ cw₂ * (pkt.length + 1) ^ kw₂ := by simpa [hpkt] using hv
                exact ⟨by simp [hspec, hup, hlen, hv_bd, hT], fun v' hv' hne => by
                  have hv'_bd : v'.length ≤ cw₂ * (N + 1) ^ kw₂ := by simpa [hpkt] using hv'
                  simp [hspec, hup, hlen, hU v' hv'_bd hne]⟩
              · intro hR v' hv'
                have hQnf : Q_no pkt = false := by simpa [R_no, hup, hlen] using hR
                have hQy : Q_yes pkt = true := by
                  have hpkt_eq : pkt = pairPacket x w := unpackPairProof_eq_pairPacket_local hup
                  obtain ⟨wn, hwn, hxw⟩ := hdot x.length
                  have h1 := hxw x rfl
                  cases hLx : L x
                  · exfalso
                    have := h1.2 hLx w hlen
                    simp [dotWitnessPacket, hcw0, ← hpkt_eq, hQnf] at this
                  · by_cases hw_eq : w = wn
                    · rw [hw_eq] at hpkt_eq; simpa [dotWitnessPacket, hcw0, hpkt_eq] using (h1.1 hLx).1
                    · exfalso
                      have := (h1.1 hLx).2 w hlen hw_eq
                      simp [dotWitnessPacket, hcw0, ← hpkt_eq, hQnf] at this
                have hv'_bd : v'.length ≤ cw₂ * (N + 1) ^ kw₂ := by simpa [hpkt] using hv'
                have hF := (hNv pkt hpkt).2 hQy v' hv'_bd
                simp [hspec, hup, hlen, hF]
            · exact ⟨fun h => by simp [R_no, hup, hlen] at h, fun _ v' _ => by simp [hspec, hup, hlen]⟩
      let R (pkt : Word) : Bool := !R_no pkt
      refine ⟨R, R_no, cw, kw, ⟨fun _ => by simp [R], by simpa [R] using hRno⟩, fun n => ?_⟩
      obtain ⟨w, hw, hxw⟩ := hdot n
      refine ⟨w, hw, fun x hx => ?_⟩
      have h1 := hxw x hx
      constructor
      · intro hLx
        obtain ⟨hQy, hQn⟩ := h1.1 hLx
        have hdis : Q_no (pairPacket x w) = false := by
          cases hn : Q_no (pairPacket x w)
          · rfl
          · exact absurd ⟨hn, by simpa [dotWitnessPacket, hcw0] using hQy⟩ (hdisj _)
        refine ⟨by simp [dotWitnessPacket, hcw0, R, R_no, unpackPairProof_pairProof, hx, hw, hdis],
          fun w' hw' hne => ?_⟩
        simp [dotWitnessPacket, hcw0, R_no, unpackPairProof_pairProof, hx, hw',
          by simpa [dotWitnessPacket, hcw0] using hQn w' hw' hne]
      · intro hLx w' hw'
        simp [dotWitnessPacket, hcw0, R_no, unpackPairProof_pairProof, hx, hw',
          by simpa [dotWitnessPacket, hcw0] using h1.2 hLx w' hw']
  · rintro ⟨R, P_no, cw, kw, ⟨hdisj, p, cw₂, kw₂, ct₂, kt₂, hO⟩, hdot⟩
    refine ⟨R, P_no, cw, kw, ⟨fun q hq => by simp [hdisj q] at hq,
      p, cw₂, kw₂, ct₂, kt₂, fun m => ?_⟩, hdot⟩
    obtain ⟨v, hv, hmv⟩ := hO m
    refine ⟨v, hv, fun q hq => ⟨fun hNq => (hmv q hq).1 (by simpa [hdisj q] using hNq),
      fun hRq v' hv' => (hmv q hq).2 (by simp [hRq]) v' hv'⟩⟩

/-- `TR26-352` Proposition 6.1(2): `∃_ou · OUP = OUP` (and `∃_ou · prOUP = OUP`). -/
theorem inBM_dotOExists_OUP_eq_OUP (L : Word → Bool) :
    InBM_DotOExists (LangClassAsPromise InBM_OUP) L ↔ InBM_OUP L := by
  constructor
  · rintro ⟨R, P_no, cw₁, kw₁, ⟨hdisj, p₂, cw₂, kw₂, ct₂, kt₂, hO₂⟩, hdot⟩
    by_cases hcw0 : cw₁ = 0
    · refine ⟨p₂, cw₂, kw₂, ct₂, kt₂, fun n => ?_⟩
      obtain ⟨v, hv, hnv⟩ := hO₂ n
      refine ⟨v, hv, fun x hx => ?_⟩
      obtain ⟨w, hw, hxw⟩ := hdot n
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa [hcw0] using hw)
      subst hw0
      constructor
      · intro hLx
        have hRx : R x = true := by simpa [dotWitnessPacket, hcw0] using ((hxw x hx).1 hLx).1
        exact (hnv x hx).1 hRx
      · intro hLx v' hv'
        have hPx : P_no x = true := by simpa [dotWitnessPacket, hcw0] using (hxw x hx).2 hLx [] (by simp [hcw0])
        have hRxF : R x = false := by
          cases hRx : R x
          · rfl
          · simp [hdisj x, hRx] at hPx
        exact (hnv x hx).2 hRxF v' hv'
    · let rX : Fin 29 := ⟨12, by omega⟩
      let rW : Fin 29 := ⟨13, by omega⟩
      let rU : Fin 29 := ⟨14, by omega⟩
      let rV : Fin 29 := ⟨15, by omega⟩
      let rPkt : Fin 29 := ⟨16, by omega⟩
      let rArg : Fin 29 := ⟨17, by omega⟩
      let rO1 : Fin 29 := ⟨18, by omega⟩
      let rO2 : Fin 29 := ⟨19, by omega⟩
      let rBa : Fin 29 := ⟨20, by omega⟩
      let rPw : Fin 29 := ⟨21, by omega⟩
      let rS1 : Fin 29 := ⟨22, by omega⟩
      let rS2 : Fin 29 := ⟨23, by omega⟩
      let rCopy : Fin 29 := ⟨24, by omega⟩
      let body : StackBlock 29 2 :=
        sbSeq1 (sbCopyWord 29 rW rCopy rS1)
          (sbSeq2 (sbUnpackPairTotal 29 rCopy rU rV rS1)
            (sbSeq2 (sbCheckPolyLen false 29 cw₁ kw₁ rX rU rO1 rO2 rBa rPw rS1 rS2)
              (sbSeq1 (sbPackPair 29 rX rU rPkt rS1)
                (sbSeq2 (sbCheckPolyLen true 29 cw₂ kw₂ rPkt rV rO1 rO2 rBa rPw rS1 rS2)
                  (sbSeq2 (sbCallPairBM p₂ ct₂ kt₂ 17 rPkt rV rArg rS1) (sbRet 1) (sbRet 0))
                  (sbRet 0)))
              (sbRet 0))
            (sbRet 0))
      have hcun := sb_unpackPairTotal (k := 29) (pkt := rCopy) (rU := rU) (rV := rV) (rScr := rS1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨CL1, DL1, hCL1⟩ := sb_checkPolyLen false 29 cw₁ kw₁
        (rX := rX) (rW := rU) (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw)
        (rScr1 := rS1) (rScr2 := rS2) (by decide)
      obtain ⟨CL2, DL2, hCL2⟩ := sb_checkPolyLen true 29 cw₂ kw₂
        (rX := rPkt) (rW := rV) (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw)
        (rScr1 := rS1) (rScr2 := rS2) (by decide)
      obtain ⟨CB, DB, hCB⟩ := sb_callPairBM p₂ ct₂ kt₂ 17
        (rA := rPkt) (rB := rV) (rArg := rArg) (rScr := rS1) (by decide) (by decide)
      let fn (x w : Word) : Bool :=
        match unpackPairProof w with
        | some (u, v) =>
            let pkt := pairPacket x u
            decide (u.length = cw₁ * (x.length + 1) ^ kw₁) &&
            decide (v.length ≤ cw₂ * (pkt.length + 1) ^ kw₂) &&
            decide (BinaryMachine.evaluate p₂ (pairPacket pkt v)
              (bmClock ct₂ kt₂ (pairPacket pkt v)) = some true)
        | none => false
      let Dtot := max (max DL1 DL2) (max DB 1)
      let Ctot := CL1 + CL2 * 4 ^ DL2 + CB * 4 ^ DB + 60
      have hbody : ∀ x w : Word, ∃ st',
          SB body (fun i : Fin 29 => if i.val = 12 then x else if i.val = 13 then w else [])
            (if fn x w then 1 else 0) st' (Ctot * (x.length + w.length + 2) ^ Dtot) := by
        intro x w
        let st0 : SBState 29 := fun i => if i.val = 12 then x else if i.val = 13 then w else []
        have ecp := sb_copyWord (by decide : rW ≠ rCopy) (by decide : rW ≠ rS1)
          (by decide : rCopy ≠ rS1) st0 (by simp [st0, rS1])
        let st1 := sbUpd st0 rCopy (w ++ [])
        have hst1_eq : sbUpd st0 rCopy (st0 rW ++ st0 rCopy) = st1 := by simp [st1, st0, rW, rCopy]
        rw [hst1_eq] at ecp
        have hst1_cp : st1 rCopy = w := by simp [st1]
        obtain ⟨st2, eu, hsome, _⟩ := hcun st1 (by simp [st1, st0, rU, rCopy])
          (by simp [st1, st0, rV, rCopy]) (by simp [st1, st0, rS1, rCopy])
        let m := x.length + w.length + 2
        have hm : 1 ≤ m := by dsimp [m]; omega
        have h1D : 1 ≤ m ^ Dtot := Nat.one_le_pow _ _ hm
        have hmD : m ≤ m ^ Dtot := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ Dtot by dsimp [Dtot]; omega)
        have h60 : 60 * m ≤ 60 * m ^ Dtot := Nat.mul_le_mul_left 60 hmD
        have hst0W : st0 rW = w := rfl
        have hC_eq : Ctot * m ^ Dtot = CL1 * m ^ Dtot + CL2 * 4 ^ DL2 * m ^ Dtot +
            CB * 4 ^ DB * m ^ Dtot + 60 * m ^ Dtot := by dsimp [Ctot]; ring
        cases hup : unpackPairProof w with
        | none =>
            rw [hst1_cp, hup] at eu
            have hf : fn x w = false := by simp [fn, hup]
            rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_1 eu (sb_ret (0 : Fin 2) st2)))
              (by rw [hC_eq, hst0W]; omega)⟩
        | some pr =>
            rcases pr with ⟨u, v⟩
            rw [hst1_cp, hup] at eu
            have hst2 := hsome u v (by simpa [hst1_cp] using hup)
            have hlen := unpackPairProof_lengths_local hup
            have hm2 : ∀ r : Fin 29, r ≠ rCopy → r ≠ rU → r ≠ rV → st2 r = st1 r := fun r h1 h2 h3 => by
              rw [hst2, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_ne _ h1]
            have hr_emp : ∀ r : Fin 29, 16 ≤ r.val → r.val ≤ 23 → st2 r = [] := fun r h1 h2 => by
              rw [hm2 r (fun h => by subst h; dsimp [rCopy] at h2; omega)
                (fun h => by subst h; dsimp [rU] at h1; omega) (fun h => by subst h; dsimp [rV] at h1; omega)]
              dsimp [st1]; rw [sbUpd_ne _ (fun h => by subst h; dsimp [rCopy] at h2; omega)]
              dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
            have hrX2 : st2 rX = x := by
              rw [hm2 rX (by decide) (by decide) (by decide)]
              dsimp [st1]; rw [sbUpd_ne _ (by decide : rX ≠ rCopy)]; simp [st0, rX]
            have hrU2 : st2 rU = u := by rw [hst2]; simp [sbUpd, rU, rV]
            have hrV2 : st2 rV = v := by rw [hst2]; simp [sbUpd]
            have eL1 := hCL1 st2 (hr_emp rO1 (by decide) (by decide)) (hr_emp rO2 (by decide) (by decide))
              (hr_emp rBa (by decide) (by decide)) (hr_emp rPw (by decide) (by decide))
              (hr_emp rS1 (by decide) (by decide)) (hr_emp rS2 (by decide) (by decide))
            rw [hrX2, hrU2] at eL1
            simp only [Bool.false_eq_true, ↓reduceIte] at eL1
            have hxu_m : x.length + u.length + 2 ≤ m := by dsimp [m]; omega
            have bL1 : CL1 * (x.length + u.length + 2) ^ DL1 ≤ CL1 * m ^ Dtot :=
              Nat.mul_le_mul_left CL1 (le_trans (Nat.pow_le_pow_left hxu_m DL1)
                (Nat.pow_le_pow_right hm (le_trans (le_max_left _ _) (le_max_left _ _))))
            cases hb1 : decide (u.length = cw₁ * (x.length + 1) ^ kw₁) with
            | false =>
                simp only [hb1, Bool.false_eq_true, ↓reduceIte] at eL1
                have hf : fn x w = false := by simp [fn, hup, hb1]
                rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_1 eL1
                  (sb_ret (0 : Fin 2) st2)))) (by rw [hC_eq, hst0W]; omega)⟩
            | true =>
                simp only [hb1, ↓reduceIte] at eL1
                have epk := sb_packPair (k := 29) (by decide : rX ≠ rPkt) (by decide : rX ≠ rS1)
                  (by decide : rU ≠ rPkt) (by decide : rU ≠ rS1) (by decide : rPkt ≠ rS1)
                  st2 (hr_emp rS1 (by decide) (by decide))
                rw [hrX2, hrU2] at epk
                let st3 := sbUpd st2 rPkt (pairPacket x u ++ [])
                have hst3_eq : sbUpd st2 rPkt (pairProof x u ++ st2 rPkt) = st3 := by
                  simp [st3, pairPacket, hr_emp rPkt (by decide) (by decide)]
                rw [hst3_eq] at epk
                have hcl3 : ∀ r : Fin 29, r.val < 12 → st3 r = [] := fun r hr => by
                  rw [show st3 r = st2 r from sbUpd_ne _ (fun h => by subst h; dsimp [rPkt] at hr; omega) _,
                    hm2 r (fun h => by subst h; dsimp [rCopy] at hr; omega)
                      (fun h => by subst h; dsimp [rU] at hr; omega) (fun h => by subst h; dsimp [rV] at hr; omega)]
                  dsimp [st1]; rw [sbUpd_ne _ (fun h => by subst h; dsimp [rCopy] at hr; omega)]
                  dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
                have hr3_emp : ∀ r : Fin 29, 17 ≤ r.val → r.val ≤ 23 → st3 r = [] := fun r h1 h2 => by
                  rw [show st3 r = st2 r from sbUpd_ne _ (fun h => by subst h; dsimp [rPkt] at h1; omega) _]
                  exact hr_emp r (by omega) h2
                have hrP3 : st3 rPkt = pairPacket x u := by simp [st3]
                have hrV3 : st3 rV = v := by
                  dsimp [st3]; rw [sbUpd_ne _ (by decide : rV ≠ rPkt)]; exact hrV2
                have eL2 := hCL2 st3 (hr3_emp rO1 (by decide) (by decide)) (hr3_emp rO2 (by decide) (by decide))
                  (hr3_emp rBa (by decide) (by decide)) (hr3_emp rPw (by decide) (by decide))
                  (hr3_emp rS1 (by decide) (by decide)) (hr3_emp rS2 (by decide) (by decide))
                have eB := hCB st3 hcl3 (hr3_emp rArg (by decide) (by decide)) (hr3_emp rS1 (by decide) (by decide))
                rw [hrP3, hrV3] at eL2 eB
                simp only [↓reduceIte] at eL2
                have hpv_4m : (pairPacket x u).length + v.length + 2 ≤ 4 * m := by
                  rw [pairPacket_length]; dsimp [m]; omega
                have bL2 : CL2 * ((pairPacket x u).length + v.length + 2) ^ DL2 ≤ CL2 * 4 ^ DL2 * m ^ Dtot := by
                  have hp1 := Nat.pow_le_pow_left hpv_4m DL2
                  rw [Nat.mul_pow] at hp1
                  have hD2 : DL2 ≤ Dtot := by dsimp [Dtot]; omega
                  have hp2 := Nat.mul_le_mul_left CL2 (le_trans hp1
                    (Nat.mul_le_mul_left (4 ^ DL2) (Nat.pow_le_pow_right hm hD2)))
                  simpa [Nat.mul_assoc] using hp2
                have bB : CB * ((pairPacket x u).length + v.length + 2) ^ DB ≤ CB * 4 ^ DB * m ^ Dtot := by
                  have hp1 := Nat.pow_le_pow_left hpv_4m DB
                  rw [Nat.mul_pow] at hp1
                  have hDB : DB ≤ Dtot := by dsimp [Dtot]; omega
                  have hp2 := Nat.mul_le_mul_left CB (le_trans hp1
                    (Nat.mul_le_mul_left (4 ^ DB) (Nat.pow_le_pow_right hm hDB)))
                  simpa [Nat.mul_assoc] using hp2
                cases hb2 : decide (v.length ≤ cw₂ * ((pairPacket x u).length + 1) ^ kw₂) with
                | false =>
                    simp only [hb2, Bool.false_eq_true, ↓reduceIte] at eL2
                    have hf : fn x w = false := by
                      dsimp only [fn]; simp only [hup]; rw [hb1, hb2]; simp
                    rw [hf]; exact ⟨st3, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL1
                      (sb_seq1 epk (sb_seq2_1 eL2 (sb_ret (0 : Fin 2) st3))))))
                      (by rw [hC_eq, hst0W]; omega)⟩
                | true =>
                    simp only [hb2, ↓reduceIte] at eL2
                    cases hbb : decide (BinaryMachine.evaluate p₂ (pairPacket (pairPacket x u) v)
                        (bmClock ct₂ kt₂ (pairPacket (pairPacket x u) v)) = some true) with
                    | false =>
                        simp only [hbb, Bool.false_eq_true, ↓reduceIte] at eB
                        have hf : fn x w = false := by
                          dsimp only [fn]; simp only [hup]; rw [hb1, hb2, hbb]; simp
                        rw [hf]; exact ⟨st3, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL1
                          (sb_seq1 epk (sb_seq2_0 eL2 (sb_seq2_1 eB (sb_ret (0 : Fin 2) st3)))))))
                          (by rw [hC_eq, hst0W]; omega)⟩
                    | true =>
                        simp only [hbb, ↓reduceIte] at eB
                        have ht : fn x w = true := by
                          dsimp only [fn]; simp only [hup]; rw [hb1, hb2, hbb]; simp
                        rw [ht]; exact ⟨st3, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL1
                          (sb_seq1 epk (sb_seq2_0 eL2 (sb_seq2_0 eB (sb_ret (1 : Fin 2) st3)))))))
                          (by rw [hC_eq, hst0W]; omega)⟩
      obtain ⟨p_out, ct_o, kt_o, hspec⟩ := sbCompilePairDecider 14 body fn Ctot Dtot hbody
      let K1 := max kw₁ 1
      let cw_tot := 2 * cw₁ + cw₂ * (cw₁ + 2) ^ kw₂ + 1
      let kw_tot := max K1 (K1 * kw₂)
      refine ⟨p_out, cw_tot, kw_tot, ct_o, kt_o, fun n => ?_⟩
      obtain ⟨u, hu, hxu⟩ := hdot n
      let N := 2 * n + cw₁ * (n + 1) ^ kw₁ + 1
      obtain ⟨v, hv, hNv⟩ := hO₂ N
      have h1_kw : 1 ≤ (n + 1) ^ kw_tot := Nat.one_le_pow _ _ (by omega)
      have h1_K1 : 1 ≤ (n + 1) ^ K1 := Nat.one_le_pow _ _ (by omega)
      have hn_K1 : n + 1 ≤ (n + 1) ^ K1 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (le_max_right kw₁ 1)
      have hkw1_K1 : (n + 1) ^ kw₁ ≤ (n + 1) ^ K1 :=
        Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (le_max_left _ _)
      have hN_le : N + 1 ≤ (cw₁ + 2) * (n + 1) ^ K1 := by
        dsimp [N]; rw [Nat.add_mul]
        have := Nat.mul_le_mul_left cw₁ hkw1_K1
        omega
      have hv_bd : v.length ≤ cw₂ * (cw₁ + 2) ^ kw₂ * (n + 1) ^ kw_tot := by
        have hp1 := Nat.pow_le_pow_left hN_le kw₂
        rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
        have hp2 := Nat.mul_le_mul_left cw₂ (le_trans hp1 (Nat.mul_le_mul_left ((cw₁ + 2) ^ kw₂)
          (Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (le_max_right K1 (K1 * kw₂)))))
        exact le_trans hv (by simpa [Nat.mul_assoc] using hp2)
      have hu_bd : u.length ≤ cw₁ * (n + 1) ^ kw_tot :=
        le_trans (le_of_eq hu) (Nat.mul_le_mul_left cw₁
          (Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (le_trans (le_max_left kw₁ 1) (le_max_left K1 _))))
      have hpack_len : (pairPacket u v).length ≤ cw_tot * (n + 1) ^ kw_tot := by
        rw [pairPacket_length]
        calc 2 * u.length + v.length + 1
          _ ≤ 2 * (cw₁ * (n + 1) ^ kw_tot) + cw₂ * (cw₁ + 2) ^ kw₂ * (n + 1) ^ kw_tot +
              (n + 1) ^ kw_tot := by omega
          _ = cw_tot * (n + 1) ^ kw_tot := by dsimp [cw_tot]; ring
      refine ⟨pairPacket u v, hpack_len, fun x hx => ?_⟩
      have h1 := hxu x hx
      have hN_pkt : (pairPacket x u).length = N := by
        rw [pairPacket_length, hx, hu]
      constructor
      · intro hLx
        obtain ⟨hRx, hRn⟩ := h1.1 hLx
        obtain ⟨hT, hU⟩ := (hNv (pairPacket x u) hN_pkt).1
          (by simpa [dotWitnessPacket, hcw0] using hRx)
        have hv_raw : v.length ≤ cw₂ * ((pairPacket x u).length + 1) ^ kw₂ := by
          simpa [hN_pkt] using hv
        have hu_len : u.length = cw₁ * (x.length + 1) ^ kw₁ := by rw [hu, hx]
        refine ⟨by simp only [hspec, fn, unpackPairProof_pairProof, hu_len, hv_raw, hT,
            decide_true, Bool.true_and],
          fun w' hw' hne => ?_⟩
        cases hupw : unpackPairProof w' with
        | none => simp [hspec, fn, hupw]
        | some pr =>
            rcases pr with ⟨u', v'⟩
            by_cases hu'_len : u'.length = cw₁ * (x.length + 1) ^ kw₁
            · have hN' : (pairPacket x u').length = N := by
                rw [pairPacket_length, hu'_len, hx]
              by_cases hv'_len : v'.length ≤ cw₂ * ((pairPacket x u').length + 1) ^ kw₂
              · by_cases hu_eq : u' = u
                · have hv_ne : v' ≠ v := fun hve => hne (by
                    have hweq := unpackPairProof_eq_pairPacket_local hupw
                    rw [hu_eq, hve] at hweq; exact hweq)
                  have hF := hU v' (by simpa [hN_pkt, hN'] using hv'_len) hv_ne
                  simp [hspec, fn, hupw, hu_eq, hF]
                · have hPx : P_no (pairPacket x u') = true := by
                    simpa [dotWitnessPacket, hcw0] using hRn u' (by simpa [hx] using hu'_len) hu_eq
                  have hRxF : R (pairPacket x u') = false := by
                    cases hr : R (pairPacket x u')
                    · rfl
                    · simp [hdisj _, hr] at hPx
                  have hF := (hNv (pairPacket x u') hN').2 hRxF v' (by simpa [hN', hN_pkt] using hv'_len)
                  simp [hspec, fn, hupw, hF]
              · rw [pairPacket_length] at hv'_len
                simp [hspec, fn, hupw, hv'_len]
            · simp [hspec, fn, hupw, hu'_len]
      · intro hLx w' hw'
        cases hupw : unpackPairProof w' with
        | none => simp [hspec, fn, hupw]
        | some pr =>
            rcases pr with ⟨u', v'⟩
            by_cases hu'_len : u'.length = cw₁ * (x.length + 1) ^ kw₁
            · have hN' : (pairPacket x u').length = N := by
                rw [pairPacket_length, hu'_len, hx]
              by_cases hv'_len : v'.length ≤ cw₂ * ((pairPacket x u').length + 1) ^ kw₂
              · have hPx : P_no (pairPacket x u') = true := by
                  simpa [dotWitnessPacket, hcw0] using h1.2 hLx u' (by simpa [hx] using hu'_len)
                have hRxF : R (pairPacket x u') = false := by
                  cases hr : R (pairPacket x u')
                  · rfl
                  · simp [hdisj _, hr] at hPx
                have hF := (hNv (pairPacket x u') hN').2 hRxF v' (by simpa [hN', hN_pkt] using hv'_len)
                simp [hspec, fn, hupw, hF]
              · rw [pairPacket_length] at hv'_len
                simp [hspec, fn, hupw, hv'_len]
            · simp [hspec, fn, hupw, hu'_len]
  · intro h
    refine ⟨L, fun z => !L z, 0, 0, ⟨fun _ => rfl, h⟩, fun n => ⟨[], by simp, fun x hx =>
      ⟨fun hLx => ⟨by simp [dotWitnessPacket, hLx],
        fun w' hw' hne => absurd (List.eq_nil_of_length_eq_zero (by simpa using hw')) hne⟩,
       fun hLx _ _ => by simp [dotWitnessPacket, hLx]⟩⟩⟩

/-- Canonical alternative word of the same length: `1^{|w|}` if `w = 0^{|w|}`, else `0^{|w|}`. -/
def altSameLenWord (w : Word) : Word :=
  if w = List.replicate w.length false then List.replicate w.length true
  else List.replicate w.length false

private theorem altSameLenWord_length (w : Word) : (altSameLenWord w).length = w.length := by
  unfold altSameLenWord; split_ifs <;> simp

private theorem altSameLenWord_ne {w : Word} (hw : 0 < w.length) : altSameLenWord w ≠ w := by
  unfold altSameLenWord
  split_ifs with heq
  · intro h
    cases n_eq : w.length with
    | zero => omega
    | succ m =>
        have hhd := congrArg List.head? h
        have hhd' := congrArg List.head? heq
        rw [n_eq, List.replicate_succ] at hhd hhd'
        rw [hhd'] at hhd
        simp at hhd
  · exact Ne.symm heq

/-- Computes `altSameLenWord (st rW)` into empty `rOut`, preserving `rW` and leaving `rScr = []`. -/
def sbAltWord (k : Nat) (rW rOut rScr : Fin k) : StackBlock k 1 :=
  let chkZeros : StackBlock k 2 :=
    sbSeq1 (.push rOut false)
      (sbSeq1 (.loop (sbIfPop rScr (sbRet 0) (sbRet 1)
          (sbSeq1 (sbClear k rOut) (sbSeq1 (sbClear k rScr) (sbRet 0)))))
        (sbIfPop rOut (sbRet 1) (sbRet 0) (sbRet 0)))
  sbSeq1 (sbCopyWord k rW rScr rOut)
    (sbSeq2 chkZeros (sbPushLenOnes k rW rOut rScr) (sbPushLenZeros k rW rOut rScr))

/-- `SB` specification for `sbAltWord`. -/
theorem sb_altWord {k : Nat} {rW rOut rScr : Fin k}
    (h12 : rW ≠ rOut) (h13 : rW ≠ rScr) (h23 : rOut ≠ rScr)
    (st : SBState k) (ho : st rOut = []) (hs : st rScr = []) :
    SB (sbAltWord k rW rOut rScr) st 0 (sbUpd st rOut (altSameLenWord (st rW)))
      (25 * (st rW).length + 25) := by
  let loopBlk : StackBlock k 1 :=
    .loop (sbIfPop rScr (sbRet 0) (sbRet 1)
      (sbSeq1 (sbClear k rOut) (sbSeq1 (sbClear k rScr) (sbRet 0))))
  let chkZeros : StackBlock k 2 :=
    sbSeq1 (.push rOut false)
      (sbSeq1 loopBlk (sbIfPop rOut (sbRet 1) (sbRet 0) (sbRet 0)))
  have ecp := sb_copyWord h13 h12 h23.symm st ho
  let s1 := sbUpd st rScr (st rW ++ st rScr)
  have hs1_scr : s1 rScr = st rW := by simp [s1, hs]
  have hs1_out : s1 rOut = [] := by simp [s1, h23.symm, ho]
  have hloop : ∀ (l : Word) (sa : SBState k), sa rScr = l → sa rOut = [false] →
      SB loopBlk sa 0
        (sbUpd (sbUpd sa rScr []) rOut (if decide (l = List.replicate l.length false) then [false] else []))
        (5 * l.length + 4) := by
    intro l
    induction l with
    | nil =>
        intro sa hsa hout
        have heq : sbUpd (sbUpd sa rScr []) rOut [false] = sa := by
          funext i
          by_cases hi1 : i = rOut; · subst hi1; simp [sbUpd, hout]
          by_cases hi2 : i = rScr; · subst hi2; simp [sbUpd, hi1, hsa]
          simp [sbUpd, hi1, hi2]
        simp only [List.length_nil, List.replicate_zero, decide_true, ↓reduceIte]
        rw [heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hsa (sb_ret (0 : Fin 2) sa))) (by simp)
    | cons b t ih =>
        intro sa hsa hout
        cases b
        · have ih' := ih (sbUpd sa rScr t) (by simp) (by simp [sbUpd, h23, hout])
          have hupd : sbUpd (sbUpd (sbUpd sa rScr t) rScr []) rOut
              (if decide (t = List.replicate t.length false) then [false] else []) =
              sbUpd (sbUpd sa rScr []) rOut
                (if decide (t = List.replicate t.length false) then [false] else []) := by
            funext i; by_cases hi1 : i = rOut <;> by_cases hi2 : i = rScr <;> simp [sbUpd, hi1, hi2]
          rw [hupd] at ih'
          have hdec : decide (false :: t = List.replicate (false :: t).length false) =
              decide (t = List.replicate t.length false) := by
            simp [List.length_cons, List.replicate_succ]
          rw [hdec]
          exact sb_weaken (sb_loop_step (sb_ifPop_false hsa (sb_ret (1 : Fin 2) (sbUpd sa rScr t))) ih')
            (by simp [List.length_cons]; omega)
        · have hne : decide (true :: t = List.replicate (true :: t).length false) = false := by
            simp [List.length_cons, List.replicate_succ]
          rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
          have ecl1 := sb_clear rOut (sbUpd sa rScr t)
          let sa1 := sbUpd (sbUpd sa rScr t) rOut []
          have ecl2 := sb_clear rScr sa1
          have hupd : sbUpd sa1 rScr [] = sbUpd (sbUpd sa rScr []) rOut [] := by
            funext i; by_cases hi1 : i = rOut <;> by_cases hi2 : i = rScr <;> simp [sa1, sbUpd, hi1, hi2]
          rw [hupd] at ecl2
          have hsa1_out : (sbUpd sa rScr t rOut).length = 1 := by
            rw [sbUpd_ne _ h23, hout]; simp
          have hsa1_scr : (sa1 rScr).length = t.length := by
            dsimp [sa1]; rw [sbUpd_ne _ h23.symm]; simp
          exact sb_weaken (sb_loop_exit (sb_ifPop_true hsa
            (sb_seq1 ecl1 (sb_seq1 ecl2 (sb_ret (0 : Fin 2) (sbUpd (sbUpd sa rScr []) rOut []))))))
            (by simp only [List.length_cons]; omega)
  have epush0 := sb_push rOut false s1
  let s1p := sbUpd s1 rOut [false]
  have hs1p_eq : sbUpd s1 rOut (false :: s1 rOut) = s1p := by simp [s1p, hs1_out]
  rw [hs1p_eq] at epush0
  have eloop := hloop (st rW) s1p (by simp [s1p, hs1_scr, h23]) (by simp [s1p])
  let s2 := sbUpd (sbUpd s1p rScr []) rOut
    (if decide (st rW = List.replicate (st rW).length false) then [false] else [])
  have hs2_eq : s2 = sbUpd st rOut
      (if decide (st rW = List.replicate (st rW).length false) then [false] else []) := by
    funext i; by_cases hi1 : i = rOut <;> by_cases hi2 : i = rScr <;>
      simp [s2, s1p, s1, sbUpd, hi1, hi2, hs, h23.symm]
  change SB loopBlk s1p 0 s2 _ at eloop
  rw [hs2_eq] at eloop
  cases hdec : decide (st rW = List.replicate (st rW).length false) with
  | true =>
      simp only [hdec, ↓reduceIte] at eloop
      have heq : st rW = List.replicate (st rW).length false := of_decide_eq_true hdec
      have eif := sb_ifPop_false (B0 := sbRet 1) (Bf := sbRet 0) (Bt := sbRet 0)
        (by simp [sbUpd] : sbUpd st rOut [false] rOut = false :: [])
        (sb_ret (0 : Fin 2) (sbUpd (sbUpd st rOut [false]) rOut []))
      have hclr : sbUpd (sbUpd st rOut [false]) rOut [] = st := by
        funext i; by_cases hi : i = rOut <;> simp [sbUpd, hi, ho]
      rw [hclr] at eif
      have ech : SB chkZeros s1 0 st (5 * (st rW).length + 7) :=
        sb_weaken (sb_seq1 epush0 (sb_seq1 eloop eif)) (by omega)
      have epo := sb_pushLenOnes h12 h13 h23 st hs
      have halt : altSameLenWord (st rW) = List.replicate (st rW).length true := by
        unfold altSameLenWord; split_ifs with h
        · rfl
        · exact absurd heq h
      have hst_out : List.replicate (st rW).length true ++ st rOut = altSameLenWord (st rW) := by
        rw [ho, List.append_nil, halt]
      rw [hst_out] at epo
      exact sb_weaken (sb_seq1 ecp (sb_seq2_0 ech epo)) (by omega)
  | false =>
      simp only [hdec, Bool.false_eq_true, ↓reduceIte] at eloop
      have hne : st rW ≠ List.replicate (st rW).length false := of_decide_eq_false hdec
      have eif := sb_ifPop_empty (B0 := sbRet 1) (Bf := sbRet 0) (Bt := sbRet 0)
        (by simp [sbUpd] : sbUpd st rOut [] rOut = []) (sb_ret (1 : Fin 2) (sbUpd st rOut []))
      have hclr : sbUpd st rOut [] = st := by
        funext i; by_cases hi : i = rOut <;> simp [sbUpd, hi, ho]
      rw [hclr] at eloop eif
      have ech : SB chkZeros s1 1 st (5 * (st rW).length + 7) :=
        sb_weaken (sb_seq1 epush0 (sb_seq1 eloop eif)) (by omega)
      have epz := sb_pushLenZeros h12 h13 h23 st hs
      have halt : altSameLenWord (st rW) = List.replicate (st rW).length false := by
        unfold altSameLenWord; split_ifs with h
        · exact absurd h hne
        · rfl
      have hst_out : List.replicate (st rW).length false ++ st rOut = altSameLenWord (st rW) := by
        rw [ho, List.append_nil, halt]
      rw [hst_out] at epz
      exact sb_weaken (sb_seq1 ecp (sb_seq2_1 ech epz)) (by omega)

/-- `TR26-352` Theorem 6.2: `∃_ou · co-OUP = OUP ∪ co-OUP`. -/
theorem inBM_dotOExists_coOUP_eq_union (L : Word → Bool) :
    InBM_DotOExists (LangClassAsPromise (fun R => InBM_OUP (fun z => !R z))) L ↔
      (InBM_OUP L ∨ InBM_OUP (fun z => !L z)) := by
  constructor
  · rintro ⟨R, P_no, cw, kw, ⟨hdisj, p, cw₂, kw₂, ct₂, kt₂, hO⟩, hdot⟩
    by_cases hcw0 : cw = 0
    · right
      refine ⟨p, cw₂, kw₂, ct₂, kt₂, fun n => ?_⟩
      obtain ⟨v, hv, hnv⟩ := hO n
      refine ⟨v, hv, fun x hx => ?_⟩
      obtain ⟨w, hw, hxw⟩ := hdot n
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by simpa [hcw0] using hw)
      subst hw0
      have h1 := hxw x hx
      constructor
      · intro hLxF
        have hLx : L x = false := by simpa using hLxF
        have hP := h1.2 hLx [] (by simp [hcw0])
        have hRf : R x = false := by
          simpa [dotWitnessPacket, hcw0, hdisj x] using hP
        exact (hnv x hx).1 (by simp [hRf])
      · intro hLxT v' hv'
        have hLx : L x = true := by simpa using hLxT
        have hRt : R x = true := by simpa [dotWitnessPacket, hcw0] using (h1.1 hLx).1
        exact (hnv x hx).2 (by simp [hRt]) v' hv'
    · left
      let rX : Fin 26 := ⟨12, by omega⟩
      let rW : Fin 26 := ⟨13, by omega⟩
      let rU : Fin 26 := ⟨14, by omega⟩
      let rV : Fin 26 := ⟨15, by omega⟩
      let rAlt : Fin 26 := ⟨16, by omega⟩
      let rPkt : Fin 26 := ⟨17, by omega⟩
      let rArg : Fin 26 := ⟨18, by omega⟩
      let rO1 : Fin 26 := ⟨19, by omega⟩
      let rO2 : Fin 26 := ⟨20, by omega⟩
      let rBa : Fin 26 := ⟨21, by omega⟩
      let rPw : Fin 26 := ⟨22, by omega⟩
      let rS1 : Fin 26 := ⟨23, by omega⟩
      let rS2 : Fin 26 := ⟨24, by omega⟩
      let rCopy : Fin 26 := ⟨25, by omega⟩
      let body : StackBlock 26 2 :=
        sbSeq1 (sbCopyWord 26 rW rCopy rS1)
          (sbSeq2 (sbUnpackPairTotal 26 rCopy rU rV rS1)
            (sbSeq2 (sbCheckPolyLen false 26 cw kw rX rU rO1 rO2 rBa rPw rS1 rS2)
              (sbSeq1 (sbAltWord 26 rU rAlt rS1)
                (sbSeq1 (sbPackPair 26 rX rU rPkt rS1)
                  (sbSeq2 (sbCheckPolyLen true 26 cw₂ kw₂ rPkt rV rO1 rO2 rBa rPw rS1 rS2)
                    (sbSeq2 (sbCallPairBM p ct₂ kt₂ 14 rPkt rV rArg rS1)
                      (sbRet 0)
                      (sbSeq1 (sbClear 26 rPkt)
                        (sbSeq1 (sbPackPair 26 rX rAlt rPkt rS1)
                          (sbSeq2 (sbCallPairBM p ct₂ kt₂ 14 rPkt rV rArg rS1)
                            (sbRet 1) (sbRet 0)))))
                    (sbRet 0))))
              (sbRet 0))
            (sbRet 0))
      have hcun := sb_unpackPairTotal (k := 26) (pkt := rCopy) (rU := rU) (rV := rV) (rScr := rS1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      obtain ⟨CL1, DL1, hCL1⟩ := sb_checkPolyLen false 26 cw kw
        (rX := rX) (rW := rU) (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw)
        (rScr1 := rS1) (rScr2 := rS2) (by decide)
      obtain ⟨CL2, DL2, hCL2⟩ := sb_checkPolyLen true 26 cw₂ kw₂
        (rX := rPkt) (rW := rV) (rOut1 := rO1) (rOut2 := rO2) (rBase := rBa) (rPow := rPw)
        (rScr1 := rS1) (rScr2 := rS2) (by decide)
      obtain ⟨CB, DB, hCB⟩ := sb_callPairBM p ct₂ kt₂ 14
        (rA := rPkt) (rB := rV) (rArg := rArg) (rScr := rS1) (by decide) (by decide)
      let fn (x w : Word) : Bool :=
        match unpackPairProof w with
        | some (u, v) =>
            let pkt1 := pairPacket x u
            let pkt2 := pairPacket x (altSameLenWord u)
            decide (u.length = cw * (x.length + 1) ^ kw) &&
            decide (v.length ≤ cw₂ * (pkt1.length + 1) ^ kw₂) &&
            !decide (BinaryMachine.evaluate p (pairPacket pkt1 v)
              (bmClock ct₂ kt₂ (pairPacket pkt1 v)) = some true) &&
            decide (BinaryMachine.evaluate p (pairPacket pkt2 v)
              (bmClock ct₂ kt₂ (pairPacket pkt2 v)) = some true)
        | none => false
      let Dtot := max (max DL1 DL2) (max DB 1)
      let Ctot := CL1 + CL2 * 4 ^ DL2 + 2 * CB * 4 ^ DB + 120
      have hbody : ∀ x w : Word, ∃ st',
          SB body (fun i : Fin 26 => if i.val = 12 then x else if i.val = 13 then w else [])
            (if fn x w then 1 else 0) st' (Ctot * (x.length + w.length + 2) ^ Dtot) := by
        intro x w
        let st0 : SBState 26 := fun i => if i.val = 12 then x else if i.val = 13 then w else []
        have ecp := sb_copyWord (by decide : rW ≠ rCopy) (by decide : rW ≠ rS1)
          (by decide : rCopy ≠ rS1) st0 (by simp [st0, rS1])
        let st1 := sbUpd st0 rCopy (w ++ [])
        have hst1_eq : sbUpd st0 rCopy (st0 rW ++ st0 rCopy) = st1 := by simp [st1, st0, rW, rCopy]
        rw [hst1_eq] at ecp
        have hst1_cp : st1 rCopy = w := by simp [st1]
        obtain ⟨st2, eu, hsome, _⟩ := hcun st1 (by simp [st1, st0, rU, rCopy])
          (by simp [st1, st0, rV, rCopy]) (by simp [st1, st0, rS1, rCopy])
        let m := x.length + w.length + 2
        have hm : 1 ≤ m := by dsimp [m]; omega
        have h1D : 1 ≤ m ^ Dtot := Nat.one_le_pow _ _ hm
        have hmD : m ≤ m ^ Dtot := by simpa using Nat.pow_le_pow_right hm (show 1 ≤ Dtot by dsimp [Dtot]; omega)
        have h120 : 120 * m ≤ 120 * m ^ Dtot := Nat.mul_le_mul_left 120 hmD
        have hst0W : st0 rW = w := rfl
        have hC_eq : Ctot * m ^ Dtot = CL1 * m ^ Dtot + CL2 * 4 ^ DL2 * m ^ Dtot +
            CB * 4 ^ DB * m ^ Dtot + CB * 4 ^ DB * m ^ Dtot + 120 * m ^ Dtot := by dsimp [Ctot]; ring
        cases hup : unpackPairProof w with
        | none =>
            rw [hst1_cp, hup] at eu
            have hf : fn x w = false := by simp [fn, hup]
            rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_1 eu (sb_ret (0 : Fin 2) st2)))
              (by rw [hC_eq, hst0W]; omega)⟩
        | some pr =>
            rcases pr with ⟨u, v⟩
            rw [hst1_cp, hup] at eu
            have hst2 := hsome u v (by simpa [hst1_cp] using hup)
            have hlen := unpackPairProof_lengths_local hup
            have hm2 : ∀ r : Fin 26, r ≠ rCopy → r ≠ rU → r ≠ rV → st2 r = st1 r := fun r h1 h2 h3 => by
              rw [hst2, sbUpd_ne _ h3, sbUpd_ne _ h2, sbUpd_ne _ h1]
            have hr_emp : ∀ r : Fin 26, 16 ≤ r.val → r.val ≤ 24 → st2 r = [] := fun r h1 h2 => by
              rw [hm2 r (fun h => by subst h; dsimp [rCopy] at h2; omega)
                (fun h => by subst h; dsimp [rU] at h1; omega) (fun h => by subst h; dsimp [rV] at h1; omega)]
              dsimp [st1]; rw [sbUpd_ne _ (fun h => by subst h; dsimp [rCopy] at h2; omega)]
              dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
            have hrX2 : st2 rX = x := by
              rw [hm2 rX (by decide) (by decide) (by decide)]
              dsimp [st1]; rw [sbUpd_ne _ (by decide : rX ≠ rCopy)]; simp [st0, rX]
            have hrU2 : st2 rU = u := by rw [hst2]; simp [sbUpd, rU, rV]
            have hrV2 : st2 rV = v := by rw [hst2]; simp [sbUpd]
            have eL1 := hCL1 st2 (hr_emp rO1 (by decide) (by decide)) (hr_emp rO2 (by decide) (by decide))
              (hr_emp rBa (by decide) (by decide)) (hr_emp rPw (by decide) (by decide))
              (hr_emp rS1 (by decide) (by decide)) (hr_emp rS2 (by decide) (by decide))
            rw [hrX2, hrU2] at eL1
            simp only [Bool.false_eq_true, ↓reduceIte] at eL1
            have hxu_m : x.length + u.length + 2 ≤ m := by dsimp [m]; omega
            have bL1 : CL1 * (x.length + u.length + 2) ^ DL1 ≤ CL1 * m ^ Dtot :=
              Nat.mul_le_mul_left CL1 (le_trans (Nat.pow_le_pow_left hxu_m DL1)
                (Nat.pow_le_pow_right hm (by dsimp [Dtot]; omega)))
            cases hb1 : decide (u.length = cw * (x.length + 1) ^ kw) with
            | false =>
                simp only [hb1, Bool.false_eq_true, ↓reduceIte] at eL1
                have hf : fn x w = false := by simp [fn, hup, hb1]
                rw [hf]; exact ⟨st2, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_1 eL1
                  (sb_ret (0 : Fin 2) st2)))) (by rw [hC_eq, hst0W]; omega)⟩
            | true =>
                simp only [hb1, ↓reduceIte] at eL1
                have ealt := sb_altWord (by decide : rU ≠ rAlt) (by decide : rU ≠ rS1)
                  (by decide : rAlt ≠ rS1) st2 (hr_emp rAlt (by decide) (by decide))
                  (hr_emp rS1 (by decide) (by decide))
                rw [hrU2] at ealt
                let st3 := sbUpd st2 rAlt (altSameLenWord u)
                have epk := sb_packPair (k := 26) (by decide : rX ≠ rPkt) (by decide : rX ≠ rS1)
                  (by decide : rU ≠ rPkt) (by decide : rU ≠ rS1) (by decide : rPkt ≠ rS1) st3
                  (by dsimp [st3]; rw [sbUpd_ne _ (by decide : rS1 ≠ rAlt)]; exact hr_emp rS1 (by decide) (by decide))
                have hrX3 : st3 rX = x := by dsimp [st3]; rw [sbUpd_ne _ (by decide : rX ≠ rAlt)]; exact hrX2
                have hrU3 : st3 rU = u := by dsimp [st3]; rw [sbUpd_ne _ (by decide : rU ≠ rAlt)]; exact hrU2
                have hrP3_0 : st3 rPkt = [] := by
                  dsimp [st3]; rw [sbUpd_ne _ (by decide : rPkt ≠ rAlt)]; exact hr_emp rPkt (by decide) (by decide)
                rw [hrX3, hrU3] at epk
                let st4 := sbUpd st3 rPkt (pairPacket x u ++ [])
                have hst4_eq : sbUpd st3 rPkt (pairProof x u ++ st3 rPkt) = st4 := by
                  simp [st4, pairPacket, hrP3_0]
                rw [hst4_eq] at epk
                have hst4_hi : ∀ r : Fin 26, r ≠ rPkt → r ≠ rAlt → st4 r = st2 r := fun r h1 h2 => by
                  dsimp [st4, st3]; rw [sbUpd_ne _ h1, sbUpd_ne _ h2]
                have hcl4 : ∀ r : Fin 26, r.val < 12 → st4 r = [] := fun r hr => by
                  rw [hst4_hi r (fun h => by subst h; dsimp [rPkt] at hr; omega)
                      (fun h => by subst h; dsimp [rAlt] at hr; omega),
                    hm2 r (fun h => by subst h; dsimp [rCopy] at hr; omega)
                      (fun h => by subst h; dsimp [rU] at hr; omega) (fun h => by subst h; dsimp [rV] at hr; omega)]
                  dsimp [st1]; rw [sbUpd_ne _ (fun h => by subst h; dsimp [rCopy] at hr; omega)]
                  dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
                have hr4_emp : ∀ r : Fin 26, 18 ≤ r.val → r.val ≤ 24 → st4 r = [] := fun r h1 h2 => by
                  rw [hst4_hi r (fun h => by subst h; dsimp [rPkt] at h1; omega)
                      (fun h => by subst h; dsimp [rAlt] at h1; omega)]
                  exact hr_emp r (by omega) h2
                have hrP4 : st4 rPkt = pairPacket x u := by simp [st4]
                have hrV4 : st4 rV = v := by rw [hst4_hi rV (by decide) (by decide)]; exact hrV2
                have eL2 := hCL2 st4 (hr4_emp rO1 (by decide) (by decide)) (hr4_emp rO2 (by decide) (by decide))
                  (hr4_emp rBa (by decide) (by decide)) (hr4_emp rPw (by decide) (by decide))
                  (hr4_emp rS1 (by decide) (by decide)) (hr4_emp rS2 (by decide) (by decide))
                have eB1 := hCB st4 hcl4 (hr4_emp rArg (by decide) (by decide)) (hr4_emp rS1 (by decide) (by decide))
                rw [hrP4, hrV4] at eL2 eB1
                simp only [↓reduceIte] at eL2
                have hpv1_4m : (pairPacket x u).length + v.length + 2 ≤ 4 * m := by
                  rw [pairPacket_length]; dsimp [m]; omega
                have hD2 : DL2 ≤ Dtot := by dsimp [Dtot]; omega
                have hDB : DB ≤ Dtot := by dsimp [Dtot]; omega
                have bL2 : CL2 * ((pairPacket x u).length + v.length + 2) ^ DL2 ≤ CL2 * 4 ^ DL2 * m ^ Dtot := by
                  have hp1 := Nat.pow_le_pow_left hpv1_4m DL2; rw [Nat.mul_pow] at hp1
                  simpa [Nat.mul_assoc] using Nat.mul_le_mul_left CL2
                    (le_trans hp1 (Nat.mul_le_mul_left (4 ^ DL2) (Nat.pow_le_pow_right hm hD2)))
                have bB1 : CB * ((pairPacket x u).length + v.length + 2) ^ DB ≤ CB * 4 ^ DB * m ^ Dtot := by
                  have hp1 := Nat.pow_le_pow_left hpv1_4m DB; rw [Nat.mul_pow] at hp1
                  simpa [Nat.mul_assoc] using Nat.mul_le_mul_left CB
                    (le_trans hp1 (Nat.mul_le_mul_left (4 ^ DB) (Nat.pow_le_pow_right hm hDB)))
                cases hb2 : decide (v.length ≤ cw₂ * ((pairPacket x u).length + 1) ^ kw₂) with
                | false =>
                    simp only [hb2, Bool.false_eq_true, ↓reduceIte] at eL2
                    have hf : fn x w = false := by dsimp only [fn]; simp only [hup]; rw [hb1, hb2]; simp
                    rw [hf]; exact ⟨st4, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL1
                      (sb_seq1 ealt (sb_seq1 epk (sb_seq2_1 eL2 (sb_ret (0 : Fin 2) st4)))))))
                      (by rw [hC_eq, hst0W]; omega)⟩
                | true =>
                    simp only [hb2, ↓reduceIte] at eL2
                    cases hbb1 : decide (BinaryMachine.evaluate p (pairPacket (pairPacket x u) v)
                        (bmClock ct₂ kt₂ (pairPacket (pairPacket x u) v)) = some true) with
                    | true =>
                        simp only [hbb1, ↓reduceIte] at eB1
                        have hf : fn x w = false := by
                          dsimp only [fn]; simp only [hup]; rw [hb1, hb2, hbb1]; simp
                        rw [hf]; exact ⟨st4, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL1
                          (sb_seq1 ealt (sb_seq1 epk (sb_seq2_0 eL2 (sb_seq2_0 eB1 (sb_ret (0 : Fin 2) st4))))))))
                          (by rw [hC_eq, hst0W]; omega)⟩
                    | false =>
                        simp only [hbb1, Bool.false_eq_true, ↓reduceIte] at eB1
                        have ecl := sb_clear rPkt st4
                        let st5 := sbUpd st4 rPkt []
                        have epk2 := sb_packPair (k := 26) (by decide : rX ≠ rPkt) (by decide : rX ≠ rS1)
                          (by decide : rAlt ≠ rPkt) (by decide : rAlt ≠ rS1) (by decide : rPkt ≠ rS1) st5
                          (by dsimp [st5]; rw [sbUpd_ne _ (by decide : rS1 ≠ rPkt)]
                              exact hr4_emp rS1 (by decide) (by decide))
                        have hrX5 : st5 rX = x := by
                          dsimp [st5]; rw [sbUpd_ne _ (by decide : rX ≠ rPkt)]
                          rw [hst4_hi rX (by decide) (by decide)]; exact hrX2
                        have hrA5 : st5 rAlt = altSameLenWord u := by
                          dsimp [st5]; rw [sbUpd_ne _ (by decide : rAlt ≠ rPkt)]; simp [st4, st3, rAlt, rPkt]
                        rw [hrX5, hrA5] at epk2
                        let st6 := sbUpd st5 rPkt (pairPacket x (altSameLenWord u) ++ [])
                        have hst6_eq : sbUpd st5 rPkt (pairProof x (altSameLenWord u) ++ st5 rPkt) = st6 := by
                          simp [st6, st5, pairPacket]
                        rw [hst6_eq] at epk2
                        have hst6_hi : ∀ r : Fin 26, r ≠ rPkt → st6 r = st4 r := fun r h1 => by
                          dsimp [st6, st5]; rw [sbUpd_ne _ h1, sbUpd_ne _ h1]
                        have hcl6 : ∀ r : Fin 26, r.val < 12 → st6 r = [] := fun r hr => by
                          rw [hst6_hi r (fun h => by subst h; dsimp [rPkt] at hr; omega)]; exact hcl4 r hr
                        have hr6_emp : ∀ r : Fin 26, 18 ≤ r.val → r.val ≤ 24 → st6 r = [] := fun r h1 h2 => by
                          rw [hst6_hi r (fun h => by subst h; dsimp [rPkt] at h1; omega)]; exact hr4_emp r h1 h2
                        have hrP6 : st6 rPkt = pairPacket x (altSameLenWord u) := by simp [st6]
                        have hrV6 : st6 rV = v := by rw [hst6_hi rV (by decide)]; exact hrV4
                        have eB2 := hCB st6 hcl6
                          (hr6_emp rArg (by decide) (by decide)) (hr6_emp rS1 (by decide) (by decide))
                        rw [hrP6, hrV6] at eB2
                        have hpv2_4m : (pairPacket x (altSameLenWord u)).length + v.length + 2 ≤ 4 * m := by
                          rw [pairPacket_length, altSameLenWord_length]; dsimp [m]; omega
                        have bB2 : CB * ((pairPacket x (altSameLenWord u)).length + v.length + 2) ^ DB ≤
                            CB * 4 ^ DB * m ^ Dtot := by
                          have hp1 := Nat.pow_le_pow_left hpv2_4m DB; rw [Nat.mul_pow] at hp1
                          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left CB
                            (le_trans hp1 (Nat.mul_le_mul_left (4 ^ DB) (Nat.pow_le_pow_right hm hDB)))
                        have hst4P : (st4 rPkt).length = 2 * x.length + u.length + 1 := by
                          rw [hrP4, pairPacket_length]
                        cases hbb2 : decide (BinaryMachine.evaluate p
                            (pairPacket (pairPacket x (altSameLenWord u)) v)
                            (bmClock ct₂ kt₂ (pairPacket (pairPacket x (altSameLenWord u)) v)) = some true) with
                        | false =>
                            simp only [hbb2, Bool.false_eq_true, ↓reduceIte] at eB2
                            have hf : fn x w = false := by
                              dsimp only [fn]; simp only [hup]; rw [hb1, hb2, hbb1, hbb2]; simp
                            rw [hf]; exact ⟨st6, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL1
                              (sb_seq1 ealt (sb_seq1 epk (sb_seq2_0 eL2 (sb_seq2_1 eB1
                                (sb_seq1 ecl (sb_seq1 epk2 (sb_seq2_1 eB2 (sb_ret (0 : Fin 2) st6)))))))))))
                              (by rw [hC_eq, hst0W, hst4P, altSameLenWord_length]; omega)⟩
                        | true =>
                            simp only [hbb2, ↓reduceIte] at eB2
                            have ht : fn x w = true := by
                              dsimp only [fn]; simp only [hup]; rw [hb1, hb2, hbb1, hbb2]; simp
                            rw [ht]; exact ⟨st6, sb_weaken (sb_seq1 ecp (sb_seq2_0 eu (sb_seq2_0 eL1
                              (sb_seq1 ealt (sb_seq1 epk (sb_seq2_0 eL2 (sb_seq2_1 eB1
                                (sb_seq1 ecl (sb_seq1 epk2 (sb_seq2_0 eB2 (sb_ret (1 : Fin 2) st6)))))))))))
                              (by rw [hC_eq, hst0W, hst4P, altSameLenWord_length]; omega)⟩
      obtain ⟨p_out, ct_o, kt_o, hspec⟩ := sbCompilePairDecider 11 body fn Ctot Dtot hbody
      let K1 := max kw 1
      let cw_tot := 2 * cw + cw₂ * (cw + 2) ^ kw₂ + 1
      let kw_tot := max K1 (K1 * kw₂)
      refine ⟨p_out, cw_tot, kw_tot, ct_o, kt_o, fun n => ?_⟩
      obtain ⟨u, hu, hxu⟩ := hdot n
      let N := 2 * n + cw * (n + 1) ^ kw + 1
      obtain ⟨v, hv, hNv⟩ := hO N
      have h1_kw : 1 ≤ (n + 1) ^ kw_tot := Nat.one_le_pow _ _ (by omega)
      have h1_K1 : 1 ≤ (n + 1) ^ K1 := Nat.one_le_pow _ _ (by omega)
      have hn_K1 : n + 1 ≤ (n + 1) ^ K1 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (le_max_right kw 1)
      have hkw_K1 : (n + 1) ^ kw ≤ (n + 1) ^ K1 :=
        Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (le_max_left _ _)
      have hN_le : N + 1 ≤ (cw + 2) * (n + 1) ^ K1 := by
        dsimp [N]; rw [Nat.add_mul]
        have := Nat.mul_le_mul_left cw hkw_K1
        omega
      have hv_bd : v.length ≤ cw₂ * (cw + 2) ^ kw₂ * (n + 1) ^ kw_tot := by
        have hp1 := Nat.pow_le_pow_left hN_le kw₂
        rw [Nat.mul_pow, ← Nat.pow_mul] at hp1
        have hp2 := Nat.mul_le_mul_left cw₂ (le_trans hp1 (Nat.mul_le_mul_left ((cw + 2) ^ kw₂)
          (Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (le_max_right K1 (K1 * kw₂)))))
        exact le_trans hv (by simpa [Nat.mul_assoc] using hp2)
      have hu_bd : u.length ≤ cw * (n + 1) ^ kw_tot :=
        le_trans (le_of_eq hu) (Nat.mul_le_mul_left cw
          (Nat.pow_le_pow_right (by omega : 1 ≤ n + 1) (le_trans (le_max_left kw 1) (le_max_left K1 _))))
      have hpack_len : (pairPacket u v).length ≤ cw_tot * (n + 1) ^ kw_tot := by
        rw [pairPacket_length]
        calc 2 * u.length + v.length + 1
          _ ≤ 2 * (cw * (n + 1) ^ kw_tot) + cw₂ * (cw + 2) ^ kw₂ * (n + 1) ^ kw_tot +
              (n + 1) ^ kw_tot := by omega
          _ = cw_tot * (n + 1) ^ kw_tot := by dsimp [cw_tot]; ring
      refine ⟨pairPacket u v, hpack_len, fun x hx => ?_⟩
      have h1 := hxu x hx
      have hN_pkt : (pairPacket x u).length = N := by rw [pairPacket_length, hx, hu]
      have hu_pos : 0 < u.length := by
        have : 1 ≤ (n + 1) ^ kw := Nat.one_le_pow _ _ (by omega)
        have : 1 ≤ cw := Nat.pos_of_ne_zero hcw0
        nlinarith
      have hN_alt : (pairPacket x (altSameLenWord u)).length = N := by
        rw [pairPacket_length, altSameLenWord_length, hx, hu]
      constructor
      · intro hLx
        obtain ⟨hRx, hRn⟩ := h1.1 hLx
        have hRxT : R (pairPacket x u) = true := by simpa [dotWitnessPacket, hcw0] using hRx
        have hF_u := (hNv (pairPacket x u) hN_pkt).2 (by simp [hRxT]) v hv
        have halt_P : P_no (pairPacket x (altSameLenWord u)) = true := by
          simpa [dotWitnessPacket, hcw0] using
            hRn (altSameLenWord u) (by rw [altSameLenWord_length]; exact hu) (altSameLenWord_ne hu_pos)
        have hRaltF : R (pairPacket x (altSameLenWord u)) = false := by
          simpa [hdisj _] using halt_P
        obtain ⟨hT_alt, hU_alt⟩ := (hNv (pairPacket x (altSameLenWord u)) hN_alt).1 (by simp [hRaltF])
        have hv_raw : v.length ≤ cw₂ * ((pairPacket x u).length + 1) ^ kw₂ := by simpa [hN_pkt] using hv
        have hu_len : u.length = cw * (x.length + 1) ^ kw := by rw [hu, hx]
        refine ⟨by simp only [hspec, fn, unpackPairProof_pairProof, hu_len, hv_raw, hF_u, hT_alt,
            decide_true, Bool.true_and, Bool.and_true]; decide,
          fun w' hw' hne => ?_⟩
        cases hupw : unpackPairProof w' with
        | none => simp [hspec, fn, hupw]
        | some pr =>
            rcases pr with ⟨u', v'⟩
            by_cases hu'_len : u'.length = cw * (x.length + 1) ^ kw
            · have hN' : (pairPacket x u').length = N := by rw [pairPacket_length, hu'_len, hx]
              have hu'_pos : 0 < u'.length := by rw [hu'_len, hx, ← hu]; exact hu_pos
              have hN'_alt : (pairPacket x (altSameLenWord u')).length = N := by
                rw [pairPacket_length, altSameLenWord_length, hu'_len, hx]
              by_cases hv'_len : v'.length ≤ cw₂ * ((pairPacket x u').length + 1) ^ kw₂
              · by_cases hv_eq : v' = v
                · subst hv_eq
                  by_cases hu_eq : u' = u
                  · exfalso; apply hne
                    have := unpackPairProof_eq_pairPacket_local hupw
                    rw [hu_eq] at this; exact this
                  · have hP' : P_no (pairPacket x u') = true := by
                      simpa [dotWitnessPacket, hcw0] using hRn u' (by simpa [hx] using hu'_len) hu_eq
                    have hR'F : R (pairPacket x u') = false := by simpa [hdisj _] using hP'
                    have hT1 := ((hNv (pairPacket x u') hN').1 (by simp [hR'F])).1
                    simp only [hspec, fn, hupw, hT1, decide_true, Bool.not_true, Bool.and_false,
                      Bool.false_and]
                · by_cases hRalt : R (pairPacket x (altSameLenWord u')) = true
                  · have hF2 := (hNv (pairPacket x (altSameLenWord u')) hN'_alt).2 (by simp [hRalt])
                      v' (by simpa [hN'_alt, hN'] using hv'_len)
                    simp [hspec, fn, hupw, hF2]
                  · have hF2 := ((hNv (pairPacket x (altSameLenWord u')) hN'_alt).1
                      (by simp [hRalt])).2 v' (by simpa [hN'_alt, hN'] using hv'_len) hv_eq
                    simp [hspec, fn, hupw, hF2]
              · rw [pairPacket_length] at hv'_len
                simp [hspec, fn, hupw, hv'_len]
            · simp [hspec, fn, hupw, hu'_len]
      · intro hLx w' hw'
        cases hupw : unpackPairProof w' with
        | none => simp [hspec, fn, hupw]
        | some pr =>
            rcases pr with ⟨u', v'⟩
            by_cases hu'_len : u'.length = cw * (x.length + 1) ^ kw
            · have hN' : (pairPacket x u').length = N := by rw [pairPacket_length, hu'_len, hx]
              have hN'_alt : (pairPacket x (altSameLenWord u')).length = N := by
                rw [pairPacket_length, altSameLenWord_length, hu'_len, hx]
              by_cases hv'_len : v'.length ≤ cw₂ * ((pairPacket x u').length + 1) ^ kw₂
              · have hP' : P_no (pairPacket x u') = true := by
                  simpa [dotWitnessPacket, hcw0] using h1.2 hLx u' (by simpa [hx] using hu'_len)
                have hR'F : R (pairPacket x u') = false := by simpa [hdisj _] using hP'
                have hPalt : P_no (pairPacket x (altSameLenWord u')) = true := by
                  simpa [dotWitnessPacket, hcw0] using
                    h1.2 hLx (altSameLenWord u') (by rw [altSameLenWord_length, ← hx]; exact hu'_len)
                have hRaltF : R (pairPacket x (altSameLenWord u')) = false := by
                  simpa [hdisj _] using hPalt
                by_cases hv_eq : v' = v
                · subst hv_eq
                  have hT1 := ((hNv (pairPacket x u') hN').1 (by simp [hR'F])).1
                  simp only [hspec, fn, hupw, hT1, decide_true, Bool.not_true, Bool.and_false,
                    Bool.false_and]
                · have hF2 := ((hNv (pairPacket x (altSameLenWord u')) hN'_alt).1
                    (by simp [hRaltF])).2 v' (by simpa [hN'_alt, hN'] using hv'_len) hv_eq
                  simp [hspec, fn, hupw, hF2]
              · rw [pairPacket_length] at hv'_len
                simp [hspec, fn, hupw, hv'_len]
            · simp [hspec, fn, hupw, hu'_len]
  · rintro (hO | hcoO)
    · obtain ⟨P_yes, P_no, cw, kw, ⟨hdisj, hP⟩, hdot⟩ :=
        (inBM_dotOExists_prP_eq_P L).mp ((inBM_OUP_iff_dotOExists_prP L).mp hO)
      refine ⟨P_yes, P_no, cw, kw, ⟨hdisj, ?_⟩, hdot⟩
      obtain ⟨q, ct, kt, hq⟩ := hP
      have hnot : InBM_P_Clocked (fun z => !P_yes z) :=
        inBM_P_Clocked_not ⟨q, ct, kt, hq⟩
      exact inBM_P_Clocked_implies_inBM_OUP (by simpa [hdisj] using hnot)
    · refine ⟨L, fun z => !L z, 0, 0, ⟨fun _ => rfl, by simpa using hcoO⟩, fun n => ⟨[], by simp,
        fun x hx => ⟨fun hLx => ⟨by simp [dotWitnessPacket, hLx],
          fun w' hw' hne => absurd (List.eq_nil_of_length_eq_zero (by simpa using hw')) hne⟩,
          fun hLx _ _ => by simp [dotWitnessPacket, hLx]⟩⟩⟩

/-- `TR26-352` Corollary 6.3: the unambiguous dot-operator hierarchy collapses at level 2
(`∃_ou · (OUP ∪ co-OUP) = ∀_ou · (OUP ∪ co-OUP) = OUP ∪ co-OUP`). -/
theorem inBM_dot_hierarchy_collapse (L : Word → Bool) :
    (InBM_DotOExists (LangClassAsPromise (fun R => InBM_OUP R ∨ InBM_OUP (fun z => !R z))) L ↔
      (InBM_OUP L ∨ InBM_OUP (fun z => !L z))) ∧
    (InBM_DotOForall (LangClassAsPromise (fun R => InBM_OUP R ∨ InBM_OUP (fun z => !R z))) L ↔
      (InBM_OUP L ∨ InBM_OUP (fun z => !L z))) := by
  have hEx : ∀ M : Word → Bool,
      InBM_DotOExists (LangClassAsPromise (fun R => InBM_OUP R ∨ InBM_OUP (fun z => !R z))) M ↔
        (InBM_OUP M ∨ InBM_OUP (fun z => !M z)) := by
    intro M
    constructor
    · rintro ⟨R, P_no, cw, kw, ⟨hdisj, hR | hcoR⟩, hdot⟩
      · left; exact (inBM_dotOExists_OUP_eq_OUP M).mp ⟨R, P_no, cw, kw, ⟨hdisj, hR⟩, hdot⟩
      · exact (inBM_dotOExists_coOUP_eq_union M).mp ⟨R, P_no, cw, kw, ⟨hdisj, hcoR⟩, hdot⟩
    · intro hM
      obtain ⟨R, P_no, cw, kw, ⟨hdisj, hcoR⟩, hdot⟩ := (inBM_dotOExists_coOUP_eq_union M).mpr hM
      exact ⟨R, P_no, cw, kw, ⟨hdisj, Or.inr hcoR⟩, hdot⟩
  refine ⟨hEx L, ?_⟩
  unfold InBM_DotOForall PromiseClassCompl LangClassAsPromise
  have hCompl : ∀ M : Word → Bool,
      InBM_DotOExists (fun P_no P_yes => (∀ q : Word, P_no q = !P_yes q) ∧
          (InBM_OUP P_yes ∨ InBM_OUP (fun z => !P_yes z))) M ↔
        InBM_DotOExists (LangClassAsPromise (fun R => InBM_OUP R ∨ InBM_OUP (fun z => !R z))) M := by
    intro M
    constructor
    · rintro ⟨R, P_no, cw, kw, ⟨hdisj, hR⟩, hdot⟩
      have hdisj' : ∀ q : Word, P_no q = !R q := fun q => by simp [hdisj q]
      refine ⟨R, P_no, cw, kw, ⟨hdisj', ?_⟩, hdot⟩
      have hswap1 : P_no = (fun z => !R z) := by funext z; exact hdisj' z
      rw [hswap1] at hR
      have hswap2 : (fun z => !(fun z => !R z) z) = R := by funext z; simp
      rw [hswap2] at hR
      exact hR.symm
    · rintro ⟨R, P_no, cw, kw, ⟨hdisj, hR⟩, hdot⟩
      have hdisj' : ∀ q : Word, R q = !P_no q := fun q => by simp [hdisj q]
      refine ⟨R, P_no, cw, kw, ⟨hdisj', ?_⟩, hdot⟩
      have hswap1 : R = (fun z => !P_no z) := by funext z; exact hdisj' z
      rw [hswap1] at hR
      have hswap2 : (fun z => !(fun z => !P_no z) z) = P_no := by funext z; simp
      rw [hswap2] at hR
      exact hR.symm
  rw [hCompl (fun x => !L x), hEx (fun x => !L x)]
  simp [or_comm]

end DotOperatorsAndSOUP

end PNP.UniformOUHHierarchy
