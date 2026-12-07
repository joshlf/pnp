import PNP.ClockedAlternationCore

/-!
# Clocked Binary-Machine Alternation Hierarchy and `P/poly` Bridges

This module builds on `PNP.ClockedAlternationCore` to establish the uniform inclusion hierarchy,
complement closures, Karp–Lipton-style non-uniform bridges (`InBM_O2P ⊆ InPPoly`), and upstream
machine compatibility lemmas for clocked `BinaryMachine.Program` complexity classes:

- **Complement closures (`bmInvertProgram`):** `bmEvaluate_bmInvertProgram`, `inBM_P_complement`,
  `inBM_O2P_complement`, and `inBM_S2P_complement` (choice-free via output-row redirection).
- **Uniform inclusions (`[propext, Quot.sound]`):** `inBM_P_implies_inBM_NP`,
  `inBM_P_implies_inBM_O2P`, `inBM_NP_implies_inBM_S2P`, `inBM_NP_implies_inBM_Sigma2`,
  `inBM_O2P_implies_inBM_S2P`, `inBM_S2P_implies_inBM_Sigma2`, `inBM_S2P_implies_inBM_Pi2`,
  `inBM_O2P_implies_inBM_Sigma2`, `inBM_O2P_implies_inBM_Pi2`, `inBM_Sigma2_implies_inBM_Sigma3`,
  and advice-1 variants `inBM_O2P_Advice1_implies_inBM_S2P_Advice1`,
  `inBM_NP_Advice1_implies_inBM_S2P_Advice1`, `inBM_NP_Advice1_implies_inBM_MA_Advice1`.
- **Non-uniform & upstream bridges:** `inBM_O2P_implies_inPPoly`,
  `inBM_O2P_Advice1_implies_inPPoly`, `inP_iff_inBM_P`, and
  `nearMax_inBM_MA_Advice1_implies_inBM_MA_Advice1`.
-/

namespace PNP.ClockedAlternationHierarchy

open PNP.OracleCircuit hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.ClockedSearch
open PNP.BinaryBlock
open PNP.SATCertificate hiding Word
open PNP.OptimalProofSystems
open PNP.ConstructiveKarpLipton hiding Word
open PNP.KannanTheorem hiding Word
open PNP.SymmetricAlternationKannan hiding Word InBM_S2P
open PNP.ObliviousSymmetricKannan hiding Word InBM_O2P InBM_O2P_Advice1 InBM_S2P_Advice1 InBM_NP_Advice1
open PNP.NearMaxCircuitAndLinearBounds hiding Word InBM_MA_Advice1
open PNP.SanthanamMA1LowerBound hiding Word
open PNP.ClockedAlternationCore

/-! ## Section 3D: Uniform Inclusion Hierarchy, `InBM_O2P ⊆ InPPoly`, and Upstream Bridges -/

/-! ### Choice-Free Program Output Inversion (`bmInvertProgram`) and Complement Closures -/

/-- Invert the halting boolean output on row `row` by redirecting halted `false`/`true` actions
to a fresh halting state `len` after writing the negated symbol (`none` stays halting). -/
def bmInvertRow (len : Nat) (row : List Instruction) : List Instruction :=
  row.mapIdx fun j ins =>
    if ins.2 = 0 then
      if j = 1 then (len, 5) else if j = 2 then (len, 4) else ins
    else ins

/-- Complement a `BinaryMachine.Program`: whenever `bmEvaluate p x fuel = some b`,
`bmEvaluate (bmInvertProgram p) x (fuel + 1) = some (!b)` (choice-free). -/
def bmInvertProgram : Program → Program
  | [] => []
  | p@(_ :: _) => p.map (bmInvertRow p.length) ++ [[(p.length, 0), (p.length, 0), (p.length, 0)]]

private theorem bmLookup_bmInvertProgram_lt {p : Program} (hp : p ≠ []) {q : Nat}
    (hq : q < p.length) (a : Symbol) :
    bmLookup (bmInvertProgram p) q a =
      (bmLookup p q a).map fun ins =>
        if ins.2 = 0 then
          match a with
          | none => ins
          | some false => (p.length, 5)
          | some true => (p.length, 4)
        else ins := by
  cases p with
  | nil => exact absurd rfl hp
  | cons r0 rs =>
      let p' := r0 :: rs
      have hq' : q < (p'.map (bmInvertRow p'.length)).length := by
        rw [List.length_map]; exact hq
      change bmLookup
        (p'.map (bmInvertRow p'.length) ++ [[(p'.length, 0), (p'.length, 0), (p'.length, 0)]]) q a = _
      rw [bmLookup, bmLookup, List.getElem?_append_left hq',
        List.getElem?_eq_getElem hq', List.getElem?_eq_getElem hq]
      simp only [List.getElem_map, Option.bind_some, bmInvertRow, List.getElem?_mapIdx]
      cases hrow : p'[q][bmSymIdx a]? with
      | none => rfl
      | some ins =>
          cases a with
          | none => simp [bmSymIdx]
          | some b =>
              cases b with
              | false => simp [bmSymIdx]; rfl
              | true => simp [bmSymIdx, p']

private theorem bmInvertProgram_length {p : Program} (hp : p ≠ []) :
    (bmInvertProgram p).length = p.length + 1 := by
  cases p with
  | nil => exact absurd rfl hp
  | cons _ _ => simp [bmInvertProgram]

private theorem bmStep_bmInvertProgram {p : Program} {c₁ c₂ : Config}
    (h : bmStep p c₁ = some c₂) :
    bmStep (bmInvertProgram p) c₁ = some c₂ := by
  rcases c₁ with ⟨q, l, m, r⟩
  simp only [bmStep] at h ⊢
  cases hl : bmLookup p q m with
  | none => rw [hl] at h; cases h
  | some ins =>
      rw [hl, Option.bind_some] at h
      have hq : q < p.length := by
        cases hlt : p[q]? with
        | none => simp [bmLookup, hlt] at hl
        | some _ => exact (List.getElem?_eq_some_iff.mp hlt).1
      have hp : p ≠ [] := fun h0 => by subst h0; simp at hq
      have hop0 : ins.2 ≠ 0 := fun h0 => by
        by_cases h1 : ins.1 < p.length <;> simp [h0, h1, action] at h
      by_cases h1 : ins.1 < p.length
      · simp only [h1, ↓reduceIte] at h
        rw [bmLookup_bmInvertProgram_lt hp hq m, hl, Option.map_some, Option.bind_some]
        simp only [hop0, ↓reduceIte, bmInvertProgram_length hp, show ins.1 < p.length + 1 by omega, ↓reduceIte]
        exact h
      · simp only [h1, ↓reduceIte] at h; cases h

private theorem executes_bmInvertProgram {p : Program} {c₁ c₂ : Config} {t : Nat}
    (h : Executes (bmStep p) c₁ t c₂) :
    Executes (bmStep (bmInvertProgram p)) c₁ t c₂ := by
  induction h with
  | refl c => exact Executes.refl c
  | next hs _ ih => exact Executes.next (bmStep_bmInvertProgram hs) ih

/-- Correctness of `bmInvertProgram`: any halting result `some b` in `fuel` steps becomes
`some (!b)` in `fuel + 1` steps (`[propext, Quot.sound]`). -/
theorem bmEvaluate_bmInvertProgram {p : Program} {x : Word} {fuel : Nat} {b : Bool}
    (h : bmEvaluate p x fuel = some b) :
    bmEvaluate (bmInvertProgram p) x (fuel + 1) = some (!b) := by
  rw [bmEvaluate_spec] at h ⊢
  obtain ⟨t, ht, ⟨q, l, m, r⟩, hex, ho⟩ := h
  simp only [bmHaltOutput] at ho
  cases hl : bmLookup p q m with
  | none => rw [hl] at ho; cases ho
  | some ins =>
      rw [hl, Option.bind_some] at ho
      have hop0 : ins.2 = 0 := by
        cases h0 : decide (ins.2 = 0) with
        | true => exact of_decide_eq_true h0
        | false =>
            have hne : ins.2 ≠ 0 := of_decide_eq_false h0
            simp only [hne, ↓reduceIte] at ho; cases ho
      have hm : m = some b := by simpa [hop0] using ho
      subst hm
      have hq : q < p.length := by
        cases hlt : p[q]? with
        | none => simp [bmLookup, hlt] at hl
        | some _ => exact (List.getElem?_eq_some_iff.mp hlt).1
      have hp : p ≠ [] := fun h0 => by subst h0; simp at hq
      have hstep1 : bmStep (bmInvertProgram p) (q, l, some b, r) =
          some (p.length, l, some (!b), r) := by
        simp only [bmStep, bmLookup_bmInvertProgram_lt hp hq (some b), hl, Option.map_some,
          Option.bind_some, hop0, ↓reduceIte, bmInvertProgram_length hp]
        cases b <;> simp [action, write]
      have ho1 : bmHaltOutput (bmInvertProgram p) (p.length, l, some (!b), r) = some (!b) := by
        cases p with
        | nil => exact absurd rfl hp
        | cons r0 rs =>
            let p' := r0 :: rs
            let inv := bmInvertProgram p'
            have hge : (p'.map (bmInvertRow p'.length)).length ≤ p'.length := by
              rw [List.length_map]
            have hget : inv[p'.length]? = some [(p'.length, 0), (p'.length, 0), (p'.length, 0)] := by
              dsimp only [inv, bmInvertProgram]
              rw [List.getElem?_append_right hge, List.length_map, Nat.sub_self]
              rfl
            change bmHaltOutput inv (p'.length, l, some (!b), r) = some (!b)
            simp only [bmHaltOutput, bmLookup, hget, Option.bind_some]
            cases b <;> simp [bmSymIdx]
      exact ⟨t + 1, Nat.add_le_add_right ht 1, (p.length, l, some (!b), r),
        execComp (executes_bmInvertProgram hex) (Executes.next hstep1 (Executes.refl _)), ho1⟩

/-- Clocked `InBM_P` is closed under complement (`[propext, Quot.sound]`). -/
theorem inBM_P_complement {L : Word → Bool} (h : InBM_P L) :
    InBM_P (fun x => !L x) := by
  rcases h with ⟨p, ct, kt, hp⟩
  refine ⟨bmInvertProgram p, ct + 1, kt, fun x => ?_⟩
  have h1 := bmEvaluate_bmInvertProgram (hp x)
  have hle : ct * (x.length + 2) ^ kt + 1 ≤ (ct + 1) * (x.length + 2) ^ kt := by
    have hpow : 1 ≤ (x.length + 2) ^ kt := Nat.one_le_pow kt _ (by omega)
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact bmEvaluate_mono_fuel hle h1

/-! ### Same-Packet Choice-Free Uniform Inclusions (`[propext, Quot.sound]`) -/

/-- Uniform clocked `InBM_O2P` implies uniform clocked `InBM_S2P` (`[propext, Quot.sound]`). -/
theorem inBM_O2P_implies_inBM_S2P {L : Word → Bool} (h : InBM_O2P L) : InBM_S2P L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨p, c₁, k₁, c₂, k₂, ct, kt, fun x => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hp x.length
  exact ⟨fun hx => ⟨u, hu, (hspec x rfl).1 hx⟩, fun hx => ⟨v, hv, (hspec x rfl).2 hx⟩⟩

/-- Simultaneous characterization of any `InBM_S2P` referee `p`: `L x = true` iff `∃ u ∀ v`
accepts (`some true`), and equivalently iff `∀ v ∃ u` accepts (`some true`), choice-free. -/
theorem inBM_S2P_simultaneous_iff {L : Word → Bool} {p : Program} {c₁ k₁ c₂ k₂ ct kt : Nat}
    (hp : ∀ x : Word,
      (L x = true →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
            let pkt := bmTuple3 x u v
            bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true) ∧
      (L x = false →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
          ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
            let pkt := bmTuple3 x u v
            bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some false))
    (x : Word) :
    (L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
          let pkt := bmTuple3 x u v
          bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true) ∧
    (L x = true ↔
      ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          let pkt := bmTuple3 x u v
          bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true) := by
  constructor
  · constructor
    · exact (hp x).1
    · rintro ⟨u, hu, hall⟩
      cases hLx : L x with
      | true => rfl
      | false =>
          obtain ⟨v, hv, hfalse⟩ := (hp x).2 hLx
          have ht := hall v hv
          have hf := hfalse u hu
          dsimp only at ht hf
          rw [ht] at hf
          exact Bool.noConfusion (Option.some.inj hf)
  · constructor
    · intro hLx v hv
      obtain ⟨u, hu, hall⟩ := (hp x).1 hLx
      exact ⟨u, hu, hall v hv⟩
    · intro hall
      cases hLx : L x with
      | true => rfl
      | false =>
          obtain ⟨v, hv, hfalse⟩ := (hp x).2 hLx
          obtain ⟨u, hu, htrue⟩ := hall v hv
          have hf := hfalse u hu
          dsimp only at hf htrue
          rw [htrue] at hf
          exact Bool.noConfusion (Option.some.inj hf)

/-- Uniform clocked `InBM_S2P` implies `InBM_Sigma2` (`[propext, Quot.sound]`). -/
theorem inBM_S2P_implies_inBM_Sigma2 {L : Word → Bool} (h : InBM_S2P L) : InBM_Sigma2 L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  exact ⟨p, c₁, k₁, c₂, k₂, ct, kt, fun x => (inBM_S2P_simultaneous_iff hp x).1⟩

/-- Uniform clocked `InBM_O2P` implies `InBM_Sigma2` (`[propext, Quot.sound]`). -/
theorem inBM_O2P_implies_inBM_Sigma2 {L : Word → Bool} (h : InBM_O2P L) : InBM_Sigma2 L :=
  inBM_S2P_implies_inBM_Sigma2 (inBM_O2P_implies_inBM_S2P h)

/-- Uniform clocked `InBM_O2P_Advice1` implies `InBM_S2P_Advice1` (`[propext, Quot.sound]`). -/
theorem inBM_O2P_Advice1_implies_inBM_S2P_Advice1 {L : Word → Bool} (h : InBM_O2P_Advice1 L) :
    InBM_S2P_Advice1 L := by
  rcases h with ⟨p, a, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨p, a, c₁, k₁, c₂, k₂, ct, kt, fun x => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hp x.length
  exact ⟨fun hx => ⟨u, hu, (hspec x rfl).1 hx⟩, fun hx => ⟨v, hv, (hspec x rfl).2 hx⟩⟩

/-! ### Reusable Clocked-Simulation Wrapper (`sbClockedSim`) and `StackBlock` Inclusions -/

/-- Run `p` on `r0` for `ct * (|r0| + 2) ^ kt` transitions using registers `0..10`, returning
exit `if bmEvaluate p pkt (ct * (|pkt| + 2)^kt) == some true then if flip then 0 else 1 else ...`
while preserving registers `11..k+10`. -/
def sbClockedSim (p : Program) (ct kt k : Nat) (flip : Bool) : StackBlock (k + 11) 2 :=
  let n := k + 11
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, by omega⟩
  let r6 : Fin n := ⟨6, by omega⟩
  let r7 : Fin n := ⟨7, by omega⟩
  let r8 : Fin n := ⟨8, by omega⟩
  let r9 : Fin n := ⟨9, by omega⟩
  let r10 : Fin n := ⟨10, by omega⟩
  let sim := sbSeq3 (sbSimBM p (k + 4))
    (sbRet (if flip then 0 else 1)) (sbRet (if flip then 1 else 0)) (sbRet (if flip then 1 else 0))
  sbSeq1 (sbCopyWord n r0 r7 r6)
    (sbSeq1 (sbPushWord n r7 [true, true])
      (sbSeq1 (sbUnaryPowConst n kt r7 r8 r9 r10)
        (sbSeq1 (sbUnaryScaleConst n ct r8 r1 r6)
          (sbSeq1 (sbClear n r7)
            (sbSeq1 (sbClear n r8) sim)))))

/-- Exact execution specification for `sbClockedSim`: simulates `p` for `ct * (|pkt| + 2)^kt`
steps and exits `1` (`!flip`) or `0` (`flip`) on `some true`, preserving registers `≥ 11`. -/
theorem sb_clockedSim {p : Program} {ct kt k : Nat} (flip : Bool)
    (pkt : Word) (st : SBState (k + 11))
    (h0 : st ⟨0, by omega⟩ = pkt)
    (hclr : ∀ i : Fin (k + 11), 1 ≤ i.val → i.val ≤ 10 → st i = []) :
    let fuel := ct * (pkt.length + 2) ^ kt
    let ans := xor (bmEvaluate p pkt fuel == some true) flip
    ∃ st', SB (sbClockedSim p ct kt k flip) st (if ans then 1 else 0) st'
      ((26 * kt + 16 * ct + (ct + 1) * (2 * p.length + 18) + 60) * (pkt.length + 2) ^ (kt + 1)) ∧
      ∀ i : Fin (k + 11), 11 ≤ i.val → st' i = st i := by
  intro fuel ans
  let n := k + 11
  let r0 : Fin n := ⟨0, by omega⟩; let r1 : Fin n := ⟨1, by omega⟩
  let r6 : Fin n := ⟨6, by omega⟩; let r7 : Fin n := ⟨7, by omega⟩
  let r8 : Fin n := ⟨8, by omega⟩; let r9 : Fin n := ⟨9, by omega⟩
  let r10 : Fin n := ⟨10, by omega⟩
  have h1 : st r1 = [] := hclr r1 (by show 1 ≤ 1; decide) (by show 1 ≤ 10; decide)
  have h2 : st ⟨2, by omega⟩ = [] := hclr ⟨2, by omega⟩ (by show 1 ≤ 2; decide) (by show 2 ≤ 10; decide)
  have h3 : st ⟨3, by omega⟩ = [] := hclr ⟨3, by omega⟩ (by show 1 ≤ 3; decide) (by show 3 ≤ 10; decide)
  have h4 : st ⟨4, by omega⟩ = [] := hclr ⟨4, by omega⟩ (by show 1 ≤ 4; decide) (by show 4 ≤ 10; decide)
  have h5 : st ⟨5, by omega⟩ = [] := hclr ⟨5, by omega⟩ (by show 1 ≤ 5; decide) (by show 5 ≤ 10; decide)
  have h6 : st r6 = [] := hclr r6 (by show 1 ≤ 6; decide) (by show 6 ≤ 10; decide)
  have h7 : st r7 = [] := hclr r7 (by show 1 ≤ 7; decide) (by show 7 ≤ 10; decide)
  have h8 : st r8 = [] := hclr r8 (by show 1 ≤ 8; decide) (by show 8 ≤ 10; decide)
  have h9 : st r9 = [] := hclr r9 (by show 1 ≤ 9; decide) (by show 9 ≤ 10; decide)
  have h10 : st r10 = [] := hclr r10 (by show 1 ≤ 10; decide) (by show 10 ≤ 10; decide)
  have e1 := sb_copyWord (mkFin_ne (by show (0 : Nat) ≠ 7; decide) : r0 ≠ r7)
    (mkFin_ne (by show (0 : Nat) ≠ 6; decide) : r0 ≠ r6)
    (mkFin_ne (by show (7 : Nat) ≠ 6; decide) : r7 ≠ r6) st h6
  let s1 := sbUpd st r7 (st r0 ++ st r7)
  have hs1_7 : s1 r7 = pkt := by simp only [s1, sbUpd_self, r0, h0, h7, List.append_nil]
  have e2 := sb_pushWord r7 [true, true] s1
  let s2 := sbUpd s1 r7 ([true, true] ++ s1 r7)
  have hs2_7 : (s2 r7).length = pkt.length + 2 := by
    simp only [s2, sbUpd_self, hs1_7, List.length_append, List.length_cons, List.length_nil]
    omega
  have hm2 : 1 ≤ (s2 r7).length := by omega
  have e3 := sb_unaryPowConst kt
    (mkFin_ne (by show (7 : Nat) ≠ 8; decide) : r7 ≠ r8)
    (mkFin_ne (by show (7 : Nat) ≠ 9; decide) : r7 ≠ r9)
    (mkFin_ne (by show (7 : Nat) ≠ 10; decide) : r7 ≠ r10)
    (mkFin_ne (by show (8 : Nat) ≠ 9; decide) : r8 ≠ r9)
    (mkFin_ne (by show (8 : Nat) ≠ 10; decide) : r8 ≠ r10)
    (mkFin_ne (by show (9 : Nat) ≠ 10; decide) : r9 ≠ r10)
    s2
    (by dsimp only [s2, s1]; rw [sbUpd_ne _ (mkFin_ne (by show (8 : Nat) ≠ 7; decide)),
      sbUpd_ne _ (mkFin_ne (by show (8 : Nat) ≠ 7; decide))]; exact h8)
    (by dsimp only [s2, s1]; rw [sbUpd_ne _ (mkFin_ne (by show (9 : Nat) ≠ 7; decide)),
      sbUpd_ne _ (mkFin_ne (by show (9 : Nat) ≠ 7; decide))]; exact h9)
    (by dsimp only [s2, s1]; rw [sbUpd_ne _ (mkFin_ne (by show (10 : Nat) ≠ 7; decide)),
      sbUpd_ne _ (mkFin_ne (by show (10 : Nat) ≠ 7; decide))]; exact h10)
    hm2
  let s3 := sbUpd s2 r8 (List.replicate ((s2 r7).length ^ kt) true)
  have e4 := sb_unaryScaleConst ct
    (mkFin_ne (by show (8 : Nat) ≠ 1; decide) : r8 ≠ r1)
    (mkFin_ne (by show (8 : Nat) ≠ 6; decide) : r8 ≠ r6)
    (mkFin_ne (by show (1 : Nat) ≠ 6; decide) : r1 ≠ r6) s3
    (by dsimp only [s3, s2, s1]; rw [sbUpd_ne _ (mkFin_ne (by show (6 : Nat) ≠ 8; decide)),
      sbUpd_ne _ (mkFin_ne (by show (6 : Nat) ≠ 7; decide)),
      sbUpd_ne _ (mkFin_ne (by show (6 : Nat) ≠ 7; decide))]; exact h6)
  let s4 := sbUpd s3 r1 (List.replicate (ct * (s3 r8).length) true ++ s3 r1)
  have e5 := sb_clear r7 s4
  let s5 := sbUpd s4 r7 []
  have e6 := sb_clear r8 s5
  let s6 := sbUpd s5 r8 []
  have hs6_0 : s6 ⟨0, by omega⟩ = pkt := by
    dsimp only [s6, s5, s4, s3, s2, s1]
    rw [sbUpd_ne _ (mkFin_ne (by show (0 : Nat) ≠ 8; decide)),
      sbUpd_ne _ (mkFin_ne (by show (0 : Nat) ≠ 7; decide)),
      sbUpd_ne _ (mkFin_ne (by show (0 : Nat) ≠ 1; decide)),
      sbUpd_ne _ (mkFin_ne (by show (0 : Nat) ≠ 8; decide)),
      sbUpd_ne _ (mkFin_ne (by show (0 : Nat) ≠ 7; decide)),
      sbUpd_ne _ (mkFin_ne (by show (0 : Nat) ≠ 7; decide))]
    exact h0
  have hs6_1 : s6 ⟨1, by omega⟩ = List.replicate fuel true := by
    have hr8 : (sbUpd s2 r8 (List.replicate ((s2 r7).length ^ kt) true) r8).length = (pkt.length + 2) ^ kt := by
      simp [hs2_7]
    have hs3r1 : s3 r1 = [] := by
      dsimp only [s3, s2, s1]
      rw [sbUpd_ne _ (mkFin_ne (by show (1 : Nat) ≠ 8; decide)),
        sbUpd_ne _ (mkFin_ne (by show (1 : Nat) ≠ 7; decide)),
        sbUpd_ne _ (mkFin_ne (by show (1 : Nat) ≠ 7; decide))]
      exact h1
    dsimp only [s6, s5, s4]
    rw [sbUpd_ne _ (mkFin_ne (by show (1 : Nat) ≠ 8; decide)),
      sbUpd_ne _ (mkFin_ne (by show (1 : Nat) ≠ 7; decide)),
      sbUpd_self, hs3r1, List.append_nil]
    have hsl : (s3 r8).length = (pkt.length + 2) ^ kt := hr8
    rw [hsl]
  have hs6_lo : ∀ (j : Nat), 2 ≤ j → (hj6 : j ≤ 6) → s6 ⟨j, by omega⟩ = [] := by
    intro j hj2 hj6
    have hj : (⟨j, by omega⟩ : Fin (k + 11)) ≠ r8 ∧
        (⟨j, by omega⟩ : Fin (k + 11)) ≠ r7 ∧
        (⟨j, by omega⟩ : Fin (k + 11)) ≠ r1 :=
      ⟨Fin.ne_of_val_ne (by change j ≠ 8; omega),
       Fin.ne_of_val_ne (by change j ≠ 7; omega),
       Fin.ne_of_val_ne (by change j ≠ 1; omega)⟩
    dsimp only [s6, s5, s4, s3, s2, s1]
    rw [sbUpd_ne _ hj.1, sbUpd_ne _ hj.2.1, sbUpd_ne _ hj.2.2,
      sbUpd_ne _ hj.1, sbUpd_ne _ hj.2.1, sbUpd_ne _ hj.2.1]
    exact hclr ⟨j, by omega⟩ (by omega : 1 ≤ j) (by omega : j ≤ 10)
  obtain ⟨s7, hs7, hpres7⟩ := sb_simBM p (k + 4) fuel pkt s6 hs6_0 hs6_1
    (hs6_lo 2 (by decide) (by decide)) (hs6_lo 3 (by decide) (by decide))
    (hs6_lo 4 (by decide) (by decide)) (hs6_lo 5 (by decide) (by decide))
    (hs6_lo 6 (by decide) (by decide))
  have hsim : SB (sbSeq3 (sbSimBM p (k + 4))
      (sbRet (if flip then (0 : Fin 2) else 1))
      (sbRet (if flip then (1 : Fin 2) else 0))
      (sbRet (if flip then (1 : Fin 2) else 0)))
      s6 (if ans then 1 else 0) s7
      (8 * pkt.length + (fuel + 1) * (2 * p.length + 18) + 21) := by
    dsimp only [ans]
    have hsim_gen : ∀ r : Option Bool,
        SB (sbSimBM p (k + 4)) s6
          (match r with | some true => 0 | some false => 1 | none => 2)
          s7 (8 * pkt.length + (fuel + 1) * (2 * p.length + 18) + 20) →
        SB (sbSeq3 (sbSimBM p (k + 4))
            (sbRet (if flip then (0 : Fin 2) else 1))
            (sbRet (if flip then (1 : Fin 2) else 0))
            (sbRet (if flip then (1 : Fin 2) else 0)))
          s6 (if xor (r == some true) flip then 1 else 0) s7
          (8 * pkt.length + (fuel + 1) * (2 * p.length + 18) + 21) := by
      intro r hr
      cases r with
      | none =>
          cases flip <;> exact sb_weaken (sb_seq3_2 hr (sb_ret _ s7)) (by omega)
      | some b =>
          cases b <;> cases flip
          · exact sb_weaken (sb_seq3_1 hr (sb_ret _ s7)) (by omega)
          · exact sb_weaken (sb_seq3_1 hr (sb_ret _ s7)) (by omega)
          · exact sb_weaken (sb_seq3_0 hr (sb_ret _ s7)) (by omega)
          · exact sb_weaken (sb_seq3_0 hr (sb_ret _ s7)) (by omega)
    exact hsim_gen (bmEvaluate p pkt fuel) hs7
  have hall := sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6 hsim)))))
  let M := pkt.length + 2
  have hM2 : 2 ≤ M := by omega
  have hpow1 : M ^ kt ≤ M ^ (kt + 1) := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h1_pow : 1 ≤ M ^ (kt + 1) := Nat.one_le_pow (kt + 1) M (by omega)
  have hs3l : (s3 r8).length = M ^ kt := by simp [s3, hs2_7, M]
  have hs47 : (s4 r7).length = M := by
    dsimp only [s4, s3]
    rw [sbUpd_ne _ (mkFin_ne (by show (7 : Nat) ≠ 1; decide)),
      sbUpd_ne _ (mkFin_ne (by show (7 : Nat) ≠ 8; decide)), hs2_7]
  have hs58 : (s5 r8).length = M ^ kt := by
    dsimp only [s5, s4]
    rw [sbUpd_ne _ (mkFin_ne (by show (8 : Nat) ≠ 7; decide)),
      sbUpd_ne _ (mkFin_ne (by show (8 : Nat) ≠ 1; decide)), hs3l]
  have hb3 : (kt + 1) * ((s2 r7).length ^ kt * (7 * (s2 r7).length + 14) + 5) ≤
      (21 * (kt + 1) + 5 * kt + 5) * M ^ (kt + 1) := by
    rw [hs2_7]
    have h714 : 7 * M + 14 ≤ 14 * M := by omega
    have hprod : M ^ kt * (7 * M + 14) ≤ 14 * M ^ (kt + 1) := by
      calc M ^ kt * (7 * M + 14) ≤ M ^ kt * (14 * M) := Nat.mul_le_mul_left _ h714
        _ = 14 * M ^ (kt + 1) := by rw [Nat.pow_succ]; ring
    have hst : M ^ kt * (7 * M + 14) + 5 ≤ 19 * M ^ (kt + 1) := by omega
    calc (kt + 1) * (M ^ kt * (7 * M + 14) + 5) ≤ (kt + 1) * (19 * M ^ (kt + 1)) :=
          Nat.mul_le_mul_left _ hst
      _ = ((kt + 1) * 19) * M ^ (kt + 1) := by rw [← Nat.mul_assoc]
      _ ≤ (21 * (kt + 1) + 5 * kt + 5) * M ^ (kt + 1) := by
          apply Nat.mul_le_mul_right; omega
  have hb4 : ct * (7 * (s3 r8).length + 7) + 1 ≤ (14 * ct + 1) * M ^ (kt + 1) := by
    rw [hs3l]
    have : 7 * M ^ kt + 7 ≤ 14 * M ^ (kt + 1) := by omega
    calc ct * (7 * M ^ kt + 7) + 1 ≤ ct * (14 * M ^ (kt + 1)) + 1 * M ^ (kt + 1) := by
          exact Nat.add_le_add (Nat.mul_le_mul_left ct this) (by omega)
      _ = (14 * ct + 1) * M ^ (kt + 1) := by ring
  have hb_tot :
      7 * (st r0).length + 5 +
        (([true, true] : Word).length + 1 +
          ((kt + 1) * ((s2 r7).length ^ kt * (7 * (s2 r7).length + 14) + 5) +
            (ct * (7 * (s3 r8).length + 7) + 1 +
              (2 * (s4 r7).length + 2 +
                (2 * (s5 r8).length + 2 + (8 * pkt.length + (fuel + 1) * (2 * p.length + 18) + 21)))))) ≤
      (26 * kt + 16 * ct + (ct + 1) * (2 * p.length + 18) + 60) * M ^ (kt + 1) := by
    rw [h0, hs47, hs58]
    simp only [List.length_cons, List.length_nil]
    have hfuel_le : (fuel + 1) * (2 * p.length + 18) ≤ (ct + 1) * (2 * p.length + 18) * M ^ (kt + 1) := by
      have hf1 : fuel + 1 ≤ (ct + 1) * M ^ (kt + 1) := by
        dsimp only [fuel, M]; rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left ct hpow1) h1_pow
      calc (fuel + 1) * (2 * p.length + 18)
          ≤ ((ct + 1) * M ^ (kt + 1)) * (2 * p.length + 18) := Nat.mul_le_mul_right _ hf1
        _ = (ct + 1) * (2 * p.length + 18) * M ^ (kt + 1) := by ring
    have hlin_le : 7 * pkt.length + 5 + (2 + 1) + (2 * M + 2) + (2 * M ^ kt + 2) + (8 * pkt.length + 21) ≤
        26 * M ^ (kt + 1) := by
      have hM_le : M ≤ M ^ (kt + 1) := by
        calc M = M ^ 1 := (Nat.pow_one M).symm
          _ ≤ M ^ (kt + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb3 hb4) hfuel_le) hlin_le
    calc 7 * pkt.length + 5 + (1 + 1 + 1 +
          ((kt + 1) * ((s2 r7).length ^ kt * (7 * (s2 r7).length + 14) + 5) +
            (ct * (7 * (s3 r8).length + 7) + 1 +
              (2 * M + 2 + (2 * M ^ kt + 2 + (8 * pkt.length + (fuel + 1) * (2 * p.length + 18) + 21))))))
        = (kt + 1) * ((s2 r7).length ^ kt * (7 * (s2 r7).length + 14) + 5) +
            (ct * (7 * (s3 r8).length + 7) + 1) +
            (fuel + 1) * (2 * p.length + 18) +
            (7 * pkt.length + 5 + (2 + 1) + (2 * M + 2) + (2 * M ^ kt + 2) + (8 * pkt.length + 21)) := by omega
      _ ≤ (21 * (kt + 1) + 5 * kt + 5) * M ^ (kt + 1) + (14 * ct + 1) * M ^ (kt + 1) +
            (ct + 1) * (2 * p.length + 18) * M ^ (kt + 1) + 26 * M ^ (kt + 1) := hsum
      _ ≤ (26 * kt + 16 * ct + (ct + 1) * (2 * p.length + 18) + 60) * M ^ (kt + 1) := by
          rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
          apply Nat.mul_le_mul_right; omega
  refine ⟨s7, sb_weaken hall hb_tot, fun i hi => ?_⟩
  rw [hpres7 i (by omega)]
  have hi_ne : i ≠ r8 ∧ i ≠ r7 ∧ i ≠ r1 :=
    ⟨Fin.ne_of_val_ne (by change i.val ≠ 8; omega),
     Fin.ne_of_val_ne (by change i.val ≠ 7; omega),
     Fin.ne_of_val_ne (by change i.val ≠ 1; omega)⟩
  dsimp only [s6, s5, s4, s3, s2, s1]
  rw [sbUpd_ne _ hi_ne.1, sbUpd_ne _ hi_ne.2.1, sbUpd_ne _ hi_ne.2.2,
    sbUpd_ne _ hi_ne.1, sbUpd_ne _ hi_ne.2.1, sbUpd_ne _ hi_ne.2.1]

private def sbRunWithPrep {k : Nat} (prep : StackBlock (k + 11) 1) (p : Program) (ct kt : Nat)
    (flip : Bool) : StackBlock (k + 11) 2 :=
  sbSeq1 prep (sbClockedSim p ct kt k flip)

private theorem sb_runWithPrep_poly {k : Nat} (prep : StackBlock (k + 11) 1)
    (p : Program) (ct kt : Nat) (flip : Bool)
    (mapPkt : Word → Word) (C₀ d₀ : Nat)
    (hprep : ∀ pkt_out : Word,
      let st0 : SBState (k + 11) := fun i => if i.val = 0 then pkt_out else []
      ∃ st1, SB prep st0 0 st1 (C₀ * (pkt_out.length + 2) ^ d₀) ∧
        st1 ⟨0, by omega⟩ = mapPkt pkt_out ∧
        (∀ i : Fin (k + 11), 1 ≤ i.val → i.val ≤ 10 → st1 i = []) ∧
        (mapPkt pkt_out).length + 2 ≤ (C₀ + 1) * (pkt_out.length + 2) ^ d₀) :
    ∃ (p' : Program) (ct' kt' : Nat),
      ∀ pkt_out : Word,
        let pkt_in := mapPkt pkt_out
        bmEvaluate p' pkt_out (ct' * (pkt_out.length + 2) ^ kt') =
          some (xor (bmEvaluate p pkt_in (ct * (pkt_in.length + 2) ^ kt) == some true) flip) := by
  let C_sim := 26 * kt + 16 * ct + (ct + 1) * (2 * p.length + 18) + 60
  let C_tot := C₀ + C_sim * (C₀ + 1) ^ (kt + 1)
  let d_tot := max d₀ (d₀ * (kt + 1))
  refine sb_poly (by omega : 0 < k + 11) (sbRunWithPrep prep p ct kt flip)
    (fun pkt_out =>
      let pkt_in := mapPkt pkt_out
      xor (bmEvaluate p pkt_in (ct * (pkt_in.length + 2) ^ kt) == some true) flip)
    C_tot d_tot fun pkt_out => ?_
  obtain ⟨st1, hsb1, h0, hclr, hlen⟩ := hprep pkt_out
  obtain ⟨st2, hsb2, _⟩ := sb_clockedSim (p := p) (ct := ct) (kt := kt) flip (mapPkt pkt_out) st1 h0 hclr
  have hcomb := sb_seq1 hsb1 hsb2
  let M := pkt_out.length + 2
  have hM1 : 1 ≤ M := by omega
  have hpow_d0 : M ^ d₀ ≤ M ^ d_tot := Nat.pow_le_pow_right hM1 (Nat.le_max_left _ _)
  have hpow_dk : ((mapPkt pkt_out).length + 2) ^ (kt + 1) ≤ (C₀ + 1) ^ (kt + 1) * M ^ d_tot := by
    calc ((mapPkt pkt_out).length + 2) ^ (kt + 1)
        ≤ ((C₀ + 1) * M ^ d₀) ^ (kt + 1) := Nat.pow_le_pow_left hlen (kt + 1)
      _ = (C₀ + 1) ^ (kt + 1) * M ^ (d₀ * (kt + 1)) := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (C₀ + 1) ^ (kt + 1) * M ^ d_tot := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (Nat.le_max_right _ _))
  have hbd : C₀ * M ^ d₀ + C_sim * ((mapPkt pkt_out).length + 2) ^ (kt + 1) ≤ C_tot * M ^ d_tot := by
    calc C₀ * M ^ d₀ + C_sim * ((mapPkt pkt_out).length + 2) ^ (kt + 1)
        ≤ C₀ * M ^ d_tot + C_sim * ((C₀ + 1) ^ (kt + 1) * M ^ d_tot) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hpow_d0) (Nat.mul_le_mul_left _ hpow_dk)
      _ = C_tot * M ^ d_tot := by simp only [C_tot, Nat.add_mul, Nat.mul_assoc]
  exact ⟨st2, sb_weaken hcomb hbd⟩

/-- `SB` specification for `sbUnpackPair` on malformed packets (`unpackPairProof w = none`):
exits `1` in at most `6 * w.length + 10` steps. -/
theorem sb_unpackPair_none {k : Nat} {pkt u v scr : Fin k}
    (_h12 : pkt ≠ u) (h13 : pkt ≠ v) (h14 : pkt ≠ scr)
    (_h23 : u ≠ v) (_h24 : u ≠ scr) (h34 : v ≠ scr)
    (w : Word) (st : SBState k) (hpkt : st pkt = w) (hu : st u = []) (hv : st v = [])
    (hscr : st scr = []) (hnone : unpackPairProof w = none) :
    ∃ st', SB (sbUnpackPair k pkt u v scr) st 1 st' (6 * w.length + 10) ∧
      (∀ i : Fin k, i ≠ pkt → i ≠ u → i ≠ v → i ≠ scr → st' i = st i) ∧
      (st' pkt).length ≤ w.length ∧ (st' u).length = 0 ∧
      (st' v).length ≤ w.length ∧ (st' scr).length ≤ w.length + 1 := by
  let L1 : StackBlock k 1 :=
    .loop (sbIfPop pkt (sbRet 0) (sbSeq1 (.push scr false) (sbRet 0)) (sbSeq1 (.push scr true) (sbRet 1)))
  have hL1_all : ∀ (u₀ : Word) (s0 : SBState k), s0 pkt = u₀ →
      (∃ (a : Nat) (rest : Word), u₀ = List.replicate a true ++ false :: rest ∧
        SB L1 s0 0 (sbUpd (sbUpd s0 pkt rest) scr (false :: List.replicate a true ++ s0 scr)) (3 * a + 3)) ∨
      (u₀ = List.replicate u₀.length true ∧
        SB L1 s0 0 (sbUpd (sbUpd s0 pkt []) scr (List.replicate u₀.length true ++ s0 scr)) (3 * u₀.length + 2)) := by
    intro u₀; induction u₀ with
    | nil =>
        intro s0 hp0
        right; refine ⟨rfl, ?_⟩
        have heq : sbUpd (sbUpd s0 pkt []) scr (List.replicate 0 true ++ s0 scr) = s0 := by
          funext i; by_cases hc : i = scr
          · rw [hc]; simp [sbUpd]
          · by_cases hp : i = pkt
            · rw [hp]; simp [sbUpd, h14, hp0]
            · simp [sbUpd, hc, hp]
        rw [List.length_nil, heq]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty hp0 (sb_ret 0 s0))) (by omega)
    | cons b tl ih =>
        intro s0 hp0
        cases b with
        | false =>
            left; refine ⟨0, tl, rfl, ?_⟩
            let s1 := sbUpd s0 pkt tl
            let s2 := sbUpd s1 scr (false :: s1 scr)
            have heq : sbUpd (sbUpd s0 pkt tl) scr (false :: List.replicate 0 true ++ s0 scr) = s2 := by
              funext i; by_cases hc : i = scr <;> simp [s2, s1, sbUpd, hc, h14]
            rw [heq]
            exact sb_loop_exit (sb_ifPop_false hp0 (sb_seq1 (sb_push scr false s1) (sb_ret 0 s2)))
        | true =>
            let s1 := sbUpd s0 pkt tl
            let s2 := sbUpd s1 scr (true :: s1 scr)
            rcases ih s2 (by simp [s2, s1, h14]) with ⟨a, rest, htl, e⟩ | ⟨htl, e⟩
            · left; refine ⟨a + 1, rest, by simp [htl, List.replicate_succ], ?_⟩
              have heq : sbUpd (sbUpd s2 pkt rest) scr (false :: List.replicate a true ++ s2 scr) =
                  sbUpd (sbUpd s0 pkt rest) scr (false :: List.replicate (a + 1) true ++ s0 scr) := by
                funext i; by_cases hc : i = scr
                · rw [hc]; simp [s2, s1, h14, List.replicate_succ', List.append_assoc]
                · by_cases hp : i = pkt
                  · rw [hp]; simp [s2, s1, h14]
                  · simp [s2, s1, hc, hp]
              rw [heq] at e
              exact sb_weaken (sb_loop_step (sb_ifPop_true hp0 (sb_seq1 (sb_push scr true s1) (sb_ret 1 s2))) e)
                (by omega)
            · right
              refine ⟨by rw [htl]; simp only [List.length_cons, List.length_replicate,
                List.replicate_succ], ?_⟩
              have heq : sbUpd (sbUpd s2 pkt []) scr (List.replicate tl.length true ++ s2 scr) =
                  sbUpd (sbUpd s0 pkt []) scr (List.replicate (tl.length + 1) true ++ s0 scr) := by
                funext i; by_cases hc : i = scr
                · rw [hc]; simp [s2, s1, h14, List.replicate_succ', List.append_assoc]
                · by_cases hp : i = pkt
                  · rw [hp]; simp [s2, s1, h14]
                  · simp [s2, s1, hc, hp]
              rw [heq] at e
              exact sb_weaken (sb_loop_step (sb_ifPop_true hp0 (sb_seq1 (sb_push scr true s1) (sb_ret 1 s2))) e)
                (by simp only [List.length_cons]; omega)
  let B2 : StackBlock k 2 :=
    sbIfPop scr (sbSeq1 (.push scr false) (sbRet 0)) (sbRet 0)
      (sbIfPop pkt (sbRet 0) (sbSeq1 (.push v false) (sbRet 1)) (sbSeq1 (.push v true) (sbRet 1)))
  let L2 : StackBlock k 1 := .loop B2
  have hL2_short : ∀ (n : Nat) (rest : Word) (s0 : SBState k),
      rest.length < n → s0 scr = List.replicate n true → s0 pkt = rest →
      ∃ sr, SB L2 s0 0 sr (4 * rest.length + 3) ∧
        sr scr = List.replicate (n - rest.length - 1) true ∧
        (∀ i : Fin k, i ≠ pkt → i ≠ v → i ≠ scr → sr i = s0 i) ∧
        (sr pkt).length ≤ rest.length ∧
        (sr v).length ≤ (s0 v).length + rest.length := by
    intro n rest; induction rest generalizing n with
    | nil =>
        intro s0 hn hsc hp0
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hsc' : s0 scr = true :: List.replicate n' true := by simpa [List.replicate_succ] using hsc
        refine ⟨sbUpd s0 scr (List.replicate n' true),
          sb_weaken (sb_loop_exit (sb_ifPop_true hsc' (sb_ifPop_empty (by simp [h14, hp0]) (sb_ret 0 _))))
            (by omega),
          by simp, fun i _ _ his => sbUpd_ne s0 his _, ?_, ?_⟩
        · rw [sbUpd_ne _ h14, hp0]
        · rw [sbUpd_ne _ h34]; exact Nat.le_refl _
    | cons c tl ih =>
        intro s0 hn hsc hp0
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hsc' : s0 scr = true :: List.replicate n' true := by simpa [List.replicate_succ] using hsc
        let s1 := sbUpd s0 scr (List.replicate n' true)
        let s2 := sbUpd s1 pkt tl
        let s3 := sbUpd s2 v (c :: s2 v)
        obtain ⟨sr, hsr, hsr_c, hsr_pres, hsr_pkt, hsr_v⟩ :=
          ih n' s3 (by simp only [List.length_cons] at hn; omega)
            (by simp [s3, s2, s1, h34.symm, h14]) (by simp [s3, s2, h13])
        have hp1 : s1 pkt = c :: tl := by simp [s1, h14, hp0]
        have hstep : SB B2 s0 (1 : Fin 2) s3 4 := by
          cases c
          · exact sb_ifPop_true hsc' (sb_ifPop_false hp1 (sb_seq1 (sb_push v false s2) (sb_ret (1 : Fin 2) s3)))
          · exact sb_ifPop_true hsc' (sb_ifPop_true hp1 (sb_seq1 (sb_push v true s2) (sb_ret (1 : Fin 2) s3)))
        refine ⟨sr, sb_weaken (sb_loop_step hstep hsr) (by simp only [List.length_cons]; omega), ?_, ?_, ?_, ?_⟩
        · rw [hsr_c, List.length_cons, Nat.succ_sub_succ]
        · intro i hip hiv his
          rw [hsr_pres i hip hiv his]
          dsimp only [s3, s2, s1]
          rw [sbUpd_ne _ hiv, sbUpd_ne _ hip, sbUpd_ne _ his]
        · exact Nat.le_trans hsr_pkt (by simp only [List.length_cons]; omega)
        · have hs3v : (s3 v).length = (s0 v).length + 1 := by
            dsimp only [s3, s2, s1]
            rw [sbUpd_self, sbUpd_ne _ h13.symm, sbUpd_ne _ h34, List.length_cons]
          simp only [List.length_cons]
          omega
  rcases hL1_all w st hpkt with ⟨a, rest, hw_eq, e1⟩ | ⟨hw_eq, e1⟩
  · have hlt : rest.length < a := by
      by_contra hge
      have hle : a ≤ rest.length := Nat.le_of_not_lt hge
      have hta : (rest.take a).length = a := List.length_take_of_le hle
      have htd : rest.take a ++ rest.drop a = rest := List.take_append_drop a rest
      have hpair : pairProof (rest.take a) (rest.drop a) = List.replicate a true ++ false :: rest := by
        simp only [pairProof, SATCertificate.unary, hta, List.append_assoc, List.cons_append,
          List.nil_append, htd]
      have hp : unpackPairProof w = some (rest.take a, rest.drop a) := by
        rw [hw_eq, ← hpair]
        exact unpackPairProof_pairProof (rest.take a) (rest.drop a)
      rw [hp] at hnone; cases hnone
    have hw_decomp : w.length = a + 1 + rest.length := by
      rw [hw_eq, List.length_append, List.length_replicate, List.length_cons]; omega
    let s1 := sbUpd (sbUpd st pkt rest) scr (false :: List.replicate a true ++ st scr)
    have hs1c : s1 scr = false :: List.replicate a true := by simp [s1, hscr]
    let s2 := sbUpd s1 scr (List.replicate a true)
    obtain ⟨sr, e2, hsr_c, hsr_pres, hsr_pkt, hsr_v⟩ :=
      hL2_short a rest s2 hlt (by simp [s2]) (by simp [s2, s1, h14])
    have hs2u : s2 u = [] := by
      dsimp only [s2, s1]; rw [sbUpd_ne _ _h24, sbUpd_ne _ _h24, sbUpd_ne _ _h12.symm, hu]
    have hs2v : s2 v = [] := by
      dsimp only [s2, s1]; rw [sbUpd_ne _ h34, sbUpd_ne _ h34, sbUpd_ne _ h13.symm, hv]
    cases hsr : sr scr with
    | nil =>
        refine ⟨sr, sb_weaken (sb_seq1 e1 (sb_ifPop_false hs1c (sb_seq1 e2 (sb_ifPop_empty hsr (sb_ret 1 sr)))))
          (by omega), fun i hip _ hiv his => ?_, ?_, ?_, ?_, ?_⟩
        · rw [hsr_pres i hip hiv his]
          dsimp only [s2, s1]
          rw [sbUpd_ne _ his, sbUpd_ne _ his, sbUpd_ne _ hip]
        · omega
        · rw [hsr_pres u _h12.symm _h23 _h24, hs2u]; rfl
        · rw [hs2v, List.length_nil, Nat.zero_add] at hsr_v; omega
        · rw [hsr, List.length_nil]; exact Nat.zero_le _
    | cons c tl =>
        cases c
        · have hfalse : (false :: tl).head? = (List.replicate (a - rest.length - 1) true).head? := by
            rw [← hsr, hsr_c]
          cases hd : a - rest.length - 1 with
          | zero => rw [hd] at hfalse; cases hfalse
          | succ m => rw [hd, List.replicate_succ] at hfalse; cases hfalse
        · refine ⟨sbUpd sr scr tl, sb_weaken (sb_seq1 e1 (sb_ifPop_false hs1c
            (sb_seq1 e2 (sb_ifPop_true hsr (sb_ret 1 _)))))
            (by omega), fun i hip _ hiv his => ?_, ?_, ?_, ?_, ?_⟩
          · rw [sbUpd_ne _ his, hsr_pres i hip hiv his]
            dsimp only [s2, s1]
            rw [sbUpd_ne _ his, sbUpd_ne _ his, sbUpd_ne _ hip]
          · rw [sbUpd_ne _ h14]; omega
          · rw [sbUpd_ne _ _h24, hsr_pres u _h12.symm _h23 _h24, hs2u]; rfl
          · rw [sbUpd_ne _ h34]; rw [hs2v, List.length_nil, Nat.zero_add] at hsr_v; omega
          · have htl_len : tl.length + 1 = a - rest.length - 1 := by
              have hc := congrArg List.length hsr
              rw [hsr_c, List.length_cons, List.length_replicate] at hc; exact hc.symm
            rw [sbUpd_self]; omega
  · let s1 := sbUpd (sbUpd st pkt []) scr (List.replicate w.length true ++ st scr)
    cases hlen : w.length with
    | zero =>
        have h1c : s1 scr = [] := by simp [s1, hlen, hscr]
        refine ⟨s1, sb_weaken (sb_seq1 e1 (sb_ifPop_empty h1c (sb_ret 1 s1))) (by omega),
          fun i hip _ _ his => ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [s1]; rw [sbUpd_ne _ his, sbUpd_ne _ hip]
        · dsimp only [s1]; rw [sbUpd_ne _ h14, sbUpd_self, List.length_nil]
        · dsimp only [s1]; rw [sbUpd_ne _ _h24, sbUpd_ne _ _h12.symm, hu]; rfl
        · dsimp only [s1]; rw [sbUpd_ne _ h34, sbUpd_ne _ h13.symm, hv, List.length_nil]
        · rw [h1c, List.length_nil]; exact Nat.zero_le _
    | succ n' =>
        have h1c : s1 scr = true :: List.replicate n' true := by simp [s1, hlen, hscr, List.replicate_succ]
        refine ⟨sbUpd s1 scr (List.replicate n' true),
          sb_weaken (sb_seq1 e1 (sb_ifPop_true h1c (sb_ret 1 _))) (by omega),
          fun i hip _ _ his => ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [s1]; rw [sbUpd_ne _ his, sbUpd_ne _ his, sbUpd_ne _ hip]
        · rw [sbUpd_ne _ h14]; dsimp only [s1]; rw [sbUpd_ne _ h14, sbUpd_self, List.length_nil]; exact Nat.zero_le _
        · rw [sbUpd_ne _ _h24]; dsimp only [s1]; rw [sbUpd_ne _ _h24, sbUpd_ne _ _h12.symm, hu]; rfl
        · rw [sbUpd_ne _ h34]; dsimp only [s1]; rw [sbUpd_ne _ h34, sbUpd_ne _ h13.symm, hv, List.length_nil]
          exact Nat.zero_le _
        · rw [sbUpd_self, List.length_replicate]; omega

/-- Total 2-exit `StackBlock` swapping `(u, v)` in `bmTuple3 x u v` (`r0` -> `bmTuple3 x v u`)
while exiting `1` on valid nested packets and `0` on malformed packets. -/
private def sbSwapTuple3 : StackBlock 16 2 :=
  let r0 : Fin 16 := 0; let r11 : Fin 16 := 11; let r12 : Fin 16 := 12
  let r13 : Fin 16 := 13; let r14 : Fin 16 := 14; let r15 : Fin 16 := 15
  sbSeq2 (sbUnpackPair 16 r0 r11 r12 r13)
    (sbSeq2 (sbUnpackPair 16 r12 r13 r14 r15)
      (sbSeq1 (sbPackPair 16 r14 r13 r12 r15)
        (sbSeq1 (sbPackPair 16 r11 r12 r0 r15)
          (sbSeq1 (sbClear 16 r11)
            (sbSeq1 (sbClear 16 r12)
              (sbSeq1 (sbClear 16 r13) (sbSeq1 (sbClear 16 r14) (sbRet 1)))))))
      (sbRet 0))
    (sbRet 0)

private theorem parseUnary_eq_some : ∀ {z : Word} {n : Nat} {rest : Word},
    SATCertificate.parseUnary z = some (n, rest) → z = SATCertificate.unary n ++ rest
  | [], _, _, h => by simp [SATCertificate.parseUnary] at h
  | false :: _, n, rest, h => by
      simp only [SATCertificate.parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
  | true :: tl, n, rest, h => by
      simp only [SATCertificate.parseUnary] at h
      cases hp : SATCertificate.parseUnary tl with
      | none => rw [hp] at h; cases h
      | some p =>
          rw [hp] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih := parseUnary_eq_some hp
          simp only [SATCertificate.unary, List.replicate_succ, List.cons_append]
          exact congrArg (List.cons true) ih

private theorem unpackPairProof_sound {z x y : Word}
    (h : unpackPairProof z = some (x, y)) : z = pairProof x y := by
  simp only [unpackPairProof, bind] at h
  cases hp : SATCertificate.parseUnary z with
  | none => rw [hp] at h; cases h
  | some p =>
      rw [hp, Option.bind_some] at h
      rcases p with ⟨n, rest⟩
      cases hd : decide (n ≤ rest.length) with
      | false =>
          have hn : ¬ (n ≤ rest.length) := of_decide_eq_false hd
          simp only [hn, ↓reduceIte] at h; cases h
      | true =>
          have hle : n ≤ rest.length := of_decide_eq_true hd
          simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have hz := parseUnary_eq_some hp
          rw [hz, pairProof, List.length_take_of_le hle, List.append_assoc, List.take_append_drop]

/-- Swap-and-simulate `StackBlock` mapping `p` on `bmTuple3 x u v` to `p` on `bmTuple3 x v u`
(optional output negation via `flip`). -/
private def sbSwapSim (p : Program) (ct kt : Nat) (flip : Bool) : StackBlock 16 2 :=
  sbSeq2 sbSwapTuple3 (sbRet 0) (sbClockedSim p ct kt 5 flip)

private theorem sbSwapSim_poly (p : Program) (ct kt : Nat) (flip : Bool) :
    ∃ (p' : Program) (ct' kt' : Nat),
      ∀ pkt : Word,
        bmEvaluate p' pkt (ct' * (pkt.length + 2) ^ kt') =
          some (match unpackPairProof pkt with
            | some (x, uv) => match unpackPairProof uv with
              | some (u, v) =>
                  let pkt' := bmTuple3 x v u
                  xor (bmEvaluate p pkt' (ct * (pkt'.length + 2) ^ kt) == some true) flip
              | none => false
            | none => false) := by
  let C_sim := 26 * kt + 16 * ct + (ct + 1) * (2 * p.length + 18) + 60
  let C_tot := 80 + C_sim * 81 ^ (kt + 1)
  let d_tot := kt + 1
  refine sb_poly (by decide : 0 < 16) (sbSwapSim p ct kt flip) _ C_tot d_tot fun pkt => ?_
  let st0 : SBState 16 := fun i => if i.val = 0 then pkt else []
  let r0 : Fin 16 := 0; let r11 : Fin 16 := 11; let r12 : Fin 16 := 12
  let r13 : Fin 16 := 13; let r14 : Fin 16 := 14; let r15 : Fin 16 := 15
  cases hp1 : unpackPairProof pkt with
  | none =>
      obtain ⟨st1, hsb1, _, _, _, _, _⟩ := sb_unpackPair_none (by decide : r0 ≠ r11) (by decide : r0 ≠ r12)
        (by decide : r0 ≠ r13) (by decide : r11 ≠ r12) (by decide : r11 ≠ r13) (by decide : r12 ≠ r13)
        pkt st0 rfl rfl rfl rfl hp1
      have hbad : SB sbSwapTuple3 st0 0 st1 (80 * (pkt.length + 2) ^ 1) :=
        sb_weaken (sb_seq2_1 hsb1 (sb_ret (0 : Fin 2) st1)) (by rw [Nat.pow_one]; omega)
      have hrun : SB (sbSwapSim p ct kt flip) st0 0 st1 (80 * (pkt.length + 2) ^ 1 + 1) :=
        sb_seq2_0 hbad (sb_ret (0 : Fin 2) st1)
      have h1_pow : 1 ≤ (pkt.length + 2) ^ d_tot := Nat.one_le_pow _ _ (by omega)
      have hlin : (pkt.length + 2) ^ 1 ≤ (pkt.length + 2) ^ d_tot := by
        rw [Nat.pow_one]; exact Nat.le_self_pow (by omega) _
      refine ⟨st1, sb_weaken hrun ?_⟩
      dsimp only [C_tot]
      calc 80 * (pkt.length + 2) ^ 1 + 1
          ≤ 80 * (pkt.length + 2) ^ d_tot + 1 * (pkt.length + 2) ^ d_tot :=
            Nat.add_le_add (Nat.mul_le_mul_left 80 hlin) (by omega)
        _ ≤ C_tot * (pkt.length + 2) ^ d_tot := by
            rw [← Nat.add_mul]; apply Nat.mul_le_mul_right
            have hpow81 : 1 ≤ 81 ^ (kt + 1) := Nat.one_le_pow _ _ (by omega)
            have hCpos : 1 ≤ C_sim := by dsimp only [C_sim]; omega
            have hCmul : 1 ≤ C_sim * 81 ^ (kt + 1) := Nat.mul_le_mul hCpos hpow81
            omega
  | some p1 =>
      rcases p1 with ⟨x, uv⟩
      have hpkt_eq : pkt = pairProof x uv := unpackPairProof_sound hp1
      have e1 := sb_unpackPair_some (by decide : r0 ≠ r11) (by decide : r0 ≠ r12) (by decide : r0 ≠ r13)
        (by decide : r11 ≠ r12) (by decide : r11 ≠ r13) (by decide : r12 ≠ r13) x uv st0
        hpkt_eq rfl rfl rfl
      let s1 := sbUpd (sbUpd (sbUpd st0 r0 []) r11 x) r12 uv
      cases hp2 : unpackPairProof uv with
      | none =>
          obtain ⟨st2, hsb2, _, _, _, _, _⟩ := sb_unpackPair_none (by decide : r12 ≠ r13) (by decide : r12 ≠ r14)
            (by decide : r12 ≠ r15) (by decide : r13 ≠ r14) (by decide : r13 ≠ r15) (by decide : r14 ≠ r15)
            uv s1 (by simp [s1, r12, r11, r0])
            (by simp [s1, st0, r13, r12, r11, r0])
            (by simp [s1, st0, r14, r12, r11, r0])
            (by simp [s1, st0, r15, r12, r11, r0]) hp2
          have hpkt_len : (pairProof x uv).length = pkt.length := by rw [← hpkt_eq]
          have huv_le : uv.length ≤ pkt.length := by
            rw [hpkt_eq, pairProof_length]; omega
          have hbad : SB sbSwapTuple3 st0 0 st2 (80 * (pkt.length + 2) ^ 1) :=
            sb_weaken (sb_seq2_0 e1 (sb_seq2_1 hsb2 (sb_ret (0 : Fin 2) st2)))
              (by rw [hpkt_len, Nat.pow_one]; omega)
          have hrun : SB (sbSwapSim p ct kt flip) st0 0 st2 (80 * (pkt.length + 2) ^ 1 + 1) :=
            sb_seq2_0 hbad (sb_ret (0 : Fin 2) st2)
          have h1_pow : 1 ≤ (pkt.length + 2) ^ d_tot := Nat.one_le_pow _ _ (by omega)
          have hlin : (pkt.length + 2) ^ 1 ≤ (pkt.length + 2) ^ d_tot := by
            rw [Nat.pow_one]; exact Nat.le_self_pow (by omega) _
          dsimp only
          have hmatch :
              (match unpackPairProof uv with
                | some (u, v) =>
                    let pkt' := bmTuple3 x v u
                    bmEvaluate p pkt' (ct * (pkt'.length + 2) ^ kt) == some true ^^ flip
                | none => false) = false := by
            rw [hp2]
          rw [hmatch]
          refine ⟨st2, sb_weaken hrun ?_⟩
          have hpow81 : 1 ≤ 81 ^ (kt + 1) := Nat.one_le_pow _ _ (by omega)
          have hCpos : 1 ≤ C_sim := by dsimp only [C_sim]; omega
          have hCmul : 1 ≤ C_sim * 81 ^ (kt + 1) := Nat.mul_le_mul hCpos hpow81
          calc 80 * (pkt.length + 2) ^ 1 + 1 ≤ 80 * (pkt.length + 2) ^ d_tot + 1 * (pkt.length + 2) ^ d_tot :=
              Nat.add_le_add (Nat.mul_le_mul_left 80 hlin) (by omega)
            _ ≤ C_tot * (pkt.length + 2) ^ d_tot := by
              rw [← Nat.add_mul]; apply Nat.mul_le_mul_right; dsimp only [C_tot]; omega
      | some p2 =>
          rcases p2 with ⟨u, v⟩
          have huv_eq : uv = pairProof u v := unpackPairProof_sound hp2
          have hpkt3 : pkt = bmTuple3 x u v := by rw [hpkt_eq, huv_eq]; rfl
          have e2 := sb_unpackPair_some (by decide : r12 ≠ r13) (by decide : r12 ≠ r14) (by decide : r12 ≠ r15)
            (by decide : r13 ≠ r14) (by decide : r13 ≠ r15) (by decide : r14 ≠ r15) u v s1
            (by simp [s1, huv_eq, r12, r11, r0])
            (by simp [s1, st0, r13, r12, r11, r0])
            (by simp [s1, st0, r14, r12, r11, r0])
            (by simp [s1, st0, r15, r12, r11, r0])
          let s2 := sbUpd (sbUpd (sbUpd s1 r12 []) r13 u) r14 v
          have e3 := sb_packPair (by decide : r14 ≠ r12) (by decide : r14 ≠ r15) (by decide : r13 ≠ r12)
            (by decide : r13 ≠ r15) (by decide : r12 ≠ r15) s2
            (by simp [s2, s1, st0, r15, r14, r13, r12, r11, r0])
          let s3 := sbUpd s2 r12 (pairProof v u ++ s2 r12)
          have hs3_11 : s3 r11 = x := by simp [s3, s2, s1, r14, r13, r12, r11, r0]
          have hs3_12 : s3 r12 = pairProof v u := by simp [s3, s2, r14, r13, r12]
          have hs3_0 : s3 r0 = [] := by simp [s3, s2, s1, r14, r13, r12, r11, r0]
          have e4 := sb_packPair (by decide : r11 ≠ r0) (by decide : r11 ≠ r15) (by decide : r12 ≠ r0)
            (by decide : r12 ≠ r15) (by decide : r0 ≠ r15) s3
            (by simp [s3, s2, s1, st0, r15, r14, r13, r12, r11, r0])
          let s4 := sbUpd s3 r0 (bmTuple3 x v u)
          have e4' : SB (sbPackPair 16 r11 r12 r0 r15) s3 0 s4
              (14 * (s3 r11).length + 7 * (s3 r12).length + 20) := by
            simpa only [s4, hs3_11, hs3_12, hs3_0, List.append_nil, bmTuple3] using e4
          have e5 := sb_clear r11 s4; let s5 := sbUpd s4 r11 []
          have e6 := sb_clear r12 s5; let s6 := sbUpd s5 r12 []
          have e7 := sb_clear r13 s6; let s7 := sbUpd s6 r13 []
          have e8 := sb_clear r14 s7; let s8 := sbUpd s7 r14 []
          have hswap : SB sbSwapTuple3 st0 1 s8 (80 * (pkt.length + 2) ^ 1) := by
            have hc : SB sbSwapTuple3 st0 1 s8
                ((6 * (pairProof x uv).length + 10) +
                  ((6 * (pairProof u v).length + 10) +
                    ((14 * (s2 r14).length + 7 * (s2 r13).length + 20) +
                      ((14 * (s3 r11).length + 7 * (s3 r12).length + 20) +
                        ((2 * (s4 r11).length + 2) +
                          ((2 * (s5 r12).length + 2) +
                            ((2 * (s6 r13).length + 2) + ((2 * (s7 r14).length + 2) + 1)))))))) :=
              sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 e3 (sb_seq1 e4'
                (sb_seq1 e5 (sb_seq1 e6 (sb_seq1 e7 (sb_seq1 e8 (sb_ret (1 : Fin 2) s8))))))))
            have hx_le : x.length ≤ pkt.length := by rw [hpkt3, bmTuple3_length]; omega
            have hu_le : u.length ≤ pkt.length := by rw [hpkt3, bmTuple3_length]; omega
            have hv_le : v.length ≤ pkt.length := by rw [hpkt3, bmTuple3_length]; omega
            have huv_le : (pairProof u v).length ≤ pkt.length := by
              rw [hpkt3, bmTuple3_length, pairProof_length]; omega
            have hvu_le : (pairProof v u).length ≤ 2 * pkt.length := by
              rw [hpkt3, bmTuple3_length, pairProof_length]; omega
            have hpkt_len : (pairProof x uv).length = pkt.length := by rw [← hpkt_eq]
            have huv_eq_len : (pairProof u v).length ≤ pkt.length := huv_le
            have hl14 : (s2 r14).length = v.length := by simp [s2]
            have hl13 : (s2 r13).length = u.length := by simp [s2, r14, r13]
            have hl11 : (s3 r11).length = x.length := hs3_11 ▸ rfl
            have hl12 : (s3 r12).length = (pairProof v u).length := hs3_12 ▸ rfl
            have hl411 : (s4 r11).length = x.length := by simp [s4, hs3_11, r11, r0]
            have hl512 : (s5 r12).length = (pairProof v u).length := by simp [s5, s4, hs3_12, r12, r11, r0]
            have hl613 : (s6 r13).length = u.length := by simp [s6, s5, s4, s3, s2, r14, r13, r12, r11, r0]
            have hl714 : (s7 r14).length = v.length := by simp [s7, s6, s5, s4, s3, s2, r14, r13, r12, r11, r0]
            refine sb_weaken hc ?_
            rw [hl14, hl13, hl11, hl12, hl411, hl512, hl613, hl714, hpkt_len, Nat.pow_one]
            omega
          have hs8_0 : s8 r0 = bmTuple3 x v u := by
            dsimp only [s8, s7, s6, s5, s4]
            rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
              sbUpd_ne _ (by decide), sbUpd_self]
          have hs8_clr : ∀ i : Fin 16, 1 ≤ i.val → i.val ≤ 10 → s8 i = [] := by
            intro i hi1 hi10
            have hne : i ≠ r14 ∧ i ≠ r13 ∧ i ≠ r12 ∧ i ≠ r11 ∧ i ≠ r0 :=
              ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
               Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
            have hi0 : i.val ≠ 0 := by omega
            dsimp only [s8, s7, s6, s5, s4, s3, s2, s1, st0]
            rw [sbUpd_ne _ hne.1, sbUpd_ne _ hne.2.1, sbUpd_ne _ hne.2.2.1, sbUpd_ne _ hne.2.2.2.1,
              sbUpd_ne _ hne.2.2.2.2, sbUpd_ne _ hne.2.2.1,
              sbUpd_ne _ hne.1, sbUpd_ne _ hne.2.1, sbUpd_ne _ hne.2.2.1,
              sbUpd_ne _ hne.2.2.1, sbUpd_ne _ hne.2.2.2.1, sbUpd_ne _ hne.2.2.2.2]
            simp only [hi0, ↓reduceIte]
          obtain ⟨sf, hsf, _⟩ := sb_clockedSim (p := p) (ct := ct) (kt := kt) flip (bmTuple3 x v u) s8 hs8_0 hs8_clr
          have hcomb : SB (sbSwapSim p ct kt flip) st0
              (if xor (bmEvaluate p (bmTuple3 x v u) (ct * ((bmTuple3 x v u).length + 2) ^ kt) == some true) flip
               then 1 else 0)
              sf (80 * (pkt.length + 2) ^ 1 +
                (26 * kt + 16 * ct + (ct + 1) * (2 * p.length + 18) + 60) *
                  ((bmTuple3 x v u).length + 2) ^ (kt + 1)) :=
            sb_seq2_1 hswap hsf
          have hlen_swap : (bmTuple3 x v u).length + 2 ≤ 81 * (pkt.length + 2) := by
            rw [hpkt3]; simp only [bmTuple3_length]; omega
          have hpow_swap : ((bmTuple3 x v u).length + 2) ^ (kt + 1) ≤ 81 ^ (kt + 1) * (pkt.length + 2) ^ d_tot := by
            calc ((bmTuple3 x v u).length + 2) ^ (kt + 1)
                ≤ (81 * (pkt.length + 2)) ^ (kt + 1) := Nat.pow_le_pow_left hlen_swap _
              _ = 81 ^ (kt + 1) * (pkt.length + 2) ^ d_tot := Nat.mul_pow 81 _ _
          have hlin_pkt : (pkt.length + 2) ^ 1 ≤ (pkt.length + 2) ^ d_tot := by
            rw [Nat.pow_one]; exact Nat.le_self_pow (by omega) _
          dsimp only
          have hmatch :
              (match unpackPairProof uv with
                | some (u', v') =>
                    let pkt' := bmTuple3 x v' u'
                    bmEvaluate p pkt' (ct * (pkt'.length + 2) ^ kt) == some true ^^ flip
                | none => false) =
                (bmEvaluate p (bmTuple3 x v u) (ct * ((bmTuple3 x v u).length + 2) ^ kt) ==
                  some true ^^ flip) := by
            rw [hp2]
          rw [hmatch]
          refine ⟨sf, sb_weaken hcomb ?_⟩
          calc 80 * (pkt.length + 2) ^ 1 + C_sim * ((bmTuple3 x v u).length + 2) ^ (kt + 1)
              ≤ 80 * (pkt.length + 2) ^ d_tot + C_sim * (81 ^ (kt + 1) * (pkt.length + 2) ^ d_tot) :=
                Nat.add_le_add (Nat.mul_le_mul_left 80 hlin_pkt) (Nat.mul_le_mul_left C_sim hpow_swap)
            _ = C_tot * (pkt.length + 2) ^ d_tot := by
                simp only [C_tot, Nat.add_mul, Nat.mul_assoc]

/-- Uniform clocked `InBM_O2P` is closed under complement. -/
theorem inBM_O2P_complement {L : Word → Bool} (h : InBM_O2P L) : InBM_O2P (fun x => !L x) := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  obtain ⟨p', ct', kt', hp'⟩ := sbSwapSim_poly (bmInvertProgram p) (ct + 1) kt false
  refine ⟨p', c₂, k₂, c₁, k₁, ct', kt', fun n => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hp n
  refine ⟨v, u, hv, hu, fun x hx => ?_⟩
  constructor
  · intro hnx v' hv'
    have hLx : L x = false := by cases hL : L x with | false => rfl | true => simp [hL] at hnx
    have hev := bmEvaluate_bmInvertProgram ((hspec x hx).2 hLx v' hv')
    have hle : ct * ((bmTuple3 x v' v).length + 2) ^ kt + 1 ≤
        (ct + 1) * ((bmTuple3 x v' v).length + 2) ^ kt := by
      have h1 : 1 ≤ ((bmTuple3 x v' v).length + 2) ^ kt := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hev' := bmEvaluate_mono_fuel hle hev
    have h' := hp' (bmTuple3 x v v')
    have hu1 : unpackPairProof (bmTuple3 x v v') = some (x, bmTuple2 v v') := unpackPairProof_bmTuple2 _ _
    have hu2 : unpackPairProof (bmTuple2 v v') = some (v, v') := unpackPairProof_bmTuple2 _ _
    rw [hu1] at h'; dsimp only at h'; rw [hu2] at h'; dsimp only at h'
    rw [hev'] at h'
    simpa using h'
  · intro hnx u' hu'
    have hLx : L x = true := by cases hL : L x with | true => rfl | false => simp [hL] at hnx
    have hev := bmEvaluate_bmInvertProgram ((hspec x hx).1 hLx u' hu')
    have hle : ct * ((bmTuple3 x u u').length + 2) ^ kt + 1 ≤
        (ct + 1) * ((bmTuple3 x u u').length + 2) ^ kt := by
      have h1 : 1 ≤ ((bmTuple3 x u u').length + 2) ^ kt := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hev' := bmEvaluate_mono_fuel hle hev
    have h' := hp' (bmTuple3 x u' u)
    have hu1 : unpackPairProof (bmTuple3 x u' u) = some (x, bmTuple2 u' u) := unpackPairProof_bmTuple2 _ _
    have hu2 : unpackPairProof (bmTuple2 u' u) = some (u', u) := unpackPairProof_bmTuple2 _ _
    rw [hu1] at h'; dsimp only at h'; rw [hu2] at h'; dsimp only at h'
    rw [hev'] at h'
    simpa using h'

/-- Uniform clocked `InBM_S2P` is closed under complement. -/
theorem inBM_S2P_complement {L : Word → Bool} (h : InBM_S2P L) : InBM_S2P (fun x => !L x) := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  obtain ⟨p', ct', kt', hp'⟩ := sbSwapSim_poly (bmInvertProgram p) (ct + 1) kt false
  refine ⟨p', c₂, k₂, c₁, k₁, ct', kt', fun x => ?_⟩
  constructor
  · intro hnx
    have hLx : L x = false := by cases hL : L x with | false => rfl | true => simp [hL] at hnx
    obtain ⟨v, hv, hfalse⟩ := (hp x).2 hLx
    refine ⟨v, hv, fun v' hv' => ?_⟩
    have hev := bmEvaluate_bmInvertProgram (hfalse v' hv')
    have hle : ct * ((bmTuple3 x v' v).length + 2) ^ kt + 1 ≤
        (ct + 1) * ((bmTuple3 x v' v).length + 2) ^ kt := by
      have h1 : 1 ≤ ((bmTuple3 x v' v).length + 2) ^ kt := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hev' := bmEvaluate_mono_fuel hle hev
    have h' := hp' (bmTuple3 x v v')
    have hu1 : unpackPairProof (bmTuple3 x v v') = some (x, bmTuple2 v v') := unpackPairProof_bmTuple2 _ _
    have hu2 : unpackPairProof (bmTuple2 v v') = some (v, v') := unpackPairProof_bmTuple2 _ _
    rw [hu1] at h'; dsimp only at h'; rw [hu2] at h'; dsimp only at h'
    rw [hev'] at h'
    simpa using h'
  · intro hnx
    have hLx : L x = true := by cases hL : L x with | true => rfl | false => simp [hL] at hnx
    obtain ⟨u, hu, htrue⟩ := (hp x).1 hLx
    refine ⟨u, hu, fun u' hu' => ?_⟩
    have hev := bmEvaluate_bmInvertProgram (htrue u' hu')
    have hle : ct * ((bmTuple3 x u u').length + 2) ^ kt + 1 ≤
        (ct + 1) * ((bmTuple3 x u u').length + 2) ^ kt := by
      have h1 : 1 ≤ ((bmTuple3 x u u').length + 2) ^ kt := Nat.one_le_pow _ _ (by omega)
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hev' := bmEvaluate_mono_fuel hle hev
    have h' := hp' (bmTuple3 x u' u)
    have hu1 : unpackPairProof (bmTuple3 x u' u) = some (x, bmTuple2 u' u) := unpackPairProof_bmTuple2 _ _
    have hu2 : unpackPairProof (bmTuple2 u' u) = some (u', u) := unpackPairProof_bmTuple2 _ _
    rw [hu1] at h'; dsimp only at h'; rw [hu2] at h'; dsimp only at h'
    rw [hev'] at h'
    simpa using h'

/-- Uniform clocked `InBM_S2P` implies uniform clocked `InBM_Pi2`. -/
theorem inBM_S2P_implies_inBM_Pi2 {L : Word → Bool} (h : InBM_S2P L) : InBM_Pi2 L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  obtain ⟨p', ct', kt', hp'⟩ := sbSwapSim_poly p ct kt false
  refine ⟨p', c₂, k₂, c₁, k₁, ct', kt', fun x => ?_⟩
  rw [(inBM_S2P_simultaneous_iff hp x).2]
  constructor
  · intro hall v hv
    obtain ⟨u, hu, htrue⟩ := hall v hv
    refine ⟨u, hu, ?_⟩
    have h' := hp' (bmTuple3 x v u)
    have hu1 : unpackPairProof (bmTuple3 x v u) = some (x, bmTuple2 v u) := unpackPairProof_bmTuple2 _ _
    have hu2 : unpackPairProof (bmTuple2 v u) = some (v, u) := unpackPairProof_bmTuple2 _ _
    rw [hu1] at h'; dsimp only at h'; rw [hu2] at h'; dsimp only at h'
    dsimp only at htrue
    rw [htrue] at h'
    simpa using h'
  · intro hall v hv
    obtain ⟨u, hu, htrue⟩ := hall v hv
    refine ⟨u, hu, ?_⟩
    have h' := hp' (bmTuple3 x v u)
    have hu1 : unpackPairProof (bmTuple3 x v u) = some (x, bmTuple2 v u) := unpackPairProof_bmTuple2 _ _
    have hu2 : unpackPairProof (bmTuple2 v u) = some (v, u) := unpackPairProof_bmTuple2 _ _
    rw [hu1] at h'; dsimp only at h'; rw [hu2] at h'; dsimp only at h'
    dsimp only at htrue
    rw [h'] at htrue
    cases hev : bmEvaluate p (bmTuple3 x u v) (ct * ((bmTuple3 x u v).length + 2) ^ kt) with
    | none => rw [hev] at htrue; cases htrue
    | some b =>
        cases b with
        | false => rw [hev] at htrue; simp at htrue
        | true => dsimp only; exact hev

/-- Uniform clocked `InBM_O2P` implies uniform clocked `InBM_Pi2`. -/
theorem inBM_O2P_implies_inBM_Pi2 {L : Word → Bool} (h : InBM_O2P L) : InBM_Pi2 L :=
  inBM_S2P_implies_inBM_Pi2 (inBM_O2P_implies_inBM_S2P h)

/-! ### Projection Blocks (`sbFirstOf2`, `sbDropLastOf3`, `sbDropLastOf4`) and Uniform Inclusions -/

/-- Pure packet map extracting `x` from `bmTuple2 x u` (returning `[]` on malformed packets). -/
private def mapFirstOf2 (pkt : Word) : Word :=
  match unpackPairProof pkt with
  | some (x, _) => x
  | none => []

/-- `StackBlock 16 1` replacing `bmTuple2 x u` on `r0` with `x` (`[]` on malformed packets). -/
private def sbFirstOf2 : StackBlock 16 1 :=
  let r0 : Fin 16 := 0; let r11 : Fin 16 := 11; let r12 : Fin 16 := 12; let r13 : Fin 16 := 13
  sbSeq2 (sbUnpackPair 16 r0 r11 r12 r13)
    (sbSeq1 (sbCopyWord 16 r11 r0 r13) (sbSeq1 (sbClear 16 r11) (sbClear 16 r12)))
    (sbSeq1 (sbClear 16 r0) (sbSeq1 (sbClear 16 r11) (sbSeq1 (sbClear 16 r12) (sbClear 16 r13))))

private theorem sb_firstOf2 (pkt : Word) :
    let st0 : SBState 16 := fun i => if i.val = 0 then pkt else []
    ∃ st1, SB sbFirstOf2 st0 0 st1 (25 * (pkt.length + 2) ^ 1) ∧
      st1 ⟨0, by decide⟩ = mapFirstOf2 pkt ∧
      (∀ i : Fin 16, 1 ≤ i.val → i.val ≤ 10 → st1 i = []) ∧
      (mapFirstOf2 pkt).length + 2 ≤ 26 * (pkt.length + 2) ^ 1 := by
  let st0 : SBState 16 := fun i => if i.val = 0 then pkt else []
  let r0 : Fin 16 := 0; let r11 : Fin 16 := 11; let r12 : Fin 16 := 12; let r13 : Fin 16 := 13
  cases hp : unpackPairProof pkt with
  | none =>
      obtain ⟨sa, hsa, hpres, hl0, hl11, hl12, hl13⟩ :=
        sb_unpackPair_none (by decide : r0 ≠ r11) (by decide : r0 ≠ r12)
          (by decide : r0 ≠ r13) (by decide : r11 ≠ r12) (by decide : r11 ≠ r13)
          (by decide : r12 ≠ r13) pkt st0 rfl rfl rfl rfl hp
      let s1 := sbUpd sa r0 []; let s2 := sbUpd s1 r11 []
      let s3 := sbUpd s2 r12 []; let s4 := sbUpd s3 r13 []
      have hc : SB sbFirstOf2 st0 0 s4
          ((6 * pkt.length + 10) +
            ((2 * (sa r0).length + 2) +
              ((2 * (s1 r11).length + 2) + ((2 * (s2 r12).length + 2) + (2 * (s3 r13).length + 2))))) :=
        sb_seq2_1 hsa
          (sb_seq1 (sb_clear r0 sa) (sb_seq1 (sb_clear r11 s1)
            (sb_seq1 (sb_clear r12 s2) (sb_clear r13 s3))))
      have hmap : mapFirstOf2 pkt = [] := by simp [mapFirstOf2, hp]
      have hs1_11 : (s1 r11).length = (sa r11).length := by simp [s1, r11, r0]
      have hs2_12 : (s2 r12).length = (sa r12).length := by simp [s2, s1, r12, r11, r0]
      have hs3_13 : (s3 r13).length = (sa r13).length := by simp [s3, s2, s1, r13, r12, r11, r0]
      refine ⟨s4, sb_weaken hc ?_, ?_, ?_, ?_⟩
      · rw [hs1_11, hs2_12, hs3_13, Nat.pow_one]; omega
      · rw [hmap]; simp [s4, s3, s2, s1, r13, r12, r11, r0]
      · intro i hi1 hi10
        have hne : i ≠ r13 ∧ i ≠ r12 ∧ i ≠ r11 ∧ i ≠ r0 :=
          ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
           Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
        have hi0 : i.val ≠ 0 := by omega
        dsimp only [s4, s3, s2, s1]
        rw [sbUpd_ne _ hne.1, sbUpd_ne _ hne.2.1, sbUpd_ne _ hne.2.2.1, sbUpd_ne _ hne.2.2.2]
        rw [hpres i hne.2.2.2 hne.2.2.1 hne.2.1 hne.1]
        dsimp only [st0]; simp only [hi0, ↓reduceIte]
      · rw [hmap, List.length_nil, Nat.pow_one]; omega
  | some p1 =>
      rcases p1 with ⟨x, u⟩
      have hpkt_eq : pkt = pairProof x u := unpackPairProof_sound hp
      have hpkt_len : pkt.length = 2 * x.length + u.length + 1 := by
        rw [hpkt_eq, pairProof_length]
      have e1 := sb_unpackPair_some (by decide : r0 ≠ r11) (by decide : r0 ≠ r12)
        (by decide : r0 ≠ r13) (by decide : r11 ≠ r12) (by decide : r11 ≠ r13)
        (by decide : r12 ≠ r13) x u st0 hpkt_eq rfl rfl rfl
      let s1 := sbUpd (sbUpd (sbUpd st0 r0 []) r11 x) r12 u
      have e2 := sb_copyWord (by decide : r11 ≠ r0) (by decide : r11 ≠ r13)
        (by decide : r0 ≠ r13) s1 (by simp [s1, st0, r13, r12, r11, r0])
      let s2 := sbUpd s1 r0 (s1 r11 ++ s1 r0)
      have e3 := sb_clear r11 s2; let s3 := sbUpd s2 r11 []
      have e4 := sb_clear r12 s3; let s4 := sbUpd s3 r12 []
      have hc : SB sbFirstOf2 st0 0 s4
          ((6 * (pairProof x u).length + 10) +
            ((7 * (s1 r11).length + 5) + ((2 * (s2 r11).length + 2) + (2 * (s3 r12).length + 2)))) :=
        sb_seq2_0 e1 (sb_seq1 e2 (sb_seq1 e3 e4))
      have hmap : mapFirstOf2 pkt = x := by simp [mapFirstOf2, hp]
      have hs1_11 : s1 r11 = x := by simp [s1, r12, r11]
      have hs2_11 : s2 r11 = x := by simp [s2, hs1_11, r11, r0]
      have hs3_12 : s3 r12 = u := by simp [s3, s2, s1, r12, r11, r0]
      refine ⟨s4, sb_weaken hc ?_, ?_, ?_, ?_⟩
      · rw [← hpkt_eq, hs1_11, hs2_11, hs3_12, Nat.pow_one]; omega
      · rw [hmap]; simp [s4, s3, s2, s1, r12, r11, r0]
      · intro i hi1 hi10
        have hi0 : i.val ≠ 0 := by omega
        have hne : i ≠ r12 ∧ i ≠ r11 ∧ i ≠ r0 :=
          ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
        dsimp only [s4, s3, s2, s1, st0]
        rw [sbUpd_ne _ hne.1, sbUpd_ne _ hne.2.1, sbUpd_ne _ hne.2.2,
          sbUpd_ne _ hne.1, sbUpd_ne _ hne.2.1, sbUpd_ne _ hne.2.2]
        simp only [hi0, ↓reduceIte]
      · rw [hmap, Nat.pow_one]; omega

/-- Constructive fixed-witness (`u = []`) lifting of `InBM_P` to a two-argument clocked verifier. -/
private theorem bm_P_lift_NP_nil {L : Word → Bool} (h : InBM_P L) :
    ∃ (p' : Program) (ct' kt' : Nat), ∀ x u : Word,
      let pkt := bmTuple2 x u
      bmEvaluate p' pkt (ct' * (pkt.length + 2) ^ kt') = some (L x) := by
  rcases h with ⟨p, ct, kt, hp⟩
  obtain ⟨p', ct', kt', hp'⟩ := sb_runWithPrep_poly (k := 5) sbFirstOf2 p ct kt false
    mapFirstOf2 25 1 fun pkt => sb_firstOf2 pkt
  refine ⟨p', ct', kt', fun x u => ?_⟩
  have hrun := hp' (bmTuple2 x u)
  have hu : unpackPairProof (bmTuple2 x u) = some (x, u) := unpackPairProof_bmTuple2 x u
  have hmap : mapFirstOf2 (bmTuple2 x u) = x := by simp [mapFirstOf2, hu]
  rw [hmap] at hrun
  simpa [hp x] using hrun

/-- Uniform clocked `InBM_P` implies uniform clocked `InBM_NP` (`[propext, Quot.sound]`). -/
theorem inBM_P_implies_inBM_NP {L : Word → Bool} (h : InBM_P L) : InBM_NP L := by
  obtain ⟨p', ct', kt', hp'⟩ := bm_P_lift_NP_nil h
  refine ⟨p', 0, 0, ct', kt', fun x => ?_⟩
  constructor
  · intro hLx
    refine ⟨[], Nat.zero_le _, ?_⟩
    simpa [hLx] using hp' x []
  · rintro ⟨u, _, hacc⟩
    have hu := hp' x u
    dsimp only at hacc
    rw [hu] at hacc
    exact Option.some.inj hacc

/-- Pure packet map mapping `bmTuple3 x u v` to `bmTuple2 x u` (`[]` on malformed packets). -/
private def mapDropLastOf3 (pkt : Word) : Word :=
  match unpackPairProof pkt with
  | some (x, uv) =>
      match unpackPairProof uv with
      | some (u, _) => bmTuple2 x u
      | none => []
  | none => []

/-- `StackBlock 16 1` dropping `v` from `bmTuple3 x u v` (`r0 ↦ bmTuple2 x u`, `[]` if malformed). -/
private def sbDropLastOf3 : StackBlock 16 1 :=
  let r0 : Fin 16 := 0; let r11 : Fin 16 := 11; let r12 : Fin 16 := 12
  let r13 : Fin 16 := 13; let r14 : Fin 16 := 14; let r15 : Fin 16 := 15
  let clrAll := sbSeq1 (sbClear 16 r0) (sbSeq1 (sbClear 16 r11)
    (sbSeq1 (sbClear 16 r12) (sbSeq1 (sbClear 16 r13) (sbSeq1 (sbClear 16 r14) (sbClear 16 r15)))))
  sbSeq2 (sbUnpackPair 16 r0 r11 r12 r13)
    (sbSeq2 (sbUnpackPair 16 r12 r13 r14 r15)
      (sbSeq1 (sbPackPair 16 r11 r13 r0 r15)
        (sbSeq1 (sbClear 16 r11) (sbSeq1 (sbClear 16 r12) (sbSeq1 (sbClear 16 r13) (sbClear 16 r14)))))
      clrAll)
    clrAll

private theorem sb_dropLastOf3 (pkt : Word) :
    let st0 : SBState 16 := fun i => if i.val = 0 then pkt else []
    ∃ st1, SB sbDropLastOf3 st0 0 st1 (55 * (pkt.length + 2) ^ 1) ∧
      st1 ⟨0, by decide⟩ = mapDropLastOf3 pkt ∧
      (∀ i : Fin 16, 1 ≤ i.val → i.val ≤ 10 → st1 i = []) ∧
      (mapDropLastOf3 pkt).length + 2 ≤ 56 * (pkt.length + 2) ^ 1 := by
  let st0 : SBState 16 := fun i => if i.val = 0 then pkt else []
  let r0 : Fin 16 := 0; let r11 : Fin 16 := 11; let r12 : Fin 16 := 12
  let r13 : Fin 16 := 13; let r14 : Fin 16 := 14; let r15 : Fin 16 := 15
  let clrAll : StackBlock 16 1 := sbSeq1 (sbClear 16 r0) (sbSeq1 (sbClear 16 r11)
    (sbSeq1 (sbClear 16 r12) (sbSeq1 (sbClear 16 r13) (sbSeq1 (sbClear 16 r14) (sbClear 16 r15)))))
  have hclrAll : ∀ (sa : SBState 16) (L : Nat),
      (sa r0).length ≤ L → (sa r11).length ≤ L → (sa r12).length ≤ L →
      (sa r13).length ≤ L + 1 → (sa r14).length ≤ L → (sa r15).length ≤ L + 1 →
      (∀ i : Fin 16, 1 ≤ i.val → i.val ≤ 10 → sa i = []) →
      ∃ sf, SB clrAll sa 0 sf (12 * L + 16) ∧ sf r0 = [] ∧
        ∀ i : Fin 16, 1 ≤ i.val → i.val ≤ 10 → sf i = [] := by
    intro sa L h0 h11 h12 h13 h14 h15 hlo
    let s1 := sbUpd sa r0 []; let s2 := sbUpd s1 r11 []
    let s3 := sbUpd s2 r12 []; let s4 := sbUpd s3 r13 []
    let s5 := sbUpd s4 r14 []; let s6 := sbUpd s5 r15 []
    have hc : SB clrAll sa 0 s6
        ((2 * (sa r0).length + 2) + ((2 * (s1 r11).length + 2) + ((2 * (s2 r12).length + 2) +
          ((2 * (s3 r13).length + 2) + ((2 * (s4 r14).length + 2) + (2 * (s5 r15).length + 2)))))) :=
      sb_seq1 (sb_clear r0 sa) (sb_seq1 (sb_clear r11 s1) (sb_seq1 (sb_clear r12 s2)
        (sb_seq1 (sb_clear r13 s3) (sb_seq1 (sb_clear r14 s4) (sb_clear r15 s5)))))
    have hs1 : (s1 r11).length = (sa r11).length := by simp [s1, r11, r0]
    have hs2 : (s2 r12).length = (sa r12).length := by simp [s2, s1, r12, r11, r0]
    have hs3 : (s3 r13).length = (sa r13).length := by simp [s3, s2, s1, r13, r12, r11, r0]
    have hs4 : (s4 r14).length = (sa r14).length := by simp [s4, s3, s2, s1, r14, r13, r12, r11, r0]
    have hs5 : (s5 r15).length = (sa r15).length := by simp [s5, s4, s3, s2, s1, r15, r14, r13, r12, r11, r0]
    refine ⟨s6, sb_weaken hc (by rw [hs1, hs2, hs3, hs4, hs5]; omega), ?_, ?_⟩
    · simp [s6, s5, s4, s3, s2, s1, r15, r14, r13, r12, r11, r0]
    · intro i hi1 hi10
      have hne : i ≠ r15 ∧ i ≠ r14 ∧ i ≠ r13 ∧ i ≠ r12 ∧ i ≠ r11 ∧ i ≠ r0 :=
        ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
         Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
      dsimp only [s6, s5, s4, s3, s2, s1]
      rw [sbUpd_ne _ hne.1, sbUpd_ne _ hne.2.1, sbUpd_ne _ hne.2.2.1, sbUpd_ne _ hne.2.2.2.1,
        sbUpd_ne _ hne.2.2.2.2.1, sbUpd_ne _ hne.2.2.2.2.2]
      exact hlo i hi1 hi10
  cases hp1 : unpackPairProof pkt with
  | none =>
      obtain ⟨sa, hsa, hpres, hl0, hl11, hl12, hl13⟩ :=
        sb_unpackPair_none (by decide : r0 ≠ r11) (by decide : r0 ≠ r12) (by decide : r0 ≠ r13)
          (by decide : r11 ≠ r12) (by decide : r11 ≠ r13) (by decide : r12 ≠ r13)
          pkt st0 rfl rfl rfl rfl hp1
      have hlo : ∀ i : Fin 16, 1 ≤ i.val → i.val ≤ 10 → sa i = [] := by
        intro i hi1 hi10
        have hi0 : i.val ≠ 0 := by omega
        rw [hpres i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
          (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
        dsimp only [st0]; simp only [hi0, ↓reduceIte]
      have h14 : (sa r14).length ≤ pkt.length := by
        rw [hpres r14 (by decide) (by decide) (by decide) (by decide)]; simp [st0, r14]
      have h15 : (sa r15).length ≤ pkt.length + 1 := by
        rw [hpres r15 (by decide) (by decide) (by decide) (by decide)]; simp [st0, r15]
      obtain ⟨sf, hsf, hsf0, hsflo⟩ :=
        hclrAll sa pkt.length hl0 (by omega) hl12 hl13 h14 h15 hlo
      have hmap : mapDropLastOf3 pkt = [] := by simp [mapDropLastOf3, hp1]
      refine ⟨sf, sb_weaken (sb_seq2_1 hsa hsf) (by rw [Nat.pow_one]; omega), ?_, hsflo, ?_⟩
      · rw [hmap]; exact hsf0
      · rw [hmap, List.length_nil, Nat.pow_one]; omega
  | some p1 =>
      rcases p1 with ⟨x, uv⟩
      have hpkt_eq : pkt = pairProof x uv := unpackPairProof_sound hp1
      have e1 := sb_unpackPair_some (by decide : r0 ≠ r11) (by decide : r0 ≠ r12)
        (by decide : r0 ≠ r13) (by decide : r11 ≠ r12) (by decide : r11 ≠ r13)
        (by decide : r12 ≠ r13) x uv st0 hpkt_eq rfl rfl rfl
      let s1 := sbUpd (sbUpd (sbUpd st0 r0 []) r11 x) r12 uv
      have hx_le : x.length ≤ pkt.length := by rw [hpkt_eq, pairProof_length]; omega
      have huv_le : uv.length ≤ pkt.length := by rw [hpkt_eq, pairProof_length]; omega
      have hpkt_len : (pairProof x uv).length = pkt.length := by rw [← hpkt_eq]
      cases hp2 : unpackPairProof uv with
      | none =>
          obtain ⟨sb, hsb, hpres, hl12, hl13, hl14, hl15⟩ :=
            sb_unpackPair_none (by decide : r12 ≠ r13) (by decide : r12 ≠ r14) (by decide : r12 ≠ r15)
              (by decide : r13 ≠ r14) (by decide : r13 ≠ r15) (by decide : r14 ≠ r15)
              uv s1 (by simp [s1, r12, r11, r0]) (by simp [s1, st0, r13, r12, r11, r0])
              (by simp [s1, st0, r14, r12, r11, r0]) (by simp [s1, st0, r15, r12, r11, r0]) hp2
          have hlo : ∀ i : Fin 16, 1 ≤ i.val → i.val ≤ 10 → sb i = [] := by
            intro i hi1 hi10
            have hi0 : i.val ≠ 0 := by omega
            rw [hpres i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
              (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
            dsimp only [s1, st0]
            rw [sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 12; omega)),
              sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 11; omega)),
              sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 0; omega))]
            simp only [hi0, ↓reduceIte]
          have hb0 : (sb r0).length ≤ pkt.length := by
            rw [hpres r0 (by decide) (by decide) (by decide) (by decide)]; simp [s1, r12, r11, r0]
          have hb11 : (sb r11).length ≤ pkt.length := by
            rw [hpres r11 (by decide) (by decide) (by decide) (by decide)]; simp [s1, r12, r11]; omega
          obtain ⟨sf, hsf, hsf0, hsflo⟩ :=
            hclrAll sb pkt.length hb0 hb11 (by omega) (by omega) (by omega) (by omega) hlo
          have hmap : mapDropLastOf3 pkt = [] := by simp [mapDropLastOf3, hp1, hp2]
          have hc : SB sbDropLastOf3 st0 0 sf
              ((6 * (pairProof x uv).length + 10) + ((6 * uv.length + 10) + (12 * pkt.length + 16))) :=
            sb_seq2_0 e1 (sb_seq2_1 hsb hsf)
          refine ⟨sf, sb_weaken hc (by rw [hpkt_len, Nat.pow_one]; omega), ?_, hsflo, ?_⟩
          · rw [hmap]; exact hsf0
          · rw [hmap, List.length_nil, Nat.pow_one]; omega
      | some p2 =>
          rcases p2 with ⟨u, v⟩
          have huv_eq : uv = pairProof u v := unpackPairProof_sound hp2
          have hpkt3 : pkt = bmTuple3 x u v := by rw [hpkt_eq, huv_eq]; rfl
          have e2 := sb_unpackPair_some (by decide : r12 ≠ r13) (by decide : r12 ≠ r14)
            (by decide : r12 ≠ r15) (by decide : r13 ≠ r14) (by decide : r13 ≠ r15)
            (by decide : r14 ≠ r15) u v s1 (by simp [s1, huv_eq, r12, r11, r0])
            (by simp [s1, st0, r13, r12, r11, r0]) (by simp [s1, st0, r14, r12, r11, r0])
            (by simp [s1, st0, r15, r12, r11, r0])
          let s2 := sbUpd (sbUpd (sbUpd s1 r12 []) r13 u) r14 v
          have e3 := sb_packPair (by decide : r11 ≠ r0) (by decide : r11 ≠ r15)
            (by decide : r13 ≠ r0) (by decide : r13 ≠ r15) (by decide : r0 ≠ r15) s2
            (by simp [s2, s1, st0, r15, r14, r13, r12, r11, r0])
          let s3 := sbUpd s2 r0 (bmTuple2 x u)
          have hs2_11 : s2 r11 = x := by simp [s2, s1, r14, r13, r12, r11]
          have hs2_13 : s2 r13 = u := by simp [s2, r14, r13]
          have hs2_0 : s2 r0 = [] := by simp [s2, s1, r14, r13, r12, r11, r0]
          have e3' : SB (sbPackPair 16 r11 r13 r0 r15) s2 0 s3
              (14 * (s2 r11).length + 7 * (s2 r13).length + 20) := by
            simpa only [s3, hs2_11, hs2_13, hs2_0, List.append_nil, bmTuple2] using e3
          have e4 := sb_clear r11 s3; let s4 := sbUpd s3 r11 []
          have e5 := sb_clear r12 s4; let s5 := sbUpd s4 r12 []
          have e6 := sb_clear r13 s5; let s6 := sbUpd s5 r13 []
          have e7 := sb_clear r14 s6; let s7 := sbUpd s6 r14 []
          have hc : SB sbDropLastOf3 st0 0 s7
              ((6 * (pairProof x uv).length + 10) +
                ((6 * (pairProof u v).length + 10) +
                  ((14 * (s2 r11).length + 7 * (s2 r13).length + 20) +
                    ((2 * (s3 r11).length + 2) + ((2 * (s4 r12).length + 2) +
                      ((2 * (s5 r13).length + 2) + (2 * (s6 r14).length + 2))))))) :=
            sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 e3' (sb_seq1 e4 (sb_seq1 e5 (sb_seq1 e6 e7)))))
          have hu_le : u.length ≤ pkt.length := by rw [hpkt3, bmTuple3_length]; omega
          have hv_le : v.length ≤ pkt.length := by rw [hpkt3, bmTuple3_length]; omega
          have huv_len : (pairProof u v).length ≤ pkt.length := by
            rw [hpkt3, bmTuple3_length, pairProof_length]; omega
          have hs3_11 : (s3 r11).length = x.length := by simp [s3, hs2_11, r11, r0]
          have hs4_12 : (s4 r12).length = 0 := by simp [s4, s3, s2, r14, r13, r12, r11, r0]
          have hs5_13 : (s5 r13).length = u.length := by simp [s5, s4, s3, hs2_13, r13, r12, r11, r0]
          have hs6_14 : (s6 r14).length = v.length := by simp [s6, s5, s4, s3, s2, r14, r13, r12, r11, r0]
          have hmap : mapDropLastOf3 pkt = bmTuple2 x u := by simp [mapDropLastOf3, hp1, hp2]
          refine ⟨s7, sb_weaken hc ?_, ?_, ?_, ?_⟩
          · rw [hpkt_len, hs2_11, hs2_13, hs3_11, hs4_12, hs5_13, hs6_14, Nat.pow_one]; omega
          · rw [hmap]; simp [s7, s6, s5, s4, s3, r14, r13, r12, r11, r0]
          · intro i hi1 hi10
            have hi0 : i.val ≠ 0 := by omega
            have hne : i ≠ r14 ∧ i ≠ r13 ∧ i ≠ r12 ∧ i ≠ r11 ∧ i ≠ r0 :=
              ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
               Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
            dsimp only [s7, s6, s5, s4, s3, s2, s1, st0]
            rw [sbUpd_ne _ hne.1, sbUpd_ne _ hne.2.1, sbUpd_ne _ hne.2.2.1, sbUpd_ne _ hne.2.2.2.1,
              sbUpd_ne _ hne.2.2.2.2, sbUpd_ne _ hne.1, sbUpd_ne _ hne.2.1, sbUpd_ne _ hne.2.2.1,
              sbUpd_ne _ hne.2.2.1, sbUpd_ne _ hne.2.2.2.1, sbUpd_ne _ hne.2.2.2.2]
            simp only [hi0, ↓reduceIte]
          · rw [hmap, bmTuple2_length, Nat.pow_one]; omega

/-- Uniform clocked `InBM_NP` implies uniform clocked `InBM_S2P` (`[propext, Quot.sound]`). -/
theorem inBM_NP_implies_inBM_S2P {L : Word → Bool} (h : InBM_NP L) : InBM_S2P L := by
  rcases h with ⟨p, c₁, k₁, ct, kt, hp⟩
  obtain ⟨p', ct', kt', hp'⟩ := sb_runWithPrep_poly (k := 5) sbDropLastOf3 p ct kt false
    mapDropLastOf3 55 1 fun pkt => sb_dropLastOf3 pkt
  refine ⟨p', c₁, k₁, 0, 0, ct', kt', fun x => ?_⟩
  have hsim : ∀ u v : Word,
      let pkt := bmTuple3 x u v
      bmEvaluate p' pkt (ct' * (pkt.length + 2) ^ kt') =
        some (bmEvaluate p (bmTuple2 x u) (ct * ((bmTuple2 x u).length + 2) ^ kt) == some true) := by
    intro u v
    have hrun := hp' (bmTuple3 x u v)
    have h1 : unpackPairProof (bmTuple3 x u v) = some (x, bmTuple2 u v) := unpackPairProof_bmTuple2 _ _
    have h2 : unpackPairProof (bmTuple2 u v) = some (u, v) := unpackPairProof_bmTuple2 _ _
    have hmap : mapDropLastOf3 (bmTuple3 x u v) = bmTuple2 x u := by
      simp [mapDropLastOf3, h1, h2]
    rw [hmap] at hrun
    simpa using hrun
  constructor
  · intro hLx
    obtain ⟨u, hu, htrue⟩ := (hp x).1 hLx
    refine ⟨u, hu, fun v _ => ?_⟩
    dsimp only at htrue
    have hs := hsim u v
    dsimp only at hs
    rw [htrue] at hs
    exact hs
  · intro hLx
    refine ⟨[], Nat.zero_le _, fun u hu => ?_⟩
    have hnot : bmEvaluate p (bmTuple2 x u) (ct * ((bmTuple2 x u).length + 2) ^ kt) ≠ some true := by
      intro htrue
      have ht : L x = true := (hp x).2 ⟨u, hu, htrue⟩
      rw [hLx] at ht; cases ht
    have hbeq : (bmEvaluate p (bmTuple2 x u) (ct * ((bmTuple2 x u).length + 2) ^ kt) == some true) = false := by
      cases hev : bmEvaluate p (bmTuple2 x u) (ct * ((bmTuple2 x u).length + 2) ^ kt) with
      | none => rfl
      | some b =>
          cases b with
          | false => rfl
          | true => exact absurd hev hnot
    have hs := hsim u []
    dsimp only at hs
    rw [hbeq] at hs
    exact hs

/-- Uniform clocked `InBM_NP` implies uniform clocked `InBM_Sigma2` (`[propext, Quot.sound]`). -/
theorem inBM_NP_implies_inBM_Sigma2 {L : Word → Bool} (h : InBM_NP L) : InBM_Sigma2 L :=
  inBM_S2P_implies_inBM_Sigma2 (inBM_NP_implies_inBM_S2P h)

/-- Uniform clocked `InBM_P` implies uniform clocked `InBM_O2P` (`[propext, Quot.sound]`). -/
theorem inBM_P_implies_inBM_O2P {L : Word → Bool} (h : InBM_P L) : InBM_O2P L := by
  obtain ⟨p1, ct1, kt1, hp1⟩ := bm_P_lift_NP_nil h
  obtain ⟨p', ct', kt', hp'⟩ := sb_runWithPrep_poly (k := 5) sbDropLastOf3 p1 ct1 kt1 false
    mapDropLastOf3 55 1 fun pkt => sb_dropLastOf3 pkt
  refine ⟨p', 0, 0, 0, 0, ct', kt', fun n => ⟨[], [], Nat.zero_le _, Nat.zero_le _, fun x _ => ?_⟩⟩
  have hsim : ∀ u' v' : Word,
      bmEvaluate p' (bmTuple3 x u' v') (ct' * ((bmTuple3 x u' v').length + 2) ^ kt') = some (L x) := by
    intro u' v'
    have hrun := hp' (bmTuple3 x u' v')
    have h1 : unpackPairProof (bmTuple3 x u' v') = some (x, bmTuple2 u' v') := unpackPairProof_bmTuple2 _ _
    have h2 : unpackPairProof (bmTuple2 u' v') = some (u', v') := unpackPairProof_bmTuple2 _ _
    have hmap : mapDropLastOf3 (bmTuple3 x u' v') = bmTuple2 x u' := by simp [mapDropLastOf3, h1, h2]
    rw [hmap] at hrun
    have htr := hp1 x u'
    dsimp only at htr hrun
    rw [htr] at hrun
    cases hLx : L x <;> simpa [hLx] using hrun
  exact ⟨fun hLx v' _ => by simpa [hLx] using hsim [] v', fun hLx u' _ => by simpa [hLx] using hsim u' []⟩

/-- Uniform clocked `InBM_NP_Advice1` implies `InBM_S2P_Advice1` (`[propext, Quot.sound]`). -/
theorem inBM_NP_Advice1_implies_inBM_S2P_Advice1 {L : Word → Bool} (h : InBM_NP_Advice1 L) :
    InBM_S2P_Advice1 L := by
  rcases h with ⟨p, a, c₁, k₁, ct, kt, hp⟩
  obtain ⟨p', ct', kt', hp'⟩ := sb_runWithPrep_poly (k := 5) sbDropLastOf3 p ct kt false
    mapDropLastOf3 55 1 fun pkt => sb_dropLastOf3 pkt
  refine ⟨p', a, c₁, k₁, 0, 0, ct', kt', fun x => ?_⟩
  have hsim : ∀ u v : Word,
      let pkt := bmTuple3 (a x.length :: x) u v
      bmEvaluate p' pkt (ct' * (pkt.length + 2) ^ kt') =
        some (bmEvaluate p (bmTuple2 (a x.length :: x) u)
          (ct * ((bmTuple2 (a x.length :: x) u).length + 2) ^ kt) == some true) := by
    intro u v
    have hrun := hp' (bmTuple3 (a x.length :: x) u v)
    have h1 : unpackPairProof (bmTuple3 (a x.length :: x) u v) =
        some (a x.length :: x, bmTuple2 u v) := unpackPairProof_bmTuple2 _ _
    have h2 : unpackPairProof (bmTuple2 u v) = some (u, v) := unpackPairProof_bmTuple2 _ _
    have hmap : mapDropLastOf3 (bmTuple3 (a x.length :: x) u v) = bmTuple2 (a x.length :: x) u := by
      simp [mapDropLastOf3, h1, h2]
    rw [hmap] at hrun
    simpa using hrun
  constructor
  · intro hLx
    obtain ⟨u, hu, htrue⟩ := (hp x).1 hLx
    refine ⟨u, hu, fun v _ => ?_⟩
    dsimp only at htrue
    have hs := hsim u v
    dsimp only at hs
    rw [htrue] at hs
    exact hs
  · intro hLx
    refine ⟨[], Nat.zero_le _, fun u hu => ?_⟩
    have hnot : bmEvaluate p (bmTuple2 (a x.length :: x) u)
        (ct * ((bmTuple2 (a x.length :: x) u).length + 2) ^ kt) ≠ some true := by
      intro htrue
      have ht : L x = true := (hp x).2 ⟨u, hu, htrue⟩
      rw [hLx] at ht; cases ht
    have hbeq : (bmEvaluate p (bmTuple2 (a x.length :: x) u)
        (ct * ((bmTuple2 (a x.length :: x) u).length + 2) ^ kt) == some true) = false := by
      cases hev : bmEvaluate p (bmTuple2 (a x.length :: x) u)
          (ct * ((bmTuple2 (a x.length :: x) u).length + 2) ^ kt) with
      | none => rfl
      | some b =>
          cases b with
          | false => rfl
          | true => exact absurd hev hnot
    have hs := hsim u []
    dsimp only at hs
    rw [hbeq] at hs
    exact hs

/-- Uniform clocked `InBM_NP_Advice1` implies `InBM_MA_Advice1` (`mr = 0`, deterministic coin). -/
theorem inBM_NP_Advice1_implies_inBM_MA_Advice1 {L : Word → Bool} (h : InBM_NP_Advice1 L) :
    InBM_MA_Advice1 L := by
  rcases h with ⟨p, a, c₁, k₁, ct, kt, hp⟩
  obtain ⟨p', ct', kt', hp'⟩ := sb_runWithPrep_poly (k := 5) sbDropLastOf3 p ct kt false
    mapDropLastOf3 55 1 fun pkt => sb_dropLastOf3 pkt
  refine ⟨p', a, c₁, k₁, 0, 0, ct', kt', fun x => ?_⟩
  have hmr0 : 0 * (x.length + 1) ^ 0 = 0 := by simp
  have hsim : ∀ u : Word,
      let pkt := bmTuple3 (a x.length :: x) u []
      bmEvaluate p' pkt (ct' * (pkt.length + 2) ^ kt') =
        some (bmEvaluate p (bmTuple2 (a x.length :: x) u)
          (ct * ((bmTuple2 (a x.length :: x) u).length + 2) ^ kt) == some true) := by
    intro u
    have hrun := hp' (bmTuple3 (a x.length :: x) u [])
    have h1 : unpackPairProof (bmTuple3 (a x.length :: x) u []) =
        some (a x.length :: x, bmTuple2 u []) := unpackPairProof_bmTuple2 _ _
    have h2 : unpackPairProof (bmTuple2 u []) = some (u, []) := unpackPairProof_bmTuple2 _ _
    have hmap : mapDropLastOf3 (bmTuple3 (a x.length :: x) u []) = bmTuple2 (a x.length :: x) u := by
      simp [mapDropLastOf3, h1, h2]
    rw [hmap] at hrun
    simpa using hrun
  constructor
  · intro hLx
    obtain ⟨u, hu, htrue⟩ := (hp x).1 hLx
    refine ⟨u, hu, ?_⟩
    have hs : bmEvaluate p' (bmTuple3 (a x.length :: x) u [])
        (ct' * ((bmTuple3 (a x.length :: x) u []).length + 2) ^ kt') = some true := by
      dsimp only at htrue
      have h' := hsim u
      dsimp only at h'
      rw [htrue] at h'
      exact h'
    rw [hmr0]
    simp only [wordsOfLen, List.filter_cons, List.filter_nil]
    rw [hs]
    decide
  · intro hLx u hu
    have hnot : bmEvaluate p (bmTuple2 (a x.length :: x) u)
        (ct * ((bmTuple2 (a x.length :: x) u).length + 2) ^ kt) ≠ some true := by
      intro htrue
      have ht : L x = true := (hp x).2 ⟨u, hu, htrue⟩
      rw [hLx] at ht; cases ht
    have hbeq : (bmEvaluate p (bmTuple2 (a x.length :: x) u)
        (ct * ((bmTuple2 (a x.length :: x) u).length + 2) ^ kt) == some true) = false := by
      cases hev : bmEvaluate p (bmTuple2 (a x.length :: x) u)
          (ct * ((bmTuple2 (a x.length :: x) u).length + 2) ^ kt) with
      | none => rfl
      | some b =>
          cases b with
          | false => rfl
          | true => exact absurd hev hnot
    have hs : bmEvaluate p' (bmTuple3 (a x.length :: x) u [])
        (ct' * ((bmTuple3 (a x.length :: x) u []).length + 2) ^ kt') = some false := by
      have h' := hsim u
      dsimp only at h'
      rw [hbeq] at h'
      exact h'
    rw [hmr0]
    simp only [wordsOfLen, List.filter_cons, List.filter_nil]
    rw [hs]
    decide

/-- Pure packet map mapping `bmTuple4 x u v w` to `bmTuple3 x u v` (`[]` on malformed packets). -/
private def mapDropLastOf4 (pkt : Word) : Word :=
  match unpackPairProof pkt with
  | some (x, uvw) =>
      match unpackPairProof uvw with
      | some (u, vw) =>
          match unpackPairProof vw with
          | some (v, _) => bmTuple3 x u v
          | none => []
      | none => []
  | none => []

/-- `StackBlock 18 1` dropping `w` from `bmTuple4 x u v w` (`r0 ↦ bmTuple3 x u v`). -/
private def sbDropLastOf4 : StackBlock 18 1 :=
  let r0 : Fin 18 := 0; let r11 : Fin 18 := 11; let r12 : Fin 18 := 12; let r13 : Fin 18 := 13
  let r14 : Fin 18 := 14; let r15 : Fin 18 := 15; let r16 : Fin 18 := 16; let r17 : Fin 18 := 17
  let clrAll := sbSeq1 (sbClear 18 r0) (sbSeq1 (sbClear 18 r11) (sbSeq1 (sbClear 18 r12)
    (sbSeq1 (sbClear 18 r13) (sbSeq1 (sbClear 18 r14) (sbSeq1 (sbClear 18 r15)
      (sbSeq1 (sbClear 18 r16) (sbClear 18 r17)))))))
  sbSeq2 (sbUnpackPair 18 r0 r11 r12 r13)
    (sbSeq2 (sbUnpackPair 18 r12 r13 r14 r15)
      (sbSeq2 (sbUnpackPair 18 r14 r15 r16 r17)
        (sbSeq1 (sbClear 18 r12)
          (sbSeq1 (sbPackPair 18 r13 r15 r12 r17)
            (sbSeq1 (sbPackPair 18 r11 r12 r0 r17)
              (sbSeq1 (sbClear 18 r11) (sbSeq1 (sbClear 18 r12) (sbSeq1 (sbClear 18 r13)
                (sbSeq1 (sbClear 18 r14) (sbSeq1 (sbClear 18 r15) (sbClear 18 r16)))))))))
        clrAll)
      clrAll)
    clrAll

private theorem sb_dropLastOf4 (pkt : Word) :
    let st0 : SBState 18 := fun i => if i.val = 0 then pkt else []
    ∃ st1, SB sbDropLastOf4 st0 0 st1 (105 * (pkt.length + 2) ^ 1) ∧
      st1 ⟨0, by decide⟩ = mapDropLastOf4 pkt ∧
      (∀ i : Fin 18, 1 ≤ i.val → i.val ≤ 10 → st1 i = []) ∧
      (mapDropLastOf4 pkt).length + 2 ≤ 106 * (pkt.length + 2) ^ 1 := by
  let st0 : SBState 18 := fun i => if i.val = 0 then pkt else []
  let r0 : Fin 18 := 0; let r11 : Fin 18 := 11; let r12 : Fin 18 := 12; let r13 : Fin 18 := 13
  let r14 : Fin 18 := 14; let r15 : Fin 18 := 15; let r16 : Fin 18 := 16; let r17 : Fin 18 := 17
  let clrAll : StackBlock 18 1 := sbSeq1 (sbClear 18 r0) (sbSeq1 (sbClear 18 r11) (sbSeq1 (sbClear 18 r12)
    (sbSeq1 (sbClear 18 r13) (sbSeq1 (sbClear 18 r14) (sbSeq1 (sbClear 18 r15)
      (sbSeq1 (sbClear 18 r16) (sbClear 18 r17)))))))
  have hclrAll : ∀ (sa : SBState 18) (L : Nat),
      (sa r0).length ≤ L → (sa r11).length ≤ L → (sa r12).length ≤ L →
      (sa r13).length ≤ L + 1 → (sa r14).length ≤ L → (sa r15).length ≤ L + 1 →
      (sa r16).length ≤ L → (sa r17).length ≤ L + 1 →
      (∀ i : Fin 18, 1 ≤ i.val → i.val ≤ 10 → sa i = []) →
      ∃ sf, SB clrAll sa 0 sf (16 * L + 22) ∧ sf r0 = [] ∧
        ∀ i : Fin 18, 1 ≤ i.val → i.val ≤ 10 → sf i = [] := by
    intro sa L h0 h11 h12 h13 h14 h15 h16 h17 hlo
    let s1 := sbUpd sa r0 []; let s2 := sbUpd s1 r11 []; let s3 := sbUpd s2 r12 []
    let s4 := sbUpd s3 r13 []; let s5 := sbUpd s4 r14 []; let s6 := sbUpd s5 r15 []
    let s7 := sbUpd s6 r16 []; let s8 := sbUpd s7 r17 []
    have hc : SB clrAll sa 0 s8
        ((2 * (sa r0).length + 2) + ((2 * (s1 r11).length + 2) + ((2 * (s2 r12).length + 2) +
          ((2 * (s3 r13).length + 2) + ((2 * (s4 r14).length + 2) + ((2 * (s5 r15).length + 2) +
            ((2 * (s6 r16).length + 2) + (2 * (s7 r17).length + 2)))))))) :=
      sb_seq1 (sb_clear r0 sa) (sb_seq1 (sb_clear r11 s1) (sb_seq1 (sb_clear r12 s2)
        (sb_seq1 (sb_clear r13 s3) (sb_seq1 (sb_clear r14 s4) (sb_seq1 (sb_clear r15 s5)
          (sb_seq1 (sb_clear r16 s6) (sb_clear r17 s7)))))))
    have hs1 : (s1 r11).length = (sa r11).length := by simp [s1, r11, r0]
    have hs2 : (s2 r12).length = (sa r12).length := by simp [s2, s1, r12, r11, r0]
    have hs3 : (s3 r13).length = (sa r13).length := by simp [s3, s2, s1, r13, r12, r11, r0]
    have hs4 : (s4 r14).length = (sa r14).length := by simp [s4, s3, s2, s1, r14, r13, r12, r11, r0]
    have hs5 : (s5 r15).length = (sa r15).length := by simp [s5, s4, s3, s2, s1, r15, r14, r13, r12, r11, r0]
    have hs6 : (s6 r16).length = (sa r16).length := by simp [s6, s5, s4, s3, s2, s1, r16, r15, r14, r13, r12, r11, r0]
    have hs7 : (s7 r17).length = (sa r17).length := by
      simp [s7, s6, s5, s4, s3, s2, s1, r17, r16, r15, r14, r13, r12, r11, r0]
    refine ⟨s8, sb_weaken hc (by rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]; omega), ?_, ?_⟩
    · simp [s8, s7, s6, s5, s4, s3, s2, s1, r17, r16, r15, r14, r13, r12, r11, r0]
    · intro i hi1 hi10
      have hne : i ≠ r17 ∧ i ≠ r16 ∧ i ≠ r15 ∧ i ≠ r14 ∧ i ≠ r13 ∧ i ≠ r12 ∧ i ≠ r11 ∧ i ≠ r0 :=
        ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
         Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
         Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega)⟩
      dsimp only [s8, s7, s6, s5, s4, s3, s2, s1]
      rw [sbUpd_ne _ hne.1, sbUpd_ne _ hne.2.1, sbUpd_ne _ hne.2.2.1, sbUpd_ne _ hne.2.2.2.1,
        sbUpd_ne _ hne.2.2.2.2.1, sbUpd_ne _ hne.2.2.2.2.2.1, sbUpd_ne _ hne.2.2.2.2.2.2.1,
        sbUpd_ne _ hne.2.2.2.2.2.2.2]
      exact hlo i hi1 hi10
  cases hp1 : unpackPairProof pkt with
  | none =>
      obtain ⟨sa, hsa, hpres, hl0, hl11, hl12, hl13⟩ :=
        sb_unpackPair_none (by decide : r0 ≠ r11) (by decide : r0 ≠ r12) (by decide : r0 ≠ r13)
          (by decide : r11 ≠ r12) (by decide : r11 ≠ r13) (by decide : r12 ≠ r13)
          pkt st0 rfl rfl rfl rfl hp1
      have hlo : ∀ i : Fin 18, 1 ≤ i.val → i.val ≤ 10 → sa i = [] := by
        intro i hi1 hi10
        have hi0 : i.val ≠ 0 := by omega
        rw [hpres i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
          (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
        dsimp only [st0]; simp only [hi0, ↓reduceIte]
      have h14 : (sa r14).length ≤ pkt.length := by
        rw [hpres r14 (by decide) (by decide) (by decide) (by decide)]; simp [st0, r14]
      have h15 : (sa r15).length ≤ pkt.length := by
        rw [hpres r15 (by decide) (by decide) (by decide) (by decide)]; simp [st0, r15]
      have h16 : (sa r16).length ≤ pkt.length := by
        rw [hpres r16 (by decide) (by decide) (by decide) (by decide)]; simp [st0, r16]
      have h17 : (sa r17).length ≤ pkt.length + 1 := by
        rw [hpres r17 (by decide) (by decide) (by decide) (by decide)]; simp [st0, r17]
      obtain ⟨sf, hsf, hsf0, hsflo⟩ :=
        hclrAll sa pkt.length hl0 (by omega) hl12 hl13 h14 (by omega) h16 h17 hlo
      have hmap : mapDropLastOf4 pkt = [] := by simp [mapDropLastOf4, hp1]
      refine ⟨sf, sb_weaken (sb_seq2_1 hsa hsf) (by rw [Nat.pow_one]; omega), ?_, hsflo, ?_⟩
      · rw [hmap]; exact hsf0
      · rw [hmap, List.length_nil, Nat.pow_one]; omega
  | some p1 =>
      rcases p1 with ⟨x, uvw⟩
      have hpkt_eq : pkt = pairProof x uvw := unpackPairProof_sound hp1
      have hpkt_len : (pairProof x uvw).length = pkt.length := by rw [← hpkt_eq]
      have hx_le : x.length ≤ pkt.length := by rw [hpkt_eq, pairProof_length]; omega
      have huvw_le : uvw.length ≤ pkt.length := by rw [hpkt_eq, pairProof_length]; omega
      have e1 := sb_unpackPair_some (by decide : r0 ≠ r11) (by decide : r0 ≠ r12)
        (by decide : r0 ≠ r13) (by decide : r11 ≠ r12) (by decide : r11 ≠ r13)
        (by decide : r12 ≠ r13) x uvw st0 hpkt_eq rfl rfl rfl
      let s1 := sbUpd (sbUpd (sbUpd st0 r0 []) r11 x) r12 uvw
      cases hp2 : unpackPairProof uvw with
      | none =>
          obtain ⟨sb, hsb, hpres, hl12, hl13, hl14, hl15⟩ :=
            sb_unpackPair_none (by decide : r12 ≠ r13) (by decide : r12 ≠ r14) (by decide : r12 ≠ r15)
              (by decide : r13 ≠ r14) (by decide : r13 ≠ r15) (by decide : r14 ≠ r15)
              uvw s1 (by simp [s1, r12, r11, r0]) (by simp [s1, st0, r13, r12, r11, r0])
              (by simp [s1, st0, r14, r12, r11, r0]) (by simp [s1, st0, r15, r12, r11, r0]) hp2
          have hlo : ∀ i : Fin 18, 1 ≤ i.val → i.val ≤ 10 → sb i = [] := by
            intro i hi1 hi10
            have hi0 : i.val ≠ 0 := by omega
            rw [hpres i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
              (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
            dsimp only [s1, st0]
            rw [sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 12; omega)),
              sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 11; omega)),
              sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 0; omega))]
            simp only [hi0, ↓reduceIte]
          have hb0 : (sb r0).length ≤ pkt.length := by
            rw [hpres r0 (by decide) (by decide) (by decide) (by decide)]; simp [s1, r12, r11, r0]
          have hb11 : (sb r11).length ≤ pkt.length := by
            rw [hpres r11 (by decide) (by decide) (by decide) (by decide)]; simp [s1, r12, r11]; omega
          have hb16 : (sb r16).length ≤ pkt.length := by
            rw [hpres r16 (by decide) (by decide) (by decide) (by decide)]; simp [s1, st0, r16, r12, r11, r0]
          have hb17 : (sb r17).length ≤ pkt.length + 1 := by
            rw [hpres r17 (by decide) (by decide) (by decide) (by decide)]; simp [s1, st0, r17, r12, r11, r0]
          obtain ⟨sf, hsf, hsf0, hsflo⟩ :=
            hclrAll sb pkt.length hb0 hb11 (by omega) (by omega) (by omega) (by omega) hb16 hb17 hlo
          have hmap : mapDropLastOf4 pkt = [] := by simp [mapDropLastOf4, hp1, hp2]
          have hc : SB sbDropLastOf4 st0 0 sf
              ((6 * (pairProof x uvw).length + 10) + ((6 * uvw.length + 10) + (16 * pkt.length + 22))) :=
            sb_seq2_0 e1 (sb_seq2_1 hsb hsf)
          refine ⟨sf, sb_weaken hc (by rw [hpkt_len, Nat.pow_one]; omega), ?_, hsflo, ?_⟩
          · rw [hmap]; exact hsf0
          · rw [hmap, List.length_nil, Nat.pow_one]; omega
      | some p2 =>
          rcases p2 with ⟨u, vw⟩
          have huvw_eq : uvw = pairProof u vw := unpackPairProof_sound hp2
          have huvw_len : (pairProof u vw).length ≤ pkt.length := by rw [← huvw_eq]; exact huvw_le
          have hu_le : u.length ≤ pkt.length := by rw [huvw_eq, pairProof_length] at huvw_le; omega
          have hvw_le : vw.length ≤ pkt.length := by rw [huvw_eq, pairProof_length] at huvw_le; omega
          have e2 := sb_unpackPair_some (by decide : r12 ≠ r13) (by decide : r12 ≠ r14)
            (by decide : r12 ≠ r15) (by decide : r13 ≠ r14) (by decide : r13 ≠ r15)
            (by decide : r14 ≠ r15) u vw s1 (by simp [s1, huvw_eq, r12, r11, r0])
            (by simp [s1, st0, r13, r12, r11, r0]) (by simp [s1, st0, r14, r12, r11, r0])
            (by simp [s1, st0, r15, r12, r11, r0])
          let s2 := sbUpd (sbUpd (sbUpd s1 r12 []) r13 u) r14 vw
          cases hp3 : unpackPairProof vw with
          | none =>
              obtain ⟨sc, hsc, hpres, hl14, hl15, hl16, hl17⟩ :=
                sb_unpackPair_none (by decide : r14 ≠ r15) (by decide : r14 ≠ r16) (by decide : r14 ≠ r17)
                  (by decide : r15 ≠ r16) (by decide : r15 ≠ r17) (by decide : r16 ≠ r17)
                  vw s2 (by simp [s2, r14, r13, r12]) (by simp [s2, s1, st0, r15, r14, r13, r12, r11, r0])
                  (by simp [s2, s1, st0, r16, r14, r13, r12, r11, r0])
                  (by simp [s2, s1, st0, r17, r14, r13, r12, r11, r0]) hp3
              have hlo : ∀ i : Fin 18, 1 ≤ i.val → i.val ≤ 10 → sc i = [] := by
                intro i hi1 hi10
                have hi0 : i.val ≠ 0 := by omega
                rw [hpres i (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))
                  (Fin.ne_of_val_ne (by omega)) (Fin.ne_of_val_ne (by omega))]
                dsimp only [s2, s1, st0]
                rw [sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 14; omega)),
                  sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 13; omega)),
                  sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 12; omega)),
                  sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 12; omega)),
                  sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 11; omega)),
                  sbUpd_ne _ (Fin.ne_of_val_ne (by change i.val ≠ 0; omega))]
                simp only [hi0, ↓reduceIte]
              have hc0 : (sc r0).length ≤ pkt.length := by
                rw [hpres r0 (by decide) (by decide) (by decide) (by decide)]
                simp [s2, s1, r14, r13, r12, r11, r0]
              have hc11 : (sc r11).length ≤ pkt.length := by
                rw [hpres r11 (by decide) (by decide) (by decide) (by decide)]
                simp [s2, s1, r14, r13, r12, r11]; omega
              have hc12 : (sc r12).length ≤ pkt.length := by
                rw [hpres r12 (by decide) (by decide) (by decide) (by decide)]
                simp [s2, r14, r13, r12]
              have hc13 : (sc r13).length ≤ pkt.length := by
                rw [hpres r13 (by decide) (by decide) (by decide) (by decide)]
                simp [s2, r14, r13]; omega
              obtain ⟨sf, hsf, hsf0, hsflo⟩ :=
                hclrAll sc pkt.length hc0 hc11 hc12 (Nat.le_succ_of_le hc13)
                  (by omega) (by omega) (by omega) (by omega) hlo
              have hmap : mapDropLastOf4 pkt = [] := by simp [mapDropLastOf4, hp1, hp2, hp3]
              have hc : SB sbDropLastOf4 st0 0 sf
                  ((6 * (pairProof x uvw).length + 10) +
                    ((6 * (pairProof u vw).length + 10) +
                      ((6 * vw.length + 10) + (16 * pkt.length + 22)))) :=
                sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 hsc hsf))
              refine ⟨sf, sb_weaken hc (by rw [hpkt_len, Nat.pow_one]; omega), ?_, hsflo, ?_⟩
              · rw [hmap]; exact hsf0
              · rw [hmap, List.length_nil, Nat.pow_one]; omega
          | some p3 =>
              rcases p3 with ⟨v, w⟩
              have hvw_eq : vw = pairProof v w := unpackPairProof_sound hp3
              have hpkt4 : pkt = bmTuple4 x u v w := by rw [hpkt_eq, huvw_eq, hvw_eq]; rfl
              have hvw_len : (pairProof v w).length ≤ pkt.length := by rw [← hvw_eq]; exact hvw_le
              have hv_le : v.length ≤ pkt.length := by rw [hvw_eq, pairProof_length] at hvw_le; omega
              have hw_le : w.length ≤ pkt.length := by rw [hvw_eq, pairProof_length] at hvw_le; omega
              have e3 := sb_unpackPair_some (by decide : r14 ≠ r15) (by decide : r14 ≠ r16)
                (by decide : r14 ≠ r17) (by decide : r15 ≠ r16) (by decide : r15 ≠ r17)
                (by decide : r16 ≠ r17) v w s2 (by simp [s2, hvw_eq, r14, r13, r12])
                (by simp [s2, s1, st0, r15, r14, r13, r12, r11, r0])
                (by simp [s2, s1, st0, r16, r14, r13, r12, r11, r0])
                (by simp [s2, s1, st0, r17, r14, r13, r12, r11, r0])
              let s3 := sbUpd (sbUpd (sbUpd s2 r14 []) r15 v) r16 w
              have e4 := sb_clear r12 s3; let s4 := sbUpd s3 r12 []
              have e5 := sb_packPair (by decide : r13 ≠ r12) (by decide : r13 ≠ r17)
                (by decide : r15 ≠ r12) (by decide : r15 ≠ r17) (by decide : r12 ≠ r17) s4
                (by simp [s4, s3, s2, s1, st0, r17, r16, r15, r14, r13, r12, r11, r0])
              let s5 := sbUpd s4 r12 (bmTuple2 u v)
              have hs4_13 : s4 r13 = u := by simp [s4, s3, s2, r16, r15, r14, r13, r12]
              have hs4_15 : s4 r15 = v := by simp [s4, s3, r16, r15, r12]
              have hs4_12 : s4 r12 = [] := by simp [s4]
              have e5' : SB (sbPackPair 18 r13 r15 r12 r17) s4 0 s5
                  (14 * (s4 r13).length + 7 * (s4 r15).length + 20) := by
                simpa only [s5, hs4_13, hs4_15, hs4_12, List.append_nil, bmTuple2] using e5
              have e6 := sb_packPair (by decide : r11 ≠ r0) (by decide : r11 ≠ r17)
                (by decide : r12 ≠ r0) (by decide : r12 ≠ r17) (by decide : r0 ≠ r17) s5
                (by simp [s5, s4, s3, s2, s1, st0, r17, r16, r15, r14, r13, r12, r11, r0])
              let s6 := sbUpd s5 r0 (bmTuple3 x u v)
              have hs5_11 : s5 r11 = x := by simp [s5, s4, s3, s2, s1, r16, r15, r14, r13, r12, r11]
              have hs5_12 : s5 r12 = bmTuple2 u v := by simp [s5, r12]
              have hs5_0 : s5 r0 = [] := by simp [s5, s4, s3, s2, s1, r16, r15, r14, r13, r12, r11, r0]
              have e6' : SB (sbPackPair 18 r11 r12 r0 r17) s5 0 s6
                  (14 * (s5 r11).length + 7 * (s5 r12).length + 20) := by
                simpa only [s6, hs5_11, hs5_12, hs5_0, List.append_nil, bmTuple3, bmTuple2] using e6
              have e7 := sb_clear r11 s6; let s7 := sbUpd s6 r11 []
              have e8 := sb_clear r12 s7; let s8 := sbUpd s7 r12 []
              have e9 := sb_clear r13 s8; let s9 := sbUpd s8 r13 []
              have e10 := sb_clear r14 s9; let s10 := sbUpd s9 r14 []
              have e11 := sb_clear r15 s10; let s11 := sbUpd s10 r15 []
              have e12 := sb_clear r16 s11; let s12 := sbUpd s11 r16 []
              have hc : SB sbDropLastOf4 st0 0 s12
                  ((6 * (pairProof x uvw).length + 10) +
                    ((6 * (pairProof u vw).length + 10) +
                      ((6 * (pairProof v w).length + 10) +
                        ((2 * (s3 r12).length + 2) +
                          ((14 * (s4 r13).length + 7 * (s4 r15).length + 20) +
                            ((14 * (s5 r11).length + 7 * (s5 r12).length + 20) +
                              ((2 * (s6 r11).length + 2) + ((2 * (s7 r12).length + 2) +
                                ((2 * (s8 r13).length + 2) + ((2 * (s9 r14).length + 2) +
                                  ((2 * (s10 r15).length + 2) + (2 * (s11 r16).length + 2)))))))))))) :=
                sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq1 e4 (sb_seq1 e5' (sb_seq1 e6'
                  (sb_seq1 e7 (sb_seq1 e8 (sb_seq1 e9 (sb_seq1 e10 (sb_seq1 e11 e12))))))))))
              have h312 : (s3 r12).length = 0 := by simp [s3, s2, r16, r15, r14, r13, r12]
              have h512 : (s5 r12).length ≤ pkt.length := by
                rw [hs5_12, bmTuple2_length]; rw [hpkt4, bmTuple4_length]; omega
              have h611 : (s6 r11).length = x.length := by simp [s6, hs5_11, r11, r0]
              have h712 : (s7 r12).length = (bmTuple2 u v).length := by simp [s7, s6, hs5_12, r12, r11, r0]
              have h813 : (s8 r13).length = u.length := by simp [s8, s7, s6, s5, hs4_13, r13, r12, r11, r0]
              have h914 : (s9 r14).length = 0 := by
                simp [s9, s8, s7, s6, s5, s4, s3, r16, r15, r14, r13, r12, r11, r0]
              have h1015 : (s10 r15).length = v.length := by
                simp [s10, s9, s8, s7, s6, s5, hs4_15, r15, r14, r13, r12, r11, r0]
              have h1116 : (s11 r16).length = w.length := by
                simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, r16, r15, r14, r13, r12, r11, r0]
              have hbm2 : (bmTuple2 u v).length ≤ pkt.length := by
                rw [bmTuple2_length]; rw [hpkt4, bmTuple4_length]; omega
              have hmap : mapDropLastOf4 pkt = bmTuple3 x u v := by
                simp [mapDropLastOf4, hp1, hp2, hp3]
              refine ⟨s12, sb_weaken hc ?_, ?_, ?_, ?_⟩
              · rw [hpkt_len, h312, hs4_13, hs4_15, hs5_11, h611, h712, h813, h914, h1015, h1116,
                  hs5_12, Nat.pow_one]
                omega
              · rw [hmap]
                simp [s12, s11, s10, s9, s8, s7, s6, r16, r15, r14, r13, r12, r11, r0]
              · intro i hi1 hi10
                have hi0 : i.val ≠ 0 := by omega
                have hne : i ≠ r16 ∧ i ≠ r15 ∧ i ≠ r14 ∧ i ≠ r13 ∧ i ≠ r12 ∧ i ≠ r11 ∧ i ≠ r0 :=
                  ⟨Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
                   Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega), Fin.ne_of_val_ne (by omega),
                   Fin.ne_of_val_ne (by omega)⟩
                dsimp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, st0]
                rw [sbUpd_ne _ hne.1, sbUpd_ne _ hne.2.1, sbUpd_ne _ hne.2.2.1, sbUpd_ne _ hne.2.2.2.1,
                  sbUpd_ne _ hne.2.2.2.2.1, sbUpd_ne _ hne.2.2.2.2.2.1,
                  sbUpd_ne _ hne.2.2.2.2.2.2, sbUpd_ne _ hne.2.2.2.2.1, sbUpd_ne _ hne.2.2.2.2.1,
                  sbUpd_ne _ hne.1, sbUpd_ne _ hne.2.1, sbUpd_ne _ hne.2.2.1,
                  sbUpd_ne _ hne.2.2.1, sbUpd_ne _ hne.2.2.2.1, sbUpd_ne _ hne.2.2.2.2.1,
                  sbUpd_ne _ hne.2.2.2.2.1, sbUpd_ne _ hne.2.2.2.2.2.1, sbUpd_ne _ hne.2.2.2.2.2.2]
                simp only [hi0, ↓reduceIte]
              · rw [hmap, bmTuple3_length, Nat.pow_one]; rw [hpkt4, bmTuple4_length]; omega

/-- Uniform clocked `InBM_Sigma2` implies uniform clocked `InBM_Sigma3` (`[propext, Quot.sound]`). -/
theorem inBM_Sigma2_implies_inBM_Sigma3 {L : Word → Bool} (h : InBM_Sigma2 L) : InBM_Sigma3 L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  obtain ⟨p', ct', kt', hp'⟩ := sb_runWithPrep_poly (k := 7) sbDropLastOf4 p ct kt false
    mapDropLastOf4 105 1 fun pkt => sb_dropLastOf4 pkt
  refine ⟨p', c₁, k₁, c₂, k₂, 0, 0, ct', kt', fun x => ?_⟩
  have hsim : ∀ u v w : Word,
      let pkt := bmTuple4 x u v w
      bmEvaluate p' pkt (ct' * (pkt.length + 2) ^ kt') =
        some (bmEvaluate p (bmTuple3 x u v) (ct * ((bmTuple3 x u v).length + 2) ^ kt) == some true) := by
    intro u v w
    have hrun := hp' (bmTuple4 x u v w)
    have h1 : unpackPairProof (bmTuple4 x u v w) = some (x, bmTuple3 u v w) :=
      unpackPairProof_bmTuple2 _ _
    have h2 : unpackPairProof (bmTuple3 u v w) = some (u, bmTuple2 v w) :=
      unpackPairProof_bmTuple2 _ _
    have h3 : unpackPairProof (bmTuple2 v w) = some (v, w) := unpackPairProof_bmTuple2 _ _
    have hmap : mapDropLastOf4 (bmTuple4 x u v w) = bmTuple3 x u v := by
      simp [mapDropLastOf4, h1, h2, h3]
    rw [hmap] at hrun
    simpa using hrun
  rw [hp x]
  constructor
  · rintro ⟨u, hu, hall⟩
    refine ⟨u, hu, fun v hv => ⟨[], Nat.zero_le _, ?_⟩⟩
    have htr := hall v hv
    dsimp only at htr
    have hs := hsim u v []
    dsimp only at hs
    rw [htr] at hs
    exact hs
  · rintro ⟨u, hu, hall⟩
    refine ⟨u, hu, fun v hv => ?_⟩
    obtain ⟨w, _, htrue⟩ := hall v hv
    have hs := hsim u v w
    dsimp only at htrue hs
    rw [htrue] at hs
    cases hev : bmEvaluate p (bmTuple3 x u v) (ct * ((bmTuple3 x u v).length + 2) ^ kt) with
    | none => rw [hev] at hs; cases hs
    | some b =>
        cases b with
        | false => rw [hev] at hs; cases hs
        | true => dsimp only; exact hev

/-! ### Uniform Clocked `InBM_O2P` and `InBM_O2P_Advice1` Imply `InPPoly` -/

private theorem length_flatMap_le_bound {α β : Type} (f : α → List β) (K : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ K) → (xs.flatMap f).length ≤ xs.length * K
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
        Nat.add_comm (xs.length * K) K]
      exact Nat.add_le_add (h x (List.mem_cons_self ..))
        (length_flatMap_le_bound f K xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem encodeGates_pure_length_le {n : Nat} (C : OracleCircuit.Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) :
    (OracleCircuit.encode C).length ≤ 8 * (n + C.gates.length + 1) ^ 2 := by
  set N := n + C.gates.length
  have hgate_bound : ∀ g ∈ C.gates, (OracleCircuit.encodeGate g).length ≤ 5 * (N + 1) := by
    intro g hg_mem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg_mem
    have hval := hwf.2 ⟨i, hi⟩
    have hno := hpure C.gates[i] hg_mem
    cases hg : C.gates[i] with
    | falsum | verum =>
        simp only [OracleCircuit.encodeGate, List.length_cons, List.length_nil]; omega
    | input u | neg u | conj u v =>
        rw [hg] at hval; try rw [hvc] at hval
        simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hval
        simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
          List.length_nil, OracleCircuit.unary_length]
        clear * - hval hi; omega
    | oracle us => exact absurd hg (hno us)
  have henc_gs : (OracleCircuit.encodeGates C.gates).length ≤ C.gates.length * (5 * (N + 1)) :=
    length_flatMap_le_bound OracleCircuit.encodeGate (5 * (N + 1)) C.gates hgate_bound
  have hgs_sq : C.gates.length * (5 * (N + 1)) ≤ 5 * (N + 1) ^ 2 := by
    simpa only [Nat.pow_two, Nat.mul_left_comm] using
      Nat.mul_le_mul_right (5 * (N + 1)) (Nat.le_succ_of_le (Nat.le_add_left C.gates.length n))
  have h1_sq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) (N + 1)
  have hout := hwf.1
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length, hvc]
  clear * - henc_gs hgs_sq h1_sq hout; omega

/-- Compile a clocked `BinaryMachine.Program` running on `pref ++ x ++ tail` into a pure
non-uniform `n`-input `OracleCircuit.Circuit` of polynomial encoded size (`[propext, Quot.sound]`). -/
private theorem tableau_hardwire_slice_poly_circuit (p : BinaryMachine.Program)
    (c_pref k_pref c_tail k_tail ct kt n : Nat) (pref tail : Word)
    (hpref : pref.length ≤ c_pref * (n + 1) ^ k_pref)
    (htail : tail.length ≤ c_tail * (n + 1) ^ k_tail) :
    let K_len := max k_pref (max k_tail 1)
    let B_len := c_pref + c_tail + 3
    let K := max K_len (kt * K_len)
    let B := p.length + B_len + ct * B_len ^ kt + 1
    ∃ C : OracleCircuit.Circuit,
      (OracleCircuit.encode C).length ≤ 8 * (1323 * B ^ 3) ^ 2 * (n + 1) ^ (6 * K) ∧
      C.WellFormed ∧ C.varCount = n ∧
      ∀ x : Word, x.length = n →
        (evalPure C x = true ↔
          let pkt := pref ++ x ++ tail
          bmEvaluate p pkt (ct * (pkt.length + 2) ^ kt) = some true) := by
  intro K_len B_len K B
  let M := n + 1
  let m_tot := n + tail.length
  let T := ct * (pref.length + n + tail.length + 2) ^ kt
  let dag := SATCertificate.tableauDAG p pref m_tot T
  let C₀ := dagToCircuit m_tot dag.1 dag.2
  let C := hardwireTail n tail C₀
  obtain ⟨hwf_dag, hout_dag, hlen_dag, hev_dag⟩ := SATCertificate.tableauDAG_spec p pref m_tot T
  have hwfC₀ : C₀.WellFormed := dagToCircuit_wellFormed hwf_dag hout_dag
  have hpureC₀ : ∀ g ∈ C₀.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
    intro g hg us
    rcases List.mem_append.mp hg with h1 | h2
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; nofun
    · obtain ⟨⟨op, _, _⟩, _, rfl⟩ := List.mem_map.mp h2
      match op with | 0 | 1 | 2 | _ + 3 => nofun
  have hencC₀ : (OracleCircuit.encode C₀).length ≤ 8 * (m_tot + (m_tot + dag.1.length) + 1) ^ 2 := by
    simpa only [C₀, dagToCircuit, List.length_append, List.length_map, List.length_range,
      List.length_reverse] using
      encodeGates_pure_length_le C₀ hwfC₀ rfl hpureC₀
  have hencC : (OracleCircuit.encode C).length ≤ (OracleCircuit.encode C₀).length :=
    encode_hardwireTail_length_le tail (Nat.le_add_right n _)
  have hM1 : 1 ≤ M := Nat.succ_pos n
  have h1_KL : 1 ≤ M ^ K_len := Nat.one_le_pow K_len M hM1
  have hpref_KL : pref.length ≤ c_pref * M ^ K_len :=
    Nat.le_trans hpref (Nat.mul_le_mul_left c_pref (Nat.pow_le_pow_right hM1 (Nat.le_max_left _ _)))
  have htail_KL : tail.length ≤ c_tail * M ^ K_len :=
    Nat.le_trans htail (Nat.mul_le_mul_left c_tail
      (Nat.pow_le_pow_right hM1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
  have hM_KL : M ≤ M ^ K_len := by
    have h := Nat.pow_le_pow_right hM1 (by dsimp only [K_len]; omega : 1 ≤ K_len)
    rwa [Nat.pow_one] at h
  have hlen_tot : pref.length + n + tail.length + 2 ≤ B_len * M ^ K_len := by
    have hBexp : B_len * M ^ K_len = c_pref * M ^ K_len + c_tail * M ^ K_len + 3 * M ^ K_len := by
      simp only [B_len, Nat.add_mul]
    rw [hBexp]
    have hns : n + 2 ≤ M + M ^ K_len := by omega
    omega
  have h1_K : 1 ≤ M ^ K := Nat.one_le_pow K M hM1
  have hBL_K : B_len * M ^ K_len ≤ B_len * M ^ K :=
    Nat.mul_le_mul_left B_len (Nat.pow_le_pow_right hM1 (Nat.le_max_left _ _))
  have hT_le : T ≤ ct * B_len ^ kt * M ^ K := by
    have hp := Nat.pow_le_pow_left hlen_tot kt
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    have hMK : M ^ (K_len * kt) ≤ M ^ K :=
      Nat.pow_le_pow_right hM1 (by rw [Nat.mul_comm]; exact Nat.le_max_right _ _)
    calc T ≤ ct * (B_len ^ kt * M ^ (K_len * kt)) := Nat.mul_le_mul_left ct hp
      _ = ct * B_len ^ kt * M ^ (K_len * kt) := by rw [← Nat.mul_assoc]
      _ ≤ ct * B_len ^ kt * M ^ K := Nat.mul_le_mul_left _ hMK
  have hp_le : p.length ≤ p.length * M ^ K := Nat.le_mul_of_pos_right p.length h1_K
  have hS : p.length + pref.length + m_tot + T + 1 ≤ B * M ^ K := by
    have hBexp : B * M ^ K = p.length * M ^ K + B_len * M ^ K + ct * B_len ^ kt * M ^ K + 1 * M ^ K := by
      simp only [B, Nat.add_mul]
    rw [hBexp, Nat.one_mul]
    have hm1 : pref.length + m_tot ≤ B_len * M ^ K := by
      dsimp only [m_tot]; omega
    omega
  have hS_S3 : B * M ^ K ≤ (B * M ^ K) ^ 3 := Nat.le_self_pow (Nat.succ_ne_zero 2) _
  have hdag_le : dag.1.length ≤ 1320 * (B * M ^ K) ^ 3 :=
    Nat.le_trans hlen_dag (Nat.mul_le_mul_left 1320 (Nat.pow_le_pow_left hS 3))
  have hm_le : m_tot + 1 ≤ (B * M ^ K) ^ 3 :=
    Nat.le_trans (by dsimp only [m_tot]; omega : m_tot + 1 ≤ p.length + pref.length + m_tot + T + 1)
      (Nat.le_trans hS hS_S3)
  have hN_le : m_tot + (m_tot + dag.1.length) + 1 ≤ 1323 * (B * M ^ K) ^ 3 := by omega
  have hsq : 8 * (m_tot + (m_tot + dag.1.length) + 1) ^ 2 ≤ 8 * (1323 * B ^ 3) ^ 2 * M ^ (6 * K) := by
    have h1 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hN_le 2)
    have hpow : (1323 * (B * M ^ K) ^ 3) ^ 2 = (1323 * B ^ 3) ^ 2 * M ^ (6 * K) := by
      calc (1323 * (B * M ^ K) ^ 3) ^ 2
          = 1323 ^ 2 * ((B * M ^ K) ^ 3) ^ 2 := Nat.mul_pow _ _ 2
        _ = 1323 ^ 2 * (B ^ 3 * (M ^ K) ^ 3) ^ 2 := by rw [Nat.mul_pow]
        _ = 1323 ^ 2 * ((B ^ 3) ^ 2 * ((M ^ K) ^ 3) ^ 2) := by rw [Nat.mul_pow]
        _ = (1323 * B ^ 3) ^ 2 * ((M ^ K) ^ 3) ^ 2 := by
            rw [← Nat.mul_assoc, ← Nat.mul_pow]
        _ = (1323 * B ^ 3) ^ 2 * M ^ (6 * K) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul, show 3 * 2 = 6 from rfl, Nat.mul_comm K 6]
    rw [hpow] at h1
    exact Nat.le_trans h1 (le_of_eq (by rw [← Nat.mul_assoc]))
  refine ⟨C, Nat.le_trans hencC (Nat.le_trans hencC₀ hsq),
    hardwireTail_wellFormed hwfC₀, rfl, fun x hx => ?_⟩
  rw [evalPure_hardwireTail tail C₀ hx, evalPure_dagToCircuit m_tot dag.1 dag.2 (x ++ tail)
    (by simp only [List.length_append, hx, m_tot]), hev_dag (x ++ tail)
    (by simp only [List.length_append, hx, m_tot])]
  have hlen_pkt : (pref ++ x ++ tail).length = pref.length + n + tail.length := by
    simp only [List.length_append, hx]
  have happ : pref ++ (x ++ tail) = pref ++ x ++ tail := by rw [List.append_assoc]
  rw [happ, ← bmEvaluate_eq_evaluate]
  dsimp only [T]
  rw [hlen_pkt]

/-- Every uniform clocked `InBM_O2P` language admits polynomial-size circuits (`InPPoly`). -/
theorem inBM_O2P_implies_inPPoly {L : Word → Bool} (h : InBM_O2P L) : InPPoly L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  let c_tail := 2 * c₁ + c₂ + 1
  let k_tail := max k₁ k₂
  let K_len := max 1 (max k_tail 1)
  let B_len := 1 + c_tail + 3
  let K := max K_len (kt * K_len)
  let B := p.length + B_len + ct * B_len ^ kt + 1
  refine ⟨8 * (1323 * B ^ 3) ^ 2, 6 * K, fun n => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hp n
  let pref := SATCertificate.unary n
  let tail := bmTuple2 u v
  have hpref : pref.length ≤ 1 * (n + 1) ^ 1 := by
    simp only [pref, SATCertificate.unary_length, Nat.one_mul, Nat.pow_one]; exact Nat.le_refl _
  have htail : tail.length ≤ c_tail * (n + 1) ^ k_tail := by
    have hu_k : u.length ≤ c₁ * (n + 1) ^ k_tail :=
      Nat.le_trans hu (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)))
    have hv_k : v.length ≤ c₂ * (n + 1) ^ k_tail :=
      Nat.le_trans hv (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)))
    have h1_k : 1 ≤ (n + 1) ^ k_tail := Nat.one_le_pow k_tail _ (Nat.succ_pos n)
    have hc_exp : c_tail * (n + 1) ^ k_tail =
        2 * (c₁ * (n + 1) ^ k_tail) + c₂ * (n + 1) ^ k_tail + (n + 1) ^ k_tail := by
      simp only [c_tail, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    rw [bmTuple2_length, hc_exp]; omega
  obtain ⟨C, hsz, hwf, hvc, hev⟩ :=
    tableau_hardwire_slice_poly_circuit p 1 1 c_tail k_tail ct kt n pref tail hpref htail
  refine ⟨C, hsz, hwf, hvc, fun x hx => ?_⟩
  have hpkt_eq : pref ++ x ++ tail = bmTuple3 x u v := by
    simp only [pref, tail, bmTuple3, bmTuple2, pairProof, hx, List.append_assoc]
  have hiff := hev x hx
  rw [hpkt_eq] at hiff
  cases hLx : L x with
  | true => exact hiff.mpr ((hspec x hx).1 hLx v hv)
  | false =>
      have hf := (hspec x hx).2 hLx u hu
      cases hcx : evalPure C x with
      | false => rfl
      | true =>
          have ht := hiff.mp hcx
          dsimp only at hf ht
          rw [ht] at hf
          cases hf

/-- Every uniform clocked `InBM_O2P_Advice1` language admits polynomial-size circuits (`InPPoly`). -/
theorem inBM_O2P_Advice1_implies_inPPoly {L : Word → Bool} (h : InBM_O2P_Advice1 L) :
    InPPoly L := by
  rcases h with ⟨p, a, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  let c_tail := 2 * c₁ + c₂ + 1
  let k_tail := max k₁ k₂
  let K_len := max 1 (max k_tail 1)
  let B_len := 3 + c_tail + 3
  let K := max K_len (kt * K_len)
  let B := p.length + B_len + ct * B_len ^ kt + 1
  refine ⟨8 * (1323 * B ^ 3) ^ 2, 6 * K, fun n => ?_⟩
  obtain ⟨u, v, hu, hv, hspec⟩ := hp n
  let pref := SATCertificate.unary (n + 1) ++ [a n]
  let tail := bmTuple2 u v
  have hpref : pref.length ≤ 3 * (n + 1) ^ 1 := by
    simp only [pref, List.length_append, SATCertificate.unary_length, List.length_cons,
      List.length_nil, Nat.pow_one]
    omega
  have htail : tail.length ≤ c_tail * (n + 1) ^ k_tail := by
    have hu_k : u.length ≤ c₁ * (n + 1) ^ k_tail :=
      Nat.le_trans hu (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)))
    have hv_k : v.length ≤ c₂ * (n + 1) ^ k_tail :=
      Nat.le_trans hv (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)))
    have h1_k : 1 ≤ (n + 1) ^ k_tail := Nat.one_le_pow k_tail _ (Nat.succ_pos n)
    have hc_exp : c_tail * (n + 1) ^ k_tail =
        2 * (c₁ * (n + 1) ^ k_tail) + c₂ * (n + 1) ^ k_tail + (n + 1) ^ k_tail := by
      simp only [c_tail, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
    rw [bmTuple2_length, hc_exp]; omega
  obtain ⟨C, hsz, hwf, hvc, hev⟩ :=
    tableau_hardwire_slice_poly_circuit p 3 1 c_tail k_tail ct kt n pref tail hpref htail
  refine ⟨C, hsz, hwf, hvc, fun x hx => ?_⟩
  have hpkt_eq : pref ++ x ++ tail = bmTuple3 (a n :: x) u v := by
    simp only [pref, tail, bmTuple3, bmTuple2, pairProof, hx, List.length_cons,
      List.append_assoc, List.cons_append, List.nil_append]
  have hiff := hev x hx
  rw [hpkt_eq] at hiff
  cases hLx : L x with
  | true => exact hiff.mpr ((hspec x hx).1 hLx v hv)
  | false =>
      have hf := (hspec x hx).2 hLx u hu
      cases hcx : evalPure C x with
      | false => rfl
      | true =>
          have ht := hiff.mp hcx
          dsimp only at hf ht
          rw [ht] at hf
          cases hf

/-! ### Upstream Compatibility Bridges (`SATCertificate.InP`, `NearMaxCircuitAndLinearBounds.InBM_MA_Advice1`) -/

/-- Exact equivalence between `SATCertificate.InP` and `InBM_P` (`[propext, Quot.sound]`). -/
theorem inP_iff_inBM_P (L : Word → Bool) : SATCertificate.InP L ↔ InBM_P L := by
  constructor
  · rintro ⟨p, c, k, hp⟩
    refine ⟨p, c, k, fun x => ?_⟩
    rw [bmEvaluate_eq_evaluate]
    have hle : c * (x.length + 1) ^ k ≤ c * (x.length + 2) ^ k :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
    exact evaluate_mono_fuel hle (hp x)
  · rintro ⟨p, ct, kt, hp⟩
    refine ⟨p, ct * 2 ^ kt, kt, fun x => ?_⟩
    have hle : ct * (x.length + 2) ^ kt ≤ ct * 2 ^ kt * (x.length + 1) ^ kt := by
      have h1 : x.length + 2 ≤ 2 * (x.length + 1) := by omega
      have h2 := Nat.pow_le_pow_left h1 kt
      rw [Nat.mul_pow] at h2
      calc ct * (x.length + 2) ^ kt ≤ ct * (2 ^ kt * (x.length + 1) ^ kt) := Nat.mul_le_mul_left ct h2
        _ = ct * 2 ^ kt * (x.length + 1) ^ kt := (Nat.mul_assoc _ _ _).symm
    have hbm := bmEvaluate_mono_fuel hle (hp x)
    rwa [← bmEvaluate_eq_evaluate]

/-- `StackBlock 16 2` unpacking `bmTuple2 z ur` to recover `|z| = x.length + 1`, computing
`ct * z.length ^ kt` into `r1`, repacking `bmTuple2 z ur` onto `r0`, and simulating `p` for
exactly `ct * z.length ^ kt` transitions (`some true ↦ 1`, `some false / none ↦ 0`). -/
private def sbAdvice1ClockSim (p : Program) (ct kt : Nat) : StackBlock 16 2 :=
  let r0 : Fin 16 := 0; let r1 : Fin 16 := 1; let r6 : Fin 16 := 6
  let r7 : Fin 16 := 7; let r8 : Fin 16 := 8; let r9 : Fin 16 := 9; let r10 : Fin 16 := 10
  let r11 : Fin 16 := 11; let r12 : Fin 16 := 12; let r13 : Fin 16 := 13
  let chkZ : StackBlock 16 2 :=
    sbIfPop r11 (sbSeq1 (sbClear 16 r12) (sbRet (0 : Fin 2)))
      (sbSeq1 (.push r11 false) (sbRet (1 : Fin 2)))
      (sbSeq1 (.push r11 true) (sbRet (1 : Fin 2)))
  let body := sbSeq1 (sbCopyWord 16 r11 r7 r6)
    (sbSeq1 (sbUnaryPowConst 16 kt r7 r8 r9 r10)
      (sbSeq1 (sbUnaryScaleConst 16 ct r8 r1 r6)
        (sbSeq1 (sbClear 16 r7)
          (sbSeq1 (sbClear 16 r8)
            (sbSeq1 (sbPackPair 16 r11 r12 r0 r13)
              (sbSeq1 (sbClear 16 r11) (sbSeq1 (sbClear 16 r12)
                (sbSeq3 (sbSimBM p 9) (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2)) (sbRet (0 : Fin 2))))))))))
  sbSeq2 (sbUnpackPair 16 r0 r11 r12 r13)
    (sbSeq2 chkZ (sbRet (0 : Fin 2)) body)
    (sbRet (0 : Fin 2))

private theorem sbAdvice1ClockSim_poly (p : Program) (ct kt : Nat) :
    ∃ (p' : Program) (ct' kt' : Nat), ∀ (z ur : Word), 1 ≤ z.length →
      bmEvaluate p' (bmTuple2 z ur) (ct' * ((bmTuple2 z ur).length + 2) ^ kt') =
        some (bmEvaluate p (bmTuple2 z ur) (ct * z.length ^ kt) == some true) := by
  let C_tot := 80 + (26 * kt + 16 * ct + (ct + 1) * (2 * p.length + 18) + 60)
  let d_tot := kt + 1
  refine ?_
  have hpoly := sb_poly (by decide : 0 < 16) (sbAdvice1ClockSim p ct kt)
    (fun pkt => match unpackPairProof pkt with
      | some (z, ur) =>
          if 1 ≤ z.length then bmEvaluate p (bmTuple2 z ur) (ct * z.length ^ kt) == some true
          else false
      | none => false)
    C_tot d_tot fun pkt => ?_
  · rcases hpoly with ⟨p', ct', kt', hp'⟩
    refine ⟨p', ct', kt', fun z ur hz => ?_⟩
    have hrun := hp' (bmTuple2 z ur)
    rw [unpackPairProof_bmTuple2 z ur] at hrun
    simpa [hz] using hrun
  · let st0 : SBState 16 := fun i => if i.val = 0 then pkt else []
    let r0 : Fin 16 := 0; let r1 : Fin 16 := 1; let r6 : Fin 16 := 6
    let r7 : Fin 16 := 7; let r8 : Fin 16 := 8; let r9 : Fin 16 := 9; let r10 : Fin 16 := 10
    let r11 : Fin 16 := 11; let r12 : Fin 16 := 12; let r13 : Fin 16 := 13
    cases hp1 : unpackPairProof pkt with
    | none =>
        obtain ⟨sa, hsa, _, _, _, _, _⟩ := sb_unpackPair_none (by decide : r0 ≠ r11)
          (by decide : r0 ≠ r12) (by decide : r0 ≠ r13) (by decide : r11 ≠ r12)
          (by decide : r11 ≠ r13) (by decide : r12 ≠ r13) pkt st0 rfl rfl rfl rfl hp1
        have h1 : 1 ≤ (pkt.length + 2) ^ d_tot := Nat.one_le_pow _ _ (by omega)
        have hlin : (pkt.length + 2) ^ 1 ≤ (pkt.length + 2) ^ d_tot := by
          rw [Nat.pow_one]; exact Nat.le_self_pow (by omega) _
        refine ⟨sa, sb_weaken (sb_seq2_1 hsa (sb_ret (0 : Fin 2) sa)) ?_⟩
        dsimp only [C_tot]; calc 6 * pkt.length + 10 + 1
            ≤ 80 * (pkt.length + 2) ^ 1 := by rw [Nat.pow_one]; omega
          _ ≤ 80 * (pkt.length + 2) ^ d_tot := Nat.mul_le_mul_left 80 hlin
          _ ≤ C_tot * (pkt.length + 2) ^ d_tot := Nat.mul_le_mul_right _ (by omega)
    | some p1 =>
        rcases p1 with ⟨z, ur⟩
        have hpkt_eq : pkt = pairProof z ur := unpackPairProof_sound hp1
        have hlen : pkt.length = 2 * z.length + ur.length + 1 := by rw [hpkt_eq, pairProof_length]
        have hz_le : z.length ≤ pkt.length := by omega
        have hur_le : ur.length ≤ pkt.length := by omega
        have e1 := sb_unpackPair_some (by decide : r0 ≠ r11) (by decide : r0 ≠ r12)
          (by decide : r0 ≠ r13) (by decide : r11 ≠ r12) (by decide : r11 ≠ r13)
          (by decide : r12 ≠ r13) z ur st0 hpkt_eq rfl rfl rfl
        let s1 := sbUpd (sbUpd (sbUpd st0 r0 []) r11 z) r12 ur
        cases hz_case : z with
        | nil =>
            have hs1_11 : s1 r11 = [] := by simp [s1, r12, r11, hz_case]
            have echk : SB (sbIfPop r11 (sbSeq1 (sbClear 16 r12) (sbRet (0 : Fin 2)))
                (sbSeq1 (.push r11 false) (sbRet (1 : Fin 2)))
                (sbSeq1 (.push r11 true) (sbRet (1 : Fin 2)))) s1 (0 : Fin 2)
                (sbUpd s1 r12 []) (1 + (2 * (s1 r12).length + 2 + 1)) :=
              sb_ifPop_empty hs1_11 (sb_seq1 (sb_clear r12 s1) (sb_ret (0 : Fin 2) _))
            have hrun : SB (sbAdvice1ClockSim p ct kt) st0 (0 : Fin 2) (sbUpd s1 r12 [])
                (6 * (pairProof z ur).length + 10 + (1 + (2 * (s1 r12).length + 2 + 1) + 1)) :=
              sb_seq2_0 e1 (sb_seq2_0 echk (sb_ret (0 : Fin 2) _))
            have hpkt_len : (pairProof z ur).length = pkt.length := by rw [← hpkt_eq]
            have hs1_12 : (s1 r12).length = ur.length := by simp [s1, r12]
            have h1_pow : 1 ≤ (pkt.length + 2) ^ d_tot := Nat.one_le_pow _ _ (by omega)
            have hlin : (pkt.length + 2) ^ 1 ≤ (pkt.length + 2) ^ d_tot := by
              rw [Nat.pow_one]; exact Nat.le_self_pow (by omega) _
            refine ⟨sbUpd s1 r12 [], sb_weaken (b₁ := 6 * pkt.length + 10 + (1 + (2 * ur.length + 2 + 1) + 1)) ?_ ?_⟩
            · rw [← hpkt_len, ← hs1_12]
              simpa only [hz_case, List.length_nil, Nat.not_le_of_lt Nat.zero_lt_one,
                ↓reduceIte, Bool.false_eq_true] using hrun
            · calc 6 * pkt.length + 10 + (1 + (2 * ur.length + 2 + 1) + 1)
                ≤ 80 * (pkt.length + 2) ^ 1 := by rw [Nat.pow_one]; omega
              _ ≤ 80 * (pkt.length + 2) ^ d_tot := Nat.mul_le_mul_left 80 hlin
              _ ≤ C_tot * (pkt.length + 2) ^ d_tot := Nat.mul_le_mul_right _ (by dsimp only [C_tot]; omega)
        | cons cz tz =>
            have hz1 : 1 ≤ z.length := by rw [hz_case, List.length_cons]; omega
            have hs1_11 : s1 r11 = cz :: tz := by simp [s1, r12, r11, hz_case]
            have hchk : SB (sbIfPop r11 (sbSeq1 (sbClear 16 r12) (sbRet (0 : Fin 2)))
                (sbSeq1 (.push r11 false) (sbRet (1 : Fin 2)))
                (sbSeq1 (.push r11 true) (sbRet (1 : Fin 2)))) s1 (1 : Fin 2) s1 3 := by
              have hpush_id : sbUpd (sbUpd s1 r11 tz) r11 (cz :: sbUpd s1 r11 tz r11) = s1 := by
                funext i; by_cases hi : i = r11
                · rw [hi]; simp [sbUpd, hs1_11]
                · simp [sbUpd, hi]
              cases cz
              · have hp_f := sb_ifPop_false (B0 := sbSeq1 (sbClear 16 r12) (sbRet (0 : Fin 2)))
                  (Bt := sbSeq1 (.push r11 true) (sbRet (1 : Fin 2))) hs1_11
                  (sb_seq1 (sb_push r11 false (sbUpd s1 r11 tz)) (sb_ret (1 : Fin 2) _))
                rw [hpush_id] at hp_f
                exact sb_weaken hp_f (by omega)
              · have hp_t := sb_ifPop_true (B0 := sbSeq1 (sbClear 16 r12) (sbRet (0 : Fin 2)))
                  (Bf := sbSeq1 (.push r11 false) (sbRet (1 : Fin 2))) hs1_11
                  (sb_seq1 (sb_push r11 true (sbUpd s1 r11 tz)) (sb_ret (1 : Fin 2) _))
                rw [hpush_id] at hp_t
                exact sb_weaken hp_t (by omega)
            have e2 := sb_copyWord (by decide : r11 ≠ r7) (by decide : r11 ≠ r6)
              (by decide : r7 ≠ r6) s1 (by simp [s1, st0, r12, r11, r0, r6])
            let s2 := sbUpd s1 r7 z
            have e2' : SB (sbCopyWord 16 r11 r7 r6) s1 0 s2 (7 * (s1 r11).length + 5) := by
              simpa only [s2, show s1 r11 = z from by simp [s1, r12, r11],
                show s1 r7 = [] from by simp [s1, st0, r12, r11, r7, r0], List.append_nil] using e2
            have hs2_7 : s2 r7 = z := by simp [s2, s1, r12, r11, r0, r7]
            have e3 := sb_unaryPowConst kt (by decide : r7 ≠ r8) (by decide : r7 ≠ r9)
              (by decide : r7 ≠ r10) (by decide : r8 ≠ r9) (by decide : r8 ≠ r10)
              (by decide : r9 ≠ r10) s2 (by simp [s2, s1, st0, r12, r11, r0, r8, r7])
              (by simp [s2, s1, st0, r12, r11, r0, r9, r7])
              (by simp [s2, s1, st0, r12, r11, r0, r10, r7]) (by rw [hs2_7]; exact hz1)
            let s3 := sbUpd s2 r8 (List.replicate (z.length ^ kt) true)
            have e3' : SB (sbUnaryPowConst 16 kt r7 r8 r9 r10) s2 0 s3
                ((kt + 1) * (z.length ^ kt * (7 * z.length + 14) + 5)) := by
              simpa only [s3, hs2_7] using e3
            have e4 := sb_unaryScaleConst ct (by decide : r8 ≠ r1) (by decide : r8 ≠ r6)
              (by decide : r1 ≠ r6) s3 (by simp [s3, s2, s1, st0, r12, r11, r0, r8, r7, r6])
            let s4 := sbUpd s3 r1 (List.replicate (ct * z.length ^ kt) true)
            have e4' : SB (sbUnaryScaleConst 16 ct r8 r1 r6) s3 0 s4
                (ct * (7 * z.length ^ kt + 7) + 1) := by
              simpa only [s4, show s3 r8 = List.replicate (z.length ^ kt) true from by simp [s3],
                show s3 r1 = [] from by simp [s3, s2, s1, st0, r12, r11, r0, r8, r7, r1],
                List.length_replicate, List.append_nil] using e4
            have e5 := sb_clear r7 s4; let s5 := sbUpd s4 r7 []
            have e6 := sb_clear r8 s5; let s6 := sbUpd s5 r8 []
            have e7 := sb_packPair (by decide : r11 ≠ r0) (by decide : r11 ≠ r13)
              (by decide : r12 ≠ r0) (by decide : r12 ≠ r13) (by decide : r0 ≠ r13) s6
              (by simp [s6, s5, s4, s3, s2, s1, st0, r13, r12, r11, r0, r8, r7, r1])
            let s7 := sbUpd s6 r0 pkt
            have e7' : SB (sbPackPair 16 r11 r12 r0 r13) s6 0 s7
                (14 * z.length + 7 * ur.length + 20) := by
              simpa only [s7, show s6 r11 = z from by simp [s6, s5, s4, s3, s2, s1, r12, r11, r0, r8, r7, r1],
                show s6 r12 = ur from by simp [s6, s5, s4, s3, s2, s1, r12, r11, r0, r8, r7, r1],
                show s6 r0 = [] from by simp [s6, s5, s4, s3, s2, s1, r12, r11, r0, r8, r7, r1],
                List.append_nil, ← hpkt_eq] using e7
            have e8 := sb_clear r11 s7; let s8 := sbUpd s7 r11 []
            have e9 := sb_clear r12 s8; let s9 := sbUpd s8 r12 []
            have hs9_0 : s9 ⟨0, by decide⟩ = pkt := by simp [s9, s8, s7, r12, r11, r0]
            have hs9_1 : s9 ⟨1, by decide⟩ = List.replicate (ct * z.length ^ kt) true := by
              simp [s9, s8, s7, s6, s5, s4, r12, r11, r8, r7, r1, r0]
            have hs9_lo : ∀ (j : Nat), 2 ≤ j → j ≤ 6 → ∀ hj : j < 16, s9 ⟨j, hj⟩ = [] := by
              intro j hj2 hj6 hj
              dsimp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, st0]
              rw [sbUpd_ne _ (Fin.ne_of_val_ne (by change j ≠ 12; omega)),
                sbUpd_ne _ (Fin.ne_of_val_ne (by change j ≠ 11; omega)),
                sbUpd_ne _ (Fin.ne_of_val_ne (by change j ≠ 0; omega)),
                sbUpd_ne _ (Fin.ne_of_val_ne (by change j ≠ 8; omega)),
                sbUpd_ne _ (Fin.ne_of_val_ne (by change j ≠ 7; omega)),
                sbUpd_ne _ (Fin.ne_of_val_ne (by change j ≠ 1; omega)),
                sbUpd_ne _ (Fin.ne_of_val_ne (by change j ≠ 8; omega)),
                sbUpd_ne _ (Fin.ne_of_val_ne (by change j ≠ 7; omega)),
                sbUpd_ne _ (Fin.ne_of_val_ne (by change j ≠ 12; omega)),
                sbUpd_ne _ (Fin.ne_of_val_ne (by change j ≠ 11; omega)),
                sbUpd_ne _ (Fin.ne_of_val_ne (by change j ≠ 0; omega))]
              simp only [show j ≠ 0 by omega, ↓reduceIte]
            obtain ⟨sf, hsf, _⟩ := sb_simBM p 9 (ct * z.length ^ kt) pkt s9 hs9_0 hs9_1
              (hs9_lo 2 (by decide) (by decide) (by decide))
              (hs9_lo 3 (by decide) (by decide) (by decide))
              (hs9_lo 4 (by decide) (by decide) (by decide))
              (hs9_lo 5 (by decide) (by decide) (by decide))
              (hs9_lo 6 (by decide) (by decide) (by decide))
            have hsim : SB (sbSeq3 (sbSimBM p 9) (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2)) (sbRet (0 : Fin 2)))
                s9 (if (bmEvaluate p pkt (ct * z.length ^ kt) == some true) then 1 else 0) sf
                (8 * pkt.length + (ct * z.length ^ kt + 1) * (2 * p.length + 18) + 21) := by
              have hgen : ∀ r : Option Bool,
                  SB (sbSimBM p 9) s9 (match r with | some true => 0 | some false => 1 | none => 2)
                    sf (8 * pkt.length + (ct * z.length ^ kt + 1) * (2 * p.length + 18) + 20) →
                  SB (sbSeq3 (sbSimBM p 9) (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2)) (sbRet (0 : Fin 2)))
                    s9 (if (r == some true) then 1 else 0) sf
                    (8 * pkt.length + (ct * z.length ^ kt + 1) * (2 * p.length + 18) + 21) := by
                intro r hr
                cases r with
                | none =>
                    have hs := sb_seq3_2 (B₀ := sbRet (1 : Fin 2)) (B₁ := sbRet (0 : Fin 2))
                      hr (sb_ret (0 : Fin 2) sf)
                    exact sb_weaken (by simpa only [show (none == (some true : Option Bool)) = false from rfl,
                      Bool.false_eq_true, ↓reduceIte] using hs) (by omega)
                | some b =>
                    cases b with
                    | false =>
                        have hs := sb_seq3_1 (B₀ := sbRet (1 : Fin 2)) (B₂ := sbRet (0 : Fin 2))
                          hr (sb_ret (0 : Fin 2) sf)
                        exact sb_weaken (by
                          simpa only [show ((some false : Option Bool) == some true) = false from rfl,
                          Bool.false_eq_true, ↓reduceIte] using hs) (by omega)
                    | true =>
                        have hs := sb_seq3_0 (B₁ := sbRet (0 : Fin 2)) (B₂ := sbRet (0 : Fin 2))
                          hr (sb_ret (1 : Fin 2) sf)
                        exact sb_weaken (by simpa only [show ((some true : Option Bool) == some true) = true from rfl,
                          ↓reduceIte] using hs) (by omega)
              exact hgen (bmEvaluate p pkt (ct * z.length ^ kt)) hsf
            have hall : SB (sbAdvice1ClockSim p ct kt) st0
                (if (bmEvaluate p pkt (ct * z.length ^ kt) == some true) then 1 else 0) sf
                ((6 * (pairProof z ur).length + 10) +
                  (3 + ((7 * (s1 r11).length + 5) +
                    ((kt + 1) * (z.length ^ kt * (7 * z.length + 14) + 5) +
                      ((ct * (7 * z.length ^ kt + 7) + 1) +
                        ((2 * (s4 r7).length + 2) +
                          ((2 * (s5 r8).length + 2) +
                            ((14 * z.length + 7 * ur.length + 20) +
                              ((2 * (s7 r11).length + 2) +
                                ((2 * (s8 r12).length + 2) +
                                  (8 * pkt.length + (ct * z.length ^ kt + 1) * (2 * p.length + 18) + 21))))))))))) :=
              sb_seq2_0 e1 (sb_seq2_1 hchk (sb_seq1 e2' (sb_seq1 e3' (sb_seq1 e4' (sb_seq1 e5
                (sb_seq1 e6 (sb_seq1 e7' (sb_seq1 e8 (sb_seq1 e9 hsim)))))))))
            have hpkt_len : (pairProof z ur).length = pkt.length := by rw [← hpkt_eq]
            have hs7_11 : (s7 r11).length = z.length := by
              simp [s7, s6, s5, s4, s3, s2, s1, r12, r11, r8, r7, r1, r0]
            have hs8_12 : (s8 r12).length = ur.length := by
              simp [s8, s7, s6, s5, s4, s3, s2, s1, r12, r11, r8, r7, r1, r0]
            have hs4_7 : (s4 r7).length = z.length := by simp [s4, s3, hs2_7, r8, r7, r1]
            have hs5_8 : (s5 r8).length = z.length ^ kt := by simp [s5, s4, s3, r8, r7, r1]
            let M := pkt.length + 2
            have hzM : z.length ≤ M := by omega
            have hpowM : z.length ^ kt ≤ M ^ kt := Nat.pow_le_pow_left hzM kt
            have hpow1 : M ^ kt ≤ M ^ d_tot := Nat.pow_le_pow_right (by omega) (by omega)
            have h1M : 1 ≤ M ^ d_tot := Nat.one_le_pow _ _ (by omega)
            have hM1 : M ≤ M ^ d_tot := by
              calc M = M ^ 1 := (Nat.pow_one M).symm
                _ ≤ M ^ d_tot := Nat.pow_le_pow_right (by omega) (by omega)
            have h7z : z.length ^ kt * (7 * z.length + 14) ≤ 14 * M ^ d_tot := by
              have h14 : 7 * z.length + 14 ≤ 14 * M := by omega
              calc z.length ^ kt * (7 * z.length + 14) ≤ M ^ kt * (14 * M) :=
                    Nat.mul_le_mul hpowM h14
                _ = 14 * M ^ (kt + 1) := by rw [Nat.pow_succ]; ring
            refine ⟨sf, ?_⟩
            dsimp only
            simp only [← hz_case, hz1, ↓reduceIte, bmTuple2, ← hpkt_eq]
            rw [hpkt_len, hs7_11, hs8_12, hs4_7, hs5_8] at hall
            refine sb_weaken hall ?_
            · have hb_pow : (kt + 1) * (z.length ^ kt * (7 * z.length + 14) + 5) ≤
                  (19 * kt + 19) * M ^ d_tot := by
                calc (kt + 1) * (z.length ^ kt * (7 * z.length + 14) + 5)
                    ≤ (kt + 1) * (14 * M ^ d_tot + 5 * M ^ d_tot) :=
                      Nat.mul_le_mul_left _ (by omega)
                  _ = ((kt + 1) * 19) * M ^ d_tot := by rw [← Nat.add_mul, ← Nat.mul_assoc]
                  _ ≤ (19 * kt + 19) * M ^ d_tot := Nat.mul_le_mul_right _ (by omega)
              have hb_sc : ct * (7 * z.length ^ kt + 7) + 1 ≤ (14 * ct + 1) * M ^ d_tot := by
                calc ct * (7 * z.length ^ kt + 7) + 1 ≤ ct * (14 * M ^ d_tot) + 1 * M ^ d_tot :=
                      Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
                  _ = (14 * ct + 1) * M ^ d_tot := by
                      rw [← Nat.mul_assoc ct 14 (M ^ d_tot), Nat.mul_comm ct 14, ← Nat.add_mul]
              have hb_sim : (ct * z.length ^ kt + 1) * (2 * p.length + 18) ≤
                  (ct + 1) * (2 * p.length + 18) * M ^ d_tot := by
                have hc1 : ct * z.length ^ kt + 1 ≤ (ct + 1) * M ^ d_tot := by
                  rw [Nat.add_mul, Nat.one_mul]
                  exact Nat.add_le_add (Nat.mul_le_mul_left ct (Nat.le_trans hpowM hpow1)) h1M
                calc (ct * z.length ^ kt + 1) * (2 * p.length + 18)
                    ≤ ((ct + 1) * M ^ d_tot) * (2 * p.length + 18) := Nat.mul_le_mul_right _ hc1
                  _ = (ct + 1) * (2 * p.length + 18) * M ^ d_tot := by ring
              have hlin : (6 * pkt.length + 10) + (3 + ((7 * (s1 r11).length + 5) +
                  (2 * z.length + 2) + (2 * z.length ^ kt + 2) + (14 * z.length + 7 * ur.length + 20) +
                  (2 * z.length + 2) + (2 * ur.length + 2) + (8 * pkt.length + 21))) ≤
                  80 * M ^ d_tot := by
                have hs111 : (s1 r11).length = z.length := by simp [s1, r12, r11]
                rw [hs111]
                have hle_tot : 6 * pkt.length + 10 + (3 + ((7 * z.length + 5) + (2 * z.length + 2) +
                    (2 * z.length ^ kt + 2) + (14 * z.length + 7 * ur.length + 20) +
                    (2 * z.length + 2) + (2 * ur.length + 2) + (8 * pkt.length + 21))) ≤
                    55 * M ^ d_tot := by
                  omega
                omega
              have hall_sum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hb_pow hb_sc) hb_sim) hlin
              calc _ ≤ (19 * kt + 19) * M ^ d_tot + (14 * ct + 1) * M ^ d_tot +
                    (ct + 1) * (2 * p.length + 18) * M ^ d_tot + 80 * M ^ d_tot := by
                    clear * - hall_sum; omega
                _ ≤ C_tot * M ^ d_tot := by
                    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
                    apply Nat.mul_le_mul_right
                    dsimp only [C_tot]; omega

/-- Bridge from `NearMaxCircuitAndLinearBounds.InBM_MA_Advice1` (`(x.length + 1)^kt` step bound
on `bmPairWord`) into `ClockedAlternationCore.InBM_MA_Advice1` (`(|pkt| + 2)^kt` step bound on
`bmTuple3`). -/
theorem nearMax_inBM_MA_Advice1_implies_inBM_MA_Advice1 {L : Word → Bool}
    (h : NearMaxCircuitAndLinearBounds.InBM_MA_Advice1 L) :
    InBM_MA_Advice1 L := by
  rcases h with ⟨p, a, cw, kw, cr, kr, ct, kt, hp⟩
  obtain ⟨p', ct', kt', hp'⟩ := sbAdvice1ClockSim_poly p ct kt
  refine ⟨p', a, cw, kw, cr, kr, ct', kt', fun x => ?_⟩
  have hsim : ∀ u r : Word,
      let pkt := bmTuple3 (a x.length :: x) u r
      (bmEvaluate p' pkt (ct' * (pkt.length + 2) ^ kt') == some true) =
        (BinaryMachine.evaluate p (bmPairWord (a x.length :: x) (bmPairWord u r))
          (ct * (x.length + 1) ^ kt) == some true) := by
    intro u r
    have hev := hp' (a x.length :: x) (bmTuple2 u r) (by simp)
    change bmEvaluate p' (bmTuple3 (a x.length :: x) u r)
        (ct' * ((bmTuple3 (a x.length :: x) u r).length + 2) ^ kt') = _ at hev
    dsimp only
    rw [hev]
    have hpair : bmPairWord (a x.length :: x) (bmPairWord u r) = bmTuple3 (a x.length :: x) u r := rfl
    rw [hpair, ← bmEvaluate_eq_evaluate]
    simp only [List.length_cons]
    have h1 : bmEvaluate p (bmTuple2 (a x.length :: x) (bmTuple2 u r)) (ct * (x.length + 1) ^ kt) =
        bmEvaluate p (bmTuple3 (a x.length :: x) u r) (ct * (x.length + 1) ^ kt) := rfl
    rw [h1]
    cases bmEvaluate p (bmTuple3 (a x.length :: x) u r) (ct * (x.length + 1) ^ kt) with
    | none => rfl
    | some b => cases b <;> rfl
  constructor
  · intro hLx
    obtain ⟨u, hu, hyes⟩ := (hp x).1 hLx
    refine ⟨u, hu, ?_⟩
    simpa only [hsim] using hyes
  · intro hLx u hu
    simpa only [hsim] using (hp x).2 hLx u hu

end PNP.ClockedAlternationHierarchy
