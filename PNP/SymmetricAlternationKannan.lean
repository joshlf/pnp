import PNP.KannanTheorem
import PNP.OptimalProofSystems

/-!
# Symmetric Alternation (`S_2^p`), Simultaneity Spoofing, and Constructive `S_2^p` Kannan (`F8`)

Phase-2 Possibility Tree Node `F8` (Chokepoint 2A: pushing constructive Kannan strictly
below $\Sigma_2^p$ down to symmetric alternation `S_2^p` = Russell–Sundaram 1998 / Cai 2001):

1. **Section 1 — Symmetric Alternation Class `S_2^p` (`InBM_S2P` & `InPolyS2P`):**
   - Formalizes both physical `BinaryMachine` symmetric alternation (`InBM_S2P`) and
     polynomial-witness symmetric alternation (`InPolyS2P`) alongside `InPolyPi2`.
   - Proves **100% `Classical.choice`-free** (`[propext]` / `[propext, Quot.sound]`):
     `inPolyS2P_simultaneous_iff`, `inPolyS2P_subset_sigma2_inter_pi2` (`S_2^p ⊆ Σ₂^p ∩ Π₂^p`),
     `satDirectRel_spec`, and `satWord_inPolyS2P`.
   - Also proves the explicit `BinaryMachine` inclusions `inNP_implies_inBM_S2P`,
     `coNP_implies_inBM_S2P`, `inBM_S2P_implies_inBM_Sigma2P_and_Pi2P`,
     `inBM_S2P_implies_inPolyS2P`, `inNP_implies_inPolyS2P`, and `coNP_implies_inPolyS2P`
     (inheriting `Classical.choice` only from upstream `BinaryMachine.evaluate` / `OptimalProofSystems`).
2. **Section 2 (`F8a = FALSE`) — Simultaneity Spoofing of Naive Unanchored Referees:**
   - Proves `simultaneous_referee_cannot_adapt_defect` and `spoofPairPacket_not_certified`:
     any single formula `f_raw` chosen by Skeptic without seeing Prover's packet is spoofed
     by an explicit 1-table/trace polynomial-size packet `spoofPairPacket`, showing why
     `B4.C`'s adaptive `∀ f` check (`checkPacketCertifiedBool`) cannot be naively copied into `S_2^p`.
3. **Section 3 (`F8b`) — Unconditional `S_2^p` Circuit Lower Bound & Constructive Analysis:**
   - Proves **100% `Classical.choice`-free** (`[propext]` / `[propext, Quot.sound]`):
     `wordLexLt_trichotomy_of_length_eq`, `tableDuelRel_spec_of_complete`,
     `kannanHardLang_inPolyS2P_of_inPPoly_satWord`, `s2p_kannan_ae_if_satWord_poly`,
     `fixedTableDuelLang_not_size`, `tableDuelRel_loses_against_smaller_defect`,
     `hasCertifiedPacketBool_eq_true_iff`, and `singleKannanAdviceBit_threshold_spec`,
     and deduces unconditional `s2p_kannan_circuit_lower_bound` (isolating `Classical.em`).
   - Proves **zero-`LEM`** (`Classical.em`-free) constructive theorems:
     - `constructive_s2p_finite_window_dichotomy` (every window computably resolves via
       `satWindowCounterexample?` into an explicit `satWord` slice failure or `fixedTableDuelLang`
       `S_2^p` duel failure);
     - `constructive_single_s2p_advice1_kannan_theorem` (`singleKannanLang c k ∈ InPolyS2P_Advice1`
       with 1 computable bit of slice advice `singleKannanAdviceBit`, isolating `Node F9`'s threshold).
-/

namespace PNP.SymmetricAlternationKannan

open PNP.OracleCircuit
open PNP.FiniteSearch
open PNP.ConstructiveKarpLipton
open PNP.KannanTheorem

abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Symmetric Alternation Class `S_2^p` (`InBM_S2P` & `InPolyS2P`) -/

/-- Physical 1-tape `BinaryMachine` symmetric alternation class `S_2^p` (Russell–Sundaram 1998 /
Canetti 1996): Prover (`u`) and Skeptic (`v`) submit witnesses simultaneously; on `L x = true`,
Prover has a `u` beating all `v` (`some true`), and on `L x = false`, Skeptic has a `v`
beating all `u` (`some false`). -/
def InBM_S2P (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c₁ k₁ c₂ k₂ ct kt : Nat),
    ∀ x : Word,
      (L x = true →
        ∃ u : Word, u.length = c₁ * (x.length + 1) ^ k₁ ∧
          ∀ v : Word, v.length = c₂ * (x.length + 1) ^ k₂ →
            BinaryMachine.evaluate p (x ++ u ++ v) (ct * (x.length + 1) ^ kt) = some true) ∧
      (L x = false →
        ∃ v : Word, v.length = c₂ * (x.length + 1) ^ k₂ ∧
          ∀ u : Word, u.length = c₁ * (x.length + 1) ^ k₁ →
            BinaryMachine.evaluate p (x ++ u ++ v) (ct * (x.length + 1) ^ kt) = some false)

/-- Polynomial-witness symmetric alternation class `S_2^p` over a total Boolean referee `R`. -/
def InPolyS2P (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ : Nat),
    ∀ x : Word,
      (L x = true →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ → R x u v = true) ∧
      (L x = false →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
          ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ → R x u v = false)

/-- Polynomial-witness 2-alternation $\Pi_2^p$ specification (`∀ u ∃ v`), dual to
`KannanTheorem.InPolySigma2`. -/
def InPolyPi2 (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ : Nat),
    ∀ x : Word, L x = true ↔
      ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧ R x u v = true

/-- Simultaneous equivalence characterization of any `InPolyS2P` referee `R`: both
`L x = true ↔ ∃ u ∀ v, R x u v = true`, `L x = false ↔ ∃ v ∀ u, R x u v = false`,
and `L x = true ↔ ∀ v ∃ u, R x u v = true` hold simultaneously (`Classical.choice`-free). -/
theorem inPolyS2P_simultaneous_iff {L : Word → Bool} {R : Word → Word → Word → Bool}
    {c₁ k₁ c₂ k₂ : Nat}
    (hR : ∀ x : Word,
      (L x = true →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ → R x u v = true) ∧
      (L x = false →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
          ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ → R x u v = false))
    (x : Word) :
    (L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ → R x u v = true) ∧
    (L x = false ↔
      ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
        ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ → R x u v = false) ∧
    (L x = true ↔
      ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧ R x u v = true) := by
  refine ⟨⟨(hR x).1, ?_⟩, ⟨(hR x).2, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, hall⟩
    cases hLx : L x with
    | true => rfl
    | false =>
        obtain ⟨v, hv, hfalse⟩ := (hR x).2 hLx
        have ht := hall v hv
        have hf := hfalse u hu
        rw [ht] at hf
        exact Bool.noConfusion hf
  · rintro ⟨v, hv, hall⟩
    cases hLx : L x with
    | false => rfl
    | true =>
        obtain ⟨u, hu, htrue⟩ := (hR x).1 hLx
        have hf := hall u hu
        have ht := htrue v hv
        rw [ht] at hf
        exact Bool.noConfusion hf
  · intro hLx v _
    obtain ⟨u, hu, hall⟩ := (hR x).1 hLx
    exact ⟨u, hu, hall v ‹_›⟩
  · intro hall
    cases hLx : L x with
    | true => rfl
    | false =>
        obtain ⟨v, hv, hfalse⟩ := (hR x).2 hLx
        obtain ⟨u, hu, htrue⟩ := hall v hv
        have hf := hfalse u hu
        rw [htrue] at hf
        exact Bool.noConfusion hf

/-- Choice-free inclusion `S_2^p ⊆ Σ₂^p ∩ Π₂^p` in the polynomial-witness model. -/
theorem inPolyS2P_subset_sigma2_inter_pi2 {L : Word → Bool} (h : InPolyS2P L) :
    InPolySigma2 L ∧ InPolyPi2 L := by
  rcases h with ⟨R, c₁, k₁, c₂, k₂, hR⟩
  exact ⟨⟨R, c₁, k₁, c₂, k₂, fun x => (inPolyS2P_simultaneous_iff hR x).1⟩,
    ⟨fun x v u => R x u v, c₂, k₂, c₁, k₁, fun x => (inPolyS2P_simultaneous_iff hR x).2.2⟩⟩

/-- Every physical `InBM_S2P` language belongs to `InPolyS2P` (constructive witness extraction;
inherits `Classical.choice` only from upstream `BinaryMachine.evaluate`). -/
theorem inBM_S2P_implies_inPolyS2P {L : Word → Bool} (h : InBM_S2P L) :
    InPolyS2P L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨fun x u v =>
      let N := x.length + 1
      decide (u.length = c₁ * N ^ k₁) &&
        (!decide (v.length = c₂ * N ^ k₂) ||
          decide (BinaryMachine.evaluate p (x ++ u ++ v) (ct * N ^ kt) = some true)),
    c₁ + 1, k₁, c₂ + 1, k₂, fun x => ?_⟩
  have h1 : c₁ * (x.length + 1) ^ k₁ ≤ (c₁ + 1) * (x.length + 1) ^ k₁ :=
    Nat.mul_le_mul_right _ (Nat.le_succ c₁)
  have h2 : c₂ * (x.length + 1) ^ k₂ ≤ (c₂ + 1) * (x.length + 1) ^ k₂ :=
    Nat.mul_le_mul_right _ (Nat.le_succ c₂)
  constructor
  · intro hLx
    obtain ⟨u, hu, hall⟩ := (hp x).1 hLx
    refine ⟨u, hu ▸ h1, fun v _ => ?_⟩
    dsimp only
    simp only [hu, decide_true, Bool.true_and]
    refine if hv : v.length = c₂ * (x.length + 1) ^ k₂ then ?_ else ?_
    · simp only [decide_eq_true hv, Bool.not_true, Bool.false_or, decide_eq_true (hall v hv)]
    · simp only [decide_eq_false hv, Bool.not_false, Bool.true_or]
  · intro hLx
    obtain ⟨v, hv, hall⟩ := (hp x).2 hLx
    refine ⟨v, hv ▸ h2, fun u _ => ?_⟩
    dsimp only
    refine if hu : u.length = c₁ * (x.length + 1) ^ k₁ then ?_ else ?_
    · have hf := hall u hu
      simp only [hu, hv, decide_true, Bool.not_true, Bool.false_or, Bool.true_and, hf]
      rfl
    · simp only [decide_eq_false hu, Bool.false_and]

/-! ### Physical `BinaryMachine` Inclusions (`NP, coNP ⊆ InBM_S2P ⊆ InBM_Sigma2P ∩ InBM_Pi2P`) -/

section BinaryMachineInclusions

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FramedCallLayout
open PNP.SATCertificate
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems

private theorem nat_le_sq {S : Nat} (h : 1 ≤ S) : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_left S h
private theorem nat_sq_le_cu {S : Nat} (h : 1 ≤ S) : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ h

private theorem mul_left_sq' (c s : Nat) : s * (c * s) = c * s ^ 2 := by
  rw [Nat.mul_left_comm, Nat.pow_two]

private theorem mul_pow_const' (c a s d : Nat) : c * (a * s) ^ d = (c * a ^ d) * s ^ d := by
  rw [Nat.mul_pow, Nat.mul_assoc]

private theorem encodeFields_app_tail (xs ys : List Word) (tl : List Symbol) :
    encodeFields xs ++ (encodeFields ys ++ tl) = encodeFields (xs ++ ys) ++ tl := by
  rw [← List.append_assoc, ← encodeFields_append]

private theorem flatMap_const_true_local (w : Word) :
    w.flatMap (fun _ => [true]) = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons _ tl ih => simp only [List.flatMap_cons, List.singleton_append, ih, List.length_cons, ← List.replicate_succ]

private def simPairBlock (ct kt e : Nat) : Block 2 :=
  unpackPairBlock.seq2 (passJump 0) (runNPSimBlock ct kt e)

private theorem simPairBlock_len_pos (ct kt e : Nat) : 0 < (simPairBlock ct kt e).len := by
  dsimp only [simPairBlock, Block.seq2]
  exact Nat.add_pos_left (Nat.add_pos_left unpackPairBlock_len_pos _) _

private def simPairProg (flip : Bool) (ct kt e : Nat) : Program :=
  runBoolBlock (if flip then (simPairBlock ct kt e).seq2 (passJump 1) (passJump 0) else simPairBlock ct kt e)

private theorem simPairProg_eval (flip : Bool) (p : Program) (ct kt : Nat) (x pf : Word) :
    let ans := decide (BinaryMachine.evaluate p (x ++ pf) (ct * (x.length + 1) ^ kt) = some true)
    let out := if flip then !ans else ans
    let fuel := 1 + ((950 * ((pairProof x pf).length + 10) ^ 3 +
      runNPSimCost ct kt (Encodable.encode p) * ((pairProof x pf).length + 10) ^ (10 * kt + 14) + 1) + 1)
    BinaryMachine.evaluate (simPairProg flip ct kt (Encodable.encode p)) (pairProof x pf) fuel = some out := by
  dsimp only
  set e := Encodable.encode p
  set z := pairProof x pf
  set S := z.length + 10
  set ans := decide (BinaryMachine.evaluate p (x ++ pf) (ct * (x.length + 1) ^ kt) = some true)
  set out := if flip then !ans else ans
  have hx_z : x.length ≤ z.length := by simp only [z, pairProof_length]; omega
  have hq_z : (x ++ pf).length ≤ z.length := by
    simp only [z, pairProof_length, List.length_append]
    omega
  have hans_eq : decide (BinaryMachine.evalCode e (x ++ pf) (ct * (x.length + 1) ^ kt) = some true) = ans := by
    simp only [e, ans, BinaryMachine.evalCode_encode]
  have hbody : ∀ {pr : Program} {b : Nat} {ex : Fin 2 → Nat},
      Installed (simPairBlock ct kt e) pr b ex →
      ∃ tf td, tf ≤ 950 * S ^ 3 + runNPSimCost ct kt e * S ^ (10 * kt + 14) ∧
        Executes (step pr) (b, [], none, encodeFields [z] ++ blanks 0) tf
          (ex (if ans then 1 else 0), td) := by
    intro pr b ex hinst
    unfold simPairBlock at hinst
    obtain ⟨iUnp, _, iSim⟩ := hinst.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    have hunp := unpackPairBlock_exec iUnp z 0
    rw [unpackPairProof_pairProof] at hunp
    obtain ⟨_, t1, M1, ht1, e1⟩ := hunp
    change t1 ≤ 950 * S ^ 3 at ht1
    rw [exits2_one, entry_of_pos (runNPSimBlock_len_pos ct kt e)] at e1
    obtain ⟨t2, RF2, ht2, e2⟩ := runNPSimBlock_exec ct kt e iSim z (x ++ pf) x hx_z hq_z M1
    change t2 ≤ runNPSimCost ct kt e * S ^ (10 * kt + 14) at ht2
    rw [hans_eq] at e2
    exact ⟨t1 + t2, _, Nat.add_le_add ht1 ht2, execComp e1 e2⟩
  cases flip
  · refine runBoolBlock_eval (simPairBlock_len_pos ct kt e) (fun {ex} hi => ?_)
    obtain ⟨tf, td, htf, hex⟩ := hbody hi
    exact ⟨tf, td, Nat.le_trans htf (Nat.le_succ _), hex⟩
  · have hlen_pos : 0 < ((simPairBlock ct kt e).seq2 (passJump (1 : Fin 2)) (passJump (0 : Fin 2))).len := by
      dsimp only [Block.seq2]
      exact Nat.add_pos_left (Nat.add_pos_left (simPairBlock_len_pos ct kt e) _) _
    refine runBoolBlock_eval hlen_pos (fun {ex} hi => ?_)
    obtain ⟨iS, iP1, iP0⟩ := hi.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    obtain ⟨tf, td, htf, hex⟩ := hbody iS
    cases hans : ans
    · simp only [hans, Bool.false_eq_true, ↓reduceIte, exits2_zero] at hex
      rw [entry_of_pos (passJump_len_pos (1 : Fin 2))] at hex
      have ep := passJump_exec iP1 td
      refine ⟨tf + 1, td, Nat.add_le_add_right htf 1, ?_⟩
      simpa only [out, hans, Bool.not_false, ↓reduceIte] using execComp hex ep
    · simp only [hans, ↓reduceIte, exits2_one] at hex
      rw [entry_of_pos (passJump_len_pos (0 : Fin 2))] at hex
      have ep := passJump_exec iP0 td
      refine ⟨tf + 1, td, Nat.add_le_add_right htf 1, ?_⟩
      simpa only [out, hans, Bool.not_true, Bool.false_eq_true, ↓reduceIte] using execComp hex ep

private theorem prep_pow_bound {tf S_z C_in A K_in K_kw N : Nat}
    (h : S_z ≤ A * N ^ K_kw) (htf : tf ≤ C_in * S_z ^ K_in) :
    tf ≤ (C_in * A ^ K_in) * N ^ (K_kw * K_in) := by
  have hp := Nat.pow_le_pow_left h K_in
  rw [Nat.mul_pow, ← Nat.pow_mul] at hp
  have hm := Nat.mul_le_mul_left C_in hp
  rw [← Nat.mul_assoc] at hm
  exact Nat.le_trans htf hm

private theorem simPairProg_total_bound {ct kt e N K_kw1 C_tail C_t_fin K_tail K_t_fin C_prep K_prep C_tot K_tot S_p A : Nat}
    (hN1 : 1 ≤ N) (hS_p1 : 1 ≤ S_p) (hK_tail3 : 3 ≤ K_tail) (hK_tail10 : 10 * kt + 14 ≤ K_tail)
    (hKt_eq : K_t_fin = K_kw1 * K_tail) (hCt_eq : C_tail = 1000 + runNPSimCost ct kt e)
    (hCtf_eq : C_t_fin = C_tail * A ^ K_tail + 10)
    (hKtot_eq : K_tot = max K_t_fin K_prep) (hCtot_eq : C_tot = C_t_fin + C_prep + 10)
    (hS_p : S_p ≤ A * N ^ K_kw1) :
    C_prep * N ^ K_prep + 2 +
        (1 + ((950 * S_p ^ 3 + runNPSimCost ct kt e * S_p ^ (10 * kt + 14) + 1) + 1)) ≤
      C_tot * N ^ K_tot := by
  have h3 : S_p ^ 3 ≤ S_p ^ K_tail := Nat.pow_le_pow_right hS_p1 hK_tail3
  have h10 : S_p ^ (10 * kt + 14) ≤ S_p ^ K_tail := Nat.pow_le_pow_right hS_p1 hK_tail10
  have hpow : S_p ^ K_tail ≤ A ^ K_tail * N ^ K_t_fin := by
    have hp := Nat.pow_le_pow_left hS_p K_tail
    rwa [Nat.mul_pow, ← Nat.pow_mul, ← hKt_eq] at hp
  have h1_Kt : 1 ≤ N ^ K_t_fin := Nat.one_le_pow K_t_fin N hN1
  have hC : 950 * S_p ^ 3 + runNPSimCost ct kt e * S_p ^ (10 * kt + 14) ≤ C_tail * S_p ^ K_tail := by
    rw [hCt_eq, Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (Nat.mul_le_mul_left 950 h3) (Nat.mul_le_mul_right _ (by decide)))
      (Nat.mul_le_mul_left _ h10)
  have hCt : C_tail * S_p ^ K_tail ≤ (C_tail * A ^ K_tail) * N ^ K_t_fin := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C_tail hpow
  have hfin_eq : C_t_fin * N ^ K_t_fin = (C_tail * A ^ K_tail) * N ^ K_t_fin + 10 * N ^ K_t_fin := by
    rw [hCtf_eq, Nat.add_mul]
  have ht_tail : 1 + ((950 * S_p ^ 3 + runNPSimCost ct kt e * S_p ^ (10 * kt + 14) + 1) + 1) ≤
      C_t_fin * N ^ K_t_fin := by omega
  have hK1 : N ^ K_t_fin ≤ N ^ K_tot := Nat.pow_le_pow_right hN1 (hKtot_eq ▸ Nat.le_max_left _ _)
  have hK2 : N ^ K_prep ≤ N ^ K_tot := Nat.pow_le_pow_right hN1 (hKtot_eq ▸ Nat.le_max_right _ _)
  have h1_Ktot : 1 ≤ N ^ K_tot := Nat.one_le_pow K_tot N hN1
  have h1 := Nat.le_trans ht_tail (Nat.mul_le_mul_left _ hK1)
  have h2 : C_prep * N ^ K_prep ≤ C_prep * N ^ K_tot := Nat.mul_le_mul_left _ hK2
  rw [hCtot_eq, Nat.add_mul, Nat.add_mul]
  clear * - h1 h2 h1_Ktot; omega

private theorem mul_sq_add_le {t a b c S B : Nat} (k1 k2 : Nat)
    (ht : t ≤ a + b * c) (ha : a ≤ k1 * S) (hb : b ≤ S) (hc : c ≤ k2 * S)
    (hsq : S ≤ S ^ 2) (hk : k1 + k2 ≤ B) : t ≤ B * S ^ 2 := by
  have hm := Nat.mul_le_mul hb hc
  rw [mul_left_sq'] at hm
  have hsum := Nat.le_trans ht (Nat.add_le_add (Nat.le_trans ha (Nat.mul_le_mul_left k1 hsq)) hm)
  rw [← Nat.add_mul] at hsum
  exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hk)

private theorem cube_add_le {t a C x S B : Nat} (k1 k2 k3 : Nat)
    (ht : t ≤ a + C * x ^ 3 + 1) (ha : a ≤ k1 * S) (hx : x ≤ k2 * S)
    (hC : C * k2 ^ 3 ≤ k3) (hsq : S ≤ S ^ 2) (hcu : S ^ 2 ≤ S ^ 3)
    (h1 : 1 ≤ S ^ 3) (hk : k1 + k3 + 1 ≤ B) : t ≤ B * S ^ 3 := by
  have hp := Nat.pow_le_pow_left hx 3
  rw [Nat.mul_pow] at hp
  have hc : C * x ^ 3 ≤ k3 * S ^ 3 := calc
    C * x ^ 3 ≤ C * (k2 ^ 3 * S ^ 3) := Nat.mul_le_mul_left C hp
    _ = C * k2 ^ 3 * S ^ 3 := (Nat.mul_assoc _ _ _).symm
    _ ≤ k3 * S ^ 3 := Nat.mul_le_mul_right _ hC
  have ha3 := Nat.le_trans ha (Nat.mul_le_mul_left k1 (Nat.le_trans hsq hcu))
  have hsum : t ≤ (k1 * S ^ 3 + k3 * S ^ 3) + 1 * S ^ 3 :=
    Nat.le_trans ht (Nat.add_le_add (Nat.add_le_add ha3 hc) ((Nat.one_mul (S ^ 3)).symm ▸ h1))
  rw [← Nat.add_mul, ← Nat.add_mul] at hsum
  exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hk)

/-- `Block 2` turning `[x]` into `[pairProof x []]` (`exit 0`). -/
private def packEmptyPairBlock : Block 2 :=
  ((pushFieldIrred 1).seq
    ((mapScanIrred 0 0 (fun _ => [true])).seq
      ((appendConstIrred 1 [false]).seq
        ((mapScanIrred 0 0 (fun b => [b])).seq
          (dropPrefixFields 1))))).seq (passJump 0)

private theorem packEmptyPairBlock_len_pos : 0 < packEmptyPairBlock.len := by
  dsimp only [packEmptyPairBlock, Block.seq]
  exact Nat.add_pos_left (Nat.add_pos_left (pushFieldIrred_len_pos 1) _) _

private theorem packEmptyPairBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed packEmptyPairBlock p base exits) (x : Word) :
    ∃ tf M', tf ≤ 1200 * (x.length + 10) ^ 3 ∧
      Executes (step p) (base, [], none, encodeFields [x] ++ blanks 0) tf
        (exits 0, [], none, encodeFields [pairProof x []] ++ blanks M') := by
  set S := x.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := Nat.le_trans (by decide) hS10
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS_cu : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have h1_cu : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  unfold packEmptyPairBlock at h
  have hB := h.seq_left (Or.inl (by decide))
  have j1 := hB.seq_left (Or.inl (by decide))
  have j2 := hB.seq_right.seq_left (Or.inl (by decide))
  have j3 := hB.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j4 := hB.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j5 := hB.seq_right.seq_right.seq_right.seq_right
  have j6 := h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [x] rfl j1 [] 0
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [] [] (fun _ => [true]) x [] rfl rfl j2 [] M1
  simp only [List.nil_append, flatMap_const_true_local] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec [x] (List.replicate x.length true) [false] rfl j3 [] M2
  have hu_x : List.replicate x.length true ++ [false] = SATCertificate.unary x.length := rfl
  rw [hu_x] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec [] [] (fun b => [b]) x (SATCertificate.unary x.length) rfl rfl j4 [] M3
  simp only [List.nil_append, flatMap_singleton_id] at e4
  have hp_x : SATCertificate.unary x.length ++ x = pairProof x [] := by
    simp only [pairProof, List.append_nil]
  rw [hp_x] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := dropPrefixFields_exec 1 [x] rfl (pairProof x []) j5 M4
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 0 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 1 _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 0 _)] at e3
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 1)] at e4
  rw [exits1_app, entry_of_pos (passJump_len_pos 0)] at e5
  have e6 := passJump_exec j6 ([], none, encodeFields [pairProof x []] ++ blanks M5)
  simp only [fieldsCost, List.length_nil, List.length_singleton, List.length_replicate,
    SATCertificate.unary_length, pairProof_length, max_self] at ht1 ht2 ht3 ht4 ht5
  have ht2' : t2 ≤ 15 * S ^ 2 :=
    mul_sq_add_le 2 10 ht2 (by clear * -; dsimp only [S]; omega)
      (by clear * -; dsimp only [S]; omega) (by clear * -; dsimp only [S]; omega) hS_sq (by decide)
  have ht4' : t4 ≤ 15 * S ^ 2 :=
    mul_sq_add_le 2 10 ht4 (by clear * -; dsimp only [S]; omega)
      (by clear * -; dsimp only [S]; omega) (by clear * -; dsimp only [S]; omega) hS_sq (by decide)
  have ht5' : t5 ≤ 1080 * S ^ 3 := by
    have hp := Nat.pow_le_pow_left (show x.length + 2 + 0 + (2 * x.length + 0 + 1) + 10 ≤ 3 * S by clear * -; dsimp only [S]; omega) 3
    have hm := Nat.mul_le_mul_left 40 hp
    rw [mul_pow_const'] at hm
    exact Nat.le_trans ht5 hm
  have hfin : t1 + (t2 + (t3 + (t4 + (t5 + 1)))) ≤ 1200 * S ^ 3 := by
    clear * - ht1 ht2' ht3 ht4' ht5' hS10 hS_sq hS_cu h1_cu; omega
  exact ⟨t1 + (t2 + (t3 + (t4 + (t5 + 1)))), M5, hfin,
    execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))⟩

/-- `Block 2` turning `[x ++ w]` (`w.length = cw * (x.length + 1) ^ kw`, `1 ≤ cw`) into
`[pairProof x w]` (`exit 0`). -/
private def packSplitPairBlock (cw kw : Nat) : Block 2 :=
  (((pushFieldIrred 1).seq
      ((mapScanIrred 0 0 (fun _ => [true])).seq
        ((pushFieldIrred 2).seq (findSplitLoop cw kw)))).seq2
    (passJump 0)
    ((pushFieldIrred 3).seq
      ((mapScanIrred 2 0 (fun _ => [true])).seq
        ((appendConstIrred 3 [false]).seq
          ((mapScanIrred 0 2 (fun b => [b])).seq
            ((dropPrefixFields 3).seq (passJump 0)))))))

private theorem packSplitPairBlock_len_pos (cw kw : Nat) : 0 < (packSplitPairBlock cw kw).len := by
  dsimp only [packSplitPairBlock, Block.seq2, Block.seq]
  exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (pushFieldIrred_len_pos 1) _) _) _

private theorem packSplitPairBlock_exec {p : Program} {cw : Nat} (hcw : 1 ≤ cw) (kw : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (packSplitPairBlock cw kw) p base exits)
    (x w : Word) (hw : w.length = cw * (x.length + 1) ^ kw) :
    let z := x ++ w
    let S := z.length + 10
    ∃ tf M', tf ≤ (findSplitStepCost cw kw + 15000) * S ^ (2 * kw + 5) ∧
      Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf
        (exits 0, [], none, encodeFields [pairProof x w] ++ blanks M') := by
  dsimp only
  set z := x ++ w
  set S := z.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := Nat.le_trans (by decide) hS10
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS_cu : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have h3_Kp : S ^ 3 ≤ S ^ (2 * kw + 5) := Nat.pow_le_pow_right hS1 (by omega)
  have h2_Kp : S ^ 2 ≤ S ^ (2 * kw + 5) := Nat.pow_le_pow_right hS1 (by omega)
  have h1_Kp : 1 ≤ S ^ (2 * kw + 5) := Nat.one_le_pow (2 * kw + 5) S hS1
  have hx_z : x.length ≤ z.length := by simp only [z, List.length_append, Nat.le_add_right]
  unfold packSplitPairBlock at h
  obtain ⟨iFind, _, iRest⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := findSplitInitAndLoop_exec hcw kw iFind x w hw 0
  rw [exits2_one, entry_of_pos (Nat.add_pos_left (pushFieldIrred_len_pos 3) _)] at e1
  have j1 := iRest.seq_left (Or.inl (by decide))
  have j2 := iRest.seq_right.seq_left (Or.inl (by decide))
  have j3 := iRest.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j4 := iRest.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j5 := iRest.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j6 := iRest.seq_right.seq_right.seq_right.seq_right.seq_right
  set u_z := List.replicate z.length true
  set u_x := List.replicate x.length true
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [z, u_z, u_x] rfl j1 [] M1
  obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec [z, u_z] [] (fun _ => [true]) u_x [] rfl rfl j2 [] M2
  have hu_len : u_x.length = x.length := List.length_replicate
  simp only [List.cons_append, List.nil_append, flatMap_const_true_local, hu_len] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := appendConstIrred_exec [z, u_z, u_x] u_x [false] rfl j3 [] M3
  have hu_x : u_x ++ [false] = SATCertificate.unary x.length := rfl
  rw [hu_x] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := mapScanIrred_exec [] [u_z, u_x] (fun b => [b]) z (SATCertificate.unary x.length) rfl rfl j4 [] M4
  simp only [List.nil_append, flatMap_singleton_id] at e5
  have hp_xw : SATCertificate.unary x.length ++ z = pairProof x w := by
    simp only [pairProof, z, List.append_assoc]
  rw [hp_xw] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := dropPrefixFields_exec 3 [z, u_z, u_x] rfl (pairProof x w) j5 M5
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 2 0 _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 3 _)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 2 _)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (dropPrefixFields_len_pos 3)] at e5
  rw [exits1_app, entry_of_pos (passJump_len_pos 0)] at e6
  have e7 := passJump_exec j6 ([], none, encodeFields [pairProof x w] ++ blanks M6)
  simp only [fieldsCost, u_z, u_x, List.length_replicate, List.length_nil,
    List.length_singleton, SATCertificate.unary_length, pairProof_length, max_self] at ht2 ht3 ht4 ht5 ht6
  have ht3' : t3 ≤ 20 * S ^ 2 :=
    mul_sq_add_le 4 10 ht3 (by clear * - hx_z; dsimp only [S]; omega)
      (by clear * - hx_z; dsimp only [S]; omega) (by clear * - hx_z; dsimp only [S]; omega) hS_sq (by decide)
  have ht5' : t5 ≤ 25 * S ^ 2 :=
    mul_sq_add_le 6 15 ht5 (by clear * - hx_z; dsimp only [S]; omega)
      (by clear * -; dsimp only [S]; omega) (by clear * - hx_z; dsimp only [S]; omega) hS_sq (by decide)
  have ht6' : t6 ≤ 10800 * S ^ 3 := by
    have hw_z : w.length ≤ z.length := by simp only [z, List.length_append, Nat.le_add_left]
    have hp := Nat.pow_le_pow_left
      (show z.length + 2 + (z.length + 2 + (x.length + 2 + 0)) + (2 * x.length + w.length + 1) + 10 ≤ 6 * S by
        clear * - hx_z hw_z; dsimp only [S]; omega) 3
    have hm := Nat.mul_le_mul_left 40 hp
    rw [mul_pow_const'] at hm
    exact Nat.le_trans ht6 (Nat.le_trans hm (Nat.mul_le_mul_right _ (by decide)))
  change t1 ≤ (findSplitStepCost cw kw + 50) * S ^ (2 * kw + 5) at ht1
  rw [Nat.add_mul] at ht1
  have hlin : t2 + t4 + 1 ≤ 20 * S := by clear * - ht2 ht4 hx_z; dsimp only [S]; omega
  have h20S : 20 * S ≤ 20 * S ^ 3 := Nat.mul_le_mul_left 20 (Nat.le_trans hS_sq hS_cu)
  have hrest_le : t2 + (t3 + (t4 + (t5 + (t6 + 1)))) ≤ 14000 * S ^ (2 * kw + 5) := by
    have hs3 : t2 + (t3 + (t4 + (t5 + (t6 + 1)))) ≤ 14000 * S ^ 3 := by
      clear * - hlin h20S ht3' ht5' ht6' hS_cu; omega
    exact Nat.le_trans hs3 (Nat.mul_le_mul_left 14000 h3_Kp)
  have hsum : t1 + (t2 + (t3 + (t4 + (t5 + (t6 + 1))))) ≤
      (findSplitStepCost cw kw + 15000) * S ^ (2 * kw + 5) := by
    rw [Nat.add_mul]
    clear * - ht1 hrest_le; omega
  exact ⟨_, M6, hsum, execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 e7)))))⟩

private theorem np_to_total_s2p_helper (flip : Bool) (p_np : Program) (cw kw ct_np kt_np : Nat) :
    ∃ (prog : Program) (C_tot K_tot : Nat),
      ∀ x w : Word, w.length = cw * (x.length + 1) ^ kw →
        let N := x.length + 1
        let ans := decide (BinaryMachine.evaluate p_np (x ++ w) (ct_np * N ^ kt_np) = some true)
        BinaryMachine.evaluate prog (x ++ w) (C_tot * N ^ K_tot) =
          some (if flip then !ans else ans) := by
  set e := Encodable.encode p_np
  set tail := simPairProg flip ct_np kt_np e
  set K_kw := max kw 1
  set K_tail := max 3 (10 * kt_np + 14)
  set C_tail := 1000 + runNPSimCost ct_np kt_np e
  set C_t_fin := C_tail * (cw + 12) ^ K_tail + 10
  set K_t_fin := K_kw * K_tail
  set C_prep := if cw = 0 then 1200 * 10 ^ 3 else (findSplitStepCost cw kw + 15000) * (cw + 12) ^ (2 * kw + 5)
  set K_prep := if cw = 0 then 3 else K_kw * (2 * kw + 5)
  set prep := if cw = 0 then packEmptyPairBlock else packSplitPairBlock cw kw
  set prog := branchPreprocessProgram prep tail
  set K_tot := max K_t_fin K_prep
  set C_tot := C_t_fin + C_prep + 10
  have hprep_pos : 0 < prep.len := by
    dsimp only [prep]; split_ifs
    · exact packEmptyPairBlock_len_pos
    · exact packSplitPairBlock_len_pos cw kw
  refine ⟨prog, C_tot, K_tot, fun x w hw => ?_⟩
  dsimp only
  set N := x.length + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have h1_Nk : 1 ≤ N ^ K_kw := Nat.one_le_pow K_kw N hN1
  have hN_Nk : N ≤ N ^ K_kw := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (Nat.le_max_right kw 1)
  have hkw_Nk : N ^ kw ≤ N ^ K_kw := Nat.pow_le_pow_right hN1 (Nat.le_max_left kw 1)
  have hS_p : (pairProof x w).length + 10 ≤ (cw + 12) * N ^ K_kw := by
    have hw_le : w.length ≤ cw * N ^ K_kw := hw ▸ Nat.mul_le_mul_left cw hkw_Nk
    have hx_le : x.length + 1 ≤ N ^ K_kw := by clear * - hN_Nk; dsimp only [N] at hN_Nk; exact hN_Nk
    have h12 : (cw + 12) * N ^ K_kw = cw * N ^ K_kw + 12 * N ^ K_kw := Nat.add_mul cw 12 (N ^ K_kw)
    simp only [pairProof_length]
    clear * - hw_le hx_le h1_Nk h12; omega
  set S_p := (pairProof x w).length + 10
  have hS_p1 : 1 ≤ S_p := by dsimp only [S_p]; omega
  set t_tail := 1 + ((950 * S_p ^ 3 + runNPSimCost ct_np kt_np e * S_p ^ (10 * kt_np + 14) + 1) + 1)
  have hsum_tot : C_prep * N ^ K_prep + 2 + t_tail ≤ C_tot * N ^ K_tot :=
    simPairProg_total_bound hN1 hS_p1 (Nat.le_max_left 3 _) (Nat.le_max_right 3 _) rfl rfl rfl rfl rfl hS_p
  refine branchPreprocess_exit0 hprep_pos tail (t₁ := t_tail) ?_ (simPairProg_eval flip p_np ct_np kt_np x w)
  intro exB hiB
  by_cases hcw0 : cw = 0
  · have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by rw [hw, hcw0, Nat.zero_mul])
    subst hw0
    have hprep_eq : prep = packEmptyPairBlock := by simp only [prep, hcw0, ↓reduceIte]
    have hiP : Installed packEmptyPairBlock prog 1 exB := hprep_eq ▸ hiB
    obtain ⟨tf, M', htf, hex⟩ := packEmptyPairBlock_exec hiP x
    have hx10 : x.length + 10 ≤ 10 * N ^ 1 := by simp only [Nat.pow_one]; dsimp only [N]; omega
    have htf_b : tf ≤ C_prep * N ^ K_prep := by
      have hCp : C_prep = 1200 * 10 ^ 3 := by simp only [C_prep, hcw0, ↓reduceIte]
      have hKp : K_prep = 3 := by simp only [K_prep, hcw0, ↓reduceIte]
      rw [hCp, hKp]
      simpa only [Nat.one_mul] using prep_pow_bound hx10 htf
    refine ⟨tf, M', Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right htf_b 2) t_tail) hsum_tot, ?_⟩
    simpa only [List.append_nil] using hex
  · have hcw1 : 1 ≤ cw := Nat.pos_of_ne_zero hcw0
    have hprep_eq : prep = packSplitPairBlock cw kw := by simp only [prep, hcw0, ↓reduceIte]
    have hiP : Installed (packSplitPairBlock cw kw) prog 1 exB := hprep_eq ▸ hiB
    obtain ⟨tf, M', htf, hex⟩ := packSplitPairBlock_exec hcw1 kw hiP x w hw
    have hz10 : (x ++ w).length + 10 ≤ (cw + 12) * N ^ K_kw := by
      clear * - hw hkw_Nk hN_Nk h1_Nk
      have hw_le : w.length ≤ cw * N ^ K_kw := hw ▸ Nat.mul_le_mul_left cw hkw_Nk
      have h12 := Nat.add_mul cw 12 (N ^ K_kw)
      have hx_le : x.length + 1 ≤ N ^ K_kw := hN_Nk
      simp only [List.length_append]
      omega
    have htf_b : tf ≤ C_prep * N ^ K_prep := by
      have hCp : C_prep = (findSplitStepCost cw kw + 15000) * (cw + 12) ^ (2 * kw + 5) := by
        simp only [C_prep, hcw0, ↓reduceIte]
      have hKp : K_prep = K_kw * (2 * kw + 5) := by simp only [K_prep, hcw0, ↓reduceIte]
      rw [hCp, hKp]
      exact prep_pow_bound hz10 htf
    exact ⟨tf, M', Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right htf_b 2) t_tail) hsum_tot, hex⟩

/-- Every `NP` language belongs to physical `InBM_S2P` (constructive block compilation;
inherits `Classical.choice` only from upstream `BinaryMachine.evaluate` / `OptimalProofSystems`). -/
theorem inNP_implies_inBM_S2P {L : Word → Bool} (h : SATCertificate.InNP L) :
    InBM_S2P L := by
  rcases h with ⟨p_np, cw, kw, ct_np, kt_np, hp⟩
  obtain ⟨prog, C_tot, K_tot, heval⟩ := np_to_total_s2p_helper false p_np cw kw ct_np kt_np
  refine ⟨prog, cw, kw, 0, 0, C_tot, K_tot, fun x => ⟨?_, ?_⟩⟩
  · intro hLx
    obtain ⟨u, hu, hev⟩ := (hp x).mp hLx
    refine ⟨u, hu, fun v hv => ?_⟩
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by simpa only [Nat.zero_mul] using hv)
    subst hv0
    simpa only [List.append_nil, hev, decide_true, Bool.false_eq_true, ↓reduceIte] using heval x u hu
  · intro hLx
    refine ⟨[], by simp only [List.length_nil, Nat.zero_mul], fun u hu => ?_⟩
    have hne : BinaryMachine.evaluate p_np (x ++ u) (ct_np * (x.length + 1) ^ kt_np) ≠ some true := by
      intro htr
      have hLx_t := (hp x).mpr ⟨u, hu, htr⟩
      rw [hLx] at hLx_t
      exact Bool.noConfusion hLx_t
    simpa only [List.append_nil, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte] using
      heval x u hu

/-- Every `coNP` language (`!L ∈ InNP`) belongs to physical `InBM_S2P` (constructive block compilation;
inherits `Classical.choice` only from upstream `BinaryMachine.evaluate` / `OptimalProofSystems`). -/
theorem coNP_implies_inBM_S2P {L : Word → Bool}
    (h : SATCertificate.InNP (fun x => !L x)) :
    InBM_S2P L := by
  rcases h with ⟨p_np, cw, kw, ct_np, kt_np, hp⟩
  obtain ⟨prog, C_tot, K_tot, heval⟩ := np_to_total_s2p_helper true p_np cw kw ct_np kt_np
  refine ⟨prog, 0, 0, cw, kw, C_tot, K_tot, fun x => ⟨?_, ?_⟩⟩
  · intro hLx
    refine ⟨[], by simp only [List.length_nil, Nat.zero_mul], fun v hv => ?_⟩
    have hne : BinaryMachine.evaluate p_np (x ++ v) (ct_np * (x.length + 1) ^ kt_np) ≠ some true := by
      intro htr
      have hnl := (hp x).mpr ⟨v, hv, htr⟩
      dsimp only at hnl
      rw [hLx] at hnl
      exact Bool.noConfusion hnl
    simpa only [List.append_nil, decide_eq_false hne, Bool.not_false, ↓reduceIte] using
      heval x v hv
  · intro hLx
    have hnl : (!L x) = true := by simp [hLx]
    obtain ⟨v, hv, hev⟩ := (hp x).mp hnl
    refine ⟨v, hv, fun u hu => ?_⟩
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by simpa only [Nat.zero_mul] using hu)
    subst hu0
    simpa only [List.append_nil, hev, decide_true, Bool.not_true, ↓reduceIte] using heval x v hv

private def split2TargetLen (c₂ k₂ c₁ k₁ m : Nat) : Nat :=
  m + c₂ * (m + 1) ^ k₂ + c₁ * (m + 1) ^ k₁

private theorem split2TargetLen_strictMono {c₂ c₁ : Nat} (hc₂ : 1 ≤ c₂) (k₂ k₁ : Nat)
    {m₁ m₂ : Nat} (hlt : m₁ < m₂) :
    split2TargetLen c₂ k₂ c₁ k₁ m₁ < split2TargetLen c₂ k₂ c₁ k₁ m₂ := by
  have hp2 := Nat.pow_le_pow_left (show m₁ + 1 ≤ m₂ + 1 by omega) k₂
  have hp1 := Nat.pow_le_pow_left (show m₁ + 1 ≤ m₂ + 1 by omega) k₁
  have hm2 := Nat.mul_le_mul_left c₂ hp2
  have hm1 := Nat.mul_le_mul_left c₁ hp1
  have h1 : 1 ≤ c₂ := hc₂
  dsimp only [split2TargetLen]; omega

private def findSplit2Step (c₂ k₂ c₁ k₁ : Nat) : Block 3 :=
  (pushPolyUnaryBlock c₂ k₂ 2 0).seq
    ((pushPolyUnaryBlock c₁ k₁ 2 1).seq
      ((mapScanIrred 2 1 (fun _ => [true])).seq
        ((mapScanIrred 3 0 (fun _ => [true])).seq
          ((pushFieldIrred 5).seq
            ((mapScanIrred 1 3 (fun _ => [true])).seq
              (seq3 (acrossFields3_irred 4 unaryCompareBlock)
                ((wipeFieldsIrred 3 3).seq ((appendConstIrred 2 [true]).seq (passJump 2)))
                ((wipeFieldsIrred 3 3).seq (passJump 1))
                ((wipeFieldsIrred 3 3).seq (passJump 0))))))))

private theorem findSplit2Step_len_pos (c₂ k₂ c₁ k₁ : Nat) : 0 < (findSplit2Step c₂ k₂ c₁ k₁).len :=
  Nat.add_pos_left (pushPolyUnaryBlock_len_pos c₂ k₂ 2 0) _

private def findSplit2StepCost (c₂ k₂ c₁ k₁ : Nat) : Nat :=
  (pushPolyUnaryCost c₂ k₂ + pushPolyUnaryCost c₁ k₁ + 500) * 10 ^ (2 * max k₂ k₁ + 4)

private theorem findSplit2Step_bound_aux (c₂ k₂ c₁ k₁ z_len m V U fm t1 t2 t3 t4 t5 t6 t7 tw : Nat)
    (hfm_eq : U + m + V = fm) (hfm_z : fm ≤ z_len)
    (ht1 : t1 ≤ pushPolyUnaryCost c₂ k₂ * (z_len + 2 + (z_len + 2 + (m + 2 + 0)) + (m + 1) + 10) ^ (2 * k₂ + 4))
    (ht2 : t2 ≤ pushPolyUnaryCost c₁ k₁ * (z_len + 2 + (z_len + 2 + (m + 2 + (V + 2 + 0))) + (m + 1) + 10) ^ (2 * k₁ + 4))
    (ht3 : t3 ≤ 2 * (z_len + 2 + (z_len + 2 + 0)) +
      (m + 1) * (2 * m + 2 * (V + 2 + 0) + 2 * (U + m * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht4 : t4 ≤ 2 * (z_len + 2 + (z_len + 2 + (m + 2 + 0))) +
      (V + 1) * (2 * V + 2 * 0 + 2 * (U + m + V * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht5 : t5 ≤ 2 * (z_len + 2 + (z_len + 2 + (m + 2 + (V + 2 + (fm + 2 + 0))))) + 2)
    (ht6 : t6 ≤ 2 * (z_len + 2 + 0) +
      (z_len + 1) * (2 * z_len + 2 * (m + 2 + (V + 2 + (fm + 2 + 0))) + 2 * (0 + z_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht7 : t7 ≤ 2 * (z_len + 2 + (z_len + 2 + (m + 2 + (V + 2 + 0)))) + (4 * (fm + z_len + 2) ^ 2 + 1) + 1)
    (htw : tw ≤ 30 * (z_len + 10) ^ 2) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) + tw ≤
      findSplit2StepCost c₂ k₂ c₁ k₁ * (z_len + 10) ^ (2 * max k₂ k₁ + 4) := by
  generalize hS_def : z_len + 10 = S
  generalize hKm_def : 2 * max k₂ k₁ + 4 = K_m
  have hS10 : 10 ≤ S := by clear * - hS_def; omega
  have hS1 : 1 ≤ S := Nat.le_trans (by decide) hS10
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have h10S_sq : 10 * S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right S hS10
  have hS_Km : S ^ 2 ≤ S ^ K_m := Nat.pow_le_pow_right hS1 (by clear * - hKm_def; omega)
  have hk2_Km : 2 * k₂ + 4 ≤ K_m := by clear * - hKm_def; omega
  have hk1_Km : 2 * k₁ + 4 ≤ K_m := by clear * - hKm_def; omega
  have hm_z : m ≤ z_len := by clear * - hfm_eq hfm_z; omega
  have hV_z : V ≤ z_len := by clear * - hfm_eq hfm_z; omega
  have hU_z : U ≤ z_len := by clear * - hfm_eq hfm_z; omega
  have ht1' : t1 ≤ pushPolyUnaryCost c₂ k₂ * (10 * S) ^ K_m := by
    have h1 : z_len + 2 + (z_len + 2 + (m + 2 + 0)) + (m + 1) + 10 ≤ 10 * S := by clear * - hm_z hS_def; omega
    have hp := Nat.le_trans (Nat.pow_le_pow_left h1 (2 * k₂ + 4))
      (Nat.pow_le_pow_right (Nat.mul_pos (by decide) hS1) hk2_Km)
    exact Nat.le_trans ht1 (Nat.mul_le_mul_left _ hp)
  clear ht1 hk2_Km
  have ht2' : t2 ≤ pushPolyUnaryCost c₁ k₁ * (10 * S) ^ K_m := by
    have h2 : z_len + 2 + (z_len + 2 + (m + 2 + (V + 2 + 0))) + (m + 1) + 10 ≤ 10 * S := by
      clear * - hm_z hV_z hS_def; omega
    have hp := Nat.le_trans (Nat.pow_le_pow_left h2 (2 * k₁ + 4))
      (Nat.pow_le_pow_right (Nat.mul_pos (by decide) hS1) hk1_Km)
    exact Nat.le_trans ht2 (Nat.mul_le_mul_left _ hp)
  clear ht2 hk1_Km
  have h10S : (10 * S) ^ K_m = 10 ^ K_m * S ^ K_m := Nat.mul_pow 10 S K_m
  rw [h10S, ← Nat.mul_assoc] at ht1' ht2'
  have ht3' : t3 ≤ 20 * S ^ 2 :=
    mul_sq_add_le 5 15 ht3 (by clear * - hS_def; omega) (by clear * - hm_z hS_def; omega)
      (by clear * - hm_z hV_z hU_z hS_def; omega) hS_sq (by decide)
  have ht4' : t4 ≤ 25 * S ^ 2 :=
    mul_sq_add_le 6 15 ht4 (by clear * - hm_z hS_def; omega) (by clear * - hV_z hS_def; omega)
      (by clear * - hm_z hV_z hU_z hS_def; omega) hS_sq (by decide)
  have ht6' : t6 ≤ 20 * S ^ 2 :=
    mul_sq_add_le 2 18 ht6 (by clear * - hS_def; omega) (by clear * - hS_def; omega)
      (by clear * - hm_z hV_z hfm_z hS_def; omega) hS_sq (by decide)
  have ht7' : t7 ≤ 25 * S ^ 2 := by
    have hp := Nat.pow_le_pow_left (show fm + z_len + 2 ≤ 2 * S by clear * - hfm_z hS_def; omega) 2
    rw [Nat.mul_pow] at hp
    have h1_sq : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1
    have hpre : 2 * (z_len + 2 + (z_len + 2 + (m + 2 + (V + 2 + 0)))) ≤ 8 * S := by
      clear * - hm_z hV_z hS_def; omega
    have hm16 : 4 * (fm + z_len + 2) ^ 2 ≤ 16 * S ^ 2 := by
      have := Nat.mul_le_mul_left 4 hp; rw [← Nat.mul_assoc] at this; exact this
    have ha8 : 2 * (z_len + 2 + (z_len + 2 + (m + 2 + (V + 2 + 0)))) ≤ 8 * S ^ 2 :=
      Nat.le_trans hpre (Nat.mul_le_mul_left 8 hS_sq)
    clear * - ht7 hm16 ha8 h1_sq; omega
  have ht5' : t5 ≤ 2 * S ^ 2 := by
    have h12 : 2 * (z_len + 2 + (z_len + 2 + (m + 2 + (V + 2 + (fm + 2 + 0))))) + 2 ≤ 2 * (10 * S) := by
      clear * - hm_z hV_z hfm_z hS_def; omega
    exact Nat.le_trans ht5 (Nat.le_trans h12 (Nat.mul_le_mul_left 2 h10S_sq))
  rw [hS_def] at htw
  have h1_10 : 1 ≤ 10 ^ K_m := Nat.one_le_pow K_m 10 (by decide)
  have hS2_10 : S ^ 2 ≤ 10 ^ K_m * S ^ K_m := by
    calc S ^ 2 ≤ 1 * S ^ K_m := by rw [Nat.one_mul]; exact hS_Km
      _ ≤ 10 ^ K_m * S ^ K_m := Nat.mul_le_mul_right _ h1_10
  have hsum_mid : t3 + t4 + t5 + t6 + t7 + tw ≤ 150 * S ^ 2 := by
    clear * - ht3' ht4' ht5' ht6' ht7' htw; omega
  have h150 : 150 * S ^ 2 ≤ 500 * (10 ^ K_m * S ^ K_m) := by
    calc 150 * S ^ 2 ≤ 150 * (10 ^ K_m * S ^ K_m) := Nat.mul_le_mul_left 150 hS2_10
      _ ≤ 500 * (10 ^ K_m * S ^ K_m) := Nat.mul_le_mul_right _ (by decide)
  have h_eq : findSplit2StepCost c₂ k₂ c₁ k₁ * S ^ K_m =
      pushPolyUnaryCost c₂ k₂ * 10 ^ K_m * S ^ K_m +
        pushPolyUnaryCost c₁ k₁ * 10 ^ K_m * S ^ K_m + 500 * (10 ^ K_m * S ^ K_m) := by
    dsimp only [findSplit2StepCost]
    rw [hKm_def]
    simp only [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm]
  have h_fin := Nat.add_le_add (Nat.add_le_add ht1' ht2') (Nat.le_trans hsum_mid h150)
  rw [← h_eq] at h_fin
  simpa only [Nat.add_assoc] using h_fin

private theorem findSplit2Step_exec {p : Program} (c₂ k₂ c₁ k₁ : Nat)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (findSplit2Step c₂ k₂ c₁ k₁) p base exits)
    (z : Word) (m : Nat) (hfm : split2TargetLen c₂ k₂ c₁ k₁ m ≤ z.length) (M : Nat) :
    let fm := split2TargetLen c₂ k₂ c₁ k₁ m
    let S := z.length + 10
    ∃ tf M', tf ≤ findSplit2StepCost c₂ k₂ c₁ k₁ * S ^ (2 * max k₂ k₁ + 4) ∧
      Executes (step p)
        (base, [], none, encodeFields [z, List.replicate z.length true, List.replicate m true] ++ blanks M)
        tf (exits (if fm < z.length then 2 else if fm = z.length then 1 else 0), [], none,
          encodeFields [z, List.replicate z.length true,
            List.replicate (if fm < z.length then m + 1 else m) true] ++ blanks M') := by
  dsimp only
  set S := z.length + 10
  set K_m := 2 * max k₂ k₁ + 4
  have hS10 : 10 ≤ S := by clear * -; dsimp only [S]; omega
  have hS1 : 1 ≤ S := Nat.le_trans (by decide) hS10
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  set V := c₂ * (m + 1) ^ k₂
  set U := c₁ * (m + 1) ^ k₁
  set fm := split2TargetLen c₂ k₂ c₁ k₁ m
  have hfm_eq : U + m + V = fm := by dsimp only [fm, split2TargetLen, U, V]; omega
  have hm_z : m ≤ z.length := by dsimp only [fm, split2TargetLen] at hfm; omega
  have hV_z : V ≤ z.length := by dsimp only [fm, split2TargetLen, V] at hfm; omega
  have hU_z : U ≤ z.length := by dsimp only [fm, split2TargetLen, U] at hfm; omega
  set u_z := List.replicate z.length true
  set u_m := List.replicate m true
  set u_V := List.replicate V true
  set u_U := List.replicate U true
  set u_Um := List.replicate (U + m) true
  set u_fm := List.replicate fm true
  unfold findSplit2Step at h
  have j1 := h.seq_left (Or.inl (by decide))
  have j2 := h.seq_right.seq_left (Or.inl (by decide))
  have j3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  obtain ⟨jCmp, jB0, jB1, jB2⟩ := seq3_parts h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
    (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨t1, M1, ht1, e1⟩ := pushPolyUnaryBlock_exec c₂ k₂ [z, u_z] [] u_m rfl rfl j1 M
  have hum : u_m.length = m := List.length_replicate
  rw [hum] at ht1 e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushPolyUnaryBlock_exec c₁ k₁ [z, u_z] [u_V] u_m rfl rfl j2 M1
  rw [hum] at ht2 e2
  obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec [z, u_z] [u_V] (fun _ => [true]) u_m u_U rfl rfl j3 [] M2
  have he3_eq : u_U ++ u_m.flatMap (fun _ => [true]) = u_Um := by
    simp only [u_U, u_m, u_Um, flatMap_const_true_local, List.length_replicate, List.replicate_append_replicate]
  rw [he3_eq] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec [z, u_z, u_m] [] (fun _ => [true]) u_V u_Um rfl rfl j4 [] M3
  have he4_eq : u_Um ++ u_V.flatMap (fun _ => [true]) = u_fm := by
    simp only [u_Um, u_V, u_fm, flatMap_const_true_local, List.length_replicate,
      List.replicate_append_replicate, hfm_eq]
  rw [he4_eq] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := pushFieldIrred_exec [z, u_z, u_m, u_V, u_fm] rfl j5 [] M4
  obtain ⟨t6, M6, ht6, e6⟩ := mapScanIrred_exec [z] [u_m, u_V, u_fm] (fun _ => [true]) u_z [] rfl rfl j6 [] M5
  have huz_len : u_z.length = z.length := List.length_replicate
  simp only [List.nil_append, flatMap_const_true_local, huz_len] at e6
  have hp_s3 : 0 < (seq3 (acrossFields3_irred 4 unaryCompareBlock)
      ((wipeFieldsIrred 3 3).seq ((appendConstIrred 2 [true]).seq (passJump (2 : Fin 3))))
      ((wipeFieldsIrred 3 3).seq (passJump (1 : Fin 3)))
      ((wipeFieldsIrred 3 3).seq (passJump (0 : Fin 3)))).len := by
    have := acrossFields3_irred_len_pos 4 unaryCompareBlock; simp only [seq3_len]; omega
  rw [exits1_app, entry_seq, entry_of_pos (pushPolyUnaryBlock_len_pos c₁ k₁ 2 1)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 2 1 _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 3 0 _)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 5)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 1 3 _)] at e5
  rw [exits1_app, entry_of_pos hp_s3] at e6
  simp only [List.cons_append, List.nil_append] at e1 e2 e3 e4 e5 e6
  obtain ⟨t7, ht7, e7⟩ := acrossFields3_irred_exec [z, u_z, u_m, u_V] jCmp
    (L := []) (R := encodeFields [u_fm, u_z] ++ blanks M6)
    (R' := encodeFields [u_fm, u_z] ++ blanks M6)
    (Bnd := 4 * (fm + z.length + 2) ^ 2 + 1)
    (ei := cmpExit fm z.length)
    (fun hiC => unaryCompareBlock_exec hiC fm z.length _ (blanks M6))
  rw [encodeFields_app_tail] at e7
  have he67 := execComp e6 e7
  have he57 := execComp e5 he67
  have he47 := execComp e4 he57
  have he37 := execComp e3 he47
  have he27 := execComp e2 he37
  have he17 := execComp e1 he27
  simp only [fieldsCost, u_z, u_m, u_V, u_U, u_Um, u_fm, List.length_replicate,
    List.length_nil, List.length_singleton, List.cons_append, List.nil_append,
    max_self] at ht1 ht2 ht3 ht4 ht5 ht6 ht7
  have hcost_fin : ∀ tw : Nat, tw ≤ 30 * S ^ 2 →
      t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) + tw ≤ findSplit2StepCost c₂ k₂ c₁ k₁ * S ^ K_m :=
    fun tw htw => findSplit2Step_bound_aux c₂ k₂ c₁ k₁ z.length m V U fm t1 t2 t3 t4 t5 t6 t7 tw
      hfm_eq hfm ht1 ht2 ht3 ht4 ht5 ht6 ht7 htw
  have hS_eq : S = z.length + 10 := rfl
  have hKm_eq : K_m = 2 * max k₂ k₁ + 4 := rfl
  have hu_z_eq : u_z = List.replicate z.length true := rfl
  have hu_m_eq : u_m = List.replicate m true := rfl
  unfold cmpExit at he17
  by_cases hlt : fm < z.length
  · simp only [hlt, ↓reduceIte, exits3_zero] at he17 ⊢
    rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 3 3) _)] at he17
    have jW := jB0.seq_left (Or.inl (by decide))
    have jA := jB0.seq_right.seq_left (Or.inl (by decide))
    have jP := jB0.seq_right.seq_right
    obtain ⟨tw1, Mw1, htw1, ew1⟩ := wipeFieldsIrred_exec [z, u_z, u_m] [u_V, u_fm, u_z] rfl rfl jW [] M6
    rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 2 [true])] at ew1
    simp only [List.cons_append, List.nil_append] at ew1
    obtain ⟨tw2, Mw2, htw2, ew2⟩ := appendConstIrred_exec [z, u_z] u_m [true] rfl jA [] Mw1
    have hum_succ : u_m ++ [true] = List.replicate (m + 1) true := by
      dsimp only [u_m]; clear * -; induction m with
      | zero => rfl
      | succ k ih => exact congrArg (true :: ·) ih
    rw [hum_succ, exits1_app, entry_of_pos (passJump_len_pos (2 : Fin 3))] at ew2
    simp only [List.cons_append, List.nil_append] at ew2
    have ew3 := passJump_exec jP ([], none, encodeFields [z, u_z, List.replicate (m + 1) true] ++ blanks Mw2)
    simp only [fieldsCost, u_z, u_m, u_V, u_fm, List.length_replicate, List.length_singleton] at htw1 htw2
    have hw23 := execComp ew2 ew3
    have hw13 := execComp ew1 hw23
    have hfin := execComp he17 hw13
    have hbd := hcost_fin (tw1 + (tw2 + 1)) (Nat.le_trans
      (by clear * - htw1 htw2 hfm hm_z hV_z; dsimp only [S, fm]; omega) (Nat.mul_le_mul_left 30 hS_sq))
    exact ⟨_, Mw2, hbd, hfin⟩
  · have keep_run : ∀ {o : Fin 3} {b : Nat} {exK : Fin 3 → Nat},
        exK o = exits o →
        Installed ((wipeFieldsIrred 3 3).seq (passJump o)) p b exK →
        ∃ tw M', tw ≤ 30 * S ^ 2 ∧
          Executes (step p) (b, [], none, encodeFields [z, u_z, u_m, u_V, u_fm, u_z] ++ blanks M6) tw
            (exits o, [], none, encodeFields [z, u_z, u_m] ++ blanks M') := by
      intro o b exK hexK jB
      obtain ⟨tw1, Mw1, htw1, ew1⟩ :=
        wipeFieldsIrred_exec [z, u_z, u_m] [u_V, u_fm, u_z] rfl rfl (jB.seq_left (Or.inl (by decide))) [] M6
      rw [exits1_app, entry_of_pos (passJump_len_pos o)] at ew1
      simp only [List.cons_append, List.nil_append] at ew1
      have ew2 := passJump_exec jB.seq_right ([], none, encodeFields [z, u_z, u_m] ++ blanks Mw1)
      rw [hexK] at ew2
      simp only [fieldsCost, u_z, u_m, u_V, u_fm, List.length_replicate] at htw1
      exact ⟨tw1 + 1, Mw1,
        Nat.le_trans (by clear * - htw1 hfm hm_z hV_z; dsimp only [S, fm]; omega) (Nat.mul_le_mul_left 30 hS_sq),
        execComp ew1 ew2⟩
    by_cases heq : fm = z.length
    · simp only [heq, Nat.lt_irrefl, ↓reduceIte, exits3_one] at he17 ⊢
      rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 3 3) _)] at he17
      obtain ⟨tw, Mw, htw, hw⟩ := keep_run rfl jB1
      exact ⟨_, Mw, hcost_fin tw htw, execComp he17 hw⟩
    · simp only [hlt, heq, ↓reduceIte, exits3_two] at he17 ⊢
      rw [entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 3 3) _)] at he17
      obtain ⟨tw, Mw, htw, hw⟩ := keep_run rfl jB2
      exact ⟨_, Mw, hcost_fin tw htw, execComp he17 hw⟩

attribute [irreducible] findSplit2Step

private def findSplit2Loop (c₂ k₂ c₁ k₁ : Nat) : Block 2 :=
  loop2 (findSplit2Step c₂ k₂ c₁ k₁)

private theorem findSplit2Loop_len_pos (c₂ k₂ c₁ k₁ : Nat) :
    0 < (findSplit2Loop c₂ k₂ c₁ k₁).len :=
  findSplit2Step_len_pos c₂ k₂ c₁ k₁

private theorem findSplit2Loop_from {p : Program} {c₂ : Nat} (hc₂ : 1 ≤ c₂) (k₂ c₁ k₁ : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (findSplit2Loop c₂ k₂ c₁ k₁) p base exits)
    (z : Word) (m_star : Nat) (hstar : split2TargetLen c₂ k₂ c₁ k₁ m_star = z.length) :
    ∀ (rem m : Nat), m + rem = m_star → ∀ M : Nat,
      ∃ tf M', tf ≤ (rem + 1) * (findSplit2StepCost c₂ k₂ c₁ k₁ * (z.length + 10) ^ (2 * max k₂ k₁ + 4)) ∧
        Executes (step p)
          (base, [], none, encodeFields [z, List.replicate z.length true, List.replicate m true] ++ blanks M)
          tf (exits 1, [], none,
            encodeFields [z, List.replicate z.length true, List.replicate m_star true] ++ blanks M')
  | 0, m, hm, M => by
      have hmeq : m = m_star := by omega
      subst hmeq
      have ib := loop2_body (findSplit2Step_len_pos c₂ k₂ c₁ k₁) h
      obtain ⟨tf, M', htf, hexf⟩ := findSplit2Step_exec c₂ k₂ c₁ k₁ ib z m (le_of_eq hstar) M
      simp only [hstar, Nat.lt_irrefl, ↓reduceIte, exits3_one] at hexf
      simpa only [Nat.zero_add, Nat.one_mul] using ⟨tf, M', htf, hexf⟩
  | rem + 1, m, hm, M => by
      have hlt_m : m < m_star := by omega
      have hlt_f : split2TargetLen c₂ k₂ c₁ k₁ m < z.length :=
        hstar ▸ split2TargetLen_strictMono hc₂ k₂ k₁ hlt_m
      have ib := loop2_body (findSplit2Step_len_pos c₂ k₂ c₁ k₁) h
      obtain ⟨t1, M1, ht1, hex1⟩ := findSplit2Step_exec c₂ k₂ c₁ k₁ ib z m (le_of_lt hlt_f) M
      simp only [hlt_f, ↓reduceIte, exits3_two] at hex1
      obtain ⟨t2, M2, ht2, hex2⟩ :=
        findSplit2Loop_from hc₂ k₂ c₁ k₁ h z m_star hstar rem (m + 1) (by omega) M1
      refine ⟨t1 + t2, M2, ?_, execComp hex1 hex2⟩
      rw [show rem + 1 + 1 = 1 + (rem + 1) by omega, Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add ht1 ht2

attribute [irreducible] findSplit2Loop

private def swapExtractBlock (c₂ k₂ c₁ k₁ : Nat) : Block 2 :=
  ((pushFieldIrred 1).seq
      ((mapScanIrred 0 0 (fun _ => [true])).seq
        ((pushFieldIrred 2).seq (findSplit2Loop c₂ k₂ c₁ k₁)))).seq2
    (passJump 0)
    ((pushFieldIrred 3).seq
      ((mapScanIrred 0 2 (fun b => [b])).seq
        ((pushFieldIrred 4).seq
          ((acrossFields1_irred 2 takeFromAtUnary).seq
            ((pushFieldIrred 5).seq
              ((mapScanIrred 2 2 (fun _ => [true])).seq
                ((pushFieldIrred 6).seq
                  ((mapScanIrred 0 5 (fun b => [b])).seq
                    ((acrossFields1_irred 5 dropSelfAtUnary).seq (passJump 1))))))))))

private theorem swapExtractBlock_len_pos (c₂ k₂ c₁ k₁ : Nat) : 0 < (swapExtractBlock c₂ k₂ c₁ k₁).len := by
  dsimp only [swapExtractBlock, Block.seq2, Block.seq]
  exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (pushFieldIrred_len_pos 1) _) _) _

private theorem swapExtractBlock_exec {p : Program} {c₂ : Nat} (hc₂ : 1 ≤ c₂) (k₂ c₁ k₁ : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (swapExtractBlock c₂ k₂ c₁ k₁) p base exits)
    (x v u : Word) (hv : v.length = c₂ * (x.length + 1) ^ k₂) (hu : u.length = c₁ * (x.length + 1) ^ k₁) :
    let z := x ++ v ++ u
    let S := z.length + 10
    ∃ tf M', tf ≤ (findSplit2StepCost c₂ k₂ c₁ k₁ + 2000) * S ^ (2 * max k₂ k₁ + 5) ∧
      Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf
        (exits 1, [], none,
          encodeFields [z, List.replicate z.length true, List.replicate x.length true,
            z, x, List.replicate x.length true, v ++ u] ++ blanks M') := by
  dsimp only
  set z := x ++ v ++ u
  set S := z.length + 10
  set K_m := 2 * max k₂ k₁ + 4
  have hS10 : 10 ≤ S := by clear * -; dsimp only [S]; omega
  have hS1 : 1 ≤ S := Nat.le_trans (by decide) hS10
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS_cu : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have h3_Kp : S ^ 3 ≤ S ^ (K_m + 1) := Nat.pow_le_pow_right hS1 (by clear * -; dsimp only [K_m]; omega)
  have hx_z : x.length ≤ z.length := by simp only [z, List.length_append]; omega
  have hstar : split2TargetLen c₂ k₂ c₁ k₁ x.length = z.length := by
    dsimp only [split2TargetLen, z]; simp only [List.length_append, hv, hu]
  unfold swapExtractBlock at h
  obtain ⟨iInit, _, iBody⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have i1 := iInit.seq_left (Or.inl (by decide))
  have i2 := iInit.seq_right.seq_left (Or.inl (by decide))
  have i3 := iInit.seq_right.seq_right.seq_left (Or.inl (by decide))
  have i4 := iInit.seq_right.seq_right.seq_right
  set u_z := List.replicate z.length true
  set u_x := List.replicate x.length true
  obtain ⟨ta, Ma, hta, ea⟩ := pushFieldIrred_exec [z] rfl i1 [] 0
  obtain ⟨tb, Mb, htb, eb⟩ := mapScanIrred_exec [] [] (fun _ => [true]) z [] rfl rfl i2 [] Ma
  simp only [List.nil_append, flatMap_const_true_local] at eb
  obtain ⟨tc, Mc, htc, ec⟩ := pushFieldIrred_exec [z, u_z] rfl i3 [] Mb
  obtain ⟨td, Md, htd, ed⟩ := findSplit2Loop_from hc₂ k₂ c₁ k₁ i4 z x.length hstar x.length 0
    (Nat.zero_add _) Mc
  simp only [List.replicate_zero] at ed
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 0 _)] at ea
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 2)] at eb
  rw [exits1_app, entry_of_pos (findSplit2Loop_len_pos c₂ k₂ c₁ k₁)] at ec
  rw [exits2_one, entry_of_pos (Nat.add_pos_left (pushFieldIrred_len_pos 3) _)] at ed
  simp only [List.cons_append, List.nil_append] at ea eb ec
  have j1 := iBody.seq_left (Or.inl (by decide))
  have j2 := iBody.seq_right.seq_left (Or.inl (by decide))
  have j3 := iBody.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j4 := iBody.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j5 := iBody.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j6 := iBody.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j7 := iBody.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j8 := iBody.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j9 := iBody.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j10 := iBody.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [z, u_z, u_x] rfl j1 [] Md
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [] [u_z, u_x] (fun b => [b]) z [] rfl rfl j2 [] M1
  simp only [List.nil_append, flatMap_singleton_id] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushFieldIrred_exec [z, u_z, u_x, z] rfl j3 [] M2
  obtain ⟨t4, R4, ht4, ⟨M4, rfl⟩, e4⟩ := acrossFields1_irred_exec [z, u_z] j4
    (L := []) (R := encodeFields [u_x, z, []] ++ blanks M3)
    (P := fun R4 => ∃ M4, R4 = encodeFields [u_x, z, x] ++ blanks M4)
    (Bnd := 80 * (x.length + z.length + 10) ^ 3)
    (fun hiT => by
      rw [entry_of_pos takeFromAtUnary_len_pos]
      obtain ⟨tt, Mt, htt, hext⟩ := takeFromAtUnary_exec hiT x.length z _ M3
      have htk : z.take x.length = x := by
        dsimp only [z]; rw [List.append_assoc, List.take_left]
      rw [htk] at hext
      exact ⟨tt, _, htt, ⟨Mt, rfl⟩, hext⟩)
  rw [encodeFields_app_tail, encodeFields_app_tail] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := pushFieldIrred_exec [z, u_z, u_x, z, x] rfl j5 [] M4
  obtain ⟨t6, M6, ht6, e6⟩ := mapScanIrred_exec [z, u_z] [z, x] (fun _ => [true]) u_x [] rfl rfl j6 [] M5
  have hux_len : u_x.length = x.length := List.length_replicate
  simp only [List.nil_append, flatMap_const_true_local, hux_len] at e6
  obtain ⟨t7, M7, ht7, e7⟩ := pushFieldIrred_exec [z, u_z, u_x, z, x, u_x] rfl j7 [] M6
  obtain ⟨t8, M8, ht8, e8⟩ := mapScanIrred_exec [] [u_z, u_x, z, x, u_x] (fun b => [b]) z [] rfl rfl j8 [] M7
  simp only [List.nil_append, flatMap_singleton_id] at e8
  obtain ⟨t9, R9, ht9, ⟨M9, rfl⟩, e9⟩ := acrossFields1_irred_exec [z, u_z, u_x, z, x] j9
    (L := []) (R := encodeFields [u_x, z] ++ blanks M8)
    (P := fun R9 => ∃ M9, R9 = encodeFields [u_x, v ++ u] ++ blanks M9)
    (Bnd := 60 * (x.length + z.length + 10) ^ 3)
    (fun hiD => by
      rw [entry_of_pos dropSelfAtUnary_len_pos]
      obtain ⟨tdr, Mdr, htdr, hexdr⟩ := dropSelfAtUnary_exec hiD x.length z _ M8
      have hdr : z.drop x.length = v ++ u := by
        dsimp only [z]; rw [List.append_assoc, List.drop_left]
      rw [hdr] at hexdr
      exact ⟨tdr, _, htdr, ⟨Mdr, rfl⟩, hexdr⟩)
  rw [encodeFields_app_tail, encodeFields_app_tail] at e9
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 2 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 4)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 2 takeFromAtUnary)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 5)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 2 2 _)] at e5
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 6)] at e6
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 5 _)] at e7
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 5 dropSelfAtUnary)] at e8
  rw [exits1_app, entry_of_pos (passJump_len_pos (1 : Fin 2))] at e9
  have e10 := passJump_exec j10 ([], none, encodeFields [z, u_z, u_x, z, x, u_x, v ++ u] ++ blanks M9)
  simp only [fieldsCost, u_z, u_x, List.length_replicate, List.length_nil,
    List.length_singleton, max_self] at hta htb htc ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9
  have htd' : td ≤ findSplit2StepCost c₂ k₂ c₁ k₁ * S ^ (K_m + 1) := by
    have hm := Nat.le_trans htd (Nat.mul_le_mul_right _ (show x.length + 1 ≤ S by dsimp only [S]; omega))
    have hr : S * (findSplit2StepCost c₂ k₂ c₁ k₁ * S ^ K_m) = findSplit2StepCost c₂ k₂ c₁ k₁ * S ^ (K_m + 1) := by
      rw [Nat.mul_left_comm, Nat.mul_comm S (S ^ K_m), ← Nat.pow_succ]
    rwa [hr] at hm
  have htb' : tb ≤ 15 * S ^ 2 :=
    mul_sq_add_le 2 10 htb (by clear * -; dsimp only [S]; omega)
      (by clear * -; dsimp only [S]; omega) (by clear * -; dsimp only [S]; omega) hS_sq (by decide)
  have ht2' : t2 ≤ 20 * S ^ 2 :=
    mul_sq_add_le 4 15 ht2 (by clear * -; dsimp only [S]; omega)
      (by clear * -; dsimp only [S]; omega) (by clear * - hx_z; dsimp only [S]; omega) hS_sq (by decide)
  have hpre : 2 * (z.length + 2 + (z.length + 2 + (x.length + 2 + (z.length + 2 + (x.length + 2 + 0))))) ≤ 10 * S := by
    clear * - hx_z S; dsimp only [S]; omega
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have ht4' : t4 ≤ 655 * S ^ 3 :=
    cube_add_le 6 2 640 ht4 (by clear * - hpre hx_z; dsimp only [S]; omega)
      (by clear * - hx_z; dsimp only [S]; omega) (by decide) hS_sq hS_cu h1_3 (by decide)
  have ht6' : t6 ≤ 20 * S ^ 2 :=
    mul_sq_add_le 10 10 ht6 (by clear * -; dsimp only [S]; omega)
      (by clear * - hx_z; dsimp only [S]; omega) (by clear * - hx_z; dsimp only [S]; omega) hS_sq (by decide)
  have ht8' : t8 ≤ 30 * S ^ 2 :=
    mul_sq_add_le 4 20 ht8 (by clear * - hx_z; dsimp only [S]; omega)
      (by clear * -; dsimp only [S]; omega) (by clear * - hx_z; dsimp only [S]; omega) hS_sq (by decide)
  have ht9' : t9 ≤ 500 * S ^ 3 :=
    cube_add_le 14 2 480 ht9 (by clear * - hx_z; dsimp only [S]; omega)
      (by clear * - hx_z; dsimp only [S]; omega) (by decide) hS_sq hS_cu h1_3 (by decide)
  have hlin : ta + tc + t1 + t3 + t5 + t7 ≤ 80 * S := by
    clear * - hta htc ht1 ht3 ht5 ht7 hx_z; dsimp only [S]; omega
  have h100 : 80 * S ≤ 100 * S ^ 3 :=
    Nat.le_trans (Nat.mul_le_mul_left 80 (Nat.le_trans hS_sq hS_cu)) (Nat.mul_le_mul_right _ (by decide))
  have hs3 : (ta + tb + tc) + (t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + 1) ≤ 1500 * S ^ 3 := by
    clear * - hlin h100 htb' ht2' ht6' ht8' ht4' ht9' hS_cu h1_3; omega
  have hrest : (ta + tb + tc) + (t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + 1) ≤ 2000 * S ^ (K_m + 1) :=
    Nat.le_trans hs3 (Nat.le_trans (Nat.mul_le_mul_left 1500 h3_Kp) (Nat.mul_le_mul_right _ (by decide)))
  have hsum_all := Nat.add_le_add htd' hrest
  rw [← Nat.add_mul] at hsum_all
  have hsum_fin : (ta + (tb + (tc + td))) + (t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + 1))))))))) ≤
      (findSplit2StepCost c₂ k₂ c₁ k₁ + 2000) * S ^ (K_m + 1) := by
    clear * - hsum_all; omega
  exact ⟨_, M9, hsum_fin, execComp (execComp ea (execComp eb (execComp ec ed)))
    (execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5
      (execComp e6 (execComp e7 (execComp e8 (execComp e9 e10)))))))))⟩

attribute [irreducible] swapExtractBlock

private def swapSplitUBlock (c₂ k₂ : Nat) : Block 1 :=
  (pushPolyUnaryBlock c₂ k₂ 4 2).seq
    ((pushFieldIrred 8).seq
      ((mapScanIrred 6 1 (fun b => [b])).seq
        ((pushFieldIrred 9).seq
          ((acrossFields1_irred 7 takeFromAtUnary).seq
            ((pushFieldIrred 10).seq
              ((mapScanIrred 7 2 (fun _ => [true])).seq
                ((pushFieldIrred 11).seq
                  ((mapScanIrred 6 4 (fun b => [b])).seq
                    (acrossFields1_irred 10 dropSelfAtUnary)))))))))

private theorem swapSplitUBlock_len_pos (c₂ k₂ : Nat) : 0 < (swapSplitUBlock c₂ k₂).len := by
  dsimp only [swapSplitUBlock, Block.seq]
  exact Nat.add_pos_left (pushPolyUnaryBlock_len_pos c₂ k₂ 4 2) _

private theorem swapSplitUBlock_bound_aux (c₂ k₂ z_len x_len v_len vu_len t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 : Nat)
    (hx_z : x_len ≤ z_len) (hv_z : v_len ≤ z_len) (hvu_z : vu_len ≤ z_len)
    (ht1 : t1 ≤ pushPolyUnaryCost c₂ k₂ *
      (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 + (vu_len + 2 + 0)))))) +
        (x_len + 1) + 10) ^ (2 * k₂ + 4))
    (ht2 : t2 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 +
      (x_len + 2 + (vu_len + 2 + (v_len + 2 + 0)))))))) + 2)
    (ht3 : t3 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 + 0)))))) +
      (vu_len + 1) * (2 * vu_len + 2 * (v_len + 2 + 0) + 2 * (0 + vu_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht4 : t4 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 +
      (x_len + 2 + (vu_len + 2 + (v_len + 2 + (vu_len + 2 + 0))))))))) + 2)
    (ht5 : t5 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 + (vu_len + 2 + 0))))))) +
      (80 * (v_len + vu_len + 10) ^ 3) + 1)
    (ht6 : t6 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 +
      (x_len + 2 + (vu_len + 2 + (v_len + 2 + (vu_len + 2 + (v_len + 2 + 0)))))))))) + 2)
    (ht7 : t7 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 +
      (x_len + 2 + (vu_len + 2 + 0))))))) +
      (v_len + 1) * (2 * v_len + 2 * (vu_len + 2 + (v_len + 2 + 0)) + 2 * (0 + v_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht8 : t8 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 +
      (x_len + 2 + (vu_len + 2 + (v_len + 2 + (vu_len + 2 + (v_len + 2 + (v_len + 2 + 0))))))))))) + 2)
    (ht9 : t9 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 + 0)))))) +
      (vu_len + 1) * (2 * vu_len + 2 * (v_len + 2 + (vu_len + 2 + (v_len + 2 + (v_len + 2 + 0)))) +
        2 * (0 + vu_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht10 : t10 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 +
      (x_len + 2 + (vu_len + 2 + (v_len + 2 + (vu_len + 2 + (v_len + 2 + 0)))))))))) +
      (60 * (v_len + vu_len + 10) ^ 3) + 1) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + (t7 + (t8 + (t9 + t10)))))))) ≤
      (pushPolyUnaryCost c₂ k₂ * 12 ^ (2 * k₂ + 4) + 2000) * (z_len + 10) ^ max 3 (2 * k₂ + 4) := by
  generalize hS_def : z_len + 10 = S
  generalize hK2_def : max 3 (2 * k₂ + 4) = K_2
  have hS10 : 10 ≤ S := by clear * - hS_def; omega
  have hS1 : 1 ≤ S := Nat.le_trans (by decide) hS10
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS_cu : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have h1_3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S hS1
  have h3_K2 : S ^ 3 ≤ S ^ K_2 := Nat.pow_le_pow_right hS1 (by clear * - hK2_def; omega)
  have hpre12 : 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 + 0)))))) ≤ 12 * S := by
    clear * - hx_z hS_def; omega
  have hpre14 : 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 + (vu_len + 2 + 0))))))) ≤ 14 * S := by
    clear * - hx_z hvu_z hS_def; omega
  have ht1' : t1 ≤ pushPolyUnaryCost c₂ k₂ * 12 ^ (2 * k₂ + 4) * S ^ K_2 := by
    have h12 : (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 + (vu_len + 2 + 0))))))) +
        (x_len + 1) + 10 ≤ 12 * S := by clear * - hx_z hvu_z hS_def; omega
    have hp1 := Nat.pow_le_pow_left h12 (2 * k₂ + 4)
    rw [Nat.mul_pow] at hp1
    have hp2 := Nat.le_trans hp1
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (by clear * - hK2_def; omega : 2 * k₂ + 4 ≤ K_2)))
    have hm := Nat.le_trans ht1 (Nat.mul_le_mul_left _ hp2)
    rwa [← Nat.mul_assoc] at hm
  have ht3' : t3 ≤ 35 * S ^ 2 :=
    mul_sq_add_le 12 15 ht3 hpre12 (by clear * - hvu_z hS_def; omega)
      (by clear * - hv_z hvu_z hS_def; omega) hS_sq (by decide)
  have ht5' : t5 ≤ 660 * S ^ 3 :=
    cube_add_le 14 2 640 ht5 hpre14 (by clear * - hv_z hvu_z hS_def; omega) (by decide) hS_sq hS_cu h1_3 (by decide)
  have ht7' : t7 ≤ 35 * S ^ 2 :=
    mul_sq_add_le 14 15 ht7 hpre14 (by clear * - hv_z hS_def; omega)
      (by clear * - hv_z hvu_z hS_def; omega) hS_sq (by decide)
  have ht9' : t9 ≤ 40 * S ^ 2 :=
    mul_sq_add_le 12 20 ht9 hpre12 (by clear * - hvu_z hS_def; omega)
      (by clear * - hv_z hvu_z hS_def; omega) hS_sq (by decide)
  have ht10' : t10 ≤ 510 * S ^ 3 :=
    cube_add_le 20 2 480 ht10
      (by clear * - hx_z hv_z hvu_z hS_def; omega :
        2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 +
          (x_len + 2 + (vu_len + 2 + (v_len + 2 + (vu_len + 2 + (v_len + 2 + 0)))))))))) ≤ 20 * S)
      (by clear * - hv_z hvu_z hS_def; omega) (by decide) hS_sq hS_cu h1_3 (by decide)
  have hlin : t2 + t4 + t6 + t8 ≤ 120 * S := by
    clear * - ht2 ht4 ht6 ht8 hx_z hv_z hvu_z hS_def; omega
  have h120 : 120 * S ≤ 120 * S ^ 3 := Nat.mul_le_mul_left 120 (Nat.le_trans hS_sq hS_cu)
  have hrest : t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 ≤ 2000 * S ^ K_2 := by
    have h3 : t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10 ≤ 2000 * S ^ 3 := by
      clear * - hlin h120 ht3' ht5' ht7' ht9' ht10' hS_cu; omega
    exact Nat.le_trans h3 (Nat.mul_le_mul_left 2000 h3_K2)
  have hfin := Nat.add_le_add ht1' hrest
  rw [← Nat.add_mul] at hfin
  clear * - hfin hS_def hK2_def; omega

private theorem swapSplitUBlock_exec {p : Program} (c₂ k₂ : Nat)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (swapSplitUBlock c₂ k₂) p base exits)
    (x v u : Word) (hv : v.length = c₂ * (x.length + 1) ^ k₂) (M : Nat) :
    let z := x ++ v ++ u
    let S := z.length + 10
    let u_z := List.replicate z.length true
    let u_x := List.replicate x.length true
    let u_V := List.replicate v.length true
    let vu := v ++ u
    ∃ tf M', tf ≤ (pushPolyUnaryCost c₂ k₂ * 12 ^ (2 * k₂ + 4) + 2000) * S ^ max 3 (2 * k₂ + 4) ∧
      Executes (step p) (base, [], none, encodeFields [z, u_z, u_x, z, x, u_x, vu] ++ blanks M) tf
        (exits 0, [], none, encodeFields [z, u_z, u_x, z, x, u_x, vu, u_V, vu, v, u_V, u] ++ blanks M') := by
  dsimp only
  set z := x ++ v ++ u
  have hx_z : x.length ≤ z.length := by dsimp only [z]; simp only [List.length_append]; omega
  have hv_z : v.length ≤ z.length := by dsimp only [z]; simp only [List.length_append]; omega
  set u_z := List.replicate z.length true
  set u_x := List.replicate x.length true
  set u_V := List.replicate v.length true
  set vu := v ++ u
  have hvu_z : vu.length ≤ z.length := by dsimp only [vu, z]; simp only [List.length_append]; omega
  unfold swapSplitUBlock at h
  have j1 := h.seq_left (Or.inl (by decide))
  have j2 := h.seq_right.seq_left (Or.inl (by decide))
  have j3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j8 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j9 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j10 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushPolyUnaryBlock_exec c₂ k₂ [z, u_z, u_x, z] [u_x, vu] x rfl rfl j1 M
  rw [← hv] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [z, u_z, u_x, z, x, u_x, vu, u_V] rfl j2 [] M1
  obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec [z, u_z, u_x, z, x, u_x] [u_V] (fun b => [b]) vu [] rfl rfl j3 [] M2
  simp only [List.nil_append, flatMap_singleton_id] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := pushFieldIrred_exec [z, u_z, u_x, z, x, u_x, vu, u_V, vu] rfl j4 [] M3
  obtain ⟨t5, R5, ht5, ⟨M5, rfl⟩, e5⟩ := acrossFields1_irred_exec [z, u_z, u_x, z, x, u_x, vu] j5
    (L := []) (R := encodeFields [u_V, vu, []] ++ blanks M4)
    (P := fun R5 => ∃ M5, R5 = encodeFields [u_V, vu, v] ++ blanks M5)
    (Bnd := 80 * (v.length + vu.length + 10) ^ 3)
    (fun hiT => by
      rw [entry_of_pos takeFromAtUnary_len_pos]
      obtain ⟨tt, Mt, htt, hext⟩ := takeFromAtUnary_exec hiT v.length vu _ M4
      have htk : vu.take v.length = v := List.take_left
      rw [htk] at hext
      exact ⟨tt, _, htt, ⟨Mt, rfl⟩, hext⟩)
  rw [encodeFields_app_tail, encodeFields_app_tail] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := pushFieldIrred_exec [z, u_z, u_x, z, x, u_x, vu, u_V, vu, v] rfl j6 [] M5
  obtain ⟨t7, M7, ht7, e7⟩ := mapScanIrred_exec [z, u_z, u_x, z, x, u_x, vu] [vu, v] (fun _ => [true]) u_V [] rfl rfl j7 [] M6
  have huv_len : u_V.length = v.length := List.length_replicate
  simp only [List.nil_append, flatMap_const_true_local, huv_len] at e7
  obtain ⟨t8, M8, ht8, e8⟩ := pushFieldIrred_exec [z, u_z, u_x, z, x, u_x, vu, u_V, vu, v, u_V] rfl j8 [] M7
  obtain ⟨t9, M9, ht9, e9⟩ := mapScanIrred_exec [z, u_z, u_x, z, x, u_x] [u_V, vu, v, u_V] (fun b => [b]) vu [] rfl rfl j9 [] M8
  simp only [List.nil_append, flatMap_singleton_id] at e9
  obtain ⟨t10, R10, ht10, ⟨M10, rfl⟩, e10⟩ := acrossFields1_irred_exec [z, u_z, u_x, z, x, u_x, vu, u_V, vu, v] j10
    (L := []) (R := encodeFields [u_V, vu] ++ blanks M9)
    (P := fun R10 => ∃ M10, R10 = encodeFields [u_V, u] ++ blanks M10)
    (Bnd := 60 * (v.length + vu.length + 10) ^ 3)
    (fun hiD => by
      rw [entry_of_pos dropSelfAtUnary_len_pos]
      obtain ⟨tdr, Mdr, htdr, hexdr⟩ := dropSelfAtUnary_exec hiD v.length vu _ M9
      have hdr : vu.drop v.length = u := List.drop_left
      rw [hdr] at hexdr
      exact ⟨tdr, _, htdr, ⟨Mdr, rfl⟩, hexdr⟩)
  rw [encodeFields_app_tail, encodeFields_app_tail] at e10
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 8)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 6 1 _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 9)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (acrossFields1_irred_len_pos 7 takeFromAtUnary)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 10)] at e5
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 7 2 _)] at e6
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 11)] at e7
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 6 4 _)] at e8
  rw [exits1_app, entry_of_pos (acrossFields1_irred_len_pos 10 dropSelfAtUnary)] at e9
  simp only [List.cons_append, List.nil_append] at e1 e3 e7 e9
  simp only [fieldsCost, u_z, u_x, u_V, List.length_replicate, List.length_nil,
    List.length_singleton, List.cons_append, List.nil_append,
    max_self] at ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10
  have he910 := execComp e9 e10
  have he810 := execComp e8 he910
  have he710 := execComp e7 he810
  have he610 := execComp e6 he710
  have he510 := execComp e5 he610
  have he410 := execComp e4 he510
  have he310 := execComp e3 he410
  have he210 := execComp e2 he310
  have he110 := execComp e1 he210
  have hbd := swapSplitUBlock_bound_aux c₂ k₂ z.length x.length v.length vu.length
    t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 hx_z hv_z hvu_z ht1 ht2 ht3 ht4 ht5 ht6 ht7 ht8 ht9 ht10
  exact ⟨_, M10, hbd, he110⟩

attribute [irreducible] swapSplitUBlock

private def swapBuildPairBlock : Block 1 :=
  (pushFieldIrred 12).seq
    ((mapScanIrred 2 9 (fun _ => [true])).seq
      ((appendConstIrred 12 [false]).seq
        ((mapScanIrred 4 7 (fun b => [b])).seq
          ((mapScanIrred 11 0 (fun b => [b])).seq
            ((mapScanIrred 9 2 (fun b => [b])).seq
              (dropPrefixFields 12))))))

private theorem swapBuildPairBlock_len_pos : 0 < swapBuildPairBlock.len := by
  dsimp only [swapBuildPairBlock, Block.seq]
  exact Nat.add_pos_left (pushFieldIrred_len_pos 12) _

private theorem swapBuildPairBlock_bound_aux (z_len x_len v_len u_len vu_len t1 t2 t3 t4 t5 t6 t7 : Nat)
    (hx_z : x_len ≤ z_len) (hv_z : v_len ≤ z_len) (hu_z : u_len ≤ z_len) (hvu_z : vu_len ≤ z_len)
    (ht1 : t1 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 +
      (vu_len + 2 + (v_len + 2 + (vu_len + 2 + (v_len + 2 + (v_len + 2 + (u_len + 2 + 0)))))))))))) + 2)
    (ht2 : t2 ≤ 2 * (z_len + 2 + (z_len + 2 + 0)) + (x_len + 1) * (2 * x_len + 2 * (z_len + 2 + (x_len + 2 +
      (x_len + 2 + (vu_len + 2 + (v_len + 2 + (vu_len + 2 + (v_len + 2 + (v_len + 2 + (u_len + 2 + 0))))))))) +
      2 * (0 + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht3 : t3 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 +
      (vu_len + 2 + (v_len + 2 + (vu_len + 2 + (v_len + 2 + (v_len + 2 + (u_len + 2 + 0)))))))))))) +
      2 * x_len + 3 * 1 + 5)
    (ht4 : t4 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + 0)))) +
      (x_len + 1) * (2 * x_len + 2 * (x_len + 2 + (vu_len + 2 + (v_len + 2 + (vu_len + 2 +
        (v_len + 2 + (v_len + 2 + (u_len + 2 + 0))))))) +
        2 * (x_len + 1 + x_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht5 : t5 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 +
      (vu_len + 2 + (v_len + 2 + (vu_len + 2 + (v_len + 2 + (v_len + 2 + 0))))))))))) +
      (u_len + 1) * (2 * u_len + 2 * 0 + 2 * (x_len + 1 + x_len + u_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht6 : t6 ≤ 2 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 +
      (vu_len + 2 + (v_len + 2 + (vu_len + 2 + 0))))))))) +
      (v_len + 1) * (2 * v_len + 2 * (v_len + 2 + (u_len + 2 + 0)) +
        2 * (x_len + 1 + x_len + u_len + v_len * (1 + 1)) + 3 * (1 + 1) + 16))
    (ht7 : t7 ≤ 40 * (z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 +
      (vu_len + 2 + (v_len + 2 + (vu_len + 2 + (v_len + 2 + (v_len + 2 + (u_len + 2 + 0))))))))))) +
      (2 * x_len + (u_len + v_len) + 1) + 10) ^ 3) :
    t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))) ≤ 200000 * (z_len + 10) ^ 3 := by
  generalize hS_def : z_len + 10 = S
  have hS10 : 10 ≤ S := by clear * - hS_def; omega
  have hS1 : 1 ≤ S := Nat.le_trans (by decide) hS10
  have hS_sq : S ≤ S ^ 2 := nat_le_sq hS1
  have hS_cu : S ^ 2 ≤ S ^ 3 := nat_sq_le_cu hS1
  have hpre12 : z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 + (x_len + 2 +
      (vu_len + 2 + (v_len + 2 + (vu_len + 2 + (v_len + 2 + (v_len + 2 + (u_len + 2 + 0))))))))))) ≤ 13 * S := by
    clear * - hx_z hv_z hu_z hvu_z hS_def; omega
  have ht2' : t2 ≤ 40 * S ^ 2 :=
    mul_sq_add_le 4 30 ht2 (by clear * - hS_def; omega) (by clear * - hx_z hS_def; omega)
      (by clear * - hx_z hu_z hv_z hvu_z hS_def; omega) hS_sq (by decide)
  have ht4' : t4 ≤ 40 * S ^ 2 :=
    mul_sq_add_le 8 30 ht4 (by clear * - hx_z hS_def; omega) (by clear * - hx_z hS_def; omega)
      (by clear * - hx_z hu_z hv_z hvu_z hS_def; omega) hS_sq (by decide)
  have ht5' : t5 ≤ 45 * S ^ 2 :=
    mul_sq_add_le 22 20 ht5 (by clear * - hx_z hv_z hvu_z hS_def; omega) (by clear * - hu_z hS_def; omega)
      (by clear * - hx_z hu_z hS_def; omega) hS_sq (by decide)
  have ht6' : t6 ≤ 40 * S ^ 2 :=
    mul_sq_add_le 18 20 ht6 (by clear * - hx_z hv_z hvu_z hS_def; omega) (by clear * - hv_z hS_def; omega)
      (by clear * - hx_z hu_z hv_z hS_def; omega) hS_sq (by decide)
  have ht7' : t7 ≤ 196520 * S ^ 3 := by
    have h17 : z_len + 2 + (z_len + 2 + (x_len + 2 + (z_len + 2 + (x_len + 2 +
        (x_len + 2 + (vu_len + 2 + (v_len + 2 + (vu_len + 2 + (v_len + 2 +
        (v_len + 2 + (u_len + 2 + 0))))))))))) + (2 * x_len + (u_len + v_len) + 1) + 10 ≤ 17 * S := by
      clear * - hpre12 hx_z hu_z hv_z hS_def; omega
    have hm := Nat.mul_le_mul_left 40 (Nat.pow_le_pow_left h17 3)
    rw [mul_pow_const'] at hm
    exact Nat.le_trans ht7 hm
  have ht1' : t1 ≤ 2 * (13 * S) + 2 := Nat.le_trans ht1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpre12) 2)
  have ht3' : t3 ≤ 2 * (13 * S) + 2 * x_len + 3 * 1 + 5 :=
    Nat.le_trans ht3 (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 hpre12) _) _) _)
  have hlin : t1 + t3 ≤ 60 * S := by clear * - ht1' ht3' hx_z hS_def hS10; omega
  have h60 : 60 * S ≤ 60 * S ^ 3 := Nat.mul_le_mul_left 60 (Nat.le_trans hS_sq hS_cu)
  have h2456 : t2 + t4 + t5 + t6 ≤ 165 * S ^ 3 :=
    Nat.le_trans (by clear * - ht2' ht4' ht5' ht6'; omega) (Nat.mul_le_mul_left 165 hS_cu)
  have hsum3 := Nat.add_le_add (Nat.add_le_add (Nat.le_trans hlin h60) h2456) ht7'
  have hbound : 60 * S ^ 3 + 165 * S ^ 3 + 196520 * S ^ 3 ≤ 200000 * S ^ 3 := by
    simp only [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by decide)
  have htot := Nat.le_trans hsum3 hbound
  clear * - htot; omega

private theorem swapBuildPairBlock_exec {p : Program}
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed swapBuildPairBlock p base exits)
    (x v u : Word) (M : Nat) :
    let z := x ++ v ++ u
    let S := z.length + 10
    let u_z := List.replicate z.length true
    let u_x := List.replicate x.length true
    let u_V := List.replicate v.length true
    let vu := v ++ u
    ∃ tf M', tf ≤ 200000 * S ^ 3 ∧
      Executes (step p) (base, [], none, encodeFields [z, u_z, u_x, z, x, u_x, vu, u_V, vu, v, u_V, u] ++ blanks M) tf
        (exits 0, [], none, encodeFields [pairProof x (u ++ v)] ++ blanks M') := by
  dsimp only
  set z := x ++ v ++ u
  have hx_z : x.length ≤ z.length := by dsimp only [z]; simp only [List.length_append]; omega
  have hv_z : v.length ≤ z.length := by dsimp only [z]; simp only [List.length_append]; omega
  have hu_z : u.length ≤ z.length := by dsimp only [z]; simp only [List.length_append]; omega
  set u_z := List.replicate z.length true
  set u_x := List.replicate x.length true
  set u_V := List.replicate v.length true
  set vu := v ++ u
  have hvu_z : vu.length ≤ z.length := by dsimp only [vu, z]; simp only [List.length_append]; omega
  unfold swapBuildPairBlock at h
  have j1 := h.seq_left (Or.inl (by decide))
  have j2 := h.seq_right.seq_left (Or.inl (by decide))
  have j3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j6 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
  have j7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  set pre12 := [z, u_z, u_x, z, x, u_x, vu, u_V, vu, v, u_V, u]
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec pre12 rfl j1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [z, u_z] [z, x, u_x, vu, u_V, vu, v, u_V, u]
    (fun _ => [true]) u_x [] rfl rfl j2 [] M1
  have hux_len : u_x.length = x.length := List.length_replicate
  simp only [List.nil_append, flatMap_const_true_local, hux_len] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec pre12 u_x [false] rfl j3 [] M2
  have hun_x : u_x ++ [false] = SATCertificate.unary x.length := rfl
  rw [hun_x] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec [z, u_z, u_x, z] [u_x, vu, u_V, vu, v, u_V, u]
    (fun b => [b]) x (SATCertificate.unary x.length) rfl rfl j4 [] M3
  simp only [flatMap_singleton_id] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := mapScanIrred_exec [z, u_z, u_x, z, x, u_x, vu, u_V, vu, v, u_V] []
    (fun b => [b]) u (SATCertificate.unary x.length ++ x) rfl rfl j5 [] M4
  simp only [flatMap_singleton_id] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := mapScanIrred_exec [z, u_z, u_x, z, x, u_x, vu, u_V, vu] [u_V, u]
    (fun b => [b]) v (SATCertificate.unary x.length ++ x ++ u) rfl rfl j6 [] M5
  simp only [flatMap_singleton_id] at e6
  have hp_eq : SATCertificate.unary x.length ++ x ++ u ++ v = pairProof x (u ++ v) := by
    simp only [pairProof, List.append_assoc]
  rw [hp_eq] at e6
  obtain ⟨t7, M7, ht7, e7⟩ := dropPrefixFields_exec 12 pre12 rfl (pairProof x (u ++ v)) j7 M6
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 2 9 _)] at e1
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 12 _)] at e2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 4 7 _)] at e3
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 11 0 _)] at e4
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 9 2 _)] at e5
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 12)] at e6
  simp only [pre12, fieldsCost, u_z, u_x, u_V, List.length_replicate, List.length_nil,
    List.length_singleton, SATCertificate.unary_length, pairProof_length, List.length_append,
    max_self] at ht1 ht2 ht3 ht4 ht5 ht6 ht7
  have he17 := execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 e7)))))
  have hbd := swapBuildPairBlock_bound_aux z.length x.length v.length u.length vu.length
    t1 t2 t3 t4 t5 t6 t7 hx_z hv_z hu_z hvu_z ht1 ht2 ht3 ht4 ht5 ht6 ht7
  exact ⟨_, M7, hbd, he17⟩

attribute [irreducible] swapBuildPairBlock

/-- Swap `z = x ++ v ++ u` (`|v| = c₂(|x|+1)^k₂`, `|u| = c₁(|x|+1)^k₁`) into `pairProof x (u ++ v)`. -/
private def swapVUBlock (c₂ k₂ c₁ k₁ : Nat) : Block 2 :=
  (swapExtractBlock c₂ k₂ c₁ k₁).seq2 (passJump 0)
    ((swapSplitUBlock c₂ k₂).seq (swapBuildPairBlock.seq (passJump 0)))

private theorem swapVUBlock_len_pos (c₂ k₂ c₁ k₁ : Nat) : 0 < (swapVUBlock c₂ k₂ c₁ k₁).len := by
  dsimp only [swapVUBlock, Block.seq2]
  exact Nat.add_pos_left (Nat.add_pos_left (swapExtractBlock_len_pos c₂ k₂ c₁ k₁) _) _

set_option maxHeartbeats 400000 in
private theorem swapVUBlock_exec {p : Program} {c₂ : Nat} (hc₂ : 1 ≤ c₂) (k₂ c₁ k₁ : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed (swapVUBlock c₂ k₂ c₁ k₁) p base exits)
    (x v u : Word) (hv : v.length = c₂ * (x.length + 1) ^ k₂) (hu : u.length = c₁ * (x.length + 1) ^ k₁) :
    let z := x ++ v ++ u
    let S := z.length + 10
    let K := max (2 * max k₂ k₁ + 5) 3
    ∃ tf M', tf ≤ (findSplit2StepCost c₂ k₂ c₁ k₁ + pushPolyUnaryCost c₂ k₂ * 12 ^ (2 * k₂ + 4) + 210000) * S ^ K ∧
      Executes (step p) (base, [], none, encodeFields [z] ++ blanks 0) tf
        (exits 0, [], none, encodeFields [pairProof x (u ++ v)] ++ blanks M') := by
  dsimp only
  set z := x ++ v ++ u
  set S := z.length + 10
  set K := max (2 * max k₂ k₁ + 5) 3
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hK1 : S ^ (2 * max k₂ k₁ + 5) ≤ S ^ K := Nat.pow_le_pow_right hS1 (Nat.le_max_left _ _)
  have hK2 : S ^ max 3 (2 * k₂ + 4) ≤ S ^ K := Nat.pow_le_pow_right hS1 (by dsimp only [K]; omega)
  have hK3 : S ^ 3 ≤ S ^ K := Nat.pow_le_pow_right hS1 (Nat.le_max_right _ _)
  have h1_K : 1 ≤ S ^ K := Nat.one_le_pow K S hS1
  unfold swapVUBlock at h
  obtain ⟨iEx, _, iRest⟩ := h.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have iSp := iRest.seq_left (Or.inl (by decide))
  have iBd := iRest.seq_right.seq_left (Or.inl (by decide))
  have iPj := iRest.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := swapExtractBlock_exec hc₂ k₂ c₁ k₁ iEx x v u hv hu
  rw [exits2_one, entry_seq, entry_of_pos (swapSplitUBlock_len_pos c₂ k₂)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := swapSplitUBlock_exec c₂ k₂ iSp x v u hv M1
  rw [exits1_app, entry_seq, entry_of_pos swapBuildPairBlock_len_pos] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := swapBuildPairBlock_exec iBd x v u M2
  rw [exits1_app, entry_of_pos (passJump_len_pos (0 : Fin 2))] at e3
  have e4 := passJump_exec iPj ([], none, encodeFields [pairProof x (u ++ v)] ++ blanks M3)
  have ht1' : t1 ≤ (findSplit2StepCost c₂ k₂ c₁ k₁ + 2000) * S ^ K :=
    Nat.le_trans ht1 (Nat.mul_le_mul_left _ hK1)
  have ht2' : t2 ≤ (pushPolyUnaryCost c₂ k₂ * 12 ^ (2 * k₂ + 4) + 2000) * S ^ K :=
    Nat.le_trans ht2 (Nat.mul_le_mul_left _ hK2)
  have ht3' : t3 ≤ 200000 * S ^ K := Nat.le_trans ht3 (Nat.mul_le_mul_left _ hK3)
  rw [Nat.add_mul] at ht1' ht2' ⊢
  rw [Nat.add_mul]
  exact ⟨t1 + (t2 + (t3 + 1)), M3, by clear * - ht1' ht2' ht3' h1_K; omega,
    execComp e1 (execComp e2 (execComp e3 e4))⟩

attribute [irreducible] swapVUBlock

/-- `S_2^p ⊆ Σ₂^p ∩ Π₂^p` on physical `BinaryMachine`s (inherits `Classical.choice` only from upstream `BinaryMachine.evaluate`). -/
theorem inBM_S2P_implies_inBM_Sigma2P_and_Pi2P {L : Word → Bool} (h : InBM_S2P L) :
    InBM_Sigma2P L ∧ InBM_Pi2P L := by
  rcases h with ⟨p, c₁, k₁, c₂, k₂, ct, kt, hp⟩
  refine ⟨⟨p, c₁, k₁, c₂, k₂, ct, kt, fun x => ⟨(hp x).1, ?_⟩⟩, ?_⟩
  · rintro ⟨u, hu, hall⟩
    cases hLx : L x with
    | true => rfl
    | false =>
        obtain ⟨v, hv, hfalse⟩ := (hp x).2 hLx
        have htr := hall v hv
        have hf := hfalse u hu
        rw [htr] at hf
        cases hf
  · by_cases hc2 : c₂ = 0
    · refine ⟨p, c₂, k₂, c₁, k₁, ct, kt, fun x => ⟨?_, ?_⟩⟩
      · intro hLx v hv
        have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by rw [hv, hc2, Nat.zero_mul])
        subst hv0
        obtain ⟨u, hu, hall⟩ := (hp x).1 hLx
        exact ⟨u, hu, by simpa only [List.append_nil] using hall [] (by simp [hc2])⟩
      · intro hall
        cases hLx : L x with
        | true => rfl
        | false =>
            obtain ⟨v, hv, hfalse⟩ := (hp x).2 hLx
            have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by rw [hv, hc2, Nat.zero_mul])
            subst hv0
            obtain ⟨u, hu, htr⟩ := hall [] hv
            have hf := hfalse u hu
            simp only [List.append_nil] at htr hf
            rw [htr] at hf
            cases hf
    · have hc2_pos : 1 ≤ c₂ := Nat.pos_of_ne_zero hc2
      set e := Encodable.encode p
      set tail := simPairProg false ct kt e
      set K_kw := max k₂ k₁
      set K_kw1 := max K_kw 1
      set K_tail := max 3 (10 * kt + 14)
      set C_tail := 1000 + runNPSimCost ct kt e
      set C_t_fin := C_tail * (c₂ + c₁ + 12) ^ K_tail + 10
      set K_t_fin := K_kw1 * K_tail
      set K_prep_in := max (2 * K_kw + 5) 3
      set C_prep_in := findSplit2StepCost c₂ k₂ c₁ k₁ + pushPolyUnaryCost c₂ k₂ * 12 ^ (2 * k₂ + 4) + 210000
      set C_prep := C_prep_in * (c₂ + c₁ + 12) ^ K_prep_in
      set K_prep := K_kw1 * K_prep_in
      set prog := branchPreprocessProgram (swapVUBlock c₂ k₂ c₁ k₁) tail
      set K_tot := max K_t_fin K_prep
      set C_tot := C_t_fin + C_prep + 10
      have hev_swap : ∀ x v u : Word,
          v.length = c₂ * (x.length + 1) ^ k₂ →
          u.length = c₁ * (x.length + 1) ^ k₁ →
          BinaryMachine.evaluate prog (x ++ v ++ u) (C_tot * (x.length + 1) ^ K_tot) =
            some (decide (BinaryMachine.evaluate p (x ++ u ++ v) (ct * (x.length + 1) ^ kt) = some true)) := by
        intro x v u hv hu
        set N := x.length + 1
        have hN1 : 1 ≤ N := by omega
        have h1_Nk : 1 ≤ N ^ K_kw1 := Nat.one_le_pow K_kw1 N hN1
        have hN_Nk : N ≤ N ^ K_kw1 := by
          simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (Nat.le_max_right K_kw 1)
        have hk2_Nk : N ^ k₂ ≤ N ^ K_kw1 :=
          Nat.pow_le_pow_right hN1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        have hk1_Nk : N ^ k₁ ≤ N ^ K_kw1 :=
          Nat.pow_le_pow_right hN1 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        have hS_p : (pairProof x (u ++ v)).length + 10 ≤ (c₂ + c₁ + 12) * N ^ K_kw1 := by
          have hv_le : v.length ≤ c₂ * N ^ K_kw1 := hv ▸ Nat.mul_le_mul_left c₂ hk2_Nk
          have hu_le : u.length ≤ c₁ * N ^ K_kw1 := hu ▸ Nat.mul_le_mul_left c₁ hk1_Nk
          have hx_le : x.length ≤ N ^ K_kw1 := by omega
          have h12 : (c₂ + c₁ + 12) * N ^ K_kw1 = c₂ * N ^ K_kw1 + c₁ * N ^ K_kw1 + 12 * N ^ K_kw1 := by
            simp only [Nat.add_mul]
          simp only [pairProof_length, List.length_append]
          omega
        have hS_z : (x ++ v ++ u).length + 10 ≤ (c₂ + c₁ + 12) * N ^ K_kw1 := by
          simp only [List.length_append, pairProof_length] at hS_p ⊢; omega
        set S_p := (pairProof x (u ++ v)).length + 10
        have hS_p1 : 1 ≤ S_p := by dsimp only [S_p]; omega
        have hev_tail := simPairProg_eval false p ct kt x (u ++ v)
        simp only [Bool.false_eq_true, ↓reduceIte, ← List.append_assoc] at hev_tail
        set t_tail := 1 + ((950 * S_p ^ 3 + runNPSimCost ct kt e * S_p ^ (10 * kt + 14) + 1) + 1)
        have hsum_tot : C_prep * N ^ K_prep + 2 + t_tail ≤ C_tot * N ^ K_tot :=
          simPairProg_total_bound hN1 hS_p1 (Nat.le_max_left 3 _) (Nat.le_max_right 3 _) rfl rfl rfl rfl rfl hS_p
        refine branchPreprocess_exit0 (swapVUBlock_len_pos c₂ k₂ c₁ k₁) tail (t₁ := t_tail) ?_ hev_tail
        intro exB hiB
        obtain ⟨tf, M', htf, hex⟩ := swapVUBlock_exec hc2_pos k₂ c₁ k₁ hiB x v u hv hu
        have htf_b : tf ≤ C_prep * N ^ K_prep := prep_pow_bound hS_z htf
        exact ⟨tf, M', Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right htf_b 2) t_tail) hsum_tot, hex⟩
      refine ⟨prog, c₂, k₂, c₁, k₁, C_tot, K_tot, fun x => ⟨?_, ?_⟩⟩
      · intro hLx v hv
        obtain ⟨u, hu, hall⟩ := (hp x).1 hLx
        refine ⟨u, hu, ?_⟩
        simpa only [hall v hv, decide_true] using hev_swap x v u hv hu
      · intro hall
        cases hLx : L x with
        | true => rfl
        | false =>
            obtain ⟨v, hv, hfalse⟩ := (hp x).2 hLx
            obtain ⟨u, hu, htr⟩ := hall v hv
            have hev := hev_swap x v u hv hu
            have hne : BinaryMachine.evaluate p (x ++ u ++ v) (ct * (x.length + 1) ^ kt) ≠ some true := by
              rw [hfalse u hu]; exact fun h => Bool.noConfusion (Option.some.inj h)
            rw [decide_eq_false hne] at hev
            rw [htr] at hev
            exact Bool.noConfusion (Option.some.inj hev)

end BinaryMachineInclusions

theorem inNP_implies_inPolyS2P {L : Word → Bool} (h : SATCertificate.InNP L) :
    InPolyS2P L :=
  inBM_S2P_implies_inPolyS2P (inNP_implies_inBM_S2P h)

theorem coNP_implies_inPolyS2P {L : Word → Bool} (h : SATCertificate.InNP (fun x => !L x)) :
    InPolyS2P L :=
  inBM_S2P_implies_inPolyS2P (coNP_implies_inBM_S2P h)

private theorem parseUnary_fst_lt : ∀ {y tail : Word} {m : Nat},
    SATCertificate.parseUnary y = some (m, tail) → m < y.length
  | [], _, _, h => by
      have hunf : SATCertificate.parseUnary [] = none := by
        conv_lhs => unfold SATCertificate.parseUnary
      rw [hunf] at h
      cases h
  | false :: xs, tail, m, h => by
      have hunf : SATCertificate.parseUnary (false :: xs) = some (0, xs) := by
        conv_lhs => unfold SATCertificate.parseUnary
      rw [hunf] at h
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj h)
      exact Nat.zero_lt_succ _
  | true :: xs, tail, m, h => by
      have hunf : SATCertificate.parseUnary (true :: xs) =
          Option.map (fun p => (p.1 + 1, p.2)) (SATCertificate.parseUnary xs) := by
        conv_lhs => unfold SATCertificate.parseUnary
      rw [hunf] at h
      cases hxs : SATCertificate.parseUnary xs with
      | none => rw [hxs] at h; cases h
      | some p =>
          rw [hxs] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, _⟩ := h
          exact Nat.succ_lt_succ (parseUnary_fst_lt hxs)

private theorem decodeFormula_varCount_lt {y : Word} {m : Nat} {f : FiniteSearch.Formula m}
    (h : SATCertificate.decodeFormula y = some ⟨m, f⟩) : m < y.length := by
  unfold SATCertificate.decodeFormula at h
  cases hp : SATCertificate.parseUnary y with
  | none => rw [hp] at h; cases h
  | some p =>
      obtain ⟨n, tail⟩ := p
      simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
      cases hb : SATCertificate.decodeBody n tail.length tail with
      | none => rw [hb] at h; cases h
      | some q =>
          obtain ⟨f', rest⟩ := q
          simp only [hb, Option.bind_some] at h
          by_cases he : rest.isEmpty = true
          · simp only [he, ↓reduceIte, Option.some.injEq, Sigma.mk.injEq] at h
            obtain ⟨rfl, _⟩ := h
            exact parseUnary_fst_lt hp
          · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
            cases h

private theorem wordAssignment_ofFn {m : Nat} (a : FiniteSearch.Assignment m) :
    ConstructiveKarpLipton.wordAssignment (List.ofFn a) = a := by
  funext i
  simp only [ConstructiveKarpLipton.wordAssignment, OracleCircuit.lookup, List.getElem?_ofFn,
    i.isLt, ↓reduceDIte, Option.getD_some]

/-- Direct polynomial-witness verifier for `SATCertificate.satWord`. -/
def satDirectRel (y u _v : Word) : Bool :=
  match SATCertificate.decodeFormula y with
  | none => false
  | some ⟨_, f⟩ => f.eval (ConstructiveKarpLipton.wordAssignment u)

theorem satDirectRel_spec (y : Word) :
    (SATCertificate.satWord y = true →
      ∃ u : Word, u.length ≤ y.length ∧ ∀ v : Word, satDirectRel y u v = true) ∧
    (SATCertificate.satWord y = false →
      ∃ v : Word, v.length ≤ 0 ∧ ∀ u : Word, satDirectRel y u v = false) := by
  constructor
  · intro h
    unfold SATCertificate.satWord at h
    cases hd : SATCertificate.decodeFormula y with
    | none => rw [hd] at h; cases h
    | some p =>
        obtain ⟨m, f⟩ := p
        simp only [hd] at h
        rw [FiniteSearch.sat_iff_satisfiable] at h
        obtain ⟨a, ha⟩ := h
        refine ⟨List.ofFn a, ?_, ?_⟩
        · rw [List.length_ofFn]
          exact Nat.le_of_lt (decodeFormula_varCount_lt hd)
        · intro _
          simp only [satDirectRel, hd, wordAssignment_ofFn]
          exact ha
  · intro h
    refine ⟨[], Nat.le_refl 0, fun u => ?_⟩
    unfold SATCertificate.satWord at h
    cases hd : SATCertificate.decodeFormula y with
    | none => simp only [satDirectRel, hd]
    | some p =>
        obtain ⟨m, f⟩ := p
        simp only [hd] at h
        cases he : satDirectRel y u [] with
        | false => rfl
        | true =>
            simp only [satDirectRel, hd] at he
            have hsat : FiniteSearch.sat f = true :=
              (FiniteSearch.sat_iff_satisfiable f).mpr ⟨_, he⟩
            rw [hsat] at h
            exact Bool.noConfusion h

theorem satWord_inPolyS2P : InPolyS2P SATCertificate.satWord := by
  refine ⟨satDirectRel, 1, 1, 1, 0, fun y => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨u, hu, hall⟩ := (satDirectRel_spec y).1 h
    exact ⟨u, by rw [Nat.pow_one, Nat.one_mul]; exact Nat.le_succ_of_le hu, fun v _ => hall v⟩
  · intro h
    obtain ⟨v, hv, hall⟩ := (satDirectRel_spec y).2 h
    exact ⟨v, by rw [Nat.pow_zero, Nat.mul_one]; exact Nat.le_trans hv (Nat.zero_le 1), fun u _ => hall u⟩

/-! ## Section 2 (`F8a = FALSE`): Simultaneity Spoofing of Naive Unanchored Referees -/

section SimultaneitySpoofing

open PNP.SATCertificate

private def gateNoOracle : Gate → Bool
  | .oracle _ => false
  | _ => true

private theorem encodeGate_length_le_of_valid {n bound : Nat} {g : Gate}
    (hv : g.valid n bound = true) (hno : gateNoOracle g = true) :
    (encodeGate g).length ≤ 2 * bound + n + 5 := by
  cases g with
  | falsum | verum => simp only [encodeGate, List.length_cons, List.length_nil]; omega
  | input _ | neg _ | conj _ _ =>
      simp only [Gate.valid, decide_eq_true_eq] at hv
      simp only [encodeGate, List.length_append, List.length_cons, List.length_nil, OracleCircuit.unary_length]
      omega
  | oracle _ => simp only [gateNoOracle, Bool.false_eq_true] at hno

private theorem encodeGates_length_le_const (gs : List Gate) (K : Nat)
    (hK : ∀ g ∈ gs, (encodeGate g).length ≤ K) :
    (encodeGates gs).length ≤ gs.length * K := by
  induction gs with
  | nil => simp only [encodeGates, List.flatMap_nil, List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons g gs ih =>
      unfold encodeGates at ih ⊢
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have hg : (encodeGate g).length ≤ K := hK g (List.mem_cons.mpr (Or.inl rfl))
      have hrest : (gs.flatMap encodeGate).length ≤ gs.length * K :=
        ih fun x hx => hK x (List.mem_cons.mpr (Or.inr hx))
      omega

private theorem encode_length_le_of_noOracle (c : Circuit) (hwf : c.WellFormed)
    (hno : ∀ g ∈ c.gates, gateNoOracle g = true) :
    (encode c).length ≤ (c.varCount + 1) + (c.gates.length + 1) + (c.output + 1) +
      c.gates.length * (2 * c.gates.length + c.varCount + 5) := by
  have hK : ∀ g ∈ c.gates, (encodeGate g).length ≤ 2 * c.gates.length + c.varCount + 5 := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hv := hwf.2 ⟨i, hi⟩
    have hno_i : gateNoOracle c.gates[i] = true := hno _ (List.getElem_mem _)
    have hgt : c.gates[i].valid c.varCount c.gates.length = true := by
      cases hg_eq : c.gates[i] with
      | falsum | verum => simp [Gate.valid]
      | input j => simpa [hg_eq, Gate.valid] using hv
      | neg j =>
          simp only [hg_eq, Gate.valid, decide_eq_true_eq] at hv ⊢
          exact Nat.lt_trans hv hi
      | conj a b =>
          simp only [hg_eq, Gate.valid, decide_eq_true_eq] at hv ⊢
          exact ⟨Nat.lt_trans hv.1 hi, Nat.lt_trans hv.2 hi⟩
      | oracle _ =>
          simp only [hg_eq, gateNoOracle] at hno_i
          exact Bool.noConfusion hno_i
    exact encodeGate_length_le_of_valid hgt hno_i
  have hgs := encodeGates_length_le_const c.gates (2 * c.gates.length + c.varCount + 5) hK
  simp only [encode, List.length_append, OracleCircuit.unary_length]
  omega

private theorem evalGates_length (A : Word → Bool) (z : Word) (gs : List Gate) (vs : List Bool) :
    (evalGates A z gs vs).length = vs.length + gs.length := by
  induction gs generalizing vs with
  | nil => simp only [evalGates, List.length_nil, Nat.add_zero]
  | cons g gs ih => simp only [evalGates, ih, List.length_append, List.length_cons, List.length_nil]; omega

private theorem evalGates_lookup_lt (A : Word → Bool) (z : Word) (gs : List Gate) (vs : List Bool)
    {i : Nat} (hi : i < vs.length) :
    lookup (evalGates A z gs vs) i = lookup vs i := by
  induction gs generalizing vs with
  | nil => rfl
  | cons g gs ih =>
      have hi' : i < (vs ++ [g.eval A z vs]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      unfold evalGates
      rw [ih _ hi']
      simp only [lookup, List.getElem?_append_left hi]

private def GatesWF (n : Nat) (gs : List Gate) : Prop :=
  ∀ i : Fin gs.length, gs[i.val].valid n i.val = true

private def GatesNoOracle (gs : List Gate) : Prop :=
  ∀ g ∈ gs, gateNoOracle g = true

private theorem gatesWF_append_single {n : Nat} {gs : List Gate} {g : Gate}
    (hwf : GatesWF n gs) (hg : g.valid n gs.length = true) :
    GatesWF n (gs ++ [g]) := by
  intro ⟨i, hi⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  let xs := gs ++ [g]
  change xs[i].valid n i = true
  by_cases hlt : i < gs.length
  · have hget : xs[i] = gs[i] := List.getElem_append_left hlt
    rw [hget]
    exact hwf ⟨i, hlt⟩
  · have heq : i = gs.length := by omega
    subst i
    have hget : xs[gs.length] = g := by
      dsimp [xs]
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp
    rw [hget]
    exact hg

private def eqStepGates (b : Bool) (idx acc base : Nat) : List Gate :=
  [.input idx, cond b (.conj 0 base) (.neg base), .conj acc (base + 1)]

private theorem gatesWF_append_eqStep {n : Nat} {gs : List Gate} {b : Bool} {idx acc : Nat}
    (hwf : GatesWF n gs) (hno : GatesNoOracle gs)
    (h0 : 0 < gs.length) (hacc : acc < gs.length) (hidx : idx < n) :
    GatesWF n (gs ++ eqStepGates b idx acc gs.length) ∧
      GatesNoOracle (gs ++ eqStepGates b idx acc gs.length) := by
  refine ⟨fun ⟨i, hi⟩ => ?_, fun g hg => ?_⟩
  · rw [eqStepGates, List.length_append, List.length_cons, List.length_cons, List.length_cons, List.length_nil] at hi
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]; exact hwf ⟨i, hlt⟩
    · have hge : gs.length ≤ i := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right hge]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with h2 | rfl
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h2) with h1 | rfl
        · have heq : i = gs.length := by clear * - hge h1; omega
          subst heq; simp only [Nat.sub_self]; exact decide_eq_true hidx
        · simp only [Nat.add_sub_cancel_left]
          cases b <;> dsimp only [Gate.valid]
          · exact decide_eq_true (Nat.lt_succ_self _)
          · exact decide_eq_true ⟨Nat.lt_succ_of_lt h0, Nat.lt_succ_self _⟩
      · simp only [Nat.add_sub_cancel_left]
        exact decide_eq_true ⟨Nat.lt_trans hacc (Nat.lt_add_of_pos_right (by decide)), Nat.lt_succ_self _⟩
  · simp only [List.mem_append, eqStepGates, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with hg | rfl | rfl | rfl
    · exact hno g hg
    · rfl
    · cases b <;> rfl
    · rfl

private theorem lookup_append_at (xs ys : List Bool) (k : Nat) :
    lookup (xs ++ ys) (xs.length + k) = lookup ys k := by
  simp only [lookup, List.getElem?_append_right (Nat.le_add_right xs.length k), Nat.add_sub_cancel_left]

private theorem evalGates_append_eqStep (A : Word → Bool) (z : Word) (b : Bool) (idx acc : Nat)
    (vs : List Bool) (h0 : 0 < vs.length) (hacc : acc < vs.length)
    (hv0 : lookup vs 0 = true) :
    ∃ v0 v1,
      evalGates A z (eqStepGates b idx acc vs.length) vs =
        vs ++ [v0, v1, lookup vs acc && decide (lookup z idx = b)] := by
  set base := vs.length
  set v0 := lookup z idx
  set v1 := cond b (lookup (vs ++ [v0]) 0 && lookup (vs ++ [v0]) base) (!lookup (vs ++ [v0]) base)
  have hv0' : lookup (vs ++ [v0]) 0 = true := by
    simpa only [lookup, List.getElem?_append_left h0] using hv0
  have hvbase : lookup (vs ++ [v0]) base = v0 := by
    change lookup (vs ++ [v0]) (vs.length + 0) = lookup [v0] 0
    exact lookup_append_at vs [v0] 0
  have hv1_eq : v1 = decide (lookup z idx = b) := by
    dsimp only [v1]
    rw [hv0', hvbase]
    change (cond b (true && v0) (!v0)) = decide (v0 = b)
    cases b <;> cases v0 <;> rfl
  have hacc' : lookup (vs ++ [v0, v1]) acc = lookup vs acc := by
    have hsplit : vs ++ [v0, v1] = vs ++ ([v0] ++ [v1]) := rfl
    rw [hsplit]
    simp only [lookup, List.getElem?_append_left hacc]
  have hb1 : lookup (vs ++ [v0, v1]) (base + 1) = v1 := by
    have happ' : vs ++ [v0, v1] = (vs ++ [v0]) ++ [v1] := (List.append_assoc vs [v0] [v1]).symm
    rw [happ']
    have hlen1 : (vs ++ [v0]).length + 0 = base + 1 := by
      simp only [base, List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    rw [← hlen1, lookup_append_at]
    rfl
  refine ⟨v0, v1, ?_⟩
  have hst0 : Gate.eval A z vs (.input idx) = v0 := rfl
  have hst1 : Gate.eval A z (vs ++ [v0]) (cond b (.conj 0 base) (.neg base)) = v1 := by
    cases b <;> rfl
  have hst2 : Gate.eval A z ((vs ++ [v0]) ++ [v1]) (.conj acc (base + 1)) =
      (lookup vs acc && decide (lookup z idx = b)) := by
    have happ : (vs ++ [v0]) ++ [v1] = vs ++ [v0, v1] := List.append_assoc _ _ _
    rw [happ]
    dsimp only [Gate.eval]
    rw [hacc', hb1, hv1_eq]
  simp only [eqStepGates, evalGates, hst0, hst1]
  rw [hst2]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  rfl

private theorem list_drop_lt {α : Type _} (l : List α) (i : Nat) (hi : i < l.length) :
    l.drop i = l[i] :: l.drop (i + 1) := by
  induction i generalizing l with
  | zero =>
      cases l with
      | nil => cases Nat.not_lt_zero _ hi
      | cons _ _ => rfl
  | succ i ih =>
      cases l with
      | nil => cases Nat.not_lt_zero _ hi
      | cons _ xs => exact ih xs (Nat.lt_of_succ_lt_succ hi)

private def wordEqAux (idx : Nat) : Word → List Gate → Nat → List Gate × Nat
  | [], gs, acc => (gs, acc)
  | b :: bs, gs, acc =>
      let base := gs.length
      wordEqAux (idx + 1) bs (gs ++ eqStepGates b idx acc base) (base + 2)

private theorem wordEqAux_spec (n idx : Nat) (bs : Word) (gs : List Gate) (acc : Nat)
    (hwf : GatesWF n gs) (hno : GatesNoOracle gs)
    (h0 : 0 < gs.length) (hacc : acc < gs.length) (hib : idx + bs.length ≤ n) :
    let res := wordEqAux idx bs gs acc
    res.1.length = gs.length + 3 * bs.length ∧
      (∃ suf, res.1 = gs ++ suf) ∧
      res.2 < res.1.length ∧
      GatesWF n res.1 ∧ GatesNoOracle res.1 ∧
      ∀ (A : Word → Bool) (z : Word), idx + bs.length = z.length →
        lookup (evalGates A z gs []) 0 = true →
        lookup (evalGates A z res.1 []) res.2 =
          (lookup (evalGates A z gs []) acc && decide (z.drop idx = bs)) := by
  induction bs generalizing idx gs acc with
  | nil =>
      refine ⟨by simp only [wordEqAux, List.length_nil, Nat.mul_zero, Nat.add_zero],
        ⟨[], by simp only [wordEqAux, List.append_nil]⟩, hacc, hwf, hno, ?_⟩
      intro A z hz _
      have hz' : z.length ≤ idx := by simp only [List.length_nil, Nat.add_zero] at hz; omega
      simp only [wordEqAux, List.drop_of_length_le hz', decide_true, Bool.and_true]
  | cons b bs ih =>
      have hidx : idx < n := by simp only [List.length_cons] at hib; omega
      obtain ⟨hwf1, hno1⟩ := gatesWF_append_eqStep hwf hno h0 hacc hidx
      have hlen1 : (gs ++ eqStepGates b idx acc gs.length).length = gs.length + 3 := by
        simp only [eqStepGates, List.length_append, List.length_cons, List.length_nil]
      have h01 : 0 < (gs ++ eqStepGates b idx acc gs.length).length := by omega
      have hacc1 : gs.length + 2 < (gs ++ eqStepGates b idx acc gs.length).length := by omega
      have hib1 : idx + 1 + bs.length ≤ n := by simp only [List.length_cons] at hib; omega
      obtain ⟨hl, ⟨suf, hsuf⟩, hout, hwf', hno', hev⟩ :=
        ih (idx + 1) (gs ++ eqStepGates b idx acc gs.length) (gs.length + 2) hwf1 hno1 h01 hacc1 hib1
      refine ⟨by simp only [wordEqAux, hl, hlen1, List.length_cons]; omega,
        ⟨eqStepGates b idx acc gs.length ++ suf, by rw [wordEqAux, hsuf, List.append_assoc]⟩,
        hout, hwf', hno', ?_⟩
      intro A z hz hv0
      have hz1 : idx + 1 + bs.length = z.length := by simp only [List.length_cons] at hz; omega
      have hvs_len : (evalGates A z gs []).length = gs.length := by
        simp only [evalGates_length, List.length_nil, Nat.zero_add]
      have hv0_vs : 0 < (evalGates A z gs []).length := by omega
      have hacc_vs : acc < (evalGates A z gs []).length := by omega
      obtain ⟨v0, v1, hstep⟩ :=
        evalGates_append_eqStep A z b idx acc (evalGates A z gs []) hv0_vs hacc_vs hv0
      have hev1 : evalGates A z (gs ++ eqStepGates b idx acc gs.length) [] =
          evalGates A z gs [] ++ [v0, v1, lookup (evalGates A z gs []) acc && decide (lookup z idx = b)] := by
        rw [evalGates_append, ← hvs_len]
        exact hstep
      have hv0_next : lookup (evalGates A z (gs ++ eqStepGates b idx acc gs.length) []) 0 = true := by
        rw [hev1]
        simpa only [lookup, List.getElem?_append_left hv0_vs] using hv0
      have hacc_next : lookup (evalGates A z (gs ++ eqStepGates b idx acc gs.length) []) (gs.length + 2) =
          (lookup (evalGates A z gs []) acc && decide (lookup z idx = b)) := by
        rw [hev1]
        have hle : (evalGates A z gs []).length ≤ gs.length + 2 := by omega
        have hsub : gs.length + 2 - (evalGates A z gs []).length = 2 := by omega
        simp only [lookup, List.getElem?_append_right hle, hsub, List.getElem?_cons_succ,
          List.getElem?_cons_zero, Option.getD_some]
      have hev_ih := hev A z hz1 hv0_next
      rw [hacc_next] at hev_ih
      have hiz : idx < z.length := by simp only [List.length_cons] at hz; omega
      have hdrop : decide (z.drop idx = b :: bs) =
          (decide (lookup z idx = b) && decide (z.drop (idx + 1) = bs)) := by
        rw [list_drop_lt z idx hiz]
        have hlkp : lookup z idx = z[idx] := by
          simp only [lookup, List.getElem?_eq_getElem hiz, Option.getD_some]
        rw [hlkp]
        by_cases h1 : z[idx] = b <;> by_cases h2 : z.drop (idx + 1) = bs <;>
          simp only [h1, h2, decide_true, decide_false, Bool.true_and, Bool.false_and,
            List.cons.injEq, and_self, and_false, false_and]
      simp only [wordEqAux, hev_ih, Bool.and_assoc, hdrop]

private def orGateStep (gs : List Gate) (a b : Nat) : List Gate × Nat :=
  let base := gs.length
  (gs ++ [.neg a, .neg b, .conj base (base + 1), .neg (base + 2)], base + 3)

private theorem orGateStep_spec {n : Nat} {gs : List Gate} {a b : Nat}
    (hwf : GatesWF n gs) (hno : GatesNoOracle gs)
    (ha : a < gs.length) (hb : b < gs.length) :
    let res := orGateStep gs a b
    res.1.length = gs.length + 4 ∧
      (∃ suf, res.1 = gs ++ suf) ∧
      res.2 < res.1.length ∧
      GatesWF n res.1 ∧ GatesNoOracle res.1 ∧
      ∀ (A : Word → Bool) (z : Word),
        lookup (evalGates A z res.1 []) res.2 =
          (lookup (evalGates A z gs []) a || lookup (evalGates A z gs []) b) := by
  let g1 := gs ++ [Gate.neg a]
  let g2 := g1 ++ [.neg b]
  let g3 := g2 ++ [.conj gs.length (gs.length + 1)]
  let g4 := g3 ++ [.neg (gs.length + 2)]
  have h1 : GatesWF n g1 := gatesWF_append_single hwf (by simp only [Gate.valid, ha, decide_true])
  have h2 : GatesWF n g2 := gatesWF_append_single h1
    (by simp only [g1, Gate.valid, List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]; omega)
  have h3 : GatesWF n g3 := gatesWF_append_single h2
    (by simp only [g2, g1, Gate.valid, List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]; omega)
  have h4 : GatesWF n g4 := gatesWF_append_single h3
    (by simp only [g3, g2, g1, Gate.valid, List.length_append, List.length_cons, List.length_nil, decide_eq_true_eq]; omega)
  have heq : (orGateStep gs a b).1 = g4 := by
    simp only [orGateStep, g4, g3, g2, g1, List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨by simp only [orGateStep, List.length_append, List.length_cons, List.length_nil],
    ⟨[.neg a, .neg b, .conj gs.length (gs.length + 1), .neg (gs.length + 2)], rfl⟩,
    by simp only [orGateStep, List.length_append, List.length_cons, List.length_nil]; omega, heq ▸ h4, ?_, ?_⟩
  · intro g hg
    simp only [orGateStep, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with hg | rfl | rfl | rfl | rfl <;> first | exact hno g hg | rfl
  · intro A z
    set vs := evalGates A z gs []
    have hvs : vs.length = gs.length := by simp only [vs, evalGates_length, List.length_nil, Nat.zero_add]
    have hnb : Gate.eval A z (vs ++ [!lookup vs a]) (.neg b) = !lookup vs b := by
      simp only [Gate.eval, lookup, List.getElem?_append_left (by omega : b < vs.length)]
    have h0 : lookup (vs ++ [!lookup vs a, !lookup vs b]) gs.length = !lookup vs a := by
      rw [← hvs, ← Nat.add_zero vs.length, lookup_append_at]; rfl
    have h1 : lookup (vs ++ [!lookup vs a, !lookup vs b]) (gs.length + 1) = !lookup vs b := by
      rw [← hvs, lookup_append_at]; rfl
    have hcj : Gate.eval A z ((vs ++ [!lookup vs a]) ++ [!lookup vs b]) (.conj gs.length (gs.length + 1)) =
        (!lookup vs a && !lookup vs b) := by
      rw [List.append_assoc, List.singleton_append]; dsimp only [Gate.eval]; rw [h0, h1]
    have h2 : lookup (vs ++ [!lookup vs a, !lookup vs b, !lookup vs a && !lookup vs b]) (gs.length + 2) =
        (!lookup vs a && !lookup vs b) := by
      rw [← hvs, lookup_append_at]; rfl
    have h3 : lookup (vs ++ [!lookup vs a, !lookup vs b, !lookup vs a && !lookup vs b,
        !(!lookup vs a && !lookup vs b)]) (gs.length + 3) = !(!lookup vs a && !lookup vs b) := by
      rw [← hvs, lookup_append_at]; rfl
    have hres : evalGates A z (orGateStep gs a b).1 [] =
        vs ++ [!lookup vs a, !lookup vs b, !lookup vs a && !lookup vs b, !(!lookup vs a && !lookup vs b)] := by
      simp only [orGateStep, evalGates_append]
      change evalGates A z [.neg a, .neg b, .conj gs.length (gs.length + 1), .neg (gs.length + 2)] vs = _
      dsimp only [evalGates]
      change evalGates A z [.neg b, .conj gs.length (gs.length + 1), .neg (gs.length + 2)] (vs ++ [!lookup vs a]) = _
      dsimp only [evalGates]; rw [hnb]
      change evalGates A z [.conj gs.length (gs.length + 1), .neg (gs.length + 2)] ((vs ++ [!lookup vs a]) ++ [!lookup vs b]) = _
      dsimp only [evalGates]; rw [hcj]
      rw [show (((vs ++ [!lookup vs a]) ++ [!lookup vs b]) ++ [!lookup vs a && !lookup vs b]) =
        vs ++ [!lookup vs a, !lookup vs b, !lookup vs a && !lookup vs b] by
          simp only [List.append_assoc, List.cons_append, List.nil_append]]
      dsimp only [evalGates, Gate.eval]; rw [h2]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hres]
    change lookup _ (gs.length + 3) = _
    rw [h3]
    cases lookup vs a <;> cases lookup vs b <;> rfl

private def wordListAux : List Word → List Gate → Nat → List Gate × Nat
  | [], gs, orAcc => (gs, orAcc)
  | w :: ws, gs, orAcc =>
      let (gs1, eqOut) := wordEqAux 0 w gs 0
      let (gs2, nextOr) := orGateStep gs1 eqOut orAcc
      wordListAux ws gs2 nextOr

private theorem wordListAux_spec (n : Nat) (targets : List Word) (gs : List Gate) (orAcc : Nat)
    (ht : ∀ w ∈ targets, w.length = n)
    (hwf : GatesWF n gs) (hno : GatesNoOracle gs)
    (h0 : 0 < gs.length) (hor : orAcc < gs.length) :
    let res := wordListAux targets gs orAcc
    res.1.length ≤ gs.length + targets.length * (3 * n + 4) ∧
      (∃ suf, res.1 = gs ++ suf) ∧
      res.2 < res.1.length ∧
      GatesWF n res.1 ∧ GatesNoOracle res.1 ∧
      ∀ (A : Word → Bool) (z : Word), z.length = n →
        lookup (evalGates A z gs []) 0 = true →
        lookup (evalGates A z res.1 []) res.2 =
          (decide (z ∈ targets) || lookup (evalGates A z gs []) orAcc) := by
  induction targets generalizing gs orAcc with
  | nil =>
      refine ⟨by simp only [wordListAux, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl],
        ⟨[], by simp only [wordListAux, List.append_nil]⟩, hor, hwf, hno, ?_⟩
      intro _ _ _ _
      simp only [wordListAux, List.not_mem_nil, decide_false, Bool.false_or]
  | cons w ws ih =>
      have hw : w.length = n := ht w (List.mem_cons.mpr (Or.inl rfl))
      have hws : ∀ u ∈ ws, u.length = n := fun u hu => ht u (List.mem_cons.mpr (Or.inr hu))
      obtain ⟨hl1, ⟨suf1, hsuf1⟩, heq1, hwf1, hno1, hev1⟩ :=
        wordEqAux_spec n 0 w gs 0 hwf hno h0 h0 (by omega)
      set gs1 := (wordEqAux 0 w gs 0).1
      set eqOut := (wordEqAux 0 w gs 0).2
      have hgs1_len : gs1.length = gs.length + 3 * w.length := hl1
      have hor1 : orAcc < gs1.length := by omega
      obtain ⟨hl2, ⟨suf2, hsuf2⟩, heq2, hwf2, hno2, hev2⟩ :=
        orGateStep_spec hwf1 hno1 heq1 hor1
      set gs2 := (orGateStep gs1 eqOut orAcc).1
      set nextOr := (orGateStep gs1 eqOut orAcc).2
      have hgs2_len : gs2.length = gs1.length + 4 := hl2
      have h02 : 0 < gs2.length := by omega
      obtain ⟨hl3, ⟨suf3, hsuf3⟩, hout, hwf3, hno3, hev3⟩ :=
        ih gs2 nextOr hws hwf2 hno2 h02 heq2
      refine ⟨?_, ⟨suf1 ++ suf2 ++ suf3, ?_⟩, hout, hwf3, hno3, ?_⟩
      · have hlen_step : (wordListAux ws gs2 nextOr).1.length ≤ gs2.length + ws.length * (3 * n + 4) := hl3
        have hlen_rhs : gs.length + (w :: ws).length * (3 * n + 4) =
            gs.length + (3 * n + 4) + ws.length * (3 * n + 4) := by
          simp only [List.length_cons, Nat.succ_mul]
          omega
        change (wordListAux ws gs2 nextOr).1.length ≤ _
        rw [hlen_rhs]
        omega
      · simp only [wordListAux]
        change (wordListAux ws gs2 nextOr).1 = gs ++ (suf1 ++ suf2 ++ suf3)
        rw [hsuf3, hsuf2, hsuf1]
        simp only [List.append_assoc]
      · intro A z hz hv0
        have hv0_1 : lookup (evalGates A z gs1 []) 0 = true := by
          have hlvs : (evalGates A z gs []).length = gs.length := by
            simp only [evalGates_length, List.length_nil, Nat.zero_add]
          rw [hsuf1, evalGates_append, evalGates_lookup_lt _ _ _ _ (by omega)]
          exact hv0
        have hv0_2 : lookup (evalGates A z gs2 []) 0 = true := by
          have hlvs1 : (evalGates A z gs1 []).length = gs1.length := by
            simp only [evalGates_length, List.length_nil, Nat.zero_add]
          rw [hsuf2, evalGates_append, evalGates_lookup_lt _ _ _ _ (by omega)]
          exact hv0_1
        have hor_pres : lookup (evalGates A z gs1 []) orAcc = lookup (evalGates A z gs []) orAcc := by
          have hlvs : (evalGates A z gs []).length = gs.length := by
            simp only [evalGates_length, List.length_nil, Nat.zero_add]
          rw [hsuf1, evalGates_append]
          exact evalGates_lookup_lt _ _ _ _ (by omega)
        have heq_val : lookup (evalGates A z gs1 []) eqOut = decide (z = w) := by
          have h := hev1 A z (by omega) hv0
          simpa only [hv0, Bool.true_and, List.drop_zero] using h
        have hnext_val : lookup (evalGates A z gs2 []) nextOr =
            (decide (z = w) || lookup (evalGates A z gs []) orAcc) := by
          rw [hev2 A z, heq_val, hor_pres]
        have hfin := hev3 A z hz hv0_2
        rw [hnext_val] at hfin
        simp only [wordListAux]
        change lookup (evalGates A z (wordListAux ws gs2 nextOr).1 []) (wordListAux ws gs2 nextOr).2 = _
        have hz_mem : decide (z ∈ w :: ws) = (decide (z = w) || decide (z ∈ ws)) := by
          by_cases hzw : z = w <;> by_cases hzws : z ∈ ws <;>
            simp only [List.mem_cons, hzw, hzws, true_or, or_true, false_or,
              decide_true, decide_false, Bool.true_or, Bool.false_or]
        rw [hfin, hz_mem]
        cases decide (z = w) <;> cases decide (z ∈ ws) <;> cases lookup (evalGates A z gs []) orAcc <;> rfl

def wordListMatchCircuit (n : Nat) (targets : List Word) : Circuit :=
  let (gs, out) := wordListAux targets [.verum, .falsum] 1
  ⟨n, gs, out⟩

private theorem baseGatesWF (n : Nat) : GatesWF n [.verum, .falsum] := by
  intro ⟨i, hi⟩
  match i with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
      simp only [List.length_cons, List.length_nil] at hi
      omega

private theorem baseGatesNoOracle : GatesNoOracle [.verum, .falsum] := by
  intro g hg
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
  rcases hg with rfl | rfl <;> rfl

theorem wordListMatchCircuit_wellFormed (n : Nat) (targets : List Word)
    (ht : ∀ w ∈ targets, w.length = n) :
    (wordListMatchCircuit n targets).WellFormed := by
  obtain ⟨_, _, hout, hwf, _, _⟩ :=
    wordListAux_spec n targets [.verum, .falsum] 1 ht (baseGatesWF n) baseGatesNoOracle (by decide) (by decide)
  exact ⟨hout, hwf⟩

theorem wordListMatchCircuit_evalPure (n : Nat) (targets : List Word)
    (ht : ∀ w ∈ targets, w.length = n) {z : Word} (hz : z.length = n) :
    evalPure (wordListMatchCircuit n targets) z = decide (z ∈ targets) := by
  obtain ⟨_, _, _, _, _, hev⟩ :=
    wordListAux_spec n targets [.verum, .falsum] 1 ht (baseGatesWF n) baseGatesNoOracle (by decide) (by decide)
  have h0 : lookup (evalGates emptyOracle z [.verum, .falsum] []) 0 = true := rfl
  have h1 : lookup (evalGates emptyOracle z [.verum, .falsum] []) 1 = false := rfl
  simpa only [evalPure, evaluate, wordListMatchCircuit, h1, Bool.or_false] using hev emptyOracle z hz h0

theorem wordListMatchCircuit_length_le (n : Nat) (targets : List Word)
    (ht : ∀ w ∈ targets, w.length = n) :
    (encode (wordListMatchCircuit n targets)).length ≤
      200 * (targets.length + 1) ^ 2 * (n + 1) ^ 2 := by
  obtain ⟨hlen, _, hout, hwf, hno, _⟩ :=
    wordListAux_spec n targets [.verum, .falsum] 1 ht (baseGatesWF n) baseGatesNoOracle (by decide) (by decide)
  have henc := encode_length_le_of_noOracle (wordListMatchCircuit n targets) ⟨hout, hwf⟩ hno
  set G := (wordListMatchCircuit n targets).gates.length
  set T := targets.length * (n + 1)
  set P := (targets.length + 1) * (n + 1)
  have hP_pos : 1 ≤ P := Nat.mul_pos (Nat.succ_pos targets.length) (Nat.succ_pos n)
  have hP_eq : P = T + (n + 1) := by
    simp only [P, T, Nat.add_mul, Nat.one_mul]
  have hG : G ≤ 2 + targets.length * (3 * n + 4) := by
    simpa only [G, wordListMatchCircuit, List.length_cons, List.length_nil] using hlen
  have hG_tight : G ≤ 2 + 4 * T := by
    have hmul : targets.length * (3 * n + 4) ≤ targets.length * (4 * (n + 1)) :=
      Nat.mul_le_mul_left targets.length (by omega)
    have hmul' : targets.length * (4 * (n + 1)) = 4 * T := by
      simp only [T, Nat.mul_left_comm]
    omega
  have hG2 : G ≤ 4 * P := by omega
  have hvar : (wordListMatchCircuit n targets).varCount = n := rfl
  have hout' : (wordListMatchCircuit n targets).output ≤ G := Nat.le_of_lt hout
  rw [hvar] at henc
  have hbody : 2 * G + n + 5 ≤ 10 * P := by omega
  have hm := Nat.mul_le_mul hG2 hbody
  have hsq : (4 * P) * (10 * P) = 40 * (P * P) := by
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  have hP_le_sq : P ≤ P * P := Nat.le_mul_of_pos_right P hP_pos
  have h200 : (encode (wordListMatchCircuit n targets)).length ≤ 200 * (P * P) := by
    rw [hsq] at hm
    omega
  have hpow2 : P * P = (targets.length + 1) ^ 2 * (n + 1) ^ 2 := by
    simp only [P, Nat.pow_two, Nat.mul_left_comm, Nat.mul_comm]
  rw [hpow2, ← Nat.mul_assoc] at h200
  exact h200

/-- Canonical `sat`-guided DFS trace of at most `m` subformulas strictly shorter than `f`. -/
def canonSatTargets : {m : Nat} → Formula m → List Word
  | 0, _ => []
  | _ + 1, f =>
      if FiniteSearch.sat (f.restrict false) = true then
        encodeFormula (f.restrict false) :: canonSatTargets (f.restrict false)
      else
        canonSatTargets (f.restrict true)

private theorem canonSatTargets_spec {m : Nat} (f : Formula m) :
    (canonSatTargets f).length ≤ m ∧
      (∀ w ∈ canonSatTargets f, satWord w = true ∧ w.length < (encodeFormula f).length) ∧
      ((canonSatTargets f).filter (fun w => match decodeFormula w with | some ⟨0, _⟩ => true | _ => false)).length ≤ 1 := by
  induction m with
  | zero => simp only [canonSatTargets, List.length_nil, Nat.le_refl, List.not_mem_nil,
      false_imp_iff, implies_true, List.filter_nil, Nat.zero_le, and_self]
  | succ n ih =>
      by_cases hsat : FiniteSearch.sat (f.restrict false) = true
      · obtain ⟨hlen, hmem, hfilt⟩ := ih (f.restrict false)
        have hlt : (encodeFormula (f.restrict false)).length < (encodeFormula f).length :=
          encodeFormula_restrict_length_lt f false
        have hsw : satWord (encodeFormula (f.restrict false)) = true := by
          rw [satWord_encodeFormula]; exact hsat
        have hdec : (match decodeFormula (encodeFormula (f.restrict false)) with
            | some ⟨0, _⟩ => true | _ => false) = decide (n = 0) := by
          rw [decodeFormula_encodeFormula]; cases n <;> rfl
        refine ⟨by simp only [canonSatTargets, hsat, ↓reduceIte, List.length_cons]; omega, ?_, ?_⟩
        · intro w hw
          simp only [canonSatTargets, hsat, ↓reduceIte, List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact ⟨hsw, hlt⟩
          · obtain ⟨hs, hl⟩ := hmem w hw
            exact ⟨hs, Nat.lt_trans hl hlt⟩
        · simp only [canonSatTargets, hsat, ↓reduceIte, List.filter_cons, hdec]
          by_cases hn0 : n = 0
          · have hzero : (canonSatTargets (f.restrict false)).length = 0 := by omega
            have hle_f : (List.filter (fun w => match decodeFormula w with | some ⟨0, _⟩ => true | _ => false)
                (canonSatTargets (f.restrict false))).length ≤ (canonSatTargets (f.restrict false)).length :=
              List.length_filter_le _ _
            simp only [hn0, decide_true, ↓reduceIte, List.length_cons]
            omega
          · simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte, hfilt]
      · obtain ⟨hlen, hmem, hfilt⟩ := ih (f.restrict true)
        have hlt : (encodeFormula (f.restrict true)).length < (encodeFormula f).length :=
          encodeFormula_restrict_length_lt f true
        refine ⟨by simp only [canonSatTargets, hsat, Bool.false_eq_true, ↓reduceIte]; omega, ?_, ?_⟩
        · intro w hw
          simp only [canonSatTargets, hsat, Bool.false_eq_true, ↓reduceIte] at hw
          obtain ⟨hs, hl⟩ := hmem w hw
          exact ⟨hs, Nat.lt_trans hl hlt⟩
        · simpa only [canonSatTargets, hsat, Bool.false_eq_true, ↓reduceIte] using hfilt

private theorem wordAssignment_cons (b : Bool) (w : Word) {n : Nat} :
    (wordAssignment (b :: w) : Assignment (n + 1)) = extend b (wordAssignment w) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · rfl

private theorem sat_succ_restrict_true {n : Nat} {f : Formula (n + 1)}
    (hsat : FiniteSearch.sat f = true) (hfalse : FiniteSearch.sat (f.restrict false) = false) :
    FiniteSearch.sat (f.restrict true) = true := by
  rw [sat_iff_satisfiable] at hsat ⊢
  obtain ⟨a, ha⟩ := hsat
  cases ha0 : a 0 with
  | false =>
      have ha_eq : a = extend false (fun i : Fin n => a i.succ) := by
        funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [extend] using ha0
      have hsat_f : FiniteSearch.Satisfiable (f.restrict false) :=
        ⟨fun i => a i.succ, by rw [Formula.eval_restrict, ← ha_eq]; exact ha⟩
      rw [← sat_iff_satisfiable] at hsat_f
      rw [hsat_f] at hfalse
      exact Bool.noConfusion hfalse
  | true =>
      have ha_eq : a = extend true (fun i : Fin n => a i.succ) := by
        funext i; refine Fin.cases ?_ (fun j => rfl) i; simpa [extend] using ha0
      exact ⟨fun i => a i.succ, by rw [Formula.eval_restrict, ← ha_eq]; exact ha⟩

private theorem circuitSelfReduce_of_targets {m : Nat} (f : Formula m) (targets : List Word)
    (Cs : List Circuit)
    (ht_sat : ∀ w ∈ targets, satWord w = true)
    (hsub : ∀ w ∈ canonSatTargets f, w ∈ targets)
    (hCs : ∀ l < (encodeFormula f).length, ∃ C, Cs[l]? = some C ∧ C.WellFormed ∧ C.varCount = l ∧
      ∀ z : Word, z.length = l → evalPure C z = decide (z ∈ targets))
    (hsat : FiniteSearch.sat f = true) :
    f.eval (wordAssignment (circuitSelfReduce Cs f)) = true := by
  induction m with
  | zero =>
      rw [sat_iff_satisfiable] at hsat
      obtain ⟨a, ha⟩ := hsat
      have ha_eq : wordAssignment (circuitSelfReduce Cs f) = a := by
        funext i; exact Fin.elim0 i
      rwa [ha_eq]
  | succ n ih =>
      set q := encodeFormula (f.restrict false)
      have hq_lt : q.length < (encodeFormula f).length := encodeFormula_restrict_length_lt f false
      obtain ⟨C, hCq, _, _, hCeval⟩ := hCs q.length hq_lt
      have hquery : queryCircuitTable Cs q = decide (q ∈ targets) := by
        simp [queryCircuitTable, hCq, hCeval q rfl]
      have hunf : circuitSelfReduce Cs f =
          if queryCircuitTable Cs q = true then false :: circuitSelfReduce Cs (f.restrict false)
          else true :: circuitSelfReduce Cs (f.restrict true) := by
        conv_lhs => unfold circuitSelfReduce
      by_cases hf : FiniteSearch.sat (f.restrict false) = true
      · have hq_mem : q ∈ targets := hsub q (by simp [canonSatTargets, hf, q])
        have hq_true : queryCircuitTable Cs q = true := by simpa [hquery] using hq_mem
        simp only [hunf, hq_true, ↓reduceIte, wordAssignment_cons, ← Formula.eval_restrict]
        exact ih (f.restrict false)
          (fun w hw => hsub w (by simp [canonSatTargets, hf, hw]))
          (fun l hl => hCs l (Nat.lt_trans hl hq_lt)) hf
      · have hf_false : FiniteSearch.sat (f.restrict false) = false := Bool.eq_false_iff.mpr hf
        have hq_not : q ∉ targets := by
          intro hmem
          have hs := ht_sat q hmem
          rw [satWord_encodeFormula] at hs
          rw [hs] at hf_false
          exact Bool.noConfusion hf_false
        have hq_bool : queryCircuitTable Cs q = false := by
          rw [hquery, decide_eq_false hq_not]
        simp only [hunf, hq_bool, Bool.false_eq_true, ↓reduceIte, wordAssignment_cons, ← Formula.eval_restrict]
        have hrt_lt : (encodeFormula (f.restrict true)).length < (encodeFormula f).length :=
          encodeFormula_restrict_length_lt f true
        exact ih (f.restrict true)
          (fun w hw => hsub w (by simp [canonSatTargets, hf_false, hw]))
          (fun l hl => hCs l (Nat.lt_trans hl hrt_lt))
          (sat_succ_restrict_true hsat hf_false)

/-- Explicit 1-target packet spoofing `satWord` on `f_raw` (`|f_raw| ≤ M`). -/
def spoofOnePacket (M : Nat) (f_raw : Word) : Word :=
  encodeCircuitPacket <| (List.range (M + 1)).map fun l =>
    wordListMatchCircuit l (if l = f_raw.length ∧ satWord f_raw = true then [f_raw] else [])

/-- Explicit polynomial-size DFS-spoofing packet defeating any single Skeptic `(f_raw, z_wit)`. -/
def spoofPairPacket (M : Nat) (f_raw : Word) : Word :=
  let targets :=
    match decodeFormula f_raw with
    | some ⟨_, ψ⟩ => if (encodeFormula ψ).length ≤ M ∧ FiniteSearch.sat ψ = true then canonSatTargets ψ else []
    | none => []
  encodeCircuitPacket <| (List.range (M + 1)).map fun l =>
    wordListMatchCircuit l (targets.filter fun w => decide (w.length = l))

private theorem packetCircuits_spoof_slice (M : Nat) (targets : List Word) (l : Nat) (hl : l ≤ M) :
    let Cs := (List.range (M + 1)).map fun k =>
      wordListMatchCircuit k (targets.filter fun w => decide (w.length = k))
    let pcs := packetCircuits (encodeCircuitPacket Cs)
    pcs[l]? =
      some (wordListMatchCircuit l (targets.filter fun w => decide (w.length = l))) ∧
    (wordListMatchCircuit l (targets.filter fun w => decide (w.length = l))).WellFormed ∧
    (wordListMatchCircuit l (targets.filter fun w => decide (w.length = l))).varCount = l ∧
    ∀ z : Word, z.length = l →
      evalPure (wordListMatchCircuit l (targets.filter fun w => decide (w.length = l))) z =
        decide (z ∈ targets) := by
  intro Cs pcs
  have hwf_all : ∀ C ∈ Cs, C.WellFormed := by
    intro C hC
    simp only [Cs, List.mem_map, List.mem_range] at hC
    obtain ⟨k, _, rfl⟩ := hC
    exact wordListMatchCircuit_wellFormed k _ fun w hw => by
      simp only [List.mem_filter, decide_eq_true_eq] at hw; exact hw.2
  have hpcs : pcs = Cs := packetCircuits_encodeCircuitPacket hwf_all
  rw [hpcs]
  let rng := List.range (M + 1)
  have hlt : l < rng.length := by simpa only [rng, List.length_range] using Nat.lt_succ_of_le hl
  have hget_r : rng[l]? = some l := by
    rw [List.getElem?_eq_getElem hlt]
    simp only [rng, List.getElem_range]
  have hget : Cs[l]? = some (wordListMatchCircuit l (targets.filter fun w => decide (w.length = l))) := by
    simp only [Cs, rng, List.getElem?_map, hget_r, Option.map_some]
  refine ⟨hget, wordListMatchCircuit_wellFormed l _ (fun w hw => by
    simp only [List.mem_filter, decide_eq_true_eq] at hw; exact hw.2), rfl, ?_⟩
  intro z hz
  rw [wordListMatchCircuit_evalPure l _ (fun w hw => by
    simp only [List.mem_filter, decide_eq_true_eq] at hw; exact hw.2) hz]
  simp only [List.mem_filter, hz, decide_true, and_true]

theorem spoofOnePacket_length_le (M : Nat) (f_raw : Word) :
    (spoofOnePacket M f_raw).length ≤ 1606 * (M + 1) ^ 5 := by
  set Cs := (List.range (M + 1)).map fun l =>
    wordListMatchCircuit l (if l = f_raw.length ∧ satWord f_raw = true then [f_raw] else [])
  have hlen : Cs.length = M + 1 := by simp only [Cs, List.length_map, List.length_range]
  have hsize : ∀ m (hm : m < Cs.length), (encode Cs[m]).length ≤ 800 * (m + 1) ^ 4 := by
    intro m hm
    have hm' : m < M + 1 := by simpa only [hlen] using hm
    set t := if m = f_raw.length ∧ satWord f_raw = true then [f_raw] else []
    have ht_len : t.length ≤ 1 := by
      by_cases h : m = f_raw.length ∧ satWord f_raw = true
      · simp only [t, h, and_self, ↓reduceIte, List.length_singleton, Nat.le_refl]
      · simp only [t, h, ↓reduceIte, List.length_nil, Nat.zero_le]
    have ht_w : ∀ w ∈ t, w.length = m := by
      intro w hw
      by_cases h : m = f_raw.length ∧ satWord f_raw = true
      · simp only [t, h, and_self, ↓reduceIte, List.mem_singleton] at hw; subst hw; exact h.1.symm
      · simp only [t, h, ↓reduceIte, List.not_mem_nil] at hw
    have hc := wordListMatchCircuit_length_le m t ht_w
    have ht_sq : (t.length + 1) ^ 2 ≤ 4 := by
      have : t.length + 1 ≤ 2 := by omega
      exact Nat.pow_le_pow_left this 2
    have hm_le : 200 * (t.length + 1) ^ 2 * (m + 1) ^ 2 ≤ 800 * (m + 1) ^ 4 := by
      have h24 : (m + 1) ^ 2 ≤ (m + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos m) (by decide)
      calc 200 * (t.length + 1) ^ 2 * (m + 1) ^ 2 ≤ 200 * 4 * (m + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 200 ht_sq)
        _ = 800 * (m + 1) ^ 2 := by rw [Nat.mul_assoc]
        _ ≤ 800 * (m + 1) ^ 4 := Nat.mul_le_mul_left 800 h24
    have hget : Cs[m] = wordListMatchCircuit m t := by
      simp only [Cs, List.getElem_map, List.getElem_range]
      rfl
    rw [hget]
    exact Nat.le_trans hc hm_le
  have henc := encodeCircuitPacket_length_le hlen hsize
  have h1603 : 1603 * (M + 1) ^ 5 ≤ 1606 * (M + 1) ^ 5 :=
    Nat.mul_le_mul_right _ (by decide)
  exact Nat.le_trans henc h1603

theorem spoofOnePacket_agrees (M : Nat) (f_raw : Word) (hf : f_raw.length ≤ M) :
    queryCircuitTable (packetCircuits (spoofOnePacket M f_raw)) f_raw = satWord f_raw := by
  set Cs := (List.range (M + 1)).map fun l =>
    wordListMatchCircuit l (if l = f_raw.length ∧ satWord f_raw = true then [f_raw] else [])
  have hwf : ∀ C ∈ Cs, C.WellFormed := by
    intro C hC; simp only [Cs, List.mem_map, List.mem_range] at hC
    obtain ⟨k, _, rfl⟩ := hC
    refine wordListMatchCircuit_wellFormed k _ fun w hw => ?_
    split at hw
    next h => simp only [List.mem_singleton] at hw; subst hw; exact h.1.symm
    next => simp only [List.not_mem_nil] at hw
  rw [spoofOnePacket, queryCircuitTable, packetCircuits_encodeCircuitPacket hwf]
  have hlt : f_raw.length < Cs.length := by
    simp only [Cs, List.length_map, List.length_range]; omega
  simp only [Cs, List.getElem?_eq_getElem hlt, List.getElem_map, List.getElem_range]
  rw [wordListMatchCircuit_evalPure f_raw.length _ (fun w hw => by
      split at hw
      next => simp only [List.mem_singleton] at hw; subst hw; rfl
      next => simp only [List.not_mem_nil] at hw) rfl]
  cases satWord f_raw <;>
    simp only [Bool.false_eq_true, and_true, and_false, ↓reduceIte, List.mem_singleton,
      List.not_mem_nil, decide_true, decide_false]

theorem spoofPairPacket_length_le (M : Nat) (f_raw : Word) :
    (spoofPairPacket M f_raw).length ≤ 403 * (M + 1) ^ 5 := by
  set targets := match decodeFormula f_raw with
    | some ⟨_, ψ⟩ => if (encodeFormula ψ).length ≤ M ∧ FiniteSearch.sat ψ = true then canonSatTargets ψ else []
    | none => []
  have hlen_t : targets.length ≤ M := by
    cases hd : decodeFormula f_raw with
    | none => simp only [targets, hd, List.length_nil, Nat.zero_le]
    | some p =>
        obtain ⟨k, ψ⟩ := p
        by_cases hc : (encodeFormula ψ).length ≤ M ∧ FiniteSearch.sat ψ = true
        · have hm : k < (encodeFormula ψ).length := by
            simp only [encodeFormula, List.length_append, SATCertificate.unary_length]; omega
          have h1 := (canonSatTargets_spec ψ).1
          simp only [targets, hd, hc, and_self, ↓reduceIte]; omega
        · simp only [targets, hd, hc, ↓reduceIte, List.length_nil, Nat.zero_le]
  set Cs := (List.range (M + 1)).map fun l =>
    wordListMatchCircuit l (targets.filter fun w => decide (w.length = l))
  have hlen : Cs.length = M + 1 := by simp only [Cs, List.length_map, List.length_range]
  have hsize : ∀ m (hm : m < Cs.length), (encode Cs[m]).length ≤ 200 * (M + 1) ^ 4 := by
    intro m hm
    have hm' : m < M + 1 := by simpa only [hlen] using hm
    set t := targets.filter fun w => decide (w.length = m)
    have htl : t.length ≤ M := Nat.le_trans (List.length_filter_le _ _) hlen_t
    have hc := wordListMatchCircuit_length_le m t fun w hw => by
      simp only [t, List.mem_filter, decide_eq_true_eq] at hw; exact hw.2
    have htm : (t.length + 1) ^ 2 ≤ (M + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hmm : (m + 1) ^ 2 ≤ (M + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 200 htm) hmm
    have h24 : 200 * (M + 1) ^ 2 * (M + 1) ^ 2 = 200 * (M + 1) ^ 4 := by
      have hpow4 : (M + 1) ^ 4 = (M + 1) ^ 2 * (M + 1) ^ 2 := by
        rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]
      rw [hpow4, Nat.mul_assoc]
    have hget : Cs[m] = wordListMatchCircuit m t := by
      simp only [Cs, List.getElem_map, List.getElem_range]
      rfl
    rw [hget]
    rw [h24] at hmul
    exact Nat.le_trans hc hmul
  have henc := encodeCircuitPacket_length_le (k := 0) hlen fun m hm => by
    have := hsize m hm; simpa only [Nat.pow_zero, Nat.mul_one] using this
  have h1_5 : 1 ≤ (M + 1) ^ 4 := Nat.one_le_pow 4 (M + 1) (Nat.succ_pos M)
  have hmul5 : (2 * (200 * (M + 1) ^ 4) + 3) * (M + 1) ^ (0 + 1) ≤ 403 * (M + 1) ^ 5 := by
    have hpow5 : (M + 1) ^ 4 * (M + 1) = (M + 1) ^ 5 := (Nat.pow_succ (M + 1) 4).symm
    have hadd : 2 * (200 * (M + 1) ^ 4) + 3 ≤ 403 * (M + 1) ^ 4 := by omega
    have hfin := Nat.mul_le_mul_right (M + 1) hadd
    rw [Nat.mul_assoc, hpow5] at hfin
    simpa only [Nat.zero_add, Nat.pow_one] using hfin
  exact Nat.le_trans henc hmul5

/-- **`F8a = FALSE` (`simultaneous_referee_cannot_adapt_defect`)**:
In any simultaneous game where Skeptic chooses a single formula `(f_raw, z_wit)` (`≤ M`)
without seeing Prover's packet, Prover has a polynomial-size packet `spoofPairPacket M f_raw`
(`≤ 403 * (M + 1) ^ 5`) that defeats `(f_raw, z_wit)` under `checkPacketPair`. -/
theorem simultaneous_referee_cannot_adapt_defect (M : Nat) (f_raw z_wit : Word)
    (_hf : f_raw.length ≤ M) (_hz : z_wit.length ≤ M) :
    (spoofPairPacket M f_raw).length ≤ 403 * (M + 1) ^ 5 ∧
      checkPacketPair M (spoofPairPacket M f_raw) f_raw z_wit = true := by
  refine ⟨spoofPairPacket_length_le M f_raw, ?_⟩
  unfold checkPacketPair
  cases hd : decodeFormula f_raw with
  | none => rfl
  | some p =>
      obtain ⟨k, ψ⟩ := p
      by_cases hlen : (encodeFormula ψ).length ≤ M
      · by_cases hev : ψ.eval (wordAssignment z_wit) = true
        · have hsat : FiniteSearch.sat ψ = true := by
            rw [sat_iff_satisfiable]; exact ⟨wordAssignment z_wit, hev⟩
          set targets := canonSatTargets ψ
          have htargets : ∀ w ∈ targets, satWord w = true := fun w hw => (canonSatTargets_spec ψ).2.1 w hw |>.1
          have hsub : ∀ w ∈ canonSatTargets ψ, w ∈ targets := fun _ hw => hw
          set pcs := packetCircuits (spoofPairPacket M f_raw)
          have hCs : ∀ l < (encodeFormula ψ).length, ∃ C,
              (pcs[l]? = some C) ∧
                C.WellFormed ∧ C.varCount = l ∧
                ∀ z : Word, z.length = l → evalPure C z = decide (z ∈ targets) := by
            intro l hl
            have hlM : l ≤ M := Nat.le_trans (Nat.le_of_lt hl) hlen
            have hsp := packetCircuits_spoof_slice M targets l hlM
            refine ⟨_, ?_, hsp.2⟩
            simp only [pcs, spoofPairPacket, hd, hlen, hsat, targets]
            exact hsp.1
          have hev_out := circuitSelfReduce_of_targets ψ targets pcs
            htargets hsub hCs hsat
          simp only [hev_out, Bool.or_true]
        · have hf : ψ.eval (wordAssignment z_wit) = false := Bool.eq_false_iff.mpr hev
          simp only [hf, Bool.not_false, Bool.or_true, Bool.true_or]
      · simp only [hlen, decide_false, Bool.not_false, Bool.true_or]

private def spoofWitnessGA : Formula 1 := .neg (.var ⟨0, by decide⟩)
private def spoofWitnessGB : Formula 1 := .conj (.neg (.var ⟨0, by decide⟩)) (.neg .falsum)

private theorem spoofWitnessGA_len : (encodeFormula spoofWitnessGA).length = 8 := by decide
private theorem spoofWitnessGB_len : (encodeFormula spoofWitnessGB).length = 14 := by decide

/-- No `spoofPairPacket M f_raw` is universally certified once `M ≥ 14`: Skeptic can always
exhibit a concrete short formula (`spoofWitnessGA` or `spoofWitnessGB`) on which it fails. -/
theorem spoofPairPacket_not_certified {M : Nat} (hM : 14 ≤ M) (f_raw : Word) :
    checkPacketCertifiedBool M (spoofPairPacket M f_raw) = false := by
  have hc : checkPacketPair M (spoofPairPacket M f_raw) (encodeFormula spoofWitnessGA) [false] = false ∨
      checkPacketPair M (spoofPairPacket M f_raw) (encodeFormula spoofWitnessGB) [false] = false := by
    set targets := match decodeFormula f_raw with
      | some ⟨_, ψ⟩ => if (encodeFormula ψ).length ≤ M ∧ FiniteSearch.sat ψ = true then canonSatTargets ψ else []
      | none => []
    have hfilt1 : (targets.filter (fun w => match decodeFormula w with | some ⟨0, _⟩ => true | _ => false)).length ≤ 1 := by
      cases hd : decodeFormula f_raw with
      | none => simp only [targets, hd, List.filter_nil, List.length_nil, Nat.zero_le]
      | some p =>
          obtain ⟨_, ψ⟩ := p
          by_cases hc : (encodeFormula ψ).length ≤ M ∧ FiniteSearch.sat ψ = true
          · simpa only [targets, hd, hc, and_self, ↓reduceIte] using (canonSatTargets_spec ψ).2.2
          · simp only [targets, hd, hc, ↓reduceIte, List.filter_nil, List.length_nil, Nat.zero_le]
    have hqA_len : (encodeFormula (spoofWitnessGA.restrict false)).length = 5 := by decide
    have hqB_len : (encodeFormula (spoofWitnessGB.restrict false)).length = 11 := by decide
    have hq_dec : ∀ g : Formula 1, (match decodeFormula (encodeFormula (g.restrict false)) with
        | some ⟨0, _⟩ => true | _ => false) = true := by
      intro g; rw [decodeFormula_encodeFormula]; rfl
    have hAB_ne : encodeFormula (spoofWitnessGA.restrict false) ≠
        encodeFormula (spoofWitnessGB.restrict false) := by
      intro h; have := congrArg List.length h; rw [hqA_len, hqB_len] at this; omega
    have hnot_both : ¬(encodeFormula (spoofWitnessGA.restrict false) ∈ targets ∧
        encodeFormula (spoofWitnessGB.restrict false) ∈ targets) := by
      rintro ⟨hA, hB⟩
      set filt := targets.filter (fun w => match decodeFormula w with | some ⟨0, _⟩ => true | _ => false)
      have hAf : encodeFormula (spoofWitnessGA.restrict false) ∈ filt :=
        List.mem_filter.mpr ⟨hA, hq_dec spoofWitnessGA⟩
      have hBf : encodeFormula (spoofWitnessGB.restrict false) ∈ filt :=
        List.mem_filter.mpr ⟨hB, hq_dec spoofWitnessGB⟩
      cases hf : filt with
      | nil => rw [hf] at hAf; simp only [List.not_mem_nil] at hAf
      | cons a tl =>
          cases tl with
          | nil =>
              rw [hf, List.mem_singleton] at hAf hBf
              exact hAB_ne (hAf.trans hBf.symm)
          | cons b tl' => rw [hf] at hfilt1; simp only [List.length_cons] at hfilt1; omega
    have check_fail : ∀ (g : Formula 1), (encodeFormula g).length ≤ M →
        g.eval (wordAssignment [false]) = true →
        g.eval (wordAssignment [true]) = false →
        encodeFormula (g.restrict false) ∉ targets →
        checkPacketPair M (spoofPairPacket M f_raw) (encodeFormula g) [false] = false := by
      intro g hgM hg_f hg_t hnot
      have hltM : (encodeFormula (g.restrict false)).length ≤ M :=
        Nat.le_trans (Nat.le_of_lt (encodeFormula_restrict_length_lt g false)) hgM
      have hsp := packetCircuits_spoof_slice M targets (encodeFormula (g.restrict false)).length hltM
      let pcs := packetCircuits (spoofPairPacket M f_raw)
      have hq : queryCircuitTable pcs (encodeFormula (g.restrict false)) = false := by
        have hget : pcs[(encodeFormula (g.restrict false)).length]? =
            some (wordListMatchCircuit (encodeFormula (g.restrict false)).length
              (targets.filter fun w => decide (w.length = (encodeFormula (g.restrict false)).length))) := hsp.1
        simp only [queryCircuitTable, hget]
        rw [hsp.2.2.2 _ rfl, decide_eq_false hnot]
      have hcsr1 : circuitSelfReduce pcs g =
          if queryCircuitTable pcs (encodeFormula (g.restrict false)) = true then
            false :: circuitSelfReduce pcs (g.restrict false)
          else
            true :: circuitSelfReduce pcs (g.restrict true) := by
        conv_lhs => unfold circuitSelfReduce
      have hcsr0 : circuitSelfReduce pcs (g.restrict true) = [] := by
        conv_lhs => unfold circuitSelfReduce
      have hcsr : circuitSelfReduce (packetCircuits (spoofPairPacket M f_raw)) g = [true] := by
        change circuitSelfReduce pcs g = [true]
        rw [hcsr1, hq]
        simp only [Bool.false_eq_true, ↓reduceIte, hcsr0]
      simp only [checkPacketPair, decodeFormula_encodeFormula, hcsr, hgM, hg_f, hg_t,
        decide_true, Bool.not_true, Bool.false_or]
    by_cases hA : encodeFormula (spoofWitnessGA.restrict false) ∈ targets
    · exact Or.inr (check_fail spoofWitnessGB (by rw [spoofWitnessGB_len]; omega) rfl rfl fun hB => hnot_both ⟨hA, hB⟩)
    · exact Or.inl (check_fail spoofWitnessGA (by rw [spoofWitnessGA_len]; omega) rfl rfl hA)
  cases htrue : checkPacketCertifiedBool M (spoofPairPacket M f_raw) with
  | false => rfl
  | true =>
      have hcert := (checkPacketCertifiedBool_eq_true_iff M (spoofPairPacket M f_raw)).mp htrue
      have hhit := fun (g : Formula 1) hg => hcert (encodeFormula g) [false] hg (by simp only [List.length_singleton]; omega)
      rcases hc with hA | hB
      · exact Bool.noConfusion ((hhit _ (by rw [spoofWitnessGA_len]; omega)).symm.trans hA)
      · exact Bool.noConfusion ((hhit _ (by rw [spoofWitnessGB_len]; omega)).symm.trans hB)

end SimultaneitySpoofing

/-! ## Section 3 (`F8b`): Unconditional `S_2^p` Circuit Lower Bound (Cai / Sengupta) + Constructive Analysis -/

section S2PKannanLowerBound

open PNP.OracleCircuit PNP.ConstructiveKarpLipton PNP.KannanTheorem

/-- Distinct `Word`s of equal length are strictly ordered by `wordLexLt` in one direction
(`Classical.choice`-free). -/
theorem wordLexLt_trichotomy_of_length_eq : ∀ {u v : Word},
    u.length = v.length → u ≠ v → wordLexLt u v = true ∨ wordLexLt v u = true
  | [], [], _, hne => False.elim (hne rfl)
  | [], _ :: _, hlen, _ => Nat.noConfusion hlen
  | _ :: _, [], hlen, _ => Nat.noConfusion hlen
  | false :: u, false :: v, hlen, hne => by
      have hlen' : u.length = v.length := Nat.succ.inj (by simpa only [List.length_cons] using hlen)
      exact @wordLexLt_trichotomy_of_length_eq u v hlen' fun h => hne (by rw [h])
  | false :: _, true :: _, _, _ => Or.inl rfl
  | true :: _, false :: _, _, _ => Or.inr rfl
  | true :: u, true :: v, hlen, hne => by
      have hlen' : u.length = v.length := Nat.succ.inj (by simpa only [List.length_cons] using hlen)
      exact @wordLexLt_trichotomy_of_length_eq u v hlen' fun h => hne (by rw [h])

/-- Symmetric 2-table `firstHardTable` duel referee at circuit-size parameter `S`
(Cai `2001` / Sengupta / Russell–Sundaram `1998`). Prover proposes `(T_P, pkt_P)`
evaluating to `true` on `x.take m`, Skeptic proposes `(T_S, pkt_S)` evaluating to
`false` on `x.take m`, and the player with the lexicographically larger table must use
their circuit packet to synthesize a circuit for the smaller table via `synthFormula`. -/
def tableDuelRel (S : Nat) (x u v : Word) : Bool :=
  let m := prefixVarCount S
  match decodePair u with
  | none => false
  | some (T_P, pkt_P) =>
      if !(decide (T_P.length = 2 ^ m) && evalTable m T_P (x.take m)) then false
      else
        match decodePair v with
        | none => true
        | some (T_S, pkt_S) =>
            if !(decide (T_S.length = 2 ^ m) && !(evalTable m T_S (x.take m))) then true
            else if wordLexLt T_P T_S then
              !(synthFormula m S T_P).eval
                (wordAssignment (circuitSelfReduce (packetCircuits pkt_S) (synthFormula m S T_P)))
            else
              (synthFormula m S T_S).eval
                (wordAssignment (circuitSelfReduce (packetCircuits pkt_P) (synthFormula m S T_S)))

private theorem synthFormula_firstHard_eval_false (S : Nat) (pkt : Word) :
    let m := prefixVarCount S
    let T_hard := firstHardTable m S
    (synthFormula m S T_hard).eval
      (wordAssignment (circuitSelfReduce (packetCircuits pkt) (synthFormula m S T_hard))) = false := by
  intro m T_hard
  have hS : S + 1 ≤ 2 ^ m := (prefixVarCount_spec S).1
  have hnotcov : T_hard ∉ coveredTables m S := (firstHardTable_spec hS).2.1
  have hnotsat : ¬FiniteSearch.Satisfiable (synthFormula m S T_hard) := by
    intro hsat
    exact hnotcov ((satisfiable_synthFormula_iff m S T_hard).mp hsat)
  cases hev : (synthFormula m S T_hard).eval
      (wordAssignment (circuitSelfReduce (packetCircuits pkt) (synthFormula m S T_hard))) with
  | false => rfl
  | true => exact False.elim (hnotsat ⟨_, hev⟩)

/-- Master specification of `tableDuelRel` (`Classical.choice`-free): any packet `pkt₀`
that synthesizes valid witnesses for `synthFormula m S T'` on all smaller tables
`T' < firstHardTable m S` provides a winning `S_2^p` move `encodePair (firstHardTable m S) pkt₀`
for whichever player owns the true bit of `evalTable m (firstHardTable m S) (x.take m)`. -/
theorem tableDuelRel_spec_of_complete (S : Nat) (x pkt₀ : Word)
    (hComp : ∀ T' : Word, T'.length = 2 ^ prefixVarCount S →
      wordLexLt T' (firstHardTable (prefixVarCount S) S) = true →
      (synthFormula (prefixVarCount S) S T').eval
        (wordAssignment (circuitSelfReduce (packetCircuits pkt₀) (synthFormula (prefixVarCount S) S T'))) = true) :
    let m := prefixVarCount S
    let T_hard := firstHardTable m S
    let u₀ := encodePair T_hard pkt₀
    (evalTable m T_hard (x.take m) = true → ∀ v : Word, tableDuelRel S x u₀ v = true) ∧
    (evalTable m T_hard (x.take m) = false → ∀ u : Word, tableDuelRel S x u u₀ = false) := by
  intro m T_hard u₀
  have hm_eq : m = prefixVarCount S := rfl
  have hS : S + 1 ≤ 2 ^ m := (prefixVarCount_spec S).1
  have hlen_hard : T_hard.length = 2 ^ m := (firstHardTable_spec hS).1
  constructor
  · intro hev_t v
    dsimp only [tableDuelRel]
    rw [← hm_eq]
    simp only [u₀, decodePair_encodePair, hlen_hard, hev_t, decide_true, Bool.and_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hd : decodePair v with
    | none => rfl
    | some p =>
        obtain ⟨T_S, pkt_S⟩ := p
        by_cases hvalid : T_S.length = 2 ^ m ∧ evalTable m T_S (x.take m) = false
        · have hne : T_hard ≠ T_S := by
            intro heq
            rw [← heq, hev_t] at hvalid
            exact Bool.noConfusion hvalid.2
          simp only [hvalid.1, hvalid.2, decide_true, Bool.not_false, Bool.and_self,
            Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hlt : wordLexLt T_hard T_S with
          | true =>
              simp only [↓reduceIte]
              have hf : (synthFormula m S T_hard).eval
                  (wordAssignment (circuitSelfReduce (packetCircuits pkt_S) (synthFormula m S T_hard))) = false :=
                synthFormula_firstHard_eval_false S pkt_S
              rw [hf]
              rfl
          | false =>
              have hlt' : wordLexLt T_S T_hard = true := by
                rcases wordLexLt_trichotomy_of_length_eq (hlen_hard.trans hvalid.1.symm) hne with h1 | h2
                · rw [h1] at hlt; exact Bool.noConfusion hlt
                · exact h2
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hComp T_S (hm_eq ▸ hvalid.1) (hm_eq ▸ hlt')
        · by_cases hlen_t : T_S.length = 2 ^ m
          · have hev_t : evalTable m T_S (x.take m) = true :=
              Bool.eq_true_of_ne_false fun hf => hvalid ⟨hlen_t, hf⟩
            simp only [hlen_t, decide_true, Bool.true_and, hev_t, Bool.not_true, Bool.not_false, ↓reduceIte]
          · simp only [hlen_t, decide_false, Bool.false_and, Bool.not_false, ↓reduceIte]
  · intro hev_f u
    dsimp only [tableDuelRel]
    rw [← hm_eq]
    cases hd : decodePair u with
    | none => rfl
    | some p =>
        obtain ⟨T_P, pkt_P⟩ := p
        by_cases hvalid : T_P.length = 2 ^ m ∧ evalTable m T_P (x.take m) = true
        · have hne : T_P ≠ T_hard := by
            intro heq
            rw [heq, hev_f] at hvalid
            exact Bool.noConfusion hvalid.2
          simp only [u₀, hvalid.1, hvalid.2, decide_true, Bool.true_and, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, decodePair_encodePair, hlen_hard, hev_f, Bool.not_false]
          cases hlt : wordLexLt T_P T_hard with
          | true =>
              simp only [↓reduceIte]
              rw [hComp T_P (hm_eq ▸ hvalid.1) (hm_eq ▸ hlt)]
              rfl
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact synthFormula_firstHard_eval_false S pkt_P
        · by_cases hlen_t : T_P.length = 2 ^ m
          · have hev_p : evalTable m T_P (x.take m) = false :=
              Bool.eq_false_iff.mpr fun ht => hvalid ⟨hlen_t, ht⟩
            simp only [hlen_t, decide_true, hev_p, Bool.and_false, Bool.not_false, ↓reduceIte]
          · simp only [hlen_t, decide_false, Bool.false_and, Bool.not_false, ↓reduceIte]

private theorem packet_complete_of_slices (S : Nat) (pkt₀ : Word)
    (hCs : ∀ l < synthMaxLen (prefixVarCount S) S,
      ∃ C, (let pcs := packetCircuits pkt₀; pcs[l]?) = some C ∧ ComputesSlice C SATCertificate.satWord l) :
    ∀ T' : Word, T'.length = 2 ^ prefixVarCount S →
      wordLexLt T' (firstHardTable (prefixVarCount S) S) = true →
      (synthFormula (prefixVarCount S) S T').eval
        (wordAssignment (circuitSelfReduce (packetCircuits pkt₀) (synthFormula (prefixVarCount S) S T'))) = true := by
  intro T' hlen hlt
  set m := prefixVarCount S
  have hS : S + 1 ≤ 2 ^ m := (prefixVarCount_spec S).1
  obtain ⟨_, _, pre, _, hwords, hcov⟩ := firstHardTable_spec hS
  have hmem : T' ∈ pre := (mem_prefix_wordsOfLen_iff_wordLexLt hwords hlen).mpr hlt
  have hsat : FiniteSearch.sat (synthFormula m S T') = true :=
    (FiniteSearch.sat_iff_satisfiable _).mpr ((satisfiable_synthFormula_iff m S T').mpr (hcov T' hmem))
  have hM : (SATCertificate.encodeFormula (synthFormula m S T')).length ≤ synthMaxLen m S :=
    encodeFormula_synthFormula_length_le m S T'
  let pcs := packetCircuits pkt₀
  have hCs' : ∀ l < (SATCertificate.encodeFormula (synthFormula m S T')).length,
      ∃ C, pcs[l]? = some C ∧ ComputesSlice C SATCertificate.satWord l :=
    fun l hl => hCs l (Nat.lt_of_lt_of_le hl hM)
  exact circuitSelfReduce_complete pcs (synthFormula m S T') hCs' hsat

private theorem packet_complete_of_certified (S : Nat) (pkt₀ : Word)
    (hCert : checkPacketCertifiedBool (synthMaxLen (prefixVarCount S) S) pkt₀ = true) :
    ∀ T' : Word, T'.length = 2 ^ prefixVarCount S →
      wordLexLt T' (firstHardTable (prefixVarCount S) S) = true →
      (synthFormula (prefixVarCount S) S T').eval
        (wordAssignment (circuitSelfReduce (packetCircuits pkt₀) (synthFormula (prefixVarCount S) S T'))) = true := by
  intro T' hlen hlt
  set m := prefixVarCount S
  set M := synthMaxLen m S
  have hS : S + 1 ≤ 2 ^ m := (prefixVarCount_spec S).1
  obtain ⟨_, _, pre, _, hwords, hcov⟩ := firstHardTable_spec hS
  have hmem : T' ∈ pre := (mem_prefix_wordsOfLen_iff_wordLexLt hwords hlen).mpr hlt
  obtain ⟨a, ha⟩ := (satisfiable_synthFormula_iff m S T').mpr (hcov T' hmem)
  have hf_len : (SATCertificate.encodeFormula (synthFormula m S T')).length ≤ M :=
    encodeFormula_synthFormula_length_le m S T'
  have hz_lt : synthVarCount m S T' < (SATCertificate.encodeFormula (synthFormula m S T')).length := by
    simp only [SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]
    omega
  set z_wit : Word := List.ofFn a
  have hz_len : z_wit.length ≤ M := by
    have hz_eq : z_wit.length = synthVarCount m S T' := List.length_ofFn
    omega
  have hpair := (checkPacketCertifiedBool_eq_true_iff M pkt₀).mp hCert
    (SATCertificate.encodeFormula (synthFormula m S T')) z_wit hf_len hz_len
  unfold checkPacketPair at hpair
  rw [SATCertificate.decodeFormula_encodeFormula] at hpair
  have ha_ev : (synthFormula m S T').eval (wordAssignment z_wit) = true := by
    simpa [z_wit, wordAssignment_ofFn] using ha
  simp only [hf_len, decide_true, Bool.not_true, Bool.false_or, ha_ev] at hpair
  exact hpair

private theorem pow_le_kannan_exp (n k r add1 : Nat) :
    (n + 1) ^ k ≤ (n + 1) ^ (6 * k * (r + 1) + add1) := by
  refine Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_trans ?_ (Nat.le_add_right _ _))
  have h1 : 1 ≤ 6 * (r + 1) := by omega
  have hm := Nat.mul_le_mul_left k h1
  have ha : k * (6 * (r + 1)) = 6 * k * (r + 1) := by simp only [Nat.mul_left_comm, Nat.mul_comm]
  simpa only [Nat.mul_one, ha] using hm

private theorem synthMaxLen_plus_one_le (c k n : Nat) :
    let S := c * (n + 1) ^ k
    let m := prefixVarCount S
    2 * 2 ^ m + 1 ≤ (4 * c + 3) * (n + 1) ^ k ∧
      synthMaxLen m S + 1 ≤ (13000001 * (3 * c + 2) ^ 6) * (n + 1) ^ (6 * k) := by
  intro S m
  have h1n : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
  have hm2 : 2 ^ m ≤ 2 * S + 1 := (prefixVarCount_spec S).2.1
  have h2_b1 : 2 * 2 ^ m + 1 ≤ 4 * S + 3 := by omega
  have h4c3 : 4 * S + 3 ≤ (4 * c + 3) * (n + 1) ^ k := by
    have hexp : (4 * c + 3) * (n + 1) ^ k = 4 * S + 3 * (n + 1) ^ k := by
      simp only [S, Nat.add_mul, Nat.mul_assoc]
    omega
  have hm2' : 2 ^ m ≤ (2 * c + 1) * (n + 1) ^ k := by
    have hexp : (2 * c + 1) * (n + 1) ^ k = 2 * S + 1 * (n + 1) ^ k := by
      simp only [S, Nat.add_mul, Nat.mul_assoc]
    omega
  have hsum : S + 2 ^ m + 1 ≤ (3 * c + 2) * (n + 1) ^ k := by
    have hexp : (3 * c + 2) * (n + 1) ^ k = S + (2 * c + 1) * (n + 1) ^ k + (n + 1) ^ k := by
      simp only [S, Nat.add_mul, Nat.mul_assoc]; omega
    omega
  have hpow6 : (S + 2 ^ m + 1) ^ 6 ≤ (3 * c + 2) ^ 6 * (n + 1) ^ (6 * k) := by
    have hp := Nat.pow_le_pow_left hsum 6
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 6] at hp
    exact hp
  have h1_6k : 1 ≤ (n + 1) ^ (6 * k) := Nat.one_le_pow (6 * k) (n + 1) (Nat.succ_pos n)
  have hM : synthMaxLen m S + 1 ≤ (13000001 * (3 * c + 2) ^ 6) * (n + 1) ^ (6 * k) := by
    unfold synthMaxLen
    have hmul : 13000000 * (S + 2 ^ m + 1) ^ 6 ≤ 13000000 * ((3 * c + 2) ^ 6 * (n + 1) ^ (6 * k)) :=
      Nat.mul_le_mul_left 13000000 hpow6
    have hexp : (13000001 * (3 * c + 2) ^ 6) * (n + 1) ^ (6 * k) =
        13000000 * ((3 * c + 2) ^ 6 * (n + 1) ^ (6 * k)) + (3 * c + 2) ^ 6 * (n + 1) ^ (6 * k) := by
      rw [Nat.mul_assoc]
      rw [show (13000001 : Nat) = 13000000 + 1 from rfl, Nat.add_mul, Nat.one_mul]
    have h1_3c : 1 ≤ (3 * c + 2) ^ 6 * (n + 1) ^ (6 * k) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) h1_6k
    omega
  exact ⟨Nat.le_trans h2_b1 h4c3, hM⟩

/-- **Karp–Lipton / Cai–Sengupta Collapse (`kannanHardLang` into `S_2^p`, `[propext, Quot.sound]`)**:
if `SATCertificate.satWord ∈ P/poly`, then `kannanHardLang c k ∈ InPolyS2P` for all `c, k : Nat`. -/
theorem kannanHardLang_inPolyS2P_of_inPPoly_satWord (c k : Nat)
    (h_sat : InPPoly SATCertificate.satWord) :
    InPolyS2P (kannanHardLang c k) := by
  obtain ⟨c_s, k_s, h_slices⟩ := h_sat
  let A := 13000001 * (3 * c + 2) ^ 6
  let C_wit := (4 * c + 3) + (2 * c_s + 3) * A ^ (k_s + 1)
  let K_wit := 6 * k * (k_s + 1)
  refine ⟨fun x u v => tableDuelRel (c * (x.length + 1) ^ k) x u v, C_wit, K_wit, C_wit, K_wit, ?_⟩
  intro x
  set n := x.length
  set S := c * (n + 1) ^ k
  set m := prefixVarCount S
  set M := synthMaxLen m S
  obtain ⟨Cs, hCs_len, hCs_prop⟩ := ConstructiveKarpLipton.finite_choice_list (M + 1) fun l _ => h_slices l
  have hwf_all : ∀ C ∈ Cs, C.WellFormed := by
    intro C hC
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
    exact (hCs_prop i hi).2.1
  let pkt₀ := encodeCircuitPacket Cs
  have hpkt_cs : packetCircuits pkt₀ = Cs := packetCircuits_encodeCircuitPacket hwf_all
  have hpkt_len : pkt₀.length ≤ (2 * c_s + 3) * (M + 1) ^ (k_s + 1) :=
    encodeCircuitPacket_length_le hCs_len fun l hl => (hCs_prop l hl).1
  have hComp := packet_complete_of_slices S pkt₀ fun l hl => by
    have hM_def : M = synthMaxLen (prefixVarCount S) S := rfl
    have hlt : l < Cs.length := by rw [hCs_len, hM_def]; exact Nat.lt_succ_of_lt hl
    refine ⟨Cs[l], ?_, (hCs_prop l hlt).2⟩
    dsimp only
    rw [hpkt_cs, List.getElem?_eq_getElem hlt]
  have hspec := tableDuelRel_spec_of_complete S x pkt₀ hComp
  set T_hard := firstHardTable m S
  have hS : S + 1 ≤ 2 ^ m := (prefixVarCount_spec S).1
  have hT_len : T_hard.length = 2 ^ m := (firstHardTable_spec hS).1
  obtain ⟨h2m, hM_le⟩ := synthMaxLen_plus_one_le c k n
  have hm_def : m = prefixVarCount S := rfl
  have hM_def : M = synthMaxLen (prefixVarCount S) S := rfl
  rw [← hm_def] at h2m
  rw [← hM_def] at hM_le
  have hMk : (M + 1) ^ (k_s + 1) ≤ A ^ (k_s + 1) * (n + 1) ^ K_wit := by
    have hp := Nat.pow_le_pow_left hM_le (k_s + 1)
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    exact hp
  have hnk : (n + 1) ^ k ≤ (n + 1) ^ K_wit := pow_le_kannan_exp n k k_s 0
  have hu_len : (encodePair T_hard pkt₀).length ≤ C_wit * (n + 1) ^ K_wit := by
    rw [encodePair_length, hT_len]
    have hp1 : (4 * c + 3) * (n + 1) ^ k ≤ (4 * c + 3) * (n + 1) ^ K_wit :=
      Nat.mul_le_mul_left _ hnk
    have hp2 : (2 * c_s + 3) * (M + 1) ^ (k_s + 1) ≤ ((2 * c_s + 3) * A ^ (k_s + 1)) * (n + 1) ^ K_wit := by
      have hm := Nat.mul_le_mul_left (2 * c_s + 3) hMk
      rwa [← Nat.mul_assoc] at hm
    have hexp : C_wit * (n + 1) ^ K_wit =
        (4 * c + 3) * (n + 1) ^ K_wit + ((2 * c_s + 3) * A ^ (k_s + 1)) * (n + 1) ^ K_wit := by
      dsimp only [C_wit]; rw [Nat.add_mul]
    omega
  have hlang : kannanHardLang c k x = evalTable m T_hard (x.take m) := rfl
  rw [hlang]
  exact ⟨fun ht => ⟨encodePair T_hard pkt₀, hu_len, fun v _ => hspec.1 ht v⟩,
    fun hf => ⟨encodePair T_hard pkt₀, hu_len, fun u _ => hspec.2 hf u⟩⟩

/-- **A.e. `S_2^p` Hardness Branch**: whenever `SATCertificate.satWord ∈ P/poly`,
`kannanHardLang c k ∈ InPolyS2P` and fails `SIZE(c * (n + 1)^k)` almost everywhere (`n ≥ 2^(c+k+5)`). -/
theorem s2p_kannan_ae_if_satWord_poly (c k : Nat) (h_sat : InPPoly SATCertificate.satWord) :
    InPolyS2P (kannanHardLang c k) ∧
      ∀ n : Nat, 2 ^ (c + k + 5) ≤ n → ¬HasCircuitOfBitSize (kannanHardLang c k) n (c * (n + 1) ^ k) :=
  ⟨kannanHardLang_inPolyS2P_of_inPPoly_satWord c k h_sat, fun _ hn => kannanHardLang_not_size_ae c k hn⟩

/-- **Unconditional `S_2^p` Kannan Circuit Lower Bound (Cai `2001` / Sengupta)**:
for all `c, k : Nat`, there exists `L ∈ InPolyS2P` outside `SIZE(c * (n + 1)^k)` infinitely often
(using `Classical.em (InPPoly SATCertificate.satWord)` only at the branch split). -/
theorem s2p_kannan_circuit_lower_bound (c k : Nat) :
    ∃ L : Word → Bool, InPolyS2P L ∧
      ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ ¬HasCircuitOfBitSize L n (c * (n + 1) ^ k) := by
  by_cases h_sat : InPPoly SATCertificate.satWord
  · refine ⟨kannanHardLang c k, kannanHardLang_inPolyS2P_of_inPPoly_satWord c k h_sat, fun N₀ => ?_⟩
    exact ⟨max N₀ (2 ^ (c + k + 5)), Nat.le_max_left _ _,
      kannanHardLang_not_size_ae c k (Nat.le_max_right _ _)⟩
  · refine ⟨SATCertificate.satWord, satWord_inPolyS2P, fun N₀ => ?_⟩
    by_cases hwin : ∀ n : Nat, N₀ ≤ n → HasCircuitOfBitSize SATCertificate.satWord n (c * (n + 1) ^ k)
    · exact False.elim (h_sat (eventually_size_implies_inPPoly (fun n hn => hwin n hn)))
    · have hne : ∃ n, N₀ ≤ n ∧ ¬HasCircuitOfBitSize SATCertificate.satWord n (c * (n + 1) ^ k) := by
        exact Classical.not_forall.mp hwin |> fun ⟨n, hn⟩ =>
          ⟨n, (Classical.not_imp.mp hn).1, (Classical.not_imp.mp hn).2⟩
      exact hne

/-! ### Constructive Analysis of `patchBound` & Exact 1-Bit Advice Frontier (`Node F9`) -/

/-- Target hard input length `max N₀ (2^(c+k+5))` for constructive window diagonalization. -/
def windowTargetLen (c k N₀ : Nat) : Nat := max N₀ (2 ^ (c + k + 5))

/-- Fixed-size-parameter table language used on finite constructive windows. -/
def fixedTableDuelLang (S : Nat) (x : Word) : Bool :=
  let m := prefixVarCount S
  evalTable m (firstHardTable m S) (x.take m)

theorem fixedTableDuelLang_not_size (c k N₀ : Nat) :
    let n₀ := windowTargetLen c k N₀
    ¬HasCircuitOfBitSize (fixedTableDuelLang (c * (n₀ + 1) ^ k)) n₀ (c * (n₀ + 1) ^ k) := by
  intro n₀ ⟨C, hsz, hwf, hvc, hev⟩
  have hnot := kannanHardLang_not_size_ae c k (Nat.le_max_right N₀ (2 ^ (c + k + 5)))
  apply hnot
  refine ⟨C, hsz, hwf, hvc, fun z hz => ?_⟩
  have h1 := hev z hz
  dsimp only [fixedTableDuelLang, n₀, windowTargetLen] at h1
  simpa only [kannanHardLang, hz] using h1

private theorem fixedTableDuelLang_inPolyS2P_of_slices (S : Nat) (pkt₀ : Word)
    (hCs : ∀ l < synthMaxLen (prefixVarCount S) S,
      ∃ C, (let pcs := packetCircuits pkt₀; pcs[l]?) = some C ∧ ComputesSlice C SATCertificate.satWord l) :
    InPolyS2P (fixedTableDuelLang S) := by
  have hComp := packet_complete_of_slices S pkt₀ hCs
  set m := prefixVarCount S
  set T_hard := firstHardTable m S
  set B := (encodePair T_hard pkt₀).length
  refine ⟨fun x u v => tableDuelRel S x u v, B, 0, B, 0, fun x => ?_⟩
  have hspec := tableDuelRel_spec_of_complete S x pkt₀ hComp
  have hB : (encodePair T_hard pkt₀).length ≤ B * (x.length + 1) ^ 0 := by
    rw [Nat.pow_zero, Nat.mul_one]
  exact ⟨fun ht => ⟨encodePair T_hard pkt₀, hB, fun v _ => hspec.1 ht v⟩,
    fun hf => ⟨encodePair T_hard pkt₀, hB, fun u _ => hspec.2 hf u⟩⟩

private def findFailSlice (P : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | l :: ls => if P l then some l else findFailSlice P ls

private theorem findFailSlice_eq_some {P : Nat → Bool} : ∀ {ls : List Nat} {l : Nat},
    findFailSlice P ls = some l → l ∈ ls ∧ P l = true
  | [], _, h => by cases h
  | a :: ls, l, h => by
      simp only [findFailSlice] at h
      cases hPa : P a with
      | true =>
          rw [hPa] at h
          simp only [↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨List.mem_cons.mpr (Or.inl rfl), hPa⟩
      | false =>
          rw [hPa] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨hmem, hPl⟩ := findFailSlice_eq_some h
          exact ⟨List.mem_cons.mpr (Or.inr hmem), hPl⟩

private theorem findFailSlice_eq_none {P : Nat → Bool} : ∀ {ls : List Nat},
    findFailSlice P ls = none → ∀ l ∈ ls, P l = false
  | [], _ => fun _ hl => by cases hl
  | a :: ls, h => by
      simp only [findFailSlice] at h
      cases hPa : P a with
      | true => rw [hPa] at h; cases h
      | false =>
          rw [hPa] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          intro l hl
          simp only [List.mem_cons] at hl
          rcases hl with rfl | hl
          · exact hPa
          · exact findFailSlice_eq_none h l hl

/-- Computable search for a `SATCertificate.satWord` circuit-size counterexample in `[N₀, M₀)`. -/
def satWindowCounterexample? (c k N₀ : Nat) : Option Nat :=
  let n₀ := windowTargetLen c k N₀
  let S₀ := c * (n₀ + 1) ^ k
  let M₀ := synthMaxLen (prefixVarCount S₀) S₀
  findFailSlice (fun l => decide (N₀ ≤ l) && !hasCircuitBool SATCertificate.satWord l (c * (l + 1) ^ k))
    (List.range M₀)

/-- **Constructive Finite-Window `S_2^p` Dichotomy (zero `LEM`)**:
for every `c, k, N₀ : Nat`, without `Classical.em`, `satWindowCounterexample?` computably
resolves to either a slice `n ≥ N₀` beating `satWord`, or we constructively assemble exact
`wordListMatchCircuit` circuits below `N₀` and `hasCircuitBool` circuits in `[N₀, M₀)` into a
concrete packet witnessing `InPolyS2P (fixedTableDuelLang S₀)` with
`¬HasCircuitOfBitSize (fixedTableDuelLang S₀) n₀ S₀`. -/
theorem constructive_s2p_finite_window_dichotomy (c k N₀ : Nat) :
    ∃ L : Word → Bool, ∃ n : Nat,
      N₀ ≤ n ∧ InPolyS2P L ∧ ¬HasCircuitOfBitSize L n (c * (n + 1) ^ k) := by
  let n₀ := windowTargetLen c k N₀
  let S₀ := c * (n₀ + 1) ^ k
  let m₀ := prefixVarCount S₀
  let M₀ := synthMaxLen m₀ S₀
  cases hce : satWindowCounterexample? c k N₀ with
  | some l =>
      obtain ⟨_, hcond⟩ := findFailSlice_eq_some hce
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hcond
      refine ⟨SATCertificate.satWord, l, hcond.1, satWord_inPolyS2P, ?_⟩
      intro hhas
      have ht := (hasCircuitBool_eq_true_iff SATCertificate.satWord l (c * (l + 1) ^ k)).mpr hhas
      rw [ht] at hcond
      exact Bool.noConfusion hcond.2
  | none =>
      have hnone := findFailSlice_eq_none hce
      have h_all_sat : ∀ l < M₀, ∃ C, ComputesSlice C SATCertificate.satWord l := by
        intro l hl
        by_cases hN : N₀ ≤ l
        · have hf := hnone l (List.mem_range.mpr hl)
          simp only [hN, decide_true, Bool.true_and, Bool.not_eq_false'] at hf
          obtain ⟨C, _, hcs⟩ := (hasCircuitBool_eq_true_iff SATCertificate.satWord l (c * (l + 1) ^ k)).mp hf
          exact ⟨C, hcs⟩
        · let targets_l := (wordsOfLen l).filter SATCertificate.satWord
          have ht_l : ∀ w ∈ targets_l, w.length = l := by
            intro w hw
            simp only [targets_l, List.mem_filter] at hw
            exact (mem_wordsOfLen_iff l w).mp hw.1
          refine ⟨wordListMatchCircuit l targets_l,
            wordListMatchCircuit_wellFormed l targets_l ht_l, rfl, fun z hz => ?_⟩
          rw [wordListMatchCircuit_evalPure l targets_l ht_l hz]
          simp only [targets_l, List.mem_filter, (mem_wordsOfLen_iff l z).mpr hz, true_and]
          cases SATCertificate.satWord z <;> rfl
      obtain ⟨Cs, hCs_len, hCs_prop⟩ :=
        ConstructiveKarpLipton.finite_choice_list M₀ fun l hl => h_all_sat l hl
      have hwf_all : ∀ C ∈ Cs, C.WellFormed := by
        intro C hC
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
        exact (hCs_prop i hi).1
      let pkt₀ := encodeCircuitPacket Cs
      have hpkt_cs : packetCircuits pkt₀ = Cs := packetCircuits_encodeCircuitPacket hwf_all
      have hS2P : InPolyS2P (fixedTableDuelLang S₀) :=
        fixedTableDuelLang_inPolyS2P_of_slices S₀ pkt₀ fun l hl => by
          have hM_def : M₀ = synthMaxLen (prefixVarCount S₀) S₀ := rfl
          have hlt : l < Cs.length := by rw [hCs_len, hM_def]; exact hl
          exact ⟨Cs[l], by dsimp only; rw [hpkt_cs, List.getElem?_eq_getElem hlt], hCs_prop l hlt⟩
      exact ⟨fixedTableDuelLang S₀, n₀, Nat.le_max_left N₀ _, hS2P,
        fixedTableDuelLang_not_size c k N₀⟩

/-- Dropping packet completeness allows a valid smaller Skeptic countertable `(T_S, pkt_S)`
to defeat any Prover packet `pkt_P` that fails `synthFormula` on `T_S`. -/
theorem tableDuelRel_loses_against_smaller_defect (S : Nat) (x T_P pkt_P T_S pkt_S : Word)
    (hTP_len : T_P.length = 2 ^ prefixVarCount S) (hTP_ev : evalTable (prefixVarCount S) T_P (x.take (prefixVarCount S)) = true)
    (hTS_len : T_S.length = 2 ^ prefixVarCount S) (hTS_ev : evalTable (prefixVarCount S) T_S (x.take (prefixVarCount S)) = false)
    (hlt : wordLexLt T_S T_P = true)
    (hfail : (synthFormula (prefixVarCount S) S T_S).eval
      (wordAssignment (circuitSelfReduce (packetCircuits pkt_P) (synthFormula (prefixVarCount S) S T_S))) = false) :
    tableDuelRel S x (encodePair T_P pkt_P) (encodePair T_S pkt_S) = false := by
  have hne : T_P ≠ T_S := by
    intro heq; rw [heq, hTS_ev] at hTP_ev; exact Bool.noConfusion hTP_ev
  have hnot_lt : wordLexLt T_P T_S = false := by
    cases h : wordLexLt T_P T_S with
    | false => rfl
    | true =>
        have hasym := wordLexLt_asymm h
        rw [hasym] at hlt
        exact Bool.noConfusion hlt
  unfold tableDuelRel
  simp only [decodePair_encodePair, hTP_len, hTP_ev, hTS_len, hTS_ev, decide_true, Bool.and_true,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, hnot_lt, hfail]

/-- `S_2^p` with 1 bit of computable/length-indexed advice `a : Nat → Bool` (`S_2^p / 1`). -/
def InPolyS2P_Advice1 (L : Word → Bool) : Prop :=
  ∃ (R : Bool → Word → Word → Word → Bool) (a : Nat → Bool) (c₁ k₁ c₂ k₂ : Nat),
    ∀ x : Word,
      (L x = true →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ → R (a x.length) x u v = true) ∧
      (L x = false →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
          ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ → R (a x.length) x u v = false)

/-- Bounded computable search checking whether a certified SAT packet of length `≤ B_pkt` exists. -/
def hasCertifiedPacketBool (M B_pkt : Nat) : Bool :=
  (wordsUpTo B_pkt).any (checkPacketCertifiedBool M)

theorem hasCertifiedPacketBool_eq_true_iff (M B_pkt : Nat) :
    hasCertifiedPacketBool M B_pkt = true ↔
      ∃ pkt : Word, pkt.length ≤ B_pkt ∧ checkPacketCertifiedBool M pkt = true := by
  simp only [hasCertifiedPacketBool, List.any_eq_true, mem_wordsUpTo_iff]

/-- Exact computable 1-bit advice (`Node F9` transition bit) for `singleKannanLang c k` at
input length `n`: `true` iff `n ≥ 1`, `prefixVarCount S ≤ n - 1`, and a `checkPacketCertifiedBool`
packet exists within `singleKannanPktBudget c k n`. -/
def singleKannanAdviceBit (c k : Nat) : Nat → Bool
  | 0 => false
  | m_y + 1 =>
      let S := c * (m_y + 1 + 1) ^ k
      let m := prefixVarCount S
      let M := synthMaxLen m S
      decide (m ≤ m_y) && hasCertifiedPacketBool M (singleKannanPktBudget c k (m_y + 1))

/-- 1-bit-advised symmetric referee for `KannanTheorem.singleKannanLang c k`. -/
def singleKannanAdviceDuelRel (c k : Nat) (a : Bool) (x u v : Word) : Bool :=
  match x with
  | [] => false
  | false :: y => satDirectRel y u v
  | true :: y =>
      if a then tableDuelRel (c * (y.length + 1 + 1) ^ k) y u v
      else false

/-- Exact characterization of the `Node F9` 1-bit advice threshold (`[propext, Quot.sound]`):
when `singleKannanAdviceBit` is `false`, `singleKannanLang c k (true :: y) = false`; when `true`,
it agrees exactly with `evalTable m (firstHardTable m S) (y.take m)` via an explicit certified packet. -/
theorem singleKannanAdviceBit_threshold_spec (c k : Nat) (y : Word) :
    (singleKannanAdviceBit c k (y.length + 1) = false →
      singleKannanLang c k (true :: y) = false) ∧
    (singleKannanAdviceBit c k (y.length + 1) = true →
      have S := c * (y.length + 1 + 1) ^ k
      have m := prefixVarCount S
      m ≤ y.length ∧
        (∃ pkt₀ : Word, pkt₀.length ≤ singleKannanPktBudget c k (y.length + 1) ∧
          checkPacketCertifiedBool (synthMaxLen m S) pkt₀ = true) ∧
        singleKannanLang c k (true :: y) = evalTable m (firstHardTable m S) (y.take m)) := by
  constructor
  · intro ha_f
    cases hsk : singleKannanLang c k (true :: y) with
    | false => rfl
    | true =>
        unfold singleKannanLang at hsk
        rw [singleKannanTrueBranch_iff] at hsk
        obtain ⟨hm, _, pkt, _, hpkt_len, _, hpairs, _, _⟩ := hsk
        have hcert := (checkPacketCertifiedBool_eq_true_iff _ pkt).mpr hpairs
        have hhas : hasCertifiedPacketBool _ (singleKannanPktBudget c k (y.length + 1)) = true :=
          (hasCertifiedPacketBool_eq_true_iff _ _).mpr ⟨pkt, hpkt_len, hcert⟩
        have ha_t : singleKannanAdviceBit c k (y.length + 1) = true := by
          simp only [singleKannanAdviceBit, hm, decide_true, hhas, Bool.and_true]
        rw [ha_t] at ha_f
        exact Bool.noConfusion ha_f
  · intro ha_t
    simp only [singleKannanAdviceBit, Bool.and_eq_true, decide_eq_true_eq,
      hasCertifiedPacketBool_eq_true_iff] at ha_t
    obtain ⟨hm, pkt₀, hpkt_len, hcert⟩ := ha_t
    refine ⟨hm, ⟨pkt₀, hpkt_len, hcert⟩, ?_⟩
    exact singleKannanLang_true_eq_of_certified hm hpkt_len
      ((checkPacketCertifiedBool_eq_true_iff _ pkt₀).mp hcert)

/-- **`singleKannanLang c k ∈ S_2^p / 1` (zero `LEM`)**:
Kannan's constructive single language from `KannanTheorem.lean` lies unconditionally in `S_2^p`
augmented with the single computable advice bit `singleKannanAdviceBit c k x.length`
(using only upstream `SATCertificate.decodeFormula_encodeFormula` inside certification extraction). -/
theorem singleKannanLang_inPolyS2P_Advice1 (c k : Nat) :
    InPolyS2P_Advice1 (singleKannanLang c k) := by
  let A := 13000001 * (3 * c + 2) ^ 6
  let C_sk := (4 * c + 3) + 3 * A ^ (k + 1)
  let K_sk := 6 * k * (k + 1) + 1
  refine ⟨singleKannanAdviceDuelRel c k, singleKannanAdviceBit c k, C_sk, K_sk, C_sk, K_sk, ?_⟩
  intro x
  have hC_pos : 1 ≤ C_sk := by omega
  have hlen_bnd : x.length ≤ C_sk * (x.length + 1) ^ K_sk := by
    have h1pow : 1 ≤ (x.length + 1) ^ (6 * k * (k + 1)) :=
      Nat.one_le_pow _ (x.length + 1) (Nat.succ_pos x.length)
    have hpow_ge : x.length + 1 ≤ (x.length + 1) ^ K_sk := by
      have hsucc : (x.length + 1) ^ K_sk = (x.length + 1) ^ (6 * k * (k + 1)) * (x.length + 1) :=
        Nat.pow_succ _ _
      have hm := Nat.mul_le_mul_right (x.length + 1) h1pow
      simpa only [Nat.one_mul, ← hsucc] using hm
    have hmul := Nat.mul_le_mul hC_pos hpow_ge
    exact Nat.le_trans (Nat.le_succ _) (by simpa only [Nat.one_mul] using hmul)
  cases x with
  | nil =>
      refine ⟨fun h => False.elim (Bool.noConfusion h), fun _ => ⟨[], Nat.zero_le _, fun _ _ => rfl⟩⟩
  | cons b y =>
      cases b with
      | false =>
          have hspec := satDirectRel_spec y
          constructor
          · intro ht
            obtain ⟨u, hu, hall⟩ := hspec.1 ht
            exact ⟨u, Nat.le_trans hu (Nat.le_trans (Nat.le_succ y.length) hlen_bnd),
              fun v _ => hall v⟩
          · intro hf
            obtain ⟨v, hv, hall⟩ := hspec.2 hf
            exact ⟨v, Nat.le_trans hv (Nat.zero_le _),
              fun u _ => hall u⟩
      | true =>
          have hthresh := singleKannanAdviceBit_threshold_spec c k y
          have hlen_y1 : (true :: y).length = y.length + 1 := rfl
          cases ha : singleKannanAdviceBit c k (y.length + 1) with
          | false =>
              have hl : singleKannanLang c k (true :: y) = false := hthresh.1 ha
              refine ⟨fun ht => by rw [hl] at ht; exact False.elim (Bool.noConfusion ht),
                fun _ => ⟨[], Nat.zero_le _, fun u _ => by simp only [singleKannanAdviceDuelRel, Bool.false_eq_true, ↓reduceIte]⟩⟩
          | true =>
              obtain ⟨_, ⟨pkt₀, hpkt_len, hcert⟩, hl_eq⟩ := hthresh.2 ha
              set n := y.length + 1
              set S := c * (n + 1) ^ k
              set m := prefixVarCount S
              have hComp := packet_complete_of_certified S pkt₀ hcert
              have hspec := tableDuelRel_spec_of_complete S y pkt₀ hComp
              set T_hard := firstHardTable m S
              have hT_len : T_hard.length = 2 ^ m := (firstHardTable_spec (prefixVarCount_spec S).1).1
              obtain ⟨h2m, hM_le⟩ := synthMaxLen_plus_one_le c k n
              have hm_def : m = prefixVarCount S := rfl
              rw [← hm_def] at h2m hM_le
              have hMk : (synthMaxLen m S + 1) ^ (k + 1) ≤ A ^ (k + 1) * (n + 1) ^ (6 * k * (k + 1)) := by
                have hp := Nat.pow_le_pow_left hM_le (k + 1)
                rw [Nat.mul_pow, ← Nat.pow_mul] at hp
                exact hp
              have hn3 : n + 3 ≤ 3 * (n + 1) := by omega
              have hBpkt : singleKannanPktBudget c k n ≤ 3 * A ^ (k + 1) * (n + 1) ^ K_sk := by
                unfold singleKannanPktBudget
                change (n + 3) * (synthMaxLen m S + 1) ^ (k + 1) ≤ _
                have hm := Nat.mul_le_mul hn3 hMk
                have hrhs : 3 * (n + 1) * (A ^ (k + 1) * (n + 1) ^ (6 * k * (k + 1))) =
                    3 * A ^ (k + 1) * (n + 1) ^ K_sk := by
                  have hpow : (n + 1) * (n + 1) ^ (6 * k * (k + 1)) = (n + 1) ^ K_sk := by
                    dsimp only [K_sk]; rw [Nat.pow_succ, Nat.mul_comm]
                  simp only [← hpow, Nat.mul_assoc, Nat.mul_left_comm]
                exact Nat.le_trans hm (Nat.le_of_eq hrhs)
              have hnk : (n + 1) ^ k ≤ (n + 1) ^ K_sk := pow_le_kannan_exp n k k 1
              have hu_len : (encodePair T_hard pkt₀).length ≤ C_sk * (n + 1) ^ K_sk := by
                rw [encodePair_length, hT_len]
                have hp1 : (4 * c + 3) * (n + 1) ^ k ≤ (4 * c + 3) * (n + 1) ^ K_sk :=
                  Nat.mul_le_mul_left _ hnk
                have hpkt' : pkt₀.length ≤ singleKannanPktBudget c k n := hpkt_len
                have hexp : C_sk * (n + 1) ^ K_sk =
                    (4 * c + 3) * (n + 1) ^ K_sk + 3 * A ^ (k + 1) * (n + 1) ^ K_sk := by
                  dsimp only [C_sk]; rw [Nat.add_mul, Nat.mul_assoc]
                omega
              rw [hl_eq]
              change (evalTable m T_hard (y.take m) = true → _) ∧
                (evalTable m T_hard (y.take m) = false → _)
              refine ⟨fun ht => ⟨encodePair T_hard pkt₀, by rw [hlen_y1]; exact hu_len,
                  fun v _ => by simp only [singleKannanAdviceDuelRel, ↓reduceIte]; exact hspec.1 ht v⟩,
                fun hf => ⟨encodePair T_hard pkt₀, by rw [hlen_y1]; exact hu_len,
                  fun u _ => by simp only [singleKannanAdviceDuelRel, ↓reduceIte]; exact hspec.2 hf u⟩⟩

/-- **Constructive Single-Language `S_2^p / 1` Kannan Lower Bound (zero `LEM`)**:
combines `singleKannanLang_inPolyS2P_Advice1` with `KannanTheorem.constructive_single_kannan_io_theorem`,
showing that `Node F8` brings the constructive i.o. lower bound down to `S_2^p` modulo the single
computable advice bit `singleKannanAdviceBit` (isolating `Node F9`'s exact 1-bit frontier). -/
theorem constructive_single_s2p_advice1_kannan_theorem (c k : Nat) :
    InPolyS2P_Advice1 (singleKannanLang c k) ∧
      ∀ N₀ : Nat,
        have n := constructiveKannanIoWitness c k N₀
        N₀ ≤ n ∧ n ≤ kannanWindowTop c k N₀ ∧
          ¬HasCircuitOfBitSize (singleKannanLang c k) n (c * (n + 1) ^ k) :=
  ⟨singleKannanLang_inPolyS2P_Advice1 c k, (constructive_single_kannan_io_theorem c k).2⟩

end S2PKannanLowerBound

