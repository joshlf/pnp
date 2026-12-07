import PNP.ElementaryLinearLogicComplete
import PNP.HeytingFPBinaryBridge

/-!
# `ELL2` Soundness Infrastructure: Elementary Clock Padding & `CorePolyTimeFn` Token Primitives

This module develops the machine-level infrastructure needed for `ELL2` soundness
(`ELLComputable → BMElementaryFn`) on physical 3-symbol `BinaryMachine` transducers:

1. **Clock Padding & Bridge (`SoundnessClockBridge`):**
   Constructs `padElemSProg` in `SProg 5`, transforming input `x` into
   `pairWord x (List.replicate (iterExp d (|x| + S)) true)` in `≤ iterExp (d + 1) (|x| + S + d + 20)`
   steps and space, and provides `bmElementaryFn_of_sprog_chain_bm` to compose any `SProg`
   clock-padder with a `BMTransducerWitness`.
2. **Bounded Word-List & Unary Primitives (`CorePolyTimeFn`):**
   Provides polynomial-time list/arithmetic combinators (`encList`, `capLen`, `foldWordList`,
   `revWordList`, `unaryAdd`, `unarySub`, `unaryLe`, `listGetD`) for linear AST streaming.
3. **Prefix Token Codec & One-Pass Term Operations (`ELLTok`, `encTokens`, `shiftW`, `substLinGenW`):**
   Encodes well-typed `ELLTerm`s into flat prefix bitstreams and verifies polynomial-time
   capture-safe linear renaming, bang renaming, linear multi-substitution, and depth-aware
   exponential substitution (`substBang0W`).

Credit note: Standard Linear Logic formalizations such as Olivier Laurent's Coq `Yalla` library
do not formalize Girard / Danos–Joinet stratified `ELL` normalization or `BinaryMachine`
computational equivalence.
-/

namespace PNP.ElementaryLinearLogic

open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge

/-! ### Part 1: Elementary Clock Padding & `SProg` Composition (`SoundnessClockBridge`) -/

section SoundnessClockBridge

open PNP.BinaryBlock
open PNP.BinarySubroutineComposition
open PNP.ClockedSearch

/-- Iterated exponentiation absorbs additive shifts in the exponent. -/
theorem iterExp_add_le (d n K : Nat) : iterExp d n + K ≤ iterExp d (n + K) := by
  induction d generalizing n K with
  | zero => exact le_rfl
  | succ d ih =>
      have hpow : ∀ a b : Nat, 2 ^ a + b ≤ 2 ^ (a + b) := by
        intro a b
        induction b with
        | zero => exact le_rfl
        | succ b ihb =>
            have h1 : 1 ≤ 2 ^ (a + b) := Nat.one_le_pow _ _ (by decide)
            rw [← Nat.add_assoc a b 1, Nat.pow_succ]
            omega
      calc
        iterExp (d + 1) n + K = 2 ^ iterExp d n + K := rfl
        _ ≤ 2 ^ (iterExp d n + K) := hpow (iterExp d n) K
        _ ≤ 2 ^ iterExp d (n + K) := Nat.pow_le_pow_right (by decide) (ih n K)

private theorem nat_add_one_le_two_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Any polynomial `C * (B + 1) ^ D` is bounded by `iterExp 2` with shifted exponent. -/
theorem poly_le_iterExp2 (C D B : Nat) :
    C * (B + 1) ^ D ≤ 2 ^ (2 ^ (B + C + D + 2)) := by
  have hC : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
  have hB : (B + 1) ^ D ≤ 2 ^ (B * D) := by
    calc
      (B + 1) ^ D ≤ (2 ^ B) ^ D := Nat.pow_le_pow_left (nat_add_one_le_two_pow B) D
      _ = 2 ^ (B * D) := (Nat.pow_mul 2 B D).symm
  have hmul : C * (B + 1) ^ D ≤ 2 ^ (C + B * D) := by
    calc
      C * (B + 1) ^ D ≤ 2 ^ C * 2 ^ (B * D) := Nat.mul_le_mul hC hB
      _ = 2 ^ (C + B * D) := (Nat.pow_add 2 C (B * D)).symm
  have hBD : B * D ≤ 2 ^ (B + D) := by
    have h1 : B ≤ 2 ^ B := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : D ≤ 2 ^ D := Nat.le_of_lt Nat.lt_two_pow_self
    calc
      B * D ≤ 2 ^ B * 2 ^ D := Nat.mul_le_mul h1 h2
      _ = 2 ^ (B + D) := (Nat.pow_add 2 B D).symm
  have hsum : C + B * D ≤ 2 ^ (B + C + D + 2) := by
    have hC2 : C ≤ 2 ^ (B + C + D + 1) :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega))
    have hBD2 : B * D ≤ 2 ^ (B + C + D + 1) :=
      le_trans hBD (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_succ]
    omega
  exact le_trans hmul (Nat.pow_le_pow_right (by decide) hsum)

private theorem totalLen_ge_reg {k : Nat} (s : SState k) (r : Fin k) :
    (s r).length ≤ totalLen s := by
  unfold totalLen
  exact List.le_sum_of_mem (List.mem_map.mpr
    ⟨s r, List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩, rfl⟩)

private theorem sruns_end_le {k : Nat} {P : SProg k} {s s' : SState k} {t m : Nat}
    (hs : SRuns P s t m s') : totalLen s' ≤ m := by
  induction hs with
  | nop s => exact le_rfl
  | push j b s =>
      have h := totalLen_supd s j (b :: s j)
      simp only [List.length_cons] at h
      omega
  | popNil _ _ ih | popCons _ _ ih => exact le_trans ih (le_max_right _ _)
  | seq _ _ _ ih2 => exact le_trans ih2 (le_max_right _ _)
  | whileNil _ => exact le_rfl
  | whileCons _ _ _ _ ih2 => exact le_trans ih2 (le_trans (le_max_right _ _) (le_max_right _ _))

private theorem stoList_initSState_eq (k : Nat) (x : Word) :
    stoList (initSState k x) = x :: List.replicate k [] := by
  apply List.ext_getElem (by simp [stoList])
  intro i _ _
  simp only [stoList, List.getElem_map, List.getElem_finRange, initSState]
  cases i with | zero => rfl | succ _ => simp

private theorem chainProgram_evalTransducer {B : Block 1}
    {tail : BinaryMachine.Program} {x z w : Word} {t₀ t₁ fuel : Nat}
    {c₀ : BinaryMachine.Config}
    (ht : t₀ + t₁ ≤ fuel)
    (he₀ : Executes (BinaryMachine.step (B.chainProgram tail))
      (BinaryMachine.initial x) t₀ c₀)
    (hcfg : BinaryMachine.toConfig c₀ =
      BinaryMachine.toConfig (shiftConfig (B.len + 2) (BinaryMachine.initial z)))
    (hev : evalTransducer tail z t₁ = some w) :
    evalTransducer (B.chainProgram tail) x fuel = some w := by
  obtain ⟨t₂, ht₂, fin, hex, hhalt⟩ := (evalTransducer_spec tail z t₁ w).mp hev
  let pre := (B.retarget (fun _ => 0)).rows 0 (exits2 (B.len + 2) B.len) ++
    (Block.haltBool false).rows B.len Fin.elim0
  have hpre : pre.length = B.len + 2 := by
    rw [List.length_append, Block.rows_length]; rfl
  have hp_eq : B.chainProgram tail = linked pre tail [constRow 0 6] := rfl
  have hlink : Executes (BinaryMachine.step (B.chainProgram tail))
      (shiftConfig (B.len + 2) (BinaryMachine.initial z)) t₂ (shiftConfig (B.len + 2) fin) := by
    simpa only [hp_eq, hpre] using executes_linked pre [constRow 0 6] hex
  obtain ⟨d, hd, hcd⟩ := BinaryTapeCongruence.executes _ hlink hcfg.symm
  have hhalt_pos : haltWordOutput tail fin = some w := hhalt
  unfold haltWordOutput isHaltConfig at hhalt_pos
  split_ifs at hhalt_pos with hhc
  rw [Option.some.injEq] at hhalt_pos
  have hobs : haltWordOutput (B.chainProgram tail) (shiftConfig (B.len + 2) fin) = some w := by
    unfold haltWordOutput isHaltConfig
    rcases fin with ⟨fq, ftd⟩
    obtain ⟨ins, hl_eq, hins⟩ : ∃ ins, BinaryMachine.lookup tail fq ftd.2.1 = some ins ∧
        ins.2 = 0 := by
      cases hlk : BinaryMachine.lookup tail fq ftd.2.1 with
      | none => simp [hlk] at hhc
      | some ins => exact ⟨ins, rfl, by simp [hlk] at hhc; exact hhc⟩
    have hll := lookup_linked pre tail [constRow 0 6] fq ftd.2.1 (lookup_label_lt hl_eq)
    have hlk_shift : BinaryMachine.lookup (B.chainProgram tail) (fq + (B.len + 2)) ftd.2.1 =
        some (ins.1 + (B.len + 2), ins.2) := by
      rw [hp_eq, Nat.add_comm fq (B.len + 2), ← hpre, hll, hl_eq]
      simp only [Option.map_some, relocateInstruction, Nat.add_comm]
    simp only [shiftConfig, Nat.add_comm (B.len + 2) fq, hlk_shift, hins, beq_self_eq_true,
      ↓reduceIte, hhalt_pos]
  refine (evalTransducer_spec (B.chainProgram tail) x fuel w).mpr
    ⟨t₀ + t₂, Nat.le_trans (Nat.add_le_add_left ht₂ t₀) ht, d,
      execComp he₀ hd, ?_⟩
  exact (haltWordOutput_of_toConfig_eq _ hcd).symm.trans hobs

private theorem warena_replicate_nil_s (k : Nat) : warena (List.replicate k []) = blanks k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, warena, wslot, blanks, ih]

private theorem toConfig_rView_initSState (q k nl nr : Nat) (z : Word) :
    BinaryMachine.toConfig (q, rView (blanks nl) (warena (stoList (initSState k z)) ++ blanks (nr + 1))) =
      BinaryMachine.toConfig (shiftConfig q (BinaryMachine.initial z)) := by
  rw [stoList_initSState_eq, warena, wslot, warena_replicate_nil_s, List.append_assoc, List.append_assoc,
    show [none] ++ (blanks k ++ blanks (nr + 1)) = List.replicate (k + nr + 2) none by
      simp only [blanks, List.singleton_append, ← List.replicate_add, ← List.replicate_succ]; rfl]
  cases z with
  | nil =>
      rw [show ([].map some ++ List.replicate (k + nr + 2) none : List BinaryMachine.Symbol) =
          none :: List.replicate (k + nr + 1) none by simp [List.replicate_succ]]
      simpa [rView, blanks, shiftConfig, BinaryMachine.initial] using
        BinaryTapeCongruence.padding q [] [] none nl (k + nr + 1)
  | cons b zs =>
      simpa [rView, blanks, shiftConfig, BinaryMachine.initial] using
        BinaryTapeCongruence.padding q [] (zs.map some) (some b) nl (k + nr + 2)

/-- Compose a clocked `SProg` pre-processor with a `BMTransducerWitness` to obtain `BMElementaryFn`. -/
theorem bmElementaryFn_of_sprog_chain_bm {k : Nat} {f g prep : Word → Word}
    (P : SProg (k + 1)) (hpos : 0 < (compileSProg P).len) (w : BMTransducerWitness g) (d0 c0 : Nat)
    (hprep : ∀ x : Word, ∃ t m,
      t ≤ iterExp d0 (x.length + c0) ∧ m ≤ iterExp d0 (x.length + c0) ∧
      SRuns P (initSState k x) t m (initSState k (prep x)) ∧ g (prep x) = f x) :
    BMElementaryFn f := by
  let B := compileSProg P
  let prog := B.chainProgram w.prog
  let C_tot := 16 * (k + 3) + w.coeff + 1
  let D_tot := max w.deg 2
  let K_pad := C_tot + D_tot + 2
  refine ⟨⟨prog, d0 + 2, c0 + K_pad, fun x => ?_⟩⟩
  obtain ⟨t, m, ht, hm, hsr, hgf⟩ := hprep x
  have hinst : Installed B prog 0 (exits1 (B.len + 2)) := chainProgram_installed B w.prog
  obtain ⟨Ts, nl', nr', hTs, hex⟩ := compileSProg_exec hsr hinst 0 0
  let B0 := iterExp d0 (x.length + c0)
  have hB0_pos : 1 ≤ B0 + 1 := Nat.succ_pos _
  have hTs_bound : Ts ≤ 16 * (k + 2) * (B0 + 1) ^ 2 := by
    have hm1 : m + (k + 1) + 1 ≤ (k + 2) * (B0 + 1) := by
      have hm2 : m ≤ (k + 2) * B0 := le_trans hm (Nat.le_mul_of_pos_left B0 (by omega))
      rw [Nat.mul_add, Nat.mul_one]
      omega
    calc
      Ts ≤ 16 * t * (m + (k + 1) + 1) := hTs
      _ ≤ 16 * B0 * ((k + 2) * (B0 + 1)) := Nat.mul_le_mul (Nat.mul_le_mul_left 16 ht) hm1
      _ ≤ 16 * (B0 + 1) * ((k + 2) * (B0 + 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 (Nat.le_succ B0))
      _ = 16 * (k + 2) * (B0 + 1) ^ 2 := by rw [Nat.pow_two]; ac_rfl
  have hprep_len : (prep x).length ≤ B0 := by
    have h0le : (initSState k (prep x) 0).length ≤ totalLen (initSState k (prep x)) :=
      totalLen_ge_reg _ 0
    simpa [initSState] using le_trans h0le (le_trans (sruns_end_le hsr) hm)
  have ht1_bound : w.coeff * ((prep x).length + 1) ^ w.deg ≤ w.coeff * (B0 + 1) ^ D_tot :=
    Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ hprep_len) w.deg)
      (Nat.pow_le_pow_right hB0_pos (le_max_left w.deg 2)))
  have hTs_deg : Ts ≤ 16 * (k + 3) * (B0 + 1) ^ D_tot :=
    le_trans hTs_bound (Nat.mul_le_mul (Nat.mul_le_mul_left 16 (by omega))
      (Nat.pow_le_pow_right hB0_pos (le_max_right w.deg 2)))
  have htot_poly : Ts + w.coeff * ((prep x).length + 1) ^ w.deg ≤ C_tot * (B0 + 1) ^ D_tot := by
    have : C_tot * (B0 + 1) ^ D_tot =
        16 * (k + 3) * (B0 + 1) ^ D_tot + w.coeff * (B0 + 1) ^ D_tot + 1 * (B0 + 1) ^ D_tot := by
      simp only [C_tot, Nat.add_mul]
    omega
  have hfuel : Ts + w.coeff * ((prep x).length + 1) ^ w.deg ≤ iterExp (d0 + 2) (x.length + (c0 + K_pad)) := by
    refine le_trans htot_poly (le_trans (poly_le_iterExp2 C_tot D_tot B0) ?_)
    change 2 ^ (2 ^ (B0 + C_tot + D_tot + 2)) ≤ 2 ^ (2 ^ iterExp d0 (x.length + (c0 + K_pad)))
    refine Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) ?_)
    rw [← Nat.add_assoc x.length c0 K_pad]
    simpa only [K_pad, Nat.add_assoc] using iterExp_add_le d0 (x.length + c0) K_pad
  have hent : entry B 0 (exits1 (B.len + 2)) = 0 := entry_of_pos hpos 0 _
  rw [hent] at hex
  have hstart_cfg : BinaryMachine.toConfig (0,
      rView (blanks 0) (warena (stoList (initSState k x)) ++ blanks 1)) =
      BinaryMachine.toConfig (BinaryMachine.initial x) := by
    simpa [shiftConfig, BinaryMachine.initial] using toConfig_rView_initSState 0 k 0 0 x
  obtain ⟨c₀, hc₀, hcfg₀⟩ := BinaryTapeCongruence.executes prog hex hstart_cfg
  have hcfg_end : BinaryMachine.toConfig c₀ =
      BinaryMachine.toConfig (shiftConfig (B.len + 2) (BinaryMachine.initial (prep x))) :=
    hcfg₀.symm.trans (toConfig_rView_initSState (B.len + 2) k nl' nr' (prep x))
  simpa only [hgf] using chainProgram_evalTransducer hfuel hc₀ hcfg_end (w.spec (prep x))

private def sRun {k : Nat} (P : SProg k) (s s' : SState k) (T M : Nat) : Prop :=
  ∃ t m, t ≤ T ∧ m ≤ M ∧ SRuns P s t m s'

private theorem sRun_mono {k : Nat} {P : SProg k} {s s' : SState k} {T T' M M' : Nat}
    (h : sRun P s s' T M) (hT : T ≤ T') (hM : M ≤ M') : sRun P s s' T' M' :=
  let ⟨t, m, ht, hm, hr⟩ := h; ⟨t, m, le_trans ht hT, le_trans hm hM, hr⟩

private theorem sRun_seq {k : Nat} {p1 p2 : SProg k} {s s1 s2 : SState k} {T1 T2 M1 M2 : Nat}
    (h1 : sRun p1 s s1 T1 M1) (h2 : sRun p2 s1 s2 T2 M2) :
    sRun (.seq p1 p2) s s2 (T1 + T2) (max M1 M2) :=
  let ⟨t1, m1, ht1, hm1, hr1⟩ := h1; let ⟨t2, m2, ht2, hm2, hr2⟩ := h2
  ⟨t1 + t2, max m1 m2, Nat.add_le_add ht1 ht2, max_le_max hm1 hm2, SRuns.seq hr1 hr2⟩

private theorem sRun_whileNil {k : Nat} {r : Fin k} {p0 p1 : SProg k} {s : SState k}
    (hr : s r = []) : sRun (.whilePop r p0 p1) s s 1 (totalLen s) :=
  ⟨1, totalLen s, le_rfl, le_rfl, SRuns.whileNil hr⟩

private theorem sRun_whileCons {k : Nat} {r : Fin k} {p0 p1 : SProg k} {b : Bool} {bs : Word}
    {s s1 s2 : SState k} {T1 T2 M1 M2 : Nat} (hr : s r = b :: bs)
    (hb : sRun (if b then p1 else p0) (supd s r bs) s1 T1 M1)
    (hrest : sRun (.whilePop r p0 p1) s1 s2 T2 M2) :
    sRun (.whilePop r p0 p1) s s2 (T1 + T2 + 1) (max (totalLen s) (max M1 M2)) :=
  let ⟨t1, m1, ht1, hm1, hr1⟩ := hb; let ⟨t2, m2, ht2, hm2, hr2⟩ := hrest
  ⟨t1 + t2 + 1, max (totalLen s) (max m1 m2), by omega,
    max_le_max le_rfl (max_le_max hm1 hm2), SRuns.whileCons hr hr1 hr2⟩

private theorem supd_same_s {k : Nat} (s : SState k) (r : Fin k) : supd s r (s r) = s := by
  funext i; unfold supd; split_ifs with h <;> simp [h]

private theorem supd_idem_s {k : Nat} (s : SState k) (r : Fin k) (u v : Word) :
    supd (supd s r u) r v = supd s r v := by
  funext i; unfold supd; split_ifs <;> rfl

private theorem supd_comm_s {k : Nat} (s : SState k) {r1 r2 : Fin k} (hne : r1 ≠ r2) (u v : Word) :
    supd (supd s r1 u) r2 v = supd (supd s r2 v) r1 u := by
  funext i; unfold supd; split_ifs with h1 h2 <;> simp_all

private def repSProg {k : Nat} : Nat → SProg k → SProg k
  | 0, _ => .nop
  | n + 1, P => .seq (repSProg n P) P

private def pushTrueConstS {k : Nat} (r : Fin k) : Nat → SProg k
  | 0 => .nop
  | n + 1 => .seq (pushTrueConstS r n) (.push r true)

private theorem supd_self_s {k : Nat} (s : SState k) (r : Fin k) (w : Word) : supd s r w r = w := by
  simp [supd]

private theorem supd_ne_s {k : Nat} (s : SState k) {r i : Fin k} (h : i ≠ r) (w : Word) :
    supd s r w i = s i := by
  simp [supd, h]

private theorem totalLen_supd_val {k : Nat} (s : SState k) (r : Fin k) (w : Word) :
    totalLen (supd s r w) = totalLen s - (s r).length + w.length := by
  have h1 := totalLen_supd s r w
  have h2 := totalLen_ge_reg s r
  omega

private theorem sRun_push {k : Nat} (r : Fin k) (b : Bool) (s : SState k) :
    sRun (.push r b) s (supd s r (b :: s r)) 1 (totalLen s + 1) :=
  ⟨1, totalLen s + 1, le_rfl, le_rfl, SRuns.push r b s⟩

private theorem sRun_push_to {k : Nat} (r : Fin k) (b : Bool) (s : SState k) (w' : Word)
    (hw : b :: s r = w') :
    sRun (.push r b) s (supd s r w') 1 (totalLen s + 1) :=
  hw ▸ sRun_push r b s

private abbrev sR0 : Fin 5 := 0
private abbrev sR1 : Fin 5 := 1
private abbrev sR2 : Fin 5 := 2
private abbrev sR3 : Fin 5 := 3
private abbrev sR4 : Fin 5 := 4

private theorem supd_fin {k : Nat} (s : SState k) (r i : Fin k) (w : Word) :
    supd s r w i = if i.val = r.val then w else s i := by
  simp [supd, Fin.ext_iff]

@[simp] private theorem fin5_val_0 : (0 : Fin 5).val = 0 := rfl
@[simp] private theorem fin5_val_1 : (1 : Fin 5).val = 1 := rfl
@[simp] private theorem fin5_val_2 : (2 : Fin 5).val = 2 := rfl
@[simp] private theorem fin5_val_3 : (3 : Fin 5).val = 3 := rfl
@[simp] private theorem fin5_val_4 : (4 : Fin 5).val = 4 := rfl

@[simp] private theorem initSState_fin5 (w : Word) (i : Fin 5) :
    initSState 4 w i = if i.val = 0 then w else [] := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | _ + 5 => omega

private theorem sstate5_ext {s1 s2 : SState 5}
    (h0 : s1 sR0 = s2 sR0) (h1 : s1 sR1 = s2 sR1)
    (h2 : s1 sR2 = s2 sR2) (h3 : s1 sR3 = s2 sR3)
    (h4 : s1 sR4 = s2 sR4) : s1 = s2 := by
  funext ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4
  | _ + 5 => omega

private theorem pushTrueConstS_run {k : Nat} (r : Fin k) :
    ∀ (n : Nat) (s : SState k),
      sRun (pushTrueConstS r n) s (supd s r (List.replicate n true ++ s r)) n (totalLen s + n)
  | 0, s => by
      simpa only [pushTrueConstS, List.replicate_zero, List.nil_append, supd_same_s] using
        ⟨0, totalLen s, le_rfl, le_rfl, SRuns.nop s⟩
  | n + 1, s => by
      have h1 := pushTrueConstS_run r n s
      have h2 := sRun_push_to r true (supd s r (List.replicate n true ++ s r))
        (List.replicate (n + 1) true ++ s r)
        (by rw [supd_self_s, ← List.cons_append, ← List.replicate_succ])
      rw [supd_idem_s, totalLen_supd_val, List.length_append, List.length_replicate] at h2
      have hle : (s r).length ≤ totalLen s := totalLen_ge_reg s r
      exact sRun_mono (sRun_seq h1 h2) le_rfl (by omega)

private theorem sRevMove_run {src dst : Fin 5} (hne : src ≠ dst) :
    ∀ (w acc : Word) (s : SState 5),
      s src = w → s dst = acc →
      sRun (.whilePop src (.push dst false) (.push dst true)) s
        (supd (supd s src []) dst (w.reverse ++ acc))
        (2 * w.length + 1) (totalLen s) := by
  intro w acc s hs hd
  induction w generalizing acc s with
  | nil =>
      rw [List.reverse_nil, List.nil_append]
      have hs0 : supd s src [] = s := by rw [← hs, supd_same_s]
      have hd0 : supd (supd s src []) dst acc = s := by rw [hs0, ← hd, supd_same_s]
      rw [hd0]
      exact sRun_whileNil hs
  | cons b bs ih =>
      have hp : sRun (if b then .push dst true else .push dst false) (supd s src bs)
          (supd (supd s src bs) dst (b :: acc)) 1 (totalLen (supd s src bs) + 1) := by
        cases b <;> exact sRun_push_to dst _ (supd s src bs) (_ :: acc) (by rw [supd_ne_s _ hne.symm, hd])
      have htl1 : totalLen (supd s src bs) + 1 = totalLen s := by
        rw [totalLen_supd_val, hs, List.length_cons]
        have := totalLen_ge_reg s src
        rw [hs, List.length_cons] at this
        omega
      rw [htl1] at hp
      have ih' := ih (b :: acc) (supd (supd s src bs) dst (b :: acc))
        (by rw [supd_ne_s _ hne, supd_self_s]) (supd_self_s _ _ _)
      have htl2 : totalLen (supd (supd s src bs) dst (b :: acc)) = totalLen s := by
        have hacc : acc.length ≤ totalLen (supd s src bs) := by
          have := totalLen_ge_reg (supd s src bs) dst
          rwa [supd_ne_s _ hne.symm, hd] at this
        rw [totalLen_supd_val, supd_ne_s _ hne.symm, hd, List.length_cons]
        omega
      rw [htl2] at ih'
      have hfin : supd (supd (supd (supd s src bs) dst (b :: acc)) src []) dst (bs.reverse ++ b :: acc) =
          supd (supd s src []) dst ((b :: bs).reverse ++ acc) := by
        funext i
        by_cases h1 : i = dst <;> by_cases h2 : i = src <;>
          simp [supd, hne, h1, h2, List.reverse_cons, List.append_assoc]
      rw [hfin] at ih'
      exact sRun_mono (sRun_whileCons hs hp ih') (by simp only [List.length_cons]; omega) (by simp)

private theorem sMoveRepTrue_run {src dst : Fin 5} (hne : src ≠ dst) :
    ∀ (a b : Nat) (s : SState 5),
      s src = List.replicate a true → s dst = List.replicate b true →
      sRun (.whilePop src .nop (.push dst true)) s
        (supd (supd s src []) dst (List.replicate (a + b) true))
        (2 * a + 1) (totalLen s) := by
  intro a b s hs hd
  induction a generalizing b s with
  | zero =>
      rw [Nat.zero_add]
      have hsz : s src = [] := hs
      have hs0 : supd s src [] = s := by rw [← hsz, supd_same_s]
      have hd0 : supd (supd s src []) dst (List.replicate b true) = s := by
        rw [hs0, ← hd, supd_same_s]
      rw [hd0]
      exact sRun_whileNil hs
  | succ a ih =>
      have hp := sRun_push_to dst true (supd s src (List.replicate a true)) (List.replicate (b + 1) true)
        (by rw [supd_ne_s _ hne.symm, hd, ← List.replicate_succ])
      have htl1 : totalLen (supd s src (List.replicate a true)) + 1 = totalLen s := by
        rw [totalLen_supd_val, hs, List.length_replicate, List.length_replicate]
        have := totalLen_ge_reg s src; rw [hs, List.length_replicate] at this; omega
      rw [htl1] at hp
      have ih' := ih (b + 1) (supd (supd s src (List.replicate a true)) dst (List.replicate (b + 1) true))
        (by rw [supd_ne_s _ hne, supd_self_s]) (supd_self_s _ _ _)
      have htl2 : totalLen (supd (supd s src (List.replicate a true)) dst (List.replicate (b + 1) true)) =
          totalLen s := by
        have hbd : b ≤ totalLen (supd s src (List.replicate a true)) := by
          have := totalLen_ge_reg (supd s src (List.replicate a true)) dst
          rwa [supd_ne_s _ hne.symm, hd, List.length_replicate] at this
        rw [totalLen_supd_val, supd_ne_s _ hne.symm, hd, List.length_replicate, List.length_replicate]
        omega
      rw [htl2] at ih'
      have hfin : supd (supd (supd (supd s src (List.replicate a true)) dst (List.replicate (b + 1) true))
            src []) dst (List.replicate (a + (b + 1)) true) =
          supd (supd s src []) dst (List.replicate (a + 1 + b) true) := by
        funext i
        by_cases h1 : i = dst <;> by_cases h2 : i = src <;>
          simp [supd, hne, h1, h2, show a + (b + 1) = a + 1 + b by omega]
      rw [hfin] at ih'
      exact sRun_mono (sRun_whileCons hs hp ih') (by omega) (by simp)

private theorem sSplitRepTrue_run :
    ∀ (a b : Nat) (s : SState 5),
      s sR2 = List.replicate a true → s sR3 = List.replicate b true → s sR4 = List.replicate b true →
      sRun (.whilePop sR2 .nop (.seq (.push sR3 true) (.push sR4 true))) s
        (supd (supd (supd s sR2 []) sR3 (List.replicate (a + b) true)) sR4 (List.replicate (a + b) true))
        (3 * a + 1) (totalLen s + a) := by
  intro a b s hs2 hs3 hs4
  induction a generalizing b s with
  | zero =>
      have h2z : s sR2 = [] := hs2
      have hs0 : supd s sR2 [] = s := by rw [← h2z, supd_same_s]
      have hf : supd (supd (supd s sR2 []) sR3 (List.replicate (0 + b) true))
          sR4 (List.replicate (0 + b) true) = s := by
        refine sstate5_ext (by simp [supd_fin]) (by simp [supd_fin])
          (by simp [supd_fin, h2z]) (by simp [supd_fin, hs3]) (by simp [supd_fin, hs4])
      rw [hf]; exact sRun_mono (sRun_whileNil hs2) le_rfl (by omega)
  | succ a ih =>
      have hp3 := sRun_push_to sR3 true (supd s sR2 (List.replicate a true)) (List.replicate (b + 1) true)
        (by rw [supd_ne_s _ (by decide), hs3, ← List.replicate_succ])
      have htl3 : totalLen (supd s sR2 (List.replicate a true)) + 1 = totalLen s := by
        rw [totalLen_supd_val, hs2, List.length_replicate, List.length_replicate]
        have := totalLen_ge_reg s sR2; rw [hs2, List.length_replicate] at this; omega
      rw [htl3] at hp3
      have hp4 := sRun_push_to sR4 true
        (supd (supd s sR2 (List.replicate a true)) sR3 (List.replicate (b + 1) true))
        (List.replicate (b + 1) true)
        (by rw [supd_ne_s _ (by decide), supd_ne_s _ (by decide), hs4, ← List.replicate_succ])
      have htl4 : totalLen (supd (supd s sR2 (List.replicate a true)) sR3 (List.replicate (b + 1) true)) + 1 =
          totalLen s + 1 := by
        have hb : b ≤ totalLen (supd s sR2 (List.replicate a true)) := by
          have := totalLen_ge_reg (supd s sR2 (List.replicate a true)) sR3
          rwa [supd_ne_s _ (by decide), hs3, List.length_replicate] at this
        rw [totalLen_supd_val, supd_ne_s _ (by decide), hs3, List.length_replicate, List.length_replicate]
        omega
      rw [htl4] at hp4
      have hbody : sRun (if (true : Bool) then .seq (.push sR3 true) (.push sR4 true) else .nop)
          (supd s sR2 (List.replicate a true))
          (supd (supd (supd s sR2 (List.replicate a true)) sR3 (List.replicate (b + 1) true))
            sR4 (List.replicate (b + 1) true)) 2 (totalLen s + 1) :=
        sRun_mono (sRun_seq hp3 hp4) le_rfl (by omega)
      have ih' := ih (b + 1)
        (supd (supd (supd s sR2 (List.replicate a true)) sR3 (List.replicate (b + 1) true))
          sR4 (List.replicate (b + 1) true))
        (by simp [supd_fin]) (by simp [supd_fin]) (by simp [supd_fin])
      have htl5 : totalLen (supd (supd (supd s sR2 (List.replicate a true))
          sR3 (List.replicate (b + 1) true)) sR4 (List.replicate (b + 1) true)) = totalLen s + 1 := by
        have hb4 : b ≤ totalLen (supd (supd s sR2 (List.replicate a true)) sR3 (List.replicate (b + 1) true)) := by
          have := totalLen_ge_reg (supd (supd s sR2 (List.replicate a true)) sR3 (List.replicate (b + 1) true)) sR4
          rwa [supd_ne_s _ (by decide), supd_ne_s _ (by decide), hs4, List.length_replicate] at this
        rw [totalLen_supd_val, supd_ne_s _ (by decide), supd_ne_s _ (by decide), hs4,
          List.length_replicate, List.length_replicate]
        omega
      rw [htl5] at ih'
      have hfin : supd (supd (supd (supd (supd (supd s sR2 (List.replicate a true))
            sR3 (List.replicate (b + 1) true)) sR4 (List.replicate (b + 1) true))
            sR2 []) sR3 (List.replicate (a + (b + 1)) true)) sR4 (List.replicate (a + (b + 1)) true) =
          supd (supd (supd s sR2 []) sR3 (List.replicate (a + 1 + b) true))
            sR4 (List.replicate (a + 1 + b) true) := by
        refine sstate5_ext (by simp [supd_fin]) (by simp [supd_fin]) (by simp [supd_fin])
          (by simp [supd_fin, show a + (b + 1) = a + 1 + b by omega])
          (by simp [supd_fin, show a + (b + 1) = a + 1 + b by omega])
      rw [hfin] at ih'
      exact sRun_mono (sRun_whileCons (by simpa only [List.replicate_succ] using hs2) hbody ih')
        (by omega) (by omega)

private def expUnarySProg : SProg 5 :=
  .seq (.push sR2 true) <|
  .seq (.whilePop sR0
    (.seq (.whilePop sR2 .nop (.seq (.push sR3 true) (.push sR4 true)))
      (.seq (.whilePop sR3 .nop (.push sR2 true))
        (.whilePop sR4 .nop (.push sR2 true))))
    (.seq (.whilePop sR2 .nop (.seq (.push sR3 true) (.push sR4 true)))
      (.seq (.whilePop sR3 .nop (.push sR2 true))
        (.whilePop sR4 .nop (.push sR2 true))))) <|
  .whilePop sR2 .nop (.push sR0 true)

private theorem expUnarySProg_rep_run :
    ∀ (m : Nat) (s : SState 5),
      s sR0 = List.replicate m true → s sR2 = [] → s sR3 = [] → s sR4 = [] →
      sRun expUnarySProg s (supd s sR0 (List.replicate (2 ^ m) true))
        (16 * 2 ^ m + 6) (totalLen s + 2 * 2 ^ m + 2) := by
  intro m s h0 h2 h3 h4
  have hloop : ∀ (rem p : Nat) (st : SState 5),
      st sR0 = List.replicate rem true → st sR2 = List.replicate (2 ^ p) true →
      st sR3 = [] → st sR4 = [] →
      sRun (.whilePop sR0
        (.seq (.whilePop sR2 .nop (.seq (.push sR3 true) (.push sR4 true)))
          (.seq (.whilePop sR3 .nop (.push sR2 true)) (.whilePop sR4 .nop (.push sR2 true))))
        (.seq (.whilePop sR2 .nop (.seq (.push sR3 true) (.push sR4 true)))
          (.seq (.whilePop sR3 .nop (.push sR2 true)) (.whilePop sR4 .nop (.push sR2 true))))) st
        (supd (supd st sR0 []) sR2 (List.replicate (2 ^ (rem + p)) true))
        (8 * 2 ^ (rem + p) - 8 * 2 ^ p + 4 * rem + 1)
        (totalLen st + 2 * 2 ^ (rem + p) - 2 * 2 ^ p) := by
    intro rem
    induction rem with
    | zero =>
        intro p st hr0 hr2 _ _
        have h0z : st sR0 = [] := hr0
        have hs0 : supd st sR0 [] = st := by rw [← h0z, supd_same_s]
        have hf : supd (supd st sR0 []) sR2 (List.replicate (2 ^ (0 + p)) true) = st := by
          rw [hs0, Nat.zero_add, ← hr2, supd_same_s]
        rw [hf, Nat.zero_add]; exact sRun_mono (sRun_whileNil hr0) (by omega) (by omega)
    | succ rem ih =>
        intro p st hr0 hr2 hr3 hr4
        let st1 := supd st sR0 (List.replicate rem true)
        have hsp := sSplitRepTrue_run (2 ^ p) 0 st1
          (by simp [st1, supd_fin, hr2]) (by simp [st1, supd_fin, hr3]) (by simp [st1, supd_fin, hr4])
        rw [Nat.add_zero] at hsp
        have hm3 := sMoveRepTrue_run (src := sR3) (dst := sR2) (by decide) (2 ^ p) 0
          (supd (supd (supd st1 sR2 []) sR3 (List.replicate (2 ^ p) true)) sR4 (List.replicate (2 ^ p) true))
          (by simp [supd_fin]) (by simp [supd_fin])
        rw [Nat.add_zero] at hm3
        have hm4 := sMoveRepTrue_run (src := sR4) (dst := sR2) (by decide) (2 ^ p) (2 ^ p)
          (supd (supd (supd (supd (supd st1 sR2 []) sR3 (List.replicate (2 ^ p) true))
            sR4 (List.replicate (2 ^ p) true)) sR3 []) sR2 (List.replicate (2 ^ p) true))
          (by simp [supd_fin]) (by simp [supd_fin])
        rw [show 2 ^ p + 2 ^ p = 2 ^ (p + 1) from by rw [Nat.pow_succ]; omega] at hm4
        have hbody := sRun_seq hsp (sRun_seq hm3 hm4)
        have htl1 : totalLen st1 = totalLen st - 1 := by
          rw [totalLen_supd_val, hr0, List.length_replicate, List.length_replicate]
          have := totalLen_ge_reg st sR0; rw [hr0, List.length_replicate] at this; omega
        have hst_mid : supd (supd (supd (supd (supd (supd (supd st1 sR2 [])
              sR3 (List.replicate (2 ^ p) true)) sR4 (List.replicate (2 ^ p) true))
              sR3 []) sR2 (List.replicate (2 ^ p) true)) sR4 [])
              sR2 (List.replicate (2 ^ (p + 1)) true) =
            supd st1 sR2 (List.replicate (2 ^ (p + 1)) true) :=
          sstate5_ext (by simp [st1, supd_fin]) (by simp [st1, supd_fin]) (by simp [st1, supd_fin])
            (by simp [st1, supd_fin, hr3]) (by simp [st1, supd_fin, hr4])
        rw [hst_mid] at hbody
        have ih' := ih (p + 1) (supd st1 sR2 (List.replicate (2 ^ (p + 1)) true))
          (by simp [st1, supd_fin]) (by simp [supd_fin])
          (by simp [st1, supd_fin, hr3]) (by simp [st1, supd_fin, hr4])
        have htl_mid : totalLen (supd st1 sR2 (List.replicate (2 ^ (p + 1)) true)) =
            totalLen st1 + 2 ^ p := by
          have h2b : (st1 sR2).length = 2 ^ p := by simp [st1, supd_fin, hr2]
          have hle := totalLen_ge_reg st1 sR2
          rw [h2b] at hle
          rw [totalLen_supd_val, h2b, List.length_replicate,
            show 2 ^ (p + 1) = 2 * 2 ^ p from by rw [Nat.pow_succ, Nat.mul_comm]]
          omega
        have htl_sp : totalLen (supd (supd (supd st1 sR2 []) sR3 (List.replicate (2 ^ p) true))
            sR4 (List.replicate (2 ^ p) true)) = totalLen st1 + 2 ^ p := by
          have h4b : (supd (supd st1 sR2 []) sR3 (List.replicate (2 ^ p) true) sR4).length = 0 := by
            simp [st1, supd_fin, hr4]
          have h3b : (supd st1 sR2 [] sR3).length = 0 := by simp [st1, supd_fin, hr3]
          have h2b : (st1 sR2).length = 2 ^ p := by simp [st1, supd_fin, hr2]
          have hle := totalLen_ge_reg st1 sR2
          rw [h2b] at hle
          rw [totalLen_supd_val, h4b, totalLen_supd_val, h3b,
            totalLen_supd_val, h2b, List.length_nil, List.length_replicate]
          omega
        have htl_m3 : totalLen (supd (supd (supd (supd (supd st1 sR2 []) sR3 (List.replicate (2 ^ p) true))
              sR4 (List.replicate (2 ^ p) true)) sR3 []) sR2 (List.replicate (2 ^ p) true)) =
            totalLen st1 + 2 ^ p := by
          have h3b : (supd (supd (supd st1 sR2 []) sR3 (List.replicate (2 ^ p) true))
              sR4 (List.replicate (2 ^ p) true) sR3).length = 2 ^ p := by
            simp [supd_fin]
          have h2b : (supd (supd (supd (supd st1 sR2 []) sR3 (List.replicate (2 ^ p) true))
              sR4 (List.replicate (2 ^ p) true)) sR3 [] sR2).length = 0 := by
            simp [supd_fin]
          have hle := totalLen_ge_reg (supd (supd (supd st1 sR2 []) sR3 (List.replicate (2 ^ p) true))
            sR4 (List.replicate (2 ^ p) true)) sR3
          rw [h3b, htl_sp] at hle
          rw [totalLen_supd_val, h2b, totalLen_supd_val, h3b, htl_sp,
            List.length_nil, List.length_replicate]
          omega
        have hfin : supd (supd (supd st1 sR2 (List.replicate (2 ^ (p + 1)) true)) sR0 [])
            sR2 (List.replicate (2 ^ (rem + (p + 1))) true) =
            supd (supd st sR0 []) sR2 (List.replicate (2 ^ (rem + 1 + p)) true) :=
          sstate5_ext (by simp [st1, supd_fin]) (by simp [st1, supd_fin])
            (by simp [st1, supd_fin, show rem + (p + 1) = rem + 1 + p by omega])
            (by simp [st1, supd_fin]) (by simp [st1, supd_fin])
        rw [hfin] at ih'
        have hpow_le : 2 ^ (p + 1) ≤ 2 ^ (rem + 1 + p) := Nat.pow_le_pow_right (by decide) (by omega)
        have hpow_p : 2 ^ p ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        have h2p1 : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [Nat.pow_succ, Nat.mul_comm]
        have hsum_add : rem + (p + 1) = rem + 1 + p := by omega
        rw [hsum_add] at ih'
        have hst_pos : 1 ≤ totalLen st := by
          have := totalLen_ge_reg st sR0; rw [hr0, List.length_replicate] at this; omega
        refine sRun_mono (sRun_whileCons hr0 hbody ih') (by omega) ?_
        rw [htl_mid, htl1] at ih' ⊢
        rw [htl_sp, htl_m3, htl1] at hbody
        omega
  have hp1 := sRun_push_to sR2 true s [true] (by rw [h2])
  have hlp := hloop m 0 (supd s sR2 [true]) (by simp [supd_fin, h0]) (by simp [supd_fin])
    (by simp [supd_fin, h3]) (by simp [supd_fin, h4])
  rw [Nat.add_zero, Nat.pow_zero] at hlp
  have hm_back := sMoveRepTrue_run (src := sR2) (dst := sR0) (by decide) (2 ^ m) 0
    (supd (supd (supd s sR2 [true]) sR0 []) sR2 (List.replicate (2 ^ m) true))
    (by simp [supd_fin]) (by simp [supd_fin])
  rw [Nat.add_zero] at hm_back
  have hfin : supd (supd (supd (supd (supd s sR2 [true]) sR0 []) sR2 (List.replicate (2 ^ m) true)) sR2 [])
      sR0 (List.replicate (2 ^ m) true) = supd s sR0 (List.replicate (2 ^ m) true) :=
    sstate5_ext (by simp [supd_fin]) (by simp [supd_fin]) (by simp [supd_fin, h2])
      (by simp [supd_fin, h3]) (by simp [supd_fin, h4])
  rw [hfin] at hm_back
  have htl1 : totalLen (supd s sR2 [true]) = totalLen s + 1 := by
    rw [totalLen_supd_val, h2, List.length_nil, List.length_singleton]
    omega
  have htl2 : totalLen (supd (supd (supd s sR2 [true]) sR0 []) sR2 (List.replicate (2 ^ m) true)) =
      totalLen s - m + 2 ^ m := by
    have h0len : (supd (supd s sR2 [true]) sR0 [] sR2).length = 1 := by simp [supd_fin]
    have h1len : (supd s sR2 [true] sR0).length = m := by simp [supd_fin, h0]
    have hle1 : 1 ≤ totalLen (supd (supd s sR2 [true]) sR0 []) := by
      have := totalLen_ge_reg (supd (supd s sR2 [true]) sR0 []) sR2; rwa [h0len] at this
    have hle0 : m ≤ totalLen (supd s sR2 [true]) := by
      have := totalLen_ge_reg (supd s sR2 [true]) sR0; rwa [h1len] at this
    rw [totalLen_supd_val, h0len, totalLen_supd_val, h1len, htl1, List.length_nil, List.length_replicate]
    omega
  have h1p : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  have hm_le_2m : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  have hm_le_s : m ≤ totalLen s := by
    have := totalLen_ge_reg s sR0; rwa [h0, List.length_replicate] at this
  rw [htl1] at hlp
  rw [htl2] at hm_back
  exact sRun_mono (sRun_seq hp1 (sRun_seq hlp hm_back)) (by omega) (by omega)

/-- Physical `SProg 5` block mapping `x` to `pairWord x (List.replicate (iterExp d (|x| + S)) true)`. -/
def padElemSProg (d S : Nat) : SProg 5 :=
  .seq (.whilePop sR0 (.push sR2 false) (.push sR2 true)) <|
  .seq (.whilePop sR2 (.seq (.push sR3 true) (.push sR1 false))
                      (.seq (.push sR3 true) (.push sR1 true))) <|
  .seq (.push sR1 false) <|
  .seq (.whilePop sR3 .nop (.seq (.push sR1 true) (.push sR0 true))) <|
  .seq (pushTrueConstS sR0 S) <|
  .seq (repSProg d expUnarySProg) <|
  .seq (.whilePop sR1 (.push sR2 false) (.push sR2 true)) <|
  .whilePop sR2 (.push sR0 false) (.push sR0 true)

/-- Compiled code of `padElemSProg d S` has strictly positive length. -/
theorem padElemSProg_len_pos (d S : Nat) :
    0 < (compileSProg (padElemSProg d S)).len := by
  simp only [padElemSProg, compileSProg, Block.seq_len, Block.loop_len, Block.seq2_len,
    testSlotNonEmpty, Block.branch3_len]
  omega

/-- Exact step and space execution bound for `padElemSProg d S`. -/
theorem padElemSProg_runs (d S : Nat) (x : Word) :
    ∃ t m, t ≤ iterExp (d + 1) (x.length + S + d + 20) ∧
      m ≤ iterExp (d + 1) (x.length + S + d + 20) ∧
      SRuns (padElemSProg d S) (initSState 4 x) t m
        (initSState 4 (pairWord x (List.replicate (iterExp d (x.length + S)) true))) := by
  let s0 : SState 5 := initSState 4 x
  have hs0_1 : s0 sR1 = [] := rfl
  have hs0_3 : s0 sR3 = [] := rfl
  have hs0_4 : s0 sR4 = [] := rfl
  have htl0 : totalLen s0 = x.length := by
    unfold totalLen; rw [stoList_initSState_eq]; simp
  have hstep1 := sRevMove_run (src := sR0) (dst := sR2) (by decide) x [] s0 rfl rfl
  rw [List.append_nil, htl0] at hstep1
  have hstep2_aux : ∀ (w acc : Word) (n : Nat) (st : SState 5),
      st sR2 = w → st sR1 = acc → st sR3 = List.replicate n true →
      sRun (.whilePop sR2 (.seq (.push sR3 true) (.push sR1 false))
                          (.seq (.push sR3 true) (.push sR1 true))) st
        (supd (supd (supd st sR2 []) sR1 (w.reverse ++ acc)) sR3 (List.replicate (w.length + n) true))
        (3 * w.length + 1) (totalLen st + 2 * w.length) := by
    intro w
    induction w with
    | nil =>
        intro acc n st h2 h1 h3
        have hs0 : supd st sR2 [] = st := by rw [← h2, supd_same_s]
        have hf : supd (supd (supd st sR2 []) sR1 (([] : Word).reverse ++ acc))
            sR3 (List.replicate (([] : Word).length + n) true) = st := by
          refine sstate5_ext (by simp [supd_fin]) (by simp [supd_fin, h1])
            (by simp [supd_fin, h2]) (by simp [supd_fin, h3]) (by simp [supd_fin])
        rw [hf]; exact sRun_mono (sRun_whileNil h2) le_rfl (by omega)
    | cons b bs ih =>
        intro acc n st h2 h1 h3
        have hp3 := sRun_push_to sR3 true (supd st sR2 bs) (List.replicate (n + 1) true)
          (by rw [supd_ne_s _ (by decide), h3, ← List.replicate_succ])
        have htl3 : totalLen (supd st sR2 bs) + 1 = totalLen st := by
          rw [totalLen_supd_val, h2, List.length_cons]
          have := totalLen_ge_reg st sR2; rw [h2, List.length_cons] at this; omega
        rw [htl3] at hp3
        have hp1 : sRun (if b then .push sR1 true else .push sR1 false)
            (supd (supd st sR2 bs) sR3 (List.replicate (n + 1) true))
            (supd (supd (supd st sR2 bs) sR3 (List.replicate (n + 1) true)) sR1 (b :: acc))
            1 (totalLen st + 1) := by
          have htlp : totalLen (supd (supd st sR2 bs) sR3 (List.replicate (n + 1) true)) + 1 =
              totalLen st + 1 := by
            have hn : n ≤ totalLen (supd st sR2 bs) := by
              have := totalLen_ge_reg (supd st sR2 bs) sR3
              rwa [supd_ne_s _ (by decide), h3, List.length_replicate] at this
            rw [totalLen_supd_val, supd_ne_s _ (by decide), h3, List.length_replicate,
              List.length_replicate]
            omega
          rw [← htlp]
          cases b <;> exact sRun_push_to sR1 _ _ (_ :: acc)
            (by rw [supd_ne_s _ (by decide), supd_ne_s _ (by decide), h1])
        have hbody : sRun (if b then .seq (.push sR3 true) (.push sR1 true)
              else .seq (.push sR3 true) (.push sR1 false)) (supd st sR2 bs)
            (supd (supd (supd st sR2 bs) sR3 (List.replicate (n + 1) true)) sR1 (b :: acc))
            2 (totalLen st + 1) := by
          cases b <;> exact sRun_mono (sRun_seq hp3 hp1) le_rfl (by omega)
        have ih' := ih (b :: acc) (n + 1)
          (supd (supd (supd st sR2 bs) sR3 (List.replicate (n + 1) true)) sR1 (b :: acc))
          (by simp [supd_fin]) (by simp [supd_fin]) (by simp [supd_fin])
        have htl_mid : totalLen (supd (supd (supd st sR2 bs) sR3 (List.replicate (n + 1) true))
            sR1 (b :: acc)) = totalLen st + 1 := by
          have hbst_le := totalLen_ge_reg st sR2
          rw [h2, List.length_cons] at hbst_le
          have htl_s1 : totalLen (supd st sR2 bs) = totalLen st - 1 := by
            rw [totalLen_supd_val, h2, List.length_cons]; omega
          have hn_le : n ≤ totalLen (supd st sR2 bs) := by
            have := totalLen_ge_reg (supd st sR2 bs) sR3
            rwa [supd_ne_s _ (by decide), h3, List.length_replicate] at this
          have htl_s2 : totalLen (supd (supd st sR2 bs) sR3 (List.replicate (n + 1) true)) =
              totalLen st := by
            rw [totalLen_supd_val, supd_ne_s _ (by decide), h3, List.length_replicate,
              List.length_replicate, htl_s1]
            omega
          have hacc_le : acc.length ≤ totalLen (supd (supd st sR2 bs) sR3 (List.replicate (n + 1) true)) := by
            have := totalLen_ge_reg (supd (supd st sR2 bs) sR3 (List.replicate (n + 1) true)) sR1
            rwa [supd_ne_s _ (by decide), supd_ne_s _ (by decide), h1] at this
          rw [totalLen_supd_val, supd_ne_s _ (by decide), supd_ne_s _ (by decide), h1,
            List.length_cons, htl_s2]
          omega
        rw [htl_mid] at ih'
        have hfin : supd (supd (supd (supd (supd (supd st sR2 bs) sR3 (List.replicate (n + 1) true))
              sR1 (b :: acc)) sR2 []) sR1 (bs.reverse ++ b :: acc))
            sR3 (List.replicate (bs.length + (n + 1)) true) =
            supd (supd (supd st sR2 []) sR1 ((b :: bs).reverse ++ acc))
              sR3 (List.replicate ((b :: bs).length + n) true) :=
          sstate5_ext (by simp [supd_fin])
            (by simp [supd_fin, List.reverse_cons, List.append_assoc])
            (by simp [supd_fin])
            (by simp [supd_fin, show bs.length + (n + 1) = bs.length + 1 + n by omega])
            (by simp [supd_fin])
        rw [hfin] at ih'
        exact sRun_mono (sRun_whileCons h2 hbody ih') (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega)
  have hstep2 := hstep2_aux x.reverse [] 0 (supd (supd s0 sR0 []) sR2 x.reverse)
    (by simp [supd_fin]) (by simp [supd_fin, hs0_1]) (by simp [supd_fin, hs0_3])
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, Nat.add_zero] at hstep2
  have htl1 : totalLen (supd (supd s0 sR0 []) sR2 x.reverse) = x.length := by
    have hr0len : (s0 sR0).length = x.length := rfl
    have hr2len : (supd s0 sR0 [] sR2).length = 0 := by rfl
    rw [totalLen_supd_val, hr2len, totalLen_supd_val, hr0len, htl0, List.length_nil, List.length_reverse]
    omega
  rw [htl1] at hstep2
  let s2 : SState 5 := supd (supd (initSState 4 []) sR1 x) sR3 (List.replicate x.length true)
  have hs2_eq : supd (supd (supd (supd (supd s0 sR0 []) sR2 x.reverse) sR2 []) sR1 x)
      sR3 (List.replicate x.length true) = s2 :=
    sstate5_ext (by simp [s2, supd_fin]) (by simp [s2, supd_fin]) (by simp [s2, supd_fin])
      (by simp [s2, supd_fin]) (by simp [s2, supd_fin, hs0_4])
  rw [hs2_eq] at hstep2
  have htl2 : totalLen s2 = 2 * x.length := by
    rw [totalLen_supd_val, supd_ne_s _ (by decide), totalLen_supd_val]
    have hbase : totalLen (initSState 4 []) = 0 := by unfold totalLen; rw [stoList_initSState_eq]; simp
    have hi1 : initSState 4 [] sR1 = [] := rfl
    have hi3 : initSState 4 [] sR3 = [] := rfl
    rw [hi1, hi3, hbase, List.length_nil, List.length_replicate]
    omega
  have hp_false := sRun_push_to sR1 false s2 (false :: x) (by simp [s2, supd_fin])
  rw [htl2] at hp_false
  have hstep3_aux : ∀ (a : Nat) (b : Word) (c : Nat) (st : SState 5),
      st sR3 = List.replicate a true → st sR1 = b → st sR0 = List.replicate c true →
      sRun (.whilePop sR3 .nop (.seq (.push sR1 true) (.push sR0 true))) st
        (supd (supd (supd st sR3 []) sR1 (List.replicate a true ++ b)) sR0 (List.replicate (a + c) true))
        (3 * a + 1) (totalLen st + a) := by
    intro a
    induction a with
    | zero =>
        intro b c st h3 h1 h0
        have h3z : st sR3 = [] := h3
        have hf : supd (supd (supd st sR3 []) sR1 (List.replicate 0 true ++ b))
            sR0 (List.replicate (0 + c) true) = st :=
          sstate5_ext (by simp [supd_fin, h0]) (by simp [supd_fin, h1])
            (by simp [supd_fin]) (by simp [supd_fin, h3z]) (by simp [supd_fin])
        rw [hf]; exact sRun_mono (sRun_whileNil h3) le_rfl (by omega)
    | succ a ih =>
        intro b c st h3 h1 h0
        have hp1 := sRun_push_to sR1 true (supd st sR3 (List.replicate a true)) (true :: b)
          (by rw [supd_ne_s _ (by decide), h1])
        have htl_1 : totalLen (supd st sR3 (List.replicate a true)) + 1 = totalLen st := by
          rw [totalLen_supd_val, h3, List.length_replicate, List.length_replicate]
          have := totalLen_ge_reg st sR3; rw [h3, List.length_replicate] at this; omega
        rw [htl_1] at hp1
        have hp0 := sRun_push_to sR0 true
          (supd (supd st sR3 (List.replicate a true)) sR1 (true :: b)) (List.replicate (c + 1) true)
          (by rw [supd_ne_s _ (by decide), supd_ne_s _ (by decide), h0, ← List.replicate_succ])
        have htl_0 : totalLen (supd (supd st sR3 (List.replicate a true)) sR1 (true :: b)) + 1 =
            totalLen st + 1 := by
          have hb_le : b.length ≤ totalLen (supd st sR3 (List.replicate a true)) := by
            have := totalLen_ge_reg (supd st sR3 (List.replicate a true)) sR1
            rwa [supd_ne_s _ (by decide), h1] at this
          rw [totalLen_supd_val, supd_ne_s _ (by decide), h1, List.length_cons]
          omega
        rw [htl_0] at hp0
        have ih' := ih (true :: b) (c + 1)
          (supd (supd (supd st sR3 (List.replicate a true)) sR1 (true :: b)) sR0 (List.replicate (c + 1) true))
          (by simp [supd_fin]) (by simp [supd_fin]) (by simp [supd_fin])
        have htl_loop : totalLen (supd (supd (supd st sR3 (List.replicate a true)) sR1 (true :: b))
            sR0 (List.replicate (c + 1) true)) = totalLen st + 1 := by
          have hc_le : c ≤ totalLen (supd (supd st sR3 (List.replicate a true)) sR1 (true :: b)) := by
            have := totalLen_ge_reg (supd (supd st sR3 (List.replicate a true)) sR1 (true :: b)) sR0
            rwa [supd_ne_s _ (by decide), supd_ne_s _ (by decide), h0, List.length_replicate] at this
          rw [totalLen_supd_val, supd_ne_s _ (by decide), supd_ne_s _ (by decide), h0,
            List.length_replicate, List.length_replicate]
          omega
        rw [htl_loop] at ih'
        have hcons : ∀ n, List.replicate n true ++ true :: b = true :: (List.replicate n true ++ b) := by
          intro n; induction n with | zero => rfl | succ n ihn => simp [List.replicate_succ, ihn]
        have hfin : supd (supd (supd (supd (supd (supd st sR3 (List.replicate a true)) sR1 (true :: b))
              sR0 (List.replicate (c + 1) true)) sR3 []) sR1 (List.replicate a true ++ true :: b))
            sR0 (List.replicate (a + (c + 1)) true) =
            supd (supd (supd st sR3 []) sR1 (List.replicate (a + 1) true ++ b))
              sR0 (List.replicate (a + 1 + c) true) :=
          sstate5_ext (by simp [supd_fin, show a + (c + 1) = a + 1 + c by omega])
            (by simp [supd_fin, List.replicate_succ, hcons a])
            (by simp [supd_fin]) (by simp [supd_fin]) (by simp [supd_fin])
        rw [hfin] at ih'
        have hbody : sRun (if (true : Bool) then .seq (.push sR1 true) (.push sR0 true) else .nop)
            (supd st sR3 (List.replicate a true))
            (supd (supd (supd st sR3 (List.replicate a true)) sR1 (true :: b)) sR0 (List.replicate (c + 1) true))
            2 (totalLen st + 1) :=
          sRun_mono (sRun_seq hp1 hp0) le_rfl (by omega)
        exact sRun_mono (sRun_whileCons (by simpa only [List.replicate_succ] using h3) hbody ih')
          (by omega) (by omega)
  have hstep3 := hstep3_aux x.length (false :: x) 0 (supd s2 sR1 (false :: x))
    (by simp [s2, supd_fin]) (by simp [supd_fin]) (by simp [s2, supd_fin])
  rw [Nat.add_zero] at hstep3
  have htl2' : totalLen (supd s2 sR1 (false :: x)) = 2 * x.length + 1 := by
    have hs21 : s2 sR1 = x := by simp [s2, supd_fin]
    rw [totalLen_supd_val, htl2, hs21, List.length_cons]
    omega
  rw [htl2'] at hstep3
  let s3 : SState 5 := supd (supd (initSState 4 []) sR0 (List.replicate x.length true))
    sR1 (SATCertificate.unary x.length ++ x)
  have hs3_eq : supd (supd (supd (supd s2 sR1 (false :: x)) sR3 [])
      sR1 (List.replicate x.length true ++ false :: x)) sR0 (List.replicate x.length true) = s3 :=
    sstate5_ext (by simp [s3, supd_fin]) (by simp [s3, supd_fin, SATCertificate.unary, List.append_assoc])
      (by simp [s3, s2, supd_fin]) (by simp [s3, supd_fin]) (by simp [s3, s2, supd_fin])
  rw [hs3_eq] at hstep3
  have htl3 : totalLen s3 = 3 * x.length + 1 := by
    rw [totalLen_supd_val, supd_ne_s _ (by decide), totalLen_supd_val]
    have hbase : totalLen (initSState 4 []) = 0 := by unfold totalLen; rw [stoList_initSState_eq]; simp
    have hi0 : initSState 4 [] sR0 = [] := rfl
    have hi1 : initSState 4 [] sR1 = [] := rfl
    rw [hi0, hi1, hbase, List.length_nil, List.length_append, SATCertificate.unary_length,
      List.length_replicate]
    omega
  have hpushS := pushTrueConstS_run sR0 S s3
  have hrep_add : List.replicate S true ++ s3 sR0 = List.replicate (x.length + S) true := by
    have hs30 : s3 sR0 = List.replicate x.length true := by simp [s3, supd_fin]
    rw [hs30, ← List.replicate_add, Nat.add_comm S x.length]
  rw [hrep_add, htl3] at hpushS
  let mkExpSt := fun (k : Nat) => supd s3 sR0 (List.replicate (iterExp k (x.length + S)) true)
  have hmk_tl : ∀ k, totalLen (mkExpSt k) = 2 * x.length + 1 + iterExp k (x.length + S) := by
    intro k
    rw [totalLen_supd_val]
    have hs30 : (s3 sR0).length = x.length := by simp [s3, supd_fin]
    rw [hs30, htl3, List.length_replicate]
    omega
  have hrep_exp : ∀ j, sRun (repSProg j expUnarySProg) (mkExpSt 0) (mkExpSt j)
      (j * (16 * iterExp j (x.length + S) + 6)) (2 * x.length + 1 + 3 * iterExp j (x.length + S) + 2) := by
    intro j
    induction j with
    | zero =>
        refine ⟨0, totalLen (mkExpSt 0), by simp, ?_, SRuns.nop _⟩
        rw [hmk_tl 0]; omega
    | succ j ih =>
        have hexp := expUnarySProg_rep_run (iterExp j (x.length + S)) (mkExpSt j)
          (by simp [mkExpSt, supd_fin]) (by simp [mkExpSt, supd_fin, s3])
          (by simp [mkExpSt, supd_fin, s3]) (by simp [mkExpSt, supd_fin, s3])
        have hst_upd : supd (mkExpSt j) sR0 (List.replicate (2 ^ iterExp j (x.length + S)) true) =
            mkExpSt (j + 1) := by
          simp only [mkExpSt, supd_idem_s]; rfl
        rw [hst_upd, hmk_tl j] at hexp
        have hmono_le : iterExp j (x.length + S) ≤ iterExp (j + 1) (x.length + S) :=
          Nat.le_of_lt Nat.lt_two_pow_self
        have hexp_eq : 2 ^ iterExp j (x.length + S) = iterExp (j + 1) (x.length + S) := rfl
        rw [hexp_eq] at hexp
        refine sRun_mono (sRun_seq ih hexp) ?_ ?_
        · have : j * (16 * iterExp j (x.length + S) + 6) ≤ j * (16 * iterExp (j + 1) (x.length + S) + 6) :=
            Nat.mul_le_mul_left j (by omega)
          rw [Nat.add_mul, Nat.one_mul]
          omega
        · omega
  have hexp_d := hrep_exp d
  have hstep6 := sRevMove_run (src := sR1) (dst := sR2) (by decide)
    (SATCertificate.unary x.length ++ x) [] (mkExpSt d)
    (by simp [mkExpSt, supd_fin, s3]) (by simp [mkExpSt, supd_fin, s3])
  rw [List.append_nil, hmk_tl d, List.length_append, SATCertificate.unary_length] at hstep6
  have hstep7 := sRevMove_run (src := sR2) (dst := sR0) (by decide)
    (SATCertificate.unary x.length ++ x).reverse (List.replicate (iterExp d (x.length + S)) true)
    (supd (supd (mkExpSt d) sR1 []) sR2 (SATCertificate.unary x.length ++ x).reverse)
    (by simp [supd_fin]) (by simp [supd_fin, mkExpSt, s3])
  rw [List.reverse_reverse, List.length_reverse, List.length_append, SATCertificate.unary_length] at hstep7
  have htl_pre7 : totalLen (supd (supd (mkExpSt d) sR1 []) sR2
      (SATCertificate.unary x.length ++ x).reverse) =
      2 * x.length + 1 + iterExp d (x.length + S) := by
    have h2len : (supd (mkExpSt d) sR1 [] sR2).length = 0 := by simp [supd_fin, mkExpSt, s3]
    have h1len : (mkExpSt d sR1).length = 2 * x.length + 1 := by
      simp [mkExpSt, supd_fin, s3, SATCertificate.unary_length]; omega
    have h1le := totalLen_ge_reg (mkExpSt d) sR1
    rw [h1len] at h1le
    rw [totalLen_supd_val, h2len, totalLen_supd_val, h1len, hmk_tl d, List.length_reverse,
      List.length_append, SATCertificate.unary_length, List.length_nil]
    omega
  rw [htl_pre7] at hstep7
  have hfin_eq : supd (supd (supd (supd (mkExpSt d) sR1 []) sR2 (SATCertificate.unary x.length ++ x).reverse)
      sR2 []) sR0 (SATCertificate.unary x.length ++ x ++ List.replicate (iterExp d (x.length + S)) true) =
      initSState 4 (pairWord x (List.replicate (iterExp d (x.length + S)) true)) :=
    sstate5_ext (by simp [supd_fin, pairWord]) (by simp [supd_fin])
      (by simp [supd_fin]) (by simp [supd_fin, mkExpSt, s3])
      (by simp [supd_fin, mkExpSt, s3])
  rw [hfin_eq] at hstep7
  have hcomb := sRun_seq hstep1 (sRun_seq hstep2 (sRun_seq hp_false
    (sRun_seq hstep3 (sRun_seq hpushS (sRun_seq hexp_d (sRun_seq hstep6 hstep7))))))
  obtain ⟨t, m, ht, hm, hsr⟩ := hcomb
  have hx_gen : ∀ k, x.length + S ≤ iterExp k (x.length + S) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ihk =>
        have h2p : iterExp k (x.length + S) ≤ 2 ^ iterExp k (x.length + S) :=
          Nat.le_of_lt Nat.lt_two_pow_self
        exact le_trans ihk h2p
  have hx := hx_gen d
  refine ⟨t, m, ?_, ?_, hsr⟩
  · have hd_pow : d + 1 ≤ 2 ^ d := nat_add_one_le_two_pow d
    have hlin : t ≤ 16 * x.length + S + 10 + d * (16 * iterExp d (x.length + S) + 6) := by
      clear hsr hm; omega
    have h16d : d * (16 * iterExp d (x.length + S) + 6) ≤
        2 ^ (d + 4) * (iterExp d (x.length + S) + 1) := by
      have h1 : d * (16 * iterExp d (x.length + S) + 6) ≤
          2 ^ d * (16 * (iterExp d (x.length + S) + 1)) :=
        Nat.mul_le_mul (Nat.le_trans (Nat.le_succ d) hd_pow) (by omega)
      have h2 : 2 ^ d * 16 = 2 ^ (d + 4) := by rw [Nat.pow_add]
      calc
        d * (16 * iterExp d (x.length + S) + 6) ≤ 2 ^ d * 16 * (iterExp d (x.length + S) + 1) := by
          rw [Nat.mul_assoc]; exact h1
        _ = 2 ^ (d + 4) * (iterExp d (x.length + S) + 1) := by rw [h2]
    have hleft : 16 * x.length + S + 10 ≤ 2 ^ (d + 4) * (iterExp d (x.length + S) + 1) := by
      have h16 : 16 ≤ 2 ^ (d + 4) := by
        rw [Nat.pow_add]; exact Nat.le_mul_of_pos_left 16 (Nat.one_le_pow _ _ (by decide))
      calc
        16 * x.length + S + 10 ≤ 16 * (iterExp d (x.length + S) + 1) := by omega
        _ ≤ 2 ^ (d + 4) * (iterExp d (x.length + S) + 1) := Nat.mul_le_mul_right _ h16
    have hmul_bound : t ≤ 2 ^ (d + 5) * (iterExp d (x.length + S) + 1) := by
      have hpow5 : 2 ^ (d + 4) + 2 ^ (d + 4) = 2 ^ (d + 5) := by
        rw [← Nat.mul_two]
        change 2 ^ (d + 4) * 2 ^ 1 = 2 ^ (d + 5)
        rw [← Nat.pow_add]
      calc
        t ≤ 2 ^ (d + 4) * (iterExp d (x.length + S) + 1) +
            2 ^ (d + 4) * (iterExp d (x.length + S) + 1) := by omega
        _ = (2 ^ (d + 4) + 2 ^ (d + 4)) * (iterExp d (x.length + S) + 1) := (Nat.add_mul _ _ _).symm
        _ = 2 ^ (d + 5) * (iterExp d (x.length + S) + 1) := by rw [hpow5]
    calc
      t ≤ 2 ^ (d + 5) * (iterExp d (x.length + S) + 1) := hmul_bound
      _ ≤ 2 ^ (d + 5) * 2 ^ iterExp d (x.length + S) :=
          Nat.mul_le_mul_left _ (nat_add_one_le_two_pow _)
      _ = 2 ^ (iterExp d (x.length + S) + (d + 5)) := by rw [← Nat.pow_add, Nat.add_comm (d + 5)]
      _ ≤ 2 ^ iterExp d (x.length + S + d + 20) := by
          have hle := le_trans (by omega : iterExp d (x.length + S) + (d + 5) ≤
              iterExp d (x.length + S) + (d + 20)) (iterExp_add_le d (x.length + S) (d + 20))
          rw [show x.length + S + (d + 20) = x.length + S + d + 20 by omega] at hle
          exact Nat.pow_le_pow_right (by decide) hle
      _ = iterExp (d + 1) (x.length + S + d + 20) := rfl
  · have hm2 : 16 * (iterExp d (x.length + S) + 1) ≤ 2 ^ (iterExp d (x.length + S) + 5) := by
      have hpow := nat_add_one_le_two_pow (iterExp d (x.length + S))
      rw [Nat.pow_add, Nat.mul_comm (2 ^ iterExp d (x.length + S))]
      exact le_trans (Nat.mul_le_mul_left 16 hpow) (Nat.mul_le_mul_right _ (by decide))
    calc
      m ≤ 4 * iterExp d (x.length + S) + 10 * x.length + 2 * S + 10 := by clear hsr ht; omega
      _ ≤ 16 * (iterExp d (x.length + S) + 1) := by omega
      _ ≤ 2 ^ (iterExp d (x.length + S) + 5) := hm2
      _ ≤ 2 ^ iterExp d (x.length + S + d + 20) := by
          have hle := le_trans (by omega : iterExp d (x.length + S) + 5 ≤
              iterExp d (x.length + S) + (d + 20)) (iterExp_add_le d (x.length + S) (d + 20))
          rw [show x.length + S + (d + 20) = x.length + S + d + 20 by omega] at hle
          exact Nat.pow_le_pow_right (by decide) hle
      _ = iterExp (d + 1) (x.length + S + d + 20) := rfl

end SoundnessClockBridge

/-! ### Part 2: `CorePolyTimeFn` Unary, Word-List & Bounded-Fold Combinators -/

section CoreListAndUnary

/-- Encode a finite list of words `ws : List Word` via right-nested self-delimiting pairs. -/
def encList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encList ws)

/-- `encList` maps the empty list to the empty word. -/
@[simp] theorem encList_nil : encList [] = [] := rfl

/-- `encList` maps `w :: ws` to `pairWord w (encList ws)`. -/
@[simp] theorem encList_cons (w : Word) (ws : List Word) :
    encList (w :: ws) = pairWord w (encList ws) := rfl

/-- Concatenating lists corresponds to concatenating their `encList` encodings. -/
theorem encList_append (as bs : List Word) :
    encList (as ++ bs) = encList as ++ encList bs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append, encList_cons, pairWord, ih, List.append_assoc]

/-- `encList ws` is empty iff `ws` is empty. -/
theorem encList_isEmpty_iff (ws : List Word) : (encList ws).isEmpty = ws.isEmpty := by
  cases ws with
  | nil => rfl
  | cons w ws =>
      simp only [encList_cons, pairWord, SATCertificate.unary, List.append_assoc]
      cases List.replicate w.length true with
      | nil => simp
      | cons b bs => simp

/-- Length of `encList ws` is at least `ws.length`. -/
theorem encList_length_ge (ws : List Word) : ws.length ≤ (encList ws).length := by
  induction ws with
  | nil => exact le_rfl
  | cons w ws ih =>
      rw [encList_cons, pairWord_length, List.length_cons]
      omega

/-- `encList` is injective. -/
theorem encList_inj : ∀ {as bs : List Word}, encList as = encList bs → as = bs
  | [], [], _ => rfl
  | [], b :: bs, h => by
      have hemp := congrArg List.isEmpty h
      simp only [encList_nil, List.isEmpty_nil, encList_isEmpty_iff, List.isEmpty_cons] at hemp
      cases hemp
  | a :: as, [], h => by
      have hemp := congrArg List.isEmpty h
      simp only [encList_nil, List.isEmpty_nil, encList_isEmpty_iff, List.isEmpty_cons] at hemp
      cases hemp
  | a :: as, b :: bs, h => by
      simp only [encList_cons] at h
      have hf : a = b := by simpa only [fstWord_pairWord] using congrArg fstWord h
      have hs : encList as = encList bs := by
        simpa only [sndWord_pairWord] using congrArg sndWord h
      rw [hf, encList_inj hs]

/-- Encode a list of natural numbers using unary bitstrings inside `encList`. -/
def encNatList (xs : List Nat) : Word :=
  encList (xs.map (fun n => List.replicate n true))

/-- `encNatList [] = []`. -/
@[simp] theorem encNatList_nil : encNatList [] = [] := rfl

/-- `encNatList (x :: xs) = pairWord (List.replicate x true) (encNatList xs)`. -/
@[simp] theorem encNatList_cons (x : Nat) (xs : List Nat) :
    encNatList (x :: xs) = pairWord (List.replicate x true) (encNatList xs) := rfl

/-- `encNatList` distributes over list append. -/
theorem encNatList_append (as bs : List Nat) :
    encNatList (as ++ bs) = encNatList as ++ encNatList bs := by
  simp only [encNatList, List.map_append, encList_append]

/-- `encNatList` is injective. -/
theorem encNatList_inj {as bs : List Nat} (h : encNatList as = encNatList bs) : as = bs := by
  have hm := encList_inj h
  clear h
  induction as generalizing bs with
  | nil => cases bs with | nil => rfl | cons _ _ => simp at hm
  | cons a as ih =>
      cases bs with
      | nil => simp at hm
      | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at hm
          have hab : a = b := by
            have := congrArg List.length hm.1
            simpa only [List.length_replicate] using this
          rw [hab, ih hm.2]

private theorem replicate_true_inj {a b : Nat}
    (h : List.replicate a true = List.replicate b true) : a = b := by
  simpa only [List.length_replicate] using congrArg List.length h

/-- Compute a canonical unary word `List.replicate (f x).length true` in `CorePolyTimeFn`. -/
theorem core_repTrueLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (f x).length true) := by
  simpa only [List.length_singleton, Nat.mul_one] using core_unaryLenMul hf (core_const [true])

private theorem foldl_tail_eq_drop (xs : List Bool) (ys : Word) :
    xs.foldl (fun a _ => a.tail) ys = ys.drop xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons _ xs ih =>
      rw [List.foldl_cons, List.length_cons, ih ys.tail, ← List.drop_one, List.drop_drop,
        Nat.add_comm 1]

/-- Drop `(f x).length` leading bits from `g x` in `CorePolyTimeFn`. -/
theorem core_dropLen {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => (g x).drop (f x).length) := by
  rcases hg with ⟨wg⟩
  have hstep : CorePolyTimeFn (fun p => (fstWord (sndWord p)).tail) :=
    core_tailW_of (core_fst_of core_snd)
  have hloop := core_loopBits_bounded hf ⟨wg⟩ (stepFn := fun _ acc _ => acc.tail) hstep
    (fun u acc => acc.length ≤ (g u).length) wg.coeff wg.deg
    (fun _ => le_rfl)
    (fun u _ acc hle => ⟨le_trans hle (wg.len_le u), le_trans (by simp) hle⟩)
  exact hloop.of_eq fun x => foldl_tail_eq_drop (f x) (g x)

/-- Decide `(f x).length ≤ (g x).length` as a singleton Boolean word in `CorePolyTimeFn`. -/
theorem core_leLen {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [decide ((f x).length ≤ (g x).length)]) := by
  have hemp := core_isNil_of (core_dropLen hf (core_append hg (core_const [true])))
  refine (core_ite hemp (core_const [false]) (core_const [true])).of_eq fun x => ?_
  have hd : ((g x ++ [true]).drop (f x).length).isEmpty = decide ((g x).length + 1 ≤ (f x).length) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, List.drop_eq_nil_iff, List.length_append,
      List.length_singleton, decide_eq_true_iff]
  simp only [List.head?_cons, Option.some_beq_some]
  by_cases hle : (f x).length ≤ (g x).length
  · have hfal : ((g x ++ [true]).drop (f x).length).isEmpty = false := by
      rw [hd]; simp only [decide_eq_false_iff_not]; omega
    simp [hle, hfal]
  · have htru : ((g x ++ [true]).drop (f x).length).isEmpty = true := by
      rw [hd]; simp only [decide_eq_true_iff]; omega
    simp [hle, htru]

/-- Decide `(f x).length < (g x).length` as a singleton Boolean word in `CorePolyTimeFn`. -/
theorem core_ltLen {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [decide ((f x).length < (g x).length)]) :=
  (core_leLen (core_consBit_of hf true) hg).of_eq fun x => by
    simp only [List.length_cons, Nat.succ_le_iff]

/-- Guard operator truncating any oversized word to `[]` at length `max.length`. -/
def capLen (v max : Word) : Word :=
  if v.length ≤ max.length then v else []

/-- Output of `capLen v max` always has length at most `max.length`. -/
theorem capLen_length_le (v max : Word) : (capLen v max).length ≤ max.length := by
  unfold capLen
  split_ifs with h
  · exact h
  · exact Nat.zero_le _

/-- When `v.length ≤ max.length`, `capLen v max` equals `v`. -/
theorem capLen_eq_of_le {v max : Word} (h : v.length ≤ max.length) : capLen v max = v := by
  simp only [capLen, h, ↓reduceIte]

/-- Bounded guard `capLen` lies in `CorePolyTimeFn`. -/
theorem core_capLen {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => capLen (f x) (g x)) :=
  (core_iteBool (core_leLen hf hg) hf (core_const [])).of_eq fun x => by
    simp [capLen]

/-- Bitwise reversal of a `CorePolyTimeFn` word. -/
theorem core_reverseW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hhead : CorePolyTimeFn (fun p => match fstWord (fstWord (sndWord p)) with
      | [] => [] | b :: _ => [b]) :=
    (core_ite (core_isNil_of hrem) (core_const [])
      (core_eq hrem (core_consBit_of (core_tailW_of hrem) true))).of_eq fun p => by
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons b bs => cases b <;> simp
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false)
      (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite hhead (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs =>
          exact ⟨rs, b :: out, by simp only [step, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
            by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u h
        cases rem with | nil => rfl | cons _ _ => simp at h
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  have hrev : CorePolyTimeFn (fun x : Word => x.reverse) := (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold x x [] x rfl)
  exact core_comp hrev hf

/-- Bounded fold combinator in `CorePolyTimeFn` enforcing `capLen` at initialization and every step. -/
theorem core_foldBounded {clkFn initFn maxFn : Word → Word} {stepFn : Bool → Word → Word → Word}
    (hclk : CorePolyTimeFn clkFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (hmax : CorePolyTimeFn maxFn) :
    CorePolyTimeFn (fun u =>
      (clkFn u).foldl (fun a b => capLen (stepFn b a u) (maxFn u)) (capLen (initFn u) (maxFn u))) := by
  rcases hmax with ⟨wm⟩
  have hinit' := core_capLen hinit ⟨wm⟩
  have hmax' : CorePolyTimeFn (fun p => maxFn (sndWord (sndWord p))) :=
    core_comp ⟨wm⟩ (core_snd_of core_snd)
  have hstep' := core_capLen hstep hmax'
  exact core_loopBits_bounded hclk hinit' hstep'
    (fun u acc => acc.length ≤ (maxFn u).length) wm.coeff wm.deg
    (fun u => capLen_length_le (initFn u) (maxFn u))
    (fun u _ acc hle => ⟨le_trans hle (wm.len_le u), capLen_length_le _ _⟩)

private theorem foldl_constBit_eq_rep {α : Type} (xs : List Bool) (f : α → α) (a : α) :
    xs.foldl (fun x _ => f x) a = (List.replicate xs.length true).foldl (fun x _ => f x) a := by
  induction xs generalizing a with
  | nil => rfl
  | cons _ xs ih => rw [List.foldl_cons, List.length_cons, List.replicate_succ, List.foldl_cons]; exact ih (f a)

private theorem foldl_encList_steps_eq {stepFn : Word → Word → Word → Word} {u rem0 maxW : Word} :
    ∀ (k : Nat) (ws : List Word) (acc : Word),
      ws.length ≤ k → (encList ws).length ≤ rem0.length → acc.length ≤ maxW.length →
      (List.replicate k true).foldl
        (fun st _ =>
          let rem := fstWord st
          if rem.isEmpty then st
          else pairWord (capLen (sndWord rem) rem0) (capLen (stepFn u (fstWord rem) (sndWord st)) maxW))
        (pairWord (encList ws) acc) =
      pairWord [] (ws.foldl (fun a e => capLen (stepFn u e a) maxW) acc) := by
  intro k
  induction k with
  | zero =>
      intro ws acc hlen _ _
      cases ws with
      | nil => rfl
      | cons _ _ => simp only [List.length_cons] at hlen; omega
  | succ k ih =>
      intro ws acc hlen hrem hacc
      cases ws with
      | nil =>
          simp only [List.replicate_succ, List.foldl_cons, fstWord_pairWord, encList_nil,
            List.isEmpty_nil, ↓reduceIte, List.foldl_nil]
          have ih0 := ih [] acc (Nat.zero_le k) hrem hacc
          simpa only [encList_nil, List.foldl_nil] using ih0
      | cons w ws =>
          rw [List.replicate_succ, List.foldl_cons, encList_cons, fstWord_pairWord]
          have hfal : (pairWord w (encList ws)).isEmpty = false := by
            rw [← encList_cons, encList_isEmpty_iff, List.isEmpty_cons]
          dsimp only
          rw [hfal]
          simp only [Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord]
          have hws_le : (encList ws).length ≤ rem0.length := by
            rw [encList_cons, pairWord_length] at hrem; omega
          rw [capLen_eq_of_le hws_le]
          exact ih ws (capLen (stepFn u w acc) maxW) (by simp only [List.length_cons] at hlen; omega)
            hws_le (capLen_length_le _ _)

/-- Computable step-bounded word-list folder backing `core_foldEncList`. -/
def foldEncListRun (stepFn : Word → Word → Word → Word) (u rem0 init maxW : Word) : Word :=
  sndWord (rem0.foldl
    (fun st _ =>
      let rem := fstWord st
      if rem.isEmpty then st
      else pairWord (capLen (sndWord rem) rem0)
        (capLen (stepFn u (fstWord rem) (sndWord st)) maxW))
    (pairWord rem0 (capLen init maxW)))

/-- Every bounded fold `foldEncListRun` over `CorePolyTimeFn` components lies in `CorePolyTimeFn`. -/
theorem core_foldEncList {remFn initFn maxFn : Word → Word} {stepFn : Word → Word → Word → Word}
    (hrem : CorePolyTimeFn remFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun q => stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))))
    (hmax : CorePolyTimeFn maxFn) :
    CorePolyTimeFn (fun u => foldEncListRun stepFn u (remFn u) (initFn u) (maxFn u)) := by
  let stStep : Bool → Word → Word → Word := fun _ st u =>
    let rem := fstWord st
    if rem.isEmpty then st
    else pairWord (capLen (sndWord rem) (remFn u))
      (capLen (stepFn u (fstWord rem) (sndWord st)) (maxFn u))
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
  have hremW := core_fst_of hacc
  have hremFst := core_fst_of hremW
  have hremSnd := core_snd_of hremW
  have hstSnd := core_snd_of hacc
  have hremU := core_comp hrem hu
  have hmaxU := core_comp hmax hu
  have hstepCall : CorePolyTimeFn (fun p =>
      stepFn (sndWord (sndWord p)) (fstWord (fstWord (fstWord (sndWord p)))) (sndWord (fstWord (sndWord p)))) :=
    (core_comp hstep (core_pair hu (core_pair hremFst hstSnd))).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstStep : CorePolyTimeFn (fun p => stStep ((fstWord p).headD false)
      (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hremW) hacc
      (core_pair (core_capLen hremSnd hremU) (core_capLen hstepCall hmaxU))).of_eq fun p => by
      dsimp only [stStep]
      cases (fstWord (fstWord (sndWord p))).isEmpty <;> simp
  let totMax : Word → Word := fun u =>
    List.replicate (2 * (remFn u).length + (maxFn u).length + 1) true
  have htotMax : CorePolyTimeFn totMax := by
    let r1 := core_repTrueLen hrem
    let r2 := core_consBit_of (core_repTrueLen hmax) true
    exact (core_append (core_append r1 r1) r2).of_eq fun u => by
      simp only [totMax, ← List.replicate_succ, ← List.replicate_add]
      congr 1; omega
  have hfold := core_foldBounded hrem (core_pair hrem (core_capLen hinit hmax)) hstStep htotMax
  refine (core_snd_of hfold).of_eq fun u => ?_
  have hinv : ∀ (xs : List Bool) (st : Word), st.length ≤ (totMax u).length →
      xs.foldl (fun a b => capLen (stStep b a u) (totMax u)) st =
        xs.foldl (fun a b => stStep b a u) st := by
    intro xs
    induction xs with
    | nil => intro st _; rfl
    | cons b bs ih =>
        intro st hst
        simp only [List.foldl_cons]
        have hnxt : (stStep b st u).length ≤ (totMax u).length := by
          dsimp only [stStep]
          split_ifs with h
          · exact hst
          · rw [pairWord_length]
            have h1 := capLen_length_le (sndWord (fstWord st)) (remFn u)
            have h2 := capLen_length_le (stepFn u (fstWord (fstWord st)) (sndWord st)) (maxFn u)
            simp only [totMax, List.length_replicate]; omega
        rw [capLen_eq_of_le hnxt]
        exact ih (stStep b st u) hnxt
  have hinit_le : (pairWord (remFn u) (capLen (initFn u) (maxFn u))).length ≤ (totMax u).length := by
    rw [pairWord_length]
    have hcap := capLen_length_le (initFn u) (maxFn u)
    simp only [totMax, List.length_replicate]; omega
  rw [capLen_eq_of_le hinit_le]
  exact congrArg sndWord (hinv (remFn u) _ hinit_le)

/-- Semantic characterization of `foldEncListRun` when `rem0 = encList ws`. -/
theorem foldEncListRun_eq {stepFn : Word → Word → Word → Word} {u rem0 init maxW : Word}
    {ws : List Word} (hrem : rem0 = encList ws) :
    foldEncListRun stepFn u rem0 init maxW =
      ws.foldl (fun a e => capLen (stepFn u e a) maxW) (capLen init maxW) := by
  unfold foldEncListRun
  rw [hrem, foldl_constBit_eq_rep]
  rw [foldl_encList_steps_eq (encList ws).length ws (capLen init maxW)
    (encList_length_ge ws) le_rfl (capLen_length_le init maxW), sndWord_pairWord]

/-- Removing `capLen` inside `List.foldl` under an invariant `Inv` bounded by `maxW.length`. -/
theorem foldl_capLen_eq_of_inv {stepFn : Word → Word → Word → Word} {u maxW : Word}
    (Inv : Word → Prop) (hStep : ∀ e a, Inv a → Inv (stepFn u e a) ∧ (stepFn u e a).length ≤ maxW.length)
    (ws : List Word) (init : Word) (hInit : Inv init) (hInitLen : init.length ≤ maxW.length) :
    ws.foldl (fun a e => capLen (stepFn u e a) maxW) (capLen init maxW) =
      ws.foldl (fun a e => stepFn u e a) init := by
  rw [capLen_eq_of_le hInitLen]
  induction ws generalizing init with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.foldl_cons]
      have ⟨hI, hL⟩ := hStep w init hInit
      rw [capLen_eq_of_le hL]
      exact ih (stepFn u w init) hI hL

private theorem encList_reverse_length (ws : List Word) :
    (encList ws.reverse).length = (encList ws).length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      rw [List.reverse_cons, encList_append, encList_cons, encList_cons, encList_nil,
        List.length_append, ih, pairWord_length, pairWord_length, List.length_nil]
      omega

/-- Computable `encList` reversal matching `encList ws ↦ encList ws.reverse`. -/
def revEncListW (w : Word) : Word :=
  foldEncListRun (fun _ elem acc => pairWord elem acc) w w [] w

/-- `revEncListW` lies in `CorePolyTimeFn`. -/
theorem core_revEncList {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => revEncListW (f x)) := by
  have hrev : CorePolyTimeFn revEncListW :=
    core_foldEncList core_id (core_const [])
      (core_pair (core_fst_of core_snd) (core_snd_of core_snd)) core_id
  exact core_comp hrev hf

/-- `revEncListW (encList ws) = encList ws.reverse`. -/
theorem revEncListW_eq (ws : List Word) : revEncListW (encList ws) = encList ws.reverse := by
  unfold revEncListW
  rw [foldEncListRun_eq rfl, capLen_eq_of_le (Nat.zero_le _)]
  have hinv : ∀ (as acc : List Word), (encList acc).length + (encList as).length = (encList ws).length →
      as.foldl (fun a e => capLen (pairWord e a) (encList ws)) (encList acc) =
        encList (as.reverse ++ acc) := by
    intro as
    induction as with
    | nil =>
        intro acc _
        simp only [List.foldl_nil, List.reverse_nil, List.nil_append]
    | cons a as ih =>
        intro acc hlen
        simp only [List.foldl_cons]
        have hlen' : (encList (a :: acc)).length + (encList as).length = (encList ws).length := by
          rw [encList_cons, pairWord_length] at hlen ⊢
          omega
        have hcap : (pairWord a (encList acc)).length ≤ (encList ws).length := by
          change (encList (a :: acc)).length ≤ (encList ws).length
          omega
        rw [capLen_eq_of_le hcap]
        have ih' := ih (a :: acc) hlen'
        simpa only [encList_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using ih'
  simpa only [encList_nil, List.append_nil] using hinv ws [] (by simp)

private theorem foldl_listGetDW_eq :
    ∀ (ws : List Word) (i : Nat) (defVal maxW : Word),
      (∀ w ∈ ws, (pairWord [] (pairWord [true] w)).length ≤ maxW.length) →
      2 * i + defVal.length + 5 ≤ maxW.length →
      sndWord (sndWord (ws.foldl
        (fun a e => capLen (
          let remIdx := fstWord a
          let res := sndWord a
          let found := fstWord res
          if found.headD false then a
          else if remIdx.isEmpty then pairWord [] (pairWord [true] e)
          else pairWord remIdx.tail (pairWord [false] defVal)) maxW)
        (pairWord (List.replicate i true) (pairWord [false] defVal)))) =
      ws[i]?.getD defVal := by
  intro ws
  induction ws with
  | nil =>
      intro i defVal _ _ _
      simp only [List.foldl_nil, sndWord_pairWord, List.getElem?_nil, Option.getD_none]
  | cons w ws ih =>
      intro i defVal maxW hw hdef
      simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
        Bool.false_eq_true, ↓reduceIte]
      cases i with
      | zero =>
          simp only [List.replicate_zero, List.isEmpty_nil, ↓reduceIte,
            List.getElem?_cons_zero, Option.getD_some]
          have hw0 := hw w (by simp)
          rw [capLen_eq_of_le hw0]
          have hconst : ∀ (rs : List Word),
              rs.foldl (fun a e => capLen (
                let remIdx := fstWord a
                let res := sndWord a
                let found := fstWord res
                if found.headD false then a
                else if remIdx.isEmpty then pairWord [] (pairWord [true] e)
                else pairWord remIdx.tail (pairWord [false] defVal)) maxW)
                (pairWord [] (pairWord [true] w)) =
              pairWord [] (pairWord [true] w) := by
            intro rs
            induction rs with
            | nil => rfl
            | cons r rs ihr =>
                simp only [List.foldl_cons, fstWord_pairWord, sndWord_pairWord, List.headD_cons,
                  ↓reduceIte, capLen_eq_of_le hw0]
                exact ihr
          rw [hconst ws, sndWord_pairWord, sndWord_pairWord]
      | succ i =>
          simp only [List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, List.getElem?_cons_succ]
          have hst_le : (pairWord (List.replicate i true) (pairWord [false] defVal)).length ≤
              maxW.length := by
            rw [pairWord_length, pairWord_length, List.length_replicate, List.length_singleton]
            omega
          rw [capLen_eq_of_le hst_le]
          exact ih i defVal maxW (fun u hu => hw u (by simp [hu])) (by omega)

/-- Computable indexed lookup in an `encList`-encoded list using unary index `idxW`. -/
def listGetDW (idxW xsW defW : Word) : Word :=
  sndWord (sndWord (foldEncListRun
    (fun u elem acc =>
      let remIdx := fstWord acc
      let res := sndWord acc
      let found := fstWord res
      if found.headD false then acc
      else if remIdx.isEmpty then pairWord [] (pairWord [true] elem)
      else pairWord remIdx.tail (pairWord [false] (sndWord (sndWord u))))
    (pairWord idxW (pairWord xsW defW)) xsW (pairWord idxW (pairWord [false] defW))
    (List.replicate (2 * idxW.length + xsW.length + defW.length + 10) true)))

private theorem listGetDW_coreBase :
    CorePolyTimeFn (fun p => listGetDW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  let idxF : Word → Word := fun p => fstWord p
  let xsF : Word → Word := fun p => fstWord (sndWord p)
  let defF : Word → Word := fun p => sndWord (sndWord p)
  have hidxF : CorePolyTimeFn idxF := core_fst_of core_id
  have hxsF : CorePolyTimeFn xsF := core_fst_of core_snd
  have hdefF : CorePolyTimeFn defF := core_snd_of core_snd
  let stepFn : Word → Word → Word → Word := fun u elem acc =>
    let remIdx := fstWord acc
    let res := sndWord acc
    let found := fstWord res
    if found.headD false then acc
    else if remIdx.isEmpty then pairWord [] (pairWord [true] elem)
    else pairWord remIdx.tail (pairWord [false] (sndWord (sndWord u)))
  have hstep : CorePolyTimeFn (fun q => stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have hqDef : CorePolyTimeFn (fun q : Word => sndWord (sndWord (fstWord q))) :=
      core_snd_of (core_snd_of (core_fst_of core_id))
    have hqE : CorePolyTimeFn (fun q : Word => fstWord (sndWord q)) := core_fst_of core_snd
    have hqA : CorePolyTimeFn (fun q : Word => sndWord (sndWord q)) := core_snd_of core_snd
    have hrem := core_fst_of hqA
    have hfound := core_fst_of (core_snd_of hqA)
    have hfoundHead : CorePolyTimeFn (fun q => match fstWord (sndWord (sndWord (sndWord q))) with
        | [] => [] | b :: _ => [b]) :=
      (core_ite (core_isNil_of hfound) (core_const [])
        (core_eq hfound (core_consBit_of (core_tailW_of hfound) true))).of_eq fun q => by
        cases fstWord (sndWord (sndWord (sndWord q))) with
        | nil => rfl
        | cons b bs => cases b <;> simp
    exact (core_ite hfoundHead hqA
      (core_ite (core_isNil_of hrem) (core_pair (core_const []) (core_pair (core_const [true]) hqE))
        (core_pair (core_tailW_of hrem) (core_pair (core_const [false]) hqDef)))).of_eq fun q => by
      dsimp only [stepFn]
      cases fstWord (sndWord (sndWord (sndWord q))) with
      | nil =>
          simp only [List.headD_nil, Bool.false_eq_true, ↓reduceIte]
          cases (fstWord (sndWord (sndWord q))).isEmpty <;> simp
      | cons b _ =>
          cases b
          · simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte]
            cases (fstWord (sndWord (sndWord q))).isEmpty <;> simp
          · simp
  let maxFn : Word → Word := fun p =>
    List.replicate (2 * (idxF p).length + (xsF p).length + (defF p).length + 10) true
  have hmax : CorePolyTimeFn maxFn := by
    let rI := core_repTrueLen hidxF
    let rX := core_repTrueLen hxsF
    let rD := core_repTrueLen hdefF
    exact (core_append (core_append (core_append rI rI) (core_append rX rD))
      (core_const (List.replicate 10 true))).of_eq fun p => by
      simp only [maxFn, ← List.replicate_add]
      congr 1; omega
  have hfold := core_foldEncList hxsF (core_pair hidxF (core_pair (core_const [false]) hdefF)) hstep hmax
  refine (core_snd_of (core_snd_of hfold)).of_eq fun p => ?_
  simp only [listGetDW, foldEncListRun, stepFn, idxF, xsF, defF, maxFn, sndWord_pairWord]

/-- Composition wrapper for `listGetDW` in `CorePolyTimeFn`. -/
theorem core_listGetD {idxFn xsFn defFn : Word → Word}
    (hi : CorePolyTimeFn idxFn) (hx : CorePolyTimeFn xsFn) (hd : CorePolyTimeFn defFn) :
    CorePolyTimeFn (fun x => listGetDW (idxFn x) (xsFn x) (defFn x)) :=
  (core_comp listGetDW_coreBase (core_pair hi (core_pair hx hd))).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

private theorem encList_mem_length_le : ∀ {ws : List Word} {w : Word},
    w ∈ ws → w.length ≤ (encList ws).length
  | [], _, h => by simp at h
  | a :: as, w, h => by
      rw [encList_cons, pairWord_length]
      rcases List.mem_cons.mp h with rfl | hmem
      · omega
      · exact le_trans (encList_mem_length_le hmem) (by omega)

/-- `listGetDW` recovers `ws[i]?.getD defW` from unary `List.replicate i true` and `encList ws`. -/
theorem listGetDW_eq (i : Nat) (ws : List Word) (defW : Word) :
    listGetDW (List.replicate i true) (encList ws) defW = ws[i]?.getD defW := by
  unfold listGetDW
  rw [foldEncListRun_eq rfl]
  simp only [sndWord_pairWord]
  have hmax : (pairWord (List.replicate i true) (pairWord [false] defW)).length ≤
      (List.replicate (2 * (List.replicate i true).length + (encList ws).length + defW.length + 10) true).length := by
    rw [pairWord_length, pairWord_length, List.length_replicate, List.length_replicate, List.length_singleton]
    omega
  rw [capLen_eq_of_le hmax]
  apply foldl_listGetDW_eq ws i defW
  · intro w hw
    have hle := encList_mem_length_le hw
    rw [pairWord_length, pairWord_length, List.length_nil, List.length_singleton,
      List.length_replicate, List.length_replicate]
    omega
  · rw [List.length_replicate, List.length_replicate]; omega

end CoreListAndUnary

/-! ### Part 3: Prefix Token Codec, Well-Typed Index Bounds, and Single-Pass Term Operations -/

section CoreTokenTerms

/-- Construct an `ELLTok` word for `.var i` (tag `0`). -/
def tokVar (i : Nat) : Word := pairWord [] (List.replicate i true)
/-- Construct an `ELLTok` word for `.unit` (tag `1`). -/
def tokUnit : Word := pairWord (List.replicate 1 true) []
/-- Construct an `ELLTok` word for `.lam` (tag `2`). -/
def tokLam : Word := pairWord (List.replicate 2 true) []
/-- Construct an `ELLTok` word for `.tlam` (tag `3`). -/
def tokTlam : Word := pairWord (List.replicate 3 true) []
/-- Construct an `ELLTok` word for `.tapp` (tag `4`). -/
def tokTapp : Word := pairWord (List.replicate 4 true) []
/-- Construct an `ELLTok` word for `.app` (tag `5`). -/
def tokApp : Word := pairWord (List.replicate 5 true) []
/-- Construct an `ELLTok` word for `.pair` (tag `6`). -/
def tokPair : Word := pairWord (List.replicate 6 true) []
/-- Construct an `ELLTok` word for `.letPair` (tag `7`). -/
def tokLetPair : Word := pairWord (List.replicate 7 true) []
/-- Construct an `ELLTok` word for `.letUnit` (tag `8`). -/
def tokLetUnit : Word := pairWord (List.replicate 8 true) []
/-- Construct an `ELLTok` word for `.letBang` (tag `9`). -/
def tokLetBang : Word := pairWord (List.replicate 9 true) []
/-- Construct an `ELLTok` word for `.box xs` (tag `10`). -/
def tokBox (xs : List Nat) : Word := pairWord (List.replicate 10 true) (encNatList xs)

/-- Preorder prefix token stream encoding an `ELLTerm`. -/
def encTokens : ELLTerm → List Word
  | .var i => [tokVar i]
  | .unit => [tokUnit]
  | .lam t => tokLam :: encTokens t
  | .tlam t => tokTlam :: encTokens t
  | .tapp t => tokTapp :: encTokens t
  | .app t u => tokApp :: encTokens t ++ encTokens u
  | .pair t u => tokPair :: encTokens t ++ encTokens u
  | .letPair p t => tokLetPair :: encTokens p ++ encTokens t
  | .letUnit u t => tokLetUnit :: encTokens u ++ encTokens t
  | .letBang e t => tokLetBang :: encTokens e ++ encTokens t
  | .box xs body => tokBox xs :: encTokens body

/-- Canonical flat `Word` encoding of an `ELLTerm` as `encList (encTokens t)`. -/
def encTermW (t : ELLTerm) : Word := encList (encTokens t)

/-- `encTermW` distributes over `encTokens` prefix lists via `encList`. -/
theorem encTermW_eq (t : ELLTerm) : encTermW t = encList (encTokens t) := rfl

private theorem tokTag_len_eq {n m : Nat} {a b : Word}
    (h : pairWord (List.replicate n true) a = pairWord (List.replicate m true) b) : n = m := by
  have := congrArg (fun w => (fstWord w).length) h
  simpa only [fstWord_pairWord, List.length_replicate] using this

private theorem tokVar_inj {i j : Nat} (h : tokVar i = tokVar j) : i = j := by
  have := congrArg sndWord h
  simpa only [tokVar, sndWord_pairWord] using replicate_true_inj this

private theorem tokBox_inj {xs ys : List Nat} (h : tokBox xs = tokBox ys) : xs = ys := by
  have := congrArg sndWord h
  simpa only [tokBox, sndWord_pairWord] using encNatList_inj this

private def ellTermTag : ELLTerm → Nat
  | .var _ => 0
  | .unit => 1
  | .lam _ => 2
  | .tlam _ => 3
  | .tapp _ => 4
  | .app _ _ => 5
  | .pair _ _ => 6
  | .letPair _ _ => 7
  | .letUnit _ _ => 8
  | .letBang _ _ => 9
  | .box _ _ => 10

private theorem encTokens_headTag (t : ELLTerm) (r : List Word) :
    ((fstWord ((encTokens t ++ r).headD [])).length) = ellTermTag t := by
  cases t <;>
    simp [encTokens, ellTermTag, tokVar, tokUnit, tokLam, tokTlam, tokTapp, tokApp,
      tokPair, tokLetPair, tokLetUnit, tokLetBang, tokBox]

private theorem encTokens_prefix_sameTag :
    ∀ (t₁ t₂ : ELLTerm) (r₁ r₂ : List Word),
      encTokens t₁ ++ r₁ = encTokens t₂ ++ r₂ → t₁ = t₂ ∧ r₁ = r₂ := by
  intro t₁
  induction t₁ with
  | var i =>
      intro t₂ r₁ r₂ h
      have htag : ellTermTag (.var i) = ellTermTag t₂ := by
        rw [← encTokens_headTag (.var i) r₁, h, encTokens_headTag t₂ r₂]
      cases t₂ with
      | var j =>
          simp only [encTokens, List.singleton_append, List.cons.injEq] at h
          exact ⟨congrArg ELLTerm.var (tokVar_inj h.1), h.2⟩
      | _ => simp [ellTermTag] at htag
  | unit =>
      intro t₂ r₁ r₂ h
      have htag : ellTermTag .unit = ellTermTag t₂ := by
        rw [← encTokens_headTag .unit r₁, h, encTokens_headTag t₂ r₂]
      cases t₂ with
      | unit =>
          simp only [encTokens, List.singleton_append, List.cons.injEq] at h
          exact ⟨rfl, h.2⟩
      | _ => simp [ellTermTag] at htag
  | lam t₁ ih =>
      intro t₂ r₁ r₂ h
      have htag : ellTermTag (.lam t₁) = ellTermTag t₂ := by
        rw [← encTokens_headTag (.lam t₁) r₁, h, encTokens_headTag t₂ r₂]
      cases t₂ with
      | lam t₂ =>
          simp only [encTokens, List.cons_append, List.cons.injEq] at h
          obtain ⟨ht, hr⟩ := ih t₂ r₁ r₂ h.2
          exact ⟨congrArg ELLTerm.lam ht, hr⟩
      | _ => simp [ellTermTag] at htag
  | tlam t₁ ih =>
      intro t₂ r₁ r₂ h
      have htag : ellTermTag (.tlam t₁) = ellTermTag t₂ := by
        rw [← encTokens_headTag (.tlam t₁) r₁, h, encTokens_headTag t₂ r₂]
      cases t₂ with
      | tlam t₂ =>
          simp only [encTokens, List.cons_append, List.cons.injEq] at h
          obtain ⟨ht, hr⟩ := ih t₂ r₁ r₂ h.2
          exact ⟨congrArg ELLTerm.tlam ht, hr⟩
      | _ => simp [ellTermTag] at htag
  | tapp t₁ ih =>
      intro t₂ r₁ r₂ h
      have htag : ellTermTag (.tapp t₁) = ellTermTag t₂ := by
        rw [← encTokens_headTag (.tapp t₁) r₁, h, encTokens_headTag t₂ r₂]
      cases t₂ with
      | tapp t₂ =>
          simp only [encTokens, List.cons_append, List.cons.injEq] at h
          obtain ⟨ht, hr⟩ := ih t₂ r₁ r₂ h.2
          exact ⟨congrArg ELLTerm.tapp ht, hr⟩
      | _ => simp [ellTermTag] at htag
  | box xs₁ b₁ ih =>
      intro t₂ r₁ r₂ h
      have htag : ellTermTag (.box xs₁ b₁) = ellTermTag t₂ := by
        rw [← encTokens_headTag (.box xs₁ b₁) r₁, h, encTokens_headTag t₂ r₂]
      cases t₂ with
      | box xs₂ b₂ =>
          simp only [encTokens, List.cons_append, List.cons.injEq] at h
          obtain ⟨hb, hr⟩ := ih b₂ r₁ r₂ h.2
          exact ⟨congrArg₂ ELLTerm.box (tokBox_inj h.1) hb, hr⟩
      | _ => simp [ellTermTag] at htag
  | app t₁ u₁ iht ihu =>
      intro t₂ r₁ r₂ h
      have htag : ellTermTag (.app t₁ u₁) = ellTermTag t₂ := by
        rw [← encTokens_headTag (.app t₁ u₁) r₁, h, encTokens_headTag t₂ r₂]
      cases t₂ with
      | app t₂ u₂ =>
          simp only [encTokens, List.cons_append, List.cons.injEq, List.append_assoc] at h
          obtain ⟨ht, hrest⟩ := iht t₂ (encTokens u₁ ++ r₁) (encTokens u₂ ++ r₂) h.2
          obtain ⟨hu, hr⟩ := ihu u₂ r₁ r₂ hrest
          exact ⟨congrArg₂ ELLTerm.app ht hu, hr⟩
      | _ => simp [ellTermTag] at htag
  | pair t₁ u₁ iht ihu =>
      intro t₂ r₁ r₂ h
      have htag : ellTermTag (.pair t₁ u₁) = ellTermTag t₂ := by
        rw [← encTokens_headTag (.pair t₁ u₁) r₁, h, encTokens_headTag t₂ r₂]
      cases t₂ with
      | pair t₂ u₂ =>
          simp only [encTokens, List.cons_append, List.cons.injEq, List.append_assoc] at h
          obtain ⟨ht, hrest⟩ := iht t₂ (encTokens u₁ ++ r₁) (encTokens u₂ ++ r₂) h.2
          obtain ⟨hu, hr⟩ := ihu u₂ r₁ r₂ hrest
          exact ⟨congrArg₂ ELLTerm.pair ht hu, hr⟩
      | _ => simp [ellTermTag] at htag
  | letPair t₁ u₁ iht ihu =>
      intro t₂ r₁ r₂ h
      have htag : ellTermTag (.letPair t₁ u₁) = ellTermTag t₂ := by
        rw [← encTokens_headTag (.letPair t₁ u₁) r₁, h, encTokens_headTag t₂ r₂]
      cases t₂ with
      | letPair t₂ u₂ =>
          simp only [encTokens, List.cons_append, List.cons.injEq, List.append_assoc] at h
          obtain ⟨ht, hrest⟩ := iht t₂ (encTokens u₁ ++ r₁) (encTokens u₂ ++ r₂) h.2
          obtain ⟨hu, hr⟩ := ihu u₂ r₁ r₂ hrest
          exact ⟨congrArg₂ ELLTerm.letPair ht hu, hr⟩
      | _ => simp [ellTermTag] at htag
  | letUnit t₁ u₁ iht ihu =>
      intro t₂ r₁ r₂ h
      have htag : ellTermTag (.letUnit t₁ u₁) = ellTermTag t₂ := by
        rw [← encTokens_headTag (.letUnit t₁ u₁) r₁, h, encTokens_headTag t₂ r₂]
      cases t₂ with
      | letUnit t₂ u₂ =>
          simp only [encTokens, List.cons_append, List.cons.injEq, List.append_assoc] at h
          obtain ⟨ht, hrest⟩ := iht t₂ (encTokens u₁ ++ r₁) (encTokens u₂ ++ r₂) h.2
          obtain ⟨hu, hr⟩ := ihu u₂ r₁ r₂ hrest
          exact ⟨congrArg₂ ELLTerm.letUnit ht hu, hr⟩
      | _ => simp [ellTermTag] at htag
  | letBang t₁ u₁ iht ihu =>
      intro t₂ r₁ r₂ h
      have htag : ellTermTag (.letBang t₁ u₁) = ellTermTag t₂ := by
        rw [← encTokens_headTag (.letBang t₁ u₁) r₁, h, encTokens_headTag t₂ r₂]
      cases t₂ with
      | letBang t₂ u₂ =>
          simp only [encTokens, List.cons_append, List.cons.injEq, List.append_assoc] at h
          obtain ⟨ht, hrest⟩ := iht t₂ (encTokens u₁ ++ r₁) (encTokens u₂ ++ r₂) h.2
          obtain ⟨hu, hr⟩ := ihu u₂ r₁ r₂ hrest
          exact ⟨congrArg₂ ELLTerm.letBang ht hu, hr⟩
      | _ => simp [ellTermTag] at htag

/-- Prefix uniqueness of `encTokens`: equal streams with arbitrary tails determine equal terms and tails. -/
theorem encTokens_prefix_inj (t₁ t₂ : ELLTerm) (r₁ r₂ : List Word)
    (h : encTokens t₁ ++ r₁ = encTokens t₂ ++ r₂) : t₁ = t₂ ∧ r₁ = r₂ :=
  encTokens_prefix_sameTag t₁ t₂ r₁ r₂ h

/-- `encTokens` is injective on `ELLTerm`. -/
theorem encTokens_inj {t₁ t₂ : ELLTerm} (h : encTokens t₁ = encTokens t₂) : t₁ = t₂ :=
  (encTokens_prefix_inj t₁ t₂ [] [] (by simpa only [List.append_nil] using h)).1

/-- `encTermW` is injective on `ELLTerm`. -/
theorem encTermW_inj {t₁ t₂ : ELLTerm} (h : encTermW t₁ = encTermW t₂) : t₁ = t₂ :=
  encTokens_inj (encList_inj h)

/-- Maximum natural number in a list (`0` for empty list). -/
def listMax : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMax xs)

/-- Every member of `xs` is at most `listMax xs`. -/
theorem le_listMax_of_mem : ∀ {xs : List Nat} {x : Nat}, x ∈ xs → x ≤ listMax xs
  | [], _, h => by simp at h
  | y :: ys, x, h => by
      rcases List.mem_cons.mp h with rfl | hmem
      · exact le_max_left _ _
      · exact le_trans (le_listMax_of_mem hmem) (le_max_right _ _)

/-- Maximum variable or box-capture index occurring anywhere in `t`. -/
def maxIdx : ELLTerm → Nat
  | .var i => i
  | .unit => 0
  | .lam t | .tlam t | .tapp t => maxIdx t
  | .app t u | .pair t u | .letPair t u | .letUnit t u | .letBang t u => max (maxIdx t) (maxIdx u)
  | .box xs body => max (listMax xs) (maxIdx body)

private theorem listMax_le_of_captureTyping :
    ∀ {Δ : List ELLTy} {xs : List Nat} {As : List ELLTy},
      CaptureTyping Δ xs As → listMax xs ≤ Δ.length ∧ xs.length = As.length
  | _, [], [], .nil => ⟨Nat.zero_le _, rfl⟩
  | Δ, x :: xs, A :: As, .cons hx hxs => by
      have ⟨hm, hl⟩ := listMax_le_of_captureTyping hxs
      have hlt : x < Δ.length := by
        rcases Nat.lt_or_ge x Δ.length with h1 | h2
        · exact h1
        · rw [List.getElem?_eq_none h2] at hx; cases hx
      simp only [listMax, List.length_cons]
      exact ⟨max_le (Nat.le_of_lt hlt) hm, congrArg Nat.succ hl⟩

/-- Any well-typed term `HasType Δ Γ t A` has `maxIdx t ≤ Δ.length + Γ.length + 2 * fullSize t`. -/
theorem maxIdx_le_of_hasType {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (h : HasType Δ Γ t A) : maxIdx t ≤ Δ.length + Γ.length + 2 * fullSize t := by
  induction h with
  | @var _ Γ' i _ hi =>
      rcases Nat.lt_or_ge i Γ'.length with hlt | hge
      · simp only [maxIdx, fullSize]; omega
      · rw [List.getElem?_eq_none hge] at hi; cases hi
  | lam _ ih => simp only [maxIdx, fullSize, List.length_cons] at ih ⊢; omega
  | app hs _ _ ih1 ih2 | pair hs _ _ ih1 ih2 | letUnit hs _ _ ih1 ih2 =>
      obtain ⟨h1, h2⟩ := hs.lengths
      simp only [maxIdx, fullSize]
      omega
  | letPair hs _ _ ih1 ih2 =>
      obtain ⟨h1, h2⟩ := hs.lengths
      simp only [maxIdx, fullSize, List.length_cons] at ih2 ⊢
      omega
  | unit => simp only [maxIdx]; exact Nat.zero_le _
  | tlam _ ih => simp only [maxIdx, fullSize, List.length_map] at ih ⊢; omega
  | tapp _ ih => simp only [maxIdx, fullSize] at ih ⊢; omega
  | @box Δ' _ xs As body _ hcap _ ihb =>
      obtain ⟨hm, hl⟩ := listMax_le_of_captureTyping hcap
      simp only [maxIdx, fullSize, List.length_nil, List.length_map, Nat.zero_add] at ihb ⊢
      omega
  | letBang hs _ _ ih1 ih2 =>
      obtain ⟨h1, h2⟩ := hs.lengths
      simp only [maxIdx, fullSize, List.length_cons] at ih2 ⊢
      omega

/-- Bit-length bound on `encNatList xs` in terms of `xs.length` and `listMax xs`. -/
theorem encNatList_length_le :
    ∀ xs : List Nat, (encNatList xs).length ≤ xs.length * (2 * listMax xs + 5)
  | [] => Nat.zero_le _
  | x :: xs => by
      have ih := encNatList_length_le xs
      have hx : x ≤ listMax (x :: xs) := le_max_left _ _
      have hxs : listMax xs ≤ listMax (x :: xs) := le_max_right _ _
      have hm : xs.length * (2 * listMax xs + 5) ≤ xs.length * (2 * listMax (x :: xs) + 5) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [encNatList_cons, pairWord_length, List.length_replicate, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- Bit-length bound on `encTermW t` in terms of `fullSize t` and `maxIdx t`. -/
theorem encTermW_length_le_of_maxIdx (t : ELLTerm) :
    (encTermW t).length ≤ fullSize t * (4 * maxIdx t + 70) := by
  induction t with
  | var i =>
      simp only [encTermW, encTokens, encList_cons, encList_nil, pairWord_length, tokVar,
        List.length_nil, List.length_replicate, fullSize, maxIdx]
      omega
  | unit =>
      simp only [encTermW, encTokens, encList_cons, encList_nil, pairWord_length, tokUnit,
        List.length_nil, List.length_replicate, fullSize, maxIdx]
      omega
  | lam t ih =>
      simp only [encTermW, encTokens, encList_cons, pairWord_length, tokLam, List.length_nil,
        List.length_replicate, fullSize, maxIdx] at ih ⊢
      rw [Nat.add_mul, Nat.one_mul]; omega
  | tlam t ih =>
      simp only [encTermW, encTokens, encList_cons, pairWord_length, tokTlam, List.length_nil,
        List.length_replicate, fullSize, maxIdx] at ih ⊢
      rw [Nat.add_mul, Nat.one_mul]; omega
  | tapp t ih =>
      simp only [encTermW, encTokens, encList_cons, pairWord_length, tokTapp, List.length_nil,
        List.length_replicate, fullSize, maxIdx] at ih ⊢
      rw [Nat.add_mul, Nat.one_mul]; omega
  | app t u iht ihu =>
      have h1 : fullSize t * (4 * maxIdx t + 70) ≤ fullSize t * (4 * max (maxIdx t) (maxIdx u) + 70) :=
        Nat.mul_le_mul_left _ (by have := le_max_left (maxIdx t) (maxIdx u); omega)
      have h2 : fullSize u * (4 * maxIdx u + 70) ≤ fullSize u * (4 * max (maxIdx t) (maxIdx u) + 70) :=
        Nat.mul_le_mul_left _ (by have := le_max_right (maxIdx t) (maxIdx u); omega)
      simp only [encTermW, encTokens, encList_cons, encList_append, pairWord_length, List.length_append,
        tokApp, List.length_nil, List.length_replicate, fullSize, maxIdx] at iht ihu ⊢
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | pair t u iht ihu =>
      have h1 : fullSize t * (4 * maxIdx t + 70) ≤ fullSize t * (4 * max (maxIdx t) (maxIdx u) + 70) :=
        Nat.mul_le_mul_left _ (by have := le_max_left (maxIdx t) (maxIdx u); omega)
      have h2 : fullSize u * (4 * maxIdx u + 70) ≤ fullSize u * (4 * max (maxIdx t) (maxIdx u) + 70) :=
        Nat.mul_le_mul_left _ (by have := le_max_right (maxIdx t) (maxIdx u); omega)
      simp only [encTermW, encTokens, encList_cons, encList_append, pairWord_length, List.length_append,
        tokPair, List.length_nil, List.length_replicate, fullSize, maxIdx] at iht ihu ⊢
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | letPair t u iht ihu =>
      have h1 : fullSize t * (4 * maxIdx t + 70) ≤ fullSize t * (4 * max (maxIdx t) (maxIdx u) + 70) :=
        Nat.mul_le_mul_left _ (by have := le_max_left (maxIdx t) (maxIdx u); omega)
      have h2 : fullSize u * (4 * maxIdx u + 70) ≤ fullSize u * (4 * max (maxIdx t) (maxIdx u) + 70) :=
        Nat.mul_le_mul_left _ (by have := le_max_right (maxIdx t) (maxIdx u); omega)
      simp only [encTermW, encTokens, encList_cons, encList_append, pairWord_length, List.length_append,
        tokLetPair, List.length_nil, List.length_replicate, fullSize, maxIdx] at iht ihu ⊢
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | letUnit t u iht ihu =>
      have h1 : fullSize t * (4 * maxIdx t + 70) ≤ fullSize t * (4 * max (maxIdx t) (maxIdx u) + 70) :=
        Nat.mul_le_mul_left _ (by have := le_max_left (maxIdx t) (maxIdx u); omega)
      have h2 : fullSize u * (4 * maxIdx u + 70) ≤ fullSize u * (4 * max (maxIdx t) (maxIdx u) + 70) :=
        Nat.mul_le_mul_left _ (by have := le_max_right (maxIdx t) (maxIdx u); omega)
      simp only [encTermW, encTokens, encList_cons, encList_append, pairWord_length, List.length_append,
        tokLetUnit, List.length_nil, List.length_replicate, fullSize, maxIdx] at iht ihu ⊢
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | letBang t u iht ihu =>
      have h1 : fullSize t * (4 * maxIdx t + 70) ≤ fullSize t * (4 * max (maxIdx t) (maxIdx u) + 70) :=
        Nat.mul_le_mul_left _ (by have := le_max_left (maxIdx t) (maxIdx u); omega)
      have h2 : fullSize u * (4 * maxIdx u + 70) ≤ fullSize u * (4 * max (maxIdx t) (maxIdx u) + 70) :=
        Nat.mul_le_mul_left _ (by have := le_max_right (maxIdx t) (maxIdx u); omega)
      simp only [encTermW, encTokens, encList_cons, encList_append, pairWord_length, List.length_append,
        tokLetBang, List.length_nil, List.length_replicate, fullSize, maxIdx] at iht ihu ⊢
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  | box xs body ih =>
      have hnl := encNatList_length_le xs
      have hxm : xs.length * (2 * listMax xs + 5) ≤ xs.length * (2 * max (listMax xs) (maxIdx body) + 5) :=
        Nat.mul_le_mul_left _ (by have := le_max_left (listMax xs) (maxIdx body); omega)
      have hbm : fullSize body * (4 * maxIdx body + 70) ≤
          fullSize body * (4 * max (listMax xs) (maxIdx body) + 70) :=
        Nat.mul_le_mul_left _ (by have := le_max_right (listMax xs) (maxIdx body); omega)
      have hmul2 : 2 * (xs.length * (2 * max (listMax xs) (maxIdx body) + 5)) ≤
          xs.length * (4 * max (listMax xs) (maxIdx body) + 70) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 xs.length, Nat.mul_assoc]
        exact Nat.mul_le_mul_left xs.length (by omega)
      simp only [encTermW, encTokens, encList_cons, pairWord_length, tokBox, List.length_replicate,
        fullSize, maxIdx] at ih ⊢
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
      omega

/-- Closed well-typed terms `HasType [] [] t A` have quadratic bit-length
`(encTermW t).length ≤ 80 * (fullSize t + 1) ^ 2`. -/
theorem encTermW_length_le_of_hasType {t : ELLTerm} {A : ELLTy} (h : HasType [] [] t A) :
    (encTermW t).length ≤ 80 * (fullSize t + 1) ^ 2 := by
  have hm : maxIdx t ≤ 2 * fullSize t := by
    simpa only [List.length_nil, Nat.zero_add] using maxIdx_le_of_hasType h
  have h1 := encTermW_length_le_of_maxIdx t
  have h2 : fullSize t * (4 * maxIdx t + 70) ≤ (fullSize t + 1) * (8 * (fullSize t + 1) + 70) :=
    Nat.mul_le_mul (Nat.le_succ _) (by omega)
  have h3 : (fullSize t + 1) * (8 * (fullSize t + 1) + 70) ≤ (fullSize t + 1) * (80 * (fullSize t + 1)) :=
    Nat.mul_le_mul_left _ (by omega)
  have h4 : (fullSize t + 1) * (80 * (fullSize t + 1)) = 80 * (fullSize t + 1) ^ 2 := by
    rw [Nat.pow_two]; ac_rfl
  exact le_trans h1 (le_trans h2 (le_trans h3 (le_of_eq h4)))

/-! #### Unified 1-Pass Renaming (`shiftW`: `renLin` & `renBang`) -/

/-- Thresholded additive renaming map `shiftAbove cut off i := if i < cut then i else i + off`. -/
def shiftAbove (cut off i : Nat) : Nat :=
  if i < cut then i else i + off

/-- `shiftAbove 0 off` shifts every variable by `+off`. -/
theorem shiftAbove_zero (off : Nat) : shiftAbove 0 off = (· + off) := by
  funext i; simp [shiftAbove]

/-- Lifting `shiftAbove cut off` increments the cutoff by `1`. -/
theorem liftRen_shiftAbove (cut off : Nat) :
    liftRen (shiftAbove cut off) = shiftAbove (cut + 1) off := by
  funext i
  cases i with
  | zero => simp [liftRen, shiftAbove]
  | succ i =>
      simp only [liftRen, shiftAbove]
      split_ifs with h1 h2 h3 <;> omega

/-- Double-lifting `shiftAbove cut off` increments the cutoff by `2`. -/
theorem liftRen2_shiftAbove (cut off : Nat) :
    liftRen2 (shiftAbove cut off) = shiftAbove (cut + 2) off := by
  unfold liftRen2
  rw [liftRen_shiftAbove, liftRen_shiftAbove]

/-- Linear and exponential renamings commute on every `ELLTerm`. -/
theorem renLin_renBang_comm (ξ η : Nat → Nat) :
    ∀ t : ELLTerm, renLin ξ (renBang η t) = renBang η (renLin ξ t)
  | .var _ | .unit | .box _ _ => rfl
  | .lam t => by simp only [renLin, renBang, renLin_renBang_comm (liftRen ξ) η t]
  | .tlam t => by simp only [renLin, renBang, renLin_renBang_comm ξ η t]
  | .tapp t => by simp only [renLin, renBang, renLin_renBang_comm ξ η t]
  | .app t u => by simp only [renLin, renBang, renLin_renBang_comm ξ η t, renLin_renBang_comm ξ η u]
  | .pair t u => by simp only [renLin, renBang, renLin_renBang_comm ξ η t, renLin_renBang_comm ξ η u]
  | .letPair p t => by
      simp only [renLin, renBang, renLin_renBang_comm ξ η p, renLin_renBang_comm (liftRen2 ξ) η t]
  | .letUnit u t => by simp only [renLin, renBang, renLin_renBang_comm ξ η u, renLin_renBang_comm ξ η t]
  | .letBang e t => by
      simp only [renLin, renBang, renLin_renBang_comm ξ η e, renLin_renBang_comm ξ (liftRen η) t]

/-- Computable `encNatList` mapper applying `shiftAbove cut off` via `revEncListW` + `foldEncListRun`. -/
def shiftNatListW (xsW cutW offW : Word) : Word :=
  revEncListW (foldEncListRun
    (fun u elem acc =>
      let cut := fstWord (sndWord u)
      let off := sndWord (sndWord u)
      let elem' := if elem.length < cut.length then elem else elem ++ off
      pairWord elem' acc)
    (pairWord xsW (pairWord cutW offW)) xsW []
    (List.replicate (2 * ((xsW.length + 1) * (offW.length + 1)) + xsW.length + 10) true))

private theorem shiftNatListW_coreBase :
    CorePolyTimeFn (fun p => shiftNatListW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  let xsF : Word → Word := fun p => fstWord p
  let cutF : Word → Word := fun p => fstWord (sndWord p)
  let offF : Word → Word := fun p => sndWord (sndWord p)
  have hxsF : CorePolyTimeFn xsF := core_fst_of core_id
  have hcutF : CorePolyTimeFn cutF := core_fst_of core_snd
  have hoffF : CorePolyTimeFn offF := core_snd_of core_snd
  let stepFn : Word → Word → Word → Word := fun u elem acc =>
    let cut := fstWord (sndWord u)
    let off := sndWord (sndWord u)
    let elem' := if elem.length < cut.length then elem else elem ++ off
    pairWord elem' acc
  have hstep : CorePolyTimeFn (fun q => stepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    have hqCut : CorePolyTimeFn (fun q : Word => fstWord (sndWord (fstWord q))) :=
      core_fst_of (core_snd_of core_fst)
    have hqOff : CorePolyTimeFn (fun q : Word => sndWord (sndWord (fstWord q))) :=
      core_snd_of (core_snd_of core_fst)
    have hqE : CorePolyTimeFn (fun q : Word => fstWord (sndWord q)) := core_fst_of core_snd
    have hqA : CorePolyTimeFn (fun q : Word => sndWord (sndWord q)) := core_snd_of core_snd
    have hel' : CorePolyTimeFn (fun q => if (fstWord (sndWord q)).length < (fstWord (sndWord (fstWord q))).length
        then fstWord (sndWord q) else fstWord (sndWord q) ++ sndWord (sndWord (fstWord q))) :=
      (core_iteBool (core_ltLen hqE hqCut) hqE (core_append hqE hqOff)).of_eq fun q => by simp
    exact core_pair hel' hqA
  let maxFn : Word → Word := fun p =>
    List.replicate (2 * (((xsF p).length + 1) * ((offF p).length + 1)) + (xsF p).length + 10) true
  have hmax : CorePolyTimeFn maxFn := by
    have hprod := core_unaryLenMul (core_consBit_of hxsF true) (core_consBit_of hoffF true)
    have hrX := core_repTrueLen hxsF
    exact (core_append (core_append hprod hprod) (core_append hrX (core_const (List.replicate 10 true)))).of_eq
      fun p => by
        simp only [maxFn, List.length_cons, ← List.replicate_add]
        congr 1; omega
  have hfold := core_foldEncList hxsF (core_const []) hstep hmax
  refine (core_revEncList hfold).of_eq fun p => ?_
  simp only [shiftNatListW, foldEncListRun, stepFn, xsF, offF, maxFn,
    fstWord_pairWord, sndWord_pairWord]

/-- Composition wrapper for `shiftNatListW` in `CorePolyTimeFn`. -/
theorem core_shiftNatList {xsFn cutFn offFn : Word → Word}
    (hx : CorePolyTimeFn xsFn) (hc : CorePolyTimeFn cutFn) (ho : CorePolyTimeFn offFn) :
    CorePolyTimeFn (fun x => shiftNatListW (xsFn x) (cutFn x) (offFn x)) :=
  (core_comp shiftNatListW_coreBase (core_pair hx (core_pair hc ho))).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

/-- `shiftNatListW` shifts every capture index in `encNatList xs` via `shiftAbove cut off`. -/
theorem shiftNatListW_eq (xs : List Nat) (cut off : Nat) :
    shiftNatListW (encNatList xs) (List.replicate cut true) (List.replicate off true) =
      encNatList (xs.map (shiftAbove cut off)) := by
  unfold shiftNatListW
  change revEncListW (foldEncListRun _ _ (encList (xs.map (fun n => List.replicate n true))) _ _) = _
  rw [foldEncListRun_eq rfl]
  simp only [fstWord_pairWord, sndWord_pairWord]
  rw [capLen_eq_of_le (by simp)]
  let xsW := encNatList xs
  let maxW := List.replicate (2 * ((xsW.length + 1) * ((List.replicate off true).length + 1)) +
    xsW.length + 10) true
  have hmax_val : maxW.length = 2 * ((xsW.length + 1) * (off + 1)) + xsW.length + 10 := by
    simp only [maxW, List.length_replicate]
  have hinv : ∀ (as rs : List Nat),
      (encNatList (rs.map (shiftAbove cut off))).length + (encNatList as).length ≤
        xsW.length + 2 * rs.length * off →
      rs.length + as.length ≤ xsW.length →
      (as.map (fun n => List.replicate n true)).foldl
        (fun a e => capLen (pairWord (if e.length < (List.replicate cut true).length then e
            else e ++ List.replicate off true) a) maxW)
        (encNatList (rs.map (shiftAbove cut off))) =
      encList ((as.reverse ++ rs).map (fun n => List.replicate (shiftAbove cut off n) true)) := by
    intro as
    induction as with
    | nil =>
        intro rs _ _
        simp only [List.map_nil, List.foldl_nil, List.reverse_nil, List.nil_append]
        unfold encNatList
        rw [List.map_map]
        rfl
    | cons a as ih =>
        intro rs hlen hlens
        rw [List.map_cons, List.foldl_cons]
        have ha : (if (List.replicate a true).length < (List.replicate cut true).length
            then List.replicate a true
            else List.replicate a true ++ List.replicate off true) =
            List.replicate (shiftAbove cut off a) true := by
          rw [List.length_replicate, List.length_replicate]
          unfold shiftAbove
          split_ifs
          · rfl
          · rw [List.replicate_add]
        rw [ha]
        have hstep_len : (pairWord (List.replicate (shiftAbove cut off a) true)
            (encNatList (rs.map (shiftAbove cut off)))).length + (encNatList as).length ≤
            xsW.length + 2 * (rs.length + 1) * off := by
          have hs : shiftAbove cut off a ≤ a + off := by unfold shiftAbove; split_ifs <;> omega
          have he := hlen
          rw [encNatList_cons, pairWord_length, List.length_replicate] at he
          have hmul : 2 * (rs.length + 1) * off = 2 * rs.length * off + 2 * off := by
            rw [Nat.mul_add 2, Nat.mul_one, Nat.add_mul]
          rw [pairWord_length, List.length_replicate, hmul]
          omega
        have hrs_len : (rs.length + 1) + as.length ≤ xsW.length := by
          simp only [List.length_cons] at hlens; omega
        have hcap : (pairWord (List.replicate (shiftAbove cut off a) true)
            (encNatList (rs.map (shiftAbove cut off)))).length ≤ maxW.length := by
          have h1_base : rs.length * off ≤ xsW.length * off := Nat.mul_le_mul_right off (by omega)
          have h1 : 2 * rs.length * off ≤ 2 * xsW.length * off := by
            rw [Nat.mul_assoc 2, Nat.mul_assoc 2]
            exact Nat.mul_le_mul_left 2 h1_base
          have h2 : 2 * ((xsW.length + 1) * (off + 1)) =
              2 * xsW.length * off + 2 * xsW.length + 2 * off + 2 := by
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            rw [Nat.mul_assoc 2]
            omega
          have hmul1 : 2 * (rs.length + 1) * off = 2 * rs.length * off + 2 * off := by
            rw [Nat.mul_add 2, Nat.mul_one, Nat.add_mul]
          rw [hmul1] at hstep_len
          rw [pairWord_length, List.length_replicate] at hstep_len
          rw [pairWord_length, List.length_replicate, hmax_val, h2]
          omega
        rw [capLen_eq_of_le hcap]
        have ih' := ih (a :: rs)
          (by simpa only [List.map_cons, encNatList_cons, List.length_cons] using hstep_len)
          (by simpa only [List.length_cons] using hrs_len)
        simpa only [encNatList_cons, List.map_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append] using ih'
  have hlen0 : (encNatList (([] : List Nat).map (shiftAbove cut off))).length +
      (encNatList xs).length ≤ xsW.length + 2 * ([] : List Nat).length * off := by
    change ([] : Word).length + xsW.length ≤ xsW.length + 2 * 0 * off
    simp
  have hxs_le : ([] : List Nat).length + xs.length ≤ xsW.length := by
    rw [List.length_nil, Nat.zero_add]
    simpa [xsW, encNatList, List.length_map] using
      encList_length_ge (xs.map (fun n => List.replicate n true))
  change revEncListW ((xs.map (fun n => List.replicate n true)).foldl
    (fun a e => capLen (pairWord (if e.length < (List.replicate cut true).length then e
        else e ++ List.replicate off true) a) maxW)
    (encNatList (([] : List Nat).map (shiftAbove cut off)))) = _
  rw [hinv xs [] hlen0 hxs_le]
  simp only [List.append_nil]
  rw [revEncListW_eq, ← List.map_reverse, List.reverse_reverse]
  unfold encNatList
  rw [List.map_map]
  rfl

/-- Compute `[(f x).length == k]` inside `CorePolyTimeFn`. -/
private theorem core_lenEq {f : Word → Word} (hf : CorePolyTimeFn f) (k : Nat) :
    CorePolyTimeFn (fun x => [(f x).length == k]) :=
  (core_eq (core_repTrueLen hf) (core_const (List.replicate k true))).of_eq fun x => by
    congr 1
    by_cases h : (f x).length = k
    · simp [h]
    · have hne : List.replicate (f x).length true ≠ List.replicate k true := fun he =>
        h (by simpa using congr_arg List.length he)
      simp [h, hne]

/-- Pack a preorder term-traversal frame `(mode, dLin, dBang)` as a `Word`. -/
def mkFrameW (mode dLin dBang : Word) : Word :=
  pairWord mode (pairWord dLin dBang)

/-- Composition wrapper for `mkFrameW` in `CorePolyTimeFn`. -/
theorem core_mkFrame {fm fdL fdB : Word → Word}
    (hm : CorePolyTimeFn fm) (hl : CorePolyTimeFn fdL) (hb : CorePolyTimeFn fdB) :
    CorePolyTimeFn (fun x => mkFrameW (fm x) (fdL x) (fdB x)) :=
  core_pair hm (core_pair hl hb)

/-- Advance a preorder term-traversal frame stack `stk` on token tag `tagW`. -/
def stepTermStack (stk tagW : Word) : Word :=
  let f := fstWord stk
  let stkRest := sndWord stk
  let m := fstWord f
  let dL := fstWord (sndWord f)
  let dB := sndWord (sndWord f)
  if tagW.length == 2 then
    pairWord (mkFrameW m (true :: dL) dB) stkRest
  else if tagW.length == 3 then
    pairWord f stkRest
  else if tagW.length == 4 then
    pairWord f stkRest
  else if tagW.length == 5 then
    pairWord f (pairWord f stkRest)
  else if tagW.length == 6 then
    pairWord f (pairWord f stkRest)
  else if tagW.length == 7 then
    pairWord f (pairWord (mkFrameW m (true :: true :: dL) dB) stkRest)
  else if tagW.length == 8 then
    pairWord f (pairWord f stkRest)
  else if tagW.length == 9 then
    pairWord f (pairWord (mkFrameW m dL (true :: dB)) stkRest)
  else if tagW.length == 10 then
    pairWord (mkFrameW (if m.isEmpty then [true] else [true, true]) [] []) stkRest
  else
    stkRest

/-- `stepTermStack` belongs to `CorePolyTimeFn`. -/
theorem core_stepTermStack {hsFn htFn : Word → Word}
    (hs : CorePolyTimeFn hsFn) (ht : CorePolyTimeFn htFn) :
    CorePolyTimeFn (fun x => stepTermStack (hsFn x) (htFn x)) := by
  let fFn : Word → Word := fun x => fstWord (hsFn x)
  let rFn : Word → Word := fun x => sndWord (hsFn x)
  let mFn : Word → Word := fun x => fstWord (fFn x)
  let dLFn : Word → Word := fun x => fstWord (sndWord (fFn x))
  let dBFn : Word → Word := fun x => sndWord (sndWord (fFn x))
  have hf : CorePolyTimeFn fFn := core_fst_of hs
  have hr : CorePolyTimeFn rFn := core_snd_of hs
  have hm : CorePolyTimeFn mFn := core_fst_of hf
  have hdL : CorePolyTimeFn dLFn := core_fst_of (core_snd_of hf)
  have hdB : CorePolyTimeFn dBFn := core_snd_of (core_snd_of hf)
  have h2 := core_pair (core_mkFrame hm (core_consBit_of hdL true) hdB) hr
  have h1 := core_pair hf hr
  have h2c := core_pair hf (core_pair hf hr)
  have h7 := core_pair hf
    (core_pair (core_mkFrame hm (core_consBit_of (core_consBit_of hdL true) true) hdB) hr)
  have h9 := core_pair hf
    (core_pair (core_mkFrame hm hdL (core_consBit_of hdB true)) hr)
  have hmBox := core_iteBool (core_isNil_of hm)
    (core_const [true]) (core_const [true, true])
  have h10 := core_pair (core_mkFrame hmBox (core_const []) (core_const [])) hr
  refine core_iteBool (core_lenEq ht 2) h2 ?_
  refine core_iteBool (core_lenEq ht 3) h1 ?_
  refine core_iteBool (core_lenEq ht 4) h1 ?_
  refine core_iteBool (core_lenEq ht 5) h2c ?_
  refine core_iteBool (core_lenEq ht 6) h2c ?_
  refine core_iteBool (core_lenEq ht 7) h7 ?_
  refine core_iteBool (core_lenEq ht 8) h2c ?_
  refine core_iteBool (core_lenEq ht 9) h9 ?_
  exact core_iteBool (core_lenEq ht 10) h10 hr

/-- Specification representation `(mode, dLin, dBang)` of one traversal stack frame. -/
abbrev FrameSpec := Nat × Nat × Nat

/-- Encode a `FrameSpec` into its canonical `Word` representation. -/
def encFrame (f : FrameSpec) : Word :=
  mkFrameW (List.replicate f.1 true) (List.replicate f.2.1 true) (List.replicate f.2.2 true)

/-- Encode a list of `FrameSpec` values as an `encList`. -/
def encStack (fs : List FrameSpec) : Word :=
  encList (fs.map encFrame)

private theorem encStack_cons (f : FrameSpec) (fs : List FrameSpec) :
    encStack (f :: fs) = pairWord (encFrame f) (encStack fs) := rfl

/-- Pure specification of child frames pushed when visiting a node with tag `tag`. -/
def pushFrames (tag : Nat) : FrameSpec → List FrameSpec
  | (m, dL, dB) =>
    match tag with
    | 2 => [(m, dL + 1, dB)]
    | 3 | 4 => [(m, dL, dB)]
    | 5 | 6 | 8 => [(m, dL, dB), (m, dL, dB)]
    | 7 => [(m, dL, dB), (m, dL + 2, dB)]
    | 9 => [(m, dL, dB), (m, dL, dB + 1)]
    | 10 => [(if m == 0 then 1 else 2, 0, 0)]
    | _ => []

/-- `stepTermStack` on `encStack (f :: fs)` matches `encStack (pushFrames tag f ++ fs)`. -/
theorem stepTermStack_eq (tag : Nat) (f : FrameSpec) (fs : List FrameSpec) :
    stepTermStack (encStack (f :: fs)) (List.replicate tag true) =
      encStack (pushFrames tag f ++ fs) := by
  unfold stepTermStack encStack
  simp only [List.map_cons, encList_cons, fstWord_pairWord, sndWord_pairWord,
    List.length_replicate]
  rcases f with ⟨m, dL, dB⟩
  rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  · rfl
  · rfl
  · simp [pushFrames, encFrame, mkFrameW, encList_cons, List.replicate_succ]
  · simp [pushFrames, encFrame, mkFrameW, encList_cons]
  · simp [pushFrames, encFrame, mkFrameW, encList_cons]
  · simp [pushFrames, encFrame, mkFrameW, encList_cons]
  · simp [pushFrames, encFrame, mkFrameW, encList_cons]
  · simp [pushFrames, encFrame, mkFrameW, encList_cons, List.replicate_succ]
  · simp [pushFrames, encFrame, mkFrameW, encList_cons]
  · simp [pushFrames, encFrame, mkFrameW, encList_cons, List.replicate_succ]
  · cases m <;> simp [pushFrames, encFrame, mkFrameW, encList_cons]
  · simp [pushFrames]

/-- Uniform frame-bounds invariant over a `List FrameSpec`. -/
def FrameStackBounded (fs : List FrameSpec) (dLMax dBMax : Nat) : Prop :=
  ∀ g ∈ fs, g.1 ≤ 2 ∧ g.2.1 ≤ dLMax ∧ g.2.2 ≤ dBMax

private theorem frameStackBounded_mono {fs : List FrameSpec} {dL1 dB1 dL2 dB2 : Nat}
    (h : FrameStackBounded fs dL1 dB1) (hL : dL1 ≤ dL2) (hB : dB1 ≤ dB2) :
    FrameStackBounded fs dL2 dB2 := fun g hg => by
  have ⟨h1, h2, h3⟩ := h g hg
  exact ⟨h1, Nat.le_trans h2 hL, Nat.le_trans h3 hB⟩

private theorem frameStackBounded_cons {m dL dB : Nat} {fs : List FrameSpec} {dLM dBM : Nat}
    (hm : m ≤ 2) (hl : dL ≤ dLM) (hb : dB ≤ dBM) (hfs : FrameStackBounded fs dLM dBM) :
    FrameStackBounded ((m, dL, dB) :: fs) dLM dBM := fun g hg => by
  simp only [List.mem_cons] at hg
  rcases hg with rfl | hmem
  · exact ⟨hm, hl, hb⟩
  · exact hfs g hmem

/-- Total bit length of `encFrame f` is bounded linearly in `f.2.1` and `f.2.2`. -/
private theorem encFrame_length_le {f : FrameSpec} {dLMax dBMax : Nat}
    (hm : f.1 ≤ 2) (hl : f.2.1 ≤ dLMax) (hb : f.2.2 ≤ dBMax) :
    (encFrame f).length ≤ 2 * dLMax + dBMax + 6 := by
  simp only [encFrame, mkFrameW, pairWord_length, List.length_replicate]
  omega

/-- Total bit length of `encStack fs` is bounded by `fs.length * (4 * dLMax + 2 * dBMax + 13)`. -/
private theorem encStack_length_le :
    ∀ {fs : List FrameSpec} {dLMax dBMax : Nat},
      FrameStackBounded fs dLMax dBMax →
      (encStack fs).length ≤ fs.length * (4 * dLMax + 2 * dBMax + 13)
  | [], _, _, _ => by simp [encStack]
  | g :: gs, dLMax, dBMax, h => by
      have hg := h g (List.mem_cons_self)
      have hgs := encStack_length_le (fun x hx => h x (List.mem_cons_of_mem g hx))
      have hlen := encFrame_length_le hg.1 hg.2.1 hg.2.2
      simp only [encStack, List.map_cons, encList_cons, pairWord_length, List.length_cons] at hgs ⊢
      have hmul : (gs.length + 1) * (4 * dLMax + 2 * dBMax + 13) =
          gs.length * (4 * dLMax + 2 * dBMax + 13) + (4 * dLMax + 2 * dBMax + 13) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hmul]
      omega

private theorem encTokens_length_pos : ∀ t : ELLTerm, 1 ≤ (encTokens t).length
  | .var _ | .unit => by simp [encTokens]
  | .lam _ | .tlam _ | .tapp _ | .box _ _ => by simp [encTokens]
  | .app _ _ | .pair _ _ | .letPair _ _ | .letUnit _ _ | .letBang _ _ => by
      simp only [encTokens, List.length_cons, List.length_append]
      omega

/-- Bound on `encNatList (xs.map (shiftAbove cut off))` length. -/
private theorem encNatList_shiftAbove_length_le (cut off : Nat) :
    ∀ xs : List Nat,
      (encNatList (xs.map (shiftAbove cut off))).length ≤
        (encNatList xs).length + 2 * xs.length * off
  | [] => by simp [encNatList]
  | x :: xs => by
      have ih := encNatList_shiftAbove_length_le cut off xs
      have hs : shiftAbove cut off x ≤ x + off := by
        unfold shiftAbove
        split_ifs <;> omega
      simp only [List.map_cons, encNatList_cons, pairWord_length, List.length_replicate,
        List.length_cons]
      have hmul : 2 * (xs.length + 1) * off = 2 * xs.length * off + 2 * off := by
        rw [Nat.mul_add 2, Nat.mul_one, Nat.add_mul]
      rw [hmul]
      omega

/-- Single-token helper for `shiftW`: transforms `tokVar` or `tokBox` when `m = []`. -/
def shiftTokStep (isBangW offW tok f : Word) : Word :=
  let m := fstWord f
  let dL := fstWord (sndWord f)
  let dB := sndWord (sndWord f)
  let tag := fstWord tok
  let pay := sndWord tok
  if m.isEmpty then
    if isBangW.isEmpty then
      if tag.isEmpty then
        pairWord [] (if decide (pay.length < dL.length) then pay else pay ++ offW)
      else tok
    else
      if tag.length == 10 then
        pairWord tag (shiftNatListW pay dB offW)
      else tok
  else tok

/-- `shiftTokStep` belongs to `CorePolyTimeFn`. -/
private theorem core_shiftTokStep {hbFn hoFn htFn hfFn : Word → Word}
    (hb : CorePolyTimeFn hbFn) (ho : CorePolyTimeFn hoFn)
    (ht : CorePolyTimeFn htFn) (hf : CorePolyTimeFn hfFn) :
    CorePolyTimeFn (fun x => shiftTokStep (hbFn x) (hoFn x) (htFn x) (hfFn x)) := by
  let mFn : Word → Word := fun x => fstWord (hfFn x)
  let dLFn : Word → Word := fun x => fstWord (sndWord (hfFn x))
  let dBFn : Word → Word := fun x => sndWord (sndWord (hfFn x))
  let tagFn : Word → Word := fun x => fstWord (htFn x)
  let payFn : Word → Word := fun x => sndWord (htFn x)
  have hm := core_fst_of hf
  have hdL := core_fst_of (core_snd_of hf)
  have hdB := core_snd_of (core_snd_of hf)
  have htag := core_fst_of ht
  have hpay := core_snd_of ht
  have hvar := core_pair (core_const [])
    (core_iteBool (core_ltLen hpay hdL) hpay (core_append hpay ho))
  have hlin := core_iteBool (core_isNil_of htag) hvar ht
  have hbox := core_pair htag (core_shiftNatList hpay hdB ho)
  have hbang := core_iteBool (core_lenEq htag 10) hbox ht
  exact core_iteBool (core_isNil_of hm) (core_iteBool (core_isNil_of hb) hlin hbang) ht

/-- Step combinator for `shiftW` fold. -/
private def shiftFoldStepFn (u tok acc : Word) : Word :=
  let isBang := fstWord u
  let offW := sndWord (sndWord (sndWord u))
  let out := fstWord acc
  let stk := sndWord acc
  let tok' := shiftTokStep isBang offW tok (fstWord stk)
  pairWord (out ++ pairWord tok' []) (stepTermStack stk (fstWord tok))

/-- Polynomial-time shifting of linear (`isBangW = []`) or bang (`isBangW = [true]`)
variables on an encoded `ELLTerm`. -/
def shiftW (isBangW tW cutW offW : Word) : Word :=
  let p := pairWord isBangW (pairWord tW (pairWord cutW offW))
  let initCut := List.replicate cutW.length true
  let initAcc := pairWord [] (pairWord (mkFrameW [] initCut initCut) [])
  let maxW := List.replicate ((63 + 1) * ((tW ++ cutW ++ offW).length + 1) ^ 2) true
  fstWord (foldEncListRun shiftFoldStepFn p tW initAcc maxW)

/-- Packed `CorePolyTimeFn` base theorem for `shiftW`. -/
private theorem shiftW_coreBase :
    CorePolyTimeFn (fun p =>
      shiftW (fstWord p) (fstWord (sndWord p))
        (fstWord (sndWord (sndWord p))) (sndWord (sndWord (sndWord p)))) := by
  let bF : Word → Word := fun p => fstWord p
  let tF : Word → Word := fun p => fstWord (sndWord p)
  let cF : Word → Word := fun p => fstWord (sndWord (sndWord p))
  let oF : Word → Word := fun p => sndWord (sndWord (sndWord p))
  have hbF : CorePolyTimeFn bF := core_fst
  have htF : CorePolyTimeFn tF := core_fst_of core_snd
  have hcF : CorePolyTimeFn cF := core_fst_of (core_snd_of core_snd)
  have hoF : CorePolyTimeFn oF := core_snd_of (core_snd_of core_snd)
  have hcutF := core_repTrueLen hcF
  let initF : Word → Word := fun p =>
    pairWord [] (pairWord (mkFrameW [] (List.replicate (cF p).length true)
      (List.replicate (cF p).length true)) [])
  have hinitF : CorePolyTimeFn initF :=
    core_pair (core_const []) (core_pair (core_mkFrame (core_const []) hcutF hcutF) (core_const []))
  let maxF : Word → Word := fun p =>
    List.replicate ((63 + 1) * ((tF p ++ cF p ++ oF p).length + 1) ^ 2) true
  have hmaxF : CorePolyTimeFn maxF :=
    core_polyBudget_of (core_const (List.replicate 63 true))
      (core_append (core_append htF hcF) hoF) 2
  have hstep : CorePolyTimeFn (fun q =>
      shiftFoldStepFn (fstWord q) (fstWord (sndWord q)) (sndWord (sndWord q))) := by
    let uF : Word → Word := fun q => fstWord q
    let tokF : Word → Word := fun q => fstWord (sndWord q)
    let accF : Word → Word := fun q => sndWord (sndWord q)
    have huF : CorePolyTimeFn uF := core_fst
    have htokF : CorePolyTimeFn tokF := core_fst_of core_snd
    have haccF : CorePolyTimeFn accF := core_snd_of core_snd
    have htok' := core_shiftTokStep (core_fst_of huF)
      (core_snd_of (core_snd_of (core_snd_of huF))) htokF (core_fst_of (core_snd_of haccF))
    have hout' := core_append (core_fst_of haccF) (core_pair htok' (core_const []))
    have hstk' := core_stepTermStack (core_snd_of haccF) (core_fst_of htokF)
    exact core_pair hout' hstk'
  have hrun := core_fst_of (core_foldEncList htF hinitF hstep hmaxF)
  let packF : Word → Word := fun p => pairWord (bF p) (pairWord (tF p) (pairWord (cF p) (oF p)))
  have hpack : CorePolyTimeFn packF := core_pair hbF (core_pair htF (core_pair hcF hoF))
  refine (core_comp hrun hpack).of_eq fun p => ?_
  dsimp only [initF, maxF]
  simp only [shiftW, packF, bF, tF, cF, oF, fstWord_pairWord, sndWord_pairWord]

/-- Composition wrapper for `shiftW` in `CorePolyTimeFn`. -/
theorem core_shiftW {hbFn htFn hcFn hoFn : Word → Word}
    (hb : CorePolyTimeFn hbFn) (ht : CorePolyTimeFn htFn)
    (hc : CorePolyTimeFn hcFn) (ho : CorePolyTimeFn hoFn) :
    CorePolyTimeFn (fun x => shiftW (hbFn x) (htFn x) (hcFn x) (hoFn x)) :=
  (core_comp shiftW_coreBase (core_pair hb (core_pair ht (core_pair hc ho)))).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord]

/-- Potential upper bound per token for `shiftW`. -/
private def shiftTokBound (off : Nat) (w : Word) : Nat :=
  2 * w.length + 1 + 4 * w.length * off

/-- Potential upper bound on token list `ts` for `shiftW`. -/
private def shiftRemBound (off : Nat) (ts : List Word) : Nat :=
  (ts.map (shiftTokBound off)).sum

private theorem shiftRemBound_encTokens_le (off : Nat) (t : ELLTerm) :
    shiftRemBound off (encTokens t) ≤ (encTermW t).length + 4 * (encTermW t).length * off := by
  have hgen : ∀ ws : List Word,
      (ws.map (shiftTokBound off)).sum ≤ (encList ws).length + 4 * (encList ws).length * off := by
    intro ws
    induction ws with
    | nil => simp [encList]
    | cons w ws ih =>
        simp only [List.map_cons, List.sum_cons, encList_cons, pairWord_length, shiftTokBound]
        have hmul : 4 * (2 * w.length + (encList ws).length + 1) * off =
            8 * w.length * off + 4 * (encList ws).length * off + 4 * off := by
          have h42 : 4 * (2 * w.length) * off = 8 * w.length * off := by
            rw [← Nat.mul_assoc 4 2, show (4 * 2 : Nat) = 8 from rfl]
          rw [Nat.mul_add 4, Nat.mul_add 4, Nat.add_mul, Nat.add_mul, h42]
        have h48 : 4 * w.length * off ≤ 8 * w.length * off := by
          rw [show (8 : Nat) = 4 + 4 from rfl, Nat.add_mul 4 4, Nat.add_mul]
          omega
        rw [hmul]
        omega
  exact hgen (encTokens t)

/-- Expected shifted `ELLTerm` at frame `(m, dL, dB)`. -/
private def shiftExpect (isBang : Bool) (m dL dB off : Nat) (t : ELLTerm) : ELLTerm :=
  if m = 0 then (if isBang then renBang (shiftAbove dB off) t else renLin (shiftAbove dL off) t) else t

private theorem encTermW_shiftExpect_unary {tok : Word} {off : Nat} {c : ELLTerm} {orig : List Word}
    (hc : (encTermW c).length ≤ shiftRemBound off orig) :
    (encList (tok :: encTokens c)).length ≤
      shiftTokBound off tok + shiftRemBound off orig := by
  simp only [encList_cons, pairWord_length, shiftTokBound]
  have hc' : (encList (encTokens c)).length ≤ shiftRemBound off orig := hc
  omega

private theorem encTermW_shiftExpect_binary {tok : Word} {off : Nat} {c1 c2 : ELLTerm}
    {o1 o2 : List Word}
    (hc1 : (encTermW c1).length ≤ shiftRemBound off o1)
    (hc2 : (encTermW c2).length ≤ shiftRemBound off o2) :
    (encList (tok :: (encTokens c1 ++ encTokens c2))).length ≤
      shiftTokBound off tok + (shiftRemBound off o1 + shiftRemBound off o2) := by
  simp only [encList_cons, encList_append, List.length_append, pairWord_length, shiftTokBound]
  have h1 : (encList (encTokens c1)).length ≤ shiftRemBound off o1 := hc1
  have h2 : (encList (encTokens c2)).length ≤ shiftRemBound off o2 := hc2
  omega

/-- Bound on shifted `tokBox` token length under `shiftTokBound`. -/
private theorem tokBox_shift_tokBound (xs : List Nat) (cond : Bool) (dB off : Nat) :
    (encList [if cond then tokBox (xs.map (shiftAbove dB off)) else tokBox xs]).length ≤
      shiftTokBound off (tokBox xs) := by
  have htbx : (tokBox xs).length = 21 + (encNatList xs).length := by
    simp only [tokBox, pairWord_length, List.length_replicate]
    omega
  have h2a : 2 * ((tokBox xs).length + 2 * (tokBox xs).length * off) =
      2 * (tokBox xs).length + 4 * (tokBox xs).length * off := by
    have h22 : 2 * (2 * (tokBox xs).length * off) = 4 * (tokBox xs).length * off := by
      rw [← Nat.mul_assoc 2, ← Nat.mul_assoc 2, show (2 * 2 : Nat) = 4 from rfl]
    rw [Nat.mul_add 2, h22]
  have hxs : (if cond then tokBox (xs.map (shiftAbove dB off))
      else tokBox xs).length ≤ (tokBox xs).length + 2 * (tokBox xs).length * off := by
    cases cond
    · simp
    · simp only [↓reduceIte]
      unfold tokBox
      have hlen := encNatList_shiftAbove_length_le dB off xs
      have hxs_le : xs.length ≤ (encNatList xs).length := by
        simpa [encNatList, List.length_map] using
          encList_length_ge (xs.map (fun n => List.replicate n true))
      have hmul : 2 * (21 + (encNatList xs).length) * off =
          42 * off + 2 * (encNatList xs).length * off := by
        have h221 : 2 * 21 * off = 42 * off := rfl
        rw [Nat.mul_add 2, Nat.add_mul, h221]
      have hcg : 2 * xs.length * off ≤ 2 * (encNatList xs).length * off := by
        rw [Nat.mul_assoc 2, Nat.mul_assoc 2]
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right off hxs_le)
      have h20 : 2 * 10 + (encNatList xs).length + 1 = 21 + (encNatList xs).length := by omega
      simp only [pairWord_length, List.length_replicate]
      rw [h20, hmul]
      omega
  simp only [encList_cons, encList_nil, pairWord_length, List.length_nil, shiftTokBound]
  omega

private theorem encTermW_shiftExpect_box_aux (off : Nat) (xs : List Nat) (body : ELLTerm)
    (isBang : Bool) (m dL dB : Nat)
    (hb : (encTermW (shiftExpect isBang 1 0 0 off body)).length ≤ shiftRemBound off (encTokens body)) :
    (encTermW (shiftExpect isBang m dL dB off (.box xs body))).length ≤
      shiftRemBound off (encTokens (.box xs body)) := by
  have hbx : shiftExpect isBang 1 0 0 off body = body := by simp [shiftExpect]
  rw [hbx] at hb
  have htok : encTokens (shiftExpect isBang m dL dB off (.box xs body)) =
      (if decide (m = 0 ∧ isBang) then tokBox (xs.map (shiftAbove dB off)) else tokBox xs) ::
        encTokens body := by
    unfold shiftExpect; split_ifs <;> simp_all [renBang, renLin, encTokens]
  have hhead := tokBox_shift_tokBound xs (decide (m = 0 ∧ isBang)) dB off
  simp only [encTermW, htok, encTokens, encList_cons, pairWord_length, shiftRemBound,
    List.map_cons, List.sum_cons, shiftTokBound]
  simp only [encList_cons, encList_nil, pairWord_length, List.length_nil, shiftTokBound] at hhead
  have hb' : (encList (encTokens body)).length ≤
      (List.map (shiftTokBound off) (encTokens body)).sum := hb
  omega

private theorem encTermW_shiftExpect_le (off : Nat) :
    ∀ (t : ELLTerm) (isBang : Bool) (m dL dB : Nat),
      (encTermW (shiftExpect isBang m dL dB off t)).length ≤ shiftRemBound off (encTokens t)
  | .var i, isBang, m, dL, dB => by
      have htv : (tokVar i).length = i + 1 := by simp [tokVar, pairWord_length]
      have ho2 : 2 * off ≤ 4 * (tokVar i).length * off := by
        rw [htv]
        exact Nat.mul_le_mul_right off (by omega)
      simp only [shiftExpect, encTermW, encTokens, shiftRemBound, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero, shiftTokBound]
      split_ifs
      · simp only [renBang, encTokens, encList_cons, encList_nil, pairWord_length, List.length_nil]
        omega
      · have hsh : shiftAbove dL off i ≤ i + off := by unfold shiftAbove; split_ifs <;> omega
        simp only [renLin, encTokens, encList_cons, encList_nil, pairWord_length, List.length_nil,
          tokVar, List.length_replicate, Nat.mul_zero, Nat.zero_add]
        rw [htv] at ho2
        omega
      · simp only [encTokens, encList_cons, encList_nil, pairWord_length, List.length_nil]
        omega
  | .unit, isBang, m, dL, dB => by
      have hm0 : shiftExpect isBang m dL dB off .unit = .unit := by
        unfold shiftExpect; split_ifs <;> rfl
      rw [hm0]
      simp [encTermW, encTokens, shiftRemBound, shiftTokBound, encList_cons, encList_nil]
  | .lam t, isBang, m, dL, dB => by
      have ih := encTermW_shiftExpect_le off t isBang m (dL + 1) dB
      have htok : encTokens (shiftExpect isBang m dL dB off (.lam t)) =
          tokLam :: encTokens (shiftExpect isBang m (dL + 1) dB off t) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens, liftRen_shiftAbove]
      simpa [encTermW, htok, encTokens, shiftRemBound, List.map_cons, List.sum_cons] using
        encTermW_shiftExpect_unary ih
  | .tlam t, isBang, m, dL, dB => by
      have ih := encTermW_shiftExpect_le off t isBang m dL dB
      have htok : encTokens (shiftExpect isBang m dL dB off (.tlam t)) =
          tokTlam :: encTokens (shiftExpect isBang m dL dB off t) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens]
      simpa [encTermW, htok, encTokens, shiftRemBound, List.map_cons, List.sum_cons] using
        encTermW_shiftExpect_unary ih
  | .tapp t, isBang, m, dL, dB => by
      have ih := encTermW_shiftExpect_le off t isBang m dL dB
      have htok : encTokens (shiftExpect isBang m dL dB off (.tapp t)) =
          tokTapp :: encTokens (shiftExpect isBang m dL dB off t) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens]
      simpa [encTermW, htok, encTokens, shiftRemBound, List.map_cons, List.sum_cons] using
        encTermW_shiftExpect_unary ih
  | .app t u, isBang, m, dL, dB => by
      have ht := encTermW_shiftExpect_le off t isBang m dL dB
      have hu := encTermW_shiftExpect_le off u isBang m dL dB
      have htok : encTokens (shiftExpect isBang m dL dB off (.app t u)) = tokApp ::
          (encTokens (shiftExpect isBang m dL dB off t) ++
            encTokens (shiftExpect isBang m dL dB off u)) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens]
      simpa [encTermW, htok, encTokens, shiftRemBound, List.map_cons, List.map_append,
        List.sum_cons, List.sum_append] using encTermW_shiftExpect_binary ht hu
  | .pair t u, isBang, m, dL, dB => by
      have ht := encTermW_shiftExpect_le off t isBang m dL dB
      have hu := encTermW_shiftExpect_le off u isBang m dL dB
      have htok : encTokens (shiftExpect isBang m dL dB off (.pair t u)) = tokPair ::
          (encTokens (shiftExpect isBang m dL dB off t) ++
            encTokens (shiftExpect isBang m dL dB off u)) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens]
      simpa [encTermW, htok, encTokens, shiftRemBound, List.map_cons, List.map_append,
        List.sum_cons, List.sum_append] using encTermW_shiftExpect_binary ht hu
  | .letPair p t, isBang, m, dL, dB => by
      have hp := encTermW_shiftExpect_le off p isBang m dL dB
      have ht := encTermW_shiftExpect_le off t isBang m (dL + 2) dB
      have htok : encTokens (shiftExpect isBang m dL dB off (.letPair p t)) = tokLetPair ::
          (encTokens (shiftExpect isBang m dL dB off p) ++
            encTokens (shiftExpect isBang m (dL + 2) dB off t)) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens, liftRen2_shiftAbove]
      simpa [encTermW, htok, encTokens, shiftRemBound, List.map_cons, List.map_append,
        List.sum_cons, List.sum_append] using encTermW_shiftExpect_binary hp ht
  | .letUnit u t, isBang, m, dL, dB => by
      have hu := encTermW_shiftExpect_le off u isBang m dL dB
      have ht := encTermW_shiftExpect_le off t isBang m dL dB
      have htok : encTokens (shiftExpect isBang m dL dB off (.letUnit u t)) = tokLetUnit ::
          (encTokens (shiftExpect isBang m dL dB off u) ++
            encTokens (shiftExpect isBang m dL dB off t)) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens]
      simpa [encTermW, htok, encTokens, shiftRemBound, List.map_cons, List.map_append,
        List.sum_cons, List.sum_append] using encTermW_shiftExpect_binary hu ht
  | .letBang e t, isBang, m, dL, dB => by
      have he := encTermW_shiftExpect_le off e isBang m dL dB
      have ht := encTermW_shiftExpect_le off t isBang m dL (dB + 1)
      have htok : encTokens (shiftExpect isBang m dL dB off (.letBang e t)) = tokLetBang ::
          (encTokens (shiftExpect isBang m dL dB off e) ++
            encTokens (shiftExpect isBang m dL (dB + 1) off t)) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens, liftRen_shiftAbove]
      simpa [encTermW, htok, encTokens, shiftRemBound, List.map_cons, List.map_append,
        List.sum_cons, List.sum_append] using encTermW_shiftExpect_binary he ht
  | .box xs body, isBang, m, dL, dB =>
      encTermW_shiftExpect_box_aux off xs body isBang m dL dB
        (encTermW_shiftExpect_le off body isBang 1 0 0)

/-- Packed fold step for `shiftFold_eq` avoiding eager `whnf` expansion. -/
private def shiftStepW (isBang : Bool) (off : Nat) (maxW tok acc : Word) : Word :=
  capLen (pairWord
    (fstWord acc ++ pairWord (shiftTokStep (if isBang then [true] else [])
      (List.replicate off true) tok (fstWord (sndWord acc))) [])
    (stepTermStack (sndWord acc) (fstWord tok))) maxW

private theorem shift_one_step {isBang : Bool} {off : Nat} {maxW : Word}
    {MaxStackLen MaxD MaxOut : Nat}
    (hmax : 2 * MaxOut + 1 + MaxStackLen * (6 * MaxD + 13) ≤ maxW.length)
    {tok tok' : Word} {tag : Nat} {m dL dB : Nat} {fs : List FrameSpec} {accToks : List Word}
    (htag : fstWord tok = List.replicate tag true)
    (htok' : shiftTokStep (if isBang then [true] else []) (List.replicate off true) tok
        (encFrame (m, dL, dB)) = tok')
    (hout' : (encList (accToks ++ [tok'])).length ≤ MaxOut)
    (hfs' : (pushFrames tag (m, dL, dB) ++ fs).length ≤ MaxStackLen)
    (hfb' : FrameStackBounded (pushFrames tag (m, dL, dB) ++ fs) MaxD MaxD) :
    shiftStepW isBang off maxW tok (pairWord (encList accToks) (encStack ((m, dL, dB) :: fs))) =
      pairWord (encList (accToks ++ [tok'])) (encStack (pushFrames tag (m, dL, dB) ++ fs)) := by
  unfold shiftStepW
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hf_hd : fstWord (encStack ((m, dL, dB) :: fs)) = encFrame (m, dL, dB) := by
    rw [encStack_cons, fstWord_pairWord]
  rw [hf_hd, htok', htag, stepTermStack_eq]
  have hconc : encList accToks ++ pairWord tok' [] = encList (accToks ++ [tok']) := by
    rw [encList_append]
    rfl
  rw [hconc]
  apply capLen_eq_of_le
  have hstk := encStack_length_le hfb'
  have hmul : (pushFrames tag (m, dL, dB) ++ fs).length * (4 * MaxD + 2 * MaxD + 13) ≤
      MaxStackLen * (6 * MaxD + 13) := by
    apply Nat.mul_le_mul hfs'
    omega
  rw [pairWord_length]
  omega

/-- Inductive step invariant for `shiftFold_eq`. -/
private abbrev ShiftFoldProp (isBang : Bool) (off : Nat) (maxW : Word)
    (MaxStackLen MaxD MaxOut : Nat) (t : ELLTerm) : Prop :=
  ∀ (m dL dB : Nat) (fs : List FrameSpec) (accToks : List Word),
    fs.length + (encTokens t).length ≤ MaxStackLen →
    m ≤ 2 →
    dL + 2 * (encTokens t).length ≤ MaxD →
    dB + (encTokens t).length ≤ MaxD →
    FrameStackBounded fs (MaxD - 2 * (encTokens t).length) (MaxD - (encTokens t).length) →
    (encList accToks).length + shiftRemBound off (encTokens t) ≤ MaxOut →
    (encTokens t).foldl (fun a tk => shiftStepW isBang off maxW tk a)
      (pairWord (encList accToks) (encStack ((m, dL, dB) :: fs))) =
    pairWord (encList (accToks ++ encTokens (shiftExpect isBang m dL dB off t))) (encStack fs)

private theorem shift_unary_step {isBang : Bool} {off : Nat} {maxW : Word}
    {MaxStackLen MaxD MaxOut : Nat}
    (hmax : 2 * MaxOut + 1 + MaxStackLen * (6 * MaxD + 13) ≤ maxW.length)
    {tok tok' : Word} {tag m dL dB m' dL' dB' : Nat} {c orig : ELLTerm}
    {fs : List FrameSpec} {accToks : List Word}
    (htag : fstWord tok = List.replicate tag true)
    (hpush : pushFrames tag (m, dL, dB) = [(m', dL', dB')])
    (htok' : shiftTokStep (if isBang then [true] else []) (List.replicate off true) tok
        (encFrame (m, dL, dB)) = tok')
    (htoklen : (encList [tok']).length ≤ shiftTokBound off tok)
    (hm' : m' ≤ 2) (hdL' : dL' ≤ dL + 2) (hdB' : dB' ≤ dB + 1)
    (hfs : fs.length + ((encTokens orig).length + 1) ≤ MaxStackLen)
    (hdL : dL + 2 * ((encTokens orig).length + 1) ≤ MaxD)
    (hdB : dB + ((encTokens orig).length + 1) ≤ MaxD)
    (hfb : FrameStackBounded fs (MaxD - 2 * ((encTokens orig).length + 1))
        (MaxD - ((encTokens orig).length + 1)))
    (hout : (encList accToks).length + (shiftTokBound off tok + shiftRemBound off (encTokens orig)) ≤ MaxOut)
    (hchild : shiftExpect isBang m' dL' dB' off orig = c)
    (ih : ShiftFoldProp isBang off maxW MaxStackLen MaxD MaxOut orig) :
    (tok :: encTokens orig).foldl (fun a tk => shiftStepW isBang off maxW tk a)
      (pairWord (encList accToks) (encStack ((m, dL, dB) :: fs))) =
    pairWord (encList (accToks ++ (tok' :: encTokens c))) (encStack fs) := by
  rw [List.foldl_cons]
  simp only [Nat.mul_add, Nat.mul_one] at hdL hfb
  have hacc1 : (encList (accToks ++ [tok'])).length + shiftRemBound off (encTokens orig) ≤ MaxOut := by
    rw [encList_append, List.length_append]
    omega
  have hout1 : (encList (accToks ++ [tok'])).length ≤ MaxOut := by omega
  have hfs1 : (pushFrames tag (m, dL, dB) ++ fs).length ≤ MaxStackLen := by
    rw [hpush]; simp only [List.singleton_append, List.length_cons]
    have := encTokens_length_pos orig; omega
  have hfb_fs : FrameStackBounded fs (MaxD - 2 * (encTokens orig).length)
      (MaxD - (encTokens orig).length) :=
    frameStackBounded_mono hfb (by omega) (by omega)
  have hfb1 : FrameStackBounded (pushFrames tag (m, dL, dB) ++ fs) MaxD MaxD := by
    rw [hpush, List.singleton_append]
    exact frameStackBounded_cons hm' (by omega) (by omega)
      (frameStackBounded_mono hfb (by omega) (by omega))
  rw [shift_one_step hmax htag htok' hout1 hfs1 hfb1, hpush, List.singleton_append]
  have hres := ih m' dL' dB' fs (accToks ++ [tok']) (by omega) hm' (by omega) (by omega) hfb_fs hacc1
  rw [hchild] at hres
  simpa only [List.append_assoc, List.singleton_append] using hres

private theorem shift_binary_step {isBang : Bool} {off : Nat} {maxW : Word}
    {MaxStackLen MaxD MaxOut : Nat}
    (hmax : 2 * MaxOut + 1 + MaxStackLen * (6 * MaxD + 13) ≤ maxW.length)
    {tok : Word} {tag m dL dB m1 dL1 dB1 m2 dL2 dB2 : Nat} {c1 orig1 c2 orig2 : ELLTerm}
    {fs : List FrameSpec} {accToks : List Word}
    (htag : fstWord tok = List.replicate tag true)
    (hpush : pushFrames tag (m, dL, dB) = [(m1, dL1, dB1), (m2, dL2, dB2)])
    (htok' : shiftTokStep (if isBang then [true] else []) (List.replicate off true) tok
        (encFrame (m, dL, dB)) = tok)
    (hf1m : m1 ≤ 2) (hf1L : dL1 ≤ dL + 2) (hf1B : dB1 ≤ dB + 1)
    (hf2m : m2 ≤ 2) (hf2L : dL2 ≤ dL + 2) (hf2B : dB2 ≤ dB + 1)
    (hce1 : shiftExpect isBang m1 dL1 dB1 off orig1 = c1)
    (hce2 : shiftExpect isBang m2 dL2 dB2 off orig2 = c2)
    (hfs : fs.length + ((encTokens orig1).length + (encTokens orig2).length + 1) ≤ MaxStackLen)
    (hdL : dL + 2 * ((encTokens orig1).length + (encTokens orig2).length + 1) ≤ MaxD)
    (hdB : dB + ((encTokens orig1).length + (encTokens orig2).length + 1) ≤ MaxD)
    (hfb : FrameStackBounded fs (MaxD - 2 * ((encTokens orig1).length + (encTokens orig2).length + 1))
        (MaxD - ((encTokens orig1).length + (encTokens orig2).length + 1)))
    (hout : (encList accToks).length + (shiftTokBound off tok +
        (shiftRemBound off (encTokens orig1) + shiftRemBound off (encTokens orig2))) ≤ MaxOut)
    (ih1 : ShiftFoldProp isBang off maxW MaxStackLen MaxD MaxOut orig1)
    (ih2 : ShiftFoldProp isBang off maxW MaxStackLen MaxD MaxOut orig2) :
    (tok :: (encTokens orig1 ++ encTokens orig2)).foldl (fun a tk => shiftStepW isBang off maxW tk a)
      (pairWord (encList accToks) (encStack ((m, dL, dB) :: fs))) =
    pairWord (encList (accToks ++ (tok :: (encTokens c1 ++ encTokens c2)))) (encStack fs) := by
  rw [List.foldl_cons, List.foldl_append]
  simp only [Nat.mul_add, Nat.mul_one] at hdL hfb
  have hp1 := encTokens_length_pos orig1
  have hp2 := encTokens_length_pos orig2
  have htb : (encList [tok]).length ≤ shiftTokBound off tok := by
    simp only [encList_cons, encList_nil, pairWord_length, List.length_nil, shiftTokBound]
    omega
  have hout_acc1 : (encList (accToks ++ [tok])).length + shiftRemBound off (encTokens orig1) +
      shiftRemBound off (encTokens orig2) ≤ MaxOut := by
    rw [encList_append, List.length_append]
    omega
  have hout1 : (encList (accToks ++ [tok])).length ≤ MaxOut := by omega
  have hfs1 : (pushFrames tag (m, dL, dB) ++ fs).length ≤ MaxStackLen := by
    rw [hpush]; simp only [List.cons_append, List.nil_append, List.length_cons]
    omega
  have hfb1 : FrameStackBounded (pushFrames tag (m, dL, dB) ++ fs) MaxD MaxD := by
    rw [hpush]; simp only [List.cons_append, List.nil_append]
    exact frameStackBounded_cons hf1m (by omega) (by omega)
      (frameStackBounded_cons hf2m (by omega) (by omega)
        (frameStackBounded_mono hfb (by omega) (by omega)))
  rw [shift_one_step hmax htag htok' hout1 hfs1 hfb1, hpush]
  simp only [List.cons_append, List.nil_append]
  have hfb_t1 : FrameStackBounded ((m2, dL2, dB2) :: fs) (MaxD - 2 * (encTokens orig1).length)
      (MaxD - (encTokens orig1).length) :=
    frameStackBounded_cons hf2m (by omega) (by omega)
      (frameStackBounded_mono hfb (by omega) (by omega))
  have hres1 := ih1 m1 dL1 dB1 ((m2, dL2, dB2) :: fs) (accToks ++ [tok])
    (by simp only [List.length_cons]; omega) hf1m (by omega) (by omega) hfb_t1 (by omega)
  rw [hce1] at hres1
  rw [hres1]
  have hfb_t2 : FrameStackBounded fs (MaxD - 2 * (encTokens orig2).length)
      (MaxD - (encTokens orig2).length) :=
    frameStackBounded_mono hfb (by omega) (by omega)
  have hc1 := encTermW_shiftExpect_le off orig1 isBang m1 dL1 dB1
  rw [hce1] at hc1
  have hout2 : (encList (accToks ++ [tok] ++ encTokens c1)).length +
      shiftRemBound off (encTokens orig2) ≤ MaxOut := by
    rw [encList_append, List.length_append]
    have hc1' : (encList (encTokens c1)).length ≤ shiftRemBound off (encTokens orig1) := hc1
    omega
  have hres2 := ih2 m2 dL2 dB2 fs (accToks ++ [tok] ++ encTokens c1)
    (by omega) hf2m (by omega) (by omega) hfb_t2 hout2
  rw [hce2] at hres2
  simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using hres2

/-- Structural induction proving `shiftW` fold computes `renLin` or `renBang`. -/
private theorem shiftFold_eq (isBang : Bool) (off : Nat) (maxW : Word)
    (MaxStackLen MaxD MaxOut : Nat)
    (hmax : 2 * MaxOut + 1 + MaxStackLen * (6 * MaxD + 13) ≤ maxW.length) :
    ∀ t : ELLTerm, ShiftFoldProp isBang off maxW MaxStackLen MaxD MaxOut t
  | .var i => fun m dL dB fs accToks hfs _ _ _ hfb hout => by
      simp only [encTokens, List.foldl_cons, List.foldl_nil]
      have htag : fstWord (tokVar i) = List.replicate 0 true := by simp [tokVar, fstWord_pairWord]
      have htok : shiftTokStep (if isBang then [true] else []) (List.replicate off true)
          (tokVar i) (encFrame (m, dL, dB)) =
          if m = 0 ∧ ¬isBang then tokVar (shiftAbove dL off i) else tokVar i := by
        unfold shiftTokStep encFrame mkFrameW tokVar
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        cases m <;> cases isBang <;> simp [shiftAbove]
        split_ifs
        · rfl
        · rw [List.replicate_add]
      have hspec : encTokens (shiftExpect isBang m dL dB off (.var i)) =
          [if m = 0 ∧ ¬isBang then tokVar (shiftAbove dL off i) else tokVar i] := by
        unfold shiftExpect; split_ifs <;> simp_all [renBang, renLin, encTokens]
      have hlen_res : (encList (accToks ++ [if m = 0 ∧ ¬isBang then
          tokVar (shiftAbove dL off i) else tokVar i])).length ≤ MaxOut := by
        have hle := encTermW_shiftExpect_le off (.var i) isBang m dL dB
        rw [encTermW, hspec, encTokens] at hle
        rw [encList_append, List.length_append]
        simp only [encTokens] at hout
        omega
      have hfs1 : (pushFrames 0 (m, dL, dB) ++ fs).length ≤ MaxStackLen := by
        simp only [pushFrames, List.nil_append]; simp only [encTokens, List.length_cons,
          List.length_nil] at hfs; omega
      have hfb1 : FrameStackBounded (pushFrames 0 (m, dL, dB) ++ fs) MaxD MaxD := by
        simpa [pushFrames, encTokens] using frameStackBounded_mono hfb (by omega) (by omega)
      simpa [pushFrames, hspec] using shift_one_step hmax htag htok hlen_res hfs1 hfb1
  | .unit => fun m dL dB fs accToks hfs _ _ _ hfb hout => by
      simp only [encTokens, List.foldl_cons, List.foldl_nil]
      have htag : fstWord tokUnit = List.replicate 1 true := by simp [tokUnit, fstWord_pairWord]
      have htok : shiftTokStep (if isBang then [true] else []) (List.replicate off true)
          tokUnit (encFrame (m, dL, dB)) = tokUnit := by
        unfold shiftTokStep encFrame mkFrameW tokUnit
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        cases m <;> cases isBang <;> rfl
      have hlen_res : (encList (accToks ++ [tokUnit])).length ≤ MaxOut := by
        rw [encList_append, List.length_append]
        simp only [encTokens, shiftRemBound, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, Nat.add_zero, shiftTokBound] at hout
        simp only [encList_cons, encList_nil, pairWord_length, List.length_nil]
        omega
      have hfs1 : (pushFrames 1 (m, dL, dB) ++ fs).length ≤ MaxStackLen := by
        simp only [pushFrames, List.nil_append]; simp only [encTokens, List.length_cons,
          List.length_nil] at hfs; omega
      have hfb1 : FrameStackBounded (pushFrames 1 (m, dL, dB) ++ fs) MaxD MaxD := by
        simpa [pushFrames, encTokens] using frameStackBounded_mono hfb (by omega) (by omega)
      have hrhs : shiftExpect isBang m dL dB off .unit = .unit := by
        unfold shiftExpect; split_ifs <;> rfl
      simpa [pushFrames, hrhs, encTokens] using shift_one_step hmax htag htok hlen_res hfs1 hfb1
  | .lam t => fun m dL dB fs accToks hfs hm hdL hdB hfb hout => by
      have ih := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax t
      have htag : fstWord tokLam = List.replicate 2 true := by simp [tokLam, fstWord_pairWord]
      have htok : shiftTokStep (if isBang then [true] else []) (List.replicate off true)
          tokLam (encFrame (m, dL, dB)) = tokLam := by
        unfold shiftTokStep encFrame mkFrameW tokLam
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        cases m <;> cases isBang <;> rfl
      have htoklen : (encList [tokLam]).length ≤ shiftTokBound off tokLam := by
        simp [encList_cons, encList_nil, pairWord_length, shiftTokBound]
      have hres := shift_unary_step hmax htag (rfl : pushFrames 2 (m, dL, dB) = [(m, dL + 1, dB)])
        htok htoklen hm (by omega) (by omega)
        (by simpa [encTokens] using hfs) (by simpa [encTokens] using hdL)
        (by simpa [encTokens] using hdB) (by simpa [encTokens] using hfb)
        (by simpa [encTokens, shiftRemBound, List.map_cons, List.sum_cons] using hout) rfl ih
      have hspec : encTokens (shiftExpect isBang m dL dB off (.lam t)) =
          tokLam :: encTokens (shiftExpect isBang m (dL + 1) dB off t) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens, liftRen_shiftAbove]
      simpa [encTokens, hspec] using hres
  | .tlam t => fun m dL dB fs accToks hfs hm hdL hdB hfb hout => by
      have ih := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax t
      have htag : fstWord tokTlam = List.replicate 3 true := by simp [tokTlam, fstWord_pairWord]
      have htok : shiftTokStep (if isBang then [true] else []) (List.replicate off true)
          tokTlam (encFrame (m, dL, dB)) = tokTlam := by
        unfold shiftTokStep encFrame mkFrameW tokTlam
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        cases m <;> cases isBang <;> rfl
      have htoklen : (encList [tokTlam]).length ≤ shiftTokBound off tokTlam := by
        simp [encList_cons, encList_nil, pairWord_length, shiftTokBound]
      have hres := shift_unary_step hmax htag (rfl : pushFrames 3 (m, dL, dB) = [(m, dL, dB)])
        htok htoklen hm (by omega) (by omega)
        (by simpa [encTokens] using hfs) (by simpa [encTokens] using hdL)
        (by simpa [encTokens] using hdB) (by simpa [encTokens] using hfb)
        (by simpa [encTokens, shiftRemBound, List.map_cons, List.sum_cons] using hout) rfl ih
      have hspec : encTokens (shiftExpect isBang m dL dB off (.tlam t)) =
          tokTlam :: encTokens (shiftExpect isBang m dL dB off t) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens]
      simpa [encTokens, hspec] using hres
  | .tapp t => fun m dL dB fs accToks hfs hm hdL hdB hfb hout => by
      have ih := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax t
      have htag : fstWord tokTapp = List.replicate 4 true := by simp [tokTapp, fstWord_pairWord]
      have htok : shiftTokStep (if isBang then [true] else []) (List.replicate off true)
          tokTapp (encFrame (m, dL, dB)) = tokTapp := by
        unfold shiftTokStep encFrame mkFrameW tokTapp
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        cases m <;> cases isBang <;> rfl
      have htoklen : (encList [tokTapp]).length ≤ shiftTokBound off tokTapp := by
        simp [encList_cons, encList_nil, pairWord_length, shiftTokBound]
      have hres := shift_unary_step hmax htag (rfl : pushFrames 4 (m, dL, dB) = [(m, dL, dB)])
        htok htoklen hm (by omega) (by omega)
        (by simpa [encTokens] using hfs) (by simpa [encTokens] using hdL)
        (by simpa [encTokens] using hdB) (by simpa [encTokens] using hfb)
        (by simpa [encTokens, shiftRemBound, List.map_cons, List.sum_cons] using hout) rfl ih
      have hspec : encTokens (shiftExpect isBang m dL dB off (.tapp t)) =
          tokTapp :: encTokens (shiftExpect isBang m dL dB off t) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens]
      simpa [encTokens, hspec] using hres
  | .app t u => fun m dL dB fs accToks hfs hm hdL hdB hfb hout => by
      have iht := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax t
      have ihu := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax u
      have htag : fstWord tokApp = List.replicate 5 true := by simp [tokApp, fstWord_pairWord]
      have htok : shiftTokStep (if isBang then [true] else []) (List.replicate off true)
          tokApp (encFrame (m, dL, dB)) = tokApp := by
        unfold shiftTokStep encFrame mkFrameW tokApp
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        cases m <;> cases isBang <;> rfl
      have hres := shift_binary_step hmax htag
        (rfl : pushFrames 5 (m, dL, dB) = [(m, dL, dB), (m, dL, dB)])
        htok hm (by omega) (by omega) hm (by omega) (by omega) rfl rfl
        (by simpa [encTokens] using hfs) (by simpa [encTokens] using hdL)
        (by simpa [encTokens] using hdB) (by simpa [encTokens] using hfb)
        (by simpa [encTokens, shiftRemBound, List.map_cons, List.map_append, List.sum_cons,
          List.sum_append] using hout) iht ihu
      have hspec : encTokens (shiftExpect isBang m dL dB off (.app t u)) = tokApp ::
          (encTokens (shiftExpect isBang m dL dB off t) ++
            encTokens (shiftExpect isBang m dL dB off u)) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens]
      simpa [encTokens, hspec] using hres
  | .pair t u => fun m dL dB fs accToks hfs hm hdL hdB hfb hout => by
      have iht := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax t
      have ihu := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax u
      have htag : fstWord tokPair = List.replicate 6 true := by simp [tokPair, fstWord_pairWord]
      have htok : shiftTokStep (if isBang then [true] else []) (List.replicate off true)
          tokPair (encFrame (m, dL, dB)) = tokPair := by
        unfold shiftTokStep encFrame mkFrameW tokPair
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        cases m <;> cases isBang <;> rfl
      have hres := shift_binary_step hmax htag
        (rfl : pushFrames 6 (m, dL, dB) = [(m, dL, dB), (m, dL, dB)])
        htok hm (by omega) (by omega) hm (by omega) (by omega) rfl rfl
        (by simpa [encTokens] using hfs) (by simpa [encTokens] using hdL)
        (by simpa [encTokens] using hdB) (by simpa [encTokens] using hfb)
        (by simpa [encTokens, shiftRemBound, List.map_cons, List.map_append, List.sum_cons,
          List.sum_append] using hout) iht ihu
      have hspec : encTokens (shiftExpect isBang m dL dB off (.pair t u)) = tokPair ::
          (encTokens (shiftExpect isBang m dL dB off t) ++
            encTokens (shiftExpect isBang m dL dB off u)) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens]
      simpa [encTokens, hspec] using hres
  | .letPair p t => fun m dL dB fs accToks hfs hm hdL hdB hfb hout => by
      have ihp := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax p
      have iht := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax t
      have htag : fstWord tokLetPair = List.replicate 7 true := by simp [tokLetPair, fstWord_pairWord]
      have htok : shiftTokStep (if isBang then [true] else []) (List.replicate off true)
          tokLetPair (encFrame (m, dL, dB)) = tokLetPair := by
        unfold shiftTokStep encFrame mkFrameW tokLetPair
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        cases m <;> cases isBang <;> rfl
      have hres := shift_binary_step hmax htag
        (rfl : pushFrames 7 (m, dL, dB) = [(m, dL, dB), (m, dL + 2, dB)])
        htok hm (by omega) (by omega) hm (by omega) (by omega) rfl rfl
        (by simpa [encTokens] using hfs) (by simpa [encTokens] using hdL)
        (by simpa [encTokens] using hdB) (by simpa [encTokens] using hfb)
        (by simpa [encTokens, shiftRemBound, List.map_cons, List.map_append, List.sum_cons,
          List.sum_append] using hout) ihp iht
      have hspec : encTokens (shiftExpect isBang m dL dB off (.letPair p t)) = tokLetPair ::
          (encTokens (shiftExpect isBang m dL dB off p) ++
            encTokens (shiftExpect isBang m (dL + 2) dB off t)) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens, liftRen2_shiftAbove]
      simpa [encTokens, hspec] using hres
  | .letUnit u t => fun m dL dB fs accToks hfs hm hdL hdB hfb hout => by
      have ihu := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax u
      have iht := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax t
      have htag : fstWord tokLetUnit = List.replicate 8 true := by simp [tokLetUnit, fstWord_pairWord]
      have htok : shiftTokStep (if isBang then [true] else []) (List.replicate off true)
          tokLetUnit (encFrame (m, dL, dB)) = tokLetUnit := by
        unfold shiftTokStep encFrame mkFrameW tokLetUnit
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        cases m <;> cases isBang <;> rfl
      have hres := shift_binary_step hmax htag
        (rfl : pushFrames 8 (m, dL, dB) = [(m, dL, dB), (m, dL, dB)])
        htok hm (by omega) (by omega) hm (by omega) (by omega) rfl rfl
        (by simpa [encTokens] using hfs) (by simpa [encTokens] using hdL)
        (by simpa [encTokens] using hdB) (by simpa [encTokens] using hfb)
        (by simpa [encTokens, shiftRemBound, List.map_cons, List.map_append, List.sum_cons,
          List.sum_append] using hout) ihu iht
      have hspec : encTokens (shiftExpect isBang m dL dB off (.letUnit u t)) = tokLetUnit ::
          (encTokens (shiftExpect isBang m dL dB off u) ++
            encTokens (shiftExpect isBang m dL dB off t)) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens]
      simpa [encTokens, hspec] using hres
  | .letBang e t => fun m dL dB fs accToks hfs hm hdL hdB hfb hout => by
      have ihe := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax e
      have iht := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax t
      have htag : fstWord tokLetBang = List.replicate 9 true := by simp [tokLetBang, fstWord_pairWord]
      have htok : shiftTokStep (if isBang then [true] else []) (List.replicate off true)
          tokLetBang (encFrame (m, dL, dB)) = tokLetBang := by
        unfold shiftTokStep encFrame mkFrameW tokLetBang
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]
        cases m <;> cases isBang <;> rfl
      have hres := shift_binary_step hmax htag
        (rfl : pushFrames 9 (m, dL, dB) = [(m, dL, dB), (m, dL, dB + 1)])
        htok hm (by omega) (by omega) hm (by omega) (by omega) rfl rfl
        (by simpa [encTokens] using hfs) (by simpa [encTokens] using hdL)
        (by simpa [encTokens] using hdB) (by simpa [encTokens] using hfb)
        (by simpa [encTokens, shiftRemBound, List.map_cons, List.map_append, List.sum_cons,
          List.sum_append] using hout) ihe iht
      have hspec : encTokens (shiftExpect isBang m dL dB off (.letBang e t)) = tokLetBang ::
          (encTokens (shiftExpect isBang m dL dB off e) ++
            encTokens (shiftExpect isBang m dL (dB + 1) off t)) := by
        unfold shiftExpect; split_ifs <;> simp [renBang, renLin, encTokens, liftRen_shiftAbove]
      simpa [encTokens, hspec] using hres
  | .box xs body => fun m dL dB fs accToks hfs hm hdL hdB hfb hout => by
      have ih := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax body
      have htag : fstWord (tokBox xs) = List.replicate 10 true := by simp [tokBox, fstWord_pairWord]
      let tok' := if decide (m = 0 ∧ isBang) then tokBox (xs.map (shiftAbove dB off)) else tokBox xs
      let m' := if m == 0 then 1 else 2
      have htok : shiftTokStep (if isBang then [true] else []) (List.replicate off true)
          (tokBox xs) (encFrame (m, dL, dB)) = tok' := by
        unfold shiftTokStep encFrame mkFrameW tokBox
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate, tok']
        cases m <;> cases isBang <;> simp [shiftNatListW_eq, tokBox]
      have htoklen : (encList [tok']).length ≤ shiftTokBound off (tokBox xs) := by
        simpa [tok'] using tokBox_shift_tokBound xs (decide (m = 0 ∧ isBang)) dB off
      have hm'_le : m' ≤ 2 := by cases m <;> simp [m']
      have hchild : shiftExpect isBang m' 0 0 off body = body := by
        cases m <;> simp [m', shiftExpect]
      have hres := shift_unary_step hmax htag
        (rfl : pushFrames 10 (m, dL, dB) = [(m', 0, 0)])
        htok htoklen hm'_le (by omega) (by omega)
        (by simpa [encTokens] using hfs) (by simpa [encTokens] using hdL)
        (by simpa [encTokens] using hdB) (by simpa [encTokens] using hfb)
        (by simpa [encTokens, shiftRemBound, List.map_cons, List.sum_cons] using hout) hchild ih
      have hspec : encTokens (shiftExpect isBang m dL dB off (.box xs body)) =
          tok' :: encTokens body := by
        unfold shiftExpect; dsimp only [tok']; split_ifs <;> simp_all [renBang, renLin, encTokens]
      simpa [encTokens, hspec] using hres

/-- Helper connecting `shiftW` on unary `cut, off` to `renLin` or `renBang`. -/
private theorem shiftW_eq_aux (isBang : Bool) (t : ELLTerm) (cut off : Nat) :
    shiftW (if isBang then [true] else []) (encTermW t)
        (List.replicate cut true) (List.replicate off true) =
      encTermW (if isBang then renBang (shiftAbove cut off) t else renLin (shiftAbove cut off) t) := by
  unfold shiftW
  dsimp only
  rw [encTermW_eq t, foldEncListRun_eq (ws := encTokens t) rfl]
  simp only [List.length_replicate]
  let tW := encTermW t
  let cutW := List.replicate cut true
  let offW := List.replicate off true
  let maxW := List.replicate ((63 + 1) * ((tW ++ cutW ++ offW).length + 1) ^ 2) true
  let MaxStackLen := (encTokens t).length + 1
  let MaxD := cut + 2 * (encTokens t).length
  let MaxOut := tW.length + 4 * tW.length * off
  have hlen : (tW ++ cutW ++ offW).length = tW.length + cut + off := by
    simp only [cutW, offW, List.length_append, List.length_replicate]
  have hmax_len : maxW.length = 64 * (tW.length + cut + off + 1) ^ 2 := by
    simp only [maxW, List.length_replicate, hlen]
  let N := tW.length + cut + off + 1
  have hmax : 2 * MaxOut + 1 + MaxStackLen * (6 * MaxD + 13) ≤ maxW.length := by
    have hts : (encTokens t).length ≤ tW.length := encList_length_ge (encTokens t)
    have hpos := encTokens_length_pos t
    have hN1 : tW.length ≤ N := by omega
    have hN2 : off ≤ N := by omega
    have hmul : tW.length * off ≤ N * N := Nat.mul_le_mul hN1 hN2
    have h8 : 8 * (tW.length * off) ≤ 8 * (N * N) := Nat.mul_le_mul_left 8 hmul
    have h8a : 2 * (4 * tW.length * off) = 8 * (tW.length * off) := by
      rw [← Nat.mul_assoc 2 (4 * tW.length) off, ← Nat.mul_assoc 2 4 tW.length]
      rw [show (2 * 4 : Nat) = 8 from rfl, Nat.mul_assoc 8]
    have h1 : 2 * MaxOut + 1 ≤ 2 * tW.length + 1 + 8 * (N * N) := by
      dsimp only [MaxOut]
      rw [Nat.mul_add 2, h8a]
      omega
    have h2 : MaxStackLen * (6 * MaxD + 13) ≤ 26 * (N * N) := by
      have hm1 : MaxStackLen ≤ 2 * N := by omega
      have hm2 : 6 * MaxD + 13 ≤ 13 * N := by omega
      have hmul2 := Nat.mul_le_mul hm1 hm2
      have h26 : (2 * N) * (13 * N) = 26 * (N * N) := by
        rw [Nat.mul_assoc 2, Nat.mul_left_comm N 13, ← Nat.mul_assoc 2 13]
      omega
    have h3 : 2 * tW.length + 1 ≤ 30 * (N * N) := by
      have hle : tW.length ≤ N * N :=
        Nat.le_trans (by omega) (Nat.le_mul_of_pos_right N (by omega))
      have hpos1 : 1 ≤ N * N := Nat.mul_pos (by omega) (by omega)
      omega
    have h64 : 8 * (N * N) + 26 * (N * N) + 30 * (N * N) = 64 * (N * N) := by
      simp only [← Nat.add_mul]
    rw [hmax_len, Nat.pow_two]
    change _ ≤ 64 * (N * N)
    omega
  have hinit_le : (pairWord [] (pairWord (mkFrameW [] (List.replicate cut true)
      (List.replicate cut true)) [])).length ≤ maxW.length := by
    have hfr : (mkFrameW [] (List.replicate cut true) (List.replicate cut true)).length =
        3 * cut + 2 := by
      simp only [mkFrameW, pairWord_length, List.length_nil, List.length_replicate]
      omega
    rw [pairWord_length, pairWord_length, hfr, hmax_len]
    have hsq : cut + 1 ≤ (tW.length + cut + off + 1) ^ 2 := by
      have hbase : cut + 1 ≤ tW.length + cut + off + 1 := by omega
      exact Nat.le_trans hbase (Nat.le_self_pow (by omega) _)
    have h64c : 6 * (cut + 1) ≤ 64 * (tW.length + cut + off + 1) ^ 2 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left 64 hsq)
    simp only [List.length_nil]
    omega
  have hstep_fun : (fun a e => capLen (shiftFoldStepFn
      (pairWord (if isBang then [true] else []) (pairWord tW (pairWord cutW offW))) e a) maxW) =
      (fun a tok => shiftStepW isBang off maxW tok a) := by
    funext a tok
    simp only [shiftFoldStepFn, shiftStepW, fstWord_pairWord, sndWord_pairWord]
    rfl
  change fstWord ((encTokens t).foldl (fun a e => capLen (shiftFoldStepFn
    (pairWord (if isBang then [true] else []) (pairWord tW (pairWord cutW offW))) e a) maxW)
    (capLen (pairWord (encList []) (encStack [(0, cut, cut)])) maxW)) = _
  rw [hstep_fun, capLen_eq_of_le (by simpa [encStack, encFrame] using hinit_le)]
  have hfold := shiftFold_eq isBang off maxW MaxStackLen MaxD MaxOut hmax t 0 cut cut [] []
    (by simp [MaxStackLen]) (by omega) (by dsimp only [MaxD]; omega) (by dsimp only [MaxD]; omega)
    (fun g hg => by simp at hg)
    (by simpa [encList, MaxOut, tW] using shiftRemBound_encTokens_le off t)
  rw [hfold, fstWord_pairWord, List.nil_append]
  rfl

/-- `shiftW []` computes `renLin (shiftAbove cut off)` on `encTermW t`. -/
theorem shiftW_lin_eq (t : ELLTerm) (cut off : Nat) :
    shiftW [] (encTermW t) (List.replicate cut true) (List.replicate off true) =
      encTermW (renLin (shiftAbove cut off) t) := by
  simpa using shiftW_eq_aux false t cut off

/-- `shiftW [true]` computes `renBang (shiftAbove cut off)` on `encTermW t`. -/
theorem shiftW_bang_eq (t : ELLTerm) (cut off : Nat) :
    shiftW [true] (encTermW t) (List.replicate cut true) (List.replicate off true) =
      encTermW (renBang (shiftAbove cut off) t) := by
  simpa using shiftW_eq_aux true t cut off

end CoreTokenTerms

end PNP.ElementaryLinearLogic
