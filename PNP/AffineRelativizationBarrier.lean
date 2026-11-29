import PNP.AffineRelativizationCore
import PNP.AffineOracleMachines
import PNP.AlgebrizationBarrier
import PNP.MachineAlgebrizationCore
import PNP.MachineAlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.WilliamsACC0Bridge
import Mathlib.Data.Finset.Powerset

/-!
# Symmetric Affine Relativization Barrier: Sumcheck, Collapse, Dual Separations, and White-Box Evasion

This module completes the formalization of **Aydinlioglu & Bach** (*CCC 2018* / `ECCC TR16-040` Rev #3,
*Affine Relativization: Unifying the Algebrization and Relativization Barriers*), grounded in the
single-oracle symmetric classes `InSymP`, `InSymNP`, `InSymCoNP`, `InSymPSPACE`, `InSymPPoly`, and
`InSymIP` over fixed per-length prime fields `ZMod (algPrime n)` from `PNP.AffineRelativizationCore`
and `PNP.AffineOracleMachines`.

Following Aaronson & Wigderson (2009) (*Algebrization: A New Barrier in Complexity Theory*) and
prior Lean formalizations of asymmetric algebrization in `open-goat/pequalnp-proofs`
(`Library/L065.lean`, `Library/L076.lean`), this module resolves the `O` vs `Õ` oracle asymmetry by
proving all four core theorems of symmetric affine relativization over one single affine oracle `A`:

1. **Theorem 1 — Symmetric Affine `Sumcheck` / `coNP` Protocol (`sumcheck_holds_for_all_affine_oracles`):**
   For **every** affine oracle `A` (`IsAffineOracle A`), affine-line restriction has univariate degree
   at most the input dimension `m`, and the clocked verifier `sumcheckVerifierMachine` querying **only
   `A` itself** decides `sumcheckCountLang (extractBoolOracle A)` in `InSymIP A` with completeness `1`
   and soundness error strictly below `2 ^ (-n)` (together with `arithQBF_correct` / `#SAT` bridges).

2. **Theorem 2 — Symmetric Affine Collapse (`exists_affine_oracle_np_eq_p`):**
   Constructs an explicit length-stratified universal affine oracle
   `symCollapseOracle := affineExt symCollapseBoolOracle` (`IsAffineOracle symCollapseOracle`)
   querying `affineExt` inside its own prefix tower so that **`NP^A = P^A`** and **`coNP^A = P^A`**
   (and `NP^A ⊆ P^A/poly`) hold symmetrically relative to the exact same oracle `A`.

3. **Theorem 3 — Dual Symmetric Affine Separations Over a Single Oracle (`symSepOracle`):**
   Constructs **one single** affine oracle `symSepOracle := affineExt symSepBoolOracle`
   (`IsAffineOracle symSepOracle`) via alternating diagonalization stages against `AlgOracleCircuit`s /
   deterministic `AlgOracleMachine`s on `lDisjLang` and clocked nondeterministic `AlgOracleMachine`
   verifiers on `lDisjCompLang`, proving both:
   - `NP^{symSepOracle} ⊄ P^{symSepOracle}/poly` and `NP^{symSepOracle} ≠ P^{symSepOracle}`
     (`exists_affine_oracle_np_not_in_p_poly`), and
   - `coNP^{symSepOracle} ⊄ NP^{symSepOracle}` (`exists_affine_oracle_conp_not_in_np`).

4. **Theorem 4 — Non-Affine White-Box Evasion & Unified Six-Barriers Panorama:**
   Exhibits concrete non-affine white-box mechanisms that violate `IsAffineOracle` invariance—tableau
   syntactic non-extensionality (`compileTableauWord_non_extensional`), bit-decomposition gates
   (`bitDecompOracle_not_isAffine`), and the butterfly integer zeta transform (`fastZetaNat_spec`)—
   proving `non_affine_whitebox_evades_affine_relativization` and uniting all six classical and modern
   complexity barriers in `affine_relativization_six_barriers_synthesis`.

**Scope boundary.** All complexity collapses and separations established here are relativized or
affinely relativized relative to explicit oracle models; unrelativized `P vs NP` remains open and is
not claimed.
-/

namespace PNP.AffineRelativizationBarrier

open PNP.AlgebrizationBarrier
open PNP.MachineAlgebrizationCore
open PNP.MachineAlgebrizationBarrier
open PNP.AffineRelativizationCore
open PNP.AffineOracleMachines
open PNP.OracleCircuit (unary unary_length parseUnary parseUnary_append parseUnary_sound)

/-! ## Section 1: Theorem 1 — Symmetric Affine `Sumcheck` / `coNP` Protocol -/

/-- **Theorem 1 — Symmetric Affine `Sumcheck` / `coNP` Protocol (`sumcheck_holds_for_all_affine_oracles`):**
For **every** affine oracle `A : AlgOracle` (`IsAffineOracle A`), letting `O := extractBoolOracle A`:
1. Restricting `A m` along any affine line `t ↦ u + t • v` produces a univariate polynomial of degree `≤ m`;
2. Running the clocked verifier `sumcheckVerifierMachine` against **only `A` itself** accepts true support
   counts `(n, boolSupportCount n (O n))` with completeness `1`;
3. Any false claim `c ≠ boolSupportCount n (O n)` is accepted on at most `n * (algPrime n) ^ (n - 1)`
   challenges in `(ZMod (algPrime n))^n`, giving strict soundness error `< 2 ^ (-n)`;
4. `sumcheckCountLang O` lies symmetrically in `InSymIP A`;
5. Both `sumcheck_sat_count_algebrizes` and `arithQBF_correct` hold over `ZMod (algPrime n)`. -/
theorem sumcheck_holds_for_all_affine_oracles (A : AlgOracle) (hA : IsAffineOracle A) :
    let O := extractBoolOracle A
    (∀ (m : Nat) (u v : Fin m → ZMod (algPrime m)),
      ∃ g : UPoly (algPrime m),
        uPolyHasDegLe (algPrime m) m g = true ∧
        ∀ t : ZMod (algPrime m), evalUPoly (algPrime m) g t = A m (affineLine u v t)) ∧
    (∀ (n : Nat) (r : Fin n → ZMod (algPrime n)),
      let x := unary n ++ unary (boolSupportCount n (O n))
      let T := 30 * (x.length + n + 2) ^ 1
      (runAlgMachineSteps sumcheckVerifierMachine A T
        (initAlgState x [] (encodeSumcheckWork
          (honestSumcheckProver (algPrime n) (A n)) r))).halted = some true) ∧
    (∀ (n c : Nat) (P : SumcheckProver (algPrime n) n),
      c ≠ boolSupportCount n (O n) →
      let x := unary n ++ unary c
      let T := 30 * (x.length + n + 2) ^ 1
      let cnt := ((allFieldPoints (algPrime n) n).filter fun r =>
        (runAlgMachineSteps sumcheckVerifierMachine A T
          (initAlgState x [] (encodeSumcheckWork P r))).halted == some true).length
      cnt ≤ n * (algPrime n) ^ (n - 1) ∧ 2 ^ n * cnt < (algPrime n) ^ n) ∧
    InSymIP A (sumcheckCountLang O) ∧
    ((∀ (n : Nat) (f : PNP.FiniteSearch.Formula n),
        (∀ r : Fin n → ZMod (algPrime n),
          sumcheckVerify (algPrime n) 1 (mleExt (algPrime n) f.eval)
            ((boolSupportCount n f.eval : Nat) : ZMod (algPrime n))
            (honestSumcheckProver (algPrime n) (mleExt (algPrime n) f.eval)) r = true) ∧
        (∀ (claim : ZMod (algPrime n)) (P : SumcheckProver (algPrime n) n),
          claim ≠ ((boolSupportCount n f.eval : Nat) : ZMod (algPrime n)) →
          ((allFieldPoints (algPrime n) n).filter fun r =>
            sumcheckVerify (algPrime n) 1 (mleExt (algPrime n) f.eval) claim P r).length ≤
              n * (algPrime n) ^ (n - 1))) ∧
      (∀ (m : Nat) (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
        arithQBFRound (algPrime m) qs (arithFormula (algPrime m) f).eval =
          boolToZMod (algPrime m) (PNP.SelfReduciblePSPACE.evalQBF qs f))) := by
  intro O
  have hAO : A = mleExtFixed O := affineOracle_eq_affineExt hA
  have hsc := sumcheck_algOracleMachine_algebrizes O
  refine ⟨fun m u v => affineExt_comp_affineLine_deg_le hA m u v, ?_, ?_, ?_, ?_⟩
  · intro n r
    rw [hAO]
    exact hsc.1 n r
  · intro n c P hc
    rw [hAO]
    exact hsc.2.1 n c P hc
  · rw [InSymIP, hAO]
    exact hsc.2.2
  · refine ⟨fun n f => sumcheck_sat_count_algebrizes (algPrime_isPrimeModulus n) f, ?_⟩
    intro m qs f
    exact arithQBF_correct (algPrime m) qs f

/-- Every Boolean oracle `O` places its Sumcheck counting language `sumcheckCountLang O` inside
`InSymIP (affineExt O)` querying only `affineExt O` itself. -/
theorem sumcheckCountLang_in_symIP (O : BooleanOracle) :
    InSymIP (affineExt O) (sumcheckCountLang O) := by
  have h := (sumcheck_holds_for_all_affine_oracles (affineExt O) (affineExt_isAffineOracle O)).2.2.2.1
  rwa [extractBoolOracle_affineExt] at h

/-! ## Section 2: Theorem 2 — Symmetric Affine Collapse (`NP^A = P^A` and `coNP^A = P^A`) -/

/-- Length-stratified prefix of the symmetric collapsing oracle: at slice `m`, decides bounded
nondeterministic halting of decoded `AlgOracleMachine`s querying the **affine extension**
`affineExt (symCollapsePrefix m)` across strictly smaller slices `< m`. -/
def symCollapsePrefix : Nat → BooleanOracle
  | 0, _, _ => false
  | m + 1, d, q =>
      if d < m then symCollapsePrefix m d q
      else if d = m then
        match parseCollapsePacket (vecToWord q) with
        | some (e, W, T, x) =>
            (wordsOfLenLe W).any fun w =>
              runAlgMachineWithWitness (decodeAlgMachine e)
                (affineExt (symCollapsePrefix m)) x w T == some true
        | none => false
      else false

/-- Underlying Boolean table of the symmetric affine collapsing oracle `symCollapseOracle`. -/
def symCollapseBoolOracle : BooleanOracle :=
  fun m q => symCollapsePrefix (m + 1) m q

/-- **Explicit Symmetric Collapsing Affine Oracle (`symCollapseOracle`):**
The canonical multilinear/affine extension of `symCollapseBoolOracle`, satisfying `IsAffineOracle`
and collapsing both `NP^{symCollapseOracle}` and `coNP^{symCollapseOracle}` to `P^{symCollapseOracle}`. -/
def symCollapseOracle : AlgOracle :=
  affineExt symCollapseBoolOracle

/-- `symCollapseOracle` is a valid affine oracle (`IsAffineOracle symCollapseOracle`). -/
theorem symCollapseOracle_isAffine : IsAffineOracle symCollapseOracle :=
  affineExt_isAffineOracle symCollapseBoolOracle

private theorem symCollapsePrefix_agree :
    ∀ {m₁ m₂ d : Nat} (q : Fin d → Bool),
      m₁ ≤ m₂ → d < m₁ → symCollapsePrefix m₂ d q = symCollapsePrefix m₁ d q
  | 0, _, _, _, _, hd => by omega
  | _ + 1, 0, _, _, hle, _ => by omega
  | m₁ + 1, m₂ + 1, d, q, hle, hd => by
      by_cases heq : m₁ = m₂
      · subst heq; rfl
      · have hd' : d < m₂ := by omega
        conv_lhs => unfold symCollapsePrefix
        simp only [hd', ↓reduceIte]
        exact symCollapsePrefix_agree q (by omega) hd

private theorem symCollapseBoolOracle_eq_prefix {m d : Nat} (hd : d < m) (q : Fin d → Bool) :
    symCollapseBoolOracle d q = symCollapsePrefix m d q :=
  (symCollapsePrefix_agree q (by omega) (Nat.lt_succ_self d)).symm

private theorem symParseCollapsePacket_T_lt {w : List Bool} {e W T : Nat} {x : List Bool}
    (h : parseCollapsePacket w = some (e, W, T, x)) : T < w.length := by
  unfold parseCollapsePacket at h
  cases h1 : parseUnary w with
  | none => simp [h1] at h
  | some p1 =>
      rcases p1 with ⟨e', r1⟩; simp only [h1] at h
      cases h2 : parseUnary r1 with
      | none => simp [h2] at h
      | some p2 =>
          rcases p2 with ⟨W', r2⟩; simp only [h2] at h
          cases h3 : parseUnary r2 with
          | none => simp [h3] at h
          | some p3 =>
              rcases p3 with ⟨T', x'⟩
              simp only [h3, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl⟩
              rw [parseUnary_sound w e' r1 h1, parseUnary_sound r1 W' r2 h2,
                parseUnary_sound r2 T' x' h3]
              simp only [List.length_append, unary_length]; omega

/-- **Symmetric Collapse Packet Specification (`symCollapseOracle_packet`):**
On every packet `pkt = encodeCollapsePacket e W T x`, `symCollapseBoolOracle` returns `true` iff
there exists a witness `w` of length `≤ W` accepted by `decodeAlgMachine e` within `T` steps while
querying the full symmetric affine oracle `symCollapseOracle`. -/
theorem symCollapseOracle_packet (e W T : Nat) (x : List Bool) :
    symCollapseBoolOracle (encodeCollapsePacket e W T x).length
      (wordToVec (encodeCollapsePacket e W T x)) = true ↔
      ∃ w : List Bool, w.length ≤ W ∧
        runAlgMachineWithWitness (decodeAlgMachine e) symCollapseOracle x w T = some true := by
  let pkt := encodeCollapsePacket e W T x
  change symCollapseBoolOracle pkt.length (wordToVec pkt) = true ↔ _
  have hparse : parseCollapsePacket (vecToWord (wordToVec pkt)) = some (e, W, T, x) := by
    rw [vecToWord_wordToVec]; exact parseCollapsePacket_encode e W T x
  have hTlt : T < pkt.length := symParseCollapsePacket_T_lt (parseCollapsePacket_encode e W T x)
  have hpref : symCollapseBoolOracle pkt.length (wordToVec pkt) =
      (wordsOfLenLe W).any fun w =>
        runAlgMachineWithWitness (decodeAlgMachine e)
          (affineExt (symCollapsePrefix pkt.length)) x w T == some true := by
    unfold symCollapseBoolOracle
    conv_lhs => unfold symCollapsePrefix
    simp only [Nat.lt_irrefl, ↓reduceIte, hparse]
  have hrun_eq (w : List Bool) :
      runAlgMachineWithWitness (decodeAlgMachine e)
        (affineExt (symCollapsePrefix pkt.length)) x w T =
      runAlgMachineWithWitness (decodeAlgMachine e) symCollapseOracle x w T := by
    unfold runAlgMachineWithWitness
    exact congrArg AlgMachState.halted (algOracleMachine_agree_lt_dim (decodeAlgMachine e)
      symCollapseOracle (affineExt (symCollapsePrefix pkt.length))
      x w T fun d hd pt => by
        have hslice : symCollapsePrefix pkt.length d = symCollapseBoolOracle d :=
          funext fun q => (symCollapseBoolOracle_eq_prefix (lt_trans hd hTlt) q).symm
        unfold affineExt symCollapseOracle mleExtFixed
        rw [hslice]; rfl)
  rw [hpref, List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hacc⟩
    rw [beq_iff_eq, hrun_eq w] at hacc
    exact ⟨w, mem_wordsOfLenLe_iff.mp hw, hacc⟩
  · rintro ⟨w, hw, hacc⟩
    exact ⟨w, mem_wordsOfLenLe_iff.mpr hw, by rw [beq_iff_eq, hrun_eq w]; exact hacc⟩

private theorem sym_code_block_lookup (M : AlgOracleMachine) (pre blk suf : List AlgInstr)
    (base : Nat) (hcode : M.code = pre ++ blk ++ suf) (hlen : pre.length = base) :
    ∀ j < blk.length, M.code[base + j]? = listAt? blk j := by
  intro j hj
  have h := getElem?_append_block pre blk suf hj
  rw [hlen] at h
  change listAt? M.code (base + j) = _
  rw [hcode]
  exact h

/-- Generic 1-query execution correctness for `collapseDeciderMachine` on any Boolean table `B`
and compatible algebraic oracle `Õ`. -/
theorem collapseDeciderMachine_for_oracle (e c_w k_w c_v k_v : Nat)
    (B : BooleanOracle) (Õ : AlgOracle)
    (hÕ : ∀ m b, Õ m (boolVec (algPrime m) b) = boolToZMod (algPrime m) (B m b))
    (x : List Bool) :
    let W := c_w * (x.length + 2) ^ k_w
    let T := c_v * (x.length + 2) ^ k_v
    let pkt := encodeCollapsePacket e W T x
    let steps := 4 * e + k_w + k_v + 18 + 5 * x.length + 4 * W + 4 * T
    runAlgMachine (collapseDeciderMachine e c_w k_w c_v k_v) Õ x steps =
      some (B pkt.length (wordToVec pkt)) := by
  intro W T pkt steps
  let M := collapseDeciderMachine e c_w k_w c_v k_v
  let p0 : List AlgInstr :=
    [.inputLen 3, .loadConst 1 1, .loadConst 2 0, .loadConst 0 2, .add 0 3 0, .loadConst 5 e]
  let b1 := 6; let b2 := b1 + 5; let b3 := b2 + (k_w + 1)
  let b4 := b3 + 5; let b5 := b4 + (k_v + 1); let b6 := b5 + 5; let b7 := b6 + 6
  let s1 := emitPushUnaryBlock b1; let s2 := emitPolyCode c_w k_w
  let s3 := emitPushUnaryBlock b3; let s4 := emitPolyCode c_v k_v
  let s5 := emitPushUnaryBlock b5; let s6 := emitPushInputBlock b6
  let s7 : List AlgInstr := [.queryOracle 0, .halt 0]
  have hMcode : M.code = p0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7 := rfl
  have hp0 : ∀ j < 6, M.code[j]? = p0[j]? := fun j hj => by
    rw [hMcode]; simp only [List.append_assoc]; exact List.getElem?_append_left (by simp [p0]; omega)
  have hb1 : ∀ j < 5, M.code[b1 + j]? = listAt? s1 j :=
    sym_code_block_lookup M p0 s1 (s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) b1
      (by rw [hMcode]; simp [List.append_assoc]) rfl
  have hb2 : ∀ j < k_w + 1, M.code[b2 + j]? = listAt? s2 j := by
    have := sym_code_block_lookup M (p0 ++ s1) s2 (s3 ++ s4 ++ s5 ++ s6 ++ s7) b2
      (by rw [hMcode]; simp [List.append_assoc]) (by simp [p0, s1, b1, b2])
    simpa [s2] using this
  have hb3 : ∀ j < 5, M.code[b3 + j]? = listAt? s3 j :=
    sym_code_block_lookup M (p0 ++ s1 ++ s2) s3 (s4 ++ s5 ++ s6 ++ s7) b3
      (by rw [hMcode]; simp [List.append_assoc]) (by simp [p0, s1, s2, b1, b2, b3]; omega)
  have hb4 : ∀ j < k_v + 1, M.code[b4 + j]? = listAt? s4 j := by
    have := sym_code_block_lookup M (p0 ++ s1 ++ s2 ++ s3) s4 (s5 ++ s6 ++ s7) b4
      (by rw [hMcode]; simp [List.append_assoc]) (by simp [p0, s1, s2, s3, b1, b2, b3, b4]; omega)
    simpa [s4] using this
  have hb5 : ∀ j < 5, M.code[b5 + j]? = listAt? s5 j :=
    sym_code_block_lookup M (p0 ++ s1 ++ s2 ++ s3 ++ s4) s5 (s6 ++ s7) b5
      (by rw [hMcode]; simp [List.append_assoc])
      (by simp [p0, s1, s2, s3, s4, b1, b2, b3, b4, b5]; omega)
  have hb6 : ∀ j < 6, M.code[b6 + j]? = listAt? s6 j :=
    sym_code_block_lookup M (p0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5) s6 s7 b6
      hMcode (by simp [p0, s1, s2, s3, s4, s5, b1, b2, b3, b4, b5, b6]; omega)
  have hb7_all : ∀ j < 2, M.code[b7 + j]? = listAt? s7 j :=
    sym_code_block_lookup M (p0 ++ s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6) s7 [] b7
      (by rw [hMcode]; simp [List.append_assoc])
      (by simp [p0, s1, s2, s3, s4, s5, s6, b1, b2, b3, b4, b5, b6, b7]; omega)
  have hb7 : M.code[b7]? = some (.queryOracle 0) ∧ M.code[b7 + 1]? = some (.halt 0) :=
    ⟨by simpa [s7] using hb7_all 0 (by decide), by simpa [s7] using hb7_all 1 (by decide)⟩
  let rInit := setReg (setReg (setReg (setReg (setReg (setReg (fun _ => 0) 3 x.length) 1 1) 2 0)
    0 2) 0 (x.length + 2)) 5 e
  let st1 : AlgMachState := { initAlgState x with pc := b1, regs := rInit }
  have hpre : runAlgMachineSteps M Õ 6 (initAlgState x) = st1 := by
    have hc0 : M.code[0]? = some (.inputLen 3) := by simpa [p0] using hp0 0 (by decide)
    have hc1 : M.code[1]? = some (.loadConst 1 1) := by simpa [p0] using hp0 1 (by decide)
    have hc2 : M.code[2]? = some (.loadConst 2 0) := by simpa [p0] using hp0 2 (by decide)
    have hc3 : M.code[3]? = some (.loadConst 0 2) := by simpa [p0] using hp0 3 (by decide)
    have hc4 : M.code[4]? = some (.add 0 3 0) := by simpa [p0] using hp0 4 (by decide)
    have hc5 : M.code[5]? = some (.loadConst 5 e) := by simpa [p0] using hp0 5 (by decide)
    simp [runAlgMachineSteps, stepAlgMachine, initAlgState, hc0, hc1, hc2, hc3, hc4, hc5,
      setReg, st1, rInit, b1]
  change (runAlgMachineSteps M Õ steps (initAlgState x)).halted = _
  rw [show steps = 6 + ((4 * e + 2) + ((k_w + 1) + ((4 * W + 2) + ((k_v + 1) +
      ((4 * T + 2) + ((5 * x.length + 2) + 2)))))) by omega]
  rw [runAlgMachineSteps_add, hpre]
  rw [runAlgMachineSteps_add, run_emitPushUnaryBlock M Õ b1 hb1 e st1 rfl rfl
    (by simp [st1, rInit, setReg]) (by simp [st1, rInit, setReg]) (by simp [st1, rInit])]
  rw [runAlgMachineSteps_add, run_emitPolyCode M Õ b2 c_w k_w hb2 _ rfl rfl]
  rw [runAlgMachineSteps_add, run_emitPushUnaryBlock M Õ b3 hb3 W _ rfl (by simp [b3, b2]; omega)
    (by simp [st1, rInit, setReg]) (by simp [st1, rInit, setReg])
    (by simp [st1, rInit, setReg, W])]
  rw [runAlgMachineSteps_add, run_emitPolyCode M Õ b4 c_v k_v hb4 _ rfl (by simp [b4, b3])]
  rw [runAlgMachineSteps_add, run_emitPushUnaryBlock M Õ b5 hb5 T _ rfl (by simp [b5, b4]; omega)
    (by simp [st1, rInit, setReg]) (by simp [st1, rInit, setReg])
    (by simp [st1, rInit, setReg, T])]
  rw [runAlgMachineSteps_add]
  obtain ⟨regs', _, hpushIn⟩ := run_emitPushInputBlock M Õ b6 hb6
    { st1 with
      pc := b5 + 5,
      regs := setReg (setReg (setReg (setReg (setReg rInit 5 0) 5 W) 5 0) 5 T) 5 0,
      qbuf := st1.qbuf ++ (unary e).map boolToNat ++ (unary W).map boolToNat ++
        (unary T).map boolToNat }
    rfl (by simp [b6, b5]) (by simp [rInit, setReg]) (by simp [st1, rInit, setReg, initAlgState])
  dsimp only
  have hst6_eq : (setReg (setReg (setReg (setReg (setReg st1.regs 5 0) 5
      (c_w * setReg st1.regs 5 0 0 ^ k_w)) 5 0) 5
      (c_v * setReg (setReg (setReg st1.regs 5 0) 5 (c_w * setReg st1.regs 5 0 0 ^ k_w)) 5 0 0 ^ k_v)) 5 0) =
      setReg (setReg (setReg (setReg (setReg rInit 5 0) 5 W) 5 0) 5 T) 5 0 := by
    simp [st1, rInit, setReg, W, T]
  rw [hst6_eq]
  dsimp only [st1, initAlgState] at hpushIn ⊢
  rw [hpushIn]
  have hqbuf : ([] ++ (unary e).map boolToNat ++ (unary W).map boolToNat ++
      (unary T).map boolToNat ++ x.map boolToNat) = pkt.map boolToNat := by
    simp [pkt, encodeCollapsePacket, List.map_append]
  simp only [hqbuf]
  have hans := algOracle_query_boolWord B Õ hÕ pkt
  have hfinal : runAlgMachineSteps M Õ 2
      { pc := b6 + 6, regs := regs', input := x, witness := [], work := fun _ => 0,
        qbuf := pkt.map boolToNat, halted := none } =
      { pc := b7 + 1,
        regs := setReg regs' 0 (boolToNat (B pkt.length (wordToVec pkt))),
        input := x, witness := [], work := fun _ => 0, qbuf := pkt.map boolToNat,
        halted := some (decide (boolToNat (B pkt.length (wordToVec pkt)) ≠ 0)) } := by
    simp [runAlgMachineSteps, stepAlgMachine, b7, hb7.1, hb7.2, hans, setReg]
  rw [hfinal]
  cases B pkt.length (wordToVec pkt) <;> rfl

private theorem sym_castBoolVec_eq {a b : Nat} (h : a = b) (w : List Bool) (hw : w.length = a)
    (f : Fin b → ZMod (algPrime b))
    (hpt : ∀ j : Fin b, f j = ((boolToNat (w[j.1]'(by omega)) : Nat) : ZMod (algPrime b))) :
    f = (hw.trans h) ▸ boolVec (algPrime w.length) (wordToVec w) := by
  subst h; subst hw
  funext j
  rw [hpt j]
  simp only [boolVec, wordToVec, boolToNat, boolToZMod]
  by_cases hb : w[j.1]'j.2 = true <;> simp [hb]

/-- Exact evaluation of `collapseDeciderCircuit` against `affineExt B` for any Boolean oracle `B`. -/
theorem collapseDeciderCircuit_for_oracle (e c_w k_w c_v k_v n : Nat) (B : BooleanOracle)
    (x : Fin n → Bool) :
    let W := c_w * (n + 2) ^ k_w
    let T := c_v * (n + 2) ^ k_v
    let pkt := encodeCollapsePacket e W T (vecToWord x)
    evalAlgCircuit (collapseDeciderCircuit e c_w k_w c_v k_v n) (affineExt B) x =
      B pkt.length (wordToVec pkt) := by
  intro W T pkt
  let pref := unary e ++ unary W ++ unary T
  let args := pref.map (fun b => if b then 1 else 0) ++ (List.range n).map (· + 2)
  have hprefix_vals : ∀ (k : Nat) (hk : k ≤ n) (acc : List Nat),
      evalAlgGates (affineExt B) x ((List.range k).map AlgGate.input) acc =
        acc ++ (List.range k).map fun i =>
          if h : i < n then boolToNat (x ⟨i, h⟩) else 0 := by
    intro k
    induction k with
    | zero => intro _ acc; simp [evalAlgGates]
    | succ k ih =>
        intro hk acc
        rw [List.range_succ, List.map_append, evalAlgGates_append, ih (by omega) acc]
        simp [evalAlgGates, evalAlgGate, boolToNat, List.append_assoc]
  unfold evalAlgCircuit collapseDeciderCircuit
  dsimp only
  rw [evalAlgGates_append, evalAlgGates_append]
  have h2 : evalAlgGates (affineExt B) x [.constBit false, .constBit true] [] = [0, 1] := by
    simp [evalAlgGates, evalAlgGate]
  rw [h2, hprefix_vals n (Nat.le_refl n) [0, 1]]
  let vals := [0, 1] ++ (List.range n).map fun i => if h : i < n then boolToNat (x ⟨i, h⟩) else 0
  have hvals_len : vals.length = 2 + n := by simp [vals]; omega
  have hvals_in : ∀ (i : Nat) (hi : i < n), vals.getD (i + 2) 0 = boolToNat (x ⟨i, hi⟩) := by
    intro i hi
    rw [List.getD_eq_getElem?_getD]
    dsimp only [vals]
    rw [List.getElem?_append_right (by simp)]
    simp [hi]
  simp only [evalAlgGates, evalAlgGate]
  have hout : (vals ++ [(affineExt B (pref.length + n)
      (fun j => ((vals.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime (pref.length + n))))).val]).getD
      (2 + n) 0 =
      (affineExt B (pref.length + n)
        (fun j => ((vals.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime (pref.length + n))))).val := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hvals_len, Nat.sub_self]
    simp
  change decide ((vals ++ [_]).getD (2 + n) 0 ≠ 0) = _
  rw [hout]
  have hpkt_eq : pkt = pref ++ vecToWord x := rfl
  have hpkt_len : pkt.length = pref.length + n := by
    rw [hpkt_eq, List.length_append, vecToWord_length]
  have hpt : (fun j : Fin (pref.length + n) =>
      ((vals.getD (args.getD j.1 0) 0 : Nat) : ZMod (algPrime (pref.length + n)))) =
      castPoint hpkt_len (boolVec (algPrime pkt.length) (wordToVec pkt)) := by
    refine sym_castBoolVec_eq hpkt_len pkt rfl _ fun j => ?_
    congr 1
    by_cases hj : j.1 < pref.length
    · have ha : args.getD j.1 0 = if pref[j.1]'hj then 1 else 0 := by
        rw [List.getD_eq_getElem?_getD]; dsimp only [args]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
          List.getElem?_eq_getElem hj]; simp
      have hp : pkt[j.1]'(by omega) = pref[j.1]'hj := by
        have hg : pkt[j.1]? = some (pref[j.1]'hj) := by
          rw [hpkt_eq, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
        rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hg; exact hg
      rw [ha, hp]; cases pref[j.1]'hj <;> rfl
    · have hjn : j.1 - pref.length < n := by omega
      have ha : args.getD j.1 0 = (j.1 - pref.length) + 2 := by
        rw [List.getD_eq_getElem?_getD]; dsimp only [args]
        rw [List.getElem?_append_right (by simp; omega)]; simp [hjn]
      have hp : pkt[j.1]'(by omega) = x ⟨j.1 - pref.length, hjn⟩ := by
        let wx := vecToWord x
        have hg : pkt[j.1]? = wx[j.1 - pref.length]? := by
          rw [hpkt_eq, List.getElem?_append_right (by omega)]
        rw [List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem (by rw [show wx.length = n from vecToWord_length x]; exact hjn),
          Option.some.injEq] at hg
        rw [hg]; exact vecToWord_getElem_eq x ⟨j.1 - pref.length, hjn⟩
      rw [ha, hp, hvals_in (j.1 - pref.length) hjn]
  rw [hpt, ← algOracle_castPoint (affineExt B) hpkt_len, affineExt_agrees_on_boolean_cube]
  cases B pkt.length (wordToVec pkt) with
  | false => simp [boolToZMod]
  | true =>
      simp only [boolToZMod, ↓reduceIte]
      have hne : (1 : ZMod (algPrime pkt.length)).val ≠ 0 := by
        rw [ZMod.val_one'' (by have := algPrime_two_le pkt.length; omega)]; omega
      simp [hne]

private theorem sym_collapse_poly_pows (n k_w k_v : Nat) :
    let K := max (max k_w k_v) 1
    1 ≤ (n + 2) ^ K ∧ n ≤ (n + 2) ^ K ∧
      (n + 2) ^ k_w ≤ (n + 2) ^ K ∧ (n + 2) ^ k_v ≤ (n + 2) ^ K := by
  intro K
  refine ⟨Nat.one_le_pow K _ (by omega), ?_,
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _)),
    Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))⟩
  calc
    n ≤ n + 2 := by omega
    _ = (n + 2) ^ 1 := (Nat.pow_one _).symm
    _ ≤ (n + 2) ^ K := Nat.pow_le_pow_right (by omega) (le_max_right _ _)

/-- **Theorem 2 — Symmetric Affine Collapse (`exists_affine_oracle_np_eq_p`):**
There exists an explicit affine oracle `A` (`IsAffineOracle A`, specifically `symCollapseOracle`)
collapsing **`NP^A = P^A`** and **`coNP^A = P^A`** symmetrically against the exact same oracle `A`
(and hence also placing `NP^A ⊆ P^A/poly`). -/
theorem exists_affine_oracle_np_eq_p :
    ∃ A : AlgOracle,
      IsAffineOracle A ∧
      (∀ L : List Bool → Bool, InSymNP A L ↔ InSymP A L) ∧
      (∀ L : List Bool → Bool, InSymCoNP A L ↔ InSymP A L) ∧
      (∀ L : List Bool → Bool, InSymNP A L → InSymPPoly A L) := by
  have hnp_to_p : ∀ L : List Bool → Bool,
      InSymNP symCollapseOracle L → InSymP symCollapseOracle L := by
    intro L ⟨V, c_w, k_w, c_v, k_v, hV⟩
    let e := encodeAlgMachine V; let K := max (max k_w k_v) 1
    let C := 4 * e + k_w + k_v + 18 + 5 + 4 * c_w + 4 * c_v
    refine ⟨collapseDeciderMachine e c_w k_w c_v k_v, C, K, fun x => ?_⟩
    let W := c_w * (x.length + 2) ^ k_w; let T := c_v * (x.length + 2) ^ k_v
    let pkt := encodeCollapsePacket e W T x
    let steps := 4 * e + k_w + k_v + 18 + 5 * x.length + 4 * W + 4 * T
    have hrun := collapseDeciderMachine_for_oracle e c_w k_w c_v k_v
      symCollapseBoolOracle symCollapseOracle
      (fun m b => affineExt_agrees_on_boolean_cube symCollapseBoolOracle m b) x
    obtain ⟨hpow1, hpowX, hpowW, hpowT⟩ := sym_collapse_poly_pows x.length k_w k_v
    change 1 ≤ (x.length + 2) ^ K at hpow1
    change x.length ≤ (x.length + 2) ^ K at hpowX
    change (x.length + 2) ^ k_w ≤ (x.length + 2) ^ K at hpowW
    change (x.length + 2) ^ k_v ≤ (x.length + 2) ^ K at hpowT
    have hle : steps ≤ C * (x.length + 2) ^ K := by
      dsimp only [steps, C, W, T]
      have hw : 4 * (c_w * (x.length + 2) ^ k_w) ≤ 4 * c_w * (x.length + 2) ^ K := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (4 * c_w) hpowW
      have ht : 4 * (c_v * (x.length + 2) ^ k_v) ≤ 4 * c_v * (x.length + 2) ^ K := by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (4 * c_v) hpowT
      have hc : (4 * e + k_w + k_v + 18) ≤ (4 * e + k_w + k_v + 18) * (x.length + 2) ^ K :=
        Nat.le_mul_of_pos_right _ hpow1
      have hsum : (4 * e + k_w + k_v + 18 + 5 + 4 * c_w + 4 * c_v) * (x.length + 2) ^ K =
          (4 * e + k_w + k_v + 18) * (x.length + 2) ^ K + 5 * (x.length + 2) ^ K +
          4 * c_w * (x.length + 2) ^ K + 4 * c_v * (x.length + 2) ^ K := by ring
      omega
    have hmono := runAlgMachine_mono (collapseDeciderMachine e c_w k_w c_v k_v) symCollapseOracle x hle hrun
    have hco_eq : symCollapseBoolOracle pkt.length (wordToVec pkt) = L x := by
      refine Bool.eq_iff_iff.mpr ?_
      rw [symCollapseOracle_packet e W T x, decode_encodeAlgMachine, hV x]
    rwa [hco_eq] at hmono
  have hnp_iff_p : ∀ L : List Bool → Bool,
      InSymNP symCollapseOracle L ↔ InSymP symCollapseOracle L :=
    fun L => ⟨hnp_to_p L, inSymP_subseteq_inSymNP⟩
  refine ⟨symCollapseOracle, symCollapseOracle_isAffine, hnp_iff_p, fun L => ?_, fun L hNP => ?_⟩
  · constructor
    · intro hCo
      have hP_comp := (hnp_iff_p (fun x => !L x)).mp hCo
      simpa using inSymP_compl hP_comp
    · intro hP
      exact (hnp_iff_p (fun x => !L x)).mpr (inSymP_compl hP)
  · rcases hNP with ⟨V, c_w, k_w, c_v, k_v, hV⟩
    let e := encodeAlgMachine V; let K := max (max k_w k_v) 1
    let C := 2 * e + 2 * c_w + 2 * c_v + 16
    refine ⟨C, K, fun n => ⟨collapseDeciderCircuit e c_w k_w c_v k_v n,
      collapseDeciderCircuit_wellFormed e c_w k_w c_v k_v n, ?_, fun x => ?_⟩⟩
    · let W := c_w * (n + 2) ^ k_w; let T := c_v * (n + 2) ^ k_v
      have hsz : (collapseDeciderCircuit e c_w k_w c_v k_v n).size = 2 * (e + W + T) + 3 * n + 9 := by
        unfold collapseDeciderCircuit AlgOracleCircuit.size
        simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, AlgGate.gateCost, List.map_map]
        have hconst : (List.range n).map (AlgGate.gateCost ∘ AlgGate.input) = List.replicate n 1 :=
          List.ext_getElem (by simp) fun i hi _ => by simp [AlgGate.gateCost]
        rw [hconst, List.sum_replicate, smul_eq_mul, mul_one]
        simp only [List.length_append, unary_length, List.length_map, List.length_range]; omega
      rw [hsz]
      obtain ⟨hpow1, hpowN, hpowW, hpowT⟩ := sym_collapse_poly_pows n k_w k_v
      change 1 ≤ (n + 2) ^ K at hpow1
      change n ≤ (n + 2) ^ K at hpowN
      change (n + 2) ^ k_w ≤ (n + 2) ^ K at hpowW
      change (n + 2) ^ k_v ≤ (n + 2) ^ K at hpowT
      have hsum : C * (n + 2) ^ K =
          2 * e * (n + 2) ^ K + 2 * c_w * (n + 2) ^ K + 2 * c_v * (n + 2) ^ K +
          16 * (n + 2) ^ K := by dsimp [C]; ring
      have hw : 2 * W ≤ 2 * c_w * (n + 2) ^ K := by
        dsimp only [W]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * c_w) hpowW
      have ht : 2 * T ≤ 2 * c_v * (n + 2) ^ K := by
        dsimp only [T]; rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * c_v) hpowT
      have he : 2 * e ≤ 2 * e * (n + 2) ^ K := Nat.le_mul_of_pos_right _ hpow1
      omega
    · rw [show symCollapseOracle = affineExt symCollapseBoolOracle from rfl,
        collapseDeciderCircuit_for_oracle e c_w k_w c_v k_v n symCollapseBoolOracle x]
      refine Bool.eq_iff_iff.mpr ?_
      rw [symCollapseOracle_packet e _ _ (vecToWord x), decode_encodeAlgMachine, hV (vecToWord x)]
      simp only [vecToWord_length]

/-! ## Section 3: Theorem 3 — Dual Symmetric Affine Separations Over ONE Affine Oracle -/

/-- Pairing encoding of clocked `(e, c_w, k_w, c_v, k_v)` tuples into `Nat`. -/
def quintIndex (e c_w k_w c_v k_v : Nat) : Nat :=
  Nat.pair e (Nat.pair (Nat.pair c_w k_w) (Nat.pair c_v k_v))

/-- Inverse decoding of `quintIndex`. -/
def quintEnum (s : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let p := s.unpair
  let q := p.2.unpair
  (p.1, q.1.unpair.1, q.1.unpair.2, q.2.unpair.1, q.2.unpair.2)

/-- Exact round-trip law `quintEnum (quintIndex e c_w k_w c_v k_v) = (e, c_w, k_w, c_v, k_v)`. -/
@[simp] theorem quintEnum_index (e c_w k_w c_v k_v : Nat) :
    quintEnum (quintIndex e c_w k_w c_v k_v) = (e, c_w, k_w, c_v, k_v) := by
  simp [quintEnum, quintIndex]

private theorem sym_lDisjLang_splice_embedKTable {n N : Nat} (hN : N = 2 ^ n)
    (base : BooleanOracle) (K : Nat) (hK : K ≤ 2 ^ n)
    (X Y : Fin K → Finset (Fin N)) (j : Fin K) :
    let xj := finToVec n ⟨j.1, lt_of_lt_of_le j.2 hK⟩
    lDisjLang (splicePairOracle base (n + n) (embedKTable hN K X) (embedKTable hN K Y))
      (vecToWord xj) = disjVec (X, Y) j := by
  intro xj
  have htable (T : Fin K → Finset (Fin N)) (w : Fin n → Bool) :
      embedKTable hN K T (appendVec xj w) = decide ((vecToFin w).cast hN.symm ∈ T j) := by
    unfold embedKTable
    have hfst : fstVec (n := n) (m := n) (appendVec xj w) = xj := by
      funext i; simp [fstVec, appendVec, i.2]
    have hsnd : sndVec (n := n) (m := n) (appendVec xj w) = w := by
      funext i; simp [sndVec, appendVec]
    rw [hfst, hsnd, vecToFin_finToVec]
    simp [j.2]
  have hcast_eq : ∀ {a c : Nat} (h : a = c) (O : BooleanOracle) (b : Bool) (u v : Fin a → Bool),
      O (a + a + 1) (consVec b (appendVec u v)) =
      O (c + c + 1) (consVec b (appendVec (h ▸ u) (h ▸ v))) := by
    intro a c h O b u v; cases h; rfl
  have hlen : (vecToWord xj).length = n := vecToWord_length xj
  have hux : hlen ▸ wordToVec (vecToWord xj) = xj := cast_wordToVec_vecToWord xj
  let O := splicePairOracle base (n + n) (embedKTable hN K X) (embedKTable hN K Y)
  change lDisjLang O (vecToWord xj) = disjVec (X, Y) j
  refine Bool.eq_iff_iff.mpr ?_
  simp only [lDisjLang, disjVec, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨w, _, h1, h2⟩
    rw [hcast_eq hlen O false _ w, hux] at h1
    rw [hcast_eq hlen O true _ w, hux] at h2
    simp only [O, splicePairOracle, spliceSlice_self, pairOracle, consVec_zero, tail_consVec,
      Bool.false_eq_true, ↓reduceIte, htable, decide_eq_true_eq] at h1 h2
    intro hdisj
    exact Finset.disjoint_left.mp hdisj h1 h2
  · intro hnotdisj
    rw [Finset.not_disjoint_iff] at hnotdisj
    obtain ⟨a, haX, haY⟩ := hnotdisj
    let w : Fin n → Bool := finToVec n (a.cast hN)
    have hww : hlen ▸ (hlen.symm ▸ w) = w := by
      have hgen : ∀ (m₁ m₂ : Nat) (h : m₁ = m₂) (f : Fin m₂ → Bool), h ▸ (h.symm ▸ f) = f := by
        intro m₁ m₂ h f; cases h; rfl
      exact hgen _ _ hlen w
    have hca : (vecToFin w).cast hN.symm = a := by
      apply Fin.ext; simp [w, vecToFin_finToVec]
    refine ⟨hlen.symm ▸ w, mem_allBoolVecs _, ?_, ?_⟩
    · rw [hcast_eq hlen O false _ (hlen.symm ▸ w), hux, hww]
      simp only [O, splicePairOracle, spliceSlice_self, pairOracle, consVec_zero, tail_consVec,
        Bool.false_eq_true, ↓reduceIte, htable, hca, decide_eq_true_eq]
      exact haX
    · rw [hcast_eq hlen O true _ (hlen.symm ▸ w), hux, hww]
      simp only [O, splicePairOracle, spliceSlice_self, pairOracle, consVec_zero, tail_consVec,
        ↓reduceIte, htable, hca, decide_eq_true_eq]
      exact haY

private theorem sym_predictor_covered_bound {m K Tcnt Z : Nat} (hm : 4 ≤ m)
    (hZ : Z ≤ K / 4) {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : Fintype.card α ≤ Tcnt)
    (trace : (Fin K → Finset (Fin (4 * (4 * m) ^ 2))) →
      (Fin K → Finset (Fin (4 * (4 * m) ^ 2))) → α)
    (pred : (Fin K → Finset (Fin (4 * (4 * m) ^ 2))) →
      (Fin K → Finset (Fin (4 * (4 * m) ^ 2))) → Fin K → Bool)
    (hcut : ∀ X₁ Y₁ X₂ Y₂, trace X₁ Y₁ = trace X₂ Y₂ →
      trace X₁ Y₂ = trace X₁ Y₁ ∧ pred X₂ Y₂ = pred X₁ Y₁) :
    let k := 4 * m
    let N := 4 * k ^ 2
    let M := N.choose k
    let P := kSubsetsK N k K ×ˢ kSubsetsK N k K
    let Good := P.filter fun p => K / 4 ≤ countFalse (disjVec p)
    1000 ^ Z * 16 ^ k * (Good.filter fun p => pred p.1 p.2 = disjVec p).card ≤
      (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M ^ (2 * K) := by
  intro k N M P Good
  let F (τ : α) := P.filter fun p => trace p.1 p.2 = τ
  have hP_sum : ∑ τ : α, (F τ).card = M ^ (2 * K) := by
    have hpart : ∑ τ : α, (F τ).card = P.card := by
      simp_rw [F, Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => by simp
    rw [hpart]
    dsimp only [P, M]
    rw [Finset.card_product, card_kSubsetsK, ← Nat.pow_add, show K + K = 2 * K by omega]
  have hcov_sum : (Good.filter fun p => pred p.1 p.2 = disjVec p).card =
      ∑ τ : α, (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : pred p.1 p.2 = disjVec p <;> simp [hp]
  have hfiber (τ : α) :
      1000 ^ Z * 16 ^ k *
        (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p).card ≤
      999 ^ Z * 16 ^ k * (F τ).card + 4 * K * 1000 ^ Z * 15 ^ k * M ^ (2 * K) := by
    by_cases hne : (F τ).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀_tr : trace p₀.1 p₀.2 = τ := (Finset.mem_filter.mp hp₀).2
      let σ := pred p₀.1 p₀.2; let z := countFalse σ
      let U := (F τ).image Prod.fst; let V := (F τ).image Prod.snd
      have hUsub : U ⊆ kSubsetsK N k K := fun _ hX => by
        obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp hX
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have hVsub : V ⊆ kSubsetsK N k K := fun _ hY => by
        obtain ⟨_, hp, rfl⟩ := Finset.mem_image.mp hY
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      have hrect : F τ = U ×ˢ V := by
        ext p; simp only [Finset.mem_product, U, V, Finset.mem_image]
        refine ⟨fun hp => ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩, fun ⟨⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩⟩ => ?_⟩
        have hp1P := Finset.mem_filter.mp hp₁; have hp2P := Finset.mem_filter.mp hp₂
        have htr12 := (hcut p₁.1 p₁.2 p₂.1 p₂.2 (hp1P.2.trans hp2P.2.symm)).1
        rw [show p = (p₁.1, p₂.2) from Prod.ext h1.symm h2.symm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(Finset.mem_product.mp hp1P.1).1, (Finset.mem_product.mp hp2P.1).2⟩, htr12.trans hp1P.2⟩
      have hFcard : U.card * V.card = (F τ).card := by rw [hrect, Finset.card_product]
      by_cases hZz : Z ≤ z
      · have hsub : (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p) ⊆
            (U ×ˢ V).filter fun p => disjVec p = σ := fun p hp => by
          simp only [Finset.mem_filter, Good] at hp ⊢
          have hpF : p ∈ F τ := Finset.mem_filter.mpr ⟨hp.1.1, hp.2.1⟩
          exact ⟨hrect ▸ hpF, hp.2.2.symm.trans (hcut p₀.1 p₀.2 p.1 p.2 (hp₀_tr.trans hp.2.1.symm)).2⟩
        have hrb := disj_k_copy_rectangle_bound hm K U V hUsub hVsub σ
        have hratio : 1000 ^ Z * 999 ^ z ≤ 999 ^ Z * 1000 ^ z := by
          have hsub_z : z = Z + (z - Z) := by omega
          have hpow_le : 999 ^ (z - Z) ≤ 1000 ^ (z - Z) := Nat.pow_le_pow_left (by decide) _
          calc
            1000 ^ Z * 999 ^ z = (1000 ^ Z * 999 ^ Z) * 999 ^ (z - Z) := by
                  conv_lhs => rw [hsub_z, Nat.pow_add]
                  ring
            _ ≤ (1000 ^ Z * 999 ^ Z) * 1000 ^ (z - Z) := Nat.mul_le_mul_left _ hpow_le
            _ = 999 ^ Z * 1000 ^ z := by
                  conv_rhs => rw [hsub_z, Nat.pow_add]
                  ring
        have hzK : z ≤ K := by
          dsimp only [z, countFalse]
          simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin K)) _
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos (by decide : 0 < 1000) : 0 < 1000 ^ z)
        calc
          1000 ^ z * (1000 ^ Z * 16 ^ k *
              (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p).card)
              = 1000 ^ Z * (1000 ^ z * 16 ^ k *
                  (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p).card) := by ring
          _ ≤ 1000 ^ Z * (1000 ^ z * 16 ^ k * ((U ×ˢ V).filter fun p => disjVec p = σ).card) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))
          _ ≤ 1000 ^ Z * (999 ^ z * 16 ^ k * U.card * V.card +
                z * 4 * 1000 ^ z * 15 ^ k * M ^ (2 * K)) := Nat.mul_le_mul_left _ hrb
          _ = (1000 ^ Z * 999 ^ z) * 16 ^ k * (U.card * V.card) +
                z * (4 * 1000 ^ z * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := by ring
          _ ≤ (999 ^ Z * 1000 ^ z) * 16 ^ k * (F τ).card +
                K * (4 * 1000 ^ z * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := by
                rw [hFcard]
                exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hratio))
                  (Nat.mul_le_mul_right _ hzK)
          _ = 1000 ^ z * (999 ^ Z * 16 ^ k * (F τ).card +
                4 * K * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := by ring
      · have hemp : (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro p hp ⟨htr, hpr⟩
          have hge : K / 4 ≤ countFalse (disjVec p) := (Finset.mem_filter.mp hp).2
          rw [← hpr, (hcut p₀.1 p₀.2 p.1 p.2 (hp₀_tr.trans htr.symm)).2] at hge
          change K / 4 ≤ z at hge; omega
        simp [hemp]
    · have hemp : (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p hp ⟨htr, _⟩
        exact hne ⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, htr⟩⟩
      simp [hemp]
  rw [hcov_sum, Finset.mul_sum]
  calc
    ∑ τ : α, 1000 ^ Z * 16 ^ k *
        (Good.filter fun p => trace p.1 p.2 = τ ∧ pred p.1 p.2 = disjVec p).card
        ≤ ∑ τ : α, (999 ^ Z * 16 ^ k * (F τ).card +
            4 * K * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := Finset.sum_le_sum fun τ _ => hfiber τ
    _ = 999 ^ Z * 16 ^ k * (∑ τ : α, (F τ).card) +
          Fintype.card α * (4 * K * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            smul_eq_mul]
    _ ≤ 999 ^ Z * 16 ^ k * M ^ (2 * K) +
          Tcnt * (4 * K * 1000 ^ Z * 15 ^ k * M ^ (2 * K)) := by
          rw [hP_sum]
          exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hcard) _
    _ = (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M ^ (2 * K) := by ring

private theorem sym_pow_bern_step {a : Nat} (ha : 1 ≤ a) :
    ∀ B : Nat, 2 ^ B * a ^ ((a + 1) * B) ≤ (a + 1) ^ ((a + 1) * B) := by
  have hbase : 2 * a ^ (a + 1) ≤ (a + 1) ^ (a + 1) := by
    have hb := bernoulli_add_nat a (a + 1) (by omega)
    have h2 : 2 * a ^ (a + 1) ≤ a ^ (a + 1) + (a + 1) * a ^ a := by
      have : a ^ (a + 1) = a * a ^ a := by ring
      have : a * a ^ a ≤ (a + 1) * a ^ a := Nat.mul_le_mul_right _ (by omega)
      omega
    exact le_trans h2 hb
  intro B
  have hpow := Nat.pow_le_pow_left hbase B
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  exact hpow

private theorem sym_even_params_exists (prevBound c d : Nat) :
    ∃ r : Nat,
      let n := 2 * r + 2
      let S := c * (n + 2) ^ d
      let P₁ := (n + S + 17) * (4 * S + 1) + 1
      let Z := 1000 * (P₁ + 3)
      let K := 4 * Z + 8
      let E := P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K
      4 ≤ r ∧ prevBound < n + n + 1 ∧ 16 * E ≤ 2 ^ r := by
  let C_S := c * 2 ^ d + 1
  let C_P := (C_S + 19) * (4 * C_S + 1) + 1
  let C_K := 4000 * (C_P + 3) + 8
  let B_tot := 16 * (C_P + 2 + 4 * C_K + 26 * C_K * C_S)
  let B := max (prevBound + 4) B_tot
  let D := 4 * (d + 1)
  let M := max 4 (max B (2 * D + 4))
  refine ⟨2 ^ M, ?_⟩
  intro n S P₁ Z K E
  let r := 2 ^ M
  have hr_eq : r = 2 ^ M := rfl
  have hM4 : 4 ≤ M := le_max_left _ _
  have hMB : B ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr4 : 4 ≤ r := by
    rw [hr_eq]
    exact le_trans (by decide : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hM4)
  have hprev : prevBound < n + n + 1 := by
    have h1 : prevBound + 4 ≤ M := le_trans (le_max_left _ _) hMB
    have h2 := nat_lt_two_pow M
    omega
  let Q := (r + 2) ^ (d + 1)
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hrQ : r + 2 ≤ Q :=
    le_trans (le_of_eq (Nat.pow_one _).symm) (Nat.pow_le_pow_right (by omega) (by omega))
  have hrdQ : (r + 2) ^ d ≤ Q := Nat.pow_le_pow_right (by omega) (by omega)
  have hQ24 : Q ^ 2 ≤ Q ^ 4 := Nat.pow_le_pow_right hQ1 (by decide)
  have hQ14 : 1 ≤ Q ^ 4 := Nat.one_le_pow 4 Q hQ1
  have hnQ : n ≤ 2 * Q := by dsimp [n]; omega
  have hSQ : S ≤ C_S * Q := by
    have hn2 : n + 2 = 2 * (r + 2) := by dsimp [n]; omega
    calc
      S = c * (2 * (r + 2)) ^ d := by dsimp only [S]; rw [hn2]
      _ = (c * 2 ^ d) * (r + 2) ^ d := by rw [Nat.mul_pow]; ring
      _ ≤ C_S * Q := Nat.mul_le_mul (by dsimp [C_S]; omega) hrdQ
  have hP1Q : P₁ ≤ C_P * Q ^ 2 := by
    have ha : n + S + 17 ≤ (C_S + 19) * Q := by
      have : (C_S + 19) * Q = C_S * Q + 2 * Q + 17 * Q := by ring
      linarith
    have hb : 4 * S + 1 ≤ (4 * C_S + 1) * Q := by
      have : (4 * C_S + 1) * Q = 4 * (C_S * Q) + Q := by ring
      linarith
    calc
      P₁ = (n + S + 17) * (4 * S + 1) + 1 := rfl
      _ ≤ ((C_S + 19) * Q) * ((4 * C_S + 1) * Q) + Q ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul ha hb) (Nat.one_le_pow 2 Q hQ1)
      _ = C_P * Q ^ 2 := by dsimp [C_P]; ring
  have hKQ : K ≤ C_K * Q ^ 2 := by
    have h1Q2 : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q hQ1
    calc
      K = 4000 * P₁ + 12008 := by dsimp [K, Z]; omega
      _ ≤ 4000 * (C_P * Q ^ 2) + 12008 * Q ^ 2 :=
            Nat.add_le_add (Nat.mul_le_mul_left 4000 hP1Q) (Nat.le_mul_of_pos_right _ h1Q2)
      _ = C_K * Q ^ 2 := by dsimp [C_K]; ring
  have h4n5 : 4 * n + 5 ≤ 13 * Q := by linarith
  have hprod : (4 * n + 5) * (2 * K * S) ≤ 26 * C_K * C_S * Q ^ 4 :=
    le_trans (Nat.mul_le_mul h4n5 (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hKQ) hSQ))
      (le_of_eq (by ring))
  have hE_le : 16 * E ≤ B_tot * (r + 2) ^ D := by
    have hQ4_eq : Q ^ 4 = (r + 2) ^ D := by
      dsimp only [Q, D]; rw [← Nat.pow_mul, Nat.mul_comm]
    rw [← hQ4_eq]
    have hP14 : P₁ ≤ C_P * Q ^ 4 := le_trans hP1Q (Nat.mul_le_mul_left C_P hQ24)
    have hK4 : K ≤ C_K * Q ^ 4 := le_trans hKQ (Nat.mul_le_mul_left C_K hQ24)
    have hsum : E ≤ (C_P + 2 + 4 * C_K + 26 * C_K * C_S) * Q ^ 4 := by
      have hrhs : (C_P + 2 + 4 * C_K + 26 * C_K * C_S) * Q ^ 4 =
          C_P * Q ^ 4 + 2 * Q ^ 4 + 4 * (C_K * Q ^ 4) + 26 * C_K * C_S * Q ^ 4 := by ring
      have hEdef : E = P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K := rfl
      linarith
    calc
      16 * E ≤ 16 * ((C_P + 2 + 4 * C_K + 26 * C_K * C_S) * Q ^ 4) := Nat.mul_le_mul_left 16 hsum
      _ = B_tot * Q ^ 4 := by dsimp [B_tot]; ring
  have h16E : 16 * E ≤ 2 ^ r := by
    have hB_le : B_tot ≤ B := le_max_right _ _
    have hlt := poly_lt_pow_two_pow_two B D
    have hle1 : 16 * E ≤ B * (2 ^ M + 2) ^ D :=
      le_trans hE_le (Nat.mul_le_mul_right _ hB_le)
    exact le_of_lt (lt_of_le_of_lt hle1 hlt)
  exact ⟨hr4, hprev, h16E⟩

private noncomputable def symEvenParams (prevBound c d : Nat) : Nat :=
  Classical.choose (sym_even_params_exists prevBound c d)

private theorem symEvenParams_spec (prevBound c d : Nat) :
    let r := symEvenParams prevBound c d
    let n := 2 * r + 2
    let S := c * (n + 2) ^ d
    let P₁ := (n + S + 17) * (4 * S + 1) + 1
    let Z := 1000 * (P₁ + 3)
    let K := 4 * Z + 8
    let E := P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K
    4 ≤ r ∧ prevBound < n + n + 1 ∧ 16 * E ≤ 2 ^ r :=
  Classical.choose_spec (sym_even_params_exists prevBound c d)

private theorem sym_stage_covered_lt_good
    {N_tot Z k K Tcnt P₁ E n S M_card covCard goodCard : Nat}
    (hZ : Z = 1000 * (P₁ + 3))
    (hE : E = P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K)
    (h16E : 16 * E ≤ k)
    (hNtot_pos : 0 < N_tot) (hTcnt_pos : 0 < Tcnt) (hMpos : 0 < M_card ^ (2 * K))
    (hNtot_le : 4 * N_tot ≤ 2 ^ (P₁ + 2))
    (hTcnt_le : Tcnt ≤ 2 ^ ((4 * n + 5) * (2 * K * S)))
    (hGood_half : M_card ^ (2 * K) ≤ 2 * goodCard)
    (hcov_total : 1000 ^ Z * 16 ^ k * covCard ≤
      N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K)) :
    covCard < goodCard := by
  have hterm1 : 4 * N_tot * 999 ^ Z < 1000 ^ Z := by
    have hb := sym_pow_bern_step (a := 999) (by decide) (P₁ + 3)
    rw [← hZ] at hb
    have hstrict : 4 * N_tot < 2 ^ (P₁ + 3) := by
      have hpos : 0 < 2 ^ (P₁ + 2) := Nat.pow_pos (by decide)
      rw [show P₁ + 3 = (P₁ + 2) + 1 by omega, Nat.pow_succ, Nat.mul_two]; omega
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos (by decide))) hb
  have hterm2 : 4 * N_tot * Tcnt * 4 * K * 15 ^ k < 16 ^ k := by
    have h4K_lt : 4 * K < 2 ^ (4 * K) := nat_lt_two_pow (4 * K)
    have hcoeff_lt : 4 * N_tot * Tcnt * (4 * K) < 2 ^ E := by
      have h1 : 4 * N_tot * Tcnt ≤ 2 ^ (P₁ + 2) * 2 ^ ((4 * n + 5) * (2 * K * S)) :=
        Nat.mul_le_mul hNtot_le hTcnt_le
      have hpos : 0 < 4 * N_tot * Tcnt := Nat.mul_pos (by omega) hTcnt_pos
      calc
        4 * N_tot * Tcnt * (4 * K) < 4 * N_tot * Tcnt * 2 ^ (4 * K) :=
              Nat.mul_lt_mul_of_pos_left h4K_lt hpos
        _ ≤ (2 ^ (P₁ + 2) * 2 ^ ((4 * n + 5) * (2 * K * S))) * 2 ^ (4 * K) :=
              Nat.mul_le_mul_right _ h1
        _ = 2 ^ E := by rw [← Nat.pow_add, ← Nat.pow_add, ← hE]
    have hb := sym_pow_bern_step (a := 15) (by decide) E
    have hrem : k = 16 * E + (k - 16 * E) := by omega
    have hsplit : 2 ^ E * 15 ^ k = (2 ^ E * 15 ^ (16 * E)) * 15 ^ (k - 16 * E) := by
      conv_lhs => rw [hrem, Nat.pow_add]
      rw [Nat.mul_assoc]
    calc
      4 * N_tot * Tcnt * 4 * K * 15 ^ k
          = (4 * N_tot * Tcnt * (4 * K)) * 15 ^ k := by ring
      _ < 2 ^ E * 15 ^ k := Nat.mul_lt_mul_of_pos_right hcoeff_lt (Nat.pow_pos (by decide))
      _ = (2 ^ E * 15 ^ (16 * E)) * 15 ^ (k - 16 * E) := hsplit
      _ ≤ 16 ^ (16 * E) * 16 ^ (k - 16 * E) :=
            Nat.mul_le_mul hb (Nat.pow_le_pow_left (by decide) _)
      _ = 16 ^ k := by rw [← Nat.pow_add, ← hrem]
  have hcombined : 2 * N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) <
      1000 ^ Z * 16 ^ k := by
    have h1 := Nat.mul_lt_mul_of_pos_right hterm1 (Nat.pow_pos (by decide : 0 < 16) : 0 < 16 ^ k)
    have h2 := Nat.mul_lt_mul_of_pos_right hterm2 (Nat.pow_pos (by decide : 0 < 1000) : 0 < 1000 ^ Z)
    have hsum : 4 * N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) <
        2 * (1000 ^ Z * 16 ^ k) := by linarith
    exact Nat.lt_of_mul_lt_mul_left (a := 2) (by linarith)
  refine Nat.lt_of_mul_lt_mul_left (a := 2 * (1000 ^ Z * 16 ^ k)) ?_
  calc
    2 * (1000 ^ Z * 16 ^ k) * covCard
        = 2 * (1000 ^ Z * 16 ^ k * covCard) := by ring
    _ ≤ 2 * (N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K)) :=
          Nat.mul_le_mul_left 2 hcov_total
    _ = (2 * N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k)) * M_card ^ (2 * K) := by
          ring
    _ < (1000 ^ Z * 16 ^ k) * M_card ^ (2 * K) := Nat.mul_lt_mul_of_pos_right hcombined hMpos
    _ ≤ (1000 ^ Z * 16 ^ k) * (2 * goodCard) := Nat.mul_le_mul_left _ hGood_half
    _ = 2 * (1000 ^ Z * 16 ^ k) * goodCard := by ring

private theorem sym_even_defeating_stage (base : BooleanOracle) (e c d r : Nat)
    (hr : 4 ≤ r)
    (h16E :
      let n := 2 * r + 2
      let S := c * (n + 2) ^ d
      let P₁ := (n + S + 17) * (4 * S + 1) + 1
      let Z := 1000 * (P₁ + 3)
      let K := 4 * Z + 8
      let E := P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K
      16 * E ≤ 2 ^ r) :
    let n := 2 * r + 2
    let S := c * (n + 2) ^ d
    ∃ A B : (Fin (n + n) → Bool) → Bool,
      let Õ := affineExt (splicePairOracle base (n + n) A B)
      (∀ C : AlgOracleCircuit, C.WellFormed n → C.size ≤ S →
        ∃ x : Fin n → Bool,
          evalAlgCircuit C Õ x ≠ lDisjLang (splicePairOracle base (n + n) A B) (vecToWord x)) ∧
      (∃ x : List Bool, x.length = n ∧
        runAlgMachine (decodeAlgMachine e) Õ x S ≠
          some (lDisjLang (splicePairOracle base (n + n) A B) x)) := by
  intro n S
  obtain ⟨m, hm_eq⟩ : ∃ m : Nat, m = 2 ^ (r - 2) := ⟨_, rfl⟩
  have hm4 : 4 ≤ m := by
    rw [hm_eq]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hk_eq : 4 * m = 2 ^ r := by
    rw [hm_eq, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add, show 2 + (r - 2) = r by omega]
  have hN_eq : 4 * (4 * m) ^ 2 = 2 ^ n := by
    rw [hk_eq, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_add]
    dsimp only [n]; congr 1; omega
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : Nat, P₁ = (n + S + 17) * (4 * S + 1) + 1 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Nat, Z = 1000 * (P₁ + 3) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Nat, K = 4 * Z + 8 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Nat, E = P₁ + 2 + (4 * n + 5) * (2 * K * S) + 4 * K := ⟨_, rfl⟩
  have h16E' : 16 * E ≤ 4 * m := by rw [hk_eq, hE, hK, hZ, hP₁]; exact h16E
  have hK8 : 8 ≤ K := by omega
  have hZK : Z ≤ K / 4 := by omega
  have hK_le : K ≤ 2 ^ n := by
    have h1 : K ≤ 16 * E := by omega
    have h2 : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)
    exact le_trans h1 (le_trans (by rw [← hk_eq]; exact h16E') h2)
  let N := 4 * (4 * m) ^ 2
  let k := 4 * m
  let M_card := N.choose k
  let P := kSubsetsK N k K ×ˢ kSubsetsK N k K
  let Good := P.filter fun p => K / 4 ≤ countFalse (disjVec p)
  have hGood_half : M_card ^ (2 * K) ≤ 2 * Good.card := goodZeros_card_ge_half (by omega) hK8
  let xj (j : Fin K) : Fin n → Bool := finToVec n ⟨j.1, lt_of_lt_of_le j.2 hK_le⟩
  let _ : NeZero (algPrime (n + n + 1)) := ⟨Nat.ne_of_gt (algPrime_pos (n + n + 1))⟩
  let Tcnt := (algPrime (n + n + 1)) ^ (2 * K * S)
  have hTraceCard :
      Fintype.card (Fin K → Fin S → ZMod (algPrime (n + n + 1)) × ZMod (algPrime (n + n + 1))) ≤
        Tcnt := le_of_eq (multiPairTrace_card (n + n + 1) K S)
  let circPred (C : AlgOracleCircuit) (X Y : Fin K → Finset (Fin N)) : Fin K → Bool :=
    fun j => evalAlgCircuit C
      (affineExt (splicePairOracle base (n + n) (embedKTable hN_eq K X) (embedKTable hN_eq K Y)))
      (xj j)
  let machPred (X Y : Fin K → Finset (Fin N)) : Fin K → Bool :=
    fun j => match runAlgMachine (decodeAlgMachine e)
      (affineExt (splicePairOracle base (n + n) (embedKTable hN_eq K X) (embedKTable hN_eq K Y)))
      (vecToWord (xj j)) S with
      | some b => b
      | none => !disjVec (X, Y) j
  let circs := (allCircuitsOfSize n S).filter fun C => decide (C.size ≤ S)
  let covCirc (C : AlgOracleCircuit) := Good.filter fun p => circPred C p.1 p.2 = disjVec p
  let covMach := Good.filter fun p => machPred p.1 p.2 = disjVec p
  let Covered := covMach ∪ (circs.toFinset.biUnion covCirc)
  have hcirc_bound : ∀ C ∈ circs.toFinset,
      1000 ^ Z * 16 ^ k * (covCirc C).card ≤
        (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K) := by
    intro C hC
    have hCsz : C.size ≤ S := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hC)).2
    refine sym_predictor_covered_bound hm4 hZK hTraceCard
      (fun X Y j => algCircuitPairTrace C base (n + n) (xj j) S
        (embedKTable hN_eq K X) (embedKTable hN_eq K Y))
      (circPred C) (fun X₁ Y₁ X₂ Y₂ htr => ⟨funext fun j => ?_, funext fun j => ?_⟩)
    · exact (algOracleCircuit_pairTrace_cut_paste C base (n + n) (xj j) S hCsz
        (embedKTable hN_eq K X₁) (embedKTable hN_eq K Y₁)
        (embedKTable hN_eq K X₂) (embedKTable hN_eq K Y₂) (congrFun htr j)).1
    · exact (algOracleCircuit_pairTrace_cut_paste C base (n + n) (xj j) S hCsz
        (embedKTable hN_eq K X₁) (embedKTable hN_eq K Y₁)
        (embedKTable hN_eq K X₂) (embedKTable hN_eq K Y₂) (congrFun htr j)).2.2
  let machOptPred (X Y : Fin K → Finset (Fin N)) : Fin K → Bool :=
    fun j => (runAlgMachine (decodeAlgMachine e)
      (affineExt (splicePairOracle base (n + n) (embedKTable hN_eq K X) (embedKTable hN_eq K Y)))
      (vecToWord (xj j)) S).getD false
  have hmach_sub : covMach ⊆ Good.filter fun p => machOptPred p.1 p.2 = disjVec p := by
    intro p hp
    simp only [covMach, Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, funext fun j => ?_⟩
    have hj := congrFun hp.2 j
    dsimp only [machPred, machOptPred] at hj ⊢
    cases hrun : runAlgMachine (decodeAlgMachine e)
        (affineExt (splicePairOracle base (n + n) (embedKTable hN_eq K p.1)
          (embedKTable hN_eq K p.2))) (vecToWord (xj j)) S with
    | none => rw [hrun] at hj; cases hd : disjVec p j <;> simp [hd] at hj
    | some b => rw [hrun] at hj; simpa using hj
  have hmach_bound : 1000 ^ Z * 16 ^ k * covMach.card ≤
      (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K) := by
    refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card hmach_sub)) ?_
    refine sym_predictor_covered_bound hm4 hZK hTraceCard
      (fun X Y j => algMachinePairTrace (decodeAlgMachine e) base (n + n) S
        (initAlgState (vecToWord (xj j))) (embedKTable hN_eq K X) (embedKTable hN_eq K Y))
      machOptPred (fun X₁ Y₁ X₂ Y₂ htr => ⟨funext fun j => ?_, funext fun j => ?_⟩)
    · exact (algOracleMachine_pairTrace_cut_paste (decodeAlgMachine e) base (n + n)
        (embedKTable hN_eq K X₁) (embedKTable hN_eq K Y₁)
        (embedKTable hN_eq K X₂) (embedKTable hN_eq K Y₂) S
        (initAlgState (vecToWord (xj j))) (congrFun htr j)).1
    · have hrun := (algOracleMachine_pairTrace_cut_paste (decodeAlgMachine e) base (n + n)
        (embedKTable hN_eq K X₁) (embedKTable hN_eq K Y₁)
        (embedKTable hN_eq K X₂) (embedKTable hN_eq K Y₂) S
        (initAlgState (vecToWord (xj j))) (congrFun htr j)).2.2
      dsimp only [machOptPred, runAlgMachine]
      unfold affineExt
      rw [hrun]
  let N_tot := circs.toFinset.card + 1
  have hcov_card : Covered.card ≤ covMach.card + ∑ C ∈ circs.toFinset, (covCirc C).card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hcov_total : 1000 ^ Z * 16 ^ k * Covered.card ≤
      N_tot * (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K) := by
    have h1 : 1000 ^ Z * 16 ^ k * Covered.card ≤
        1000 ^ Z * 16 ^ k * covMach.card + ∑ C ∈ circs.toFinset, 1000 ^ Z * 16 ^ k * (covCirc C).card := by
      rw [← Finset.mul_sum, ← Nat.mul_add]; exact Nat.mul_le_mul_left _ hcov_card
    have h2 : 1000 ^ Z * 16 ^ k * covMach.card +
        ∑ C ∈ circs.toFinset, 1000 ^ Z * 16 ^ k * (covCirc C).card ≤
        (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K) +
        ∑ _C ∈ circs.toFinset,
          (999 ^ Z * 16 ^ k + Tcnt * 4 * K * 1000 ^ Z * 15 ^ k) * M_card ^ (2 * K) :=
      Nat.add_le_add hmach_bound (Finset.sum_le_sum hcirc_bound)
    refine le_trans (le_trans h1 h2) (le_of_eq ?_)
    rw [Finset.sum_const, smul_eq_mul]
    have hstep : ∀ (a b : Nat), b + a * b = (a + 1) * b := fun a b => by ring
    dsimp only [N_tot]
    rw [hstep, ← Nat.mul_assoc]
  have hNtot_le : 4 * N_tot ≤ 2 ^ (P₁ + 2) := by
    have hc1 : circs.toFinset.card ≤ (allCircuitsOfSize n S).length :=
      le_trans (List.toFinset_card_le circs) (List.length_filter_le _ _)
    have hc2 := allCircuitsOfSize_length_le n S
    have hbase : n + S + 17 ≤ 2 ^ (n + S + 17) := le_of_lt (nat_lt_two_pow _)
    have hpow : (n + S + 17) ^ (4 * S + 1) ≤ 2 ^ ((n + S + 17) * (4 * S + 1)) :=
      le_trans (Nat.pow_le_pow_left hbase _) (le_of_eq (Nat.pow_mul 2 _ _).symm)
    have hN1 : N_tot ≤ 2 ^ P₁ := by
      have h1 : 1 ≤ 2 ^ ((n + S + 17) * (4 * S + 1)) := Nat.one_le_pow _ 2 (by decide)
      dsimp only [N_tot]
      rw [hP₁, Nat.pow_succ, Nat.mul_two]; omega
    calc
      4 * N_tot ≤ 4 * 2 ^ P₁ := Nat.mul_le_mul_left 4 hN1
      _ = 2 ^ (P₁ + 2) := by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add, Nat.add_comm]
  have hTcnt_le : Tcnt ≤ 2 ^ ((4 * n + 5) * (2 * K * S)) := by
    have hp_le : algPrime (n + n + 1) ≤ 2 ^ (4 * n + 5) := by
      simpa only [show 2 * (n + n + 1) + 3 = 4 * n + 5 by omega] using algPrime_le (n + n + 1)
    exact le_trans (Nat.pow_le_pow_left hp_le _) (le_of_eq (Nat.pow_mul 2 _ _).symm)
  have hMpos : 0 < M_card ^ (2 * K) := Nat.pow_pos (Nat.choose_pos (by dsimp [N, k]; nlinarith))
  have hlt_good : Covered.card < Good.card :=
    sym_stage_covered_lt_good hZ hE h16E' (by dsimp [N_tot]; omega)
      (Nat.pow_pos (algPrime_pos (n + n + 1))) hMpos hNtot_le hTcnt_le hGood_half hcov_total
  have hdiff_ne : (Good \ Covered).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  obtain ⟨⟨X, Y⟩, hXY⟩ := hdiff_ne
  obtain ⟨hXY_good, hXY_not⟩ := Finset.mem_sdiff.mp hXY
  refine ⟨embedKTable hN_eq K X, embedKTable hN_eq K Y, ?_, ?_⟩
  · intro C hCwf hCsz
    have hCmem : C ∈ circs.toFinset :=
      List.mem_toFinset.mpr (List.mem_filter.mpr ⟨mem_allCircuitsOfSize hCwf hCsz, decide_eq_true hCsz⟩)
    have hnotC : (X, Y) ∉ covCirc C := fun hmem =>
      hXY_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨C, hCmem, hmem⟩))
    have hne_vec : circPred C X Y ≠ disjVec (X, Y) := fun heq =>
      hnotC (Finset.mem_filter.mpr ⟨hXY_good, heq⟩)
    have hne_j : ∃ j : Fin K, circPred C X Y j ≠ disjVec (X, Y) j := by
      by_contra hall; push Not at hall; exact hne_vec (funext hall)
    obtain ⟨j, hj⟩ := hne_j
    refine ⟨xj j, ?_⟩
    rw [sym_lDisjLang_splice_embedKTable hN_eq base K hK_le X Y j]
    exact hj
  · have hnotM : (X, Y) ∉ covMach := fun hmem => hXY_not (Finset.mem_union_left _ hmem)
    have hne_vec : machPred X Y ≠ disjVec (X, Y) := fun heq =>
      hnotM (Finset.mem_filter.mpr ⟨hXY_good, heq⟩)
    have hne_j : ∃ j : Fin K, machPred X Y j ≠ disjVec (X, Y) j := by
      by_contra hall; push Not at hall; exact hne_vec (funext hall)
    obtain ⟨j, hj⟩ := hne_j
    refine ⟨vecToWord (xj j), vecToWord_length (xj j), ?_⟩
    rw [sym_lDisjLang_splice_embedKTable hN_eq base K hK_le X Y j]
    intro hEq
    dsimp only [machPred] at hj
    rw [hEq] at hj
    exact hj rfl

/-! ### Nondeterministic `NP^{A}` Trace Guidance and `coNP ⊄ NP` Odd Stages -/

/-- Step-wise guided oracle substituting `(pairAns.1, pairAns.2)` along slice `n + 1` and
falling back to `mleExtFixed base` on all other dimensions. -/
private def guidedOracle (base : BooleanOracle) (n : Nat)
    (pairAns : ZMod (algPrime (n + 1)) × ZMod (algPrime (n + 1))) : AlgOracle :=
  fun m pt =>
    if h : m = n + 1 then
      let pt' := castPoint h pt
      h.symm ▸ ((1 - pt' 0) * pairAns.1 + pt' 0 * pairAns.2)
    else mleExtFixed base m pt

/-- One-sided Alice (`side = false`) or Bob (`side = true`) compatibility checker of an `AlgOracleMachine`
verifier `M` against an explicit Alice–Bob pair trace `tr` on `splicePairOracle base n`. -/
private def traceCheckSide (M : AlgOracleMachine) (base : BooleanOracle) (n : Nat)
    (side : Bool) (G : (Fin n → Bool) → Bool) :
    (t : Nat) → AlgMachState → (Fin t → ZMod (algPrime (n + 1)) × ZMod (algPrime (n + 1))) → Bool
  | 0, st, _ => decide (st.halted = some true)
  | t + 1, st, tr =>
      let entryOk :=
        match st.halted with
        | some _ => true
        | none =>
            match M.code[st.pc]? with
            | some (.queryOracle _) =>
                if h : st.qbuf.length = n + 1 then
                  let pt := castPoint h (qbufToPoint st.qbuf)
                  decide (mleExt (algPrime (n + 1)) G (Fin.tail pt) =
                    if side then (tr 0).2 else (tr 0).1)
                else true
            | _ => true
      entryOk && traceCheckSide M base n side G t
        (stepAlgMachine M (guidedOracle base n (tr 0)) st) (Fin.tail tr)

private theorem stepAlgMachine_guided_eq (M : AlgOracleMachine) (base : BooleanOracle) (n : Nat)
    (X Y : (Fin n → Bool) → Bool) (st : AlgMachState)
    (pairAns : ZMod (algPrime (n + 1)) × ZMod (algPrime (n + 1)))
    (hmatch : ∀ (h : st.qbuf.length = n + 1) (_hh : st.halted = none) (_dst : Fin 8),
      M.code[st.pc]? = some (.queryOracle _dst) →
      let pt := castPoint h (qbufToPoint st.qbuf)
      (mleExt (algPrime (n + 1)) X (Fin.tail pt), mleExt (algPrime (n + 1)) Y (Fin.tail pt)) = pairAns) :
    stepAlgMachine M (guidedOracle base n pairAns) st =
      stepAlgMachine M (affineExt (splicePairOracle base n X Y)) st := by
  unfold stepAlgMachine
  cases hh : st.halted with
  | some _ => rfl
  | none =>
      cases hm : M.code[st.pc]? with
      | none => rfl
      | some instr =>
          cases instr with
          | queryOracle dst =>
              dsimp only
              by_cases hdim : st.qbuf.length = n + 1
              · let pt := castPoint hdim (qbufToPoint st.qbuf)
                have hp := hmatch hdim hh dst hm
                have hX : mleExt (algPrime (n + 1)) X (Fin.tail pt) = pairAns.1 :=
                  congrArg Prod.fst hp
                have hY : mleExt (algPrime (n + 1)) Y (Fin.tail pt) = pairAns.2 :=
                  congrArg Prod.snd hp
                have hpt_eq : consVec (pt 0) (Fin.tail pt) = pt := consVec_self_tail pt
                have hL : guidedOracle base n pairAns (n + 1) pt =
                    (1 - pt 0) * pairAns.1 + pt 0 * pairAns.2 := by
                  simp [guidedOracle, castPoint]
                have hR : affineExt (splicePairOracle base n X Y) (n + 1) pt =
                    (1 - pt 0) * mleExt (algPrime (n + 1)) X (Fin.tail pt) +
                      pt 0 * mleExt (algPrime (n + 1)) Y (Fin.tail pt) := by
                  conv_lhs => rw [← hpt_eq]
                  exact mleExtFixed_pairOracle base X Y (pt 0) (Fin.tail pt)
                have hguided : guidedOracle base n pairAns (n + 1) pt =
                    affineExt (splicePairOracle base n X Y) (n + 1) pt := by
                  rw [hL, hR, hX, hY]
                have hv : (guidedOracle base n pairAns st.qbuf.length (qbufToPoint st.qbuf)).val =
                    (affineExt (splicePairOracle base n X Y) st.qbuf.length (qbufToPoint st.qbuf)).val := by
                  rw [algOracle_castPoint (guidedOracle base n pairAns) hdim,
                    algOracle_castPoint (affineExt (splicePairOracle base n X Y)) hdim, hguided]
                rw [hv]
              · have hv1 : guidedOracle base n pairAns st.qbuf.length (qbufToPoint st.qbuf) =
                    mleExtFixed base st.qbuf.length (qbufToPoint st.qbuf) := by
                  simp [guidedOracle, hdim]
                have hv2 : affineExt (splicePairOracle base n X Y) st.qbuf.length (qbufToPoint st.qbuf) =
                    mleExtFixed base st.qbuf.length (qbufToPoint st.qbuf) := by
                  unfold affineExt
                  exact mleExtFixed_splicePairOracle_ne base hdim X Y (qbufToPoint st.qbuf)
                rw [hv1, hv2]
          | _ => rfl

private theorem traceCheckSide_complete (M : AlgOracleMachine) (base : BooleanOracle) (n : Nat)
    (X Y : (Fin n → Bool) → Bool) :
    ∀ (t : Nat) (st : AlgMachState),
      (runAlgMachineSteps M (affineExt (splicePairOracle base n X Y)) t st).halted = some true →
      let tr := algMachinePairTrace M base n t st X Y
      traceCheckSide M base n false X t st tr = true ∧
        traceCheckSide M base n true Y t st tr = true
  | 0, st, hacc => by
      simp only [runAlgMachineSteps] at hacc
      simp [traceCheckSide, hacc]
  | t + 1, st, hacc => by
      let tr := algMachinePairTrace M base n (t + 1) st X Y
      have h0 : stepAlgMachine M (guidedOracle base n (tr 0)) st =
          stepAlgMachine M (affineExt (splicePairOracle base n X Y)) st := by
        refine stepAlgMachine_guided_eq M base n X Y st (tr 0) fun hdim hh _dst hm => ?_
        simp only [tr, algMachinePairTrace, consVec_zero, hh, hm, hdim, ↓reduceDIte]
      have htail_tr : Fin.tail tr =
          algMachinePairTrace M base n t
            (stepAlgMachine M (affineExt (splicePairOracle base n X Y)) st) X Y := by
        funext j
        simp [tr, algMachinePairTrace, affineExt]
      rw [runAlgMachineSteps] at hacc
      obtain ⟨ihX, ihY⟩ := traceCheckSide_complete M base n X Y t
        (stepAlgMachine M (affineExt (splicePairOracle base n X Y)) st) hacc
      have hok : ∀ side G,
          (side = false ∧ G = X ∨ side = true ∧ G = Y) →
          (match st.halted with
          | some _ => true
          | none =>
              match M.code[st.pc]? with
              | some (.queryOracle _) =>
                  if h : st.qbuf.length = n + 1 then
                    let pt := castPoint h (qbufToPoint st.qbuf)
                    decide (mleExt (algPrime (n + 1)) G (Fin.tail pt) =
                      if side then (tr 0).2 else (tr 0).1)
                  else true
              | _ => true) = true := by
        intro side G hside
        cases hh : st.halted with
        | some _ => rfl
        | none =>
            cases hm : M.code[st.pc]? with
            | none => rfl
            | some instr =>
                cases instr with
                | queryOracle _ =>
                    dsimp only
                    by_cases hdim : st.qbuf.length = n + 1
                    · simp only [hdim, ↓reduceDIte, decide_eq_true_eq]
                      rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                      · simp [tr, algMachinePairTrace, consVec_zero, hh, hm, hdim]
                      · simp [tr, algMachinePairTrace, consVec_zero, hh, hm, hdim]
                    · simp [hdim]
                | _ => rfl
      refine ⟨?_, ?_⟩
      · unfold traceCheckSide
        rw [hok false X (Or.inl ⟨rfl, rfl⟩), Bool.true_and, h0, htail_tr]
        exact ihX
      · unfold traceCheckSide
        rw [hok true Y (Or.inr ⟨rfl, rfl⟩), Bool.true_and, h0, htail_tr]
        exact ihY

private theorem traceCheckSide_sound (M : AlgOracleMachine) (base : BooleanOracle) (n : Nat)
    (X Y : (Fin n → Bool) → Bool) :
    ∀ (t : Nat) (st : AlgMachState)
      (tr : Fin t → ZMod (algPrime (n + 1)) × ZMod (algPrime (n + 1))),
      traceCheckSide M base n false X t st tr = true →
      traceCheckSide M base n true Y t st tr = true →
      (runAlgMachineSteps M (affineExt (splicePairOracle base n X Y)) t st).halted = some true
  | 0, st, _, hX, _ => by
      simp only [traceCheckSide, decide_eq_true_eq] at hX
      exact hX
  | t + 1, st, tr, hX, hY => by
      simp only [traceCheckSide, Bool.and_eq_true] at hX hY
      have h0 : stepAlgMachine M (guidedOracle base n (tr 0)) st =
          stepAlgMachine M (affineExt (splicePairOracle base n X Y)) st := by
        refine stepAlgMachine_guided_eq M base n X Y st (tr 0) fun hdim hh _dst hm => ?_
        have hX0 := hX.1
        have hY0 := hY.1
        simp only [hh, hm, hdim, ↓reduceDIte, Bool.false_eq_true, decide_eq_true_eq] at hX0 hY0
        exact Prod.ext hX0 hY0
      have ih := traceCheckSide_sound M base n X Y t
        (stepAlgMachine M (guidedOracle base n (tr 0)) st) (Fin.tail tr) hX.2 hY.2
      rw [h0] at ih
      rw [runAlgMachineSteps]
      exact ih

private theorem wordsOfLenLe_pos (W : Nat) : 0 < (wordsOfLenLe W).length := by
  have hmem : ([] : List Bool) ∈ wordsOfLenLe W := mem_wordsOfLenLe_iff.mpr (by simp)
  exact List.length_pos_of_mem hmem

private theorem wordsOfLenLe_length_le (W : Nat) : (wordsOfLenLe W).length ≤ 2 ^ (W + 1) := by
  unfold wordsOfLenLe
  rw [List.length_flatMap]
  have hmap : ((List.range (W + 1)).map fun k => (ConstructiveKarpLipton.wordsOfLen k).length) =
      (List.range (W + 1)).map (2 ^ ·) :=
    List.map_congr_left fun k _ => ConstructiveKarpLipton.wordsOfLen_length k
  rw [hmap]
  suffices hsum : ∀ n : Nat, ((List.range n).map (2 ^ ·)).sum ≤ 2 ^ n from hsum (W + 1)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [Nat.pow_succ]
      omega

private theorem list_filter_finRange_length_eq_countFalse {K : Nat} (σ : Fin K → Bool) :
    ((List.finRange K).filter fun j => !σ j).length = countFalse σ := by
  unfold countFalse
  rw [Finset.card_filter, Finset.sum_boole, Nat.cast_id]
  have hnd : ((List.finRange K).filter fun j => !σ j).Nodup :=
    (List.nodup_finRange K).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    Finset.mem_filter, Finset.mem_univ, Bool.not_eq_true']

private theorem bern_1000_half : 2 * 999 ^ 1000 ≤ 1000 ^ 1000 := by
  have h := sym_pow_bern_step (a := 999) (by decide) 1
  rw [pow_one, show (999 + 1) * 1 = 1000 from rfl, show 999 + 1 = 1000 from rfl] at h
  exact h

private theorem sym_proj_rectangle_bound {m K Z0 : Nat} (hm : 4 ≤ m) (hZK : Z0 ≤ K)
    (hZ0_bern : 2 * 999 ^ Z0 ≤ 1000 ^ Z0)
    (idx : Fin Z0 → Fin K) (hidx : Function.Injective idx)
    (U V : Finset (Fin K → Finset (Fin (4 * (4 * m) ^ 2))))
    (hU : U ⊆ kSubsetsK (4 * (4 * m) ^ 2) (4 * m) K)
    (hV : V ⊆ kSubsetsK (4 * (4 * m) ^ 2) (4 * m) K)
    (hDisj : ∀ X ∈ U, ∀ Y ∈ V, ∀ i : Fin Z0, Disjoint (X (idx i)) (Y (idx i))) :
    let k := 4 * m
    let N := 4 * k ^ 2
    let M := N.choose k
    16 ^ k * (U.card * V.card) ≤ 8 * Z0 * 15 ^ k * M ^ (2 * K) := by
  intro k N M
  let S : Finset (Fin K) := Finset.univ.image idx
  have hS_card : S.card = Z0 := by
    rw [Finset.card_image_of_injective _ hidx, Finset.card_univ, Fintype.card_fin]
  have hNotS_card : Fintype.card { j : Fin K // j ∉ S } = K - Z0 := by
    have hfilt : (Finset.univ.filter fun j : Fin K => j ∉ S) = Finset.univ \ S := by
      ext j; simp
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, hS_card]
  let pickIdx (j : Fin K) (hj : j ∈ S) : Fin Z0 :=
    Classical.choose (Finset.mem_image.mp hj)
  have hpick_spec (j : Fin K) (hj : j ∈ S) : idx (pickIdx j hj) = j :=
    (Classical.choose_spec (Finset.mem_image.mp hj)).2
  let combine (xS : Fin Z0 → Finset (Fin N))
      (xR : { j : Fin K // j ∉ S } → Finset (Fin N)) (j : Fin K) : Finset (Fin N) :=
    if hj : j ∈ S then xS (pickIdx j hj) else xR ⟨j, hj⟩
  have hcomb_idx (xS : Fin Z0 → Finset (Fin N))
      (xR : { j : Fin K // j ∉ S } → Finset (Fin N)) (i : Fin Z0) :
      combine xS xR (idx i) = xS i := by
    have hi : idx i ∈ S := Finset.mem_image_of_mem idx (Finset.mem_univ i)
    simp only [combine, hi, ↓reduceDIte]
    rw [hidx (hpick_spec (idx i) hi)]
  let RSet : Finset ({ j : Fin K // j ∉ S } → Finset (Fin N)) :=
    Fintype.piFinset fun _ => kSubsets N k
  have hR_card : RSet.card = M ^ (K - Z0) := by
    simp [RSet, Fintype.card_piFinset, card_kSubsets, M, hNotS_card]
  let toPair (x : Fin K → Finset (Fin N)) :
      (Fin Z0 → Finset (Fin N)) × ({ j : Fin K // j ∉ S } → Finset (Fin N)) :=
    (fun i => x (idx i), fun j => x j.1)
  have hcomb_toPair (x : Fin K → Finset (Fin N)) :
      combine (toPair x).1 (toPair x).2 = x := by
    funext j
    dsimp only [combine, toPair]
    split_ifs with hj
    · rw [hpick_spec j hj]
    · rfl
  let U_sub (xR : { j : Fin K // j ∉ S } → Finset (Fin N)) :=
    (kSubsetsK N k Z0).filter fun xS => combine xS xR ∈ U
  let V_sub (yR : { j : Fin K // j ∉ S } → Finset (Fin N)) :=
    (kSubsetsK N k Z0).filter fun yS => combine yS yR ∈ V
  have hsum_eq (W : Finset (Fin K → Finset (Fin N))) (hW : W ⊆ kSubsetsK N k K) :
      ∑ xR ∈ RSet, ((kSubsetsK N k Z0).filter fun xS => combine xS xR ∈ W).card = W.card := by
    have hsplit : ∑ xR ∈ RSet, ((kSubsetsK N k Z0).filter fun xS => combine xS xR ∈ W).card =
        ((kSubsetsK N k Z0 ×ˢ RSet).filter fun p => combine p.1 p.2 ∈ W).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun xR _ => ?_
      rw [Finset.sum_boole, Nat.cast_id]
    rw [hsplit]
    refine Finset.card_bij (fun p _ => combine p.1 p.2) ?_ ?_ ?_
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1 = p₂.1 := funext fun i => by
        have := congrFun heq (idx i)
        simpa only [hcomb_idx] using this
      have h2 : p₁.2 = p₂.2 := funext fun j => by
        have := congrFun heq j.1
        simpa only [combine, j.2, ↓reduceDIte] using this
      exact Prod.ext h1 h2
    · intro x hx
      have hxK := hW hx
      simp only [kSubsetsK, Fintype.mem_piFinset] at hxK
      refine ⟨toPair x, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, hcomb_toPair x⟩
      · exact Fintype.mem_piFinset.mpr fun i => hxK (idx i)
      · exact Fintype.mem_piFinset.mpr fun j => hxK j.1
      · rwa [hcomb_toPair]
  have hU_sum : ∑ xR ∈ RSet, (U_sub xR).card = U.card := hsum_eq U hU
  have hV_sum : ∑ yR ∈ RSet, (V_sub yR).card = V.card := hsum_eq V hV
  have hfiber (xR yR : { j : Fin K // j ∉ S } → Finset (Fin N)) :
      16 ^ k * ((U_sub xR).card * (V_sub yR).card) ≤ 8 * Z0 * 15 ^ k * M ^ (2 * Z0) := by
    have hsubZ0 : ((U_sub xR ×ˢ V_sub yR).filter fun q => disjVec q = fun _ => false) =
        U_sub xR ×ˢ V_sub yR := by
      rw [Finset.filter_eq_self]
      intro q hq
      obtain ⟨hxq, hyq⟩ := Finset.mem_product.mp hq
      have hxU := (Finset.mem_filter.mp hxq).2
      have hyV := (Finset.mem_filter.mp hyq).2
      funext i
      have hd : Disjoint (q.1 i) (q.2 i) := by
        simpa only [hcomb_idx] using hDisj _ hxU _ hyV i
      simp [disjVec, hd]
    have hrb := disj_k_copy_rectangle_bound hm Z0 (U_sub xR) (V_sub yR)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (fun _ => false)
    have hcf : countFalse (fun _ : Fin Z0 => false) = Z0 := by simp [countFalse]
    rw [hcf, hsubZ0, Finset.card_product] at hrb
    have hhalf : 2 * (999 ^ Z0 * 16 ^ k * (U_sub xR).card * (V_sub yR).card) ≤
        1000 ^ Z0 * 16 ^ k * ((U_sub xR).card * (V_sub yR).card) := by
      calc
        2 * (999 ^ Z0 * 16 ^ k * (U_sub xR).card * (V_sub yR).card)
            = (2 * 999 ^ Z0) * (16 ^ k * ((U_sub xR).card * (V_sub yR).card)) := by ring
        _ ≤ 1000 ^ Z0 * (16 ^ k * ((U_sub xR).card * (V_sub yR).card)) :=
              Nat.mul_le_mul_right _ hZ0_bern
        _ = 1000 ^ Z0 * 16 ^ k * ((U_sub xR).card * (V_sub yR).card) := by ring
    have hlin : ∀ a b c : Nat, a ≤ b + c → 2 * b ≤ a → a ≤ 2 * c := fun a b c h1 h2 => by omega
    have h2 := hlin _ _ _ hrb hhalf
    have hpos1000 : 0 < 1000 ^ Z0 := Nat.pow_pos (by decide)
    refine Nat.le_of_mul_le_mul_left ?_ hpos1000
    calc
      1000 ^ Z0 * (16 ^ k * ((U_sub xR).card * (V_sub yR).card))
          = 1000 ^ Z0 * 16 ^ k * ((U_sub xR).card * (V_sub yR).card) := by ring
      _ ≤ 2 * (Z0 * 4 * 1000 ^ Z0 * 15 ^ k * M ^ (2 * Z0)) := h2
      _ = 1000 ^ Z0 * (8 * Z0 * 15 ^ k * M ^ (2 * Z0)) := by ring
  calc
    16 ^ k * (U.card * V.card)
        = 16 ^ k * ((∑ xR ∈ RSet, (U_sub xR).card) * (∑ yR ∈ RSet, (V_sub yR).card)) := by
          rw [hU_sum, hV_sum]
    _ = ∑ xR ∈ RSet, ∑ yR ∈ RSet, 16 ^ k * ((U_sub xR).card * (V_sub yR).card) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
    _ ≤ ∑ _xR ∈ RSet, ∑ _yR ∈ RSet, (8 * Z0 * 15 ^ k * M ^ (2 * Z0)) :=
          Finset.sum_le_sum fun xR _ => Finset.sum_le_sum fun yR _ => hfiber xR yR
    _ = RSet.card * RSet.card * (8 * Z0 * 15 ^ k * M ^ (2 * Z0)) := by
          simp [Finset.sum_const, smul_eq_mul]; ring
    _ = 8 * Z0 * 15 ^ k * M ^ (2 * K) := by
          rw [hR_card]
          have hpow : M ^ (K - Z0) * M ^ (K - Z0) * M ^ (2 * Z0) = M ^ (2 * K) := by
            rw [← Nat.pow_add, ← Nat.pow_add, show K - Z0 + (K - Z0) + 2 * Z0 = 2 * K by omega]
          calc
            M ^ (K - Z0) * M ^ (K - Z0) * (8 * Z0 * 15 ^ k * M ^ (2 * Z0))
                = 8 * Z0 * 15 ^ k * (M ^ (K - Z0) * M ^ (K - Z0) * M ^ (2 * Z0)) := by ring
            _ = 8 * Z0 * 15 ^ k * M ^ (2 * K) := by rw [hpow]

private theorem sym_odd_params_exists (prevBound c_w k_w c_v k_v : Nat) :
    ∃ r : Nat,
      let n := 2 * r + 2
      let W := c_w * (n + 2) ^ k_w
      let T_v := c_v * (n + 2) ^ k_v
      let E := 12000 + 1000 * (W + 1) + 2000 * (4 * n + 5) * T_v + 14
      4 ≤ r ∧ prevBound < n + n + 1 ∧ 16 * E ≤ 2 ^ r := by
  let C_W := c_w * 2 ^ k_w + 1
  let C_T := c_v * 2 ^ k_v + 1
  let D₀ := k_w + k_v + 2
  let D := 2 * D₀
  let B_tot := 16 * (13014 + 1000 * C_W + 26000 * C_T)
  let B := max (prevBound + 4) B_tot
  let M := max 4 (max B (2 * D + 4))
  refine ⟨2 ^ M, ?_⟩
  intro n W T_v E
  let r := 2 ^ M
  have hr_eq : r = 2 ^ M := rfl
  have hM4 : 4 ≤ M := le_max_left _ _
  have hMB : B ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr4 : 4 ≤ r := by
    rw [hr_eq]
    exact le_trans (by decide : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hM4)
  have hprev : prevBound < n + n + 1 := by
    have h1 : prevBound + 4 ≤ M := le_trans (le_max_left _ _) hMB
    have h2 := nat_lt_two_pow M
    omega
  let Q := (r + 2) ^ D₀
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hrQ : r + 2 ≤ Q :=
    le_trans (le_of_eq (Nat.pow_one _).symm) (Nat.pow_le_pow_right (by omega) (by dsimp [D₀]; omega))
  have hkwQ : (r + 2) ^ k_w ≤ Q := Nat.pow_le_pow_right (by omega) (by dsimp [D₀]; omega)
  have hkvQ : (r + 2) ^ k_v ≤ Q := Nat.pow_le_pow_right (by omega) (by dsimp [D₀]; omega)
  have hn2 : n + 2 = 2 * (r + 2) := by dsimp [n]; omega
  have hWQ : W ≤ C_W * Q := by
    calc
      W = c_w * (2 * (r + 2)) ^ k_w := by dsimp only [W]; rw [hn2]
      _ = (c_w * 2 ^ k_w) * (r + 2) ^ k_w := by rw [Nat.mul_pow]; ring
      _ ≤ C_W * Q := Nat.mul_le_mul (by dsimp [C_W]; omega) hkwQ
  have hTQ : T_v ≤ C_T * Q := by
    calc
      T_v = c_v * (2 * (r + 2)) ^ k_v := by dsimp only [T_v]; rw [hn2]
      _ = (c_v * 2 ^ k_v) * (r + 2) ^ k_v := by rw [Nat.mul_pow]; ring
      _ ≤ C_T * Q := Nat.mul_le_mul (by dsimp [C_T]; omega) hkvQ
  have h4n5 : 4 * n + 5 ≤ 13 * Q := by
    have hnQ : n ≤ 2 * Q := by dsimp [n]; omega
    omega
  have hQ2 : Q ≤ Q ^ 2 := by nlinarith
  have h1Q2 : 1 ≤ Q ^ 2 := Nat.one_le_pow 2 Q hQ1
  have hprod : 2000 * (4 * n + 5) * T_v ≤ 26000 * C_T * Q ^ 2 := by
    have h1 : (4 * n + 5) * T_v ≤ (13 * Q) * (C_T * Q) := Nat.mul_le_mul h4n5 hTQ
    calc
      2000 * (4 * n + 5) * T_v = 2000 * ((4 * n + 5) * T_v) := by ring
      _ ≤ 2000 * ((13 * Q) * (C_T * Q)) := Nat.mul_le_mul_left 2000 h1
      _ = 26000 * C_T * Q ^ 2 := by ring
  have hE_le : 16 * E ≤ B_tot * Q ^ 2 := by
    have hEsum : E ≤ (13014 + 1000 * C_W + 26000 * C_T) * Q ^ 2 := by
      have hWQ2 : 1000 * W ≤ 1000 * C_W * Q ^ 2 := by
        calc
          1000 * W ≤ 1000 * (C_W * Q) := Nat.mul_le_mul_left 1000 hWQ
          _ = 1000 * C_W * Q := by ring
          _ ≤ 1000 * C_W * Q ^ 2 := Nat.mul_le_mul_left _ hQ2
      have hc : 13014 ≤ 13014 * Q ^ 2 := Nat.le_mul_of_pos_right _ h1Q2
      have hrhs : (13014 + 1000 * C_W + 26000 * C_T) * Q ^ 2 =
          13014 * Q ^ 2 + 1000 * C_W * Q ^ 2 + 26000 * C_T * Q ^ 2 := by ring
      dsimp only [E]; omega
    calc
      16 * E ≤ 16 * ((13014 + 1000 * C_W + 26000 * C_T) * Q ^ 2) := Nat.mul_le_mul_left 16 hEsum
      _ = B_tot * Q ^ 2 := by dsimp [B_tot]; ring
  have h16E : 16 * E ≤ 2 ^ r := by
    have hQ2_eq : Q ^ 2 = (r + 2) ^ D := by
      dsimp only [Q, D]; rw [← Nat.pow_mul, Nat.mul_comm D₀ 2]
    have hB_le : B_tot ≤ B := le_max_right _ _
    have hlt := poly_lt_pow_two_pow_two B D
    have hle1 : 16 * E ≤ B * (2 ^ M + 2) ^ D := by
      rw [← hQ2_eq]; exact le_trans hE_le (Nat.mul_le_mul_right _ hB_le)
    exact le_of_lt (lt_of_le_of_lt hle1 hlt)
  exact ⟨hr4, hprev, h16E⟩

private noncomputable def symOddParams (prevBound c_w k_w c_v k_v : Nat) : Nat :=
  Classical.choose (sym_odd_params_exists prevBound c_w k_w c_v k_v)

private theorem symOddParams_spec (prevBound c_w k_w c_v k_v : Nat) :
    let r := symOddParams prevBound c_w k_w c_v k_v
    let n := 2 * r + 2
    let W := c_w * (n + 2) ^ k_w
    let T_v := c_v * (n + 2) ^ k_v
    let E := 12000 + 1000 * (W + 1) + 2000 * (4 * n + 5) * T_v + 14
    4 ≤ r ∧ prevBound < n + n + 1 ∧ 16 * E ≤ 2 ^ r :=
  Classical.choose_spec (sym_odd_params_exists prevBound c_w k_w c_v k_v)

private theorem sym_odd_defeating_stage (base : BooleanOracle) (e c_w k_w c_v k_v r : Nat)
    (hr : 4 ≤ r)
    (h16E :
      let n := 2 * r + 2
      let W := c_w * (n + 2) ^ k_w
      let T_v := c_v * (n + 2) ^ k_v
      let E := 12000 + 1000 * (W + 1) + 2000 * (4 * n + 5) * T_v + 14
      16 * E ≤ 2 ^ r) :
    let n := 2 * r + 2
    let W := c_w * (n + 2) ^ k_w
    let T_v := c_v * (n + 2) ^ k_v
    ∃ A B : (Fin (n + n) → Bool) → Bool,
      ∃ x : List Bool, x.length = n ∧
        ¬ (lDisjCompLang (splicePairOracle base (n + n) A B) x = true ↔
          ∃ w : List Bool, w.length ≤ W ∧
            runAlgMachineWithWitness (decodeAlgMachine e)
              (affineExt (splicePairOracle base (n + n) A B)) x w T_v = some true) := by
  intro n W T_v
  obtain ⟨m, hm_eq⟩ : ∃ m : Nat, m = 2 ^ (r - 2) := ⟨_, rfl⟩
  have hm4 : 4 ≤ m := by
    rw [hm_eq]
    exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
  have hk_eq : 4 * m = 2 ^ r := by
    rw [hm_eq, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add, show 2 + (r - 2) = r by omega]
  have hN_eq : 4 * (4 * m) ^ 2 = 2 ^ n := by
    rw [hk_eq, show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_add]
    dsimp only [n]; congr 1; omega
  obtain ⟨E, hE⟩ : ∃ E : Nat, E = 12000 + 1000 * (W + 1) + 2000 * (4 * n + 5) * T_v + 14 := ⟨_, rfl⟩
  have h16E' : 16 * E ≤ 4 * m := by rw [hk_eq, hE]; exact h16E
  obtain ⟨Z0, hZ0⟩ : ∃ Z0 : Nat, Z0 = 1000 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Nat, K = 4008 := ⟨_, rfl⟩
  have hK8 : 8 ≤ K := by omega
  have hKZ0 : Z0 ≤ K := by omega
  have hZ0_pos : 0 < Z0 := by omega
  have hZ0_div : Z0 ≤ K / 4 := by omega
  have hZ0_bern : 2 * 999 ^ Z0 ≤ 1000 ^ Z0 := by rw [hZ0]; exact bern_1000_half
  have hK_le : K ≤ 2 ^ n := by
    have h1 : K ≤ 16 * E := by omega
    have h2 : 2 ^ r ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by dsimp [n]; omega)
    exact le_trans h1 (le_trans (by rw [← hk_eq]; exact h16E') h2)
  let N := 4 * (4 * m) ^ 2
  let k := 4 * m
  let M_card := N.choose k
  let P := kSubsetsK N k K ×ˢ kSubsetsK N k K
  let Good := P.filter fun p => K / 4 ≤ countFalse (disjVec p)
  have hGood_half : M_card ^ (2 * K) ≤ 2 * Good.card := goodZeros_card_ge_half (by omega) hK8
  let xj (j : Fin K) : Fin n → Bool := finToVec n ⟨j.1, lt_of_lt_of_le j.2 hK_le⟩
  let V := decodeAlgMachine e
  let _ : NeZero (algPrime (n + n + 1)) := ⟨Nat.ne_of_gt (algPrime_pos (n + n + 1))⟩
  let wList := wordsOfLenLe W
  let NPTrace :=
    { f : Fin Z0 → Fin K // Function.Injective f } ×
      (Fin Z0 → Fin wList.length) ×
      (Fin Z0 → Fin T_v → ZMod (algPrime (n + n + 1)) × ZMod (algPrime (n + n + 1)))
  by_contra hAllNot
  push Not at hAllNot
  have hAll : ∀ p ∈ P, ∀ j : Fin K,
      (!disjVec p j) = true ↔
        ∃ w : List Bool, w.length ≤ W ∧
          runAlgMachineWithWitness V
            (affineExt (splicePairOracle base (n + n) (embedKTable hN_eq K p.1)
              (embedKTable hN_eq K p.2)))
            (vecToWord (xj j)) w T_v = some true := by
    intro p _ j
    have hj_not := hAllNot (embedKTable hN_eq K p.1) (embedKTable hN_eq K p.2)
      (vecToWord (xj j)) (vecToWord_length (xj j))
    have hld : lDisjCompLang
        (splicePairOracle base (n + n) (embedKTable hN_eq K p.1) (embedKTable hN_eq K p.2))
        (vecToWord (xj j)) = !disjVec p j := by
      unfold lDisjCompLang
      rw [sym_lDisjLang_splice_embedKTable hN_eq base K hK_le p.1 p.2 j]
    rw [← hld]
    exact hj_not
  let rectU (τ : NPTrace) : Finset (Fin K → Finset (Fin N)) :=
    (kSubsetsK N k K).filter fun X =>
      (List.finRange Z0).all fun i =>
        let j := τ.1.1 i
        let w := wList[(τ.2.1 i).1]'(τ.2.1 i).2
        traceCheckSide V base (n + n) false (embedKTable hN_eq K X) T_v
          (initAlgState (vecToWord (xj j)) w) (τ.2.2 i)
  let rectV (τ : NPTrace) : Finset (Fin K → Finset (Fin N)) :=
    (kSubsetsK N k K).filter fun Y =>
      (List.finRange Z0).all fun i =>
        let j := τ.1.1 i
        let w := wList[(τ.2.1 i).1]'(τ.2.1 i).2
        traceCheckSide V base (n + n) true (embedKTable hN_eq K Y) T_v
          (initAlgState (vecToWord (xj j)) w) (τ.2.2 i)
  have hGood_cover : Good ⊆ Finset.univ.biUnion fun τ : NPTrace => rectU τ ×ˢ rectV τ := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hpGood : Z0 ≤ countFalse (disjVec p) := by
      have := (Finset.mem_filter.mp hp).2
      omega
    let zList := (List.finRange K).filter fun j => !disjVec p j
    have hz_len : zList.length = countFalse (disjVec p) :=
      list_filter_finRange_length_eq_countFalse (disjVec p)
    have hz_nd : zList.Nodup := (List.nodup_finRange K).filter _
    let idxFun : Fin Z0 → Fin K := fun i => zList[i.1]'(by omega)
    have hidx_inj : Function.Injective idxFun := fun a b hab => by
      have hfin := (List.Nodup.getElem_inj_iff hz_nd).mp hab
      exact Fin.ext hfin
    have hidx_false : ∀ i : Fin Z0, (!disjVec p (idxFun i)) = true := fun i => by
      have hmem : zList[i.1]'(by omega) ∈ zList := List.getElem_mem _
      exact (List.mem_filter.mp hmem).2
    have hw_ex (i : Fin Z0) : ∃ wi : Fin wList.length,
        runAlgMachineWithWitness V
          (affineExt (splicePairOracle base (n + n) (embedKTable hN_eq K p.1)
            (embedKTable hN_eq K p.2)))
          (vecToWord (xj (idxFun i))) (wList[wi.1]'wi.2) T_v = some true := by
      obtain ⟨w, hwlen, hacc⟩ := (hAll p hpP (idxFun i)).mp (hidx_false i)
      have hwmem : w ∈ wList := mem_wordsOfLenLe_iff.mpr hwlen
      obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hwmem
      exact ⟨⟨k, hk⟩, by simpa only [hkw] using hacc⟩
    let ws : Fin Z0 → Fin wList.length := fun i => Classical.choose (hw_ex i)
    let trs : Fin Z0 → Fin T_v → ZMod (algPrime (n + n + 1)) × ZMod (algPrime (n + n + 1)) :=
      fun i => algMachinePairTrace V base (n + n) T_v
        (initAlgState (vecToWord (xj (idxFun i))) (wList[(ws i).1]'(ws i).2))
        (embedKTable hN_eq K p.1) (embedKTable hN_eq K p.2)
    let τ : NPTrace := (⟨idxFun, hidx_inj⟩, ws, trs)
    refine Finset.mem_biUnion.mpr ⟨τ, Finset.mem_univ τ, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpP).1, ?_⟩
      rw [List.all_eq_true]
      intro i _
      exact (traceCheckSide_complete V base (n + n) (embedKTable hN_eq K p.1)
        (embedKTable hN_eq K p.2) T_v _ (Classical.choose_spec (hw_ex i))).1
    · refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpP).2, ?_⟩
      rw [List.all_eq_true]
      intro i _
      exact (traceCheckSide_complete V base (n + n) (embedKTable hN_eq K p.1)
        (embedKTable hN_eq K p.2) T_v _ (Classical.choose_spec (hw_ex i))).2
  have hrect_bound (τ : NPTrace) :
      16 ^ k * (rectU τ ×ˢ rectV τ).card ≤ 8 * Z0 * 15 ^ k * M_card ^ (2 * K) := by
    rw [Finset.card_product]
    refine sym_proj_rectangle_bound hm4 hKZ0 hZ0_bern τ.1.1 τ.1.2 (rectU τ) (rectV τ)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) fun X hX Y hY i => ?_
    have hX' := (List.all_eq_true.mp (Finset.mem_filter.mp hX).2) i (List.mem_finRange i)
    have hY' := (List.all_eq_true.mp (Finset.mem_filter.mp hY).2) i (List.mem_finRange i)
    have hacc := traceCheckSide_sound V base (n + n) (embedKTable hN_eq K X)
      (embedKTable hN_eq K Y) T_v
      (initAlgState (vecToWord (xj (τ.1.1 i))) (wList[(τ.2.1 i).1]'(τ.2.1 i).2))
      (τ.2.2 i) hX' hY'
    have hXYP : (X, Y) ∈ P :=
      Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hX).1, (Finset.mem_filter.mp hY).1⟩
    have hwlen : (wList[(τ.2.1 i).1]'(τ.2.1 i).2).length ≤ W :=
      mem_wordsOfLenLe_iff.mp (List.getElem_mem _)
    have hnot := (hAll (X, Y) hXYP (τ.1.1 i)).mpr ⟨_, hwlen, hacc⟩
    simp only [disjVec, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hnot
    exact hnot
  have hcard_NP : Fintype.card NPTrace * (2 * (8 * Z0)) < 2 ^ E := by
    have h1 : Fintype.card { f : Fin Z0 → Fin K // Function.Injective f } ≤ 2 ^ (12 * Z0) := by
      have hs : Fintype.card { f : Fin Z0 → Fin K // Function.Injective f } ≤
          Fintype.card (Fin Z0 → Fin K) := Fintype.card_subtype_le _
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hs
      have hKle : K ≤ 2 ^ 12 := by rw [hK]; decide
      have hKpow : K ^ Z0 ≤ (2 ^ 12) ^ Z0 := Nat.pow_le_pow_left hKle Z0
      rw [← Nat.pow_mul] at hKpow
      exact le_trans hs hKpow
    have h2 : Fintype.card (Fin Z0 → Fin wList.length) ≤ 2 ^ (Z0 * (W + 1)) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      have hwl := wordsOfLenLe_length_le W
      have hp := Nat.pow_le_pow_left hwl Z0
      rw [← Nat.pow_mul, Nat.mul_comm (W + 1) Z0] at hp
      exact hp
    have h3 : Fintype.card (Fin Z0 → Fin T_v →
        ZMod (algPrime (n + n + 1)) × ZMod (algPrime (n + n + 1))) ≤
        2 ^ (2 * Z0 * (4 * n + 5) * T_v) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      have hinner : Fintype.card (Fin T_v →
          ZMod (algPrime (n + n + 1)) × ZMod (algPrime (n + n + 1))) ≤
          2 ^ ((4 * n + 5) * 2 * T_v) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card]
        have hp_le : algPrime (n + n + 1) ≤ 2 ^ (4 * n + 5) := by
          simpa only [show 2 * (n + n + 1) + 3 = 4 * n + 5 by omega] using algPrime_le (n + n + 1)
        have hpp : algPrime (n + n + 1) * algPrime (n + n + 1) ≤ 2 ^ ((4 * n + 5) * 2) := by
          rw [Nat.pow_mul, show (2 ^ (4 * n + 5)) ^ 2 = 2 ^ (4 * n + 5) * 2 ^ (4 * n + 5) by ring]
          exact Nat.mul_le_mul hp_le hp_le
        calc
          (algPrime (n + n + 1) * algPrime (n + n + 1)) ^ T_v
              ≤ (2 ^ ((4 * n + 5) * 2)) ^ T_v := Nat.pow_le_pow_left hpp T_v
          _ = 2 ^ ((4 * n + 5) * 2 * T_v) := (Nat.pow_mul 2 _ _).symm
      calc
        (Fintype.card (Fin T_v →
            ZMod (algPrime (n + n + 1)) × ZMod (algPrime (n + n + 1)))) ^ Z0
            ≤ (2 ^ ((4 * n + 5) * 2 * T_v)) ^ Z0 := Nat.pow_le_pow_left hinner Z0
        _ = 2 ^ (2 * Z0 * (4 * n + 5) * T_v) := by
              rw [← Nat.pow_mul]; congr 1; ring
    have hlt16 : 2 * (8 * Z0) < 2 ^ 14 := by rw [hZ0]; decide
    have hprod_pos : 0 < Fintype.card NPTrace := by
      simp only [NPTrace, Fintype.card_prod]
      refine Nat.mul_pos ?_ (Nat.mul_pos ?_ ?_)
      · exact Fintype.card_pos_iff.mpr ⟨⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hKZ0⟩,
          fun a b h => by simpa [Fin.ext_iff] using h⟩⟩
      · exact Fintype.card_pos_iff.mpr ⟨fun _ => ⟨0, wordsOfLenLe_pos W⟩⟩
      · exact Fintype.card_pos_iff.mpr ⟨fun _ _ => (0, 0)⟩
    have hcard_prod : Fintype.card NPTrace ≤
        2 ^ (12 * Z0 + Z0 * (W + 1) + 2 * Z0 * (4 * n + 5) * T_v) := by
      simp only [NPTrace, Fintype.card_prod]
      calc
        _ ≤ 2 ^ (12 * Z0) * (2 ^ (Z0 * (W + 1)) * 2 ^ (2 * Z0 * (4 * n + 5) * T_v)) :=
              Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
        _ = 2 ^ (12 * Z0 + Z0 * (W + 1) + 2 * Z0 * (4 * n + 5) * T_v) := by
              rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hEeq : E = 12 * Z0 + Z0 * (W + 1) + 2 * Z0 * (4 * n + 5) * T_v + 14 := by
      rw [hE, hZ0]
    calc
      Fintype.card NPTrace * (2 * (8 * Z0))
          < Fintype.card NPTrace * 2 ^ 14 := Nat.mul_lt_mul_of_pos_left hlt16 hprod_pos
      _ ≤ 2 ^ (12 * Z0 + Z0 * (W + 1) + 2 * Z0 * (4 * n + 5) * T_v) * 2 ^ 14 :=
            Nat.mul_le_mul_right _ hcard_prod
      _ = 2 ^ E := by rw [← Nat.pow_add, hEeq]
  have hMpos : 0 < M_card ^ (2 * K) := Nat.pow_pos (Nat.choose_pos (by dsimp [N, k]; nlinarith))
  have hlt16 : Fintype.card NPTrace * (2 * (8 * Z0)) * 15 ^ k < 16 ^ k := by
    have hb := sym_pow_bern_step (a := 15) (by decide) E
    have hrem : k = 16 * E + (k - 16 * E) := by omega
    have hsplit : 2 ^ E * 15 ^ k = (2 ^ E * 15 ^ (16 * E)) * 15 ^ (k - 16 * E) := by
      conv_lhs => rw [hrem, Nat.pow_add]
      rw [Nat.mul_assoc]
    have h16eq : (15 + 1) ^ ((15 + 1) * E) = 16 ^ (16 * E) := rfl
    rw [h16eq] at hb
    calc
      Fintype.card NPTrace * (2 * (8 * Z0)) * 15 ^ k
          < 2 ^ E * 15 ^ k := Nat.mul_lt_mul_of_pos_right hcard_NP (Nat.pow_pos (by decide))
      _ = (2 ^ E * 15 ^ (16 * E)) * 15 ^ (k - 16 * E) := hsplit
      _ ≤ 16 ^ (16 * E) * 16 ^ (k - 16 * E) :=
            Nat.mul_le_mul hb (Nat.pow_le_pow_left (by decide) _)
      _ = 16 ^ k := by rw [← Nat.pow_add, ← hrem]
  have hcov_card : 16 ^ k * Good.card ≤
      Fintype.card NPTrace * (8 * Z0 * 15 ^ k * M_card ^ (2 * K)) := by
    calc
      16 ^ k * Good.card
          ≤ 16 ^ k * (Finset.univ.biUnion fun τ : NPTrace => rectU τ ×ˢ rectV τ).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hGood_cover)
      _ ≤ 16 ^ k * ∑ τ : NPTrace, (rectU τ ×ˢ rectV τ).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
      _ = ∑ τ : NPTrace, 16 ^ k * (rectU τ ×ˢ rectV τ).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _τ : NPTrace, 8 * Z0 * 15 ^ k * M_card ^ (2 * K) :=
            Finset.sum_le_sum fun τ _ => hrect_bound τ
      _ = Fintype.card NPTrace * (8 * Z0 * 15 ^ k * M_card ^ (2 * K)) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hcontra : 16 ^ k * M_card ^ (2 * K) < 16 ^ k * M_card ^ (2 * K) := by
    calc
      16 ^ k * M_card ^ (2 * K)
          ≤ 16 ^ k * (2 * Good.card) := Nat.mul_le_mul_left _ hGood_half
      _ = 2 * (16 ^ k * Good.card) := by ring
      _ ≤ 2 * (Fintype.card NPTrace * (8 * Z0 * 15 ^ k * M_card ^ (2 * K))) :=
            Nat.mul_le_mul_left 2 hcov_card
      _ = (Fintype.card NPTrace * (2 * (8 * Z0)) * 15 ^ k) * M_card ^ (2 * K) := by ring
      _ < 16 ^ k * M_card ^ (2 * K) := Nat.mul_lt_mul_of_pos_right hlt16 hMpos
  exact Nat.lt_irrefl _ hcontra

/-! ### Alternating Even/Odd Diagonalization Tower for `symSepOracle` -/

private noncomputable def symSepEvenStep (prev : BooleanOracle × Nat × Nat) (e c d : Nat) :
    BooleanOracle × Nat × Nat :=
  let r := symEvenParams (prev.2.1 + prev.2.2 + 4) c d
  let n := 2 * r + 2
  let S := c * (n + 2) ^ d
  let hspec := symEvenParams_spec (prev.2.1 + prev.2.2 + 4) c d
  let hEx := sym_even_defeating_stage prev.1 e c d r hspec.1 hspec.2.2
  (splicePairOracle prev.1 (n + n) (Classical.choose hEx) (Classical.choose (Classical.choose_spec hEx)),
    n + n + 1, S)

private theorem symSepEvenStep_spec (prev : BooleanOracle × Nat × Nat) (e c d : Nat) :
    let r := symEvenParams (prev.2.1 + prev.2.2 + 4) c d
    let n := 2 * r + 2
    let S := c * (n + 2) ^ d
    let step := symSepEvenStep prev e c d
    step.2.1 = n + n + 1 ∧ step.2.2 = S ∧
      (∀ C : AlgOracleCircuit, C.WellFormed n → C.size ≤ S →
        ∃ x : Fin n → Bool,
          evalAlgCircuit C (affineExt step.1) x ≠ lDisjLang step.1 (vecToWord x)) ∧
      (∃ x : List Bool, x.length = n ∧
        runAlgMachine (decodeAlgMachine e) (affineExt step.1) x S ≠
          some (lDisjLang step.1 x)) := by
  dsimp only [symSepEvenStep]
  have hspec := symEvenParams_spec (prev.2.1 + prev.2.2 + 4) c d
  exact ⟨rfl, rfl, Classical.choose_spec (Classical.choose_spec
    (sym_even_defeating_stage prev.1 e c d _ hspec.1 hspec.2.2))⟩

private noncomputable def symSepOddStep (prev : BooleanOracle × Nat × Nat)
    (e c_w k_w c_v k_v : Nat) : BooleanOracle × Nat × Nat :=
  let r := symOddParams (prev.2.1 + prev.2.2 + 4) c_w k_w c_v k_v
  let n := 2 * r + 2
  let T_v := c_v * (n + 2) ^ k_v
  let hspec := symOddParams_spec (prev.2.1 + prev.2.2 + 4) c_w k_w c_v k_v
  let hEx := sym_odd_defeating_stage prev.1 e c_w k_w c_v k_v r hspec.1 hspec.2.2
  (splicePairOracle prev.1 (n + n) (Classical.choose hEx) (Classical.choose (Classical.choose_spec hEx)),
    n + n + 1, T_v)

private theorem symSepOddStep_spec (prev : BooleanOracle × Nat × Nat) (e c_w k_w c_v k_v : Nat) :
    let r := symOddParams (prev.2.1 + prev.2.2 + 4) c_w k_w c_v k_v
    let n := 2 * r + 2
    let W := c_w * (n + 2) ^ k_w
    let T_v := c_v * (n + 2) ^ k_v
    let step := symSepOddStep prev e c_w k_w c_v k_v
    step.2.1 = n + n + 1 ∧ step.2.2 = T_v ∧
      ∃ x : List Bool, x.length = n ∧
        ¬ (lDisjCompLang step.1 x = true ↔ ∃ w : List Bool, w.length ≤ W ∧
          runAlgMachineWithWitness (decodeAlgMachine e) (affineExt step.1) x w T_v = some true) := by
  dsimp only [symSepOddStep]
  have hspec := symOddParams_spec (prev.2.1 + prev.2.2 + 4) c_w k_w c_v k_v
  exact ⟨rfl, rfl, Classical.choose_spec (Classical.choose_spec
    (sym_odd_defeating_stage prev.1 e c_w k_w c_v k_v _ hspec.1 hspec.2.2))⟩

private noncomputable def symSepStageStep (prev : BooleanOracle × Nat × Nat) (s : Nat) :
    BooleanOracle × Nat × Nat :=
  let q := quintEnum (s / 2)
  if s % 2 = 0 then symSepEvenStep prev q.1 q.2.1 q.2.2.1
  else symSepOddStep prev q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2

private theorem symSepStageStep_even_spec (prev : BooleanOracle × Nat × Nat) (idx : Nat) :
    let q := quintEnum idx
    let e := q.1; let c := q.2.1; let d := q.2.2.1
    let r := symEvenParams (prev.2.1 + prev.2.2 + 4) c d
    let n := 2 * r + 2
    let S := c * (n + 2) ^ d
    let step := symSepStageStep prev (2 * idx)
    step.2.1 = n + n + 1 ∧ step.2.2 = S ∧
      (∀ C : AlgOracleCircuit, C.WellFormed n → C.size ≤ S →
        ∃ x : Fin n → Bool,
          evalAlgCircuit C (affineExt step.1) x ≠ lDisjLang step.1 (vecToWord x)) ∧
      (∃ x : List Bool, x.length = n ∧
        runAlgMachine (decodeAlgMachine e) (affineExt step.1) x S ≠
          some (lDisjLang step.1 x)) := by
  have hev : (2 * idx) % 2 = 0 := by omega
  have hdiv : (2 * idx) / 2 = idx := by omega
  dsimp only [symSepStageStep]
  simp only [hev, ↓reduceIte, hdiv]
  exact symSepEvenStep_spec prev _ _ _

private theorem symSepStageStep_odd_spec (prev : BooleanOracle × Nat × Nat) (idx : Nat) :
    let q := quintEnum idx
    let e := q.1; let c_w := q.2.1; let k_w := q.2.2.1; let c_v := q.2.2.2.1; let k_v := q.2.2.2.2
    let r := symOddParams (prev.2.1 + prev.2.2 + 4) c_w k_w c_v k_v
    let n := 2 * r + 2
    let W := c_w * (n + 2) ^ k_w
    let T_v := c_v * (n + 2) ^ k_v
    let step := symSepStageStep prev (2 * idx + 1)
    step.2.1 = n + n + 1 ∧ step.2.2 = T_v ∧
      ∃ x : List Bool, x.length = n ∧
        ¬ (lDisjCompLang step.1 x = true ↔ ∃ w : List Bool, w.length ≤ W ∧
          runAlgMachineWithWitness (decodeAlgMachine e) (affineExt step.1) x w T_v = some true) := by
  have hodd : (2 * idx + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * idx + 1) / 2 = idx := by omega
  dsimp only [symSepStageStep]
  simp only [hodd, ↓reduceIte, hdiv]
  exact symSepOddStep_spec prev _ _ _ _ _

private noncomputable def symSepStageState : Nat → BooleanOracle × Nat × Nat
  | 0 => (fun _ _ => false, 1, 1)
  | s + 1 => symSepStageStep (symSepStageState s) s

/-- Boolean table underlying `symSepOracle`, simultaneously defeating deterministic circuits/machines
on `lDisjLang` (even stages) and nondeterministic verifiers on `lDisjCompLang` (odd stages). -/
noncomputable def symSepBoolOracle : BooleanOracle :=
  fun d q => (symSepStageState (d + 1)).1 d q

/-- **Single Separating Affine Oracle (`symSepOracle`):**
The canonical affine extension `affineExt symSepBoolOracle` (`IsAffineOracle symSepOracle`) relative
to which both **`NP^{symSepOracle} ⊄ P^{symSepOracle}/poly`** (hence `≠ P^{symSepOracle}`) AND
**`coNP^{symSepOracle} ⊄ NP^{symSepOracle}`** hold simultaneously against the **exact same oracle**. -/
noncomputable def symSepOracle : AlgOracle :=
  affineExt symSepBoolOracle

/-- `symSepOracle` is a valid affine oracle (`IsAffineOracle symSepOracle`). -/
theorem symSepOracle_isAffine : IsAffineOracle symSepOracle :=
  affineExt_isAffineOracle symSepBoolOracle

private theorem sym_tower_oracle_eq_stage (st : Nat → BooleanOracle × Nat × Nat)
    (hstep_ne : ∀ s d, d ≠ (st (s + 1)).2.1 → (st (s + 1)).1 d = (st s).1 d)
    (hgrowth : ∀ s, (st s).2.1 + (st s).2.2 + 4 < (st (s + 1)).2.1)
    (hge : ∀ s, s + 1 ≤ (st s).2.1)
    (s d : Nat) (hd : d ≤ (st (s + 1)).2.1 + (st (s + 1)).2.2 + 4) :
    (st (d + 1)).1 d = (st (s + 1)).1 d := by
  have htail_gt : ∀ a k, 1 ≤ k → (st a).2.1 + (st a).2.2 + 4 < (st (a + k)).2.1 := by
    intro a k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
        intro _
        cases k with
        | zero => exact hgrowth a
        | succ k' =>
            have h1 := ih (by omega)
            have h2 := hgrowth (a + (k' + 1))
            rw [show a + (k' + 1 + 1) = a + (k' + 1) + 1 by omega]
            omega
  have htail_agree : ∀ k, (st (s + 1 + k)).1 d = (st (s + 1)).1 d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have hgt := htail_gt (s + 1) (k + 1) (by omega)
        have heq : s + 1 + (k + 1) = s + 1 + k + 1 := by omega
        rw [heq] at hgt ⊢
        rw [hstep_ne _ d (by omega), ih]
  have hfrozen : ∀ k, (st (d + 1 + k)).1 d = (st (d + 1)).1 d := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        have h1 := hge (d + 1 + (k + 1))
        have heq : d + 1 + (k + 1) = d + 1 + k + 1 := by omega
        rw [heq] at h1 ⊢
        rw [hstep_ne _ d (by omega), ih]
  by_cases h : s + 1 ≤ d + 1
  · rw [show d + 1 = s + 1 + (d + 1 - (s + 1)) by omega]; exact htail_agree _
  · rw [show s + 1 = d + 1 + (s + 1 - (d + 1)) by omega]; exact (hfrozen _).symm

private theorem symSepStageState_growth (s : Nat) :
    (symSepStageState s).2.1 + (symSepStageState s).2.2 + 4 < (symSepStageState (s + 1)).2.1 := by
  let prev := symSepStageState s
  change prev.2.1 + prev.2.2 + 4 < (symSepStageStep prev s).2.1
  by_cases hs : s % 2 = 0
  · let q := quintEnum (s / 2)
    have hspec := symEvenParams_spec (prev.2.1 + prev.2.2 + 4) q.2.1 q.2.2.1
    dsimp only [symSepStageStep]
    simp only [hs, ↓reduceIte]
    exact hspec.2.1
  · let q := quintEnum (s / 2)
    have hspec := symOddParams_spec (prev.2.1 + prev.2.2 + 4) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    dsimp only [symSepStageStep]
    simp only [hs, ↓reduceIte]
    exact hspec.2.1

private theorem symSepBoolOracle_eq_stage (s d : Nat)
    (hd : d ≤ (symSepStageState (s + 1)).2.1 + (symSepStageState (s + 1)).2.2 + 4) :
    symSepBoolOracle d = (symSepStageState (s + 1)).1 d := by
  have hge : ∀ k, k + 1 ≤ (symSepStageState k).2.1 := by
    intro k; induction k with
    | zero => decide
    | succ k ih => have := symSepStageState_growth k; omega
  have hstep_ne : ∀ k dim, dim ≠ (symSepStageState (k + 1)).2.1 →
      (symSepStageState (k + 1)).1 dim = (symSepStageState k).1 dim := by
    intro k dim hne
    change (symSepStageStep (symSepStageState k) k).1 dim = (symSepStageState k).1 dim
    have hne' : dim ≠ (symSepStageStep (symSepStageState k) k).2.1 := hne
    by_cases hk : k % 2 = 0
    · dsimp only [symSepStageStep, symSepEvenStep] at hne' ⊢
      simp only [hk, ↓reduceIte] at hne' ⊢
      exact funext fun q => spliceSlice_ne _ hne' _ q
    · dsimp only [symSepStageStep, symSepOddStep] at hne' ⊢
      simp only [hk, ↓reduceIte] at hne' ⊢
      exact funext fun q => spliceSlice_ne _ hne' _ q
  exact sym_tower_oracle_eq_stage symSepStageState hstep_ne symSepStageState_growth hge s d hd

private theorem symSepOracle_disj_not_in_symPP :
    ¬ InSymPPoly symSepOracle (lDisjLang (extractBoolOracle symSepOracle)) := by
  have hExt : extractBoolOracle symSepOracle = symSepBoolOracle :=
    extractBoolOracle_affineExt symSepBoolOracle
  rintro ⟨c, d, hC⟩
  let idx := quintIndex 0 c d 0 0
  let s := 2 * idx
  let prev := symSepStageState s
  let r := symEvenParams (prev.2.1 + prev.2.2 + 4) c d
  let n := 2 * r + 2
  let S := c * (n + 2) ^ d
  have hst : symSepStageState (s + 1) = symSepStageStep prev s := rfl
  have hev := symSepStageStep_even_spec prev idx
  rw [quintEnum_index] at hev
  dsimp only at hev
  obtain ⟨hst_dim', hst_S', hdef_all, _⟩ := hev
  change (symSepStageStep prev s).2.1 = n + n + 1 at hst_dim'
  change (symSepStageStep prev s).2.2 = S at hst_S'
  have hst_dim : (symSepStageState (s + 1)).2.1 = n + n + 1 := by rw [hst]; exact hst_dim'
  have hst_S : (symSepStageState (s + 1)).2.2 = S := by rw [hst]; exact hst_S'
  obtain ⟨C, hCwf, hCsz, hCev⟩ := hC n
  obtain ⟨x, hx_neq⟩ := hdef_all C hCwf hCsz
  have hev_eq : evalAlgCircuit C symSepOracle x =
      evalAlgCircuit C (affineExt (symSepStageState (s + 1)).1) x := by
    refine algOracleCircuit_agree_le_size C (affineExt (symSepStageState (s + 1)).1)
      symSepOracle x fun dim hdim pt => ?_
    have hslice := symSepBoolOracle_eq_stage s dim (by rw [hst_dim, hst_S]; omega)
    unfold symSepOracle affineExt mleExtFixed
    rw [hslice]
  have hlang_eq : lDisjLang (extractBoolOracle symSepOracle) (vecToWord x) =
      lDisjLang (symSepStageState (s + 1)).1 (vecToWord x) := by
    have hslice := symSepBoolOracle_eq_stage s ((vecToWord x).length + (vecToWord x).length + 1)
      (by rw [hst_dim, hst_S, vecToWord_length]; omega)
    simp only [hExt, lDisjLang, hslice]
  have hCx := hCev x
  rw [hev_eq, hlang_eq, hst] at hCx
  exact hx_neq hCx

private theorem symSepOracle_disj_not_in_symP :
    ¬ InSymP symSepOracle (lDisjLang (extractBoolOracle symSepOracle)) := by
  have hExt : extractBoolOracle symSepOracle = symSepBoolOracle :=
    extractBoolOracle_affineExt symSepBoolOracle
  rintro ⟨M, c, d, hM⟩
  let e := encodeAlgMachine M
  let idx := quintIndex e c d 0 0
  let s := 2 * idx
  let prev := symSepStageState s
  let r := symEvenParams (prev.2.1 + prev.2.2 + 4) c d
  let n := 2 * r + 2
  let S := c * (n + 2) ^ d
  have hst : symSepStageState (s + 1) = symSepStageStep prev s := rfl
  have hev := symSepStageStep_even_spec prev idx
  rw [quintEnum_index] at hev
  dsimp only at hev
  obtain ⟨hst_dim', hst_S', _, hdef_m⟩ := hev
  change (symSepStageStep prev s).2.1 = n + n + 1 at hst_dim'
  change (symSepStageStep prev s).2.2 = S at hst_S'
  have hst_dim : (symSepStageState (s + 1)).2.1 = n + n + 1 := by rw [hst]; exact hst_dim'
  have hst_S : (symSepStageState (s + 1)).2.2 = S := by rw [hst]; exact hst_S'
  obtain ⟨x, hxl, hx_neq⟩ := hdef_m
  have hrun_eq : runAlgMachine M symSepOracle x S =
      runAlgMachine M (affineExt (symSepStageState (s + 1)).1) x S := by
    unfold runAlgMachine
    refine congrArg AlgMachState.halted (algOracleMachine_agree_lt_dim M
      (affineExt (symSepStageState (s + 1)).1) symSepOracle x [] S fun dim hdim pt => ?_)
    have hle : dim ≤ (symSepStageState (s + 1)).2.1 + (symSepStageState (s + 1)).2.2 + 4 := by
      have h1 : dim ≤ S := Nat.le_of_lt hdim
      have h2 : S ≤ (symSepStageState (s + 1)).2.1 + S + 4 := by omega
      rw [hst_S]; exact Nat.le_trans h1 h2
    have hslice := symSepBoolOracle_eq_stage s dim hle
    unfold symSepOracle affineExt mleExtFixed
    rw [hslice]
  have hlang_eq : lDisjLang (extractBoolOracle symSepOracle) x =
      lDisjLang (symSepStageState (s + 1)).1 x := by
    have hslice := symSepBoolOracle_eq_stage s (x.length + x.length + 1)
      (by rw [hst_dim, hst_S, hxl]; omega)
    simp only [hExt, lDisjLang, hslice]
  have hMx := hM x
  rw [hxl, hrun_eq, hlang_eq, hst] at hMx
  have hMx' : runAlgMachine (decodeAlgMachine e) (affineExt (symSepStageStep prev s).1) x S =
      some (lDisjLang (symSepStageStep prev s).1 x) := by
    have hdec : decodeAlgMachine e = M := decode_encodeAlgMachine M
    rwa [hdec]
  exact hx_neq hMx'

/-- **Theorem 3A — Symmetric Affine Separation `NP^A ⊄ P^A/poly` and `NP^A ≠ P^A`
(`exists_affine_oracle_np_not_in_p_poly`):**
For the explicit affine oracle `symSepOracle` (`IsAffineOracle symSepOracle`), the Boolean-trace
Set-Disjointness language `lDisjLang (extractBoolOracle symSepOracle)` belongs to
`InSymNP symSepOracle` yet lies outside both `InSymPPoly symSepOracle` and `InSymP symSepOracle`. -/
theorem exists_affine_oracle_np_not_in_p_poly :
    ∃ A : AlgOracle,
      IsAffineOracle A ∧
      ∃ L : List Bool → Bool,
        InSymNP A L ∧ ¬ InSymPPoly A L ∧ ¬ InSymP A L :=
  ⟨symSepOracle, symSepOracle_isAffine, lDisjLang (extractBoolOracle symSepOracle),
    inAlgNP_subseteq_inSymNP symSepOracle_isAffine (lDisj_in_algNP (extractBoolOracle symSepOracle)),
    symSepOracle_disj_not_in_symPP, symSepOracle_disj_not_in_symP⟩

/-- **Theorem 3B — Symmetric Affine Separation `coNP^A ⊄ NP^A` (`exists_affine_oracle_conp_not_in_np`):**
Over the **exact same single affine oracle `symSepOracle`** witnessing
`exists_affine_oracle_np_not_in_p_poly`, the complementary disjointness language
`lDisjCompLang (extractBoolOracle symSepOracle)` lies in `InSymCoNP symSepOracle` yet lies outside
**`InSymNP symSepOracle`** (and hence also outside `InSymPPoly symSepOracle` and `InSymP symSepOracle`). -/
theorem exists_affine_oracle_conp_not_in_np :
    let A := symSepOracle
    IsAffineOracle A ∧
      InSymNP A (lDisjLang (extractBoolOracle A)) ∧
      ¬ InSymPPoly A (lDisjLang (extractBoolOracle A)) ∧
      ¬ InSymP A (lDisjLang (extractBoolOracle A)) ∧
      InSymCoNP A (lDisjCompLang (extractBoolOracle A)) ∧
      ¬ InSymNP A (lDisjCompLang (extractBoolOracle A)) := by
  have hExt : extractBoolOracle symSepOracle = symSepBoolOracle :=
    extractBoolOracle_affineExt symSepBoolOracle
  have hNP : InSymNP symSepOracle (lDisjLang (extractBoolOracle symSepOracle)) :=
    inAlgNP_subseteq_inSymNP symSepOracle_isAffine (lDisj_in_algNP (extractBoolOracle symSepOracle))
  have hCoNP : InSymCoNP symSepOracle (lDisjCompLang (extractBoolOracle symSepOracle)) :=
    inAlgCoNP_subseteq_inSymCoNP symSepOracle_isAffine
      (lDisjComp_in_algCoNP (extractBoolOracle symSepOracle))
  have hnotNP : ¬ InSymNP symSepOracle (lDisjCompLang (extractBoolOracle symSepOracle)) := by
    rintro ⟨V, c_w, k_w, c_v, k_v, hV⟩
    let e := encodeAlgMachine V
    let idx := quintIndex e c_w k_w c_v k_v
    let s := 2 * idx + 1
    let prev := symSepStageState s
    let r := symOddParams (prev.2.1 + prev.2.2 + 4) c_w k_w c_v k_v
    let n := 2 * r + 2
    let W := c_w * (n + 2) ^ k_w
    let T_v := c_v * (n + 2) ^ k_v
    have hst : symSepStageState (s + 1) = symSepStageStep prev s := rfl
    have hodd := symSepStageStep_odd_spec prev idx
    rw [quintEnum_index] at hodd
    dsimp only at hodd
    obtain ⟨hst_dim', hst_Tv', hdef_np⟩ := hodd
    change (symSepStageStep prev s).2.1 = n + n + 1 at hst_dim'
    change (symSepStageStep prev s).2.2 = T_v at hst_Tv'
    have hst_dim : (symSepStageState (s + 1)).2.1 = n + n + 1 := by rw [hst]; exact hst_dim'
    have hst_Tv : (symSepStageState (s + 1)).2.2 = T_v := by rw [hst]; exact hst_Tv'
    obtain ⟨x, hxl, hx_neq⟩ := hdef_np
    have hlang_eq : lDisjCompLang (extractBoolOracle symSepOracle) x =
        lDisjCompLang (symSepStageState (s + 1)).1 x := by
      have hslice := symSepBoolOracle_eq_stage s (x.length + x.length + 1)
        (by rw [hst_dim, hst_Tv, hxl]; omega)
      simp only [hExt, lDisjCompLang, lDisjLang, hslice]
    have hrun_eq (w : List Bool) :
        runAlgMachineWithWitness V symSepOracle x w T_v =
        runAlgMachineWithWitness (decodeAlgMachine e) (affineExt (symSepStageState (s + 1)).1) x w T_v := by
      have hdec : decodeAlgMachine e = V := decode_encodeAlgMachine V
      rw [hdec]
      unfold runAlgMachineWithWitness
      exact congrArg AlgMachState.halted (algOracleMachine_agree_lt_dim V
        (affineExt (symSepStageState (s + 1)).1) symSepOracle x w T_v fun dim hdim pt => by
          have hle : dim ≤ (symSepStageState (s + 1)).2.1 + (symSepStageState (s + 1)).2.2 + 4 := by
            rw [hst_Tv]; omega
          have hslice := symSepBoolOracle_eq_stage s dim hle
          unfold symSepOracle affineExt mleExtFixed
          rw [hslice])
    have hVx := hV x
    rw [hxl, hlang_eq] at hVx
    have hVx' : lDisjCompLang (symSepStageStep prev s).1 x = true ↔
        ∃ w : List Bool, w.length ≤ W ∧
          runAlgMachineWithWitness (decodeAlgMachine e)
            (affineExt (symSepStageStep prev s).1) x w T_v = some true := by
      rw [← hst]
      convert hVx using 4 with w hw
      rw [hrun_eq w]
    exact hx_neq hVx'
  exact ⟨symSepOracle_isAffine, hNP, symSepOracle_disj_not_in_symPP,
    symSepOracle_disj_not_in_symP, hCoNP, hnotNP⟩

/-! ## Section 4: Theorem 4 — Non-Affine White-Box Evasion & Unified Six-Barriers Synthesis -/

/-- Bit-decomposition oracle modeling syntactic LSB / `AlgGate.bitGate` inspection: maps `(x₀)` at
dimension `m ≥ 1` to `1` iff `Nat.testBit (x ⟨0, hm⟩).val 0` is `true`, and `0` otherwise. -/
def bitDecompOracle : AlgOracle :=
  fun m x =>
    if h : 0 < m then
      if Nat.testBit (x ⟨0, h⟩).val 0 then 1 else 0
    else 0

/-- **Bit-Decomposition Non-Affineness (`bitDecompOracle_not_isAffine`):**
White-box bit-decomposition (`AlgGate.bitGate` / `Nat.testBit`) violates `IsCoordMultilinear` already
at dimension `m = 1` on `{0, 1, 2} ⊆ ZMod (algPrime 1)` (`5 ≤ algPrime 1`), hence fails
`IsAffineOracle`. -/
theorem bitDecompOracle_not_isAffine : ¬ IsAffineOracle bitDecompOracle := by
  intro hAff
  have h5 : 5 ≤ algPrime 1 := algPrime_ge_five 1
  let _ : NeZero (algPrime 1) := ⟨Nat.ne_of_gt (algPrime_pos 1)⟩
  let _ : Fact (1 < algPrime 1) := ⟨by omega⟩
  obtain ⟨c₀, c₁, hc⟩ := (hAff 1).1 (fun _ => 0) ⟨0, by decide⟩
  have hev (k : Nat) (hk : k < algPrime 1) :
      bitDecompOracle 1 (updateFin (fun _ => (0 : ZMod (algPrime 1))) ⟨0, by decide⟩ (k : ZMod (algPrime 1))) =
        if Nat.testBit k 0 then 1 else 0 := by
    simp only [bitDecompOracle, Nat.zero_lt_one, ↓reduceDIte, updateFin, ↓reduceIte,
      ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have h0 : (0 : ZMod (algPrime 1)) = c₀ + c₁ * 0 := by
    have hpt := hev 0 (by omega)
    simp only [show Nat.testBit 0 0 = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpt
    rw [show ((0 : Nat) : ZMod (algPrime 1)) = 0 from Nat.cast_zero] at hpt
    exact hpt.symm.trans (hc 0)
  have h1 : (1 : ZMod (algPrime 1)) = c₀ + c₁ * 1 := by
    have hpt := hev 1 (by omega)
    simp only [show Nat.testBit 1 0 = true from rfl, ↓reduceIte] at hpt
    rw [show ((1 : Nat) : ZMod (algPrime 1)) = 1 from Nat.cast_one] at hpt
    exact hpt.symm.trans (hc 1)
  have h2 : (0 : ZMod (algPrime 1)) = c₀ + c₁ * 2 := by
    have hpt := hev 2 (by omega)
    simp only [show Nat.testBit 2 0 = false from rfl, Bool.false_eq_true, ↓reduceIte] at hpt
    rw [show ((2 : Nat) : ZMod (algPrime 1)) = 2 from Nat.cast_ofNat] at hpt
    exact hpt.symm.trans (hc 2)
  have hc0 : c₀ = 0 := by simpa using h0.symm
  have hc1 : c₁ = 1 := by simpa [hc0] using h1.symm
  have h20 : (2 : ZMod (algPrime 1)) = 0 := by
    rw [hc0, hc1] at h2
    simpa using h2.symm
  have hv := congrArg ZMod.val h20
  rw [show (2 : ZMod (algPrime 1)) = ((2 : Nat) : ZMod (algPrime 1)) from by simp,
    ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  exact absurd hv (by decide)

/-- Two distinct well-formed `1`-input `AlgOracleCircuit`s computing the exact same identity predicate
`x ↦ x 0` yet carrying distinct gate encodings (minimal circuit-level syntactic non-extensionality). -/
def whiteboxIdCirc₁ : AlgOracleCircuit :=
  { gates := [.input 0], output := 0 }

/-- Second syntactically distinct `1`-input `AlgOracleCircuit` computing the exact same identity
predicate via an extra constant + disjunction gate. -/
def whiteboxIdCirc₂ : AlgOracleCircuit :=
  { gates := [.constBit false, .input 0, .orGate 0 1], output := 2 }

/-- `whiteboxIdCirc₁` and `whiteboxIdCirc₂` are extensionally equivalent relative to every algebraic
oracle yet syntactically distinct. -/
theorem whiteboxIdCirc_non_extensional :
    whiteboxIdCirc₁.WellFormed 1 ∧
      whiteboxIdCirc₂.WellFormed 1 ∧
      whiteboxIdCirc₁ ≠ whiteboxIdCirc₂ ∧
      ∀ (Õ : AlgOracle) (x : Fin 1 → Bool),
        evalAlgCircuit whiteboxIdCirc₁ Õ x = evalAlgCircuit whiteboxIdCirc₂ Õ x := by
  refine ⟨⟨by decide, fun idx hidx => ?_⟩, ⟨by decide, fun idx hidx => ?_⟩, by decide, fun Õ x => ?_⟩
  · have hi : idx = 0 := by simpa [whiteboxIdCirc₁] using hidx
    subst hi; simp [whiteboxIdCirc₁, AlgGate.WellFormed]
  · simp only [whiteboxIdCirc₂, List.length_cons, List.length_nil] at hidx
    interval_cases idx <;> simp [whiteboxIdCirc₂, AlgGate.WellFormed]
  · cases hx : x 0 <;> simp [whiteboxIdCirc₁, whiteboxIdCirc₂, evalAlgCircuit, evalAlgGates,
      evalAlgGate, hx]

/-- **Theorem 4 — Non-Affine White-Box Evasion (`non_affine_whitebox_evades_affine_relativization`):**
Documents three concrete, kernel-verified mechanisms demonstrating why non-relativizing /
non-affinely-relativizing white-box techniques evade `IsAffineOracle` invariance:
1. **White-Box Cook–Levin Tableau Syntax Non-Extensionality (`compileTableauWord_non_extensional`):**
   Two extensionally identical binary machines induce distinct compiled SAT formulas at every length;
2. **Non-Affine Circuit Syntax (`whiteboxIdCirc_non_extensional`) & Bit-Decomposition Oracles
   (`bitDecompOracle_not_isAffine`):**
   Exposing `Nat.testBit` gate behavior violates `IsCoordMultilinear` over `ZMod (algPrime 1)`;
3. **Integer Subset-Sum / Zeta Transform (`fastZetaNat_spec` & `fastZetaNat_addCount_lt_naive`):**
   Computes exact `2^n`-point evaluation in `n * 2^(n - 1) < 2^n * 2^n` integer additions using
   binary mask decomposition (`monomialMask`) outside pure field-extensional affine oracle calls;
4. **Classical Boolean-Oracle Non-Affineness (`boolOracleAsAlg_not_isAffineOracle`):**
   Zero-padded classical Boolean oracles violate `IsAffineOracle` as soon as they return `true`. -/
theorem non_affine_whitebox_evades_affine_relativization :
    (∃ p₁ p₂ : PNP.BinaryMachine.Program,
      (∀ (x : PNP.OracleCircuit.Word) (m T : Nat) (w : PNP.OracleCircuit.Word), w.length = m →
        PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ m : Nat, 1 ≤ m → ∀ T : Nat,
        ∃ w : PNP.OracleCircuit.Word, w.length = m ∧
          PNP.BinaryMachine.evaluate p₁ w T = some true) ∧
      (∀ (x : PNP.OracleCircuit.Word) (m T : Nat),
        PNP.SATCertificate.compileTableauWord p₁ x m T ≠
          PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
    (whiteboxIdCirc₁.WellFormed 1 ∧
      whiteboxIdCirc₂.WellFormed 1 ∧
      whiteboxIdCirc₁ ≠ whiteboxIdCirc₂ ∧
      ∀ (Õ : AlgOracle) (x : Fin 1 → Bool),
        evalAlgCircuit whiteboxIdCirc₁ Õ x = evalAlgCircuit whiteboxIdCirc₂ Õ x) ∧
    ¬ IsAffineOracle bitDecompOracle ∧
    ((∀ (n : Nat) (coeffs : List Nat) (mask : Nat),
        mask < 2 ^ n →
        getElem? (PNP.WilliamsACC0Bridge.fastZetaNat n coeffs) mask =
          some (PNP.WilliamsACC0Bridge.evalNatPoly n coeffs mask)) ∧
      (∀ n : Nat, PNP.WilliamsACC0Bridge.fastZetaNatAddCount n < 2 ^ n * 2 ^ n)) ∧
    (∀ (O : BooleanOracle) (m : Nat) (b : Fin (m + 1) → Bool),
      O (m + 1) b = true → ¬ IsAffineOracle (boolOracleAsAlg O)) :=
  ⟨PNP.NaturalProofsBarrier.compileTableauWord_non_extensional,
    whiteboxIdCirc_non_extensional,
    bitDecompOracle_not_isAffine,
    ⟨PNP.WilliamsACC0Bridge.fastZetaNat_spec, PNP.WilliamsACC0Bridge.fastZetaNat_addCount_lt_naive⟩,
    fun O m b hb => boolOracleAsAlg_not_isAffineOracle O ⟨m, b, hb⟩⟩

/-- **Unified Six-Barriers Synthesis (`affine_relativization_six_barriers_synthesis`):**
Unifies all six formal complexity barriers in one self-contained theorem:
1. **Prior Five Barriers (`five_barriers_p_vs_np_and_vp_synthesis`):** BGS Relativization, Razborov–Rudich
   Boolean Natural Proofs, Asymmetric Algebrization, Bounded-Arithmetic Unprovability, Depth-3 `TC⁰`
   Natural Proofs + Evasion, Algebraic Rank Lower Bounds, and Algebraic Natural Proofs (with Win–Win
   Dichotomy, ZMod Coefficient Density, and Sparse Evasion);
2. **Machine-Grounded Three-Barriers Synthesis (`machine_three_barriers_grand_synthesis`):**
   Fixed-prime clocked `AlgOracleMachine` & `AlgOracleCircuit` realizations of BGS, Natural Proofs, and
   Aaronson–Wigderson algebrization;
3. **Symmetric Affine Relativization Framework (`affine_relativization_subsumes_bgs_and_aw`):**
   Exact subsumption of both classical BGS relativization and asymmetric AW algebrization under single-oracle
   `AffineOracles`, plus affine-substitution invariance (`affineExt_comp_affineMap`);
4. **Theorem 1 — Positive Symmetric Affine `Sumcheck` / `IP^A`:**
   For every `A` with `IsAffineOracle A`, affine lines have degree `≤ m`, and `sumcheckVerifierMachine`
   decides `sumcheckCountLang (extractBoolOracle A)` in `InSymIP A` with completeness `1` and soundness
   `< 2 ^ (-n)` querying only `A`;
5. **Theorem 2 — Symmetric Affine Collapse (`NP^A = P^A` and `coNP^A = P^A`):**
   For explicit `symCollapseOracle` (`IsAffineOracle`);
6. **Theorem 3 — Dual Symmetric Separations Over One Single Oracle (`symSepOracle`):**
   `NP^{symSepOracle} ⊄ P^{symSepOracle}/poly`, `NP^{symSepOracle} ≠ P^{symSepOracle}`, and
   `coNP^{symSepOracle} ⊄ NP^{symSepOracle}` against the **exact same affine oracle**;
7. **Theorem 4 — Non-Affine White-Box Evasion:**
   Tableau compilation syntax sensitivity, `bitDecompOracle` non-affineness, and `fastZetaNat`
   bit-decomposition outside affine-oracle invariance. -/
theorem affine_relativization_six_barriers_synthesis :
    -- (1) Prior Five-Barriers Synthesis (BGS, Natural Proofs, AW Algebrization,
    -- Bounded Arithmetic, Depth-3 TC0, Algebraic Rank LBs, & Algebraic Natural Proofs)
    (PNP.RazborovUnprovability.BoundedArithmeticBarrier ∧
      (∀ (F : Type) [Field F],
        (∀ (k : Nat) (C : PNP.AlgebraicNaturalProofsCore.SetMultilinearCirc F k),
          C.toMvPoly = PNP.AlgebraicNaturalProofsCore.diagProdPoly k F → 2 ^ k ≤ C.size) ∧
        (∀ (k : Nat) (C : PNP.AlgebraicNaturalProofsCore.Depth3SPS F (2 * (8 * k))),
          C.HasProdDegreeBound (2 * k) →
          C.toMvPoly = PNP.AlgebraicNaturalProofsCore.blockInnerProdPoly k F → 2 ^ k ≤ C.size))) ∧
    -- (2) Machine-Grounded Three-Barriers Synthesis + Subsumption + Affine Substitution Closure
    (((∀ L : List Bool → Bool,
          InAlgNP collapseOracle L ↔ InAlgP (boolOracleAsAlg collapseOracle) L) ∧
        (InAlgNP neqSepOracle (lNeqLang neqSepOracle) ∧
          ¬ InAlgP (mleExtFixed neqSepOracle) (lNeqLang neqSepOracle))) ∧
      (∀ (A : AlgOracle) (L : List Bool → Bool), IsAffineOracle A →
        (InAlgP (boolOracleAsAlg (extractBoolOracle A)) L → InSymP A L) ∧
        (InAlgNP (extractBoolOracle A) L → InSymNP A L) ∧
        (InAlgCoNP (extractBoolOracle A) L → InSymCoNP A L) ∧
        (InAlgPPoly (boolOracleAsAlg (extractBoolOracle A)) L → InSymPPoly A L)) ∧
      (∀ (A : AlgOracle) {k m : Nat} (M : AffineMap (algPrime m) k m),
        IsAffineOracle A →
          ∃ Q : PolyTower (algPrime m) k,
            Q.totalDeg ≤ m ∧ ∀ y : Fin k → ZMod (algPrime m), Q.eval y = A m (M.apply y))) ∧
    -- (3) Theorem 1: Symmetric Affine Sumcheck / IP for EVERY affine oracle A
    (∀ A : AlgOracle, IsAffineOracle A →
      InSymIP A (sumcheckCountLang (extractBoolOracle A)) ∧
      (∀ (n : Nat) (r : Fin n → ZMod (algPrime n)),
        let O := extractBoolOracle A
        let x := unary n ++ unary (boolSupportCount n (O n))
        let T := 30 * (x.length + n + 2) ^ 1
        (runAlgMachineSteps sumcheckVerifierMachine A T
          (initAlgState x [] (encodeSumcheckWork
            (honestSumcheckProver (algPrime n) (A n)) r))).halted = some true) ∧
      (∀ (n c : Nat) (P : SumcheckProver (algPrime n) n),
        let O := extractBoolOracle A
        c ≠ boolSupportCount n (O n) →
        let x := unary n ++ unary c
        let T := 30 * (x.length + n + 2) ^ 1
        let cnt := ((allFieldPoints (algPrime n) n).filter fun r =>
          (runAlgMachineSteps sumcheckVerifierMachine A T
            (initAlgState x [] (encodeSumcheckWork P r))).halted == some true).length
        cnt ≤ n * (algPrime n) ^ (n - 1) ∧ 2 ^ n * cnt < (algPrime n) ^ n)) ∧
    -- (4) Theorem 2: Symmetric Affine Collapse NP^A = P^A and coNP^A = P^A
    (∃ A : AlgOracle,
      IsAffineOracle A ∧
      (∀ L : List Bool → Bool, InSymNP A L ↔ InSymP A L) ∧
      (∀ L : List Bool → Bool, InSymCoNP A L ↔ InSymP A L) ∧
      (∀ L : List Bool → Bool, InSymNP A L → InSymPPoly A L)) ∧
    -- (5) Theorem 3: Dual Symmetric Affine Separations Over ONE Single Affine Oracle
    (∃ A : AlgOracle,
      IsAffineOracle A ∧
      InSymNP A (lDisjLang (extractBoolOracle A)) ∧
      ¬ InSymPPoly A (lDisjLang (extractBoolOracle A)) ∧
      ¬ InSymP A (lDisjLang (extractBoolOracle A)) ∧
      InSymCoNP A (lDisjCompLang (extractBoolOracle A)) ∧
      ¬ InSymNP A (lDisjCompLang (extractBoolOracle A))) ∧
    -- (6) Theorem 4: Non-Affine White-Box Evasion (Tableau, bitGate, fastZetaNat, Boolean)
    ((∃ p₁ p₂ : PNP.BinaryMachine.Program,
        (∀ (x : PNP.OracleCircuit.Word) (m T : Nat) (w : PNP.OracleCircuit.Word), w.length = m →
          PNP.BinaryMachine.evaluate p₁ (x ++ w) T = PNP.BinaryMachine.evaluate p₂ (x ++ w) T) ∧
        (∀ m : Nat, 1 ≤ m → ∀ T : Nat,
          ∃ w : PNP.OracleCircuit.Word, w.length = m ∧
            PNP.BinaryMachine.evaluate p₁ w T = some true) ∧
        (∀ (x : PNP.OracleCircuit.Word) (m T : Nat),
          PNP.SATCertificate.compileTableauWord p₁ x m T ≠
            PNP.SATCertificate.compileTableauWord p₂ x m T)) ∧
      ¬ IsAffineOracle bitDecompOracle ∧
      (∀ (n : Nat) (coeffs : List Nat) (mask : Nat),
        mask < 2 ^ n →
        getElem? (PNP.WilliamsACC0Bridge.fastZetaNat n coeffs) mask =
          some (PNP.WilliamsACC0Bridge.evalNatPoly n coeffs mask)) ∧
      (∀ (O : BooleanOracle) (m : Nat) (b : Fin (m + 1) → Bool),
        O (m + 1) b = true → ¬ IsAffineOracle (boolOracleAsAlg O))) := by
  have h5 := PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis
  have hm := machine_three_barriers_grand_synthesis
  have hsub := affine_relativization_subsumes_bgs_and_aw
  have hev := non_affine_whitebox_evades_affine_relativization
  refine ⟨⟨h5.1.2.2.2, h5.2.2.1⟩,
    ⟨⟨hm.2.2.1.1.1, hm.2.2.1.2.2.2.1⟩, hsub.2.1, fun A _ _ M hA => affineExt_comp_affineMap hA M⟩,
    fun A hA => ?_, exists_affine_oracle_np_eq_p, ⟨symSepOracle, exists_affine_oracle_conp_not_in_np⟩,
    ⟨hev.1, hev.2.2.1, hev.2.2.2.1.1, hev.2.2.2.2⟩⟩
  have hsc := sumcheck_holds_for_all_affine_oracles A hA
  exact ⟨hsc.2.2.2.1, hsc.2.1, hsc.2.2.1⟩

end PNP.AffineRelativizationBarrier
