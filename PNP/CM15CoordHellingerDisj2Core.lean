/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CM15PlantingAndPICDirectSumCore

/-!
# Coordinator Hellinger Lemmas & `Disj_{2,k}` Partial Information Complexity (`CM15`, Core 2)
Mechanizes the private-coin coordinator star-rectangle factorization, Hellinger cut-and-paste
(`Lemma 16`), Pythagorean (`Lemma 17`), two-factor local-view diagonal (`Lemma 18`), interventional
global-to-local equality (`Lemma 19`), Bayes `Claim 20`, and exact `Theorem 12`
`PIC_{ζ_2}(Π) ≥ ((k - 1) / 192) (1 - 2δ)^2` of Arkadev Chattopadhyay and Sagnik Mukhopadhyay,
*"Tribes Is Hard in the Message Passing Model"*, *STACS 2015* (LIPIcs Vol. 30, pp. 224–237,
`https://doi.org/10.4230/LIPIcs.STACS.2015.224`) and `arXiv:1602.06079v1`
(`https://doi.org/10.48550/arXiv.1602.06079`), together with machine-checked refutations and repairs
for `[CM15-E1]`, `[CM15-E2]`, `[CM15-E3]`, and `[CM15-E6]`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.CM15CoordHellingerDisj2Core

open scoped BigOperators
open PNP.IK10MomentMethodChernoffCore PNP.KLNRSLDPtoSQEquivalenceCore PNP.Dinur23HellingerAndMissingElementCore
open PNP.KPW21MostlyDisjDirectSumCore PNP.CM15PlantingAndPICDirectSumCore

/-! ## Section 1: `Disj_{2,k}` Basis Inputs, Hellinger Triangle-CS, & Star Rectangle Factorization -/
/-- All-ones column `ē : Fin k → Bool`. -/
def allOnesCol (k : Nat) : Fin k → Bool := fun _ => true
/-- Single-zero column `ē_j : Fin k → Bool` (`false` only at `j`). -/
def zeroAtCol {k : Nat} (j : Fin k) : Fin k → Bool := fun p => decide (p ≠ j)
/-- Double-zero column `ē_{i,j} : Fin k → Bool` (`false` only at `i` and `j`). -/
def zeroAtTwoCol {k : Nat} (i j : Fin k) : Fin k → Bool := fun p => decide (p ≠ i ∧ p ≠ j)
/-- Complementary column index `1 - w` in `Fin 2`. -/
def otherCol (w : Fin 2) : Fin 2 := if w = 0 then 1 else 0
/-- `otherCol w` is distinct from `w`. -/
theorem otherCol_ne (w : Fin 2) : otherCol w ≠ w := by fin_cases w <;> decide
/-- Dichotomy in `Fin 2`: every `r : Fin 2` equals `w` or `otherCol w`. -/
theorem eq_or_eq_otherCol (w r : Fin 2) : r = w ∨ r = otherCol w := by fin_cases w <;> fin_cases r <;> decide
/-- Assemble a `Disj_{2,k}` input matrix from columns `c₀` and `c₁`. -/
def twoColInput {k : Nat} (c₀ c₁ : Fin k → Bool) : Fin k → Fin 2 → Bool := fun p r => if r = 0 then c₀ p else c₁ p
/-- Assemble a `Disj_{2,k}` input with column `w` planted to `1^k` and column `otherCol w` equal to `c`. -/
def plantedColInput {k : Nat} (w : Fin 2) (c : Fin k → Bool) : Fin k → Fin 2 → Bool :=
  fun p r => if r = w then true else c p
/-- Exact `cm15Disj k 2` evaluations on `(ē_{i,j}, ē)`, `(ē, ē_{i,j})`, `(ē_i, ē_j)`, and `(ē_j, ē_i)`. -/
theorem cm15Disj2_basis_evals {k : Nat} (i j : Fin k) :
    cm15Disj k 2 (twoColInput (zeroAtTwoCol i j) (allOnesCol k)) = true ∧
    cm15Disj k 2 (twoColInput (allOnesCol k) (zeroAtTwoCol i j)) = true ∧
    cm15Disj k 2 (twoColInput (zeroAtCol i) (zeroAtCol j)) = false ∧
    cm15Disj k 2 (twoColInput (zeroAtCol j) (zeroAtCol i)) = false := by
  refine ⟨cm15Disj_eq_true_of_planted_col _ 1 (fun _ => by simp [twoColInput, allOnesCol]),
    cm15Disj_eq_true_of_planted_col _ 0 (fun _ => by simp [twoColInput, allOnesCol]), ?_, ?_⟩
  · rw [Bool.eq_false_iff]; intro h; obtain ⟨r, hr⟩ := (cm15Disj_eq_true_iff k 2 _).mp h
    fin_cases r <;> [have := hr i; have := hr j] <;> simp [twoColInput, zeroAtCol] at this
  · rw [Bool.eq_false_iff]; intro h; obtain ⟨r, hr⟩ := (cm15Disj_eq_true_iff k 2 _).mp h
    fin_cases r <;> [have := hr j; have := hr i] <;> simp [twoColInput, zeroAtCol] at this
private theorem two_mul_sqrt_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * (Real.sqrt a * Real.sqrt b) ≤ a + b := by
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb]
/-- Quadratic Hellinger triangle-Cauchy-Schwarz inequality `h²(P, R) ≤ 2 (h²(P, Q) + h²(Q, R))`. -/
theorem hellingerSq_le_two_add {Ω : Type*} [Fintype Ω] (P Q R : ProbDist Ω) :
    hellingerSq P R ≤ 2 * (hellingerSq P Q + hellingerSq Q R) := by
  unfold hellingerSq
  have hsum : ∑ ω : Ω, (Real.sqrt (P.p ω) - Real.sqrt (R.p ω)) ^ 2 ≤
      2 * (∑ ω : Ω, (Real.sqrt (P.p ω) - Real.sqrt (Q.p ω)) ^ 2 +
           ∑ ω : Ω, (Real.sqrt (Q.p ω) - Real.sqrt (R.p ω)) ^ 2) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_le_sum fun ω _ => by
      nlinarith [sq_nonneg ((Real.sqrt (P.p ω) - Real.sqrt (Q.p ω)) - (Real.sqrt (Q.p ω) - Real.sqrt (R.p ω)))]
  linarith
/-- Total variation separation from worst-case error `δ`: `1 - 2δ ≤ TV(P, Q)` whenever `b₁ ≠ b₂`. -/
theorem tvDist_ge_one_sub_two_err {β : Type*} [Fintype β] [DecidableEq β] (P Q : ProbDist β)
    {b₁ b₂ : β} (hne : b₁ ≠ b₂) {δ : ℝ} (hP : probEvent P (fun y => y ≠ b₁) ≤ δ)
    (hQ : probEvent Q (fun y => y ≠ b₂) ≤ δ) : 1 - 2 * δ ≤ tvDist P Q := by
  have hcomp : ∀ (D : ProbDist β) (b : β), D.p b + probEvent D (fun y => y ≠ b) = 1 := fun D b => by
    unfold probEvent; dsimp only
    rw [show (∑ y : β, if y ≠ b then D.p y else 0) = ∑ y ∈ Finset.univ.erase b, D.p y by
        rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext y; simp) fun _ _ => rfl,
      add_comm, Finset.sum_erase_add Finset.univ (fun y => D.p y) (Finset.mem_univ b)]; exact D.sum_one
  have hpt : ∀ (D : ProbDist β) {a b : β}, a ≠ b → D.p a ≤ probEvent D (fun y => y ≠ b) := fun D a b hab => by
    unfold probEvent; dsimp only
    simpa [hab] using Finset.single_le_sum (f := fun y : β => if y ≠ b then D.p y else 0)
      (fun y _ => by split_ifs <;> [exact D.nonneg y; exact le_rfl]) (Finset.mem_univ a)
  have hpair : |P.p b₁ - Q.p b₁| + |P.p b₂ - Q.p b₂| ≤ ∑ y : β, |P.p y - Q.p y| := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun y : β => |P.p y - Q.p y|)
      (Finset.subset_univ ({b₁, b₂} : Finset β)) fun _ _ _ => abs_nonneg _
    rwa [Finset.sum_pair hne] at hle
  unfold tvDist
  linarith [hcomp P b₁, hcomp Q b₂, hP, hQ, (hpt Q hne).trans hQ, (hpt P hne.symm).trans hP,
    le_abs_self (P.p b₁ - Q.p b₁), neg_le_abs (P.p b₂ - Q.p b₂)]

section StarRect
variable {k R : Nat} {α β : Type}
/-- Compatibility relation between a coordinator command and the realized round event. -/
def coordCmdMatches {k : Nat} : CoordCmd k → RoundEvent k → Prop
  | .halt, .silent => True | .sendTo p b, .sentTo p' b' => p = p' ∧ b = b'
  | .askFrom p, .askedFrom p' _ => p = p' | _, _ => False
/-- Coordinator consistency predicate: coin `r₀` generates header `h` and every coordinator command in `τ`. -/
def coordAgrees (prot : CoordPrivProto k R α β) (h : ∀ i, prot.Hdr i) (τ : Fin R → RoundEvent k)
    (r₀ : prot.PrivCoord) : Prop :=
  prot.initHdr r₀ = h ∧
    ∀ t : Fin R, coordCmdMatches (prot.coordStep t r₀ (fun s : Fin t => τ ⟨s.1, lt_trans s.2 t.2⟩)) (τ t)
/-- Recursive local-view consistency predicate for a single processor strategy `f` after prefix `seen`. -/
def playerAgreesAux (f : List (Bool × Bool) → Bool) (seen : List (Bool × Bool)) : List (Bool × Bool) → Prop
  | [] => True | (false, b) :: rest => playerAgreesAux f (seen ++ [(false, b)]) rest
  | (true, b) :: rest => f seen = b ∧ playerAgreesAux f (seen ++ [(true, b)]) rest
/-- Append law for `playerAgreesAux`. -/
theorem playerAgreesAux_append (f : List (Bool × Bool) → Bool) (seen v₁ v₂ : List (Bool × Bool)) :
    playerAgreesAux f seen (v₁ ++ v₂) ↔ playerAgreesAux f seen v₁ ∧ playerAgreesAux f (seen ++ v₁) v₂ := by
  induction v₁ generalizing seen with
  | nil => simp [playerAgreesAux]
  | cons hd tl ih =>
      rcases hd with ⟨d, b⟩; have hcat : seen ++ (d, b) :: tl = (seen ++ [(d, b)]) ++ tl := by simp
      cases d
      · simpa only [List.cons_append, playerAgreesAux, hcat] using ih (seen ++ [(false, b)])
      · simpa only [List.cons_append, playerAgreesAux, hcat, and_assoc] using
          and_congr_right fun _ => ih (seen ++ [(true, b)])
/-- Processor `i`'s local-view consistency predicate on `(x_i, h_i, v_i, r_i)`. -/
def playerAgrees (prot : CoordPrivProto k R α β) (i : Fin k) (x_i : α) (h_i : prot.Hdr i)
    (v_i : LocalView R) (r_i : prot.PrivCoin i) : Prop :=
  playerAgreesAux (prot.playerStep i x_i r_i h_i) [] v_i.1
/-- Deterministic star-rectangle characterization of `evalFullTranscript x r₀ r = (h, τ)`. -/
theorem evalFullTranscript_eq_iff (prot : CoordPrivProto k R α β) (x : Fin k → α)
    (r₀ : prot.PrivCoord) (r : ∀ i, prot.PrivCoin i) (h : ∀ i, prot.Hdr i) (τ : Fin R → RoundEvent k) :
    prot.evalFullTranscript x r₀ r = (h, τ) ↔
      coordAgrees prot h τ r₀ ∧ ∀ i : Fin k, playerAgrees prot i (x i) (h i) (projView i τ) (r i) := by
  have hmain : ∀ (m : Nat) (hm : m ≤ R),
      (prot.initHdr r₀ = h ∧ prot.evalPrefix x r₀ r m hm = fun s : Fin m => τ ⟨s.1, lt_of_lt_of_le s.2 hm⟩) ↔
      (prot.initHdr r₀ = h ∧
        (∀ t : Fin m, coordCmdMatches (prot.coordStep ⟨t.1, lt_of_lt_of_le t.2 hm⟩ r₀
            (fun s : Fin t.1 => τ ⟨s.1, lt_of_lt_of_le (lt_trans s.2 t.2) hm⟩))
            (τ ⟨t.1, lt_of_lt_of_le t.2 hm⟩)) ∧
        (∀ i : Fin k, playerAgreesAux (prot.playerStep i (x i) (r i) (h i)) []
          (rawProjView i (fun s : Fin m => τ ⟨s.1, lt_of_lt_of_le s.2 hm⟩)))) := by
    intro m; induction m with
    | zero =>
        intro _; exact and_congr_right fun _ =>
          ⟨fun _ => ⟨fun t => Fin.elim0 t, fun _ => trivial⟩, fun _ => funext fun s => Fin.elim0 s⟩
    | succ m ihm =>
        intro hm; have hm' : m ≤ R := Nat.le_of_succ_le hm
        let pref : Fin m → RoundEvent k := fun s => τ ⟨s.1, lt_of_lt_of_le s.2 hm'⟩
        let lastEv : RoundEvent k := τ ⟨m, hm⟩
        have hsnoc : (fun s : Fin (m + 1) => τ ⟨s.1, lt_of_lt_of_le s.2 hm⟩) =
            Fin.snoc (α := fun _ => RoundEvent k) pref lastEv := funext fun s =>
          Fin.lastCases (by simp [lastEv, Fin.snoc_last (α := fun _ => RoundEvent k)])
            (fun j => by simp [pref, Fin.snoc_castSucc (α := fun _ => RoundEvent k)]) s
        have hstep_eq : prot.evalPrefix x r₀ r (m + 1) hm = Fin.snoc (α := fun _ => RoundEvent k) pref lastEv ↔
            prot.evalPrefix x r₀ r m hm' = pref ∧ prot.stepEvent x r₀ r ⟨m, hm⟩ pref = lastEv := by
          change Fin.snoc (α := fun _ => RoundEvent k) (prot.evalPrefix x r₀ r m hm')
              (prot.stepEvent x r₀ r ⟨m, hm⟩ (prot.evalPrefix x r₀ r m hm')) = _ ↔ _
          refine ⟨fun heq => ?_, fun ⟨hp, hl⟩ => by rw [hp, hl]⟩
          have hp : prot.evalPrefix x r₀ r m hm' = pref := funext fun j => by
            simpa [Fin.snoc_castSucc (α := fun _ => RoundEvent k)] using congrFun heq j.castSucc
          exact ⟨hp, hp ▸ (by simpa [Fin.snoc_last (α := fun _ => RoundEvent k)] using congrFun heq (Fin.last m))⟩
        rw [hsnoc, hstep_eq]; constructor
        · rintro ⟨hh, hp, hl⟩; obtain ⟨_, hcm, hpm⟩ := (ihm hm').mp ⟨hh, hp⟩; refine ⟨hh, ?_, ?_⟩
          · intro t; refine Fin.lastCases ?_ (fun j => hcm j) t; dsimp only [CoordPrivProto.stepEvent] at hl
            exact (by cases hcmd : prot.coordStep ⟨m, hm⟩ r₀ pref <;> rw [hcmd] at hl <;> simp [← hl, coordCmdMatches] :
              coordCmdMatches (prot.coordStep ⟨m, hm⟩ r₀ pref) lastEv)
          · intro i; rw [rawProjView_snoc, playerAgreesAux_append]; refine ⟨hpm i, ?_⟩
            dsimp only [CoordPrivProto.stepEvent] at hl
            cases hcmd : prot.coordStep ⟨m, hm⟩ r₀ pref with
            | halt => rw [hcmd] at hl; simp [← hl, eventViewPiece, playerAgreesAux]
            | sendTo p b => rw [hcmd] at hl; simp only [← hl, eventViewPiece]; split_ifs <;> simp [playerAgreesAux]
            | askFrom p =>
                rw [hcmd] at hl; simp only [← hl, eventViewPiece]
                split_ifs with hpi; · subst hpi; simp [playerAgreesAux, hh]
                · simp [playerAgreesAux]
        · rintro ⟨hh, hcm, hpm⟩
          refine ⟨hh, ((ihm hm').mpr ⟨hh, fun j => hcm j.castSucc, fun i =>
            ((playerAgreesAux_append _ _ _ _).mp (by simpa [rawProjView_snoc] using hpm i)).1⟩).2, ?_⟩
          have hlast : coordCmdMatches (prot.coordStep ⟨m, hm⟩ r₀ pref) lastEv := by
            simpa only [Fin.val_last] using hcm (Fin.last m)
          dsimp only [CoordPrivProto.stepEvent]; cases hcmd : prot.coordStep ⟨m, hm⟩ r₀ pref with
          | halt => rw [hcmd] at hlast; cases hev : lastEv with
              | silent => rfl | sentTo _ _ | askedFrom _ _ => rw [hev] at hlast; exact False.elim hlast
          | sendTo p b => rw [hcmd] at hlast; cases hev : lastEv with
              | silent | askedFrom _ _ => rw [hev] at hlast; exact False.elim hlast
              | sentTo p' b' => rw [hev] at hlast; rcases hlast with ⟨rfl, rfl⟩; rfl
          | askFrom p => rw [hcmd] at hlast; cases hev : lastEv with
              | silent | sentTo _ _ => rw [hev] at hlast; exact False.elim hlast
              | askedFrom p' b' =>
                  rw [hev] at hlast; dsimp only [coordCmdMatches] at hlast; subst hlast
                  have hpi := ((playerAgreesAux_append _ _ _ _).mp (by simpa [rawProjView_snoc] using hpm p)).2
                  simp only [hev, eventViewPiece, ↓reduceIte, playerAgreesAux, List.nil_append] at hpi
                  rw [hh]; exact congrArg (RoundEvent.askedFrom p) hpi.1
  have hR := hmain R le_rfl
  rw [show (fun s : Fin R => τ ⟨s.1, lt_of_lt_of_le s.2 le_rfl⟩) = τ from funext fun _ => rfl] at hR
  simpa only [CoordPrivProto.evalFullTranscript, CoordPrivProto.evalTranscript, Prod.ext_iff, coordAgrees,
    playerAgrees, projView, and_assoc] using hR
/-- Coordinator probability factor `coordProb prot (h, τ) = Pr_{r₀}[coordAgrees h τ r₀]`. -/
noncomputable def coordProb (prot : CoordPrivProto k R α β) (hτ : (∀ i, prot.Hdr i) × (Fin R → RoundEvent k)) : ℝ :=
  ∑ r₀ : prot.PrivCoord, @ite ℝ (coordAgrees prot hτ.1 hτ.2 r₀) (Classical.propDecidable _) (prot.coordCoinDist.p r₀) 0
/-- Nonnegativity of `coordProb`. -/
theorem coordProb_nonneg (prot : CoordPrivProto k R α β) (hτ : (∀ i, prot.Hdr i) × (Fin R → RoundEvent k)) :
    0 ≤ coordProb prot hτ :=
  Finset.sum_nonneg fun r₀ _ => by split_ifs <;> [exact prot.coordCoinDist.nonneg r₀; exact le_rfl]
/-- Processor `i`'s local-view probability factor `playerViewProb prot i x_i (h_i, v_i)`. -/
noncomputable def playerViewProb (prot : CoordPrivProto k R α β) (i : Fin k) (x_i : α)
    (v_i : prot.Hdr i × LocalView R) : ℝ :=
  ∑ r_i : prot.PrivCoin i,
    @ite ℝ (playerAgrees prot i x_i v_i.1 v_i.2 r_i) (Classical.propDecidable _) ((prot.coinDist i).p r_i) 0
/-- Nonnegativity of `playerViewProb`. -/
theorem playerViewProb_nonneg (prot : CoordPrivProto k R α β) (i : Fin k) (x_i : α)
    (v_i : prot.Hdr i × LocalView R) : 0 ≤ playerViewProb prot i x_i v_i :=
  Finset.sum_nonneg fun r_i _ => by split_ifs <;> [exact (prot.coinDist i).nonneg r_i; exact le_rfl]
private theorem coord_player_prod_sum (prot : CoordPrivProto k R α β) (x : Fin k → α)
    (hτ : (∀ i, prot.Hdr i) × (Fin R → RoundEvent k)) (Q : prot.PrivCoord → Prop) :
    (∑ r₀ : prot.PrivCoord, ∑ r : ∀ i, prot.PrivCoin i,
        @ite ℝ (prot.evalFullTranscript x r₀ r = hτ ∧ Q r₀) (Classical.propDecidable _)
          (prot.allCoinsDist.p (r₀, r)) 0) =
      (∑ r₀ : prot.PrivCoord, @ite ℝ (coordAgrees prot hτ.1 hτ.2 r₀ ∧ Q r₀) (Classical.propDecidable _)
          (prot.coordCoinDist.p r₀) 0) *
      ∏ i : Fin k, playerViewProb prot i (x i) (hτ.1 i, projView i hτ.2) := by
  classical
  unfold playerViewProb CoordPrivProto.allCoinsDist prodProbDist piProbDist; dsimp only
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r₀ _ => ?_
  rw [Fintype.prod_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hboth : prot.evalFullTranscript x r₀ r = hτ ∧ Q r₀
  · obtain ⟨hc, hp⟩ := (evalFullTranscript_eq_iff prot x r₀ r hτ.1 hτ.2).mp hboth.1
    simp only [hboth, hc, hboth.2, and_self, ↓reduceIte]
    exact congrArg (prot.coordCoinDist.p r₀ * ·) (Finset.prod_congr rfl fun i _ => by simp [hp i])
  · simp only [hboth, ↓reduceIte]
    by_cases hc : coordAgrees prot hτ.1 hτ.2 r₀ ∧ Q r₀
    · simp only [hc, ↓reduceIte]
      have hnot : ¬ ∀ i : Fin k, playerAgrees prot i (x i) (hτ.1 i) (projView i hτ.2) (r i) :=
        fun hall => hboth ⟨(evalFullTranscript_eq_iff prot x r₀ r hτ.1 hτ.2).mpr ⟨hc.1, hall⟩, hc.2⟩
      push Not at hnot; obtain ⟨i₀, hi₀⟩ := hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]), mul_zero]
    · simp [hc]
/-- Private-coin coordinator star rectangle factorization (`coordPrivProto_rect`). -/
theorem coordPrivProto_rect (prot : CoordPrivProto k R α β) (x : Fin k → α)
    (hτ : (∀ i, prot.Hdr i) × (Fin R → RoundEvent k)) :
    (prot.transcriptDist x).p hτ =
      coordProb prot hτ * ∏ i : Fin k, playerViewProb prot i (x i) (hτ.1 i, projView i hτ.2) := by
  classical
  unfold CoordPrivProto.transcriptDist mapProbDist coordProb; dsimp only; rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun r₀ _ => Finset.sum_congr rfl fun r _ => by
    by_cases he : prot.evalFullTranscript x r₀ r = hτ <;> simp [he]).trans
    ((coord_player_prod_sum prot x hτ (fun _ => True)).trans (congrArg (· * _) (Finset.sum_congr rfl fun r₀ _ => by
      by_cases hc : coordAgrees prot hτ.1 hτ.2 r₀ <;> simp [hc])))
/-- Input-independent coordinator posterior output kernel mapping full transcript `(h, τ)` to `ProbDist β`. -/
noncomputable def coordPostOutKernel [Fintype β] [DecidableEq β] (prot : CoordPrivProto k R α β)
    (hτ : (∀ i, prot.Hdr i) × (Fin R → RoundEvent k)) : ProbDist β := by
  classical
  exact if hpos : 0 < coordProb prot hτ then
    { p := fun y => (∑ r₀ : prot.PrivCoord,
        if coordAgrees prot hτ.1 hτ.2 r₀ ∧ prot.output r₀ hτ.2 = y then prot.coordCoinDist.p r₀ else 0) /
        coordProb prot hτ
      nonneg := fun y => div_nonneg (Finset.sum_nonneg fun r₀ _ => by
        split_ifs <;> [exact prot.coordCoinDist.nonneg r₀; exact le_rfl]) hpos.le
      sum_one := by
        rw [← Finset.sum_div, Finset.sum_comm, show ∑ r₀, ∑ y,
            (if coordAgrees prot hτ.1 hτ.2 r₀ ∧ prot.output r₀ hτ.2 = y then prot.coordCoinDist.p r₀ else 0) =
            coordProb prot hτ from Finset.sum_congr rfl fun r₀ _ => by
              by_cases hc : coordAgrees prot hτ.1 hτ.2 r₀
              · simp only [hc, true_and, ↓reduceIte]
                rw [Finset.sum_eq_single (prot.output r₀ hτ.2) (fun _ _ hne => by simp [Ne.symm hne])
                  (fun h => absurd (Finset.mem_univ _) h)]; simp
              · simp [hc], div_self hpos.ne'] }
  else mapProbDist (fun r₀ => prot.output r₀ hτ.2) prot.coordCoinDist
/-- Input-independent output factorization: `prot.outDist x` is a post-processing of `prot.transcriptDist x`. -/
theorem outDist_eq_bind_transcriptDist [Fintype β] [DecidableEq β] (prot : CoordPrivProto k R α β) (x : Fin k → α) :
    prot.outDist x = bindProbDist (prot.transcriptDist x) (coordPostOutKernel prot) := by
  classical
  ext y; unfold bindProbDist; dsimp only
  have hterm : ∀ hτ : (∀ i, prot.Hdr i) × (Fin R → RoundEvent k),
      (prot.transcriptDist x).p hτ * (coordPostOutKernel prot hτ).p y =
      ∑ r₀ : prot.PrivCoord, ∑ r : ∀ i, prot.PrivCoin i,
        @ite ℝ (prot.evalFullTranscript x r₀ r = hτ ∧ prot.output r₀ hτ.2 = y) (Classical.propDecidable _)
          (prot.allCoinsDist.p (r₀, r)) 0 := fun hτ => by
    rw [coordPrivProto_rect]; by_cases hpos : 0 < coordProb prot hτ
    · unfold coordPostOutKernel; simp only [hpos, ↓reduceDIte]
      rw [show coordProb prot hτ * (∏ i, playerViewProb prot i (x i) (hτ.1 i, projView i hτ.2)) *
          ((∑ r₀, if coordAgrees prot hτ.1 hτ.2 r₀ ∧ prot.output r₀ hτ.2 = y then prot.coordCoinDist.p r₀ else 0) /
            coordProb prot hτ) =
          (∑ r₀, @ite ℝ (coordAgrees prot hτ.1 hτ.2 r₀ ∧ prot.output r₀ hτ.2 = y) (Classical.propDecidable _)
              (prot.coordCoinDist.p r₀) 0) * ∏ i, playerViewProb prot i (x i) (hτ.1 i, projView i hτ.2) by
        field_simp [hpos.ne']; congr 1; exact Finset.sum_congr rfl fun r₀ _ => by
          by_cases hc : coordAgrees prot hτ.1 hτ.2 r₀ ∧ prot.output r₀ hτ.2 = y <;> simp [hc]]
      exact (coord_player_prod_sum prot x hτ (fun r₀ => prot.output r₀ hτ.2 = y)).symm
    · have hc0 : coordProb prot hτ = 0 := le_antisymm (le_of_not_gt hpos) (coordProb_nonneg prot hτ)
      rw [hc0, zero_mul, zero_mul]; symm
      refine Finset.sum_eq_zero fun r₀ _ => Finset.sum_eq_zero fun r _ => ?_; split_ifs with hboth
      · have hr0 : prot.coordCoinDist.p r₀ = 0 := le_antisymm ((by
          unfold coordProb; simpa [((evalFullTranscript_eq_iff prot x r₀ r hτ.1 hτ.2).mp hboth.1).1] using
            Finset.single_le_sum (f := fun r₀' => if coordAgrees prot hτ.1 hτ.2 r₀' then prot.coordCoinDist.p r₀'
              else 0) (fun r₀' _ => by split_ifs <;> [exact prot.coordCoinDist.nonneg r₀'; exact le_rfl])
              (Finset.mem_univ r₀) : prot.coordCoinDist.p r₀ ≤ coordProb prot hτ).trans_eq hc0)
          (prot.coordCoinDist.nonneg r₀)
        unfold CoordPrivProto.allCoinsDist prodProbDist; dsimp only; rw [hr0, zero_mul]
      · rfl
  simp_rw [hterm]; rw [Finset.sum_comm, show (∑ r₀ : prot.PrivCoord, ∑ hτ : (∀ i, prot.Hdr i) × (Fin R → RoundEvent k),
      ∑ r : ∀ i, prot.PrivCoin i, @ite ℝ (prot.evalFullTranscript x r₀ r = hτ ∧ prot.output r₀ hτ.2 = y)
        (Classical.propDecidable _) (prot.allCoinsDist.p (r₀, r)) 0) =
      ∑ r₀ : prot.PrivCoord, ∑ r : ∀ i, prot.PrivCoin i,
        if prot.evalOut x r₀ r = y then prot.allCoinsDist.p (r₀, r) else 0 from
    Finset.sum_congr rfl fun r₀ _ => by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single (prot.evalFullTranscript x r₀ r) (fun _ _ hne => by simp [Ne.symm hne])
        (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hy : prot.output r₀ (prot.evalTranscript x r₀ r) = y <;>
        simp [hy, CoordPrivProto.evalFullTranscript, CoordPrivProto.evalOut]]
  unfold CoordPrivProto.outDist mapProbDist; dsimp only; rw [Fintype.sum_prod_type]
/-- `[CM15-E1/E6a]` Repaired `Fact 15`: `(1 - 2δ)² / 2 ≤ h²(Π(x), Π(y))` for `f x ≠ f y` and `δ ≤ 1/2`. -/
theorem fact15_repaired_hellinger_ge [Fintype β] [DecidableEq β] (prot : CoordPrivProto k R α β)
    (f : (Fin k → α) → β) {δ : ℝ} (hδ : δ ≤ 1 / 2) (hprot : prot.ComputesWithinErr f δ)
    {x y : Fin k → α} (hxy : f x ≠ f y) :
    (1 - 2 * δ) ^ 2 / 2 ≤ hellingerSq (prot.transcriptDist x) (prot.transcriptDist y) := by
  have hsq : (1 - 2 * δ) ^ 2 ≤ tvDist (prot.outDist x) (prot.outDist y) ^ 2 :=
    sq_le_sq' (by linarith [tvDist_nonneg (prot.outDist x) (prot.outDist y)])
      (tvDist_ge_one_sub_two_err (prot.outDist x) (prot.outDist y) hxy (hprot x) (hprot y))
  have hdpi : hellingerSq (prot.outDist x) (prot.outDist y) ≤
      hellingerSq (prot.transcriptDist x) (prot.transcriptDist y) := by
    rw [outDist_eq_bind_transcriptDist prot x, outDist_eq_bind_transcriptDist prot y]
    exact hellingerSq_bindProbDist_le _ _ (coordPostOutKernel prot)
  linarith [tvDist_sq_le_two_mul_hellingerSq (prot.outDist x) (prot.outDist y)]

end StarRect
/-- `[CM15-E1]` Refutation of published `Fact 15` at `δ = 1/3` (`h² = 1 - 2√2/3 < 2/9`, `49/81 < 72/81`). -/
theorem e1_refute_fact15_published_at_one_third :
    ∃ (prot : CoordPrivProto 1 1 Bool Bool) (x y : Fin 1 → Bool),
      prot.IsPure ∧ prot.ComputesWithinErr (fun z => z 0) (1 / 3 : ℝ) ∧ x 0 ≠ y 0 ∧
      hellingerSq (prot.transcriptDist x) (prot.transcriptDist y) < ((1 - (1 / 3 : ℝ)) / Real.sqrt 2) ^ 2 := by
  let prot : CoordPrivProto 1 1 Bool Bool :=
    { PrivCoord := Unit, PrivCoin := fun _ => Bool, Hdr := fun _ => Unit
      coordCoinDist := diracProbDist (), coinDist := fun _ => bernOneThird, initHdr := fun _ _ => ()
      coordStep := fun _ _ _ => .askFrom 0, playerStep := fun _ x_i flip _ _ => xor x_i flip
      output := fun _ τ => match τ 0 with | .askedFrom _ b => b | _ => false }
  refine ⟨prot, fun _ => true, fun _ => false, fun _ => inferInstance, ?_, by decide, ?_⟩
  · intro z; apply le_of_eq; rw [CoordPrivProto.outDist, probEvent_mapProbDist]
    unfold probEvent CoordPrivProto.allCoinsDist prodProbDist piProbDist; dsimp only [prot]
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_equiv
      ⟨fun f : Fin 1 → Bool => f 0, fun b _ => b, fun f => funext fun i => by fin_cases i; rfl, fun _ => rfl⟩
      _ (fun b => if xor (z 0) b ≠ z 0 then bernOneThird.p b else 0) (fun f => by
        simp [prot, CoordPrivProto.evalOut, CoordPrivProto.evalTranscript, CoordPrivProto.evalPrefix,
          CoordPrivProto.stepEvent, Fin.snoc, diracProbDist, Fin.prod_univ_one]), Fintype.sum_bool]
    cases z 0 <;> simp [bernOneThird]
  · have hp : ∀ (b c : Bool), (prot.transcriptDist (fun _ => b)).p (fun _ => (), fun _ => .askedFrom (0 : Fin 1) c) =
        if b = c then 2 / 3 else 1 / 3 := fun b c => by
      classical
      rw [coordPrivProto_rect]
      have hcp : coordProb prot (fun _ => (), fun _ => .askedFrom (0 : Fin 1) c) = 1 := by
        unfold coordProb; rw [Fintype.sum_unique]
        split_ifs with h; · simp [prot, diracProbDist]
        · exact absurd ⟨rfl, fun t => by fin_cases t; rfl⟩ h
      have hpp : playerViewProb prot 0 b ((), projView 0 (fun _ => .askedFrom (0 : Fin 1) c)) =
          if b = c then 2 / 3 else 1 / 3 := by
        unfold playerViewProb; rw [Fintype.sum_bool]
        have ha : ∀ f : Bool, playerAgrees prot 0 b () (projView 0 (fun _ => .askedFrom (0 : Fin 1) c)) f ↔
            xor b f = c := fun _ => by simp [playerAgrees, projView, rawProjView, eventViewPiece, playerAgreesAux, prot]
        simp only [ha]; cases b <;> cases c <;> simp [prot, bernOneThird]
      rw [hcp, one_mul, Fin.prod_univ_one, hpp]
    let τT : (∀ i : Fin 1, prot.Hdr i) × (Fin 1 → RoundEvent 1) := (fun _ => (), fun _ => .askedFrom 0 true)
    let τF : (∀ i : Fin 1, prot.Hdr i) × (Fin 1 → RoundEvent 1) := (fun _ => (), fun _ => .askedFrom 0 false)
    have hge : Real.sqrt ((2 / 3 : ℝ) * (1 / 3)) + Real.sqrt ((1 / 3 : ℝ) * (2 / 3)) ≤
        ∑ hτ, Real.sqrt ((prot.transcriptDist (fun _ => true)).p hτ * (prot.transcriptDist (fun _ => false)).p hτ) := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun hτ =>
        Real.sqrt ((prot.transcriptDist (fun _ => true)).p hτ * (prot.transcriptDist (fun _ => false)).p hτ))
        (Finset.subset_univ ({τT, τF} : Finset _)) fun _ _ _ => Real.sqrt_nonneg _
      rw [Finset.sum_pair (fun h => by cases (congrFun (Prod.mk.inj h).2 0))] at hle; simpa [τT, τF, hp] using hle
    rw [hellingerSq_eq_one_sub]
    have hs : Real.sqrt ((2 / 3 : ℝ) * (1 / 3)) = Real.sqrt 2 / 3 := by
      rw [show (2 / 3 : ℝ) * (1 / 3) = 2 / 3 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    have h7 : (7 / 6 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 6)]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hrhs : ((1 - (1 / 3 : ℝ)) / Real.sqrt 2) ^ 2 = 2 / 9 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [show (1 / 3 : ℝ) * (2 / 3) = (2 / 3) * (1 / 3) by ring, hs] at hge; linarith

/-! ## Section 2: `k`-Party Hellinger Cut-and-Paste (`Lemma 16`) & Pythagorean (`Lemma 17`) -/

section CutPastePythagorean
variable {k R : Nat} {α β : Type}
/-- Coordinatewise selection `mixInputs S x y p = if S p then x p else y p`. -/
def mixInputs (S : Fin k → Bool) (x y : Fin k → α) : Fin k → α := fun p => if S p then x p else y p
/-- `Lemma 16` (`k`-party Hellinger cut-and-paste, `CM15` Eq. `(16)`). -/
theorem lemma16_cut_paste (prot : CoordPrivProto k R α β) (S : Fin k → Bool) (x y : Fin k → α) :
    hellingerSq (prot.transcriptDist x) (prot.transcriptDist y) =
      hellingerSq (prot.transcriptDist (mixInputs S x y)) (prot.transcriptDist (mixInputs S y x)) := by
  rw [hellingerSq_eq_one_sub, hellingerSq_eq_one_sub]; congr 1
  refine Finset.sum_congr rfl fun hτ _ => ?_; congr 1
  rw [coordPrivProto_rect, coordPrivProto_rect, coordPrivProto_rect, coordPrivProto_rect]
  have hprod : (∏ i : Fin k, playerViewProb prot i (x i) (hτ.1 i, projView i hτ.2)) *
      (∏ i : Fin k, playerViewProb prot i (y i) (hτ.1 i, projView i hτ.2)) =
      (∏ i : Fin k, playerViewProb prot i (mixInputs S x y i) (hτ.1 i, projView i hτ.2)) *
      (∏ i : Fin k, playerViewProb prot i (mixInputs S y x i) (hτ.1 i, projView i hτ.2)) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by unfold mixInputs; cases S i <;> simp [mul_comm]
  linear_combination (coordProb prot hτ ^ 2) * hprod
/-- `Lemma 17` (`k`-party Hellinger Pythagorean inequality, `CM15` Eq. `(17)`). -/
theorem lemma17_pythagorean (prot : CoordPrivProto k R α β) (S : Fin k → Bool) (x y : Fin k → α) :
    hellingerSq (prot.transcriptDist x) (prot.transcriptDist (mixInputs S y x)) +
      hellingerSq (prot.transcriptDist (mixInputs S x y)) (prot.transcriptDist y) ≤
    2 * hellingerSq (prot.transcriptDist x) (prot.transcriptDist y) := by
  rw [hellingerSq_eq_one_sub, hellingerSq_eq_one_sub, hellingerSq_eq_one_sub]
  have hsum : 2 * ∑ hτ, Real.sqrt ((prot.transcriptDist x).p hτ * (prot.transcriptDist y).p hτ) ≤
      ∑ hτ, Real.sqrt ((prot.transcriptDist x).p hτ * (prot.transcriptDist (mixInputs S y x)).p hτ) +
      ∑ hτ, Real.sqrt ((prot.transcriptDist (mixInputs S x y)).p hτ * (prot.transcriptDist y).p hτ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun hτ _ => ?_
    let c := coordProb prot hτ; let sIn := Finset.univ.filter (fun i : Fin k => S i = true)
    let sOut := Finset.univ.filter (fun i : Fin k => S i = false)
    let a : Fin k → ℝ := fun i => playerViewProb prot i (x i) (hτ.1 i, projView i hτ.2)
    let b : Fin k → ℝ := fun i => playerViewProb prot i (y i) (hτ.1 i, projView i hτ.2)
    have hsplit : ∀ f : Fin k → ℝ, ∏ i : Fin k, f i = (∏ i ∈ sIn, f i) * (∏ i ∈ sOut, f i) := fun f => by
      rw [← Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp [h1] at h2),
        show sIn ∪ sOut = Finset.univ from by ext i; cases S i <;> simp [sIn, sOut]]
    let pIn := ∏ i ∈ sIn, a i * b i; let pOX := ∏ i ∈ sOut, a i; let pOY := ∏ i ∈ sOut, b i
    have hpIn : 0 ≤ pIn := Finset.prod_nonneg fun _ _ => mul_nonneg (playerViewProb_nonneg ..)
      (playerViewProb_nonneg ..)
    have hpOX : 0 ≤ pOX := Finset.prod_nonneg fun _ _ => playerViewProb_nonneg ..
    have hpOY : 0 ≤ pOY := Finset.prod_nonneg fun _ _ => playerViewProb_nonneg ..
    have hpInEq : pIn = (∏ i ∈ sIn, a i) * (∏ i ∈ sIn, b i) := Finset.prod_mul_distrib
    have hmix : ∀ u v : Fin k → α, ∏ i : Fin k, playerViewProb prot i (mixInputs S u v i) (hτ.1 i, projView i hτ.2) =
        (∏ i ∈ sIn, playerViewProb prot i (u i) (hτ.1 i, projView i hτ.2)) *
        (∏ i ∈ sOut, playerViewProb prot i (v i) (hτ.1 i, projView i hτ.2)) := fun u v => by
      rw [hsplit]; exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun i hi => by simp [mixInputs, (Finset.mem_filter.mp hi).2])
        (Finset.prod_congr rfl fun i hi => by simp [mixInputs, (Finset.mem_filter.mp hi).2])
    rw [show (prot.transcriptDist x).p hτ * (prot.transcriptDist y).p hτ = c ^ 2 * pIn * (pOX * pOY) by
          rw [coordPrivProto_rect, coordPrivProto_rect]; change (c * ∏ i, a i) * (c * ∏ i, b i) = _
          rw [hsplit a, hsplit b, hpInEq]; ring,
      show (prot.transcriptDist x).p hτ * (prot.transcriptDist (mixInputs S y x)).p hτ = c ^ 2 * pIn * pOX ^ 2 by
          rw [coordPrivProto_rect, coordPrivProto_rect, hmix]; change (c * ∏ i, a i) * (c * ((∏ i ∈ sIn, b i) * pOX)) =
            _; rw [hsplit a, hpInEq]; ring,
      show (prot.transcriptDist (mixInputs S x y)).p hτ * (prot.transcriptDist y).p hτ = c ^ 2 * pIn * pOY ^ 2 by
          rw [coordPrivProto_rect, coordPrivProto_rect, hmix]; change (c * ((∏ i ∈ sIn, a i) * pOY)) * (c * ∏ i, b i) =
            _; rw [hsplit b, hpInEq]; ring,
      Real.sqrt_mul (mul_nonneg (sq_nonneg c) hpIn), Real.sqrt_mul (mul_nonneg (sq_nonneg c) hpIn),
      Real.sqrt_mul (mul_nonneg (sq_nonneg c) hpIn), Real.sqrt_sq hpOX, Real.sqrt_sq hpOY,
      Real.sqrt_mul hpOX, ← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (two_mul_sqrt_mul_le hpOX hpOY) (Real.sqrt_nonneg _)
  linarith

end CutPastePythagorean

/-! ## Section 3: Interventional Kernel (`[CM15-E6b]`), `Lemma 18`, & `Lemma 19` (`[CM15-E3]`) -/

section InterventionalAndLemmas18_19
variable {k R : Nat} {α β : Type}
/-- Projection of a full transcript `(h, τ)` onto processor `i`'s local view `(h i, projView i τ)`. -/
def localViewOf (prot : CoordPrivProto k R α β) (i : Fin k)
    (hτ : (∀ p, prot.Hdr p) × (Fin R → RoundEvent k)) : prot.Hdr i × LocalView R := (hτ.1 i, projView i hτ.2)
/-- Global transcript mixture `Π_i(a, ν)` with player `i` fixed to `a` and `x_{-i} ∼ ν`. -/
noncomputable def globalMix [Fintype α] (prot : CoordPrivProto k R α β) (i : Fin k) (a : α)
    (ν : ProbDist (Fin k → α)) : ProbDist ((∀ p, prot.Hdr p) × (Fin R → RoundEvent k)) :=
  bindProbDist ν fun x => prot.transcriptDist (Function.update x i a)
/-- Local-view mixture `Π^i(a, ν)` obtained by projecting `globalMix prot i a ν` to player `i`. -/
noncomputable def localMix [Fintype α] (prot : CoordPrivProto k R α β) (i : Fin k) (a : α)
    (ν : ProbDist (Fin k → α)) : ProbDist (prot.Hdr i × LocalView R) :=
  pushDist (localViewOf prot i) (globalMix prot i a ν)
/-- Interventional off-`i` transition weight `q_{-i}(ν, hτ)` (`[CM15-E6b]`), independent of `x_i`. -/
noncomputable def offIKernel [Fintype α] (prot : CoordPrivProto k R α β) (i : Fin k)
    (ν : ProbDist (Fin k → α)) (hτ : (∀ p, prot.Hdr p) × (Fin R → RoundEvent k)) : ℝ :=
  coordProb prot hτ * ∑ x : Fin k → α, ν.p x *
    ∏ p ∈ Finset.univ.erase i, playerViewProb prot p (x p) (hτ.1 p, projView p hτ.2)
/-- Nonnegativity of `offIKernel`. -/
theorem offIKernel_nonneg [Fintype α] (prot : CoordPrivProto k R α β) (i : Fin k)
    (ν : ProbDist (Fin k → α)) (hτ : (∀ p, prot.Hdr p) × (Fin R → RoundEvent k)) :
    0 ≤ offIKernel prot i ν hτ :=
  mul_nonneg (coordProb_nonneg prot hτ) (Finset.sum_nonneg fun x _ =>
    mul_nonneg (ν.nonneg x) (Finset.prod_nonneg fun p _ => playerViewProb_nonneg prot p (x p) _))
/-- Local marginal of `offIKernel` over all global transcripts projecting to `v_i`. -/
noncomputable def localOffIKernel [Fintype α] (prot : CoordPrivProto k R α β) (i : Fin k)
    (ν : ProbDist (Fin k → α)) (v_i : prot.Hdr i × LocalView R) : ℝ :=
  ∑ hτ, @ite ℝ (localViewOf prot i hτ = v_i) (Classical.propDecidable _) (offIKernel prot i ν hτ) 0
/-- Nonnegativity of `localOffIKernel`. -/
theorem localOffIKernel_nonneg [Fintype α] (prot : CoordPrivProto k R α β) (i : Fin k)
    (ν : ProbDist (Fin k → α)) (v_i : prot.Hdr i × LocalView R) : 0 ≤ localOffIKernel prot i ν v_i :=
  Finset.sum_nonneg fun hτ _ => by split_ifs <;> [exact offIKernel_nonneg prot i ν hτ; exact le_rfl]
/-- `[CM15-E6b]` Interventional global factorization `globalMix = playerViewProb * offIKernel`. -/
theorem interventional_global_factor [Fintype α] (prot : CoordPrivProto k R α β) (i : Fin k) (a : α)
    (ν : ProbDist (Fin k → α)) (hτ : (∀ p, prot.Hdr p) × (Fin R → RoundEvent k)) :
    (globalMix prot i a ν).p hτ = playerViewProb prot i a (localViewOf prot i hτ) * offIKernel prot i ν hτ := by
  unfold globalMix bindProbDist offIKernel; dsimp only; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coordPrivProto_rect, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
    Finset.prod_congr rfl fun p hp => by rw [Function.update_of_ne (Finset.mem_erase.mp hp).1]]
  unfold localViewOf; ring
/-- `[CM15-E6b]` Interventional local factorization `localMix = playerViewProb * localOffIKernel`. -/
theorem interventional_local_factor [Fintype α] (prot : CoordPrivProto k R α β) (i : Fin k) (a : α)
    (ν : ProbDist (Fin k → α)) (v_i : prot.Hdr i × LocalView R) :
    (localMix prot i a ν).p v_i = playerViewProb prot i a v_i * localOffIKernel prot i ν v_i := by
  classical
  unfold localMix localOffIKernel; rw [pushDist_p, Finset.mul_sum]
  exact Finset.sum_congr rfl fun hτ _ => by by_cases hv : localViewOf prot i hτ = v_i <;>
    simp [hv, interventional_global_factor]
/-- `Lemma 18` abstract two-factor local-view diagonal inequality. -/
theorem lemma18_diagonal_abstract [Fintype α] (prot : CoordPrivProto k R α β) (i : Fin k)
    (a₀ a₁ : α) (ν₀ ν₁ : ProbDist (Fin k → α)) :
    hellingerSq (localMix prot i a₀ ν₁) (localMix prot i a₁ ν₁) ≤
      2 * hellingerSq (localMix prot i a₀ ν₀) (localMix prot i a₁ ν₁) := by
  have hpyth : hellingerSq (localMix prot i a₀ ν₀) (localMix prot i a₁ ν₀) +
      hellingerSq (localMix prot i a₀ ν₁) (localMix prot i a₁ ν₁) ≤
      2 * hellingerSq (localMix prot i a₀ ν₀) (localMix prot i a₁ ν₁) := by
    rw [hellingerSq_eq_one_sub, hellingerSq_eq_one_sub, hellingerSq_eq_one_sub]
    have hsum : 2 * ∑ v, Real.sqrt ((localMix prot i a₀ ν₀).p v * (localMix prot i a₁ ν₁).p v) ≤
        ∑ v, Real.sqrt ((localMix prot i a₀ ν₀).p v * (localMix prot i a₁ ν₀).p v) +
        ∑ v, Real.sqrt ((localMix prot i a₀ ν₁).p v * (localMix prot i a₁ ν₁).p v) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => ?_
      let p0 := playerViewProb prot i a₀ v; let p1 := playerViewProb prot i a₁ v
      let q0 := localOffIKernel prot i ν₀ v; let q1 := localOffIKernel prot i ν₁ v
      have hp01 : 0 ≤ p0 * p1 := mul_nonneg (playerViewProb_nonneg ..) (playerViewProb_nonneg ..)
      have hq0 : 0 ≤ q0 := localOffIKernel_nonneg ..; have hq1 : 0 ≤ q1 := localOffIKernel_nonneg ..
      simp_rw [interventional_local_factor]
      change 2 * Real.sqrt ((p0 * q0) * (p1 * q1)) ≤
        Real.sqrt ((p0 * q0) * (p1 * q0)) + Real.sqrt ((p0 * q1) * (p1 * q1))
      rw [show p0 * q0 * (p1 * q1) = (p0 * p1) * (q0 * q1) by ring,
        show p0 * q0 * (p1 * q0) = (p0 * p1) * q0 ^ 2 by ring,
        show p0 * q1 * (p1 * q1) = (p0 * p1) * q1 ^ 2 by ring, Real.sqrt_mul hp01, Real.sqrt_mul hp01,
        Real.sqrt_mul hp01, Real.sqrt_sq hq0, Real.sqrt_sq hq1, Real.sqrt_mul hq0, ← mul_add, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (two_mul_sqrt_mul_le hq0 hq1) (Real.sqrt_nonneg _)
    linarith
  linarith [hellingerSq_nonneg (localMix prot i a₀ ν₀) (localMix prot i a₁ ν₀)]
/-- `Lemma 19` abstract interventional global-to-local Hellinger equality (`[CM15-E3,E6b]`). -/
theorem lemma19_global_to_local_abstract [Fintype α] (prot : CoordPrivProto k R α β) (i : Fin k)
    (a₀ a₁ : α) (ν : ProbDist (Fin k → α)) :
    hellingerSq (localMix prot i a₀ ν) (localMix prot i a₁ ν) =
      hellingerSq (globalMix prot i a₀ ν) (globalMix prot i a₁ ν) := by
  classical
  rw [hellingerSq_eq_one_sub, hellingerSq_eq_one_sub]; congr 1
  have hsq : ∀ (a b c : ℝ), 0 ≤ a → 0 ≤ b → 0 ≤ c → Real.sqrt (a * c * (b * c)) = Real.sqrt (a * b) * c :=
    fun a b c ha hb hc => by rw [show a * c * (b * c) = (a * b) * c ^ 2 by ring,
      Real.sqrt_mul (mul_nonneg ha hb), Real.sqrt_sq hc]
  have hL : ∀ v : prot.Hdr i × LocalView R,
      Real.sqrt ((localMix prot i a₀ ν).p v * (localMix prot i a₁ ν).p v) =
        ∑ hτ, if localViewOf prot i hτ = v then
          Real.sqrt (playerViewProb prot i a₀ (localViewOf prot i hτ) *
            playerViewProb prot i a₁ (localViewOf prot i hτ)) * offIKernel prot i ν hτ else 0 := fun v => by
    rw [interventional_local_factor, interventional_local_factor,
      hsq _ _ _ (playerViewProb_nonneg ..) (playerViewProb_nonneg ..) (localOffIKernel_nonneg ..)]
    unfold localOffIKernel; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun hτ _ => by by_cases hv : localViewOf prot i hτ = v <;> simp [hv]
  simp_rw [hL]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun hτ _ => ?_
  rw [Finset.sum_eq_single (localViewOf prot i hτ) (fun _ _ hne => by simp [Ne.symm hne])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, interventional_global_factor]
  exact (hsq _ _ _ (playerViewProb_nonneg ..) (playerViewProb_nonneg ..) (offIKernel_nonneg ..)).symm

end InterventionalAndLemmas18_19
/-- `[CM15-E6b]` 6-state `(Fin 2 × Fin 3)` refutation of cyclic `Eq. (39)` (`1/3 ≠ 4/9`). -/
theorem e6b_refute_cyclic_eq39 :
    ∃ (prot : CoordPrivProto 1 2 Unit Bool) (τ : (∀ i : Fin 1, prot.Hdr i) × (Fin 2 → RoundEvent 1)),
      let D := prot.transcriptDist (fun _ => ())
      let pJoint := D.p τ
      let pIn := probEvent D (fun hτ => hτ.2 0 = .sentTo 0 true)
      let pOut := probEvent D (fun hτ => hτ.2 1 = .askedFrom 0 true)
      pJoint = 1 / 3 ∧ pIn = 1 / 2 ∧ pOut = 1 / 2 ∧
      (pJoint / pIn) * (pJoint / pOut) = 4 / 9 ∧ pJoint ≠ (pJoint / pIn) * (pJoint / pOut) ∧
      playerViewProb prot 0 () (localViewOf prot 0 τ) * coordProb prot τ = pJoint := by
  let prot : CoordPrivProto 1 2 Unit Bool :=
    { PrivCoord := Fin 2, PrivCoin := fun _ => Fin 3, Hdr := fun _ => Unit
      coordCoinDist := unifDist (Fin 2), coinDist := fun _ => unifDist (Fin 3), initHdr := fun _ _ => ()
      coordStep := fun t r₀ _ => if t.1 = 0 then .sendTo 0 (decide (r₀ = 0)) else .askFrom 0
      playerStep := fun _ _ r₁ _ v => match v with | [(false, true)] => decide (r₁.1 < 2) | _ => decide (r₁.1 = 0)
      output := fun _ _ => false }
  let τ : (∀ i : Fin 1, prot.Hdr i) × (Fin 2 → RoundEvent 1) :=
    (fun _ => (), fun t => if t.1 = 0 then .sentTo 0 true else .askedFrom 0 true)
  refine ⟨prot, τ, ?_⟩
  have hpe : ∀ (P : ((∀ i : Fin 1, prot.Hdr i) × (Fin 2 → RoundEvent 1)) → Prop) [DecidablePred P],
      probEvent (prot.transcriptDist (fun _ => ())) P =
      (1 / 6 : ℝ) * ∑ r₀ : Fin 2, ∑ r₁ : Fin 3,
        if P (prot.evalFullTranscript (fun _ => ()) r₀ (fun _ => r₁)) then (1 : ℝ) else 0 := fun P _ => by
    unfold CoordPrivProto.transcriptDist
    rw [@probEvent_mapProbDist _ _ _ _ (Classical.decEq _)
      (fun c => prot.evalFullTranscript (fun _ => ()) c.1 c.2) prot.allCoinsDist P _]
    unfold probEvent CoordPrivProto.allCoinsDist prodProbDist piProbDist; dsimp only
    rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun r₀ _ => ?_
    rw [Fintype.sum_equiv ⟨fun f : Fin 1 → Fin 3 => f 0, fun x _ => x,
        fun f => funext fun i => by fin_cases i; rfl, fun _ => rfl⟩
      _ (fun r₁ => if P (prot.evalFullTranscript (fun _ => ()) r₀ (fun _ => r₁)) then (1 / 6 : ℝ) else 0) (fun f => by
        have hf : f = fun _ => f 0 := funext fun i => by fin_cases i; rfl
        conv_lhs => rw [hf]
        simp only [Fin.prod_univ_one, prot, unifDist, Fintype.card_fin]
        by_cases hp : P (prot.evalFullTranscript (fun _ => ()) r₀ (fun _ => f 0)) <;> simp [hp] <;> norm_num),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun r₁ _ => by split_ifs <;> ring
  have hev : ∀ (r₀ : Fin 2) (r₁ : Fin 3), (prot.evalFullTranscript (fun _ => ()) r₀ (fun _ => r₁)).2 0 =
      .sentTo 0 (decide (r₀ = 0)) ∧ (prot.evalFullTranscript (fun _ => ()) r₀ (fun _ => r₁)).2 1 =
        .askedFrom 0 (if decide (r₀ = 0) then decide (r₁.1 < 2) else decide (r₁.1 = 0)) := fun r₀ r₁ => by
    fin_cases r₀ <;> fin_cases r₁ <;>
      simp [prot, CoordPrivProto.evalFullTranscript, CoordPrivProto.evalTranscript, CoordPrivProto.evalPrefix,
        CoordPrivProto.stepEvent, rawProjView, eventViewPiece, Fin.snoc]
  have hJ : (prot.transcriptDist (fun _ => ())).p τ = 1 / 3 := by
    classical
    rw [show (prot.transcriptDist (fun _ => ())).p τ = probEvent (prot.transcriptDist (fun _ => ())) (· = τ) from by
        unfold probEvent; rw [Finset.sum_eq_single τ (fun _ _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
        simp, hpe]
    have hiff : ∀ (r₀ : Fin 2) (r₁ : Fin 3),
        (prot.evalFullTranscript (fun _ => ()) r₀ (fun _ => r₁) = τ) ↔ (r₀ = 0 ∧ r₁.1 < 2) := fun r₀ r₁ =>
      ⟨fun heq => by have h0 := (hev r₀ r₁).1; have h1 := (hev r₀ r₁).2; rw [heq] at h0 h1
                     fin_cases r₀ <;> fin_cases r₁ <;> simp [τ] at h0 h1 ⊢,
       fun ⟨h0eq, hr1⟩ => by
         subst h0eq; exact Prod.ext (funext fun i => by fin_cases i; rfl) (funext fun t => by
           fin_cases t; · simpa [τ] using (hev 0 r₁).1
           · simpa [τ, hr1] using (hev 0 r₁).2)⟩
    simp_rw [hiff]; rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
  have hIn : probEvent (prot.transcriptDist (fun _ => ())) (fun hτ => hτ.2 0 = .sentTo 0 true) = 1 / 2 := by
    rw [hpe]; simp_rw [(hev _ _).1]; rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
  have hOut : probEvent (prot.transcriptDist (fun _ => ())) (fun hτ => hτ.2 1 = .askedFrom 0 true) = 1 / 2 := by
    rw [hpe]; simp_rw [(hev _ _).2]; rw [Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_three]; norm_num
  exact ⟨hJ, hIn, hOut, by rw [hJ, hIn, hOut]; norm_num, by rw [hJ, hIn, hOut]; norm_num,
    by rw [coordPrivProto_rect, Fin.prod_univ_one, mul_comm]; rfl⟩
/-- `[CM15-E3]` Refutation of published `Lemma 19` `Eq. (38)` with `ē_i` (`1 ≠ 0` on `k = 2`). -/
theorem e3_refute_lemma19_eq38_with_ei :
    ∃ (prot : CoordPrivProto 2 1 (Fin 2 → Bool) Bool),
      let xA := twoColInput (zeroAtTwoCol (0 : Fin 2) 1) (allOnesCol 2)
      let xB := twoColInput (zeroAtCol (0 : Fin 2)) (allOnesCol 2)
      hellingerSq (prot.transcriptDist xA) (prot.transcriptDist xB) = 1 ∧
      hellingerSq (pushDist (localViewOf prot 0) (prot.transcriptDist xA))
        (pushDist (localViewOf prot 0) (prot.transcriptDist xB)) = 0 ∧
      hellingerSq (prot.transcriptDist xA) (prot.transcriptDist xB) ≠
        hellingerSq (pushDist (localViewOf prot 0) (prot.transcriptDist xA))
          (pushDist (localViewOf prot 0) (prot.transcriptDist xB)) := by
  let prot : CoordPrivProto 2 1 (Fin 2 → Bool) Bool :=
    { PrivCoord := Unit, PrivCoin := fun _ => Unit, Hdr := fun _ => Unit
      coordCoinDist := diracProbDist (), coinDist := fun _ => diracProbDist ()
      initHdr := fun _ _ => (), coordStep := fun _ _ _ => .askFrom 1
      playerStep := fun _ x_i _ _ _ => x_i 0, output := fun _ _ => false }
  refine ⟨prot, ?_⟩
  let xA := twoColInput (zeroAtTwoCol (0 : Fin 2) 1) (allOnesCol 2)
  let xB := twoColInput (zeroAtCol (0 : Fin 2)) (allOnesCol 2)
  have hdet : ∀ (x : Fin 2 → Fin 2 → Bool),
      prot.transcriptDist x = diracProbDist (fun _ => (), fun _ => .askedFrom 1 (x 1 0)) := fun x => by
    classical
    ext hτ; unfold CoordPrivProto.transcriptDist mapProbDist CoordPrivProto.allCoinsDist prodProbDist piProbDist
    dsimp only; rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique]
    have hev : prot.evalFullTranscript x default (fun _ => default) = (fun _ => (), fun _ => .askedFrom 1 (x 1 0)) :=
      Prod.ext rfl (funext fun t => by
        fin_cases t; simp [prot, CoordPrivProto.evalFullTranscript, CoordPrivProto.evalTranscript,
          CoordPrivProto.evalPrefix, CoordPrivProto.stepEvent, Fin.snoc])
    by_cases heq : hτ = (fun _ => (), fun _ => .askedFrom 1 (x 1 0))
    · subst heq; simp only [show (default : ∀ i, prot.PrivCoin i) = fun _ => default from rfl, hev, ↓reduceIte]
      simp [prot, diracProbDist, show (default : prot.PrivCoord) = () from rfl, Fin.prod_univ_two]
    · have hne : prot.evalFullTranscript x default (fun _ => default) ≠ hτ := by rw [hev]; exact Ne.symm heq
      simp only [show (default : ∀ i, prot.PrivCoin i) = fun _ => default from rfl, hne, ↓reduceIte, diracProbDist]
      simp [heq]
  have hG : hellingerSq (prot.transcriptDist xA) (prot.transcriptDist xB) = 1 := by
    rw [hdet xA, hdet xB, hellingerSq_eq_one_sub]
    simp [show ∀ hτ : (∀ i : Fin 2, prot.Hdr i) × (Fin 1 → RoundEvent 2),
        Real.sqrt ((diracProbDist (fun _ => (), fun _ => .askedFrom 1 (xA 1 0))).p hτ *
          (diracProbDist (fun _ => (), fun _ => .askedFrom 1 (xB 1 0))).p hτ) = 0 from fun hτ => by
      rw [show xA 1 0 = false by decide, show xB 1 0 = true by decide]; unfold diracProbDist; dsimp only
      by_cases h1 : hτ = (fun _ => (), fun _ => .askedFrom 1 false)
      · subst h1; simp [show (fun _ : Fin 2 => (), fun _ : Fin 1 => RoundEvent.askedFrom (1 : Fin 2) false) ≠
          (fun _ => (), fun _ => .askedFrom 1 true) from fun e => by cases (congrFun (Prod.mk.inj e).2 0)]
      · simp [h1]]
  have hL : hellingerSq (pushDist (localViewOf prot 0) (prot.transcriptDist xA))
      (pushDist (localViewOf prot 0) (prot.transcriptDist xB)) = 0 := by
    rw [show pushDist (localViewOf prot 0) (prot.transcriptDist xA) =
        pushDist (localViewOf prot 0) (prot.transcriptDist xB) by
      classical
      rw [hdet xA, hdet xB]; ext v; rw [pushDist_p, pushDist_p]
      rw [Finset.sum_eq_single (fun _ => (), fun _ => .askedFrom 1 (xA 1 0))
            (fun _ _ h => by simp [diracProbDist, h]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (fun _ => (), fun _ => .askedFrom 1 (xB 1 0))
            (fun _ _ h => by simp [diracProbDist, h]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [diracProbDist, ↓reduceIte,
        show localViewOf prot 0 (fun _ => (), fun _ => .askedFrom 1 (xA 1 0)) =
            localViewOf prot 0 (fun _ => (), fun _ => .askedFrom 1 (xB 1 0)) from
          Prod.ext rfl (Subtype.ext (by simp [localViewOf, projView, rawProjView, eventViewPiece]))]
      by_cases hv : localViewOf prot 0 (fun _ => (), fun _ => .askedFrom 1 (xB 1 0)) = v <;> simp [hv]]
    unfold hellingerSq; simp
  exact ⟨hG, hL, by rw [hG, hL]; norm_num⟩

section Disj2Specializations
variable {k R : Nat}
/-- Off-`i` switched `Disj_{2,k}` input distribution (`1^k` on col `w`, `(m, j)` on `otherCol w`). -/
noncomputable def offIColDist (w : Fin 2) (m : Bool) (j : Fin k) : ProbDist (Fin k → Fin 2 → Bool) :=
  pushDist (fun b : Fin k → Bool => fun p r => if r = w then true else ipBit m j p (b p))
    (piProbDist (fun _ : Fin k => Bool) fun _ => unifDist Bool)
/-- When `m = true`, `offIColDist w true j` is deterministic `plantedColInput w (zeroAtCol j)`. -/
theorem offIColDist_true (w : Fin 2) (j : Fin k) :
    offIColDist w true j = diracProbDist (plantedColInput w (zeroAtCol j)) := by
  classical
  ext x; unfold offIColDist; rw [pushDist_p]; unfold diracProbDist; dsimp only
  simp_rw [show ∀ b : Fin k → Bool,
      (fun p r => if r = w then true else ipBit true j p (b p)) = plantedColInput w (zeroAtCol j) from fun _ =>
    funext fun p => funext fun r => by
      dsimp only [plantedColInput, zeroAtCol, ipBit]
      by_cases hr : r = w <;> [simp [hr]; (by_cases hp : p = j <;> simp [hr, hp])],
    eq_comm (a := plantedColInput w (zeroAtCol j))]
  by_cases hx : x = plantedColInput w (zeroAtCol j)
  · simp only [hx, ↓reduceIte]; exact (piProbDist (fun _ : Fin k => Bool) fun _ => unifDist Bool).sum_one
  · simp [hx]
/-- Local view distribution `Π^i[a, m, j; w]` on `Disj_{2,k}` with column `w` planted to `1^k`. -/
noncomputable def activeLocalViewDist (prot : CoordPrivProto k R (Fin 2 → Bool) Bool)
    (w : Fin 2) (i : Fin k) (a m : Bool) (j : Fin k) : ProbDist (prot.Hdr i × LocalView R) :=
  localMix prot i (fun r => if r = w then true else a) (offIColDist w m j)
/-- Exact identification of `globalMix` at `m = true` with deterministic basis inputs. -/
theorem globalMix_offIColDist_true (prot : CoordPrivProto k R (Fin 2 → Bool) Bool)
    (w : Fin 2) {i j : Fin k} (hij : i ≠ j) (a : Bool) :
    globalMix prot i (fun r => if r = w then true else a) (offIColDist w true j) =
      prot.transcriptDist (plantedColInput w (if a then zeroAtCol j else zeroAtTwoCol i j)) := by
  unfold globalMix; rw [offIColDist_true]; ext hτ; unfold bindProbDist diracProbDist; dsimp only
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 2; funext p r; by_cases hp : p = i <;> [subst hp; skip] <;>
    by_cases hr : r = w <;> cases a <;> simp [Function.update, plantedColInput, zeroAtCol, zeroAtTwoCol, hij, hr, *]
/-- Exact identification of `activeLocalViewDist` at `m = true` with deterministic basis inputs. -/
theorem activeLocalViewDist_true (prot : CoordPrivProto k R (Fin 2 → Bool) Bool)
    (w : Fin 2) {i j : Fin k} (hij : i ≠ j) (a : Bool) :
    activeLocalViewDist prot w i a true j = pushDist (localViewOf prot i)
      (prot.transcriptDist (plantedColInput w (if a then zeroAtCol j else zeroAtTwoCol i j))) := by
  unfold activeLocalViewDist localMix; rw [globalMix_offIColDist_true prot w hij a]
/-- `Lemma 18` (`CM15` Eq. `(18)`, both `W = 0` and `W = 1`). -/
theorem lemma18_diagonal_disj2 (prot : CoordPrivProto k R (Fin 2 → Bool) Bool)
    (w : Fin 2) {i j : Fin k} (hij : i ≠ j) :
    hellingerSq (pushDist (localViewOf prot i) (prot.transcriptDist (plantedColInput w (zeroAtTwoCol i j))))
      (pushDist (localViewOf prot i) (prot.transcriptDist (plantedColInput w (zeroAtCol j)))) ≤
    2 * hellingerSq (activeLocalViewDist prot w i false false j) (activeLocalViewDist prot w i true true j) := by
  have h0 := activeLocalViewDist_true prot w hij false; have h1 := activeLocalViewDist_true prot w hij true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0; simp only [↓reduceIte] at h1
  rw [← h0, ← h1]; exact lemma18_diagonal_abstract prot i _ _ (offIColDist w false j) (offIColDist w true j)
/-- `Lemma 19` repaired Eq. `(38)` (`[CM15-E3]`, with `ē_j` for both `W = 0` and `W = 1`). -/
theorem lemma19_eq38_repaired_disj2 (prot : CoordPrivProto k R (Fin 2 → Bool) Bool)
    (w : Fin 2) {i j : Fin k} (hij : i ≠ j) :
    hellingerSq (pushDist (localViewOf prot i) (prot.transcriptDist (plantedColInput w (zeroAtTwoCol i j))))
      (pushDist (localViewOf prot i) (prot.transcriptDist (plantedColInput w (zeroAtCol j)))) =
    hellingerSq (prot.transcriptDist (plantedColInput w (zeroAtTwoCol i j)))
      (prot.transcriptDist (plantedColInput w (zeroAtCol j))) := by
  have h0 := activeLocalViewDist_true prot w hij false; have h1 := activeLocalViewDist_true prot w hij true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0; simp only [↓reduceIte] at h1
  rw [← h0, ← h1, activeLocalViewDist, activeLocalViewDist, lemma19_global_to_local_abstract,
    globalMix_offIColDist_true prot w hij false, globalMix_offIColDist_true prot w hij true]; simp
/-- `Lemma 19` (`CM15` Eq. `(37)`): local equals global Hellinger on `offIColDist w false j`. -/
theorem lemma19_eq37_disj2 (prot : CoordPrivProto k R (Fin 2 → Bool) Bool) (w : Fin 2) (i j : Fin k) :
    hellingerSq (activeLocalViewDist prot w i false false j) (activeLocalViewDist prot w i true false j) =
      hellingerSq (globalMix prot i (fun r => if r = w then true else false) (offIColDist w false j))
        (globalMix prot i (fun r => if r = w then true else true) (offIColDist w false j)) :=
  lemma19_global_to_local_abstract prot i _ _ (offIColDist w false j)

end Disj2Specializations

/-! ## Section 4: `Claim 20` (`[CM15-E2]`) & Exact `Theorem 12` (`PIC_{ζ_2}(Π) ≥ ((k-1)/192)(1-2δ)²`) -/
/-- Single-branch Hellinger lower bound on `rvCondInfo` via `Dinur23.prop3_hellinger_le_mutualInfo2`. -/
theorem rvCondInfo_ge_branch_hellinger {Ω β γ : Type} [Fintype Ω] [Fintype β] [Fintype γ] [Nonempty β]
    (μ : ProbDist Ω) (fA : Ω → Bool) (fB : Ω → β) (fC : Ω → γ) (c₀ : γ) (P₀ P₁ : ProbDist β)
    {p₀ : ℝ} (hp₀ : 0 < p₀) (hc₀ : (pushDist fC μ).p c₀ = p₀)
    (hjoint : ∀ (b : Bool) (v : β),
      (pushDist (fun ω => ((fA ω, fB ω), fC ω)) μ).p ((b, v), c₀) =
        p₀ * (binaryMixtureJoint P₀ P₁).p (b, v)) :
    p₀ * hellingerSq P₀ P₁ ≤ rvCondInfo μ fA fB fC := by
  let J := pushDist (fun ω => ((fA ω, fB ω), fC ω)) μ
  have hsnd : sndMarginal J = pushDist fC μ := sndMarginal_pushDist _ _ μ
  have hsingle : (sndMarginal J).p c₀ * mutualInfo2 (condFst J c₀) ≤ condMutualInfo2 J :=
    Finset.single_le_sum (f := fun c => (sndMarginal J).p c * mutualInfo2 (condFst J c))
      (fun c _ => mul_nonneg ((sndMarginal J).nonneg c) (mutualInfo2_nonneg _)) (Finset.mem_univ c₀)
  have hcf : condFst J c₀ = binaryMixtureJoint P₀ P₁ := by
    ext ⟨b, v⟩; unfold condFst; simp only [hsnd, hc₀, hp₀, ↓reduceDIte]
    rw [hjoint b v, mul_div_cancel_left₀ _ hp₀.ne']
  exact (show p₀ * hellingerSq P₀ P₁ ≤ (sndMarginal J).p c₀ * mutualInfo2 (condFst J c₀) by
    rw [hsnd, hc₀, hcf]; exact mul_le_mul_of_nonneg_left (prop3_hellinger_le_mutualInfo2 P₀ P₁) hp₀.le).trans
    (by unfold rvCondInfo; exact hsingle)
/-- Single-column `Disj_{2,k}` switched mutual-information pair at fixed `(w, i, j)` (`[CM15-E2]`). -/
theorem claim20_bayes_hellinger {k R : Nat} [NeZero k] (prot : CoordPrivProto k R (Fin 2 → Bool) Bool)
    (w : Fin 2) {i j : Fin k} (hij : i ≠ j) :
    let ν := prodProbDist (prodProbDist bernOneThird (piProbDist (fun _ : Fin k => Bool) fun _ => unifDist Bool))
      prot.allCoinsDist
    let mkX : (Bool × (Fin k → Bool)) → Fin k → Fin 2 → Bool :=
      fun mb p r => if r = w then true else ipBit mb.1 j p (mb.2 p)
    let fV := fun ω : (Bool × (Fin k → Bool)) × (prot.PrivCoord × ∀ p, prot.PrivCoin p) =>
      prot.localView i (mkX ω.1) ω.2.1 ω.2.2
    (2 / 3 : ℝ) * hellingerSq (activeLocalViewDist prot w i false false j)
        (activeLocalViewDist prot w i true false j) ≤
      rvCondInfo ν (fun ω => ipBit ω.1.1 j i (ω.1.2 i)) fV (fun ω => ω.1.1) ∧
    (2 / 3 : ℝ) * hellingerSq (activeLocalViewDist prot w i true false j)
        (activeLocalViewDist prot w i true true j) ≤
      rvCondInfo ν (fun ω => ω.1.1) fV (fun ω => ipBit ω.1.1 j i (ω.1.2 i)) := by
  classical
  intro ν mkX fV
  let μB : ProbDist (Fin k → Bool) := piProbDist (fun _ : Fin k => Bool) fun _ => unifDist Bool
  let eS : (Fin k → Bool) ≃ Bool × ({ p : Fin k // p ≠ i } → Bool) :=
    { toFun := fun b => (b i, fun p => b p.1), invFun := fun q p => if h : p = i then q.1 else q.2 ⟨p, h⟩
      left_inv := fun b => funext fun p => by by_cases h : p = i <;> simp [h]
      right_inv := fun ⟨_, _⟩ => Prod.ext (by simp) (funext fun ⟨_, hp⟩ => by simp [hp]) }
  have hsplit_b : ∀ (b_i : Bool) (g : (Fin k → Bool) → ℝ),
      ∑ b : Fin k → Bool, (if b i = b_i then μB.p b * g b else 0) =
      (1 / 2 : ℝ) * ∑ b : Fin k → Bool, μB.p b * g (Function.update b i b_i) := fun b_i g => by
    have hp_const : ∀ b : Fin k → Bool, μB.p b = (1 / 2 : ℝ) ^ k := fun b => by simp [μB, piProbDist, unifDist]
    have h2 : ∑ b : Fin k → Bool, g (Function.update b i b_i) =
        2 * ∑ b : Fin k → Bool, (if b i = b_i then g b else 0) := by
      rw [Fintype.sum_equiv eS _ (fun q => g (Function.update (eS.symm q) i b_i)) (fun _ => by simp),
        Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_equiv eS _ (fun q => if q.1 = b_i then g (eS.symm q) else 0)
          (fun b => by rw [Equiv.symm_apply_apply eS b]; rfl), Fintype.sum_prod_type, Fintype.sum_bool]
      have heq : ∀ (a : Bool) (r : { p : Fin k // p ≠ i } → Bool),
          Function.update (eS.symm (a, r)) i b_i = eS.symm (b_i, r) := fun a r => funext fun p => by
        by_cases h : p = i <;> simp [eS, h]
      simp_rw [heq]; cases b_i <;> simp <;> ring
    rw [show (∑ b, if b i = b_i then μB.p b * g b else 0) = (1 / 2 : ℝ) ^ k * ∑ b, if b i = b_i then g b else 0 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [hp_const b]; split_ifs <;> ring,
      show (∑ b, μB.p b * g (Function.update b i b_i)) = (1 / 2 : ℝ) ^ k * ∑ b, g (Function.update b i b_i) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by rw [hp_const b], h2]; ring
  have hlaw : ∀ (m b_i : Bool) (v : prot.Hdr i × LocalView R),
      (∑ b : Fin k → Bool, ∑ c : prot.PrivCoord × ∀ p, prot.PrivCoin p,
        if b i = b_i ∧ prot.localView i (mkX (m, b)) c.1 c.2 = v then μB.p b * prot.allCoinsDist.p c else 0) =
      (1 / 2 : ℝ) * (activeLocalViewDist prot w i (ipBit m j i b_i) m j).p v := fun m b_i v => by
    rw [show (∑ b, ∑ c, if b i = b_i ∧ prot.localView i (mkX (m, b)) c.1 c.2 = v then
        μB.p b * prot.allCoinsDist.p c else 0) = ∑ b, if b i = b_i then μB.p b *
        (∑ c, if prot.localView i (mkX (m, b)) c.1 c.2 = v then prot.allCoinsDist.p c else 0) else 0 from
      Finset.sum_congr rfl fun b _ => by by_cases hb : b i = b_i <;> simp [hb, Finset.mul_sum], hsplit_b b_i]
    congr 1; let ai : Fin 2 → Bool := fun r => if r = w then true else ipBit m j i b_i
    trans (∑ b : Fin k → Bool, μB.p b *
        (pushDist (localViewOf prot i) (prot.transcriptDist (Function.update (mkX (m, b)) i ai))).p v)
    · refine Finset.sum_congr rfl fun b _ => congrArg _ ?_
      have hx : Function.update (mkX (m, b)) i ai = mkX (m, Function.update b i b_i) :=
        funext fun p => funext fun r => by by_cases hp : p = i; · subst hp; simp [mkX, ai]
                                           · simp [mkX, hp]
      rw [hx, pushDist_p]; unfold CoordPrivProto.transcriptDist mapProbDist; dsimp only
      trans (∑ hτ, ∑ c : prot.PrivCoord × ∀ p, prot.PrivCoin p,
          if localViewOf prot i hτ = v ∧ prot.evalFullTranscript (mkX (m, Function.update b i b_i)) c.1 c.2 = hτ
          then prot.allCoinsDist.p c else 0)
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single (prot.evalFullTranscript (mkX (m, Function.update b i b_i)) c.1 c.2)
          (fun _ _ hne => by simp [Ne.symm hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [localViewOf, CoordPrivProto.evalFullTranscript, CoordPrivProto.localView, and_true]
        by_cases hv : (prot.initHdr c.1 i, projView i (prot.evalTranscript
            (mkX (m, Function.update b i b_i)) c.1 c.2)) = v <;> simp [hv]
      · refine Finset.sum_congr rfl fun hτ _ => by
          by_cases hv : localViewOf prot i hτ = v
          · simp only [hv, true_and, ↓reduceIte]
            exact Finset.sum_congr rfl fun c _ => by
              by_cases he : prot.evalFullTranscript (mkX (m, Function.update b i b_i)) c.1 c.2 = hτ <;> simp [he]
          · simp [hv]
    · unfold activeLocalViewDist localMix globalMix offIColDist bindProbDist
      simp_rw [pushDist_p, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun hτ _ => ?_
      by_cases hv : localViewOf prot i hτ = v
      · simp only [hv, ↓reduceIte]; symm
        refine (Finset.sum_congr rfl fun _ _ => Finset.sum_mul _ _ _).trans
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ => ?_))
        rw [Finset.sum_eq_single (mkX (m, b))
          (fun x _ hne => by simp only [show (fun p r => if r = w then true else ipBit m j p (b p)) ≠ x from
            Ne.symm hne, ↓reduceIte, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [show (fun p r => if r = w then true else ipBit m j p (b p)) = mkX (m, b) from rfl, ↓reduceIte]; rfl
      · simp [hv]
  have hbranch : ∀ (m b_i : Bool) (v : prot.Hdr i × LocalView R),
      (∑ x : Fin k → Bool, ∑ y : prot.PrivCoord × ∀ p, prot.PrivCoin p,
        if x i = b_i ∧ fV ((m, x), y) = v then ν.p ((m, x), y) else 0) =
      bernOneThird.p m * ((1 / 2 : ℝ) * (activeLocalViewDist prot w i (ipBit m j i b_i) m j).p v) := fun m b_i v => by
    rw [← hlaw m b_i v, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by unfold ν prodProbDist; dsimp only; split_ifs <;> ring
  have hipF : ∀ a : Bool, ipBit false j i a = a := fun _ => by simp [ipBit, hij]
  have hipT : ∀ a : Bool, ipBit true j i a = true := fun _ => by simp [ipBit, hij]
  have hsum_all : ∀ m : Bool, ∑ x : Fin k → Bool, ∑ y : prot.PrivCoord × ∀ p, prot.PrivCoin p, ν.p ((m, x), y) =
      bernOneThird.p m := fun m => by
    unfold ν prodProbDist; dsimp only; simp_rw [← Finset.mul_sum, prot.allCoinsDist.sum_one, mul_one, ← Finset.mul_sum]
    rw [(piProbDist (fun _ : Fin k => Bool) fun _ => unifDist Bool).sum_one, mul_one]
  constructor
  · refine rvCondInfo_ge_branch_hellinger ν (fun ω => ipBit ω.1.1 j i (ω.1.2 i)) fV (fun ω => ω.1.1) false
      (activeLocalViewDist prot w i false false j) (activeLocalViewDist prot w i true false j)
      (p₀ := 2 / 3) (by norm_num) ?_ fun b v => ?_
    · rw [pushDist_p, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool,
        Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero fun _ _ => by simp), zero_add]
      simpa [bernOneThird] using hsum_all false
    · rw [pushDist_p, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool,
        Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero fun _ _ => by simp), zero_add]
      have h := hbranch false b v; rw [hipF b] at h
      rw [(Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        dsimp only; rw [hipF]; by_cases hx : x i = b <;> by_cases hv : fV ((false, x), y) = v <;>
          simp [hx, hv]).trans h]
      unfold binaryMixtureJoint; dsimp only; cases b <;> simp [bernOneThird]
  · refine rvCondInfo_ge_branch_hellinger ν (fun ω => ω.1.1) fV (fun ω => ipBit ω.1.1 j i (ω.1.2 i)) true
      (activeLocalViewDist prot w i true false j) (activeLocalViewDist prot w i true true j) (p₀ := 2 / 3)
      (by norm_num) ?_ fun m v => ?_
    · rw [pushDist_p, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
      have hF : (∑ b : Fin k → Bool, ∑ c : prot.PrivCoord × ∀ p, prot.PrivCoin p,
          if ipBit false j i (b i) = true then ν.p ((false, b), c) else 0) = 1 / 3 := by
        rw [show (∑ b : Fin k → Bool, ∑ c : prot.PrivCoord × ∀ p, prot.PrivCoin p,
            if ipBit false j i (b i) = true then ν.p ((false, b), c) else 0) =
            (2 / 3 : ℝ) * ∑ b : Fin k → Bool, if b i = true then μB.p b * (1 : ℝ) else 0 by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_; rw [hipF]; by_cases hb : b i = true
          · simp only [hb, ↓reduceIte, ν, prodProbDist]; rw [← Finset.mul_sum, prot.allCoinsDist.sum_one]
            simp [bernOneThird]; ring
          · simp [hb], hsplit_b true (fun _ => 1)]; simp [μB.sum_one]; norm_num
      refine (congrArg₂ (· + ·) (by simpa [hipT, bernOneThird] using hsum_all true)
        ((Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases h : ipBit false j i (x i) = true <;> simp [h]).trans hF)).trans (by norm_num)
    · rw [pushDist_p, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]; cases m
      · rw [Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero fun _ _ => by simp), zero_add]
        have h := hbranch false true v; rw [hipF true] at h
        rw [(Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          dsimp only; rw [hipF]
          by_cases hx : x i = true <;> by_cases hv : fV ((false, x), y) = v <;> simp [hx, hv]).trans h]
        unfold binaryMixtureJoint; dsimp only; simp [bernOneThird]
      · rw [add_comm, Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero fun _ _ => by simp), zero_add]
        have h1 := hbranch true true v; have h0 := hbranch true false v; rw [hipT] at h1 h0
        have hsp : (∑ x, ∑ y, @ite ℝ (((true, fV ((true, x), y)), ipBit true j i (x i)) = ((true, v), true))
              (Classical.propDecidable _) (ν.p ((true, x), y)) 0) =
            (∑ x, ∑ y, if x i = true ∧ fV ((true, x), y) = v then ν.p ((true, x), y) else 0) +
            (∑ x, ∑ y, if x i = false ∧ fV ((true, x), y) = v then ν.p ((true, x), y) else 0) := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => by
              rw [hipT]; cases hxi : x i <;> by_cases hv : fV ((true, x), y) = v <;> simp [hv]
        rw [(Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          by_cases hc : ((true, fV ((true, x), y)), ipBit true j i (x i)) = ((true, v), true) <;>
            simp [hc]).trans hsp, h1, h0]
        unfold binaryMixtureJoint; dsimp only; simp [bernOneThird]; ring
/-- `Theorem 12` (`[CM15-E1..E3,E6]`): `((k - 1)/192)(1 - 2δ)² ≤ partialIC prot` for `k ≥ 2`, `δ ≤ 1/2`. -/
theorem theorem12_pic_disj2_lower_bound {k R : Nat} [NeZero k] (hk : 2 ≤ k)
    (prot : CoordPrivProto k R (Fin 2 → Bool) Bool) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hprot : prot.ComputesWithinErr (cm15Disj k 2) δ) : ((k - 1 : ℝ) / 192) * (1 - 2 * δ) ^ 2 ≤ partialIC prot := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  let mkView (i : Fin k) (w : Fin 2) (ω : ColLatent k × (prot.PrivCoord × ∀ p, prot.PrivCoin p)) :=
    prot.localView i (fun p r => if r = w then true else ipBit ω.1.1.1 ω.1.1.2 p (ω.1.2 p)) ω.2.1 ω.2.2
  have hplayer : ∀ i : Fin k, (1 / (12 * (k : ℝ))) * ∑ j ∈ Finset.univ.erase i,
        (hellingerSq (prot.transcriptDist (plantedColInput 1 (zeroAtTwoCol i j)))
            (prot.transcriptDist (plantedColInput 1 (zeroAtCol j))) +
          hellingerSq (prot.transcriptDist (plantedColInput 0 (zeroAtTwoCol i j)))
            (prot.transcriptDist (plantedColInput 0 (zeroAtCol j)))) ≤
      let μ := prodProbDist (zetaDist k 2) prot.allCoinsDist
      rvCondInfo μ (fun ω => maskAt ω.1.2.2.1 (ω.1.2.2.2 i)) (fun ω => prot.localView i ω.1.2.2.2 ω.2.1 ω.2.2)
        (fun ω => (ω.1.1, ω.1.2.1, ω.1.2.2.1)) + rvCondInfo μ (fun ω => maskAt ω.1.2.2.1 ω.1.1)
        (fun ω => prot.localView i ω.1.2.2.2 ω.2.1 ω.2.2) (fun ω => (ω.1.2.2.2 i, ω.1.2.1, ω.1.2.2.1)) := fun i => by
    dsimp only; let μLat := prodProbDist (zetaColsLatentDist k 2) prot.allCoinsDist
    have hpush : pushDist (fun ω : (Fin 2 × (Fin 2 → ColLatent k)) × _ => (colsToZeta ω.1.1 ω.1.2, ω.2)) μLat =
        prodProbDist (zetaDist k 2) prot.allCoinsDist :=
      pushDist_prod_left (f := fun wc => colsToZeta wc.1 wc.2) (zetaColsLatentDist k 2) prot.allCoinsDist
    rw [← hpush, rvCondInfo_pushDist, rvCondInfo_pushDist]
    let eW : (Fin 2 × (Fin 2 → ColLatent k)) × (prot.PrivCoord × ∀ p, prot.PrivCoin p) ≃
        Fin 2 × ((ColLatent k × (prot.PrivCoord × ∀ p, prot.PrivCoin p)) × ColLatent k) :=
      { toFun := fun ⟨⟨w, C⟩, c⟩ => (w, ((C (otherCol w), c), C w))
        invFun := fun ⟨w, ⟨⟨ca, c⟩, cw⟩⟩ => ((w, fun r => if r = w then cw else ca), c)
        left_inv := fun ⟨⟨w, C⟩, c⟩ => Prod.ext (Prod.ext rfl (funext fun r => by
          rcases eq_or_eq_otherCol w r with hr | hr <;> subst hr <;> simp [otherCol_ne])) rfl
        right_inv := fun ⟨w, ⟨⟨ca, c⟩, cw⟩⟩ =>
          Prod.ext rfl (Prod.ext (Prod.ext (by simp [otherCol_ne w]) rfl) (by simp)) }
    let νCol := prodProbDist (colLatentDist k) prot.allCoinsDist
    have hWpush : pushDist eW μLat = prodProbDist (unifDist (Fin 2)) (prodProbDist νCol (colLatentDist k)) :=
      pushDist_equiv_of_p_eq eW μLat _ fun ⟨⟨w, C⟩, c⟩ => by
        change ((unifDist (Fin 2)).p w * ∏ r : Fin 2, (colLatentDist k).p (C r)) * prot.allCoinsDist.p c =
          (unifDist (Fin 2)).p w * (((colLatentDist k).p (C (otherCol w)) * prot.allCoinsDist.p c) *
            (colLatentDist k).p (C w)); fin_cases w <;> simp [Fin.prod_univ_two, otherCol] <;> ring
    have hperW : ∀ (w : Fin 2), (1 / (6 * (k : ℝ))) * ∑ j ∈ Finset.univ.erase i,
          hellingerSq (prot.transcriptDist (plantedColInput w (zeroAtTwoCol i j)))
            (prot.transcriptDist (plantedColInput w (zeroAtCol j))) ≤
        rvCondInfo νCol (fun ω => ipBit ω.1.1.1 ω.1.1.2 i (ω.1.2 i)) (mkView i w) (fun ω => (ω.1.1.1, ω.1.1.2)) +
        rvCondInfo νCol (fun ω => ω.1.1.1) (mkView i w)
          (fun ω => (ipBit ω.1.1.1 ω.1.1.2 i (ω.1.2 i), ω.1.1.2)) := fun w => by
      let eZ : (ColLatent k × (prot.PrivCoord × ∀ p, prot.PrivCoin p)) ≃
          Fin k × ((Bool × (Fin k → Bool)) × (prot.PrivCoord × ∀ p, prot.PrivCoin p)) :=
        ⟨fun ⟨⟨⟨m, z⟩, b⟩, c⟩ => (z, ((m, b), c)), fun ⟨z, ⟨⟨m, b⟩, c⟩⟩ => (((m, z), b), c),
          fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl, fun ⟨_, ⟨⟨_, _⟩, _⟩⟩ => rfl⟩
      let νMB := prodProbDist (prodProbDist bernOneThird (piProbDist (fun _ : Fin k => Bool) fun _ => unifDist Bool))
        prot.allCoinsDist
      have hZpush : pushDist eZ νCol = prodProbDist (unifDist (Fin k)) νMB :=
        pushDist_equiv_of_p_eq eZ νCol _ fun ⟨⟨⟨m, z⟩, b⟩, c⟩ => by
          change ((bernOneThird.p m * (unifDist (Fin k)).p z) * (piProbDist _ _).p b) * prot.allCoinsDist.p c =
            (unifDist (Fin k)).p z * ((bernOneThird.p m * (piProbDist _ _).p b) * prot.allCoinsDist.p c); ring
      have hZunroll : ∀ {A C : Type} [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]
          (fA : Fin k → (Bool × (Fin k → Bool)) → A) (fC : Fin k → (Bool × (Fin k → Bool)) → C),
          rvCondInfo νCol (fun ω => fA ω.1.1.2 (ω.1.1.1, ω.1.2)) (mkView i w)
            (fun ω => (fC ω.1.1.2 (ω.1.1.1, ω.1.2), ω.1.1.2)) =
          (1 / (k : ℝ)) * ∑ j : Fin k, rvCondInfo νMB (fun ω => fA j ω.1)
            (fun ω => prot.localView i (fun p r => if r = w then true else ipBit ω.1.1 j p (ω.1.2 p)) ω.2.1 ω.2.2)
            (fun ω => fC j ω.1) := fun fA fC => by
        have h1 : rvCondInfo (prodProbDist (unifDist (Fin k)) νMB) (fun ω => fA ω.1 ω.2.1)
            (fun ω => prot.localView i (fun p r => if r = w then true else ipBit ω.2.1.1 ω.1 p (ω.2.1.2 p))
              ω.2.2.1 ω.2.2.2) (fun ω => (ω.1, fC ω.1 ω.2.1)) =
            rvCondInfo νCol (fun ω => fA ω.1.1.2 (ω.1.1.1, ω.1.2)) (mkView i w)
              (fun ω => (fC ω.1.1.2 (ω.1.1.1, ω.1.2), ω.1.1.2)) := by
          rw [← hZpush, rvCondInfo_pushDist]
          exact rvCondInfo_congr_cond _ _ _ _ _ fun _ _ => by simp only [Prod.ext_iff, eZ]; tauto
        have hu := card_mul_rvCondInfo_unif_fst νMB (fun j ω => fA j ω.1)
          (fun j ω => prot.localView i (fun p r => if r = w then true else ipBit ω.1.1 j p (ω.1.2 p)) ω.2.1 ω.2.2)
          (fun j ω => fC j ω.1)
        simp only [Fintype.card_fin] at hu; rw [← h1, ← hu, ← mul_assoc, one_div_mul_cancel hkpos.ne', one_mul]
      rw [hZunroll (fun j mb => ipBit mb.1 j i (mb.2 i)) (fun _ mb => mb.1),
        hZunroll (fun _ mb => mb.1) (fun j mb => ipBit mb.1 j i (mb.2 i)),
        ← mul_add, ← Finset.sum_add_distrib, show (1 / (6 * (k : ℝ))) = (1 / (k : ℝ)) * (1 / 6) by ring, mul_assoc]
      refine mul_le_mul_of_nonneg_left (by
        rw [Finset.mul_sum]; refine le_trans (Finset.sum_le_sum fun j hj => ?_) (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.erase_subset i Finset.univ) fun _ _ _ => add_nonneg (rvCondInfo_nonneg ..) (rvCondInfo_nonneg ..))
        have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm; obtain ⟨hc1, hc2⟩ := claim20_bayes_hellinger prot w hij
        linarith [hellingerSq_le_two_add (activeLocalViewDist prot w i false false j)
            (activeLocalViewDist prot w i true false j) (activeLocalViewDist prot w i true true j),
          lemma18_diagonal_disj2 prot w hij, lemma19_eq38_repaired_disj2 prot w hij]) (by positivity)
    have hview_eq : ∀ ω : (Fin 2 × (Fin 2 → ColLatent k)) × (prot.PrivCoord × ∀ p, prot.PrivCoin p),
        prot.localView i (colsToZeta ω.1.1 ω.1.2).2.2.2 ω.2.1 ω.2.2 = mkView i (eW ω).1 (eW ω).2.1 :=
      fun ⟨⟨w, C⟩, c⟩ => by
        dsimp only [colsToZeta, eW, Equiv.coe_fn_mk, mkView, CoordPrivProto.localView]; congr 3
        funext p r; rcases eq_or_eq_otherCol w r with hr | hr <;> subst hr <;> simp [otherCol_ne]
    have hWunroll : ∀ {A C D G : Type} [Fintype A] [Nonempty A] [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]
        [Fintype G] (fA : ColLatent k → A) (fC : ColLatent k → C) (fD : ColLatent k → D)
        (gA : ZetaSample k 2 → A) (gC : ZetaSample k 2 → G),
        (∀ ω₁ ω₂ : (Fin 2 × (Fin 2 → ColLatent k)) × (prot.PrivCoord × ∀ p, prot.PrivCoin p),
          gC (colsToZeta ω₁.1.1 ω₁.1.2) = gC (colsToZeta ω₂.1.1 ω₂.1.2) ↔
          ((eW ω₁).1, (fD (eW ω₁).2.2, fC (eW ω₁).2.1.1)) = ((eW ω₂).1, (fD (eW ω₂).2.2, fC (eW ω₂).2.1.1))) →
        (∀ ω₁ ω₂ : (Fin 2 × (Fin 2 → ColLatent k)) × (prot.PrivCoord × ∀ p, prot.PrivCoin p),
          ((eW ω₁).1, (fD (eW ω₁).2.2, fC (eW ω₁).2.1.1)) = ((eW ω₂).1, (fD (eW ω₂).2.2, fC (eW ω₂).2.1.1)) →
          (gA (colsToZeta ω₁.1.1 ω₁.1.2) = gA (colsToZeta ω₂.1.1 ω₂.1.2) ↔ fA (eW ω₁).2.1.1 = fA (eW ω₂).2.1.1)) →
        rvCondInfo μLat (fun ω => gA (colsToZeta ω.1.1 ω.1.2))
          (fun ω => prot.localView i (colsToZeta ω.1.1 ω.1.2).2.2.2 ω.2.1 ω.2.2)
          (fun ω => gC (colsToZeta ω.1.1 ω.1.2)) =
        (1 / 2 : ℝ) * ∑ w : Fin 2, rvCondInfo νCol (fun ω => fA ω.1) (mkView i w) (fun ω => fC ω.1) :=
      fun fA fC fD gA gC hCfib hAfib => by
        rw [show rvCondInfo μLat (fun ω => gA (colsToZeta ω.1.1 ω.1.2))
              (fun ω => prot.localView i (colsToZeta ω.1.1 ω.1.2).2.2.2 ω.2.1 ω.2.2)
              (fun ω => gC (colsToZeta ω.1.1 ω.1.2)) =
              rvCondInfo (prodProbDist (unifDist (Fin 2)) (prodProbDist νCol (colLatentDist k)))
                (fun ω => fA ω.2.1.1) (fun ω => mkView i ω.1 ω.2.1) (fun ω => (ω.1, (fD ω.2.2, fC ω.2.1.1))) by
            rw [← hWpush, rvCondInfo_pushDist]; dsimp only [Function.comp_def]
            rw [← rvCondInfo_congr_cond _ _ _ _ _ hCfib, rvCondInfo_congr_left_given_cond _ _ _ _ _ hAfib]
            exact congrArg (fun g => rvCondInfo μLat _ g _) (funext hview_eq)]
        have hu := card_mul_rvCondInfo_unif_fst (prodProbDist νCol (colLatentDist k))
          (fun _ ω => fA ω.1.1) (fun w ω => mkView i w ω.1) (fun _ ω => (fD ω.2, fC ω.1.1))
        simp only [Fintype.card_fin, Nat.cast_ofNat] at hu
        have hdrop : ∀ w : Fin 2, rvCondInfo (prodProbDist νCol (colLatentDist k))
            (fun ω => fA ω.1.1) (fun ω => mkView i w ω.1) (fun ω => (fD ω.2, fC ω.1.1)) =
            rvCondInfo νCol (fun ω => fA ω.1) (mkView i w) (fun ω => fC ω.1) := fun w => by
          have h := rvCondInfo_drop_indep_cond νCol (pushDist fD (colLatentDist k))
            (fun ω => fA ω.1) (mkView i w) (fun ω => fC ω.1)
          rwa [← pushDist_prod_right (g := fD) νCol (colLatentDist k), rvCondInfo_pushDist] at h
        simp_rw [hdrop] at hu; linarith
    have h1 := hWunroll (fun c : ColLatent k => ipBit c.1.1 c.1.2 i (c.2 i)) (fun c => c.1) (fun c => c.1)
      (fun s => maskAt s.2.2.1 (s.2.2.2 i) (otherCol s.2.2.1)) (fun s => (s.1, s.2.1, s.2.2.1))
      (fun ⟨⟨w₁, _⟩, _⟩ ⟨⟨w₂, _⟩, _⟩ => by
        simp only [colsToZeta, eW, Equiv.coe_fn_mk, Prod.ext_iff, funext_iff]; exact
          ⟨fun ⟨hm, hz, hw⟩ => by subst hw; exact ⟨rfl, ⟨hm w₁, hz w₁⟩, hm (otherCol w₁), hz (otherCol w₁)⟩,
           fun ⟨hw, ⟨hmw, hzw⟩, hmo, hzo⟩ => by subst hw; exact
             ⟨fun r => by rcases eq_or_eq_otherCol w₁ r with hr | hr <;> subst hr <;> assumption,
              fun r => by rcases eq_or_eq_otherCol w₁ r with hr | hr <;> subst hr <;> assumption, rfl⟩⟩)
      (fun ⟨⟨w₁, _⟩, _⟩ ⟨⟨w₂, _⟩, _⟩ hc => by
        have hw : w₁ = w₂ := (Prod.mk.inj hc).1; subst hw; simp [colsToZeta, maskAt, eW, otherCol_ne w₁])
    have h2 := hWunroll (fun c : ColLatent k => c.1.1) (fun c => (ipBit c.1.1 c.1.2 i (c.2 i), c.1.2))
      (fun c => c.1.2) (fun s => maskAt s.2.2.1 s.1 (otherCol s.2.2.1)) (fun s => (s.2.2.2 i, s.2.1, s.2.2.1))
      (fun ⟨⟨w₁, _⟩, _⟩ ⟨⟨w₂, _⟩, _⟩ => by
        simp only [colsToZeta, eW, Equiv.coe_fn_mk, Prod.ext_iff, funext_iff]; exact
          ⟨fun ⟨hx, hz, hw⟩ => by subst hw; exact ⟨rfl, hz w₁, by simpa [otherCol_ne w₁] using hx (otherCol w₁),
             hz (otherCol w₁)⟩,
           fun ⟨hw, hzw, hxo, hzo⟩ => by subst hw; exact
             ⟨fun r => by rcases eq_or_eq_otherCol w₁ r with hr | hr <;> subst hr <;> simp [otherCol_ne, hxo],
              fun r => by rcases eq_or_eq_otherCol w₁ r with hr | hr <;> subst hr <;> assumption, rfl⟩⟩)
      (fun ⟨⟨w₁, _⟩, _⟩ ⟨⟨w₂, _⟩, _⟩ hc => by
        have hw : w₁ = w₂ := (Prod.mk.inj hc).1; subst hw; simp [colsToZeta, maskAt, eW, otherCol_ne w₁])
    have hmask : ∀ {C : Type} [Fintype C] (v : ZetaSample k 2 → Fin 2 → Bool)
        (fC : ZetaSample k 2 → C) (hw : ∀ s₁ s₂, fC s₁ = fC s₂ → s₁.2.2.1 = s₂.2.2.1),
        rvCondInfo μLat ((fun ω => maskAt ω.1.2.2.1 (v ω.1)) ∘ fun ω => (colsToZeta ω.1.1 ω.1.2, ω.2))
          ((fun ω => prot.localView i ω.1.2.2.2 ω.2.1 ω.2.2) ∘ fun ω => (colsToZeta ω.1.1 ω.1.2, ω.2))
          ((fun ω => fC ω.1) ∘ fun ω => (colsToZeta ω.1.1 ω.1.2, ω.2)) =
        rvCondInfo μLat (fun ω => maskAt (colsToZeta ω.1.1 ω.1.2).2.2.1
            (v (colsToZeta ω.1.1 ω.1.2)) (otherCol (colsToZeta ω.1.1 ω.1.2).2.2.1))
          (fun ω => prot.localView i (colsToZeta ω.1.1 ω.1.2).2.2.2 ω.2.1 ω.2.2)
          (fun ω => fC (colsToZeta ω.1.1 ω.1.2)) := fun v fC hw =>
      rvCondInfo_congr_left_given_cond _ _ _ _ _ fun ⟨⟨w₁, _⟩, _⟩ ⟨⟨w₂, _⟩, _⟩ hc => by
        have hweq : w₁ = w₂ := hw _ _ hc; subst hweq
        have hwc : ∀ C : Fin 2 → ColLatent k, (colsToZeta w₁ C).2.2.1 = w₁ := fun _ => rfl
        simp only [Function.comp_def, maskAt, hwc, funext_iff, otherCol_ne w₁, ↓reduceIte]
        exact ⟨fun h => by simpa [otherCol_ne w₁] using h (otherCol w₁),
          fun h r => by rcases eq_or_eq_otherCol w₁ r with hr | hr <;> subst hr <;> simp [otherCol_ne, h]⟩
    rw [hmask (fun s => s.2.2.2 i) (fun s => (s.1, s.2.1, s.2.2.1)) (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
      hmask (fun s => s.1) (fun s => (s.2.2.2 i, s.2.1, s.2.2.1)) (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
      h1, h2, ← mul_add, ← Finset.sum_add_distrib, Fin.sum_univ_two, Finset.sum_add_distrib, mul_add]
    have h12 : (1 / (12 * (k : ℝ))) = (1 / 2 : ℝ) * (1 / (6 * (k : ℝ))) := by ring
    rw [h12]; linarith [hperW 0, hperW 1]
  let F : Fin k → Fin k → ℝ := fun i j =>
    hellingerSq (prot.transcriptDist (plantedColInput 1 (zeroAtTwoCol i j)))
      (prot.transcriptDist (plantedColInput 1 (zeroAtCol j))) +
    hellingerSq (prot.transcriptDist (plantedColInput 0 (zeroAtTwoCol i j)))
      (prot.transcriptDist (plantedColInput 0 (zeroAtCol j)))
  have hsum_pic : (1 / (12 * (k : ℝ))) * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, F i j ≤ partialIC prot := by
    unfold partialIC; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => hplayer i
  have hsymm : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, F i j = ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, F j i := by
    have h1 : ∀ g : Fin k → Fin k → ℝ, (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g i j) =
        ∑ i : Fin k, ∑ j : Fin k, if j ≠ i then g i j else 0 := fun g => Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
    rw [h1 F, h1 (fun i j => F j i), Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by by_cases h : i = j <;> simp [h, Ne.symm]
  have hpair_ge : ∀ i j : Fin k, i ≠ j → (1 - 2 * δ) ^ 2 / 8 ≤ F i j + F j i := fun i j hij => by
    have hz_symm : zeroAtTwoCol i j = zeroAtTwoCol j i := funext fun p => by
      dsimp only [zeroAtTwoCol]; by_cases h1 : p = i <;> by_cases h2 : p = j <;> simp [h1, h2]
    have hcol : ∀ w : Fin 2, hellingerSq (prot.transcriptDist (plantedColInput w (allOnesCol k)))
          (prot.transcriptDist (plantedColInput w (zeroAtTwoCol i j))) ≤
        2 * (hellingerSq (prot.transcriptDist (plantedColInput w (zeroAtTwoCol i j)))
              (prot.transcriptDist (plantedColInput w (zeroAtCol j))) +
            hellingerSq (prot.transcriptDist (plantedColInput w (zeroAtTwoCol j i)))
              (prot.transcriptDist (plantedColInput w (zeroAtCol i)))) := fun w => by
      have htri := hellingerSq_le_two_add (prot.transcriptDist (plantedColInput w (zeroAtCol i)))
        (prot.transcriptDist (plantedColInput w (zeroAtTwoCol i j)))
        (prot.transcriptDist (plantedColInput w (zeroAtCol j)))
      rw [hellingerSq_symm (prot.transcriptDist (plantedColInput w (zeroAtCol i)))
        (prot.transcriptDist (plantedColInput w (zeroAtTwoCol i j)))] at htri
      have hcp := lemma16_cut_paste prot (fun p => decide (p = j))
        (plantedColInput w (zeroAtCol i)) (plantedColInput w (zeroAtCol j))
      rw [show mixInputs (fun p => decide (p = j)) (plantedColInput w (zeroAtCol i))
            (plantedColInput w (zeroAtCol j)) = plantedColInput w (allOnesCol k) from funext fun p => funext fun r => by
          dsimp only [mixInputs]; by_cases hp : p = j <;> [subst hp; skip] <;>
            by_cases hr : r = w <;> simp [plantedColInput, zeroAtCol, allOnesCol, hr, hij.symm, *],
        show mixInputs (fun p => decide (p = j)) (plantedColInput w (zeroAtCol j))
            (plantedColInput w (zeroAtCol i)) = plantedColInput w (zeroAtTwoCol i j) from
          funext fun p => funext fun r => by
            dsimp only [mixInputs]; by_cases hp : p = j
            · subst hp; by_cases hr : r = w <;> simp [plantedColInput, zeroAtCol, zeroAtTwoCol, hr]
            · by_cases hr : r = w <;> by_cases hpi : p = i <;>
                simp [plantedColInput, zeroAtCol, zeroAtTwoCol, hr, hp, hpi, hij]] at hcp
      rw [← hcp, ← hz_symm]; linarith
    have htri2 := hellingerSq_le_two_add (prot.transcriptDist (plantedColInput 1 (zeroAtTwoCol i j)))
      (prot.transcriptDist (plantedColInput 1 (allOnesCol k)))
      (prot.transcriptDist (plantedColInput 0 (zeroAtTwoCol i j)))
    rw [hellingerSq_symm (prot.transcriptDist (plantedColInput 1 (zeroAtTwoCol i j)))
      (prot.transcriptDist (plantedColInput 1 (allOnesCol k)))] at htri2
    have hpyth := lemma17_pythagorean prot (fun p => decide (p = j))
      (plantedColInput 1 (zeroAtTwoCol i j)) (plantedColInput 0 (zeroAtTwoCol i j))
    rw [show mixInputs (fun p => decide (p = j)) (plantedColInput 0 (zeroAtTwoCol i j))
          (plantedColInput 1 (zeroAtTwoCol i j)) = twoColInput (zeroAtCol i) (zeroAtCol j) from
        funext fun p => funext fun r => by
          dsimp only [mixInputs]; by_cases hp : p = j <;> [subst hp; skip] <;>
            fin_cases r <;> simp [plantedColInput, twoColInput, zeroAtCol, zeroAtTwoCol, hij.symm, *],
      show mixInputs (fun p => decide (p = j)) (plantedColInput 1 (zeroAtTwoCol i j))
          (plantedColInput 0 (zeroAtTwoCol i j)) = twoColInput (zeroAtCol j) (zeroAtCol i) from
        funext fun p => funext fun r => by
          dsimp only [mixInputs]; by_cases hp : p = j <;> [subst hp; skip] <;>
            fin_cases r <;> simp [plantedColInput, twoColInput, zeroAtCol, zeroAtTwoCol, hij.symm, *]] at hpyth
    obtain ⟨he1, he2, he3, he4⟩ := cm15Disj2_basis_evals i j
    have hf1 := fact15_repaired_hellinger_ge prot (cm15Disj k 2) hδ hprot
      (x := plantedColInput 1 (zeroAtTwoCol i j)) (y := twoColInput (zeroAtCol i) (zeroAtCol j)) (by
        rw [show plantedColInput 1 (zeroAtTwoCol i j) = twoColInput (zeroAtTwoCol i j) (allOnesCol k) from
          funext fun _ => funext fun r => by fin_cases r <;> simp [plantedColInput, twoColInput, allOnesCol], he1, he3]
        decide)
    have hf2 := fact15_repaired_hellinger_ge prot (cm15Disj k 2) hδ hprot
      (x := twoColInput (zeroAtCol j) (zeroAtCol i)) (y := plantedColInput 0 (zeroAtTwoCol i j)) (by
        rw [show plantedColInput 0 (zeroAtTwoCol i j) = twoColInput (allOnesCol k) (zeroAtTwoCol i j) from
          funext fun _ => funext fun r => by fin_cases r <;> simp [plantedColInput, twoColInput, allOnesCol], he4, he2]
        decide)
    have hc0 := hcol 0; have hc1 := hcol 1
    rw [show plantedColInput 0 (allOnesCol k) = plantedColInput 1 (allOnesCol k) from
      funext fun _ => funext fun r => by fin_cases r <;> simp [plantedColInput, allOnesCol]] at hc0
    dsimp only [F]; linarith
  have hcard_hdbl : (k : ℝ) * (k - 1 : ℝ) * ((1 - 2 * δ) ^ 2 / 8) ≤
      2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, F i j := by
    rw [← (show ∑ i : Fin k, ∑ _ ∈ Finset.univ.erase i, ((1 - 2 * δ) ^ 2 / 8) =
        (k : ℝ) * (k - 1 : ℝ) * ((1 - 2 * δ) ^ 2 / 8) by
      simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, Finset.card_univ, Fintype.card_fin]
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring),
      two_mul (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, F i j)]
    nth_rw 2 [hsymm]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j hj => hpair_ge i j (Finset.mem_erase.mp hj).1.symm
  have hL : (1 / (24 * (k : ℝ))) * ((k : ℝ) * (k - 1 : ℝ) * ((1 - 2 * δ) ^ 2 / 8)) =
      ((k - 1 : ℝ) / 192) * (1 - 2 * δ) ^ 2 := by field_simp [hkpos.ne']; ring
  have hR : (1 / (24 * (k : ℝ))) * (2 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, F i j) =
      (1 / (12 * (k : ℝ))) * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, F i j := by field_simp [hkpos.ne']; ring
  linarith [mul_le_mul_of_nonneg_left hcard_hdbl (by positivity : (0 : ℝ) ≤ 1 / (24 * (k : ℝ)))]

end PNP.CM15CoordHellingerDisj2Core
