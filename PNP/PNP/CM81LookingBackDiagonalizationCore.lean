/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CM81MachineAndRedModelCore

/-!
# Chew–Machtey (1981): Complexity Classes, Reducibilities & Looking-Back Delayed Diagonalization

This module develops the uniform complexity classes (`InP`, `InNP`, `InE`, `ComputableLang`),
polynomial-time many-one and Turing reducibilities (`PolyManyOneRed`, `PolyTuringRed`), closure
properties (`A ∩ G ∈ InP(A)`), canonical `NP`-complete `npCompleteLang`, and the Chew–Machtey
(1981) looking-back delayed diagonalization engine (`cm81LookBackStage`, `cm81GateLang`,
`cm81SliceLang`, and `cm81_lookback_uniform_gap`) for:

> Paul Chew & Michael Machtey,
> *"A note on structure and looking back applied to the relative complexity of computable
> functions"*,
> *Journal of Computer and System Sciences* **22**(1):53–59 (February 1981),
> `doi:10.1016/0022-0000(81)90021-0`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CM81

/-! ## Section 3: Complexity Classes, Reducibilities & Closure Properties -/

/-- A language `L` is computable (decidable) by an oracle-free `WordProg` halting on all inputs. -/
def ComputableLang (L : Lang) : Prop :=
  ∃ p : WordProg, OracleFree p ∧ ∀ x : Word, ∃ b u : ℕ, evalWP p emptyOracle x b = some (L x, u)

/-- Uniform deterministic polynomial-time class `InP` (oracle-free `WordProg` with polynomial clock). -/
def InP (L : Lang) : Prop :=
  ∃ (p : WordProg) (c k : ℕ), OracleFree p ∧
    ∀ x : Word, ∃ u : ℕ, evalWP p emptyOracle x (c * (x.length + 1) ^ k) = some (L x, u)

/-- Uniform nondeterministic polynomial-time class `InNP`. -/
def InNP (L : Lang) : Prop :=
  ∃ (v : WordProg) (c k : ℕ), OracleFree v ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ k ∧
        ∃ u : ℕ, evalWP v emptyOracle (pairWord x w) (c * (x.length + 1) ^ k) = some (true, u)

/-- Uniform deterministic linear-exponential time class `InE = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop :=
  ∃ (p : WordProg) (c : ℕ), OracleFree p ∧
    ∀ x : Word, ∃ u : ℕ, evalWP p emptyOracle x (2 ^ (c * (x.length + 1))) = some (L x, u)

/-- Polynomial-time computable word function witnessed by a concrete `WordTrans`. -/
def PolyFn (f : Word → Word) : Prop :=
  ∃ (t : WordTrans) (c k : ℕ),
    ∀ x : Word, ∃ u : ℕ, evalTrans t x (c * (x.length + 1) ^ k) = some (f x, u)

/-- Polynomial-time many-one reducibility `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, A x = B (f x)

/-- Uniform polynomial-time Turing reducibility `A ≤_T^p B` (equivalently `A ∈ P(B)`). -/
def PolyTuringRed (A B : Lang) : Prop :=
  ∃ (p : WordProg) (c k : ℕ),
    ∀ x : Word, ∃ u : ℕ, evalWP p B x (c * (x.length + 1) ^ k) = some (A x, u)

/-- Relativized polynomial-time class `InP(B)` (alias of `PolyTuringRed · B`). -/
abbrev InPRel (B A : Lang) : Prop := PolyTuringRed A B

/-- Every polynomial-time function satisfies a polynomial output-length bound. -/
theorem polyFn_length_bound {f : Word → Word} (hf : PolyFn f) :
    ∃ c k : ℕ, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ k := by
  rcases hf with ⟨t, c, k, ht⟩
  refine ⟨c, k, fun x => ?_⟩
  rcases ht x with ⟨u, hu⟩
  have hb := evalTrans_bounds hu; omega

/-- Polynomial composition bound: for any `c₁, k₁, c₂, k₂`, there exist `C, K` such that
`c₂ * (c₁ * (n + 1)^k₁ + 1)^k₂ ≤ C * (n + 1)^K` for all `n`. -/
theorem poly_comp_bound (c₁ k₁ c₂ k₂ : ℕ) :
    ∃ C K : ℕ, ∀ n : ℕ, c₂ * (c₁ * (n + 1) ^ k₁ + 1) ^ k₂ ≤ C * (n + 1) ^ K := by
  refine ⟨c₂ * (c₁ + 1) ^ k₂, k₁ * k₂, fun n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ k₁ := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbase : c₁ * (n + 1) ^ k₁ + 1 ≤ (c₁ + 1) * (n + 1) ^ k₁ := by nlinarith
  have hpow : (c₁ * (n + 1) ^ k₁ + 1) ^ k₂ ≤ ((c₁ + 1) * (n + 1) ^ k₁) ^ k₂ :=
    Nat.pow_le_pow_left hbase k₂
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc c₂ * (c₁ * (n + 1) ^ k₁ + 1) ^ k₂
    _ ≤ c₂ * ((c₁ + 1) ^ k₂ * (n + 1) ^ (k₁ * k₂)) := Nat.mul_le_mul_left c₂ hpow
    _ = (c₂ * (c₁ + 1) ^ k₂) * (n + 1) ^ (k₁ * k₂) := by ring

/-- `InP L` implies `ComputableLang L`. -/
theorem inP_computable {L : Lang} (hL : InP L) : ComputableLang L := by
  rcases hL with ⟨p, c, k, hof, hp⟩
  exact ⟨p, hof, fun x => let ⟨u, hu⟩ := hp x; ⟨c * (x.length + 1) ^ k, u, hu⟩⟩

/-- `InE L` implies `ComputableLang L`. -/
theorem inE_computable {L : Lang} (hL : InE L) : ComputableLang L := by
  rcases hL with ⟨p, c, hof, hp⟩
  exact ⟨p, hof, fun x => let ⟨u, hu⟩ := hp x; ⟨2 ^ (c * (x.length + 1)), u, hu⟩⟩

/-- `InP L` implies `InE L`. -/
theorem inP_subset_inE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨p, c, k, hof, hp⟩
  obtain ⟨N₀, hN₀⟩ := poly_le_two_pow c k
  refine ⟨p, N₀ + 1, hof, fun x => ?_⟩
  rcases hp x with ⟨u, hu⟩
  refine ⟨u, evalWP_mono hu ?_⟩
  have hge : N₀ ≤ (N₀ + 1) * (x.length + 1) := by nlinarith
  have hstep1 : c * (x.length + 1) ^ k ≤ c * ((N₀ + 1) * (x.length + 1) + 1) ^ k :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by nlinarith) k)
  exact le_trans hstep1 (hN₀ _ hge)

/-- `InP L` implies `InNP L`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨p, c, k, hof, hp⟩
  refine ⟨.precompT .projLeftT p, c + 4, max k 1, hof, fun x => ?_⟩
  rcases hp x with ⟨u, hu⟩
  have hub := evalWP_bounds hu
  have hm1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right k 1)
  have hmk : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_left k 1)
  constructor
  · intro hLx
    refine ⟨[], Nat.zero_le _, 1 + ((pairWord x []).length + 1) + u, ?_⟩
    have hbudget : 1 + ((pairWord x []).length + 1) + c * (x.length + 1) ^ k ≤
        (c + 4) * (x.length + 1) ^ max k 1 := by simp only [pairWord_length, List.length_nil]; nlinarith
    have hstep : evalWP (.precompT .projLeftT p) emptyOracle (pairWord x [])
        ((pairWord x []).length + 1 + c * (x.length + 1) ^ k + 1) =
        some (true, 1 + ((pairWord x []).length + 1) + u) := by
      simp only [evalWP, evalWPWith]
      have hproj : evalTrans .projLeftT (pairWord x [])
          ((pairWord x []).length + 1 + c * (x.length + 1) ^ k) =
          some (x, (pairWord x []).length + 1) := by
        rw [show (pairWord x []).length + 1 + c * (x.length + 1) ^ k =
          ((pairWord x []).length + c * (x.length + 1) ^ k) + 1 by omega]
        simp only [evalTrans, unpairWord_pairWord, show (pairWord x []).length + 1 ≤
          (pairWord x []).length + c * (x.length + 1) ^ k + 1 by omega, ↓reduceIte]
      rw [hproj]; dsimp only
      rw [show (pairWord x []).length + 1 + c * (x.length + 1) ^ k -
        ((pairWord x []).length + 1) = c * (x.length + 1) ^ k by omega]
      rw [hLx] at hu; exact congrArg (fun r => match r with
        | some (vq, uq) => some (vq, 1 + ((pairWord x []).length + 1) + uq)
        | none => none) hu
    exact evalWP_mono hstep (by omega)
  · rintro ⟨w, _, uw, huw⟩
    have hproj : evalTrans .projLeftT (pairWord x w) ((pairWord x w).length + 1) =
        some (x, (pairWord x w).length + 1) := by simp [evalTrans]
    have hbig : evalWP (.precompT .projLeftT p) emptyOracle (pairWord x w)
        ((pairWord x w).length + 1 + c * (x.length + 1) ^ k + 1) =
        some (L x, 1 + ((pairWord x w).length + 1) + u) := by
      simp only [evalWP, evalWPWith]
      rw [evalTrans_mono hproj (by omega)]; dsimp only
      rw [show (pairWord x w).length + 1 + c * (x.length + 1) ^ k -
        ((pairWord x w).length + 1) = c * (x.length + 1) ^ k by omega]
      exact congrArg (fun r => match r with
        | some (vq, uq) => some (vq, 1 + ((pairWord x w).length + 1) + uq)
        | none => none) hu
    exact (evalWP_det huw hbig).1.symm

/-- Constant languages lie in `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ => b) :=
  ⟨.constB b, 1, 0, trivial, fun _ => ⟨1, by simp [evalWP, evalWPWith]⟩⟩

/-- Closure of `InP` under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) := by
  rcases hL with ⟨p, c, k, hof, hp⟩
  refine ⟨.notP p, c + 1, k, hof, fun x => ?_⟩
  rcases hp x with ⟨u, hu⟩
  have h1 : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨u + 1, evalWP_mono (b₁ := c * (x.length + 1) ^ k + 1) ?_ (by nlinarith)⟩
  simp only [evalWP, evalWPWith, complLang] at hu ⊢
  rw [hu]

/-- Closure of `InP` under intersection. -/
theorem inP_inter {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (interLang L₁ L₂) := by
  rcases h₁ with ⟨p₁, c₁, k₁, hof₁, hp₁⟩
  rcases h₂ with ⟨p₂, c₂, k₂, hof₂, hp₂⟩
  let K := max k₁ k₂
  refine ⟨.andP p₁ p₂, c₁ + c₂ + 1, K, ⟨hof₁, hof₂⟩, fun x => ?_⟩
  rcases hp₁ x with ⟨u₁, hu₁⟩
  rcases hp₂ x with ⟨u₂, hu₂⟩
  have hb1 := evalWP_bounds hu₁
  have hk1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hk2 : (x.length + 1) ^ k₂ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  have hpos : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨1 + u₁ + u₂, evalWP_mono (b₁ := c₁ * (x.length + 1) ^ k₁ + c₂ * (x.length + 1) ^ k₂ + 1)
    ?_ (by nlinarith)⟩
  simp only [evalWP, evalWPWith, interLang]
  rw [evalWPWith_mono hu₁ (by omega)]; dsimp only
  rw [evalWPWith_mono hu₂ (by omega)]

/-- Closure of `InP` under union. -/
theorem inP_union {L₁ L₂ : Lang} (h₁ : InP L₁) (h₂ : InP L₂) : InP (unionLang L₁ L₂) := by
  rcases h₁ with ⟨p₁, c₁, k₁, hof₁, hp₁⟩
  rcases h₂ with ⟨p₂, c₂, k₂, hof₂, hp₂⟩
  let K := max k₁ k₂
  refine ⟨.orP p₁ p₂, c₁ + c₂ + 1, K, ⟨hof₁, hof₂⟩, fun x => ?_⟩
  rcases hp₁ x with ⟨u₁, hu₁⟩
  rcases hp₂ x with ⟨u₂, hu₂⟩
  have hb1 := evalWP_bounds hu₁
  have hk1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hk2 : (x.length + 1) ^ k₂ ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  have hpos : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨1 + u₁ + u₂, evalWP_mono (b₁ := c₁ * (x.length + 1) ^ k₁ + c₂ * (x.length + 1) ^ k₂ + 1)
    ?_ (by nlinarith)⟩
  simp only [evalWP, evalWPWith, unionLang]
  rw [evalWPWith_mono hu₁ (by omega)]; dsimp only
  rw [evalWPWith_mono hu₂ (by omega)]

/-- Every finite list language `fun x => ws.contains x` lies in `InP`. -/
theorem inP_mem_list (ws : List Word) : InP (fun x => ws.contains x) := by
  refine ⟨.memListP ws, ws.length + 2, 1, trivial, fun x => ?_⟩
  refine ⟨ws.length + x.length + 1, ?_⟩
  have hge : ws.length + x.length + 1 ≤ (ws.length + 2) * (x.length + 1) ^ 1 := by
    simp only [pow_one]; nlinarith
  have heq : evalWP (.memListP ws) emptyOracle x (ws.length + x.length + 1) =
      some (ws.contains x, ws.length + x.length + 1) := by
    rw [show ws.length + x.length + 1 = (ws.length + x.length) + 1 by rfl]
    simp [evalWP, evalWPWith]
  exact evalWP_mono heq hge

/-- Every language in `InP` is `≤_T^p`-reducible to any oracle `B`. -/
theorem inP_imp_polyTuringRed {A : Lang} (hA : InP A) (B : Lang) : PolyTuringRed A B := by
  rcases hA with ⟨p, c, k, hof, hp⟩
  refine ⟨p, c, k, fun x => ?_⟩
  rcases hp x with ⟨u, hu⟩
  exact ⟨u, by rw [evalWP_oracleFree_indep hof B emptyOracle]; exact hu⟩

/-- Reflexivity of `≤_m^p`. -/
theorem polyManyOneRed_refl (A : Lang) : PolyManyOneRed A A :=
  ⟨id, ⟨.idT, 1, 1, fun x => ⟨x.length + 1, by simp [evalTrans]⟩⟩, fun _ => rfl⟩

/-- Transitivity of `≤_m^p`. -/
theorem polyManyOneRed_trans {A B C : Lang} (hAB : PolyManyOneRed A B) (hBC : PolyManyOneRed B C) :
    PolyManyOneRed A C := by
  rcases hAB with ⟨f, ⟨tf, cf, kf, htf⟩, hred1⟩
  rcases hBC with ⟨g, ⟨tg, cg, kg, htg⟩, hred2⟩
  obtain ⟨C', K', hCK⟩ := poly_comp_bound cf kf cg kg
  let K := max kf K'
  refine ⟨fun x => g (f x), ⟨.compT tg tf, cf + C' + 2, K, fun x => ?_⟩, fun x => ?_⟩
  · rcases htf x with ⟨uf, huf⟩
    rcases htg (f x) with ⟨ug, hug⟩
    have hbf := evalTrans_bounds huf
    have hgf_le : cg * ((f x).length + 1) ^ kg ≤ C' * (x.length + 1) ^ K' :=
      le_trans (Nat.mul_le_mul_left cg (Nat.pow_le_pow_left (by omega) kg)) (hCK x.length)
    have hkf : (x.length + 1) ^ kf ≤ (x.length + 1) ^ K :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hK' : (x.length + 1) ^ K' ≤ (x.length + 1) ^ K :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have hpos : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
    refine ⟨1 + uf + ug, evalTrans_mono (b₁ := cf * (x.length + 1) ^ kf +
        C' * (x.length + 1) ^ K' + 1) ?_ (by nlinarith)⟩
    simp only [evalTrans]
    rw [evalTrans_mono huf (by omega)]; dsimp only
    rw [evalTrans_mono hug (by omega)]
  · rw [hred1, hred2]

/-- Every `≤_m^p` reduction implies a `≤_T^p` reduction. -/
theorem polyManyOneRed_imp_polyTuringRed {A B : Lang} (h : PolyManyOneRed A B) :
    PolyTuringRed A B := by
  rcases h with ⟨f, ⟨t, c, k, ht⟩, hred⟩
  refine ⟨.precompT t .querySelf, 2 * c + 2, k, fun x => ?_⟩
  rcases ht x with ⟨ut, hut⟩
  have hbt := evalTrans_bounds hut
  have hpos : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2c : 2 * c * (x.length + 1) ^ k = c * (x.length + 1) ^ k + c * (x.length + 1) ^ k := by ring
  refine ⟨1 + ut + ((f x).length + 1),
    evalWP_mono (b₁ := 2 * c * (x.length + 1) ^ k + 2) ?_ (by nlinarith)⟩
  rw [show 2 * c * (x.length + 1) ^ k + 2 = (2 * c * (x.length + 1) ^ k + 1) + 1 by omega]
  simp only [evalWP, evalWPWith]
  rw [evalTrans_mono hut (by omega)]; dsimp only
  have hrem : (f x).length + 1 ≤ 2 * c * (x.length + 1) ^ k + 1 - ut := by omega
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ 2 * c * (x.length + 1) ^ k + 1 - ut)
  rw [hr]; simp only [evalWPWith]; simp only [← hr, hrem, ↓reduceIte, hred x]

/-- Reflexivity of `≤_T^p`. -/
theorem polyTuringRed_refl (A : Lang) : PolyTuringRed A A :=
  polyManyOneRed_imp_polyTuringRed (polyManyOneRed_refl A)

/-- Transitivity of `≤_T^p` via `WordProg.withOracle` and `evalWPWith_stack_sound`. -/
theorem polyTuringRed_trans {A B C : Lang} (hAB : PolyTuringRed A B) (hBC : PolyTuringRed B C) :
    PolyTuringRed A C := by
  rcases hAB with ⟨p, cp, kp, hp⟩
  rcases hBC with ⟨q, cq, kq, hq⟩
  obtain ⟨C', K', hCK⟩ := poly_comp_bound cp kp (cq + 4) (max kq 1)
  refine ⟨.withOracle 1 0 (.precompT .projRightT q) p, (cp + 1) * (C' + 4) + 2, kp + K',
    fun x => ?_⟩
  rcases hp x with ⟨up, hup⟩
  have hbp := evalWP_bounds hup
  let bound := cp * (x.length + 1) ^ kp
  let Q := C' * (x.length + 1) ^ K' + 2
  have hSim : ∀ w : Word, w.length ≤ bound →
      ∃ uq : ℕ, evalWPWith C [] (.precompT .projRightT q)
        (pairWord (unary (1 * (x.length + 1) ^ 0)) w) Q = some (B w, uq) := by
    intro w hw
    rcases hq w with ⟨uw, huw⟩
    have hbw := evalWP_bounds huw
    have h1w : w.length + 1 ≤ (w.length + 1) ^ max kq 1 := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right kq 1)
    have hkw : (w.length + 1) ^ kq ≤ (w.length + 1) ^ max kq 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left kq 1)
    have hposw : 1 ≤ (w.length + 1) ^ max kq 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hplen : (pairWord (unary 1) w).length = w.length + 4 := by
      simp [pairWord_length, unary_length]; omega
    have hQge : (pairWord (unary 1) w).length + 1 + cq * (w.length + 1) ^ kq + 1 ≤ Q := by
      have h1 : (cq + 4) * (w.length + 1) ^ max kq 1 ≤ C' * (x.length + 1) ^ K' :=
        le_trans (Nat.mul_le_mul_left (cq + 4) (Nat.pow_le_pow_left (by omega) _)) (hCK x.length)
      dsimp [Q]; rw [hplen]; nlinarith
    refine ⟨1 + ((pairWord (unary 1) w).length + 1) + uw,
      evalWPWith_mono (b₁ := (pairWord (unary 1) w).length + 1 + cq * (w.length + 1) ^ kq + 1)
        ?_ (by simpa using hQge)⟩
    simp only [evalWPWith, Nat.pow_zero, Nat.mul_one]
    have hproj : evalTrans .projRightT (pairWord (unary 1) w)
        ((pairWord (unary 1) w).length + 1 + cq * (w.length + 1) ^ kq) =
        some (w, (pairWord (unary 1) w).length + 1) := by
      rw [show (pairWord (unary 1) w).length + 1 + cq * (w.length + 1) ^ kq =
        ((pairWord (unary 1) w).length + cq * (w.length + 1) ^ kq) + 1 by omega]
      simp only [evalTrans, unpairWord_pairWord, show (pairWord (unary 1) w).length + 1 ≤
        (pairWord (unary 1) w).length + cq * (w.length + 1) ^ kq + 1 by omega, ↓reduceIte]
    rw [hproj]; dsimp only
    rw [show (pairWord (unary 1) w).length + 1 + cq * (w.length + 1) ^ kq -
      ((pairWord (unary 1) w).length + 1) = cq * (w.length + 1) ^ kq by omega]
    exact congrArg (fun r => match r with
      | some (vq, uq) => some (vq, 1 + ((pairWord (unary 1) w).length + 1) + uq)
      | none => none) huw
  obtain ⟨u', hu', hle'⟩ := evalWPWith_stack_sound hSim hup (by dsimp [bound]; omega)
  have htot : up * (Q + 2) + 1 ≤ ((cp + 1) * (C' + 4) + 2) * (x.length + 1) ^ (kp + K') := by
    have hpow : (x.length + 1) ^ (kp + K') = (x.length + 1) ^ kp * (x.length + 1) ^ K' :=
      Nat.pow_add _ _ _
    have h1 : 1 ≤ (x.length + 1) ^ kp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2 : 1 ≤ (x.length + 1) ^ K' := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hup_le : up ≤ (cp + 1) * (x.length + 1) ^ kp := by nlinarith
    have hQ_le : Q + 2 ≤ (C' + 4) * (x.length + 1) ^ K' := by dsimp [Q]; nlinarith
    have hmul : up * (Q + 2) ≤
        ((cp + 1) * (x.length + 1) ^ kp) * ((C' + 4) * (x.length + 1) ^ K') :=
      Nat.mul_le_mul hup_le hQ_le
    calc up * (Q + 2) + 1
      _ ≤ ((cp + 1) * (x.length + 1) ^ kp) * ((C' + 4) * (x.length + 1) ^ K') + 1 := by omega
      _ = (cp + 1) * (C' + 4) * ((x.length + 1) ^ kp * (x.length + 1) ^ K') + 1 := by ring
      _ = (cp + 1) * (C' + 4) * (x.length + 1) ^ (kp + K') + 1 := by rw [hpow]
      _ ≤ _ := by have : 1 ≤ (x.length + 1) ^ (kp + K') := Nat.one_le_pow _ _ (Nat.succ_pos _)
                  nlinarith
  refine ⟨u' + 1, evalWP_mono (b₁ := up * (Q + 2) + 1) ?_ htot⟩
  simp only [evalWP, evalWPWith]
  have hu'' : evalWPWith C [(1 * (x.length + 1) ^ 0, .precompT .projRightT q)] p x
      (up * (Q + 2)) = some (A x, u') := by simpa only [List.nil_append] using hu'
  rw [hu'']

/-- Downward closure of `InP` under `≤_T^p`: `A ≤_T^p B` and `B ∈ InP` implies `A ∈ InP`. -/
theorem inP_of_polyTuringRed {A B : Lang} (hAB : PolyTuringRed A B) (hB : InP B) : InP A := by
  rcases hAB with ⟨p, cp, kp, hp⟩
  rcases hB with ⟨q, cq, kq, hofq, hq⟩
  obtain ⟨C', K', hCK⟩ := poly_comp_bound cp kp (cq + 4) (max kq 1)
  refine ⟨.withOracle 1 0 (.precompT .projRightT q) p, (cp + 1) * (C' + 4) + 2, kp + K', hofq,
    fun x => ?_⟩
  rcases hp x with ⟨up, hup⟩
  have hbp := evalWP_bounds hup
  let bound := cp * (x.length + 1) ^ kp
  let Q := C' * (x.length + 1) ^ K' + 2
  have hSim : ∀ w : Word, w.length ≤ bound →
      ∃ uq : ℕ, evalWPWith emptyOracle [] (.precompT .projRightT q)
        (pairWord (unary (1 * (x.length + 1) ^ 0)) w) Q = some (B w, uq) := by
    intro w hw
    rcases hq w with ⟨uw, huw⟩
    have h1w : w.length + 1 ≤ (w.length + 1) ^ max kq 1 := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right kq 1)
    have hkw : (w.length + 1) ^ kq ≤ (w.length + 1) ^ max kq 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left kq 1)
    have hposw : 1 ≤ (w.length + 1) ^ max kq 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hplen : (pairWord (unary 1) w).length = w.length + 4 := by
      simp [pairWord_length, unary_length]; omega
    have hQge : (pairWord (unary 1) w).length + 1 + cq * (w.length + 1) ^ kq + 1 ≤ Q := by
      have h1 : (cq + 4) * (w.length + 1) ^ max kq 1 ≤ C' * (x.length + 1) ^ K' :=
        le_trans (Nat.mul_le_mul_left (cq + 4) (Nat.pow_le_pow_left (by omega) _)) (hCK x.length)
      dsimp [Q]; rw [hplen]; nlinarith
    refine ⟨1 + ((pairWord (unary 1) w).length + 1) + uw,
      evalWPWith_mono (b₁ := (pairWord (unary 1) w).length + 1 + cq * (w.length + 1) ^ kq + 1)
        ?_ (by simpa using hQge)⟩
    simp only [evalWPWith, Nat.pow_zero, Nat.mul_one]
    have hproj : evalTrans .projRightT (pairWord (unary 1) w)
        ((pairWord (unary 1) w).length + 1 + cq * (w.length + 1) ^ kq) =
        some (w, (pairWord (unary 1) w).length + 1) := by
      rw [show (pairWord (unary 1) w).length + 1 + cq * (w.length + 1) ^ kq =
        ((pairWord (unary 1) w).length + cq * (w.length + 1) ^ kq) + 1 by omega]
      simp only [evalTrans, unpairWord_pairWord, show (pairWord (unary 1) w).length + 1 ≤
        (pairWord (unary 1) w).length + cq * (w.length + 1) ^ kq + 1 by omega, ↓reduceIte]
    rw [hproj]; dsimp only
    rw [show (pairWord (unary 1) w).length + 1 + cq * (w.length + 1) ^ kq -
      ((pairWord (unary 1) w).length + 1) = cq * (w.length + 1) ^ kq by omega]
    exact congrArg (fun r => match r with
      | some (vq, uq) => some (vq, 1 + ((pairWord (unary 1) w).length + 1) + uq)
      | none => none) huw
  obtain ⟨u', hu', hle'⟩ := evalWPWith_stack_sound hSim hup (by dsimp [bound]; omega)
  have htot : up * (Q + 2) + 1 ≤ ((cp + 1) * (C' + 4) + 2) * (x.length + 1) ^ (kp + K') := by
    have hpow : (x.length + 1) ^ (kp + K') = (x.length + 1) ^ kp * (x.length + 1) ^ K' :=
      Nat.pow_add _ _ _
    have h1 : 1 ≤ (x.length + 1) ^ kp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2 : 1 ≤ (x.length + 1) ^ K' := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hup_le : up ≤ (cp + 1) * (x.length + 1) ^ kp := by nlinarith
    have hQ_le : Q + 2 ≤ (C' + 4) * (x.length + 1) ^ K' := by dsimp [Q]; nlinarith
    have hmul : up * (Q + 2) ≤
        ((cp + 1) * (x.length + 1) ^ kp) * ((C' + 4) * (x.length + 1) ^ K') :=
      Nat.mul_le_mul hup_le hQ_le
    calc up * (Q + 2) + 1
      _ ≤ ((cp + 1) * (x.length + 1) ^ kp) * ((C' + 4) * (x.length + 1) ^ K') + 1 := by omega
      _ = (cp + 1) * (C' + 4) * ((x.length + 1) ^ kp * (x.length + 1) ^ K') + 1 := by ring
      _ = (cp + 1) * (C' + 4) * (x.length + 1) ^ (kp + K') + 1 := by rw [hpow]
      _ ≤ _ := by have : 1 ≤ (x.length + 1) ^ (kp + K') := Nat.one_le_pow _ _ (Nat.succ_pos _)
                  nlinarith
  refine ⟨u' + 1, evalWP_mono (b₁ := up * (Q + 2) + 1) ?_ htot⟩
  simp only [evalWP, evalWPWith]
  have hu'' : evalWPWith emptyOracle [(1 * (x.length + 1) ^ 0, .precompT .projRightT q)] p x
      (up * (Q + 2)) = some (A x, u') := by simpa only [List.nil_append] using hu'
  rw [hu'']

/-- Downward closure of `InP` under `≤_m^p`. -/
theorem inP_of_polyManyOneRed {A B : Lang} (hAB : PolyManyOneRed A B) (hB : InP B) : InP A :=
  inP_of_polyTuringRed (polyManyOneRed_imp_polyTuringRed hAB) hB

/-- Self-contained closure: for any `A` and any `G ∈ InP`, `A ∩ G ∈ InP(A)` (`A ∩ G ≤_T^p A`). -/
theorem inter_inP_polyTuringRed (A : Lang) {G : Lang} (hG : InP G) :
    PolyTuringRed (interLang A G) A := by
  rcases hG with ⟨pG, c, k, hof, hpG⟩
  refine ⟨.andP .querySelf pG, c + 3, max k 1, fun x => ?_⟩
  rcases hpG x with ⟨uG, huG⟩
  have hG_A : evalWP pG A x (c * (x.length + 1) ^ k) = some (G x, uG) := by
    rw [evalWP_oracleFree_indep hof A emptyOracle]; exact huG
  have h1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right k 1)
  have hk : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left k 1)
  have hpos : 1 ≤ (x.length + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨1 + (x.length + 1) + uG,
    evalWP_mono (b₁ := (x.length + 1) + c * (x.length + 1) ^ k + 1) ?_ (by nlinarith)⟩
  simp only [evalWP, evalWPWith, interLang]
  have hq : evalWPWith A [] .querySelf x ((x.length + 1) + c * (x.length + 1) ^ k) =
      some (A x, x.length + 1) := by
    rw [show (x.length + 1) + c * (x.length + 1) ^ k = (x.length + c * (x.length + 1) ^ k) + 1 by
      omega]
    simp only [evalWPWith, show x.length + 1 ≤ x.length + c * (x.length + 1) ^ k + 1 by omega,
      ↓reduceIte]
  rw [hq]; dsimp only
  rw [show (x.length + 1) + c * (x.length + 1) ^ k - (x.length + 1) =
    c * (x.length + 1) ^ k by omega]
  change (match evalWP pG A x (c * (x.length + 1) ^ k) with
    | some (v₂, u₂) => some (A x && v₂, 1 + (x.length + 1) + u₂)
    | none => none) = _
  rw [hG_A]

/-- Closure of `InNP` under intersection with any `G ∈ InP`: `A ∈ InNP → G ∈ InP → A ∩ G ∈ InNP`. -/
theorem inNP_inter_inP {A G : Lang} (hA : InNP A) (hG : InP G) : InNP (interLang A G) := by
  rcases hA with ⟨vA, cA, kA, hofA, hvA⟩
  rcases hG with ⟨pG, cG, kG, hofG, hpG⟩
  let e := encodeProg vA
  let tInst : WordTrans := .compT (.padUniversalT e cA kA) .projLeftT
  let tPair : WordTrans := .pairT tInst .projRightT
  let K := max (max kA kG) 1
  let C := 10 * e + 12 * cA + cG + 60
  refine ⟨.andP (.precompT .projLeftT pG) (.precompT tPair .univNPVerifier), C, K,
    ⟨hofG, trivial⟩, fun x => ?_⟩
  rcases hpG x with ⟨uG, huG⟩
  have hbg := evalWP_bounds huG
  let m := cA * (x.length + 1) ^ kA
  let inst := pairWord (unary e) (pairWord x (unary m))
  have hkA : (x.length + 1) ^ kA ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hkG : (x.length + 1) ^ kG ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have h1 : x.length + 1 ≤ (x.length + 1) ^ K := by
    have h := Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right (max kA kG) 1)
    simpa only [pow_one] using h
  have hpos : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  -- Helper: evaluate `.precompT .projLeftT pG` on `pairWord x w` for arbitrary `w`.
  have hLeft : ∀ w : Word,
      evalWP (.precompT .projLeftT pG) emptyOracle (pairWord x w)
        ((pairWord x w).length + 1 + cG * (x.length + 1) ^ kG + 1) =
        some (G x, 1 + ((pairWord x w).length + 1) + uG) := by
    intro w
    simp only [evalWP, evalWPWith]
    have hproj : evalTrans .projLeftT (pairWord x w)
        ((pairWord x w).length + 1 + cG * (x.length + 1) ^ kG) =
        some (x, (pairWord x w).length + 1) := by
      rw [show (pairWord x w).length + 1 + cG * (x.length + 1) ^ kG =
        ((pairWord x w).length + cG * (x.length + 1) ^ kG) + 1 by omega]
      simp only [evalTrans, unpairWord_pairWord, show (pairWord x w).length + 1 ≤
        (pairWord x w).length + cG * (x.length + 1) ^ kG + 1 by omega, ↓reduceIte]
    rw [hproj]; dsimp only
    rw [show (pairWord x w).length + 1 + cG * (x.length + 1) ^ kG -
      ((pairWord x w).length + 1) = cG * (x.length + 1) ^ kG by omega]
    exact congrArg (fun r => match r with
      | some (vq, uq) => some (vq, 1 + ((pairWord x w).length + 1) + uq)
      | none => none) huG
  -- Helper: evaluate `tPair` on `pairWord x w` for arbitrary `w`.
  have hTPair : ∀ w : Word,
      let u1 := 1 + ((pairWord x w).length + 1) + (inst.length + 1)
      let uT := 1 + u1 + ((pairWord x w).length + 1) + (pairWord inst w).length
      evalTrans tPair (pairWord x w) uT = some (pairWord inst w, uT) := by
    intro w
    let u1 := 1 + ((pairWord x w).length + 1) + (inst.length + 1)
    let uT := 1 + u1 + ((pairWord x w).length + 1) + (pairWord inst w).length
    have hprojL : evalTrans .projLeftT (pairWord x w) ((pairWord x w).length + 1) =
        some (x, (pairWord x w).length + 1) := by simp [evalTrans]
    have hpad : evalTrans (.padUniversalT e cA kA) x (inst.length + 1) =
        some (inst, inst.length + 1) := by
      simp [evalTrans, inst, m]
    have hInst : evalTrans tInst (pairWord x w) u1 = some (inst, u1) := by
      rw [show u1 = (((pairWord x w).length + 1) + (inst.length + 1)) + 1 by dsimp [u1]; omega]
      simp only [tInst, evalTrans]
      rw [evalTrans_mono hprojL (by omega)]; dsimp only
      rw [show (pairWord x w).length + 1 + (inst.length + 1) - ((pairWord x w).length + 1) =
        inst.length + 1 by omega, hpad]
      exact congrArg some (Prod.ext rfl (by dsimp [u1]; omega))
    have hprojR : evalTrans .projRightT (pairWord x w) ((pairWord x w).length + 1) =
        some (w, (pairWord x w).length + 1) := by simp [evalTrans]
    dsimp only
    rw [show 1 + u1 + ((pairWord x w).length + 1) + (pairWord inst w).length =
      (u1 + ((pairWord x w).length + 1) + (pairWord inst w).length) + 1 by omega]
    simp only [tPair, evalTrans]
    rw [evalTrans_mono hInst (by omega)]; dsimp only
    rw [evalTrans_mono hprojR (by omega)]; dsimp only
    simp only [show 1 + u1 + ((pairWord x w).length + 1) + (pairWord inst w).length ≤
      u1 + ((pairWord x w).length + 1) + (pairWord inst w).length + 1 by omega, ↓reduceIte]
    exact congrArg some (Prod.ext rfl (by omega))
  -- Helper: evaluate `.precompT tPair .univNPVerifier` on `pairWord x w` for arbitrary `w`.
  have hRight : ∀ w : Word,
      let u1 := 1 + ((pairWord x w).length + 1) + (inst.length + 1)
      let uT := 1 + u1 + ((pairWord x w).length + 1) + (pairWord inst w).length
      let uV := m + (pairWord inst w).length + 2
      evalWP (.precompT tPair .univNPVerifier) emptyOracle (pairWord x w) (1 + uT + uV) =
        some (if w.length ≤ m then
          ((evalWP vA emptyOracle (pairWord x w) m).map Prod.fst == some true) else false,
          1 + uT + uV) := by
    intro w
    let u1 := 1 + ((pairWord x w).length + 1) + (inst.length + 1)
    let uT := 1 + u1 + ((pairWord x w).length + 1) + (pairWord inst w).length
    let uV := m + (pairWord inst w).length + 2
    have hVer : evalWP .univNPVerifier emptyOracle (pairWord inst w) uV =
        some (if w.length ≤ m then
          ((evalWP vA emptyOracle (pairWord x w) m).map Prod.fst == some true) else false, uV) := by
      have hle : m + (pairWord inst w).length + 2 ≤ (m + (pairWord inst w).length + 1) + 1 := by
        omega
      rw [show uV = (m + (pairWord inst w).length + 1) + 1 by rfl]
      simp only [evalWP, evalWPWith, unpairWord_pairWord, inst, unary_length,
        decodeProg_encodeProg, e, hle, ↓reduceDIte]
      split_ifs <;> rfl
    dsimp only
    change evalWP (.precompT tPair .univNPVerifier) emptyOracle (pairWord x w) (1 + uT + uV) = _
    rw [show 1 + uT + uV = (uT + uV) + 1 by omega]
    simp only [evalWP, evalWPWith]
    rw [evalTrans_mono (hTPair w) (by omega)]; dsimp only
    rw [show uT + uV - uT = uV by omega]
    rw [show evalWPWith emptyOracle [] .univNPVerifier (pairWord inst w) uV =
      some (if w.length ≤ m then
        ((evalWP vA emptyOracle (pairWord x w) m).map Prod.fst == some true) else false, uV)
      from hVer]
    dsimp only
    exact congrArg some (Prod.ext rfl (by omega))
  unfold interLang
  constructor
  · intro hAG
    simp only [Bool.and_eq_true] at hAG
    rcases (hvA x).mp hAG.1 with ⟨w, hw, uA, huA⟩
    let u1 := 1 + ((pairWord x w).length + 1) + (inst.length + 1)
    let uT := 1 + u1 + ((pairWord x w).length + 1) + (pairWord inst w).length
    let uV := m + (pairWord inst w).length + 2
    let B1 := (pairWord x w).length + 1 + cG * (x.length + 1) ^ kG + 1
    let B2 := 1 + uT + uV
    have hpw : (pairWord x w).length ≤ 2 * x.length + 2 + m := by
      simp [pairWord_length]; omega
    have hinst : inst.length = 2 * e + 2 * x.length + m + 4 := by
      simp [inst, pairWord_length, unary_length]; omega
    have hpiw : (pairWord inst w).length ≤ 4 * e + 4 * x.length + 3 * m + 10 := by
      simp [pairWord_length, hinst]; omega
    have hbudget : B1 + B2 + 1 ≤ C * (x.length + 1) ^ K := by
      dsimp [B1, B2, uV, uT, u1, C, m] at *
      nlinarith
    have hstep : evalWP (.andP (.precompT .projLeftT pG) (.precompT tPair .univNPVerifier))
        emptyOracle (pairWord x w) (B1 + B2 + 1) =
        some (true, 1 + (1 + ((pairWord x w).length + 1) + uG) + B2) := by
      simp only [evalWP, evalWPWith]
      have hL := evalWPWith_mono (hLeft w) (by dsimp [B1, B2]; omega : B1 ≤ B1 + B2)
      have hL_rem : B2 ≤ B1 + B2 - (1 + ((pairWord x w).length + 1) + uG) := by
        dsimp [B1, B2]; omega
      have hR := evalWPWith_mono (hRight w) hL_rem
      rw [hL]; dsimp only; rw [hR, hAG.2]
      exact congrArg some (Prod.ext (by
        simp only [hw, ↓reduceIte, m, huA, Option.map_some, beq_self_eq_true, Bool.and_self]) rfl)
    exact ⟨w, le_trans hw (by dsimp [C, m]; nlinarith),
      1 + (1 + ((pairWord x w).length + 1) + uG) + B2, evalWP_mono hstep hbudget⟩
  · rintro ⟨w, _, u, hu⟩
    cases hb : C * (x.length + 1) ^ K with
    | zero => rw [hb] at hu; simp [evalWP, evalWPWith] at hu
    | succ b0 =>
      rw [hb] at hu; simp only [evalWP, evalWPWith] at hu
      cases h1' : evalWPWith emptyOracle [] (.precompT .projLeftT pG) (pairWord x w) b0 with
      | none => simp [h1'] at hu
      | some r₁ =>
        simp only [h1'] at hu
        cases h2' : evalWPWith emptyOracle [] (.precompT tPair .univNPVerifier)
            (pairWord x w) (b0 - r₁.2) with
        | none => simp [h2'] at hu
        | some r₂ =>
          simp only [h2', Option.some.injEq, Prod.mk.injEq] at hu
          have hboth : r₁.1 = true ∧ r₂.1 = true := by
            have := hu.1; simp only [Bool.and_eq_true] at this; exact this
          have hGtrue : G x = true := by
            have hdet := evalWP_det h1' (hLeft w)
            rw [← hdet.1]; exact hboth.1
          have hAtrue : A x = true := by
            have hdet := evalWP_det h2' (hRight w)
            have hr2 : (if w.length ≤ m then
                ((evalWP vA emptyOracle (pairWord x w) m).map Prod.fst == some true)
                else false) = true := by
              rw [← hdet.1]; exact hboth.2
            by_cases hwm : w.length ≤ m
            · simp only [hwm, ↓reduceIte, beq_iff_eq] at hr2
              cases hv : evalWP vA emptyOracle (pairWord x w) m with
              | none => simp [hv] at hr2
              | some rv =>
                rcases rv with ⟨bv, uv⟩
                simp only [hv, Option.map_some, Option.some.injEq] at hr2
                subst hr2
                exact (hvA x).mpr ⟨w, hwm, uv, hv⟩
            · simp [hwm] at hr2
          simp only [Bool.and_eq_true]; exact ⟨hAtrue, hGtrue⟩

/-- Closure of `InE` under intersection with any `G ∈ InP`. -/
theorem inE_inter_inP {A G : Lang} (hA : InE A) (hG : InP G) : InE (interLang A G) := by
  rcases hA with ⟨pA, cA, hofA, hpA⟩
  rcases inP_subset_inE hG with ⟨pG, cG, hofG, hpG⟩
  refine ⟨.andP pA pG, cA + cG + 2, ⟨hofA, hofG⟩, fun x => ?_⟩
  rcases hpA x with ⟨uA, huA⟩
  rcases hpG x with ⟨uG, huG⟩
  have hba := evalWP_bounds huA
  have hle1 : 2 ^ (cA * (x.length + 1)) + 2 ^ (cG * (x.length + 1)) + 1 ≤
      2 ^ ((cA + cG + 2) * (x.length + 1)) := by
    have h1 : 2 ^ (cA * (x.length + 1)) ≤ 2 ^ ((cA + cG) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h2 : 2 ^ (cG * (x.length + 1)) ≤ 2 ^ ((cA + cG) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h3 : 2 ^ ((cA + cG) * (x.length + 1) + 2) ≤ 2 ^ ((cA + cG + 2) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h4 : 2 ^ ((cA + cG) * (x.length + 1) + 2) = 4 * 2 ^ ((cA + cG) * (x.length + 1)) := by
      rw [Nat.pow_add]; ring
    have hpos : 1 ≤ 2 ^ ((cA + cG) * (x.length + 1)) := Nat.one_le_two_pow
    omega
  refine ⟨1 + uA + uG,
    evalWP_mono (b₁ := 2 ^ (cA * (x.length + 1)) + 2 ^ (cG * (x.length + 1)) + 1) ?_ hle1⟩
  simp only [evalWP, evalWPWith, interLang]
  have hremG : 2 ^ (cG * (x.length + 1)) ≤
      2 ^ (cA * (x.length + 1)) + 2 ^ (cG * (x.length + 1)) - uA := by omega
  rw [evalWPWith_mono huA (Nat.le_add_right _ _)]; dsimp only
  rw [evalWPWith_mono huG hremG]

/-- Closure of `ComputableLang` under intersection with any `G ∈ InP`. -/
theorem computable_inter_inP {A G : Lang} (hA : ComputableLang A) (hG : InP G) :
    ComputableLang (interLang A G) := by
  rcases hA with ⟨pA, hofA, hpA⟩
  rcases hG with ⟨pG, cG, kG, hofG, hpG⟩
  refine ⟨.andP pA pG, ⟨hofA, hofG⟩, fun x => ?_⟩
  rcases hpA x with ⟨bA, uA, huA⟩
  rcases hpG x with ⟨uG, huG⟩
  have hba := evalWP_bounds huA
  refine ⟨bA + cG * (x.length + 1) ^ kG + 1, 1 + uA + uG, ?_⟩
  simp only [evalWP, evalWPWith, interLang]
  rw [evalWPWith_mono huA (by omega)]; dsimp only
  rw [evalWPWith_mono huG (by omega)]

/-- Closure of `InP` under finite symmetric difference. -/
theorem inP_of_finite_diff {A B : Lang} (hA : InP A)
    (hfin : ∃ N : ℕ, ∀ x : Word, N ≤ x.length → A x = B x) : InP B := by
  rcases hfin with ⟨N, hN⟩
  let diff := (wordsUpTo N).filter (fun w => A w != B w)
  have hB_eq : B = xorLang A (fun x => diff.contains x) := by
    funext x
    unfold xorLang; dsimp only
    by_cases hlt : x.length ≤ N
    · have hmem : diff.contains x = (A x != B x) := by
        apply Bool.eq_iff_iff.mpr
        simp [diff, mem_wordsUpTo_iff, hlt]
      rw [hmem]
      cases A x <;> cases B x <;> rfl
    · have hnot : diff.contains x = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        simp [diff, mem_wordsUpTo_iff] at h
        exact hlt h.1
      rw [hnot, hN x (by omega)]
      cases B x <;> rfl
  rw [hB_eq]
  rcases hA with ⟨pA, cA, kA, hofA, hpA⟩
  rcases inP_mem_list diff with ⟨pD, cD, kD, hofD, hpD⟩
  let K := max kA kD
  refine ⟨.xorP pA pD, cA + cD + 1, K, ⟨hofA, hofD⟩, fun x => ?_⟩
  rcases hpA x with ⟨uA, huA⟩
  rcases hpD x with ⟨uD, huD⟩
  have hba := evalWP_bounds huA
  have hkA : (x.length + 1) ^ kA ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hkD : (x.length + 1) ^ kD ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  have hpos : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  refine ⟨1 + uA + uD,
    evalWP_mono (b₁ := cA * (x.length + 1) ^ kA + cD * (x.length + 1) ^ kD + 1) ?_ (by nlinarith)⟩
  simp only [evalWP, evalWPWith, xorLang]
  rw [evalWPWith_mono huA (by omega)]; dsimp only
  rw [evalWPWith_mono huD (by omega)]

/-- Canonical bounded-halting `NP`-complete language `npCompleteLang`. -/
def npCompleteLang (x : Word) : Bool :=
  let (eW, rest) := unpairWord x
  let (uW, mW) := unpairWord rest
  let m := mW.length
  (wordsUpTo m).any fun w =>
    ((evalWP (decodeProg eW.length) emptyOracle (pairWord uW w) m).map Prod.fst) == some true

/-- `npCompleteLang` belongs to `InNP` via `WordProg.univNPVerifier`. -/
theorem npCompleteLang_inNP : InNP npCompleteLang := by
  refine ⟨.univNPVerifier, 6, 1, trivial, fun x => ?_⟩
  have hm_le : (unpairWord (unpairWord x).2).2.length ≤ x.length :=
    le_trans (unpairWord_snd_length_le _) (unpairWord_snd_length_le x)
  unfold npCompleteLang; dsimp only
  simp only [List.any_eq_true, beq_iff_eq, mem_wordsUpTo_iff]
  constructor
  · rintro ⟨w, hw, hvw⟩
    refine ⟨w, by simp; omega, (unpairWord (unpairWord x).2).2.length + (pairWord x w).length + 2, ?_⟩
    have hpw : (pairWord x w).length = 2 * x.length + 2 + w.length := pairWord_length x w
    have hcost : (unpairWord (unpairWord x).2).2.length + (pairWord x w).length + 2 ≤
        6 * (x.length + 1) := by omega
    rw [show 6 * (x.length + 1) ^ 1 = (6 * (x.length + 1) - 1) + 1 by simp; omega]
    simp only [evalWP, evalWPWith, unpairWord_pairWord]
    simp only [show (unpairWord (unpairWord x).2).2.length + (pairWord x w).length + 2 ≤
      6 * (x.length + 1) - 1 + 1 by omega, ↓reduceDIte, hw, ↓reduceIte]
    simpa [evalWP] using congrArg (fun z => some (z == some true,
      (unpairWord (unpairWord x).2).2.length + (pairWord x w).length + 2)) hvw
  · rintro ⟨w, _, uw, huw⟩
    have hbig : evalWP .univNPVerifier emptyOracle (pairWord x w)
        ((unpairWord (unpairWord x).2).2.length + (pairWord x w).length + 2) =
        some (if w.length ≤ (unpairWord (unpairWord x).2).2.length then
          ((evalWP (decodeProg (unpairWord x).1.length) emptyOracle
            (pairWord (unpairWord (unpairWord x).2).1 w)
            (unpairWord (unpairWord x).2).2.length).map Prod.fst == some true)
          else false,
          (unpairWord (unpairWord x).2).2.length + (pairWord x w).length + 2) := by
      rw [show (unpairWord (unpairWord x).2).2.length + (pairWord x w).length + 2 =
        ((unpairWord (unpairWord x).2).2.length + (pairWord x w).length + 1) + 1 by omega]
      simp only [evalWP, evalWPWith, unpairWord_pairWord]
      split_ifs <;> first | rfl | omega
    have htrue := (evalWP_det huw hbig).1
    by_cases hle : w.length ≤ (unpairWord (unpairWord x).2).2.length
    · simp only [hle, ↓reduceIte] at htrue
      exact ⟨w, hle, beq_iff_eq.mp htrue.symm⟩
    · simp [hle] at htrue

/-- Every language in `InNP` reduces via `≤_m^p` to `npCompleteLang`. -/
theorem npCompleteLang_hard {L : Lang} (hL : InNP L) : PolyManyOneRed L npCompleteLang := by
  rcases hL with ⟨v, c, k, hof, hv⟩
  let e := encodeProg v
  refine ⟨fun x => pairWord (unary e) (pairWord x (unary (c * (x.length + 1) ^ k))),
    ⟨.padUniversalT e c k, 2 * e + c + 8, max k 1, fun x => ?_⟩, fun x => ?_⟩
  · let out := pairWord (unary e) (pairWord x (unary (c * (x.length + 1) ^ k)))
    have hmk : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hm1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right k 1)
    have h1 : 1 ≤ (x.length + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hle : out.length + 1 ≤ (2 * e + c + 8) * (x.length + 1) ^ max k 1 := by
      dsimp [out]; simp only [pairWord_length, unary_length]; nlinarith
    refine ⟨out.length + 1, evalTrans_mono (b₁ := out.length + 1) ?_ hle⟩
    simp [evalTrans, out]
  · apply Bool.eq_iff_iff.mpr
    simp only [npCompleteLang, unpairWord_pairWord, unary_length, decodeProg_encodeProg,
      List.any_eq_true, beq_iff_eq, mem_wordsUpTo_iff, e]
    constructor
    · intro hLx
      rcases (hv x).mp hLx with ⟨w, hw, u, hu⟩
      exact ⟨w, hw, by simp [hu]⟩
    · rintro ⟨w, hw, hmap⟩
      cases hres : evalWP v emptyOracle (pairWord x w) (c * (x.length + 1) ^ k) with
      | none => simp [hres] at hmap
      | some r =>
        rcases r with ⟨br, ur⟩
        simp only [hres, Option.map_some, Option.some.injEq] at hmap
        subst hmap
        exact (hv x).mpr ⟨w, hw, ur, hres⟩

/-- `npCompleteLang` belongs to `InE` via `WordProg.univNPDecider`. -/
theorem npCompleteLang_inE : InE npCompleteLang := by
  refine ⟨.univNPDecider, 4, trivial, fun x => ?_⟩
  have hm : (unpairWord (unpairWord x).2).2.length ≤ x.length :=
    le_trans (unpairWord_snd_length_le _) (unpairWord_snd_length_le x)
  let m := (unpairWord (unpairWord x).2).2.length
  let cost := (2 ^ (m + 1) + 1) * (m + x.length + 2)
  have hcost_pos : 1 ≤ cost := by dsimp [cost]; have : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow; nlinarith
  have hcost_le : cost ≤ 2 ^ (4 * (x.length + 1)) := by
    have h1 : 2 ^ (m + 1) + 1 ≤ 2 ^ (x.length + 2) := by
      have ha : 2 ^ (m + 1) ≤ 2 ^ (x.length + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hb : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_two_pow
      rw [Nat.pow_succ 2 (x.length + 1)]; omega
    have h2 : m + x.length + 2 ≤ 2 ^ (x.length + 2) := by
      have hlt : x.length + 2 < 2 ^ (x.length + 2) := Nat.lt_two_pow_self
      have h2x : 2 * (x.length + 1) ≤ 2 ^ (x.length + 2) := by
        have := Nat.lt_two_pow_self (n := x.length + 1)
        rw [Nat.pow_succ 2 (x.length + 1)]; omega
      omega
    have hmul : cost ≤ 2 ^ (x.length + 2) * 2 ^ (x.length + 2) := Nat.mul_le_mul h1 h2
    have hpow : 2 ^ (x.length + 2) * 2 ^ (x.length + 2) ≤ 2 ^ (4 * (x.length + 1)) := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans hmul hpow
  refine ⟨cost, evalWP_mono (b₁ := cost) ?_ hcost_le⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hcost_pos
  rw [hk]; simp only [evalWP, evalWPWith]; simp only [← hk, le_refl, ↓reduceDIte, npCompleteLang,
    evalWP, cost, m]

/-- Every `L ∈ InNP` is computable (decidable) by reducing to `npCompleteLang ∈ InE`. -/
theorem inNP_computable {L : Lang} (hL : InNP L) : ComputableLang L := by
  rcases npCompleteLang_hard hL with ⟨f, ⟨t, cf, kf, htf⟩, hred⟩
  rcases npCompleteLang_inE with ⟨pE, cE, hofE, hpE⟩
  refine ⟨.precompT t pE, hofE, fun x => ?_⟩
  rcases htf x with ⟨uf, huf⟩
  rcases hpE (f x) with ⟨uE, huE⟩
  have hbf := evalTrans_bounds huf
  have hremE : 2 ^ (cE * ((f x).length + 1)) ≤
      cf * (x.length + 1) ^ kf + 2 ^ (cE * ((f x).length + 1)) - uf := by omega
  refine ⟨cf * (x.length + 1) ^ kf + 2 ^ (cE * ((f x).length + 1)) + 1, 1 + uf + uE, ?_⟩
  simp only [evalWP, evalWPWith]
  rw [evalTrans_mono huf (Nat.le_add_right _ _)]; dsimp only
  rw [evalWPWith_mono huE hremE, hred x]

/-! ## Section 4: Chew–Machtey Looking-Back Delayed Diagonalization Engine -/

/-- One step of the Chew–Machtey uniform look-back simulator backed by `evalWP`. -/
def cm81LBStep (progA : WordProg) (t : ℕ) (st : LBState) : LBState :=
  lbStepWith (fun prog w b => evalWP prog emptyOracle w b) progA t st

/-- Execute `n` steps of the Chew–Machtey uniform look-back simulator starting from `⟨0, 0, 0⟩`. -/
def cm81LBRun (progA : WordProg) (n : ℕ) : LBState :=
  lbRunWith (fun prog w b => evalWP prog emptyOracle w b) progA n

/-- Current Chew–Machtey looking-back stage at input length `n`. -/
def cm81LookBackStage (progA : WordProg) (n : ℕ) : ℕ :=
  (cm81LBRun progA n).stage

/-- Exact stage-start length recorded by `cm81LBRun progA n`. -/
def cm81LookBackStart (progA : WordProg) (n : ℕ) : ℕ :=
  (cm81LBRun progA n).stageStart

/-- Channel-gating language `G_{progA, spec}`: accepts `x` iff `cm81LookBackStage progA |x|` is
even (`2 * u`) and channel `cm81Channel u` is selected by `spec`. -/
def cm81GateLang (progA : WordProg) (spec : ChannelSpec) : Lang :=
  fun x =>
    let s := cm81LookBackStage progA x.length
    (s % 2 == 0) && spec.eval (cm81Channel (s / 2))

/-- Chew–Machtey look-back slice language `A ∩ G_{progA, spec}`. -/
def cm81SliceLang (A : Lang) (progA : WordProg) (spec : ChannelSpec) : Lang :=
  interLang A (cm81GateLang progA spec)

/-- Every Chew–Machtey look-back gate language `cm81GateLang progA spec` belongs to `InP`. -/
theorem cm81GateLang_inP (progA : WordProg) (spec : ChannelSpec) :
    InP (cm81GateLang progA spec) := by
  refine ⟨.lbGateP (encodeProg progA) spec, 10, 2, trivial, fun x => ?_⟩
  let cost := lbGateCost x.length
  have hge := lbGateCost_ge x.length
  have hcost_le : cost ≤ 10 * (x.length + 1) ^ 2 := by
    unfold cost lbGateCost; nlinarith
  refine ⟨cost, evalWP_mono (b₁ := cost) ?_ hcost_le⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by dsimp [cost]; omega : 1 ≤ cost)
  have ha := lbRunCap_eq_lbRunWith (cap := k)
    (runFull := fun prog w t => evalWPWith emptyOracle [] prog w t)
    (fun _ _ _ _ => rfl) progA x.length (by dsimp [cost] at hk; omega)
  rw [hk]; simp only [evalWP, evalWPWith]; simp only [← hk, le_refl, ↓reduceDIte,
    decodeProg_encodeProg, cost]
  rw [ha]
  rfl

/-- Every Chew–Machtey slice language lies in `InP(A)` (`cm81SliceLang A progA spec ≤_T^p A`). -/
theorem cm81SliceLang_polyTuringRed (A : Lang) (progA : WordProg) (spec : ChannelSpec) :
    PolyTuringRed (cm81SliceLang A progA spec) A :=
  inter_inP_polyTuringRed A (cm81GateLang_inP progA spec)

/-- Every Chew–Machtey slice language preserves `InE`. -/
theorem cm81SliceLang_inE {A : Lang} (hA : InE A) (progA : WordProg) (spec : ChannelSpec) :
    InE (cm81SliceLang A progA spec) :=
  inE_inter_inP hA (cm81GateLang_inP progA spec)

/-- Every Chew–Machtey slice language preserves `ComputableLang`. -/
theorem cm81SliceLang_computable {A : Lang} (hA : ComputableLang A)
    (progA : WordProg) (spec : ChannelSpec) :
    ComputableLang (cm81SliceLang A progA spec) :=
  computable_inter_inP hA (cm81GateLang_inP progA spec)

/-- Every single step of `cm81LBStep` either keeps `stage` fixed or increments it by `1` while
recording `stageStart = t + 1` and resetting `cursor = 0`. -/
theorem cm81LBStep_step_cases (progA : WordProg) (t : ℕ) (st : LBState) :
    ((cm81LBStep progA t st).stage = st.stage ∧
      (cm81LBStep progA t st).stageStart = st.stageStart) ∨
    (cm81LBStep progA t st = ⟨st.stage + 1, t + 1, 0⟩) := by
  unfold cm81LBStep lbStepWith lbStepCap
  cases heven : (st.stage % 2 == 0) with
  | true =>
    simp only [↓reduceIte]
    split_ifs with hcond
    · cases evalWP progA emptyOracle (natToWord (Nat.unpair st.cursor).1) t with
      | none => left; exact ⟨rfl, rfl⟩
      | some p =>
        rcases p with ⟨aVal, _⟩; dsimp only
        split_ifs
        · right; rfl
        · left; exact ⟨rfl, rfl⟩
    · left; exact ⟨rfl, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hlen
    · right; rfl
    · cases evalWP progA emptyOracle (natToWord st.cursor) t with
      | none => left; exact ⟨rfl, rfl⟩
      | some _ => left; exact ⟨rfl, rfl⟩

/-- Monotonicity of `cm81LookBackStage` in `n`. -/
theorem cm81LookBackStage_mono (progA : WordProg) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    cm81LookBackStage progA n₁ ≤ cm81LookBackStage progA n₂ := by
  induction n₂, h using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih =>
    have hstep := cm81LBStep_step_cases progA k (cm81LBRun progA k)
    change cm81LookBackStage progA n₁ ≤ (cm81LBStep progA k (cm81LBRun progA k)).stage
    rcases hstep with ⟨heq, _⟩ | hinc
    · rw [heq]; exact ih
    · rw [hinc]; unfold cm81LookBackStage at ih; dsimp only; exact le_trans ih (Nat.le_succ _)

/-- Step-1 bound: `cm81LookBackStage` increases by at most `1` per length increment. -/
theorem cm81LookBackStage_succ_le (progA : WordProg) (n : ℕ) :
    cm81LookBackStage progA (n + 1) ≤ cm81LookBackStage progA n + 1 := by
  unfold cm81LookBackStage
  rcases cm81LBStep_step_cases progA n (cm81LBRun progA n) with ⟨heq, _⟩ | hinc
  · change (cm81LBStep progA n (cm81LBRun progA n)).stage ≤ _; rw [heq]; exact Nat.le_succ _
  · change (cm81LBStep progA n (cm81LBRun progA n)).stage ≤ _; rw [hinc]

/-- Structural invariant on `cm81LBRun progA n`: `stageStart ≤ n` and at `stageStart` the stage
is already equal to `stage`, and if `stage > 0` then at `stageStart - 1` the stage was strictly
smaller. -/
theorem cm81LBRun_start_invariant (progA : WordProg) (n : ℕ) :
    (cm81LBRun progA n).stageStart ≤ n ∧
    cm81LookBackStage progA (cm81LBRun progA n).stageStart = (cm81LBRun progA n).stage ∧
    ((cm81LBRun progA n).stage > 0 →
      0 < (cm81LBRun progA n).stageStart ∧
      cm81LookBackStage progA ((cm81LBRun progA n).stageStart - 1) + 1 =
        (cm81LBRun progA n).stage) := by
  induction n with
  | zero => exact ⟨le_refl 0, rfl, fun h => by simp [cm81LBRun, lbRunWith] at h⟩
  | succ n ih =>
    rcases cm81LBStep_step_cases progA n (cm81LBRun progA n) with ⟨hs, hst⟩ | hinc
    · refine ⟨?_, ?_, ?_⟩
      · change (cm81LBStep progA n (cm81LBRun progA n)).stageStart ≤ n + 1
        rw [hst]; omega
      · change cm81LookBackStage progA (cm81LBStep progA n (cm81LBRun progA n)).stageStart =
          (cm81LBStep progA n (cm81LBRun progA n)).stage
        rw [hst, hs]; exact ih.2.1
      · intro hpos
        change 0 < (cm81LBStep progA n (cm81LBRun progA n)).stageStart ∧
          cm81LookBackStage progA ((cm81LBStep progA n (cm81LBRun progA n)).stageStart - 1) + 1 =
            (cm81LBStep progA n (cm81LBRun progA n)).stage
        change (cm81LBStep progA n (cm81LBRun progA n)).stage > 0 at hpos
        rw [hs] at hpos; rw [hst, hs]; exact ih.2.2 hpos
    · refine ⟨?_, ?_, ?_⟩
      · change (cm81LBStep progA n (cm81LBRun progA n)).stageStart ≤ n + 1
        rw [hinc]
      · change cm81LookBackStage progA (cm81LBStep progA n (cm81LBRun progA n)).stageStart =
          (cm81LBStep progA n (cm81LBRun progA n)).stage
        rw [hinc]; dsimp only
        change (cm81LBStep progA n (cm81LBRun progA n)).stage = _
        rw [hinc]
      · intro _
        have hstep : cm81LBRun progA (n + 1) = ⟨(cm81LBRun progA n).stage + 1, n + 1, 0⟩ := hinc
        rw [hstep]; dsimp only
        exact ⟨Nat.succ_pos n, rfl⟩

/-- Every stage reached along `cm81LookBackStage` is hit continuously (intermediate value). -/
theorem cm81LookBackStage_hits_all_below (progA : WordProg) {n s : ℕ}
    (hs : s ≤ cm81LookBackStage progA n) :
    ∃ m ≤ n, cm81LookBackStage progA m = s := by
  induction n with
  | zero =>
    have hs0 : s = 0 := by simpa [cm81LookBackStage, cm81LBRun, lbRunWith] using hs
    exact ⟨0, le_refl 0, by simp [hs0, cm81LookBackStage, cm81LBRun, lbRunWith]⟩
  | succ n ih =>
    by_cases hle : s ≤ cm81LookBackStage progA n
    · obtain ⟨m, hm, hms⟩ := ih hle
      exact ⟨m, by omega, hms⟩
    · have hsucc := cm81LookBackStage_succ_le progA n
      exact ⟨n + 1, le_refl _, by omega⟩

/-- Exact cursor-advancement lemma for an even stage: while remaining inside even stage `2 * u`
starting at `L`, the cursor at step `L + d` equals `d`. -/
theorem cm81LBRun_even_cursor (progA : WordProg) {u L d : ℕ}
    (hstart : cm81LBRun progA L = ⟨2 * u, L, 0⟩)
    (hstay : ∀ j : ℕ, j < d → (cm81LBRun progA (L + j + 1)).stage = 2 * u) :
    cm81LBRun progA (L + d) = ⟨2 * u, L, d⟩ := by
  induction d with
  | zero => simpa using hstart
  | succ d ih =>
    have hprev : cm81LBRun progA (L + d) = ⟨2 * u, L, d⟩ :=
      ih (fun j hj => hstay j (by omega))
    have hst := hstay d (by omega)
    have hstep : cm81LBRun progA (L + d + 1) = cm81LBStep progA (L + d) ⟨2 * u, L, d⟩ := by
      change cm81LBStep progA (L + d) (cm81LBRun progA (L + d)) = _
      rw [hprev]
    rw [show L + (d + 1) = L + d + 1 by omega, hstep]
    rw [hstep] at hst
    unfold cm81LBStep lbStepWith lbStepCap at hst ⊢
    have heven : ((2 * u) % 2 == 0) = true := by simp
    simp only [heven, ↓reduceIte] at hst ⊢
    split_ifs at hst ⊢ with hcond
    · cases hev : evalWP progA emptyOracle (natToWord (Nat.unpair d).1) (L + d) with
      | none => rfl
      | some p =>
        simp only [hev] at hst ⊢
        split_ifs at hst ⊢ with hdiff
        · simp at hst
        · rfl
    · rfl

/-- Exact transition witness when leaving an even stage `2 * u` at step `t`: there exists a word `w`
with `stageStart ≤ |w| ≤ t` and `polyB ≤ t` on which `evalWP progA` halts with `aVal` and
`decodeProg e` on `w` within `polyB` steps disagrees with `some aVal`. -/
theorem cm81LBStep_even_exit_witness (progA : WordProg) {t u L cur : ℕ}
    (hstep : cm81LBStep progA t ⟨2 * u, L, cur⟩ = ⟨2 * u + 1, t + 1, 0⟩) :
    let (_, e, c, k) := unpair4 u
    let w := natToWord (Nat.unpair cur).1
    L ≤ w.length ∧ w.length ≤ t ∧ c * (w.length + 1) ^ k ≤ t ∧
      ∃ aVal uA, evalWP progA emptyOracle w t = some (aVal, uA) ∧
        (evalWP (decodeProg e) emptyOracle w (c * (w.length + 1) ^ k)).map Prod.fst ≠ some aVal := by
  unfold cm81LBStep lbStepWith lbStepCap at hstep
  have heven : ((2 * u) % 2 == 0) = true := by simp
  have hdiv : (2 * u) / 2 = u := by omega
  simp only [heven, ↓reduceIte, hdiv] at hstep
  rcases hu4 : unpair4 u with ⟨ch, e, c, k⟩
  simp only [hu4] at hstep ⊢
  split_ifs at hstep with hcond
  · cases hev : evalWP progA emptyOracle (natToWord (Nat.unpair cur).1) t with
    | none => simp [hev] at hstep
    | some p =>
      simp only [hev] at hstep
      split_ifs at hstep with hdiff
      · refine ⟨hcond.1, hcond.2.1, hcond.2.2, p.1, p.2, rfl, ?_⟩
        intro heq; simp [heq] at hdiff
      · simp at hstep
  · simp at hstep

/-- Exact transition witness when leaving an odd stage `2 * u + 1` at step `t`: every word `w` of
length strictly less than `stageStart` halts under `evalWP progA emptyOracle w t`! -/
theorem cm81LBRun_odd_clearance (progA : WordProg) {u L d : ℕ}
    (hstart : cm81LBRun progA L = ⟨2 * u + 1, L, 0⟩)
    (hstay : ∀ j : ℕ, j < d → (cm81LBRun progA (L + j + 1)).stage = 2 * u + 1) :
    (cm81LBRun progA (L + d)).stage = 2 * u + 1 ∧
    (cm81LBRun progA (L + d)).stageStart = L ∧
    ∀ m : ℕ, m < (cm81LBRun progA (L + d)).cursor →
      ∃ v uA, evalWP progA emptyOracle (natToWord m) (L + d) = some (v, uA) := by
  induction d with
  | zero =>
    rw [Nat.add_zero, hstart]
    exact ⟨rfl, rfl, fun _ hm => by dsimp only at hm; omega⟩
  | succ d ih =>
    have hprev := ih (fun j hj => hstay j (by omega))
    have hst := hstay d (by omega)
    let st := cm81LBRun progA (L + d)
    have hstep : cm81LBRun progA (L + (d + 1)) = cm81LBStep progA (L + d) st := rfl
    rw [show L + (d + 1) = L + d + 1 by omega] at hstep ⊢
    rw [hstep] at hst ⊢
    unfold cm81LBStep lbStepWith lbStepCap at hst ⊢
    have hodd : (st.stage % 2 == 0) = false := by
      have : st.stage = 2 * u + 1 := hprev.1
      rw [this]; simp
    simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hst ⊢
    split_ifs at hst ⊢ with hlen
    · have : st.stage = 2 * u + 1 := hprev.1
      dsimp only at hst; omega
    · cases hev : evalWP progA emptyOracle (natToWord st.cursor) (L + d) with
      | none =>
        refine ⟨hprev.1, hprev.2.1, fun m hm => ?_⟩
        obtain ⟨v, uA, hv⟩ := hprev.2.2 m hm
        exact ⟨v, uA, evalWP_mono hv (by omega)⟩
      | some p =>
        refine ⟨hprev.1, hprev.2.1, fun m hm => ?_⟩
        dsimp only at hm
        by_cases hlt : m < st.cursor
        · obtain ⟨v, uA, hv⟩ := hprev.2.2 m hlt
          exact ⟨v, uA, evalWP_mono hv (by omega)⟩
        · have heq : m = st.cursor := by omega
          subst heq
          exact ⟨p.1, p.2, evalWP_mono hev (by omega)⟩

/-- **Core Stage-Unboundedness Theorem (`cm81_lookback_stages_unbounded`):**
Whenever `progA` is an `OracleFree` total decider for `A ∉ InP`, the Chew–Machtey uniform
look-back stage `cm81LookBackStage progA n` visits every stage `s : ℕ` (is unbounded). -/
theorem cm81_lookback_stages_unbounded {A : Lang} {progA : WordProg}
    (_hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A) :
    ∀ s : ℕ, ∃ L : ℕ, cm81LBRun progA L = ⟨s, L, 0⟩ := by
  intro s
  induction s with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    obtain ⟨L, hL⟩ := ih
    -- Suppose for contradiction the stage never leaves `s`.
    by_contra hno
    have hstay : ∀ d : ℕ, (cm81LBRun progA (L + d)).stage = s := by
      intro d
      induction d with
      | zero => simp [hL]
      | succ d ihd =>
        have hcases := cm81LBStep_step_cases progA (L + d) (cm81LBRun progA (L + d))
        change (cm81LBStep progA (L + d) (cm81LBRun progA (L + d))).stage = s
        rcases hcases with ⟨heq, _⟩ | hinc
        · rw [heq, ihd]
        · exfalso
          apply hno
          refine ⟨L + d + 1, ?_⟩
          change cm81LBStep progA (L + d) (cm81LBRun progA (L + d)) = _
          rw [hinc, ihd]
    -- Split by parity of `s`.
    rcases Nat.even_or_odd s with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · have heven_eq : u + u = 2 * u := by omega
      rw [heven_eq] at hL hstay
      rcases hu4 : unpair4 u with ⟨ch, e, c, k⟩
      have hagree : ∀ w : Word, L ≤ w.length →
          ∃ uM : ℕ, evalWP (decodeProg e) emptyOracle w (c * (w.length + 1) ^ k) =
            some (A w, uM) := by
        intro w hw
        obtain ⟨bA, uA, hbA⟩ := hA_tot w
        let pad := max bA (max w.length (c * (w.length + 1) ^ k))
        let d := Nat.pair (wordToNat w) pad
        have hd_ge : pad ≤ d := Nat.right_le_pair (wordToNat w) pad
        have hcur := cm81LBRun_even_cursor progA hL (fun j _ => hstay (j + 1)) (d := d)
        have hst1 : (cm81LBRun progA (L + d + 1)).stage = 2 * u := hstay (d + 1)
        have hstep : cm81LBRun progA (L + d + 1) = cm81LBStep progA (L + d) ⟨2 * u, L, d⟩ := by
          change cm81LBStep progA (L + d) (cm81LBRun progA (L + d)) = _
          rw [hcur]
        rw [hstep] at hst1
        unfold cm81LBStep lbStepWith lbStepCap at hst1
        have hev2 : ((2 * u) % 2 == 0) = true := by simp
        have hdiv : (2 * u) / 2 = u := by omega
        have hunp : (Nat.unpair d).1 = wordToNat w := by simp [d, Nat.unpair_pair]
        have hcond : L ≤ w.length ∧ w.length ≤ L + d ∧ c * (w.length + 1) ^ k ≤ L + d := by
          refine ⟨hw, ?_, ?_⟩
          · have : w.length ≤ pad := le_trans (le_max_left _ _) (le_max_right _ _)
            omega
          · have : c * (w.length + 1) ^ k ≤ pad := le_trans (le_max_right _ _) (le_max_right _ _)
            omega
        have hA_now : evalWP progA emptyOracle w (L + d) = some (A w, uA) :=
          evalWP_mono hbA (by have : bA ≤ pad := le_max_left _ _; omega)
        simp only [hev2, ↓reduceIte, hdiv, hu4, hunp, natToWord_wordToNat, hcond, and_self,
          ↓reduceDIte, hA_now] at hst1
        split_ifs at hst1 with hdiff
        · simp at hst1
        · have heq : (evalWP (decodeProg e) emptyOracle w (c * (w.length + 1) ^ k)).map Prod.fst =
              some (A w) := by
            cases hres : (evalWP (decodeProg e) emptyOracle w
                (c * (w.length + 1) ^ k)).map Prod.fst with
            | none => simp [hres] at hdiff
            | some b =>
              rw [hres] at hdiff
              have hbe : b = A w := by
                cases b <;> cases hAw : A w <;> simp [hAw] at hdiff ⊢
              rw [hbe]
          cases hM : evalWP (decodeProg e) emptyOracle w (c * (w.length + 1) ^ k) with
          | none => simp [hM] at heq
          | some r =>
            rcases r with ⟨br, ur⟩
            simp only [hM, Option.map_some, Option.some.injEq] at heq
            subst heq
            exact ⟨ur, rfl⟩
      -- Wrap `decodeProg e` with `withOracle 1 0 (.constB false)` so it is `OracleFree`.
      let pWrap : WordProg := .withOracle 1 0 (.constB false) (decodeProg e)
      have hofW : OracleFree pWrap := trivial
      -- Guard `|x| ≤ L` via `memListP (wordsUpTo L)` and patch `|x| ≤ L` by `inP_of_finite_diff`.
      let pGuard : WordProg := .iteP (.memListP (wordsUpTo L)) (.constB false) pWrap
      have hofG : OracleFree pGuard := ⟨trivial, trivial, hofW⟩
      have hG_inP : InP (fun x => if x.length ≤ L then false else A x) := by
        refine ⟨pGuard, (wordsUpTo L).length + 4 * c + 8, max k 1, hofG, fun x => ?_⟩
        have h1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
          simpa using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right k 1)
        have hk : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left k 1)
        have hpos : 1 ≤ (x.length + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        let uMem := (wordsUpTo L).length + x.length + 1
        have hmem : evalWP (.memListP (wordsUpTo L)) emptyOracle x uMem =
            some ((wordsUpTo L).contains x, uMem) := by
          rw [show uMem = ((wordsUpTo L).length + x.length) + 1 by rfl]
          simp [evalWP, evalWPWith, uMem]
        have hcont : (wordsUpTo L).contains x = decide (x.length ≤ L) := by
          apply Bool.eq_iff_iff.mpr; simp [mem_wordsUpTo_iff]
        by_cases hxL : x.length ≤ L
        · refine ⟨1 + uMem + 1, evalWP_mono (b₁ := uMem + 2) ?_ (by dsimp [uMem]; nlinarith)⟩
          rw [show uMem + 2 = (uMem + 1) + 1 by omega]
          unfold evalWP pGuard; rw [evalWPWith]
          rw [evalWPWith_mono hmem (by omega), hcont, decide_eq_true hxL]
          simp only [hxL, ↓reduceIte, show uMem + 1 - uMem = 1 by omega, evalWPWith]
        · have hLx : L ≤ x.length := by omega
          obtain ⟨uM, huM⟩ := hagree x hLx
          have hbm := evalWP_bounds huM
          have hSim0 : ∀ q : Word, q.length ≤ c * (x.length + 1) ^ k →
              ∃ uq : ℕ, evalWPWith emptyOracle [] (.constB false)
                (pairWord (unary (1 * (x.length + 1) ^ 0)) q) 1 =
                some (emptyOracle q, uq) :=
            fun _ _ => ⟨1, by simp [evalWPWith, emptyOracle]⟩
          obtain ⟨u', hu', hle'⟩ := evalWPWith_stack_sound hSim0 huM (by omega)
          have hpW : evalWP pWrap emptyOracle x (uM * 3 + 1) = some (A x, u' + 1) := by
            simp only [evalWP, evalWPWith, pWrap]
            have hu'' : evalWPWith emptyOracle [(1 * (x.length + 1) ^ 0, .constB false)]
                (decodeProg e) x (uM * 3) = some (A x, u') := by
              simpa only [List.nil_append] using hu'
            rw [hu'']
          refine ⟨1 + uMem + (u' + 1),
            evalWP_mono (b₁ := uMem + (uM * 3 + 1) + 1) ?_ (by dsimp [uMem]; nlinarith)⟩
          unfold evalWP pGuard; rw [evalWPWith]
          rw [evalWPWith_mono hmem (by omega), hcont, decide_eq_false hxL]
          simp only [hxL, Bool.false_eq_true, ↓reduceIte,
            show uMem + (uM * 3 + 1) - uMem = uM * 3 + 1 by omega]
          exact congrArg (fun r => match r with
            | some (v, u) => some (v, 1 + uMem + u)
            | none => none) hpW
      exact hA_notP (inP_of_finite_diff hG_inP ⟨L + 1, fun x hx => by
        simp only [show ¬(x.length ≤ L) by omega, ↓reduceIte]⟩)
    · -- Odd stage `s = 2 * u + 1`: prove cursor grows to `2 ^ L - 1` so `|natToWord cur| ≥ L`
      -- and the odd stage MUST advance!
      have hcur_grow : ∀ m : ℕ, m ≤ 2 ^ L - 1 →
          ∃ d : ℕ, m ≤ (cm81LBRun progA (L + d)).cursor := by
        intro m
        induction m with
        | zero => intro _; exact ⟨0, Nat.zero_le _⟩
        | succ m ihm =>
          intro hm
          obtain ⟨d₀, hd₀⟩ := ihm (by omega)
          by_cases hlt : m < (cm81LBRun progA (L + d₀)).cursor
          · exact ⟨d₀, by omega⟩
          · have heq : (cm81LBRun progA (L + d₀)).cursor = m := by omega
            obtain ⟨bA, uA, hbA⟩ := hA_tot (natToWord m)
            let d₁ := max d₀ bA
            have hmono : ∀ a b : ℕ, a ≤ b →
                (cm81LBRun progA (L + a)).cursor ≤ (cm81LBRun progA (L + b)).cursor := by
              intro a b hab
              induction b, hab using Nat.le_induction with
              | base => exact le_refl _
              | succ k _ ihk =>
                have hk_st := cm81LBRun_odd_clearance progA hL (fun j _ => hstay (j + 1)) (d := k)
                have hst1 := hstay (k + 1)
                let st := cm81LBRun progA (L + k)
                change (cm81LBRun progA (L + a)).cursor ≤
                  (cm81LBStep progA (L + k) st).cursor
                have hstep_eq : cm81LBRun progA (L + k + 1) = cm81LBStep progA (L + k) st := rfl
                rw [show L + (k + 1) = L + k + 1 by omega] at hst1
                rw [hstep_eq] at hst1
                unfold cm81LBStep lbStepWith lbStepCap at hst1 ⊢
                have hodd : (st.stage % 2 == 0) = false := by rw [hk_st.1]; simp
                simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hst1 ⊢
                split_ifs at hst1 ⊢ with hlen
                · dsimp only at hst1; rw [hk_st.1] at hst1; omega
                · cases evalWP progA emptyOracle (natToWord st.cursor) (L + k) with
                  | none => exact ihk
                  | some _ => dsimp only; exact le_trans ihk (Nat.le_succ _)
            have hge1 := hmono d₀ d₁ (le_max_left _ _)
            by_cases hgt : m < (cm81LBRun progA (L + d₁)).cursor
            · exact ⟨d₁, by omega⟩
            · have heq1 : (cm81LBRun progA (L + d₁)).cursor = m := by omega
              have hk_st := cm81LBRun_odd_clearance progA hL (fun j _ => hstay (j + 1)) (d := d₁)
              have hst1 := hstay (d₁ + 1)
              let st := cm81LBRun progA (L + d₁)
              have hstep_eq : cm81LBRun progA (L + d₁ + 1) = cm81LBStep progA (L + d₁) st := rfl
              refine ⟨d₁ + 1, ?_⟩
              rw [show L + (d₁ + 1) = L + d₁ + 1 by omega, hstep_eq]
              rw [show L + (d₁ + 1) = L + d₁ + 1 by omega, hstep_eq] at hst1
              unfold cm81LBStep lbStepWith lbStepCap at hst1 ⊢
              have hodd : (st.stage % 2 == 0) = false := by rw [hk_st.1]; simp
              simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hst1 ⊢
              split_ifs at hst1 ⊢ with hlen
              · dsimp only at hst1; rw [hk_st.1] at hst1; omega
              · have hA_now : evalWP progA emptyOracle (natToWord st.cursor) (L + d₁) =
                    some (A (natToWord m), uA) := by
                  rw [heq1]
                  exact evalWP_mono hbA (by dsimp [d₁]; omega)
                rw [hA_now]; dsimp only
                change m + 1 ≤ (cm81LBRun progA (L + d₁)).cursor + 1; omega
      obtain ⟨d, hd⟩ := hcur_grow (2 ^ L - 1) (le_refl _)
      have hk_st := cm81LBRun_odd_clearance progA hL (fun j _ => hstay (j + 1)) (d := d)
      have hlen_ge : L ≤ (natToWord (cm81LBRun progA (L + d)).cursor).length := by
        by_contra hlt
        have hw := (length_lt_iff_wordToNat_lt (natToWord (cm81LBRun progA (L + d)).cursor) L).mp
          (Nat.lt_of_not_le hlt)
        rw [wordToNat_natToWord] at hw
        have hpow : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        omega
      have hst1 := hstay (d + 1)
      let st := cm81LBRun progA (L + d)
      have hstep_eq : cm81LBRun progA (L + d + 1) = cm81LBStep progA (L + d) st := rfl
      rw [show L + (d + 1) = L + d + 1 by omega, hstep_eq] at hst1
      unfold cm81LBStep lbStepWith lbStepCap at hst1
      have hodd : (st.stage % 2 == 0) = false := by rw [hk_st.1]; simp
      have hlen_st : st.stageStart ≤ (natToWord st.cursor).length := by
        rw [hk_st.2.1]; exact hlen_ge
      simp only [hodd, Bool.false_eq_true, ↓reduceIte] at hst1
      split_ifs at hst1
      dsimp only at hst1; rw [hk_st.1] at hst1; omega

/-- **Canonical Chew–Machtey Stage-Start Length `cm81StageStart progA s`:**
Returns the exact input length `L` at which stage `s` starts (when `cm81_lookback_stages_unbounded`
holds). -/
noncomputable def cm81StageStart (progA : WordProg) (s : ℕ) : ℕ :=
  open Classical in
  if h : ∃ L : ℕ, cm81LBRun progA L = ⟨s, L, 0⟩ then Nat.find h else 0

/-- Exact uniqueness of the stage-start point `L` where `cm81LBRun progA L = ⟨s, L, 0⟩`. -/
theorem cm81LBRun_stage_start_unique (progA : WordProg) {s L₁ L₂ : ℕ}
    (h₁ : cm81LBRun progA L₁ = ⟨s, L₁, 0⟩) (h₂ : cm81LBRun progA L₂ = ⟨s, L₂, 0⟩) :
    L₁ = L₂ := by
  have inv1 := cm81LBRun_start_invariant progA L₁
  have inv2 := cm81LBRun_start_invariant progA L₂
  rw [h₁] at inv1; rw [h₂] at inv2
  cases s with
  | zero =>
    have h0 : ∀ n : ℕ, (cm81LBRun progA n).stage = 0 → (cm81LBRun progA n).stageStart = 0 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ihn =>
        intro hst
        rcases cm81LBStep_step_cases progA n (cm81LBRun progA n) with ⟨hs, hst'⟩ | hinc
        · change (cm81LBStep progA n (cm81LBRun progA n)).stage = 0 at hst
          change (cm81LBStep progA n (cm81LBRun progA n)).stageStart = 0
          rw [hs] at hst; rw [hst']; exact ihn hst
        · change (cm81LBStep progA n (cm81LBRun progA n)).stage = 0 at hst
          rw [hinc] at hst; simp at hst
    have hL1 := h0 L₁ (by rw [h₁])
    have hL2 := h0 L₂ (by rw [h₂])
    rw [h₁] at hL1; rw [h₂] at hL2; dsimp only at hL1 hL2; omega
  | succ s =>
    have hp1 := inv1.2.2 (Nat.succ_pos s)
    have hp2 := inv2.2.2 (Nat.succ_pos s)
    dsimp only at inv1 inv2 hp1 hp2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hm := cm81LookBackStage_mono progA (by omega : L₁ ≤ L₂ - 1)
      rw [inv1.2.1] at hm; omega
    · have hm := cm81LookBackStage_mono progA (by omega : L₂ ≤ L₁ - 1)
      rw [inv2.2.1] at hm; omega

/-- **Master Chew–Machtey Uniform Gap Theorem (`cm81_lookback_uniform_gap`):**
For any `OracleFree` total decider `progA` of a computable language `A ∉ InP`:
1. Every stage `s` starts at a unique length `L(s) := cm81StageStart progA s` with
   `L(s) < L(s + 1)` and `cm81LookBackStage progA n = s ↔ L(s) ≤ n ∧ n < L(s + 1)`.
2. Every even stage `2 * u` (encoding `(ch, e, c, k) = unpair4 u`) contains an explicit witness
   word `w` with `L(2*u) ≤ |w| < L(2*u + 1)` such that `decodeProg e` on `w` within `c*(|w|+1)^k`
   steps disagrees with `A w`.
3. Every odd stage `2 * u + 1` clears the runtime of `progA` on every word shorter than `L(2*u+1)`:
   for every `w` with `|w| < L(2*u + 1)`, `evalWP progA emptyOracle w (L(2*u + 2) - 1)` halts with
   `A w`, hence for every `M ≥ L(2*u + 2)` (in particular whenever `cm81LookBackStage progA M ≥ 2*u + 2`),
   `evalWP progA emptyOracle w M = some (A w, _)`. -/
theorem cm81_lookback_uniform_gap {A : Lang} {progA : WordProg}
    (hofA : OracleFree progA)
    (hA_tot : ∀ x : Word, ∃ b u : ℕ, evalWP progA emptyOracle x b = some (A x, u))
    (hA_notP : ¬ InP A) :
    let L := cm81StageStart progA
    (∀ s : ℕ, cm81LBRun progA (L s) = ⟨s, L s, 0⟩) ∧
    (∀ s : ℕ, L s < L (s + 1)) ∧
    (∀ n s : ℕ, cm81LookBackStage progA n = s ↔ L s ≤ n ∧ n < L (s + 1)) ∧
    (∀ u : ℕ,
      let (_, e, c, k) := unpair4 u
      ∃ w : Word, L (2 * u) ≤ w.length ∧ w.length < L (2 * u + 1) ∧
        (evalWP (decodeProg e) emptyOracle w (c * (w.length + 1) ^ k)).map Prod.fst ≠ some (A w)) ∧
    (∀ u : ℕ, ∀ w : Word, w.length < L (2 * u + 1) →
      ∃ uA : ℕ, evalWP progA emptyOracle w (L (2 * u + 2)) = some (A w, uA)) := by
  have hunb := cm81_lookback_stages_unbounded hofA hA_tot hA_notP
  have hStart : ∀ s : ℕ, cm81LBRun progA (cm81StageStart progA s) = ⟨s, cm81StageStart progA s, 0⟩ := by
    intro s
    unfold cm81StageStart
    simp only [hunb s, ↓reduceDIte]
    exact Nat.find_spec (hunb s)
  have hStrict : ∀ s : ℕ, cm81StageStart progA s < cm81StageStart progA (s + 1) := by
    intro s
    have hs := hStart s
    have hs1 := hStart (s + 1)
    by_contra hge
    have hle : cm81StageStart progA (s + 1) ≤ cm81StageStart progA s := Nat.le_of_not_lt hge
    have hm := cm81LookBackStage_mono progA hle
    simp only [cm81LookBackStage, hs, hs1] at hm
    omega
  have hBracket : ∀ n s : ℕ,
      cm81LookBackStage progA n = s ↔
        cm81StageStart progA s ≤ n ∧ n < cm81StageStart progA (s + 1) := by
    intro n s
    have hs := hStart s
    have hs1 := hStart (s + 1)
    have hinv1 := cm81LBRun_start_invariant progA (cm81StageStart progA (s + 1))
    rw [hs1] at hinv1
    dsimp only at hinv1
    have hpred := hinv1.2.2 (Nat.succ_pos s)
    constructor
    · intro hns
      refine ⟨?_, ?_⟩
      · by_contra hlt
        have hinv := cm81LBRun_start_invariant progA (cm81StageStart progA s)
        rw [hs] at hinv
        dsimp only at hinv
        cases s with
        | zero =>
          have hL0 : cm81StageStart progA 0 = 0 :=
            cm81LBRun_stage_start_unique progA hs rfl
          omega
        | succ s' =>
          have hp := hinv.2.2 (Nat.succ_pos s')
          have hm := cm81LookBackStage_mono progA (by omega : n ≤ cm81StageStart progA (s' + 1) - 1)
          omega
      · by_contra hge
        have hm := cm81LookBackStage_mono progA (Nat.le_of_not_lt hge)
        have hst1 : cm81LookBackStage progA (cm81StageStart progA (s + 1)) = s + 1 := by
          simp [cm81LookBackStage, hs1]
        rw [hst1] at hm
        omega
    · rintro ⟨hge, hlt⟩
      have hm1 := cm81LookBackStage_mono progA hge
      have hm2 := cm81LookBackStage_mono progA (by omega : n ≤ cm81StageStart progA (s + 1) - 1)
      have hst0 : cm81LookBackStage progA (cm81StageStart progA s) = s := by
        simp [cm81LookBackStage, hs]
      rw [hst0] at hm1
      omega
  refine ⟨hStart, hStrict, hBracket, ?_, ?_⟩
  · -- Even stage witness:
    intro u
    let L0 := cm81StageStart progA (2 * u)
    let L1 := cm81StageStart progA (2 * u + 1)
    have hlt : L0 < L1 := hStrict (2 * u)
    have hstay : ∀ j : ℕ, j < L1 - 1 - L0 → (cm81LBRun progA (L0 + j + 1)).stage = 2 * u := by
      intro j hj
      exact (hBracket (L0 + j + 1) (2 * u)).mpr ⟨by omega, by omega⟩
    have hcur := cm81LBRun_even_cursor progA (hStart (2 * u)) hstay
    have hL1_eq : L0 + (L1 - 1 - L0) = L1 - 1 := by omega
    rw [hL1_eq] at hcur
    have hstep_exit : cm81LBStep progA (L1 - 1) ⟨2 * u, L0, L1 - 1 - L0⟩ =
        ⟨2 * u + 1, (L1 - 1) + 1, 0⟩ := by
      have h1 : cm81LBRun progA ((L1 - 1) + 1) =
          cm81LBStep progA (L1 - 1) (cm81LBRun progA (L1 - 1)) := rfl
      rw [hcur] at h1
      have hsub : (L1 - 1) + 1 = L1 := by omega
      rw [hsub, hStart (2 * u + 1)] at h1
      rw [hsub]; exact h1.symm
    have hwit := cm81LBStep_even_exit_witness progA hstep_exit
    dsimp only at hwit
    rcases hwit with ⟨hge, hle, _, aVal, uA, hevA, hne⟩
    obtain ⟨bA, uA', hbA⟩ := hA_tot (natToWord (Nat.unpair (L1 - 1 - L0)).1)
    have ha_eq : aVal = A (natToWord (Nat.unpair (L1 - 1 - L0)).1) := (evalWP_det hevA hbA).1
    refine ⟨natToWord (Nat.unpair (L1 - 1 - L0)).1, hge, by change _ < L1; omega, ?_⟩
    rw [← ha_eq]; exact hne
  · -- Odd stage runtime clearance:
    intro u w hw
    let L1 := cm81StageStart progA (2 * u + 1)
    let L2 := cm81StageStart progA (2 * u + 2)
    have hlt : L1 < L2 := hStrict (2 * u + 1)
    have hstay : ∀ j : ℕ, j < L2 - 1 - L1 → (cm81LBRun progA (L1 + j + 1)).stage = 2 * u + 1 := by
      intro j hj
      have hL2_def : cm81StageStart progA (2 * u + 1 + 1) = L2 := rfl
      exact (hBracket (L1 + j + 1) (2 * u + 1)).mpr ⟨by change L1 ≤ _; omega, by rw [hL2_def]; omega⟩
    have hclr := cm81LBRun_odd_clearance progA (hStart (2 * u + 1)) hstay
    have hL2_eq : L1 + (L2 - 1 - L1) = L2 - 1 := by omega
    rw [hL2_eq] at hclr
    let st := cm81LBRun progA (L2 - 1)
    have hstep_exit : cm81LBStep progA (L2 - 1) st = ⟨2 * u + 2, L2, 0⟩ := by
      have h1 : cm81LBRun progA ((L2 - 1) + 1) = cm81LBStep progA (L2 - 1) st := rfl
      rw [show (L2 - 1) + 1 = L2 by omega, hStart (2 * u + 2)] at h1
      exact h1.symm
    have hcur_len : L1 ≤ (natToWord st.cursor).length := by
      unfold cm81LBStep lbStepWith lbStepCap at hstep_exit
      have hodd : (st.stage % 2 == 0) = false := by rw [hclr.1]; simp
      simp only [hodd, Bool.false_eq_true, ↓reduceIte, hclr.2.1] at hstep_exit
      split_ifs at hstep_exit with hlen
      · rw [hclr.2.1] at hlen; exact hlen
      · cases hev : evalWP progA emptyOracle (natToWord st.cursor) (L2 - 1) with
        | none =>
          rw [hev] at hstep_exit
          have hst_eq := congrArg LBState.stage hstep_exit
          dsimp only at hst_eq; rw [hclr.1] at hst_eq; omega
        | some _ =>
          rw [hev] at hstep_exit
          have hst_eq := congrArg LBState.stage hstep_exit
          dsimp only at hst_eq; rw [hclr.1] at hst_eq; omega
    have hw_lt_cur : wordToNat w < st.cursor := by
      have hlt_len : w.length < (natToWord st.cursor).length := lt_of_lt_of_le hw hcur_len
      have hlt_idx := wordToNat_lt_of_length_lt hlt_len
      rwa [wordToNat_natToWord] at hlt_idx
    obtain ⟨v, uA, hv⟩ := hclr.2.2 (wordToNat w) hw_lt_cur
    rw [natToWord_wordToNat] at hv
    obtain ⟨bA, uA', hbA⟩ := hA_tot w
    have hv_eq : v = A w := (evalWP_det hv hbA).1
    rw [hv_eq] at hv
    exact ⟨uA, evalWP_mono hv (by omega)⟩

end PNP.CM81
