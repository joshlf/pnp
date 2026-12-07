/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ElementaryLinearLogicCore
import PNP.ElementaryLinearLogicConfluence
import PNP.ElementaryLinearLogicNorm
import PNP.BinaryMachine
import PNP.HeytingFPBinaryBridgeCore

/-!
# `ELL2` Combinators, Elementary Word Primitives, & `BinaryMachine` Encodings

This module defines the `ELL2` data types, Church encodings, and linear combinators used to
prove completeness (`BMElementaryFn → ELLComputable`) in `PNP.ElementaryLinearLogicComplete`
and the bidirectional characterization (`ELL2 = ELEMENTARY`) in `PNP.ElementaryLinearLogicEquiv`.

For comparison with prior mechanizations of standard Linear Logic (without box-depth
stratification or Turing-machine simulation), see Olivier Laurent's Coq `Yalla` library.

## Contents

1. **`BMElementaryFn`, `Word_ELL`, `Nat_ELL`, & Iterated Exponentiation:**
   - Defines `BMElementaryWitness` and `BMElementaryFn (f : Word → Word)` via
     `evalTransducer prog x (iterExp depth (x.length + shift)) = some (f x)`, connecting
     to `Turing.TM0` physical steps and proving `BMPolyTimeFn f → BMElementaryFn f`.
   - Defines `churchNatELL` (`natELLTy`), `churchWordELL` (`wordELLTy`), `ELLComputable`,
     `doubleNatELL`, `expNatELL : Nat_ELL ⊸ !Nat_ELL`, and `iterExpELL d : Nat_ELL ⊸ !^d Nat_ELL`.
2. **Affine Selectors, Tuples, & Stratified `BinaryMachine` Configurations:**
   - Encodes `Bool_aff`, `Sym_aff`, `Fin_aff n`, `split3`, `split4`, `tapeStepTy`, `fStepLam`,
     `consOptLam`, `configELLTy n`, `encConfigCaps`, `ValidConfigState`, and the three-box
     unboxing lemma `encConfigCaps_apply_boxes`.
-/

namespace PNP.ElementaryLinearLogic

open PNP.StatmanOrevkovNonelementarySpeedup
open PNP.ClockedSearch
open PNP.BinaryMachine
open PNP.HeytingFPBinaryBridge
open PNP.WilkieParisExpIndependence

/-! ## Section 1: `BMElementaryFn`, Church `ELL2` Data, and Iterated Exponentiation -/

/-- Physical `BinaryMachine` witness computing `f : Word → Word` within Kalmár elementary time
`iterExp depth (x.length + shift)`. -/
structure BMElementaryWitness (f : Word → Word) where
  -- Finite 3-symbol `BinaryMachine` transition table.
  prog : BinaryMachine.Program
  -- Kalmár exponential tower height `depth`.
  depth : Nat
  -- Additive linear input padding `shift`.
  shift : Nat
  -- Exact transducer correctness within `iterExp depth (x.length + shift)` physical transitions.
  spec : ∀ x : Word, evalTransducer prog x (iterExp depth (x.length + shift)) = some (f x)

/-- Kalmár elementary-time computability on a physical 3-symbol `BinaryMachine` transducer. -/
def BMElementaryFn (f : Word → Word) : Prop :=
  Nonempty (BMElementaryWitness f)

/-- Existential characterization of `BMElementaryFn` matching the textbook existential signature. -/
theorem bmElementaryFn_iff_exists (f : Word → Word) :
    BMElementaryFn f ↔
      ∃ (m : BinaryMachine.Program) (d c : Nat),
        ∀ x : Word, ∃ y : Word,
          evalTransducer m x (iterExp d (x.length + c)) = some y ∧ y = f x := by
  constructor
  · rintro ⟨⟨m, d, c, h⟩⟩
    exact ⟨m, d, c, fun x => ⟨f x, h x, rfl⟩⟩
  · rintro ⟨m, d, c, h⟩
    refine ⟨⟨m, d, c, fun x => ?_⟩⟩
    rcases h x with ⟨y, hy, rfl⟩
    exact hy

/-- Every `BMElementaryFn` execution witnesses physical `Turing.TM0` transitions within its
Kalmár elementary transition budget. -/
theorem bmElementaryFn_actual_transitions {f : Word → Word} (hf : BMElementaryFn f) :
    ∃ (m : BinaryMachine.Program) (d c : Nat),
      ∀ x : Word,
        ∃ t ≤ iterExp d (x.length + c), ∃ final,
          Executes (Turing.TM0.step (BinaryMachine.machine m))
            (Turing.TM0.init (x.map some)) t final ∧
          Turing.TM0.step (BinaryMachine.machine m) final = none := by
  rcases hf with ⟨⟨m, d, c, h⟩⟩
  exact ⟨m, d, c, fun x => evalTransducer_actual_transitions m x _ (h x)⟩

private theorem nat_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le 1
  | n + 1 => by
      have ih := nat_le_two_pow n
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      rw [Nat.pow_succ]; omega

private theorem iterExp_mono_right : ∀ (d a b : Nat), a ≤ b → iterExp d a ≤ iterExp d b
  | 0, _, _, h => h
  | d + 1, _, _, h => Nat.pow_le_pow_right (by decide) (iterExp_mono_right d _ _ h)

private theorem iterExp_mono_left : ∀ (d₁ d₂ a : Nat), d₁ ≤ d₂ → iterExp d₁ a ≤ iterExp d₂ a := by
  intro d₁ d₂ a h
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      exact Nat.le_trans ih (by simpa [iterExp, iterTower] using nat_le_two_pow (iterExp m a))

private theorem iterExp_succ_add : ∀ (d x : Nat), iterExp (d + 1) x = 2 ^ iterExp d x
  | _, _ => rfl

private theorem iterExp_shift_two_pow : ∀ (d x : Nat), iterExp d (2 ^ x) = iterExp (d + 1) x
  | 0, _ => rfl
  | d + 1, x => by simp only [iterExp, iterTower, iterExp_shift_two_pow d x]

private theorem poly_le_iterExp2 (c k n : Nat) :
    c * (n + 1) ^ k ≤ iterExp 2 (n + c + k + 2) := by
  have h1 : n + 1 ≤ 2 ^ (n + 1) := nat_le_two_pow (n + 1)
  have h2 : (n + 1) ^ k ≤ 2 ^ ((n + 1) * k) := by
    calc (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k := Nat.pow_le_pow_left h1 k
      _ = 2 ^ ((n + 1) * k) := (Nat.pow_mul 2 (n + 1) k).symm
  have h3 : c ≤ 2 ^ c := nat_le_two_pow c
  have h4 : c * (n + 1) ^ k ≤ 2 ^ (c + (n + 1) * k) := by
    calc c * (n + 1) ^ k ≤ 2 ^ c * 2 ^ ((n + 1) * k) := Nat.mul_le_mul h3 h2
      _ = 2 ^ (c + (n + 1) * k) := (Nat.pow_add 2 c ((n + 1) * k)).symm
  have hmul : (n + 1) * k ≤ 2 ^ (n + 1) * 2 ^ k :=
    Nat.mul_le_mul (nat_le_two_pow (n + 1)) (nat_le_two_pow k)
  have hmul2 : c + (n + 1) * k ≤ 2 ^ (n + c + k + 2) := by
    have hpow : 2 ^ (n + 1) * 2 ^ k = 2 ^ (n + k + 1) := by
      rw [← Nat.pow_add, show n + 1 + k = n + k + 1 by omega]
    have hpow2 : 2 ^ (n + k + 1) ≤ 2 ^ (n + c + k + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hc : c ≤ 2 ^ (n + c + k + 1) :=
      Nat.le_trans h3 (Nat.pow_le_pow_right (by decide) (by omega))
    calc c + (n + 1) * k ≤ 2 ^ (n + c + k + 1) + 2 ^ (n + c + k + 1) :=
          Nat.add_le_add hc (Nat.le_trans hmul (hpow ▸ hpow2))
      _ = 2 ^ (n + c + k + 2) := by
          rw [show n + c + k + 2 = (n + c + k + 1) + 1 by omega, Nat.pow_succ]; omega
  exact Nat.le_trans h4 (Nat.pow_le_pow_right (by decide) hmul2)

/-- Every polynomial-time clocked `BinaryMachine` transducer lies in `BMElementaryFn`. -/
theorem bmPolyTimeFn_implies_bmElementaryFn {f : Word → Word} (hf : BMPolyTimeFn f) :
    BMElementaryFn f := by
  rcases hf with ⟨w⟩
  refine ⟨⟨w.prog, 2, w.coeff + w.deg + 2, fun x => ?_⟩⟩
  obtain ⟨t, ht, final, he, ho⟩ := (evalTransducer_spec w.prog x _ (f x)).mp (w.spec x)
  apply (evalTransducer_spec w.prog x _ (f x)).mpr
  refine ⟨t, Nat.le_trans ht ?_, final, he, ho⟩
  have hle := poly_le_iterExp2 w.coeff w.deg x.length
  simpa only [Nat.add_assoc] using hle

/-- Church numeral type in `ELL2`: `Nat_ELL := ∀ α. !(α ⊸ α) ⊸ !(α ⊸ α)`. -/
def natELLTy : ELLTy :=
  .forallT (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (.lolli (.tvar 0) (.tvar 0))))

/-- Church binary word type in `ELL2`:
`Word_ELL := ∀ α. !(α ⊸ α) ⊸ !(α ⊸ α) ⊸ !(α ⊸ α)`. -/
def wordELLTy : ELLTy :=
  .forallT (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
    (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (.lolli (.tvar 0) (.tvar 0)))))

/-- Closed-type invariance of `natELLTy` under `renTy ξ`. -/
@[simp] theorem renTy_natELLTy (ξ : Nat → Nat) : renTy ξ natELLTy = natELLTy := rfl

/-- Closed-type invariance of `wordELLTy` under `renTy ξ`. -/
@[simp] theorem renTy_wordELLTy (ξ : Nat → Nat) : renTy ξ wordELLTy = wordELLTy := rfl

/-- Closed-type invariance of `natELLTy` under `substTy σ`. -/
@[simp] theorem substTy_natELLTy (σ : Nat → ELLTy) : substTy σ natELLTy = natELLTy := rfl

/-- Closed-type invariance of `wordELLTy` under `substTy σ`. -/
@[simp] theorem substTy_wordELLTy (σ : Nat → ELLTy) : substTy σ wordELLTy = wordELLTy := rfl

/-- Apply linear variables `off, off + 1, ..., off + n - 1` right-associated onto `base`. -/
def applyChain : Nat → Nat → ELLTerm → ELLTerm
  | _, 0, base => base
  | off, n + 1, base => .app (.var off) (applyChain (off + 1) n base)

/-- Church numeral `n` in `ELL2` (`Nat_ELL`). -/
def churchNatELL (n : Nat) : ELLTerm :=
  .tlam (.lam (.letBang (.var 0)
    (.box (List.replicate n 0) (.lam (applyChain 1 n (.var 0))))))

/-- Church binary word `w` in `ELL2` (`Word_ELL`), associating bit `0` outermost so that
`churchWordELL [b₀, ..., b_{n-1}]` applies `d_{b₀} (d_{b₁} ... (d_{b_{n-1}} x))`. -/
def churchWordELL (w : Word) : ELLTerm :=
  .tlam (.lam (.lam (.letBang (.var 0) (.letBang (.var 1)
    (.box (w.map (fun b => if b then 1 else 0)) (.lam (applyChain 1 w.length (.var 0))))))))

private theorem applyChain_boxDepth (off n : Nat) (base : ELLTerm) :
    boxDepth (applyChain off n base) = boxDepth base := by
  induction n generalizing off with
  | zero => rfl
  | succ k ih => simp only [applyChain, boxDepth, ih]; exact Nat.max_eq_right (Nat.zero_le _)

/-- Every `churchNatELL n` has box-depth `1`. -/
theorem churchNatELL_boxDepth (n : Nat) : boxDepth (churchNatELL n) = 1 := by
  simp [churchNatELL, boxDepth, applyChain_boxDepth]

/-- Every `churchWordELL w` has box-depth `1`. -/
theorem churchWordELL_boxDepth (w : Word) : boxDepth (churchWordELL w) = 1 := by
  simp [churchWordELL, boxDepth, applyChain_boxDepth]

private theorem applyChain_isNormal (off n : Nat) (k : Nat) :
    IsNormal (applyChain off n (.var k)) := by
  induction n generalizing off with
  | zero => intro t' h; cases h with | beta hb => cases hb | comm hc => cases hc
  | succ m ih =>
      intro t' h
      cases h with
      | beta hb =>
          cases hb with
          | appL h1 => cases h1
          | appR h2 => exact ih (off + 1) _ (.beta h2)
      | comm hc =>
          cases hc with
          | appL h1 => cases h1
          | appR h2 => exact ih (off + 1) _ (.comm h2)

/-- Every `churchNatELL n` is in normal form. -/
theorem churchNatELL_isNormal (n : Nat) : IsNormal (churchNatELL n) := by
  intro t' h
  cases h with
  | beta hb =>
      cases hb with
      | tlam h1 =>
          cases h1 with
          | lam h2 =>
              cases h2 with
              | letBangL h3 => cases h3
              | letBangR h3 =>
                  cases h3 with
                  | boxBody h4 =>
                      cases h4 with
                      | lam h5 => exact applyChain_isNormal 1 n 0 _ (.beta h5)
  | comm hc =>
      cases hc with
      | tlam h1 =>
          cases h1 with
          | lam h2 =>
              cases h2 with
              | letBangL h3 => cases h3
              | letBangR h3 =>
                  cases h3 with
                  | boxBody h4 =>
                      cases h4 with
                      | lam h5 => exact applyChain_isNormal 1 n 0 _ (.comm h5)

/-- Every `churchWordELL w` is in normal form. -/
theorem churchWordELL_isNormal (w : Word) : IsNormal (churchWordELL w) := by
  intro t' h
  cases h with
  | beta hb =>
      cases hb with
      | tlam h1 => cases h1 with | lam h2 => cases h2 with | lam h3 =>
          cases h3 with
          | letBangL h4 => cases h4
          | letBangR h4 =>
              cases h4 with
              | letBangL h5 => cases h5
              | letBangR h5 =>
                  cases h5 with
                  | boxBody h6 =>
                      cases h6 with
                      | lam h7 => exact applyChain_isNormal 1 w.length 0 _ (.beta h7)
  | comm hc =>
      cases hc with
      | tlam h1 => cases h1 with | lam h2 => cases h2 with | lam h3 =>
          cases h3 with
          | letBangL h4 => cases h4
          | letBangR h4 =>
              cases h4 with
              | letBangL h5 => cases h5
              | letBangR h5 =>
                  cases h5 with
                  | boxBody h6 =>
                      cases h6 with
                      | lam h7 => exact applyChain_isNormal 1 w.length 0 _ (.comm h7)

/-- Injectivity of `churchNatELL`. -/
theorem churchNatELL_injective {m n : Nat} (h : churchNatELL m = churchNatELL n) : m = n := by
  simp only [churchNatELL, ELLTerm.tlam.injEq, ELLTerm.lam.injEq, ELLTerm.letBang.injEq,
    ELLTerm.box.injEq, true_and] at h
  simpa using congrArg List.length h.1

/-- Injectivity of `churchWordELL`. -/
theorem churchWordELL_injective {w₁ w₂ : Word} (h : churchWordELL w₁ = churchWordELL w₂) :
    w₁ = w₂ := by
  simp only [churchWordELL, ELLTerm.tlam.injEq, ELLTerm.lam.injEq, ELLTerm.letBang.injEq,
    ELLTerm.box.injEq, true_and] at h
  have hxs := h.1
  have hm : ∀ a b : Bool, (if a then (1 : Nat) else 0) = (if b then 1 else 0) → a = b := by
    intro a b; cases a <;> cases b <;> simp
  clear h
  induction w₁ generalizing w₂ with
  | nil => cases w₂ with | nil => rfl | cons => cases hxs
  | cons a as ih =>
      cases w₂ with
      | nil => cases hxs
      | cons b bs =>
          simp only [List.map_cons, List.cons.injEq] at hxs
          exact congrArg₂ List.cons (hm a b hxs.1) (ih hxs.2)

/-- `boxPow d` is injective on `ELLTerm`. -/
theorem boxPow_injective : ∀ (d : Nat) {t₁ t₂ : ELLTerm}, boxPow d t₁ = boxPow d t₂ → t₁ = t₂
  | 0, _, _, h => h
  | d + 1, _, _, h => by injection h with _ hb; exact boxPow_injective d hb

/-- `boxPow d` preserves `IsNormal`. -/
theorem boxPow_isNormal : ∀ (d : Nat) {t : ELLTerm}, IsNormal t → IsNormal (boxPow d t)
  | 0, _, ht => ht
  | d + 1, t, ht => by
      intro t' h
      cases h with
      | beta hb => cases hb with | boxBody hb' => exact boxPow_isNormal d ht _ (.beta hb')
      | comm hc => cases hc with | boxBody hc' => exact boxPow_isNormal d ht _ (.comm hc')

/-- Exact `fullSize` of `applyChain`. -/
theorem applyChain_fullSize (off n : Nat) (base : ELLTerm) :
    fullSize (applyChain off n base) = fullSize base + 2 * n := by
  induction n generalizing off with
  | zero => simp [applyChain]
  | succ k ih => simp only [applyChain, fullSize, ih]; omega

/-- Exact `fullSize` of `churchWordELL w`. -/
theorem churchWordELL_fullSize (w : Word) :
    fullSize (churchWordELL w) = 3 * w.length + 10 := by
  simp only [churchWordELL, fullSize, List.length_map, applyChain_fullSize]; omega

/-- Exact `fullSize` of `boxPow d t`. -/
theorem boxPow_fullSize (d : Nat) (t : ELLTerm) :
    fullSize (boxPow d t) = fullSize t + d := by
  induction d with
  | zero => simp [boxPow]
  | succ k ih => simp only [boxPow, fullSize, List.length_nil, ih]; omega

private theorem ctxSplit_replicate_head (T : ELLTy) (off k : Nat) :
    CtxSplit (some T :: (List.replicate off none ++ (List.replicate (k + 1) (.lolli T T)).map some))
      (none :: (List.replicate off none ++ some (.lolli T T) :: List.replicate k none))
      (some T :: (List.replicate (off + 1) none ++ (List.replicate k (.lolli T T)).map some)) := by
  refine CtxSplit.right ?_
  induction off with
  | zero =>
      refine CtxSplit.left ?_
      induction k with | zero => exact CtxSplit.nil | succ _ ih => exact CtxSplit.right ih
  | succ m ih =>
      simp only [List.replicate_succ, List.cons_append]
      exact CtxSplit.none ih

private theorem hasType_applyChain (T : ELLTy) (n : Nat) :
    ∀ off : Nat,
      HasType [] (some T :: (List.replicate off none ++ (List.replicate n (.lolli T T)).map some))
        (applyChain (off + 1) n (.var 0)) T := by
  induction n with
  | zero => intro _; exact .var rfl
  | succ k ih =>
      intro off
      refine .app (ctxSplit_replicate_head T off k) (.var ?_) (ih (off + 1))
      clear ih
      induction off with
      | zero => rfl
      | succ m ih => simp only [List.replicate_succ, List.getElem?_cons_succ] at ih ⊢; exact ih

private theorem captureTyping_replicate {Δ : List ELLTy} {k : Nat} {A : ELLTy}
    (hk : Δ[k]? = some A) (n : Nat) :
    CaptureTyping Δ (List.replicate n k) (List.replicate n A) := by
  induction n with
  | zero => exact CaptureTyping.nil
  | succ _ ih => exact CaptureTyping.cons hk ih

private theorem churchNatELL_typed_closed (n : Nat) : HasType [] [] (churchNatELL n) natELLTy := by
  refine .tlam (.lam (.letBang (.left .nil) (.var rfl)
    (.box (captureTyping_replicate rfl n) (.lam ?_))))
  simpa only [List.replicate_zero, List.nil_append] using hasType_applyChain (.tvar 0) n 0

private theorem churchWordELL_typed_closed (w : Word) : HasType [] [] (churchWordELL w) wordELLTy := by
  refine .tlam (.lam (.lam (.letBang (.left (.right .nil)) (.var rfl)
    (.letBang (.none (.left .nil)) (.var rfl)
      (.box (As := List.replicate w.length (.lolli (.tvar 0) (.tvar 0))) ?_ (.lam ?_))))))
  · change CaptureTyping [.lolli (.tvar 0) (.tvar 0), .lolli (.tvar 0) (.tvar 0)]
      (w.map (fun b => if b then 1 else 0)) (List.replicate w.length (.lolli (.tvar 0) (.tvar 0)))
    induction w with
    | nil => exact CaptureTyping.nil
    | cons b bs ih =>
        refine CaptureTyping.cons ?_ ih
        cases b <;> rfl
  · simpa only [List.replicate_zero, List.nil_append] using hasType_applyChain (.tvar 0) w.length 0

/-- Weaken a closed `HasType [] [] t A` derivation to arbitrary exponential/linear contexts `Δ ; Γ`. -/
theorem hasType_weaken_empty {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy}
    (h : HasType [] [] t A) : HasType Δ Γ t A := by
  have h1 : HasType Δ [] t A := by
    simpa only [renBang_id] using hasType_renBang (ξ := id) h (fun _ _ hx => by cases hx)
  have h2 : HasType Δ (emptyLike Γ) t A := by
    simpa only [List.nil_append] using hasType_weaken_lin_append h1 (emptyLike_empty Γ)
  exact hasType_weaken_split_left h2 (ctxSplit_emptyLeft Γ)

/-- Every Church numeral `churchNatELL n` is well-typed at `natELLTy`. -/
theorem churchNatELL_typed (n : Nat) {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (churchNatELL n) natELLTy :=
  hasType_weaken_empty (churchNatELL_typed_closed n)

/-- Every Church binary word `churchWordELL w` is well-typed at `wordELLTy`. -/
theorem churchWordELL_typed (w : Word) {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (churchWordELL w) wordELLTy :=
  hasType_weaken_empty (churchWordELL_typed_closed w)

/-- Wrapping a closed well-typed term in `boxPow d` types at `bangPow d A`. -/
theorem boxPow_typed : ∀ (d : Nat) {Δ : List ELLTy} {Γ : List (Option ELLTy)} {t : ELLTerm} {A : ELLTy},
    HasType [] [] t A → HasType Δ Γ (boxPow d t) (bangPow d A)
  | 0, _, _, _, _, ht => hasType_weaken_empty ht
  | d + 1, _, _, _, _, ht => .box .nil (boxPow_typed d ht)

/-- `ELL2`-computability of `f : Word → Word`: there exists a closed `ELL2` term
`t : Word_ELL ⊸ !^d Word_ELL` normalizing `t (churchWordELL w)` to `!^d (churchWordELL (f w))`. -/
def ELLComputable (f : Word → Word) : Prop :=
  ∃ (t : ELLTerm) (d : Nat),
    HasType [] [] t (.lolli wordELLTy (bangPow d wordELLTy)) ∧
    ∀ w : Word, ELLSteps (.app t (churchWordELL w)) (boxPow d (churchWordELL (f w)))

/-! ### Part 1b: Reduction Congruence Helpers & Elementary `Nat_ELL` Combinators -/

/-- Congruence of `ELLSteps` under `lam`. -/
theorem ellSteps_lam {t t' : ELLTerm} (h : ELLSteps t t') : ELLSteps (.lam t) (.lam t') := by
  induction h with
  | refl => exact Star.refl _
  | head h1 _ ih =>
      exact Star.head (by
        cases h1 with | beta hb => exact .beta (.lam hb) | comm hc => exact .comm (.lam hc)) ih

/-- Congruence of `ELLSteps` on the left of `app`. -/
theorem ellSteps_appL {t t' u : ELLTerm} (h : ELLSteps t t') : ELLSteps (.app t u) (.app t' u) := by
  induction h with
  | refl => exact Star.refl _
  | head h1 _ ih =>
      exact Star.head (by
        cases h1 with | beta hb => exact .beta (.appL hb) | comm hc => exact .comm (.appL hc)) ih

/-- Congruence of `ELLSteps` on the right of `app`. -/
theorem ellSteps_appR {t u u' : ELLTerm} (h : ELLSteps u u') : ELLSteps (.app t u) (.app t u') := by
  induction h with
  | refl => exact Star.refl _
  | head h1 _ ih =>
      exact Star.head (by
        cases h1 with | beta hb => exact .beta (.appR hb) | comm hc => exact .comm (.appR hc)) ih

/-- Congruence of `ELLSteps` on both arguments of `app`. -/
theorem ellSteps_app {t t' u u' : ELLTerm} (h1 : ELLSteps t t') (h2 : ELLSteps u u') :
    ELLSteps (.app t u) (.app t' u') :=
  (ellSteps_appL h1).trans (ellSteps_appR h2)

/-- Congruence of `ELLSteps` on the left component of `pair`. -/
theorem ellSteps_pairL {t t' u : ELLTerm} (h : ELLSteps t t') :
    ELLSteps (.pair t u) (.pair t' u) := by
  induction h with
  | refl => exact Star.refl _
  | head h1 _ ih =>
      exact Star.head (by
        cases h1 with | beta hb => exact .beta (.pairL hb) | comm hc => exact .comm (.pairL hc)) ih

/-- Congruence of `ELLSteps` on the right component of `pair`. -/
theorem ellSteps_pairR {t u u' : ELLTerm} (h : ELLSteps u u') :
    ELLSteps (.pair t u) (.pair t u') := by
  induction h with
  | refl => exact Star.refl _
  | head h1 _ ih =>
      exact Star.head (by
        cases h1 with | beta hb => exact .beta (.pairR hb) | comm hc => exact .comm (.pairR hc)) ih

/-- Congruence of `ELLSteps` on both components of `pair`. -/
theorem ellSteps_pair {t t' u u' : ELLTerm} (h1 : ELLSteps t t') (h2 : ELLSteps u u') :
    ELLSteps (.pair t u) (.pair t' u') :=
  (ellSteps_pairL h1).trans (ellSteps_pairR h2)

/-- Congruence of `ELLSteps` on the scrutinee of `letPair`. -/
theorem ellSteps_letPairL {p p' t : ELLTerm} (h : ELLSteps p p') :
    ELLSteps (.letPair p t) (.letPair p' t) := by
  induction h with
  | refl => exact Star.refl _
  | head h1 _ ih =>
      exact Star.head (by
        cases h1 with
        | beta hb => exact .beta (.letPairL hb)
        | comm hc => exact .comm (.letPairL hc)) ih

/-- Congruence of `ELLSteps` under `tlam`. -/
theorem ellSteps_tlam {t t' : ELLTerm} (h : ELLSteps t t') : ELLSteps (.tlam t) (.tlam t') := by
  induction h with
  | refl => exact Star.refl _
  | head h1 _ ih =>
      exact Star.head (by
        cases h1 with | beta hb => exact .beta (.tlam hb) | comm hc => exact .comm (.tlam hc)) ih

/-- Congruence of `ELLSteps` under `tapp`. -/
theorem ellSteps_tapp {t t' : ELLTerm} (h : ELLSteps t t') : ELLSteps (.tapp t) (.tapp t') := by
  induction h with
  | refl => exact Star.refl _
  | head h1 _ ih =>
      exact Star.head (by
        cases h1 with | beta hb => exact .beta (.tapp hb) | comm hc => exact .comm (.tapp hc)) ih

/-- Congruence of `ELLSteps` inside `box`. -/
theorem ellSteps_boxBody {xs : List Nat} {b b' : ELLTerm} (h : ELLSteps b b') :
    ELLSteps (.box xs b) (.box xs b') := by
  induction h with
  | refl => exact Star.refl _
  | head h1 _ ih =>
      exact Star.head (by
        cases h1 with
        | beta hb => exact .beta (.boxBody hb)
        | comm hc => exact .comm (.boxBody hc)) ih

/-- Congruence of `ELLSteps` under `boxPow d`. -/
theorem ellSteps_boxPow : ∀ (d : Nat) {t t' : ELLTerm}, ELLSteps t t' → ELLSteps (boxPow d t) (boxPow d t')
  | 0, _, _, h => h
  | d + 1, _, _, h => ellSteps_boxBody (ellSteps_boxPow d h)

/-- Congruence of `ELLSteps` on the scrutinee of `letBang`. -/
theorem ellSteps_letBangL {e e' t : ELLTerm} (h : ELLSteps e e') :
    ELLSteps (.letBang e t) (.letBang e' t) := by
  induction h with
  | refl => exact Star.refl _
  | head h1 _ ih =>
      exact Star.head (by
        cases h1 with
        | beta hb => exact .beta (.letBangL hb)
        | comm hc => exact .comm (.letBangL hc)) ih

/-- Congruence of `ELLSteps` on the body of `letBang`. -/
theorem ellSteps_letBangR {e t t' : ELLTerm} (h : ELLSteps t t') :
    ELLSteps (.letBang e t) (.letBang e t') := by
  induction h with
  | refl => exact Star.refl _
  | head h1 _ ih =>
      exact Star.head (by
        cases h1 with
        | beta hb => exact .beta (.letBangR hb)
        | comm hc => exact .comm (.letBangR hc)) ih

/-- Single `β_⊸` step composed with remaining `ELLSteps`. -/
theorem ellSteps_app_lam {t u r : ELLTerm} (h : ELLSteps (substLin0 u t) r) :
    ELLSteps (.app (.lam t) u) r :=
  Star.head (.beta (.betaLam t u)) h

/-- Single `β_∀` step composed with remaining `ELLSteps`. -/
theorem ellSteps_tapp_tlam {t r : ELLTerm} (h : ELLSteps t r) :
    ELLSteps (.tapp (.tlam t)) r :=
  Star.head (.beta (.betaForall t)) h

/-- Single `β_!` step composed with remaining `ELLSteps`. -/
theorem ellSteps_letBang_box {xs : List Nat} {body t r : ELLTerm}
    (h : ELLSteps (substBang0 xs body t) r) :
    ELLSteps (.letBang (.box xs body) t) r :=
  Star.head (.beta (.betaBang xs body t)) h

/-- Single `β_⊗` step composed with remaining `ELLSteps`. -/
theorem ellSteps_letPair_pair {u v t r : ELLTerm} (h : ELLSteps (substLin01 u v t) r) :
    ELLSteps (.letPair (.pair u v) t) r :=
  Star.head (.beta (.betaPair u v t)) h

/-- Iterate applying a term function `f` `n` times onto `x`: `f^n(x)`. -/
def iterApp (f : ELLTerm) : Nat → ELLTerm → ELLTerm
  | 0, x => x
  | n + 1, x => .app f (iterApp f n x)

/-- Substituting over a `LinScoped 0` term leaves it unchanged. -/
theorem substLin_zero {t : ELLTerm} (h : LinScoped 0 t) (ρ : Nat → ELLTerm) :
    substLin ρ t = t := by
  rw [substLin_congr_scoped h (fun _ h0 => absurd h0 (Nat.not_lt_zero _)) (ρ₂ := .var), substLin_var]

/-- Renaming over a `LinScoped 0` term leaves it unchanged. -/
theorem renLin_zero {t : ELLTerm} (h : LinScoped 0 t) :
    ∀ ξ : Nat → Nat, renLin ξ t = t := by
  have gen : ∀ (t : ELLTerm) (n : Nat) (ξ₁ ξ₂ : Nat → Nat),
      LinScoped n t → (∀ i < n, ξ₁ i = ξ₂ i) → renLin ξ₁ t = renLin ξ₂ t := by
    intro t; induction t with
    | var i => intro n ξ₁ ξ₂ hi heq; exact congrArg ELLTerm.var (heq i hi)
    | unit | box _ _ => intro _ _ _ _ _; rfl
    | lam t ih =>
        intro n ξ₁ ξ₂ ht heq
        refine congrArg ELLTerm.lam (ih (n + 1) (liftRen ξ₁) (liftRen ξ₂) ht fun i hi => ?_)
        cases i with | zero => rfl | succ j => exact congrArg (· + 1) (heq j (by omega))
    | tlam t ih => intro n ξ₁ ξ₂ ht heq; exact congrArg ELLTerm.tlam (ih n ξ₁ ξ₂ ht heq)
    | tapp t ih => intro n ξ₁ ξ₂ ht heq; exact congrArg ELLTerm.tapp (ih n ξ₁ ξ₂ ht heq)
    | app t u iht ihu | pair t u iht ihu | letUnit t u iht ihu | letBang t u iht ihu =>
        intro n ξ₁ ξ₂ ⟨ht, hu⟩ heq
        simp only [renLin, iht n ξ₁ ξ₂ ht heq, ihu n ξ₁ ξ₂ hu heq]
    | letPair p t ihp iht =>
        intro n ξ₁ ξ₂ ⟨hp, ht⟩ heq
        simp only [renLin, ihp n ξ₁ ξ₂ hp heq]
        refine congrArg (ELLTerm.letPair _) (iht (n + 2) (liftRen2 ξ₁) (liftRen2 ξ₂) ht fun i hi => ?_)
        cases i with
        | zero => rfl
        | succ k => cases k with | zero => rfl | succ j => exact congrArg (· + 2) (heq j (by omega))
  intro ξ
  rw [gen t 0 ξ id h (fun _ h0 => absurd h0 (Nat.not_lt_zero _)), renLin_id]

private theorem listToLinSubst_replicate_get (body : ELLTerm) (n k : Nat) (hk : k < n) :
    listToLinSubst (List.replicate n body) k = body := by
  simp only [listToLinSubst, List.getElem?_replicate, hk, ↓reduceIte, Option.getD_some]

private theorem substLin_lift_applyChain_empty (body : ELLTerm) (hb : LinScoped 0 body) (n : Nat) :
    ∀ off : Nat,
      substLin (liftLinSubst (listToLinSubst (List.replicate (off + n) body)))
        (applyChain (off + 1) n (.var 0)) =
      iterApp body n (.var 0) := by
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
      intro off
      simp only [applyChain, substLin, liftLinSubst, iterApp]
      have hg : listToLinSubst (List.replicate (off + (k + 1)) body) off = body :=
        listToLinSubst_replicate_get body (off + (k + 1)) off (by omega)
      rw [hg, renLin_zero hb]
      have hrec := ih (off + 1)
      rw [show off + 1 + k = off + (k + 1) by omega] at hrec
      rw [hrec]

/-- Evaluating `churchNatELL n` on a closed box `box [] fn` yields `box [] (λ x. fn^n x)`. -/
theorem churchNatELL_apply_empty (n : Nat) {fn : ELLTerm} (hfn : LinScoped 0 fn) :
    ELLSteps (.app (.tapp (churchNatELL n)) (.box [] fn))
      (.box [] (.lam (iterApp fn n (.var 0)))) := by
  unfold churchNatELL
  refine ellSteps_appL (ellSteps_tapp_tlam (Star.refl _)) |>.trans ?_
  refine ellSteps_app_lam ?_
  have hs0 : substLin0 (.box [] fn) (.letBang (.var 0)
      (.box (List.replicate n 0) (.lam (applyChain 1 n (.var 0))))) =
      .letBang (.box [] fn) (.box (List.replicate n 0) (.lam (applyChain 1 n (.var 0)))) := rfl
  rw [hs0]
  refine ellSteps_letBang_box ?_
  have hexp : ∀ m off : Nat,
      expandBangListAux (substBang0Env [] fn) off (List.replicate m 0) =
        ([], List.replicate m fn, off) := by
    intro m; induction m with
    | zero => intro off; rfl
    | succ j ih =>
        intro off
        simp only [List.replicate_succ, expandBangListAux, substBang0Env, List.length_nil,
          Nat.add_zero, List.nil_append, ih]
        rw [renLin_zero hfn]
  simp only [substBang0, substBangPar, hexp, substLin]
  have hsub := substLin_lift_applyChain_empty fn hfn n 0
  simp only [Nat.zero_add] at hsub
  rw [hsub]
  exact Star.refl _

private theorem expandBangListAux_double_env (fn : ELLTerm) :
    ∀ (m off : Nat),
      expandBangListAux (substBang0Env [0, 0] fn) off (List.replicate m 0) =
        (List.replicate (2 * m) 0,
          (List.range m).map (fun i => renLin (· + (off + 2 * i)) fn),
          off + 2 * m) := by
  intro m; induction m with
  | zero => intro off; rfl
  | succ j ih =>
      intro off
      simp only [List.replicate_succ, expandBangListAux, substBang0Env, List.length_cons,
        List.length_nil, ih (off + 2), show 2 * (j + 1) = 2 * j + 2 by omega,
        show off + 2 + 2 * j = off + 2 * (j + 1) by omega]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · rw [show 2 * j + 2 = 2 + 2 * j by omega]; rfl
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg (_ :: ·) (List.map_congr_left fun i _ => ?_)
        simp only [Function.comp_apply, show off + 2 + 2 * i = off + 2 * (i + 1) by omega]

private def dblBody : ELLTerm :=
  .lam (.app (.var 1) (.app (.var 2) (.var 0)))

private def dblChain : Nat → Nat → ELLTerm → ELLTerm
  | 0, _, base => base
  | n + 1, off, base => .app (renLin (· + (2 * off + 1)) dblBody) (dblChain n (off + 1) base)

private theorem substLin_dbl_applyChain (n : Nat) :
    ∀ off : Nat,
      substLin (liftLinSubst (listToLinSubst
          ((List.range (off + n)).map (fun i => renLin (· + (2 * i)) dblBody))))
        (applyChain (off + 1) n (.var 0)) =
      dblChain n off (.var 0) := by
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
      intro off
      simp only [applyChain, substLin, liftLinSubst, dblChain]
      have hget : listToLinSubst
          ((List.range (off + (k + 1))).map (fun i => renLin (· + (2 * i)) dblBody)) off =
          renLin (· + (2 * off)) dblBody := by
        simp only [listToLinSubst, List.getElem?_map,
          List.getElem?_range (show off < off + (k + 1) by omega),
          Option.map_some, Option.getD_some]
      rw [hget, renLin_renLin]
      have hcomp : renLin (fun i => i + 2 * off + 1) dblBody =
          renLin (fun x => x + (2 * off + 1)) dblBody := by
        congr 1
      rw [hcomp]
      have hrec := ih (off + 1)
      rw [show off + 1 + k = off + (k + 1) by omega] at hrec
      exact congrArg (ELLTerm.app _) hrec

private theorem dblChain_reduces :
    ∀ (n off : Nat) (base : ELLTerm),
      ELLSteps (dblChain n off base) (applyChain (2 * off + 1) (2 * n) base) := by
  intro n; induction n with
  | zero => intro _ _; exact Star.refl _
  | succ m ih =>
      intro off base
      simp only [dblChain]
      have hr : renLin (· + (2 * off + 1)) dblBody =
          .lam (.app (.var (2 * off + 2)) (.app (.var (2 * off + 3)) (.var 0))) := by
        simp only [dblBody, renLin, liftRen, Nat.zero_add]
        rw [show 2 * off + 1 + 1 = 2 * off + 2 by omega,
          show 1 + (2 * off + 1) + 1 = 2 * off + 3 by omega]
      rw [hr]
      refine ellSteps_app_lam ?_
      have hs : substLin0 (dblChain m (off + 1) base)
          (.app (.var (2 * off + 2)) (.app (.var (2 * off + 3)) (.var 0))) =
          .app (.var (2 * off + 1)) (.app (.var (2 * off + 2)) (dblChain m (off + 1) base)) := rfl
      rw [hs]
      have hsub := ellSteps_appR (t := .var (2 * off + 1))
        (ellSteps_appR (t := .var (2 * off + 2)) (ih (off + 1) base))
      refine hsub.trans ?_
      rw [show 2 * (off + 1) + 1 = 2 * off + 3 by omega,
        show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
      exact Star.refl _

/-- Linear doubling on Church numerals (`doubleNatELL : Nat_ELL ⊸ Nat_ELL`). -/
def doubleNatELL : ELLTerm :=
  .lam (.tlam (.lam (.letBang (.var 0)
    (.app (.tapp (.var 1)) (.box [0, 0] dblBody)))))

private theorem doubleNatELL_typed_closed :
    HasType [] [] doubleNatELL (.lolli natELLTy natELLTy) := by
  refine .lam (.tlam (.lam (.letBang (.left (.right .nil)) (.var rfl)
    (.app (.none (.left .nil))
      (.tapp (A := .lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (.lolli (.tvar 0) (.tvar 0))))
        (B := .tvar 0) (.var rfl))
      (.box (As := [.lolli (.tvar 0) (.tvar 0), .lolli (.tvar 0) (.tvar 0)]) ?_ (.lam ?_))))))
  · exact CaptureTyping.cons rfl (CaptureTyping.cons rfl CaptureTyping.nil)
  · exact .app (.right (.left (.right .nil))) (.var rfl)
      (.app (.right (.none (.left .nil))) (.var rfl) (.var rfl))

/-- `doubleNatELL` is closed and well-typed at `Nat_ELL ⊸ Nat_ELL`. -/
theorem doubleNatELL_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ doubleNatELL (.lolli natELLTy natELLTy) :=
  hasType_weaken_empty doubleNatELL_typed_closed

/-- Exact operational semantics of `doubleNatELL`:
`doubleNatELL (churchNatELL n) ⟶* churchNatELL (2 * n)`. -/
theorem doubleNatELL_reduces (n : Nat) :
    ELLSteps (.app doubleNatELL (churchNatELL n)) (churchNatELL (2 * n)) := by
  unfold doubleNatELL
  refine ellSteps_app_lam ?_
  have hrb : renBang (· + 1) (renLin (· + 1) (churchNatELL n)) = churchNatELL n := by
    rw [renLin_zero (hasType_scoped (churchNatELL_typed n (Δ := []) (Γ := []))).1]
    simp [churchNatELL, renBang, liftRen]
  have hs0 : substLin0 (churchNatELL n)
      (.tlam (.lam (.letBang (.var 0) (.app (.tapp (.var 1)) (.box [0, 0] dblBody))))) =
      .tlam (.lam (.letBang (.var 0) (.app (.tapp (churchNatELL n)) (.box [0, 0] dblBody)))) := by
    simp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env]
    rw [hrb]
  rw [hs0]
  refine ellSteps_tlam (ellSteps_lam (ellSteps_letBangR ?_))
  refine ellSteps_appL (ellSteps_tapp_tlam (Star.refl _)) |>.trans ?_
  refine ellSteps_app_lam ?_
  have hs1 : substLin0 (.box [0, 0] dblBody)
      (.letBang (.var 0) (.box (List.replicate n 0) (.lam (applyChain 1 n (.var 0))))) =
      .letBang (.box [0, 0] dblBody) (.box (List.replicate n 0) (.lam (applyChain 1 n (.var 0)))) := rfl
  rw [hs1]
  refine ellSteps_letBang_box ?_
  simp only [substBang0, substBangPar, expandBangListAux_double_env, Nat.zero_add, substLin]
  have hsub := substLin_dbl_applyChain n 0
  simp only [Nat.zero_add] at hsub
  rw [hsub]
  refine ellSteps_boxBody (ellSteps_lam ?_)
  simpa only [Nat.mul_zero, Nat.zero_add] using dblChain_reduces n 0 (.var 0)

/-- Functorial exponential combinator on Church numerals (`expNatELL : Nat_ELL ⊸ !Nat_ELL`). -/
def expNatELL : ELLTerm :=
  .lam (.letBang (.app (.tapp (.var 0)) (.box [] doubleNatELL))
    (.box [0] (.app (.var 0) (churchNatELL 1))))

private theorem expNatELL_typed_closed :
    HasType [] [] expNatELL (.lolli natELLTy (.bang natELLTy)) := by
  refine .lam (.letBang (.left .nil)
    (.app (.left .nil)
      (.tapp (A := .lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (.lolli (.tvar 0) (.tvar 0))))
        (B := natELLTy) (.var rfl))
      (.box .nil doubleNatELL_typed))
    (.box (CaptureTyping.cons rfl CaptureTyping.nil)
      (.app (.left .nil) (.var rfl) (churchNatELL_typed 1))))

/-- `expNatELL` is closed and well-typed at `Nat_ELL ⊸ !Nat_ELL`. -/
theorem expNatELL_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ expNatELL (.lolli natELLTy (.bang natELLTy)) :=
  hasType_weaken_empty expNatELL_typed_closed

private theorem iterApp_doubleNatELL_reduces :
    ∀ n k : Nat,
      ELLSteps (iterApp doubleNatELL n (churchNatELL k)) (churchNatELL (2 ^ n * k))
  | 0, k => by simp only [iterApp, Nat.pow_zero, Nat.one_mul]; exact Star.refl _
  | n + 1, k => by
      simp only [iterApp]
      refine (ellSteps_appR (iterApp_doubleNatELL_reduces n k)).trans ?_
      refine (doubleNatELL_reduces (2 ^ n * k)).trans ?_
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, Nat.mul_assoc]
      exact Star.refl _

/-- Exact operational semantics of `expNatELL`:
`expNatELL (churchNatELL n) ⟶* box [] (churchNatELL (2 ^ n))`. -/
theorem expNatELL_reduces (n : Nat) :
    ELLSteps (.app expNatELL (churchNatELL n)) (.box [] (churchNatELL (2 ^ n))) := by
  unfold expNatELL
  refine ellSteps_app_lam ?_
  have hcn : substLin0 (churchNatELL n)
      (.letBang (.app (.tapp (.var 0)) (.box [] doubleNatELL))
        (.box [0] (.app (.var 0) (churchNatELL 1)))) =
      .letBang (.app (.tapp (churchNatELL n)) (.box [] doubleNatELL))
        (.box [0] (.app (.var 0) (churchNatELL 1))) := rfl
  rw [hcn]
  have hdbl : LinScoped 0 doubleNatELL :=
    (hasType_scoped doubleNatELL_typed_closed).1
  refine (ellSteps_letBangL (churchNatELL_apply_empty n hdbl)).trans ?_
  refine ellSteps_letBang_box ?_
  simp only [substBang0, substBangPar, expandBangListAux, substBang0Env, List.length_nil,
    Nat.add_zero, List.nil_append, listToLinSubst, List.getElem?_cons_zero, Option.getD_some,
    substLin]
  rw [show (fun x : Nat => x) = id from rfl, renLin_id,
    substLin_zero (hasType_scoped (churchNatELL_typed 1 (Δ := []) (Γ := []))).1]
  refine ellSteps_boxBody (ellSteps_app_lam ?_)
  have hsub : substLin0 (churchNatELL 1) (iterApp doubleNatELL n (.var 0)) =
      iterApp doubleNatELL n (churchNatELL 1) := by
    clear hcn
    induction n with
    | zero => rfl
    | succ k ih =>
        simp only [iterApp, substLin0, substLin] at ih ⊢
        rw [substLin_zero hdbl, ih]
  rw [hsub]
  simpa only [Nat.mul_one] using iterApp_doubleNatELL_reduces n 1

/-- `d`-fold iterated exponential on Church numerals (`iterExpELL d : Nat_ELL ⊸ !^d Nat_ELL`),
constructed by `d` nested functorial promotion boxes. -/
def iterExpELL : Nat → ELLTerm
  | 0 => .lam (.var 0)
  | d + 1 => .lam (.letBang (.app expNatELL (.var 0)) (.box [0] (.app (iterExpELL d) (.var 0))))

private theorem iterExpELL_typed_closed :
    ∀ d : Nat, HasType [] [] (iterExpELL d) (.lolli natELLTy (bangPow d natELLTy))
  | 0 => .lam (.var rfl)
  | d + 1 =>
      .lam (.letBang (.left .nil)
        (.app (.right .nil) expNatELL_typed (.var rfl))
        (.box (CaptureTyping.cons rfl CaptureTyping.nil)
          (.app (.right .nil) (hasType_weaken_empty (iterExpELL_typed_closed d)) (.var rfl))))

/-- `iterExpELL d` is closed and well-typed at `Nat_ELL ⊸ bangPow d natELLTy`. -/
theorem iterExpELL_typed (d : Nat) {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (iterExpELL d) (.lolli natELLTy (bangPow d natELLTy)) :=
  hasType_weaken_empty (iterExpELL_typed_closed d)

/-- Exact operational semantics of `iterExpELL d`:
`iterExpELL d (churchNatELL n) ⟶* boxPow d (churchNatELL (iterExp d n))`. -/
theorem iterExpELL_reduces :
    ∀ (d n : Nat), ELLSteps (.app (iterExpELL d) (churchNatELL n)) (boxPow d (churchNatELL (iterExp d n)))
  | 0, n => ellSteps_app_lam (Star.refl _)
  | d + 1, n => by
      simp only [iterExpELL]
      refine ellSteps_app_lam ?_
      have hs : substLin0 (churchNatELL n)
          (.letBang (.app expNatELL (.var 0)) (.box [0] (.app (iterExpELL d) (.var 0)))) =
          .letBang (.app expNatELL (churchNatELL n)) (.box [0] (.app (iterExpELL d) (.var 0))) := by
        simp only [substLin0, substLin, substLin0Env]
        rw [substLin_zero (hasType_scoped expNatELL_typed_closed).1]
      rw [hs]
      refine (ellSteps_letBangL (expNatELL_reduces n)).trans ?_
      refine ellSteps_letBang_box ?_
      simp only [substBang0, substBangPar, expandBangListAux, substBang0Env, List.length_nil,
        Nat.add_zero, List.nil_append, listToLinSubst, List.getElem?_cons_zero, Option.getD_some,
        substLin]
      rw [show (fun x : Nat => x) = id from rfl, renLin_id,
        substLin_zero (hasType_scoped (iterExpELL_typed_closed d)).1]
      refine ellSteps_boxBody ?_
      rw [← iterExp_shift_two_pow d n]
      exact iterExpELL_reduces d (2 ^ n)

/-! ## Section 2: Completeness (`BMElementaryFn → ELLComputable`) -/

/-! ### Part 2a: `Word_ELL` Combinators, Box-Lifting Functors, and Affine Finite Selectors -/

/-- Lift a closed unary combinator `F : A ⊸ B` through `k` promotion layers
(`!^k A ⊸ !^k B`). -/
def mapBangPow1 : Nat → ELLTerm → ELLTerm
  | 0, F => F
  | k + 1, F => .lam (.letBang (.var 0) (.box [0] (.app (mapBangPow1 k F) (.var 0))))

/-- Lift a closed binary combinator `F : A ⊸ B ⊸ C` through `k` promotion layers
(`!^k A ⊸ !^k B ⊸ !^k C`). -/
def mapBangPow2 : Nat → ELLTerm → ELLTerm
  | 0, F => F
  | k + 1, F =>
      .lam (.lam (.letBang (.var 1) (.letBang (.var 0)
        (.box [1, 0] (.app (.app (mapBangPow2 k F) (.var 0)) (.var 1))))))

/-- `mapBangPow1 k F` is closed and well-typed at `!^k A ⊸ !^k B`. -/
theorem mapBangPow1_typed :
    ∀ (k : Nat) {F : ELLTerm} {A B : ELLTy},
      HasType [] [] F (.lolli A B) →
      HasType [] [] (mapBangPow1 k F) (.lolli (bangPow k A) (bangPow k B))
  | 0, _, _, _, hF => hF
  | k + 1, _, _, _, hF =>
      .lam (.letBang (.left .nil) (.var rfl)
        (.box (CaptureTyping.cons rfl CaptureTyping.nil)
          (.app (.right .nil) (hasType_weaken_empty (mapBangPow1_typed k hF)) (.var rfl))))

/-- `mapBangPow2 k F` is closed and well-typed at `!^k A ⊸ !^k B ⊸ !^k C`. -/
theorem mapBangPow2_typed :
    ∀ (k : Nat) {F : ELLTerm} {A B C : ELLTy},
      HasType [] [] F (.lolli A (.lolli B C)) →
      HasType [] [] (mapBangPow2 k F) (.lolli (bangPow k A) (.lolli (bangPow k B) (bangPow k C)))
  | 0, _, _, _, _, hF => hF
  | k + 1, _, _, _, _, hF =>
      .lam (.lam (.letBang (.right (.left .nil)) (.var rfl)
        (.letBang (.left (.none .nil)) (.var rfl)
          (.box (CaptureTyping.cons rfl (CaptureTyping.cons rfl CaptureTyping.nil))
            (.app (.left (.right .nil))
              (.app (.right (.none .nil)) (hasType_weaken_empty (mapBangPow2_typed k hF)) (.var rfl))
              (.var rfl))))))

private theorem mapBangPow1_linScoped :
    ∀ (k : Nat) {F : ELLTerm}, LinScoped 0 F → LinScoped 0 (mapBangPow1 k F)
  | 0, _, hF => hF
  | _ + 1, _, _ => by simp [mapBangPow1, LinScoped]

private theorem mapBangPow2_linScoped :
    ∀ (k : Nat) {F : ELLTerm}, LinScoped 0 F → LinScoped 0 (mapBangPow2 k F)
  | 0, _, hF => hF
  | _ + 1, _, _ => by simp [mapBangPow2, LinScoped]

private theorem boxPow_linScoped :
    ∀ (k : Nat) {a : ELLTerm}, LinScoped 0 a → LinScoped 0 (boxPow k a)
  | 0, _, ha => ha
  | _ + 1, _, _ => trivial

/-- Reduction of `mapBangPow1 k F` on `boxPow k a` when `F` and `a` are linearly closed. -/
theorem mapBangPow1_reduces :
    ∀ (k : Nat) {F a b : ELLTerm},
      LinScoped 0 F → LinScoped 0 a →
      ELLSteps (.app F a) b →
      ELLSteps (.app (mapBangPow1 k F) (boxPow k a)) (boxPow k b)
  | 0, _, _, _, _, _, h => h
  | k + 1, F, a, b, hF, ha, h => by
      simp only [mapBangPow1, boxPow]
      refine ellSteps_app_lam ?_
      have hs0 : substLin0 (.box [] (boxPow k a))
          (.letBang (.var 0) (.box [0] (.app (mapBangPow1 k F) (.var 0)))) =
          .letBang (.box [] (boxPow k a)) (.box [0] (.app (mapBangPow1 k F) (.var 0))) := rfl
      rw [hs0]
      refine ellSteps_letBang_box ?_
      simp only [substBang0, substBangPar, expandBangListAux, substBang0Env, List.length_nil,
        Nat.add_zero, List.nil_append, listToLinSubst, List.getElem?_cons_zero, Option.getD_some,
        substLin, substLin_zero (mapBangPow1_linScoped k hF)]
      rw [show (fun x : Nat => x) = id from rfl, renLin_id]
      exact ellSteps_boxBody (mapBangPow1_reduces k hF ha h)

/-- Reduction of `mapBangPow2 k F` on `boxPow k a` and `boxPow k b`. -/
theorem mapBangPow2_reduces :
    ∀ (k : Nat) {F a b c : ELLTerm},
      LinScoped 0 F → LinScoped 0 a → LinScoped 0 b →
      ELLSteps (.app (.app F a) b) c →
      ELLSteps (.app (.app (mapBangPow2 k F) (boxPow k a)) (boxPow k b)) (boxPow k c)
  | 0, _, _, _, _, _, _, _, h => h
  | k + 1, F, a, b, c, hF, ha, hb, h => by
      simp only [mapBangPow2, boxPow]
      refine (ellSteps_appL (ellSteps_app_lam (r := .lam (.letBang (.box [] (boxPow k a))
        (.letBang (.var 0) (.box [1, 0] (.app (.app (mapBangPow2 k F) (.var 0)) (.var 1)))))) ?_)).trans ?_
      · have hs1 : substLin0 (.box [] (boxPow k a))
            (.lam (.letBang (.var 1) (.letBang (.var 0)
              (.box [1, 0] (.app (.app (mapBangPow2 k F) (.var 0)) (.var 1)))))) =
            .lam (.letBang (.box [] (boxPow k a)) (.letBang (.var 0)
              (.box [1, 0] (.app (.app (mapBangPow2 k F) (.var 0)) (.var 1))))) := rfl
        rw [hs1]
        exact Star.refl _
      · refine ellSteps_app_lam ?_
        have hs2 : substLin0 (.box [] (boxPow k b))
            (.letBang (.box [] (boxPow k a)) (.letBang (.var 0)
              (.box [1, 0] (.app (.app (mapBangPow2 k F) (.var 0)) (.var 1))))) =
            .letBang (.box [] (boxPow k a)) (.letBang (.box [] (boxPow k b))
              (.box [1, 0] (.app (.app (mapBangPow2 k F) (.var 0)) (.var 1)))) := rfl
        rw [hs2]
        refine ellSteps_letBang_box ?_
        simp only [substBang0, substBangPar, expandBangListAux, liftBangSubst, substBang0Env,
          List.length_nil, List.map_nil, List.nil_append, Nat.add_zero, listToLinSubst, substLin,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          substLin_zero (mapBangPow2_linScoped k hF),
          substLin_zero (boxPow_linScoped k hb)]
        rw [show (fun x : Nat => x) = id from rfl, renLin_id]
        refine ellSteps_letBang_box ?_
        simp only [substBang0, substBangPar, expandBangListAux, substBang0Env, List.length_nil,
          Nat.add_zero, List.nil_append, listToLinSubst, List.getElem?_cons_zero, Option.getD_some,
          substLin, substLin_zero (mapBangPow2_linScoped k hF),
          substLin_zero (boxPow_linScoped k ha)]
        rw [renLin_zero (boxPow_linScoped k hb)]
        exact ellSteps_boxBody (mapBangPow2_reduces k hF ha hb h)

/-- Successor on Church numerals (`succNatELL : Nat_ELL ⊸ Nat_ELL`). -/
def succNatELL : ELLTerm :=
  .lam (.tlam (.lam (.letBang (.var 0)
    (.letBang (.app (.tapp (.var 1)) (.box [0] (.lam (.app (.var 1) (.var 0)))))
      (.box [1, 0] (.lam (.app (.var 1) (.app (.var 2) (.var 0)))))))))

private theorem succNatELL_typed_closed : HasType [] [] succNatELL (.lolli natELLTy natELLTy) := by
  refine .lam (.tlam (.lam (.letBang (.left (.right .nil)) (.var rfl)
    (.letBang (.none (.left .nil))
      (.app (.none (.left .nil))
        (.tapp (A := .lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (.lolli (.tvar 0) (.tvar 0))))
          (B := .tvar 0) (.var rfl))
        (.box (As := [.lolli (.tvar 0) (.tvar 0)]) (CaptureTyping.cons rfl CaptureTyping.nil)
          (.lam (.app (.right (.left .nil)) (.var rfl) (.var rfl)))))
      (.box (As := [.lolli (.tvar 0) (.tvar 0), .lolli (.tvar 0) (.tvar 0)])
        (CaptureTyping.cons rfl (CaptureTyping.cons rfl CaptureTyping.nil))
        (.lam (.app (.right (.left (.right .nil))) (.var rfl)
          (.app (.right (.none (.left .nil))) (.var rfl) (.var rfl)))))))))

/-- `succNatELL` is closed and well-typed at `Nat_ELL ⊸ Nat_ELL`. -/
theorem succNatELL_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ succNatELL (.lolli natELLTy natELLTy) :=
  hasType_weaken_empty succNatELL_typed_closed

private theorem expandBangListAux_single_var_eta (fn : ELLTerm) :
    ∀ (m off : Nat),
      expandBangListAux (substBang0Env [0] fn) off (List.replicate m 0) =
        (List.replicate m 0,
          (List.range m).map (fun i => renLin (· + (off + i)) fn),
          off + m) := by
  intro m; induction m with
  | zero => intro off; rfl
  | succ j ih =>
      intro off
      simp only [List.replicate_succ, expandBangListAux, substBang0Env, List.length_cons,
        List.length_nil, ih (off + 1), show off + 1 + j = off + (j + 1) by omega]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg (_ :: ·) (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp_apply, show off + 1 + i = off + (i + 1) by omega]

private def etaChain : Nat → Nat → ELLTerm → ELLTerm
  | 0, _, base => base
  | n + 1, off, base => .app (.lam (.app (.var (off + 2)) (.var 0))) (etaChain n (off + 1) base)

private theorem substLin_etaChain (n : Nat) :
    ∀ off : Nat,
      substLin (liftLinSubst (listToLinSubst
          ((List.range (off + n)).map (fun i => renLin (· + i) (.lam (.app (.var 1) (.var 0)))))))
        (applyChain (off + 1) n (.var 0)) =
      etaChain n off (.var 0) := by
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
      intro off
      simp only [applyChain, substLin, liftLinSubst, etaChain]
      have hget : listToLinSubst
          ((List.range (off + (k + 1))).map (fun i => renLin (· + i) (.lam (.app (.var 1) (.var 0))))) off =
          renLin (· + off) (.lam (.app (.var 1) (.var 0))) := by
        simp only [listToLinSubst, List.getElem?_map,
          List.getElem?_range (show off < off + (k + 1) by omega),
          Option.map_some, Option.getD_some]
      rw [hget, renLin_renLin]
      have hr : renLin (fun i => i + off + 1) (.lam (.app (.var 1) (.var 0))) =
          .lam (.app (.var (off + 2)) (.var 0)) := by
        simp only [renLin, liftRen, Nat.zero_add]
      rw [hr]
      have hrec := ih (off + 1)
      rw [show off + 1 + k = off + (k + 1) by omega] at hrec
      exact congrArg (ELLTerm.app _) hrec

private theorem etaChain_reduces :
    ∀ (n off : Nat) (base : ELLTerm),
      ELLSteps (etaChain n off base) (applyChain (off + 1) n base)
  | 0, _, _ => Star.refl _
  | n + 1, off, base => by
      simp only [etaChain, applyChain]
      refine ellSteps_app_lam ?_
      have hs : substLin0 (etaChain n (off + 1) base) (.app (.var (off + 2)) (.var 0)) =
          .app (.var (off + 1)) (etaChain n (off + 1) base) := rfl
      rw [hs]
      exact ellSteps_appR (etaChain_reduces n (off + 1) base)

/-- Adding a constant `c` to a Church numeral (`addConstNatELL c : Nat_ELL ⊸ Nat_ELL`). -/
def addConstNatELL (c : Nat) : ELLTerm :=
  .lam (iterApp succNatELL c (.var 0))

/-- `addConstNatELL c` is closed and well-typed at `Nat_ELL ⊸ Nat_ELL`. -/
theorem addConstNatELL_typed (c : Nat) :
    HasType [] [] (addConstNatELL c) (.lolli natELLTy natELLTy) := by
  refine .lam ?_
  induction c with
  | zero => exact .var rfl
  | succ k ih => exact .app (.right .nil) succNatELL_typed ih

/-- Convert a Church binary word to its length Church numeral (`wordToNatELL : Word_ELL ⊸ Nat_ELL`). -/
def wordToNatELL : ELLTerm :=
  .lam (.tlam (.lam (.letBang (.var 0)
    (.app (.app (.tapp (.var 1))
        (.box [0] (.lam (.app (.var 1) (.var 0)))))
      (.box [0] (.lam (.app (.var 1) (.var 0))))))))

/-- `wordToNatELL` is closed and well-typed at `Word_ELL ⊸ Nat_ELL`. -/
theorem wordToNatELL_typed : HasType [] [] wordToNatELL (.lolli wordELLTy natELLTy) := by
  refine .lam (.tlam (.lam (.letBang (.left (.right .nil)) (.var rfl)
    (.app (.none (.left .nil))
      (.app (.none (.left .nil))
        (.tapp (A := .lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
          (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (.lolli (.tvar 0) (.tvar 0)))))
          (B := .tvar 0) (.var rfl))
        (.box (As := [.lolli (.tvar 0) (.tvar 0)]) (CaptureTyping.cons rfl CaptureTyping.nil)
          (.lam (.app (.right (.left .nil)) (.var rfl) (.var rfl)))))
      (.box (As := [.lolli (.tvar 0) (.tvar 0)]) (CaptureTyping.cons rfl CaptureTyping.nil)
        (.lam (.app (.right (.left .nil)) (.var rfl) (.var rfl))))))))

/-- Prepend a constant bit `b` onto a Church binary word (`prependBitELL b : Word_ELL ⊸ Word_ELL`). -/
def prependBitELL (b : Bool) : ELLTerm :=
  .lam (.tlam (.lam (.lam (.letBang (.var 0) (.letBang (.var 1)
    (.letBang (.app (.app (.tapp (.var 2))
        (.box [0] (.lam (.app (.var 1) (.var 0)))))
      (.box [1] (.lam (.app (.var 1) (.var 0)))))
      (.box [if b then 2 else 1, 0]
        (.lam (.app (.var 1) (.app (.var 2) (.var 0)))))))))))

/-- `prependBitELL b` is closed and well-typed at `Word_ELL ⊸ Word_ELL`. -/
theorem prependBitELL_typed (b : Bool) :
    HasType [] [] (prependBitELL b) (.lolli wordELLTy wordELLTy) := by
  refine .lam (.tlam (.lam (.lam (.letBang (.left (.right (.right .nil))) (.var rfl)
    (.letBang (.none (.left (.right .nil))) (.var rfl)
      (.letBang (.none (.none (.left .nil)))
        (.app (.none (.none (.left .nil)))
          (.app (.none (.none (.left .nil)))
            (.tapp (A := .lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
              (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (.lolli (.tvar 0) (.tvar 0)))))
              (B := .tvar 0) (.var rfl))
            (.box (As := [.lolli (.tvar 0) (.tvar 0)]) (CaptureTyping.cons rfl CaptureTyping.nil)
              (.lam (.app (.right (.left .nil)) (.var rfl) (.var rfl)))))
          (.box (As := [.lolli (.tvar 0) (.tvar 0)]) (CaptureTyping.cons rfl CaptureTyping.nil)
            (.lam (.app (.right (.left .nil)) (.var rfl) (.var rfl)))))
        (.box (As := [.lolli (.tvar 0) (.tvar 0), .lolli (.tvar 0) (.tvar 0)]) ?_
          (.lam (.app (.right (.left (.right .nil))) (.var rfl)
            (.app (.right (.none (.left .nil))) (.var rfl) (.var rfl)))))))))))
  refine CaptureTyping.cons ?_ (CaptureTyping.cons rfl CaptureTyping.nil)
  cases b <;> rfl

/-- Duplicate a Church binary word inside promotion boxes
(`dupWordELL : Word_ELL ⊸ !Word_ELL ⊗ !Word_ELL`). -/
def dupWordELL : ELLTerm :=
  .lam (.letBang (.app (.app (.tapp (.var 0))
      (.box [] (prependBitELL false))) (.box [] (prependBitELL true)))
    (.pair (.box [0] (.app (.var 0) (churchWordELL [])))
      (.box [0] (.app (.var 0) (churchWordELL [])))))

/-- `dupWordELL` is closed and well-typed at `Word_ELL ⊸ !Word_ELL ⊗ !Word_ELL`. -/
theorem dupWordELL_typed :
    HasType [] [] dupWordELL (.lolli wordELLTy (.tensor (.bang wordELLTy) (.bang wordELLTy))) := by
  refine .lam (.letBang (.left .nil)
    (.app (.left .nil) (.app (.left .nil)
      (.tapp (A := .lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
        (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (.lolli (.tvar 0) (.tvar 0)))))
        (B := wordELLTy) (.var rfl))
      (.box .nil (prependBitELL_typed false)))
    (.box .nil (prependBitELL_typed true)))
    (.pair (.none .nil)
      (.box (CaptureTyping.cons rfl CaptureTyping.nil)
        (.app (.left .nil) (.var rfl) (churchWordELL_typed [])))
      (.box (CaptureTyping.cons rfl CaptureTyping.nil)
        (.app (.left .nil) (.var rfl) (churchWordELL_typed [])))))

/-- Lift a Church binary word into a promotion box (`liftWordELL : Word_ELL ⊸ !Word_ELL`). -/
def liftWordELL : ELLTerm :=
  .lam (.letPair (.app dupWordELL (.var 0)) (.var 1))

/-- `liftWordELL` is closed and well-typed at `Word_ELL ⊸ !Word_ELL`. -/
theorem liftWordELL_typed : HasType [] [] liftWordELL (.lolli wordELLTy (.bang wordELLTy)) := by
  refine .lam (.letPair (.left .nil) (.app (.right .nil) (hasType_weaken_empty dupWordELL_typed) (.var rfl)) (.var rfl))

/-- Affine Boolean selector type `Bool_aff := ∀ α. α ⊸ α ⊸ α`. -/
def boolAffTy : ELLTy :=
  .forallT (.lolli (.tvar 0) (.lolli (.tvar 0) (.tvar 0)))

/-- True affine selector (`ttAff : Bool_aff`), discarding the second branch by affine weakening. -/
def ttAff : ELLTerm := .tlam (.lam (.lam (.var 1)))

/-- False affine selector (`ffAff : Bool_aff`), discarding the first branch by affine weakening. -/
def ffAff : ELLTerm := .tlam (.lam (.lam (.var 0)))

/-- Encode a Lean `Bool` as `Bool_aff`. -/
def encBoolAff : Bool → ELLTerm
  | true => ttAff
  | false => ffAff

/-- `encBoolAff b` is well-typed in arbitrary contexts at `boolAffTy`. -/
theorem encBoolAff_typed (b : Bool) {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (encBoolAff b) boolAffTy := by
  cases b
  · exact .tlam (.lam (.lam (.var rfl)))
  · exact .tlam (.lam (.lam (.var rfl)))

/-- Duplicate a `Bool_aff` (`dupBoolAff : Bool_aff ⊸ Bool_aff ⊗ Bool_aff`). -/
def dupBoolAff : ELLTerm :=
  .lam (.app (.app (.tapp (.var 0)) (.pair ttAff ttAff)) (.pair ffAff ffAff))

/-- `dupBoolAff` is closed and well-typed at `Bool_aff ⊸ Bool_aff ⊗ Bool_aff`. -/
theorem dupBoolAff_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ dupBoolAff (.lolli boolAffTy (.tensor boolAffTy boolAffTy)) := by
  refine hasType_weaken_empty (.lam (.app (.left .nil) (.app (.left .nil)
    (.tapp (A := .lolli (.tvar 0) (.lolli (.tvar 0) (.tvar 0)))
      (B := .tensor boolAffTy boolAffTy) (.var rfl))
    (.pair (.none .nil) (encBoolAff_typed true) (encBoolAff_typed true)))
    (.pair (.none .nil) (encBoolAff_typed false) (encBoolAff_typed false))))

/-- Affine 3-symbol selector type `Sym_aff := ∀ α. α ⊸ α ⊸ α ⊸ α`. -/
def symAffTy : ELLTy :=
  .forallT (.lolli (.tvar 0) (.lolli (.tvar 0) (.lolli (.tvar 0) (.tvar 0))))

/-- Blank tape symbol (`none`) in `Sym_aff`. -/
def symBlank : ELLTerm := .tlam (.lam (.lam (.lam (.var 2))))
/-- Bit-`0` tape symbol (`some false`) in `Sym_aff`. -/
def symZero : ELLTerm := .tlam (.lam (.lam (.lam (.var 1))))
/-- Bit-`1` tape symbol (`some true`) in `Sym_aff`. -/
def symOne : ELLTerm := .tlam (.lam (.lam (.lam (.var 0))))

/-- Encode a `BinaryMachine.Symbol` into `Sym_aff`. -/
def encSymELL : BinaryMachine.Symbol → ELLTerm
  | none => symBlank
  | some false => symZero
  | some true => symOne

/-- `encSymELL s` is well-typed in arbitrary contexts at `symAffTy`. -/
theorem encSymELL_typed (s : BinaryMachine.Symbol) {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (encSymELL s) symAffTy := by
  rcases s with _ | (_ | _) <;> exact .tlam (.lam (.lam (.lam (.var rfl))))

/-- 3-way case split on `s : Sym_aff`. -/
def symCases (s a0 a1 a2 : ELLTerm) : ELLTerm :=
  .app (.app (.app (.tapp s) a0) a1) a2

/-- Duplicate a `Sym_aff` (`dupSymELL : Sym_aff ⊸ Sym_aff ⊗ Sym_aff`). -/
def dupSymELL : ELLTerm :=
  .lam (symCases (.var 0) (.pair symBlank symBlank) (.pair symZero symZero) (.pair symOne symOne))

/-- `dupSymELL` is well-typed at `Sym_aff ⊸ Sym_aff ⊗ Sym_aff`. -/
theorem dupSymELL_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ dupSymELL (.lolli symAffTy (.tensor symAffTy symAffTy)) := by
  refine hasType_weaken_empty (.lam (.app (.left .nil) (.app (.left .nil) (.app (.left .nil)
    (.tapp (A := .lolli (.tvar 0) (.lolli (.tvar 0) (.lolli (.tvar 0) (.tvar 0))))
      (B := .tensor symAffTy symAffTy) (.var rfl))
    (.pair (.none .nil) (encSymELL_typed none) (encSymELL_typed none)))
    (.pair (.none .nil) (encSymELL_typed (some false)) (encSymELL_typed (some false))))
    (.pair (.none .nil) (encSymELL_typed (some true)) (encSymELL_typed (some true)))))

/-- `n`-fold arrow type `A ⊸ ... ⊸ A ⊸ R`. -/
def arrowRepeat : Nat → ELLTy → ELLTy → ELLTy
  | 0, _, R => R
  | k + 1, A, R => .lolli A (arrowRepeat k A R)

/-- `n`-fold linear lambda abstraction. -/
def lamRepeat : Nat → ELLTerm → ELLTerm
  | 0, body => body
  | k + 1, body => .lam (lamRepeat k body)

/-- `n`-fold left-associated application of `f` to `args`. -/
def appList (f : ELLTerm) : List ELLTerm → ELLTerm
  | [] => f
  | a :: as => appList (.app f a) as

/-- Affine `Fin n` selector type `∀ α. α ⊸ ... ⊸ α` (`n` arguments). -/
def finAffTy (n : Nat) : ELLTy :=
  .forallT (arrowRepeat n (.tvar 0) (.tvar 0))

/-- Encode `i < n` as an affine `Fin n` selector. -/
def finAff (n i : Nat) : ELLTerm :=
  .tlam (lamRepeat n (.var (n - 1 - i)))

private theorem hasType_lamRepeat_var :
    ∀ (k : Nat) (Δ : List ELLTy) (acc Γ : List (Option ELLTy)) (A : ELLTy) (j : Nat),
      j < k + acc.length →
      (k ≤ j → acc[j - k]? = some (some A)) →
      HasType Δ (acc ++ Γ) (lamRepeat k (.var j)) (arrowRepeat k A A)
  | 0, _, _, _, _, _, _, hk =>
      .var (by
        have hlt : ∃ x, _ := ⟨_, hk (Nat.zero_le _)⟩
        rw [List.getElem?_append_left (by
          have h1 := hk (Nat.zero_le _)
          exact List.getElem?_eq_some_iff.mp h1 |>.1)]
        exact hk (Nat.zero_le _))
  | k + 1, Δ, acc, Γ, A, j, hj, hk => by
      refine .lam ?_
      change HasType Δ ((some A :: acc) ++ Γ) (lamRepeat k (.var j)) (arrowRepeat k A A)
      refine hasType_lamRepeat_var k Δ (some A :: acc) Γ A j (by simp; omega) ?_
      intro hkj
      by_cases hEq : j = k
      · subst hEq; simp
      · have hgt : k + 1 ≤ j := by omega
        have hj' : j - k = (j - (k + 1)) + 1 := by omega
        rw [hj', List.getElem?_cons_succ]
        exact hk hgt

/-- `finAff n i` (`i < n`) is well-typed in arbitrary contexts at `finAffTy n`. -/
theorem finAff_typed {n i : Nat} (hi : i < n)
    {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (finAff n i) (finAffTy n) := by
  refine .tlam ?_
  have hr : HasType (Δ.map (renTy (· + 1))) (Γ.map (Option.map (renTy (· + 1))))
      (lamRepeat n (.var (n - 1 - i))) (arrowRepeat n (.tvar 0) (.tvar 0)) :=
    hasType_lamRepeat_var n _ [] _ (.tvar 0) (n - 1 - i) (by simp; omega)
      (fun hge => absurd hge (by omega))
  simpa only [List.nil_append] using hr

/-- Any context `Γ` splits as `Γ ⋈ emptyLike Γ`. -/
theorem splitEmptyRight : ∀ Γ : List (Option ELLTy), CtxSplit Γ Γ (emptyLike Γ)
  | [] => .nil
  | none :: Γ => .none (splitEmptyRight Γ)
  | some _ :: Γ => .left (splitEmptyRight Γ)

/-- `appList f args` is well-typed when `f` has `arrowRepeat args.length A R` and every `a ∈ args`
has type `A` in `emptyLike Γ` (affine / closed arguments). -/
theorem hasType_appList_closed :
    ∀ {Δ : List ELLTy} {Γ : List (Option ELLTy)} {f : ELLTerm} {args : List ELLTerm} {A R : ELLTy},
      HasType Δ Γ f (arrowRepeat args.length A R) →
      (∀ a ∈ args, HasType Δ (emptyLike Γ) a A) →
      HasType Δ Γ (appList f args) R
  | _, _, _, [], _, _, hf, _ => hf
  | Δ, Γ, f, a :: as, A, R, hf, hargs => by
      refine hasType_appList_closed (args := as) (.app (splitEmptyRight Γ) hf ?_) ?_
      · exact hargs a (List.mem_cons_self)
      · intro b hb; exact hargs b (List.mem_cons_of_mem a hb)

/-- Left congruence of `ELLSteps` under `appList`. -/
theorem ellSteps_appListL :
    ∀ {f f' : ELLTerm} (args : List ELLTerm),
      ELLSteps f f' → ELLSteps (appList f args) (appList f' args)
  | _, _, [], h => h
  | _, _, _ :: as, h => ellSteps_appListL as (ellSteps_appL h)

private theorem substLin_lamRepeat :
    ∀ (k : Nat) (σ : Nat → ELLTerm) (t : ELLTerm),
      substLin σ (lamRepeat k t) = lamRepeat k (substLin (Nat.iterate liftLinSubst k σ) t)
  | 0, _, _ => rfl
  | k + 1, σ, t => by
      simp only [lamRepeat, substLin]
      rw [Function.iterate_succ_apply]
      exact congrArg ELLTerm.lam (substLin_lamRepeat k (liftLinSubst σ) t)

private theorem liftLinSubst_iterate_lt :
    ∀ (k : Nat) (σ : Nat → ELLTerm) (j : Nat),
      j < k → Nat.iterate liftLinSubst k σ j = .var j
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, σ, 0, _ => by rw [Function.iterate_succ_apply']; rfl
  | k + 1, σ, j + 1, hj => by
      rw [Function.iterate_succ_apply']
      simp only [liftLinSubst, liftLinSubst_iterate_lt k σ j (by omega), renLin]

private theorem liftLinSubst_iterate_eq :
    ∀ (k : Nat) (u : ELLTerm),
      LinScoped 0 u →
      Nat.iterate liftLinSubst k (substLin0Env u) k = u
  | 0, _, _ => rfl
  | k + 1, u, hu => by
      rw [Function.iterate_succ_apply']
      simp only [liftLinSubst, liftLinSubst_iterate_eq k u hu, renLin_zero hu]

private theorem ellSteps_appList_lamRepeat_const :
    ∀ (args : List ELLTerm) {a : ELLTerm},
      LinScoped 0 a →
      ELLSteps (appList (lamRepeat args.length a) args) a
  | [], _, _ => Star.refl _
  | u :: us, a, ha => by
      simp only [List.length_cons, lamRepeat, appList]
      refine (ellSteps_appListL us (ellSteps_app_lam (Star.refl _))).trans ?_
      rw [substLin0, substLin_lamRepeat, substLin_zero ha]
      exact ellSteps_appList_lamRepeat_const us ha

private theorem ellSteps_appList_lamRepeat_var :
    ∀ (args : List ELLTerm) (i : Nat) (hi : i < args.length),
      (∀ a ∈ args, LinScoped 0 a) →
      ELLSteps (appList (lamRepeat args.length (.var (args.length - 1 - i))) args) (args[i]'hi)
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | a :: as, 0, _, hargs => by
      simp only [List.length_cons, Nat.sub_zero, Nat.add_sub_cancel, appList, lamRepeat,
        List.getElem_cons_zero]
      refine (ellSteps_appListL as (ellSteps_app_lam (Star.refl _))).trans ?_
      have ha : LinScoped 0 a := hargs a List.mem_cons_self
      rw [substLin0, substLin_lamRepeat, substLin, liftLinSubst_iterate_eq as.length a ha]
      exact ellSteps_appList_lamRepeat_const as ha
  | a :: as, j + 1, hi, hargs => by
      simp only [List.length_cons, appList, lamRepeat, List.getElem_cons_succ]
      refine (ellSteps_appListL as (ellSteps_app_lam (Star.refl _))).trans ?_
      have hj : j < as.length := by simp at hi; omega
      have hs : substLin0 a (lamRepeat as.length (.var (as.length + 1 - 1 - (j + 1)))) =
          lamRepeat as.length (.var (as.length - 1 - j)) := by
        rw [substLin0, substLin_lamRepeat, substLin,
          show as.length + 1 - 1 - (j + 1) = as.length - 1 - j by omega,
          liftLinSubst_iterate_lt as.length _ (as.length - 1 - j) (by omega)]
      rw [hs]
      exact ellSteps_appList_lamRepeat_var as j hj (fun b hb => hargs b (List.mem_cons_of_mem a hb))

/-- `finAff n i` applied to a list `args` of `n` linearly closed branches selects `args[i]`. -/
theorem finAff_reduces (args : List ELLTerm) (i : Nat) (hi : i < args.length)
    (hargs : ∀ a ∈ args, LinScoped 0 a) :
    ELLSteps (appList (.tapp (finAff args.length i)) args) (args[i]'hi) := by
  refine (ellSteps_appListL args (ellSteps_tapp_tlam (Star.refl _))).trans ?_
  exact ellSteps_appList_lamRepeat_var args i hi hargs

private theorem renLin_applyChain :
    ∀ (ξ : Nat → Nat) (off n : Nat) (base : ELLTerm),
      (∀ k < n, ξ (off + k) = ξ off + k) →
      renLin ξ (applyChain off n base) = applyChain (ξ off) n (renLin ξ base)
  | _, _, 0, _, _ => rfl
  | _, _, 1, _, _ => rfl
  | ξ, off, n + 2, base, hξ => by
      change ELLTerm.app (.var (ξ off)) (renLin ξ (applyChain (off + 1) (n + 1) base)) =
        ELLTerm.app (.var (ξ off)) (applyChain (ξ off + 1) (n + 1) (renLin ξ base))
      have h1 : ξ (off + 1) = ξ off + 1 := hξ 1 (by omega)
      have hsub : renLin ξ (applyChain (off + 1) (n + 1) base) =
          applyChain (ξ (off + 1)) (n + 1) (renLin ξ base) :=
        renLin_applyChain ξ (off + 1) (n + 1) base (fun k hk => by
          have hk' := hξ (k + 1) (by omega)
          rw [show off + (k + 1) = (off + 1) + k by omega] at hk'
          rw [hk', h1]; omega)
      rw [hsub, h1]

private theorem liftRen_succ_succ (i : Nat) : liftRen (· + 1) (i + 1) = i + 2 := rfl

/-- Exact operational semantics of `succNatELL` on `churchNatELL n`. -/
theorem succNatELL_reduces (n : Nat) :
    ELLSteps (.app succNatELL (churchNatELL n)) (churchNatELL (n + 1)) := by
  unfold succNatELL
  refine ellSteps_app_lam ?_
  have hrb : renBang (· + 1) (renLin (· + 1) (churchNatELL n)) = churchNatELL n := by
    rw [renLin_zero (hasType_scoped (churchNatELL_typed n (Δ := []) (Γ := []))).1]
    simp [churchNatELL, renBang, liftRen]
  have hs0 : substLin0 (churchNatELL n)
      (.tlam (.lam (.letBang (.var 0)
        (.letBang (.app (.tapp (.var 1)) (.box [0] (.lam (.app (.var 1) (.var 0)))))
          (.box [1, 0] (.lam (.app (.var 1) (.app (.var 2) (.var 0))))))))) =
      .tlam (.lam (.letBang (.var 0)
        (.letBang (.app (.tapp (churchNatELL n)) (.box [0] (.lam (.app (.var 1) (.var 0)))))
          (.box [1, 0] (.lam (.app (.var 1) (.app (.var 2) (.var 0)))))))) := by
    simp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env, hrb]
  rw [hs0]
  refine ellSteps_tlam (ellSteps_lam (ellSteps_letBangR ?_))
  refine (ellSteps_letBangL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _)))).trans ?_
  refine (ellSteps_letBangL (ellSteps_app_lam (Star.refl _))).trans ?_
  refine (ellSteps_letBangL (ellSteps_letBang_box (Star.refl _))).trans ?_
  simp only [substBang0, substBangPar, expandBangListAux_single_var_eta, substLin, Nat.zero_add]
  have hsc := substLin_etaChain n 0
  simp only [Nat.zero_add] at hsc
  rw [hsc]
  refine (ellSteps_letBangL (ellSteps_boxBody (ellSteps_lam (etaChain_reduces n 0 (.var 0))))).trans ?_
  refine ellSteps_letBang_box ?_
  simp only [substBang0, substBangPar, expandBangListAux, substBang0Env,
    listToLinSubst, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    substLin, liftLinSubst, renLin, Nat.zero_add, List.append_nil]
  have hr1 : renLin (liftRen (· + 1)) (applyChain 1 n (.var 0)) = applyChain 2 n (.var 0) :=
    renLin_applyChain (liftRen (· + 1)) 1 n (.var 0) (fun k _ => by
      rw [show 1 + k = k + 1 by omega, liftRen_succ_succ,
        show (1 : Nat) = 0 + 1 by omega, liftRen_succ_succ]; omega)
  have hr2 : renLin (liftRen (· + 1)) (applyChain 2 n (.var 0)) = applyChain 3 n (.var 0) :=
    renLin_applyChain (liftRen (· + 1)) 2 n (.var 0) (fun k _ => by
      rw [show 2 + k = (k + 1) + 1 by omega, liftRen_succ_succ,
        show (2 : Nat) = 1 + 1 by omega, liftRen_succ_succ]; omega)
  rw [hr1, hr2]
  refine ellSteps_boxBody (ellSteps_lam (ellSteps_appR (ellSteps_app_lam ?_)))
  have hs3 : substLin0 (.var 0) (applyChain 3 n (.var 0)) = applyChain 2 n (.var 0) := by
    clear hrb hs0 hr1 hr2
    have gen : ∀ (m off : Nat),
        substLin0 (.var 0) (applyChain (off + 2) m (.var 0)) = applyChain (off + 1) m (.var 0) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ j ih =>
          intro off
          simp only [applyChain, substLin0, substLin, substLin0Env]
          exact congrArg (ELLTerm.app (.var (off + 1))) (ih (off + 1))
    exact gen n 1
  rw [hs3]
  exact Star.refl _

/-- Exact operational semantics of `addConstNatELL c` on `churchNatELL n`. -/
theorem addConstNatELL_reduces (c n : Nat) :
    ELLSteps (.app (addConstNatELL c) (churchNatELL n)) (churchNatELL (n + c)) := by
  unfold addConstNatELL
  refine ellSteps_app_lam ?_
  have hsub : substLin0 (churchNatELL n) (iterApp succNatELL c (.var 0)) =
      iterApp succNatELL c (churchNatELL n) := by
    induction c with
    | zero => rfl
    | succ k ih =>
        simp only [iterApp, substLin0, substLin] at ih ⊢
        rw [substLin_zero (hasType_scoped succNatELL_typed_closed).1, ih]
  rw [hsub]
  clear hsub
  induction c with
  | zero => exact Star.refl _
  | succ k ih =>
      simp only [iterApp]
      refine (ellSteps_appR ih).trans ?_
      rw [show n + (k + 1) = (n + k) + 1 by omega]
      exact succNatELL_reduces (n + k)

private theorem ellSteps_substLin_applyChain
    (ρ : Nat → ELLTerm) (n : Nat) :
    ∀ (off : Nat) (base : ELLTerm),
      ELLSteps (substLin (liftLinSubst ρ) base) base →
      (∀ i arg, off ≤ i → i < off + n →
        ELLSteps (.app (renLin (· + 1) (ρ i)) arg) (.app (.var (i + 1)) arg)) →
      ELLSteps (substLin (liftLinSubst ρ) (applyChain (off + 1) n base))
        (applyChain (off + 1) n base) := by
  induction n with
  | zero => intro _ _ hbase _; exact hbase
  | succ k ih =>
      intro off base hbase hnode
      simp only [applyChain, substLin, liftLinSubst]
      refine (ellSteps_appR (ih (off + 1) base hbase
        (fun i arg h1 h2 => hnode i arg (by omega) (by omega)))).trans ?_
      exact hnode off (applyChain (off + 2) k base) (Nat.le_refl _) (by omega)

private def wordCaps (k0 k1 : Nat) (w : Word) : List Nat :=
  w.map (fun b => if b then k1 else k0)

private def wordLinEnv (off : Nat) (f0 f1 : Nat → ELLTerm) : Word → List ELLTerm
  | [] => []
  | b :: bs => (if b then f1 off else f0 off) :: wordLinEnv (off + 1) f0 f1 bs

private theorem wordLinEnv_length (off : Nat) (f0 f1 : Nat → ELLTerm) :
    ∀ w : Word, (wordLinEnv off f0 f1 w).length = w.length
  | [] => rfl
  | _ :: bs => congrArg (· + 1) (wordLinEnv_length (off + 1) f0 f1 bs)

private theorem listToLinSubst_wordLinEnv_get (off : Nat) (f0 f1 : Nat → ELLTerm) :
    ∀ (w : Word) (i : Nat) (hi : i < w.length),
      listToLinSubst (wordLinEnv off f0 f1 w) i =
        if w[i]'hi then f1 (off + i) else f0 (off + i)
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | b :: bs, 0, _ => by
      simp only [wordLinEnv, listToLinSubst, List.getElem?_cons_zero, Option.getD_some,
        List.getElem_cons_zero, Nat.add_zero]
  | b :: bs, j + 1, hi => by
      have hj : j < bs.length := by simp at hi; omega
      have hlen : j < (wordLinEnv (off + 1) f0 f1 bs).length := by
        rw [wordLinEnv_length]; exact hj
      have hrec := listToLinSubst_wordLinEnv_get (off + 1) f0 f1 bs j hj
      simp only [wordLinEnv, listToLinSubst, List.getElem?_cons_succ, List.getElem_cons_succ,
        List.getElem?_eq_getElem hlen, Option.getD_some] at hrec ⊢
      simpa only [show off + 1 + j = off + (j + 1) by omega] using hrec

private theorem expandBangListAux_word_inl0
    (θ : Nat → Sum Nat (List Nat × ELLTerm)) (k0 k1 y0 y1 : Nat) (fn1 : ELLTerm)
    (h0 : θ k0 = .inl y0) (h1 : θ k1 = .inr ([y1], fn1)) :
    ∀ (w : Word) (off : Nat),
      expandBangListAux θ off (wordCaps k0 k1 w) =
        (wordCaps y0 y1 w,
          wordLinEnv off ELLTerm.var (fun k => renLin (· + k) fn1) w,
          off + w.length)
  | [], off => by simp [wordCaps, expandBangListAux, wordLinEnv]
  | false :: bs, off => by
      have ih := expandBangListAux_word_inl0 θ k0 k1 y0 y1 fn1 h0 h1 bs (off + 1)
      change expandBangListAux θ off (k0 :: wordCaps k0 k1 bs) =
        (y0 :: wordCaps y0 y1 bs, ELLTerm.var off :: wordLinEnv (off + 1) ELLTerm.var
          (fun k => renLin (· + k) fn1) bs, off + (bs.length + 1))
      simp only [expandBangListAux, h0]
      rw [ih, show off + 1 + bs.length = off + (bs.length + 1) by omega]
  | true :: bs, off => by
      have ih := expandBangListAux_word_inl0 θ k0 k1 y0 y1 fn1 h0 h1 bs (off + 1)
      change expandBangListAux θ off (k1 :: wordCaps k0 k1 bs) =
        (y1 :: wordCaps y0 y1 bs, renLin (· + off) fn1 :: wordLinEnv (off + 1) ELLTerm.var
          (fun k => renLin (· + k) fn1) bs, off + (bs.length + 1))
      simp only [expandBangListAux, h1, List.length_cons, List.length_nil, List.singleton_append]
      rw [ih, show off + 1 + bs.length = off + (bs.length + 1) by omega]

private theorem expandBangListAux_word_inl1
    (θ : Nat → Sum Nat (List Nat × ELLTerm)) (k0 k1 y0 y1 : Nat) (fn0 : ELLTerm)
    (h0 : θ k0 = .inr ([y0], fn0)) (h1 : θ k1 = .inl y1) :
    ∀ (w : Word) (off : Nat),
      expandBangListAux θ off (wordCaps k0 k1 w) =
        (wordCaps y0 y1 w,
          wordLinEnv off (fun k => renLin (· + k) fn0) ELLTerm.var w,
          off + w.length)
  | [], off => by simp [wordCaps, expandBangListAux, wordLinEnv]
  | false :: bs, off => by
      have ih := expandBangListAux_word_inl1 θ k0 k1 y0 y1 fn0 h0 h1 bs (off + 1)
      change expandBangListAux θ off (k0 :: wordCaps k0 k1 bs) =
        (y0 :: wordCaps y0 y1 bs, renLin (· + off) fn0 :: wordLinEnv (off + 1)
          (fun k => renLin (· + k) fn0) ELLTerm.var bs, off + (bs.length + 1))
      simp only [expandBangListAux, h0, List.length_cons, List.length_nil, List.singleton_append]
      rw [ih, show off + 1 + bs.length = off + (bs.length + 1) by omega]
  | true :: bs, off => by
      have ih := expandBangListAux_word_inl1 θ k0 k1 y0 y1 fn0 h0 h1 bs (off + 1)
      change expandBangListAux θ off (k1 :: wordCaps k0 k1 bs) =
        (y1 :: wordCaps y0 y1 bs, ELLTerm.var off :: wordLinEnv (off + 1)
          (fun k => renLin (· + k) fn0) ELLTerm.var bs, off + (bs.length + 1))
      simp only [expandBangListAux, h1]
      rw [ih, show off + 1 + bs.length = off + (bs.length + 1) by omega]

private theorem eta_node_reduces (i : Nat) (arg : ELLTerm) :
    ELLSteps (.app (renLin (· + 1) (renLin (· + i) (.lam (.app (.var 1) (.var 0))))) arg)
      (.app (.var (i + 1)) arg) := by
  rw [renLin_renLin]
  have hr : renLin (fun x => x + i + 1) (.lam (.app (.var 1) (.var 0))) =
      .lam (.app (.var (i + 2)) (.var 0)) := by
    simp only [renLin, liftRen, Nat.zero_add]
  rw [hr]
  exact ellSteps_app_lam (Star.refl _)

/-- `churchWordELL w` is invariant under exponential renaming `renBang`. -/
theorem renBang_churchWordELL (w : Word) (ξ : Nat → Nat) :
    renBang ξ (churchWordELL w) = churchWordELL w := by
  have hm : (w.map (fun b => if b then 1 else 0)).map (liftRen (liftRen ξ)) =
      w.map (fun b => if b then 1 else 0) := by
    induction w with
    | nil => rfl
    | cons b bs ih => cases b <;> simp [liftRen, ih]
  simp [churchWordELL, renBang, hm]

/-- Exact operational semantics of `wordToNatELL` on `churchWordELL w`. -/
theorem wordToNatELL_reduces (w : Word) :
    ELLSteps (.app wordToNatELL (churchWordELL w)) (churchNatELL w.length) := by
  unfold wordToNatELL
  refine ellSteps_app_lam ?_
  have hs0 : substLin0 (churchWordELL w)
      (.tlam (.lam (.letBang (.var 0)
        (.app (.app (.tapp (.var 1)) (.box [0] (.lam (.app (.var 1) (.var 0)))))
          (.box [0] (.lam (.app (.var 1) (.var 0)))))))) =
      .tlam (.lam (.letBang (.var 0)
        (.app (.app (.tapp (churchWordELL w)) (.box [0] (.lam (.app (.var 1) (.var 0)))))
          (.box [0] (.lam (.app (.var 1) (.var 0))))))) := by
    simp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env,
      renLin_zero (hasType_scoped (churchWordELL_typed w (Δ := []) (Γ := []))).1,
      renBang_churchWordELL]
  rw [hs0]
  refine ellSteps_tlam (ellSteps_lam (ellSteps_letBangR ?_))
  refine (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _)))).trans ?_
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  refine (ellSteps_app_lam (Star.refl _)).trans ?_
  have hlet : substLin0 (.box [0] (.lam (.app (.var 1) (.var 0))))
      (substLin (liftLinSubst (substLin0Env (.box [0] (.lam (.app (.var 1) (.var 0))))))
        (.letBang (.var 0) (.letBang (.var 1)
          (.box (w.map (fun b => if b then 1 else 0)) (.lam (applyChain 1 w.length (.var 0))))))) =
      .letBang (.box [0] (.lam (.app (.var 1) (.var 0))))
        (.letBang (.box [1] (.lam (.app (.var 1) (.var 0))))
          (.box (wordCaps 0 1 w) (.lam (applyChain 1 w.length (.var 0))))) := rfl
  rw [hlet]
  refine ellSteps_letBang_box ?_
  have hlb1 : substBang0 [0] (.lam (.app (.var 1) (.var 0)))
      (.letBang (.box [1] (.lam (.app (.var 1) (.var 0))))
        (.box (wordCaps 0 1 w) (.lam (applyChain 1 w.length (.var 0))))) =
      .letBang (.box [0] (.lam (.app (.var 1) (.var 0))))
        (.box (wordCaps 0 1 w)
          (.lam (substLin (liftLinSubst (listToLinSubst
            (wordLinEnv 0 ELLTerm.var (fun k => renLin (· + k) (.lam (.app (.var 1) (.var 0)))) w)))
            (applyChain 1 w.length (.var 0))))) := by
    simp only [substBang0, substBangPar]
    have hbox0 : expandBangListAux (substBang0Env [0] (.lam (.app (.var 1) (.var 0)))) 0 [1] =
        ([0], [.var 0], 1) := rfl
    have hboxw := expandBangListAux_word_inl0
      (liftBangSubst (substBang0Env [0] (.lam (.app (.var 1) (.var 0)))))
      0 1 0 1 (.lam (.app (.var 1) (.var 0))) rfl rfl w 0
    simp only [Nat.zero_add] at hboxw
    rw [hbox0, hboxw]
    simp only [substLin, listToLinSubst, List.getElem?_cons_zero, Option.getD_some,
      liftLinSubst, renLin, liftRen]
  rw [hlb1]
  have hmid : ELLSteps
      (.letBang (.box [0] (.lam (.app (.var 1) (.var 0))))
        (.box (wordCaps 0 1 w)
          (.lam (substLin (liftLinSubst (listToLinSubst
            (wordLinEnv 0 ELLTerm.var (fun k => renLin (· + k) (.lam (.app (.var 1) (.var 0)))) w)))
            (applyChain 1 w.length (.var 0))))))
      (.letBang (.box [0] (.lam (.app (.var 1) (.var 0))))
        (.box (wordCaps 0 1 w) (.lam (applyChain 1 w.length (.var 0))))) := by
    refine ellSteps_letBangR (ellSteps_boxBody (ellSteps_lam ?_))
    refine ellSteps_substLin_applyChain _ w.length 0 (.var 0) (Star.refl _) ?_
    intro i arg _ hi
    have hiw : i < w.length := by omega
    rw [listToLinSubst_wordLinEnv_get 0 ELLTerm.var _ w i hiw]
    cases (w[i]'hiw) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · exact Star.refl _
    · exact eta_node_reduces i arg
  refine hmid.trans (ellSteps_letBang_box ?_)
  have hbox2 := expandBangListAux_word_inl1
    (substBang0Env [0] (.lam (.app (.var 1) (.var 0))))
    0 1 0 0 (.lam (.app (.var 1) (.var 0))) rfl rfl w 0
  simp only [Nat.zero_add, substBang0, substBangPar] at hbox2 ⊢
  rw [hbox2]
  have hm0 : wordCaps 0 0 w = List.replicate w.length 0 := by
    clear hs0 hlet hlb1 hmid hbox2
    induction w with
    | nil => rfl
    | cons b bs ih =>
        change (if b then 0 else 0) :: wordCaps 0 0 bs = 0 :: List.replicate bs.length 0
        rw [ih]; cases b <;> rfl
  rw [hm0]
  refine ellSteps_boxBody (ellSteps_lam ?_)
  refine ellSteps_substLin_applyChain _ w.length 0 (.var 0) (Star.refl _) ?_
  intro i arg _ hi
  have hiw : i < w.length := by omega
  rw [listToLinSubst_wordLinEnv_get 0 _ ELLTerm.var w i hiw]
  cases (w[i]'hiw) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · exact eta_node_reduces i arg
  · exact Star.refl _

/-- Exact operational semantics of `prependBitELL b` on `churchWordELL w`. -/
theorem prependBitELL_reduces (b : Bool) (w : Word) :
    ELLSteps (.app (prependBitELL b) (churchWordELL w)) (churchWordELL (b :: w)) := by
  unfold prependBitELL
  refine ellSteps_app_lam ?_
  have hlin : LinScoped 0 (churchWordELL w) :=
    (hasType_scoped (churchWordELL_typed w (Δ := []) (Γ := []))).1
  have hs0 : substLin0 (churchWordELL w)
      (.tlam (.lam (.lam (.letBang (.var 0) (.letBang (.var 1)
        (.letBang (.app (.app (.tapp (.var 2)) (.box [0] (.lam (.app (.var 1) (.var 0)))))
          (.box [1] (.lam (.app (.var 1) (.var 0)))))
          (.box [if b then 2 else 1, 0] (.lam (.app (.var 1) (.app (.var 2) (.var 0))))))))))) =
      .tlam (.lam (.lam (.letBang (.var 0) (.letBang (.var 1)
        (.letBang (.app (.app (.tapp (churchWordELL w)) (.box [0] (.lam (.app (.var 1) (.var 0)))))
          (.box [1] (.lam (.app (.var 1) (.var 0)))))
          (.box [if b then 2 else 1, 0] (.lam (.app (.var 1) (.app (.var 2) (.var 0)))))))))) := by
    simp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env,
      renLin_zero hlin, renBang_churchWordELL, renLin, renBang]
  rw [hs0]
  refine ellSteps_tlam (ellSteps_lam (ellSteps_lam (ellSteps_letBangR (ellSteps_letBangR ?_))))
  refine (ellSteps_letBangL (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _))))).trans ?_
  refine (ellSteps_letBangL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  refine (ellSteps_letBangL (ellSteps_app_lam (Star.refl _))).trans ?_
  have hlet : substLin0 (.box [1] (.lam (.app (.var 1) (.var 0))))
      (substLin (liftLinSubst (substLin0Env (.box [0] (.lam (.app (.var 1) (.var 0))))))
        (.letBang (.var 0) (.letBang (.var 1)
          (.box (w.map (fun x => if x then 1 else 0)) (.lam (applyChain 1 w.length (.var 0))))))) =
      .letBang (.box [1] (.lam (.app (.var 1) (.var 0))))
        (.letBang (.box [1] (.lam (.app (.var 1) (.var 0))))
          (.box (wordCaps 0 1 w) (.lam (applyChain 1 w.length (.var 0))))) := rfl
  rw [hlet]
  refine (ellSteps_letBangL (ellSteps_letBang_box (Star.refl _))).trans ?_
  have hlb1 : substBang0 [1] (.lam (.app (.var 1) (.var 0)))
      (.letBang (.box [1] (.lam (.app (.var 1) (.var 0))))
        (.box (wordCaps 0 1 w) (.lam (applyChain 1 w.length (.var 0))))) =
      .letBang (.box [0] (.lam (.app (.var 1) (.var 0))))
        (.box (wordCaps 0 2 w)
          (.lam (substLin (liftLinSubst (listToLinSubst
            (wordLinEnv 0 ELLTerm.var (fun k => renLin (· + k) (.lam (.app (.var 1) (.var 0)))) w)))
            (applyChain 1 w.length (.var 0))))) := by
    simp only [substBang0, substBangPar]
    have hbox0 : expandBangListAux (substBang0Env [1] (.lam (.app (.var 1) (.var 0)))) 0 [1] =
        ([0], [.var 0], 1) := rfl
    have hboxw := expandBangListAux_word_inl0
      (liftBangSubst (substBang0Env [1] (.lam (.app (.var 1) (.var 0)))))
      0 1 0 2 (.lam (.app (.var 1) (.var 0))) rfl rfl w 0
    simp only [Nat.zero_add] at hboxw
    rw [hbox0, hboxw]
    simp only [substLin, listToLinSubst, List.getElem?_cons_zero, Option.getD_some,
      liftLinSubst, renLin, liftRen]
  rw [hlb1]
  have hmid1 : ELLSteps
      (.letBang (.box [0] (.lam (.app (.var 1) (.var 0))))
        (.box (wordCaps 0 2 w)
          (.lam (substLin (liftLinSubst (listToLinSubst
            (wordLinEnv 0 ELLTerm.var (fun k => renLin (· + k) (.lam (.app (.var 1) (.var 0)))) w)))
            (applyChain 1 w.length (.var 0))))))
      (.letBang (.box [0] (.lam (.app (.var 1) (.var 0))))
        (.box (wordCaps 0 2 w) (.lam (applyChain 1 w.length (.var 0))))) := by
    refine ellSteps_letBangR (ellSteps_boxBody (ellSteps_lam ?_))
    refine ellSteps_substLin_applyChain _ w.length 0 (.var 0) (Star.refl _) ?_
    intro i arg _ hi
    have hiw : i < w.length := by omega
    rw [listToLinSubst_wordLinEnv_get 0 ELLTerm.var _ w i hiw]
    cases (w[i]'hiw) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · exact Star.refl _
    · exact eta_node_reduces i arg
  refine (ellSteps_letBangL hmid1).trans ?_
  refine (ellSteps_letBangL (ellSteps_letBang_box (Star.refl _))).trans ?_
  have hlb2 : substBang0 [0] (.lam (.app (.var 1) (.var 0)))
      (.box (wordCaps 0 2 w) (.lam (applyChain 1 w.length (.var 0)))) =
      .box (wordCaps 0 1 w)
        (.lam (substLin (liftLinSubst (listToLinSubst
          (wordLinEnv 0 (fun k => renLin (· + k) (.lam (.app (.var 1) (.var 0)))) ELLTerm.var w)))
          (applyChain 1 w.length (.var 0)))) := by
    simp only [substBang0, substBangPar]
    rw [expandBangListAux_word_inl1
      (substBang0Env [0] (.lam (.app (.var 1) (.var 0))))
      0 2 0 1 (.lam (.app (.var 1) (.var 0))) rfl rfl w 0]
    rfl
  rw [hlb2]
  have hmid2 : ELLSteps
      (.box (wordCaps 0 1 w)
        (.lam (substLin (liftLinSubst (listToLinSubst
          (wordLinEnv 0 (fun k => renLin (· + k) (.lam (.app (.var 1) (.var 0)))) ELLTerm.var w)))
          (applyChain 1 w.length (.var 0)))))
      (.box (wordCaps 0 1 w) (.lam (applyChain 1 w.length (.var 0)))) := by
    refine ellSteps_boxBody (ellSteps_lam ?_)
    refine ellSteps_substLin_applyChain _ w.length 0 (.var 0) (Star.refl _) ?_
    intro i arg _ hi
    have hiw : i < w.length := by omega
    rw [listToLinSubst_wordLinEnv_get 0 _ ELLTerm.var w i hiw]
    cases (w[i]'hiw) <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
    · exact eta_node_reduces i arg
    · exact Star.refl _
  refine (ellSteps_letBangL hmid2).trans (ellSteps_letBang_box ?_)
  have hbox3 : expandBangListAux
      (substBang0Env (wordCaps 0 1 w) (.lam (applyChain 1 w.length (.var 0)))) 0
      [if b then 2 else 1, 0] =
      (wordCaps 0 1 (b :: w),
        [.var 0, renLin (· + 1) (.lam (applyChain 1 w.length (.var 0)))],
        1 + (wordCaps 0 1 w).length) := by
    cases b
    · simp [expandBangListAux, substBang0Env, wordCaps]
    · simp [expandBangListAux, substBang0Env, wordCaps]
  simp only [substBang0, substBangPar, hbox3]
  have hr1 : renLin (· + 1) (.lam (applyChain 1 w.length (.var 0))) =
      .lam (applyChain 2 w.length (.var 0)) := by
    simp only [renLin]
    refine congrArg ELLTerm.lam (renLin_applyChain (liftRen (· + 1)) 1 w.length (.var 0) ?_)
    intro k _
    rw [show 1 + k = k + 1 by omega, liftRen_succ_succ,
      show (1 : Nat) = 0 + 1 by omega, liftRen_succ_succ]; omega
  have hr2 : renLin (· + 1) (renLin (· + 1) (.lam (applyChain 1 w.length (.var 0)))) =
      .lam (applyChain 3 w.length (.var 0)) := by
    rw [hr1]
    simp only [renLin]
    refine congrArg ELLTerm.lam (renLin_applyChain (liftRen (· + 1)) 2 w.length (.var 0) ?_)
    intro k _
    rw [show 2 + k = (k + 1) + 1 by omega, liftRen_succ_succ,
      show (2 : Nat) = 1 + 1 by omega, liftRen_succ_succ]; omega
  simp only [substLin, liftLinSubst, listToLinSubst, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  rw [hr2]
  simp only [renLin]
  refine ellSteps_boxBody (ellSteps_lam (ellSteps_appR (ellSteps_app_lam ?_)))
  have hs3 : substLin0 (.var 0) (applyChain 3 w.length (.var 0)) =
      applyChain 2 w.length (.var 0) := by
    clear hlin hs0 hlet hlb1 hmid1 hlb2 hmid2 hbox3 hr1 hr2
    have gen : ∀ (m off : Nat),
        substLin0 (.var 0) (applyChain (off + 2) m (.var 0)) = applyChain (off + 1) m (.var 0) := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ j ih =>
          intro off
          simp only [applyChain, substLin0, substLin, substLin0Env]
          exact congrArg (ELLTerm.app (.var (off + 1))) (ih (off + 1))
    exact gen w.length 1
  rw [hs3]
  exact Star.refl _

private def foldPrepend : Word → ELLTerm → ELLTerm
  | [], base => base
  | b :: bs, base => .app (prependBitELL b) (foldPrepend bs base)

private theorem foldPrepend_linScoped :
    ∀ (w : Word) {base : ELLTerm}, LinScoped 0 base → LinScoped 0 (foldPrepend w base)
  | [], _, hb => hb
  | b :: bs, _, hb => ⟨(hasType_scoped (prependBitELL_typed b)).1, foldPrepend_linScoped bs hb⟩

private def interleavePrepend : Word → Nat → ELLTerm → ELLTerm
  | [], _, base => base
  | false :: bs, off, base => .app (.var off) (interleavePrepend bs (off + 1) base)
  | true :: bs, off, base => .app (prependBitELL true) (interleavePrepend bs off base)

private def countFalse : Word → Nat
  | [] => 0
  | false :: bs => countFalse bs + 1
  | true :: bs => countFalse bs

private def interleaveEnv (off : Nat) : Word → List ELLTerm
  | [] => []
  | false :: bs => .var off :: interleaveEnv (off + 1) bs
  | true :: bs => prependBitELL true :: interleaveEnv off bs

private theorem interleaveEnv_length (off : Nat) :
    ∀ w : Word, (interleaveEnv off w).length = w.length
  | [] => rfl
  | false :: bs => congrArg (· + 1) (interleaveEnv_length (off + 1) bs)
  | true :: bs => congrArg (· + 1) (interleaveEnv_length off bs)

private theorem expandBangListAux_dup1
    (θ : Nat → Sum Nat (List Nat × ELLTerm))
    (h0 : θ 0 = .inl 0) (h1 : θ 1 = .inr ([], prependBitELL true)) :
    ∀ (w : Word) (off : Nat),
      expandBangListAux θ off (wordCaps 0 1 w) =
        (List.replicate (countFalse w) 0, interleaveEnv off w, off + countFalse w)
  | [], off => by simp [wordCaps, expandBangListAux, countFalse, interleaveEnv]
  | false :: bs, off => by
      have ih := expandBangListAux_dup1 θ h0 h1 bs (off + 1)
      change expandBangListAux θ off (0 :: wordCaps 0 1 bs) =
        (0 :: List.replicate (countFalse bs) 0,
          ELLTerm.var off :: interleaveEnv (off + 1) bs, off + (countFalse bs + 1))
      simp only [expandBangListAux, h0]
      rw [ih, show off + 1 + countFalse bs = off + (countFalse bs + 1) by omega]
  | true :: bs, off => by
      have hpre : LinScoped 0 (prependBitELL true) := (hasType_scoped (prependBitELL_typed true)).1
      have ih := expandBangListAux_dup1 θ h0 h1 bs off
      change expandBangListAux θ off (1 :: wordCaps 0 1 bs) =
        (List.replicate (countFalse bs) 0,
          prependBitELL true :: interleaveEnv off bs, off + countFalse bs)
      simp only [expandBangListAux, h1, List.length_nil, Nat.add_zero, List.nil_append,
        renLin_zero hpre]
      rw [ih]

private theorem expandBangListAux_dup2
    (θ : Nat → Sum Nat (List Nat × ELLTerm))
    (h0 : θ 0 = .inr ([], prependBitELL false)) :
    ∀ (m off : Nat),
      expandBangListAux θ off (List.replicate m 0) =
        ([], List.replicate m (prependBitELL false), off)
  | 0, off => by simp [expandBangListAux]
  | j + 1, off => by
      have hpre : LinScoped 0 (prependBitELL false) := (hasType_scoped (prependBitELL_typed false)).1
      simp only [List.replicate_succ, expandBangListAux, h0, List.length_nil, Nat.add_zero,
        List.nil_append, renLin_zero hpre, expandBangListAux_dup2 θ h0 j off]

private theorem substLin_interleaveEnv :
    ∀ (w : Word) (off1 off2 : Nat) (pfx : List ELLTerm) (base : ELLTerm),
      pfx.length = off1 →
      substLin (liftLinSubst (listToLinSubst (pfx ++ interleaveEnv off2 w)))
        (applyChain (off1 + 1) w.length base) =
      interleavePrepend w (off2 + 1) (substLin (liftLinSubst (listToLinSubst (pfx ++ interleaveEnv off2 w))) base)
  | [], _, _, _, _, _ => rfl
  | false :: bs, off1, off2, pfx, base, hp => by
      simp only [List.length_cons, applyChain, substLin, interleavePrepend]
      have hget : liftLinSubst (listToLinSubst (pfx ++ interleaveEnv off2 (false :: bs))) (off1 + 1) =
          .var (off2 + 1) := by
        rw [liftLinSubst, listToLinSubst, List.getElem?_append_right (Nat.le_of_eq hp), hp,
          Nat.sub_self, interleaveEnv, List.getElem?_cons_zero, Option.getD_some, renLin]
      rw [hget]
      have hrec := substLin_interleaveEnv bs (off1 + 1) (off2 + 1) (pfx ++ [.var off2]) base
        (by simp [hp])
      have heq : pfx ++ interleaveEnv off2 (false :: bs) = (pfx ++ [.var off2]) ++ interleaveEnv (off2 + 1) bs := by
        simp [interleaveEnv, List.append_assoc]
      rw [heq, hrec]
  | true :: bs, off1, off2, pfx, base, hp => by
      simp only [List.length_cons, applyChain, substLin, interleavePrepend]
      have hpre : LinScoped 0 (prependBitELL true) := (hasType_scoped (prependBitELL_typed true)).1
      have hget : liftLinSubst (listToLinSubst (pfx ++ interleaveEnv off2 (true :: bs))) (off1 + 1) =
          prependBitELL true := by
        rw [liftLinSubst, listToLinSubst, List.getElem?_append_right (Nat.le_of_eq hp), hp,
          Nat.sub_self, interleaveEnv, List.getElem?_cons_zero, Option.getD_some, renLin_zero hpre]
      rw [hget]
      have hrec := substLin_interleaveEnv bs (off1 + 1) off2 (pfx ++ [prependBitELL true]) base
        (by simp [hp])
      have heq : pfx ++ interleaveEnv off2 (true :: bs) =
          (pfx ++ [prependBitELL true]) ++ interleaveEnv off2 bs := by
        simp [interleaveEnv, List.append_assoc]
      rw [heq, hrec]

private theorem substLin_interleave_repFalse :
    ∀ (w : Word) (off m : Nat) (base : ELLTerm),
      off + countFalse w ≤ m →
      substLin (liftLinSubst (listToLinSubst (List.replicate m (prependBitELL false))))
        (interleavePrepend w (off + 1) base) =
      foldPrepend w (substLin (liftLinSubst (listToLinSubst (List.replicate m (prependBitELL false)))) base)
  | [], _, _, _, _ => rfl
  | false :: bs, off, m, base, hm => by
      simp only [countFalse] at hm
      simp only [interleavePrepend, substLin, foldPrepend]
      have hpre : LinScoped 0 (prependBitELL false) := (hasType_scoped (prependBitELL_typed false)).1
      have hget : liftLinSubst (listToLinSubst (List.replicate m (prependBitELL false))) (off + 1) =
          prependBitELL false := by
        have hlt : off < m := by omega
        have hite : (if off < m then some (prependBitELL false) else none) = some (prependBitELL false) := by
          split <;> [rfl; omega]
        rw [liftLinSubst, listToLinSubst, List.getElem?_replicate, hite,
          Option.getD_some, renLin_zero hpre]
      rw [hget, substLin_interleave_repFalse bs (off + 1) m base (by omega)]
  | true :: bs, off, m, base, hm => by
      simp only [countFalse] at hm
      simp only [interleavePrepend, substLin, foldPrepend,
        substLin_zero (hasType_scoped (prependBitELL_typed true)).1]
      rw [substLin_interleave_repFalse bs off m base hm]

private theorem foldPrepend_reduces :
    ∀ w : Word, ELLSteps (foldPrepend w (churchWordELL [])) (churchWordELL w)
  | [] => Star.refl _
  | b :: bs => by
      simp only [foldPrepend]
      exact (ellSteps_appR (foldPrepend_reduces bs)).trans (prependBitELL_reduces b bs)

/-- Exact operational semantics of `dupWordELL` on `churchWordELL w`. -/
theorem dupWordELL_reduces (w : Word) :
    ELLSteps (.app dupWordELL (churchWordELL w))
      (.pair (.box [] (churchWordELL w)) (.box [] (churchWordELL w))) := by
  unfold dupWordELL
  refine ellSteps_app_lam ?_
  have hw_lin : LinScoped 0 (churchWordELL w) :=
    (hasType_scoped (churchWordELL_typed w (Δ := []) (Γ := []))).1
  have hcw_lin : LinScoped 0 (churchWordELL []) :=
    (hasType_scoped (churchWordELL_typed [] (Δ := []) (Γ := []))).1
  have hf_lin : LinScoped 0 (prependBitELL false) := (hasType_scoped (prependBitELL_typed false)).1
  have ht_lin : LinScoped 0 (prependBitELL true) := (hasType_scoped (prependBitELL_typed true)).1
  have hw_bang := renBang_churchWordELL w
  have hcw_bang := renBang_churchWordELL []
  have hf_bang : ∀ ξ, renBang ξ (prependBitELL false) = prependBitELL false := fun ξ => by
    simp [prependBitELL, renBang, liftRen]
  have ht_bang : ∀ ξ, renBang ξ (prependBitELL true) = prependBitELL true := fun ξ => by
    simp [prependBitELL, renBang, liftRen]
  have hs0 : substLin0 (churchWordELL w)
      (.letBang (.app (.app (.tapp (.var 0)) (.box [] (prependBitELL false)))
          (.box [] (prependBitELL true)))
        (.pair (.box [0] (.app (.var 0) (churchWordELL [])))
          (.box [0] (.app (.var 0) (churchWordELL []))))) =
      .letBang (.app (.app (.tapp (churchWordELL w)) (.box [] (prependBitELL false)))
          (.box [] (prependBitELL true)))
        (.pair (.box [0] (.app (.var 0) (churchWordELL [])))
          (.box [0] (.app (.var 0) (churchWordELL [])))) := by
    simp only [substLin0, substLin, substLin0Env]
  rw [hs0]
  refine (ellSteps_letBangL (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _))))).trans ?_
  refine (ellSteps_letBangL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  refine (ellSteps_letBangL (ellSteps_app_lam (Star.refl _))).trans ?_
  have hlet : substLin0 (.box [] (prependBitELL true))
      (substLin (liftLinSubst (substLin0Env (.box [] (prependBitELL false))))
        (.letBang (.var 0) (.letBang (.var 1)
          (.box (w.map (fun b => if b then 1 else 0)) (.lam (applyChain 1 w.length (.var 0))))))) =
      .letBang (.box [] (prependBitELL true))
        (.letBang (.box [] (prependBitELL false))
          (.box (wordCaps 0 1 w) (.lam (applyChain 1 w.length (.var 0))))) := rfl
  rw [hlet]
  refine (ellSteps_letBangL (ellSteps_letBang_box (Star.refl _))).trans ?_
  have hlb1 : substBang0 [] (prependBitELL true)
      (.letBang (.box [] (prependBitELL false))
        (.box (wordCaps 0 1 w) (.lam (applyChain 1 w.length (.var 0))))) =
      .letBang (.box [] (prependBitELL false))
        (.box (List.replicate (countFalse w) 0) (.lam (interleavePrepend w 1 (.var 0)))) := by
    simp only [substBang0, substBangPar]
    have hbox0 : expandBangListAux (substBang0Env [] (prependBitELL true)) 0 [] = ([], [], 0) := rfl
    have hboxw := expandBangListAux_dup1
      (liftBangSubst (substBang0Env [] (prependBitELL true))) rfl rfl w 0
    simp only [Nat.zero_add] at hboxw
    rw [hbox0, hboxw]
    simp only [substLin, substLin_zero hf_lin]
    have hsl := substLin_interleaveEnv w 0 0 [] (.var 0) rfl
    simpa only [List.nil_append, Nat.zero_add, substLin, liftLinSubst] using congrArg
      (fun t => ELLTerm.letBang (.box [] (prependBitELL false))
        (.box (List.replicate (countFalse w) 0) (.lam t))) hsl
  rw [hlb1]
  refine (ellSteps_letBangL (ellSteps_letBang_box (Star.refl _))).trans ?_
  have hlb2 : substBang0 [] (prependBitELL false)
      (.box (List.replicate (countFalse w) 0) (.lam (interleavePrepend w 1 (.var 0)))) =
      .box [] (.lam (foldPrepend w (.var 0))) := by
    simp only [substBang0, substBangPar, expandBangListAux_dup2 (substBang0Env [] (prependBitELL false)) rfl]
    simp only [substLin]
    exact congrArg (ELLTerm.box [] ∘ ELLTerm.lam)
      (by simpa only [substLin, liftLinSubst] using
        substLin_interleave_repFalse w 0 (countFalse w) (.var 0) (Nat.zero_add _).le)
  rw [hlb2]
  refine ellSteps_letBang_box ?_
  have hlb3 : substBang0 [] (.lam (foldPrepend w (.var 0)))
      (.pair (.box [0] (.app (.var 0) (churchWordELL [])))
        (.box [0] (.app (.var 0) (churchWordELL [])))) =
      .pair (.box [] (.app (.lam (foldPrepend w (.var 0))) (churchWordELL [])))
        (.box [] (.app (.lam (foldPrepend w (.var 0))) (churchWordELL []))) := by
    simp only [substBang0, substBangPar, expandBangListAux, substBang0Env, List.length_nil,
      Nat.add_zero, List.nil_append, listToLinSubst, List.getElem?_cons_zero, Option.getD_some,
      substLin, substLin_zero hcw_lin]
    rw [show (fun x : Nat => x) = id from rfl, renLin_id]
  rw [hlb3]
  have hstep : ELLSteps (.app (.lam (foldPrepend w (.var 0))) (churchWordELL [])) (churchWordELL w) := by
    refine ellSteps_app_lam ?_
    have hfsub : substLin0 (churchWordELL []) (foldPrepend w (.var 0)) =
        foldPrepend w (churchWordELL []) := by
      clear hw_lin hcw_lin hf_lin ht_lin hw_bang hcw_bang hf_bang ht_bang hs0 hlet hlb1 hlb2 hlb3
      induction w with
      | nil => rfl
      | cons b bs ih =>
          simp only [foldPrepend, substLin0, substLin] at ih ⊢
          rw [substLin_zero (hasType_scoped (prependBitELL_typed b)).1, ih]
    rw [hfsub]
    exact foldPrepend_reduces w
  exact ellSteps_pair (ellSteps_boxBody hstep) (ellSteps_boxBody hstep)

/-- Exact operational semantics of `liftWordELL` on `churchWordELL w`. -/
theorem liftWordELL_reduces (w : Word) :
    ELLSteps (.app liftWordELL (churchWordELL w)) (.box [] (churchWordELL w)) := by
  unfold liftWordELL
  refine ellSteps_app_lam ?_
  have hs0 : substLin0 (churchWordELL w) (.letPair (.app dupWordELL (.var 0)) (.var 1)) =
      .letPair (.app dupWordELL (churchWordELL w)) (.var 1) := by
    simp only [substLin0, substLin, substLin0Env, liftLinSubst2, liftLinSubst, renLin]
    rw [substLin_zero (hasType_scoped dupWordELL_typed).1]
  rw [hs0]
  exact (ellSteps_letPairL (dupWordELL_reduces w)).trans (ellSteps_letPair_pair (Star.refl _))

/-- 2-way case split on `b : Bool_aff`. -/
def boolCases (b tBranch fBranch : ELLTerm) : ELLTerm :=
  .app (.app (.tapp b) tBranch) fBranch

/-- `boolCases (encBoolAff b) tBranch fBranch ⟶* if b then tBranch else fBranch`. -/
theorem boolCases_reduces (b : Bool) {tBranch fBranch : ELLTerm}
    (ht : LinScoped 0 tBranch) (_hf : LinScoped 0 fBranch) :
    ELLSteps (boolCases (encBoolAff b) tBranch fBranch) (if b then tBranch else fBranch) := by
  cases b
  · refine (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _)))).trans ?_
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    refine ellSteps_app_lam ?_
    simp only [substLin0, substLin, substLin0Env, liftLinSubst]
    exact Star.refl _
  · refine (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _)))).trans ?_
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    refine ellSteps_app_lam ?_
    simp only [substLin0, substLin, substLin0Env, liftLinSubst, renLin_zero ht,
      substLin_zero ht]
    exact Star.refl _

/-- Exact operational semantics of `dupBoolAff` on `encBoolAff b`. -/
theorem dupBoolAff_reduces (b : Bool) :
    ELLSteps (.app dupBoolAff (encBoolAff b)) (.pair (encBoolAff b) (encBoolAff b)) := by
  unfold dupBoolAff
  refine ellSteps_app_lam ?_
  have htt1 : LinScoped 0 ttAff := (hasType_scoped (encBoolAff_typed true (Δ := []) (Γ := []))).1
  have hff1 : LinScoped 0 ffAff := (hasType_scoped (encBoolAff_typed false (Δ := []) (Γ := []))).1
  have hs0 : substLin0 (encBoolAff b)
      (.app (.app (.tapp (.var 0)) (.pair ttAff ttAff)) (.pair ffAff ffAff)) =
      boolCases (encBoolAff b) (.pair ttAff ttAff) (.pair ffAff ffAff) := by
    simp only [boolCases, substLin0, substLin, substLin0Env, substLin_zero htt1, substLin_zero hff1]
  rw [hs0]
  have hs := boolCases_reduces b (tBranch := .pair ttAff ttAff) (fBranch := .pair ffAff ffAff)
    ⟨htt1, htt1⟩ ⟨hff1, hff1⟩
  cases b <;> exact hs

/-- `symCases (encSymELL s) a0 a1 a2` reduces to the matching branch. -/
theorem symCases_reduces (s : BinaryMachine.Symbol) {a0 a1 a2 : ELLTerm}
    (h0 : LinScoped 0 a0) (h1 : LinScoped 0 a1) (_h2 : LinScoped 0 a2) :
    ELLSteps (symCases (encSymELL s) a0 a1 a2)
      (match s with | none => a0 | some false => a1 | some true => a2) := by
  rcases s with _ | (_ | _)
  · refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _))))).trans ?_
    refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    refine ellSteps_app_lam ?_
    simp only [substLin0, substLin, substLin0Env, liftLinSubst, renLin_zero h0, substLin_zero h0]
    exact Star.refl _
  · refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _))))).trans ?_
    refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    refine ellSteps_app_lam ?_
    simp only [substLin0, substLin, substLin0Env, liftLinSubst, renLin]
    rw [renLin_zero h1, substLin_zero h1]
    exact Star.refl _
  · refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _))))).trans ?_
    refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    refine ellSteps_app_lam ?_
    simp only [substLin0, substLin, substLin0Env, liftLinSubst]
    exact Star.refl _

/-- Exact operational semantics of `dupSymELL` on `encSymELL s`. -/
theorem dupSymELL_reduces (s : BinaryMachine.Symbol) :
    ELLSteps (.app dupSymELL (encSymELL s)) (.pair (encSymELL s) (encSymELL s)) := by
  unfold dupSymELL
  refine ellSteps_app_lam ?_
  have h0 : LinScoped 0 symBlank := (hasType_scoped (encSymELL_typed none (Δ := []) (Γ := []))).1
  have h1 : LinScoped 0 symZero := (hasType_scoped (encSymELL_typed (some false) (Δ := []) (Γ := []))).1
  have h2 : LinScoped 0 symOne := (hasType_scoped (encSymELL_typed (some true) (Δ := []) (Γ := []))).1
  have hs0 : substLin0 (encSymELL s)
      (symCases (.var 0) (.pair symBlank symBlank) (.pair symZero symZero) (.pair symOne symOne)) =
      symCases (encSymELL s) (.pair symBlank symBlank) (.pair symZero symZero) (.pair symOne symOne) := by
    simp only [symCases, substLin0, substLin, substLin0Env, substLin_zero h0,
      substLin_zero h1, substLin_zero h2]
  rw [hs0]
  have hs := symCases_reduces s (a0 := .pair symBlank symBlank)
    (a1 := .pair symZero symZero) (a2 := .pair symOne symOne) ⟨h0, h0⟩ ⟨h1, h1⟩ ⟨h2, h2⟩
  rcases s with _ | (_ | _) <;> exact hs

/-! ### Part 2b: `BinaryMachine` Configurations, Single-Step Transition, & Completeness -/

/-- Three-component nested linear pair `(a, (b, c))`. -/
def tuple3 (a b c : ELLTerm) : ELLTerm := .pair a (.pair b c)

/-- Four-component nested linear pair `(a, (b, (c, d)))`. -/
def tuple4 (a b c d : ELLTerm) : ELLTerm := .pair a (.pair b (.pair c d))

/-- Three-component nested pair type `A ⊗ B ⊗ C`. -/
def tuple3Ty (A B C : ELLTy) : ELLTy := .tensor A (.tensor B C)

/-- Four-component nested pair type `A ⊗ B ⊗ C ⊗ D`. -/
def tuple4Ty (A B C D : ELLTy) : ELLTy := .tensor A (.tensor B (.tensor C D))

/-- `tuple3 a b c` is well-typed under `CtxSplit Γ Γ₁ Γ₂₃` and `CtxSplit Γ₂₃ Γ₂ Γ₃`. -/
theorem tuple3_typed {Δ : List ELLTy} {Γ Γ₁ Γ₂ Γ₃ Γ₂₃ : List (Option ELLTy)}
    {a b c : ELLTerm} {A B C : ELLTy}
    (hs1 : CtxSplit Γ Γ₁ Γ₂₃) (hs23 : CtxSplit Γ₂₃ Γ₂ Γ₃)
    (ha : HasType Δ Γ₁ a A) (hb : HasType Δ Γ₂ b B) (hc : HasType Δ Γ₃ c C) :
    HasType Δ Γ (tuple3 a b c) (tuple3Ty A B C) :=
  .pair hs1 ha (.pair hs23 hb hc)

/-- `tuple4 a b c d` is well-typed under nested context splits. -/
theorem tuple4_typed {Δ : List ELLTy} {Γ Γ₁ Γ₂ Γ₃ Γ₄ Γ₃₄ Γ₂₃₄ : List (Option ELLTy)}
    {a b c d : ELLTerm} {A B C D : ELLTy}
    (hs1 : CtxSplit Γ Γ₁ Γ₂₃₄) (hs2 : CtxSplit Γ₂₃₄ Γ₂ Γ₃₄) (hs34 : CtxSplit Γ₃₄ Γ₃ Γ₄)
    (ha : HasType Δ Γ₁ a A) (hb : HasType Δ Γ₂ b B)
    (hc : HasType Δ Γ₃ c C) (hd : HasType Δ Γ₄ d D) :
    HasType Δ Γ (tuple4 a b c d) (tuple4Ty A B C D) :=
  .pair hs1 ha (.pair hs2 hb (.pair hs34 hc hd))

/-- Push `liftLinSubst` through `renLin (· + 1)`. -/
theorem substLin_lift_ren1 (ρ : Nat → ELLTerm) (t : ELLTerm) :
    substLin (liftLinSubst ρ) (renLin (· + 1) t) = renLin (· + 1) (substLin ρ t) := by
  rw [substLin_renLin, renLin_substLin]; rfl

/-- Push `liftLinSubst (liftLinSubst ρ)` through double `renLin (· + 1)`. -/
theorem substLin_lift2_ren2 (ρ : Nat → ELLTerm) (t : ELLTerm) :
    substLin (liftLinSubst (liftLinSubst ρ)) (renLin (· + 1) (renLin (· + 1) t)) =
      renLin (· + 1) (renLin (· + 1) (substLin ρ t)) := by
  rw [substLin_lift_ren1, substLin_lift_ren1]

/-- Cancel `substLin0 u` on `renLin (· + 1) t`. -/
theorem substLin0_renLin1 (u t : ELLTerm) :
    substLin0 u (renLin (· + 1) t) = t := by
  rw [substLin0, substLin_renLin]; exact substLin_var t

/-- Cancel `substLin (substLin01Env u v)` on double `renLin (· + 1)`. -/
theorem substLin01_renLin2 (u v t : ELLTerm) :
    substLin (substLin01Env u v) (renLin (· + 1) (renLin (· + 1) t)) = t := by
  rw [substLin_renLin, substLin_renLin]; exact substLin_var t

/-- Closed combinator `split3 {A B C R} : tuple3Ty A B C ⊸ (A ⊸ B ⊸ C ⊸ R) ⊸ R`. -/
def split3 : ELLTerm :=
  .lam (.lam (.letPair (.var 1) (.letPair (.var 1)
    (.app (.app (.app (.var 4) (.var 2)) (.var 0)) (.var 1)))))

/-- Typing derivation for `split3`. -/
theorem split3_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} (A B C R : ELLTy) :
    HasType Δ Γ split3 (.lolli (tuple3Ty A B C) (.lolli (.lolli A (.lolli B (.lolli C R))) R)) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  refine .lam (.lam (.letPair (.right (.left .nil)) (.var rfl)
    (.letPair (.right (.left (.right (.none .nil)))) (.var rfl) ?_)))
  exact .app (.left (.right (.left (.none (.left (.none .nil))))))
    (.app (.right (.none (.left (.none (.left (.none .nil))))))
      (.app (.none (.none (.right (.none (.left (.none .nil)))))) (.var rfl) (.var rfl))
      (.var rfl))
    (.var rfl)

/-- Reduction of `split3` on any `tuple3 a b c` and continuation `f`. -/
theorem split3_reduces (a b c f : ELLTerm) :
    ELLSteps (.app (.app split3 (tuple3 a b c)) f) (.app (.app (.app f a) b) c) := by
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, liftLinSubst2, substLin0Env, renLin]
  refine (ellSteps_app_lam (Star.refl _)).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, liftLinSubst2, substLin0Env]
  rw [substLin_renLin]
  have hid1 : (fun i => substLin0Env f (i + 1)) = ELLTerm.var := rfl
  rw [hid1, substLin_var]
  refine (ellSteps_letPair_pair (Star.refl _)).trans ?_
  dsimp only [substLin01, substLin, liftLinSubst2, liftLinSubst, substLin01Env]
  rw [substLin_lift2_ren2, substLin_lift2_ren2]
  refine (ellSteps_letPair_pair (Star.refl _)).trans ?_
  dsimp only [substLin01, substLin, substLin01Env]
  rw [substLin01_renLin2, substLin01_renLin2, substLin01_renLin2]
  exact Star.refl _

/-- Closed combinator `split4 {A B C D R} : tuple4Ty A B C D ⊸ (A ⊸ B ⊸ C ⊸ D ⊸ R) ⊸ R`. -/
def split4 : ELLTerm :=
  .lam (.lam (.letPair (.var 1) (.letPair (.var 1) (.letPair (.var 1)
    (.app (.app (.app (.app (.var 6) (.var 4)) (.var 2)) (.var 0)) (.var 1))))))

/-- Typing derivation for `split4`. -/
theorem split4_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} (A B C D R : ELLTy) :
    HasType Δ Γ split4
      (.lolli (tuple4Ty A B C D) (.lolli (.lolli A (.lolli B (.lolli C (.lolli D R)))) R)) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  refine .lam (.lam (.letPair (.right (.left .nil)) (.var rfl)
    (.letPair (.right (.left (.right (.none .nil)))) (.var rfl)
      (.letPair (.right (.left (.right (.none (.right (.none .nil)))))) (.var rfl) ?_))))
  exact .app (.left (.right (.left (.none (.left (.none (.left (.none .nil))))))))
    (.app (.right (.none (.left (.none (.left (.none (.left (.none .nil))))))))
      (.app (.none (.none (.right (.none (.left (.none (.left (.none .nil))))))))
        (.app (.none (.none (.none (.none (.right (.none (.left (.none .nil))))))))
          (.var rfl) (.var rfl))
        (.var rfl))
      (.var rfl))
    (.var rfl)

/-- Reduction of `split4` on any `tuple4 a b c d` and continuation `f`. -/
theorem split4_reduces (a b c d f : ELLTerm) :
    ELLSteps (.app (.app split4 (tuple4 a b c d)) f) (.app (.app (.app (.app f a) b) c) d) := by
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, liftLinSubst2, substLin0Env, renLin]
  refine (ellSteps_app_lam (Star.refl _)).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, liftLinSubst2, substLin0Env]
  rw [substLin_renLin]
  have hid1 : (fun i => substLin0Env f (i + 1)) = ELLTerm.var := rfl
  rw [hid1, substLin_var]
  refine (ellSteps_letPair_pair (Star.refl _)).trans ?_
  dsimp only [substLin01, substLin, liftLinSubst2, liftLinSubst, substLin01Env]
  simp only [substLin_lift2_ren2, substLin01_renLin2]
  refine (ellSteps_letPair_pair (Star.refl _)).trans ?_
  dsimp only [substLin01, substLin, liftLinSubst2, liftLinSubst, substLin01Env]
  simp only [substLin_lift2_ren2, substLin01_renLin2]
  refine (ellSteps_letPair_pair (Star.refl _)).trans ?_
  dsimp only [substLin01, substLin, substLin01Env]
  simp only [substLin01_renLin2]
  exact Star.refl _

/-- Cancel `substLin (substLin0Env u)` on `renLin (· + 1) t`. -/
theorem substLin0Env_renLin1 (u t : ELLTerm) :
    substLin (substLin0Env u) (renLin (· + 1) t) = t :=
  substLin0_renLin1 u t

/-- Generalized `boolCases` reduction without requiring `LinScoped 0` on branches. -/
theorem boolCases_reduces_any (b : Bool) (tBranch fBranch : ELLTerm) :
    ELLSteps (boolCases (encBoolAff b) tBranch fBranch) (if b then tBranch else fBranch) := by
  cases b
  · refine (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _)))).trans ?_
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    refine ellSteps_app_lam ?_
    simp only [substLin0, substLin, substLin0Env, liftLinSubst]
    exact Star.refl _
  · refine (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _)))).trans ?_
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    dsimp only [substLin0, substLin, substLin0Env, liftLinSubst]
    refine ellSteps_app_lam ?_
    rw [substLin0_renLin1]
    exact Star.refl _

/-- Generalized `symCases` reduction without requiring `LinScoped 0` on branches. -/
theorem symCases_reduces_any (s : BinaryMachine.Symbol) (a0 a1 a2 : ELLTerm) :
    ELLSteps (symCases (encSymELL s) a0 a1 a2)
      (match s with | none => a0 | some false => a1 | some true => a2) := by
  rcases s with _ | (_ | _)
  · refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _))))).trans ?_
    refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
    dsimp only [substLin0, substLin, substLin0Env, liftLinSubst]
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    dsimp only [substLin0, substLin, substLin0Env, liftLinSubst]
    rw [substLin_lift_ren1, substLin0Env_renLin1]
    refine ellSteps_app_lam ?_
    rw [substLin0_renLin1]
    exact Star.refl _
  · refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _))))).trans ?_
    refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
    dsimp only [substLin0, substLin, substLin0Env, liftLinSubst, renLin]
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    dsimp only [substLin0, substLin, substLin0Env, liftLinSubst]
    refine ellSteps_app_lam ?_
    rw [substLin0_renLin1]
    exact Star.refl _
  · refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _))))).trans ?_
    refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
    dsimp only [substLin0, substLin, substLin0Env, liftLinSubst]
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    dsimp only [substLin0, substLin, substLin0Env, liftLinSubst]
    refine ellSteps_app_lam ?_
    exact Star.refl _

private theorem renTy_arrowRepeat (ξ : Nat → Nat) : ∀ (k : Nat) (A R : ELLTy),
    renTy ξ (arrowRepeat k A R) = arrowRepeat k (renTy ξ A) (renTy ξ R)
  | 0, _, _ => rfl
  | k + 1, A, R => by simp only [arrowRepeat, renTy, renTy_arrowRepeat ξ k A R]

private theorem substTy_arrowRepeat (σ : Nat → ELLTy) : ∀ (k : Nat) (A R : ELLTy),
    substTy σ (arrowRepeat k A R) = arrowRepeat k (substTy σ A) (substTy σ R)
  | 0, _, _ => rfl
  | k + 1, A, R => by simp only [arrowRepeat, substTy, substTy_arrowRepeat σ k A R]

/-- `renTy` preserves closed `finAffTy n`. -/
theorem renTy_finAffTy (ξ : Nat → Nat) (n : Nat) : renTy ξ (finAffTy n) = finAffTy n := by
  simp only [finAffTy, renTy, renTy_arrowRepeat, liftRen]

/-- `substTy` preserves closed `finAffTy n`. -/
theorem substTy_finAffTy (σ : Nat → ELLTy) (n : Nat) : substTy σ (finAffTy n) = finAffTy n := by
  simp only [finAffTy, substTy, substTy_arrowRepeat, liftTySubst]

/-- Single-index selection mask keeping only linear slot `i` from `Γ`. -/
def ctxPickAt : Nat → List (Option ELLTy) → List (Option ELLTy)
  | _, [] => []
  | 0, x :: Γ => x :: emptyLike Γ
  | i + 1, _ :: Γ => none :: ctxPickAt i Γ

/-- Single-index erasure clearing linear slot `i` in `Γ` to `none`. -/
def ctxEraseAt : Nat → List (Option ELLTy) → List (Option ELLTy)
  | _, [] => []
  | 0, _ :: Γ => none :: Γ
  | i + 1, x :: Γ => x :: ctxEraseAt i Γ

private theorem ctxPickAt_getElem? {A : ELLTy} :
    ∀ (i : Nat) (Γ : List (Option ELLTy)),
      Γ[i]? = some (some A) → getElem? (ctxPickAt i Γ) i = some (some A)
  | 0, [], h => by simp at h
  | 0, _ :: _, h => by simp only [ctxPickAt, List.getElem?_cons_zero] at h ⊢; exact h
  | _ + 1, [], h => by simp at h
  | i + 1, _ :: Γ, h => ctxPickAt_getElem? i Γ h

private theorem ctxEraseAt_getElem?_ne : ∀ (i j : Nat) (Γ : List (Option ELLTy)),
    j ≠ i → getElem? (ctxEraseAt i Γ) j = Γ[j]?
  | i, _, [], _ => by cases i <;> rfl
  | 0, 0, _ :: _, h => absurd rfl h
  | 0, _ + 1, _ :: _, _ => rfl
  | _ + 1, 0, _ :: _, _ => rfl
  | i + 1, j + 1, _ :: Γ, h => ctxEraseAt_getElem?_ne i j Γ (fun heq => h (congrArg (· + 1) heq))

private theorem ctxSplit_pick_erase {A : ELLTy} :
    ∀ (i : Nat) (Γ : List (Option ELLTy)),
      Γ[i]? = some (some A) → CtxSplit Γ (ctxPickAt i Γ) (ctxEraseAt i Γ)
  | 0, [], h => by cases h
  | 0, none :: _, h => by cases h
  | 0, some _ :: Γ, _ => .left (ctxSplit_emptyLeft Γ)
  | _ + 1, [], h => by cases h
  | i + 1, none :: Γ, h => .none (ctxSplit_pick_erase i Γ h)
  | i + 1, some _ :: Γ, h => .right (ctxSplit_pick_erase i Γ h)

/-- Boolean index mask keeping positions `k + off` satisfying `p (k + off)`. -/
def ctxMask (p : Nat → Bool) : List (Option ELLTy) → Nat → List (Option ELLTy)
  | [], _ => []
  | none :: Γ, off => none :: ctxMask p Γ (off + 1)
  | some A :: Γ, off => (if p off then some A else none) :: ctxMask p Γ (off + 1)

private theorem ctxSplit_mask (p : Nat → Bool) :
    ∀ (Γ : List (Option ELLTy)) (off : Nat),
      CtxSplit Γ (ctxMask p Γ off) (ctxMask (fun i => !p i) Γ off)
  | [], _ => .nil
  | none :: Γ, off => .none (ctxSplit_mask p Γ (off + 1))
  | some _ :: Γ, off => by
      rcases Bool.dichotomy (p off) with hp | hp
      · simp [ctxMask, hp]
        exact .right (ctxSplit_mask p Γ (off + 1))
      · simp [ctxMask, hp]
        exact .left (ctxSplit_mask p Γ (off + 1))

private theorem ctxMask_getElem? (p : Nat → Bool) :
    ∀ (Γ : List (Option ELLTy)) (off i : Nat) {A : ELLTy},
      p (off + i) = true → Γ[i]? = some (some A) →
      getElem? (ctxMask p Γ off) i = some (some A)
  | [], _, _, _, _, h => by cases h
  | none :: _, _, 0, _, _, h => by cases h
  | some _ :: _, off, 0, _, hp, h => by
      simp only [Nat.add_zero] at hp
      simp only [ctxMask, hp, ite_true, List.getElem?_cons_zero] at h ⊢
      exact h
  | none :: Γ, off, i + 1, _, hp, h => by
      dsimp only [ctxMask]
      exact ctxMask_getElem? p Γ (off + 1) i (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hp) h
  | some _ :: Γ, off, i + 1, _, hp, h => by
      dsimp only [ctxMask]
      exact ctxMask_getElem? p Γ (off + 1) i (by simpa [Nat.add_assoc, Nat.add_comm 1 i] using hp) h

/-- Chain linear function variable applications `(var (i + shift))` onto `base`. -/
def applyIdxChain (shift : Nat) : List Nat → ELLTerm → ELLTerm
  | [], base => base
  | i :: is, base => .app (.var (i + shift)) (applyIdxChain shift is base)

/-- Chain arbitrary closed/open function terms onto `base`. -/
def applyTermChain : List ELLTerm → ELLTerm → ELLTerm
  | [], base => base
  | f :: fs, base => .app f (applyTermChain fs base)

private theorem hasType_applyIdxChain_cons {Δ : List ELLTy} {A : ELLTy} :
    ∀ (idxs : List Nat) (Γ : List (Option ELLTy)),
      idxs.Nodup →
      (∀ i ∈ idxs, Γ[i]? = some (some (.lolli A A))) →
      HasType Δ (some A :: Γ) (applyIdxChain 1 idxs (.var 0)) A
  | [], _, _, _ => .var rfl
  | i :: is, Γ, hnd, hmem => by
      have hi : Γ[i]? = some (some (.lolli A A)) := hmem i List.mem_cons_self
      have hnd_is := (List.nodup_cons.mp hnd)
      refine .app (.right (ctxSplit_pick_erase i Γ hi)) (.var (A := .lolli A A) ?_) ?_
      · exact ctxPickAt_getElem? i Γ hi
      · refine hasType_applyIdxChain_cons is (ctxEraseAt i Γ) hnd_is.2 ?_
        intro j hj
        have hne : j ≠ i := fun heq => hnd_is.1 (heq ▸ hj)
        rw [ctxEraseAt_getElem?_ne i j Γ hne]
        exact hmem j (List.mem_cons_of_mem i hj)

/-- Distribute `substLin` over `applyIdxChain`. -/
theorem substLin_applyIdxChain (shift : Nat) (ρ : Nat → ELLTerm) :
    ∀ (idxs : List Nat) (base : ELLTerm),
      substLin ρ (applyIdxChain shift idxs base) =
        applyTermChain (idxs.map fun i => ρ (i + shift)) (substLin ρ base)
  | [], _ => rfl
  | _ :: is, base => by
      simp only [applyIdxChain, List.map_cons, applyTermChain, substLin,
        substLin_applyIdxChain shift ρ is base]

/-- Distribute `renLin` over `applyIdxChain`. -/
theorem renLin_applyIdxChain (ξ : Nat → Nat) (h0 : ξ 0 = 0)
    (shift shift' : Nat) (hs : ∀ i, ξ (i + shift) = i + shift') :
    ∀ (idxs : List Nat),
      renLin ξ (applyIdxChain shift idxs (.var 0)) = applyIdxChain shift' idxs (.var 0)
  | [] => by simp only [applyIdxChain, renLin, h0]
  | i :: is => by
      simp only [applyIdxChain, renLin, hs i, renLin_applyIdxChain ξ h0 shift shift' hs is]

/-- Cancel `substLin0 (.var 0)` on `applyIdxChain 2 idxs (.var 0)`. -/
theorem substLin0_var0_applyIdxChain :
    ∀ (idxs : List Nat),
      substLin0 (.var 0) (applyIdxChain 2 idxs (.var 0)) = applyIdxChain 1 idxs (.var 0)
  | [] => rfl
  | _ :: is => by
      simp only [substLin0, applyIdxChain, substLin, substLin0Env]
      exact congrArg (ELLTerm.app _) (substLin0_var0_applyIdxChain is)

/-- Right congruence of `ELLSteps` at the base of a non-empty `applyTermChain`. -/
theorem ellSteps_applyTermChain_cons {f : ELLTerm} {fs : List ELLTerm} {a b : ELLTerm}
    (h : ELLSteps a b) : ELLSteps (applyTermChain (f :: fs) a) (applyTermChain (f :: fs) b) := by
  induction fs generalizing f with
  | nil => exact ellSteps_appR h
  | cons g gs ih => exact ellSteps_appR (ih (f := g))

/-- Intermediate state type for popping the front symbol of a Church tape list:
`Bool_aff ⊗ Sym_aff ⊗ (α ⊸ α)` representing `(nonEmpty, headSymbol, tailFn)`. -/
def tapeStepTy (α : ELLTy) : ELLTy :=
  tuple3Ty boolAffTy symAffTy (.lolli α α)

/-- Initial empty tape accumulator `(ffAff, symBlank, λ x. x)`. -/
def tapeStepInit : ELLTerm :=
  tuple3 ffAff symBlank (.lam (.var 0))

/-- Typing derivation for `tapeStepInit`. -/
theorem tapeStepInit_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} (α : ELLTy) :
    HasType Δ Γ tapeStepInit (tapeStepTy α) := by
  refine tuple3_typed (ctxSplit_emptyLeft Γ) (ctxSplit_emptyLeft Γ)
    (encBoolAff_typed false) (encSymELL_typed none) ?_
  exact .lam (.var rfl)

/-- Non-empty branch of `fStepLam s`: overwrites `top := s` and pushes `prevTop` onto `tailFn`. -/
def fStepTrueBranch (s : BinaryMachine.Symbol) : ELLTerm :=
  .lam (.lam (.lam (.lam (.lam
    (tuple3 ttAff (encSymELL s)
      (.lam (.app (symCases (.var 5) (.var 4) (.var 3) (.var 2)) (.app (.var 1) (.var 0)))))))))

/-- Empty branch of `fStepLam s`: overwrites `top := s` and keeps empty tail `λ x. x`. -/
def fStepFalseBranch (s : BinaryMachine.Symbol) : ELLTerm :=
  .lam (.lam (.lam (.lam (.lam (tuple3 ttAff (encSymELL s) (.lam (.var 0)))))))

/-- Closed tape-step transformer `(α ⊸ α) ⊸ (α ⊸ α) ⊸ (α ⊸ α) ⊸ tapeStepTy α ⊸ tapeStepTy α`
for a tape cell holding symbol `s`. -/
def fStepLam (s : BinaryMachine.Symbol) : ELLTerm :=
  .lam (.lam (.lam (.lam
    (.app (.app split3 (.var 0))
      (.lam (.lam (.lam
        (.app (.app (.app (.app (.app (boolCases (.var 2)
          (fStepTrueBranch s) (fStepFalseBranch s))
          (.var 1)) (.var 6)) (.var 5)) (.var 4)) (.var 0)))))))))

/-- Type of `fStepTrueBranch` / `fStepFalseBranch` / `boolCases` body in `fStepLam`. -/
def fStepContTy (α : ELLTy) : ELLTy :=
  .lolli symAffTy (.lolli (.lolli α α) (.lolli (.lolli α α) (.lolli (.lolli α α)
    (.lolli (.lolli α α) (tapeStepTy α)))))

private theorem fStepTrueBranch_typed (s : BinaryMachine.Symbol) (α : ELLTy) :
    HasType [] [] (fStepTrueBranch s) (fStepContTy α) := by
  refine .lam (.lam (.lam (.lam (.lam ?_))))
  refine tuple3_typed (ctxSplit_emptyLeft _) (ctxSplit_emptyLeft _)
    (encBoolAff_typed true) (encSymELL_typed s) (.lam ?_)
  refine .app (.right (.right (.left (.left (.left (.left .nil)))))) ?_
    (.app (.right (.left (.none (.none (.none (.none .nil)))))) (.var rfl) (.var rfl))
  exact .app (.none (.none (.right (.left (.left (.left .nil))))))
    (.app (.none (.none (.none (.right (.left (.left .nil))))))
      (.app (.none (.none (.none (.none (.right (.left .nil))))))
        (.tapp (A := .lolli (.tvar 0) (.lolli (.tvar 0) (.lolli (.tvar 0) (.tvar 0))))
          (B := .lolli α α) (.var rfl))
        (.var rfl))
      (.var rfl))
    (.var rfl)

private theorem fStepFalseBranch_typed (s : BinaryMachine.Symbol) (α : ELLTy) :
    HasType [] [] (fStepFalseBranch s) (fStepContTy α) := by
  refine .lam (.lam (.lam (.lam (.lam ?_))))
  refine tuple3_typed (ctxSplit_emptyLeft _) (ctxSplit_emptyLeft _)
    (encBoolAff_typed true) (encSymELL_typed s) (.lam (.var rfl))

/-- Typing derivation for `fStepLam s`. -/
theorem fStepLam_typed (s : BinaryMachine.Symbol) {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    (α : ELLTy) :
    HasType Δ Γ (fStepLam s)
      (.lolli (.lolli α α) (.lolli (.lolli α α) (.lolli (.lolli α α)
        (.lolli (tapeStepTy α) (tapeStepTy α))))) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  refine .lam (.lam (.lam (.lam (.app (.left (.right (.right (.right .nil))))
    (.app (ctxSplit_emptyLeft _)
      (split3_typed boolAffTy symAffTy (.lolli α α) (tapeStepTy α)) (.var rfl))
    (.lam (.lam (.lam ?_)))))))
  refine .app (.right (.left (.left (.none (.left (.left (.left .nil)))))))
    (.app (.none (.left (.left (.none (.right (.left (.left .nil)))))))
      (.app (.none (.left (.left (.none (.none (.right (.left .nil)))))))
        (.app (.none (.left (.left (.none (.none (.none (.right .nil)))))))
          (.app (.none (.right (.left (.none (.none (.none (.none .nil)))))))
            (.app (splitEmptyRight _)
              (.app (splitEmptyRight _)
                (.tapp (A := .lolli (.tvar 0) (.lolli (.tvar 0) (.tvar 0)))
                  (B := fStepContTy α) (.var rfl))
                (hasType_weaken_empty (fStepTrueBranch_typed s α)))
              (hasType_weaken_empty (fStepFalseBranch_typed s α)))
            (.var rfl))
          (.var rfl))
        (.var rfl))
      (.var rfl))
    (.var rfl)

/-- `encSymELL s` is invariant under `renLin`. -/
theorem renLin_encSymELL (s : BinaryMachine.Symbol) (ξ : Nat → Nat) :
    renLin ξ (encSymELL s) = encSymELL s := by
  rcases s with _ | (_ | _) <;> rfl

/-- Distribute `substLin` over `boolCases`. -/
theorem substLin_boolCases (ρ : Nat → ELLTerm) (s a b : ELLTerm) :
    substLin ρ (boolCases s a b) = boolCases (substLin ρ s) (substLin ρ a) (substLin ρ b) := rfl

/-- Distribute `renLin` over `boolCases`. -/
theorem renLin_boolCases (ξ : Nat → Nat) (s a b : ELLTerm) :
    renLin ξ (boolCases s a b) = boolCases (renLin ξ s) (renLin ξ a) (renLin ξ b) := rfl

private theorem fStepLam_unwrap (s : BinaryMachine.Symbol) (f0 f1 f2 ne prevTop tail : ELLTerm) :
    ELLSteps (.app (.app (.app (.app (fStepLam s) f0) f1) f2) (tuple3 ne prevTop tail))
      (.app (.app (.app (.app (.app (boolCases ne (fStepTrueBranch s) (fStepFalseBranch s))
        prevTop) f0) f1) f2) tail) := by
  have hsp : LinScoped 0 split3 :=
    (hasType_scoped (split3_typed boolAffTy symAffTy (.tvar 0) (.tvar 0) :
      HasType [] [] split3 _)).1
  have htb : LinScoped 0 (fStepTrueBranch s) := (hasType_scoped (fStepTrueBranch_typed s (.tvar 0))).1
  have hfb : LinScoped 0 (fStepFalseBranch s) := (hasType_scoped (fStepFalseBranch_typed s (.tvar 0))).1
  have h4 : ELLSteps (.app (.app (.app (.app (fStepLam s) f0) f1) f2) (tuple3 ne prevTop tail))
      (.app (.app split3 (tuple3 ne prevTop tail))
        (.lam (.lam (.lam (.app (.app (.app (.app (.app (boolCases (.var 2)
          (fStepTrueBranch s) (fStepFalseBranch s))
          (.var 1)) (renLin (· + 1) (renLin (· + 1) (renLin (· + 1) f0))))
          (renLin (· + 1) (renLin (· + 1) (renLin (· + 1) f1))))
          (renLin (· + 1) (renLin (· + 1) (renLin (· + 1) f2)))) (.var 0)))))) := by
    unfold fStepLam
    refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))).trans ?_
    dsimp only [substLin0, substLin, liftLinSubst, substLin0Env, renLin]
    simp only [substLin_boolCases, substLin, substLin_zero hsp, substLin_zero htb, substLin_zero hfb]
    refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
    dsimp only [substLin0, substLin, liftLinSubst, substLin0Env, renLin]
    simp only [substLin_boolCases, substLin, substLin_zero hsp, substLin_zero htb,
      substLin_zero hfb, substLin_lift_ren1, substLin0Env_renLin1]
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    dsimp only [substLin0, substLin, liftLinSubst, substLin0Env, renLin]
    simp only [substLin_boolCases, substLin, substLin_zero hsp, substLin_zero htb,
      substLin_zero hfb, substLin_lift_ren1, substLin0Env_renLin1]
    refine ellSteps_app_lam ?_
    dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
    simp only [substLin_boolCases, substLin, substLin_zero hsp, substLin_zero htb,
      substLin_zero hfb, substLin_lift_ren1, substLin0Env_renLin1]
    exact Star.refl _
  refine h4.trans ((split3_reduces ne prevTop tail _).trans ?_)
  refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env, renLin]
  simp only [substLin_boolCases, substLin, substLin_zero htb, substLin_zero hfb,
    substLin_lift_ren1, substLin0Env_renLin1]
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env, renLin]
  simp only [substLin_boolCases, substLin_zero htb, substLin_zero hfb,
    substLin_lift_ren1, substLin0Env_renLin1]
  refine ellSteps_app_lam ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_boolCases, substLin_zero htb, substLin_zero hfb, substLin0Env_renLin1]
  exact Star.refl _

/-- Reduction of `fStepLam s` on empty accumulator `tapeStepInit`. -/
theorem fStepLam_reduces_empty (s : BinaryMachine.Symbol) (f0 f1 f2 : ELLTerm) :
    ELLSteps (.app (.app (.app (.app (fStepLam s) f0) f1) f2) tapeStepInit)
      (tuple3 ttAff (encSymELL s) (.lam (.var 0))) := by
  refine (fStepLam_unwrap s f0 f1 f2 ffAff symBlank (.lam (.var 0))).trans ?_
  have hbc := boolCases_reduces_any false (fStepTrueBranch s) (fStepFalseBranch s)
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL hbc))))).trans ?_
  have hcl1 : LinScoped 0 (ttAff : ELLTerm) := (hasType_scoped (encBoolAff_typed true : HasType [] [] ttAff _)).1
  have hcl2 : LinScoped 0 (encSymELL s) := (hasType_scoped (encSymELL_typed s : HasType [] [] (encSymELL s) _)).1
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))))).trans ?_
  dsimp only [fStepFalseBranch, tuple3, substLin0, substLin, liftLinSubst, substLin0Env]
  rw [substLin_zero hcl1, substLin_zero hcl2]
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  rw [substLin_zero hcl1, substLin_zero hcl2]
  refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  rw [substLin_zero hcl1, substLin_zero hcl2]
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  rw [substLin_zero hcl1, substLin_zero hcl2]
  refine ellSteps_app_lam ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  rw [substLin_zero hcl1, substLin_zero hcl2]
  exact Star.refl _

/-- Distribute `substLin` over `symCases`. -/
theorem substLin_symCases (ρ : Nat → ELLTerm) (s a0 a1 a2 : ELLTerm) :
    substLin ρ (symCases s a0 a1 a2) =
      symCases (substLin ρ s) (substLin ρ a0) (substLin ρ a1) (substLin ρ a2) := rfl

/-- Distribute `renLin` over `symCases`. -/
theorem renLin_symCases (ξ : Nat → Nat) (s a0 a1 a2 : ELLTerm) :
    renLin ξ (symCases s a0 a1 a2) =
      symCases (renLin ξ s) (renLin ξ a0) (renLin ξ a1) (renLin ξ a2) := rfl

/-- Reduction of `fStepLam s` on a non-empty accumulator `(ttAff, encSymELL t, λ x. chain)`. -/
theorem fStepLam_reduces_nonempty (s t : BinaryMachine.Symbol) (i0 i1 i2 : Nat)
    (tIdxs : List Nat) :
    ELLSteps (.app (.app (.app (.app (fStepLam s) (.var i0)) (.var i1)) (.var i2))
        (tuple3 ttAff (encSymELL t) (.lam (applyIdxChain 1 tIdxs (.var 0)))))
      (tuple3 ttAff (encSymELL s)
        (.lam (applyIdxChain 1 ((match t with | none => i0 | some false => i1 | some true => i2) :: tIdxs)
          (.var 0)))) := by
  let tail := ELLTerm.lam (applyIdxChain 1 tIdxs (.var 0))
  refine (fStepLam_unwrap s (.var i0) (.var i1) (.var i2) ttAff (encSymELL t) tail).trans ?_
  have hbc := boolCases_reduces_any true (fStepTrueBranch s) (fStepFalseBranch s)
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL hbc))))).trans ?_
  have hcl1 : LinScoped 0 (ttAff : ELLTerm) := (hasType_scoped (encBoolAff_typed true : HasType [] [] ttAff _)).1
  have hcl2 : LinScoped 0 (encSymELL s) := (hasType_scoped (encSymELL_typed s : HasType [] [] (encSymELL s) _)).1
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))))).trans ?_
  dsimp only [fStepTrueBranch, tuple3, substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_symCases, substLin, substLin_zero hcl1, substLin_zero hcl2]
  refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _))))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_symCases, substLin, renLin, substLin_zero hcl1, substLin_zero hcl2]
  refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_symCases, substLin, substLin_zero hcl1, substLin_zero hcl2,
    substLin_lift_ren1, substLin0Env_renLin1]
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_symCases, substLin, substLin_zero hcl1, substLin_zero hcl2,
    substLin_lift_ren1, substLin0Env_renLin1]
  refine ellSteps_app_lam ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_symCases, substLin, substLin_zero hcl1, substLin_zero hcl2,
    substLin_lift_ren1, substLin0Env_renLin1, substLin0Env]
  refine ellSteps_pairR (ellSteps_pairR (ellSteps_lam ?_))
  have htl : renLin (· + 1) tail = .lam (applyIdxChain 2 tIdxs (.var 0)) := by
    dsimp only [tail, renLin]
    exact congrArg ELLTerm.lam (renLin_applyIdxChain (liftRen (· + 1)) rfl 1 2 (fun _ => rfl) tIdxs)
  rw [htl]
  have hsc : ELLSteps (symCases (encSymELL t) (renLin (· + 1) (.var i0))
      (renLin (· + 1) (.var i1)) (renLin (· + 1) (.var i2)))
      (.var ((match t with | none => i0 | some false => i1 | some true => i2) + 1)) := by
    refine (symCases_reduces_any t (renLin (· + 1) (.var i0)) (renLin (· + 1) (.var i1))
      (renLin (· + 1) (.var i2))).trans ?_
    rcases t with _ | (_ | _) <;> exact Star.refl _
  rcases t with _ | (_ | _)
  · exact (ellSteps_appL hsc).trans (ellSteps_appR (ellSteps_app_lam (by
      rw [substLin0_var0_applyIdxChain tIdxs]; exact Star.refl _)))
  · exact (ellSteps_appL hsc).trans (ellSteps_appR (ellSteps_app_lam (by
      rw [substLin0_var0_applyIdxChain tIdxs]; exact Star.refl _)))
  · exact (ellSteps_appL hsc).trans (ellSteps_appR (ellSteps_app_lam (by
      rw [substLin0_var0_applyIdxChain tIdxs]; exact Star.refl _)))

/-- True branch of `consOptLam`: prepends `topFn` onto `tail`. -/
def consOptTrue : ELLTerm :=
  .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))

/-- False branch of `consOptLam`: discards `topFn` and `tail` (empty tape) and returns `λ x. x`. -/
def consOptFalse : ELLTerm :=
  .lam (.lam (.lam (.var 0)))

/-- Reassemble `(ne, topFn, tail)` back into a linear tape function `α ⊸ α`. -/
def consOptLam : ELLTerm :=
  .lam (.lam (.lam (.app (.app (boolCases (.var 2) consOptTrue consOptFalse) (.var 1)) (.var 0))))

/-- Typing derivation for `consOptLam`. -/
theorem consOptLam_typed {Δ : List ELLTy} {Γ : List (Option ELLTy)} (α : ELLTy) :
    HasType Δ Γ consOptLam
      (.lolli boolAffTy (.lolli (.lolli α α) (.lolli (.lolli α α) (.lolli α α)))) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  have htrue : HasType [] [] consOptTrue (.lolli (.lolli α α) (.lolli (.lolli α α) (.lolli α α))) :=
    .lam (.lam (.lam (.app (.right (.right (.left .nil))) (.var rfl)
      (.app (.right (.left (.none .nil))) (.var rfl) (.var rfl)))))
  have hfalse : HasType [] [] consOptFalse (.lolli (.lolli α α) (.lolli (.lolli α α) (.lolli α α))) :=
    .lam (.lam (.lam (.var rfl)))
  refine .lam (.lam (.lam ?_))
  refine .app (.right (.left (.left .nil)))
    (.app (.none (.right (.left .nil)))
      (.app (splitEmptyRight _)
        (.app (splitEmptyRight _)
          (.tapp (A := .lolli (.tvar 0) (.lolli (.tvar 0) (.tvar 0)))
            (B := .lolli (.lolli α α) (.lolli (.lolli α α) (.lolli α α))) (.var rfl))
          (hasType_weaken_empty htrue))
        (hasType_weaken_empty hfalse))
      (.var rfl))
    (.var rfl)

/-- Reduction of `consOptLam` on empty tape flag `ffAff`. -/
theorem consOptLam_reduces_empty (topFn tail : ELLTerm) :
    ELLSteps (.app (.app (.app consOptLam ffAff) topFn) tail) (.lam (.var 0)) := by
  have htr : LinScoped 0 consOptTrue :=
    (hasType_scoped (by refine .lam (.lam (.lam (.app (.right (.right (.left .nil))) (.var rfl)
      (.app (.right (.left (.none .nil))) (.var rfl) (.var rfl))))) :
      HasType [] [] consOptTrue (.lolli (.lolli (.tvar 0) (.tvar 0))
        (.lolli (.lolli (.tvar 0) (.tvar 0)) (.lolli (.tvar 0) (.tvar 0)))))).1
  have hfa : LinScoped 0 consOptFalse :=
    (hasType_scoped (by exact .lam (.lam (.lam (.var rfl))) :
      HasType [] [] consOptFalse (.lolli (.lolli (.tvar 0) (.tvar 0))
        (.lolli (.lolli (.tvar 0) (.tvar 0)) (.lolli (.tvar 0) (.tvar 0)))))).1
  unfold consOptLam
  refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_boolCases, substLin, substLin_zero htr, substLin_zero hfa]
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_boolCases, substLin_zero htr, substLin_zero hfa]
  refine ellSteps_app_lam ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_boolCases, substLin_zero htr, substLin_zero hfa]
  have hbc := boolCases_reduces_any false consOptTrue consOptFalse
  refine (ellSteps_appL (ellSteps_appL hbc)).trans ?_
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  refine ellSteps_app_lam ?_
  exact Star.refl _

/-- Reduction of `consOptLam` on non-empty tape flag `ttAff` with cell index `j` and tail indices `tIdxs`. -/
theorem consOptLam_reduces_nonempty (j : Nat) (tIdxs : List Nat) :
    ELLSteps (.app (.app (.app consOptLam ttAff) (.var j)) (.lam (applyIdxChain 1 tIdxs (.var 0))))
      (.lam (applyIdxChain 1 (j :: tIdxs) (.var 0))) := by
  have htr : LinScoped 0 consOptTrue :=
    (hasType_scoped (by refine .lam (.lam (.lam (.app (.right (.right (.left .nil))) (.var rfl)
      (.app (.right (.left (.none .nil))) (.var rfl) (.var rfl))))) :
      HasType [] [] consOptTrue (.lolli (.lolli (.tvar 0) (.tvar 0))
        (.lolli (.lolli (.tvar 0) (.tvar 0)) (.lolli (.tvar 0) (.tvar 0)))))).1
  have hfa : LinScoped 0 consOptFalse :=
    (hasType_scoped (by exact .lam (.lam (.lam (.var rfl))) :
      HasType [] [] consOptFalse (.lolli (.lolli (.tvar 0) (.tvar 0))
        (.lolli (.lolli (.tvar 0) (.tvar 0)) (.lolli (.tvar 0) (.tvar 0)))))).1
  unfold consOptLam
  refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_boolCases, substLin, substLin_zero htr, substLin_zero hfa]
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_boolCases, substLin_zero htr, substLin_zero hfa, substLin_lift_ren1,
    substLin0Env_renLin1]
  refine ellSteps_app_lam ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_boolCases, substLin_zero htr, substLin_zero hfa, substLin0Env_renLin1]
  have hbc := boolCases_reduces_any true consOptTrue consOptFalse
  refine (ellSteps_appL (ellSteps_appL hbc)).trans ?_
  refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
  dsimp only [consOptTrue, substLin0, substLin, liftLinSubst, substLin0Env]
  refine ellSteps_app_lam ?_
  dsimp only [substLin0, substLin, liftLinSubst, substLin0Env]
  simp only [substLin_lift_ren1, substLin0Env_renLin1, substLin, substLin0Env]
  refine ellSteps_lam ?_
  have htl : renLin (· + 1) (.lam (applyIdxChain 1 tIdxs (.var 0))) =
      .lam (applyIdxChain 2 tIdxs (.var 0)) := by
    dsimp only [renLin]
    exact congrArg ELLTerm.lam (renLin_applyIdxChain (liftRen (· + 1)) rfl 1 2 (fun _ => rfl) tIdxs)
  rw [htl]
  refine ellSteps_appR (ellSteps_app_lam ?_)
  rw [substLin0_var0_applyIdxChain]
  exact Star.refl _

/-- Map a `BinaryMachine.Symbol` to its exponential box-capture slot `{0, 1, 2}`. -/
def symCap : BinaryMachine.Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

/-- Inverse map from `{0, 1, 2}` back to `BinaryMachine.Symbol`. -/
def capToSym : Nat → BinaryMachine.Symbol
  | 0 => none
  | 1 => some false
  | _ => some true

/-- Round-trip cancellation `capToSym (symCap s) = s`. -/
theorem capToSym_symCap (s : BinaryMachine.Symbol) : capToSym (symCap s) = s := by
  rcases s with _ | (_ | _) <;> rfl

/-- `symCap s` always lies strictly below `3`. -/
theorem symCap_lt (s : BinaryMachine.Symbol) : symCap s < 3 := by
  rcases s with _ | (_ | _) <;> decide

/-- Inverse round-trip cancellation `symCap (capToSym k) = k` for `k < 3`. -/
theorem symCap_capToSym {k : Nat} (hk : k < 3) : symCap (capToSym k) = k := by
  match k with
  | 0 | 1 | 2 => rfl
  | k + 3 => omega

/-- Exponentially boxed tape-step transformer capturing `Δ[0..2] : α ⊸ α`. -/
def fStepBox (s : BinaryMachine.Symbol) : ELLTerm :=
  .box [0, 1, 2] (.app (.app (.app (fStepLam s) (.var 0)) (.var 1)) (.var 2))

/-- Typing derivation for `fStepBox s`. -/
theorem fStepBox_typed (s : BinaryMachine.Symbol) {Δ : List ELLTy} {Γ : List (Option ELLTy)}
    {α : ELLTy} (h0 : Δ[0]? = some (.lolli α α)) (h1 : Δ[1]? = some (.lolli α α))
    (h2 : Δ[2]? = some (.lolli α α)) :
    HasType Δ Γ (fStepBox s) (.bang (.lolli (tapeStepTy α) (tapeStepTy α))) := by
  refine .box (.cons h0 (.cons h1 (.cons h2 .nil))) ?_
  exact .app (.left (.left (.right .nil)))
    (.app (.left (.right (.none .nil)))
      (.app (.right (.none (.none .nil)))
        (fStepLam_typed s α) (.var rfl))
      (.var rfl))
    (.var rfl)

/-- Body tuple type of a `BinaryMachine` configuration over carrier `α`:
`(state : Fin_aff n, head : Sym_aff, leftTape : α ⊸ α, rightTape : α ⊸ α)`. -/
def configBodyTy (n : Nat) (α : ELLTy) : ELLTy :=
  tuple4Ty (finAffTy n) symAffTy (.lolli α α) (.lolli α α)

/-- Polymorphic stratified type of encoded `BinaryMachine` configurations with `n` states. -/
def configELLTy (n : Nat) : ELLTy :=
  .forallT (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
    (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
      (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.bang (configBodyTy n (.tvar 0))))))

/-- `renTy` invariance of `symAffTy`. -/
theorem renTy_symAffTy (ξ : Nat → Nat) : renTy ξ symAffTy = symAffTy := rfl
/-- `substTy` invariance of `symAffTy`. -/
theorem substTy_symAffTy (σ : Nat → ELLTy) : substTy σ symAffTy = symAffTy := rfl
/-- `renTy` invariance of `boolAffTy`. -/
theorem renTy_boolAffTy (ξ : Nat → Nat) : renTy ξ boolAffTy = boolAffTy := rfl
/-- `substTy` invariance of `boolAffTy`. -/
theorem substTy_boolAffTy (σ : Nat → ELLTy) : substTy σ boolAffTy = boolAffTy := rfl

/-- Substituting `B` for variable `0` in `configBodyTy n (.tvar 0)` gives `configBodyTy n B`. -/
theorem substTy0_configBodyTy (n : Nat) (B : ELLTy) :
    substTy0 B (configBodyTy n (.tvar 0)) = configBodyTy n B := by
  simp only [configBodyTy, tuple4Ty, substTy0, substTy, substTy_finAffTy, substTy_symAffTy,
    substTy0Env]

/-- Distribute `renTy` over `configBodyTy`. -/
theorem renTy_configBodyTy (ξ : Nat → Nat) (n : Nat) (α : ELLTy) :
    renTy ξ (configBodyTy n α) = configBodyTy n (renTy ξ α) := by
  simp only [configBodyTy, tuple4Ty, renTy, renTy_finAffTy, renTy_symAffTy]

/-- `renTy` invariance of `configELLTy n`. -/
theorem renTy_configELLTy (ξ : Nat → Nat) (n : Nat) :
    renTy ξ (configELLTy n) = configELLTy n := by
  simp only [configELLTy, renTy, renTy_configBodyTy, liftRen]

/-- `substTy` invariance of `configELLTy n`. -/
theorem substTy_configELLTy (σ : Nat → ELLTy) (n : Nat) :
    substTy σ (configELLTy n) = configELLTy n := by
  simp only [configELLTy, substTy, configBodyTy, tuple4Ty, substTy_finAffTy, substTy_symAffTy,
    liftTySubst]

/-- Syntactic representation of a `BinaryMachine` configuration in `ELL2` with capture list `caps`
and disjoint linear tape index chains `lIdxs` and `rIdxs`. -/
def encConfigCaps (n q : Nat) (hd : BinaryMachine.Symbol)
    (caps lIdxs rIdxs : List Nat) : ELLTerm :=
  .tlam (.lam (.lam (.lam
    (.letBang (.var 0) (.letBang (.var 1) (.letBang (.var 2)
      (.box caps (tuple4 (finAff n q) (encSymELL hd)
        (.lam (applyIdxChain 1 lIdxs (.var 0)))
        (.lam (applyIdxChain 1 rIdxs (.var 0)))))))))))

/-- Invariant tying a syntactic `encConfigCaps` term to a concrete `BinaryMachine.Config`. -/
structure ValidConfigState (n : Nat) (c : BinaryMachine.Config) (q : Nat)
    (hd : BinaryMachine.Symbol) (caps lIdxs rIdxs : List Nat) : Prop where
  -- State index equals `c.1`.
  q_eq : q = c.1
  -- State index is bounded by `n`.
  q_lt : q < n
  -- Head symbol equals `c.2.2.1`.
  hd_eq : hd = c.2.2.1
  -- Every capture index refers to `{0, 1, 2}`.
  caps_lt : ∀ k ∈ caps, k < 3
  -- Left and right tape index chains use disjoint linear slots.
  idxs_nodup : (lIdxs ++ rIdxs).Nodup
  -- Every tape index is in bounds of `caps`.
  idxs_lt : ∀ i ∈ lIdxs ++ rIdxs, i < caps.length
  -- Mapping `lIdxs` through `caps` recovers the left tape `c.2.1`.
  left_eq : lIdxs.map (fun i => capToSym (caps[i]?.getD 0)) = c.2.1
  -- Mapping `rIdxs` through `caps` recovers the right tape `c.2.2.2`.
  right_eq : rIdxs.map (fun i => capToSym (caps[i]?.getD 0)) = c.2.2.2

private theorem captureTyping_lt3 {T : ELLTy} :
    ∀ (caps : List Nat), (∀ k ∈ caps, k < 3) →
      CaptureTyping [T, T, T] caps (caps.map (fun _ => T))
  | [], _ => .nil
  | k :: ks, hk => by
      have hk3 : k < 3 := hk k List.mem_cons_self
      refine .cons ?_ (captureTyping_lt3 ks (fun j hj => hk j (List.mem_cons_of_mem k hj)))
      match k with
      | 0 | 1 | 2 => rfl
      | k + 3 => omega

private theorem list_map_some_getElem? {T : ELLTy} :
    ∀ (caps : List Nat) (i : Nat), i < caps.length →
      getElem? ((caps.map (fun _ => T)).map some) i = some (some T)
  | [], _, hi => by cases hi
  | _ :: _, 0, _ => rfl
  | _ :: ks, i + 1, hi => list_map_some_getElem? ks i (Nat.lt_of_succ_lt_succ hi)

/-- Typing derivation for the inner `.box` inside `encConfigCaps`. -/
theorem encConfigCaps_box_typed {n : Nat} {c : BinaryMachine.Config} {q : Nat}
    {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState n c q hd caps lIdxs rIdxs) {α : ELLTy} :
    let T := ELLTy.lolli α α
    HasType [T, T, T] [none, none, none] (.box caps (tuple4 (finAff n q) (encSymELL hd)
      (.lam (applyIdxChain 1 lIdxs (.var 0)))
      (.lam (applyIdxChain 1 rIdxs (.var 0))))) (.bang (configBodyTy n α)) := by
  let T := ELLTy.lolli α α
  refine @HasType.box _ _ caps (caps.map (fun _ => T)) _ _ (captureTyping_lt3 caps hv.caps_lt) ?_
  let Γ_box := (caps.map (fun _ => T)).map some
  have hmask : CtxSplit Γ_box (ctxMask (fun i => decide (i ∈ lIdxs)) Γ_box 0)
      (ctxMask (fun i => !decide (i ∈ lIdxs)) Γ_box 0) :=
    ctxSplit_mask (fun i => decide (i ∈ lIdxs)) Γ_box 0
  refine tuple4_typed (ctxSplit_emptyLeft Γ_box) (ctxSplit_emptyLeft Γ_box) hmask
    (finAff_typed hv.q_lt) (encSymELL_typed hd) (.lam ?_) (.lam ?_)
  · refine hasType_applyIdxChain_cons lIdxs _ (List.nodup_append.mp hv.idxs_nodup).1 ?_
    intro i hi
    have hil : i < caps.length := hv.idxs_lt i (List.mem_append_left rIdxs hi)
    exact ctxMask_getElem? (fun k => decide (k ∈ lIdxs)) Γ_box 0 i
      (by simpa using hi) (list_map_some_getElem? caps i hil)
  · refine hasType_applyIdxChain_cons rIdxs _ (List.nodup_append.mp hv.idxs_nodup).2.1 ?_
    intro i hi
    have hil : i < caps.length := hv.idxs_lt i (List.mem_append_right lIdxs hi)
    have hni : i ∉ lIdxs := fun hmem => (List.nodup_append.mp hv.idxs_nodup).2.2 i hmem i hi rfl
    exact ctxMask_getElem? (fun k => !decide (k ∈ lIdxs)) Γ_box 0 i
      (by simpa using hni) (list_map_some_getElem? caps i hil)

/-- Typing derivation for any valid `encConfigCaps` term. -/
theorem encConfigCaps_typed {n : Nat} {c : BinaryMachine.Config} {q : Nat}
    {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState n c q hd caps lIdxs rIdxs)
    {Δ : List ELLTy} {Γ : List (Option ELLTy)} :
    HasType Δ Γ (encConfigCaps n q hd caps lIdxs rIdxs) (configELLTy n) := by
  refine hasType_weaken_empty (Δ := Δ) (Γ := Γ) ?_
  refine .tlam (.lam (.lam (.lam (.letBang (.left (.right (.right .nil))) (.var rfl)
    (.letBang (.none (.left (.right .nil))) (.var rfl)
      (.letBang (.none (.none (.left .nil))) (.var rfl) (encConfigCaps_box_typed hv)))))))

/-- Compute `expandBangListAux` on a uniformly mapped renaming `ys.map f`. -/
theorem expandBangListAux_map_eq (θ : Nat → Sum Nat (List Nat × ELLTerm))
    (f g : Nat → Nat) (hθ : ∀ k, θ (f k) = .inl (g k)) :
    ∀ (off : Nat) (ys : List Nat),
      let r := expandBangListAux θ off (ys.map f)
      r.1 = ys.map g ∧
        r.2.1 = (List.range' off ys.length).map ELLTerm.var ∧
        r.2.2 = off + ys.length
  | off, [] => by simp only [List.map_nil, expandBangListAux, List.length_nil, List.range'_zero,
      Nat.add_zero, and_self]
  | off, y :: ys => by
      have ih := expandBangListAux_map_eq θ f g hθ (off + 1) ys
      rcases hr : expandBangListAux θ (off + 1) (ys.map f) with ⟨a, b, c⟩
      rw [hr] at ih
      dsimp only at ih
      simp only [List.map_cons, expandBangListAux, hθ y, hr, ih.1, ih.2.1, ih.2.2,
        List.length_cons, List.range'_succ, List.map_cons]
      exact ⟨trivial, trivial, by omega⟩

private theorem listToLinSubst_cons_succ' (a : ELLTerm) (bs : List ELLTerm) {k : Nat}
    (hk : k < bs.length) : listToLinSubst (a :: bs) (k + 1) = listToLinSubst bs k := by
  simp only [listToLinSubst, List.getElem?_cons_succ]
  cases h : bs[k]? with
  | none => exfalso; have := List.getElem?_eq_none_iff.mp h; omega
  | some _ => rfl

/-- Evaluate `listToLinSubst` on `List.range' off n` mapped to variables. -/
theorem listToLinSubst_range'_vars :
    ∀ (off n i : Nat), i < n →
      listToLinSubst ((List.range' off n).map ELLTerm.var) i = .var (off + i)
  | _, 0, _, hi => by cases hi
  | off, _ + 1, 0, _ => by simp [List.range'_succ, listToLinSubst]
  | off, n + 1, i + 1, hi => by
      simp only [List.range'_succ, List.map_cons]
      rw [listToLinSubst_cons_succ' _ _ (by simp; omega)]
      simpa only [show off + 1 + i = off + (i + 1) by omega] using
        listToLinSubst_range'_vars (off + 1) n i (Nat.lt_of_succ_lt_succ hi)

/-- Identity substitution lemma for `listToLinSubst ((List.range' 0 n).map .var)` on `LinScoped n t`. -/
theorem substLin_range'_vars_zero {t : ELLTerm} {n : Nat} (ht : LinScoped n t) :
    substLin (listToLinSubst ((List.range' 0 n).map ELLTerm.var)) t = t := by
  rw [substLin_congr_scoped ht (fun i hi => by
    simpa only [Nat.zero_add] using listToLinSubst_range'_vars 0 n i hi) (ρ₂ := .var), substLin_var]

/-- `BangSubstScoped` for a twice-lifted `substBang0Env`. -/
theorem bangSubstScoped_lift2_box0 (xs : List Nat) (b : ELLTerm)
    (hb : LinScoped xs.length b ∧ BoxScoped b) :
    BangSubstScoped (liftBangSubst (liftBangSubst (substBang0Env xs b))) := by
  refine BangSubstScoped.lift (BangSubstScoped.lift ?_)
  intro k xs' body hk
  cases k with
  | zero => cases hk; exact hb
  | succ _ => cases hk

/-- Evaluation of three composed exponential substitutions `(b0, b1, b2)` with shared captures `xs`. -/
theorem compBangSubst_three_eval (xs : List Nat) (b0 b1 b2 : ELLTerm)
    (hb1 : LinScoped xs.length b1) (hb2 : LinScoped xs.length b2) :
    let θ₁ := liftBangSubst (liftBangSubst (substBang0Env xs b2))
    let θ₂ := liftBangSubst (substBang0Env xs b1)
    let θ₃ := substBang0Env xs b0
    let θ := compBangSubst (compBangSubst θ₁ θ₂) θ₃
    θ 0 = .inr (xs, b0) ∧ θ 1 = .inr (xs, b1) ∧ θ 2 = .inr (xs, b2) := by
  dsimp only [compBangSubst, liftBangSubst, substBang0Env]
  refine ⟨rfl, ?_, ?_⟩
  · have h1 := expandBangListAux_map_eq (substBang0Env xs b0) (· + 1) id (fun _ => rfl) 0 xs
    rcases hr1 : expandBangListAux (substBang0Env xs b0) 0 (xs.map (· + 1)) with ⟨a1, σ1, c1⟩
    rw [hr1] at h1
    dsimp only at h1
    simp only [h1.1, List.map_id, h1.2.1]
    rw [substLin_range'_vars_zero hb1]
  · have hmap2 : (xs.map (· + 1)).map (· + 1) = xs.map (· + 2) := by
      simp only [List.map_map]; rfl
    rw [hmap2]
    have h2 := expandBangListAux_map_eq (liftBangSubst (substBang0Env xs b1))
      (· + 2) (· + 1) (fun _ => rfl) 0 xs
    rcases hr2 : expandBangListAux (liftBangSubst (substBang0Env xs b1)) 0 (xs.map (· + 2)) with
      ⟨a2, σ2, c2⟩
    rw [hr2] at h2
    dsimp only at h2
    simp only [h2.1, h2.2.1]
    rw [substLin_range'_vars_zero hb2]
    have h3 := expandBangListAux_map_eq (substBang0Env xs b0) (· + 1) id (fun _ => rfl) 0 xs
    rcases hr3 : expandBangListAux (substBang0Env xs b0) 0 (xs.map (· + 1)) with ⟨a3, σ3, c3⟩
    rw [hr3] at h3
    dsimp only at h3
    simp only [h3.1, List.map_id, h3.2.1]
    rw [substLin_range'_vars_zero hb2]

/-- Expand a capture list `caps` (`∀ k ∈ caps, k < 3`) under three uniform boxes `(xs, b0), (xs, b1), (xs, b2)`. -/
theorem expandBangListAux_threeBoxes (θ : Nat → Sum Nat (List Nat × ELLTerm))
    (xs : List Nat) (b0 b1 b2 : ELLTerm)
    (h0 : θ 0 = .inr (xs, b0)) (h1 : θ 1 = .inr (xs, b1)) (h2 : θ 2 = .inr (xs, b2)) :
    ∀ (off : Nat) (caps : List Nat), (∀ k ∈ caps, k < 3) →
      let r := expandBangListAux θ off caps
      r.1 = caps.flatMap (fun _ => xs) ∧
        r.2.1.length = caps.length ∧
        (∀ j, (hj : j < caps.length) →
          getElem? r.2.1 j = some (renLin (· + (off + xs.length * j))
            (match caps[j] with | 0 => b0 | 1 => b1 | _ => b2))) ∧
        r.2.2 = off + xs.length * caps.length
  | off, [], _ => by
      simp only [expandBangListAux, List.flatMap_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
      exact ⟨trivial, trivial, fun _ hj => absurd hj (Nat.not_lt_zero _), trivial⟩
  | off, k :: ks, hlt => by
      have ih := expandBangListAux_threeBoxes θ xs b0 b1 b2 h0 h1 h2 (off + xs.length) ks
        (fun m hm => hlt m (List.mem_cons_of_mem k hm))
      have hk : k < 3 := hlt k List.mem_cons_self
      have hθk : θ k = .inr (xs, match k with | 0 => b0 | 1 => b1 | _ => b2) := by
        cases k with
        | zero => exact h0
        | succ k1 =>
            cases k1 with
            | zero => exact h1
            | succ k2 =>
                cases k2 with
                | zero => exact h2
                | succ _ => omega
      rcases hr : expandBangListAux θ (off + xs.length) ks with ⟨a, σ, c⟩
      rw [hr] at ih
      dsimp only at ih
      simp only [expandBangListAux, hθk, hr, List.flatMap_cons, List.length_cons, ih.1, ih.2.1,
        ih.2.2.2]
      refine ⟨trivial, trivial, ?_, by ring⟩
      intro j hj
      cases j with
      | zero =>
          simp only [List.getElem?_cons_zero, Nat.mul_zero, Nat.add_zero]
          cases k with
          | zero => rfl
          | succ k1 => cases k1 with | zero => rfl | succ k2 => cases k2 with | zero => rfl | succ _ => omega
      | succ j' =>
          simp only [List.getElem?_cons_succ, List.getElem_cons_succ]
          have hj' := ih.2.2.1 j' (Nat.lt_of_succ_lt_succ hj)
          rw [show off + xs.length * (j' + 1) = off + xs.length + xs.length * j' by ring]
          exact hj'

/-- Index lookup on `listToLinSubst σ` for `i < σ.length`. -/
theorem listToLinSubst_getElem? : ∀ (σ : List ELLTerm) (i : Nat),
    i < σ.length → listToLinSubst σ i = (getElem? σ i).getD (.var i)
  | [], i, hi => by cases hi
  | _ :: _, 0, _ => rfl
  | t :: ts, i + 1, hi => by
      have hi' : i < ts.length := Nat.lt_of_succ_lt_succ hi
      rw [listToLinSubst_cons_succ' t ts hi', listToLinSubst_getElem? ts i hi']
      cases h : ts[i]? with
      | none => exfalso; exact (List.getElem?_eq_none_iff.mp h).not_gt hi'
      | some val =>
          have h2 : getElem? (t :: ts) (i + 1) = some val := h
          rw [h2]; rfl

/-- Composition of two `BangSubstScoped` substitutions remains `BangSubstScoped`. -/
theorem bangSubstScoped_comp {θ₁ θ₂ : Nat → Sum Nat (List Nat × ELLTerm)}
    (h1 : BangSubstScoped θ₁) (h2 : BangSubstScoped θ₂) :
    BangSubstScoped (compBangSubst θ₁ θ₂) := by
  intro k xs body hk
  simp only [compBangSubst] at hk
  cases hθ : θ₁ k with
  | inl y => rw [hθ] at hk; exact h2 y xs body hk
  | inr p =>
      rcases p with ⟨xs1, b1⟩
      rw [hθ] at hk
      dsimp only at hk
      have hlen := expandBangListAux_lengths θ₂ 0 xs1
      have hsc := expandBangListAux_scoped h2 0 xs1
      rcases hr : expandBangListAux θ₂ 0 xs1 with ⟨xs', σ, nxt⟩
      rw [hr] at hk hlen hsc
      dsimp only at hlen hsc
      injection hk with hp; injection hp with hxs hb
      subst hxs; subst hb
      obtain ⟨hb1_lin, hb1_box⟩ := h1 k xs1 b1 hθ
      refine ⟨substLin_linScoped (fun i hi => by
          simpa only [hlen.2, Nat.zero_add] using (hsc i hi).1) hb1_lin, ?_⟩
      refine substLin_boxScoped (fun i => ?_) hb1_box
      by_cases hi : i < xs1.length
      · exact (hsc i hi).2
      · simp only [listToLinSubst]; rw [List.getElem?_eq_none (by rw [hlen.1]; omega)]; exact trivial

/-- Unbox three identically sized boxes `(b0, b1, b2)` into `encConfigCaps`. -/
theorem encConfigCaps_apply_boxes {n q : Nat} {c : BinaryMachine.Config}
    {hd : BinaryMachine.Symbol} {caps lIdxs rIdxs : List Nat}
    (hv : ValidConfigState n c q hd caps lIdxs rIdxs)
    (xs : List Nat) (b0 b1 b2 : ELLTerm)
    (hb0 : LinScoped xs.length b0 ∧ BoxScoped b0)
    (hb1 : LinScoped xs.length b1 ∧ BoxScoped b1)
    (hb2 : LinScoped xs.length b2 ∧ BoxScoped b2) :
    ELLSteps
      (.app (.app (.app (.tapp (encConfigCaps n q hd caps lIdxs rIdxs))
        (.box xs b0)) (.box xs b1)) (.box xs b2))
      (.box (caps.flatMap (fun _ => xs))
        (tuple4 (finAff n q) (encSymELL hd)
          (.lam (applyTermChain (lIdxs.map fun i => renLin (· + 1) (renLin (· + xs.length * i)
            (match caps[i]?.getD 0 with | 0 => b0 | 1 => b1 | _ => b2))) (.var 0)))
          (.lam (applyTermChain (rIdxs.map fun i => renLin (· + 1) (renLin (· + xs.length * i)
            (match caps[i]?.getD 0 with | 0 => b0 | 1 => b1 | _ => b2))) (.var 0))))) := by
  let box0 := ELLTerm.box xs b0
  let box1 := ELLTerm.box xs b1
  let box2 := ELLTerm.box xs b2
  have hbx0 : BoxScoped box0 := ⟨hb0.1, hb0.2⟩
  have hbx1 : BoxScoped box1 := ⟨hb1.1, hb1.2⟩
  let innerBox := ELLTerm.box caps (tuple4 (finAff n q) (encSymELL hd)
    (.lam (applyIdxChain 1 lIdxs (.var 0))) (.lam (applyIdxChain 1 rIdxs (.var 0))))
  have h_app3 : ELLSteps
      (.app (.app (.app (.tapp (encConfigCaps n q hd caps lIdxs rIdxs)) box0) box1) box2)
      (.letBang box2 (.letBang (renBang (· + 1) box1)
        (.letBang (renBang (· + 1) (renBang (· + 1) box0)) innerBox))) := by
    unfold encConfigCaps
    refine (ellSteps_appL (ellSteps_appL (ellSteps_appL (ellSteps_tapp_tlam (Star.refl _))))).trans ?_
    refine (ellSteps_appL (ellSteps_appL (ellSteps_app_lam (Star.refl _)))).trans ?_
    dsimp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env]
    refine (ellSteps_appL (ellSteps_app_lam (Star.refl _))).trans ?_
    dsimp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env, renLin]
    refine ellSteps_app_lam ?_
    dsimp only [substLin0, substLin, liftLinSubst, shiftBangLinSubst, substLin0Env, renLin]
    exact Star.refl _
  refine h_app3.trans ?_
  let θ₁ := liftBangSubst (liftBangSubst (substBang0Env xs b2))
  let θ₂ := liftBangSubst (substBang0Env xs b1)
  let θ₃ := substBang0Env xs b0
  have hid2 : (fun k => substBang0Env xs b2 (k + 1)) = Sum.inl := rfl
  have hid1 : (fun k => substBang0Env xs b1 (k + 1)) = Sum.inl := rfl
  refine ellSteps_letBang_box ?_
  dsimp only [substBang0, substBangPar]
  rw [substBangPar_renBang (· + 1) (substBang0Env xs b2) box1, hid2, substBangPar_inl hbx1]
  have h_sh0 : substBangPar (liftBangSubst (substBang0Env xs b2)) (renBang (· + 1) (renBang (· + 1) box0)) =
      renBang (· + 1) box0 := by
    rw [substBangPar_renBang]
    have hrb := renBang_substBangPar (substBang0Env xs b2) (· + 1) (renBang (· + 1) box0)
    rw [substBangPar_renBang, hid2, substBangPar_inl hbx0] at hrb
    exact hrb.symm
  rw [h_sh0]
  refine ellSteps_letBang_box ?_
  dsimp only [substBang0, substBangPar]
  rw [substBangPar_renBang (· + 1) (substBang0Env xs b1) box0, hid1, substBangPar_inl hbx0]
  refine ellSteps_letBang_box ?_
  dsimp only [substBang0]
  have hbsc1 : BangSubstScoped θ₁ := bangSubstScoped_lift2_box0 xs b2 ⟨hb2.1, hb2.2⟩
  have hbsc2 : BangSubstScoped θ₂ := BangSubstScoped.lift (fun k _ _ hk => by
    cases k with | zero => cases hk; exact hb1 | succ _ => cases hk)
  have hbsc12 : BangSubstScoped (compBangSubst θ₁ θ₂) := bangSubstScoped_comp hbsc1 hbsc2
  have h_ib : BoxScoped innerBox :=
    (hasType_scoped (encConfigCaps_box_typed hv (α := .tvar 0))).2
  rw [substBangPar_substBangPar hbsc1 h_ib, substBangPar_substBangPar hbsc12 h_ib]
  have hev := compBangSubst_three_eval xs b0 b1 b2 hb1.1 hb2.1
  have hexp := expandBangListAux_threeBoxes (compBangSubst (compBangSubst θ₁ θ₂) θ₃) xs b0 b1 b2
    hev.1 hev.2.1 hev.2.2 0 caps hv.caps_lt
  dsimp only [innerBox, substBangPar]
  rcases hr : expandBangListAux (compBangSubst (compBangSubst θ₁ θ₂) θ₃) 0 caps with ⟨zs, σ, nxt⟩
  rw [hr] at hexp
  dsimp only at hexp
  rw [hexp.1]
  have hfin : LinScoped 0 (finAff n q) :=
    (hasType_scoped (finAff_typed hv.q_lt : HasType [] [] (finAff n q) _)).1
  have hsym : LinScoped 0 (encSymELL hd) :=
    (hasType_scoped (encSymELL_typed hd : HasType [] [] (encSymELL hd) _)).1
  simp only [tuple4, substLin, substLin_zero hfin, substLin_zero hsym, substLin_applyIdxChain,
    liftLinSubst]
  have hmap_congr : ∀ (idxs : List Nat), (∀ i ∈ idxs, i < caps.length) →
      idxs.map (fun i => renLin (· + 1) (listToLinSubst σ i)) =
      idxs.map (fun i => renLin (· + 1) (renLin (· + xs.length * i)
        (match caps[i]?.getD 0 with | 0 => b0 | 1 => b1 | _ => b2))) := by
    intro idxs hmem
    apply List.map_congr_left
    intro i hi_mem
    have hi : i < caps.length := hmem i hi_mem
    rw [listToLinSubst_getElem? σ i (by omega), hexp.2.2.1 i hi]
    simp only [Option.getD_some, Nat.zero_add, List.getElem?_eq_getElem hi]
  rw [hmap_congr lIdxs (fun i hi => hv.idxs_lt i (List.mem_append_left rIdxs hi)),
    hmap_congr rIdxs (fun i hi => hv.idxs_lt i (List.mem_append_right lIdxs hi))]
  exact Star.refl _

/-- Compute the remaining tail indices after popping the front symbol of `(idxs, syms)` using multiplier `3`. -/
def tapeTailIdxs : List Nat → List BinaryMachine.Symbol → List Nat
  | i0 :: i1 :: is, _ :: s1 :: ss => (3 * i0 + symCap s1) :: tapeTailIdxs (i1 :: is) (s1 :: ss)
  | _, _ => []

/-- Membership decomposition for `tapeTailIdxs idxs syms`: every entry has form `3 * i + c`. -/
theorem tapeTailIdxs_mem :
    ∀ (idxs : List Nat) (syms : List BinaryMachine.Symbol) {x : Nat},
      x ∈ tapeTailIdxs idxs syms → ∃ i ∈ idxs, ∃ c < 3, x = 3 * i + c
  | [], _, _, hx => by cases hx
  | [_], _, _, hx => by cases hx
  | _ :: _ :: _, [], _, hx => by cases hx
  | _ :: _ :: _, [_], _, hx => by cases hx
  | i0 :: i1 :: is, _ :: s1 :: ss, x, hx => by
      simp only [tapeTailIdxs, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact ⟨i0, List.mem_cons_self, symCap s1, symCap_lt s1, rfl⟩
      · obtain ⟨i, hi, c, hc, hxeq⟩ := tapeTailIdxs_mem (i1 :: is) (s1 :: ss) hrest
        exact ⟨i, List.mem_cons_of_mem i0 hi, c, hc, hxeq⟩

/-- `tapeTailIdxs` preserves `Nodup` from `idxs`. -/
theorem tapeTailIdxs_nodup :
    ∀ (idxs : List Nat) (syms : List BinaryMachine.Symbol),
      idxs.Nodup → (tapeTailIdxs idxs syms).Nodup
  | [], _, _ => .nil
  | [_], _, _ => .nil
  | _ :: _ :: _, [], _ => .nil
  | _ :: _ :: _, [_], _ => .nil
  | i0 :: i1 :: is, _ :: s1 :: ss, hnd => by
      have hnd1 := (List.nodup_cons.mp hnd)
      refine List.nodup_cons.mpr ⟨?_, tapeTailIdxs_nodup (i1 :: is) (s1 :: ss) hnd1.2⟩
      intro hmem
      obtain ⟨i, hi, c, hc, heq⟩ := tapeTailIdxs_mem (i1 :: is) (s1 :: ss) hmem
      have hi0 : i = i0 := by have := symCap_lt s1; omega
      exact hnd1.1 (hi0 ▸ hi)

/-- Indexing into `caps.flatMap (fun _ => [0, 1, 2])` at `3 * i + c` returns `some c`. -/
theorem flatMap_012_getElem? :
    ∀ (caps : List Nat) (i c : Nat), i < caps.length → c < 3 →
      getElem? (caps.flatMap (fun _ => [0, 1, 2])) (3 * i + c) = some c
  | [], _, _, hi, _ => by cases hi
  | _ :: ks, 0, c, _, hc => by
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add]
      match c with | 0 | 1 | 2 => rfl | c + 3 => omega
  | _ :: ks, i + 1, c, hi, hc => by
      simp only [List.flatMap_cons, List.cons_append,
        show 3 * (i + 1) + c = 3 * i + c + 3 by omega, List.getElem?_cons_succ]
      exact flatMap_012_getElem? ks i c (Nat.lt_of_succ_lt_succ hi) hc

/-- Mapping `tapeTailIdxs` through the expanded `caps` list recovers `syms.tail`. -/
theorem tapeTailIdxs_map_caps :
    ∀ (caps idxs : List Nat) (syms : List BinaryMachine.Symbol),
      idxs.map (fun i => capToSym (caps[i]?.getD 0)) = syms →
      (∀ k ∈ caps, k < 3) →
      (∀ i ∈ idxs, i < caps.length) →
      (tapeTailIdxs idxs syms).map (fun x =>
        capToSym ((getElem? (caps.flatMap (fun _ => [0, 1, 2])) x).getD 0)) = syms.tail
  | _, [], [], _, _, _ => rfl
  | _, [_], [_], _, _, _ => rfl
  | _, _ :: _, [], h, _, _ => by cases h
  | _, [], _ :: _, h, _, _ => by cases h
  | _, [_], _ :: _ :: _, h, _, _ => by simp at h
  | _, _ :: _ :: _, [_], h, _, _ => by simp at h
  | caps, i0 :: i1 :: is, s0 :: s1 :: ss, hmap, hlt3, hlt => by
      have hi0 : i0 < caps.length := hlt i0 List.mem_cons_self
      have htl_map : (i1 :: is).map (fun i => capToSym (caps[i]?.getD 0)) = s1 :: ss := by
        simpa using (List.cons.inj hmap).2
      have ih := tapeTailIdxs_map_caps caps (i1 :: is) (s1 :: ss) htl_map hlt3
        (fun i hi => hlt i (List.mem_cons_of_mem i0 hi))
      simp only [tapeTailIdxs, List.map_cons, List.tail_cons]
      rw [flatMap_012_getElem? caps i0 (symCap s1) hi0 (symCap_lt s1)]
      simp only [Option.getD_some, capToSym_symCap]
      exact congrArg (s1 :: ·) ih

/-- Evaluating a tape chain of `fStepLam` transformers on `tapeStepInit` pops the front symbol
and records its remaining tail indices. -/
theorem applyTermChain_fStep_reduces :
    ∀ (caps idxs : List Nat) (syms : List BinaryMachine.Symbol),
      idxs.map (fun i => capToSym (caps[i]?.getD 0)) = syms →
      (∀ k ∈ caps, k < 3) →
      (∀ i ∈ idxs, i < caps.length) →
      ELLSteps
        (applyTermChain (idxs.map fun i =>
          .app (.app (.app (fStepLam (capToSym (caps[i]?.getD 0))) (.var (3 * i)))
            (.var (3 * i + 1))) (.var (3 * i + 2))) tapeStepInit)
        (match syms with
        | [] => tapeStepInit
        | s :: _ => tuple3 ttAff (encSymELL s) (.lam (applyIdxChain 1 (tapeTailIdxs idxs syms) (.var 0))))
  | _, [], [], _, _, _ => Star.refl _
  | _, _ :: _, [], h, _, _ => by cases h
  | _, [], _ :: _, h, _, _ => by cases h
  | caps, [i0], [s0], hmap, _, _ => by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
      simp only [applyTermChain, List.map_cons, List.map_nil, hmap, tapeTailIdxs]
      exact fStepLam_reduces_empty s0 (.var (3 * i0)) (.var (3 * i0 + 1)) (.var (3 * i0 + 2))
  | caps, i0 :: i1 :: is, s0 :: s1 :: ss, hmap, hlt3, hlt => by
      have hi0 : i0 < caps.length := hlt i0 List.mem_cons_self
      have hinj := List.cons.inj hmap
      have hs0 : capToSym (caps[i0]?.getD 0) = s0 := hinj.1
      have ih := applyTermChain_fStep_reduces caps (i1 :: is) (s1 :: ss) hinj.2 hlt3
        (fun i hi => hlt i (List.mem_cons_of_mem i0 hi))
      simp only [List.map_cons, applyTermChain, hs0] at ih ⊢
      refine (ellSteps_appR ih).trans ?_
      have hr := fStepLam_reduces_nonempty s0 s1 (3 * i0) (3 * i0 + 1) (3 * i0 + 2)
        (tapeTailIdxs (i1 :: is) (s1 :: ss))
      rcases s1 with _ | (_ | _) <;> exact hr




