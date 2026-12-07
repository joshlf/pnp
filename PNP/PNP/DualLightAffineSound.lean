/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.DualLightAffineSoundImp

/-!
# Dual Light Affine Logic (`DLAL`): Polynomial-Time Soundness

This module completes the `DLAL → FP` polynomial-time soundness direction (Baillot & Terui,
*LICS 2004* / *Information & Computation* 207(1):41–62, 2009):

1. **Depth-`0` Leftmost-Outermost Redex Scanner & Stepper (`scan0TokW`, `step0aTokW`, `step0bTokW`):**
   A shared `CorePolyTimeFn` 1-bit active/sealed stack traversal unifying Phase 0a
   (`betaLin`/`betaImp`/`betaForall`) and Phase 0b (`betaParaPara`) while leaving depth-`1` modal
   box subtrees untouched.
2. **Stratified Box Normalizer, Input Initializer, & Decoder (`normAtDepthTokCapW`,
   `encInitTermDLALW`, `decodeWordTokW`):**
   Realizes `normAtDepthTerm`, `.appLin P (paraWordDLAL d_in w)`, and `decodeDLALWord` in
   `CorePolyTimeFn` over length-capped preorder token streams, yielding
   `inDLALComputable_to_corePolyTimeFn` and `dlal_computable_implies_bm_polytime`.
-/

set_option autoImplicit false

namespace PNP.DualLightAffineLogic

open PNP.HeytingRefutationLattice PNP.HeytingFPBinaryBridge

local syntax "sdec" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| sdec $[$loc]?) => `(tactic| simp only [
      fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, List.isEmpty_cons, List.isEmpty_nil,
      Bool.false_eq_true, Bool.true_or, Bool.or_true, Bool.or_self, Bool.false_or, Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.and_self, beq_self_eq_true, List.length_cons, List.length_nil,
      List.length_replicate, List.nil_append, List.append_nil, SkelTok.tag, ↓reduceIte,
      List.headD_cons, List.tail_cons] $[$loc]?)
  | `(tactic| sdec [$xs,*] $[$loc]?) => `(tactic| simp only [
      $xs,*, fstWord_pairWord, sndWord_pairWord, pairWord_isEmpty_eq_false, List.isEmpty_cons, List.isEmpty_nil,
      Bool.false_eq_true, Bool.true_or, Bool.or_true, Bool.or_self, Bool.false_or, Bool.not_false, Bool.not_true,
      Bool.and_false, Bool.false_and, Bool.and_self, beq_self_eq_true, List.length_cons, List.length_nil,
      List.length_replicate, List.nil_append, List.append_nil, SkelTok.tag, ↓reduceIte,
      List.headD_cons, List.tail_cons] $[$loc]?)

private theorem congrArg2 {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  ha ▸ hb ▸ rfl

private theorem encTokList_singleton (t : SkelTok) : encTokList [t] = pairWord (encTok t) [] :=
  encTokList_cons_eq t []

private theorem toSkelToks_cons (s : DLALSkel) :
    ∃ tk rest, toSkelToks s = tk :: rest ∧ tk = match s with
      | .var i => .var i
      | .lamLin _ => .lamLin
      | .appLin _ _ => .appLin
      | .lamImp _ => .lamImp
      | .appImp _ none _ => .appImpNone
      | .appImp _ (some k) _ => .appImpSome k
      | .para args _ => .para args.length
      | .tLam _ => .tLam
      | .tApp _ => .tApp := by
  cases s with
  | appImp _ s _ => cases s <;> exact ⟨_, _, rfl, rfl⟩
  | _ => exact ⟨_, _, rfl, rfl⟩

private theorem toSkelToks_ne_nil (s : DLALSkel) : toSkelToks s ≠ [] := by
  cases s with
  | appImp _ s _ => cases s <;> simp [toSkelToks]
  | _ => simp [toSkelToks]

private theorem toSkelToks_head_cons (s : DLALSkel) (suf : List SkelTok) :
    ∃ t1 xs, toSkelToks s ++ suf = t1 :: xs := by
  obtain ⟨t1, rest, h, _⟩ := toSkelToks_cons s
  exact ⟨t1, rest ++ suf, by rw [h, List.cons_append]⟩

/-! ## Section 1: Context-Bounded Token Length & Depth-`0` Preorder Scanner (`scan0TokW`) -/

private theorem encTok_length (tk : SkelTok) : (encTok tk).length = 4 + tk.payload := by
  have h4 : (encTag4 tk.tag).length = 4 := by
    match tk.tag with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | _ + 10 => rfl
  simp only [encTok, encNat, List.length_append, h4, List.length_replicate]

private theorem payload_le_of_eraseTy_local :
    (∀ t : DLALTerm, ∀ tk ∈ toSkelToks (eraseTy t), tk.payload ≤ maxIdxSkel (eraseTy t) + fullSize t) ∧
    (∀ as : List (Sum Nat DLALTerm), ∀ tk ∈ toSkelToksArgs (eraseTyArgs as),
      tk.payload ≤ maxIdxSkelArgs (eraseTyArgs as) + fullSizeArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i tk htk; simp only [eraseTy, toSkelToks, List.mem_singleton] at htk
    subst htk; simp [SkelTok.payload, eraseTy, maxIdxSkel]
  · intro _ _ ih tk htk; simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem; · exact Nat.zero_le _
    have := ih tk hmem; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro _ _ ihf iha tk htk; simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem; · exact Nat.zero_le _
    rcases List.mem_append.mp hmem with hf | ha <;>
      [have := ihf tk hf; have := iha tk ha] <;> simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢ <;> omega
  · intro _ _ ih tk htk; simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem; · exact Nat.zero_le _
    have := ih tk hmem; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro _ s _ ihf iha tk htk
    cases s with
    | none =>
        simp only [eraseTy, toSkelToks, List.mem_cons] at htk
        rcases htk with rfl | hmem; · exact Nat.zero_le _
        rcases List.mem_append.mp hmem with hf | ha <;>
          [have := ihf tk hf; have := iha tk ha] <;> simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢ <;> omega
    | some _ =>
        simp only [eraseTy, toSkelToks, List.mem_cons] at htk
        rcases htk with rfl | hmem
        · simp [SkelTok.payload, eraseTy, maxIdxSkel]; omega
        · rcases List.mem_append.mp hmem with hf | ha <;>
            [have := ihf tk hf; have := iha tk ha] <;> simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢ <;> omega
  · intro args _ ihas ihb tk htk; simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem
    · have hlen : (eraseTyArgs args).length ≤ fullSizeArgs args := by
        rw [eraseTyArgs_length]; clear ihas ihb
        induction args with
        | nil => exact Nat.zero_le _
        | cons x _ ihx =>
            cases x with
            | inl _ => simp [fullSizeArgs]; omega
            | inr u => have := fullSize_pos u; simp [fullSizeArgs]; omega
      simp only [SkelTok.payload, eraseTy, maxIdxSkel, fullSize]; omega
    · rcases List.mem_append.mp hmem with has | hb <;>
        [have := ihas tk has; have := ihb tk hb] <;> simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢ <;> omega
  · intro _ ih tk htk; simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem; · exact Nat.zero_le _
    have := ih tk hmem; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro _ _ ih tk htk; simp only [eraseTy, toSkelToks, List.mem_cons] at htk
    rcases htk with rfl | hmem; · exact Nat.zero_le _
    have := ih tk hmem; simp only [eraseTy, maxIdxSkel, fullSize] at this ⊢; omega
  · intro tk htk; cases htk
  · intro _ _ ihas tk htk; simp only [eraseTyArgs, toSkelToksArgs, List.mem_cons] at htk
    rcases htk with rfl | has
    · simp [SkelTok.payload, eraseTyArgs, maxIdxSkelArgs]; omega
    · have := ihas tk has; simp only [eraseTyArgs, maxIdxSkelArgs, fullSizeArgs] at this ⊢; omega
  · intro _ _ ihu ihas tk htk; simp only [eraseTyArgs, toSkelToksArgs, List.mem_cons] at htk
    rcases htk with rfl | hmem; · exact Nat.zero_le _
    rcases List.mem_append.mp hmem with hu | has <;>
      [have := ihu tk hu; have := ihas tk has] <;>
      simp only [eraseTyArgs, maxIdxSkelArgs, fullSizeArgs] at this ⊢ <;> omega

private theorem skelSize_eraseTy_le_local :
    (∀ t : DLALTerm, skelSize (eraseTy t) + 1 ≤ 2 * fullSize t) ∧
    (∀ as : List (Sum Nat DLALTerm), skelSizeArgs (eraseTyArgs as) ≤ 2 * fullSizeArgs as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [eraseTy, eraseTyArgs, skelSize, skelSizeArgs, fullSize, fullSizeArgs] at * <;> omega

/-- Context-parameterized bit-length bound for `encTokList (toSkelToks (eraseTy t))`. -/
theorem encTokList_toSkelToks_length_le_ctx {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) :
    (encTokList (toSkelToks (eraseTy t))).length ≤ 22 * (Γ.length + Δ.length + fullSize t + 1) ^ 2 := by
  let M := Γ.length + Δ.length + fullSize t
  have hmax := hasDLALType_maxIdxSkel_le ht
  have hsz := skelSize_eraseTy_le_local.1 t
  have hlen : (toSkelToks (eraseTy t)).length ≤ 2 * M := by
    rw [toSkelToks_length_all.1]; exact Nat.le_trans (Nat.le_succ _) (by omega)
  have hpay : ∀ tk ∈ toSkelToks (eraseTy t), tk.payload ≤ 2 * M := fun tk htk => by
    have := payload_le_of_eraseTy_local.1 t tk htk; omega
  suffices hgen : ∀ ts : List SkelTok, (∀ tk ∈ ts, tk.payload ≤ 2 * M) →
      (encTokList ts).length ≤ ts.length * (4 * M + 9) by
    have h1 := hgen _ hpay
    have h2 := Nat.mul_le_mul hlen (Nat.le_refl (4 * M + 9))
    have h3 : 2 * M * (4 * M + 9) ≤ 22 * (M + 1) ^ 2 := by
      dsimp only [M]; rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; nlinarith
    exact Nat.le_trans (Nat.le_trans h1 h2) h3
  intro ts; induction ts with
  | nil => intro _; exact Nat.zero_le _
  | cons tk rest ih =>
      intro hpk
      have htk := hpk tk List.mem_cons_self
      have hrt := ih fun x hx => hpk x (List.mem_cons_of_mem _ hx)
      have hlen_tk : (encTok tk).length ≤ 2 * M + 4 := by rw [encTok_length]; omega
      simp only [encTokList_cons_eq, pairWord_length, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]; omega

private def pushOnesW (m stk : Word) : Word :=
  Nat.iterate (fun s => true :: s) m.length stk

private theorem pushOnesW_eq (m stk : Word) :
    pushOnesW m stk = List.replicate m.length true ++ stk := by
  unfold pushOnesW
  induction m.length with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, List.replicate_succ, List.cons_append]

private theorem core_pushOnesW {fm fstk : Word → Word}
    (hm : CorePolyTimeFn fm) (hstk : CorePolyTimeFn fstk) :
    CorePolyTimeFn (fun x => pushOnesW (fm x) (fstk x)) := by
  let step : Word → Word → Word := fun acc _ =>
    let rem := fstWord acc; let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (true :: out)
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of (core_fst_of core_fst)) core_fst
      (core_pair (core_tailW_of (core_fst_of core_fst)) (core_consBit_of (core_snd_of core_fst) true))).of_eq
      fun _ => rfl
  have hbase : CorePolyTimeFn (fun u => pushOnesW (fstWord u) (sndWord u)) := by
    have hloop := core_iter_env core_fst (core_pair core_fst core_snd) hstep
      (fun u acc => ∃ rem out, acc = pairWord rem out ∧
        rem.length + out.length = (fstWord u).length + (sndWord u).length)
      3 1 (fun u => ⟨fstWord u, sndWord u, rfl, rfl⟩)
      (fun u acc ⟨rem, out, hacc, hlen⟩ => by
        subst hacc; have hfs := pairWord_decomp_le u
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        unfold step; cases rem with
        | nil => exact ⟨[], out, by sdec, hlen⟩
        | cons _ rs => exact ⟨rs, true :: out, by sdec, by simp only [List.length_cons] at hlen ⊢; omega⟩)
    exact (core_snd_of hloop).of_eq fun u => by
      dsimp only [pushOnesW]
      have hgen : ∀ (k : Nat) (rem acc : Word), rem.length = k →
          sndWord (Nat.iterate (fun a => step a u) k (pairWord rem acc)) =
            Nat.iterate (fun s => true :: s) k acc := by
        intro k; induction k with
        | zero => intro _ _ _; sdec [Function.iterate_zero, id_eq]
        | succ k ih =>
            intro rem acc hr; cases rem with
            | nil => cases hr
            | cons _ rs =>
                rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
                sdec [step]; exact ih rs _ (Nat.succ.inj hr)
      exact hgen _ (fstWord u) (sndWord u) rfl
  exact (core_comp hbase (core_pair hm hstk)).of_eq fun _ => by sdec

private def pushChild0StkW (tok stk : Word) : Word :=
  let tg := take4W tok
  if (tg == encTag4 0) || (tg == encTag4 7) then stk
  else if tg == encTag4 2 then true :: true :: stk
  else if (tg == encTag4 4) || (tg == encTag4 5) then true :: false :: stk
  else if tg == encTag4 6 then pushOnesW (drop4W tok) (false :: stk)
  else true :: stk

private theorem pushChild0StkW_len_le (tok stk : Word) :
    (pushChild0StkW tok stk).length ≤ stk.length + tok.length + 1 := by
  have hd4 := drop4W_length_le tok
  unfold pushChild0StkW; dsimp only
  split_ifs with h07 h2 h45 h6
  · omega
  · have hlen2 : 2 ≤ tok.length := by
      rcases tok with _ | ⟨_, _ | ⟨_, _⟩⟩
      · cases h2
      · rename_i b0; cases b0 <;> cases h2
      · simp only [List.length_cons]; omega
    simp only [List.length_cons]; omega
  · have hlen3 : 3 ≤ tok.length := by
      rcases tok with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      · cases h45
      · rename_i b0; cases b0 <;> cases h45
      · rename_i b0 b1; cases b0 <;> cases b1 <;> cases h45
      · simp only [List.length_cons]; omega
    simp only [List.length_cons]; omega
  · simp only [pushOnesW_eq, List.length_append, List.length_replicate, List.length_cons]; omega
  · simp only [List.length_cons]; omega

private theorem core_pushChild0StkW {ftok fstk : Word → Word}
    (htok : CorePolyTimeFn ftok) (hstk : CorePolyTimeFn fstk) :
    CorePolyTimeFn (fun x => pushChild0StkW (ftok x) (fstk x)) :=
  (core_iteBool (core_orBool (core_tagEq htok 0) (core_tagEq htok 7)) hstk
    (core_iteBool (core_tagEq htok 2) (core_consBit_of (core_consBit_of hstk true) true)
      (core_iteBool (core_orBool (core_tagEq htok 4) (core_tagEq htok 5))
        (core_consBit_of (core_consBit_of hstk false) true)
        (core_iteBool (core_tagEq htok 6)
          (core_pushOnesW (core_drop4_of htok) (core_consBit_of hstk false))
          (core_consBit_of hstk true))))).of_eq fun _ => rfl

private theorem pushChild0StkW_encTok (tok : SkelTok) (stk : List Bool) :
    pushChild0StkW (encTok tok) stk = match tok with
      | .var _ | .argInl _ => stk
      | .appLin => true :: true :: stk
      | .appImpNone | .appImpSome _ => true :: false :: stk
      | .para n => List.replicate n true ++ (false :: stk)
      | _ => true :: stk := by
  cases tok <;>
    simp only [pushChild0StkW, take4W_encTok, drop4W_encTok, SkelTok.tag, SkelTok.payload, encTag4,
      tok_beq_simps, Bool.or_false, Bool.or_true, Bool.and_self, Bool.and_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, pushOnesW_eq, encNat,
      List.length_replicate]

private theorem pushChild0StkW_encTok_simp (tok : SkelTok) (stk : List Bool) :
    pushChild0StkW (encTok tok) stk =
      match tok with
      | .var _ => stk
      | .lamLin => true :: stk
      | .appLin => true :: true :: stk
      | .lamImp => true :: stk
      | .appImpNone => true :: false :: stk
      | .appImpSome _ => true :: false :: stk
      | .para n => List.replicate n true ++ (false :: stk)
      | .argInl _ => stk
      | .argInr => true :: stk
      | .tLam => true :: stk
      | .tApp => true :: stk := by
  rw [pushChild0StkW_encTok]; cases tok <;> rfl

private def scan0TokStepW (contractHeadW : Word → Word) (acc : Word) : Word :=
  let dn := fstWord acc
  let stk := fstWord (sndWord acc)
  let rp := fstWord (sndWord (sndWord acc))
  let rm := sndWord (sndWord (sndWord acc))
  if !dn.isEmpty || stk.isEmpty || rm.isEmpty then acc
  else if !(stk.headD false) then
    let sp := splitSubtreeW rm
    pairWord [] (pairWord stk.tail (pairWord (revAppendW (fstWord sp) rp) (sndWord sp)))
  else
    let ch := contractHeadW rm
    if (fstWord ch).headD false then
      pairWord [true] (pairWord [] (pairWord rp (sndWord ch)))
    else
      let tok := fstWord rm
      let rm' := sndWord rm
      pairWord [] (pairWord (pushChild0StkW tok stk.tail) (pairWord (pairWord tok rp) rm'))

/-- Generic depth-`0` leftmost-outermost scanner parameterized by a root contractor `contractHeadW`. -/
def scan0TokW (contractHeadW : Word → Word) (ts : Word) : Word :=
  let res := Nat.iterate (scan0TokStepW contractHeadW) ts.length
    (pairWord [] (pairWord [true] (pairWord [] ts)))
  revAppendW (fstWord (sndWord (sndWord res))) (sndWord (sndWord (sndWord res)))

private theorem core_scan0TokW {contractHeadW : Word → Word} (hch : CorePolyTimeFn contractHeadW) :
    CorePolyTimeFn (scan0TokW contractHeadW) := by
  rcases hch with ⟨wch⟩
  have hacc := core_fst
  have hdn := core_fst_of hacc
  have hstk := core_fst_of (core_snd_of hacc)
  have hrp := core_fst_of (core_snd_of (core_snd_of hacc))
  have hrm := core_snd_of (core_snd_of (core_snd_of hacc))
  have hsp := core_splitSubtree hrm
  have hc := core_comp ⟨wch⟩ hrm
  have htok := core_fst_of hrm; have hrm' := core_snd_of hrm
  have hstep : CorePolyTimeFn (fun p => scan0TokStepW contractHeadW (fstWord p)) :=
    (core_iteBool (core_orBool (core_orBool (core_isNonEmpty hdn) (core_isNil_of hstk)) (core_isNil_of hrm)) hacc
      (core_iteBool (core_notBool (core_headD_bit hstk))
        (core_pair (core_const []) (core_pair (core_tailW_of hstk)
          (core_pair (core_revAppend (core_fst_of hsp) hrp) (core_snd_of hsp))))
        (core_iteBool (core_headD_bit (core_fst_of hc))
          (core_pair (core_const [true]) (core_pair (core_const []) (core_pair hrp (core_snd_of hc))))
          (core_pair (core_const []) (core_pair (core_pushChild0StkW htok (core_tailW_of hstk))
            (core_pair (core_pair htok hrp) hrm')))))).of_eq fun _ => rfl
  have hloop := core_iter_env (step := fun a _ => scan0TokStepW contractHeadW a) core_id
    (core_pair (core_const []) (core_pair (core_const [true]) (core_pair (core_const []) core_id)))
    hstep
    (fun u acc => ∃ (dn : Bool) (stk rp rm : Word),
      acc = pairWord (if dn then [true] else []) (pairWord stk (pairWord rp rm)) ∧
      (dn = false → stk.length + rm.length ≤ u.length + 1 ∧ rp.length + rm.length ≤ u.length) ∧
      (dn = true → stk = [] ∧ rp.length ≤ u.length ∧ rm.length ≤ wch.coeff * (u.length + 1) ^ wch.deg))
    (2 * wch.coeff + 20) (wch.deg + 1)
    (fun u => ⟨false, [true], [], u, rfl,
      fun _ => ⟨by simp only [List.length_singleton]; omega, by simp⟩,
      fun h => absurd h Bool.false_ne_true⟩)
    (fun u acc ⟨dn, stk, rp, rm, hacc, hnf, htr⟩ => by
      subst hacc
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1d : 1 ≤ (u.length + 1) ^ wch.deg := Nat.one_le_pow _ _ hn
      have hpow : (u.length + 1) ^ wch.deg ≤ (u.length + 1) ^ (wch.deg + 1) :=
        Nat.pow_le_pow_right hn (by omega)
      have hlin : u.length + 1 ≤ (u.length + 1) ^ (wch.deg + 1) :=
        Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hn (by omega))
      have h1p : 1 ≤ (u.length + 1) ^ (wch.deg + 1) := Nat.le_trans hn hlin
      refine ⟨?_, ?_⟩
      · cases dn
        · obtain ⟨hs, hr⟩ := hnf rfl
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [pairWord_length, pairWord_length, pairWord_length, List.length_nil]
          rw [Nat.add_mul (2 * wch.coeff) 20]; omega
        · obtain ⟨hst, hr, hm⟩ := htr rfl
          subst hst
          simp only [↓reduceIte]
          rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton, List.length_nil]
          have h3 := Nat.mul_le_mul_left wch.coeff hpow
          have h2w : wch.coeff * (u.length + 1) ^ (wch.deg + 1) ≤
              2 * wch.coeff * (u.length + 1) ^ (wch.deg + 1) := by
            rw [Nat.mul_assoc]; omega
          rw [Nat.add_mul (2 * wch.coeff) 20]; omega
      · unfold scan0TokStepW
        cases dn
        · cases hstk0 : stk with
          | nil => exact ⟨false, [], rp, rm, by sdec, fun _ => by rw [hstk0] at hnf; exact hnf rfl,
              fun h => absurd h Bool.false_ne_true⟩
          | cons sb sbs =>
              cases hrm0 : rm with
              | nil => exact ⟨false, sb :: sbs, rp, [], by sdec, fun _ => by rw [hstk0, hrm0] at hnf; exact hnf rfl,
                  fun h => absurd h Bool.false_ne_true⟩
              | cons rb rbs =>
                  obtain ⟨hs, hr⟩ := hnf rfl
                  rw [hstk0] at hs
                  rw [hrm0] at hs hr
                  sdec at hs hr ⊢
                  cases sb
                  · sdec
                    have hsp := splitSubtreeW_len_le (rb :: rbs)
                    simp only [List.length_cons] at hsp
                    have hrev := revAppendW_len_le (fstWord (splitSubtreeW (rb :: rbs))) rp
                    refine ⟨false, sbs, revAppendW (fstWord (splitSubtreeW (rb :: rbs))) rp,
                      sndWord (splitSubtreeW (rb :: rbs)), rfl,
                      fun _ => ⟨by omega, by omega⟩, fun h => absurd h Bool.false_ne_true⟩
                  · sdec
                    by_cases hhit : ((fstWord (contractHeadW (rb :: rbs))).headD false) = true
                    · simp only [hhit, ↓reduceIte]
                      have hcl : (sndWord (contractHeadW (rb :: rbs))).length ≤ wch.coeff * (u.length + 1) ^ wch.deg :=
                        Nat.le_trans (Nat.le_trans (sndWord_length_le _) (wch.len_le (rb :: rbs)))
                          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
                            (by simp only [List.length_cons]; omega) _))
                      refine ⟨true, [], rp, sndWord (contractHeadW (rb :: rbs)), rfl,
                        fun h => absurd h (fun h => by cases h), fun _ => ⟨rfl, by omega, hcl⟩⟩
                    · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
                      have hlt := pairWord_decomp_lt (z := rb :: rbs) (List.cons_ne_nil _ _)
                      have hps := pushChild0StkW_len_le (fstWord (rb :: rbs)) sbs
                      simp only [List.length_cons] at hlt
                      refine ⟨false, pushChild0StkW (fstWord (rb :: rbs)) sbs,
                        pairWord (fstWord (rb :: rbs)) rp, sndWord (rb :: rbs), rfl,
                        fun _ => ⟨by omega, by rw [pairWord_length]; omega⟩,
                        fun h => absurd h Bool.false_ne_true⟩
        · refine ⟨true, stk, rp, rm, by sdec, fun h => absurd h (fun h => by cases h), fun _ => htr rfl⟩)
  exact (core_revAppend (core_fst_of (core_snd_of (core_snd_of hloop)))
    (core_snd_of (core_snd_of (core_snd_of hloop)))).of_eq fun _ => rfl

private theorem scan0TokStepW_done (chW : Word → Word) (k : Nat) (stk rp rm : Word) :
    Nat.iterate (scan0TokStepW chW) k (pairWord [true] (pairWord stk (pairWord rp rm))) =
      pairWord [true] (pairWord stk (pairWord rp rm)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa only [scan0TokStepW, fstWord_pairWord, List.isEmpty_cons, Bool.not_false, Bool.true_or,
        ↓reduceIte] using ih

private def scan0Steps : DLALSkel → Nat
  | .var _ => 1
  | .lamLin b => 1 + scan0Steps b
  | .appLin f a => 1 + scan0Steps f + scan0Steps a
  | .lamImp b => 1 + scan0Steps b
  | .appImp f _ _ => 2 + scan0Steps f
  | .para args _ => 2 + scan0StepsArgs args
  | .tLam b => 1 + scan0Steps b
  | .tApp f => 1 + scan0Steps f
where
  scan0StepsArgs : List (Sum Nat DLALSkel) → Nat
  | [] => 0
  | .inl _ :: as => 1 + scan0StepsArgs as
  | .inr u :: as => 1 + scan0Steps u + scan0StepsArgs as

private theorem scan0Steps_le_length_all :
    (∀ s : DLALSkel, scan0Steps s ≤ (toSkelToks s).length) ∧
    (∀ as : List (Sum Nat DLALSkel), scan0Steps.scan0StepsArgs as ≤ (toSkelToksArgs as).length) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _; exact Nat.le_refl _
  · intro b ih; simp [scan0Steps, toSkelToks]; omega
  · intro f a ihf iha; simp [scan0Steps, toSkelToks]; omega
  · intro b ih; simp [scan0Steps, toSkelToks]; omega
  · intro f s a ihf _; have ha := skelSize_pos a; rw [← toSkelToks_length_all.1 a] at ha
    cases s <;> simp [scan0Steps, toSkelToks] <;> omega
  · intro args b ihas _; have hb := skelSize_pos b; rw [← toSkelToks_length_all.1 b] at hb
    simp [scan0Steps, toSkelToks]; omega
  · intro b ih; simp [scan0Steps, toSkelToks]; omega
  · intro f ih; simp [scan0Steps, toSkelToks]; omega
  · exact Nat.zero_le _
  · intro k as ihas; simp [scan0Steps.scan0StepsArgs, toSkelToksArgs]; omega
  · intro u as ihu ihas; simp [scan0Steps.scan0StepsArgs, toSkelToksArgs]; omega

private def contractHead0aTokW (rem : Word) : Word :=
  let tok0 := fstWord rem
  let rm1 := sndWord rem
  let tg0 := take4W tok0
  if rm1.isEmpty then pairWord [false] []
  else
    let tok1 := fstWord rm1
    let rm2 := sndWord rm1
    let tg1 := take4W tok1
    if (tg0 == encTag4 2) && (tg1 == encTag4 1) then
      let spB := splitSubtreeW rm2
      let spA := splitSubtreeW (sndWord spB)
      pairWord [true] (appendListW (substLin0TokW (fstWord spA) (fstWord spB)) (sndWord spA))
    else if ((tg0 == encTag4 4) || (tg0 == encTag4 5)) && (tg1 == encTag4 3) then
      let impSrcW := if tg0 == encTag4 5 then true :: drop4W tok0 else []
      let spB := splitSubtreeW rm2
      let spA := splitSubtreeW (sndWord spB)
      pairWord [true] (appendListW (substImp0TokW impSrcW (fstWord spA) (fstWord spB)) (sndWord spA))
    else if (tg0 == encTag4 10) && (tg1 == encTag4 9) then
      pairWord [true] rm2
    else
      pairWord [false] []

private theorem core_contractHead0aTokW : CorePolyTimeFn contractHead0aTokW := by
  have htok0 := core_fst
  have hrm1 := core_snd
  have htok1 := core_fst_of hrm1
  have hrm2 := core_snd_of hrm1
  have hspB := core_splitSubtree hrm2
  have hspA := core_splitSubtree (core_snd_of hspB)
  have himpSrc := core_iteBool (core_tagEq htok0 5) (core_consBit_of (core_drop4_of htok0) true) (core_const [])
  exact (core_iteBool (core_isNil_of hrm1) (core_const (pairWord [false] []))
    (core_iteBool (core_andBool (core_tagEq htok0 2) (core_tagEq htok1 1))
      (core_pair (core_const [true])
        (core_appendList (core_substLin0TokW (core_fst_of hspA) (core_fst_of hspB)) (core_snd_of hspA)))
      (core_iteBool (core_andBool (core_orBool (core_tagEq htok0 4) (core_tagEq htok0 5)) (core_tagEq htok1 3))
        (core_pair (core_const [true])
          (core_appendList (core_substImp0TokW himpSrc (core_fst_of hspA) (core_fst_of hspB)) (core_snd_of hspA)))
        (core_iteBool (core_andBool (core_tagEq htok0 10) (core_tagEq htok1 9))
          (core_pair (core_const [true]) hrm2)
          (core_const (pairWord [false] [])))))).of_eq fun _ => rfl

/-- Word-level Phase-0a single-step function realizing `step0aSkel`. -/
def step0aTokW (ts : Word) : Word := scan0TokW contractHead0aTokW ts

/-- `step0aTokW` is in `CorePolyTimeFn`. -/
theorem core_step0aTokW : CorePolyTimeFn step0aTokW := core_scan0TokW core_contractHead0aTokW

private theorem take4_beq_val (t : SkelTok) {k : Nat} (hk : k ≤ 10) :
    (take4W (encTok t) == encTag4 k) = decide (t.tag = k) := by
  rw [take4_beq, Nat.min_eq_left hk]

private theorem take4_beq_k0 (t : SkelTok) : (take4W (encTok t) == encTag4 0) = decide (t.tag = 0) :=
  take4_beq_val t (by decide)
private theorem take4_beq_k1 (t : SkelTok) : (take4W (encTok t) == encTag4 1) = decide (t.tag = 1) :=
  take4_beq_val t (by decide)
private theorem take4_beq_k2 (t : SkelTok) : (take4W (encTok t) == encTag4 2) = decide (t.tag = 2) :=
  take4_beq_val t (by decide)
private theorem take4_beq_k3 (t : SkelTok) : (take4W (encTok t) == encTag4 3) = decide (t.tag = 3) :=
  take4_beq_val t (by decide)
private theorem take4_beq_k4 (t : SkelTok) : (take4W (encTok t) == encTag4 4) = decide (t.tag = 4) :=
  take4_beq_val t (by decide)
private theorem take4_beq_k5 (t : SkelTok) : (take4W (encTok t) == encTag4 5) = decide (t.tag = 5) :=
  take4_beq_val t (by decide)
private theorem take4_beq_k6 (t : SkelTok) : (take4W (encTok t) == encTag4 6) = decide (t.tag = 6) :=
  take4_beq_val t (by decide)
private theorem take4_beq_k7 (t : SkelTok) : (take4W (encTok t) == encTag4 7) = decide (t.tag = 7) :=
  take4_beq_val t (by decide)
private theorem take4_beq_k9 (t : SkelTok) : (take4W (encTok t) == encTag4 9) = decide (t.tag = 9) :=
  take4_beq_val t (by decide)
private theorem take4_beq_k10 (t : SkelTok) : (take4W (encTok t) == encTag4 10) = decide (t.tag = 10) :=
  take4_beq_val t (by decide)

private theorem contractHead0aTokW_hit (s s' : DLALSkel) (suf : List SkelTok)
    (h : (match s with
      | .appLin (.lamLin b) a => some (substLin0Skel a b)
      | .appImp (.lamImp b) impSrc a => some (substImp0Skel impSrc a b)
      | .tApp (.tLam b) => some b
      | _ => none) = some s') :
    contractHead0aTokW (encTokList (toSkelToks s ++ suf)) =
      pairWord [true] (encTokList (toSkelToks s' ++ suf)) := by
  have h1 : ∀ (t0 t1 : SkelTok) (xs : List SkelTok),
      encTokList (t0 :: t1 :: xs) = pairWord (encTok t0) (pairWord (encTok t1) (encTokList xs)) := by
    intro t0 t1 xs; rw [encTokList_cons_eq, encTokList_cons_eq]
  cases s with
  | appLin f a =>
      cases f with
      | lamLin b =>
          simp only [Option.some.injEq] at h; subst h
          sdec [toSkelToks, List.cons_append, List.append_assoc, contractHead0aTokW, h1,
            take4_beq_k1, take4_beq_k2, SkelTok.tag,
            splitSubtreeW_enc, substLin0TokW_enc, appendListW_encTokList]
          simp
      | _ => all_goals cases h
  | appImp f impSrc a =>
      cases f with
      | lamImp b =>
          simp only [Option.some.injEq] at h; subst h
          cases impSrc with
          | none =>
              sdec [toSkelToks, List.cons_append, List.append_assoc, contractHead0aTokW, h1,
                take4_beq_k2, take4_beq_k4, take4_beq_k5, take4_beq_k3,
                show (decide (4 = 2)) = false from rfl, show (decide (4 = 4)) = true from rfl,
                show (decide (4 = 5)) = false from rfl, show (decide (3 = 3)) = true from rfl,
                Bool.true_or, Bool.and_true, splitSubtreeW_enc]
              change pairWord [true] (appendListW (substImp0TokW (encOptNat none)
                (encTokList (toSkelToks a)) (encTokList (toSkelToks b))) (encTokList suf)) = _
              rw [substImp0TokW_enc, appendListW_encTokList]
          | some k =>
              sdec [toSkelToks, List.cons_append, List.append_assoc, contractHead0aTokW, h1,
                take4_beq_k2, take4_beq_k4, take4_beq_k5, take4_beq_k3,
                show (decide (5 = 2)) = false from rfl, show (decide (5 = 4)) = false from rfl,
                show (decide (5 = 5)) = true from rfl, show (decide (3 = 3)) = true from rfl,
                Bool.true_or, Bool.and_true, drop4W_encTok, SkelTok.payload, splitSubtreeW_enc]
              change pairWord [true] (appendListW (substImp0TokW (encOptNat (some k))
                (encTokList (toSkelToks a)) (encTokList (toSkelToks b))) (encTokList suf)) = _
              rw [substImp0TokW_enc, appendListW_encTokList]
      | _ => all_goals cases h
  | tApp f =>
      cases f with
      | tLam b =>
          simp only [Option.some.injEq] at h; subst h
          sdec [toSkelToks, List.cons_append, List.append_assoc, contractHead0aTokW, h1,
            take4_beq_k1, take4_beq_k2, take4_beq_k3, take4_beq_k4, take4_beq_k5,
            take4_beq_k9, take4_beq_k10, SkelTok.tag]
          simp
      | _ => all_goals cases h
  | _ => all_goals cases h

private theorem contractHead0aTokW_miss_app (t0 t1 : SkelTok) (xs : List SkelTok)
    (h12 : ¬ (t0.tag = 2 ∧ t1.tag = 1))
    (h45 : ¬ ((t0.tag = 4 ∨ t0.tag = 5) ∧ t1.tag = 3))
    (h10 : ¬ (t0.tag = 10 ∧ t1.tag = 9)) :
    fstWord (contractHead0aTokW (encTokList (t0 :: t1 :: xs))) = [false] := by
  have hc : encTokList (t0 :: t1 :: xs) =
      pairWord (encTok t0) (pairWord (encTok t1) (encTokList xs)) := by
    rw [encTokList_cons_eq, encTokList_cons_eq]
  have b1 : (take4W (encTok t0) == encTag4 2 && take4W (encTok t1) == encTag4 1) = false := by
    simp only [take4_beq_k2, take4_beq_k1, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases ht0 : t0.tag = 2 <;> by_cases ht1 : t1.tag = 1 <;> simp_all
  have b2 : ((take4W (encTok t0) == encTag4 4 || take4W (encTok t0) == encTag4 5) &&
      take4W (encTok t1) == encTag4 3) = false := by
    simp only [take4_beq_k4, take4_beq_k5, take4_beq_k3, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    by_cases ht4 : t0.tag = 4 <;> by_cases ht5 : t0.tag = 5 <;> by_cases ht3 : t1.tag = 3 <;> simp_all
  have b3 : (take4W (encTok t0) == encTag4 10 && take4W (encTok t1) == encTag4 9) = false := by
    simp only [take4_beq_k10, take4_beq_k9, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases ht0 : t0.tag = 10 <;> by_cases ht1 : t1.tag = 9 <;> simp_all
  sdec [contractHead0aTokW, hc, b1, b2, b3]

private theorem contractHead0aTokW_miss (s : DLALSkel) (suf : List SkelTok)
    (h1 : ∀ b a, s ≠ .appLin (.lamLin b) a)
    (h2 : ∀ b impSrc a, s ≠ .appImp (.lamImp b) impSrc a)
    (h3 : ∀ b, s ≠ .tApp (.tLam b)) :
    fstWord (contractHead0aTokW (encTokList (toSkelToks s ++ suf))) = [false] := by
  cases s with
  | var i =>
      cases suf with
      | nil => sdec [toSkelToks, encTokList_singleton, contractHead0aTokW]
      | cons t1 xs =>
          exact contractHead0aTokW_miss_app (.var i) t1 xs
            (fun h => by simp [SkelTok.tag] at h) (fun h => by simp [SkelTok.tag] at h)
            (fun h => by simp [SkelTok.tag] at h)
  | lamLin b =>
      obtain ⟨t1, xs, hrem⟩ := toSkelToks_head_cons b suf
      rw [toSkelToks, List.cons_append, hrem]
      exact contractHead0aTokW_miss_app .lamLin t1 xs
        (fun h => by simp [SkelTok.tag] at h) (fun h => by simp [SkelTok.tag] at h)
        (fun h => by simp [SkelTok.tag] at h)
  | lamImp b =>
      obtain ⟨t1, xs, hrem⟩ := toSkelToks_head_cons b suf
      rw [toSkelToks, List.cons_append, hrem]
      exact contractHead0aTokW_miss_app .lamImp t1 xs
        (fun h => by simp [SkelTok.tag] at h) (fun h => by simp [SkelTok.tag] at h)
        (fun h => by simp [SkelTok.tag] at h)
  | para args b =>
      have hne : toSkelToksArgs args ++ (toSkelToks b ++ suf) ≠ [] := by
        intro h; exact toSkelToks_ne_nil b (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2).1
      cases hrem : toSkelToksArgs args ++ (toSkelToks b ++ suf) with
      | nil => exact absurd hrem hne
      | cons t1 xs =>
          simp only [toSkelToks, List.cons_append, List.append_assoc, hrem]
          exact contractHead0aTokW_miss_app (.para args.length) t1 xs
            (fun h => by simp [SkelTok.tag] at h) (fun h => by simp [SkelTok.tag] at h)
            (fun h => by simp [SkelTok.tag] at h)
  | tLam b =>
      obtain ⟨t1, xs, hrem⟩ := toSkelToks_head_cons b suf
      rw [toSkelToks, List.cons_append, hrem]
      exact contractHead0aTokW_miss_app .tLam t1 xs
        (fun h => by simp [SkelTok.tag] at h) (fun h => by simp [SkelTok.tag] at h)
        (fun h => by simp [SkelTok.tag] at h)
  | appLin f a =>
      obtain ⟨t1, rest, hf, htk⟩ := toSkelToks_cons f
      rw [toSkelToks, List.cons_append, List.append_assoc, hf, List.cons_append]
      refine contractHead0aTokW_miss_app .appLin t1 (rest ++ (toSkelToks a ++ suf)) ?_
        (fun h => by simp [SkelTok.tag] at h) (fun h => by simp [SkelTok.tag] at h)
      cases f with
      | lamLin b => exact absurd rfl (h1 b a)
      | appImp _ s0 _ => cases s0 <;> simp_all [SkelTok.tag]
      | _ => all_goals (subst htk; simp [SkelTok.tag])
  | appImp f impSrc a =>
      obtain ⟨t1, rest, hf, htk⟩ := toSkelToks_cons f
      let hdTok : SkelTok := match impSrc with | none => .appImpNone | some k => .appImpSome k
      have hto : toSkelToks (.appImp f impSrc a) = hdTok :: (toSkelToks f ++ toSkelToks a) := by
        cases impSrc <;> rfl
      rw [hto, List.cons_append, List.append_assoc, hf, List.cons_append]
      refine contractHead0aTokW_miss_app hdTok t1 (rest ++ (toSkelToks a ++ suf)) ?_ ?_ ?_
      · cases impSrc <;> simp [hdTok, SkelTok.tag]
      · cases f with
        | lamImp b => exact absurd rfl (h2 b impSrc a)
        | appImp _ s0 _ => cases s0 <;> cases impSrc <;> simp_all [hdTok, SkelTok.tag]
        | _ => all_goals (subst htk; cases impSrc <;> simp [hdTok, SkelTok.tag])
      · cases impSrc <;> simp [hdTok, SkelTok.tag]
  | tApp f =>
      obtain ⟨t1, rest, hf, htk⟩ := toSkelToks_cons f
      rw [toSkelToks, List.cons_append, hf, List.cons_append]
      refine contractHead0aTokW_miss_app .tApp t1 (rest ++ suf)
        (fun h => by simp [SkelTok.tag] at h) (fun h => by simp [SkelTok.tag] at h) ?_
      cases f with
      | tLam b => exact absurd rfl (h3 b)
      | appImp _ s0 _ => cases s0 <;> simp_all [SkelTok.tag]
      | _ => all_goals (subst htk; simp [SkelTok.tag])

private theorem contractHead0aTokW_miss_arg (x : Sum Nat DLALSkel) (suf : List SkelTok) :
    fstWord (contractHead0aTokW (encTokList (toSkelTokArg x ++ suf))) = [false] := by
  cases x with
  | inl k =>
      simp only [toSkelTokArg, List.singleton_append]
      cases suf with
      | nil => sdec [encTokList_singleton, contractHead0aTokW]
      | cons t1 xs =>
          exact contractHead0aTokW_miss_app (.argInl k) t1 xs
            (fun h => by simp [SkelTok.tag] at h) (fun h => by simp [SkelTok.tag] at h)
            (fun h => by simp [SkelTok.tag] at h)
  | inr u =>
      obtain ⟨t1, xs, hrem⟩ := toSkelToks_head_cons u suf
      rw [toSkelTokArg, List.cons_append, hrem]
      exact contractHead0aTokW_miss_app .argInr t1 xs
        (fun h => by simp [SkelTok.tag] at h) (fun h => by simp [SkelTok.tag] at h)
        (fun h => by simp [SkelTok.tag] at h)

private theorem scan0TokStepW_sealed_step (chW : Word → Word) (stk : List Bool)
    (revAcc : List SkelTok) (u : DLALSkel) (suf : List SkelTok) :
    scan0TokStepW chW (pairWord [] (pairWord (false :: stk) (pairWord (encTokList revAcc)
        (encTokList (toSkelToks u ++ suf))))) =
      pairWord [] (pairWord stk (pairWord (encTokList ((toSkelToks u).reverse ++ revAcc))
        (encTokList suf))) := by
  have hne : (encTokList (toSkelToks u ++ suf)).isEmpty = false := by
    obtain ⟨t1, xs, h⟩ := toSkelToks_head_cons u suf
    rw [h, encTokList_cons_eq]; exact pairWord_isEmpty_eq_false _ _
  sdec [scan0TokStepW, hne, splitSubtreeW_enc, revAppendW_encTokList]

private theorem scan0TokStepW_active_miss (chW : Word → Word)
    (stk : List Bool) (revAcc : List SkelTok) (tk : SkelTok) (rem suf : List SkelTok)
    (hmiss : fstWord (chW (encTokList (tk :: (rem ++ suf)))) = [false]) :
    scan0TokStepW chW (pairWord [] (pairWord (true :: stk) (pairWord (encTokList revAcc)
        (encTokList (tk :: (rem ++ suf)))))) =
      pairWord [] (pairWord (pushChild0StkW (encTok tk) stk) (pairWord (encTokList (tk :: revAcc))
        (encTokList (rem ++ suf)))) := by
  have hf : (fstWord (chW (encTokList (tk :: (rem ++ suf))))).headD false = false := by
    rw [hmiss]; rfl
  unfold scan0TokStepW
  rw [encTokList_cons_eq] at hf ⊢
  simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, List.isEmpty_nil,
    pairWord_isEmpty_eq_false, Bool.not_true, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, List.headD_cons, List.tail_cons, hf]
  rw [encTokList_cons_eq tk revAcc]

private theorem scan0TokStepW_active_hit (chW : Word → Word)
    (stk : List Bool) (revAcc : List SkelTok) (rem out : List SkelTok)
    (hne : rem ≠ [])
    (hhit : chW (encTokList rem) = pairWord [true] (encTokList out)) :
    scan0TokStepW chW (pairWord [] (pairWord (true :: stk) (pairWord (encTokList revAcc) (encTokList rem)))) =
      pairWord [true] (pairWord [] (pairWord (encTokList revAcc) (encTokList out))) := by
  have hne2 : (encTokList rem).isEmpty = false := by
    cases rem with
    | nil => exact absurd rfl hne
    | cons _ _ => rw [encTokList_cons_eq]; exact pairWord_isEmpty_eq_false _ _
  sdec [scan0TokStepW, hne2, hhit]

private theorem non_empty_toSkelToks (s : DLALSkel) (suf : List SkelTok) : toSkelToks s ++ suf ≠ [] := by
  intro h
  exact toSkelToks_ne_nil s (List.append_eq_nil_iff.mp h).1

private theorem findPara_preserves_gen
    (findS : DLALSkel → Option DLALSkel)
    (findP : DLALSkel → List (Sum Nat DLALSkel) → List (Sum Nat DLALSkel) → Option DLALSkel)
    (h_nil : ∀ b pre, findP b pre [] = none)
    (h_inl : ∀ b pre k as, findP b pre (.inl k :: as) = findP b (pre ++ [.inl k]) as)
    (h_inr : ∀ b pre u as, findP b pre (.inr u :: as) =
      match findS u with
      | some u' => some (.para (pre ++ .inr u' :: as) b)
      | none => findP b (pre ++ [.inr u]) as)
    (b : DLALSkel) :
    ∀ (pre as : List (Sum Nat DLALSkel)) (p : DLALSkel),
      findP b pre as = some p →
      ∃ args' : List (Sum Nat DLALSkel), args'.length = as.length ∧ p = .para (pre ++ args') b := by
  intro pre as
  induction as generalizing pre with
  | nil => intro p hp; rw [h_nil] at hp; cases hp
  | cons x rest ih =>
      intro p hp
      cases x with
      | inl k =>
          rw [h_inl] at hp
          rcases ih (pre ++ [.inl k]) p hp with ⟨args', hlen, rfl⟩
          exact ⟨.inl k :: args', by simp [hlen], by simp [List.append_assoc]⟩
      | inr u =>
          rw [h_inr] at hp
          cases hu : findS u with
          | some u' =>
              rw [hu] at hp; simp only [Option.some.injEq] at hp; subst hp
              exact ⟨.inr u' :: rest, rfl, rfl⟩
          | none =>
              rw [hu] at hp
              rcases ih (pre ++ [.inr u]) p hp with ⟨args', hlen, rfl⟩
              exact ⟨.inr u :: args', by simp [hlen], by simp [List.append_assoc]⟩

private theorem scan0TokW_gen_spec
    (chW : Word → Word)
    (rootRedex findS : DLALSkel → Option DLALSkel)
    (findP : DLALSkel → List (Sum Nat DLALSkel) → List (Sum Nat DLALSkel) → Option DLALSkel)
    (h_hit : ∀ s s' suf, rootRedex s = some s' →
      chW (encTokList (toSkelToks s ++ suf)) = pairWord [true] (encTokList (toSkelToks s' ++ suf)))
    (h_miss : ∀ s suf, rootRedex s = none →
      fstWord (chW (encTokList (toSkelToks s ++ suf))) = [false])
    (h_miss_arg : ∀ x suf, fstWord (chW (encTokList (toSkelTokArg x ++ suf))) = [false])
    (h_var : ∀ i, rootRedex (.var i) = none ∧ findS (.var i) = none)
    (h_lamLin : ∀ b, rootRedex (.lamLin b) = none ∧ findS (.lamLin b) = (findS b).map .lamLin)
    (h_appLin : ∀ f a, findS (.appLin f a) = match rootRedex (.appLin f a) with
      | some r => some r
      | none => match findS f with | some f' => some (.appLin f' a) | none => (findS a).map (.appLin f))
    (h_lamImp : ∀ b, rootRedex (.lamImp b) = none ∧ findS (.lamImp b) = (findS b).map .lamImp)
    (h_appImp : ∀ f s a, findS (.appImp f s a) = match rootRedex (.appImp f s a) with
      | some r => some r
      | none => (findS f).map (fun f' => .appImp f' s a))
    (h_para : ∀ args b, findS (.para args b) = match rootRedex (.para args b) with
      | some r => some r
      | none => findP b [] args)
    (h_tLam : ∀ b, rootRedex (.tLam b) = none ∧ findS (.tLam b) = (findS b).map .tLam)
    (h_tApp : ∀ f, findS (.tApp f) = match rootRedex (.tApp f) with
      | some r => some r
      | none => (findS f).map .tApp)
    (h_nil : ∀ b pre, findP b pre [] = none)
    (h_inl : ∀ b pre k as, findP b pre (.inl k :: as) = findP b (pre ++ [.inl k]) as)
    (h_inr : ∀ b pre u as, findP b pre (.inr u :: as) =
      match findS u with
      | some u' => some (.para (pre ++ .inr u' :: as) b)
      | none => findP b (pre ++ [.inr u]) as) :
    (∀ (s : DLALSkel) (stk : List Bool) (revAcc suf : List SkelTok),
      match findS s with
      | none =>
          Nat.iterate (scan0TokStepW chW) (scan0Steps s)
            (pairWord [] (pairWord (true :: stk) (pairWord (encTokList revAcc)
              (encTokList (toSkelToks s ++ suf))))) =
            pairWord [] (pairWord stk (pairWord (encTokList ((toSkelToks s).reverse ++ revAcc))
              (encTokList suf)))
      | some s' =>
          ∃ k ≤ scan0Steps s, ∃ prefRev tailToks : List SkelTok,
            prefRev.reverse ++ tailToks = toSkelToks s' ∧
            Nat.iterate (scan0TokStepW chW) k
              (pairWord [] (pairWord (true :: stk) (pairWord (encTokList revAcc)
                (encTokList (toSkelToks s ++ suf))))) =
              pairWord [true] (pairWord [] (pairWord (encTokList (prefRev ++ revAcc))
                (encTokList (tailToks ++ suf))))) ∧
    (∀ (as : List (Sum Nat DLALSkel)) (b : DLALSkel) (pre : List (Sum Nat DLALSkel))
        (stk : List Bool) (revAcc suf : List SkelTok),
      match findP b pre as with
      | none =>
          Nat.iterate (scan0TokStepW chW) (scan0Steps.scan0StepsArgs as)
            (pairWord [] (pairWord (List.replicate as.length true ++ stk)
              (pairWord (encTokList revAcc) (encTokList (toSkelToksArgs as ++ suf))))) =
            pairWord [] (pairWord stk (pairWord (encTokList ((toSkelToksArgs as).reverse ++ revAcc))
              (encTokList suf)))
      | some p =>
          ∃ (args' : List (Sum Nat DLALSkel)),
            args'.length = as.length ∧
            p = .para (pre ++ args') b ∧
            ∃ k ≤ scan0Steps.scan0StepsArgs as, ∃ prefRev tailToks : List SkelTok,
              prefRev.reverse ++ tailToks = toSkelToksArgs args' ∧
              Nat.iterate (scan0TokStepW chW) k
                (pairWord [] (pairWord (List.replicate as.length true ++ stk)
                  (pairWord (encTokList revAcc) (encTokList (toSkelToksArgs as ++ suf))))) =
                pairWord [true] (pairWord []
                  (pairWord (encTokList (prefRev ++ revAcc)) (encTokList (tailToks ++ suf))))) := by
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i stk revAcc suf
    obtain ⟨hr, hf⟩ := h_var i
    rw [hf]; dsimp only [scan0Steps, toSkelToks]
    have hmiss := h_miss (.var i) suf hr
    rw [toSkelToks, List.singleton_append, ← List.nil_append suf] at hmiss
    simpa only [List.singleton_append, Function.iterate_one, pushChild0StkW_encTok_simp,
      List.reverse_singleton, List.nil_append] using
      scan0TokStepW_active_miss chW stk revAcc (.var i) [] suf hmiss
  · intro b ih stk revAcc suf
    obtain ⟨hr, hf⟩ := h_lamLin b
    have hmiss := h_miss (.lamLin b) suf hr
    rw [toSkelToks, List.cons_append] at hmiss
    have hs1 := scan0TokStepW_active_miss chW stk revAcc .lamLin (toSkelToks b) suf hmiss
    rw [pushChild0StkW_encTok_simp] at hs1
    have ihb := ih stk (.lamLin :: revAcc) suf
    rw [hf]; dsimp only [scan0Steps, toSkelToks]
    cases hb : findS b with
    | none =>
        rw [hb] at ihb
        dsimp only [Option.map]
        rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, List.cons_append, hs1, ihb]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    | some b' =>
        rw [hb] at ihb; rcases ihb with ⟨k, hk, pR, tT, hpt, hit⟩
        dsimp only [Option.map]
        refine ⟨k + 1, by omega, pR ++ [.lamLin], tT, by
          simp [List.reverse_append, hpt, toSkelToks], ?_⟩
        rw [Function.iterate_succ_apply, List.cons_append, hs1, hit, List.append_assoc,
          List.singleton_append]
  · intro f a ihf iha stk revAcc suf
    rw [h_appLin]
    cases hrr : rootRedex (.appLin f a) with
    | some r =>
        have hhit := h_hit (.appLin f a) r suf hrr
        have hs1 := scan0TokStepW_active_hit chW stk revAcc
          (toSkelToks (.appLin f a) ++ suf) (toSkelToks r ++ suf) (non_empty_toSkelToks _ _) hhit
        refine ⟨1, by simp [scan0Steps]; omega, [], toSkelToks r, rfl, ?_⟩
        simpa only [Function.iterate_one, List.nil_append] using hs1
    | none =>
        have hmiss := h_miss (.appLin f a) suf hrr
        rw [toSkelToks, List.cons_append] at hmiss
        have hs1 := scan0TokStepW_active_miss chW stk revAcc .appLin (toSkelToks f ++ toSkelToks a) suf hmiss
        rw [pushChild0StkW_encTok_simp, List.append_assoc] at hs1
        have ihf' := ihf (true :: stk) (.appLin :: revAcc) (toSkelToks a ++ suf)
        have iha' := iha stk ((toSkelToks f).reverse ++ .appLin :: revAcc) suf
        cases hrf : findS f with
        | some f' =>
            rw [hrf] at ihf'; rcases ihf' with ⟨k, hk, pR, tT, hpt, hit⟩
            refine ⟨k + 1, by simp [scan0Steps]; omega, pR ++ [.appLin], tT ++ toSkelToks a, by
              rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append,
                toSkelToks, List.cons_eq_cons]
              refine ⟨rfl, ?_⟩
              rw [← List.append_assoc, hpt], ?_⟩
            rw [Function.iterate_succ_apply, toSkelToks, List.cons_append, List.append_assoc, hs1]
            simpa only [List.append_assoc, List.singleton_append] using hit
        | none =>
            rw [hrf] at ihf'
            cases hra : findS a with
            | some a' =>
                rw [hra] at iha'; rcases iha' with ⟨k, hk, pR, tT, hpt, hit⟩
                dsimp only [Option.map]
                refine ⟨k + (scan0Steps f + 1), by simp [scan0Steps]; omega,
                  pR ++ (toSkelToks f).reverse ++ [.appLin], tT, by
                  simp [List.reverse_append, List.append_assoc, hpt, toSkelToks], ?_⟩
                rw [Function.iterate_add_apply, Function.iterate_succ_apply, toSkelToks,
                  List.cons_append, List.append_assoc, hs1, ihf']
                simpa only [List.append_assoc, List.singleton_append] using hit
            | none =>
                rw [hra] at iha'
                dsimp only [Option.map]
                have hstp : scan0Steps (.appLin f a) = scan0Steps a + scan0Steps f + 1 := by
                  simp [scan0Steps]; omega
                rw [hstp, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
                  toSkelToks, List.cons_append, List.append_assoc, hs1, ihf', iha']
                simp only [List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append]
  · intro b ih stk revAcc suf
    obtain ⟨hr, hf⟩ := h_lamImp b
    have hmiss := h_miss (.lamImp b) suf hr
    rw [toSkelToks, List.cons_append] at hmiss
    have hs1 := scan0TokStepW_active_miss chW stk revAcc .lamImp (toSkelToks b) suf hmiss
    rw [pushChild0StkW_encTok_simp] at hs1
    have ihb := ih stk (.lamImp :: revAcc) suf
    rw [hf]; dsimp only [scan0Steps, toSkelToks]
    cases hb : findS b with
    | none =>
        rw [hb] at ihb
        dsimp only [Option.map]
        rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, List.cons_append, hs1, ihb]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    | some b' =>
        rw [hb] at ihb; rcases ihb with ⟨k, hk, pR, tT, hpt, hit⟩
        dsimp only [Option.map]
        refine ⟨k + 1, by omega, pR ++ [.lamImp], tT, by
          simp [List.reverse_append, hpt, toSkelToks], ?_⟩
        rw [Function.iterate_succ_apply, List.cons_append, hs1, hit, List.append_assoc,
          List.singleton_append]
  · intro f s a ihf _ stk revAcc suf
    rw [h_appImp]
    cases hrr : rootRedex (.appImp f s a) with
    | some r =>
        have hhit := h_hit (.appImp f s a) r suf hrr
        have hs1 := scan0TokStepW_active_hit chW stk revAcc
          (toSkelToks (.appImp f s a) ++ suf) (toSkelToks r ++ suf) (non_empty_toSkelToks _ _) hhit
        refine ⟨1, by simp [scan0Steps]; omega, [], toSkelToks r, rfl, ?_⟩
        simpa only [Function.iterate_one, List.nil_append] using hs1
    | none =>
        let hdTok : SkelTok := match s with | none => .appImpNone | some k => .appImpSome k
        have hto : toSkelToks (.appImp f s a) = hdTok :: (toSkelToks f ++ toSkelToks a) := by
          cases s <;> rfl
        have hmiss := h_miss (.appImp f s a) suf hrr
        rw [hto, List.cons_append] at hmiss
        have hs1 := scan0TokStepW_active_miss chW stk revAcc hdTok (toSkelToks f ++ toSkelToks a) suf hmiss
        have hpsh : pushChild0StkW (encTok hdTok) stk = true :: false :: stk := by
          cases s <;> exact pushChild0StkW_encTok_simp _ stk
        rw [hpsh, List.append_assoc] at hs1
        have ihf' := ihf (false :: stk) (hdTok :: revAcc) (toSkelToks a ++ suf)
        cases hrf : findS f with
        | some f' =>
            rw [hrf] at ihf'; rcases ihf' with ⟨k, hk, pR, tT, hpt, hit⟩
            dsimp only [Option.map]
            refine ⟨k + 1, by simp [scan0Steps]; omega, pR ++ [hdTok], tT ++ toSkelToks a, by
              have hto' : toSkelToks (.appImp f' s a) = hdTok :: (toSkelToks f' ++ toSkelToks a) := by
                cases s <;> rfl
              rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append,
                hto', List.cons_eq_cons]
              refine ⟨rfl, ?_⟩
              rw [← List.append_assoc, hpt], ?_⟩
            rw [Function.iterate_succ_apply, hto, List.cons_append, List.append_assoc, hs1]
            simpa only [List.append_assoc, List.singleton_append] using hit
        | none =>
            rw [hrf] at ihf'
            dsimp only [Option.map]
            have hstp : scan0Steps (.appImp f s a) = 1 + (scan0Steps f + 1) := by simp [scan0Steps]; omega
            rw [hstp, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
              hto, List.cons_append, List.append_assoc, hs1, ihf', scan0TokStepW_sealed_step]
            simp only [List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append]
  · intro args b ihas _ stk revAcc suf
    rw [h_para]
    cases hrr : rootRedex (.para args b) with
    | some r =>
        have hhit := h_hit (.para args b) r suf hrr
        have hs1 := scan0TokStepW_active_hit chW stk revAcc
          (toSkelToks (.para args b) ++ suf) (toSkelToks r ++ suf) (non_empty_toSkelToks _ _) hhit
        refine ⟨1, by simp [scan0Steps]; omega, [], toSkelToks r, rfl, ?_⟩
        simpa only [Function.iterate_one, List.nil_append] using hs1
    | none =>
        have hmiss := h_miss (.para args b) suf hrr
        rw [toSkelToks, List.cons_append] at hmiss
        have hs1 := scan0TokStepW_active_miss chW stk revAcc (.para args.length)
          (toSkelToksArgs args ++ toSkelToks b) suf hmiss
        rw [pushChild0StkW_encTok_simp, List.append_assoc] at hs1
        have iha' := ihas b [] (false :: stk) (.para args.length :: revAcc) (toSkelToks b ++ suf)
        cases hp : findP b [] args with
        | none =>
            rw [hp] at iha'
            dsimp only
            have hstp : scan0Steps (.para args b) = 1 + (scan0Steps.scan0StepsArgs args + 1) := by
              simp [scan0Steps]; omega
            rw [hstp, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
              toSkelToks, List.cons_append, List.append_assoc, hs1, iha', scan0TokStepW_sealed_step]
            simp only [List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append]
        | some p =>
            rw [hp] at iha'
            rcases iha' with ⟨args', hlen, rfl, k, hk, pR, tT, hpt, hit⟩
            dsimp only
            refine ⟨k + 1, by simp [scan0Steps]; omega, pR ++ [.para args.length], tT ++ toSkelToks b, ?_, ?_⟩
            · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append,
                toSkelToks, List.nil_append, hlen, List.cons_eq_cons]
              refine ⟨rfl, ?_⟩
              rw [← List.append_assoc, hpt]
            · rw [Function.iterate_succ_apply, toSkelToks, List.cons_append, List.append_assoc, hs1]
              simpa only [List.append_assoc, List.singleton_append] using hit
  · intro b ih stk revAcc suf
    obtain ⟨hr, hf⟩ := h_tLam b
    have hmiss := h_miss (.tLam b) suf hr
    rw [toSkelToks, List.cons_append] at hmiss
    have hs1 := scan0TokStepW_active_miss chW stk revAcc .tLam (toSkelToks b) suf hmiss
    rw [pushChild0StkW_encTok_simp] at hs1
    have ihb := ih stk (.tLam :: revAcc) suf
    rw [hf]; dsimp only [scan0Steps, toSkelToks]
    cases hb : findS b with
    | none =>
        rw [hb] at ihb
        dsimp only [Option.map]
        rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, List.cons_append, hs1, ihb]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    | some b' =>
        rw [hb] at ihb; rcases ihb with ⟨k, hk, pR, tT, hpt, hit⟩
        dsimp only [Option.map]
        refine ⟨k + 1, by omega, pR ++ [.tLam], tT, by
          simp [List.reverse_append, hpt, toSkelToks], ?_⟩
        rw [Function.iterate_succ_apply, List.cons_append, hs1, hit, List.append_assoc,
          List.singleton_append]
  · intro f ih stk revAcc suf
    rw [h_tApp]
    cases hrr : rootRedex (.tApp f) with
    | some r =>
        have hhit := h_hit (.tApp f) r suf hrr
        have hs1 := scan0TokStepW_active_hit chW stk revAcc
          (toSkelToks (.tApp f) ++ suf) (toSkelToks r ++ suf) (non_empty_toSkelToks _ _) hhit
        refine ⟨1, by simp [scan0Steps], [], toSkelToks r, rfl, ?_⟩
        simpa only [Function.iterate_one, List.nil_append] using hs1
    | none =>
        have hmiss := h_miss (.tApp f) suf hrr
        rw [toSkelToks, List.cons_append] at hmiss
        have hs1 := scan0TokStepW_active_miss chW stk revAcc .tApp (toSkelToks f) suf hmiss
        rw [pushChild0StkW_encTok_simp] at hs1
        have ihf := ih stk (.tApp :: revAcc) suf
        cases hrf : findS f with
        | none =>
            rw [hrf] at ihf
            dsimp only [Option.map]
            rw [scan0Steps, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one,
              toSkelToks, List.cons_append, hs1, ihf]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        | some f' =>
            rw [hrf] at ihf; rcases ihf with ⟨k, hk, pR, tT, hpt, hit⟩
            dsimp only [Option.map]
            refine ⟨k + 1, by simp [scan0Steps]; omega, pR ++ [.tApp], tT, by
              simp [List.reverse_append, hpt, toSkelToks], ?_⟩
            rw [Function.iterate_succ_apply, toSkelToks, List.cons_append, hs1, hit, List.append_assoc,
              List.singleton_append]
  · intro b pre stk revAcc suf
    rw [h_nil]; simp [scan0Steps.scan0StepsArgs, toSkelToksArgs]
  · intro k as ihas b pre stk revAcc suf
    have hmiss := h_miss_arg (.inl k) (toSkelToksArgs as ++ suf)
    rw [toSkelTokArg, List.singleton_append] at hmiss
    have hs1 := scan0TokStepW_active_miss chW (List.replicate as.length true ++ stk)
      revAcc (.argInl k) (toSkelToksArgs as) suf hmiss
    rw [pushChild0StkW_encTok_simp] at hs1
    have ihas' := ihas b (pre ++ [.inl k]) stk (.argInl k :: revAcc) suf
    rw [h_inl]; dsimp only [scan0Steps.scan0StepsArgs]
    cases hp : findP b (pre ++ [.inl k]) as with
    | none =>
        rw [hp] at ihas'
        rw [List.length_cons, List.replicate_succ, List.cons_append, toSkelToksArgs, List.cons_append,
          Nat.add_comm 1, Function.iterate_add_apply, Function.iterate_one, hs1, ihas']
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    | some p =>
        rw [hp] at ihas'; rcases ihas' with ⟨args', hlen, rfl, m, hm, pR, tT, hpt, hit⟩
        refine ⟨.inl k :: args', by simp [hlen], by simp [List.append_assoc],
          m + 1, by omega, pR ++ [.argInl k], tT, by
            simp [List.reverse_append, hpt, toSkelToksArgs], ?_⟩
        rw [List.length_cons, List.replicate_succ, List.cons_append, toSkelToksArgs, List.cons_append,
          Function.iterate_succ_apply, hs1, hit, List.append_assoc, List.singleton_append]
  · intro u as ihu ihas b pre stk revAcc suf
    have hmiss := h_miss_arg (.inr u) (toSkelToksArgs as ++ suf)
    rw [toSkelTokArg, List.cons_append, ← List.append_assoc] at hmiss
    have hs1 := scan0TokStepW_active_miss chW (List.replicate as.length true ++ stk)
      revAcc .argInr (toSkelToks u ++ toSkelToksArgs as) suf hmiss
    rw [pushChild0StkW_encTok_simp, List.append_assoc] at hs1
    have ihu' := ihu (List.replicate as.length true ++ stk) (.argInr :: revAcc) (toSkelToksArgs as ++ suf)
    rw [h_inr]; dsimp only [scan0Steps.scan0StepsArgs]
    cases hu : findS u with
    | some u' =>
        rw [hu] at ihu'; rcases ihu' with ⟨m, hm, pR, tT, hpt, hit⟩
        refine ⟨.inr u' :: as, rfl, rfl, m + 1, by omega, pR ++ [.argInr], tT ++ toSkelToksArgs as, by
          rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append,
            toSkelToksArgs, List.cons_eq_cons]
          refine ⟨rfl, ?_⟩
          rw [← List.append_assoc, hpt], ?_⟩
        rw [List.length_cons, List.replicate_succ, List.cons_append, toSkelToksArgs, List.cons_append,
          List.append_assoc, Function.iterate_succ_apply, hs1]
        simpa only [List.append_assoc, List.singleton_append] using hit
    | none =>
        rw [hu] at ihu'
        have ihas' := ihas b (pre ++ [.inr u]) stk ((toSkelToks u).reverse ++ .argInr :: revAcc) suf
        cases hp : findP b (pre ++ [.inr u]) as with
        | none =>
            rw [hp] at ihas'
            have hstp : 1 + scan0Steps u + scan0Steps.scan0StepsArgs as =
                scan0Steps.scan0StepsArgs as + scan0Steps u + 1 := by omega
            rw [hstp, List.length_cons, List.replicate_succ, List.cons_append, toSkelToksArgs,
              List.cons_append, List.append_assoc, Function.iterate_add_apply, Function.iterate_add_apply,
              Function.iterate_one, hs1, ihu', ihas']
            simp only [List.reverse_cons, List.reverse_append, List.append_assoc, List.singleton_append]
        | some p =>
            rw [hp] at ihas'; rcases ihas' with ⟨args', hlen, rfl, m, hm, pR, tT, hpt, hit⟩
            refine ⟨.inr u :: args', by simp [hlen], by simp [List.append_assoc],
              m + (scan0Steps u + 1), by omega, pR ++ (toSkelToks u).reverse ++ [.argInr], tT, by
                simp [List.reverse_append, List.append_assoc, hpt, toSkelToksArgs], ?_⟩
            rw [List.length_cons, List.replicate_succ, List.cons_append, toSkelToksArgs,
              List.cons_append, List.append_assoc, Function.iterate_add_apply, Function.iterate_succ_apply,
              hs1, ihu']
            simpa only [List.append_assoc, List.singleton_append] using hit

private theorem scan0TokW_idle_of_empty_stk (chW : Word → Word) (k : Nat) (rp rm : Word) :
    Nat.iterate (scan0TokStepW chW) k (pairWord [] (pairWord [] (pairWord rp rm))) =
      pairWord [] (pairWord [] (pairWord rp rm)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa only [scan0TokStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
        Bool.true_or, Bool.or_true, ↓reduceIte] using ih

private theorem scan0TokW_gen_enc
    (chW : Word → Word)
    (rootRedex findS : DLALSkel → Option DLALSkel)
    (findP : DLALSkel → List (Sum Nat DLALSkel) → List (Sum Nat DLALSkel) → Option DLALSkel)
    (h_hit : ∀ s s' suf, rootRedex s = some s' →
      chW (encTokList (toSkelToks s ++ suf)) = pairWord [true] (encTokList (toSkelToks s' ++ suf)))
    (h_miss : ∀ s suf, rootRedex s = none →
      fstWord (chW (encTokList (toSkelToks s ++ suf))) = [false])
    (h_miss_arg : ∀ x suf, fstWord (chW (encTokList (toSkelTokArg x ++ suf))) = [false])
    (h_var : ∀ i, rootRedex (.var i) = none ∧ findS (.var i) = none)
    (h_lamLin : ∀ b, rootRedex (.lamLin b) = none ∧ findS (.lamLin b) = (findS b).map .lamLin)
    (h_appLin : ∀ f a, findS (.appLin f a) = match rootRedex (.appLin f a) with
      | some r => some r
      | none => match findS f with | some f' => some (.appLin f' a) | none => (findS a).map (.appLin f))
    (h_lamImp : ∀ b, rootRedex (.lamImp b) = none ∧ findS (.lamImp b) = (findS b).map .lamImp)
    (h_appImp : ∀ f s a, findS (.appImp f s a) = match rootRedex (.appImp f s a) with
      | some r => some r
      | none => (findS f).map (fun f' => .appImp f' s a))
    (h_para : ∀ args b, findS (.para args b) = match rootRedex (.para args b) with
      | some r => some r
      | none => findP b [] args)
    (h_tLam : ∀ b, rootRedex (.tLam b) = none ∧ findS (.tLam b) = (findS b).map .tLam)
    (h_tApp : ∀ f, findS (.tApp f) = match rootRedex (.tApp f) with
      | some r => some r
      | none => (findS f).map .tApp)
    (h_nil : ∀ b pre, findP b pre [] = none)
    (h_inl : ∀ b pre k as, findP b pre (.inl k :: as) = findP b (pre ++ [.inl k]) as)
    (h_inr : ∀ b pre u as, findP b pre (.inr u :: as) =
      match findS u with
      | some u' => some (.para (pre ++ .inr u' :: as) b)
      | none => findP b (pre ++ [.inr u]) as)
    (s : DLALSkel) :
    scan0TokW chW (encTokList (toSkelToks s)) = encTokList (toSkelToks ((findS s).getD s)) := by
  have hge : scan0Steps s ≤ (encTokList (toSkelToks s)).length := by
    have h1 := scan0Steps_le_length_all.1 s
    have h2 : (toSkelToks s).length ≤ (encTokList (toSkelToks s)).length := by
      simpa only [encTokList, List.length_map] using encWordList_length_ge ((toSkelToks s).map encTok)
    omega
  have hspec := (scan0TokW_gen_spec chW rootRedex findS findP h_hit h_miss h_miss_arg h_var h_lamLin
    h_appLin h_lamImp h_appImp h_para h_tLam h_tApp h_nil h_inl h_inr).1 s [] [] []
  unfold scan0TokW
  have h0 : ([] : Word) = encTokList [] := rfl
  cases hf : findS s with
  | none =>
      rw [hf] at hspec
      have hsp : (encTokList (toSkelToks s)).length =
          ((encTokList (toSkelToks s)).length - scan0Steps s) + scan0Steps s := by omega
      rw [hsp, Function.iterate_add_apply]
      have hspec' : Nat.iterate (scan0TokStepW chW) (scan0Steps s)
          (pairWord [] (pairWord [true] (pairWord [] (encTokList (toSkelToks s))))) =
          pairWord [] (pairWord [] (pairWord (encTokList (toSkelToks s).reverse) (encTokList []))) := by
        simpa only [← h0, List.append_nil] using hspec
      rw [hspec', scan0TokW_idle_of_empty_stk]
      dsimp only
      rw [sndWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        revAppendW_encTokList, List.reverse_reverse, List.append_nil]
      rfl
  | some s' =>
      rw [hf] at hspec
      rcases hspec with ⟨k, hk, pR, tT, hpt, hit⟩
      have hk2 : k ≤ (encTokList (toSkelToks s)).length := Nat.le_trans hk hge
      have hsp : (encTokList (toSkelToks s)).length =
          ((encTokList (toSkelToks s)).length - k) + k := by omega
      rw [hsp, Function.iterate_add_apply]
      have hit' : Nat.iterate (scan0TokStepW chW) k
          (pairWord [] (pairWord [true] (pairWord [] (encTokList (toSkelToks s))))) =
          pairWord [true] (pairWord [] (pairWord (encTokList pR) (encTokList tT))) := by
        simpa only [← h0, List.append_nil] using hit
      rw [hit', scan0TokStepW_done]
      dsimp only
      rw [sndWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord,
        revAppendW_encTokList, hpt]
      rfl

/-- `step0aTokW` realizes `step0aSkel` on encoded preorder token lists. -/
theorem step0aTokW_enc (s : DLALSkel) :
    step0aTokW (encTokList (toSkelToks s)) = encTokList (toSkelToks (step0aSkel s)) := by
  let rr : DLALSkel → Option DLALSkel
    | .appLin (.lamLin b) a => some (substLin0Skel a b)
    | .appImp (.lamImp b) impSrc a => some (substImp0Skel impSrc a b)
    | .tApp (.tLam b) => some b
    | _ => none
  refine scan0TokW_gen_enc contractHead0aTokW rr findStep0aSkel? findPara0aSkel
    (fun t t' suf h => contractHead0aTokW_hit t t' suf h)
    (fun t suf h => contractHead0aTokW_miss t suf
      (fun b a heq => by subst heq; cases h)
      (fun b s' a heq => by subst heq; cases h)
      (fun b heq => by subst heq; cases h))
    contractHead0aTokW_miss_arg
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ => ⟨rfl, rfl⟩)
    (fun f a => by cases f <;> rfl)
    (fun _ => ⟨rfl, rfl⟩)
    (fun f _ _ => by cases f <;> rfl)
    (fun _ _ => rfl)
    (fun _ => ⟨rfl, rfl⟩)
    (fun f => by cases f <;> rfl)
    (fun _ _ => rfl)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) s

/-! ### Phase 0b: `betaParaPara` Root Contractor & Scanner -/

private def listLenStepW (acc : Word) : Word :=
  let rem := fstWord acc; let out := sndWord acc
  if rem.isEmpty then acc else pairWord (sndWord rem) (true :: out)

private def listLenW (xs : Word) : Word :=
  sndWord (Nat.iterate listLenStepW xs.length (pairWord xs []))

private theorem listLenW_encWordList (xs : List Word) : listLenW (encWordList xs) = encNat xs.length := by
  suffices ∀ (ys : List Word) (acc : List Bool) (n : Nat), ys.length ≤ n →
      Nat.iterate listLenStepW n (pairWord (encWordList ys) acc) =
        pairWord [] (encNat ys.length ++ acc) by
    simpa only [listLenW, sndWord_pairWord, List.append_nil] using
      congrArg sndWord (this xs [] (encWordList xs).length (encWordList_length_ge xs))
  intro ys; induction ys with
  | nil =>
      intro acc n _
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply]; simpa only [listLenStepW, fstWord_pairWord,
          encWordList, List.map_nil, List.isEmpty_nil, ↓reduceIte] using ih (Nat.zero_le _)
  | cons y ys ih =>
      intro acc n hn; cases n with
      | zero => simp at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          sdec [listLenStepW, encWordList_cons_eq]
          rw [ih (true :: acc) n' (by simp only [List.length_cons] at hn; omega)]
          simp only [encNat, List.replicate_succ', List.append_assoc, List.singleton_append]

private theorem core_listLenW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => listLenW (f x)) := by
  have hrm := core_fst_of core_fst; have hout := core_snd_of core_fst
  have hstep : CorePolyTimeFn (fun p => listLenStepW (fstWord p)) :=
    (core_iteBool (core_isNil_of hrm) core_fst
      (core_pair (core_snd_of hrm) (core_consBit_of hout true))).of_eq fun _ => rfl
  have hbase : CorePolyTimeFn listLenW :=
    core_snd_of (core_iter_env (step := fun a _ => listLenStepW a) core_id (core_pair core_id (core_const [])) hstep
      (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length)
      3 1 (fun u => ⟨u, [], rfl, Nat.le_refl _⟩)
      (fun u acc ⟨rem, out, hacc, hlen⟩ => by
        subst hacc
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        unfold listLenStepW; cases rem with
        | nil => exact ⟨[], out, by sdec, hlen⟩
        | cons b bs =>
            have hlt := pairWord_decomp_lt (z := b :: bs) (List.cons_ne_nil _ _)
            simp only [List.length_cons] at hlt hlen
            exact ⟨sndWord (b :: bs), true :: out, by sdec, by simp only [List.length_cons]; omega⟩))
  exact core_comp hbase hf

private def flattenRevStepW (acc : Word) : Word :=
  let rem := fstWord acc; let out := sndWord acc
  if rem.isEmpty then acc else pairWord (sndWord rem) (appendListW (fstWord rem) out)

private def flattenRevAppendW (revItems tailToks : Word) : Word :=
  sndWord (Nat.iterate flattenRevStepW revItems.length (pairWord revItems tailToks))

private def flattenTokListsAppendW (items tailToks : Word) : Word :=
  flattenRevAppendW (revListW items) tailToks

private theorem flattenRevAppendW_encTokList (revItems : List (List SkelTok)) (suf : List SkelTok) :
    flattenRevAppendW (encTokListList revItems) (encTokList suf) =
      encTokList (revItems.reverse.flatten ++ suf) := by
  suffices ∀ (xs : List (List SkelTok)) (out : List SkelTok) (n : Nat), xs.length ≤ n →
      Nat.iterate flattenRevStepW n (pairWord (encTokListList xs) (encTokList out)) =
        pairWord [] (encTokList (xs.reverse.flatten ++ out)) by
    simpa only [flattenRevAppendW, sndWord_pairWord] using
      congrArg sndWord (this revItems suf (encTokListList revItems).length
        (by simpa only [encTokListList, List.length_map] using encWordList_length_ge (revItems.map encTokList)))
  intro xs; induction xs with
  | nil =>
      intro out n _
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply]; simpa only [flattenRevStepW, fstWord_pairWord,
          encTokListList, encWordList, List.map_nil, List.isEmpty_nil, ↓reduceIte] using ih (Nat.zero_le _)
  | cons x xs ih =>
      intro out n hn; cases n with
      | zero => simp at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]
          sdec [flattenRevStepW, encTokListList, List.map_cons, encWordList_cons_eq, appendListW_encTokList]
          have h1 := ih (x ++ out) n' (by simp only [List.length_cons] at hn; omega)
          dsimp only [encTokListList] at h1 ⊢
          simpa only [List.reverse_cons, List.flatten_append, List.flatten_singleton, List.append_assoc] using h1

private theorem flattenTokListsAppendW_encTokList (items : List (List SkelTok)) (suf : List SkelTok) :
    flattenTokListsAppendW (encTokListList items) (encTokList suf) =
      encTokList (items.flatten ++ suf) := by
  unfold flattenTokListsAppendW
  have hrev : revListW (encTokListList items) = encTokListList items.reverse := by
    simp only [encTokListList, revListW_encWordList, ← List.map_reverse]
  rw [hrev, flattenRevAppendW_encTokList, List.reverse_reverse]

private theorem core_flattenRevAppendW {frev ftl : Word → Word}
    (hrev : CorePolyTimeFn frev) (htl : CorePolyTimeFn ftl) :
    CorePolyTimeFn (fun x => flattenRevAppendW (frev x) (ftl x)) := by
  have hrm := core_fst_of core_fst; have hout := core_snd_of core_fst
  have hstep : CorePolyTimeFn (fun p => flattenRevStepW (fstWord p)) :=
    (core_iteBool (core_isNil_of hrm) core_fst
      (core_pair (core_snd_of hrm) (core_appendList (core_fst_of hrm) hout))).of_eq fun _ => rfl
  have hbase : CorePolyTimeFn (fun u => flattenRevAppendW (fstWord u) (sndWord u)) :=
    core_snd_of (core_iter_env (step := fun a _ => flattenRevStepW a) core_fst
      (core_pair core_fst core_snd) hstep
      (fun u acc => ∃ rem out, acc = pairWord rem out ∧
        rem.length + out.length ≤ (fstWord u).length + (sndWord u).length)
      3 1 (fun u => ⟨fstWord u, sndWord u, rfl, Nat.le_refl _⟩)
      (fun u acc ⟨rem, out, hacc, hlen⟩ => by
        subst hacc
        have hpu := pairWord_decomp_le u
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        unfold flattenRevStepW; cases rem with
        | nil => exact ⟨[], out, by sdec, hlen⟩
        | cons b bs =>
            have hlt := pairWord_decomp_lt (z := b :: bs) (List.cons_ne_nil _ _)
            have hap := appendListW_len_le (fstWord (b :: bs)) out
            exact ⟨sndWord (b :: bs), appendListW (fstWord (b :: bs)) out, by sdec, by omega⟩))
  exact (core_comp hbase (core_pair hrev htl)).of_eq fun _ => by sdec

private theorem core_flattenTokListsAppendW {fitems ftl : Word → Word}
    (hitems : CorePolyTimeFn fitems) (htl : CorePolyTimeFn ftl) :
    CorePolyTimeFn (fun x => flattenTokListsAppendW (fitems x) (ftl x)) :=
  core_flattenRevAppendW (core_revList hitems) htl

private def splitItemParaW (item : Word) : Word :=
  let itemTail := sndWord item
  let uLen := drop4W (fstWord itemTail)
  let sp := splitManySubtreesW uLen (sndWord itemTail)
  pairWord uLen (pairWord (fstWord sp) (sndWord sp))

private theorem core_splitItemParaW : CorePolyTimeFn splitItemParaW := by
  have hitail := core_snd
  have hulen := core_drop4_of (core_fst_of hitail)
  have hsp := core_splitManySubtrees hulen (core_snd_of hitail)
  exact (core_pair hulen (core_pair (core_fst_of hsp) (core_snd_of hsp))).of_eq fun _ => rfl

private def findTopParaArgStepW (acc : Word) : Word :=
  let hit := fstWord acc
  let revPre := fstWord (sndWord acc)
  let preLen := fstWord (sndWord (sndWord acc))
  let rem := fstWord (sndWord (sndWord (sndWord acc)))
  let restData := sndWord (sndWord (sndWord (sndWord acc)))
  if !hit.isEmpty || rem.isEmpty then acc
  else
    let item := fstWord rem
    let rem' := sndWord rem
    let itemTail := sndWord item
    if !itemTail.isEmpty && (take4W (fstWord itemTail) == encTag4 6) then
      let spI := splitItemParaW item
      pairWord [true] (pairWord revPre (pairWord preLen (pairWord []
        (pairWord (fstWord spI) (pairWord (fstWord (sndWord spI)) (pairWord (sndWord (sndWord spI)) rem'))))))
    else
      pairWord [] (pairWord (pairWord item revPre) (pairWord (true :: preLen) (pairWord rem' restData)))

private def findTopParaArgW (items : Word) : Word :=
  Nat.iterate findTopParaArgStepW items.length
    (pairWord [] (pairWord [] (pairWord [] (pairWord items (pairWord [] (pairWord [] (pairWord [] [])))))))

private theorem core_findTopParaArgW {fitems : Word → Word} (hitems : CorePolyTimeFn fitems) :
    CorePolyTimeFn (fun x => findTopParaArgW (fitems x)) := by
  have hacc := core_fst
  have hhit := core_fst_of hacc
  have hrp := core_fst_of (core_snd_of hacc)
  have hpl := core_fst_of (core_snd_of (core_snd_of hacc))
  have hrem := core_fst_of (core_snd_of (core_snd_of (core_snd_of hacc)))
  have hdata := core_snd_of (core_snd_of (core_snd_of (core_snd_of hacc)))
  have hitem := core_fst_of hrem
  have hrem' := core_snd_of hrem
  have hitail := core_snd_of hitem
  have hspI := core_comp core_splitItemParaW hitem
  have hstep : CorePolyTimeFn (fun p => findTopParaArgStepW (fstWord p)) :=
    (core_iteBool (core_orBool (core_isNonEmpty hhit) (core_isNil_of hrem)) hacc
      (core_iteBool (core_andBool (core_isNonEmpty hitail) (core_tagEq (core_fst_of hitail) 6))
        (core_pair (core_const [true]) (core_pair hrp (core_pair hpl (core_pair (core_const [])
          (core_pair (core_fst_of hspI) (core_pair (core_fst_of (core_snd_of hspI))
            (core_pair (core_snd_of (core_snd_of hspI)) hrem')))))))
        (core_pair (core_const []) (core_pair (core_pair hitem hrp)
          (core_pair (core_consBit_of hpl true) (core_pair hrem' hdata)))))).of_eq fun _ => rfl
  rcases core_splitItemParaW with ⟨wsp⟩
  have hbase : CorePolyTimeFn findTopParaArgW :=
    core_iter_env (step := fun a _ => findTopParaArgStepW a) core_id
      (core_pair (core_const []) (core_pair (core_const []) (core_pair (core_const [])
        (core_pair core_id (core_const (pairWord [] (pairWord [] (pairWord [] []))))))))
      hstep
      (fun u acc => ∃ (dn : Bool) (rp pl rm rd : Word),
        acc = pairWord (if dn then [true] else []) (pairWord rp (pairWord pl (pairWord rm rd))) ∧
        (dn = false → rp.length + rm.length ≤ u.length ∧ pl.length + rm.length ≤ u.length ∧ rd.length ≤ 10) ∧
        (dn = true → rm = [] ∧ rp.length ≤ u.length ∧ pl.length ≤ u.length ∧
          rd.length ≤ 4 * (u.length + 1) + 4 * wsp.coeff * (u.length + 1) ^ wsp.deg))
      (4 * wsp.coeff + 80) (wsp.deg + 1)
      (fun u => ⟨false, [], [], u, pairWord [] (pairWord [] (pairWord [] [])), rfl,
        fun _ => ⟨by simp, by simp, by decide⟩,
        fun h => absurd h Bool.false_ne_true⟩)
      (fun u acc ⟨dn, rp, pl, rm, rd, hacc, hnf, htr⟩ => by
        subst hacc
        have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
        have hpow : (u.length + 1) ^ wsp.deg ≤ (u.length + 1) ^ (wsp.deg + 1) :=
          Nat.pow_le_pow_right hn (by omega)
        have hlin : u.length + 1 ≤ (u.length + 1) ^ (wsp.deg + 1) :=
          Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hn (by omega))
        have h1p : 1 ≤ (u.length + 1) ^ (wsp.deg + 1) := Nat.le_trans hn hlin
        refine ⟨?_, ?_⟩
        · cases dn
          · obtain ⟨h1, h2, h3⟩ := hnf rfl
            rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length]
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
            have h80 : (4 * wsp.coeff + 80) * (u.length + 1) ^ (wsp.deg + 1) ≥
                80 * (u.length + 1) ^ (wsp.deg + 1) :=
              Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
            omega
          · obtain ⟨hrm0, h1, h2, h3⟩ := htr rfl
            subst hrm0
            rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length]
            simp only [↓reduceIte, List.length_singleton, List.length_nil]
            have hm1 : 4 * wsp.coeff * (u.length + 1) ^ wsp.deg ≤
                4 * wsp.coeff * (u.length + 1) ^ (wsp.deg + 1) := by
              rw [Nat.mul_assoc 4 wsp.coeff, Nat.mul_assoc 4 wsp.coeff]
              exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hpow)
            have hm2 : (4 * wsp.coeff + 80) * (u.length + 1) ^ (wsp.deg + 1) =
                4 * wsp.coeff * (u.length + 1) ^ (wsp.deg + 1) + 80 * (u.length + 1) ^ (wsp.deg + 1) := by
              rw [Nat.add_mul]
            omega
        · unfold findTopParaArgStepW
          cases dn
          · cases hrm0 : rm with
            | nil =>
                refine ⟨false, rp, pl, [], rd, by sdec, fun _ => by rw [hrm0] at hnf; exact hnf rfl,
                  fun h => absurd h Bool.false_ne_true⟩
            | cons rb rbs =>
                obtain ⟨h1, h2, h3⟩ := hnf rfl
                rw [hrm0] at h1 h2
                have hlt := pairWord_decomp_lt (z := rb :: rbs) (List.cons_ne_nil _ _)
                sdec
                by_cases hhit : (!(sndWord (fstWord (rb :: rbs))).isEmpty &&
                    (take4W (fstWord (sndWord (fstWord (rb :: rbs)))) == encTag4 6)) = true
                · simp only [hhit, ↓reduceIte]
                  refine ⟨true, rp, pl, [], _, rfl, fun h => absurd h (fun h => by cases h),
                    fun _ => ⟨rfl, by omega, by omega, ?_⟩⟩
                  have hitem_le : (fstWord (rb :: rbs)).length ≤ u.length := by omega
                  have hsp_w : (splitItemParaW (fstWord (rb :: rbs))).length ≤
                      wsp.coeff * (u.length + 1) ^ wsp.deg :=
                    Nat.le_trans (wsp.len_le (fstWord (rb :: rbs)))
                      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
                  have h4sp : 4 * (splitItemParaW (fstWord (rb :: rbs))).length ≤
                      4 * wsp.coeff * (u.length + 1) ^ wsp.deg := by
                    rw [Nat.mul_assoc 4 wsp.coeff]
                    exact Nat.mul_le_mul_left 4 hsp_w
                  have hd1 := pairWord_decomp_le (splitItemParaW (fstWord (rb :: rbs)))
                  have hd2 := pairWord_decomp_le (sndWord (splitItemParaW (fstWord (rb :: rbs))))
                  have hrm'_le : (sndWord (rb :: rbs)).length ≤ u.length := by omega
                  rw [pairWord_length, pairWord_length, pairWord_length]
                  omega
                · simp only [hhit, Bool.false_eq_true, ↓reduceIte]
                  simp only [List.length_cons] at h1 h2 hlt
                  refine ⟨false, pairWord (fstWord (rb :: rbs)) rp, true :: pl, sndWord (rb :: rbs), rd, rfl,
                    fun _ => ⟨by rw [pairWord_length]; omega, by simp only [List.length_cons]; omega, h3⟩,
                    fun h => absurd h Bool.false_ne_true⟩
          · refine ⟨true, rp, pl, rm, rd, by sdec, fun h => absurd h (fun h => by cases h), fun _ => htr rfl⟩)
  exact core_comp hbase hitems

private theorem findTopParaArgStepW_done (k : Nat) (rp pl rm rd : Word) :
    Nat.iterate findTopParaArgStepW k (pairWord [true] (pairWord rp (pairWord pl (pairWord rm rd)))) =
      pairWord [true] (pairWord rp (pairWord pl (pairWord rm rd))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa only [findTopParaArgStepW, fstWord_pairWord, List.isEmpty_cons, Bool.not_false, Bool.true_or,
        ↓reduceIte] using ih

private theorem flatten_map_toSkelTokArg :
    ∀ xs : List (Sum Nat DLALSkel), (xs.map toSkelTokArg).flatten = toSkelToksArgs xs
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.flatten_cons, toSkelToksArgs_cons, flatten_map_toSkelTokArg xs]

private theorem findTopParaArgStepW_rem_nil (k : Nat) (rp pl rd : Word) :
    Nat.iterate findTopParaArgStepW k (pairWord [] (pairWord rp (pairWord pl (pairWord [] rd)))) =
      pairWord [] (pairWord rp (pairWord pl (pairWord [] rd))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa only [findTopParaArgStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil,
        Bool.not_true, Bool.false_or, Bool.or_true, ↓reduceIte] using ih

private theorem findTopParaArgW_enc (args : List (Sum Nat DLALSkel)) :
    match findTopParaArgSkel [] args with
    | none =>
        (fstWord (findTopParaArgW (encTokListList (args.map toSkelTokArg)))).isEmpty = true
    | some (pre, argsU, bu, post) =>
        findTopParaArgW (encTokListList (args.map toSkelTokArg)) =
          pairWord [true] (pairWord (encTokListList (pre.map toSkelTokArg).reverse)
            (pairWord (encNat pre.length) (pairWord []
              (pairWord (encNat argsU.length) (pairWord (encTokListList (argsU.map toSkelTokArg))
                (pairWord (encTokList (toSkelToks bu)) (encTokListList (post.map toSkelTokArg)))))))) := by
  have hspec : ∀ (as pre : List (Sum Nat DLALSkel)) (rd : Word),
      match findTopParaArgSkel pre as with
      | none =>
          ∃ rp pl,
            Nat.iterate findTopParaArgStepW as.length
              (pairWord [] (pairWord (encTokListList (pre.map toSkelTokArg).reverse)
                (pairWord (encNat pre.length) (pairWord (encTokListList (as.map toSkelTokArg)) rd)))) =
              pairWord [] (pairWord rp (pairWord pl (pairWord [] rd)))
      | some (pre', argsU, bu, post) =>
          ∃ k ≤ as.length,
            Nat.iterate findTopParaArgStepW k
              (pairWord [] (pairWord (encTokListList (pre.map toSkelTokArg).reverse)
                (pairWord (encNat pre.length) (pairWord (encTokListList (as.map toSkelTokArg)) rd)))) =
              pairWord [true] (pairWord (encTokListList (pre'.map toSkelTokArg).reverse)
                (pairWord (encNat pre'.length) (pairWord []
                  (pairWord (encNat argsU.length) (pairWord (encTokListList (argsU.map toSkelTokArg))
                    (pairWord (encTokList (toSkelToks bu)) (encTokListList (post.map toSkelTokArg)))))))) := by
    intro as
    induction as with
    | nil =>
        intro pre rd
        exact ⟨_, _, rfl⟩
    | cons x rest ih =>
        intro pre rd
        have hstep_miss : ∀ t : Sum Nat DLALSkel, (∀ aU bU, t ≠ .inr (.para aU bU)) →
            findTopParaArgStepW (pairWord [] (pairWord (encTokListList (pre.map toSkelTokArg).reverse)
              (pairWord (encNat pre.length) (pairWord (encTokListList ((t :: rest).map toSkelTokArg)) rd)))) =
              pairWord [] (pairWord (encTokListList ((pre ++ [t]).map toSkelTokArg).reverse)
                (pairWord (encNat (pre ++ [t]).length)
                  (pairWord (encTokListList (rest.map toSkelTokArg)) rd))) := by
          intro t hnt
          have hf : (!(sndWord (encTokList (toSkelTokArg t))).isEmpty &&
              (take4W (fstWord (sndWord (encTokList (toSkelTokArg t)))) == encTag4 6)) = false := by
            cases t with
            | inl k =>
                have h1 : encTokList (toSkelTokArg (.inl k)) = pairWord (encTok (.argInl k)) [] :=
                  encTokList_singleton _
                rw [h1, sndWord_pairWord, List.isEmpty_nil, Bool.not_true, Bool.false_and]
            | inr u =>
                obtain ⟨tk, urest, hu, htk⟩ := toSkelToks_cons u
                have hne6 : tk.tag ≠ 6 := by
                  cases u with
                  | para aU bU => exact absurd rfl (hnt aU bU)
                  | appImp _ s0 _ => cases s0 <;> simp_all [SkelTok.tag]
                  | _ => all_goals (subst htk; simp [SkelTok.tag])
                have h1 : encTokList (toSkelTokArg (.inr u)) =
                    pairWord (encTok .argInr) (pairWord (encTok tk) (encTokList urest)) := by
                  rw [toSkelTokArg, hu, encTokList_cons_eq, encTokList_cons_eq]
                have hbeq := take4_beq_false (t := tk) (k := 6) (by rwa [Nat.min_eq_left (by decide : 6 ≤ 10)])
                rw [h1, sndWord_pairWord, fstWord_pairWord, hbeq, Bool.and_false]
          have hcat : pairWord (encTokList (toSkelTokArg t)) (encTokListList (pre.map toSkelTokArg).reverse) =
              encTokListList ((pre ++ [t]).map toSkelTokArg).reverse := by
            rw [List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
              List.singleton_append]
            rfl
          have hlen : (true :: encNat pre.length) = encNat (pre ++ [t]).length := by
            simp [encNat, List.length_append, List.replicate_succ]
          have hrem : encTokListList ((t :: rest).map toSkelTokArg) =
              pairWord (encTokList (toSkelTokArg t)) (encTokListList (rest.map toSkelTokArg)) := by
            simp only [encTokListList, List.map_cons, encWordList_cons_eq]
          rw [hrem]
          unfold findTopParaArgStepW
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, Bool.not_true,
            pairWord_isEmpty_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hf, hcat, hlen]
        cases x with
        | inl k =>
            have hs1 := hstep_miss (.inl k) (fun _ _ h => by cases h)
            have ih' := ih (pre ++ [.inl k]) rd
            dsimp only [findTopParaArgSkel]
            cases hp : findTopParaArgSkel (pre ++ [.inl k]) rest with
            | none =>
                rw [hp] at ih'
                rcases ih' with ⟨rp', pl', hit⟩
                refine ⟨rp', pl', ?_⟩
                rw [List.length_cons, Function.iterate_succ_apply, hs1]
                exact hit
            | some r =>
                rcases r with ⟨pre', argsU, bu, post⟩
                rw [hp] at ih'
                rcases ih' with ⟨m, hm, hit⟩
                refine ⟨m + 1, by simp [hm], ?_⟩
                rw [Function.iterate_succ_apply, hs1]
                exact hit
        | inr u =>
            by_cases hpara : ∃ argsU bu, u = .para argsU bu
            · rcases hpara with ⟨argsU, bu, rfl⟩
              dsimp only [findTopParaArgSkel]
              refine ⟨1, by simp, ?_⟩
              rw [Function.iterate_one]
              have hitemU : encTokList (toSkelTokArg (.inr (.para argsU bu))) =
                  pairWord (encTok .argInr) (pairWord (encTok (.para argsU.length))
                    (encTokList (toSkelToksArgs argsU ++ toSkelToks bu))) := by
                have h1 : toSkelTokArg (.inr (.para argsU bu)) =
                    .argInr :: .para argsU.length :: (toSkelToksArgs argsU ++ toSkelToks bu) := rfl
                rw [h1, encTokList_cons_eq, encTokList_cons_eq]
              have hsplitU : splitItemParaW (encTokList (toSkelTokArg (.inr (.para argsU bu)))) =
                  pairWord (encNat argsU.length) (pairWord (encTokListList (argsU.map toSkelTokArg))
                    (encTokList (toSkelToks bu))) := by
                rw [hitemU]
                sdec [splitItemParaW, drop4W_encTok, SkelTok.payload, splitManySubtreesW_args_enc]
              have hremU : encTokListList ((Sum.inr (DLALSkel.para argsU bu) :: rest).map toSkelTokArg) =
                  pairWord (encTokList (toSkelTokArg (.inr (.para argsU bu))))
                    (encTokListList (rest.map toSkelTokArg)) := by
                simp only [encTokListList, List.map_cons, encWordList_cons_eq]
              rw [hremU]
              unfold findTopParaArgStepW
              simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, Bool.not_true,
                pairWord_isEmpty_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
              rw [hitemU, sndWord_pairWord, pairWord_isEmpty_eq_false, Bool.not_false, fstWord_pairWord,
                take4_beq_k6, SkelTok.tag]
              simp [← hitemU, hsplitU]
            · have hneP : ∀ (aU : List (Sum Nat DLALSkel)) (bU : DLALSkel),
                  (Sum.inr u : Sum Nat DLALSkel) ≠ Sum.inr (DLALSkel.para aU bU) :=
                fun aU bU h => hpara ⟨aU, bU, by simp only [Sum.inr.injEq] at h; exact h⟩
              have hs1 := hstep_miss (.inr u) hneP
              have ih' := ih (pre ++ [.inr u]) rd
              have hnone : findTopParaArgSkel pre (.inr u :: rest) =
                  findTopParaArgSkel (pre ++ [.inr u]) rest := by
                cases u with
                | para aU bU => exact absurd ⟨aU, bU, rfl⟩ hpara
                | _ => rfl
              rw [hnone]
              cases hp : findTopParaArgSkel (pre ++ [.inr u]) rest with
              | none =>
                  rw [hp] at ih'; rcases ih' with ⟨rp', pl', hit⟩
                  refine ⟨rp', pl', ?_⟩; rw [List.length_cons, Function.iterate_succ_apply, hs1]; exact hit
              | some r =>
                  rcases r with ⟨pre', argsU, bu, post⟩; rw [hp] at ih'; rcases ih' with ⟨m, hm, hit⟩
                  refine ⟨m + 1, by simp [hm], ?_⟩; rw [Function.iterate_succ_apply, hs1]; exact hit
  have hge : args.length ≤ (encTokListList (args.map toSkelTokArg)).length := by
    simpa only [encTokListList, List.length_map] using
      encWordList_length_ge ((args.map toSkelTokArg).map encTokList)
  have h0 := hspec args [] (pairWord [] (pairWord [] (pairWord [] [])))
  unfold findTopParaArgW
  have hinit : pairWord [] (pairWord [] (pairWord [] (pairWord (encTokListList (args.map toSkelTokArg))
        (pairWord [] (pairWord [] (pairWord [] [])))))) =
      pairWord [] (pairWord (encTokListList (([] : List (Sum Nat DLALSkel)).map toSkelTokArg).reverse)
        (pairWord (encNat ([] : List (Sum Nat DLALSkel)).length)
          (pairWord (encTokListList (args.map toSkelTokArg))
            (pairWord [] (pairWord [] (pairWord [] [])))))) := rfl
  rw [hinit]
  cases hp : findTopParaArgSkel [] args with
  | none =>
      rw [hp] at h0
      rcases h0 with ⟨rp', pl', hit⟩
      have hsp : (encTokListList (args.map toSkelTokArg)).length =
          ((encTokListList (args.map toSkelTokArg)).length - args.length) + args.length := by omega
      rw [hsp, Function.iterate_add_apply, hit, findTopParaArgStepW_rem_nil,
        fstWord_pairWord, List.isEmpty_nil]
  | some r =>
      rcases r with ⟨pre, argsU, bu, post⟩
      rw [hp] at h0
      rcases h0 with ⟨k, hk, hit⟩
      have hsp : (encTokListList (args.map toSkelTokArg)).length =
          ((encTokListList (args.map toSkelTokArg)).length - k) + k := by omega
      rw [hsp, Function.iterate_add_apply, hit, findTopParaArgStepW_done]

private def contractHead0bTokW (rem : Word) : Word :=
  let tok0 := fstWord rem
  let rm1 := sndWord rem
  if !(take4W tok0 == encTag4 6) then pairWord [false] []
  else
    let totalLen := drop4W tok0
    let spArgs := splitManySubtreesW totalLen rm1
    let res := findTopParaArgW (fstWord spArgs)
    if (fstWord res).isEmpty then pairWord [false] []
    else
      let spB := splitSubtreeW (sndWord spArgs)
      let bW := fstWord spB; let sufW := sndWord spB
      let r1 := sndWord res
      let revPre := fstWord r1
      let preLen := fstWord (sndWord r1)
      let r3 := sndWord (sndWord (sndWord r1))
      let uLen := fstWord r3
      let argsU := fstWord (sndWord r3)
      let buW := fstWord (sndWord (sndWord r3))
      let post := sndWord (sndWord (sndWord r3))
      let postLen := subNatW (subNatW totalLen preLen) [true]
      let newLen := preLen ++ uLen ++ postLen
      let newArgs := flattenRevAppendW revPre (flattenTokListsAppendW argsU (flattenTokListsAppendW post []))
      let newBody := paraMergeTokW preLen uLen buW bW
      pairWord [true] (pairWord (encTag4 6 ++ newLen) (appendListW newArgs (appendListW newBody sufW)))

private theorem core_contractHead0bTokW : CorePolyTimeFn contractHead0bTokW := by
  have htok0 := core_fst; have hrm1 := core_snd
  have htotal := core_drop4_of htok0
  have hspArgs := core_splitManySubtrees htotal hrm1
  have hres := core_findTopParaArgW (core_fst_of hspArgs)
  have hspB := core_splitSubtree (core_snd_of hspArgs)
  have hbW := core_fst_of hspB; have hsufW := core_snd_of hspB
  have hr1 := core_snd_of hres
  have hrevPre := core_fst_of hr1
  have hpreLen := core_fst_of (core_snd_of hr1)
  have hr3 := core_snd_of (core_snd_of (core_snd_of hr1))
  have huLen := core_fst_of hr3
  have hargsU := core_fst_of (core_snd_of hr3)
  have hbuW := core_fst_of (core_snd_of (core_snd_of hr3))
  have hpost := core_snd_of (core_snd_of (core_snd_of hr3))
  have hpostLen := core_subNat (core_subNat htotal hpreLen) (core_const [true])
  have hnewLen := core_append (core_append hpreLen huLen) hpostLen
  have hnewArgs := core_flattenRevAppendW hrevPre
    (core_flattenTokListsAppendW hargsU (core_flattenTokListsAppendW hpost (core_const [])))
  have hnewBody := core_paraMergeTokW hpreLen huLen hbuW hbW
  exact (core_iteBool (core_notBool (core_tagEq htok0 6)) (core_const (pairWord [false] []))
    (core_iteBool (core_isNil_of (core_fst_of hres)) (core_const (pairWord [false] []))
      (core_pair (core_const [true])
        (core_pair (core_append (core_const (encTag4 6)) hnewLen)
          (core_appendList hnewArgs (core_appendList hnewBody hsufW)))))).of_eq fun _ => rfl

/-- Word-level Phase-0b single-step function realizing `step0bSkel`. -/
def step0bTokW (ts : Word) : Word := scan0TokW contractHead0bTokW ts

/-- `step0bTokW` is in `CorePolyTimeFn`. -/
theorem core_step0bTokW : CorePolyTimeFn step0bTokW := core_scan0TokW core_contractHead0bTokW

private theorem findTopParaArgSkel_mem :
    ∀ (as pre : List (Sum Nat DLALSkel)) {pre' argsU bu post},
      findTopParaArgSkel pre as = some (pre', argsU, bu, post) →
      pre ++ as = pre' ++ .inr (.para argsU bu) :: post
  | [], _, _, _, _, _, h => by cases h
  | .inl k :: rest, pre, _, _, _, _, h => by
      have ih := findTopParaArgSkel_mem rest (pre ++ [.inl k]) h
      simpa [List.append_assoc] using ih
  | .inr u :: rest, pre, pre', argsU, bu, post, h => by
      cases u with
      | para aU bU =>
          dsimp only [findTopParaArgSkel] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
      | _ =>
          all_goals
            have ih := findTopParaArgSkel_mem rest (pre ++ [.inr _]) h
            simpa [List.append_assoc] using ih

private theorem contractHead0bTokW_hit (s s' : DLALSkel) (suf : List SkelTok)
    (h : (match s with
      | .para args b =>
          (findTopParaArgSkel [] args).map (fun r =>
            DLALSkel.para (r.1 ++ r.2.1 ++ r.2.2.2) (paraMergeLinSkel r.1.length r.2.1.length r.2.2.1 b))
      | _ => none) = some s') :
    contractHead0bTokW (encTokList (toSkelToks s ++ suf)) =
      pairWord [true] (encTokList (toSkelToks s' ++ suf)) := by
  have htag6 : ∀ n : Nat, (take4W (encTok (.para n)) == encTag4 6) = true := fun _ => by
    rw [take4_beq]; rfl
  cases s with
  | para args b =>
      dsimp only at h
      cases htop : findTopParaArgSkel [] args with
      | none => rw [htop] at h; cases h
      | some r =>
          rcases r with ⟨pre, argsU, bu, post⟩
          rw [htop] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          have hmem := findTopParaArgSkel_mem args [] htop
          have hlen_tot : args.length = pre.length + (1 + post.length) := by
            have h1 := congrArg List.length hmem
            simp only [List.nil_append, List.length_append, List.length_cons] at h1
            omega
          have hpostLen : subNatW (subNatW (encNat args.length) (encNat pre.length)) [true] =
              encNat post.length := by
            have h1 : ([true] : Word) = encNat 1 := rfl
            rw [h1, subNatW_encNat, subNatW_encNat]
            congr 1; omega
          have hres := findTopParaArgW_enc args
          rw [htop] at hres
          have hflat : flattenRevAppendW (encTokListList (pre.map toSkelTokArg).reverse)
              (flattenTokListsAppendW (encTokListList (argsU.map toSkelTokArg))
                (flattenTokListsAppendW (encTokListList (post.map toSkelTokArg)) [])) =
              encTokList (toSkelToksArgs (pre ++ argsU ++ post)) := by
            have h0 : ([] : Word) = encTokList [] := rfl
            rw [h0, flattenTokListsAppendW_encTokList, List.append_nil, flattenTokListsAppendW_encTokList,
              flattenRevAppendW_encTokList, List.reverse_reverse, ← List.flatten_append,
              ← List.flatten_append, ← List.map_append, ← List.map_append, ← List.append_assoc,
              flatten_map_toSkelTokArg]
          have hnewLen : encNat pre.length ++ encNat argsU.length ++ encNat post.length =
              encNat (pre ++ (argsU ++ post)).length := by
            rw [encNat_add, encNat_add, List.length_append, List.length_append, Nat.add_assoc]
          have htokPara : encTag4 6 ++ encNat (pre ++ (argsU ++ post)).length =
              encTok (.para (pre ++ (argsU ++ post)).length) := rfl
          sdec [contractHead0bTokW, toSkelToks, List.cons_append, List.append_assoc,
            encTokList_cons_eq, htag6, drop4W_encTok, SkelTok.payload,
            splitManySubtreesW_args_enc, hres, splitSubtreeW_enc, hpostLen, hnewLen, htokPara, hflat,
            paraMergeTokW_enc, appendListW_encTokList]
  | _ => all_goals cases h

private theorem toSkelToks_nonPara_tag_ne_6 (s : DLALSkel) (hn : ∀ args b, s ≠ .para args b) :
    ∃ tk rest, toSkelToks s = tk :: rest ∧ tk.tag ≠ 6 := by
  cases s with
  | para args b => exact absurd rfl (hn args b)
  | var i => exact ⟨_, _, rfl, by simp [SkelTok.tag]⟩
  | lamLin _ => exact ⟨_, _, rfl, by decide⟩
  | appLin _ _ => exact ⟨_, _, rfl, by decide⟩
  | lamImp _ => exact ⟨_, _, rfl, by decide⟩
  | appImp _ s0 _ => cases s0 <;> exact ⟨_, _, rfl, by simp [SkelTok.tag]⟩
  | tLam _ => exact ⟨_, _, rfl, by decide⟩
  | tApp _ => exact ⟨_, _, rfl, by decide⟩

private theorem contractHead0bTokW_miss (s : DLALSkel) (suf : List SkelTok)
    (h : (match s with
      | .para args b =>
          (findTopParaArgSkel [] args).map (fun r =>
            DLALSkel.para (r.1 ++ r.2.1 ++ r.2.2.2) (paraMergeLinSkel r.1.length r.2.1.length r.2.2.1 b))
      | _ => none) = none) :
    fstWord (contractHead0bTokW (encTokList (toSkelToks s ++ suf))) = [false] := by
  have htag6 : ∀ n : Nat, (take4W (encTok (.para n)) == encTag4 6) = true := fun _ => by
    rw [take4_beq]; rfl
  have hne6 : ∀ (tk : SkelTok), tk.tag ≠ 6 → (take4W (encTok tk) == encTag4 6) = false :=
    fun tk ht => take4_beq_false (by rwa [Nat.min_eq_left (by decide : 6 ≤ 10)])
  by_cases hpara : ∃ args b, s = .para args b
  · rcases hpara with ⟨args, b, rfl⟩
    dsimp only at h
    cases htop : findTopParaArgSkel [] args with
    | some r => rw [htop] at h; cases h
    | none =>
        have hres := findTopParaArgW_enc args
        rw [htop] at hres
        have hnil : (fstWord (findTopParaArgW (encTokListList (args.map toSkelTokArg)))).isEmpty = true := hres
        sdec [contractHead0bTokW, toSkelToks, List.cons_append, List.append_assoc,
          encTokList_cons_eq, htag6, drop4W_encTok, SkelTok.payload, splitManySubtreesW_args_enc, hnil]
  · obtain ⟨tk, rest, hs, htk⟩ := toSkelToks_nonPara_tag_ne_6 s (fun args b e => hpara ⟨args, b, e⟩)
    rw [hs, List.cons_append, encTokList_cons_eq]
    sdec [contractHead0bTokW, hne6 tk htk]

private theorem contractHead0bTokW_miss_arg (x : Sum Nat DLALSkel) (suf : List SkelTok) :
    fstWord (contractHead0bTokW (encTokList (toSkelTokArg x ++ suf))) = [false] := by
  have hne6 : ∀ (tk : SkelTok), tk.tag ≠ 6 → (take4W (encTok tk) == encTag4 6) = false :=
    fun tk ht => take4_beq_false (by rwa [Nat.min_eq_left (by decide : 6 ≤ 10)])
  cases x with
  | inl k =>
      rw [toSkelTokArg, List.singleton_append, encTokList_cons_eq]
      sdec [contractHead0bTokW, hne6 (.argInl k) (by simp [SkelTok.tag])]
  | inr u =>
      rw [toSkelTokArg, List.cons_append, encTokList_cons_eq]
      sdec [contractHead0bTokW, hne6 .argInr (by decide)]

private theorem findPara0bSkel_inr (b : DLALSkel) (pre : List (Sum Nat DLALSkel))
    (u : DLALSkel) (as : List (Sum Nat DLALSkel)) :
    findPara0bSkel b pre (.inr u :: as) =
      match findStep0bSkel? u with
      | some u' => some (.para (pre ++ .inr u' :: as) b)
      | none => findPara0bSkel b (pre ++ [.inr u]) as := rfl

/-- `step0bTokW` realizes `step0bSkel` on encoded preorder token lists. -/
theorem step0bTokW_enc (s : DLALSkel) :
    step0bTokW (encTokList (toSkelToks s)) = encTokList (toSkelToks (step0bSkel s)) := by
  let rr : DLALSkel → Option DLALSkel
    | .para args b =>
        (findTopParaArgSkel [] args).map fun r =>
          DLALSkel.para (r.1 ++ r.2.1 ++ r.2.2.2) (paraMergeLinSkel r.1.length r.2.1.length r.2.2.1 b)
    | _ => none
  refine scan0TokW_gen_enc contractHead0bTokW rr findStep0bSkel? findPara0bSkel
    contractHead0bTokW_hit
    contractHead0bTokW_miss
    contractHead0bTokW_miss_arg
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ => rfl)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl)
    (fun args b => by
      dsimp only [findStep0bSkel?, rr]
      cases htop : findTopParaArgSkel [] args <;> rfl)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ => rfl)
    (fun _ _ => rfl)
    (fun _ _ _ _ => rfl)
    findPara0bSkel_inr s

/-! ## Section 2: Stratified Depth-Bounded Box Normalizer (`normAtDepthTokCapW`) -/

private theorem inlCount0_renLin_local :
    (∀ t ρ, inlCount0 (renLin ρ t) = inlCount0 t) ∧
    (∀ as ρ, inlCount0Args (renLinArgs ρ as) = inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [renLin, renLinArgs, inlCount0, inlCount0Args, *]

private theorem inlCount0_renImp_local :
    (∀ t ρ, inlCount0 (renImp ρ t) = inlCount0 t) ∧
    (∀ as ρ, inlCount0Args (renImpArgs ρ as) = inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [renImp, renImpArgs, inlCount0, inlCount0Args, *]

private theorem inlCount0_tyRenameTerm_local :
    (∀ t ξ, inlCount0 (tyRenameTerm ξ t) = inlCount0 t) ∧
    (∀ as ξ, inlCount0Args (tyRenameTermArgs ξ as) = inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [tyRenameTerm, tyRenameTermArgs, inlCount0, inlCount0Args, *]

private theorem inlCount0_tySubstTerm_local :
    (∀ t σ, inlCount0 (tySubstTerm σ t) = inlCount0 t) ∧
    (∀ as σ, inlCount0Args (tySubstTermArgs σ as) = inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intros <;> simp [tySubstTerm, tySubstTermArgs, inlCount0, inlCount0Args, *]

private theorem inlCount0_substLin_of_occ_zero_local :
    (∀ (t : DLALTerm) (σ : Nat → DLALTerm),
      (∀ y, 0 < occLin y t → inlCount0 (σ y) = 0) → inlCount0 (substLin σ t) = inlCount0 t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (σ : Nat → DLALTerm),
      (∀ y, 0 < occLinArgs y as → inlCount0 (σ y) = 0) → inlCount0Args (substLinArgs σ as) = inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i σ hσ; simp only [substLin, inlCount0]; exact hσ i (by simp [occLin])
  · intro _ b ih σ hσ
    simp only [substLin, inlCount0]
    refine ih _ fun y hy => ?_
    cases y with
    | zero => rfl
    | succ n =>
        simp only [liftLinSubst, show ¬ n + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel, inlCount0_renLin_local.1]
        exact hσ n hy
  · intro f a ihf iha σ hσ
    simp only [substLin, inlCount0]
    rw [ihf σ (fun y hy => hσ y (by simp only [occLin]; omega)),
        iha σ (fun y hy => hσ y (by simp only [occLin]; omega))]
  · intro _ b ih σ hσ
    simp only [substLin, inlCount0]
    exact ih _ fun y hy => by simp only [shiftImpInLinSubst, inlCount0_renImp_local.1]; exact hσ y hy
  · intro f _ _ ihf _ σ hσ; exact ihf σ hσ
  · intro as _ ihas _ σ hσ; exact ihas σ hσ
  · intro b ih σ hσ
    simp only [substLin, inlCount0]
    refine ih _ fun y hy => ?_
    simpa [tyShiftTerm, inlCount0_tyRenameTerm_local.1] using hσ y hy
  · intro _ _ ih σ hσ; exact ih σ hσ
  · intro _ _; rfl
  · intro _ _ ihas σ hσ; simp only [substLinArgs, inlCount0Args]; rw [ihas σ hσ]
  · intro u as ihu ihas σ hσ
    simp only [substLinArgs, inlCount0Args]
    rw [ihu σ (fun y hy => hσ y (by simp only [occLinArgs]; omega)),
        ihas σ (fun y hy => hσ y (by simp only [occLinArgs]; omega))]

private theorem inlCount0_substLin0_le_local {a b : DLALTerm} (ho : occLin 0 b ≤ 1) :
    inlCount0 (substLin0 a b) ≤ inlCount0 a + inlCount0 b := by
  have hz : ∀ (t : DLALTerm) x (u : DLALTerm), occLin x t = 0 →
      inlCount0 (substLin (fun y => if y = x then u else .var (if y < x then y else y - 1)) t) = inlCount0 t :=
    fun t x u hx => inlCount0_substLin_of_occ_zero_local.1 t _ fun y hy => by
      have : y ≠ x := fun e => by subst e; omega
      simp [this, inlCount0]
  have hza : ∀ (as : List (Sum Nat DLALTerm)) x (u : DLALTerm), occLinArgs x as = 0 →
      inlCount0Args (substLinArgs (fun y => if y = x then u else .var (if y < x then y else y - 1)) as) =
        inlCount0Args as :=
    fun as x u hx => inlCount0_substLin_of_occ_zero_local.2 as _ fun y hy => by
      have : y ≠ x := fun e => by subst e; omega
      simp [this, inlCount0]
  have h :
      (∀ t (x : Nat) (u : DLALTerm), occLin x t ≤ 1 →
        inlCount0 (substLin (fun y => if y = x then u else .var (if y < x then y else y - 1)) t) ≤
          inlCount0 u + inlCount0 t) ∧
      (∀ as (x : Nat) (u : DLALTerm), occLinArgs x as ≤ 1 →
        inlCount0Args (substLinArgs (fun y => if y = x then u else .var (if y < x then y else y - 1)) as) ≤
          inlCount0 u + inlCount0Args as) := by
    refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i x u _; dsimp [substLin]; split_ifs <;> simp [inlCount0]
    · intro _ b ih x u hb
      have hcongr : liftLinSubst 1 (fun y => if y = x then u else .var (if y < x then y else y - 1)) =
          fun y => if y = x + 1 then renLin Nat.succ u else .var (if y < x + 1 then y else y - 1) := by
        funext y; cases y with
        | zero => rfl
        | succ n =>
            simp only [liftLinSubst, show ¬ n + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
            by_cases hn : n = x
            · subst hn; simp
            · simp only [hn, ↓reduceIte, show ¬ n + 1 = x + 1 by omega]
              by_cases hl : n < x
              · simp [hl, renLin, show n + 1 < x + 1 by omega]
              · simp only [hl, ↓reduceIte, renLin, show ¬ n + 1 < x + 1 by omega]; congr 2; omega
      simp only [substLin, hcongr, inlCount0]
      have := ih (x + 1) (renLin Nat.succ u) hb
      rwa [inlCount0_renLin_local.1] at this
    · intro f a ihf iha x u hocc
      simp only [occLin] at hocc; simp only [substLin, inlCount0]
      rcases Nat.eq_zero_or_pos (occLin x f) with hf0 | hfpos
      · have := hz f x u hf0; have := iha x u (by omega); omega
      · have := hza [] 0 u rfl; have := hz a x u (by omega); have := ihf x u (by omega); omega
    · intro _ b ih x u hb
      have hcongr : shiftImpInLinSubst (fun y => if y = x then u else .var (if y < x then y else y - 1)) =
          fun y => if y = x then renImp Nat.succ u else .var (if y < x then y else y - 1) := by
        funext y; dsimp [shiftImpInLinSubst]; split_ifs <;> rfl
      simp only [substLin, hcongr, inlCount0]
      have := ih x (renImp Nat.succ u) hb
      rwa [inlCount0_renImp_local.1] at this
    · intro _ _ _ ihf _ x u hocc; exact ihf x u hocc
    · intro _ _ ihas _ x u hocc; exact ihas x u hocc
    · intro _ ih x u hb
      have hcongr : (fun y => tyShiftTerm (if y = x then u else .var (if y < x then y else y - 1))) =
          fun y => if y = x then tyShiftTerm u else .var (if y < x then y else y - 1) := by
        funext y; split_ifs <;> rfl
      simp only [substLin, hcongr, inlCount0]
      have := ih x (tyShiftTerm u) hb
      have hty : inlCount0 (tyShiftTerm u) = inlCount0 u := inlCount0_tyRenameTerm_local.1 u _
      rwa [hty] at this
    · intro _ _ ih x u hocc; exact ih x u hocc
    · intro _ _ _; exact Nat.zero_le _
    · intro _ _ ihas x u hocc; have := ihas x u hocc; simp only [substLinArgs, inlCount0Args]; omega
    · intro u' as ihu ihas x u hocc
      simp only [occLinArgs] at hocc; simp only [substLinArgs, inlCount0Args]
      rcases Nat.eq_zero_or_pos (occLin x u') with hu0 | hupos
      · have := hz u' x u hu0; have := ihas x u (by omega); omega
      · have := hza as x u (by omega); have := ihu x u (by omega); omega
  have hsub : substLin0 a b = substLin (fun y => if y = 0 then a else .var (if y < 0 then y else y - 1)) b :=
    substLin_congr_all.1 b _ _ fun y => by cases y <;> simp
  rw [hsub]; exact h.1 b 0 a ho

private theorem inlCount0_substImp_le_local :
    (∀ (t : DLALTerm) (k : Nat) (s : Option Nat) (arg : DLALTerm),
      inlCount0 (substImp k s arg t) ≤ inlCount0 t) ∧
    (∀ (as : List (Sum Nat DLALTerm)) (k : Nat) (s : Option Nat) (arg : DLALTerm),
      inlCount0Args (substImpPara k s arg as).1 ≤ inlCount0Args as) := by
  refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; exact Nat.zero_le _
  · intro _ _ ih k s arg; simp only [substImp, inlCount0]; exact ih k s arg
  · intro _ _ ihf iha k s arg; simp only [substImp, inlCount0]; exact Nat.add_le_add (ihf k s arg) (iha k s arg)
  · intro _ _ ih k s arg; simp only [substImp, inlCount0]; exact ih (k + 1) (Option.map Nat.succ s) arg
  · intro _ s0 _ ihf _ k s arg
    cases s0 with
    | none => simp only [substImp, inlCount0]; exact ihf k s arg
    | some _ => simp only [substImp, inlCount0]; split_ifs <;> exact ihf k s arg
  · intro _ _ ihas _ k s arg; simp only [substImp, inlCount0]; exact ihas k s arg
  · intro _ ih k s arg; simp only [substImp, inlCount0]; exact ih k s (tyShiftTerm arg)
  · intro _ _ ih k s arg; simp only [substImp, inlCount0]; exact ih k s arg
  · intro _ _ _; exact Nat.zero_le _
  · intro j as ihas k s arg
    simp only [substImpPara]
    by_cases hjk : j = k
    · cases s with
      | none => simp only [hjk, ↓reduceIte, inlCount0Args]; have := ihas k none arg; omega
      | some m => simp only [hjk, ↓reduceIte, inlCount0Args]; have := ihas k (some m) arg; omega
    · simp only [hjk, ↓reduceIte, inlCount0Args]; have := ihas k s arg; omega
  · intro u as ihu ihas k s arg
    simp only [substImpPara, inlCount0Args]; exact Nat.add_le_add (ihu k s arg) (ihas k s arg)

private theorem inlCount0Args_append_local (as₁ as₂ : List (Sum Nat DLALTerm)) :
    inlCount0Args (as₁ ++ as₂) = inlCount0Args as₁ + inlCount0Args as₂ := by
  induction as₁ with
  | nil => simp [inlCount0Args]
  | cons x xs ih => cases x <;> simp [inlCount0Args, ih] <;> omega

private theorem hasDLALArgs_inr_mem_local {Γ : ImpCtx} :
    ∀ (pre : List (Sum Nat DLALTerm)) {Δ : LinCtx} {Bs : List DLALType}
      {u : DLALTerm} {post : List (Sum Nat DLALTerm)},
      HasDLALArgs Γ Δ (pre ++ .inr u :: post) Bs → ∃ Δu B, HasDLALType Γ Δu u B
  | [], _, _, _, _, .consLin _ hu _ => ⟨_, _, hu⟩
  | .inl _ :: pre, _, _, _, _, .consImp _ hrest => hasDLALArgs_inr_mem_local pre hrest
  | .inr _ :: pre, _, _, _, _, .consLin _ _ hrest => hasDLALArgs_inr_mem_local pre hrest

private theorem stepAt0_inlCount0_le_local {Γ : ImpCtx} {Δ : LinCtx} {t t' : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (hs : StepAt0 t t') : inlCount0 t' ≤ inlCount0 t := by
  induction hs generalizing Γ Δ A with
  | step0 h0 =>
      cases h0 with
      | betaLin =>
          cases ht with | appLin _ hf _ => cases hf with | lamLin hb =>
            have ho := (hasDLALType_occLin.1 hb 0).1
            simp only [inlCount0]
            exact Nat.le_trans (inlCount0_substLin0_le_local ho) (by omega)
      | betaImp => exact inlCount0_substImp_le_local.1 _ 0 _ _
      | betaForall => simp only [tySubstTermTop, inlCount0_tySubstTerm_local.1, inlCount0, Nat.le_refl]
      | betaParaPara => simp only [inlCount0, inlCount0Args_append_local, inlCount0Args]; omega
  | lamLin _ ih => cases ht with | lamLin hb => exact ih hb
  | appLinL _ ih => cases ht with | appLin _ hf _ => simp only [inlCount0]; exact Nat.add_le_add_right (ih hf) _
  | appLinR _ ih => cases ht with | appLin _ _ ha => simp only [inlCount0]; exact Nat.add_le_add_left (ih ha) _
  | lamImp _ ih => cases ht with | lamImp hb => exact ih hb
  | appImpL _ ih => cases ht with | appImp hf _ => exact ih hf
  | @paraArg pre _ _ _ _ _ ih =>
      cases ht with | para hargs _ =>
        obtain ⟨_, _, hu⟩ := hasDLALArgs_inr_mem_local pre hargs
        simp only [inlCount0, inlCount0Args_append_local, inlCount0Args]
        have := ih hu; omega
  | tLam _ ih => cases ht with | tLam hb => exact ih hb
  | tApp _ ih => cases ht with | tApp hf => exact ih hf

private theorem stepAt0N_trans_local {a b c : DLALTerm} {m k : Nat}
    (h1 : StepAt0N a m b) (h2 : StepAt0N b k c) : StepAt0N a (m + k) c := by
  induction h1 with
  | refl _ => simpa using h2
  | head s _ ih => rw [Nat.add_right_comm]; exact .head s (ih h2)

private theorem stepAt0N_fullSize_le_local {Γ : ImpCtx} {Δ : LinCtx} {t u : DLALTerm} {A : DLALType} {n : Nat}
    (ht : HasDLALType Γ Δ t A) (hs : StepAt0N t n u) :
    fullSize u ≤ (fullSize t + 3) ^ 2 := by
  have hinl : inlCount0 u ≤ inlCount0 t := by
    induction hs generalizing Γ Δ A with
    | refl _ => exact Nat.le_refl _
    | head h _ ih =>
        have ht' := dlalStep_preserves_typing ht (stepAt0_to_dlalStep h)
        exact Nat.le_trans (ih ht') (stepAt0_inlCount0_le_local ht h)
  have h1 := (dlalStepsN_stepAt0_bound ht hs).2
  have hfs_u := fullSize_eq_split.1 u
  have hfs_t := fullSize_eq_split.1 t
  have hp1 : (fullSize t + 2) ^ 2 = fullSize t * fullSize t + 4 * fullSize t + 4 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  have hp2 : (fullSize t + 3) ^ 2 = fullSize t * fullSize t + 6 * fullSize t + 9 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  omega

/-- Length-capped depth-`0` two-phase normalizer on token streams. -/
def normDepth0TokCapW (cap gW ts : Word) : Word :=
  let aRes := Nat.iterate (fun w => capGuardW cap (step0aTokW w)) gW.length ts
  Nat.iterate (fun w => capGuardW cap (step0bTokW w)) gW.length aRes

/-- `normDepth0TokCapW` is in `CorePolyTimeFn`. -/
theorem core_normDepth0TokCapW {fcap fg fts : Word → Word}
    (hcap : CorePolyTimeFn fcap) (hg : CorePolyTimeFn fg) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => normDepth0TokCapW (fcap x) (fg x) (fts x)) := by
  have hstepA : CorePolyTimeFn (fun p => capGuardW (fstWord (sndWord p)) (step0aTokW (fstWord p))) :=
    core_capGuard (core_fst_of core_snd) (core_comp core_step0aTokW core_fst)
  have hstepB : CorePolyTimeFn (fun p => capGuardW (fstWord (sndWord p)) (step0bTokW (fstWord p))) :=
    core_capGuard (core_fst_of core_snd) (core_comp core_step0bTokW core_fst)
  have hloopA : CorePolyTimeFn (fun u =>
      Nat.iterate (fun w => capGuardW (fstWord u) (step0aTokW w)) (fstWord (sndWord u)).length (sndWord (sndWord u))) :=
    core_iter_env (core_fst_of core_snd) (core_snd_of core_snd) hstepA
      (fun u acc => acc.length ≤ (fstWord u).length + (sndWord (sndWord u)).length) 1 1
      (fun u => Nat.le_add_left _ _)
      (fun u acc h => ⟨Nat.le_trans h (by
          rw [Nat.one_mul, Nat.pow_one]
          have hdec := pairWord_decomp_le u; have h2 := sndWord_length_le (sndWord u); omega),
        Nat.le_trans (capGuardW_len_le _ _) (Nat.le_add_right _ _)⟩)
  have hbase : CorePolyTimeFn (fun u => normDepth0TokCapW (fstWord u) (fstWord (sndWord u)) (sndWord (sndWord u))) :=
    core_iter_env (core_fst_of core_snd) hloopA hstepB
      (fun u acc => acc.length ≤ (fstWord u).length + (sndWord (sndWord u)).length) 1 1
      (fun u => by
        suffices ∀ n, (Nat.iterate (fun w => capGuardW (fstWord u) (step0aTokW w)) n
            (sndWord (sndWord u))).length ≤ (fstWord u).length + (sndWord (sndWord u)).length from this _
        intro n; cases n with
        | zero => exact Nat.le_add_left _ _
        | succ k => rw [Function.iterate_succ_apply']; exact Nat.le_trans (capGuardW_len_le _ _) (Nat.le_add_right _ _))
      (fun u acc h => ⟨Nat.le_trans h (by
          rw [Nat.one_mul, Nat.pow_one]
          have hdec := pairWord_decomp_le u; have h2 := sndWord_length_le (sndWord u); omega),
        Nat.le_trans (capGuardW_len_le _ _) (Nat.le_add_right _ _)⟩)
  exact (core_comp hbase (core_pair hcap (core_pair hg hts))).of_eq fun _ => by sdec [normDepth0TokCapW]

private theorem normDepth0TokCapW_enc {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType}
    (ht : HasDLALType Γ Δ t A) (g cap : Word) (M : Nat)
    (hctx : Γ.length + Δ.length ≤ M) (hsz : (fullSize t + 3) ^ 2 ≤ M)
    (hcap : 22 * (2 * M + 1) ^ 2 ≤ cap.length) :
    normDepth0TokCapW cap g (encTokList (toSkelToks (eraseTy t))) =
      encTokList (toSkelToks (eraseTy (normDepth0Term g.length t))) := by
  have hiterA : ∀ k, (∃ m, StepAt0N t m (Nat.iterate step0aTerm k t) ∧
      HasDLALType Γ Δ (Nat.iterate step0aTerm k t) A) ∧
      Nat.iterate (fun w => capGuardW cap (step0aTokW w)) k (encTokList (toSkelToks (eraseTy t))) =
        encTokList (toSkelToks (eraseTy (Nat.iterate step0aTerm k t))) := by
    intro k; induction k with
    | zero => exact ⟨⟨0, .refl _, ht⟩, rfl⟩
    | succ k ih =>
        obtain ⟨⟨m, hm, htu⟩, heq⟩ := ih
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, step0aTokW_enc, ← eraseTy_step0a]
        let u := Nat.iterate step0aTerm k t
        have hm' : ∃ m', StepAt0N t m' (step0aTerm u) ∧ HasDLALType Γ Δ (step0aTerm u) A := by
          dsimp only [step0aTerm]
          cases hf : findStep0a? u with
          | none => exact ⟨m, hm, htu⟩
          | some u' =>
              have hst := findStep0a?_sound hf
              exact ⟨m + 1, stepAt0N_trans_local hm (.head hst (.refl _)),
                dlalStep_preserves_typing htu (stepAt0_to_dlalStep hst)⟩
        rcases hm' with ⟨m', hm', htu'⟩
        have hfs' := stepAt0N_fullSize_le_local ht hm'
        have hlen := encTokList_toSkelToks_length_le_ctx htu'
        refine ⟨⟨m', hm', htu'⟩, capGuardW_eq (Nat.le_trans hlen (Nat.le_trans ?_ hcap))⟩
        exact Nat.mul_le_mul_left 22 (Nat.pow_le_pow_left (by omega) 2)
  obtain ⟨⟨ma, hma, hta⟩, heqA⟩ := hiterA g.length
  let tA := Nat.iterate step0aTerm g.length t
  have hiterB : ∀ k, (∃ m, StepAt0N tA m (Nat.iterate step0bTerm k tA) ∧
      HasDLALType Γ Δ (Nat.iterate step0bTerm k tA) A) ∧
      Nat.iterate (fun w => capGuardW cap (step0bTokW w)) k (encTokList (toSkelToks (eraseTy tA))) =
        encTokList (toSkelToks (eraseTy (Nat.iterate step0bTerm k tA))) := by
    intro k; induction k with
    | zero => exact ⟨⟨0, .refl _, hta⟩, rfl⟩
    | succ k ih =>
        obtain ⟨⟨m, hm, htu⟩, heq⟩ := ih
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heq, step0bTokW_enc, ← eraseTy_step0b]
        let u := Nat.iterate step0bTerm k tA
        have hm' : ∃ m', StepAt0N tA m' (step0bTerm u) ∧ HasDLALType Γ Δ (step0bTerm u) A := by
          dsimp only [step0bTerm]
          cases hf : findStep0b? u with
          | none => exact ⟨m, hm, htu⟩
          | some u' =>
              have hst := findStep0b?_sound hf
              exact ⟨m + 1, stepAt0N_trans_local hm (.head hst (.refl _)),
                dlalStep_preserves_typing htu (stepAt0_to_dlalStep hst)⟩
        rcases hm' with ⟨m', hm', htu'⟩
        have hfs' := stepAt0N_fullSize_le_local ht (stepAt0N_trans_local hma hm')
        have hlen := encTokList_toSkelToks_length_le_ctx htu'
        refine ⟨⟨m', hm', htu'⟩, capGuardW_eq (Nat.le_trans hlen (Nat.le_trans ?_ hcap))⟩
        exact Nat.mul_le_mul_left 22 (Nat.pow_le_pow_left (by omega) 2)
  unfold normDepth0TokCapW normDepth0Term
  rw [heqA]
  exact (hiterB g.length).2

private def mapDepth1StepW (cap : Word) (fnW : Word → Word) (acc : Word) : Word :=
  let stk := fstWord acc
  let rp := fstWord (sndWord acc)
  let rm := sndWord (sndWord acc)
  if stk.isEmpty || rm.isEmpty then acc
  else if !(stk.headD false) then
    let sp := splitSubtreeW rm
    let mapped := capGuardW cap (fnW (fstWord sp))
    pairWord stk.tail (pairWord (revAppendW mapped rp) (sndWord sp))
  else
    let tok := fstWord rm
    pairWord (pushChild0StkW tok stk.tail) (pairWord (pairWord tok rp) (sndWord rm))

/-- Apply length-capped `fnW` to every depth-`1` modal box subtree inside a token stream. -/
def mapDepth1TokCapW (cap : Word) (fnW : Word → Word) (ts : Word) : Word :=
  let res := Nat.iterate (mapDepth1StepW cap fnW) ts.length (pairWord [true] (pairWord [] ts))
  revAppendW (fstWord (sndWord res)) (sndWord (sndWord res))

/-- `mapDepth1TokCapW` preserves `CorePolyTimeFn` under length-capped recursive box calls. -/
theorem core_mapDepth1TokCapW {fnEnv : Word → Word → Word}
    (hfn : CorePolyTimeFn (fun p => fnEnv (fstWord p) (sndWord p)))
    {fenv fcap fts : Word → Word} (henv : CorePolyTimeFn fenv)
    (hcap : CorePolyTimeFn fcap) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => mapDepth1TokCapW (fcap x) (fnEnv (fenv x)) (fts x)) := by
  let step : Word → Word → Word := fun acc u => mapDepth1StepW (fstWord (sndWord u)) (fnEnv (fstWord u)) acc
  have hacc := core_fst; have henvU := core_fst_of core_snd; have hcapU := core_fst_of (core_snd_of core_snd)
  have hstk := core_fst_of hacc; have hrp := core_fst_of (core_snd_of hacc)
  have hrm := core_snd_of (core_snd_of hacc)
  have hsp := core_splitSubtree hrm
  have htok := core_fst_of hrm
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_orBool (core_isNil_of hstk) (core_isNil_of hrm)) hacc
      (core_iteBool (core_notBool (core_headD_bit hstk))
        (core_pair (core_tailW_of hstk)
          (core_pair (core_revAppend (core_capGuard hcapU (core_comp hfn (core_pair henvU (core_fst_of hsp)))) hrp)
            (core_snd_of hsp)))
        (core_pair (core_pushChild0StkW htok (core_tailW_of hstk))
          (core_pair (core_pair htok hrp) (core_snd_of hrm))))).of_eq fun _ => by
      dsimp only [step]; unfold mapDepth1StepW
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hloop := core_iter_env (step := step) (core_snd_of core_snd)
    (core_pair (core_const [true]) (core_pair (core_const []) (core_snd_of core_snd))) hstep
    (fun u acc => ∃ stk rp rm, acc = pairWord stk (pairWord rp rm) ∧
      rm.length ≤ (sndWord (sndWord u)).length ∧
      stk.length + rm.length ≤ (sndWord (sndWord u)).length + 1 ∧
      rp.length ≤ ((sndWord (sndWord u)).length - rm.length) * ((fstWord (sndWord u)).length + 1))
    12 2
    (fun u => ⟨[true], [], sndWord (sndWord u), rfl, Nat.le_refl _,
      by simp only [List.length_singleton]; omega, by simp⟩)
    (fun u acc ⟨stk, rp, rm, hacc, hrm_le, hstk_le, hrp_le⟩ => by
      subst hacc
      have hcu := fstWord_length_le (sndWord u); have htu := sndWord_length_le (sndWord u)
      have hsu := sndWord_length_le u
      have hsq : u.length + 1 ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      have hmul : ((sndWord (sndWord u)).length - rm.length) * ((fstWord (sndWord u)).length + 1) ≤
          (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      refine ⟨by rw [pairWord_length, pairWord_length]; omega, ?_⟩
      dsimp only [step]; unfold mapDepth1StepW
      cases hstk0 : stk with
      | nil => exact ⟨[], rp, rm, by sdec, hrm_le, by rw [hstk0] at hstk_le; exact hstk_le, hrp_le⟩
      | cons sb sbs =>
          cases hrm0 : rm with
          | nil =>
              exact ⟨sb :: sbs, rp, [], by sdec, Nat.zero_le _,
                by rw [hstk0, hrm0] at hstk_le; exact hstk_le, by rw [hrm0] at hrp_le; exact hrp_le⟩
          | cons rb rbs =>
              rw [hrm0] at hrm_le hrp_le
              rw [hstk0, hrm0] at hstk_le
              sdec
              cases sb
              · sdec
                have hsp_lt := splitSubtreeW_snd_lt (u := rb :: rbs) (List.cons_ne_nil _ _)
                have hcap_le := capGuardW_len_le (fstWord (sndWord u))
                  (fnEnv (fstWord u) (fstWord (splitSubtreeW (rb :: rbs))))
                have hrev := revAppendW_len_le
                  (capGuardW (fstWord (sndWord u)) (fnEnv (fstWord u) (fstWord (splitSubtreeW (rb :: rbs))))) rp
                have hrbs_len : (rb :: rbs).length = rbs.length + 1 := rfl
                rw [hrbs_len] at hsp_lt hrm_le
                simp only [List.length_cons] at hstk_le
                refine ⟨sbs, _, sndWord (splitSubtreeW (rb :: rbs)), rfl, by omega, by omega, ?_⟩
                have hsub : (sndWord (sndWord u)).length - (sndWord (splitSubtreeW (rb :: rbs))).length ≥
                    ((sndWord (sndWord u)).length - (rb :: rbs).length) + 1 := by
                  rw [hrbs_len]; omega
                have hinc := Nat.mul_le_mul_right ((fstWord (sndWord u)).length + 1) hsub
                rw [Nat.add_mul, Nat.one_mul] at hinc
                omega
              · sdec
                have hlt := pairWord_decomp_lt (z := rb :: rbs) (List.cons_ne_nil _ _)
                have hps := pushChild0StkW_len_le (fstWord (rb :: rbs)) sbs
                have hrbs_len : (rb :: rbs).length = rbs.length + 1 := rfl
                rw [hrbs_len] at hlt hrm_le
                simp only [List.length_cons] at hstk_le
                refine ⟨pushChild0StkW (fstWord (rb :: rbs)) sbs, pairWord (fstWord (rb :: rbs)) rp,
                  sndWord (rb :: rbs), rfl, by omega, by omega, ?_⟩
                have hsub : (sndWord (sndWord u)).length - (sndWord (rb :: rbs)).length ≥
                    ((sndWord (sndWord u)).length - (rb :: rbs).length) +
                      (2 * (fstWord (rb :: rbs)).length + 1) := by
                  rw [hrbs_len]; omega
                have hinc := Nat.mul_le_mul_right ((fstWord (sndWord u)).length + 1) hsub
                rw [Nat.add_mul] at hinc
                have hge1 : 2 * (fstWord (rb :: rbs)).length + 1 ≤
                    (2 * (fstWord (rb :: rbs)).length + 1) * ((fstWord (sndWord u)).length + 1) :=
                  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
                rw [pairWord_length]; omega)
  exact (core_comp (core_revAppend (core_fst_of (core_snd_of hloop)) (core_snd_of (core_snd_of hloop)))
    (core_pair henv (core_pair hcap hts))).of_eq fun _ => by dsimp only [step, mapDepth1TokCapW]; sdec

private def AllDepth1Boxes (P : DLALSkel → Prop) : DLALSkel → Prop
  | .var _ => True
  | .lamLin b => AllDepth1Boxes P b
  | .appLin f a => AllDepth1Boxes P f ∧ AllDepth1Boxes P a
  | .lamImp b => AllDepth1Boxes P b
  | .appImp f _ a => AllDepth1Boxes P f ∧ P a
  | .para args b => AllDepth1BoxesArgs P args ∧ P b
  | .tLam b => AllDepth1Boxes P b
  | .tApp f => AllDepth1Boxes P f
where
  AllDepth1BoxesArgs (P : DLALSkel → Prop) : List (Sum Nat DLALSkel) → Prop
  | [] => True
  | .inl _ :: as => AllDepth1BoxesArgs P as
  | .inr u :: as => AllDepth1Boxes P u ∧ AllDepth1BoxesArgs P as

private theorem mapDepth1TokCapW_step_spec (cap : Word) (fnW : Word → Word) (fSk : DLALSkel → DLALSkel) :
    (∀ (s : DLALSkel) (stk : List Bool) (revAcc suf : List SkelTok),
      AllDepth1Boxes (fun v => fnW (encTokList (toSkelToks v)) = encTokList (toSkelToks (fSk v)) ∧
        (encTokList (toSkelToks (fSk v))).length ≤ cap.length) s →
      Nat.iterate (mapDepth1StepW cap fnW) (scan0Steps s)
        (pairWord (true :: stk) (pairWord (encTokList revAcc) (encTokList (toSkelToks s ++ suf)))) =
        pairWord stk (pairWord (encTokList ((toSkelToks (mapDepth1Skel fSk s)).reverse ++ revAcc))
          (encTokList suf))) ∧
    (∀ (as : List (Sum Nat DLALSkel)) (stk : List Bool) (revAcc suf : List SkelTok),
      AllDepth1Boxes.AllDepth1BoxesArgs
        (fun v => fnW (encTokList (toSkelToks v)) = encTokList (toSkelToks (fSk v)) ∧
          (encTokList (toSkelToks (fSk v))).length ≤ cap.length) as →
      Nat.iterate (mapDepth1StepW cap fnW) (scan0Steps.scan0StepsArgs as)
        (pairWord (List.replicate as.length true ++ stk)
          (pairWord (encTokList revAcc) (encTokList (toSkelToksArgs as ++ suf)))) =
        pairWord stk (pairWord (encTokList ((toSkelToksArgs (mapDepth1SkelArgs fSk as)).reverse ++ revAcc))
          (encTokList suf))) := by
  have hact : ∀ (stk : List Bool) (revAcc : List SkelTok) (tk : SkelTok) (rem suf : List SkelTok),
      mapDepth1StepW cap fnW (pairWord (true :: stk) (pairWord (encTokList revAcc)
          (encTokList (tk :: (rem ++ suf))))) =
        pairWord (pushChild0StkW (encTok tk) stk) (pairWord (encTokList (tk :: revAcc))
          (encTokList (rem ++ suf))) := by
    intro stk revAcc tk rem suf
    sdec [mapDepth1StepW, encTokList_cons_eq]
  have hseal : ∀ (stk : List Bool) (revAcc : List SkelTok) (v : DLALSkel) (suf : List SkelTok),
      fnW (encTokList (toSkelToks v)) = encTokList (toSkelToks (fSk v)) →
      (encTokList (toSkelToks (fSk v))).length ≤ cap.length →
      mapDepth1StepW cap fnW (pairWord (false :: stk) (pairWord (encTokList revAcc)
          (encTokList (toSkelToks v ++ suf)))) =
        pairWord stk (pairWord (encTokList ((toSkelToks (fSk v)).reverse ++ revAcc)) (encTokList suf)) := by
    intro stk revAcc v suf hfn hlen
    have hne : (encTokList (toSkelToks v ++ suf)).isEmpty = false := by
      obtain ⟨t1, xs, h⟩ := toSkelToks_head_cons v suf
      rw [h, encTokList_cons_eq]; exact pairWord_isEmpty_eq_false _ _
    sdec [mapDepth1StepW, hne, splitSubtreeW_enc, hfn, capGuardW_eq hlen, revAppendW_encTokList]
  refine dlalSkel_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i stk revAcc suf _
    simpa only [scan0Steps, Function.iterate_one, toSkelToks, List.singleton_append, mapDepth1Skel,
      pushChild0StkW_encTok_simp, List.reverse_singleton, List.nil_append] using
      hact stk revAcc (.var i) [] suf
  · intro b ih stk revAcc suf hb
    rw [scan0Steps, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, toSkelToks, List.cons_append,
      hact, pushChild0StkW_encTok_simp, ih stk (.lamLin :: revAcc) suf hb]
    simp [mapDepth1Skel, toSkelToks, List.reverse_cons, List.append_assoc]
  · intro f a ihf iha stk revAcc suf ⟨hf, ha⟩
    have hstp : scan0Steps (.appLin f a) = scan0Steps a + scan0Steps f + 1 := by simp [scan0Steps]; omega
    rw [hstp, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one, toSkelToks,
      List.cons_append, hact, pushChild0StkW_encTok_simp, List.append_assoc,
      ihf (true :: stk) (.appLin :: revAcc) (toSkelToks a ++ suf) hf,
      iha stk ((toSkelToks (mapDepth1Skel fSk f)).reverse ++ .appLin :: revAcc) suf ha]
    simp [mapDepth1Skel, toSkelToks, List.reverse_cons, List.reverse_append, List.append_assoc]
  · intro b ih stk revAcc suf hb
    rw [scan0Steps, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, toSkelToks, List.cons_append,
      hact, pushChild0StkW_encTok_simp, ih stk (.lamImp :: revAcc) suf hb]
    simp [mapDepth1Skel, toSkelToks, List.reverse_cons, List.append_assoc]
  · intro f s a ihf _ stk revAcc suf ⟨hf, hfn, hlen⟩
    let hdTok : SkelTok := match s with | none => .appImpNone | some k => .appImpSome k
    have hto : toSkelToks (.appImp f s a) = hdTok :: (toSkelToks f ++ toSkelToks a) := by cases s <;> rfl
    have hpsh : pushChild0StkW (encTok hdTok) stk = true :: false :: stk := by
      cases s <;> exact pushChild0StkW_encTok_simp _ stk
    have hstp : scan0Steps (.appImp f s a) = 1 + (scan0Steps f + 1) := by simp [scan0Steps]; omega
    rw [hstp, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
      hto, List.cons_append, hact, hpsh, List.append_assoc,
      ihf (false :: stk) (hdTok :: revAcc) (toSkelToks a ++ suf) hf, hseal stk _ a suf hfn hlen]
    have hto' : toSkelToks (mapDepth1Skel fSk (.appImp f s a)) =
        hdTok :: (toSkelToks (mapDepth1Skel fSk f) ++ toSkelToks (fSk a)) := by cases s <;> rfl
    simp [hto', List.reverse_cons, List.reverse_append, List.append_assoc]
  · intro args b ihas _ stk revAcc suf ⟨has, hfn, hlen⟩
    have hstp : scan0Steps (.para args b) = 1 + (scan0Steps.scan0StepsArgs args + 1) := by
      simp [scan0Steps]; omega
    have hml : (mapDepth1SkelArgs fSk args).length = args.length := by
      clear ihas has hfn hlen hstp
      induction args with
      | nil => rfl
      | cons x xs ih => cases x <;> simp [mapDepth1SkelArgs, ih]
    rw [hstp, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
      toSkelToks, List.cons_append, hact, pushChild0StkW_encTok_simp, List.append_assoc,
      ihas (false :: stk) (.para args.length :: revAcc) (toSkelToks b ++ suf) has, hseal stk _ b suf hfn hlen]
    simp [mapDepth1Skel, toSkelToks, hml, List.reverse_cons, List.reverse_append, List.append_assoc]
  · intro b ih stk revAcc suf hb
    rw [scan0Steps, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, toSkelToks, List.cons_append,
      hact, pushChild0StkW_encTok_simp, ih stk (.tLam :: revAcc) suf hb]
    simp [mapDepth1Skel, toSkelToks, List.reverse_cons, List.append_assoc]
  · intro f ih stk revAcc suf hf
    rw [scan0Steps, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one, toSkelToks, List.cons_append,
      hact, pushChild0StkW_encTok_simp, ih stk (.tApp :: revAcc) suf hf]
    simp [mapDepth1Skel, toSkelToks, List.reverse_cons, List.append_assoc]
  · intro stk revAcc suf _; simp [scan0Steps.scan0StepsArgs, toSkelToksArgs, mapDepth1SkelArgs]
  · intro k as ihas stk revAcc suf has
    rw [List.length_cons, List.replicate_succ, List.cons_append, toSkelToksArgs, List.cons_append,
      scan0Steps.scan0StepsArgs, Nat.add_comm 1, Function.iterate_add_apply, Function.iterate_one,
      hact, pushChild0StkW_encTok_simp, ihas stk (.argInl k :: revAcc) suf has]
    simp [mapDepth1SkelArgs, toSkelTokArg, List.append_assoc]
  · intro u as ihu ihas stk revAcc suf ⟨hu, has⟩
    have hstp : scan0Steps.scan0StepsArgs (.inr u :: as) =
        scan0Steps.scan0StepsArgs as + scan0Steps u + 1 := by simp [scan0Steps.scan0StepsArgs]; omega
    rw [hstp, List.length_cons, List.replicate_succ, List.cons_append, toSkelToksArgs, List.cons_append,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one,
      hact, pushChild0StkW_encTok_simp, List.append_assoc,
      ihu (List.replicate as.length true ++ stk) (.argInr :: revAcc) (toSkelToksArgs as ++ suf) hu,
      ihas stk ((toSkelToks (mapDepth1Skel fSk u)).reverse ++ .argInr :: revAcc) suf has]
    simp [mapDepth1SkelArgs, toSkelTokArg, List.reverse_append, List.append_assoc]

private theorem mapDepth1TokCapW_idle_of_empty_stk (cap : Word) (fnW : Word → Word) (k : Nat) (rp rm : Word) :
    Nat.iterate (mapDepth1StepW cap fnW) k (pairWord [] (pairWord rp rm)) =
      pairWord [] (pairWord rp rm) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa only [mapDepth1StepW, fstWord_pairWord, List.isEmpty_nil, Bool.true_or, ↓reduceIte] using ih

private theorem mapDepth1TokCapW_enc (cap : Word) (fnW : Word → Word) (fSk : DLALSkel → DLALSkel) (s : DLALSkel)
    (hall : AllDepth1Boxes (fun v => fnW (encTokList (toSkelToks v)) = encTokList (toSkelToks (fSk v)) ∧
      (encTokList (toSkelToks (fSk v))).length ≤ cap.length) s) :
    mapDepth1TokCapW cap fnW (encTokList (toSkelToks s)) = encTokList (toSkelToks (mapDepth1Skel fSk s)) := by
  have hge : scan0Steps s ≤ (encTokList (toSkelToks s)).length := by
    have h1 := scan0Steps_le_length_all.1 s
    have h2 : (toSkelToks s).length ≤ (encTokList (toSkelToks s)).length := by
      simpa only [encTokList, List.length_map] using encWordList_length_ge ((toSkelToks s).map encTok)
    omega
  have hsp : (encTokList (toSkelToks s)).length =
      ((encTokList (toSkelToks s)).length - scan0Steps s) + scan0Steps s := by omega
  have hspec := mapDepth1TokCapW_step_spec cap fnW fSk |>.1 s [] [] [] hall
  simp only [List.append_nil] at hspec
  have h0 : ([] : Word) = encTokList [] := rfl
  have hspec' : Nat.iterate (mapDepth1StepW cap fnW) (scan0Steps s)
      (pairWord [true] (pairWord [] (encTokList (toSkelToks s)))) =
      pairWord [] (pairWord (encTokList (toSkelToks (mapDepth1Skel fSk s)).reverse) (encTokList [])) := by
    simpa only [← h0] using hspec
  unfold mapDepth1TokCapW
  rw [hsp, Function.iterate_add_apply, hspec', mapDepth1TokCapW_idle_of_empty_stk]
  dsimp only
  simp only [fstWord_pairWord, sndWord_pairWord, revAppendW_encTokList, List.reverse_reverse, List.append_nil]

/-- Fixed-depth two-phase stratified normalizer on length-capped token streams. -/
def normAtDepthTokCapW (cap gW : Word) : Nat → Word → Word
  | 0, ts => normDepth0TokCapW cap gW ts
  | d + 1, ts => mapDepth1TokCapW cap (normAtDepthTokCapW cap gW d) (normDepth0TokCapW cap gW ts)

/-- `normAtDepthTokCapW cap gW d` is in `CorePolyTimeFn` for every fixed modal depth `d`. -/
theorem core_normAtDepthTokCapW (d : Nat) {fcap fg fts : Word → Word}
    (hcap : CorePolyTimeFn fcap) (hg : CorePolyTimeFn fg) (hts : CorePolyTimeFn fts) :
    CorePolyTimeFn (fun x => normAtDepthTokCapW (fcap x) (fg x) d (fts x)) := by
  suffices h0 : CorePolyTimeFn (fun u =>
      normAtDepthTokCapW (fstWord u) (fstWord (sndWord u)) d (sndWord (sndWord u))) from
    (core_comp h0 (core_pair hcap (core_pair hg hts))).of_eq fun _ => by sdec
  induction d with
  | zero => exact core_normDepth0TokCapW core_fst (core_fst_of core_snd) (core_snd_of core_snd)
  | succ k ih =>
      have hfn : CorePolyTimeFn (fun p =>
          normAtDepthTokCapW (fstWord (fstWord p)) (sndWord (fstWord p)) k (sndWord p)) :=
        (core_comp ih (core_pair (core_fst_of core_fst) (core_pair (core_snd_of core_fst) core_snd))).of_eq
          fun _ => by simp only [fstWord_pairWord, sndWord_pairWord]
      exact (core_mapDepth1TokCapW (fnEnv := fun e ts => normAtDepthTokCapW (fstWord e) (sndWord e) k ts)
        hfn (core_pair core_fst (core_fst_of core_snd)) core_fst
        (core_normDepth0TokCapW core_fst (core_fst_of core_snd) (core_snd_of core_snd))).of_eq fun _ => by
        dsimp only [normAtDepthTokCapW]; simp only [fstWord_pairWord, sndWord_pairWord]

private theorem hasDLALArgs_length_eq {Γ : ImpCtx} {Δ : LinCtx} :
    ∀ {args : List (Sum Nat DLALTerm)} {Bs : List DLALType},
      HasDLALArgs Γ Δ args Bs → args.length = Bs.length
  | _, _, .nil => rfl
  | _, _, .consImp _ h => by simp [hasDLALArgs_length_eq h]
  | _, _, .consLin _ _ h => by simp [hasDLALArgs_length_eq h]

private theorem length_le_fullSizeArgs : ∀ args : List (Sum Nat DLALTerm), args.length ≤ fullSizeArgs args
  | [] => Nat.zero_le _
  | .inl _ :: as => by simp [fullSizeArgs]; have := length_le_fullSizeArgs as; omega
  | .inr u :: as => by simp [fullSizeArgs]; have := fullSize_pos u; have := length_le_fullSizeArgs as; omega

private theorem normAtDepthTokCapW_enc (gW cap : Word) :
    ∀ (d : Nat) {Γ : ImpCtx} {Δ : LinCtx} {t : DLALTerm} {A : DLALType},
      HasDLALType Γ Δ t A → boxDepth t ≤ d →
      (fullSize t + 3) ^ (4 ^ (d + 1)) ≤ gW.length →
      Γ.length + Δ.length ≤ gW.length →
      22 * (2 * gW.length + 1) ^ 2 ≤ cap.length →
      normAtDepthTokCapW cap gW d (encTokList (toSkelToks (eraseTy t))) =
        encTokList (toSkelToks (eraseTy (normAtDepthTerm gW.length d t)))
  | 0, Γ, Δ, t, A, ht, _, hgas, hctx, hcap => by
      have hsq : (fullSize t + 3) ^ 2 ≤ gW.length :=
        Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4 ^ (0 + 1))) hgas
      dsimp only [normAtDepthTokCapW]
      rw [normDepth0TokCapW_enc ht gW cap gW.length hctx hsq hcap]
      rfl
  | d + 1, Γ, Δ, t, A, ht, hbd, hgas, hctx, hcap => by
      have h1 : size0 t ≤ gW.length := by
        have hlt := size0_le_fullSize t
        have hp : fullSize t + 3 ≤ (fullSize t + 3) ^ (4 ^ (d + 1 + 1)) :=
          Nat.le_self_pow (Nat.ne_zero_of_lt (Nat.one_le_pow _ _ (by decide))) _
        omega
      have hsq_t : (fullSize t + 3) ^ 2 ≤ gW.length := by
        have h4 : 2 ≤ 4 ^ (d + 1 + 1) := by
          have := Nat.one_le_pow d 4 (by decide)
          rw [Nat.pow_succ, Nat.pow_succ]; omega
        exact Nat.le_trans (Nat.pow_le_pow_right (by omega) h4) hgas
      obtain ⟨_, _, _, hty0, hbd0, hfs0⟩ := normDepth0Term_spec gW.length ht h1
      let t0 := normDepth0Term gW.length t
      have hbd0' : boxDepth t0 ≤ d + 1 := Nat.le_trans hbd0 hbd
      have hfs0' : (fullSize t0 + 3) ^ (4 ^ (d + 1)) ≤ gW.length := by
        have hy4 : fullSize t0 + 3 ≤ (fullSize t + 3) ^ 4 := by
          have ha : 3 ≤ fullSize t + 3 := by omega
          have hfs_le : fullSize t0 ≤ (fullSize t + 3) ^ 2 := hfs0
          have hsq_pos : 9 ≤ (fullSize t + 3) ^ 2 := by nlinarith
          have hpow4 : (fullSize t + 3) ^ 4 = (fullSize t + 3) ^ 2 * (fullSize t + 3) ^ 2 := by
            rw [show (4 : Nat) = 2 + 2 from rfl, Nat.pow_add]
          nlinarith
        have hpow_le : (fullSize t0 + 3) ^ (4 ^ (d + 1)) ≤ ((fullSize t + 3) ^ 4) ^ (4 ^ (d + 1)) :=
          Nat.pow_le_pow_left hy4 _
        rw [← Nat.pow_mul, Nat.mul_comm 4, ← Nat.pow_succ] at hpow_le
        exact Nat.le_trans hpow_le hgas
      have hall :
          (∀ (u : DLALTerm) {Γ' Δ' A'}, HasDLALType Γ' Δ' u A' → boxDepth u ≤ d + 1 →
            (fullSize u + 3) ^ (4 ^ (d + 1)) ≤ gW.length →
            AllDepth1Boxes (fun v => normAtDepthTokCapW cap gW d (encTokList (toSkelToks v)) =
                encTokList (toSkelToks (normAtDepthSkel gW.length d v)) ∧
              (encTokList (toSkelToks (normAtDepthSkel gW.length d v))).length ≤ cap.length) (eraseTy u)) ∧
          (∀ (as : List (Sum Nat DLALTerm)) {Γ' Δ' Bs'}, HasDLALArgs Γ' Δ' as Bs' →
            boxDepthArgs as ≤ d + 1 →
            (fullSizeArgs as + 3) ^ (4 ^ (d + 1)) ≤ gW.length →
            AllDepth1Boxes.AllDepth1BoxesArgs
              (fun v => normAtDepthTokCapW cap gW d (encTokList (toSkelToks v)) =
                  encTokList (toSkelToks (normAtDepthSkel gW.length d v)) ∧
                (encTokList (toSkelToks (normAtDepthSkel gW.length d v))).length ≤ cap.length) (eraseTyArgs as)) := by
        have hone : 1 ≤ 4 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
        refine dlalTerm_inductWithArgs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro _ _ _ _ _ _ _; trivial
        · intro _ _ ih _ _ _ ht' hbd' hbg; cases ht' with
          | lamLin hb => exact ih hb hbd' (Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSize]; omega) _) hbg)
        · intro f a ihf iha _ _ _ ht' hbd' hbg; cases ht' with
          | appLin _ hf ha =>
            simp only [boxDepth, Nat.max_le] at hbd'
            exact ⟨ihf hf hbd'.1 (Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSize]; omega) _) hbg),
              iha ha hbd'.2 (Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSize]; omega) _) hbg)⟩
        · intro _ _ ih _ _ _ ht' hbd' hbg; cases ht' with
          | lamImp hb => exact ih hb hbd' (Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSize]; omega) _) hbg)
        · intro f s a ihf _ _ _ _ ht' hbd' hbg; cases ht' with
          | appImp hf ha =>
            simp only [boxDepth, Nat.max_le] at hbd'
            have hfbg : (fullSize f + 3) ^ (4 ^ (d + 1)) ≤ gW.length :=
              Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSize]; omega) _) hbg
            have habg : (fullSize a + 3) ^ (4 ^ (d + 1)) ≤ gW.length :=
              Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSize]; omega) _) hbg
            have hbox_ok : ∀ {Γa Δa Aa}, HasDLALType Γa Δa a Aa → Γa.length + Δa.length ≤ gW.length →
                normAtDepthTokCapW cap gW d (encTokList (toSkelToks (eraseTy a))) =
                  encTokList (toSkelToks (normAtDepthSkel gW.length d (eraseTy a))) ∧
                (encTokList (toSkelToks (normAtDepthSkel gW.length d (eraseTy a)))).length ≤ cap.length := by
              intro Γa Δa Aa hta hctxa
              have ih_a := normAtDepthTokCapW_enc gW cap d hta (by omega) habg hctxa hcap
              rw [eraseTy_normAtDepth] at ih_a
              obtain ⟨_, _, hty_r, hfs_r⟩ := normAtDepthTerm_spec gW.length d hta (by omega) habg
              have hlen_r := encTokList_toSkelToks_length_le_ctx hty_r
              rw [eraseTy_normAtDepth] at hlen_r
              exact ⟨ih_a, Nat.le_trans hlen_r (Nat.le_trans (Nat.mul_le_mul_left 22
                (Nat.pow_le_pow_left (by omega) 2)) hcap)⟩
            have h1_le_gas : 1 ≤ gW.length := Nat.le_trans (Nat.one_le_pow _ _ (by omega)) hbg
            have ha_ok := match ha with
              | .closed ha0 => hbox_ok ha0 (by simp) | .cap _ ha1 => hbox_ok ha1 (by simp [h1_le_gas])
            cases s <;> exact ⟨ihf hf hbd'.1 hfbg, ha_ok⟩
        · intro args b ihas _ _ _ _ ht' hbd' hbg; cases ht' with
          | para hargs hb =>
            simp only [boxDepth, Nat.max_le] at hbd'
            have hasbg : (fullSizeArgs args + 3) ^ (4 ^ (d + 1)) ≤ gW.length :=
              Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSize]; omega) _) hbg
            have hbbg : (fullSize b + 3) ^ (4 ^ (d + 1)) ≤ gW.length :=
              Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSize]; omega) _) hbg
            have hctxb : ∀ {Γ'' : ImpCtx} {Δ'' : LinCtx} {Bs : List DLALType} {C : DLALType},
                HasDLALArgs Γ'' Δ'' args Bs → HasDLALType [] (Bs.map some) b C →
                ([] : ImpCtx).length + (Bs.map some).length ≤ gW.length := fun ha' _ => by
              have hle1 := length_le_fullSizeArgs args; have hle2 := hasDLALArgs_length_eq ha'
              have hle3 := Nat.le_self_pow (Nat.ne_zero_of_lt hone) (fullSizeArgs args + 3)
              simp only [List.length_nil, List.length_map, Nat.zero_add]; omega
            have hctx_ok := hctxb hargs hb
            have ih_b := normAtDepthTokCapW_enc gW cap d hb (by omega) hbbg hctx_ok hcap
            rw [eraseTy_normAtDepth] at ih_b
            obtain ⟨_, _, hty_r, hfs_r⟩ := normAtDepthTerm_spec gW.length d hb (by omega) hbbg
            have hlen_r := encTokList_toSkelToks_length_le_ctx hty_r
            rw [eraseTy_normAtDepth] at hlen_r
            exact ⟨ihas hargs hbd'.1 hasbg, ih_b, Nat.le_trans hlen_r (Nat.le_trans (Nat.mul_le_mul_left 22
              (Nat.pow_le_pow_left (by omega) 2)) hcap)⟩
        · intro _ ih _ _ _ ht' hbd' hbg; cases ht' with
          | tLam hb => exact ih hb hbd' (Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSize]; omega) _) hbg)
        · intro _ _ ih _ _ _ ht' hbd' hbg; cases ht' with
          | tApp hf => exact ih hf hbd' (Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSize]; omega) _) hbg)
        · intro _ _ _ _ _ _; trivial
        · intro _ _ ihas _ _ _ ht' hbd' hbg; cases ht' with
          | consImp _ has =>
            exact ihas has hbd' (Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSizeArgs]; omega) _) hbg)
        · intro u as ihu ihas _ _ _ ht' hbd' hbg; cases ht' with
          | consLin _ hu has =>
            simp only [boxDepthArgs, Nat.max_le] at hbd'
            exact ⟨ihu hu hbd'.1 (Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSizeArgs]; omega) _) hbg),
              ihas has hbd'.2 (Nat.le_trans (Nat.pow_le_pow_left (by dsimp [fullSizeArgs]; omega) _) hbg)⟩
      dsimp only [normAtDepthTokCapW]
      rw [normDepth0TokCapW_enc ht gW cap gW.length hctx hsq_t hcap]
      change mapDepth1TokCapW cap (normAtDepthTokCapW cap gW d) (encTokList (toSkelToks (eraseTy t0))) = _
      rw [mapDepth1TokCapW_enc cap _ (normAtDepthSkel gW.length d) (eraseTy t0) (hall.1 t0 hty0 hbd0' hfs0')]
      rw [eraseTy_normAtDepth, normAtDepthSkel, eraseTy_normDepth0]

/-! ## Section 3: Binary Word Decoder (`decodeWordTokW`) -/

private def revBitsStepW (acc : Word) : Word :=
  let rem := fstWord acc; let out := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: out)

private def revBitsW (w : Word) : Word :=
  sndWord (Nat.iterate revBitsStepW w.length (pairWord w []))

private theorem revBitsW_eq_reverse (w : Word) : revBitsW w = w.reverse := by
  suffices ∀ (xs acc : Word) (n : Nat), xs.length ≤ n →
      Nat.iterate revBitsStepW n (pairWord xs acc) = pairWord [] (xs.reverse ++ acc) by
    simpa only [revBitsW, sndWord_pairWord, List.append_nil] using
      congrArg sndWord (this w [] w.length (Nat.le_refl _))
  intro xs; induction xs with
  | nil =>
      intro acc n _; induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply]; simpa only [revBitsStepW, fstWord_pairWord,
          List.isEmpty_nil, ↓reduceIte] using ih (Nat.zero_le _)
  | cons b bs ih =>
      intro acc n hn; cases n with
      | zero => simp at hn
      | succ n' =>
          rw [Function.iterate_succ_apply]; sdec [revBitsStepW]
          rw [ih (b :: acc) n' (by simp at hn; omega)]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem core_revBitsW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).reverse) := by
  have hrm := core_fst_of core_fst; have hout := core_snd_of core_fst
  have hstep : CorePolyTimeFn (fun p => revBitsStepW (fstWord p)) :=
    (core_iteBool (core_isNil_of hrm) core_fst
      (core_pair (core_tailW_of hrm)
        (core_iteBool (core_headD_bit hrm) (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq
      fun p => by
        unfold revBitsStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
        by_cases h1 : (fstWord (fstWord p)).isEmpty = true
        · simp only [h1, ↓reduceIte]
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          cases (fstWord (fstWord p)).headD false <;> rfl
  have hbase : CorePolyTimeFn revBitsW :=
    core_snd_of (core_iter_env (step := fun a _ => revBitsStepW a) core_id (core_pair core_id (core_const [])) hstep
      (fun u acc => ∃ rm out, acc = pairWord rm out ∧ rm.length + out.length = u.length) 3 1
      (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
      (fun u acc ⟨rm, out, hacc, hsum⟩ => by
        subst hacc
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        unfold revBitsStepW; sdec
        cases rm with
        | nil => exact ⟨[], out, by sdec, hsum⟩
        | cons b bs => exact ⟨bs, b :: out, by sdec, by simp at hsum ⊢; omega⟩))
  exact (core_comp hbase hf).of_eq fun x => revBitsW_eq_reverse (f x)

private def encOptBool : Option Bool → Word
  | none => []
  | some b => [b]

private theorem nthListW_len_le (idx xs : Word) : (nthListW idx xs).length ≤ xs.length := by
  have hiter : ∀ (n : Nat) (w : Word), (Nat.iterate sndWord n w).length ≤ w.length := by
    intro n; induction n with
    | zero => intro _; exact Nat.le_refl _
    | succ n ih => intro w; rw [Function.iterate_succ_apply']; exact Nat.le_trans (sndWord_length_le _) (ih w)
  exact Nat.le_trans (fstWord_length_le _) (hiter idx.length xs)

private def mapArgTagsStepW (acc impTags linTags : Word) : Word :=
  let revOut := fstWord acc
  let rem := sndWord acc
  if rem.isEmpty then acc
  else
    let it := fstWord rem
    let it0 := fstWord it
    let itTail := sndWord it
    let tg :=
      if take4W it0 == encTag4 7 then nthListW (drop4W it0) impTags
      else if !itTail.isEmpty && (take4W (fstWord itTail) == encTag4 0) then
        nthListW (drop4W (fstWord itTail)) linTags
      else []
    pairWord (pairWord tg revOut) (sndWord rem)

private def mapArgTagsW (items impTags linTags : Word) : Word :=
  revListW (fstWord (Nat.iterate (fun a => mapArgTagsStepW a impTags linTags) items.length (pairWord [] items)))

private theorem core_mapArgTagsW {fitems fimp flin : Word → Word}
    (hitems : CorePolyTimeFn fitems) (himp : CorePolyTimeFn fimp) (hlin : CorePolyTimeFn flin) :
    CorePolyTimeFn (fun x => mapArgTagsW (fitems x) (fimp x) (flin x)) := by
  let step : Word → Word → Word := fun acc u => mapArgTagsStepW acc (fstWord u) (fstWord (sndWord u))
  have hacc := core_fst; have himpU := core_fst_of core_snd; have hlinU := core_fst_of (core_snd_of core_snd)
  have hrm := core_snd_of hacc; have hro := core_fst_of hacc
  have hit := core_fst_of hrm; have hit0 := core_fst_of hit; have hitTail := core_snd_of hit
  have htg := core_iteBool (core_tagEq hit0 7) (core_nthList (core_drop4_of hit0) himpU)
    (core_iteBool (core_andBool (core_isNonEmpty hitTail) (core_tagEq (core_fst_of hitTail) 0))
      (core_nthList (core_drop4_of (core_fst_of hitTail)) hlinU) (core_const []))
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of hrm) hacc
      (core_pair (core_pair htg hro) (core_snd_of hrm))).of_eq fun _ => rfl
  have hloop := core_iter_env (step := step) (core_snd_of core_snd)
    (core_pair (core_const []) (core_snd_of core_snd)) hstep
    (fun u acc => ∃ ro rm, acc = pairWord ro rm ∧ rm.length ≤ (sndWord (sndWord u)).length ∧
      ro.length ≤ ((sndWord (sndWord u)).length - rm.length) * (2 * u.length + 1))
    8 2
    (fun u => ⟨[], sndWord (sndWord u), rfl, Nat.le_refl _, by simp⟩)
    (fun u acc ⟨ro, rm, hacc, hrm_le, hro_le⟩ => by
      subst hacc
      have hsu := sndWord_length_le u; have hssu := sndWord_length_le (sndWord u)
      have hfu := fstWord_length_le u; have hfsu := fstWord_length_le (sndWord u)
      have hmul : ((sndWord (sndWord u)).length - rm.length) * (2 * u.length + 1) ≤ 3 * (u.length + 1) ^ 2 := by
        have h1 : (sndWord (sndWord u)).length - rm.length ≤ u.length + 1 := by omega
        have h2 : 2 * u.length + 1 ≤ 3 * (u.length + 1) := by omega
        have hmul' := Nat.mul_le_mul h1 h2
        rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul'
        exact hmul'
      have hlin_u : u.length + 1 ≤ (u.length + 1) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length]; omega, ?_⟩
      dsimp only [step]; unfold mapArgTagsStepW
      cases hrm0 : rm with
      | nil => exact ⟨ro, [], by sdec, Nat.zero_le _, by rw [hrm0] at hro_le; exact hro_le⟩
      | cons rb rbs =>
          rw [hrm0] at hrm_le hro_le
          have hlt := pairWord_decomp_lt (z := rb :: rbs) (List.cons_ne_nil _ _)
          have htg_le : (if take4W (fstWord (fstWord (rb :: rbs))) == encTag4 7 then
              nthListW (drop4W (fstWord (fstWord (rb :: rbs)))) (fstWord u)
            else if !(sndWord (fstWord (rb :: rbs))).isEmpty &&
                (take4W (fstWord (sndWord (fstWord (rb :: rbs)))) == encTag4 0) then
              nthListW (drop4W (fstWord (sndWord (fstWord (rb :: rbs))))) (fstWord (sndWord u))
            else []).length ≤ u.length := by
            split_ifs
            · exact Nat.le_trans (nthListW_len_le _ _) hfu
            · exact Nat.le_trans (Nat.le_trans (nthListW_len_le _ _) hfsu) hsu
            · exact Nat.zero_le _
          refine ⟨_, sndWord (rb :: rbs), by sdec; rfl, by omega, ?_⟩
          have hsub : (sndWord (sndWord u)).length - (sndWord (rb :: rbs)).length ≥
              ((sndWord (sndWord u)).length - (rb :: rbs).length) + 1 := by omega
          have hinc := Nat.mul_le_mul_right (2 * u.length + 1) hsub
          rw [Nat.add_mul, Nat.one_mul] at hinc
          rw [pairWord_length]; omega)
  exact (core_comp (core_revList (core_fst_of hloop)) (core_pair himp (core_pair hlin hitems))).of_eq
    fun _ => by sdec [mapArgTagsW, step]

private theorem mapArgTagsW_enc (args : List (Sum Nat DLALSkel)) (impTags linTags : List (Option Bool)) :
    mapArgTagsW (encTokListList (args.map toSkelTokArg))
        (encWordList (impTags.map encOptBool)) (encWordList (linTags.map encOptBool)) =
      encWordList ((args.map (fun
        | .inl k => (impTags[k]?).join
        | .inr (.var j) => (linTags[j]?).join
        | .inr _ => none)).map encOptBool) := by
  let slotFn : Sum Nat DLALSkel → Option Bool
    | .inl k => (impTags[k]?).join
    | .inr (.var j) => (linTags[j]?).join
    | .inr _ => none
  have hnth_imp : ∀ k, nthListW (encNat k) (encWordList (impTags.map encOptBool)) = encOptBool (impTags[k]?).join := by
    intro k; rw [nthListW_encWordList, List.getElem?_map]
    cases impTags[k]? with | none => rfl | some o => cases o <;> rfl
  have hnth_lin : ∀ j, nthListW (encNat j) (encWordList (linTags.map encOptBool)) = encOptBool (linTags[j]?).join := by
    intro j; rw [nthListW_encWordList, List.getElem?_map]
    cases linTags[j]? with | none => rfl | some o => cases o <;> rfl
  have hloop : ∀ (xs : List (Sum Nat DLALSkel)) (revOut : List Word) (n : Nat),
      xs.length ≤ n →
      Nat.iterate (fun a => mapArgTagsStepW a
          (encWordList (impTags.map encOptBool)) (encWordList (linTags.map encOptBool))) n
        (pairWord (encWordList revOut) (encTokListList (xs.map toSkelTokArg))) =
        pairWord (encWordList (((xs.map slotFn).map encOptBool).reverse ++ revOut)) [] := by
    intro xs; induction xs with
    | nil =>
        intro revOut n _
        have hidle : ∀ m, Nat.iterate (fun a => mapArgTagsStepW a
            (encWordList (impTags.map encOptBool)) (encWordList (linTags.map encOptBool))) m
            (pairWord (encWordList revOut) (encTokListList ([] : List (List SkelTok)))) =
            pairWord (encWordList revOut) (encTokListList ([] : List (List SkelTok))) := by
          intro m; induction m with
          | zero => rfl
          | succ m ih => rw [Function.iterate_succ_apply]; simpa only [mapArgTagsStepW, sndWord_pairWord,
              encTokListList, List.map_nil, encWordList, List.isEmpty_nil, ↓reduceIte] using ih
        simpa [encTokListList, encWordList] using hidle n
    | cons x xs ih =>
        intro revOut n hn; cases n with
        | zero => simp at hn
        | succ n' =>
            rw [Function.iterate_succ_apply]
            have hstep : mapArgTagsStepW
                (pairWord (encWordList revOut) (encTokListList ((x :: xs).map toSkelTokArg)))
                (encWordList (impTags.map encOptBool)) (encWordList (linTags.map encOptBool)) =
                pairWord (encWordList (encOptBool (slotFn x) :: revOut)) (encTokListList (xs.map toSkelTokArg)) := by
              cases x with
              | inl k =>
                  sdec [mapArgTagsStepW, encTokListList, List.map_cons, encWordList_cons_eq,
                    toSkelTokArg, encTokList_cons_eq, take4_beq, drop4W_encTok, SkelTok.payload, hnth_imp]
                  rfl
              | inr u =>
                  cases u with
                  | var j =>
                      sdec [mapArgTagsStepW, encTokListList, List.map_cons, encWordList_cons_eq,
                        toSkelTokArg, toSkelToks, encTokList_cons_eq, take4_beq, drop4W_encTok,
                        SkelTok.payload, hnth_lin]
                      rfl
                  | _ =>
                      all_goals
                        try cases ‹Option Nat›
                        all_goals
                          sdec [mapArgTagsStepW, encTokListList, List.map_cons, encWordList_cons_eq,
                            toSkelTokArg, toSkelToks, encTokList_cons_eq, take4_beq_k0, take4_beq_k7,
                            SkelTok.tag, pairWord_isEmpty_eq_false, slotFn, encOptBool]
                          simp
            rw [hstep, ih (encOptBool (slotFn x) :: revOut) n' (by simp at hn; omega)]
            simp [List.map_cons, List.reverse_cons, List.append_assoc, slotFn]
  unfold mapArgTagsW
  have hge : args.length ≤ (encTokListList (args.map toSkelTokArg)).length := by
    simpa only [encTokListList, List.length_map] using
      encWordList_length_ge ((args.map toSkelTokArg).map encTokList)
  have h0 : ([] : Word) = encWordList [] := rfl
  rw [h0, hloop args [] _ hge, fstWord_pairWord, List.append_nil, revListW_encWordList, List.reverse_reverse]

private def decodeTokStepW (acc : Word) : Word :=
  let dn := fstWord acc
  let impTags := fstWord (sndWord acc)
  let linTags := fstWord (sndWord (sndWord acc))
  let ro := fstWord (sndWord (sndWord (sndWord acc)))
  let rm := sndWord (sndWord (sndWord (sndWord acc)))
  if !dn.isEmpty then acc
  else if rm.isEmpty then pairWord [true] (pairWord impTags (pairWord linTags (pairWord ro [])))
  else
    let tok0 := fstWord rm; let rm1 := sndWord rm; let t0 := take4W tok0
    if t0 == encTag4 1 then
      pairWord [] (pairWord impTags (pairWord (pairWord [] linTags) (pairWord ro rm1)))
    else if !rm1.isEmpty && (t0 == encTag4 2) && (take4W (fstWord rm1) == encTag4 0) then
      let tag := nthListW (drop4W (fstWord rm1)) linTags
      if tag.isEmpty then pairWord [true] (pairWord impTags (pairWord linTags (pairWord ro [])))
      else pairWord [] (pairWord impTags (pairWord linTags (pairWord (tag.headD false :: ro) (sndWord rm1))))
    else if t0 == encTag4 6 then
      let sp := splitManySubtreesW (drop4W tok0) rm1
      let linTags' := capGuardW rm1 (mapArgTagsW (fstWord sp) impTags linTags)
      let rm' := capGuardW rm1 (sndWord sp)
      pairWord [] (pairWord [] (pairWord linTags' (pairWord ro rm')))
    else pairWord [true] (pairWord impTags (pairWord linTags (pairWord ro [])))

private def peelParaStepW (ts : Word) : Word :=
  if ts.isEmpty then ts
  else
    let tok0 := fstWord ts; let rm1 := sndWord ts
    if take4W tok0 == encTag4 6 then capGuardW rm1 (sndWord (splitManySubtreesW (drop4W tok0) rm1))
    else ts

private def peelParaW (ts : Word) : Word :=
  Nat.iterate peelParaStepW ts.length ts

private theorem core_peelParaW : CorePolyTimeFn peelParaW := by
  have hacc := core_fst; have htok0 := core_fst_of hacc; have hrm1 := core_snd_of hacc
  have hsp := core_splitManySubtrees (core_drop4_of htok0) hrm1
  have hstep : CorePolyTimeFn (fun p => peelParaStepW (fstWord p)) :=
    (core_iteBool (core_isNil_of hacc) hacc
      (core_iteBool (core_tagEq htok0 6) (core_capGuard hrm1 (core_snd_of hsp)) hacc)).of_eq fun _ => rfl
  exact core_iter_env (step := fun a _ => peelParaStepW a) core_id core_id hstep
    (fun u acc => acc.length ≤ u.length) 1 1 (fun u => Nat.le_refl _) fun u acc hle => by
      refine ⟨by simp; omega, ?_⟩
      unfold peelParaStepW
      cases acc with
      | nil => sdec; exact hle
      | cons b bs =>
          have hlt := pairWord_decomp_lt (z := b :: bs) (List.cons_ne_nil _ _)
          sdec; split_ifs
          · exact Nat.le_trans (capGuardW_len_le _ _) (by omega)
          · exact hle

private def decodeWordTokCoreW (ts : Word) : Word :=
  let r1 := sndWord ts; let r2 := sndWord r1; let body := sndWord r2
  if !ts.isEmpty && !r1.isEmpty && !r2.isEmpty &&
      (take4W (fstWord ts) == encTag4 9) && (take4W (fstWord r1) == encTag4 3) &&
      (take4W (fstWord r2) == encTag4 3) then
    let initImp := pairWord [true] (pairWord [false] [])
    let res := Nat.iterate decodeTokStepW body.length
      (pairWord [] (pairWord initImp (pairWord [] (pairWord [] body))))
    (fstWord (sndWord (sndWord (sndWord res)))).reverse
  else []

private theorem core_decodeWordTokCoreW : CorePolyTimeFn decodeWordTokCoreW := by
  have hacc := core_fst
  have hdn := core_fst_of hacc
  have himp := core_fst_of (core_snd_of hacc)
  have hlin := core_fst_of (core_snd_of (core_snd_of hacc))
  have hro := core_fst_of (core_snd_of (core_snd_of (core_snd_of hacc)))
  have hrm := core_snd_of (core_snd_of (core_snd_of (core_snd_of hacc)))
  have htok0 := core_fst_of hrm; have hrm1 := core_snd_of hrm
  have htag := core_nthList (core_drop4_of (core_fst_of hrm1)) hlin
  have hsp := core_splitManySubtrees (core_drop4_of htok0) hrm1
  have hlin' := core_capGuard hrm1 (core_mapArgTagsW (core_fst_of hsp) himp hlin)
  have hrm' := core_capGuard hrm1 (core_snd_of hsp)
  have hstop := core_pair (core_const [true]) (core_pair himp (core_pair hlin (core_pair hro (core_const []))))
  have hstep : CorePolyTimeFn (fun p => decodeTokStepW (fstWord p)) :=
    (core_iteBool (core_isNonEmpty hdn) hacc
      (core_iteBool (core_isNil_of hrm) hstop
        (core_iteBool (core_tagEq htok0 1)
          (core_pair (core_const []) (core_pair himp (core_pair (core_pair (core_const []) hlin) (core_pair hro hrm1))))
          (core_iteBool (core_andBool (core_andBool (core_isNonEmpty hrm1) (core_tagEq htok0 2))
              (core_tagEq (core_fst_of hrm1) 0))
            (core_iteBool (core_isNil_of htag) hstop
              (core_pair (core_const []) (core_pair himp (core_pair hlin
                (core_pair (core_iteBool (core_headD_bit htag) (core_consBit_of hro true)
                  (core_consBit_of hro false)) (core_snd_of hrm1))))))
            (core_iteBool (core_tagEq htok0 6)
              (core_pair (core_const []) (core_pair (core_const []) (core_pair hlin' (core_pair hro hrm'))))
              hstop))))).of_eq fun p => by
      unfold decodeTokStepW; dsimp only [fstWord_pairWord, sndWord_pairWord]
      split_ifs with c0 c1 c2 c3 c4 c5 c6
      all_goals try rfl
      · simp only [c5]
      · simp only [Bool.eq_false_iff.mpr c5]
  let initImp := pairWord [true] (pairWord [false] [])
  have hloop : CorePolyTimeFn (fun body =>
      Nat.iterate decodeTokStepW body.length (pairWord [] (pairWord initImp (pairWord [] (pairWord [] body))))) :=
    core_iter_env (step := fun a _ => decodeTokStepW a) core_id
      (core_pair (core_const []) (core_pair (core_const initImp)
        (core_pair (core_const []) (core_pair (core_const []) core_id))))
      hstep
      (fun u acc => ∃ (dn : Bool) (imp lin ro rm : Word),
        acc = pairWord (if dn then [true] else []) (pairWord imp (pairWord lin (pairWord ro rm))) ∧
        imp.length ≤ 10 ∧ rm.length ≤ u.length ∧
        lin.length + rm.length ≤ 2 * u.length ∧ ro.length + rm.length ≤ u.length)
      30 1
      (fun u => ⟨false, initImp, [], [], u, rfl, by decide, Nat.le_refl _, by simp; omega, by simp⟩)
      (fun u acc ⟨dn, imp, lin, ro, rm, hacc, himp_le, hrm_le, hlin_le, hro_le⟩ => by
        subst hacc
        refine ⟨?_, ?_⟩
        · cases dn <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            rw [pairWord_length, pairWord_length, pairWord_length, pairWord_length, Nat.pow_one] <;>
            simp only [List.length_nil, List.length_singleton] <;> omega
        · unfold decodeTokStepW; cases dn
          · cases hrm0 : rm with
            | nil => exact ⟨true, imp, lin, ro, [], by sdec, himp_le, Nat.zero_le _, by rw [hrm0] at hlin_le; omega,
                by rw [hrm0] at hro_le; omega⟩
            | cons rb rbs =>
                rw [hrm0] at hrm_le hlin_le hro_le
                have hlt := pairWord_decomp_lt (z := rb :: rbs) (List.cons_ne_nil _ _)
                sdec
                split_ifs with c1 c2 c3 c4
                · exact ⟨false, imp, pairWord [] lin, ro, sndWord (rb :: rbs), rfl, himp_le,
                    by omega, by rw [pairWord_length, List.length_nil]; omega, by omega⟩
                · exact ⟨true, imp, lin, ro, [], rfl, himp_le, Nat.zero_le _,
                    by simp only [List.length_nil, Nat.add_zero]; omega,
                    by simp only [List.length_nil, Nat.add_zero]; omega⟩
                · have hne1 : sndWord (rb :: rbs) ≠ [] := fun h => by
                    rw [h, List.isEmpty_nil] at c2; cases c2
                  have hlt1 := pairWord_decomp_lt hne1
                  refine ⟨false, imp, lin, _, sndWord (sndWord (rb :: rbs)), rfl, himp_le, by omega, by omega, ?_⟩
                  simp only [List.length_cons]; omega
                · have hcap1 := capGuardW_len_le (sndWord (rb :: rbs))
                    (mapArgTagsW (fstWord (splitManySubtreesW (drop4W (fstWord (rb :: rbs))) (sndWord (rb :: rbs))))
                      imp lin)
                  have hcap2 := capGuardW_len_le (sndWord (rb :: rbs))
                    (sndWord (splitManySubtreesW (drop4W (fstWord (rb :: rbs))) (sndWord (rb :: rbs))))
                  exact ⟨false, [], _, ro, _, rfl, Nat.zero_le _, by omega, by omega, by omega⟩
                · exact ⟨true, imp, lin, ro, [], rfl, himp_le, Nat.zero_le _,
                    by simp only [List.length_nil, Nat.add_zero]; omega,
                    by simp only [List.length_nil, Nat.add_zero]; omega⟩
          · exact ⟨true, imp, lin, ro, rm, by sdec, himp_le, hrm_le, hlin_le, hro_le⟩)
  have hr1 := core_snd; have hr2 := core_snd_of hr1; have hbd := core_snd_of hr2
  have hcond := core_andBool (core_andBool (core_andBool (core_andBool (core_andBool (core_isNonEmpty core_id)
    (core_isNonEmpty hr1)) (core_isNonEmpty hr2)) (core_tagEq core_fst 9)) (core_tagEq (core_fst_of hr1) 3))
    (core_tagEq (core_fst_of hr2) 3)
  exact (core_iteBool hcond
    (core_revBitsW (core_comp (core_fst_of (core_snd_of (core_snd_of (core_snd_of hloop)))) hbd))
    (core_const [])).of_eq fun _ => rfl

/-- Word-level decoder realizing `decodeDLALWord` on encoded serialized `DLAL` terms,
peeling outer `para` wrappers before decoding the `WordDLAL` kernel. -/
def decodeWordTokW (ts : Word) : Word :=
  decodeWordTokCoreW (peelParaW ts)

/-- `decodeWordTokW` is in `CorePolyTimeFn`. -/
theorem core_decodeWordTokW : CorePolyTimeFn decodeWordTokW :=
  (core_comp core_decodeWordTokCoreW core_peelParaW).of_eq fun _ => rfl

private theorem decodeTokStepW_done (k : Nat) (imp lin ro rm : Word) :
    Nat.iterate decodeTokStepW k (pairWord [true] (pairWord imp (pairWord lin (pairWord ro rm)))) =
      pairWord [true] (pairWord imp (pairWord lin (pairWord ro rm))) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply]
      simpa only [decodeTokStepW, fstWord_pairWord, List.isEmpty_cons, Bool.not_false, ↓reduceIte] using ih

private theorem encWordList_encOptBool_le (xs : List (Option Bool)) :
    (encWordList (xs.map encOptBool)).length ≤ 3 * xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons o xs ih =>
      have ho : (encOptBool o).length ≤ 1 := by cases o <;> simp [encOptBool]
      simp only [List.map_cons, encWordList_cons_eq, pairWord_length, List.length_cons]
      omega

private theorem encTokList_toSkelToksArgs_ge (args : List (Sum Nat DLALSkel)) (suf : List SkelTok) :
    9 * args.length ≤ (encTokList (toSkelToksArgs args ++ suf)).length := by
  have hlen_tk : ∀ tk : SkelTok, 4 ≤ (encTok tk).length := fun tk => by
    rw [encTok_length]; exact Nat.le_add_right _ _
  have hlen_list : ∀ xs : List SkelTok, 9 * xs.length ≤ (encTokList xs).length := fun xs => by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons t ts ih =>
        have ht := hlen_tk t
        simp only [encTokList_cons_eq, pairWord_length, List.length_cons]; omega
  have hge_ts : args.length ≤ (toSkelToksArgs args ++ suf).length := by
    have ha : args.length ≤ (toSkelToksArgs args).length := by
      clear hlen_tk hlen_list
      induction args with
      | nil => exact Nat.zero_le _
      | cons x xs ih =>
          cases x with
          | inl _ => simp [toSkelToksArgs]; omega
          | inr u => have := skelSize_pos u; rw [← toSkelToks_length_all.1 u] at this; simp [toSkelToksArgs]; omega
    simp only [List.length_append]; omega
  exact Nat.le_trans (Nat.mul_le_mul_left 9 hge_ts) (hlen_list _)

private theorem encTokList_append_right_le (xs ys : List SkelTok) :
    (encTokList ys).length ≤ (encTokList (xs ++ ys)).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
      simp only [List.cons_append, encTokList_cons_eq, pairWord_length]
      omega

/-- `decodeWordTokW` realizes `decodeDLALWordSkel` on encoded serialized `DLALSkel` terms. -/
theorem decodeWordTokW_enc (s : DLALSkel) :
    decodeWordTokW (encTokList (toSkelToks s)) = decodeDLALWordSkel s := by
  have hstop126 : ∀ (u' : DLALSkel) (impTags linTags : List (Option Bool)) (ro : Word),
      (∀ b, u' ≠ .lamLin b) → (∀ f a, u' ≠ .appLin f a) → (∀ args b, u' ≠ .para args b) →
      decodeTokStepW (pairWord [] (pairWord (encWordList (impTags.map encOptBool))
        (pairWord (encWordList (linTags.map encOptBool)) (pairWord ro (encTokList (toSkelToks u')))))) =
        pairWord [true] (pairWord (encWordList (impTags.map encOptBool))
          (pairWord (encWordList (linTags.map encOptBool)) (pairWord ro []))) := by
    intro u' impTags' linTags' ro' h1 h2 h6
    have htk : ∃ tk r, toSkelToks u' = tk :: r ∧ tk.tag ≠ 1 ∧ tk.tag ≠ 2 ∧ tk.tag ≠ 6 := by
      cases u' with
      | lamLin _ => exact absurd rfl (h1 _)
      | appLin _ _ => exact absurd rfl (h2 _ _)
      | para _ _ => exact absurd rfl (h6 _ _)
      | var _ => exact ⟨_, _, rfl, by simp [SkelTok.tag]⟩
      | lamImp _ => exact ⟨_, _, rfl, by decide⟩
      | appImp _ o _ => cases o <;> exact ⟨_, _, rfl, by simp [SkelTok.tag]⟩
      | tLam _ => exact ⟨_, _, rfl, by decide⟩
      | tApp _ => exact ⟨_, _, rfl, by decide⟩
    rcases htk with ⟨tk, r, hu', hne1, hne2, hne6⟩
    have e1 := take4_beq_false (t := tk) (k := 1) (by rwa [Nat.min_eq_left (by decide : 1 ≤ 10)])
    have e2 := take4_beq_false (t := tk) (k := 2) (by rwa [Nat.min_eq_left (by decide : 2 ≤ 10)])
    have e6 := take4_beq_false (t := tk) (k := 6) (by rwa [Nat.min_eq_left (by decide : 6 ≤ 10)])
    rw [hu', encTokList_cons_eq]; sdec [decodeTokStepW, e1, e2, e6]
  have hbody : ∀ (sz : Nat) (u : DLALSkel) (impTags linTags : List (Option Bool)) (ro : Word) (n : Nat),
      (toSkelToks u).length ≤ sz → (toSkelToks u).length ≤ n →
      (fstWord (sndWord (sndWord (sndWord (Nat.iterate decodeTokStepW n
        (pairWord [] (pairWord (encWordList (impTags.map encOptBool))
          (pairWord (encWordList (linTags.map encOptBool)) (pairWord ro (encTokList (toSkelToks u))))))))))).reverse =
        ro.reverse ++ decodeWordBodySkel impTags linTags u := by
    intro sz; induction sz with
    | zero =>
        intro u _ _ _ _ hsz _; have hp := skelSize_pos u; rw [← toSkelToks_length_all.1 u] at hp; omega
    | succ sz ih =>
        intro u impTags linTags ro n hsz hn
        cases n with
        | zero => have hp := skelSize_pos u; rw [← toSkelToks_length_all.1 u] at hp; omega
        | succ n' =>
            cases u with
            | lamLin b =>
                rw [Function.iterate_succ_apply]
                have hst : decodeTokStepW (pairWord [] (pairWord (encWordList (impTags.map encOptBool))
                    (pairWord (encWordList (linTags.map encOptBool))
                      (pairWord ro (encTokList (toSkelToks (.lamLin b))))))) =
                    pairWord [] (pairWord (encWordList (impTags.map encOptBool))
                      (pairWord (encWordList ((none :: linTags).map encOptBool))
                        (pairWord ro (encTokList (toSkelToks b))))) := by
                  sdec [decodeTokStepW, toSkelToks, encTokList_cons_eq, take4_beq, List.map_cons, encOptBool,
                    encWordList]
                  rfl
                rw [hst]
                exact ih b impTags (none :: linTags) ro n' (by simp [toSkelToks] at hsz; omega)
                  (by simp [toSkelToks] at hn; omega)
            | appLin f rest =>
                by_cases hfv : ∃ i, f = .var i
                · rcases hfv with ⟨i, rfl⟩
                  rw [Function.iterate_succ_apply]
                  have hnth : nthListW (encNat i) (encWordList (linTags.map encOptBool)) =
                      encOptBool (linTags[i]?).join := by
                    rw [nthListW_encWordList, List.getElem?_map]
                    cases linTags[i]? with | none => rfl | some o => cases o <;> rfl
                  have hpre : decodeTokStepW (pairWord [] (pairWord (encWordList (impTags.map encOptBool))
                      (pairWord (encWordList (linTags.map encOptBool))
                        (pairWord ro (encTokList (toSkelToks (.appLin (.var i) rest))))))) =
                      if (encOptBool (linTags[i]?).join).isEmpty then
                        pairWord [true] (pairWord (encWordList (impTags.map encOptBool))
                          (pairWord (encWordList (linTags.map encOptBool)) (pairWord ro [])))
                      else
                        pairWord [] (pairWord (encWordList (impTags.map encOptBool))
                          (pairWord (encWordList (linTags.map encOptBool))
                            (pairWord ((encOptBool (linTags[i]?).join).headD false :: ro)
                              (encTokList (toSkelToks rest))))) := by
                    sdec [decodeTokStepW, toSkelToks, List.cons_append, List.singleton_append,
                      encTokList_cons_eq, take4_beq_k0, take4_beq_k1, take4_beq_k2, take4_beq_k6,
                      SkelTok.tag, pairWord_isEmpty_eq_false, drop4W_encTok, SkelTok.payload, hnth]
                    simp
                  rw [hpre]
                  cases hg : (linTags[i]?).join with
                  | none =>
                      simp only [encOptBool, List.isEmpty_nil, ↓reduceIte, decodeTokStepW_done,
                        fstWord_pairWord, sndWord_pairWord, decodeWordBodySkel, hg, List.append_nil]
                  | some b =>
                      simp only [encOptBool, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                        List.headD_cons, decodeWordBodySkel, hg]
                      rw [ih rest impTags linTags (b :: ro) n'
                        (by simp [toSkelToks] at hsz; omega) (by simp [toSkelToks] at hn; omega)]
                      simp [List.reverse_cons, List.append_assoc]
                · rw [Function.iterate_succ_apply]
                  have htk : ∃ tk r, toSkelToks f = tk :: r ∧ tk.tag ≠ 0 := by
                    cases f with
                    | var i => exact absurd rfl (hfv ⟨i, ·⟩)
                    | lamLin _ => exact ⟨_, _, rfl, by decide⟩
                    | appLin _ _ => exact ⟨_, _, rfl, by decide⟩
                    | lamImp _ => exact ⟨_, _, rfl, by decide⟩
                    | appImp _ o _ => cases o <;> exact ⟨_, _, rfl, by simp [SkelTok.tag]⟩
                    | para _ _ => exact ⟨_, _, rfl, by simp [SkelTok.tag]⟩
                    | tLam _ => exact ⟨_, _, rfl, by decide⟩
                    | tApp _ => exact ⟨_, _, rfl, by decide⟩
                  rcases htk with ⟨tk, r, hf_eq, htk0⟩
                  have hne0 : (take4W (encTok tk) == encTag4 0) = false :=
                    take4_beq_false (by rwa [Nat.min_eq_left (by decide : 0 ≤ 10)])
                  have hmiss : decodeTokStepW (pairWord [] (pairWord (encWordList (impTags.map encOptBool))
                      (pairWord (encWordList (linTags.map encOptBool))
                        (pairWord ro (encTokList (toSkelToks (.appLin f rest))))))) =
                      pairWord [true] (pairWord (encWordList (impTags.map encOptBool))
                        (pairWord (encWordList (linTags.map encOptBool)) (pairWord ro []))) := by
                    sdec [decodeTokStepW, toSkelToks, hf_eq, List.cons_append, encTokList_cons_eq,
                      take4_beq_k1, take4_beq_k2, take4_beq_k6, hne0, SkelTok.tag, pairWord_isEmpty_eq_false]
                    simp
                  have hdec_eq : decodeWordBodySkel impTags linTags (.appLin f rest) = [] := by
                    cases f with
                    | var i => exact absurd rfl (hfv ⟨i, ·⟩)
                    | _ => rfl
                  rw [hmiss, decodeTokStepW_done, hdec_eq]
                  simp
            | para args b =>
                rw [Function.iterate_succ_apply]
                let slotFn : Sum Nat DLALSkel → Option Bool
                  | .inl k => (impTags[k]?).join
                  | .inr (.var j) => (linTags[j]?).join
                  | .inr _ => none
                let linTags' := args.map slotFn
                have hcap1 : (encWordList (linTags'.map encOptBool)).length ≤
                    (encTokList (toSkelToksArgs args ++ toSkelToks b)).length := by
                  have h1 := encWordList_encOptBool_le linTags'
                  have h2 := encTokList_toSkelToksArgs_ge args (toSkelToks b)
                  have h3 : linTags'.length = args.length := List.length_map _; omega
                have hcap2 : (encTokList (toSkelToks b)).length ≤
                    (encTokList (toSkelToksArgs args ++ toSkelToks b)).length := encTokList_append_right_le _ _
                have hst : decodeTokStepW (pairWord [] (pairWord (encWordList (impTags.map encOptBool))
                    (pairWord (encWordList (linTags.map encOptBool))
                      (pairWord ro (encTokList (toSkelToks (.para args b))))))) =
                    pairWord [] (pairWord (encWordList ([].map encOptBool))
                      (pairWord (encWordList (linTags'.map encOptBool))
                        (pairWord ro (encTokList (toSkelToks b))))) := by
                  sdec [decodeTokStepW, toSkelToks, List.cons_append, encTokList_cons_eq, take4_beq_k0,
                    take4_beq_k1, take4_beq_k2, take4_beq_k6, SkelTok.tag, pairWord_isEmpty_eq_false,
                    drop4W_encTok, SkelTok.payload, splitManySubtreesW_args_enc, mapArgTagsW_enc]
                  rw [capGuardW_eq hcap1, capGuardW_eq hcap2]; simp [encWordList]
                rw [hst]; exact ih b [] linTags' ro n' (by simp [toSkelToks] at hsz; omega)
                  (by simp [toSkelToks] at hn; omega)
            | _ =>
                all_goals
                  rw [Function.iterate_succ_apply, hstop126]; · rw [decodeTokStepW_done]; simp [decodeWordBodySkel]
                  · intro _ h; cases h
                  · intro _ _ h; cases h
                  · intro _ _ h; cases h
  -- Outer 3-token match (`tLam (lamImp (lamImp body))`):
  have hnil : ∀ w, ((!w.isEmpty && !(sndWord w).isEmpty && !(sndWord (sndWord w)).isEmpty &&
      (take4W (fstWord w) == encTag4 9) && (take4W (fstWord (sndWord w)) == encTag4 3) &&
      (take4W (fstWord (sndWord (sndWord w))) == encTag4 3)) = false) → decodeWordTokCoreW w = [] :=
    fun w h => by sdec [decodeWordTokCoreW, h]
  have htag9 : ∀ (tk : SkelTok) (rest : List SkelTok), tk.tag ≠ 9 →
      decodeWordTokCoreW (encTokList (tk :: rest)) = [] := fun tk rest ht => hnil _ (by
    have h9 : (take4W (encTok tk) == encTag4 9) = false :=
      take4_beq_false (by rwa [Nat.min_eq_left (by decide : 9 ≤ 10)])
    rw [encTokList_cons_eq, fstWord_pairWord, h9]; simp)
  have hcore_enc : ∀ u : DLALSkel, (∀ args b, u ≠ .para args b) →
      decodeWordTokCoreW (encTokList (toSkelToks u)) = decodeDLALWordSkel u := by
    intro u hu
    cases u with
    | para args b => exact absurd rfl (hu args b)
    | tLam u =>
        cases u with
        | lamImp v =>
            cases v with
            | lamImp body =>
                sdec [decodeWordTokCoreW, decodeDLALWordSkel, toSkelToks, List.cons_append, encTokList_cons_eq,
                  take4_beq_k3, take4_beq_k9, SkelTok.tag, pairWord_isEmpty_eq_false]
                simp
                have hinit : pairWord [true] (pairWord [false] []) =
                    encWordList ([some true, some false].map encOptBool) := rfl
                have hge : (toSkelToks body).length ≤ (encTokList (toSkelToks body)).length := by
                  simpa only [encTokList, List.length_map] using encWordList_length_ge ((toSkelToks body).map encTok)
                have hres := hbody (toSkelToks body).length body [some true, some false] [] []
                  (encTokList (toSkelToks body)).length (Nat.le_refl _) hge
                simp only [List.map_nil, encWordList, List.reverse_nil, List.nil_append] at hres
                rw [← hinit] at hres
                exact hres
            | _ => all_goals (try cases ‹Option Nat›) <;>
                (rw [hnil _ (by sdec [toSkelToks, List.cons_append, List.append_assoc, encTokList_cons_eq,
                  take4_beq_k3, take4_beq_k9, SkelTok.tag, pairWord_isEmpty_eq_false]; simp)]; rfl)
        | _ => all_goals (try cases ‹Option Nat›) <;>
            (rw [hnil _ (by sdec [toSkelToks, List.cons_append, List.append_assoc, encTokList_cons_eq,
              take4_beq_k3, take4_beq_k9, SkelTok.tag, pairWord_isEmpty_eq_false]; simp)]; rfl)
    | var i => exact htag9 (.var i) [] (by simp [SkelTok.tag])
    | lamLin _ => exact htag9 .lamLin _ (by decide)
    | appLin _ _ => exact htag9 .appLin _ (by decide)
    | lamImp _ => exact htag9 .lamImp _ (by decide)
    | appImp _ o _ =>
        cases o <;> [exact htag9 .appImpNone _ (by decide); exact htag9 (.appImpSome _) _ (by simp [SkelTok.tag])]
    | tApp _ => exact htag9 .tApp _ (by decide)
  have hnonpara : ∀ (u : DLALSkel) (n : Nat), (∀ args b, u ≠ .para args b) →
      Nat.iterate peelParaStepW n (encTokList (toSkelToks u)) = encTokList (toSkelToks u) := by
    intro u n hu
    have htk : ∃ tk r, toSkelToks u = tk :: r ∧ tk.tag ≠ 6 := by
      cases u with
      | var _ => exact ⟨_, _, rfl, by simp [SkelTok.tag]⟩
      | lamLin _ => exact ⟨_, _, rfl, by decide⟩
      | appLin _ _ => exact ⟨_, _, rfl, by decide⟩
      | lamImp _ => exact ⟨_, _, rfl, by decide⟩
      | appImp _ o _ => cases o <;> exact ⟨_, _, rfl, by simp [SkelTok.tag]⟩
      | para args b => exact absurd rfl (hu args b)
      | tLam _ => exact ⟨_, _, rfl, by decide⟩
      | tApp _ => exact ⟨_, _, rfl, by decide⟩
    rcases htk with ⟨tk, r, hu_eq, hne6⟩
    have e6 : (take4W (encTok tk) == encTag4 6) = false :=
      take4_beq_false (by rwa [Nat.min_eq_left (by decide : 6 ≤ 10)])
    have hfix : peelParaStepW (encTokList (toSkelToks u)) = encTokList (toSkelToks u) := by
      sdec [peelParaStepW, hu_eq, encTokList_cons_eq, e6, pairWord_isEmpty_eq_false]
    induction n with
    | zero => rfl
    | succ m ihm => rw [Function.iterate_succ_apply, hfix, ihm]
  have hpeel : ∀ (n : Nat) (u : DLALSkel), (toSkelToks u).length ≤ n →
      ∃ u' : DLALSkel, (∀ args b, u' ≠ .para args b) ∧
        decodeDLALWordSkel u = decodeDLALWordSkel u' ∧
        Nat.iterate peelParaStepW n (encTokList (toSkelToks u)) = encTokList (toSkelToks u') := by
    intro n; induction n with
    | zero =>
        intro u hu
        have hne := toSkelToks_ne_nil u
        have hlen : 0 < (toSkelToks u).length := List.length_pos_of_ne_nil hne
        omega
    | succ n' ih =>
        intro u hn
        have hbase : ∀ v : DLALSkel, (∀ args b, v ≠ .para args b) →
            ∃ u' : DLALSkel, (∀ args b, u' ≠ .para args b) ∧
              decodeDLALWordSkel v = decodeDLALWordSkel u' ∧
              Nat.iterate peelParaStepW (n' + 1) (encTokList (toSkelToks v)) = encTokList (toSkelToks u') :=
          fun v hv => ⟨v, hv, rfl, hnonpara v (n' + 1) hv⟩
        cases u with
        | para args b =>
            have hcap : (encTokList (toSkelToks b)).length ≤
                (encTokList (toSkelToksArgs args ++ toSkelToks b)).length := encTokList_append_right_le _ _
            have hstep : peelParaStepW (encTokList (toSkelToks (.para args b))) = encTokList (toSkelToks b) := by
              sdec [peelParaStepW, toSkelToks, List.cons_append, encTokList_cons_eq,
                take4_beq_k6, SkelTok.tag, pairWord_isEmpty_eq_false, drop4W_encTok, SkelTok.payload,
                splitManySubtreesW_args_enc]
              exact capGuardW_eq hcap
            have hlen_b : (toSkelToks b).length ≤ n' := by
              simp only [toSkelToks, List.length_cons, List.length_append] at hn; omega
            obtain ⟨u', hu', hdec, hiter⟩ := ih b hlen_b
            refine ⟨u', hu', hdec, ?_⟩
            rw [Function.iterate_succ_apply, hstep, hiter]
        | var i => exact hbase (.var i) (fun _ _ h => by cases h)
        | lamLin b => exact hbase (.lamLin b) (fun _ _ h => by cases h)
        | appLin f a => exact hbase (.appLin f a) (fun _ _ h => by cases h)
        | lamImp b => exact hbase (.lamImp b) (fun _ _ h => by cases h)
        | appImp f o a => exact hbase (.appImp f o a) (fun _ _ h => by cases h)
        | tLam b => exact hbase (.tLam b) (fun _ _ h => by cases h)
        | tApp f => exact hbase (.tApp f) (fun _ _ h => by cases h)
  have hge_s : (toSkelToks s).length ≤ (encTokList (toSkelToks s)).length := by
    simpa only [encTokList, List.length_map] using encWordList_length_ge ((toSkelToks s).map encTok)
  obtain ⟨u', hu', hdec, hiter⟩ := hpeel (encTokList (toSkelToks s)).length s hge_s
  rw [decodeWordTokW, peelParaW, hiter, hcore_enc u' hu', ← hdec]

/-! ## Section 4: Top-Level `DLAL → FP` Soundness Theorems -/

/-- **Soundness (`InDLALComputable → CorePolyTimeFn`):** Every function computable in `DLAL`
realizes a `CorePolyTimeFn` via `encInitTermDLALW`, `normAtDepthTokCapW`, and `decodeWordTokW`. -/
theorem inDLALComputable_to_corePolyTimeFn (F : Word → Word) (hF : InDLALComputable F) :
    CorePolyTimeFn F := by
  rcases hF with ⟨d_out, P, hP_ty, hP_eval⟩
  let D := Nat.max (boxDepth P) 2
  let K := fullSize P + 10
  let Exp := 4 ^ (D + 1)
  let C_gas := K ^ Exp + 1
  let C_cap := 22 * (2 * C_gas + 1) ^ 2
  let gFn : Word → Word := fun w => List.replicate (C_gas * (w.length + 1) ^ Exp) true
  let cFn : Word → Word := fun w => List.replicate (C_cap * (w.length + 1) ^ (2 * Exp)) true
  let evalW : Word → Word := fun w =>
    decodeWordTokW (normAtDepthTokCapW (cFn w) (gFn w) D (encInitTermDLALW P w))
  have heval : CorePolyTimeFn evalW :=
    core_comp core_decodeWordTokW
      (core_normAtDepthTokCapW D (core_polyBudget C_cap (2 * Exp)) (core_polyBudget C_gas Exp)
        (core_encInitTermDLALW P))
  refine heval.of_eq fun w => ?_
  let t := DLALTerm.appImp P none (encodeDLALWord w)
  have ht : HasDLALType [] [] t (WordDLALAt d_out) :=
    .appImp hP_ty (.closed (encodeDLALWord_hasType w))
  have hbd : boxDepth t ≤ D := by
    dsimp only [t, D, boxDepth]; rw [boxDepth_encodeDLALWord]
  have hfs_le : fullSize t + 3 ≤ K * (w.length + 1) := by
    dsimp only [t, K, fullSize]; rw [fullSize_encodeDLALWord]
    have h1 := Nat.le_mul_of_pos_right (fullSize P) (by omega : 0 < w.length + 1)
    have h3 : 10 * (w.length + 1) = 10 * w.length + 10 := Nat.mul_add 10 _ _
    have hp := fullSize_pos P; rw [Nat.add_mul]; omega
  let gas := (gFn w).length
  have hgas_len : gas = C_gas * (w.length + 1) ^ Exp := List.length_replicate
  have hgas : (fullSize t + 3) ^ (4 ^ (D + 1)) ≤ gas := by
    rw [hgas_len]; have hpow := Nat.pow_le_pow_left hfs_le Exp; rw [Nat.mul_pow] at hpow
    exact Nat.le_trans hpow (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hcap : 22 * (2 * gas + 1) ^ 2 ≤ (cFn w).length := by
    dsimp only [cFn, C_cap]; rw [List.length_replicate, hgas_len]
    have h1p : 1 ≤ (w.length + 1) ^ Exp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h2 : 2 * (C_gas * (w.length + 1) ^ Exp) + 1 ≤ (2 * C_gas + 1) * (w.length + 1) ^ Exp := by
      have h3 : (2 * C_gas + 1) * (w.length + 1) ^ Exp =
          2 * (C_gas * (w.length + 1) ^ Exp) + (w.length + 1) ^ Exp := by
        rw [Nat.add_mul (2 * C_gas) 1, Nat.one_mul, Nat.mul_assoc]
      omega
    have hsq := Nat.pow_le_pow_left h2 2; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm Exp 2] at hsq
    exact Nat.le_trans (Nat.mul_le_mul_left 22 hsq) (Nat.le_of_eq (Nat.mul_assoc 22 _ _).symm)
  dsimp only [evalW]; rw [encInitTermDLALW_enc P w,
    normAtDepthTokCapW_enc (gFn w) (cFn w) D ht hbd hgas (by simp) hcap,
    decodeWordTokW_enc, ← decodeDLALWord_eraseTy]
  obtain ⟨nf, hsteps, hnf, hdec⟩ := hP_eval w; rw [normAtDepthTerm_eq_unique_nf ht hbd hgas hsteps hnf]; exact hdec

/-- **DLAL Soundness (`DLAL ⊆ FP` — Baillot & Terui 2004/2009):** Every word function
computable in Dual Light Affine Logic (`InDLALComputable F`) is computable in deterministic
polynomial time by a physical `BinaryMachine` (`BMPolyTimeFn F`). -/
theorem dlal_computable_implies_bm_polytime (F : Word → Word) (hF : InDLALComputable F) :
    BMPolyTimeFn F :=
  (corePolyTimeFn_iff_bmPolyTimeFn F).mp (inDLALComputable_to_corePolyTimeFn F hF)

end PNP.DualLightAffineLogic
