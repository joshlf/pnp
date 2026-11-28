import PNP.BinarySubroutineComposition
import PNP.BinaryTapeCongruence

/-! Relocatable numeric-offset multi-exit `BinaryMachine` blocks and combinators. -/
namespace PNP.BinaryBlock
open BinaryMachine BinarySubroutineComposition ClockedSearch Primrec
open List (getElem?_append_left getElem?_append_right getElem?_cons_zero getElem?_cons_succ length_append append_assoc)
open Option (bind_some)

def branchRow (i0 i1 i2 : Instruction) : List Instruction := [i0, i1, i2]
def constRow (next op : Nat) : List Instruction := [(next, op), (next, op), (next, op)]
@[simp] theorem constRow_get (next op : Nat) (a : Symbol) :
    (constRow next op)[Encodable.encode a]? = some (next, op) := by
  cases a with | none => rfl | some b => cases b <;> rfl

theorem branchRow_primrec : Primrec (fun x : Instruction × Instruction × Instruction => branchRow x.1 x.2.1 x.2.2) :=
  list_cons.comp fst (list_cons.comp (fst.comp snd) (list_cons.comp (snd.comp snd) (const [])))
theorem constRow_primrec : Primrec₂ constRow := branchRow_primrec.comp (Primrec.id.pair (Primrec.id.pair Primrec.id))
theorem relocate_primrec : Primrec₂ relocate :=
  list_map snd (list_map snd ((nat_add.comp (fst.comp (fst.comp fst)) (fst.comp snd)).pair (snd.comp snd)).to₂).to₂

def exits1 (e0 : Nat) : Fin 1 → Nat := fun _ => e0
def exits2 (e0 e1 : Nat) : Fin 2 → Nat | ⟨0, _⟩ => e0 | ⟨_ + 1, _⟩ => e1
@[simp] theorem exits1_app (e0 : Nat) (i : Fin 1) : exits1 e0 i = e0 := rfl
@[simp] theorem exits2_zero (e0 e1 : Nat) : exits2 e0 e1 0 = e0 := rfl
@[simp] theorem exits2_one (e0 e1 : Nat) : exits2 e0 e1 1 = e1 := rfl
@[simp] theorem exits2_succ (e0 e1 n : Nat) (h : n + 1 < 2) : exits2 e0 e1 ⟨n + 1, h⟩ = e1 := rfl

structure Block (k : Nat) where
  len : Nat
  rows : Nat → (Fin k → Nat) → Program
  rows_length : ∀ base exits, (rows base exits).length = len

def entry {k : Nat} (B : Block k) (base : Nat) (exits : Fin k → Nat) : Nat :=
  if B.len = 0 then (if h : 0 < k then exits ⟨0, h⟩ else base) else base
@[simp] theorem entry_of_pos {k : Nat} {B : Block k} (h : 0 < B.len) (base : Nat)
    (exits : Fin k → Nat) : entry B base exits = base := by simp only [entry, Nat.ne_of_gt h, ↓reduceIte]

def Installed {k : Nat} (B : Block k) (p : Program) (base : Nat) (exits : Fin k → Nat) : Prop :=
  (∀ i : Fin k, exits i < p.length) ∧ base + B.len ≤ p.length ∧
  ∀ j < B.len, p[base + j]? = (B.rows base exits)[j]?
theorem Installed.entry_lt {k : Nat} {B : Block k} {p : Program} {base : Nat}
    {exits : Fin k → Nat} (h : Installed B p base exits) (hne : 0 < k ∨ 0 < B.len) :
    entry B base exits < p.length := by
  obtain ⟨he, hb, _⟩ := h; dsimp only [entry]; split_ifs with h0 hk
  · exact he _
  · exact absurd h0 (hne.elim (False.elim ∘ hk) Nat.ne_of_gt)
  · exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.pos_of_ne_zero h0) base) hb

theorem execComp {C : Type} {f : C → Option C} {a b c : C} {m n : Nat}
    (h1 : Executes f a m b) (h2 : Executes f b n c) : Executes f a (m + n) c := by
  induction h1 with | refl => rwa [Nat.zero_add] | next hs _ ih => rw [Nat.succ_add]; exact Executes.next hs (ih h2)

def Block.nop : Block 1 := ⟨0, fun _ _ => [], fun _ _ => rfl⟩
theorem Block.nop_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat} (t : TapeData) :
    Executes (step p) (entry Block.nop base exits, t) 0 (exits 0, t) := Executes.refl _

def Block.atom (op : Nat) : Block 1 := ⟨1, fun _ exits => [constRow (exits 0) op], fun _ _ => rfl⟩
theorem Block.atom_exec {op : Nat} {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    {t t' : TapeData} (h : Installed (Block.atom op) p base exits) (ha : action op t = some t') :
    Executes (step p) (base, t) 1 (exits 0, t') := by
  have h0 := Nat.add_zero base ▸ h.2.2 0 Nat.zero_lt_one
  exact Executes.next (by simp only [step, lookup, h0, Block.atom, bind_some, getElem?_cons_zero, constRow_get, h.1 0, ↓reduceIte, ha]; rfl) (Executes.refl _)

def Block.branch3 {k : Nat} (b0 b1 b2 : Fin k × Nat) : Block k :=
  ⟨1, fun _ exits => [branchRow (exits b0.1, b0.2) (exits b1.1, b1.2) (exits b2.1, b2.2)], fun _ _ => rfl⟩
theorem Block.branch3_exec {k : Nat} {b0 b1 b2 : Fin k × Nat} {p : Program}
    {base : Nat} {exits : Fin k → Nat} {t t' : TapeData} (h : Installed (Block.branch3 b0 b1 b2) p base exits)
    (ha : action (match t.2.1 with | none => b0.2 | some false => b1.2 | some true => b2.2) t = some t') :
    Executes (step p) (base, t) 1
      (exits (match t.2.1 with | none => b0.1 | some false => b1.1 | some true => b2.1), t') := by
  have h0 := Nat.add_zero base ▸ h.2.2 0 Nat.zero_lt_one
  rcases t with ⟨l, none | false | true, r⟩ <;> exact Executes.next (by simp only [step, lookup, h0, Block.branch3, branchRow, bind_some,
    Encodable.encode_none, Encodable.encode_some, Encodable.encode_false, Encodable.encode_true, getElem?_cons_zero, getElem?_cons_succ, h.1, ↓reduceIte, ha]; rfl) (Executes.refl _)

def Block.retarget {m k : Nat} (B : Block m) (f : Fin m → Fin k) : Block k :=
  ⟨B.len, fun base exits => B.rows base (fun i => exits (f i)), fun _ _ => B.rows_length _ _⟩
theorem Installed.retarget {m k : Nat} {B : Block m} {f : Fin m → Fin k} {p : Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (B.retarget f) p base exits) :
    Installed B p base (fun i => exits (f i)) := ⟨fun i => h.1 (f i), h.2.1, h.2.2⟩

def Block.seq {k : Nat} (B₁ : Block 1) (B₂ : Block k) : Block k :=
  ⟨B₁.len + B₂.len, fun base exits =>
    B₁.rows base (exits1 (entry B₂ (base + B₁.len) exits)) ++ B₂.rows (base + B₁.len) exits,
    fun _ _ => by rw [length_append, B₁.rows_length, B₂.rows_length]⟩
theorem entry_seq {k : Nat} (B₁ : Block 1) (B₂ : Block k) (base : Nat) (exits : Fin k → Nat) :
    entry (B₁.seq B₂) base exits = entry B₁ base (exits1 (entry B₂ (base + B₁.len) exits)) := by
  by_cases h1 : B₁.len = 0 <;> simp [Block.seq, entry, h1]
theorem Installed.seq_right {k : Nat} {B₁ : Block 1} {B₂ : Block k} {p : Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (B₁.seq B₂) p base exits) :
    Installed B₂ p (base + B₁.len) exits :=
  ⟨h.1, Nat.add_assoc base B₁.len B₂.len ▸ h.2.1, fun j hj => by
    rw [Nat.add_assoc, h.2.2 (B₁.len + j) (Nat.add_lt_add_left hj B₁.len), Block.seq, getElem?_append_right ((B₁.rows_length _ _).symm ▸ Nat.le_add_right _ _), B₁.rows_length, Nat.add_sub_cancel_left]⟩
theorem Installed.seq_left {k : Nat} {B₁ : Block 1} {B₂ : Block k} {p : Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (B₁.seq B₂) p base exits) (hne : 0 < k ∨ 0 < B₂.len) :
    Installed B₁ p base (exits1 (entry B₂ (base + B₁.len) exits)) :=
  ⟨fun _ => h.seq_right.entry_lt hne, Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) base) h.2.1, fun j hj => by
    rw [h.2.2 j (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)), Block.seq]; exact getElem?_append_left ((B₁.rows_length _ _).symm ▸ hj)⟩

def Block.seq2 {k : Nat} (B : Block 2) (C₀ C₁ : Block k) : Block k :=
  ⟨B.len + C₀.len + C₁.len, fun base exits =>
    B.rows base (exits2 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)) ++
      C₀.rows (base + B.len) exits ++ C₁.rows (base + B.len + C₀.len) exits,
    fun _ _ => by simp only [length_append, B.rows_length, C₀.rows_length, C₁.rows_length, Nat.add_assoc]⟩
theorem Installed.seq2_parts {k : Nat} {B : Block 2} {C₀ C₁ : Block k} {p : Program}
    {base : Nat} {exits : Fin k → Nat} (h : Installed (B.seq2 C₀ C₁) p base exits)
    (h0 : 0 < k ∨ 0 < C₀.len) (h1 : 0 < k ∨ 0 < C₁.len) :
    Installed B p base (exits2 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)) ∧
    Installed C₀ p (base + B.len) exits ∧ Installed C₁ p (base + B.len + C₀.len) exits := by
  obtain ⟨he, hb, hg⟩ := h; simp only [Block.seq2] at hb hg
  have hb' : base + B.len + C₀.len + C₁.len ≤ p.length := by simpa only [Nat.add_assoc] using hb
  have hc0 : Installed C₀ p (base + B.len) exits := ⟨he, Nat.le_trans (Nat.le_add_right _ C₁.len) hb', fun j hj => by
    rw [Nat.add_assoc, hg (B.len + j) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj B.len) (Nat.le_add_right _ _)), append_assoc,
      getElem?_append_right ((B.rows_length _ _).symm ▸ Nat.le_add_right _ _),
      B.rows_length, Nat.add_sub_cancel_left, getElem?_append_left ((C₀.rows_length _ _).symm ▸ hj)]⟩
  have hc1 : Installed C₁ p (base + B.len + C₀.len) exits := ⟨he, hb', fun j hj => by
    have hr := hg (B.len + C₀.len + j) (Nat.add_lt_add_left hj _)
    simp only [← Nat.add_assoc] at hr
    rw [hr, getElem?_append_right (by rw [length_append, B.rows_length, C₀.rows_length]; exact Nat.le_add_right _ _),
      length_append, B.rows_length, C₀.rows_length, Nat.add_sub_cancel_left]⟩
  refine ⟨⟨Fin.cases (hc0.entry_lt h0) (fun _ => hc1.entry_lt h1),
    Nat.le_trans (Nat.le_add_right _ _) hc0.2.1, fun j hj => ?_⟩, hc0, hc1⟩
  rw [hg j (Nat.lt_of_lt_of_le hj (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
    append_assoc, getElem?_append_left ((B.rows_length _ _).symm ▸ hj)]

def Block.loop (body : Block 2) : Block 1 :=
  ⟨body.len, fun base exits => body.rows base (exits2 (exits 0) base), fun _ _ => body.rows_length _ _⟩
theorem Installed.loop {body : Block 2} {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hpos : 0 < body.len) (h : Installed (Block.loop body) p base exits) :
    Installed body p base (exits2 (exits 0) base) :=
  ⟨Fin.cases (h.1 0) (fun _ => Nat.lt_of_lt_of_le (Nat.add_lt_add_left hpos base) h.2.1), h.2.1, h.2.2⟩

def Block.haltBool (b : Bool) : Block 0 :=
  ⟨2, fun base _ => [constRow (base + 1) (if b then 5 else 4), constRow base 0], fun _ _ => rfl⟩
theorem Block.haltBool_exec (b : Bool) {p : Program} {base : Nat} {exits : Fin 0 → Nat}
    (h : Installed (Block.haltBool b) p base exits) (t : TapeData) :
    Executes (step p) (base, t) 1 (base + 1, write (some b) t) ∧
    haltOutput p (base + 1, write (some b) t) = some b := by
  have h0 := Nat.add_zero base ▸ h.2.2 0 Nat.zero_lt_two; have h1 := h.2.2 1 Nat.one_lt_two
  exact ⟨Executes.next (by simp only [step, lookup, h0, Block.haltBool, bind_some, getElem?_cons_zero, constRow_get, Nat.lt_of_succ_le h.2.1, ↓reduceIte]; cases b <;> rfl) (Executes.refl _),
    by simp only [haltOutput, lookup, h1, Block.haltBool, bind_some, getElem?_cons_succ, getElem?_cons_zero, constRow_get]; cases b <;> rfl⟩

@[simp] theorem Block.nop_len : Block.nop.len = 0 := rfl
@[simp] theorem entry_nop (base : Nat) (exits : Fin 1 → Nat) : entry Block.nop base exits = exits 0 := rfl
@[simp] theorem Block.atom_len (op : Nat) : (Block.atom op).len = 1 := rfl
@[simp] theorem Block.branch3_len {k : Nat} (b0 b1 b2 : Fin k × Nat) : (Block.branch3 b0 b1 b2).len = 1 := rfl
@[simp] theorem Block.retarget_len {m k : Nat} (B : Block m) (f : Fin m → Fin k) : (B.retarget f).len = B.len := rfl
@[simp] theorem Block.seq_len {k : Nat} (B₁ : Block 1) (B₂ : Block k) : (B₁.seq B₂).len = B₁.len + B₂.len := rfl
@[simp] theorem Block.seq2_len {k : Nat} (B : Block 2) (C₀ C₁ : Block k) : (B.seq2 C₀ C₁).len = B.len + C₀.len + C₁.len := rfl
@[simp] theorem Block.loop_len (body : Block 2) : body.loop.len = body.len := rfl
@[simp] theorem Block.haltBool_len (b : Bool) : (Block.haltBool b).len = 2 := rfl

def Block.toProgram (B : Block 0) : Program := B.rows 0 Fin.elim0
theorem Installed.toProgram (B : Block 0) : Installed B B.toProgram 0 Fin.elim0 :=
  ⟨fun i => i.elim0, by rw [Block.toProgram, B.rows_length, Nat.zero_add], fun j _ => by rw [Block.toProgram, Nat.zero_add]⟩

def Block.branchProgram (B : Block 2) (tail : Program) (b : Bool) : Program :=
  linked (B.rows 0 (exits2 (B.len + 2) B.len) ++ (Block.haltBool b).rows B.len Fin.elim0) tail [constRow 0 6]
theorem branchProgram_primrec {α : Type*} [Primcodable α] (B : α → Block 2) (b : Bool)
    (hlen : Primrec fun a => (B a).len) (hrows : Primrec fun a => (B a).rows 0 (exits2 ((B a).len + 2) (B a).len)) :
    Primrec₂ (fun a tail => (B a).branchProgram tail b) := by
  have hhalt : Primrec (fun a : α => (Block.haltBool b).rows (B a).len Fin.elim0) :=
    list_cons.comp (constRow_primrec.comp (nat_add.comp hlen (const 1)) (const (if b then 5 else 4)))
      (list_cons.comp (constRow_primrec.comp hlen (const 0)) (const []))
  have hpre : Primrec (fun p : α × Program =>
      (B p.1).rows 0 (exits2 ((B p.1).len + 2) (B p.1).len) ++ (Block.haltBool b).rows (B p.1).len Fin.elim0) :=
    list_append.comp (hrows.comp fst) (hhalt.comp fst)
  exact list_append.comp hpre (list_append.comp (relocate_primrec.comp (list_length.comp hpre) snd) (const [constRow 0 6]))

theorem evalCode_encode_eq_evaluate (p : Program) (x : Word) (t : Nat) :
    evalCode (Encodable.encode p) x t = evaluate p x t := evalCode_encode p x t
theorem evaluate_of_executes_halt {p : Program} {x : Word} {t fuel : Nat}
    {final : Config} {b : Bool} (ht : t ≤ fuel) (he : Executes (step p) (initial x) t final)
    (ho : haltOutput p final = some b) : evaluate p x fuel = some b :=
  (evaluate_spec p x fuel b).mpr ⟨t, ht, final, he, ho⟩

theorem branchProgram_installed (B : Block 2) (tail : Program) (b : Bool) :
    let p := B.branchProgram tail b
    Installed B p 0 (exits2 (B.len + 2) B.len) ∧ Installed (Block.haltBool b) p B.len Fin.elim0 := by
  intro p
  set pre := B.rows 0 (exits2 (B.len + 2) B.len) ++ (Block.haltBool b).rows B.len Fin.elim0
  have hpre : pre.length = B.len + 2 := by rw [length_append, B.rows_length]; rfl
  have hp_eq : p = linked pre tail [constRow 0 6] := rfl
  have hp : p.length = B.len + 2 + tail.length + 1 := by rw [hp_eq, linked_length, hpre]; rfl
  have hle_p : B.len + 2 ≤ p.length := hp.symm ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
  refine ⟨⟨Fin.cases (hp.symm ▸ Nat.lt_succ_of_le (Nat.le_add_right _ _)) (fun _ => Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right Nat.zero_lt_two) hle_p),
    (Nat.zero_add B.len).symm ▸ Nat.le_trans (Nat.le_add_right _ _) hle_p, fun j hj => ?_⟩, ⟨fun i => i.elim0, hle_p, fun j hj => ?_⟩⟩
  · rw [Nat.zero_add, hp_eq, linked, getElem?_append_left (hpre.symm ▸ Nat.lt_trans hj (Nat.lt_add_of_pos_right Nat.zero_lt_two)), getElem?_append_left ((B.rows_length _ _).symm ▸ hj)]
  · rw [hp_eq, linked, getElem?_append_left (hpre.symm ▸ Nat.add_lt_add_left hj _), getElem?_append_right ((B.rows_length _ _).symm ▸ Nat.le_add_right _ _), B.rows_length, Nat.add_sub_cancel_left]

theorem branchProgram_exit1_eval {B : Block 2} {tail : Program} {b : Bool}
    {x : Word} {t fuel : Nat} {td : TapeData} (ht : t + 1 ≤ fuel)
    (he : Executes (step (B.branchProgram tail b)) (initial x) t (B.len, td)) :
    evaluate (B.branchProgram tail b) x fuel = some b :=
  (Block.haltBool_exec b (branchProgram_installed B tail b).2 td).elim fun h1 ho =>
    evaluate_of_executes_halt ht (execComp he h1) ho

theorem branchProgram_exit0_eval {B : Block 2} {tail : Program} {b ans : Bool}
    {x : Word} {t₀ t₁ fuel : Nat} {c₀ : Config} (ht : t₀ + t₁ ≤ fuel)
    (he₀ : Executes (step (B.branchProgram tail b)) (initial x) t₀ c₀)
    (hcfg : toConfig c₀ = toConfig (shiftConfig (B.len + 2) (initial x)))
    (hev : evaluate tail x t₁ = some ans) : evaluate (B.branchProgram tail b) x fuel = some ans := by
  obtain ⟨t₂, ht₂, fin, hex, hhalt⟩ := (evaluate_spec tail x t₁ ans).mp hev
  let pre := B.rows 0 (exits2 (B.len + 2) B.len) ++ (Block.haltBool b).rows B.len Fin.elim0
  have hpre : pre.length = B.len + 2 := by rw [length_append, B.rows_length]; rfl
  have hp_eq : B.branchProgram tail b = linked pre tail [constRow 0 6] := rfl
  obtain ⟨d, hd, hcd⟩ := BinaryTapeCongruence.executes _ (hp_eq.symm ▸ hpre ▸ executes_linked pre [constRow 0 6] hex) hcfg.symm
  have hobs : haltOutput (B.branchProgram tail b) (shiftConfig (B.len + 2) fin) = some ans := by
    unfold haltOutput at hhalt ⊢; obtain ⟨ins, hl, hi⟩ := Option.bind_eq_some_iff.mp hhalt
    have hll := lookup_linked pre tail [constRow 0 6] fin.1 fin.2.2.1 (lookup_label_lt hl)
    rw [hp_eq, shiftConfig, ← hpre, hll, hl, Option.map_some, bind_some]; exact hi
  exact evaluate_of_executes_halt (Nat.le_trans (Nat.add_le_add_left ht₂ t₀) ht) (execComp he₀ hd)
    ((BinaryTapeCongruence.observation _ hcd).symm.trans hobs)

def Block.chainProgram (B : Block 1) (tail : Program) : Program :=
  (B.retarget (fun _ => 0)).branchProgram tail false
theorem chainProgram_installed (B : Block 1) (tail : Program) :
    Installed B (B.chainProgram tail) 0 (exits1 (B.len + 2)) :=
  (branchProgram_installed (B.retarget (fun _ => 0)) tail false).1.retarget
theorem chainProgram_eval {B : Block 1} {tail : Program} {ans : Bool}
    {x : Word} {t₀ t₁ fuel : Nat} {c₀ : Config} (ht : t₀ + t₁ ≤ fuel)
    (he₀ : Executes (step (B.chainProgram tail)) (initial x) t₀ c₀)
    (hcfg : toConfig c₀ = toConfig (shiftConfig (B.len + 2) (initial x)))
    (hev : evaluate tail x t₁ = some ans) : evaluate (B.chainProgram tail) x fuel = some ans :=
  branchProgram_exit0_eval ht he₀ hcfg hev

end PNP.BinaryBlock
