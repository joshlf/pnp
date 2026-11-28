import PNP.PromotionSelectorCandidate

/-! Exact-count embedding with a globally patched empty port anywhere in a
finite table. The source port need not be its last row. Empty source ports
cannot execute a successful source transition, so installing a continuation
does not alter any transported successful trace. No failure/halt preservation
is asserted for arbitrary source states. -/
namespace PNP.BinaryEmptyPortAssembly
open PNP.BinaryMachine PNP.ClockedSearch PNP.BinarySubroutineComposition
open PNP.PromotionSelectorCandidate (plug)

/-- A relocated table with one globally addressed single-cell port, between
arbitrary prefix and suffix tables. The port may lie inside the source table. -/
def embedded (pre p : Program) (port next op : Nat) (post : Program) : Program :=
  pre ++ (plug pre.length p port next op ++ post)

@[simp] theorem plug_length (offset : Nat) (p : Program) (port next op : Nat) :
    (plug offset p port next op).length=p.length := by simp [plug]

@[simp] theorem embedded_length (pre p : Program) (port next op : Nat) (post : Program) :
    (embedded pre p port next op post).length=pre.length+p.length+post.length := by
  simp [embedded,Nat.add_assoc]

/-- A selected instruction cannot come from an empty source port. -/
theorem lookup_ne_port {p : Program} {port q : Nat} {a : Symbol} {ins : Instruction}
    (hempty : p[port]?=some []) (h : lookup p q a=some ins) : q≠port := by
  intro heq
  subst q
  simp [lookup,hempty] at h

/-- Source lookup away from the patched port retains its optional shape and
relocates only its selected successor. -/
theorem lookup_embedded (pre p : Program) (port next op : Nat) (post : Program)
    (q : Nat) (a : Symbol) (hq : q<p.length) (hne : q≠port) :
    lookup (embedded pre p port next op post) (pre.length+q) a =
      (lookup p q a).map (relocateInstruction pre.length) := by
  unfold lookup embedded
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hq)]
  simp only [plug,List.getElem?_set_ne (Ne.symm hne),relocate,List.getElem?_map,
    Option.bind_map,Option.map_bind,Function.comp_def]

/-- The installed port contains the global continuation verbatim. Its single
entry is intentionally available only when the head symbol is blank. -/
theorem lookup_port (pre p : Program) (port next op : Nat) (post : Program)
    (hp : port<p.length) :
    lookup (embedded pre p port next op post) (pre.length+port) none=some (next,op) := by
  unfold lookup embedded
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (by simpa using hp)]
  unfold plug
  rw [List.getElem?_set_self (show port<(relocate pre.length p).length by simpa using hp)]
  rfl

/-- Every successful source move or write remains precisely one move or write
in the globally patched assembly. -/
theorem step_embedded (pre post : Program) (port next op : Nat) {p : Program}
    (hempty : p[port]?=some []) {c d : Config} (h : step p c=some d) :
    step (embedded pre p port next op post) (shiftConfig pre.length c)=
      some (shiftConfig pre.length d) := by
  unfold step at h
  obtain ⟨ins,hl,hs⟩ := Option.bind_eq_some_iff.mp h
  have hq := lookup_label_lt hl
  have hne := lookup_ne_port hempty hl
  have hi : ins.1<p.length := by
    by_contra hn
    simp [hn] at hs
  simp only [hi,↓reduceIte] at hs
  obtain ⟨t,ht,he⟩ := Option.map_eq_some_iff.mp hs
  cases he
  have hn : pre.length+ins.1<(embedded pre p port next op post).length := by
    rw [embedded_length]
    omega
  simp only [step,shiftConfig,lookup_embedded pre p port next op post c.1 c.2.2.1 hq hne,
    hl,Option.map_some,Option.bind_some,relocateInstruction,hn,↓reduceIte,ht]

/-- Successful source traces stop before executing the patched empty port.
This applies unchanged when the port is internal, such as unpairer state 8. -/
theorem executes_embedded (pre post : Program) (port next op : Nat) {p : Program}
    (hempty : p[port]?=some []) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) :
    Executes (step (embedded pre p port next op post))
      (shiftConfig pre.length c) t (shiftConfig pre.length d) := by
  induction h with
  | refl c => exact Executes.refl _
  | next hs _ ih => exact Executes.next (step_embedded pre post port next op hempty hs) ih

/-- The patched continuation itself costs one ordinary target transition.
It can jump backwards and can move the head, provided its actual action succeeds. -/
theorem step_port (pre p : Program) (port next op : Nat) (post : Program)
    (l r : List Symbol) (t' : TapeData) (hp : port<p.length)
    (hn : next<(embedded pre p port next op post).length)
    (ha : action op (l,none,r)=some t') :
    step (embedded pre p port next op post) (pre.length+port,l,none,r)=some (next,t') := by
  simp only [step,lookup_port pre p port next op post hp,Option.bind_some,
    hn,↓reduceIte,ha,Option.map_some]

/-- A blank-preserving control transfer is one charged write. -/
theorem blank_transfer (pre p : Program) (port next : Nat) (post : Program)
    (l r : List Symbol) (hp : port<p.length)
    (hn : next<(embedded pre p port next 3 post).length) :
    step (embedded pre p port next 3 post) (pre.length+port,l,none,r)=
      some (next,l,none,r) :=
  step_port pre p port next 3 post l r _ hp hn rfl

/-- The left-moving promotion return is one charged head move. -/
theorem blank_left (pre p : Program) (port next : Nat) (post : Program)
    (l r : List Symbol) (hp : port<p.length)
    (hn : next<(embedded pre p port next 1 post).length) :
    step (embedded pre p port next 1 post) (pre.length+port,l,none,r)=
      some (next,left (l,none,r)) :=
  step_port pre p port next 1 post l r _ hp hn rfl

/-- Transported execution is a real three-symbol Mathlib TM0 trace. -/
theorem actual_executes_embedded (pre post : Program) (port next op : Nat) {p : Program}
    (hempty : p[port]?=some []) {c d : Config} {t : Nat}
    (h : Executes (step p) c t d) :
    Executes (Turing.TM0.step (machine (embedded pre p port next op post)))
      (toConfig (shiftConfig pre.length c)) t (toConfig (shiftConfig pre.length d)) :=
  executes_toTM0 _ (executes_embedded pre post port next op hempty h)

/-- The existing 101-state unpairer's internal return port is genuinely empty. -/
theorem unpair_port_empty : PNP.PromotionSelectorCandidate.unpairBlock[8]?=some [] := rfl

/-- A concrete internal-port integration, with an arbitrary global continuation. -/
theorem unpair_embedded (pre post : Program) (next op n : Nat) (l r : List Symbol) :
    Executes (step (embedded pre PNP.PromotionSelectorCandidate.unpairBlock 8 next op post))
      (shiftConfig pre.length (PNP.BinaryUnaryUnpair.initial n l r))
      (PNP.BinaryUnaryUnpair.cost n)
      (shiftConfig pre.length (PNP.BinaryUnaryUnpair.final n l r)) :=
  executes_embedded pre post 8 next op unpair_port_empty (PNP.BinaryUnaryUnpair.unpairs [] n l r)

end PNP.BinaryEmptyPortAssembly
