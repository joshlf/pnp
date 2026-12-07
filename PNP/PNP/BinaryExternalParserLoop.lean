import PNP.BinaryExternalHelpers

/-!
# Initializer Length-Counting Input-Splitting Loop (`PNP.BinaryExternalParserLoop`)

This module verifies the parser's moving-blank loop in
`ExternalInitializerCandidate.program`, which uses the unary length field
`marked j k = 0^j 1^k` to split exactly `n = j + k` payload bits `x` away from
the trailing exponent suffix `tail` by shifting the separating blank rightward
one bit per iteration:

- `read_next` marks one `1` in the length field as `0` and advances across the
  already-split prefix `x` to the next unconsumed symbol (`readAt`).
- `swap_return` swaps a Boolean bit `b` one cell left across the separating
  blank and returns to `"length.scan"` (`loop_step`, `consume`).
- `to_suffix` crosses the fully marked length field `0^j` and split payload `x`
  once the counter is exhausted (`k = 0`), positioning the head at `"readS"`.
-/
namespace PNP.BinaryExternalParserLoop
open PNP.BinaryMachine PNP.ClockedSearch PNP.ExternalInitializerCandidate
open PNP.ExternalInitializerBlocks PNP.BinaryExternalHelpers PNP.BinaryMovingPacketFuelCore
open PNP.SelectedDispatchCandidate (Block Ref)
open PNP.BinaryUnaryRecord (cursor)
open PNP.BinaryCounter (executes_trans)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Unary length-counter word with `j` already-consumed bits marked `false` and
`k` remaining bits marked `true`. -/
def marked (j k : Nat) : Word := List.replicate j false++List.replicate k true

/-- Reversing the encoded `marked j k` word places `k` ones before `j` zeros. -/
@[simp] theorem marked_map_reverse (j k : Nat) :
    ((marked j k).map some).reverse=List.replicate k (some true)++List.replicate j (some false) := by
  simp [marked]

/-- Loop-entry configuration at `"length.scan"`: `j` payload bits (`x`) have
been moved left of the separating blank, `k` bits remain to be split from
`tail`, and `L` sits to the left of the length field. -/
def loop (j k : Nat) (x : Word) (tail L : List Symbol) : Config :=
  cursor (addr "length.scan") (none::L)
    ((marked j k).map some++none::(x.map some++none::tail))

/-- Mid-iteration configuration at `"length.read"` positioned on the first
unconsumed symbol of `tail`, immediately after marking one counter bit and
crossing `x`. -/
def readAt (j k : Nat) (x : Word) (tail L : List Symbol) : Config :=
  cursor (addr "length.read")
    (none::((x.map some).reverse++none::((marked j k).map some).reverse++none::L)) tail

/-- Extracts the `i`-th block from `parserBlocks` as a member of `blocks`. -/
 theorem mem_at (i : Nat) (b : Block) (hi : parserBlocks[i]?=some b) : b∈blocks :=
  parser_mem b (List.mem_of_getElem? hi)

/-- Marks one `true` bit of the length counter as `false` and scans across the
remaining counter and already-split prefix `x` (`x.length = j`) to reach
`readAt (j + 1) k x tail L` in `2j + k + 4` steps. -/
 theorem read_next (j k : Nat) (x : Word) (tail L : List Symbol) (hx : x.length=j) :
    Executes (step program) (loop j (k+1) x tail L) (2*j+k+4)
      (readAt (j+1) k x tail L) := by
  have hm := mem_at 19 (row "length.scan" (ref "length.doneX" 2)
    (ref "length.scan" 2) (ref "length.advance" 4)) rfl
  have ha := mem_at 20 (go "length.advance" "length.rest" 2) rfl
  have hr := mem_at 21 (row "length.rest" (ref "length.prefix" 2) bad (ref "length.rest" 2)) rfl
  have hp := mem_at 22 (bits "length.prefix" 2 "length.read" 2) rfl
  let rest := none::(x.map some++none::tail)
  have hs := scan_right program (addr "length.scan") (List.replicate j (some false)) (none::L)
    (some true::(List.replicate k (some true)++rest)) (node_range _ _ hm)
    (by intro a ha'; have he := (List.mem_replicate.mp ha').2; subst a
        exact node_ref_lookup _ _ _ _ hm _ rfl)
  have h₁ : step program (addr "length.scan",List.replicate j (some false)++none::L,
      some true,List.replicate k (some true)++rest)=
      some (addr "length.advance",List.replicate j (some false)++none::L,
        some false,List.replicate k (some true)++rest) := node_step_auto _ _ _ _ hm rfl rfl
  have h₂ : step program (addr "length.advance",List.replicate j (some false)++none::L,
      some false,List.replicate k (some true)++rest)=
      some (cursor (addr "length.rest") (some false::(List.replicate j (some false)++none::L))
        (List.replicate k (some true)++rest)) := go_step_auto _ _ _ ha rfl
  have hs' := scan_right program (addr "length.rest") (List.replicate k (some true))
    (some false::(List.replicate j (some false)++none::L)) rest (node_range _ _ hr)
    (by intro a ha'; have he := (List.mem_replicate.mp ha').2; subst a
        exact node_ref_lookup _ _ _ _ hr _ rfl)
  have h₃ : step program (addr "length.rest",List.replicate k (some true)++
      some false::(List.replicate j (some false)++none::L),none,x.map some++none::tail)=
      some (cursor (addr "length.prefix") (none::(List.replicate k (some true)++
        some false::(List.replicate j (some false)++none::L))) (x.map some++none::tail)) :=
    node_step_auto _ _ _ _ hr rfl rfl
  have hs'' := bits_right "length.prefix" "length.read" 2 x
    (none::(List.replicate k (some true)++some false::(List.replicate j (some false)++none::L)))
    (none::tail) hp
  have h₄ : step program (addr "length.prefix",(x.map some).reverse++none::
      (List.replicate k (some true)++some false::(List.replicate j (some false)++none::L)),none,tail)=
      some (readAt (j+1) k x tail L) := by
    apply node_step_auto _ _ _ _ hp rfl
    rw [marked_map_reverse]
    simp only [List.replicate_succ,List.cons_append,List.append_assoc]
    rfl
  simp only [List.reverse_replicate,List.length_replicate,rest] at hs hs'
  have h := executes_trans hs (Executes.next h₁ (Executes.next h₂
    (executes_trans hs' (Executes.next h₃ (executes_trans hs'' (Executes.next h₄ (Executes.refl _)))))))
  simp only [loop,marked,List.map_append,List.map_replicate,List.replicate_succ,List.append_assoc]
  convert h using 1
  · simp only [List.map_cons,List.map_replicate,List.cons_append]
  · omega

/-- Swaps the read Boolean bit `b` one cell left across the separating blank
(extending `x` to `x ++ [b]`) and returns to `"length.scan"` in `2j + k + 9`
steps. -/
 theorem swap_return (j k : Nat) (x : Word) (b : Bool) (tail L : List Symbol) (hx : x.length=j) :
    Executes (step program) (readAt (j+1) k x (some b::tail) L) (2*j+k+9)
      (loop (j+1) k (x++[b]) tail L) := by
  let put := if b then "length.put1" else "length.put0"
  have hr := mem_at 23 (row "length.read" reject (ref "length.put0" 1) (ref "length.put1" 1)) rfl
  have hp : go put "length.toOld" (Encodable.encode (some b : Symbol)+3)∈blocks := by
    cases b
    · exact mem_at 24 _ rfl
    · exact mem_at 25 _ rfl
  have ho := mem_at 26 (go "length.toOld" "length.eraseOld" 2) rfl
  have he := mem_at 27 (go "length.eraseOld" "length.returnX" 3) rfl
  have hret := mem_at 28 (go "length.returnX" "length.backX" 1) rfl
  have hbx := mem_at 29 (bits "length.backX" 1 "length.backN" 1) rfl
  have hbn := mem_at 30 (bits "length.backN" 1 "length.scan" 2) rfl
  let before :=  (x.map some).reverse++none::((marked (j+1) k).map some).reverse++none::L
  have h₁ : step program (readAt (j+1) k x (some b::tail) L)=
      some (addr put,before,none,some b::tail) := by
    apply node_step_auto "length.read" put _ 1 hr
    · cases b <;> rfl
    · rfl
  have h₂ : step program (addr put,before,none,some b::tail)=
      some (addr "length.toOld",before,some b,some b::tail) :=
    go_step_auto _ _ _ hp (PNP.BinaryMovingPacketRotationCore.write_action (some b) _)
  have h₃ : step program (addr "length.toOld",before,some b,some b::tail)=
      some (addr "length.eraseOld",some b::before,some b,tail) := go_step_auto _ _ _ ho rfl
  have h₄ : step program (addr "length.eraseOld",some b::before,some b,tail)=
      some (addr "length.returnX",some b::before,none,tail) := go_step_auto _ _ _ he rfl
  have h₅ : step program (addr "length.returnX",some b::before,none,tail)=
      some (addr "length.backX",before,some b,none::tail) := go_step_auto _ _ _ hret rfl
  have hs := bits_left "length.backX" "length.backN" 1 (b::x.reverse)
    (none::((marked (j+1) k).map some).reverse++none::L) (none::tail) hbx
  have h₆ : step program (addr "length.backX",((marked (j+1) k).map some).reverse++none::L,none,
      (x++[b]).map some++none::tail)=
      some (reverseCursor (addr "length.backN") (((marked (j+1) k).map some).reverse++none::L)
        (none::((x++[b]).map some++none::tail))) := node_step_auto _ _ _ _ hbx rfl rfl
  have hs' := bits_left "length.backN" "length.scan" 2 (marked (j+1) k).reverse (none::L)
    (none::((x++[b]).map some++none::tail)) hbn
  have h₇ : step program (addr "length.backN",L,none,
      (marked (j+1) k).map some++none::((x++[b]).map some++none::tail))=
      some (loop (j+1) k (x++[b]) tail L) := node_step_auto _ _ _ _ hbn rfl rfl
  simp only [List.map_cons,List.map_reverse,List.reverse_cons,List.reverse_reverse,
    List.append_assoc,List.map_append,List.map_nil,List.nil_append,List.cons_append,
    List.length_cons,List.length_reverse,reverseCursor,List.head?_cons,List.tail_cons,Option.getD_some] at hs hs' h₆ h₇
  dsimp only [before] at h₁ h₂ h₃ h₄ h₅
  simp only [List.cons_append,List.append_assoc] at h₁ h₂ h₃ h₄ h₅
  have h := Executes.next h₁ (Executes.next h₂ (Executes.next h₃ (Executes.next h₄
    (Executes.next h₅ (executes_trans hs (Executes.next h₆
      (executes_trans hs' (Executes.next h₇ (Executes.refl _)))))))))
  convert h using 1
  simp [marked,hx]
  omega

/-- One complete length-loop iteration (`read_next` + `swap_return`): moves one
bit `b` into `x` and advances `(j, k + 1) ↦ (j + 1, k)` in `4j + 2k + 13` steps. -/
 theorem loop_step (j k : Nat) (x : Word) (b : Bool) (tail L : List Symbol) (hx : x.length=j) :
    Executes (step program) (loop j (k+1) x (some b::tail) L) (4*j+2*k+13)
      (loop (j+1) k (x++[b]) tail L) := by
  have h := executes_trans (read_next j k x (some b::tail) L hx) (swap_return j k x b tail L hx)
  convert h using 1
  omega

/-- Closed-form transition cost of moving `m` bits through `loop` starting at
counter `(j, k + m)`: `4jm + 2km + 3m^2 + 10m`. -/
def consumeCost (j k m : Nat) : Nat := 4*j*m+2*k*m+3*m*m+10*m

/-- Iterates `loop_step` across an entire Boolean prefix `ys`, shifting all
`ys.length` bits left of the separating blank in `consumeCost j k ys.length`
steps. -/
 theorem consume (j k : Nat) (x ys : Word) (tail L : List Symbol) (hx : x.length=j) :
    Executes (step program) (loop j (k+ys.length) x (ys.map some++tail) L)
      (consumeCost j k ys.length) (loop (j+ys.length) k (x++ys) tail L) := by
  induction ys generalizing j x with
  | nil => simpa [consumeCost] using (Executes.refl (step := step program) (loop j k x tail L))
  | cons b ys ih =>
    have h₁ := loop_step j (k+ys.length) x b (ys.map some++tail) L hx
    have h₂ := ih (j+1) (x++[b]) (by simp [hx])
    have h := executes_trans h₁ h₂
    simp only [List.length_cons,List.map_cons,List.cons_append,List.append_assoc,
      Nat.add_assoc] at h ⊢
    convert h using 1 <;> simp [consumeCost,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    ring

/-- Exit from the exhausted length loop (`k = 0`): scans across `0^j` and `x`
once (`2j + 2` steps) to position the head at `"readS"` on the start of `tail`. -/
 theorem to_suffix (j : Nat) (x : Word) (tail L : List Symbol) (hx : x.length=j) :
    Executes (step program) (loop j 0 x tail L) (2*j+2)
      (cursor (addr "readS") (none::((x.map some).reverse++none::
        (List.replicate j (some false)++none::L))) tail) := by
  have hm := mem_at 19 (row "length.scan" (ref "length.doneX" 2)
    (ref "length.scan" 2) (ref "length.advance" 4)) rfl
  have hd := mem_at 31 (bits "length.doneX" 2 "readS" 2) rfl
  have hs := scan_right program (addr "length.scan") (List.replicate j (some false)) (none::L)
    (none::(x.map some++none::tail)) (node_range _ _ hm) (by
      intro a ha; have he := (List.mem_replicate.mp ha).2; subst a
      exact node_ref_lookup _ _ _ _ hm _ rfl)
  have h₁ : step program (addr "length.scan",List.replicate j (some false)++none::L,none,x.map some++none::tail)=
      some (cursor (addr "length.doneX") (none::(List.replicate j (some false)++none::L))
        (x.map some++none::tail)) := node_step_auto _ _ _ _ hm rfl rfl
  have hs' := bits_right "length.doneX" "readS" 2 x
    (none::(List.replicate j (some false)++none::L)) (none::tail) hd
  have h₂ : step program (addr "length.doneX",(x.map some).reverse++none::
      (List.replicate j (some false)++none::L),none,tail)=
      some (cursor (addr "readS") (none::((x.map some).reverse++none::
        (List.replicate j (some false)++none::L))) tail) := node_step_auto _ _ _ _ hd rfl rfl
  simp only [List.reverse_replicate,List.length_replicate] at hs
  have h := executes_trans hs (Executes.next h₁ (executes_trans hs' (Executes.next h₂ (Executes.refl _))))
  simp only [loop,marked,List.replicate_zero,List.append_nil,List.map_replicate]
  convert h using 1
  omega

end PNP.BinaryExternalParserLoop
