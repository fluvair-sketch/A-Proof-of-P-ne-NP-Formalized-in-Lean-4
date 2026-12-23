import Complexitylib.Models.TuringMachine.UTM.Internal.Desc
import Complexitylib.Models.TuringMachine.Combinators
import Complexitylib.Encoding.Delimit
import Mathlib.Data.Fintype.Prod
import Complexitylib.Models.TuringMachine.Tape.Encoding

namespace PNPBlueprint.FixedAlternation
open Complexity

inductive DescScanState where
  | header1 | header2 | entryGap | entryBody | stop
  deriving DecidableEq

def DescScanState.next : DescScanState → Bool → DescScanState
  | .header1, true => .header2
  | .header2, true => .entryGap
  | .entryGap, true => .stop
  | .entryGap, false => .entryBody
  | .entryBody, true => .entryGap
  | s, _ => s

def descScan (s : DescScanState) (x : List Bool) : List Bool :=
  match s, x with
  | .stop, _ => []
  | s, a :: b :: rest => a :: b :: descScan (s.next a) rest
  | _, _ => []

/-- Internal grammar certificate: every encoded native entry is nonempty
and has no internal field marker. -/
theorem desc_native_row_nonempty (e : DescEntry) (w : Nat) : e.syms w ≠ [] := by
  intro h
  have hlen := e.syms_length w
  rw [h] at hlen
  simp at hlen

private theorem next_false_stable (q : DescScanState)
    (h : q = .header1 ∨ q = .header2 ∨ q = .entryBody) : q.next false = q := by
  rcases h with rfl|rfl|rfl <;> rfl

private theorem descScan_data (q : DescScanState)
    (h : q = .header1 ∨ q = .header2 ∨ q = .entryBody)
    (syms : List Γw) (hb : ∀ t ∈ syms, t ≠ Γw.blank) (xs : List Bool) :
    descScan q (syms.flatMap Γw.encode ++ xs) =
      syms.flatMap Γw.encode ++ descScan q xs := by
  induction syms with
  | nil => rfl
  | cons a as ih =>
      have ha := hb a (List.mem_cons_self ..)
      have htail : ∀ t ∈ as, t ≠ Γw.blank := fun t ht => hb t (List.mem_cons_of_mem _ ht)
      have hkeep : q ≠ .stop := by rcases h with rfl|rfl|rfl <;> decide
      cases a <;> cases q <;>
        simp_all [Γw.encode, descScan, DescScanState.next, List.append_assoc]

private theorem descScan_entries (es : List DescEntry) (w : Nat) (junk : List Bool) :
    let rows := es.flatMap fun e => e.syms w ++ [Γw.blank]
    descScan .entryGap ((rows ++ [Γw.blank]).flatMap Γw.encode ++ junk) =
      (rows ++ [Γw.blank]).flatMap Γw.encode := by
  induction es with
  | nil => simp [Γw.encode, descScan, DescScanState.next]
  | cons e es ih =>
    obtain ⟨a, as, ha⟩ : ∃ a as, e.syms w = a :: as := by
      cases h : e.syms w with
      | nil => exact absurd h (desc_native_row_nonempty e w)
      | cons hd tl => exact ⟨hd, tl, rfl⟩
    have hblank : a ≠ Γw.blank :=
      DescEntry.syms_ne_blank (ha ▸ List.mem_cons_self ..)
    have ht : ∀ t ∈ as, t ≠ Γw.blank := by
      intro t h
      apply DescEntry.syms_ne_blank (e := e) (w := w)
      rw [ha]
      exact List.mem_cons_of_mem a h
    simp only [List.flatMap_cons, ha, List.cons_append, List.flatMap_append,
      List.append_assoc]
    cases a <;> simp_all [Γw.encode, descScan, DescScanState.next, List.append_assoc,
      descScan_data .entryBody (Or.inr (Or.inr rfl)) as ht]

theorem descScan_encodeDesc_append (d : TMDesc) (junk : List Bool) :
    descScan .header1 (encodeDesc d ++ junk) = encodeDesc d := by
  simp only [encodeDesc, TMDesc.syms, List.flatMap_append, List.flatMap_cons,
    List.append_assoc]
  rw [descScan_data .header1 (Or.inl rfl) _ (fun _ h => bitsToSyms_ne_blank h)]
  simp only [Γw.encode, List.flatMap_nil, List.cons_append, List.nil_append, descScan, DescScanState.next]
  rw [descScan_data .header2 (Or.inr (Or.inl rfl)) _ (fun _ h => bitsToSyms_ne_blank h)]
  simp only [Γw.encode, List.flatMap_nil, List.cons_append, List.nil_append, descScan, DescScanState.next]
  have h := descScan_entries d.entries d.w junk
  simp [Γw.encode, List.flatMap_append, List.append_assoc] at h
  rw [h]

/-- Exact consumption relation for aligned source bits, ending at the
first native table terminator. -/
inductive DescCut : DescScanState → List Bool → Prop where
  | done : DescCut .stop []
  | pair {q a b xs} : q ≠ .stop → DescCut (q.next a) xs →
      DescCut q (a :: b :: xs)

theorem descCut_of_probe : ∀ (xs : List Bool) (q : DescScanState),
    descScan q (xs ++ [false,false]) = xs → DescCut q xs
  | [], q, h => by
    cases q <;> simp [descScan, DescScanState.next] at h
    exact .done
  | [a], q, h => by
    cases q <;> simp [descScan, DescScanState.next] at h
  | a :: b :: xs, q, h => by
    have hq : q ≠ .stop := by
      intro he
      subst q
      simp [descScan] at h
    apply DescCut.pair hq
    apply descCut_of_probe xs (q.next a)
    cases q <;> simp_all [descScan]

theorem descCut_native (d : TMDesc) : DescCut .header1 (encodeDesc d) :=
  descCut_of_probe _ _ (descScan_encodeDesc_append d [false,false])

instance : Fintype DescScanState where
  elems := {.header1, .header2, .entryGap, .entryBody, .stop}
  complete := by intro q; cases q <;> simp

/-- One physical work tape; native parser uses finite control only.
Phases 0/1 and 2/3 emit two copies of each member of the aligned pair.
The first bit classifies the pair; its second bit is emitted verbatim.
Phases 4/5 emit the outer pairing marker 01. -/
def nativePrefixEmitTM : TM 1 where
  Q := DescScanState × Fin 6 × Bool × Bool
  qstart := (.header1, 0, false, false)
  qhalt := (.stop, 0, false, false)
  δ := fun (q, p, a, b) ih wh oh =>
    let reserve := fun i => TM.readBackWrite (wh i)
    let keep := fun i => TM.idleDir (wh i)
    let quiet := TM.idleDir ih
    if p = 0 then
      match ih with
      | .zero => ((q, 1, false, false), reserve, .zero, .stay, keep, .right)
      | .one => ((q, 1, true, false), reserve, .one, .stay, keep, .right)
      | .start => TM.allReadBack (q, 0, a, b) ih wh oh
      | .blank => TM.allReadBack (.stop, 0, false, false) ih wh oh
    else if p = 1 then
      ((q, 2, a, false), reserve, Γw.ofBool a, .right, keep, .right)
    else if p = 2 then
      match ih with
      | .zero => ((q, 3, a, false), reserve, .zero, .stay, keep, .right)
      | .one => ((q, 3, a, true), reserve, .one, .stay, keep, .right)
      | .start => TM.allReadBack (q, 2, a, b) ih wh oh
      | .blank => TM.allReadBack (.stop, 0, false, false) ih wh oh
    else if p = 3 then
      (if q.next a = .stop then (.stop, 4, false, false) else (q.next a, 0, false, false),
        reserve, Γw.ofBool b, .right, keep, .right)
    else if p = 4 then
      ((.stop, 5, false, false), reserve, .zero, quiet, keep, .right)
    else
      ((.stop, 0, false, false), reserve, .one, quiet, keep, .right)
  δ_right_of_start := by
    rintro ⟨q, p, a, b⟩ ih wh oh
    by_cases h0 : p = 0
    · subst p
      cases ih <;> simp [TM.allReadBack, TM.idleDir]
    by_cases h1 : p = 1
    · simp [h0, h1, TM.idleDir]
    by_cases h2 : p = 2
    · cases ih <;> simp [h0, h1, h2, TM.allReadBack, TM.idleDir]
    by_cases h3 : p = 3
    · simp [h0, h1, h2, h3, TM.idleDir]
    by_cases h4 : p = 4 <;> simp [h0, h1, h2, h3, h4, TM.idleDir]

private def prefixState (q : DescScanState) :
    DescScanState × Fin 6 × Bool × Bool :=
  if q = .stop then (.stop,4,false,false) else (q,0,false,false)

private def prefixCfg (st : DescScanState × Fin 6 × Bool × Bool)
    (inp work out : Tape) : Cfg 1 nativePrefixEmitTM.Q :=
  ⟨st, inp, fun _ => work, out⟩

private theorem preserve_parked (work : Tape) (h : work.read ≠ Γ.start) :
    work.writeAndMove (TM.readBackWrite work.read).toΓ (TM.idleDir work.read) = work := by
  rw [TM.writeAndMove_readBack work h]
  simp [TM.idleDir, h, Tape.move]

private theorem prefix_pair_four {q : DescScanState}
    (hq : q ≠ .stop) (a b : Bool) (inp work out : Tape)
    (hia : inp.read = Γ.ofBool a)
    (hib : (inp.move .right).read = Γ.ofBool b)
    (hw : work.read ≠ Γ.start) :
    nativePrefixEmitTM.reachesIn 4
      (prefixCfg (prefixState q) inp work out)
      (prefixCfg (prefixState (q.next a)) ((inp.move .right).move .right)
        work (((out.writeAndMove (Γ.ofBool a) .right).writeAndMove (Γ.ofBool a) .right).writeAndMove (Γ.ofBool b) .right |>.writeAndMove (Γ.ofBool b) .right)) := by
  have hp := preserve_parked work hw
  simp only [Γw.toΓ] at hp
  let oa := out.writeAndMove (Γ.ofBool a) .right
  let ob := oa.writeAndMove (Γ.ofBool a) .right
  let oc := ob.writeAndMove (Γ.ofBool b) .right
  let od := oc.writeAndMove (Γ.ofBool b) .right
  let ir := inp.move .right
  change ir.read = Γ.ofBool b at hib
  have h0 : nativePrefixEmitTM.step (prefixCfg (prefixState q) inp work out) =
      some (prefixCfg (q,1,a,false) inp work oa) := by
    cases a <;>
      simp [TM.step, nativePrefixEmitTM, prefixCfg, prefixState, hq, hia, oa,
        Γw.toΓ, Γ.ofBool, Tape.move, hp]
  have h1 : nativePrefixEmitTM.step (prefixCfg (q,1,a,false) inp work oa) =
      some (prefixCfg (q,2,a,false) ir work ob) := by
    cases a <;>
      simp [TM.step, nativePrefixEmitTM, prefixCfg, ir, ob,
        Γw.toΓ, Γw.ofBool, Γ.ofBool, hp]
  have h2 : nativePrefixEmitTM.step (prefixCfg (q,2,a,false) ir work ob) =
      some (prefixCfg (q,3,a,b) ir work oc) := by
    cases b <;>
      simp [TM.step, nativePrefixEmitTM, prefixCfg, hib, oc,
        Γw.toΓ, Γ.ofBool, Tape.move, hp]
  have h3 : nativePrefixEmitTM.step (prefixCfg (q,3,a,b) ir work oc) =
      some (prefixCfg (prefixState (q.next a)) (ir.move .right) work od) := by
    cases b <;>
      simp [TM.step, nativePrefixEmitTM, prefixCfg, prefixState, od,
        Γw.toΓ, Γw.ofBool, Γ.ofBool, hp]
  exact .step h0 (.step h1 (.step h2 (.step h3 .zero)))

private theorem prefix_sep_two (inp work out : Tape)
    (hi : inp.read ≠ Γ.start) (hw : work.read ≠ Γ.start) :
    nativePrefixEmitTM.reachesIn 2 (prefixCfg (prefixState .stop) inp work out)
      (prefixCfg (.stop,0,false,false) inp work
        ((out.writeAndMove Γ.zero .right).writeAndMove Γ.one .right)) := by
  have hp := preserve_parked work hw
  simp only [Γw.toΓ, TM.idleDir] at hp
  let oa := out.writeAndMove Γ.zero .right
  have h0 : nativePrefixEmitTM.step (prefixCfg (prefixState .stop) inp work out) =
      some (prefixCfg (.stop,5,false,false) inp work oa) := by
    simp [TM.step, nativePrefixEmitTM, prefixCfg, prefixState, oa,
      TM.idleDir, hi, Tape.move, Γw.toΓ, hp]
  have h1 : nativePrefixEmitTM.step (prefixCfg (.stop,5,false,false) inp work oa) =
      some (prefixCfg (.stop,0,false,false) inp work (oa.writeAndMove Γ.one .right)) := by
    simp [TM.step, nativePrefixEmitTM, prefixCfg,
      TM.idleDir, hi, Tape.move, Γw.toΓ, hp]
  exact .step h0 (.step h1 .zero)

private theorem prefix_cut_run {q : DescScanState} {xs : List Bool}
    (hc : DescCut q xs) :
    ∀ (inp work out : Tape) (junk pre : List Bool),
      inp.HasBinarySuffix (xs ++ junk) →
      work.read ≠ Γ.start → out.HasBinaryPrefix pre →
      ∃ cf, nativePrefixEmitTM.reachesIn (2 * xs.length + 2)
        (prefixCfg (prefixState q) inp work out) cf ∧
        nativePrefixEmitTM.halted cf ∧ cf.input.HasBinarySuffix junk ∧
        cf.input.cells = inp.cells ∧ cf.input.head = inp.head + xs.length ∧
        cf.work 0 = work ∧ cf.output.HasBinaryPrefix (pre ++ delimit xs) := by
  induction hc with
  | done =>
    intro inp work out junk pre hi hw ho
    have hin : inp.read ≠ Γ.start := hi.2.2.2 inp.head hi.1
    obtain h0 := prefix_sep_two inp work out hin hw
    let of := (out.writeAndMove Γ.zero .right).writeAndMove Γ.one .right
    have ho1 : (out.writeAndMove Γ.zero .right).HasBinaryPrefix (pre ++ [false]) :=
      Tape.hasBinaryPrefix_write_bit false ho
    have hof : of.HasBinaryPrefix (pre ++ delimit []) := by
      simpa [of, Γ.ofBool, List.append_assoc] using Tape.hasBinaryPrefix_write_bit true ho1
    exact ⟨prefixCfg (.stop,0,false,false) inp work of, h0, rfl, hi, rfl,
      (Nat.add_zero _).symm, rfl, hof⟩
  | @pair q a b xs hq ht ih =>
    intro inp work out junk pre hi hw ho
    change inp.HasBinarySuffix (a :: b :: xs ++ junk) at hi
    have hi1 := hi.move_right_cons
    have hi2 := hi1.move_right_cons
    have hr := prefix_pair_four hq a b inp work out hi.read_cons hi1.read_cons hw
    let oa := out.writeAndMove (Γ.ofBool a) .right
    let ob := oa.writeAndMove (Γ.ofBool a) .right
    let oc := ob.writeAndMove (Γ.ofBool b) .right
    let od := oc.writeAndMove (Γ.ofBool b) .right
    have hoa : oa.HasBinaryPrefix (pre ++ [a]) := Tape.hasBinaryPrefix_write_bit a ho
    have hob : ob.HasBinaryPrefix ((pre ++ [a]) ++ [a]) := Tape.hasBinaryPrefix_write_bit a hoa
    have hoc : oc.HasBinaryPrefix (((pre ++ [a]) ++ [a]) ++ [b]) :=
      Tape.hasBinaryPrefix_write_bit b hob
    have hod : od.HasBinaryPrefix (pre ++ [a,a,b,b]) := by
      simpa [od, List.append_assoc] using Tape.hasBinaryPrefix_write_bit b hoc
    obtain ⟨cf, hf, hh, hj, hcells, hpos, hwf, hof⟩ :=
      ih ((inp.move .right).move .right) work od junk (pre ++ [a,a,b,b]) hi2 hw hod
    have hrun := nativePrefixEmitTM.reachesIn_trans hr hf
    have htime : 4 + (2 * xs.length + 2) = 2 * (a :: b :: xs).length + 2 := by
      simp; omega
    rw [htime] at hrun
    refine ⟨cf, hrun, hh, hj, ?_, ?_, hwf, ?_⟩
    · simpa [Tape.move] using hcells
    · simp only [Tape.move, List.length_cons] at hpos ⊢
      omega
    · simpa [List.append_assoc] using hof

/-- Actual physical prefix run: input starts at its first content cell,
output is a canonical writer at its blank, and work is parked off-marker.
Exactly the native description is consumed, irrespective of the suffix. -/
theorem nativePrefixEmit_framed (d : TMDesc) (junk pre : List Bool)
    (inp work out : Tape)
    (hi : inp.HasBinarySuffix (encodeDesc d ++ junk))
    (hw : work.read ≠ Γ.start) (ho : out.HasBinaryPrefix pre) :
    let s : Cfg 1 nativePrefixEmitTM.Q :=
      { state := nativePrefixEmitTM.qstart, input := inp,
        work := fun _ => work, output := out }
    ∃ cf,
      nativePrefixEmitTM.reachesIn (2*(encodeDesc d).length+2) s cf ∧
      nativePrefixEmitTM.halted cf ∧ cf.input.HasBinarySuffix junk ∧
      cf.input.cells = inp.cells ∧ cf.input.head = inp.head + (encodeDesc d).length ∧
      cf.work 0 = work ∧ cf.output.HasBinaryPrefix (pre ++ delimit (encodeDesc d)) :=
  prefix_cut_run (descCut_native d) inp work out junk pre hi hw ho

#print axioms nativePrefixEmit_framed
#print axioms prefix_pair_four
#print axioms prefix_sep_two
#print axioms descCut_native
#print axioms descScan_encodeDesc_append
end PNPBlueprint.FixedAlternation
