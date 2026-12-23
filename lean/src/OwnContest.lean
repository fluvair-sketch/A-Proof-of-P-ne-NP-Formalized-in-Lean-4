import OwnLabel
import OwnSelectQuery
import OwnFinish
import OwnPace
import OwnInstant
import Complexitylib.Classes.Containments

/-! The test is chosen before the machine. On a correctly labelled
packet, a positive decision would itself force the exact two bits that
the chosen witness must exclude. No correctness on Q or qualification
is used in this implication. -/
namespace CoastlineQ.Own.Contest
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

def passes (z c : Bits) :=
  ∀ r : Bits, r.length=Shore.width z → Select.keep r → Shore.rawTest z c r=[true]

def job (B : ℕ) (z : Bits) :=
  z∈Shore.dom ∧ ∃ c : Bits, c.length≤B ∧ passes z c ∧
    (Shore.rawTest z c (Tag.select z)=[true] ∨ Select.absent c (Tag.probe z))

def power (a : ℕ) : Language := {z | job (z.length^a) z}
def expanded : Language := {z | job z.length (pairFst z)}

theorem separate {B : ℕ} {z : Bits} :
    job B z ↔
    (z∈Shore.dom ∧ ∃ c : Bits, c.length≤B ∧ passes z c ∧
       Shore.rawTest z c (Tag.select z)=[true]) ∨
    (z∈Shore.dom ∧ ∃ c : Bits, c.length≤B ∧ passes z c ∧ Select.absent c (Tag.probe z)) := by
  constructor
  · rintro ⟨d,c,b,p,q|u⟩
    · exact .inl ⟨d,c,b,p,q⟩
    exact .inr ⟨d,c,b,p,u⟩
  rintro (⟨d,c,b,p,q⟩|⟨d,c,b,p,u⟩)
  · exact ⟨d,c,b,p,.inl q⟩
  exact ⟨d,c,b,p,.inr u⟩

theorem fixed (collapse : Complexity.P=Complexity.NP) (a : ℕ) : power a∈Complexity.P := by
  have eq : power a=Select.W a Tag.select ∪ Select.Wq a Tag.probe := Set.ext fun _ => separate
  rw [eq]
  exact P_union
    (NativeSafety.compact_SigmaP_two_in_P_under_collapse collapse (Select.in_level _ _ Tag.computed))
    (NativeSafety.compact_SigmaP_two_in_P_under_collapse collapse (Select.query_level _ _ Tag.probe_fp))

theorem padded (collapse : Complexity.P=Complexity.NP) : expanded∈Complexity.P := by
  have eq : expanded=Select.Wpad Tag.select ∪ Select.Wqpad Tag.probe := Set.ext fun _ => separate
  rw [eq]
  exact P_union
    (NativeSafety.compact_SigmaP_two_in_P_under_collapse collapse (Select.pad_in_level _ Tag.computed))
    (NativeSafety.compact_SigmaP_two_in_P_under_collapse collapse (Select.pad_query_level _ Tag.probe_fp))

open Coast.Native (viewMeta viewCell query)
variable {j : ℕ} (A : TM j) (d : ℕ) {t B : ℕ}
    {C : RawCircuit} {f : Cfg j A.Q}

def last (t : ℕ) :=
  Finish.duration j (Shore.page A d).length (Shore.total A d).length t

structure Printed (t : ℕ) : Prop where
  room : last A d t≤(Select.packet A d).d
  fit : Tag.Fits (Shore.span A d) (Tag.finish A (last A d t))
  row : Tag.select (Shore.page A d)=Tag.row (Shore.span A d) (Tag.finish A (last A d t))
  question : Tag.probe (Shore.page A d)=query (machine A) (Shore.span A d)
    (last A d t-5) (Park.header A) (high (verdictAddr j)) ink

private theorem forbid {M : TM 1} {A : Coast.Native.BoolInv 2 M.Q}
    {t d : ℕ} {c : Cfg 1 M.Q} {q : Coast.Native.Meta M.Q}
    (active : t≤d ∧ q.state=M.qhalt ∧ Coast.Native.distinctB Tag.slots=true ∧
      Coast.Native.dangerB Tag.slots Tag.letters=true)
    (old : A t q Tag.slots Tag.letters=true)
    (pass : Coast.Native.testTrial M c d A (.forbid t q Tag.slots Tag.letters)=true) :
    False := by
  rw [Coast.Native.testTrial,ite_eq_left active,old] at pass
  contradiction

theorem veto (print : Printed A d t)
    (h : passes (Shore.page A d) C.encode)
    (row : Shore.rawTest (Shore.page A d) C.encode (Tag.select (Shore.page A d))=[true])
    {z : Cfg 1 (machine A).toTM.Q}
    (path : (machine A).toTM.reachesIn (last A d t) (Select.packet A d).cfg z)
    (halt : (machine A).toTM.halted z)
    (i : z.input.head=(encodeDesc (machine A)).length+1) (w : (z.work 0).head=3*j+3)
    (o : z.output.head=1) : z.output.cells 1≠Γ.one := by
  intro yes
  have enc : Coast.Native.nativeTrialDecodeState (machine A) (Tag.finish A (last A d t)).state=
      some (machine A).toTM.qhalt := (Select.codec A d).round _
  have dec := Tag.read print.fit enc
  let q := Tag.info (Tag.finish A (last A d t)) (machine A).toTM.qhalt
  have active : last A d t≤(Select.packet A d).d ∧ q.state=(machine A).toTM.qhalt ∧
      Coast.Native.distinctB Tag.slots=true ∧ Coast.Native.dangerB Tag.slots Tag.letters=true :=
    ⟨print.room,rfl,(Coast.Native.distinctB_correct _).mpr Tag.distinct,Tag.danger⟩
  have begin := reachesIn_startInvariant (rawCompiler_checkpoint_run A (Shore.suffix d))
    (Tape.StartInvariant.init_ofBool _) (fun _ => Tape.StartInvariant.init_nil)
    Tape.StartInvariant.init_nil
  have real := reachesIn_startInvariant path begin.1 begin.2.1 begin.2.2
  have align : viewMeta z=q := by
    have hs : z.state=(machine A).toTM.qhalt := halt
    rw [viewMeta,hs,i,w,o];rfl
  have v : (fun i => viewCell z (Tag.slots i))=Tag.letters := by
    funext k;fin_cases k
    · exact yes
    exact (real.2.1 0).1
  have old := Select.terminal A d h path print.room Tag.slots Tag.distinct (Tag.bounded print.fit.2.2.2.2)
  erw [align,v] at old
  rw [Shore.worker,print.row] at row
  have pass := (List.cons.inj row).1
  erw [Coast.Native.testTrialBits_valid _ _ _ _ _ _ _ _ dec] at pass
  change Coast.Native.testTrial (machine A).toTM (Select.packet A d).cfg (Select.packet A d).d (inv (Select.packet A d) C)
    (.forbid (last A d t) q Tag.slots Tag.letters)=true at pass
  exact forbid (M:=(machine A).toTM) (A:=inv (Select.packet A d) C)
    (c:=(Select.packet A d).cfg) active old pass

theorem impossible (pos : 0<t)
    (r : A.reachesIn t (A.initCfg (Shore.page A d)) f)
    (halt : A.halted f) (one : f.input.head=1)
    (print : Printed A d t) (yes : f.output.cells 1=Γ.one) :
    ¬job B (Shore.page A d) := by
  rintro ⟨_,code,_,pass,hit⟩
  obtain ⟨G,rfl⟩ := Select.extract A d code pass
  rcases hit with row|missing
  · obtain ⟨z,g,h,i,w,o,bit⟩ := Finish.exact_run A d pos r halt one
    exact veto A d print pass row g h i w o (bit.mpr yes)
  obtain ⟨v,path,head,letters⟩ := Finish.read_yes A d pos r halt one yes
  have clock : last A d t-5≤(Select.packet A d).d := (Nat.sub_le _ _).trans print.room
  have highFit (i : Fin 2) : Coast.Native.addressAtMost (2^Shore.span A d-1) (high (verdictAddr j) i) := by
    have fit := print.fit.2.2.2.1
    change 3*j+3<2^Shore.span A d at fit
    fin_cases i
    · exact Nat.le_sub_one_of_lt fit
    change 3*j+2≤2^Shore.span A d-1;omega
  have pair := Select.terminal A d pass path clock _ (Instant.distinct _) highFit
  have values : (fun i => viewCell v (high (verdictAddr j) i))=ink :=
    funext fun i => (letters i).symm
  erw [head,values] at pair
  apply Bool.false_ne_true
  rw [Select.absent_iff,print.question] at missing
  exact missing.symm.trans pair

end
end CoastlineQ.Own.Contest
#print axioms CoastlineQ.Own.Contest.fixed
#print axioms CoastlineQ.Own.Contest.padded
#print axioms CoastlineQ.Own.Contest.impossible
