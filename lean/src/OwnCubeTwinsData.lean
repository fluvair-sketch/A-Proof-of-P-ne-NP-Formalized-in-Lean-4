import OwnAverage
import OwnPublishTrack
import OwnBareVerify

/-! A single two-state active scan, plus halt. The public
self-delimiting prefix contributes one odd bit; the canonical last
bit of the length contributes another. Only the free bits remain. -/
namespace CoastlineQ.Own.Cube.Twins
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native (Bits)
open Pace (raw ready parked)
noncomputable section

def mix (a b : Bool) := if b then !a else a
def parity : Bits → Bool
  | [] => false
  | b::v => mix b (parity v)

theorem assoc (a b c : Bool) : mix (mix a b) c=mix a (mix b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem append (x y : Bits) : parity (x++y)=mix (parity x) (parity y) := by
  induction x with
  | nil => simp only [List.nil_append,parity];cases parity y <;> rfl
  | cons b x ih => rw [List.cons_append,parity,parity,ih,assoc]

theorem cancel (a b : Bool) : mix a (mix a b)=b := by cases a <;> cases b <;> rfl

theorem header (d : Bits) : parity (delimit d)=true := by
  induction d with
  | nil => rfl
  | cons b d ih => rw [delimit_cons,parity,parity,cancel,ih]

theorem payload (d y : Bits) : parity (pair d (y++[true]))=parity y := by
  rw [pair,append,append,header]
  cases parity y <;> rfl

theorem flip (u v : Bits) :
    parity (u++true::v)= !(parity (u++false::v)) := by
  rw [append,append,parity,parity]
  cases parity u <;> cases parity v <;> rfl

def source : TM 0 where
  Q := Option Bool
  qstart := some false
  qhalt := none
  δ q i _ o :=
    let b := q.getD false
    let stop := i=Γ.blank
    (if stop then none else some (mix b (decide (i=Γ.one))),
      fun _ => .blank,if stop then Γw.ofBool b else .blank,
      .right,fun _ => .right,idleDir o)
  δ_right_of_start := fun _ _ _ _ => ⟨fun _ => rfl,fun _ _ => rfl,idleDir_right_of_start⟩

theorem active : source.qstart≠source.qhalt := by intro h;cases h

def stage (i : Tape) (b : Bool) : Cfg 0 source.Q :=
  ⟨some b,i,fun _ => Tape.init [],parked⟩

def stream (i : Tape) (x : Bits) :=
  ∀ j : ℕ, i.cells (i.head+j)=(x[j]?.map Γ.ofBool).getD Γ.blank

theorem begins (x : Bits) : stream (ready x) x := by
  intro j
  change (raw x).cells (1+j)=_
  rw [Nat.add_comm,raw,Tape.init_cells_succ,List.getElem?_map]

theorem forward {i : Tape} {b : Bool} {x : Bits} (h : stream i (b::x)) :
    i.read=Γ.ofBool b ∧ stream (i.move .right) x := by
  refine ⟨h 0,fun j => ?_⟩
  change i.cells (i.head+1+j)=_
  rw [Nat.add_assoc,Nat.add_comm 1 j,h]
  rfl

theorem start (x : Bits) : source.step (source.initCfg x)=some (stage (ready x) false) := by
  rw [TM.step,ite_eq_right (show (source.initCfg x).state≠source.qhalt from active)]
  exact congrArg some (Cfg.ext rfl rfl (Subsingleton.elim _ _) rfl)

theorem bit (i : Tape) (b x : Bool) (h : i.read=Γ.ofBool x) :
    source.step (stage i b)=some (stage (i.move .right) (mix b x)) := by
  cases x <;> simp only [TM.step,stage,source,h,Option.some_ne_none,ite_false,Option.getD_some,
    Γ.ofBool,reduceCtorEq,decide_false,decide_true] <;>
    exact congrArg some (Cfg.ext rfl rfl (Subsingleton.elim _ _) Publish.parked_blank)

theorem finish (i : Tape) (b : Bool) (blank : i.read=Γ.blank) :
    ∃ f, source.step (stage i b)=some f ∧ source.halted f ∧ f.output.cells 1=Γ.ofBool b := by
  simp only [TM.step,source,stage,blank,Option.some_ne_none,ite_false,Option.getD_some,ite_true]
  refine ⟨_,rfl,rfl,?_⟩
  change (parked.writeAndMove (Γw.ofBool b).toΓ (idleDir parked.read)).cells 1=_
  rw [Tape.writeAndMove,Tape.move_cells,Γw.ofBool_toΓ]
  change (({head:=1,cells:=(Tape.init []).cells} : Tape).write _).cells _=_
  simp only [Tape.write,Nat.succ_ne_zero,ite_false,Function.update_self]

theorem scan (x : Bits) (i : Tape) (seen : stream i x) (b : Bool) :
    ∃ f, source.reachesIn (x.length+1) (stage i b) f ∧ source.halted f ∧
      f.output.cells 1=Γ.ofBool (mix b (parity x)) := by
  induction x generalizing i b with
  | nil =>
    obtain ⟨f,move,stop,out⟩ := finish i b (seen 0)
    exact ⟨f,.step move .zero,stop,out⟩
  | cons a x ih =>
    obtain ⟨read,rest⟩ := forward seen
    obtain ⟨f,r,h,v⟩ := ih _ rest (mix b a)
    rw [assoc] at v
    exact ⟨f,.step (bit i b a read) r,h,v⟩

theorem run (x : Bits) :
    ∃ f, source.reachesIn (x.length+2) (source.initCfg x) f ∧ source.halted f ∧
      f.output.cells 1=Γ.ofBool (parity x) := by
  obtain ⟨f,r,h,v⟩ := scan x _ (begins x) false
  have e : mix false (parity x)=parity x := by cases parity x <;> rfl
  rw [e] at v
  exact ⟨f,.step (start x) r,h,v⟩

end
end CoastlineQ.Own.Cube.Twins
#print axioms CoastlineQ.Own.Cube.Twins.run
#print axioms CoastlineQ.Own.Cube.Twins.payload
#print axioms CoastlineQ.Own.Cube.Twins.flip
