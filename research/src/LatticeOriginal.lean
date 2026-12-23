import LatticeTrial
import OwnFree
import CrossingScan

/-! The cube does not change the owner machine. It ranges over the genuine canonical suffixes of a fixed length. In the checkpoint the two writable tapes start with the digits and the entire short packet respectively. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

open Elevator.Third (tape)
open PNPBlueprint.FixedAlternation (rawCompiler_checkpoint_state)

def arg (M : TM j) (u : Digits m) := pad (Cylinder.desc M) u
def large (M : TM j) (m : ℕ) := (Cylinder.desc M).length≤2^m
def packet (M : TM j) (u : Digits m) := Cylinder.code M (List.ofFn u)
def cfg (M : TM j) (u : Digits m) : Cfg 1 (machine M).toTM.Q := rawCompilerCheckpoint M (Shore.suffix (arg M u))
def length (M : TM j) (m : ℕ) := Cylinder.overhead M+m

theorem len (M : TM j) (u : Digits m) : (packet M u).length=length M m := by
  rw [packet,Cylinder.size,List.length_ofFn];rfl
theorem same (M : TM j) (m : ℕ) : Function.Injective (packet (m:=m) M) :=
  fun _ _ e => List.ofFn_injective (Cylinder.injective M e)
theorem enough (u : Digits m) : 2^m≤value (List.ofFn u) := by
  simpa only [List.length_ofFn] using (spells (List.ofFn u)).1
theorem written (b : large M m) (u : Digits m) :
    Shore.total M (arg M u)=List.ofFn u++[true] := by
  have l := (show (Cylinder.desc M).length≤2^m from b).trans (enough u)
  change ((Cylinder.desc M++List.replicate (arg M u) false).length).bits=_
  rw [List.length_append,List.length_replicate,arg,pad,Nat.add_sub_of_le l]
  exact (spells ..).2
theorem actual (b : large M m) (u : Digits m) :
    Shore.page M (arg M u)=packet M u := by
  change pair (Cylinder.desc M) (Shore.total M (arg M u))=_
  rw [written b];rfl
theorem clock (b : large M m) (u : Digits m) :
    Shore.span M (arg M u)=2*length M m+3 := by rw [Shore.time_level,actual b,len]
theorem deadline (b : large M m) (u : Digits m) :
    Shore.lengthBound M (arg M u)=2^(2*length M m+2) := by
  have a : Shore.lengthBound M (arg M u)=2^(2*(Shore.page M (arg M u)).length+2) :=
    Contest.deadline M (arg M u)
  rw [a,actual b,len]

set_option maxHeartbeats 600000 in
theorem header (b : large M m) (u v : Digits m) :
    Coast.Native.viewMeta (cfg M u)=Coast.Native.viewMeta (cfg M v) := by
  have heads (w : Digits m) : Coast.Native.viewMeta (cfg M w)=
      ⟨(rawCompilerCheckpoint M []).state,(Cylinder.desc M).length+1,
        m+2,length M m+1⟩ := by
    have p : (cfg M w).state=(rawCompilerCheckpoint M []).state :=
      rawCompiler_checkpoint_state _ _
    have t : ((cfg M w).work 0).head = (Shore.total M (arg M w)).length+1 := rfl
    have r : (cfg M w).output.head=(Shore.page M (arg M w)).length+1 := rfl
    rw [Coast.Native.viewMeta,p,t,r,actual b,written b,len,List.length_append,List.length_ofFn]
    rfl
  rw [heads,heads]
theorem values (b : large M m) :
    localCell (m:=m) (D:=machine M) (cfg M) := by
  intro u a
  cases a with
  | work i =>
    have e (w : Digits m) : Coast.Native.viewCell (cfg M w) (.work i) =
        tape (sheet [] w) i := by
      change tape (Shore.total M (arg M w)) i=_
      rw [written b];rfl
    obtain ⟨t,h,r⟩ := one_digit [] u i
    exact ⟨t,h,fun v a => (e v).trans ((r v a).trans (e u).symm)⟩
  | out i =>
    have e (w : Digits m) : Coast.Native.viewCell (cfg M w) (.out i) =
        tape (sheet (Crossing.header M) w) i := by
      change tape (Shore.page M (arg M w)) i=_
      rw [actual b];rfl
    obtain ⟨t,h,r⟩ := one_digit (Crossing.header M) u i
    exact ⟨t,h,fun v a => (e v).trans ((r v a).trans (e u).symm)⟩
theorem lookup (M : TM j) (m : ℕ) : localInput (m:=m) (D:=machine M) (cfg M) :=
  fun _ _ h i => threshold_region (Cylinder.desc M) h i

end Cube

end
end KnotRoundTrip.Next.OwnerRows
