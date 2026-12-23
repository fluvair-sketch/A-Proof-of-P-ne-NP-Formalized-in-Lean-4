import OwnNeedlePulse
import OwnNeedleBits

/-! Connect the common prefix to a common suffix through an
intermediate array, without treating the array as a free input. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (Bits)
open NativeJoin (stores)
open scoped Classical
noncomputable section

def pins (D : RawCircuit) (x : Bits) :=
  ((RawCircuit.evalAux? D x.toArray).getD #[]).toList

variable {C D E : RawCircuit} {x y z : Bits} {w s d j i : ℕ} {b : Bool}

theorem saved (wf : D.TopologicallyWellFormed x.length) :
    RawCircuit.evalAux? D x.toArray=some (pins D x).toArray := by
  have a := (RawCircuit.evalAux?_isSome_iff D x.toArray).mpr (by simpa using wf)
  obtain ⟨r,h⟩ := Option.isSome_iff_exists.mp a
  simp only [pins,h,Option.getD_some,Array.toArray_toList]

theorem count (wf : D.TopologicallyWellFormed x.length) :
    (pins D x).length=x.length+D.length := by
  simpa using RawCircuit.evalAux?_size (saved wf)

theorem pinValue (h : stores D x i b) : (pins D x)[i]?=some b := by
  obtain ⟨r,p,u⟩ := h
  simp [pins,p,u]

theorem append (h : RawCircuit.evalAux? C x.toArray=some y.toArray)
    (g : RawCircuit.evalAux? D y.toArray=some z.toArray) :
    RawCircuit.evalAux? (C++D) x.toArray=some z.toArray := by
  rw [RawCircuit.evalAux?_append_internal,h]
  exact g

theorem top (h : RawCircuit.evalAux? C x.toArray=some y.toArray) :
    C.TopologicallyWellFormed x.length := by
  have ok := (RawCircuit.evalAux?_isSome_iff C x.toArray).mp (by rw [h];rfl)
  simpa using ok

theorem attach {u : ℕ} (base : C.TopologicallyWellFormed w)
    (len : u=w+C.length) (tail : E.WellFormed u) : (C++E).WellFormed w :=
  ⟨by simpa using fun (_ : C=[]) => tail.1,
    (RawCircuit.topologicallyWellFormed_append_internal ..).mpr ⟨base,len ▸ tail.2⟩⟩

theorem eval (h : RawCircuit.evalAux? C x.toArray=some y.toArray) (ne : E≠[]) :
    (C++E).eval? x=E.eval? y := by
  have joined : (C++E).isEmpty=false := by simp [ne]
  have out : E.isEmpty=false := by simpa using ne
  have size : y.length=x.length+C.length := by simpa using RawCircuit.evalAux?_size h
  simp only [RawCircuit.eval?,joined,out,RawCircuit.evalAux?_append_internal,h,List.length_append,
    size,Nat.add_assoc,Option.bind_some,bind,ite_false,Bool.false_eq_true]

def write (D : RawCircuit) (s d j i : ℕ) := (D++reserve s)++blocks s d j i
def values (D : RawCircuit) (s d j : ℕ) (b : Bool) (x : Bits) :=
  data (pins D x) s ++ pulse d j b

theorem view (wf : D.TopologicallyWellFormed x.length) (len : x.length+D.length=s)
    (big : 4≤s) (get : stores D x i b) (d j : ℕ) :
    RawCircuit.evalAux? (write D s d j i) x.toArray=some (values D s d j b x).toArray := by
  have l := (count wf).trans len
  exact append (append (saved wf) (pad l (by omega))) (deposit d j l big (pinValue get))

theorem valid (wf : D.TopologicallyWellFormed w) (len : w+D.length=s) (big : 4≤s)
    (hi : i<s) (d j : ℕ) : (write D s d j i).TopologicallyWellFormed w := by
  let z := List.replicate w false
  have h : z.length=w := List.length_replicate
  have hw : D.TopologicallyWellFormed z.length := h.symm ▸ wf
  have u := NativeJoin.from_pool (x:=z) hw (show i<z.length+D.length by rw [h,len];exact hi)
  have t := top (view hw ((congrArg (· + D.length) h).trans len) big u d j)
  rw [h] at t
  exact t

theorem width (len : w+D.length=s) (small : j<d) (i : ℕ) :
    w+(write D s d j i).length=2*s+1+(3*d+1) := by
  rw [write,List.length_append,List.length_append,block_length _ _ _ _ small,
    reserve,List.length_append,List.length_replicate]
  simp;omega

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.view
#print axioms CoastlineQ.Own.Needle.valid
