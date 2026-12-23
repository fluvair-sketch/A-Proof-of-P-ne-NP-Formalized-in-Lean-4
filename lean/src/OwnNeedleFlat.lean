import OwnNeedleBlocks

/-! The two readings of the common tape suffix both form valid raw
circuits. Padding is made of actual constant gates. All block inputs
refer to wires in the common initial segment. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native (Bits)
open scoped Classical
noncomputable section

def Fires (x : Bits) (g : RawGate) (b : Bool) :=
  ∃ l r, x[g.input₀]?=some l ∧ x[g.input₁]?=some r ∧ g.eval l r=b

inductive Flat (x : Bits) : RawCircuit → Bits → Prop
  | nil : Flat x [] []
  | cons {g : RawGate} {b : Bool} {C : RawCircuit} {y : Bits}
      (step : Fires x g b) (rest : Flat x C y) : Flat x (g::C) (b::y)

variable {x y z : Bits} {s i j d : ℕ} {C D : RawCircuit} {g : RawGate} {b : Bool}

theorem Flat.combine (a : Flat x C y) (f : Flat x D z) :
    Flat x (C++D) (y++z) := by
  induction a with
  | nil => exact f
  | cons run _ ih => exact .cons run ih

theorem Flat.times (a : Flat x C y) (n : ℕ) :
    Flat x (List.replicate n C).flatten (List.replicate n y).flatten := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ,List.flatten_cons,List.flatten_cons]
    exact a.combine ih

theorem Fires.times (f : Fires x g b) (n : ℕ) :
    Flat x (List.replicate n g) (List.replicate n b) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_succ]
    exact .cons f ih

private theorem lookup {k : ℕ} (e : x[k]?=some b) (tail : Bits) :
    (x++tail).toArray[k]?=some b := by
  have h := (List.getElem?_eq_some_iff.mp e).choose
  simpa only [List.getElem?_toArray,List.getElem?_append_left h] using e

theorem Flat.runAux (f : Flat x C y) (z : Bits) :
    RawCircuit.evalAux? C (x++z).toArray=some (((x++z)++y).toArray) := by
  induction f generalizing z with
  | nil => simp [RawCircuit.evalAux?]
  | @cons g b C y step _ ih =>
    obtain ⟨l,r,u,v,result⟩ := step
    have next : (x++z).toArray.push b=(x++(z++[b])).toArray := by
      apply Array.toList_inj.mp
      simp
    simp only [RawCircuit.evalAux?,lookup u z,lookup v z,Option.bind_some,bind,
      result,next]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih (z++[b])

theorem Flat.run (h : Flat x C y) : RawCircuit.evalAux? C x.toArray=some (x++y).toArray := by
  simpa only [List.append_nil] using h.runAux []

def truth : RawGate := ⟨.or,0,0,false,true⟩
def falsehood : RawGate := ⟨.and,0,0,false,true⟩
def reserve (s : ℕ) := List.replicate s truth ++ [falsehood]
def data (x : Bits) (s : ℕ) := x ++ (List.replicate s true ++ [false])

theorem pad (len : x.length=s) (pos : 0<s) :
    RawCircuit.evalAux? (reserve s) x.toArray=some (data x s).toArray := by
  have h : 0<x.length := pos.trans_eq len.symm
  have f : Fires x truth true := by
    refine ⟨x[0],x[0],List.getElem?_eq_getElem h,List.getElem?_eq_getElem h,?_⟩
    cases x[0] <;> rfl
  have g : Fires x falsehood false := by
    refine ⟨x[0],x[0],List.getElem?_eq_getElem h,List.getElem?_eq_getElem h,?_⟩
    cases x[0] <;> rfl
  exact ((f.times s).combine (.cons g .nil)).run

theorem data_size (len : x.length=s) : (data x s).length=2*s+1 := by
  simp [data,len];omega

theorem early (len : x.length=s) (l : i<s) : (data x s)[i]?=x[i]? :=
  List.getElem?_append_left (l.trans_eq len.symm)

theorem one (len : x.length=s) (a : s ≤ i) (l : i<2*s) :
    (data x s)[i]?=some true := by
  rw [data,List.getElem?_append_right (len.trans_le a),len,List.getElem?_append_left
    (by rw [List.length_replicate];omega)]
  simp [show i-s<s by omega]

theorem zero (len : x.length=s) : (data x s)[2*s]?=some false := by
  rw [data,List.getElem?_append_right (by omega),len,List.getElem?_append_right
    (by rw [List.length_replicate];omega),List.length_replicate,show 2*s-s-s=0 by omega]
  rfl

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.Flat.run
#print axioms CoastlineQ.Own.Needle.pad
