import OwnCubeOriginAddress

/-! One three-literal formula for all the genuine row packets
of P. Positive and negative requests are independent flags.
Testing one coordinate reads a bit. Testing all coordinates
against a target yields the full equality matrix. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Complexity.SAT
open PNP.PrefixLanguage (Live)
open Pairs (Input)
namespace IndexSAT
variable {p : Bits} {n : ℕ} (P : Pairs p n) (x y u v : Input n) (i : Fin n)

def room (k : ℕ) : Clause := [⟨true,k⟩,⟨false,k⟩,⟨true,k⟩]

def positive : Clause :=
  [⟨false,distance p n+i.val⟩,literal P i,literal P i]

def negative : Clause :=
  let a : Lit := ⟨!(sign P i),atBit P i⟩
  [⟨false,distance p n+(n+i.val)⟩,a,a]

def formula : CNF := room (distance p n+(n+n)) ::
  (List.ofFn (positive P) ++ List.ofFn (negative P))

theorem syntax_ok : (formula P).Is3CNF ∧ (formula P).length=2*n+1 := by
  constructor
  · intro c mem
    rw [formula,List.mem_cons,List.mem_append] at mem
    rcases mem with rfl|a|a
    · rfl
    · obtain ⟨_,rfl⟩ := List.mem_ofFn.mp a;rfl
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp a;rfl
  simp only [formula,List.length_cons,List.length_append,List.length_ofFn]
  omega

def flags := List.ofFn u ++ List.ofFn v
def check := flags y (fun j => !(y j))
def probe (i : Fin n) := flags (fun k => decide (k=i)) (fun _ => false)
def clear (n : ℕ) := flags (n:=n) (fun _ => false) (fun _ => false)

theorem invert (tail : Bits) :
    Lit.eval (tape P x++tail) ⟨!(sign P i),atBit P i⟩= !(x i) := by
  have h := eval P x i tail
  unfold literal at h
  rw [←h]
  cases sign P i <;> simp [Lit.eval]

theorem at_flag (tail : Bits) (k : ℕ) :
    Assignment.get (tape P x++tail) (distance p n+k)=Assignment.get tail k := by
  rw [Assignment.get,Assignment.get,←size P x,List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

theorem at_left (tail : Bits) : Assignment.get (flags u v++tail) i.val=u i := by
  have inRange : i.val<(List.ofFn u).length := by rw [List.length_ofFn];exact i.isLt
  simp only [Assignment.get,flags,List.append_assoc,List.getElem?_append_left inRange,
    List.getElem?_eq_getElem inRange,List.getElem_ofFn,Option.getD_some]

theorem at_right (tail : Bits) : Assignment.get (flags u v++tail) (n+i.val)=v i := by
  have start : (List.ofFn u).length≤n+i.val := by rw [List.length_ofFn];omega
  have inRange : i.val<(List.ofFn v).length := by rw [List.length_ofFn];exact i.isLt
  rw [Assignment.get,flags,List.append_assoc,List.getElem?_append_right start,
    List.length_ofFn,Nat.add_sub_cancel_left,List.getElem?_append_left inRange,
    List.getElem?_eq_getElem inRange,List.getElem_ofFn]
  rfl

theorem truth (tail : Bits) :
    CNF.eval (tape P x++(flags u v++tail)) (formula P)=true ↔
      (∀ i, u i=true → x i=true) ∧ (∀ i, v i=true → x i=false) := by
  let w := tape P x++(flags u v++tail)
  have taut (k) : Clause.eval w (room k)=true := by
    cases e : Assignment.get w k <;> simp [room,Clause.eval,Lit.eval,e]
  have a (j) : Clause.eval w (positive P j)=true ↔ (u j=true → x j=true) := by
    have bit := eval P x j (flags u v++tail)
    change Lit.eval w (literal P j)=x j at bit
    have f : Lit.eval w ⟨false,distance p n+j.val⟩= !(u j) := by
      simp [Lit.eval,w,at_flag,at_left]
    simp only [positive,Clause.eval,List.any_cons,List.any_nil,bit,f]
    cases u j <;> cases x j <;> simp
  have b (j) : Clause.eval w (negative P j)=true ↔ (v j=true → x j=false) := by
    have bit : Lit.eval w ⟨!(sign P j),atBit P j⟩= !(x j) := invert P x j _
    have f : Lit.eval w ⟨false,distance p n+(n+j.val)⟩= !(v j) := by
      simp [Lit.eval,w,at_flag,at_right]
    simp only [negative,Clause.eval,List.any_cons,List.any_nil,bit,f]
    cases v j <;> cases x j <;> simp
  change CNF.eval w _=true ↔ _
  rw [formula,CNF.eval_cons,taut,Bool.true_and,CNF.eval,List.all_eq_true]
  constructor
  · intro all
    exact ⟨fun j => (a j).mp (all _ (List.mem_append_left _
      (List.mem_ofFn.mpr ⟨j,rfl⟩))),fun j => (b j).mp (all _ (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨j,rfl⟩)))⟩
  rintro ⟨one,two⟩ c member
  rcases List.mem_append.mp member with yes|no
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp yes
    exact (a j).mpr (one j)
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp no
  exact (b j).mpr (two j)

end IndexSAT

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.syntax_ok
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.truth
