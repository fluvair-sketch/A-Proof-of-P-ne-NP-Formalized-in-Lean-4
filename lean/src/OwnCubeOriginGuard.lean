import OwnCubeOriginControl
import GTruth
import CodeWindows
import FreeTape

/-! Introduce one literal shared by all comparison clauses.
When the literal is true, the remaining variables have to
satisfy the given SAT source. The address is after both flag
banks. All clauses have exactly three literals. -/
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

open Complexity.SAT BarrierRoundTrip
open PNP.PrefixLanguage (Live)
open Pairs (Input)
namespace IndexSAT.Switch
variable {p : Bits} {n : ℕ} (P : Pairs p n) (x : Input n) (φ : CNF)

def key (p : Bits) (n : ℕ) := distance p n+(n+n)
def unit (p : Bits) (n : ℕ) : Lit := ⟨true,key p n⟩
def pos (i : Fin n) : Clause :=
  [⟨false,distance p n+i.val⟩,literal P i,unit p n]
def neg (i : Fin n) : Clause :=
  [⟨false,distance p n+(n+i.val)⟩,⟨!(sign P i),atBit P i⟩,unit p n]
def block : CNF := room (key p n)::(List.ofFn (pos P) ++ List.ofFn (neg P))
def board : CNF := block P ++ (Guard.out φ).mapVar (·+key p n)

theorem legal : (board P φ).Is3CNF := by
  intro c m
  rcases List.mem_append.mp m with a|a
  · rw [block,List.mem_cons,List.mem_append] at a
    rcases a with rfl|b|b
    · rfl
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp b;rfl
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp b;rfl
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp a
  have l : u.length=3 := Guard.legal φ u h
  change (Clause.mapVar _ u).length=3
  rw [Clause.mapVar,List.length_map,l]

theorem enough : key p n≤(board P φ).encode.length := by
  refine le_trans ?_ (CNF.maxVar_le_encode_length _)
  have inB : room (key p n)∈board P φ := List.mem_append_left _ (List.mem_cons_self ..)
  exact (show key p n≤(room (key p n)).maxVar from le_max_left ..).trans
    (CNF.clause_maxVar_le_maxVar inB)

theorem earlier (tail : Bits) :
    CNF.eval (tape P x++tail) (block P)=true ↔
      Valid x tail ∨ Assignment.get (tape P x++tail) (key p n)=true := by
  let w := tape P x++tail
  have taut (m) : Clause.eval w (room m)=true := by
    cases h : Assignment.get w m <;> simp [room,Clause.eval,Lit.eval,h]
  have a (j : Fin n) : Clause.eval w (pos P j)=true ↔
      (Assignment.get tail j.val=true → x j=true) ∨ Assignment.get w (key p n)=true := by
    have bit : Lit.eval w (literal P j)=x j := eval P x j tail
    have guard : Lit.eval w (unit p n)=Assignment.get w (key p n) := rfl
    have f : Lit.eval w ⟨false,distance p n+j.val⟩= !(Assignment.get tail j.val) := by
      simp [Lit.eval,w,at_flag]
    simp only [pos,Clause.eval,List.any_cons,List.any_nil,bit,f,guard]
    cases Assignment.get tail j.val <;> cases x j <;> cases Assignment.get w (key p n) <;> simp
  have b (j : Fin n) : Clause.eval w (neg P j)=true ↔
      (Assignment.get tail (n+j.val)=true → x j=false) ∨ Assignment.get w (key p n)=true := by
    have bit : Lit.eval w ⟨!(sign P j),atBit P j⟩= !(x j) := invert P x j tail
    have guard : Lit.eval w (unit p n)=Assignment.get w (key p n) := rfl
    have f : Lit.eval w ⟨false,distance p n+(n+j.val)⟩= !(Assignment.get tail (n+j.val)) := by
      simp [Lit.eval,w,at_flag]
    simp only [neg,Clause.eval,List.any_cons,List.any_nil,bit,f,guard]
    cases Assignment.get tail (n+j.val) <;> cases x j <;> cases Assignment.get w (key p n) <;> simp
  change CNF.eval w _=true ↔ Valid x tail ∨ Assignment.get w (key p n)=true
  rw [block,CNF.eval_cons,taut,Bool.true_and,CNF.eval,List.all_eq_true]
  constructor
  · intro all
    by_cases on : Assignment.get w (key p n)=true
    · exact .inr on
    exact .inl ⟨fun j => ((a j).mp (all _ (List.mem_append_left _
      (List.mem_ofFn.mpr ⟨j,rfl⟩)))).resolve_right on,fun j => ((b j).mp
      (all _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)))).resolve_right on⟩
  intro h c m
  rcases List.mem_append.mp m with yes|no
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp yes
    exact (a j).mpr (h.imp_left fun ok => ok.1 j)
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp no
  exact (b j).mpr (h.imp_left fun ok => ok.2 j)

theorem skip (m : ℕ) (w : Bits) :
    CNF.eval w (φ.mapVar (·+m))=CNF.eval (w.drop m) φ := by
  rw [←CNF.evalTotal_get_internal,TapeCuts.eval_shift,←CNF.evalTotal_get_internal]
  congr 1
  funext i
  simp [TapeCuts.skip,Assignment.get,List.getElem?_drop,Nat.add_comm]

theorem holds (tail : Bits) :
    CNF.eval (tape P x++tail) (board P φ)=true ↔
      (Valid x tail ∨ Assignment.get (tape P x++tail) (key p n)=true) ∧
      CNF.eval ((tape P x++tail).drop (key p n)) (Guard.out φ)=true := by
  rw [board,CNF.eval_append,Bool.and_eq_true,earlier,skip]
end IndexSAT.Switch

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.legal
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.enough
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.holds
