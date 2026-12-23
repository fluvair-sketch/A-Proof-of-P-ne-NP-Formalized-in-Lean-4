import OriginAnchor
import OriginWiring

/-! Implement both projected queries on the same original input. The auxiliary address has the complementary tape tag. Its digits and the proposed auxiliary symbol use two constant pins. The head and symbol slices are literal subwords. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

open Bus (Inputs Has More Calc Reading)
variable {X : Type} {I : Inputs X} {C R : RawCircuit} {w : ℕ} {D : TMDesc}
abbrev Board (D : TMDesc) (w : ℕ) := Bus.panel D w
theorem constBits (u : ∀ b : Bool, Has I C (fun _ => b=true)) (s : Bits) :
    Wired I C s.length (fun _ => s) := by
  refine ⟨fun _ => rfl,fun i h => ?_⟩
  apply (u s[i]).change
  simp [line,h]
theorem head_input (t : C.TopologicallyWellFormed (width w)) :
    Wired (Board D w) C (5*w) (fun x => typedInvHeader D w x.t x.m) := by
  apply Wired.piece (off:=0) t _ (fun _ => head_size _) (by change 0+5*w≤width w;unfold width;omega)
  intro x
  refine ⟨[],(keepAddressBits w (x.a 0) ++ keepAddressBits w (x.a 1)) ++
    (initialValueBits (x.v 0) ++ initialValueBits (x.v 1)),?_,rfl⟩
  simp only [Board,Bus.panel,format,List.nil_append,List.append_assoc]

theorem addr_input (t : C.TopologicallyWellFormed (width w)) (i : Fin 2) :
    Wired (Board D w) C (w+1) (fun x => keepAddressBits w (x.a i)) := by
  fin_cases i
  · apply Wired.piece (off:=5*w) t _ (fun _ => address_size _)
      (by change 5*w+(w+1)≤width w; unfold width;omega)
    intro x
    refine ⟨typedInvHeader D w x.t x.m, keepAddressBits w (x.a 1) ++
      (initialValueBits (x.v 0) ++ initialValueBits (x.v 1)),?_,(head_size _).symm⟩
    simp only [Board,Bus.panel,format,List.append_assoc];rfl
  apply Wired.piece (off:=5*w+(w+1)) t _ (fun _ => address_size _)
    (by change 5*w+(w+1)+(w+1)≤width w;unfold width;omega)
  intro x
  refine ⟨typedInvHeader D w x.t x.m ++ keepAddressBits w (x.a 0),
    initialValueBits (x.v 0) ++ initialValueBits (x.v 1),?_,?_⟩
  · simp only [Board,Bus.panel,format,List.append_assoc];rfl
  rw [List.length_append,head_size,address_size]

theorem ink_input (t : C.TopologicallyWellFormed (width w)) (i : Fin 2) :
    Wired (Board D w) C 2 (fun x => initialValueBits (x.v i)) := by
  let f := fun x : Reading D w => typedInvHeader D w x.t x.m ++
    (keepAddressBits w (x.a 0) ++ keepAddressBits w (x.a 1))
  have g (x) : (f x).length=7*w+2 := by
    simp only [f,List.length_append,head_size,address_size];omega
  fin_cases i
  · apply Wired.piece (off:=7*w+2) t _ (fun _ => val_size _)
      (by change 7*w+2+2≤width w;unfold width;omega)
    intro x
    refine ⟨f x,initialValueBits (x.v 1),?_,(g x).symm⟩
    simp only [f,Board,Bus.panel,format,List.append_assoc] <;> rfl
  apply Wired.piece (off:=7*w+4) t _ (fun _ => val_size _)
    (by change 7*w+4+2≤width w;unfold width;omega)
  intro x
  refine ⟨f x ++ initialValueBits (x.v 0),[],?_,?_⟩
  · simp only [f,Board,Bus.panel,format,List.append_nil,List.append_assoc] <;> rfl
  rw [List.length_append,g,val_size]

def flipTag (a : Writable) : Bool := match a with | .work _ => true | .out _ => false
theorem tag (t : C.TopologicallyWellFormed (width w)) (i : Fin 2) :
    Calc (Board D w) C 1 (fun x => flipTag (x.a i)=true) := by
  apply ((addr_input (D:=D) t i).bits 0 (by omega)).calc.neg.adjust le_rfl
  intro x
  unfold line
  cases p : x.a i <;> simp [p,keepAddressBits,flipTag]

theorem mate_input (b : ℕ) (i : Fin 2)
    (u : ∀ r : Bool, Has (Board D w) C (fun _ => r=true))
    (e : Has (Board D w) C (fun x => flipTag (x.a i)=true)) :
    Wired (Board D w) C (w+1) (fun x => keepAddressBits w (mate b (x.a i))) := by
  have a : Wired (Board D w) C 1 (fun x => [flipTag (x.a i)]) := by
    refine ⟨fun _ => rfl,fun j k => ?_⟩
    rw [show j=0 by omega]
    exact e.change (by simp [line])
  have p := a.cat (constBits u (Nat.toBits w b))
  rw [Nat.length_toBits,Nat.add_comm 1] at p
  have y : (fun x : Reading D w => keepAddressBits w (mate b (x.a i))) =
      (fun x => [flipTag (x.a i)] ++ Nat.toBits w b) := by
    funext x; cases x.a i <;> rfl
  rw [y]
  exact p

theorem install (i : Fin 2) :
    ∃ C, More (Board D w) [] C 3 ∧
      ∀ b : ℕ, ∀ l : Γ, Wired (Board D w) C (width w) (star b i l) := by
  let I := Board D w
  obtain ⟨A,u,h⟩ := (Bus.constant I [] (false=true)).make (Bus.initial I)
  obtain ⟨B,v,g⟩ := (Bus.constant I A (true=true)).make u.top
  obtain ⟨C,y,z⟩ := (tag (D:=D) (w:=w) v.top i).make v.top
  have both (r : Bool) : Has I C (fun _ => r=true) := by
    cases r
    · exact y.keep (v.keep h)
    exact y.keep g
  refine ⟨C,(u.trans v).trans y,fun b l => ?_⟩
  have q := constBits both (initialValueBits l)
  rw [val_size] at q
  have j := (head_input (D:=D) (w:=w) y.top).cat
    ((addr_input y.top i).cat (mate_input b i both z))
  have r := j.cat ((ink_input y.top i).cat q)
  rw [show 5*w+(w+1+(w+1))+(2+2)=width w by unfold width;omega] at r
  unfold star
  simp only [format]
  exact r

end
end CoastlineQ.Own.Origin
