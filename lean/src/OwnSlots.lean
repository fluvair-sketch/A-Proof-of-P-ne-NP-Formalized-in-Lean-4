import OwnFieldsRaw

/-! The tag is not discarded when an address is decoded. Initial
symbol equality is an ordinary two-input gate with polarity. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

variable {D : TMDesc} {w n : ℕ} {C : RawCircuit}

def isOut : Writable → Bool
  | .work _ => false
  | .out _ => true

def offset (w : ℕ) (i : Fin 2) := if i=0 then 5*w else 6*w+1

theorem place (D : TMDesc) (w : ℕ) (i : Fin 2) :
    Block (panel D w) (offset w i)
      (fun x => isOut (x.a i) :: Nat.toBits w (index (x.a i))) := by
  intro x
  dsimp only
  rw [show isOut (x.a i) :: Nat.toBits w (index (x.a i))=keepAddressBits w (x.a i) by
    cases x.a i <;> rfl]
  let h := typedInvHeader D w x.t x.m
  let a := initialValueBits (x.v 0) ++ initialValueBits (x.v 1)
  fin_cases i
  · exact ⟨h,keepAddressBits w (x.a 1) ++ a,
      by simp only [panel,format,h,a,List.append_assoc];rfl,(head_size x.m).symm⟩
  refine ⟨h++keepAddressBits w (x.a 0),a,?_,?_⟩
  · simp only [panel,format,h,a,List.append_assoc];rfl
  change 6*w+1=(h++keepAddressBits w (x.a 0)).length
  rw [List.length_append,address_size,show h.length=5*w from head_size x.m]
  omega

theorem number (i : Fin 2) (top : C.TopologicallyWellFormed (width w)) :
    Field (panel D w) C w (addrNo D w i) := by
  have size : offset w i+1+w≤(panel D w).w := by
    change _≤width w;unfold width offset;split <;> omega
  apply raw (off:=offset w i+1) top _ size
  · intro x
    have l := x.bound.2.2.2.2 i
    have p := Nat.two_pow_pos w
    unfold addrNo
    cases h : x.a i <;> rw [h] at l <;> simp only [addressAtMost] at l <;>
      rw [index] <;> omega
  intro x
  obtain ⟨p,s,r,k⟩ := place D w i x
  exact ⟨p++[isOut (x.a i)],s,by simp [r,List.append_assoc,addrNo],by simp [k]⟩

theorem side (i : Fin 2) (top : C.TopologicallyWellFormed (width w)) :
    Has (panel D w) C (fun x => isOut (x.a i)=true) := by
  apply slice (i:=0) top (place _ _ i)
  · change _<width w;unfold width offset;split <;> omega
  simp

theorem location (i : Fin 2) (top : C.TopologicallyWellFormed (width w))
    (bank : Bank (panel D w) C n (addrNo D w i)) (a : Writable) (b : index a≤n) :
    Calc (panel D w) C 2 (fun x => x.a i=a) := by
  apply ((choose (side (D:=D) i top) (isOut a)).and (bank _ b).calc).adjust le_rfl
  intro x
  unfold addrNo
  cases x.a i <;> cases a <;> simp [isOut,index]

def letterPos (w : ℕ) (i : Fin 2) := if i=0 then 7*w+2 else 7*w+4

theorem ink_at (D : TMDesc) (w : ℕ) (i : Fin 2) :
    Block (panel D w) (letterPos w i) (fun x => initialValueBits (x.v i)) := by
  intro x
  let p := typedInvHeader D w x.t x.m ++
    (keepAddressBits w (x.a 0) ++ keepAddressBits w (x.a 1))
  have l : p.length=7*w+2 := by
    simp only [p,List.length_append,head_size,address_size];omega
  fin_cases i
  · exact ⟨p,initialValueBits (x.v 1),by simp only [panel,format,p,List.append_assoc];rfl,l.symm⟩
  refine ⟨p++initialValueBits (x.v 0),[],?_,?_⟩
  · simp only [panel,format,p,List.append_nil,List.append_assoc];rfl
  change 7*w+4=(p++initialValueBits (x.v 0)).length
  rw [List.length_append,val_size,l]

def yesBit (g : Γ) (r : ℕ) := (initialValueBits g)[r]?=some true

theorem letter (i : Fin 2) (top : C.TopologicallyWellFormed (width w)) (l : Γ) :
    Calc (panel D w) C 1 (fun x => x.v i=l) := by
  have test (j : ℕ) (b : j<2) : Has (panel D w) C (fun x => yesBit (x.v i) j) := by
    apply slice (i:=j) top (ink_at _ _ i)
    · change _<width w;unfold width letterPos;split <;> omega
    intro x
    have cases_j : j=0 ∨ j=1 := by omega
    rcases cases_j with rfl|rfl <;> cases x.v i <;> simp [yesBit,initialValueBits]
  refine (test 0 (by decide)).calc.pair (test 1 (by decide)).calc .and
    (!decide (yesBit l 0)) (!decide (yesBit l 1)) ?_
  intro x
  cases l <;> cases x.v i <;> simp [yesBit,initialValueBits,RawGate.eval]

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.location
#print axioms CoastlineQ.Own.Bus.letter
