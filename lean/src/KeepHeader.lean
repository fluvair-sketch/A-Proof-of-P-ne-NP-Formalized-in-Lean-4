import KeepClock
import PickIssue

/-! A literal canonical row printer for a pair of solutions.
The bit order starts at the original KEEP tag 01. -/
namespace KnotRoundTrip.Next.Shore.Paired
open Complexity Complexity.SAT Complexity.TM
open Coast.Native (decodeTrialBits trialBitLength deadline N wires consistentB_correct)
open Pick (desc arity splice tag date later right timeWord testRow node instant)
open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {n w t i j m : ℕ} {x y z r s c : Bits} {φ ψ : CNF}
  {a : TotalAssignment} {b : Bool} {p q : Space}

open Coast.Native (initialAddr closureOldAddressed closureOldSymbol readNatField rowIndex)
def ones : Bits := [false,true,false,true,false,true,false,true]
def word (w k : ℕ) (r : Bits) := Nat.toBits w k ++ r
def payload (w : ℕ) (b : Bool) := b :: word w 1 ((!b) :: word w 1 ones)
def shell (w : ℕ) (b : Bool) :=
  false :: true :: word w 0 (word w 2 (word w 1 (word w 1 (word w 1 (payload w b)))))

theorem length (w : ℕ) (b : Bool) : (shell w b).length=trialBitLength 2 w := by
  simp [shell,word,payload,ones,Nat.length_toBits,trialBitLength];omega
theorem skip (w k : ℕ) (r : Bits) : (word w k r).drop w=r :=
  List.drop_left' (Nat.length_toBits _ _)
theorem front (r : Bits) {k : ℕ} (u : k<2^w) :
    Nat.fromBits ((word w k r).take w)=k := by
  rw [word,List.take_left' (Nat.length_toBits _ _),Nat.fromBits_toBits u]
theorem fields (w : ℕ) (b : Bool) (g : 2<2^w) :
    readNatField (shell w b) 2 w=0 ∧ readNatField (shell w b) (2+w) w=2 ∧
    readNatField (shell w b) (2+2*w) w=1 ∧ readNatField (shell w b) (2+3*w) w=1 ∧
    readNatField (shell w b) (2+4*w) w=1 ∧
    (shell w b).drop (2+5*w)=payload w b := by
  have h : 1<2^w := by omega
  have x0 : (shell w b).drop (2)=word w 0 (word w 2 (word w 1 (word w 1 (word w 1 (payload w b))))) := by
    rfl
  have x1 : (shell w b).drop (2+w)=word w 2 (word w 1 (word w 1 (word w 1 (payload w b)))) := by
    rw [←List.drop_drop,x0,skip]
  have x2 : (shell w b).drop (2+2*w)=word w 1 (word w 1 (word w 1 (payload w b))) := by
    rw [show 2+2*w=(2+w)+w by omega,←List.drop_drop,x1,skip]
  have x3 : (shell w b).drop (2+3*w)=word w 1 (word w 1 (payload w b)) := by
    rw [show 2+3*w=(2+2*w)+w by omega,←List.drop_drop,x2,skip]
  have x4 : (shell w b).drop (2+4*w)=word w 1 (payload w b) := by
    rw [show 2+4*w=(2+3*w)+w by omega,←List.drop_drop,x3,skip]
  have x5 : (shell w b).drop (2+5*w)=payload w b := by
    rw [show 2+5*w=(2+4*w)+w by omega,←List.drop_drop,x4,skip]
  unfold readNatField
  rw [x0,x1,x2,x3,x4]
  exact ⟨front _ (Nat.two_pow_pos _),front _ g,front _ h,front _ h,front _ h,x5⟩

theorem shift (h : r.drop j=b :: word w 1 y) (p : 1<2^w) :
    r[j]?.getD false=b ∧ readNatField r (j+1) w=1 ∧ r.drop (j+(w+1))=y := by
  have c := congrArg (fun x : Bits => x[0]?) h
  simp only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] at c
  refine ⟨by rw [c];rfl,?_,?_⟩
  · rw [readNatField,←List.drop_drop,h,List.drop_succ_cons,List.drop_zero,front _ p]
  rw [←List.drop_drop,h,List.drop_succ_cons,skip]
theorem addressed (w : ℕ) (b : Bool) (g : 2<2^w) :
    let r := shell w b
    initialAddr (k:=2) w r 0=(if b then .out 1 else .work 1) ∧
    initialAddr (k:=2) w r 1=(if !b then .out 1 else .work 1) ∧
    closureOldAddressed (k:=2) w r=Blend.ink := by
  have t : 1<2^w := by omega
  have l := (fields w b g).2.2.2.2.2
  obtain ⟨i,u,q⟩ := shift (b:=b) (y:=(!b) :: word w 1 ones) l t
  obtain ⟨j,v,k⟩ := shift (b:=!b) (y:=ones) q t
  refine ⟨?_,?_,?_⟩
  · simp only [initialAddr,Fin.val_zero,zero_mul,add_zero,i,u]
  · simp only [initialAddr,Fin.val_one,one_mul,j,v]
  funext a
  unfold closureOldAddressed closureOldSymbol readNatField
  rw [show 2+5*w+2*(w+1)=2+5*w+(w+1)+(w+1) by omega,←List.drop_drop,k]
  rcases a with c|c
  · fin_cases c <;> rfl
  cases c <;> rfl

end
end KnotRoundTrip.Next.Shore.Paired
