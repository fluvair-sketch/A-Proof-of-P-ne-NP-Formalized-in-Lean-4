import ThreeState
import AfterRestore

/-! # A closed relative loop without a stationary absolute reference

At three copies the majority is fixed. At four copies two words with
identical counts, from the same unanimous start, implement identity vs
simultaneous complement. The latter is a genuine return in the space of
relative measurements, not a pair of different SAT answers. -/
namespace MovingFrame
open Calibrate Relay MemoryQuotient

def alpha : G := ⟨0,1,2,by decide,by decide,by decide⟩
def beta  : G := ⟨1,0,2,by decide,by decide,by decide⟩
def gamma : G := ⟨1,2,3,by decide,by decide,by decide⟩
def delta : G := ⟨2,0,1,by decide,by decide,by decide⟩
def eta   : G := ⟨3,0,1,by decide,by decide,by decide⟩

def straight := [alpha,alpha,beta,delta,eta,gamma]
def round := [alpha,beta,gamma,alpha,delta,eta]

theorem balanced : straight.Perm round := by
  have h₁ : [alpha,beta,delta,eta,gamma].Perm [beta,alpha,delta,eta,gamma] :=
    List.Perm.swap _ _ _
  have h₂ : [alpha,delta,eta,gamma].Perm [gamma,alpha,delta,eta] :=
    List.perm_append_comm (l₁:=[alpha,delta,eta]) (l₂:=[gamma])
  exact List.Perm.cons alpha (h₁.trans (List.Perm.cons beta h₂))

theorem reset (b : Bool) : play (fun _ => b) straight = fun _ => b := by
  funext i
  rcases (by decide : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i with rfl|rfl|rfl|rfl <;>
    cases b <;> rfl

theorem all_flip (b : Bool) : play (fun _ => b) round = fun _ => !b := by
  funext i
  rcases (by decide : ∀ j : Fin 4, j=0 ∨ j=1 ∨ j=2 ∨ j=3) i with rfl|rfl|rfl|rfl <;>
    cases b <;> rfl

theorem two_laps (b : Bool) : play (fun _ => b) (round++round) = fun _ => b := by
  rw [Nesting.split,all_flip,all_flip];simp

theorem no_absolute (b : Bool) (f : V → Bool)
    (consistent : ∀ p, f (complement p) = !(f p)) :
    f (play (fun _ => b) round) ≠ f (fun _ => b) := by
  rw [all_flip]
  change f (complement (fun _ => b)) ≠ _
  rw [consistent];simp

theorem no_relative_difference (b : Bool) (i j : Fin 4) (w : List G) :
    Calibrate.read (play (fun _ => b) (straight++w)) i j =
    Calibrate.read (play (fun _ => b) (round++w)) i j := by
  rw [Nesting.split,Nesting.split,reset,all_flip]
  have e : rel (fun _ : Fin 4 => b) i = rel (fun _ => !b) i :=
    (relative_iff _ _ _).mpr (Or.inr rfl)
  have same := congrArg (fun p => w.foldl (fun x g => down x i g) p) e
  rw [track,track] at same
  exact congrFun same j

/-- Physical effect on all four full witness records, for any active
slot. In particular, at the center this is the old mate involution. -/
theorem lift (P : TwinSheet.Pairing) (e : Rectangle.Cell) (h : TwinSheet.showAt P e=true) :
    let z : Bank (Fin 4) := fun _ => P
    path e z straight = z ∧ path e z round = (fun _ => ReturnWords.dual e P) := by
  let z : Bank (Fin 4) := fun _ => P
  have ok : ready e z := fun _ => h
  have v : pages z = (fun _ => FourStroke.bit P) := rfl
  have test := project ok round
  rw [v,all_flip] at test
  refine ⟨ReturnWords.same_result ok (u:=straight) (v:=[]) (reset (FourStroke.bit P)),?_⟩
  funext i
  rcases ReturnWords.pair ok round i with l|r
  · have bad : FourStroke.bit (path e z round i) = !(FourStroke.bit P) := congrFun test i
    rw [l] at bad
    exact ((by decide : ∀ a : Bool, a ≠ !a) _ bad).elim
  · exact r
end MovingFrame
