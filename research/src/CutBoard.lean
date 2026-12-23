import MiddleBlind
import MiddleGap
import Mathlib.Data.Fintype.Pi

/-!
Moving vertical defects on a totally readable P board. The same
payload can be supplied directly or as the public jobs field of
the NP-complete original. No decision bit or distinguished bad
position is put on the input tape.
-/
namespace Elevator.Horizontal
open Complexity
open Middle (State both jobs wire question request asks shared board)
open scoped Classical
noncomputable section

abbrev Bits := List Bool
abbrev Data (n : ℕ) := Fin n → Bool
variable {n : ℕ}

def pack (u : Data n) := List.ofFn fun j : Fin (2*n) =>
  u ⟨j.val/2,by omega⟩ ^^ decide (j.val%2=1)
def lcol (u : Data n) := pack u ++ List.replicate (2*n) false
def rcol (v : Data n) := (pack v).map Bool.not ++ List.replicate (2*n) true
def slot (u v : Data n) (j : ℕ) := request (lcol u) (rcol v) j
def boardAt (u v : Data n) := question both true (lcol u) (rcol v)
def originalAt (u v : Data n) :=
  pair (Middle.originalBoard false) (jobs true (lcol u) (rcol v))
def gap : Language := Middle.languageᶜ

theorem pack_length (u : Data n) : (pack u).length=2*n := List.length_ofFn
theorem len_left (u : Data n) : (lcol u).length=4*n := by
  rw [lcol,List.length_append,pack_length,List.length_replicate];omega
theorem len_right (v : Data n) : (rcol v).length=4*n := by
  rw [rcol,List.length_append,List.length_map,pack_length,List.length_replicate];omega

theorem data_at (u v : Data n) (j : ℕ) (lt : j<2*n) :
    slot u v j = ((pack u)[j]'(by rw [pack_length];omega),
      !((pack v)[j]'(by rw [pack_length];omega))) := by
  have a : j<(pack u).length := by rw [pack_length];omega
  have b : j<((pack v).map Bool.not).length := by rw [List.length_map,pack_length];omega
  rw [slot,request,Middle.read,Middle.read,lcol,rcol,List.getElem?_append_left a,
    List.getElem?_append_left b,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,
    List.getElem_map]
  rfl

theorem left_at (u : Data n) (i : Fin n) :
    (pack u)[2*i.val]'(by rw [pack_length];omega)=u i := by
  have e : (⟨2*i.val/2,by omega⟩ : Fin n)=i := Fin.ext (by simp only;omega)
  simp only [pack,List.getElem_ofFn,e,show 2*i.val%2=0 by omega]
  simp
theorem right_at (u : Data n) (i : Fin n) :
    (pack u)[2*i.val+1]'(by rw [pack_length];omega)=(!u i) := by
  have e : (⟨(2*i.val+1)/2,by omega⟩ : Fin n)=i := Fin.ext (by simp only;omega)
  simp only [pack,List.getElem_ofFn,e,show (2*i.val+1)%2=1 by omega]
  simp

theorem rows (u v : Data n) (i : Fin n) :
    slot u v (2*i.val)=(u i,!v i) ∧ slot u v (2*i.val+1)=(!u i,v i) := by
  rw [data_at _ _ _ (by omega),data_at _ _ _ (by omega),left_at,left_at,right_at,right_at,Bool.not_not]
  exact ⟨rfl,rfl⟩

theorem late (u v : Data n) (j : ℕ) (lo : 2*n≤j) (hi : j<4*n) :
    slot u v j=(false,true) := by
  have a : (pack u).length≤j := by rw [pack_length];omega
  have b : ((pack v).map Bool.not).length≤j := by rw [List.length_map,pack_length];omega
  rw [slot,request,Middle.read,Middle.read,lcol,rcol,List.getElem?_append_right a,
    List.getElem?_append_right b,List.length_map,pack_length,pack_length]
  simp [show j-2*n<2*n by omega]

/-- A changed bit creates one conflict, in one of the two rows,
for EACH fixed common direction. Its identity depends on that choice. -/
theorem moving (u v : Data n) (i : Fin n) (b : Bool) :
    ((slot u v (2*i.val)=Middle.lost b ∨ slot u v (2*i.val+1)=Middle.lost b) ↔ u i≠v i) ∧
    ¬(slot u v (2*i.val)=Middle.lost b ∧ slot u v (2*i.val+1)=Middle.lost b) := by
  rw [(rows u v i).1,(rows u v i).2]
  cases u i <;> cases v i <;> cases b <;> decide

theorem each_row (u v : Data n) :
    asks (question both false (lcol u) (rcol v)) :=
  (Middle.per_row _ _ _).mpr ⟨⟨false,rfl⟩,fun _ _ => Middle.free _⟩

theorem iff_equal (u v : Data n) : boardAt u v∈Middle.language ↔ u=v := by
  change asks (question _ _ _ _) ↔ _
  rw [shared,len_left]
  constructor
  · rintro ⟨b,_,ok⟩
    funext i
    by_contra ne
    rcases (moving u v i b).1.mpr ne with e|e
    · exact ok _ (by omega : 2*i.val<4*n) e
    · exact ok _ (by omega : 2*i.val+1<4*n) e
  · rintro rfl
    refine ⟨false,rfl,fun i hi => ?_⟩
    change slot u u i≠_
    by_cases h : i<2*n
    · rw [data_at _ _ _ h]
      exact (by decide : ∀ b : Bool, (b,!b)≠Middle.lost false) _
    · rw [late _ _ _ (by omega) hi];decide

theorem same_instance (u v : Data n) :
    Middle.compress (originalAt u v)=boardAt u v ∧
    (originalAt u v∈Middle.original ↔ u=v) ∧
    ((Middle.expand (boardAt u v)).encode∈SAT.ThreeSAT.language ↔ u=v) := by
  have e : Middle.compress (originalAt u v)=boardAt u v := by
    rw [originalAt,Middle.no_reread,Middle.image];rfl
  refine ⟨e,?_,(Middle.answer _).trans (iff_equal u v)⟩
  rw [Middle.original_eq,(Middle.same_question _).2.1,e,iff_equal]

theorem live_reverse (u v : Data n) (i : Fin n) (b : Bool) (diff : u i≠v i) :
    ∃ j, (j=2*i.val ∨ j=2*i.val+1) ∧
      (Middle.right both (slot u v j)).encode∈SAT.ThreeSAT.language ∧
      ∀ r, Middle.acceptsRight both (slot u v j) r →
        Middle.phase r=(!b) ∧ ¬∃ z, Middle.matchPlate [b] r z := by
  have p : Middle.acceptsLeft both [b] := Middle.lwrite (by cases b <;> rfl)
  have a := (Middle.independent_vs_joined p).2.2.2
  rcases (moving u v i b).1.mpr diff with e|e
  · refine ⟨_,Or.inl rfl,?_⟩;rw [e];exact a
  · refine ⟨_,Or.inr rfl,?_⟩;rw [e];exact a

end
end Elevator.Horizontal
#print axioms Elevator.Horizontal.moving
#print axioms Elevator.Horizontal.same_instance
#print axioms Elevator.Horizontal.live_reverse
