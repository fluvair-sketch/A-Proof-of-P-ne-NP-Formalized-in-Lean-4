import RingDemo

/-!
A small direct realization of the reverse predicate for both
demonstration inputs. It has the same live and dead labelled keys
as the general uniform compiler. We do not identify its bit string
with the general Cook–Levin output.
-/
namespace Elevator.Circuit.Demo
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

def chip (c : Bool) : CNF :=
  [[⟨false,0⟩,⟨true,1⟩,⟨true,2⟩],
   [⟨true,0⟩,⟨false,1⟩,⟨false,2⟩],
   [⟨false,0⟩,⟨false,4⟩,⟨true,10⟩],
   [⟨false,10⟩,⟨false,6⟩,⟨c,6⟩]]
def output (c : Bool) := Static.pack (chip c) 10
def port (a : Port) (b : Bool) (z : Port) := key (address a) b z
def truth (c : Bool) (a : Port) (b : Bool) (z : Port) :=
  (b=false ∨ c=true ∨ a≠(true,true)) ∧ z≠Middle.lost b
def judge (c : Bool) (a : Port) (b : Bool) (z : Port) (t : Bool) :=
  ((b==false || z.1 || z.2) && (b || !z.1 || !z.2) &&
   (!b || !a.1 || t) && (!t || !a.2 || a.2==c))

theorem elementary (c : Bool) (a : Port) (b : Bool) (z : Port) :
    (∃ t : Bool, judge c a b z t=true) ↔ truth c a b z := by
  simp only [Bool.exists_bool,truth]
  revert a z b c
  decide

theorem key_bits (a : Port) (b : Bool) (z : Port) :
    port a b z=[b,z.1,z.2,false,a.1,a.1,a.2,a.2,false,true] := rfl
theorem size (a : Port) (b : Bool) (z : Port) : (port a b z).length=10 := by rw [key_bits];rfl
theorem chip_room (c : Bool) : 10 ≤ (chip c).encode.length := by
  simp only [chip,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length]
  decide

theorem evaluate (c : Bool) (a : Port) (b : Bool) (z : Port) (α : TotalAssignment)
    (f : TapeCuts.fits (port a b z) α) :
    CNF.evalTotal α (chip c)=judge c a b z (α 10) := by
  have s := size a b z
  have p : α 0=b := by rw [f 0 (by omega),TapeCuts.value,key_bits];rfl
  have l : α 1=z.1 := by rw [f 1 (by omega),TapeCuts.value,key_bits];rfl
  have r : α 2=z.2 := by rw [f 2 (by omega),TapeCuts.value,key_bits];rfl
  have x : α 4=a.1 := by rw [f 4 (by omega),TapeCuts.value,key_bits];rfl
  have y : α 6=a.2 := by rw [f 6 (by omega),TapeCuts.value,key_bits];rfl
  simp only [chip,CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,
    List.any_nil,Lit.evalTotal,p,l,r,x,y,judge]
  generalize α 10 = t
  revert t
  rcases a with ⟨i,j⟩; rcases z with ⟨u,v⟩
  clear f s p l r x y
  revert i j u v b c
  decide

theorem formula (c : Bool) (a : Port) (b : Bool) (z : Port) :
    Stars.live (output c) (port a b z) ↔ truth c a b z := by
  rw [output,Stars.support _ _ (chip_room c) _ (size a b z),← elementary]
  constructor
  · rintro ⟨α,f,v⟩
    exact ⟨α 10,(evaluate c a b z α f).symm.trans v⟩
  · rintro ⟨t,h⟩
    let α := fun j => if j=10 then t else TapeCuts.value (port a b z) j
    have p : TapeCuts.fits (port a b z) α := by
      intro i lt
      rw [size] at lt
      exact ite_eq_right (show i≠10 by omega)
    exact ⟨α,p,(evaluate c a b z α p).trans h⟩

theorem real (c : Bool) :
    Shores.linked (output c) ∧ (Static.formula (chip c) 10).Is3CNF := by
  refine ⟨?_,Static.three _ _⟩
  intro a v
  have e := (Stars.fixed_length (chip c) 10 a).mp v
  have t := Cut.read_cut (chip c) 10 (chip_room c) (by decide) a e
    SecondExchange.odd_k15 SecondExchange.odd_k15
  unfold output
  rw [Static.base_pack]
  exact ⟨(Static.valid_iff _ _ (chip_room _) (by decide) a).mpr e,
    ((Static.full _ _ (chip_room _) (by decide)).1 a e).2.2.1,
    Cut.address _ _ (chip_room _) a e,t.2.2.2.2.2.1⟩

theorem same_support {G : W → W} (g : Compile G)
    (c : Bool) (a : Port) (b : Bool) (z : Port) :
    Stars.live (output c) (port a b z) ↔ Stars.live (G (board c)) (port a b z) := by
  rw [formula,port,physical g (valid c a),truth]
  apply and_congr_left
  intro _
  cases b
  · exact iff_of_true (Or.inl rfl) (base_seen (valid c a))
  · have e : twoSides (board c) (address a) ↔ seen (board c) (address a) true := by
      refine ⟨fun h => h true,fun h u => ?_⟩
      cases u
      · exact base_seen (valid c a)
      · exact h
    rw [← e,(table c a).2.1]
    simp

theorem same_escape {G : W → W} (g : Compile G)
    (c : Bool) (a : Port) (b : Bool) (z : Port) :
    Thread.escapes (output c) Thread.flip (port a b z) ↔
      Thread.escapes (G (board c)) Thread.flip (port a b z) := by
  have p : Thread.flip (port a b z)=port a (!b) z := rfl
  rw [Thread.escapes,Thread.escapes,p,same_support g,same_support g]

end
end Elevator.Circuit.Demo
#print axioms Elevator.Circuit.Demo.formula
#print axioms Elevator.Circuit.Demo.real
#print axioms Elevator.Circuit.Demo.same_escape
