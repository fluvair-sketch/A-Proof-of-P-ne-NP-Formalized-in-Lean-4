import WholeSpectrum

/-! The P board consists of a fixed instruction and a pair of
semantic columns. A row is rejected exactly when neither value of
one source variable extends to a solution. Ordinary P can read
every position. The output contains no old task suffix. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

open Elevator.Middle (taskAt state lost allow accepts mode size)
def N (z : W) := (col false z).length
def observed (z : W) (i : ℕ) (b : Bool) := Assignment.get (col b z) i=false
def clean (z : W) := ∀ i<N z, ∃ b, observed z i b
def known (z : W) (i : ℕ) (b : Bool) := asks z ∧ observed z i b
def dead := print [true] [true]

theorem scale (x : W) : N (compress x)=count x := by rw [N,parsed,shape]
theorem word_size (x : W) : (compress x).length=12+3*count x := by
  simp [compress,print,board,jobs,pair_length,Elevator.Middle.wire,shape]
  <;> omega

theorem no (t : x∉ThreeSAT.language) : compress x=dead := by
  have k (b) : column b x=[true] := by
    have n : ¬supported x 0 b := fun p => t ((solution x 0).mp ⟨_,p⟩)
    rw [column,count,dite_eq_right t]
    change [decide (¬supported x 0 b)]=[true]
    rw [decide_eq_true n]
  rw [compress,k,k];rfl

theorem entry (x : W) (i : ℕ) (b : Bool) (l : i<count x) :
    observed (compress x) i b ↔ supported x i b := by
  rw [observed,parsed,read _ _ l]
  simp

theorem viable (x : W) : clean (compress x) ↔ x∈ThreeSAT.language := by
  rw [clean,scale]
  constructor
  · intro v
    by_contra n
    have g : 0<count x := by rw [count,dite_eq_right n];decide
    obtain ⟨b,t⟩ := v 0 g
    exact n ((solution _ _).mp ⟨_,(entry _ _ _ g).mp t⟩)
  intro h i l
  obtain ⟨b,k⟩ := (solution x i).mpr h
  exact ⟨_,(entry _ _ _ l).mpr k⟩

theorem slot (z : W) (i : ℕ) : taskAt z i≠lost false ↔ ∃ b, observed z i b := by
  change (Assignment.get (col false z) i,Assignment.get (col true z) i)≠(true,true) ↔ _
  rw [Bool.exists_bool,observed,observed]
  cases Assignment.get (col false z) i <;> cases Assignment.get (col true z) i <;> decide

theorem task (u v : W) : asks (print u v) ↔ clean (print u v) := by
  let p := print u v
  obtain ⟨s,m,_,_⟩ := Elevator.Middle.parse (Elevator.Middle.one false) false u v
  have k : state p=Elevator.Middle.one false := s
  have h : mode p=false := m
  rw [Elevator.Middle.local_iff h]
  refine ⟨fun t i l => (slot p i).mp ?_,fun t => ⟨⟨false,by rw [k];rfl⟩,fun i l =>
    ⟨false,by rw [k];rfl,(slot p i).mpr (t _ l)⟩⟩⟩
  obtain ⟨b,q,v⟩ := t.2 i l
  change allow (state p) b=true at q
  rw [k] at q
  cases b
  · exact v
  exact (Bool.false_ne_true q).elim

theorem verdict (x : W) : asks (compress x) ↔ x∈ThreeSAT.language :=
  (task _ _).trans (viable x)

theorem zero (t : x∈ThreeSAT.language) :
    Chambers.vertex (Elevator.Middle.expand (compress x)) Chambers.zero := by
  have f := (viable _).mpr t
  have p : state (compress x)=Elevator.Middle.one false := Elevator.Middle.board_state _ _
  refine ⟨fun _ _ => rfl,?_⟩
  change CNF.eval [] (Elevator.Middle.expand (compress x))=true
  rw [Elevator.Middle.formula,p]
  exact ⟨rfl,fun i h => ⟨rfl,(slot _ _).mpr (f i h)⟩⟩

theorem recovers (x : W) (i : ℕ) (b : Bool) : known (compress x) i b ↔ supported x i b := by
  rw [known,verdict]
  by_cases g : i<count x
  · rw [entry _ _ _ g]
    exact and_iff_right_of_imp fun t => (solution _ _).mp ⟨_,t⟩
  have h : observed (compress x) i b := by
    rw [observed,parsed]
    exact Assignment.get_of_length_le (by rw [shape];omega)
  exact ⟨fun k => invisible k.1 i (le_of_not_gt g) b,
    fun t => ⟨(solution _ _).mp ⟨_,t⟩,h⟩⟩

theorem quotient (x y : W) : compress x=compress y ↔ same x y := by
  refine ⟨fun h i b => ?_,factors⟩
  rw [←recovers,←recovers,h]

theorem phase (x : W) : Spot.on (compress x) ↔ x∈ThreeSAT.language ∧ column false x∈SAT.language := by
  rw [Spot.on,Spot.data,parsed]
  exact ⟨fun t => ⟨(verdict _).mp ((NameSwap.yes _).mpr ⟨_,t.2.2⟩),t.1⟩,
    fun t => ⟨t.2,zero t.1⟩⟩
end
end KnotRoundTrip.Next.Overall
