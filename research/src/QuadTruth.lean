import QuadRail

/-! The direction flags are both enabled. Every row may have its
own witness, including rows where the projected zero cannot pass. -/
namespace KnotRoundTrip.Next.Columns
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open KnotRoundTrip.Next.Dense (Vec)
open scoped Classical
noncomputable section
variable {n : ℕ}

theorem flexible (l r : W) : asks (question both false l r) :=
  (per_row _ _ _).mpr ⟨⟨false,rfl⟩,fun _ _ => free _⟩

theorem zero_test (l r : W) : question both false l r∈Spot.validZero ↔ pass l r := by
  let z := question both false l r
  change Chambers.vertex (expand z) Chambers.zero ↔ pass l r
  have e : Chambers.vertex (expand z) Chambers.zero ↔ CNF.eval [] (expand z)=true :=
    ⟨fun h => h.2,fun h => ⟨fun _ _ => rfl,h⟩⟩
  have p := parse both false l r
  rw [e,formula,show state z=both from p.1,show size z=l.length from p.2.2.1,
    and_iff_right (by rfl)]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [show taskAt z i=(read l i,read r i) from p.2.2.2 i]
  change (true=true ∧ (read l i,read r i)≠(true,true)) ↔ _
  simp

theorem free_code (l : W) : l.flatMap letter∈SAT.language := by
  have e : l.flatMap letter=CNF.encode (l.map row) := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.flatMap_cons,List.map_cons,ih]
      exact (CNF.encode_append [row b] _).symm
  refine ⟨_,e,[],List.all_eq_true.mpr ?_⟩
  intro c t
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp t;rfl

theorem no_promise (u v : Vec n) : Spot.data (whole u v)∈SAT.language := by
  have h : Spot.data (whole u v)=first u := by
    simp [Spot.data,whole,question,board,jobs,col]
  rw [h,first,left,middle,←List.flatMap_append]
  exact free_code _

theorem full (s : Bool) (u v : Vec n) :
    asks (whole u v) ∧ (whole u v∈Spot.validZero ↔ u=v) ∧
    (whole u v∈Spot.problem s ↔ u=v) ∧
    (Spot.exceptional s (whole u v) 0 ↔ u=v) := by
  have zero : whole u v∈Spot.validZero ↔ u=v := (zero_test _ _).trans (compare _ _)
  refine ⟨flexible _ _,zero,?_,?_⟩
  · rw [Spot.problem_exact,and_iff_right (no_promise _ _),zero]
  rw [Spot.identified,and_iff_right rfl,Spot.on,and_iff_right (no_promise _ _)]
  exact zero

def N (n : ℕ) := 84*n+12
def west (u : Vec n) := Dense.head ++ doubleBits (left u)
def wall (n : ℕ) := doubleBits (middle n) ++ [false,true]

theorem pieces (u v : Vec n) :
    whole u v=west u ++ (wall n ++ second v) := by
  have h (x : W) : delimit x=doubleBits x++[false,true] := by simp [delimit,doubleBits]
  have d (x y : W) : doubleBits (x++y)=doubleBits x++doubleBits y := by
    simp only [doubleBits,List.flatMap_append]
  simp only [whole,question,board,jobs,pair,h,west,wall,Dense.head,first,d,List.append_assoc]

theorem length (u v : Vec n) : (whole u v).length=N n := by
  simp only [whole,question,board,jobs,pair_length,(lengths u v).2.2.2.1,
    (lengths u v).2.2.2.2,wire,List.length_cons,List.length_nil,N]
  omega

def instanceFor (L : Language) (n : ℕ)
    (h : ∀ u v : Vec n, whole u v∈L ↔ u=v) :
    Dense.Printed (Lᶜ) (Vec n) (N n) (28*n+2) where
  input := whole
  left := west
  gap := wall n
  right := second
  first := 10+2*(14*n)
  same := fun u => by rw [west,List.length_append,Dense.header,doubleBits_length,(lengths u u).1]
  space := by
    let u : Vec n := fun _ => false
    rw [wall,List.length_append,doubleBits_length,(lengths u u).2.2.1,
      List.length_cons,List.length_cons,List.length_nil];omega
  concat := pieces
  length := length
  truth := fun u v => not_congr (h u v)

end
end KnotRoundTrip.Next.Columns
