import FourthBall
import FourthPrint

/-! Every supported triple has an actual finite positive witness among the four bounded sets of changes. This is purely a result about the incoming gate and pins, not a solution of the forced fourth question. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Scope (Request satisfied)
def fits (z : W) (r : Request) :=
  r.1.1<(text z).length+1 ∧ r.2.1.1<(text z).length+1 ∧ r.2.2.1<(text z).length+1
def extension (z : W) (r : Request) := ∃ a, ok z a ∧ satisfied a r
def real (z : W) (r : Request) (w : W) :=
  ThreeSAT.Witness (text z) w ∧ satisfied (Assignment.get w) r
def test (z : W) (r : Request) :=
  ∃ c d, nearby (real z r) 30 (Scope.save (text z) (blank c d))

variable {r : Request}
theorem represents (z : W) : Scope.source (text z)=board z :=
  Scope.decoded_input (typed z)
theorem full (z : W) (a : TotalAssignment) :
    ThreeSAT.Witness (text z) (Scope.save (text z) a) ↔ ok z a := by
  rw [Scope.passes,represents,actual]
theorem decode (g : ThreeSAT.Witness (text z) w) : ok z (Assignment.get w) := by
  have p := ((Scope.ticket _ _).mp g).2
  rwa [represents,actual] at p
theorem supported (d : fits z r) :
    extension z r ↔ ∃ w, real z r w := by
  constructor
  · rintro ⟨a,p,u⟩
    refine ⟨_,(full z a).mpr p,?_⟩
    rwa [satisfied,Scope.stored _ _ d.1,Scope.stored _ _ d.2.1,Scope.stored _ _ d.2.2]
  rintro ⟨w,t,v⟩;exact ⟨_,decode t,v⟩
theorem covering (d : fits z r) : extension z r ↔ test z r := by
  constructor
  · rintro ⟨a,p,v⟩
    let S : SetOfPins := {r.1.1,r.2.1.1,r.2.2.1}
    have q : S.card≤3 := Finset.card_le_three
    obtain ⟨b,c,f,h,_,j,e⟩ := few q p
    refine ⟨c,f,can (S:=region z S) (Scope.save (text z) b) ⟨(full z b).mpr h,?_⟩
      (by simp only [Scope.save,Assignment.ofFn_length]) (small _ q) ?_⟩
    · simp only [satisfied,Scope.stored _ _ d.1,Scope.stored _ _ d.2.1,Scope.stored _ _ d.2.2,
        j r.1.1 (by simp [S]),j r.2.1.1 (by simp [S]),j r.2.2.1 (by simp [S])]
      exact v
    intro i l u
    have t : i<(text z).length+1 := by simpa only [Scope.save,Assignment.ofFn_length] using l
    rw [Scope.stored _ _ t,Scope.stored _ _ t,e _ u]
  rintro ⟨c,f,h⟩
  exact (supported d).mpr (exists_entry h)

end
end KnotRoundTrip.Next.Fourth
