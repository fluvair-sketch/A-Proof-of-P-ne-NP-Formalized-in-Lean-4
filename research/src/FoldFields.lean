import WholeResult

/-! Coordinates of the two actual fully re-compressible 3-CNFs.
The two widths agree and the spare variable lives strictly before
the formal end of the assignment word. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}

def offset (z : W) (j : ℕ) := j+N z
def L (z : W) := width (form false z)
def top (z : W) := join z (Overall.best z) Expand.full
def high (z : W) (a : TotalAssignment) := a (N z)=true ∧ a (offset z 1)=true ∧ a (offset z 2)=true
def trigger (z : W) := clean z ∧ Elevator.Middle.col false z∈SAT.language

theorem length (d : Bool) (z : W) : (emit d z).length=(emit false z).length := by
  simp only [emit,form,Expand.piece,CNF.encode_append,List.length_append,CNF.mapVar,
    List.map_append,Square.header,List.map_cons,List.map_nil,CNF.length_encode,List.foldr_cons,
    List.foldr_nil,Clause.length_encode,Clause.mapVar,Lit.mapVar,Lit.encodeRaw_length]

theorem aligned (d : Bool) (z : W) : width (form d z)=L z := congrArg (·+1) (length d z)
theorem room (z : W) : 5+N z<L z := by
  let c : Clause := [Lit.pos 3,Lit.pos 4,Lit.pos 4]
  have e : c∈Expand.piece false z :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h : Clause.mapVar (·+N z) c∈form false z := List.mem_append_right _
    (List.mem_append_left _ (List.mem_map.mpr ⟨_,e,rfl⟩))
  have r : (Clause.mapVar (·+N z) c).encode.length≤(emit false z).length := by
    obtain ⟨s,t,v⟩ := List.append_of_mem h
    rw [emit,v,CNF.encode_append,CNF.encode_cons,List.length_append,List.length_append,List.length_append]
    omega
  simp only [c,Clause.length_encode,Clause.mapVar,List.map_cons,List.map_nil,List.foldr_cons,
    List.foldr_nil,Lit.encodeRaw_length,Lit.mapVar,Lit.pos] at r
  change 5+N z<(emit false z).length+1
  omega

theorem exactly (d : Bool) (z : W) (a : TotalAssignment) :
    vertex (form d z) a ↔ (∀ i, L z≤ i → a i=false) ∧ Expand.solution d z a := by
  rw [vertex,aligned,Expand.iff_solution]
theorem first (z : W) (a : TotalAssignment) : inside z a 0=a (N z) := by
  simp [inside,TapeCuts.skip]
theorem later (z : W) (a : TotalAssignment) (i : ℕ) : inside z a i=a (i+N z) := rfl
theorem at_prefix (z : W) (l : i<N z) : top z i= Overall.best z i := ite_eq_left l
theorem at_level (z : W) (i : ℕ) : top z (i+N z)=decide (i≠2) := Expand.joins _ _ _ _
theorem outside (h : N z≤ i) (e : i≠2+N z) : top z i=true := by
  have m := at_level z (i-N z)
  rw [Nat.sub_add_cancel h,decide_eq_true (by omega : i-N z≠2)] at m
  exact m
theorem top_fails (z : W) : top z (2+N z)=false := at_level _ _

theorem activated (g : Expand.solution d z a) (t : high z a) :
    d=true ∧ trigger z ∧ ∀ i<N z, a i= Overall.best z i := by
  have r : inside z a 0=true := (first _ _).trans t.1
  have y : inside z a 1=true := t.2.1
  have h : inside z a 2=true := t.2.2
  have s := g.2.1.2.1 y
  exact ⟨(g.2.1.1.2 h y).symm.trans r,⟨possible g.1,
    (Expand.problem z).mp (Expand.honest g.2.1.2.2.2 s h)⟩,g.2.2 h s⟩

theorem start (x : W) : trigger (compress x) ↔ Spot.on (compress x) := by
  rw [trigger,viable,parsed,phase]
theorem special (w : W) : trigger (fixed w) ↔ w∈SAT.language := by
  rw [←hit,start,hit,clear]
end
end KnotRoundTrip.Next.Overall.Fold
