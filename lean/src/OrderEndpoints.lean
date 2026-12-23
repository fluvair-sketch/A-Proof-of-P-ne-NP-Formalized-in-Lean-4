import OrderSection

/-! Fix the endpoint states themselves. A starts at a legal section
word 01 (zero-padded in the actual section), B at 11, and both end
at their shared highest witness 111. These are Boolean vertices in
the full printed widths. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (vertex zero width)
open Chambers.Geo (Space cube draw)
open scoped Classical
noncomputable section

def base (d : Bool) : Space := draw (Assignment.get [d,true])
def peakPoint := draw (Assignment.get ticket)
def aux := Assignment.get Free.ticket
def plainPoint := toggle true aux

theorem draw_map (d : Bool) (a : TotalAssignment) :
    motion d (draw a)=draw (reflect d a) := by
  funext i
  by_cases e : flipAt d i <;> cases h : a i <;> simp [motion,draw,reflect,e,h]

theorem base_map (d : Bool) : motion d 0=base d := by
  have h : reflect d zero=Assignment.get [d,true] := by
    funext i
    rcases i with _|_|i
    · cases d <;> simp [reflect,flipAt,zero,Assignment.get]
    · simp [reflect,flipAt,zero,Assignment.get]
    rw [keep d _ _ (by omega)];rfl
  rw [←bottom,draw_map,h];rfl

theorem marker (d : Bool) (z : W) :
    draw (Assignment.get (give d z []))=base d := by
  have t : Assignment.get (liftWord z [])=zero := by
    rw [prepended];funext i;simp [write,Assignment.get,zero]
  rw [(format _ _ _).1,t,←draw_map,bottom,base_map]

theorem opened_point (d : Bool) :
    motion d (draw (if d then plainPoint else aux))=peakPoint := by
  have h : reflect d (if d then plainPoint else aux)=Assignment.get ticket := by
    funext i
    rcases i with _|_|i
    · cases d <;> simp [reflect,flipAt,aux,Free.ticket,ticket,plainPoint,toggle,idx,Assignment.get]
    · cases d <;> simp [reflect,flipAt,aux,Free.ticket,ticket,plainPoint,toggle,idx,Assignment.get]
    have n : 2≤ i+1+1 := by omega
    rw [keep _ _ _ n]
    cases d
    · rfl
    change toggle true aux (i+1+1)=_
    rw [Spot.above _ _ n];rfl
  rw [draw_map,h];rfl

theorem active_aux (w : W) : vertex (form true (Free.board w)) aux ∧
    project (Free.board w) aux=zero := by
  have x := ((Inside.Channel.truth (shape _ _) _).mp (Free.approved w)).2
  have t : vertex (form true (Free.board w)) aux := by
    refine ⟨fun i p => Assignment.get_of_length_le ?_,x⟩
    exact (show Free.ticket.length≤width (form true (Free.board w)) from large true _).trans p
  exact ⟨t,(lit t rfl).1⟩

theorem endpoints (w : W) (d : Bool) :
    let z := Free.board w
    base d∈after d z 0 ∧ peakPoint∈after d z 0 := by
  let z := Free.board w
  have u : (0:Space)∈cube (Elevator.Middle.expand z) := panel_base (Free.code w)
  have low (e : Bool) : (0:Space)∈before e z 0 := by
    have m := home true u
    rw [at_zero] at m
    cases e
    · exact m
    exact (below true (p:=0) rfl).mpr m
  obtain ⟨v,t⟩ := active_aux w
  have hi : draw (if d then plainPoint else aux)∈before d z 0 := by
    cases d
    · exact ⟨Chambers.Geo.include_vertex v,(vertices z aux).trans ((congrArg draw t).trans bottom)⟩
    exact flat_release true v t
  have a := (carried d z 0).1
  change base d∈after d z 0 ∧ peakPoint∈after d z 0
  rw [←a]
  exact ⟨⟨_,low d,base_map d⟩,⟨_,hi,opened_point d⟩⟩

theorem square_here (w : W) : square (Free.board w) plainPoint := by
  obtain ⟨v,t⟩ := active_aux w
  exact present ((swap_vertices _ _ _).mpr v) ((projected _ _ _).trans t)
    (Spot.above true aux le_rfl)

theorem tile_points (w : W) :
    let z := Free.board w
    motion true (tile z plainPoint (0,0))=base true ∧
    motion true (tile z plainPoint (1,0))=peakPoint := by
  let z := Free.board w
  have low : tile z plainPoint (0,0)=0 := by
    funext i
    rcases i with _|_|_|i
    · have p : 0≠spare z := by have := (space z).1;omega
      simp [tile,p,plainPoint,toggle,idx,draw,aux,Free.ticket,Assignment.get]
    · have p : 1≠spare z := by have := (space z).1;omega
      simp [tile,p,plainPoint,toggle,idx,draw,aux,Free.ticket,Assignment.get]
    · simp [tile]
    have h : plainPoint (i+1+1+1)=false := Spot.above true aux (by omega : 2 ≤ i+1+1+1)
    simp [tile,draw,h]
  have high : tile z plainPoint (1,0)=draw plainPoint := by
    funext i
    rw [tile]
    split
    · rename_i h;subst i
      have y : plainPoint 2=true := Spot.above true aux le_rfl
      simp [draw,y]
    split
    · rename_i h;subst i
      have a : aux (spare z)=false :=
        Assignment.get_of_length_le (show Free.ticket.length≤spare z from (space z).1)
      have c : plainPoint (spare z)=false := (Spot.above true aux (space z).1.le).trans a
      simp [draw,c]
    rfl
  exact ⟨(congrArg (motion true) low).trans (base_map _),
    (congrArg (motion true) high).trans (opened_point true)⟩

end
end KnotRoundTrip.Next.Spot.Ordered
