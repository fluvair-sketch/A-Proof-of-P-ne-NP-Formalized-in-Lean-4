import FenceResult

/-! Reuse the first bit of the actual 3-CNF, leaving the marker
at bit 1 unchanged. If the first bit is set, exhibit one edge out
of vertex zero. The edge test itself uses the old one-sided clauses.
None of the additional clauses compares two pieces of task data. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}

def front : CNF := [[Lit.pos 0,Lit.negVar 0,Lit.pos 0],
  [Lit.pos 1,Lit.pos 1,Lit.pos 1],[Lit.pos 2,Lit.negVar 2,Lit.negVar 2]]
def body (G : Graph) (d : Bool) (z : W) : CNF :=
  (Spot.rest z++Flags.gadget G z)++Seam.extra G d z

def require (l : Lit) : Clause := [Lit.negVar 0,l,l]
def check (G : Graph) (z : W) : CNF :=
  [require (Lit.pos 2),require (Lit.negVar (site z 0)),
   require (Lit.pos (wire G z 1)),require (Lit.pos (post G z)),
   require (Lit.negVar (endAt G z))]
def blank (z : W) : CNF :=
  (List.range (startAt z-3)).map (fun j => require (Lit.negVar (j+3)))
def restrict (z : W) (i j : ℕ) : Clause :=
  [Lit.negVar 0,Lit.negVar (site z (i+1)),
   if i=j then Lit.pos (site z (j+1)) else Lit.negVar (site z (j+1))]
def pairs (G : Graph) (z : W) : CNF :=
  (List.range (G.size-1)).flatMap fun i =>
    (List.range (G.size-1)).map (restrict z i)
def constraints (G : Graph) (z : W) := check G z++(blank z++pairs G z)
def formula (G : Graph) (d : Bool) (z : W) :=
  (front++body G d z)++constraints G z
def text (G : Graph) (d : Bool) (z : W) := (formula G d z).encode

theorem old (G : Graph) (d : Bool) (z : W) :
    Seam.formula G d z=Spot.Ordered.front true++body G d z := by
  simp only [Seam.formula,Flags.formula,Spot.Ordered.print,body,List.append_assoc]
theorem typed (G : Graph) (d : Bool) (z : W) : (formula G d z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with u|u
  · rcases List.mem_append.mp u with f|f
    · simp only [front,List.mem_cons,List.not_mem_nil,or_false] at f
      rcases f with rfl|rfl|rfl <;> rfl
    have t := Seam.typed G d z
    rw [old] at t
    exact t _ (List.mem_append_right _ f)
  rcases List.mem_append.mp u with b|b
  · simp only [check,List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with rfl|rfl|rfl|rfl|rfl <;> rfl
  rcases List.mem_append.mp b with e|e
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp e;rfl
  obtain ⟨i,_,a⟩ := List.mem_flatMap.mp e
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp a;rfl

theorem size (G : Graph) (d : Bool) (z : W) :
    (text G d z).length=(Seam.text G d z).length+(constraints G z).encode.length := by
  simp only [text,Seam.text,old,formula,CNF.encode_append,List.length_append,
    Spot.Ordered.head_size,show front.encode.length=60 from rfl]
theorem length (G : Graph) (z : W) (d : Bool) :
    (text G d z).length=(text G false z).length := by
  rw [size,size,Seam.identical]
theorem enough (G : Graph) (z : W) (d : Bool) :
    width (Seam.formula G d z)≤width (formula G d z) := by
  change (Seam.text G d z).length+1≤(text G d z).length+1
  rw [size];omega

def test (G : Graph) (z : W) (a : TotalAssignment) :=
  a 2=true ∧ a (site z 0)=false ∧ a (wire G z 1)=true ∧
  a (post G z)=true ∧ a (endAt G z)=false
def onlyOne (G : Graph) (z : W) (a : TotalAssignment) :=
  ∀ i, 0 < i → i<G.size → ∀ j, 0<j → j<G.size →
    a (site z i)=true → a (site z j)=true → i=j
def signal (G : Graph) (z : W) (a : TotalAssignment) :=
  test G z a ∧ (∀ i, 3 ≤ i → i<startAt z → a i=false) ∧ onlyOne G z a

theorem enabled (G : Graph) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (check G z)=true ↔ (a 0=true → test G z a) := by
  simp only [check,require,test,CNF.evalTotal,Clause.evalTotal,List.all_cons,List.any_cons,
    List.all_nil,List.any_nil,Lit.evalTotal_pos_internal,Lit.evalTotal_negVar_internal]
  cases h : a 0 <;> simp
theorem ordered (z : W) (a : TotalAssignment) (i j : ℕ) :
    Clause.evalTotal a (restrict z i j)=true ↔
    (a 0=true → a (site z (i+1))=true → a (site z (j+1))=true → i=j) := by
  by_cases q : i=j
  · subst j;simp [restrict,Clause.evalTotal]
  simp only [restrict,ite_eq_right q,Clause.evalTotal,List.any_cons,List.any_nil,
    Lit.evalTotal_negVar_internal]
  cases a 0 <;> cases a (site z (i+1)) <;> cases a (site z (j+1)) <;> simp [q]
end
end KnotRoundTrip.Next.Latch
