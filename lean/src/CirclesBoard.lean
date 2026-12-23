import CapResult

/-! A family in which every equality pair independently chooses
its orientation. The final literal makes all these choices available
or inaccessible. All positive clauses end in a positive literal
on the active branch, so the public improvement test is complete. -/
namespace KnotRoundTrip.Next.Overall.Circles
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (emit inside join core challenge)
open Fold (trigger L datum target localAt)
open Fold.Leaf (canonical publicBoard ending)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j m n : ℕ} {d : Bool} {p q : Space}

def node (j : ℕ) := 2*j+1
def bond (j : ℕ) : CNF :=
  [[Lit.negVar (node j),Lit.pos (node j+1),Lit.pos (node j+1)],
   [Lit.negVar (node j+1),Lit.pos (node j),Lit.pos (node j)]]
def graph : ℕ → CNF
  | 0 => []
  | m+1 => graph m++bond m
def matrix (m : ℕ) (d : Bool) := graph m++Fold.Row.formula 0 d
def pfx (m : ℕ) := (graph m).encode++Fold.Row.block 0
def panel (m : ℕ) (d : Bool) := publicBoard (pfx m) d
def size (m : ℕ) := 12*m*m+34*m+28
def pos (m : ℕ) (j : ℕ) := node j+6+size m

theorem tall (m : ℕ) : (graph m).encode.length+28=size m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have f : (bond m).encode.length=24*m+46 := by
      simp only [bond,node,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,
        Lit.encodeRaw_length,Lit.pos,Lit.negVar];omega
    rw [graph,CNF.encode_append,List.length_append,f]
    unfold size at *
    rw [Nat.mul_add,Nat.mul_add] <;> nlinarith

theorem graph_ok (m : ℕ) : Fold.Row.good (graph m) := by
  induction m with
  | zero => intro c p;contradiction
  | succ m ih =>
    intro c h
    rw [graph] at h
    rcases List.mem_append.mp h with l|r
    · exact ih _ l
    simp only [bond,List.mem_cons,List.not_mem_nil,or_false] at r
    rcases r with rfl|rfl <;> exact ⟨_,_,_,rfl,rfl⟩

theorem typed (m : ℕ) (d : Bool) : (matrix m d).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with l|r
  · obtain ⟨_,_,_,rfl,_⟩ := graph_ok m c l;rfl
  exact Fold.Row.shape 0 d _ r
theorem good (m : ℕ) : Fold.Row.good (matrix m true) := by
  intro c h
  rcases List.mem_append.mp h with l|r
  · exact graph_ok m _ l
  exact Fold.Row.ready 0 _ r
theorem encoded (m : ℕ) (d : Bool) :
    (matrix m d).encode=pfx m++ending d := by
  rw [matrix,CNF.encode_append,show (Fold.Row.formula 0 d).encode=Fold.Row.block 0++ending d
    from Fold.Row.last 0 d,←List.append_assoc];rfl
theorem readout (m : ℕ) (d : Bool) :
    Elevator.Middle.col false (panel m d)=(matrix m d).encode :=
  (Fold.Leaf.columns _ _).1.trans (encoded _ _).symm
theorem recover (m : ℕ) (d : Bool) : challenge (panel m d)=matrix m d := by
  rw [challenge,readout]
  exact CNF.encode_injective ((Elevator.Screen.encode _).symm.trans
    (Twin.direct rfl (typed _ _)))
theorem length (m : ℕ) : (pfx m).length+6=size m := by
  rw [pfx,List.length_append,Fold.Row.block_size,Fold.Row.position]
  have := tall m;omega
theorem actual (m : ℕ) (d : Bool) : canonical (panel m d) := Fold.Leaf.valid _ _
theorem clean_at (m : ℕ) (d : Bool) : clean (panel m d) := (actual _ _).2.2.1
theorem count (m : ℕ) (d : Bool) : N (panel m d)=size m :=
  (Fold.Leaf.count_at _ _).trans (length m)
theorem bits (m : ℕ) (d : Bool) : (panel m d).length=36*m*m+102*m+96 := by
  rw [panel,Fold.Leaf.length_at,length,size];ring
theorem at_cut (m : ℕ) : Cache.Cut (panel m false) (panel m true) (2*size m-2) := by
  rw [←length,show 2*((pfx m).length+6)-2=place (pfx m).length by unfold place;omega]
  exact Fold.Leaf.first_bit _
end
end KnotRoundTrip.Next.Overall.Circles
