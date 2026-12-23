import DLength
import TCuts

/-! The physical cut is inside the input formula. No private data
are inserted on a work tape. Every address query here uses the same
known positive payload at the same total length. -/
namespace KnotRoundTrip.Next.Inside
open Complexity Complexity.SAT BarrierRoundTrip
open PNP.ClockBridge
open PNP.TriangleSimulation (symbolAt)
open Guard (start)
open Tape (Mix west)
open scoped Classical
noncomputable section
variable {k : ℕ}

def query (u v : Data k) := pair (source u v) (start (source u v))
def row (u : Data k) := doubleBits (CNF.encode (left u))
def middle (k : ℕ) := doubleBits (CNF.encode (center k))
def col (v : Data k) := pair (CNF.encode (half v)) (Shape.encode (2*span k+6) [])
def seam (k : ℕ) (i : Fin (cuts k)) : ℤ := ↑(2*ruler k+i.val)

theorem length (u v : Data k) : (query u v).length=total k := by
  have e : (start (source u v)).length=Shores.span (source u v) := by
    have h := Shape.accepted (show ThreeSAT.Witness (source u v) [] from blank _ _)
    exact h.1
  rw [query,pair_length,e,Shores.span,dimension,total];omega

theorem prepare (u v : Data k) : query u v=row u++(middle k++col v) := by
  have e : start (source u v)=Shape.encode (2*span k+6) [] := by rw [start,Shores.span,dimension]
  rw [query,e,source,formula,CNF.encode_append,CNF.encode_append,Tape.split,Tape.split]
  rfl

theorem row_size (u : Data k) : (row u).length=2*ruler k := by
  rw [row,doubleBits_length,left,same (fun x => !(u x)) (fun _ => false)];rfl

theorem range (k : ℕ) : Function.Injective (seam k) := by
  intro a b h
  exact Fin.ext (Nat.add_left_cancel (Int.ofNat_inj.mp h))

theorem west_piece {s a b : W} {n : ℕ} (l : n≤s.length)
    {i : ℤ} (e : west n i=true) :
    symbolAt (s++b) i=symbolAt (s++a) i := by
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      have h : j<s.length := by simp [west] at e;omega
      simp only [symbolAt,List.getElem?_append_left h]

theorem paste (M : OneHead) (u v : Data k) (i : Fin (cuts k)) :
    Mix M (seam k i) true (M.start (query u u)) (M.start (query v v)) (M.start (query u v)) := by
  have l : west (seam k i) 0=true := by simp [west,seam];omega
  rw [prepare,prepare,prepare]
  refine ⟨l,l,rfl,rfl,?_,?_⟩
  · intro j h
    have p : 2*ruler k+i.val≤(row u++middle k).length := by
      rw [List.length_append,row_size,middle,doubleBits_length]
      exact Nat.add_le_add_left (i.isLt.le.trans (gap k).1) _
    have w := west_piece (a:=col u) (b:=col v) p h
    rw [List.append_assoc,List.append_assoc] at w
    exact ⟨w,congrArg M.seed w⟩
  intro j h
  have t : symbolAt (row u++(middle k++col v)) j = symbolAt (row v++(middle k++col v)) j :=
    Tape.right_piece (k:=2*ruler k+i.val) (by rw [row_size,row_size]) (by rw [row_size];omega) h
  exact ⟨t,congrArg M.seed t⟩

end
end KnotRoundTrip.Next.Inside
