import RingAddress
import PrefixView

/-! Transfer of the full geometry and the very same witnesses, not
merely satisfiability, across changes to a public formula. -/
namespace Elevator.PrefixView
open Complexity Complexity.SAT LivePairs FixedTests SecondExchange BarrierRoundTrip
open scoped Classical
noncomputable section

abbrev Bits := List Bool
def root (x : Bits) : Query := (x,[])
def rest (a : Bits) (i : Circuit.I) :=
  pair (Static.main a i none) (code 7 (fun j => Static.main a i (some j)))

theorem rest_len (a : Bits) (i : Circuit.I) : (rest a i).length=(2*(8+a.length)+2)*8 := by
  have size {n : ℕ} (p : Pool n) (e : ∀ j, (p j).length=8+a.length) :
      (code n p).length=(2*(8+a.length)+2)*n := by
    induction n with
    | zero => simp [code]
    | succ n ih =>
      rw [code,pair_length,e,ih _ (fun j => e j.succ),Nat.mul_succ];omega
  rw [rest,pair_length,size (n:=7) (fun j => Static.main a i (some j))
    (fun j => Static.row_length Static.first a i (some j)),Static.main,
    Static.row_length Static.first];omega

variable {x y : Bits}
theorem geometry (h : x.length=y.length) (a : Bits) :
    Board.geometry 2 (root x) (Static.main a) ↔ Board.geometry 2 (root y) (Static.main a) := by
  have legal (i : Circuit.I) : Legal (root x) (Static.main a i) ↔
      Legal (root y) (Static.main a i) := by
    simp only [Legal,Below,root,h]
  have pa : (packed (root x)).length=(packed (root y)).length := by
    simp only [packed,root,pair_length,h]
  have joint (i j : Circuit.I) : obs 2 (packed (root x)) (Static.main a i) =
      obs 2 (packed (root x)) (Static.main a j) ↔
      obs 2 (packed (root y)) (Static.main a i) = obs 2 (packed (root y)) (Static.main a j) :=
    same pa (show (rest a i).length=(rest a j).length by rw [rest_len,rest_len])
  have column (i j t : Circuit.I) :
      view 2 (cell (root x) (Static.main a) i t)=view 2 (cell (root x) (Static.main a) j t) ↔
      view 2 (cell (root y) (Static.main a) i t)=view 2 (cell (root y) (Static.main a) j t) :=
    same h ((Static.row_length Static.first a i t).trans (Static.row_length Static.first a j t).symm)
  exact and_congr (forall_congr' legal) (and_congr (forall_congr' fun i => forall_congr' (joint i))
    (and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j => forall_congr' (column i j))))

def Identical (x y : Bits) := x.length=y.length ∧
  ∀ w, ThreeSAT.Witness x w ↔ ThreeSAT.Witness y w

variable (tail : Bits)
theorem valid (h : Identical x y) (a : Bits) :
    Static.valid (pair x tail) a ↔ Static.valid (pair y tail) a := by
  have form (z : Bits) : pair z (List.replicate a.length true)=pair z tail ↔
      List.replicate a.length true=tail := ⟨fun p => (pair_inj p).2,congrArg (pair z)⟩
  simp only [Static.valid,Static.base,pairFst_pair,form]
  exact and_congr Iff.rfl (and_congr (geometry h.1 a)
    (forall_congr' fun _ => and_congr (h.2 _) Iff.rfl))

theorem path (h : Identical x y) (a w : Bits) :
    Circuit.path (pair x tail) a w ↔ Circuit.path (pair y tail) a w := by
  simp only [Circuit.path,Follow.Ext,cell,Static.base,pairFst_pair,h.2]

theorem fixed (h : Identical x y) (a : Bits) :
    Circuit.completeAt (pair x tail) a ↔ Circuit.completeAt (pair y tail) a := by
  simp only [Circuit.completeAt,valid tail h,path tail h,Circuit.fitsAt,Stars.owner,pairSnd_pair]

theorem answer (h : Identical x y) :
    pair x tail∈Circuit.closed ↔ pair y tail∈Circuit.closed :=
  exists_congr (fixed tail h)

variable {φ ψ : CNF}
theorem witnesses (len : φ.encode.length=ψ.encode.length) (sameSet : φ.toFinset=ψ.toFinset) :
    Identical φ.encode ψ.encode := by
  have mem (c : Clause) : c∈φ ↔ c∈ψ := by
    rw [← List.mem_toFinset,← List.mem_toFinset,sameSet]
  have syn : φ.Is3CNF ↔ ψ.Is3CNF := by simp only [CNF.Is3CNF,mem]
  have model (f : CNF) (w : Bits) :
      ThreeSAT.Witness f.encode w ↔ w.length≤f.encode.length+1 ∧ CNF.eval w f=true ∧ f.Is3CNF := by
    constructor
    · rintro ⟨⟨g,e,l,ok⟩,legal⟩
      have eq := CNF.encode_injective e
      subst g
      exact ⟨l,ok,(ThreeSAT.Syntax.encode_mem_language_iff _).mp legal⟩
    · rintro ⟨l,ok,legal⟩
      exact ⟨⟨_,rfl,l,ok⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr legal⟩
  refine ⟨len,fun w => ?_⟩
  simp only [model,len,syn,CNF.eval,List.all_eq_true,mem]

theorem suffix (len : φ.encode.length=ψ.encode.length) (sameSet : φ.toFinset=ψ.toFinset)
    (z : CNF) : Identical (φ++z).encode (ψ++z).encode := by
  apply witnesses
  · simp only [CNF.encode_append,List.length_append,len]
  · simp only [List.toFinset_append,sameSet]

end
end Elevator.PrefixView
#print axioms Elevator.PrefixView.geometry
#print axioms Elevator.PrefixView.fixed
#print axioms Elevator.PrefixView.suffix
