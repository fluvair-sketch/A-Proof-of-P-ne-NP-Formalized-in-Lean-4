import OrderPackets

/-! Distinct activated auxiliary variables from the actual guard
splitter, not unused suffixes or multiple lengths of one assignment.
Each named site really occurs in a printed clause of both formulas. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open NameSwap (pivot pivot_spec)
open Guard (guarded prepend counter)
open scoped Classical
noncomputable section

def start (z : W) := 24*((data z).length/14)+17
def site (z : W) (i : ℕ) := start z+i
def occurs (φ : CNF) (i : ℕ) := ∃ c∈φ, Lit.pos i∈c

theorem start_fp : UnaryFn start :=
  ((UnaryFn.const 24).mul ((UnaryFn.length (Elevator.Middle.col_fp false)).div
    (UnaryFn.const 14))).add (UnaryFn.const 17)

theorem exact_count (w : W) :
    (guarded (w.map Free.row)).encode.length=24*w.length+14 := by
  induction w with
  | nil => rfl
  | cons b t ih =>
    change (CNF.encode ([prepend (Free.row b)]++guarded (t.map Free.row))).length=_
    rw [CNF.encode_append,List.length_append,ih,List.length_cons,
      show (CNF.encode [prepend (Free.row b)]).length=24 from rfl];omega

theorem first_site (w : W) : start (Free.board w)=counter (Free.source w)+2 := by
  have h : Free.source w=(false::w).map Free.row := rfl
  rw [start,Free.public_data,Free.length,counter,h,exact_count,List.length_cons]
  omega

theorem split_sites (w : W) (j i : ℕ) (h : i<w.length) :
    occurs (CNF.to3Aux j (guarded (w.map Free.row))).1 (j+i) := by
  induction w generalizing j i with
  | nil => contradiction
  | cons b w ih =>
    change occurs (CNF.to3Aux j (prepend (Free.row b)::guarded (w.map Free.row))).1 _
    rw [CNF.to3Aux];dsimp only
    have c : (prepend (Free.row b)).tseitinFreshCount=1 := rfl
    rw [c]
    cases i with
    | zero =>
      let u := [Lit.negVar 0,Lit.negVar 1,Lit.pos j]
      have t : u∈(prepend (Free.row b)).to3CNF j := by
        simp [prepend,Free.row,Clause.mapVar,Clause.to3CNF,u,Guard.pin,
          Lit.mapVar,Lit.negVar,Lit.pos]
      exact ⟨u,List.mem_append_left _ t,by simp [u]⟩
    | succ i =>
      obtain ⟨v,q,r⟩ := ih (j+1) i (Nat.lt_of_succ_lt_succ h)
      rw [show j+(i+1)=j+1+i by omega]
      exact ⟨v,List.mem_append_right _ q,r⟩

theorem used {w : W} {i : ℕ} (p : i<w.length+1) :
    let z := Free.board w
    3<site z i ∧ site z i<cut z ∧ ∀ d, occurs (print d z) (site z i) := by
  let z := Free.board w
  have e : data z=Free.code w := Free.public_data w
  have r : occurs (pivot (data z)) (counter (Free.source w)+i) := by
    rw [e,Free.converted]
    exact split_sites (false::w) _ _ p
  obtain ⟨c,h,t⟩ := r
  have a : counter (Free.source w)+i≤(pivot (data z)).encode.length :=
    ((Clause.var_le_maxVar t).trans (CNF.clause_maxVar_le_maxVar h)).trans
      (CNF.maxVar_le_encode_length _)
  have f : site z i=counter (Free.source w)+i+2 := by
    rw [site,show start z=_ from first_site w];omega
  refine ⟨by unfold site start;omega,?_,?_⟩
  · change site z i<cut z
    rw [f,cut,NameSwap.off,(pivot_spec _).1];omega
  intro d
  have b : c.mapVar (·+2)∈(pivot (data z)).mapVar (·+2) := List.mem_map.mpr ⟨c,h,rfl⟩
  refine ⟨_,List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ b)),?_⟩
  change Lit.pos (site z i)∈c.mapVar (·+2)
  rw [f]
  exact List.mem_map.mpr ⟨_,t,rfl⟩

end
end KnotRoundTrip.Next.Spot.Ordered
