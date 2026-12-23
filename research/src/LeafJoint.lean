import LeafEnd

/-! The precise candidates compatible with the actual run and
the present observation. We retain all possible second columns.
A malformed alternative is never silently taken to be a yes. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

def typed (v : W) := ∃ ψ : CNF, v=ψ.encode ∧ ψ.Is3CNF
def regular := {z : W | z∈Row.legal ∧ typed (col false z)}
def phase (z : W) := ∃! q, winding z q

theorem good (u : W) (d : Bool) : z0 u d∈regular :=
  ⟨(source _ _).2.1,inside u d,(source _ _).2.2.2.1,real _ _⟩
theorem intrinsic (s : z∈Row.legal) : phase z ↔ trigger z := by
  obtain ⟨x,rfl⟩ := s
  exact single _
theorem event (u : W) (d : Bool) : phase (z0 u d) ↔ u∈SAT.language ∧ d=true :=
  (intrinsic (source _ _).2.1).trans (source _ _).2.2.2.2

theorem place_value (h : z∈Row.legal) (v : col false z=word u d) :
    z[index u]?=some d := by
  obtain ⟨x,rfl⟩ := h
  rw [parsed] at v
  have l : (startWord u).length<(column false x).length := by rw [v,size];omega
  have k := (take_col (column false x) (column true x) l).2
  have t : Assignment.get (column false x) (startWord u).length=d := by
    rw [v,signed,Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  exact k.trans (congrArg some t)

theorem bounds (u : W) (d : Bool) : index u<(z0 u d).length := by
  rw [length,index,place];omega

theorem scan (M : TM k) (v : y∈candidates M Row.legal (z0 u d) (index u)) :
    clean y ∧ (col false y).length=(startWord u).length+6 ∧
      (col false y).take (startWord u).length=startWord u := by
  rw [Cache.intersection M _ (bounds _ _).le] at v
  obtain ⟨⟨x,rfl⟩,l,h⟩ := v
  rw [word_size,length] at l
  have n : count x=(startWord u).length+6 := by omega
  have p : x∈ThreeSAT.language := by
    by_contra r
    rw [count,dite_eq_right r] at n;omega
  refine ⟨(viable _).mpr p,by rw [data_length,n],?_⟩
  rw [parsed]
  have a : (startWord u).length<(column false x).length := by rw [shape,n];omega
  have f := (take_col (column false x) (column true x) a).1
  exact dbl (List.append_cancel_left (f.symm.trans (h.symm.trans (reads u d).1)))

theorem past (M : TM k) (v : y∈candidates M Row.legal (z0 u d) (index u+1)) :
    y∈candidates M Row.legal (z0 u d) (index u) ∧ y[index u]?=some d := by
  rw [Cache.intersection M _ (bounds _ _)] at v
  obtain ⟨s,l,h⟩ := v
  have p := congrArg (List.take (index u)) h
  have r := congrArg (fun t => t[index u]?) h
  simp only [List.take_take,Nat.min_eq_left (Nat.le_succ _)] at p
  simp only [List.getElem?_take,ite_eq_left (Nat.lt_succ_self _)] at r
  rw [Cache.intersection M _ (bounds _ _).le]
  exact ⟨⟨s,l,p⟩,r.symm.trans (reads _ _).2⟩

theorem possible (M : TM k) (v : y∈candidates M Row.legal (z0 u d) (index u))
    (t : phase y) : col false y=word u true ∧ u∈SAT.language := by
  obtain ⟨_,a,b⟩ := scan M v
  have e := ((intrinsic v.1).mp t).2
  obtain ⟨c,h⟩ := classify a b (yes_end (by omega) e)
  rw [h,truth] at e
  exact ⟨e.2 ▸ h,e.1⟩

theorem resolved (M : TM k) (v : y∈candidates M Row.legal (z0 u d) (index u+1))
    (r : typed (col false y)) : col false y=word u d ∧
    (phase y ↔ u∈SAT.language ∧ d=true) := by
  obtain ⟨h,p⟩ := past M v
  obtain ⟨l,a,b⟩ := scan M h
  obtain ⟨ψ,f,g⟩ := r
  have t : ∃ w i, col false y=w++ending i := by
    rw [f];rw [f] at a;exact syntax_end (by omega) g
  obtain ⟨c,e⟩ := classify a b t
  have j : c=d := Option.some.inj ((place_value h.1 e).symm.trans p)
  subst c
  rw [intrinsic h.1,trigger,and_iff_right l,e,truth]
  exact ⟨rfl,Iff.rfl⟩
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
