import AnyChoose

/-! For a selector avoiding the marked copies, use one periodic template, all three control bits, and at most seven additional positions per marked row. No witness in the selected copy is used in this partial board. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Fourth (letter)
variable {p q : Key} {S : Finset ℕ}

def blank (p : Key) (i : ℕ) := decide (part i=1 ∧ ((i-3)/4)%8/2=num p/2)
def thin (z : W) (S : Finset ℕ) (a : TotalAssignment) (p : Key) : TotalAssignment := fun i =>
  if i<3 then head p i
  else if i∈region z S ∧ (part i=0 ∨ marked S (home i) (row i)) then a i else blank p i

theorem selector (z : W) (S : Finset ℕ) (a : TotalAssignment) (p : Key) :
    key (thin z S a p)=p := rfl
theorem outside (e : i∉region z S) : thin z S a p i=blank p i := by
  have g : ¬i<3 := fun d => e (Finset.mem_union.mpr (.inl (Finset.mem_range.mpr d)))
  simp [thin,g,e]
theorem preserve (w : ∀ i∈S, keeps z a p i) (v : i∈S) : thin z S a p i=a i := by
  unfold thin
  by_cases m : i<3
  · exact (ite_eq_left m).trans ((w i v).1 m)
  rw [ite_eq_right m]
  exact ite_eq_left ⟨includes _ v,.inr ⟨_,v,by omega,rfl,rfl⟩⟩

theorem marks (u : marked S q j) (z : W) : positions z q j⊆region z S := by
  obtain ⟨k,h,_,rfl,rfl⟩ := u
  exact fun _ l => Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr ⟨k,h,l⟩))
theorem kept_gate (u : marked S q j) (l : i<4) :
    thin z S a p (cell q j i)=a (cell q j i) := by
  obtain ⟨h,t,g,_⟩ := at_cell q j l
  rw [thin,ite_eq_right (not_lt.mpr h)]
  exact ite_eq_left ⟨marks u _ (Finset.mem_union.mpr
    (.inl (Finset.mem_image.mpr ⟨⟨i,l⟩,Finset.mem_univ _,rfl⟩))),.inr (by rw [t,g];exact u)⟩
theorem kept_data (u : marked S q j) (r : Fin 3) :
    hit (thin z S a p) z q j r ↔ hit a z q j r := by
  have e := at_cell q (letter z j r).var (by decide : 0<4)
  have f : data q (letter z j r).var∈region z S :=
    marks u _ (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨r,Finset.mem_univ _,rfl⟩)))
  unfold data at f
  unfold hit data
  rw [thin,ite_eq_right (not_lt.mpr e.1)]
  simp only [f,e.2.2.2,true_or,true_and,ite_true]

theorem unused (u : ¬marked S q j) (v : 0 < i) (l : i<4) :
    thin z S a p (cell q j i)=decide (i=1 ∧ same2 p q) := by
  obtain ⟨r,h,t,s⟩ := at_cell q j l
  have b : (cell q j i-3)/4%8=num q := by
    have := (canonical q).2
    unfold cell;omega
  have f : ∀ p q : Key, num q/2=num p/2 ↔ same2 p q := by decide
  simp only [thin,ite_eq_right (not_lt.mpr r),s,h,t,u,Nat.ne_of_gt v,false_or,
    and_false,ite_false,blank,b,f]

theorem idle (v : q≠p) (u : ¬marked S q j) :
    valid (thin z S a p) z q j := by
  have e : same2 p q → p.2.2=q.2.2 → False :=
    fun b d => v (Prod.ext b.1 (Prod.ext b.2 d)).symm
  simp only [valid,gate,selector,unused u (show 0<1 by decide) (by decide),
    unused u (show 0<2 by decide) (by decide),unused u (show 0<3 by decide) (by decide),
    decide_eq_true_eq]
  norm_num
  tauto

theorem trimmed (v : ok z a) (w : ∀ i∈S, keeps z a p i) :
    partialOK z p (thin z S a p) := by
  refine ⟨selector ..,fun q g j l => ?_⟩
  by_cases m : marked S q j
  · have r : gate p q (a (cell q j 1)) (a (cell q j 2)) := by
      obtain ⟨i,h,t,rfl,rfl⟩ := m
      exact (w i h).2.2 t l
    simp only [valid,selector,kept_gate m (show 1<4 by decide),kept_gate m (show 2<4 by decide),
      kept_gate m (show 3<4 by decide),kept_data m]
    exact ⟨r,(v q j l).2⟩
  exact idle g m

end
end KnotRoundTrip.Next.AnyTicket
