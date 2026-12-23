import AnyMiddle

/-! The generated middle object always answers YES to its own P question. Every three positions admit some jointly marked pattern, even when the entire table has no common extension. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Scope (Request satisfied)
variable {p : Key} {r : Request}
def quiet (z : W) (p : Key) := thin z ∅ (fun _ => false) p
theorem example_test (d : avoids p r) (v : satisfied (quiet z p) r) (f : onBoard z r) :
    test z r := by
  let w := Scope.save (buf z p) (quiet z p)
  have h : localRun z r p w := by
    refine ⟨copied (trivial_part z p),(compatible (a:=quiet z p) ?_).mpr v⟩
    intro i m
    apply Scope.stored
    have := f _ m
    simp only [buf,List.length_append];omega
  refine ⟨p,d,Fourth.can (S:=region z ∅) w h
    (by simp only [w,Scope.save,Assignment.ofFn_length]) (small_region _ (by simp)) ?_⟩
  intro i l u
  have e : i<(buf z p).length+1 := by simpa only [Scope.save,Assignment.ofFn_length] using l
  unfold w quiet
  rw [Scope.stored _ _ e,Scope.stored _ _ e,outside u]

theorem exists_choice (r : Request) : ∃ p, avoids p r := by
  have small : (pins r).card≤3 := Finset.card_le_three
  have h : ((pins r).image home).card<(Finset.univ : Finset Key).card := by
    have a := Finset.card_image_le (f:=home) (s:=pins r)
    simp only [Key,Finset.card_univ,Fintype.card_prod,Fintype.card_bool]
    omega
  obtain ⟨p,_,e⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  exact ⟨p,fun i u _ eq => e (Finset.mem_image.mpr ⟨_,u,eq⟩)⟩
theorem each_triple (z : W) (i j k : Fin ((text z).length+1)) :
    ∃ b c d : Bool, test z ((i.val,b),(j.val,c),(k.val,d)) := by
  obtain ⟨p,e⟩ := exists_choice ((i.val,true),(j.val,true),(k.val,true))
  refine ⟨quiet z p i.val,quiet z p j.val,quiet z p k.val,example_test (p:=p) e ⟨rfl,rfl,rfl⟩ ?_⟩
  simp only [onBoard,pins,Finset.forall_mem_insert]
  exact ⟨i.isLt,j.isLt,fun _ m => by rw [Finset.mem_singleton.mp m];exact k.isLt⟩

theorem any_one (z : W) (i : ℕ) : ∃ b, one z i b := by
  by_cases l : i<(text z).length+1
  · obtain ⟨p,e⟩ := exists_choice ((i,true),(i,true),(i,true))
    refine ⟨quiet z p i,.inr (example_test (p:=p) e ⟨rfl,rfl,rfl⟩ ?_)⟩
    simp [onBoard,pins];omega
  exact ⟨false,.inl (by omega)⟩
theorem field (z : W) (b : Bool) : Elevator.Middle.col b (middle z)=column z b := by
  cases b
  · exact (Overall.actual _ _).1
  exact (Overall.actual _ _).2
theorem size (z : W) : Overall.N (middle z)=Scope.Arity.cells (text z) := by
  rw [Overall.N,field,column,Assignment.ofFn_length]
theorem visible (l : i<Scope.Arity.cells (text z)) (b : Bool) :
    Overall.observed (middle z) i b ↔ request z i b := by
  rw [Overall.observed,field,column,Assignment.ofFn_get _ l]
  simp
theorem asked (z : W) : Elevator.Middle.asks (middle z) := by
  apply (Overall.task _ _).mpr
  change Overall.clean (middle z)
  rw [Overall.clean,size]
  intro i l
  by_cases h : i%2=0
  · obtain ⟨b,p⟩ := any_one z (i/2)
    exact ⟨_,(visible l b).mpr (.inl ⟨h,p⟩)⟩
  exact ⟨_,(visible l false).mpr (.inr ⟨h,.inl rfl⟩)⟩

end
end KnotRoundTrip.Next.AnyTicket
