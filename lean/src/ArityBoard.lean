import ScopeBarrier

/-! Same semantic unary measurements, now at the arity of the original witness task. No suffix and no original formula are appended. Negative inputs too have the specified number of rows, since the fallback address is a genuine required answer. -/
namespace KnotRoundTrip.Next.Scope.Arity
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v x y z w h : W}

open Overall (N supported)
open Elevator.Middle (col asks)
def arity (x : W) := x.length+1
def cells (x : W) := volume (arity x)
def data (x : W) (d : Bool) := Assignment.ofFn (cells x)
  (fun i => decide (¬supported (raw (arity x) (source x)).encode i d))
def word (x : W) := Overall.print (data x false) (data x true)

theorem size (x : W) (b : Bool) : (data x b).length=cells x := Assignment.ofFn_length _ _
theorem field (x : W) (b : Bool) : col b (word x)=data x b := by
  cases b
  · exact (Overall.actual _ _).1
  exact (Overall.actual _ _).2
theorem measure (x : W) : N (word x)=volume (arity x) := by
  rw [N,field,size];rfl
theorem known_width (x : W) : readWidth (word x)=arity x := recover (measure x)
theorem length (x : W) : (word x).length=12+48*(x.length+1)^3 := by
  simp [word,Overall.print,Elevator.Middle.board,Elevator.Middle.jobs,pair_length,
    Elevator.Middle.wire,size,cells,space,arity]
  <;> omega
theorem sample (x : W) (b : Bool) (p : i<cells x) :
    Overall.observed (word x) i b ↔ supported (raw (arity x) (source x)).encode i b := by
  rw [Overall.observed,field,data,Assignment.ofFn_get _ p]
  simp
theorem meaning (x : W) :
    asks (word x) ↔ x∈ThreeSAT.language := by
  rw [word,Overall.task,←live_source,←live_iff (arity x) (good x)]
  change Overall.clean (word x) ↔ _
  have c : N (word x)=cells x := measure _
  rw [Overall.clean,c]
  constructor
  · intro g
    have l : 0<cells x := by
      have := room (arity x)
      unfold cells;unfold arity at *
      omega
    obtain ⟨b,t⟩ := g 0 l
    exact (Overall.solution _ 0).mp ⟨b,(sample _ _ l).mp t⟩
  intro g i l
  obtain ⟨b,t⟩ := (Overall.solution _ i).mpr g
  exact ⟨b,(sample _ _ l).mpr t⟩

theorem positive_word (g : x∈ThreeSAT.language) :
    word x = Scope.board (arity x) (source x) := by
  have p := (live_source _).mpr g
  have k : Overall.count (raw (arity x) (source x)).encode=cells x := by
    rw [←Overall.scale]
    exact le_antisymm (upper (good x) (bounded x) p)
      (lower (good x) (Nat.succ_pos x.length) p)
  rw [word,Scope.board,Overall.compress,Overall.column,Overall.column,k];rfl
theorem untrimmed (g : x∉ThreeSAT.language) (d : Bool) :
    data x d=List.replicate (cells x) true := by
  have no : ∀ i, ¬supported (raw (arity x) (source x)).encode i d :=
    fun i t => g ((live_source x).mp ((live_iff _ (good x)).mp
      ((Overall.solution _ i).mp ⟨d,t⟩)))
  apply List.ext_getElem
  · rw [size,List.length_replicate]
  intro i _ _
  simp [data,Assignment.ofFn,no]
theorem task_data (x : W) (t : Probe (arity x)) :
    Overall.observed (word x) (site t) true ↔ reaches (source x) t := by
  rw [sample _ _ (below t),Overall.semantic (typed _ (good x)),literalize]

end
end KnotRoundTrip.Next.Scope.Arity
