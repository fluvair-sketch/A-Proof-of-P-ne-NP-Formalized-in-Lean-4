import ScopeLookup

/-! Every entry of the original two columns. The even entries observe data values. False is feasible at every optional flag on a positive instance. The true entry is the corresponding three-variable query. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

open Overall (supported)
variable {b : Bool}
theorem data (h : φ.Is3CNF) (n i : ℕ) (b : Bool) :
    supported (raw n φ).encode (2*i) b ↔ supported φ.encode i b := by
  rw [Overall.semantic (typed n h),Overall.semantic h]
  constructor
  · rintro ⟨a,p,q⟩
    exact ⟨old a,((actual _ _ _).mp p).1,q⟩
  rintro ⟨u,g,e⟩
  exact ⟨off u,accepts g _,(congrFun (old_merge _ _) _).trans e⟩
theorem even (h : live (source x)) (n i : ℕ) (b : Bool) :
    supported (raw n (source x)).encode (2*i) b ↔ supported x i b := by
  obtain ⟨w,t⟩ := (ThreeSAT.mem_language_iff_witness _).mp ((live_source _).mp h)
  exact (data (good x) n i b).trans (by rw [←(input (sound t)).1])
theorem optional (h : live (source x)) (n i : ℕ) :
    supported (raw n (source x)).encode (2*i+1) false := by
  obtain ⟨a,k⟩ := h
  exact (Overall.semantic (typed _ (good _)) _ _).mpr ⟨_,accepts k _,odd_merge _ _ _⟩
theorem odd (t : i<slots (width (source x))) :
    supported (raw (width (source x)) (source x)).encode (2*i+1) true ↔ lookup x i := by
  obtain ⟨e,rfl⟩ := all_questions t
  exact (Overall.semantic (typed _ (good _)) _ _).trans
    ((literalize e).trans (equivalence _ _).symm)

def value (x : W) (i : ℕ) (b : Bool) :=
  (i%2=0 ∧ supported x (i/2) b) ∨
    (i%2≠0 ∧ (b=false ∨ lookup x (i/2)))
theorem matches_entry (h : live (source x)) (d : i<volume (width (source x))) (b : Bool) :
    value x i b ↔ supported (raw (width (source x)) (source x)).encode i b := by
  by_cases g : i%2=0
  · have r := even h (width (source x)) (i/2) b
    rw [show 2*(i/2)=i by omega] at r
    simpa [value,g] using r.symm
  have y : 2*(i/2)+1=i := by omega
  cases b
  · have t := optional h (width (source x)) (i/2)
    rw [y] at t
    exact iff_of_true (.inr ⟨g,.inl rfl⟩) t
  have t : i/2<slots (width (source x)) := by
    change i<2*slots (width (source x)) at d
    omega
  have r := odd t
  rw [y] at r
  simpa [value,g] using r.symm

def column (x : W) (b : Bool) := Assignment.ofFn (volume (width (source x)))
  (fun i => decide (¬value x i b))
theorem agreed (h : live (source x)) (b : Bool) :
    Overall.column b (raw (width (source x)) (source x)).encode=column x b := by
  have r := measured (good x) h
  rw [middle,board,Overall.scale] at r
  apply List.ext_getElem
  · rw [Overall.shape,column,Assignment.ofFn_length,r]
  intro i p k
  rw [column,Assignment.ofFn_length] at k
  simp only [column,Overall.column,Assignment.ofFn,List.getElem_map,List.getElem_range,
    (matches_entry h k b)]
theorem computed (x : W) :
    compress x=(if x∈ThreeSAT.language then Overall.print (column x false) (column x true)
      else Overall.dead) := by
  split
  next t =>
    have g := (live_source x).mpr t
    rw [compress,middle,board,Overall.compress,agreed g,agreed g]
  next t => exact dead (good x) (mt (live_source x).mp t)

end
end KnotRoundTrip.Next.Scope
