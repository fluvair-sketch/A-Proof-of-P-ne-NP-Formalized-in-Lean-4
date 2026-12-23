import ArityBoard

/-! Recover the original judgement on every assignment, the original bounded witness relation and the exact address frame from the P board alone. -/
namespace KnotRoundTrip.Next.Scope.Arity
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v x y z w h : W}

theorem rows (x : W) (a : TotalAssignment) (t : Probe (arity x)) :
    CNF.evalTotal a (piece (word x) (index t))=true ↔ (marked a t → reaches (source x) t) := by
  have y := task_data x t
  rw [site] at y
  rw [piece,known_width]
  split
  next k => exact iff_of_true rfl (fun _ => y.mp k)
  next k =>
    rw [CNF.evalTotal,List.all_cons,List.all_nil,Bool.and_true,denied]
    exact ⟨fun f b => (f b).elim,fun f b => k (y.mpr (f b))⟩
theorem reconstructed (x : W) : same (back (word x)) (source x) := by
  intro a
  unfold back
  split
  next _ =>
    apply Bool.eq_iff_iff.mpr
    have d : 0<arity x := Nat.succ_pos _
    have v : limit (arity x) (source x) := bounded x
    rw [checks,known_width,←resolution d v (good x) a]
    constructor
    · exact fun g t => (rows x a t).mp (g _ (allowed t))
    intro g i l
    obtain ⟨t,rfl⟩ := all_questions l
    exact (rows x a t).mpr (g t)
  next k =>
    rw [no_entry]
    exact (Bool.eq_false_iff.mpr fun p =>
      k ((meaning x).mpr ((live_source x).mp ⟨_,p⟩))).symm

def reprint (n : ℕ) (φ : CNF) : W :=
  let c (b : Bool) := Assignment.ofFn (volume n)
    (fun i => decide (¬Overall.supported (raw n φ).encode i b))
  Overall.print (c false) (c true)
theorem equal (n : ℕ) (g : φ.Is3CNF) (f : ψ.Is3CNF) (v : same φ ψ) :
    reprint n φ=reprint n ψ := by
  have t : Overall.supported (raw n φ).encode = Overall.supported (raw n ψ).encode := by
    funext i b
    apply propext
    rw [Overall.semantic (typed _ g),Overall.semantic (typed _ f)]
    exact exists_congr fun a => and_congr (by rw [transport v a]) Iff.rfl
  simp only [reprint,t]
theorem closed (x : W) (d : Bool) :
    reprint (readWidth (word x)) (reverse d (word x))=word x := by
  rw [known_width]
  exact equal _ (type_reverse d _) (good x) (fun a => (reverses _ _ a).trans (reconstructed x a))
theorem eq_iff (x y : W) :
    word x=word y ↔ x.length=y.length ∧ same (source x) (source y) := by
  constructor
  · intro g
    have k := congrArg readWidth g
    rw [known_width,known_width,arity,arity] at k
    refine ⟨by omega,fun a => ?_⟩
    rw [←reconstructed x a,g,reconstructed y a]
  rintro ⟨e,k⟩
  change reprint (x.length+1) (source x)=reprint (y.length+1) (source y)
  rw [e]
  exact equal _ (good x) (good y) k

def permits (z w : W) :=
  w.length≤readWidth z ∧ ThreeSAT.Witness (back z).encode (w.take ((back z).encode.length+1))
theorem cutting (φ : CNF) (w : W) :
    CNF.evalTotal (Assignment.get (w.take (φ.encode.length+1))) φ=
      CNF.evalTotal (Assignment.get w) φ :=
  standard φ _ _ fun _ t => trim t w
theorem tests (x w : W) : permits (word x) w ↔ ThreeSAT.Witness x w := by
  rw [permits,known_width,Inside.Channel.truth (type_back _) _,
    and_iff_right (List.length_take_le _ _),←CNF.evalTotal_get_internal,
    cutting,reconstructed x,ticket,arity]

end
end KnotRoundTrip.Next.Scope.Arity
