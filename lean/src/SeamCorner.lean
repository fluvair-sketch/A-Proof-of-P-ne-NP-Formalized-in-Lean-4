import SeamCNF

/-! A control statement about all corners, not just Boolean
satisfiability. In the open strip 0<g<1 the constraint applies
in both directions. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

def readout (G : Graph) (z : W) (p : Space) : Data :=
  (read G z p,p (post G z),p (endAt G z))
def blank (G : Graph) (z : W) (p : Space) :=
  ∀ i, i<G.size → p (site z i)=0 ∧ p (wire G z (i+1))=0

theorem continuous_readout (G : Graph) (z : W) : Continuous (readout G z) :=
  (Flags.c_read G z).prodMk ((continuous_apply _).prodMk (continuous_apply _))
theorem toggle (G : Graph) (z : W) (p : Space) :
    g (readout G z p)=p 2 := Flags.zero_wire _ _ _

theorem quiet_iff (h : Flags.allowed G z p) :
    quiet (read G z p) ↔ blank G z p := by
  have e (i) (l : i<G.size) : (read G z p).1 i=base i ↔ p (site z i)=0 := by
    change Flags.values G z p i=base i ↔ _
    simp only [Flags.values,ite_eq_left l,base]
    split <;> constructor <;> intro u <;> linarith
  constructor
  · rintro ⟨f,q⟩ i l
    have a : Flags.slackAt G z p (i+1)=0 := q _ (Nat.succ_ne_zero _)
    exact ⟨(e i l).mp (congrFun f i), (Flags.seen h.1 l).symm.trans a⟩
  intro b
  constructor
  · funext j
    rcases lt_or_ge j G.size with l|l
    · exact (e j l).mpr (b _ l).1
    exact (h.2.1.1.2 j l).trans (ite_eq_right (by have := G.pos;omega)).symm
  intro j k
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero k
  by_cases v : i<G.size
  · exact (Flags.seen h.1 v).trans (b _ v).2
  exact h.2.2.1.2 _ (by omega)

theorem corner_join (v : Flags.allowed G z p)
    (h : ∀ a, corner p a → controls G d z a) : join d (readout G z p) := by
  rw [join,toggle]
  have f := (far G z).1
  constructor
  · intro e
    have s := (h _ (Flags.corner_of p (fun _ => False))).1 (by simp [Flags.co,e])
    have k := (h _ (Flags.corner_of p (fun i => i=post G z))).1
      (by simp [Flags.co,e,show 2≠post G z by omega])
    have h1 : p (endAt G z)=1 := by simpa [Flags.co] using s.2
    refine ⟨?_,h1⟩
    change p (post G z)=level d
    cases d
    · simpa [Flags.co,level] using k.1
    simpa [Flags.co,level] using s.1
  intro a b
  change p (post G z)≠1 at b
  have j := (h _ (Flags.corner_of p (fun i => i≠post G z))).2
    (by simp [Flags.co,a,show 2≠post G z by omega]) (by simp [Flags.co,b])
  apply (quiet_iff v).mpr
  intro i t
  simpa [Flags.co,(below z t).ne,(lowWire z t).ne] using j i t

theorem corner_controls {a : TotalAssignment} (v : Flags.allowed G z p)
    (u : join d (readout G z p)) (c : corner p a) : controls G d z a := by
  rw [join,toggle] at u
  constructor
  · intro h
    have n : p 2≠1 := fun e => Bool.false_ne_true (h.symm.trans ((c _).2 e))
    obtain ⟨m,t⟩ := u.1 n
    refine ⟨?_,(c _).2 t⟩
    cases d
    · exact (c _).1 m
    exact (c _).2 m
  intro h k
  have m := u.2 (fun e => Bool.false_ne_true (((c _).1 e).symm.trans h))
    (fun e => Bool.false_ne_true (k.symm.trans ((c _).2 e)))
  intro i l
  have r := (quiet_iff v).mp m i l
  exact ⟨(c _).1 r.1,(c _).1 r.2⟩

end
end KnotRoundTrip.Next.Seam
