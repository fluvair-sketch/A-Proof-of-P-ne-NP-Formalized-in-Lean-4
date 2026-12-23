import FlagCNF

/-! Read two groups of coordinates from real points. The max/min
choices of corners below handle many forbidden edges all at once.
The OR chain has its own one-step corner test. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}

def values (G : Graph) (z : W) (p : Space) : Space := fun i =>
  if i<G.size then (if i=0 then 1-p (site z i) else p (site z i)) else 0
def slackAt (G : Graph) (z : W) (p : Space) : Space := fun i =>
  if i<G.size then p (wire G z i) else 0
def read (G : Graph) (z : W) (p : Space) := (values G z p,slackAt G z p)
def allowed (G : Graph) (z : W) (p : Space) :=
  p (wire G z G.size)=0 ∧ read G z p∈model G

theorem zero_wire (G : Graph) (z : W) (p : Space) : slackAt G z p 0=p 2 :=
  ite_eq_left G.pos
theorem seen (s : p (wire G z G.size)=0) (u : i≤G.size) :
    slackAt G z p i=p (wire G z i) := by
  rcases u.eq_or_lt with rfl|t
  · rw [slackAt,ite_eq_right (lt_irrefl _),s]
  exact ite_eq_left t

theorem c_values (G : Graph) (z : W) : Continuous (values G z) := by
  refine continuous_pi fun i => ?_
  unfold values
  split_ifs <;> first | exact continuous_const | exact continuous_apply _ |
    exact continuous_const.sub (continuous_apply _)
theorem c_slack (G : Graph) (z : W) : Continuous (slackAt G z) := by
  refine continuous_pi fun i => ?_
  unfold slackAt
  split_ifs <;> first | exact continuous_const | exact continuous_apply _
theorem c_read (G : Graph) (z : W) : Continuous (read G z) :=
  (c_values G z).prodMk (c_slack G z)

theorem limits (G : Graph) (z : W) (v : Chambers.Geo.unit p) :
    fits G (values G z p) ∧ fits G (slackAt G z p) := by
  refine ⟨⟨fun i => ?_,fun _ e => ite_eq_right (not_lt.mpr e)⟩,
    ⟨fun i => ?_,fun _ e => ite_eq_right (not_lt.mpr e)⟩⟩
  · have h := v (site z i)
    unfold values unit;split_ifs <;> constructor <;> linarith
  have h := v (wire G z i)
  unfold slackAt unit;split_ifs <;> constructor <;> linarith

def co (p : Space) (m : ℕ → Prop) : TotalAssignment :=
  fun i => if m i then decide (p i≠0) else decide (p i=1)

theorem corner_of (p : Space) (m : ℕ → Prop) : corner p (co p m) := by
  intro i
  constructor <;> intro t <;> simp [co,t]

theorem maximum (p : Space) (z : W) (t : i<G.size) :
    bit (co p (fun k => k≠site z 0)) z i=true ↔ values G z p i≠0 := by
  rw [val_bit,values,ite_eq_left t]
  by_cases e : i=0
  · subst i
    simp only [ite_true,co,ne_eq,not_true_eq_false,ite_false,Bool.not_eq_true',
      decide_eq_false_iff_not,sub_eq_zero]
    exact not_congr eq_comm
  have v : site z i≠site z 0 := by unfold site;omega
  simp [co,e,v]

def probe (G : Graph) (z : W) (i : ℕ) := fun k => k=wire G z i ∨ k=site z 0

theorem inspect (p : Space) (z : W) (t : i<G.size) :
    let a := co p (probe G z i)
    (a (wire G z i)=true ↔ p (wire G z i)≠0) ∧
    (bit a z i=true ↔ values G z p i=1) ∧
    (a (wire G z (i+1))=true ↔ p (wire G z (i+1))=1) := by
  have l := separate G z i
  have r := away z G.pos (i+1)
  have s := away z t i
  refine ⟨by simp [co,probe],?_,by simp [co,probe,l.symm,r.symm]⟩
  rw [val_bit,values,ite_eq_left t]
  by_cases e : i=0
  · subst i
    simp [co,probe]
  have v : site z i≠site z 0 := by unfold site;omega
  simp [co,probe,e,v,s]

theorem maps (c : corner p a) (z : W) (l : i<G.size) :
    (values G z p i=0 → bit a z i=false) ∧ (values G z p i=1 → bit a z i=true) := by
  have t := c (site z i)
  rw [val_bit,values,ite_eq_left l]
  split
  · exact ⟨fun g => by rw [t.2 (by linarith)];rfl,fun g => by rw [t.1 (by linarith)];rfl⟩
  exact t

end
end KnotRoundTrip.Next.Flags
