import OrderPath

/-! Stack any signed sequence, with its two starting positions
specified. Path.trans glues matching ends continuously, in the
actual solution space. Closure type uses the usual B₂ convention
for the designated two-coordinate projection. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical
noncomputable section

abbrev Pair := Space × Space
def pairAt (s : Bool) : Pair :=
  if s then (peakPoint,base true) else (base true,peakPoint)
def validAt (w : W) (p : Pair) :=
  p.1∈after true (Free.board w) 0 ∧ p.2∈after true (Free.board w) 0 ∧ p.1≠p.2
def leg (w : W) (s b : Bool) : _root_.Path (pairAt s) (pairAt (!s)) where
  toFun := if s then fun t => (v w b t,u w b t) else fun t => (u w b t,v w b t)
  continuous_toFun := by
    obtain ⟨p,q⟩ := (both w b).paths
    cases s
    · exact p.prodMk q
    exact q.prodMk p
  source' := by cases s <;> simp [pairAt,(both w b).source]
  target' := by cases s <;> simp [pairAt,(both w b).target]

theorem leg_ok (w : W) (s b : Bool) (t : I) : validAt w (leg w s b t) := by
  have p := both w b
  obtain ⟨h,k⟩ := p.admissible t
  cases s
  · exact ⟨h,k,p.space t⟩
  exact ⟨k,h,(p.space t).symm⟩

def finish : Bool → B2.Diagram → Bool
  | s,[] => s
  | s,_::l => finish (!s) l
def follow (w : W) : (s : Bool) → (l : B2.Diagram) →
    _root_.Path (pairAt s) (pairAt (finish s l))
  | _,[] => _root_.Path.refl _
  | s,b::l => (leg w s b).trans (follow w (!s) l)

theorem stays (w : W) (s : Bool) (l : B2.Diagram) (t : I) : validAt w (follow w s l t) := by
  induction l generalizing s t with
  | nil =>
    have v := leg_ok w s false 0
    rw [_root_.Path.source] at v;exact v
  | cons b l ih =>
    change validAt w (((leg w s b).trans (follow w (!s) l)) t)
    rw [_root_.Path.trans_apply]
    split
    · exact leg_ok _ _ _ _
    exact ih _ _

theorem swap (l : B2.Diagram) (s : Bool) :
    finish s l=(s ^^ decide (B2.swap (B2.exp l))) := by
  have eq : (s ^^ decide (B2.swap (B2.exp l)))=(s ^^ decide (l.length%2=1)) := by
    apply congrArg (s ^^ ·)
    apply decide_eq_decide.mpr
    rw [B2.swap,B2.endpoint];omega
  rw [eq]
  clear eq
  induction l generalizing s with
  | nil => cases s <;> rfl
  | cons b l ih =>
    rw [finish,ih,List.length_cons]
    by_cases h : l.length%2=1
    · have j : (l.length+1)%2≠1 := by omega
      simp [h,j]
    have j : (l.length+1)%2=1 := by omega
    simp [h,j]

theorem controls (w : W) :
    (∀ l : B2.Diagram, ∀ t, validAt w (follow w false l t)) ∧
    (∀ l : B2.Diagram, finish false l=false ↔ B2.same (B2.exp l)) ∧
    (∀ b, Twist w b) ∧
    B2.exp []=0 ∧ B2.exp [true]=1 ∧ B2.exp [true,true]=2 ∧
    B2.exp [true,true,true]=3 ∧ B2.exp [true,false]=0 ∧
    B2.exp [false,false] = -2 ∧ B2.exp [false,false,false] = -3 := by
  refine ⟨stays w false,fun l => ?_,both w,by decide⟩
  rw [swap,B2.swap,B2.same]
  simp only [Bool.false_xor,decide_eq_false_iff_not];omega

end
end KnotRoundTrip.Next.Spot.Ordered
