import QuartetArrows
import QuartetCentre

/-! Holonomy on the actual four-row family. Vertices are the windows (0,1,2), (0,1,H) and (0,2,H). A walk has only equality tests on shared columns. It carries no crossing signs or prescribed permutation. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {p : Key} {e d f : Bool}
abbrev Tour := Four × Four × Four × Four
structure Walk (F : Family) (j : ℕ) (p : Key) (d : Bool) (R : Tour) : Prop where
  source : F hub R.1 0=p.1
  label : F hub R.1 1=d
  through : F (left j p) R.2.1 0=p.1
  enter : F (left j p) R.2.1 1=F hub R.1 1
  keep : F (right j p) R.2.2.1 0=p.1
  hand : F (left j p) R.2.1 (gateH j p)=F (right j p) R.2.2.1 (gateH j p)
  sink : F hub R.2.2.2 0=p.1
  exit : F hub R.2.2.2 2=F (right j p) R.2.2.1 2
def passage (F : Family) (j : ℕ) (p : Key) (d f : Bool) :=
  ∃ R, Walk F j p d R ∧ F hub R.2.2.2 1=f
def step (p : Key) (d : Bool) := p.2.2 ^^ !(d ^^ p.2.1)
def twist (e : Bool) (p : Key) := decide ((p.1 ^^ p.2.1 ^^ p.2.2)=e)

theorem forced_step (g : j<Tandem.span z) (h : Local z F) (l : low F j)
    {R : Tour} (r : Walk F j p d R) :
    F (right j p) R.2.2.1 2=step p d := by
  have w := (middle_arrow g h l p _ _ r.through r.keep).mp r.hand
  rw [r.enter,r.label] at w
  exact w

theorem unique (g : j<Tandem.span z) (h : Local z F) (l : low F j)
    (p : Key) (d : Bool) : ∃! R, Walk F j p d R := by
  obtain ⟨a,b,_,_⟩ := square g h l p d
  obtain ⟨_,_,c,k⟩ := square g h l p (step p d)
  obtain ⟨i,⟨x,u⟩,m⟩ := a
  obtain ⟨s,⟨y,v⟩,n⟩ := b
  obtain ⟨t,⟨r,w⟩,o⟩ := c
  obtain ⟨j',⟨q,e⟩,b'⟩ := k
  refine ⟨(i,s,t,j'),⟨x,u,y,v.trans u.symm,r,?_,q,e.trans w.symm⟩,?_⟩
  · exact (middle_arrow g h l p _ _ y r).mpr (by rw [v];exact w)
  intro R f
  have v' := forced_step g h l f
  exact Prod.ext (m _ ⟨f.source,f.label⟩)
    (Prod.ext (n _ ⟨f.through,f.enter.trans f.label⟩)
      (Prod.ext (o _ ⟨f.keep,v'⟩) (b' _ ⟨f.sink,f.exit.trans v'⟩)))

theorem bit_law (p : Key) (e d f : Bool) :
    (p.1 ^^ f ^^ e)=step p d ↔ f=(d ^^ twist e p) := by
  exact (by decide : ∀ (p : Key) (e d f : Bool),
    (p.1 ^^ f ^^ e)=step p d ↔ f=(d ^^ twist e p)) p e d f

theorem transport (g : j<Tandem.span z) (h : Local z F) (l : low F j)
    (q : parity F e) (p : Key) (d f : Bool) :
    passage F j p d f ↔ f=(d ^^ twist e p) := by
  have law {R} (r : Walk F j p d R) : F hub R.2.2.2 1=(d ^^ twist e p) := by
    apply (bit_law p e d _).mp
    rw [←r.sink,←q R.2.2.2,r.exit]
    exact forced_step g h l r
  refine ⟨fun ⟨_,k,t⟩ => t.symm.trans (law k),fun eq => ?_⟩
  obtain ⟨R,r⟩ := (unique g h l p d).exists
  exact ⟨R,r,(law r).trans eq.symm⟩

theorem same_sheet (g : j<Tandem.span z) (h : Local z F) (l : low F j)
    (q : parity F e) {R} (r : Walk F j p d R) :
    R.1=R.2.2.2 ↔ twist e p=false := by
  have f := (transport g h l q p d _).mp ⟨R,r,rfl⟩
  constructor
  · intro u
    rw [←u,r.label] at f
    exact (by decide : ∀ v w : Bool, v=(v ^^ w) → w=false) _ _ f
  intro y
  rw [y,Bool.xor_false] at f
  exact (square g h l p d).1.unique ⟨r.source,r.label⟩ ⟨r.sink,f⟩

end
end KnotRoundTrip.Next.AnyTicket.Quartet
