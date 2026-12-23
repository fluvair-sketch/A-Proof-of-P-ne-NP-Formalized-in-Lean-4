import MeshBase

/-! Project to the REAL clique coordinates and to the DISCRETE
coordinates separately. The latter are projected before filling
faces. The orientation of the first coordinate is recorded explicitly. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers.Geo (cube Space corner)
open Flags (Graph text formula top)
open scoped ContinuousMap
variable {G : Graph} {w z v : W}

open Flags (base insertAt values site)
open Chambers.Geo (draw)
variable {s : Space} {i : ℕ} {a : TotalAssignment}

def dip (i : ℕ) : Space := fun j => if j≤ i then 1 else 0

theorem lift (s : Space) (h : s∈Flags.crown G) :
    ∃ v∈Flags.high G, v.1=s := by
  obtain ⟨u,i,l,m⟩ := h
  refine ⟨(s,dip i),⟨⟨u,⟨fun j => ?_,fun j t => by simp [dip,show ¬j≤ i from by omega]⟩,
    fun j _ => ?_⟩,by simp [dip]⟩,rfl⟩
  · change Flags.unit (dip i j)
    unfold dip Flags.unit;split <;> simp
  by_cases p : j=i
  · exact .inr (.inl (p.symm ▸ m))
  by_cases q : i<j
  · exact .inl (ite_eq_right (by omega))
  exact .inr (.inr (ite_eq_left (by omega)))

theorem image (G : Graph) (w : W) :
    values G (board w) '' cube (lock G (board w))=Flags.crown G := by
  rw [entire]
  ext x
  constructor
  · rintro ⟨p,h,rfl⟩;exact Flags.footprint (Flags.top_read h)
  intro h
  obtain ⟨v,t,r⟩ := lift _ h
  exact ⟨_,Flags.section_top t w true,(congrArg Prod.fst (Flags.scanned t.1 _ _ _)).trans r⟩

def oriented (G : Graph) (z : W) (a : TotalAssignment) : TotalAssignment :=
  fun i => if i<G.size then Flags.bit a z i else false
def raw (G : Graph) (z : W) (a : TotalAssignment) : TotalAssignment :=
  fun i => if i<G.size then a (site z i) else false

def reflected (a : TotalAssignment) : TotalAssignment :=
  fun i => if i=0 then !a i else a i
def mirror (p : Space) : Space := fun i => if i=0 then 1-p i else p i
def induced (S : Set TotalAssignment) := {x : Space |
   Chambers.Geo.unit x ∧ ∀ a, corner x a → a∈S}
def project (G : Graph) (z : W) := induced
  (raw G z '' {a | Chambers.vertex (lock G z) a})

theorem dual (G : Graph) (z : W) (a : TotalAssignment) :
    oriented G z a=reflected (raw G z a) := by
  funext i
  by_cases t : i=0
  · subst i;simp [oriented,reflected,raw,Flags.val_bit,G.pos]
  simp [oriented,reflected,raw,Flags.val_bit,t]

theorem reflect_twice (a : TotalAssignment) : reflected (reflected a)=a := by
  funext i;unfold reflected;split <;> simp
theorem mirror_twice (s : Space) : mirror (mirror s)=s := by
  funext i;unfold mirror;split <;> ring

theorem orient (G : Graph) (z : W) (a : TotalAssignment) :
    draw (oriented G z a)=values G z (draw a) := by
  funext i
  by_cases t : i<G.size
  · simp only [draw,oriented,values,ite_eq_left t,Flags.val_bit]
    split_ifs <;> first | rfl | simp_all
  simp [draw,values,oriented,t]

theorem read_corner (G : Graph) (z : W) (h : corner s a) :
    corner (values G z s) (oriented G z a) := by
  intro i
  by_cases t : i<G.size
  · rw [oriented,ite_eq_left t];exact Flags.maps h _ t
  simp [values,oriented,t]

theorem boolean (G : Graph) (w : W) (b : TotalAssignment) :
    b∈oriented G (board w) '' {a | Chambers.vertex (lock G (board w)) a} ↔
      draw b∈Flags.crown G := by
  constructor
  · rintro ⟨a,p,rfl⟩
    rw [orient,←image G w];exact ⟨_,Chambers.Geo.include_vertex p,rfl⟩
  intro p
  rw [←image G w] at p
  obtain ⟨u,c,t⟩ := p
  have r := read_corner G (board w) (Chambers.Geo.round u)
  rw [t] at r
  exact ⟨_,c.2 _ (Chambers.Geo.round u),
    funext fun i => Chambers.Geo.agree r i rfl⟩

end
end KnotRoundTrip.Next.Subdivision
