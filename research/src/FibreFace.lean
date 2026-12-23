import FibreClause

/-! For three compatible coordinate tests, a real cell lies
inside their disjunction exactly when one test is already forced.
Duplicated literals of the same sign cause no problem. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}

def hits (p : Space) (i : ℕ) (b : Bool) := p i=if b then 1 else 0
theorem realise (h : corner p u) (k : hits p i b) : u i=b := by
  cases b
  · exact (h _).1 k
  exact (h _).2 k

theorem false_corner (f : ℕ → Bool) (p : Space) :
    ∃ a, corner p a ∧ ∀ i, a i=f i → hits p i (f i) := by
  refine ⟨_,Flags.corner_of p (fun i => f i=false),fun i => ?_⟩
  cases k : f i <;> simp [Flags.co,k,hits]

theorem three (x : i=j → b=d) (y : i=k → b=e) (z : j=k → d=e) :
    (∀ a, corner p a → a i=b ∨ a j=d ∨ a k=e) ↔
      hits p i b ∨ hits p j d ∨ hits p k e := by
  constructor
  · intro h
    let f := fun v : ℕ => if v=i then b else if v=j then d else e
    have u : f i=b := by simp [f]
    have v : f j=d := by unfold f;split <;> grind
    have w : f k=e := by unfold f;split_ifs <;> grind
    obtain ⟨a,r,g⟩ := false_corner f p
    rcases h a r with t|t|t
    · exact .inl (u ▸ g i (t.trans u.symm))
    · exact .inr (.inl (v ▸ g j (t.trans v.symm)))
    exact .inr (.inr (w ▸ g k (t.trans w.symm)))
  intro h a t
  exact h.imp (realise t) (fun e => e.imp (realise t) (realise t))

theorem two (h : i≠j) :
    (∀ a, corner p a → a i=b ∨ a j=d) ↔ hits p i b ∨ hits p j d := by
  simpa only [or_self] using three (p:=p) (i:=i) (j:=j) (k:=j) (b:=b) (d:=d) (e:=d)
    (fun x => (h x).elim) (fun x => (h x).elim) (fun _ => rfl)

def fact (z : Bits) (p : Space) (x : Lit) := hits p (raw z x) x.sign
def partialBlock (z : Bits) (p : Space) (i : ℕ) (x y w : Lit) :=
  (fact z p x ∨ p (aux z i)=1) ∧
  (p (aux z i)=0 ∨ fact z p y ∨ p (aux z i+1)=1) ∧
  (p (aux z i+1)=0 ∨ fact z p w)

theorem conversion (h : (task z)[i]?=some [x,y,w]) :
    (∀ a, corner p a → block (panel z a) (base z+2*i) x y w) ↔
      partialBlock z p i x y w := by
  obtain ⟨u,v,q⟩ := distinct h
  have A := two (p:=p) (i:=raw z x) (j:=aux z i) (b:=x.sign) (d:=true) (by omega)
  have B := three (p:=p) (i:=aux z i) (j:=raw z y) (k:=aux z i+1)
    (b:=false) (d:=y.sign) (e:=true) (fun _ => by omega) (fun _ => by omega) (fun _ => by omega)
  have C := two (p:=p) (i:=aux z i+1) (j:=raw z w) (b:=false) (d:=w.sign) (by omega)
  have f (a : TotalAssignment) : panel z a (base z+2*i+1)=a (aux z i+1) := by
    unfold panel data Overall.Expand.inside skip aux addr
    congr 1;omega
  simp_rw [block,f]
  constructor
  · intro k
    exact ⟨A.mp (fun _ g => (k _ g).1),B.mp (fun _ g => (k _ g).2.1),
      C.mp (fun _ g => (k _ g).2.2)⟩
  exact fun k _ g => ⟨A.mpr k.1 _ g,B.mpr k.2.1 _ g,C.mpr k.2.2 _ g⟩

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
