import UWire

/-! The entire data braid is a product of commutators. Its action
is the identity on each commuting background, including mixed types.
On the other orbit the closing equation is exactly a fixed-point test. -/
namespace KnotRoundTrip.Next.Universal.Strand
open scoped Classical
noncomputable section
variable {I J : Type} (r : Route I) (i j : I) (p : J → I)
theorem joined (u v : Word J) :
    combine r i j p (u++v)=combine r i j p u++combine r i j p v :=
  List.flatMap_append

theorem reflected (w : Word J) :
    combine r i j p (opposite w)=(combine r i j p w).reverse := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [show opposite (t::w)=opposite w++[negate t] by simp [opposite],joined,ih]
    rcases t with ⟨a,b⟩
    cases b <;> simp [combine,letter,negate]

theorem abelian {x : Row I} (q : Abel x) (u v : Word J) :
    run (combine r i j p (comm u v)) x=x := by
  simp only [comm,joined,reflected]
  exact quiet q _ _

end
end KnotRoundTrip.Next.Universal.Strand

namespace KnotRoundTrip.Next.Universal.Wire
open Strand (Route run Path)
open KnotRoundTrip.Next.Universal.Small (Quiet shifted base)
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] (r : Route (Pin I))

def system (w : List (Net.Gate I)) : Path (Pin I) := w.flatMap (action r)

theorem fixed (w : List (Net.Gate I)) (x : Small.Tuple (Body I)) (h : Quiet x) :
    run (system r w) x=x := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [show system r (g::w)=action r g++system r w from rfl,Strand.cat,ih]
    exact Strand.abelian _ _ _ _ h _ _

theorem codes (w : List (Net.Gate I)) (s : Net.State I) :
    run (system r w) (base (slot s))=base (slot (Net.run w s)) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [show system r (g::w)=action r g++system r w from rfl,Strand.cat,ih,change,Net.cons]

theorem orbit (w : List (Net.Gate I)) (s : Net.State I) (p : S) :
    run (system r w) (shifted (slot s) p)=shifted (slot s) p ↔ Net.run w s=s := by
  change run _ (Small.move p ∘ base (slot s))=Small.move p ∘ base (slot s) ↔ _
  rw [Strand.shifted,codes]
  refine ⟨?_,fun e => by rw [e]⟩
  intro e
  exact faithful (funext fun i => Strand.inject p (congrFun e i))

end
end KnotRoundTrip.Next.Universal.Wire
