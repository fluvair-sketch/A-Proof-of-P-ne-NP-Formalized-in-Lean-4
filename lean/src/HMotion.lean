import HProjection
import SSites

/-! A protected data program with one binary selector. Inputs may
differ on arbitrarily many initial bits. Every reserved strand must
have initial value zero in both, but is otherwise completely ordinary. -/
namespace KnotRoundTrip.Next.Universal.Hide
open KnotRoundTrip.Next.Universal.Small (Tuple Shade Test F Aux live move)
open Switch (Ways twist update after applyTests compatible values desired)
open Strand (Path run)
open Tester (includeData trace glue)
open scoped Classical
noncomputable section
variable {I : Type} (r : Ways I) (L : List (Test I)) (d : Path (Name I))
  (n : ℕ) (f : ℕ → I) (l h : I → Bool) (s : Bool)

def path : Path (Name I ⊕ Test I) :=
  includeData d ++ includeData (twist s).reverse ++ trace r (post n f l h) L ++
  includeData (twist s) ++ trace r (pre n f) L

def closure : Small.Seam I := fun u v =>
  run (path r L d n f l h s) (glue u v)=glue u v

theorem walk (nd : L.Nodup) (full : ∀ j,j∈L)
    (u : Tuple I) (v : Aux I) (blank : ∀ j,live (v j)=false) :
    run (path r L d n f l h s) (glue u v)=
    glue (run d u) (fun j => move (word n f l h s u j) (v j)) := by
  have pass : ∀ j, live (update (pre n f) u v j)=false := by
    intro j;rw [update,Tester.remains,blank]
  simp only [path,Strand.cat]
  rw [applyTests _ _ nd full _ _ _ blank,Tester.dataOnly,applyTests _ _ nd full _ _ _ pass,
    Tester.dataOnly,Strand.reverse,Tester.dataOnly]
  apply congrArg (glue (run d u))
  funext j;rw [update,update,Small.times];rfl

theorem agreement (nd : L.Nodup) (full : ∀ j,j∈L) :
    compatible (word n f l h s) (closure r L d n f l h s) (fun u => run d u=u) := by
  intro u v blank
  rw [closure,walk _ _ _ _ _ _ _ _ nd full _ _ blank]
  constructor
  · intro t;exact ⟨funext fun i => congrFun t (.inl i),fun j => congrFun t (.inr j)⟩
  rintro ⟨a,b⟩;rw [a,funext b]

theorem two :
    Switch.twoSites (path r L d n f l h false) (path r L d n f l h true) := by
  let a : Name I ⊕ Test I := .inl (.inl 0)
  let b : Name I ⊕ Test I := .inl (.inl 1)
  refine ⟨includeData d++[(a,b)],trace r (post n f l h) L,
    [(a,b)]++trace r (pre n f) L,a,b,by simp [a,b],?_,?_⟩ <;>
    simp [path,twist,Tester.includeData,a,b,List.append_assoc]

variable {J : Type} [Fintype J] (t : Tally.Layout J) (w : List (Net.Gate J))
  (u v : Net.State J) (tags : ℕ → Wire.Body J)

def number := Small.countAll (closure t.through t.order (Wire.system t.route w) n tags (values u) (values v) s)
theorem counts (z : zeros n tags (values u) (values v)) :
    let a := if s then v else u
    (number n s t w u v tags:F)=if Net.run w a=a then 6 else 1 := by
  dsimp only
  have e := Switch.signal (idx:=desired s (values u) (values v)) (Wire.width J).2.2
    (agreement t.through t.order (Wire.system t.route w) n tags (values u) (values v) s
      t.unique t.complete)
    (fun x => product _ _ _ _ _ x z) (Wire.fixed t.route w)
    (Net.run w (if s then v else u)=(if s then v else u))
    (by rw [Switch.choose];exact Wire.orbit t.route w _)
  by_cases j : Net.run w (if s then v else u)=(if s then v else u) <;>
    simpa only [j,ite_true,ite_false,number] using e

end
end KnotRoundTrip.Next.Universal.Hide
