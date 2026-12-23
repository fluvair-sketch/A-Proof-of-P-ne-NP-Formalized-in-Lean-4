import SMeasure
import SSum

/-! A fixed projection. The reference twist and its inverse are the
only two places where the over/under decision depends on the switch.
Both have the same two crossing sites in either position. -/
namespace KnotRoundTrip.Next.Universal.Switch
open KnotRoundTrip.Next.Universal.Small (Tuple data Shade flux Test F live move Aux)
open Tester (glue includeData trace)
open Strand (Path run)
open scoped Classical
noncomputable section

variable {I : Type}
abbrev Ways (I : Type) := Tester.Routes (Name I) (Test I)

def update (w : Test I → Word (Name I)) (u : Tuple I) (v : Aux I) : Aux I :=
  fun j => move (value (data u) (w j)) (v j)

theorem applyTests (r : Ways I) (L : List (Test I)) (nd : L.Nodup) (full : ∀ j, j∈L)
    (w : Test I → Word (Name I)) (u : Tuple I) (v : Aux I) (blank : ∀ j, live (v j)=false) :
    run (trace r w L) (glue u v)=glue u (update w u v) := by
  rw [Tester.scan _ _ _ _ _ nd blank]
  exact congrArg (glue u) (funext fun j => ite_eq_left (full j))

variable (r : Ways I) (L : List (Test I)) (d : Path (Name I)) (l h : I → Bool) (s : Bool)

def path : Path (Name I ⊕ Test I) :=
  includeData d ++ includeData (twist s).reverse ++ trace r (during l h) L ++
    includeData (twist s) ++ trace r before L

def closure : Small.Seam I := fun u v =>
  run (path r L d l h s) (glue u v)=glue u v

theorem action (nd : L.Nodup) (full : ∀ j, j∈L)
    (u : Tuple I) (v : Aux I) (blank : ∀ j, live (v j)=false) :
    run (path r L d l h s) (glue u v)=
    glue (run d u) (fun j => move (effect l h s u j) (v j)) := by
  have pass : ∀ j, live (update before u v j)=false := by
    intro j;rw [update,Tester.remains,blank]
  simp only [path,Strand.cat]
  rw [applyTests _ _ nd full _ _ _ blank,Tester.dataOnly,applyTests _ _ nd full _ _ _ pass,
    Tester.dataOnly,Strand.reverse,Tester.dataOnly]
  apply congrArg (glue (run d u))
  funext j
  rw [update,update,Small.times]
  rfl

theorem agreement (nd : L.Nodup) (full : ∀ j,j∈L) :
    compatible (effect l h s) (closure r L d l h s) (fun u => run d u=u) := by
  intro u v blank
  rw [closure,action _ _ _ _ _ _ nd full _ _ blank]
  constructor
  · intro t;exact ⟨funext fun i => congrFun t (.inl i),fun j => congrFun t (.inr j)⟩
  rintro ⟨a,b⟩;rw [a,funext b]

variable {J : Type} [Fintype J]
def values (a : Net.State J) : Wire.Body J → Bool := Sum.elim (fun u => a u.1) (fun _ => false)
def traceTwo (t : Tally.Layout J) (w : List (Net.Gate J)) (a b : Net.State J) (v : Bool) :=
  closure t.through t.order (Wire.system t.route w) (values a) (values b) v
def number (t : Tally.Layout J) (w : List (Net.Gate J)) (a b : Net.State J) (v : Bool) :=
  Small.countAll (traceTwo t w a b v)
theorem choose (a b : Net.State J) (v : Bool) :
    desired v (values a) (values b)=Wire.slot (if v then b else a) := by
  funext i
  rcases i with ⟨i,k⟩|k <;> cases v <;> rfl

theorem mod11 (t : Tally.Layout J) (w : List (Net.Gate J)) (a b : Net.State J) (v : Bool) :
    let u := if v then b else a
    (number t w a b v:F)=if Net.run w u=u then 6 else 1 := by
  dsimp only
  have e := signal (idx:=desired v (values a) (values b)) (Wire.width J).2.2
    (agreement t.through t.order (Wire.system t.route w) (values a) (values b) v
      t.unique t.complete)
    (fun u => measure (values a) (values b) v u) (Wire.fixed t.route w)
    (Net.run w (if v then b else a)=(if v then b else a))
    (by rw [choose];exact Wire.orbit t.route w _)
  by_cases h : Net.run w (if v then b else a)=(if v then b else a) <;>
    simpa only [h,ite_true,ite_false,number,traceTwo] using e

end
end KnotRoundTrip.Next.Universal.Switch
