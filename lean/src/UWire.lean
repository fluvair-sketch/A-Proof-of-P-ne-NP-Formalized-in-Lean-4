import UBlock
import UNet
import Mathlib.Data.Fintype.Prod

/-! The target is disjoint from both controls. The physical motion
of the active portion depends on the list of gates, not the input
values. Padding is at most nine unused strands. -/
namespace KnotRoundTrip.Next.Universal.Wire
open KnotRoundTrip.Next.Universal.Small (Shade flux move base shifted)
open Strand (put run combine Route Path)
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I]

def pad (I : Type) [Fintype I] := (5+8*Fintype.card I)%10
abbrev Body (I : Type) [Fintype I] := (I × Bool) ⊕ Fin (pad I)
abbrev Pin (I : Type) [Fintype I] := Name (Body I)

theorem width (I : Type) [Fintype I] :
    Fintype.card (Pin I)=5+2*Fintype.card I+pad I ∧
    pad I<10 ∧ 10∣Fintype.card (Pin I) := by
  have eq : Fintype.card (Pin I)=5+2*Fintype.card I+pad I := by
    simp only [Pin,Name,Body,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,
      Fintype.card_fin];omega
  refine ⟨eq,by unfold pad;omega,?_⟩
  rw [eq];unfold pad;omega

def bus (a : I) (b : Bool) : Pin I := .inr (.inl (a,b))
def slot (x : Net.State I) : Body I → Fin 5 :=
  Sum.elim (fun j => if x j.1 then 2 else 0) (fun _ => 0)
def painted (z : Bool) : Shade :=
  .inl ⟨bit z,by cases z;exact Frame.reference.tag 0;exact Frame.reference.tag 2⟩

theorem cell (s : Net.State I) (i : I) (k : Bool) :
    base (slot s) (bus i k)=painted (s i) := by
  apply Small.code
  change ref (if s i then 2 else 0)=bit (s i)
  cases s i <;> rfl

theorem faithful : Function.Injective (fun s : Net.State I => base (slot s)) := by
  intro s t e
  funext i
  have h : base (slot s) (bus i false)=base (slot t) (bus i false) := congrFun e _
  rw [cell,cell] at h
  exact injective (congrArg flux h)

theorem insert (s : Net.State I) (i : I) (z : Bool) :
    put (bus i false) (bus i true) (base (slot s)) (painted z)=
      base (slot (fun j => if j=i then z else s j)) := by
  funext j
  rcases j with j|(⟨k,b⟩|j)
  · simp only [put,bus,Sum.inl_ne_inr,or_self,ite_false];rfl
  · change put _ _ _ _ (bus k b)=base _ (bus k b)
    rw [put,cell,cell]
    cases b <;> by_cases h : k=i <;> simp [bus,h]
  simp only [put,bus,Sum.inr.injEq,Sum.inr_ne_inl,or_self,ite_false];rfl

def picker (g : Net.Gate I) : Name Bool → Pin I :=
  Sum.elim Sum.inl (fun b => bus (if b then g.b else g.a) false)
theorem away (g : Net.Gate I) (u : Name Bool) (b : Bool) : picker g u≠bus g.t b := by
  rcases u with i|(_|_) <;> simp [picker,bus,g.ha,g.hb]
theorem read (g : Net.Gate I) (s : Net.State I) :
    (fun i => flux (base (slot s) (picker g i))) =
      colors (fun v => if v then s g.b else s g.a) := by
  funext i
  rcases i with i|(_|_)
  · rfl
  · exact congrArg flux (cell _ g.a false)
  exact congrArg flux (cell _ g.b false)

variable (r : Route (Pin I))
def action (g : Net.Gate I) := combine r (bus g.t false) (bus g.t true) (picker g)
    (toffoli false true)

theorem change (g : Net.Gate I) (s : Net.State I) :
    run (action r g) (base (slot s))=base (slot (Net.turn g s)) := by
  let a := bus g.t false
  let b := bus g.t true
  let x := base (slot s)
  have ab : a≠b := by simp [a,b,bus]
  have m : put a b x (painted (s g.t))=x := by
    rw [insert]
    exact congrArg (fun v => base (slot v)) (by funext i;split <;> simp_all)
  have h := Strand.read r a b (picker g) x (painted (s g.t)) (toffoli false true) ab
    (fun u _ => ⟨away _ _ _,away _ _ _⟩)
  rw [m] at h
  refine h.trans ?_
  unfold x a b
  rw [read]
  let v := fun c : Bool => if c then s g.b else s g.a
  let z := s g.t ^^ (s g.a && s g.b)
  have step : move (value (colors v) (toffoli false true)) (painted (s g.t))=painted z := by
    apply Small.code
    rw [Small.tracks]
    exact execute v false true _
  rw [step,insert]
  apply congrArg (fun u => base (slot u))
  funext i
  by_cases e : i=g.t <;> simp [Net.turn,z,e]

end
end KnotRoundTrip.Next.Universal.Wire
