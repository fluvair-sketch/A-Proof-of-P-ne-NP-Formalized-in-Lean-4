import SeamMeet

/-! A deformation to the entire high state space. The low points
are brought to the one permitted contact before raising the switch.
No global continuous choice of an arbitrary clique is made. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {y : Space} {a : Data} {v : Space×Space} {s : ℝ}

def lifted (a : Marked G) := climb 1 (joinAt 1 a)
theorem fourth_step (G : Graph) :
    travel (web G false 0) (joinAt (G:=G) 1) lifted := by
  refine ⟨fun x => climb x.1 (joinAt 1 x.2),
    climb_c continuous_fst ((third_step G).end_at.1.comp continuous_snd),
    fun x => boundary (takes 1 x.2) (arrived x.2) _,?_,fun _ => rfl⟩
  intro a
  have e : change (joinAt 1 a).1 (blend 0 (g (joinAt 1 a)) 1)=(joinAt 1 a).1 := by
    rw [show blend 0 (g (joinAt 1 a)) 1=(joinAt 1 a).1.2 0 from by simp [g,blend]]
    exact home _
  change climb 0 (joinAt 1 a)=joinAt 1 a
  simp only [climb,show ((0:I):ℝ)=0 from rfl,e]
  rfl

theorem at_one (a : Marked G) : g (lifted a)=1 := by
  simp [lifted,climb,change,g,blend]
theorem above (a : Marked G) : (lifted a).1∈high G :=
  ⟨((fourth_step G).end_at.2 a).1,at_one a⟩

def positive (a : Marked G) : Data := ((lifted a).1,1,1)
def slide (t : I) (a : Marked G) : Data :=
  ((lifted a).1,blend t (lifted a).2.1 1,1)

theorem slide_inside (t : I) (a : Marked G) : valid G false 0 (slide t a) := by
  have h : valid G false 0 (lifted a) := (fourth_step G).end_at.2 a
  refine ⟨h.1,Flags.blend_good t.2 h.2.1 one,one,
    ⟨fun x => (x (at_one a)).elim,fun v q => h.2.2.2.1.2 v ?_⟩,.inr rfl⟩
  exact fun e => q (by simp only [slide,e,Flags.blend_fixed])

theorem fifth_step (G : Graph) :
    travel (web G false 0) (lifted (G:=G)) positive := by
  have c : Continuous (fun x : I×Marked G => lifted x.2) :=
    (fourth_step G).end_at.1.comp continuous_snd
  refine ⟨fun x => slide x.1 x.2,(continuous_fst.comp c).prodMk
    ((Flags.blend_c (continuous_subtype_val.comp continuous_fst)
      (continuous_fst.comp (continuous_snd.comp c)) continuous_const).prodMk continuous_const),
    fun x => slide_inside _ _,?_,?_⟩
  · intro x;simp [slide,blend];rfl
  intro x;simp [slide,blend,positive]

theorem ascent (G : Graph) :
    travel (web G false 0) Subtype.val (positive (G:=G)) :=
  ((((first_step G).trans (second_step G)).trans (third_step G)).trans
    (fourth_step G)).trans (fifth_step G)

def project (G : Graph) : C(Marked G,↥(high G)) :=
  ⟨fun a => ⟨(lifted a).1,above _⟩,
    (continuous_fst.comp (fourth_step G).end_at.1).subtype_mk _⟩
def sectionAt (G : Graph) : C(↥(high G),Marked G) :=
  ⟨fun a => ⟨(a.1,1,1),upper a.2 _⟩,(continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

theorem fixed_high (a : Marked G) (h : g a.val=1) : (lifted a).1=a.val.1 := by
  have e : (joinAt 1 a).1=a.val.1 := by
    simp only [joinAt,on_top h,Flags.bend_start,wipe,Flags.first]
  have k : g (joinAt 1 a)=1 := (congrArg (fun x : Space×Space => x.2 0) e).trans h
  change change (joinAt 1 a).1 (blend _ _ _)=_
  rw [k,Flags.blend_fixed,e,←h]
  exact home _

def shape (G : Graph) : Marked G ≃ₕ ↥(high G) where
  toFun := project G
  invFun := sectionAt G
  left_inv := ((ascent G).pack (f:=ContinuousMap.id _) (g:=(sectionAt G).comp (project G))
    (fun _ => rfl) (fun _ => rfl)).symm
  right_inv := by
    have l : (project G).comp (sectionAt G)=ContinuousMap.id _ := by
      apply ContinuousMap.ext
      intro a;exact Subtype.ext (fixed_high (sectionAt G a) a.2.2)
    rw [l]

end
end KnotRoundTrip.Next.Seam
