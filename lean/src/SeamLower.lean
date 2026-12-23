import SeamFree

/-! In version A, g is the actual switch. At g=0 first remove
the auxiliary bits and then reset the clique. At g=1 the high
coordinates must be preserved. At an intermediate value of g
the contact rule already forces the distinguished singleton. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {y : Space} {a : Data} {v : Space×Space} {s : ℝ}

abbrev Marked (G : Graph) := Web G false 0

def marker (t : I) (a : Data) : Data := (a.1,a.2.1,blend t a.2.2 1)
def initial (a : Data) : Data := (a.1,a.2.1,1)

theorem first_step (G : Graph) :
    travel (web G false 0) Subtype.val (fun a : Marked G => initial a.val) := by
  have c : Continuous (fun x : I×Marked G => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  refine ⟨fun x => marker x.1 x.2.val,
    (continuous_fst.comp c).prodMk
      ((continuous_fst.comp (continuous_snd.comp c)).prodMk
        (Flags.blend_c (continuous_subtype_val.comp continuous_fst)
          (continuous_snd.comp (continuous_snd.comp c)) continuous_const)),?_,
    fun _ => by simp [marker,blend],fun _ => by simp [marker,blend,initial]⟩
  rintro ⟨t,a⟩
  have h : valid G false 0 a.val := a.2
  refine ⟨h.1,h.2.1,Flags.blend_good t.2 h.2.2.1 one,⟨fun l => ?_,h.2.2.2.1.2⟩,.inr rfl⟩
  have e := low h l
  exact ⟨e.1,by simp [marker,e.2,Flags.blend_fixed]⟩

def time (t : I) (a : Marked G) : I :=
  ⟨(t:ℝ)*(1-g a.val),mul_nonneg t.2.1 (sub_nonneg.mpr (tag_ok a.2).2),
    mul_le_one₀ t.2.2 (sub_nonneg.mpr (tag_ok a.2).2) (sub_le_self _ (tag_ok a.2).1)⟩
theorem time_c {T : Type*} [TopologicalSpace T] {t : T → I} {a : T → Marked G}
    (u : Continuous t) (p : Continuous a) : Continuous (fun x => time (t x) (a x)) :=
  ((continuous_subtype_val.comp u).mul
    (continuous_const.sub (proj_c.comp (continuous_subtype_val.comp p)))).subtype_mk _
theorem time_start (a : Marked G) : time 0 a=0 := Subtype.ext (zero_mul _)
theorem on_top {a : Marked G} (h : g a.val=1) (t : I) : time t a=0 := by
  apply Subtype.ext;change (t:ℝ)*(1-g a.val)=0;rw [h,sub_self,mul_zero]
theorem on_bottom {a : Marked G} (h : g a.val=0) (t : I) : time t a=t := by
  apply Subtype.ext;change (t:ℝ)*(1-g a.val)=_;rw [h,sub_zero,mul_one]

def wipe (t : I) (a : Marked G) : Data :=
  ((a.val.1.1,Flags.drain G (time t a) a.val.1.2 0),a.val.2.1,1)

theorem wiped (a : Marked G) (t : I) : valid G false 0 (wipe t a) := by
  have h : valid G false 0 a.val := a.2
  by_cases u : g a.val=1
  · have e : wipe t a=initial a.val := by rw [wipe,on_top u,Flags.first];rfl
    rw [e];exact (first_step G).end_at.2 a
  have l := low h u
  refine ⟨⟨h.1.1,Flags.down h.1.2 _⟩,h.2.1,one,
    ⟨fun _ => ⟨l.1,rfl⟩,fun y _ => ?_⟩,.inr rfl⟩
  have m : g a.val≠0 := fun e => y (Flags.zeroed e le_rfl _ _)
  have b := single h m u
  exact ⟨b.1,fun i r => Flags.zeroed (b.2 i r) le_rfl _ _⟩

theorem wipe_c {T : Type*} [TopologicalSpace T] {t : T → I} {a : T → Marked G}
    (u : Continuous t) (p : Continuous a) : Continuous (fun x => wipe (t x) (a x)) := by
  have c := continuous_subtype_val.comp p
  have v := continuous_fst.comp c
  exact ((continuous_fst.comp v).prodMk (Flags.drain_c G (time_c u p)
    (continuous_snd.comp v) continuous_const)).prodMk
    ((continuous_fst.comp (continuous_snd.comp c)).prodMk continuous_const)

theorem second_step (G : Graph) :
    travel (web G false 0) (fun a : Marked G => initial a.val) (wipe 1) :=
  ⟨fun x => wipe x.1 x.2,wipe_c continuous_fst continuous_snd,fun x => wiped _ _,
    fun a => by simp only [wipe,time_start,Flags.first,initial],fun _ => rfl⟩

end
end KnotRoundTrip.Next.Seam
