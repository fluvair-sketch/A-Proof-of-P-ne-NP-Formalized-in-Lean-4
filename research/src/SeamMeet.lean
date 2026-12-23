import SeamLower

/-! Collapse the initially low states to the contact. At any strict
intermediate switch value the clique bits are already the contact
and every other auxiliary coordinate is zero. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {y : Space} {a : Data} {v : Space×Space} {s : ℝ}

def joinAt (t : I) (a : Marked G) : Data :=
  ((Flags.bend (time t a) a.val.1.1,(wipe 1 a).1.2),a.val.2.1,1)

theorem bottom_wipe {a : Marked G} (p : g a.val=0) :
    (wipe 1 a).1.2=0 := by
  simp only [wipe,on_bottom p,Flags.done a.2.1.2.1]

theorem match_above {a : Marked G} (h : g a.val≠0) (t : I) :
    joinAt t a=wipe 1 a := by
  by_cases v : g a.val=1
  · rw [joinAt,on_top v,Flags.bend_start];rfl
  have f := (single a.property h v).1
  have e : Flags.bend (time t a) a.val.1.1=a.val.1.1 := by rw [f,Flags.still]
  rw [joinAt,e];rfl

theorem takes (t : I) (a : Marked G) : valid G false 0 (joinAt t a) := by
  by_cases h : g a.val=0
  · have v := low a.2 (by rw [h];norm_num)
    rw [joinAt,bottom_wipe h]
    exact ⟨Flags.neutral (Flags.cone a.2.1.1 _),a.2.2.1,one,⟨fun _ => ⟨v.1,rfl⟩,
      fun r => (r rfl).elim⟩,.inr rfl⟩
  rw [match_above h];exact wiped a 1

theorem third_step (G : Graph) : travel (web G false 0) (wipe (G:=G) 1) (joinAt 1) := by
  have h : Continuous (fun x : I×Marked G => x.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have p := wipe_c (G:=G) (t:=fun _ : I×Marked G => 1) continuous_const continuous_snd
  refine ⟨fun x => joinAt x.1 x.2,?_,fun x => takes x.1 x.2,?_,fun _ => rfl⟩
  · exact ((Flags.bend_c (time_c continuous_fst continuous_snd)
      (continuous_fst.comp (continuous_fst.comp h))).prodMk
      (continuous_snd.comp (continuous_fst.comp p))).prodMk
      ((continuous_fst.comp (continuous_snd.comp h)).prodMk continuous_const)
  intro a;simp only [joinAt,time_start,Flags.bend_start,wipe]

theorem arrived (a : Marked G) (u : g (joinAt 1 a)≠1) : quiet (joinAt 1 a).1 := by
  by_cases h : g a.val=0
  · simp only [joinAt,on_bottom h,Flags.bend_end,bottom_wipe h]
    exact ⟨rfl,fun _ _ => rfl⟩
  have l : g a.val≠1 := by
    intro e;apply u;rw [match_above h,wipe,on_top e,Flags.first];exact e
  have v := single a.2 h l
  rw [match_above h]
  exact ⟨v.1,fun i t => Flags.zeroed (v.2 i t) le_rfl _ _⟩

def climb (t : I) (a : Data) : Data :=
  (change a.1 (blend t (g a) 1),a.2.1,1)

theorem climb_c {T : Type*} [TopologicalSpace T] {t : T → I} {a : T → Data}
    (u : Continuous t) (p : Continuous a) : Continuous (fun x => climb (t x) (a x)) :=
  (change_c (continuous_fst.comp p) (Flags.blend_c (continuous_subtype_val.comp u)
    (proj_c.comp p) continuous_const)).prodMk
    ((continuous_fst.comp (continuous_snd.comp p)).prodMk continuous_const)

theorem boundary (p : valid G false 0 a) (h : g a≠1 → quiet a.1)
    (t : I) : valid G false 0 (climb t a) := by
  by_cases v : g a=1
  · have e : change a.1 (blend t (g a) 1)=a.1 := by
      rw [v,Flags.blend_fixed,←v];exact home _
    rw [climb,e]
    exact ⟨p.1,p.2.1,one,⟨fun k => (k v).elim,p.2.2.2.1.2⟩,.inr rfl⟩
  exact ⟨raise_ok (h v) (Flags.blend_good t.2 (tag_ok p) one) G,p.2.1,one,
    ⟨fun _ => ⟨(low p v).1,rfl⟩,fun _ _ => quiet_at (h v) _⟩,.inr rfl⟩

end
end KnotRoundTrip.Next.Seam
