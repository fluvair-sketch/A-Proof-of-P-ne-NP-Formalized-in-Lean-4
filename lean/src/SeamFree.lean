import SeamTravel

/-! In B every high state can reach the low chamber. Over any
nonzero projection, both versions have the same contractibility.
The constant b is permitted everywhere in these cases. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {y : Space} {a : Data} {v : Space×Space} {s : ℝ}

def fixed (d : Bool) (v : Space×Space) : Data := (v,level d,1)
def simple (d : Bool) (y : Space) := d=true ∨ y≠0

theorem pass (u : simple d y) (m : v∈model G) (l : v.2 0=0 ∨ y=0) :
    valid G d y (fixed d v) := by
  refine ⟨m,level_ok _,⟨zero_le_one,le_rfl⟩,⟨fun _ => ⟨rfl,rfl⟩,?_⟩,l⟩
  intro h b
  have e : d=true := u.resolve_right (not_not.mpr (l.resolve_left h))
  exact (b (show level d=1 by rw [e];rfl)).elim

theorem one : unit 1 := ⟨zero_le_one,le_rfl⟩
theorem zero : unit 0 := ⟨le_rfl,zero_le_one⟩
def prepare (d : Bool) (t : I) (a : Data) : Data :=
  (a.1,blend t a.2.1 (level d),blend t a.2.2 1)

theorem prep_ok (h : valid G d y a) (u : simple d y) (t : I) :
    valid G d y (prepare d t a) := by
  refine ⟨h.1,Flags.blend_good t.2 h.2.1 (level_ok _),Flags.blend_good t.2 h.2.2.1 one,
    ⟨fun r => ?_,fun b r => h.2.2.2.1.2 b ?_⟩,h.2.2.2.2⟩
  · obtain ⟨l,p⟩ := low h r
    simp [prepare,l,p,Flags.blend_fixed]
  intro e
  have k := u.resolve_right (not_not.mpr (h.2.2.2.2.resolve_left b))
  exact r (by simp [prepare,e,k,level,Flags.blend_fixed])

theorem prepare_path (G : Graph) (u : simple d y) :
    travel (web G d y) Subtype.val (fun x : Web G d y => fixed d x.val.1) := by
  have c : Continuous (fun t : I×Web G d y => t.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have l : Continuous (fun t : I×Web G d y => (t.1:ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  refine ⟨fun t => prepare d t.1 t.2.val,(continuous_fst.comp c).prodMk
    ((Flags.blend_c l (continuous_fst.comp (continuous_snd.comp c)) continuous_const).prodMk
      (Flags.blend_c l (continuous_snd.comp (continuous_snd.comp c)) continuous_const)),
    fun t => prep_ok t.2.property u t.1,?_,?_⟩
  · intro a;simp [prepare,blend]
  intro a;simp [prepare,blend,fixed]

theorem drain_path (G : Graph) (u : simple d y) :
    travel (web G d y) (fun x : Web G d y => fixed d x.val.1)
      (fun x : Web G d y => fixed d (x.val.1.1,0)) := by
  have c : Continuous (fun t : I×Web G d y => t.2.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
  refine ⟨fun t => fixed d (t.2.val.1.1,Flags.drain G t.1 t.2.val.1.2 0),
    ((continuous_fst.comp c).prodMk (Flags.drain_c G continuous_fst
      (continuous_snd.comp c) continuous_const)).prodMk continuous_const,?_,?_,?_⟩
  · rintro ⟨t,a⟩
    exact pass u ⟨a.2.1.1,Flags.down a.2.1.2 t⟩
      (a.property.2.2.2.2.imp_left (fun e => Flags.zeroed e le_rfl G t))
  · intro a;simp only [Flags.first]
  intro a;simp only [Flags.done a.2.1.2.1]

theorem bend_path (G : Graph) (u : simple d y) :
    travel (web G d y) (fun x : Web G d y => fixed d (x.val.1.1,0))
      (fun _ : Web G d y => fixed d (base,0)) := by
  have c : Continuous (fun t : I×Web G d y => t.2.val.1.1) :=
    continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
  refine ⟨fun t => fixed d (Flags.bend t.1 t.2.val.1.1,0),
    ((Flags.bend_c continuous_fst c).prodMk continuous_const).prodMk continuous_const,
    fun s => pass u (Flags.neutral (Flags.cone s.2.2.1.1 _)) (.inl rfl),?_,?_⟩
  · intro x;simp only [Flags.bend_start]
  intro x;simp only [Flags.bend_end]

theorem trivial (G : Graph) (u : simple d y) : ContractibleSpace (Web G d y) :=
  contracts (a:=⟨_,lower _ _ _⟩)
    (((prepare_path G u).trans (drain_path G u)).trans (bend_path G u))

end
end KnotRoundTrip.Next.Seam
