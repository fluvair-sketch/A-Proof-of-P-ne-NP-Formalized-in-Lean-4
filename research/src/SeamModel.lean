import FlagRetraction

/-! Build a connector with a single restricted contact. The
variables b and k are real coordinates of actual additional Boolean
variables in the later physical construction. The same high part
has b=1 in BOTH versions. The permitted location of the low part
changes. On the low part k is forced to 1. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section

abbrev Data := (Space×Space) × ℝ × ℝ
def g (a : Data) := a.1.2 0
def level (d : Bool) : ℝ := if d then 1 else 0
def quiet (v : Space×Space) := v.1=base ∧ ∀ i, i≠0 → v.2 i=0
def join (d : Bool) (a : Data) :=
  (g a≠1 → a.2.1=level d ∧ a.2.2=1) ∧
  (g a≠0 → a.2.1≠1 → quiet a.1)

def valid (G : Graph) (d : Bool) (y : Space) (a : Data) :=
  a.1∈model G ∧ unit a.2.1 ∧ unit a.2.2 ∧ join d a ∧ (g a=0 ∨ y=0)
def web (G : Graph) (d : Bool) (y : Space) := {a | valid G d y a}
abbrev Web (G : Graph) (d : Bool) (y : Space) := ↥(web G d y)
variable {G : Graph} {d : Bool} {y : Space} {a : Data} {v : Space×Space} {s : ℝ}

theorem level_ok (d : Bool) : unit (level d) := by cases d <;> simp [unit,level]
theorem tag_ok (h : valid G d y a) : unit (g a) := h.1.2.1.1 0
theorem low (h : valid G d y a) (m : g a≠1) :
    a.2.1=level d ∧ a.2.2=1 := h.2.2.2.1.1 m
theorem single (h : valid G false y a) (p : g a≠0) (q : g a≠1) : quiet a.1 :=
  h.2.2.2.1.2 p (by rw [(low h q).1];norm_num [level])
theorem upper (h : v∈high G) (d : Bool) : valid G d 0 (v,1,1) :=
  ⟨h.1,⟨zero_le_one,le_rfl⟩,⟨zero_le_one,le_rfl⟩,
    ⟨fun n => (n h.2).elim,fun _ n => (n rfl).elim⟩,.inr rfl⟩
theorem lower (G : Graph) (d : Bool) (y : Space) :
    valid G d y ((base,0),level d,1) :=
  ⟨Flags.base_low _,level_ok _,⟨zero_le_one,le_rfl⟩,
    ⟨fun _ => ⟨rfl,rfl⟩,fun h => (h rfl).elim⟩,.inl rfl⟩

def change (v : Space×Space) (r : ℝ) := (v.1,Function.update v.2 0 r)
theorem home (v : Space×Space) : change v (v.2 0)=v := by
  rw [change,Function.update_eq_self]
theorem change_c {T : Type*} [TopologicalSpace T] {v : T → Space×Space} {r : T → ℝ}
    (a : Continuous v) (b : Continuous r) :
    Continuous (fun x => change (v x) (r x)) := by
  refine (continuous_fst.comp a).prodMk (continuous_pi fun i => ?_)
  by_cases l : i=0
  · subst i;simpa only [Function.update_self] using b
  simp only [Function.update_of_ne l];exact (continuous_apply _).comp (continuous_snd.comp a)
theorem quiet_at (h : quiet v) (s : ℝ) : quiet (change v s) :=
  ⟨h.1,fun i n => (Function.update_of_ne n _ _).trans (h.2 i n)⟩
theorem raise_ok (h : quiet v) (k : unit s) (G : Graph) : change v s∈model G := by
  refine ⟨h.1.symm ▸ (Flags.base_face G).1,⟨fun i => ?_,fun i l =>
    (quiet_at h s).2 _ (by have := G.pos;omega)⟩,fun i _ => ?_⟩
  · by_cases m : i=0
    · subst i;simpa only [change,Function.update_self] using k
    rw [(quiet_at h s).2 i m];exact ⟨le_rfl,zero_le_one⟩
  by_cases m : i=0
  · right;left
    rw [(quiet_at h s).1,m];rfl
  exact .inl ((quiet_at h s).2 i m)

theorem proj_c : Continuous g := (continuous_apply 0).comp (continuous_snd.comp continuous_fst)

end
end KnotRoundTrip.Next.Seam
