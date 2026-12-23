import SeamModel

/-! Concatenate continuous families of paths inside a given set.
Track endpoints in the ambient space and retain the actual maps
into the subtype when using the resulting homotopies. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
variable {S : Set Z} {u v w : X → Z}
def travel (S : Set Z) (u v : X → Z) :=
  ∃ H : I×X → Z, Continuous H ∧ (∀ p, H p∈S) ∧
    (∀ p, H (0,p)=u p) ∧ (∀ p, H (1,p)=v p)

theorem travel.beginning (p : travel S u v) : Continuous u ∧ ∀ x, u x∈S := by
  obtain ⟨H,c,h,l,_⟩ := p
  exact ⟨(c.comp (continuous_const.prodMk continuous_id)).congr l,
    fun x => l x ▸ h (0,x)⟩
theorem travel.end_at (p : travel S u v) : Continuous v ∧ ∀ x, v x∈S := by
  obtain ⟨H,c,h,_,r⟩ := p
  exact ⟨(c.comp (continuous_const.prodMk continuous_id)).congr r,
    fun x => r x ▸ h (1,x)⟩
def inside (h : Continuous u ∧ ∀ x, u x∈S) : C(X,↥S) :=
  ⟨fun x => ⟨u x,h.2 x⟩,h.1.subtype_mk _⟩

theorem travel.pack (p : travel S u v) {f g : C(X,↥S)}
    (l : ∀ x, u x=(f x).val) (r : ∀ x, v x=(g x).val) : f.Homotopic g := by
  obtain ⟨H,c,h,a,b⟩ := p
  exact Flags.sweep H c h (fun x => (a x).trans (l x)) (fun x => (b x).trans (r x))

theorem travel.trans (p : travel S u v) (q : travel S v w) : travel S u w := by
  let f := inside p.beginning
  let g := inside p.end_at
  let k := inside q.end_at
  have t : f.Homotopic g := p.pack (fun _ => rfl) (fun _ => rfl)
  have v : g.Homotopic k := q.pack (fun _ => rfl) (fun _ => rfl)
  obtain ⟨a⟩ := t.trans v
  exact ⟨fun x => (a x).val,continuous_subtype_val.comp a.continuous,
    fun x => (a x).2,fun x => congrArg Subtype.val (a.map_zero_left x),
    fun x => congrArg Subtype.val (a.map_one_left x)⟩

theorem travel.finish {f : X → Z} (p : travel S u v) (e : ∀ x, v x=f x) :
    travel S u f := funext e ▸ p

theorem contracts {a : ↥S} (p : travel S Subtype.val (fun _ : ↥S => a.val)) :
    ContractibleSpace ↥S :=
  (contractible_iff_id_nullhomotopic _).mpr ⟨a,p.pack (fun _ => rfl) (fun _ => rfl)⟩

end
end KnotRoundTrip.Next.Seam
