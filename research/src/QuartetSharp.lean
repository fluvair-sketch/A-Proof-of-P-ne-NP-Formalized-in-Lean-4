import QuartetGluing

/-! Sharp integer prices. A single complete assignment can pay exactly one second gate per original row. A coherent four-sheet realization exists on precisely the original positive inputs, and it pays at least four per original row. The entirely local price is zero on both sides. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family}
def constant (a : TotalAssignment) : Family := fun _ _ => a
theorem const_local (v : ok z a) : Local z (constant a) := by
  refine ⟨fun w f _ => (accepted_iff f).mpr (through v ?_),fun _ _ _ _ _ _ _ _ => rfl⟩
  exact Finset.card_le_three
theorem const_glue (a : TotalAssignment) (z : W) :
    glues z (constant a) (fun _ => a) :=
  fun _ _ => ⟨Equiv.refl _,fun _ _ _ => rfl⟩

theorem cheap_assignment (s : Tandem.test z) :
    ∃ a, ok z a ∧ ∀ j, load a j=1 := by
  obtain ⟨u,f⟩ := (Tandem.exact z).mpr s
  let p := readKey 0
  let b := AnyTicket.quiet z p
  let a := fill z p b u
  have h : ok z a := filled (trivial_part _ _) f
  refine ⟨a,h,fun j => ?_⟩
  have root : a (gateY j p)=true := by
    unfold a gateY
    rw [main_cell _ (show 2<4 by decide)]
    rfl
  have outside (q : Key) (g : q≠p) : a (gateY j q)=false := by
    have l : ¬marked ∅ q j := by simp [marked]
    unfold a b AnyTicket.quiet gateY
    rw [other g _ (show 2<4 by decide),KnotRoundTrip.Next.AnyTicket.unused l (show 0<2 by decide) (by decide)]
    simp
  unfold load
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p) (fun q _ g => by rw [outside q g];rfl),root]
  rfl
def honest (z : W) (F : Family) := Local z F ∧ ∃ R : Sheets, glues z F R
theorem exists_iff (z : W) :
    (∃ F, honest z F ∧ ∀ j<Tandem.span z, cost F j=4) ↔ Tandem.test z := by
  constructor
  · rintro ⟨F,⟨h,R,g⟩,_⟩
    exact forces (all_real h g 0)
  intro t
  obtain ⟨a,h,v⟩ := cheap_assignment t
  refine ⟨constant a,⟨const_local h,_,const_glue a z⟩,fun j g => ?_⟩
  rw [paid g (const_glue a z)]
  simp [v]
theorem honest_iff (z : W) : (∃ F, honest z F) ↔ Tandem.test z := by
  refine ⟨fun ⟨_,h,_,g⟩ => forces (all_real h g 0),fun p => ?_⟩
  obtain ⟨F,h,_⟩ := (exists_iff z).mpr p
  exact ⟨F,h⟩
theorem strict (g : j<Tandem.span z) (h : honest z F) : 4≤cost F j := by
  obtain ⟨l,_,p⟩ := h
  exact bill g l p

theorem incompatibility (g : j<Tandem.span z) :
    (∀ e, optimal z (records e) j ∧ cost (records e) j=0) ∧
    (∀ F, optimal z F j → ¬honest z F) ∧
    ((∃ F, honest z F ∧ cost F j=4) ↔ Tandem.test z) := by
  refine ⟨fun e => ⟨optimal_iff.mpr ⟨local_records ..,free e j⟩,
    (cost_zero ..).mpr (free e j)⟩,fun F h r => ?_,?_⟩
  · have v := strict g r
    have t := (cost_zero ..).mpr (optimal_iff.mp h).2
    omega
  refine ⟨fun ⟨_,e,_⟩ => (honest_iff z).mp ⟨_,e⟩,fun t => ?_⟩
  obtain ⟨F,h,p⟩ := (exists_iff _).mpr t
  exact ⟨F,h,p j g⟩

end
end KnotRoundTrip.Next.AnyTicket.Quartet
