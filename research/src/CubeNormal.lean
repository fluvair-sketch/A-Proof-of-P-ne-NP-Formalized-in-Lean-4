import CubeInit
import CubeReplace

/-! A single choice of the ignored INIT block normalizes an entire row
universe. All face tests are preserved for each individual code. A
minimal core has no collisions under this map. -/
namespace KnotRoundTrip.Next.Saturation.Aliases
open Feedback.Native FinalWeave.Cube
open scoped Classical
noncomputable section
variable {p z : W} {S T : Finset W} {f : W → W}

def norm (p z y : W) := if init p y then vary (clock p) y z else y

theorem valid (l : z.length=5*clock p) (y : W) : eqRow p y (norm p z y) := by
  unfold norm
  split
  · rename_i a
    exact answer a (tag (x:=y) (w:=clock p) a l) (back (x:=y) (w:=clock p) l)
  exact ⟨rfl,fun _ => Iff.rfl⟩

def faithful (p : W) (f : W → W) := ∀ y, eqRow p y (f y)

theorem map_code (h : faithful p f) (S : Finset W) (c : W) :
    agrees p c (S.image f).toList ↔ agrees p c S.toList := by
  simp only [agrees,Finset.mem_toList,Finset.forall_mem_image,(h _).2 c]

theorem inject (h : faithful p f) (g : Core p T) : Set.InjOn f (↑T : Set W) := by
  intro x u y v eq
  have a := h x
  rw [eq] at a
  exact not_both g ⟨(h y).1.symm.trans a.1,fun c => ((h y).2 c).symm.trans (a.2 c)⟩ u v

theorem map_core (h : faithful p f) (g : Core p T) :
    Core p (T.image f) ∧ (T.image f).card=T.card := by
  refine ⟨⟨?_,?_,?_⟩,Finset.card_image_of_injOn (inject h g)⟩
  · intro y mem
    obtain ⟨x,u,rfl⟩ := Finset.mem_image.mp mem
    exact (h x).1.trans (g.typed _ u)
  · rintro ⟨c,hit⟩
    exact g.whole ⟨c,(map_code h T c).mp hit⟩
  intro S sub
  let A := T.filter fun y => f y∈S
  have same : A.image f=S := by
    ext y
    constructor
    · intro a
      obtain ⟨x,u,rfl⟩ := Finset.mem_image.mp a
      exact (Finset.mem_filter.mp u).2
    intro e
    obtain ⟨x,u,rfl⟩ := Finset.mem_image.mp (sub.1 e)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨u,e⟩,rfl⟩
  have smaller : A ⊂ T := by
    refine ⟨Finset.filter_subset _ _,fun e => sub.2 ?_⟩
    rw [←same]
    exact Finset.image_mono f e
  obtain ⟨c,u⟩ := g.face _ smaller
  rw [←same]
  exact ⟨c,(map_code h _ _).mpr u⟩

def block (w : ℕ) (x : W) := (x.drop 2).take (5*w)

theorem avoid (D : Finset W) (tagged : ∀ x∈D, init p x)
    (small : D.card<2^(5*clock p)) :
    ∃ f, faithful p f ∧ (∀ x, ¬init p x → f x=x) ∧
      (∀ x, f (f x)=f x) ∧ ∀ x, f x∉D := by
  let w := clock p
  have sub : ¬Coast.Native.words (5*w) ⊆ D.image (block w) := by
    intro i
    have lim := (Finset.card_le_card i).trans Finset.card_image_le
    rw [CoastlineQ.Own.Cylinder.card] at lim
    exact small.not_ge lim
  obtain ⟨a,word,off⟩ := Finset.not_subset.mp sub
  have l := (Coast.Native.words_iff _ _).mp word
  refine ⟨norm p a,valid l,fun x h => ite_eq_right h,fun x => ?_,fun x mem => ?_⟩
  · by_cases b : init p x
    · have t : init p (vary w x a) := tag (x:=x) (w:=w) b l
      have e : norm p a x=vary w x a := ite_eq_left b
      rw [e]
      exact (show norm p a (vary w x a)=vary w (vary w x a) a from ite_eq_left t).trans
        (congrArg (fun r : W => [false,false] ++ a ++ r) (back (x:=x) (w:=w) l))
    have e : norm p a x=x := ite_eq_right b
    rw [e,e]
  by_cases h : init p x
  · apply off
    refine Finset.mem_image.mpr ⟨_,mem,?_⟩
    have e : norm p a x=vary w x a := ite_eq_left h
    rw [e]
    exact get_free (x:=x) (w:=w) l
  exact h (tagged x ((show norm p a x=x from ite_eq_right h) ▸ mem))

end
end KnotRoundTrip.Next.Saturation.Aliases
