import OffsetTail

/-! Hold the late control bit at 1 in the contractible version.
This restriction is a retract, and erasing its switch is a one-axis
projection. The result is the same as erasing BOTH selected bits in A. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}
open BarrierRoundTrip
open Stars (W)
open Flags (Graph)
open Seam (formula post)
open Chambers (width vertex)
variable {P : Pins} {G : Graph} {u w : W} {d : Bool} {a b : TotalAssignment}

theorem transferred (h : ContractibleSpace ↥S) {f g : Space → Space}
    (i : Continuous f) (j : Continuous g) (p : Set.MapsTo f T S) (q : Set.MapsTo g S T)
    (e : ∀ x∈T, g (f x)=x) : ContractibleSpace ↥T := by
  let z : C(↥T,↥S) := ⟨fun x => ⟨f x.val,p x.2⟩,(i.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨a,⟨H⟩⟩ := (contractible_iff_id_nullhomotopic _).mp h
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨⟨g a.val,q a.2⟩,Flags.sweep (fun x => g (H (x.1,z x.2)).val)
    (j.comp (continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk (z.continuous.comp continuous_snd))))) (fun x => q (H _).2) ?_ ?_⟩
  · intro x
    exact (congrArg (fun a : ↥S => g a.val) (H.map_zero_left (z x))).trans (e _ x.2)
  intro x
  exact congrArg (fun a : ↥S => g a.val) (H.map_one_left (z x))

def pin (P : Pins) (j : ℕ) : Pins :=
  ⟨fun i => i=j ∨ P.pinned i,set j P.target 1⟩
theorem pinned (e : ¬P.pinned j) (p : Space) :
    obey (pin P j) p ↔ obey P p ∧ p j=1 := by
  constructor
  · intro h
    have k : p j=1 := (h j (.inl rfl)).trans (here _ _ _)
    exact ⟨fun i t => (h i (.inr t)).trans (there (fun u : i=j => e (u ▸ t)) _ _),k⟩
  rintro ⟨h,k⟩ i (rfl|t)
  · exact k.trans (here _ _ _).symm
  exact (h i t).trans (there (fun u : i=j => e (u ▸ t)) _ _).symm

theorem pinned_ok (e : ¬P.pinned (post G u)) (h : p∈slice (formula G d u) P) :
    set (post G u) p 1∈slice (formula G true u) (pin P (post G u)) :=
  ⟨fill h.1,(pinned e _).mpr ⟨put_keeps h.2 e _,here _ _ _⟩⟩

theorem smaller (e : ¬P.pinned (post G u))
    (h : ContractibleSpace ↥(slice (formula G true u) P)) :
    ContractibleSpace ↥(slice (formula G true u) (pin P (post G u))) := by
  refine transferred (f:=id) (g:=fun p => set (post G u) p 1) h continuous_id
    (c_set _ continuous_id continuous_const)
    (fun _ a => ⟨a.1,((pinned e _).mp a.2).1⟩) (fun _ a => pinned_ok e a) ?_
  intro x t
  change set (post G u) x 1=x
  rw [set,←((pinned e _).mp t.2).2,Function.update_eq_self]

def blur (i j : ℕ) (r : Space) :=
  1/2≤r i ∧ 1/2≤r j ∧ ∀ k, k ≠ i → k≠j → r k<1/2

theorem double (e : blur i j r) (p : Space) : view r p=erase i (erase j p) := by
  funext k
  by_cases h : k=i
  · subst k;rw [view,ite_eq_right (not_lt_of_ge e.1),erase,here]
  by_cases l : k=j
  · subst k;rw [view,ite_eq_right (not_lt_of_ge e.2.1),erase,there h,erase,here]
  rw [view,ite_eq_left (e.2.2 _ h l),erase,there h,erase,there l]
theorem equivalent_pair (e : blur i j r) {p q : Space}
    (h : ∀ k, k ≠ i → k≠j → p k=q k) : view r p=view r q := by
  funext k
  rw [view,view]
  split
  · rename_i t
    apply h k
    · exact fun a => (a ▸ t : r i < 1/2).not_ge e.1
    exact fun a => (a ▸ t : r j < 1/2).not_ge e.2.1
  rfl

theorem patch_shadow (e : blur 2 (post G u) r) (j : ¬P.pinned (post G u))
    (t : ¬P.pinned 2) (h : p∈slice (formula G true u) (pin P (post G u))) :
    view r p∈shadow (slice (formula G false u) P) r := by
  have q := ((pinned j _).mp h.2).1
  by_cases l : p 2=1
  · exact ⟨_,⟨at_top h.1 l,q⟩,rfl⟩
  exact ⟨_,⟨bring_down h.1 l,put_keeps (put_keeps q t _) j _⟩,
    equivalent_pair e (fun _ a b => (there b _ _).trans (there a _ _))⟩

theorem contract_pair (e : blur 2 (post G u) r) (j : ¬P.pinned (post G u))
    (t : ¬P.pinned 2)
    (h : ContractibleSpace ↥(slice (formula G true u) P)) :
    ContractibleSpace ↥(shadow (slice (formula G false u) P) r) := by
  have f := (before_bit G u)
  have a : ¬(pin P (post G u)).pinned 2 := fun m => m.elim f.ne t
  have c := (one_axis (formula G true u) (pin P (post G u)) 2 a
    (f.trans (inside_bit _ _ _))).contractibleSpace_iff.mp (smaller j h)
  refine transferred (f:=fun p => set (post G u) p 1) (g:=view r) c
    (c_set _ continuous_id continuous_const) (c_view _) ?_ ?_ ?_
  · rintro y ⟨x,k,rfl⟩
    refine ⟨_,pinned_ok j k,?_⟩
    change erase 2 (set (post G u) x 1)=set (post G u) (view r x) 1
    funext l
    by_cases g : l=post G u
    · subst l;rw [erase,there f.ne',here,here]
    rw [there g,double e,erase,erase,erase]
    by_cases o : l=2
    · subst l;rw [here,here]
    rw [there o,there o,there g,there g]
  · rintro _ ⟨x,k,rfl⟩
    rw [equivalent_pair (p:=erase 2 x) (q:=x) e (fun _ g _ => there g _ _)]
    exact patch_shadow e j t k
  rintro _ ⟨x,k,rfl⟩
  exact equivalent_pair e (fun i g b =>
    (there b _ _).trans (ite_eq_left (e.2.2 i g b)))
end
end KnotRoundTrip.Next.Offset
