import SparseDefs

/-! A winning sparse input has exactly one mark in each column and
all these marks have the same outer address. The decision tree first
locates one mark in a chosen column, then checks only that address. -/
namespace BarrierRoundTrip.Sparse
open Finset Raw
open scoped Classical
noncomputable section

theorem unique_row {A C Y : Type} [Fintype A] [Fintype C] [Fintype Y]
    {t : Input A C Y} (s : small t) (h : wins t) :
    ∃ a : A, ∃ z : C → Y, ∀ b c y, t (b,c,y) = true ↔ b=a ∧ y=z c := by
  obtain ⟨a,cover⟩ := h
  choose z hz using cover
  let place : C → Site A C Y := fun c => (a,c,z c)
  have inj : Function.Injective place := fun _ _ eq =>
    congrArg (fun x : Site A C Y => x.2.1) eq
  have eq : univ.image place = marks t := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz c⟩
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
      exact s
  refine ⟨a,z,fun b c y => ?_⟩
  constructor
  · intro on
    have mem : (b,c,y) ∈ marks t := mem_filter.mpr ⟨mem_univ _,on⟩
    rw [← eq] at mem
    obtain ⟨d,_,equal⟩ := mem_image.mp mem
    change (a,d,z d) = (b,c,y) at equal
    rw [Prod.mk.injEq,Prod.mk.injEq] at equal
    obtain ⟨rfl,rfl,rfl⟩ := equal
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact hz c

private def scan {I X : Type} (atSite : I → X) (onHit : I → Tree X) :
    List I → Tree X
  | [] => .leaf false
  | i :: is => .ask (atSite i) (fun b => if b then onHit i else scan atSite onHit is)

private theorem scan_depth {I X : Type} (atSite : I → X) (onHit : I → Tree X)
    (is : List I) (cap : ℕ) (bound : ∀ i, (onHit i).depth ≤ cap) :
    (scan atSite onHit is).depth ≤ is.length + cap := by
  induction is with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    have here := bound i
    simp only [scan,Tree.depth, List.length_cons, Bool.false_eq_true,ite_false,ite_true]
    omega

/-- All possible first hits must have the same continuation verdict
on the current input. No ordering assumption about the hits is needed. -/
private theorem scan_run {I X : Type} (atSite : I → X) (onHit : I → Tree X)
    (is : List I) (t : X → Bool) (P : Prop)
    (continuation : ∀ i, t (atSite i) = true → ((onHit i).run t = true ↔ P)) :
    (scan atSite onHit is).run t = true ↔ (∃ i ∈ is, t (atSite i)=true) ∧ P := by
  induction is with
  | nil => simp [scan,Tree.run]
  | cons i is ih =>
    rw [scan,Tree.run]
    cases eq : t (atSite i) with
    | false => simpa [eq] using ih
    | true => simpa [eq] using continuation i eq

private def verify {A C Y : Type} (a : A) (ys : List Y) :
    List C → Tree (Site A C Y)
  | [] => .leaf true
  | c :: cs => scan (fun y => (a,c,y)) (fun _ => verify a ys cs) ys

private theorem verify_depth {A C Y : Type} (a : A) (ys : List Y) (cs : List C) :
    (verify a ys cs).depth ≤ cs.length * ys.length := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    rw [verify,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact scan_depth _ _ _ _ (fun _ => ih)

private theorem verify_run {A C Y : Type} [Fintype Y] (a : A) (cs : List C)
    (t : Input A C Y) :
    (verify a univ.toList cs).run t = true ↔ ∀ c ∈ cs, ∃ y, t (a,c,y)=true := by
  induction cs with
  | nil => simp [verify,Tree.run]
  | cons c cs ih =>
    rw [verify,scan_run _ _ _ t (∀ j ∈ cs, ∃ y, t (a,j,y) = true) (fun _ _ => ih)]
    simp

theorem upper (A C Y : Type) [Fintype A] [Fintype C] [Fintype Y]
    [Nonempty A] [Nonempty C] [Nonempty Y] :
    ∃ R : Tree (Site A C Y), correct R ∧ R.depth ≤ cost A C Y := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  let rest := (univ.erase c₀).toList
  let atSite : A × Y → Site A C Y := fun ay => (ay.1,c₀,ay.2)
  let onHit : A × Y → Tree (Site A C Y) := fun ay => verify ay.1 univ.toList rest
  refine ⟨scan atSite onHit univ.toList,?_,?_⟩
  · intro t budget
    have valid (i : A × Y) (hit : t (atSite i) = true) :
        (onHit i).run t = true ↔ wins t := by
      unfold onHit
      rw [verify_run]
      constructor
      · intro covered
        refine ⟨i.1,fun c => ?_⟩
        by_cases eq : c=c₀
        · subst c; exact ⟨i.2,hit⟩
        · exact covered c (by simp [rest,eq])
      · intro win
        obtain ⟨a,z,exactly⟩ := unique_row budget win
        have eq := ((exactly i.1 c₀ i.2).mp hit).1
        exact fun c _ => ⟨z c,(exactly _ _ _).mpr ⟨eq,rfl⟩⟩
    rw [scan_run _ _ _ _ _ valid]
    refine ⟨And.right,fun win => ⟨?_,win⟩⟩
    obtain ⟨a,all⟩ := win
    obtain ⟨y,mem⟩ := all c₀
    exact ⟨(a,y),by simp,mem⟩
  · have len : rest.length = Fintype.card C - 1 := by
      simp [rest,Finset.card_erase_of_mem]
    have bound (i : A × Y) : (onHit i).depth ≤ (Fintype.card C-1) * Fintype.card Y := by
      simpa only [onHit,len,Finset.length_toList,Finset.card_univ] using
        (verify_depth i.1 (univ : Finset Y).toList rest)
    apply (scan_depth _ _ _ _ bound).trans
    rw [Finset.length_toList,Finset.card_univ,Fintype.card_prod,← Nat.add_mul,cost]
    have posA : 0 < Fintype.card A := Fintype.card_pos
    have posC : 0 < Fintype.card C := Fintype.card_pos
    exact Nat.mul_le_mul_right _ (by omega)

end
end BarrierRoundTrip.Sparse

#print axioms BarrierRoundTrip.Sparse.unique_row
#print axioms BarrierRoundTrip.Sparse.upper
