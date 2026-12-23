import FWAngleGate

/-! One old bit may correlate otherwise freely recombinable signals.
    On its fixed fibre the two signals cannot separately identify three
    distinct answers. The final theorem states all access assumptions. -/
namespace FinalWeave.Angle
open CoastlineQ.Own.Cube.OriginCut
open BarrierRoundTrip
open Pairs (Input)
open scoped Classical
noncomputable section

variable {V L R Y : Type} [AddCommGroup V] [AddCommGroup L] [AddCommGroup R]

def Cross (A : V →+ L) (B : V →+ R) :=
  ∀ x y, ∃ z, A z=A x ∧ B z=B y

def Resolves {U : Type} (h : V → Bool) (A : V → U) (f : V → Y) :=
  ∀ x y, h x=false → h y=false → A x=A y → f x=f y

theorem two_values (A : V →+ L) (B : V →+ R) (h : V → Bool)
    (stable : ∀ x y z, h x=h y → h (x-y+z)=h z)
    (cross : Cross A B) (f : V → Y)
    (left : Resolves h A f) (right : Resolves h B f)
    (x y z : V) (hx : h x=false) (hy : h y=false) (hz : h z=false) :
    f x=f z ∨ f y=f z ∨ f x=f y := by
  obtain ⟨a,ax,az⟩ := cross x z
  obtain ⟨b,by',bz⟩ := cross y z
  by_cases ha : h a=false
  · exact .inl ((left x a hx ha ax.symm).trans (right a z ha hz az))
  by_cases hb : h b=false
  · exact .inr (.inl ((left y b hy hb by'.symm).trans (right b z hb hz bz)))
  have eq := (Bool.eq_true_of_not_eq_false ha).trans (Bool.eq_true_of_not_eq_false hb).symm
  have e := (stable a b y eq).trans hy
  have first : A (a-b+y)=A x := by rw [map_add,map_sub,ax,by',sub_add_cancel]
  have second : B (a-b+y)=B y := by rw [map_add,map_sub,az,bz,sub_self,zero_add]
  exact .inr (.inr ((left x _ hx e first.symm).trans (right _ y e hy second)))

variable {E b : ℕ} {g : W → W} {d : W → W → Bool}

def square (d : W → W → Bool) (x z i j : Input E) :=
  (refuse d x i ^^ refuse d z i) ^^ (refuse d x j ^^ refuse d z j)

variable (built : ∀ x, Thread.Built x (g x))
    (safe : ∀ x, Plain.sound x (g x) (d x))

include built safe in
theorem crossed_gap (x z u v t : Input E)
    (xz : x≠z) (uv : u≠v) (xu : x≠u) (xv : x≠v) (zu : z≠u)
    (xt : x≠t) (zt : z≠t) (ut : u≠t) (vt : v≠t)
    (A : V →+ L) (B : V →+ R) (h : V → Bool)
    (stable : ∀ i j k, h i=h j → h (i-j+k)=h k)
    (cross : Cross A B)
    (pair : Input E → Input E → V) (admissible : ∀ i j, h (pair i j)=false)
    (f : V → Bool × Bool)
    (recorded : ∀ i j, f (pair i j) = (square d x z i j,square d u v i j))
    (left : Resolves h A f) (right : Resolves h B f) :
    3≤charge g d x ∨ 3≤charge g d u := by
  by_cases miss : refuse d x x=true
  · exact .inl (gap built x miss)
  by_cases lost : refuse d u u=true
  · exact .inr (gap built u lost)
  have bad := two_values A B h stable cross f left right (pair x t) (pair u t)
    (pair t t) (admissible _ _) (admissible _ _) (admissible _ _)
  have neg := negative built safe (E:=E)
  rw [recorded,recorded,recorded] at bad
  unfold square at bad
  rw [Bool.eq_false_iff.mpr miss,Bool.eq_false_iff.mpr lost,
    neg z x xz.symm,neg u x xu.symm,neg v x xv.symm,neg x u xu,neg z u zu,
    neg v u uv.symm,neg x t xt,neg z t zt,neg u t ut,neg v t vt] at bad
  simp at bad

theorem find_pair (tag : Input E → Input b) (S : Finset (Input E))
    (size : 2^b<S.card) : ∃ x ∈ S, ∃ y ∈ S, x≠y ∧ tag x=tag y := by
  by_contra! n
  have inj : Set.InjOn tag (↑S) := by
    intro x hx y hy same
    by_contra ne
    exact n _ hx _ hy ne same
  have cap := Finset.card_le_univ (S.image tag)
  rw [Finset.card_image_iff.mpr inj] at cap
  simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at cap
  exact size.not_ge cap

/- The reader f may use distinct decoders for different pairs of rows.
   Each decoder is fixed before the column-pair challenge is specified. -/
include built safe in
theorem budget_fork (wide : 3≤E) (low : b<E) (tag : Input E → Input b)
    (A : V →+ L) (B : V →+ R) (h : V → Bool)
    (stable : ∀ i j k, h i=h j → h (i-j+k)=h k)
    (cross : Cross A B)
    (pair : Input E → Input E → V) (admissible : ∀ i j, h (pair i j)=false)
    (lift : ∀ x z, tag x=tag z → ∃ f : V → Bool,
      (∀ i j, f (pair i j)=square d x z i j) ∧ Resolves h A f ∧ Resolves h B f) :
    ∃ x : Input E, 3≤charge g d x := by
  let S := (Finset.univ : Finset (Input E))
  have n : S.card=2^E := by
    simp only [S,Input,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have gm : 8≤2^E := Nat.pow_le_pow_right (by decide : 0<2) wide
  have dbl : 2^b*2 ≤ 2^E := by
    rw [←pow_succ]; exact Nat.pow_le_pow_right (by decide) low
  obtain ⟨x,_,z,_,xz,k1⟩ := find_pair tag S (by omega)
  let T := S \ ({x,z} : Finset _)
  have nt : S.card≤T.card+2 := by
    have k : S.card ≤ T.card + ({x,z} : Finset (Input E)).card :=
      Finset.card_le_card_sdiff_add_card
    exact k.trans (Nat.add_le_add le_rfl Finset.card_le_two)
  obtain ⟨u,hu,v,hv,uv,k2⟩ := find_pair tag T (by omega)
  have t : ∃ t ∈ T, u≠t ∧ v≠t := by
    by_contra! none
    have sub : T ⊆ {u,v} := by
      intro i hi
      by_cases e : u=i
      · exact Finset.mem_insert.mpr (.inl e.symm)
      exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (none i hi e).symm))
    have lim := (Finset.card_le_card sub).trans Finset.card_le_two
    omega
  obtain ⟨l,hl,ul,vl⟩ := t
  have dis (i) (a : i∈T) : x≠i ∧ z≠i := by
    have m := (Finset.mem_sdiff.mp a).2
    exact ⟨fun e => m (Finset.mem_insert.mpr (.inl e.symm)),
      fun e => m (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr e.symm)))⟩
  obtain ⟨f,s,left,right⟩ := lift x z k1
  obtain ⟨f',s',left',right'⟩ := lift u v k2
  have alt := crossed_gap built safe x z u v l xz uv (dis u hu).1 (dis v hv).1
    (dis u hu).2 (dis l hl).1 (dis l hl).2 ul vl A B h stable cross pair admissible
    (fun y => (f y,f' y)) (fun i j => Prod.ext (s i j) (s' i j))
    (fun i j k m e => Prod.ext (left i j k m e) (left' i j k m e))
    (fun i j k m e => Prod.ext (right i j k m e) (right' i j k m e))
  exact alt.elim (fun hit => ⟨x,hit⟩) (fun hit => ⟨u,hit⟩)

end
end FinalWeave.Angle
#print axioms FinalWeave.Angle.two_values
#print axioms FinalWeave.Angle.crossed_gap
#print axioms FinalWeave.Angle.budget_fork
