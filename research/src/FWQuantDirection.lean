import FWQuantIsolate

/-! Exact quantifier exchange for the general priced Book interface.
    Fix the admissible comparisons, not a decoder. A different decoder
    may be used for every pair. Only the difference has to be covered. -/
namespace FinalWeave.QuantDirection
open PNP.Replay (Slot Book Run Accurate)
open Paid (Vec signal)
open Mask (mass label F)
open StopParity (part)
open QuantIsolate (bad)
open scoped Classical
noncomputable section
variable {E q : ℕ} {S U : Finset (Slot E)} {i j k : Slot E}
    {w : Book E} {x y : Vec E}
abbrev Tests (E : ℕ) := Vec E → Vec E → Prop
def target (S U : Finset (Slot E)) (x : Vec E) := (part S x,part U x)
def cover (R : Tests E) (S U : Finset (Slot E)) :=
  ∀ v, bad S U v → ∃ x y, R x y ∧ x-y=v
def evenTrials (R : Tests E) := ∀ x y, R x y → mass x=0 ∧ mass y=0
def visible (w : Book E) (S U : Finset (Slot E)) (R : Tests E) :=
  ∀ x y, R x y → (signal w.first x=signal w.first y ∨ signal w.second x=signal w.second y) →
    target S U x=target S U y

def fit {α : Type} (read : Vec E → α) (S U : Finset (Slot E)) (x y : Vec E) :=
  ∃ d : α → F × F, d (read x)=target S U x ∧ d (read y)=target S U y

theorem fit_iff {α : Type} (read : Vec E → α) :
    fit read S U x y ↔ (read x=read y → target S U x=target S U y) := by
  constructor
  · rintro ⟨d,h,l⟩ eq
    exact h.symm.trans ((congrArg d eq).trans l)
  intro law
  refine ⟨fun z => if z=read x then target S U x else target S U y,ite_eq_left rfl,?_⟩
  by_cases eq : read y=read x
  · exact (ite_eq_left eq).trans (law eq.symm)
  exact ite_eq_right eq

theorem local_iff (R : Tests E) :
    visible w S U R ↔ ∀ x y, R x y →
      fit (signal w.first) S U x y ∧ fit (signal w.second) S U x y := by
  constructor
  · exact fun h x y r => ⟨(fit_iff _).mpr (fun a => h x y r (.inl a)),
      (fit_iff _).mpr (fun a => h x y r (.inr a))⟩
  exact fun h x y r => Or.rec ((fit_iff _).mp (h x y r).1) ((fit_iff _).mp (h x y r).2)

theorem sub (T : Finset (Slot E)) (x y : Vec E) :
    part T (x-y) = part T x-part T y := by
  simp only [part,Pi.sub_apply,Finset.sum_sub_distrib]

theorem zero (hx : mass x=0) (hy : mass y=0) : mass (x-y)=0 := by
  unfold mass at *
  rw [show (∑ i, (x-y) i)= (∑ i, x i)-(∑ i, y i) from Finset.sum_sub_distrib x y,
    hx,hy,sub_zero]

theorem diff (S U : Finset (Slot E)) (hx : mass x=0) (hy : mass y=0) :
    bad S U (x-y) ↔ target S U x ≠ target S U y := by
  simp only [bad,zero hx hy,true_and,sub,Ne,sub_eq_zero,target,Prod.mk.injEq]
  tauto

theorem propagate {R : Tests E} (wide : cover R S U) (works : visible w S U R) :
    StopCross.both w S ∧ StopCross.both w U := by
  have same (x y) (hx : label x=false) (hy : label y=false)
      (collision : signal w.first x=signal w.first y ∨ signal w.second x=signal w.second y) :
      target S U x=target S U y := by
    have a : mass x=0 := by simpa [label] using hx
    have b : mass y=0 := by simpa [label] using hy
    by_contra ne
    obtain ⟨p,t,hit,eq⟩ := wide _ ((diff S U a b).mpr ne)
    have preserve (T : Finset (Slot E)) (h : part T p=part T t) :
        part T x=part T y := by
      rw [←sub_eq_zero,←sub,←eq,sub,h,sub_self]
    have read := works p t hit (by
      rcases collision with l|r
      · left; rw [←sub_eq_zero,←map_sub,eq,map_sub,l,sub_self]
      right; rw [←sub_eq_zero,←map_sub,eq,map_sub,r,sub_self])
    exact ne (Prod.ext (preserve S (congrArg Prod.fst read)) (preserve U (congrArg Prod.snd read)))
  exact ⟨⟨fun x y a b l => congrArg Prod.fst (same x y a b (.inl l)),
    fun x y a b r => congrArg Prod.fst (same x y a b (.inr r))⟩,
    ⟨fun x y a b l => congrArg Prod.snd (same x y a b (.inl l)),
    fun x y a b r => congrArg Prod.snd (same x y a b (.inr r))⟩⟩

/-- For ANY missing direction a single pair of projections serves all
    tests avoiding that difference. The history is fixed in advance. -/
theorem escape (r : Run E) (inside : S ⊆ U) (si : i∈S) (sj : j∉S) (uj : j∈U)
    (v : Vec E) (hit : bad S U v) :
    ∃ w : Book E, w.run=r ∧ (∀ q, Accurate w q ∧ w.total q=q*2^E) ∧
      ∀ x y, mass x=0 → mass y=0 →
        ((fit (signal w.first) S U x y ∧ fit (signal w.second) S U x y) ↔ x-y≠v) := by
  obtain ⟨B,same,fee,first,second⟩ := QuantIsolate.isolate r inside si sj uj hit
  refine ⟨B,same,fee,fun x y a b => ?_⟩
  rw [fit_iff,fit_iff]
  have lookup : signal B.second x=signal B.second y ↔ x-y=0 ∨ x-y=v := by
    rw [←second _ (zero a b),map_sub,sub_eq_zero]
  have always : signal B.first x=signal B.first y → target S U x=target S U y := by
    intro eq
    have data := first (x-y) (by rw [map_sub,eq,sub_self])
    rw [sub,sub,sub_eq_zero,sub_eq_zero] at data
    exact Prod.ext data.1 data.2
  constructor
  · intro ok eq
    have notSame := (diff S U a b).mp (eq.symm ▸ hit)
    exact notSame (ok.2 (lookup.mpr (.inr eq)))
  intro ne
  refine ⟨always,fun eq => ?_⟩
  exact congrArg (target S U) (sub_eq_zero.mp ((lookup.mp eq).resolve_right ne))

theorem exact (r : Run E) (R : Tests E) (legal : evenTrials R)
    (inside : S ⊆ U) (si : i∈S) (sj : j∉S) (uj : j∈U) (uk : k∉U)
    (wide : 0<E) (bits : 4*E≤q) :
    (∀ w : Book E, w.run=r → Accurate w q → visible w S U R → q*2^E<w.total q)
      ↔ cover R S U := by
  constructor
  · intro force v hit
    by_contra absent
    obtain ⟨B,same,fee,does⟩ := escape r inside si sj uj v hit
    have works : visible B S U R := (local_iff R).mpr fun x y ask =>
      (does x y (legal x y ask).1 (legal x y ask).2).mpr (fun eq => absent ⟨x,y,ask,eq⟩)
    exact (force B same (fee q).1 works).ne (fee q).2.symm
  intro full B _ ok works
  obtain ⟨one,two⟩ := propagate full works
  exact StopCross.two_cuts i j k si sj (fun h => uk (inside h)) (inside si) uj uk
    wide bits ok one two

end
end FinalWeave.QuantDirection
#print axioms FinalWeave.QuantDirection.fit_iff
#print axioms FinalWeave.QuantDirection.local_iff
#print axioms FinalWeave.QuantDirection.propagate
#print axioms FinalWeave.QuantDirection.escape
#print axioms FinalWeave.QuantDirection.exact
