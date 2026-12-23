import SquareHeader

/-! The cold shadow is exactly the warm shadow with the interiors of
the XY squares removed. A single missing projected edge is impossible,
on every input including an invalid or negative public word. -/
namespace KnotRoundTrip.Next.Square
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space corner cube unit draw)
open Spot (flat proj)
open Flags (co corner_of)
open NameSwap (panel)
open Thread (candidate best Built Public)
open Plain (price sound discarded)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {u v w z x y : W} {a b : TotalAssignment} {p q r : Space} {d : Bool} {i j : ℕ}

open Filling (projected refill absent uniform available each)
def border (p : Space) := p 1=0 ∨ p 1=1 ∨ p 2=0 ∨ p 2=1
def shell (z : W) := {p | unit p ∧ p 0=1/2 ∧ ∀ a, corner p a → rest z a}

theorem applies (d b : Bool) (z : W) (a : TotalAssignment) :
    available (form d z) 0 a b ↔ rest z a ∧ rule d b (a 1) (a 2) := by
  have u : rest z (Filling.put 0 b a) ↔ rest z a :=
    ⟨fun h => change h (fun _ l => Filling.off _ _ (by omega)),
      fun h => change h (fun _ l => (Filling.off _ _ (by omega)).symm)⟩
  rw [available,actual,Filling.bit,Filling.off _ _ (by decide : 1≠0),Filling.off _ _ (by decide : 2≠0),u]
theorem shadow (d : Bool) (z : W) : refill (form d z) 0=shell z := by
  ext p
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h a t
    obtain ⟨b,u⟩ := h a t
    exact ((applies _ _ _ _).mp u).1
  intro h a k
  refine ⟨if a 1 && a 2 then d else false,(applies _ _ _ _).mpr ⟨h _ k,?_⟩⟩
  cases a 1 <;> cases a 2 <;> simp [rule]
theorem warm (z : W) : projected (form false z) 0=shell z := by
  ext p
  rw [Filling.real]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨b,h⟩ a t;exact ((applies _ _ _ _).mp (h _ t)).1
  intro h
  exact ⟨false,fun a t => (applies _ _ _ _).mpr ⟨h _ t,fun _ _ => rfl,fun _ _ => rfl⟩⟩

theorem edge (v : uniform (form true z) 0 p) : border p := by
  obtain ⟨b,t⟩ := v
  by_contra! f
  unfold border at f
  push Not at f
  have h := ((applies _ _ _ _).mp (t _ (corner_of p (fun _ => False)))).2
  have l := ((applies _ _ _ _).mp (t _ (corner_of p (fun _ => True)))).2
  have k := h.1 (by simp [co,f.2.2.2]) (by simp [co,f.2.1])
  have e := l.2 (by simp [co,f.2.2.1]) (by simp [co,f.1])
  exact Bool.false_ne_true (k.symm.trans e)

theorem common (h : p∈shell z) (v : border p) : uniform (form true z) 0 p := by
  have q := h.2.2
  rcases v with e|e|e|e
  · refine ⟨false,fun a t => (applies _ _ _ _).mpr ⟨q _ t,?_⟩⟩
    rw [(t _).1 e];simp [rule]
  · refine ⟨true,fun a t => (applies _ _ _ _).mpr ⟨q _ t,?_⟩⟩
    rw [(t _).2 e];simp [rule]
  · refine ⟨false,fun a t => (applies _ _ _ _).mpr ⟨q _ t,?_⟩⟩
    rw [(t _).1 e];simp [rule]
  refine ⟨true,fun a t => (applies _ _ _ _).mpr ⟨q _ t,?_⟩⟩
  rw [(t _).2 e];simp [rule]

theorem cold (z : W) : projected (form true z) 0={p∈shell z | border p} := by
  ext p
  constructor
  · intro h
    have e := Filling.included _ _ h
    rw [shadow] at e
    exact ⟨e,edge ((Filling.real _ _ _).mp h).2.2⟩
  rintro ⟨k,e⟩
  exact (Filling.real _ _ _).mpr ⟨k.1,k.2.1,common k e⟩

theorem outline (t : p∈cube (form true z)) : border p := by
  have v : Offset.erase 0 p∈projected (form true z) 0 := ⟨_,t,rfl⟩
  rw [cold] at v
  have e := v.2
  simpa only [border,Offset.erase,Offset.there (by decide : 1≠0),Offset.there (by decide : 2≠0)] using e

theorem missing (z : W) (p : Space) :
    absent (form true z) 0 p ↔ p∈shell z ∧ ¬border p := by
  rw [absent,shadow,cold,Set.mem_ofPred_eq];tauto
theorem never (z : W) : ¬Filling.differs (form false z) 0 :=
  Filling.equality.mpr (by rw [warm,shadow])
theorem live (t : absent (form true z) 0 p) : Spot.on z := by
  obtain ⟨h,v⟩ := (missing _ _).mp t
  have k : p 2≠0 := fun g => v (.inr (.inr (.inl g)))
  exact (activation _ (h.2.2 _ (corner_of p (fun _ => True))) (by simp [co,k])).2
end
end KnotRoundTrip.Next.Square
