import FWAfterDirect

/-! One late bit can select one reply. No reply committed before the
    choice passes both rows if every common success has to be kept. -/
namespace FinalWeave.After
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open AfterImprove (shared best)
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

open BarrierRoundTrip
variable {w : Book E} {a : Slot E} {U : Finset (Slot E)}
    {g : Bits → Bits} {gate : Three.Gate}

def reply (p c e z u : Bits) :=
  u.length≤p.length^3 ∧ shared p c e u ∧ demand p u z

theorem Turn.order (s : Turn p c d r e j) (fee : c.length≤p.length^3) :
    (∀ z∈({r,j} : Finset Bits), ∃ u, reply p c e z u) ∧
    ¬∃ u, ∀ z∈({r,j} : Finset Bits), reply p c e z u := by
  constructor
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with eq|eq
    · exact ⟨e,s.maximal.1,fun _ _ _ h => h,eq.symm ▸ s.minimalLoss.2.1⟩
    exact ⟨c,fee,fun _ _ h _ => h,eq.symm ▸ s.real.2.1⟩
  rintro ⟨u,h⟩
  have l := h r (by simp)
  have k := h j (by simp)
  exact s.blocked _ l.1 l.2.1 ⟨l.2.2,k.2.2⟩

def reads (gate : Three.Gate) (a i : Slot E) (x : Vec E) :=
  let f := Mask.enumeration E
  Mask.value f gate (f.symm i) (f.symm a) x

def uses (p c e r j : Bits) (on : Bits → Mask.F) :=
  on r≠on j ∧
  (∀ u, reply p c e r u → ¬reply p c e j u) ∧
  (∀ z∈({r,j} : Finset Bits), reply p c e z (if on z = on r then e else c)) ∧
  (∀ z∈({r,j} : Finset Bits), ∀ u, reply p c e z u → (demand p u r ↔ on z = on r))

theorem Turn.answer (s : Turn p c d r e j) (fee : c.length≤p.length^3)
    (on : Bits → Mask.F) (diff : on r≠on j) : uses p c e r j on := by
  refine ⟨diff,fun u l h => s.blocked u l.1 l.2.1 ⟨l.2.2,h.2.2⟩,?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with eq|eq
    · rw [eq,ite_eq_left rfl]
      exact ⟨s.maximal.1,fun _ _ _ h => h,s.minimalLoss.2.1⟩
    rw [eq,ite_eq_right diff.symm]
    exact ⟨fee,fun _ _ h _ => h,s.loss.2.1⟩
  intro z m u h
  simp only [Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with eq|eq
  · subst z
    exact iff_of_true h.2.2 rfl
  subst z
  exact iff_of_false (fun v => s.blocked _ h.1 h.2.1 ⟨v,h.2.2⟩) diff.symm

def alignedRows (p c e r j : Bits) (gate : Three.Gate) (w : Book E)
    (a : Slot E) (U : Finset (Slot E)) (b : Address (Shore.width p) w a U)
    (k : Fin (Shore.width p)) :=
  let i := b.site k
  let f := reads gate a i
  Loop.silentAt w a (b.code r) (b.code j) i ∧
  Loop.marked gate a i (b.code r) (b.code j) ∧
  Feedback.Native.take (Shore.width p) r k≠Feedback.Native.take (Shore.width p) j k ∧
  uses p c e r j (fun z => f (b.code z)) ∧
  (∀ z, f (b.code z)=Mask.bit (Feedback.Native.take (Shore.width p) z k) + b.code z a)

theorem align (b : Address (Shore.width p) w a U)
    (built : ∀ x, Thread.Built x (g x)) (cheap : Three.ExactGate g gate)
    (fee : c.length≤p.length^3) (s : Turn p c d r e j) :
    ∃ k, alignedRows p c e r j gate w a U b k := by
  obtain ⟨k,test⟩ := b.separate s.submitted.2.1 s.real.1 s.apart.symm
  have on := Loop.activated test built (fun _ => (cheap.2 _).1) (cheap.2 _).2
  refine ⟨k,test,on,?_,s.answer fee _ on.2,fun z => b.gate built cheap z k⟩
  intro eq
  exact test.2.2.1 ((b.literal r k).trans ((congrArg Mask.bit eq).trans (b.literal j k).symm))

end
end FinalWeave.After
#print axioms FinalWeave.After.Turn.order
#print axioms FinalWeave.After.Turn.answer
#print axioms FinalWeave.After.align
