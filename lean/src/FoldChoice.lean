import FoldFields

/-! Construct the upper corner and identify the exact logical
event making it possible. The same upper satisfying valuation of
the guarded problem can also be used when X is lowered to zero. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}

def datum (z : W) (a : TotalAssignment) :=
  a 2=true ∧ a 3=true ∧ CNF.evalTotal a (Expand.core (Expand.challenge z))=true ∧
    ∀ i, L z≤ i+N z → a i=false

def set (a : TotalAssignment) (Z Y X S R : Bool) : TotalAssignment :=
  fun j => if j=0 then Z else if j=1 then Y else if j=2 then X else if j=3 then S
    else if j=4 then R else a j

theorem suffix (h : a 2=true) (k : a 3=true)
    (e : CNF.evalTotal a (Expand.core (Expand.challenge z))=true)
    (X Y Z : Bool) (v : Square.rule d Z Y X) :
    valid d z (set a Z Y X true true) := by
  refine ⟨v,fun _ => rfl,.inl rfl,Expand.control _ ?_ ?_ ?_ e⟩
  · exact fun l => (Bool.false_ne_true (l.symm.trans k)).elim
  · exact fun l => (Bool.false_ne_true (l.symm.trans h)).elim
  intro i l
  unfold set
  split_ifs <;> first | rfl | omega

theorem raised (h : trigger z) :
    ∃ a, Expand.solution true z a ∧ high z a := by
  obtain ⟨x,v,o,p⟩ := Expand.yes ((Expand.problem _).mpr h.2)
  let b := set x true true true true true
  have k : valid true z b := suffix p o v true true true (by simp [Square.rule])
  let c := join z (Overall.best z) b
  have t : Expand.solution true z c := (Expand.iff_solution _ _ _).mp
    (Expand.combine (highest h.1) k (fun _ _ _ _ => rfl))
  refine ⟨c,t,?_,?_,?_⟩
  · rw [←first z c,show inside z c=b from Expand.read_all _ _ _];rfl
  · exact (Expand.joins _ _ _ 1).trans rfl
  exact (Expand.joins _ _ _ 2).trans rfl

theorem finite (h : Expand.solution true z a) (e : high z a) :
    ∃ x, vertex (form true z) x ∧ high z x := by
  have r := (Expand.iff_solution _ _ _).mpr h
  let v := Chambers.trim (width (form true z)) a
  have m := room z
  have k (j : ℕ) (t : j≤5+N z) : v j=a j :=
    ite_eq_left (show j<width (form true z) by rw [aligned];omega)
  exact ⟨_,Chambers.full r,(k _ (by omega)).trans e.1,
      (k _ (by unfold offset;omega)).trans e.2.1,(k _ (by unfold offset;omega)).trans e.2.2⟩

theorem prepare (h : trigger z) : ∃ a, datum z a := by
  obtain ⟨a,t,v⟩ := raised h
  obtain ⟨b,u,k⟩ := finite t v
  obtain ⟨p,g⟩ := (exactly _ _ _).mp u
  exact ⟨inside z b,k.2.2,g.2.1.2.1 k.2.1,g.2.1.2.2.2,fun i => p (i+N z)⟩

theorem family (a : TotalAssignment) (h : datum z a)
    (m : ∀ i, 6≤ i → b i=a i) (l : b 3=true) (q : Square.rule d (b 0) (b 1) (b 2)) :
    valid d z b := by
  refine ⟨q,fun _ => l,.inl l,Expand.control _ ?_ ?_ (fun _ v => (m _ v).symm) h.2.2.1⟩
  · intro p;rw [h.2.1] at p;contradiction
  intro p;rw [h.1] at p;contradiction

theorem real (z : W) :
    trigger z ↔ ∃ a, vertex (form true z) a ∧ high z a := by
  constructor
  · intro h;obtain ⟨_,u,v⟩ := raised h;exact finite u v
  rintro ⟨a,h,p⟩
  exact (activated ((exactly _ _ _).mp h).2 p).2.1
end
end KnotRoundTrip.Next.Overall.Fold
