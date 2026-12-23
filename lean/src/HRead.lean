import HTree
namespace KnotRoundTrip.Next.Universal.Hide
open KnotRoundTrip.Next.Universal.Small (Tuple data)
open Switch (Code reference turned)
open scoped Classical
noncomputable section
variable {I : Type} {p : S} {s : Bool} {u : Tuple I}

def Ready (u : Tuple I) (p : S) (s : Bool) := ∀ i, reference u i=conj p (turned ref s i)
theorem prepared (h : Ready u p s) (q : Code) :
    value (data u) (Switch.lift q)=conj p (value (turned ref s) q) := by
  rw [Switch.lift_ok]
  exact Switch.rename p h _

theorem about (f : Name I → S) (a b : Word (Name I)) : value f (comm a b)=
    Small.commutator (value f a) (value f b) := action _ _ _

theorem leaf_on (r : Ready u p s) {i : I} (pin : data u (.inr i)=conj p (ref 0)) :
    value (data u) (leaf i)=conj p A := by
  obtain ⟨a,b,_,_⟩ := constants s
  have e : value (data u) (gate i)=conj p (Small.commutator (ref 1) (ref 0)) := by
    rw [gate,about,prepared r,a,show value (data u) [(.inr i,true)]=data u (.inr i) by
      simp [value,factor],pin,com]
  rw [leaf,join,eval,e,prepared r,b,←sd,←Frame.mult]
  exact congrArg (conj p) localRules.1

theorem carried (r : Ready u p s) {v w : Word (Name I)}
    (a : value (data u) v=conj p A) (b : value (data u) w=conj p A) :
    value (data u) (combine v w)=conj p A := by
  obtain ⟨f,_,g,_⟩ := constants s
  rw [combine,eval,about,eval,prepared r,prepared r,f,g,a,b,← sd,com,← sd]
  exact congrArg (conj p) localRules.2.1

theorem all (r : Ready u p s) {n : ℕ} {f : ℕ → I}
    (pins : ∀ k<2^n, data u (.inr (f k))=conj p (ref 0)) :
    value (data u) (tree n f)=conj p A := by
  induction n generalizing f with
  | zero => exact leaf_on r (pins 0 (by decide))
  | succ n ih =>
    rw [tree]
    exact carried r (ih fun j h => pins j (by rw [pow_succ];omega))
      (ih fun j h => pins (2^n+j) (by rw [pow_succ];omega))

theorem enabled (r : Ready u p s) {n : ℕ} {f : ℕ → I}
    (pins : ∀ k<2^n, data u (.inr (f k))=conj p (ref 0)) :
    value (data u) (mask n f)=conj p D := by
  rw [mask,eval,prepared r,(constants s).2.2.1,all r pins,← sd]
  exact congrArg (conj p) localRules.2.2

end
end KnotRoundTrip.Next.Universal.Hide
