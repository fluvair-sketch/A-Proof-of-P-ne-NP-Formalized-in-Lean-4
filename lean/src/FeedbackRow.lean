import FeedbackGrid
import FeedbackTwist

/-! The two arms act on the actual unshortened input row. A signed arc is witnessed by two rows that differ in exactly one actual bit and by the two printed short words returned on them. No continuation into malformed rows is used. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Native
open Complexity Complexity.TM
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
variable {p c r x y : W} {A R : W → W} {i j w n : ℕ} {S : List W}

abbrev Row (p : W) := Bits (Fin (Shore.width p))
def take (w : ℕ) (x : W) : Bits (Fin w) := fun i => x[i.val]?.getD false
def word {w : ℕ} (v : Bits (Fin w)) := List.ofFn v
theorem nbits {w} (x : Bits (Fin w)) : (word x).length=w := List.length_ofFn
theorem round (u : Bits (Fin w)) : take w (word u)=u := by
  funext i
  simp [take,word,i.isLt]
theorem raw (l : r.length=w) : word (take w r)=r := by
  apply List.ext_getElem (by rw [nbits,l])
  intro i _ h
  simp [word,take,h]
def response (p : W) (a d : W → W) : Network (Fin (Shore.width p)) :=
  fun x => take (Shore.width p) (d (a (word x)))

variable {a d : W → W}
theorem hit (h : Legal p S a d) (u : Row p) : word (response p a d u)=d (a (word u)) :=
  raw (new_row h (nbits u)).1
theorem no_fixed (h : Legal p S a d) : ¬∃ u, response p a d u=u := by
  rintro ⟨u,f⟩
  have e := (hit h u).symm.trans (congrArg word f)
  exact (new_row h (nbits u)).2 (by rw [e];simp)
theorem odd_return (h : Legal p S a d) :
    (∃ (u : Atom (Fin (Shore.width p))) (w : List Bool),
      Route (response p a d) u (opp u) w ∧ w.count true%2=1 ∧
        KnotRoundTrip.B2.lifts (parity w) 1 ∧ KnotRoundTrip.B2.lifts (parity w) 3) ∧
    ∀ t, ¬compatible (response p a d) t := odd (no_fixed h)

def flags (p : W) (a d : W → W) (u v : Atom (Fin (Shore.width p))) :=
  ∃ x y : Row p, toggle x y u.1 ∧ x u.1=u.2 ∧
    a (word x)≠a (word y) ∧
    (d (a (word x)))[v.1.val]?=some v.2 ∧
    (d (a (word y)))[v.1.val]?=some (!v.2)
theorem demonstrates (g : Legal p S a d) {u v}
    (e : edge (response p a d) u v) : flags p a d u v := by
  obtain ⟨x,y,k,m,b,r⟩ := e
  have d' : response p a d y v.1=(!v.2) :=
    (by decide : ∀ a b c : Bool, a=c → a≠b → b=(!c)) _ _ _ b r
  refine ⟨x,y,k,m,?_,?_,?_⟩
  · intro t
    apply r
    rw [response,response,t]
  · rw [←hit g x]
    simpa only [word,List.getElem?_ofFn,v.1.isLt,↓reduceDIte,Fin.eta] using congrArg some b
  rw [←hit g y]
  simpa only [word,List.getElem?_ofFn,v.1.isLt,↓reduceDIte,Fin.eta] using congrArg some d'

theorem back {I : Type} [Fintype I] {f : Network I} (q : negative f) (r : I → ℕ) :
    ∃ x y, edge f x y ∧ r y.1≤r x.1 := by
  by_contra! no
  obtain ⟨x,w⟩ := q
  have go {v} (h : reaches f x v) : x=v ∨ r x.1<r v.1 := by
    induction h with
    | refl => exact .inl rfl
    | tail _ t ih =>
      rcases ih with rfl | u
      · exact .inr (no _ _ t)
      exact .inr (u.trans (no _ _ t))
  have g := (go w).resolve_right (lt_irrefl _)
  have b := congrArg Prod.snd g
  exact (by decide : ∀ d : Bool, d≠(!d)) x.2 b
theorem noncausal (h : Legal p S a d) (r : Fin (Shore.width p) → ℕ) :
    ∃ u v, flags p a d u v ∧ r v.1≤r u.1 := by
  obtain ⟨u,v,b,g⟩ := back (negative_of_no_fixed (no_fixed h)) r
  exact ⟨_,_,demonstrates h b,g⟩

end Native

end
end KnotRoundTrip.Next.Feedback
