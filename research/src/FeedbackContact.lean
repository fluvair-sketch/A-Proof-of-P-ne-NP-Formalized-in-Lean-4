import FeedbackRow

/-! For every arc of the forced walk the two complete challenge rows have equal length and differ at one bit. Any machine claiming the destination bit on the given packet must encounter that very bit on a common past. The agreement ends precisely there. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Native
open Complexity Complexity.TM
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
variable {p c r x y : W} {A R : W → W} {i j w n : ℕ} {S : List W}

variable {a d : W → W} {u v : Atom (Fin (Shore.width p))}
abbrev reads (M : TM j) (p : W) (a d : W → W) (i : Fin (Shore.width p)) :=
  ∀ x : Row p, Elevator.Third.Verdict M (word x) (response p a d x i)

theorem tape_at (r : Bits (Fin w)) (i : Fin w) :
    Elevator.Third.tape (word r) (i.val+1)=Γ.ofBool (r i) := by
  rw [Elevator.Third.tape,Tape.init_cells_succ,List.getElem?_map]
  have l : i.val<(word r).length := by rw [nbits];exact i.isLt
  rw [List.getElem?_eq_getElem l]
  change Γ.ofBool ((word r)[i.val])=_
  simp [word]
theorem same_prefix {x y : Bits (Fin w)} {i : Fin w} (h : toggle x y i) :
    Elevator.Third.agrees (word x) (word y) (i.val+1) := by
  intro k b
  cases k with
  | zero => rfl
  | succ k =>
    let m : Fin w := ⟨k,by omega⟩
    have n : m≠i := fun v => by
      have w := congrArg Fin.val v
      change k=i.val at w;omega
    exact (tape_at x m).trans ((congrArg Γ.ofBool (h.2 _ n)).trans (tape_at y m).symm)
theorem differs {x y : Bits (Fin w)} {i : Fin w} (h : toggle x y i) :
    Elevator.Third.tape (word x) (i.val+1)≠Elevator.Third.tape (word y) (i.val+1) := by
  rw [tape_at,tape_at]
  exact (by decide : ∀ a b : Bool, a≠b → Γ.ofBool a≠Γ.ofBool b) _ _ h.1

def Contact (M : TM j) (x y : Row p) (i : Fin (Shore.width p)) (t : ℕ) :=
  Elevator.Third.arrival M (word x) (i.val+1) t ∧
  Elevator.Third.arrival M (word y) (i.val+1) t ∧
  Elevator.Third.samePast M (word x) (word y) t ∧
  ¬Elevator.Third.joint M (word x) (word y) t ∧
  (∀ r<t, Elevator.Third.joint M (word x) (word y) r) ∧ i.val+1≤t ∧
  ¬M.halted (Elevator.Third.run M (word x) t)

theorem contact {M : TM j} (e : edge (response p a d) u v) (solver : reads M p a d v.1) :
    ∃ x y : Row p, toggle x y u.1 ∧ x u.1=u.2 ∧ response p a d x v.1=v.2 ∧
      response p a d y v.1=(!v.2) ∧
      ∃! t, Contact M x y u.1 t := by
  obtain ⟨x,y,h,b,t,r⟩ := e
  have k := same_prefix h
  obtain ⟨s,j,unique⟩ := Elevator.Third.forced (Nat.succ_pos _) k (solver x) (solver y) r
  obtain ⟨g,q⟩ := Elevator.Third.same_arrival j k
  have z := (by decide : ∀ i j k : Bool, i=k → i≠j → j=(!k)) _ _ _ t r
  refine ⟨x,y,h,b,t,z,s,⟨j,q,g,?_,?_,j.1.symm.trans_le (Elevator.Third.speed ..),?_⟩,
    fun _ f => unique _ f.1⟩
  · exact mt (Elevator.Third.safe_cross M _ _ j k).mp (differs h)
  · exact fun _ l => (Elevator.Third.intersection ..).mpr (Elevator.Third.before M g l)
  exact Elevator.Third.needs_more g (solver x) (solver y) r

end Native

end
end KnotRoundTrip.Next.Feedback
