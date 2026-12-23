import QuartetBalance

/-! Each link is a literal equality on the two shared columns of two windows. At fixed first control every transfer is unique. The third step depends only on the parity in the central window. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {p : Key}
theorem left_link (g : j<Tandem.span z) (h : Local z F) (l : low F j)
    (p : Key) (s : Four) (c : F (left j p) s 0=p.1) :
    F (left j p) s (gateH j p)=true ↔ F (left j p) s 1=p.2.1 := by
  obtain ⟨x,y,_,_⟩ := forced_counts g h l p
  have f := full (lower g h p (by decide : 0<2)) (y.trans_le x.symm.le)
  exact ⟨fun r => (f _ c r).2,first_guard g h p s c⟩
theorem right_link (g : j<Tandem.span z) (h : Local z F) (l : low F j)
    (p : Key) (s : Four) (c : F (right j p) s 0=p.1) :
    F (right j p) s (gateH j p)=true ↔ F (right j p) s 2=(!p.2.2) := by
  obtain ⟨_,_,x,y⟩ := forced_counts g h l p
  have f := full (upper g h l p (by decide : 0<2)) (y.trans_le x.symm.le)
  exact ⟨blocked g h l p (by decide : 0<2) _ ,fun r => (f _ c r).2⟩

theorem square (g : j<Tandem.span z) (h : Local z F) (l : low F j)
    (p : Key) (d : Bool) :
    (∃! i, F hub i 0=p.1 ∧ F hub i 1=d) ∧
    (∃! i, F (left j p) i 0=p.1 ∧ F (left j p) i 1=d) ∧
    (∃! i, F (right j p) i 0=p.1 ∧ F (right j p) i 2=d) ∧
    (∃! i, F hub i 0=p.1 ∧ F hub i 2=d) := by
  have b := balanced g h l
  have a := (b p.1 d).1
  have c := (b p.1 d).2.1
  obtain ⟨u,_,v⟩ := relabel g h p (by decide : 0<2)
  have q : histogram F (left j p) 0 1 p.1 d=1 := by rw [u];exact a
  have y : histogram F (rightAt 0 j p) 0 2 p.1 d=1 := by rw [v];exact c
  exact ⟨occurrence _ _ _ _ a,occurrence _ _ _ _ q,occurrence _ _ _ _ y,occurrence _ _ _ _ c⟩

theorem middle_arrow (g : j<Tandem.span z) (h : Local z F) (l : low F j)
    (p : Key) (s t : Four) (c : F (left j p) s 0=p.1) (v : F (right j p) t 0=p.1) :
    F (left j p) s (gateH j p)=F (right j p) t (gateH j p) ↔
      F (right j p) t 2=(p.2.2 ^^ !(F (left j p) s 1 ^^ p.2.1)) := by
  rw [Bool.eq_iff_iff,left_link g h l p s c,right_link g h l p t v]
  exact (by decide : ∀ x y a b : Bool, (x=a ↔ y=(!b)) ↔ y=(b ^^ !(x ^^ a))) _ _ _ _

end
end KnotRoundTrip.Next.AnyTicket.Quartet
