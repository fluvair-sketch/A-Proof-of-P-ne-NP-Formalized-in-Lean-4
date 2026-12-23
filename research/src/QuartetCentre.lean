import QuartetBalance

/-! Four equally weighted rows with all three pair margins uniform must have one of the two parity patterns. No initial balance assumption appears in the price-to-parity theorem. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {a₀ b₀ : Obs}

theorem fst_unique {x y : Obs} {a b : Bool} (o : joint x y a b=1)
    {u v : Fin 4} (h : x u=a) (l : y u=b) (p : x v=a) (q : y v=b) : u=v :=
  (occurrence x y a b o).unique ⟨h,l⟩ ⟨p,q⟩

def parity (F : Family) (e : Bool) :=
  ∀ i, F hub i 2=(F hub i 0 ^^ F hub i 1 ^^ e)
theorem determined {e f : Bool} (l : parity F e) (h : parity F f) : e=f := by
  have a := (l 0).symm.trans (h 0)
  exact (by decide : ∀ x y z : Bool, (x ^^ y)=(x ^^ z) → y=z) _ _ _ a
theorem classification (h : uniformPairs F) : ∃! e, parity F e := by
  let X := pick F hub 0
  let Y := pick F hub 1
  let Z := pick F hub 2
  have choose (a b) : ∃ i, X i=a ∧ Y i=b := (occurrence X Y _ _ (h a b).1).exists
  obtain ⟨s,g,u⟩ := choose false false
  obtain ⟨t,k,v⟩ := choose true true
  have same (i j) (a b) (d : X i=a) (f : Y i=b) (r : X j=a) (l : Y j=b) : i=j :=
    fst_unique (h a b).1 d f r l
  have col (i j) (a b) (d : X i=a) (f : Y i=b) (r : X j=a) (l : Y j≠b) :
      Z i≠Z j := by
    intro x
    have e := fst_unique (h a (Z j)).2.1 d x r rfl
    exact l (e ▸ f)
  have row (i j) (a b) (d : X i=a) (f : Y i=b) (r : X j≠a) (l : Y j=b) :
      Z i≠Z j := by
    intro x
    have e := fst_unique (h b (Z j)).2.2 f x l rfl
    exact r (e ▸ d)
  have sameZ : Z t=Z s := by
    obtain ⟨m,x,y⟩ := choose false true
    have y₁ := col s m _ _ g u x (by rw [y]; decide)
    have y₂ := row t m _ _ k v (by rw [x]; decide) y
    exact (by decide : ∀ i j k : Bool, i≠k → j≠k → j=i) _ _ _ y₁ y₂
  suffices clear : parity F (Z s) from ⟨_,clear,fun _ t => determined t clear⟩
  intro i
  change Z i=(X i ^^ Y i ^^ Z s)
  cases a : X i <;> cases b : Y i
  · have q := same i s _ _ a b g u
    simp [q]
  · have p := col s i _ _ g u a (by rw [b];decide)
    exact (by decide : ∀ x y : Bool, x≠y → y=(false ^^ true ^^ x)) _ _ p
  · have p := row s i _ _ g u (by rw [a];decide) b
    exact (by decide : ∀ x y : Bool, x≠y → y=(true ^^ false ^^ x)) _ _ p
  have q := same i t _ _ a b k v
  simp [q,sameZ]
theorem centre_forced (g : j<Tandem.span z) (h : optimal z F j) :
    ∃! e, parity F e := classification (balanced g h.1 (optimal_iff.mp h).2)
theorem prescribed (e : Bool) : parity (records e) e := by
  intro i
  cases e <;> fin_cases i <;> rfl

end
end KnotRoundTrip.Next.AnyTicket.Quartet
