import CutMachine

/-!
A general conversion without any geometric promise on the machine.
For a fixed public input x, a rival is another input on which the
specified answer must change. A vertical support is the set of
coordinates distinguishing that rival from x. First contact with a
support defines a horizontal cut in the space of all correct runs.
Prices are lower bounds, not an assumption on program structure.
-/
namespace Elevator.Information
open Complexity Finset KnotRoundTrip.Next
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
abbrev Bits := List Bool
variable {A : Type} {x : Bits} {y : A → Bits}

def different (x : Bits) (y : A → Bits) (p : ℤ) (a : A) :=
  symbolAt x p≠symbolAt (y a) p
def exposure (x : Bits) (y : A → Bits) (walk : ℕ → ℤ) (a : A) (t : ℕ) :=
  ∃ j<t, different x y (walk j) a
def frontier (x : Bits) (y : A → Bits) (walk : ℕ → ℤ) (a : A) (j : ℕ) :=
  ¬exposure x y walk a j ∧ different x y (walk j) a

theorem first {walk : ℕ → ℤ} {a : A} {t : ℕ} (e : exposure x y walk a t) :
    ∃! j, j<t ∧ frontier x y walk a j := by
  obtain ⟨j,h,p⟩ := e
  have p0 : ∃ i, different x y (walk i) a := ⟨j,p⟩
  let d := Nat.find p0
  have bad : different x y (walk d) a := Nat.find_spec p0
  have lim : d≤j := Nat.find_min' p0 p
  have early : ¬exposure x y walk a d := by
    rintro ⟨i,l,m⟩
    exact (not_le.mpr l) (Nat.find_min' p0 m)
  refine ⟨d,⟨lt_of_le_of_lt lim h,early,bad⟩,?_⟩
  rintro i ⟨_,none,now⟩
  exact le_antisymm (le_of_not_gt (fun less => none ⟨d,less,bad⟩)) (Nat.find_min' p0 now)

def conflicts (L : Language) (x : Bits) (y : A → Bits) :=
  ∀ a, x∈L ↔ y a∉L

def reads (P : OneHead) (x : Bits) (t : ℕ) := (orbit P.next t (P.start x)).pos
def correctAt (P : OneHead) (L : Language) (x : Bits) (t : ℕ) :=
  P.result (orbit P.next t (P.start x)).control=some (decide (x∉L))

/-- The permanent inputs are allowed to differ away from visited
locations. Preserve the entire writable history wherever the original
symbols agree. No finite-state merge or input erasure is postulated. -/
def agree (P : OneHead) (u v : P.Config) :=
  u.control=v.control ∧ u.pos=v.pos ∧ ∀ i, u.label i=v.label i → u.tape i=v.tape i

theorem step {P : OneHead} {u v : P.Config} (p : agree P u v) (e : u.label u.pos=v.label u.pos) :
    agree P (P.next u) (P.next v) := by
  have policy : P.action u=P.action v := by
    rw [OneHead.action,OneHead.action,p.2.2 _ e,e,p.1,p.2.1]
  refine ⟨congrArg Prod.fst policy,by simp only [OneHead.next,policy,p.2.1],?_⟩
  intro i h
  have cell := p.2.2 i h
  simp only [OneHead.next,p.2.1,policy,cell]

theorem intact (P : OneHead) (x z : Bits) (t : ℕ)
    (blind : ∀ j<t, symbolAt x (reads P x j)=symbolAt z (reads P x j)) :
    agree P (orbit P.next t (P.start x)) (orbit P.next t (P.start z)) := by
  induction t with
  | zero => exact ⟨rfl,rfl,fun _ e => congrArg P.seed e⟩
  | succ t ih =>
    have labels (u : Bits) (i : ℕ) : (orbit P.next i (P.start u)).label=symbolAt u := by
      induction i with
      | zero => rfl
      | succ i prev => rw [orbit_add P.next i 1];exact prev
    have h := ih (fun j a => blind j (by omega))
    rw [orbit_add P.next t 1,orbit_add P.next t 1 (P.start z)]
    apply step h
    rw [labels,labels]
    exact blind _ (by omega)

theorem must {P : OneHead} {L : Language} {t : ℕ} (opposed : conflicts L x y)
    (base : correctAt P L x t) (others : ∀ a, ∃ r, correctAt P L (y a) r) (a : A) :
    ∃! j, j<t ∧ frontier x y (reads P x) a j := by
  apply first
  by_contra hidden
  have same (j : ℕ) (lo : j<t) : symbolAt x (reads P x j)=symbolAt (y a) (reads P x j) :=
    Classical.byContradiction fun ne => hidden ⟨j,lo,ne⟩
  have eq := (intact P _ _ _ same).1
  unfold correctAt at base
  rw [eq] at base
  obtain ⟨r,other⟩ := others a
  have test := decide_eq_decide.mp (Tape.consistent base other)
  have flip := opposed a
  tauto

/-- Dual packing. Each cell may be charged by several rivals.
No step can pay more than cap, and each rival must be hit once. -/
def load [Fintype A] (x : Bits) (y : A → Bits) (w : A → ℕ) (p : ℤ) :=
  ∑ a, if different x y p a then w a else 0

theorem bound [Fintype A] (x : Bits) (y : A → Bits) (w : A → ℕ)
    {cap : ℕ} (width : ∀ p, load x y w p≤cap)
    {t : ℕ} {walk : ℕ → ℤ} (paid : ∀ a, exposure x y walk a t) :
    ∑ a, w a ≤ t*cap := by
  let debit (a : A) (j : ℕ) := if different x y (walk j) a then w a else 0
  have own (a) : w a ≤ ∑ j∈range t, debit a j := by
    obtain ⟨j,h,p⟩ := paid a
    have q := single_le_sum (f:=debit a) (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
    simpa only [debit,ite_eq_left p] using q
  calc
    _ ≤ ∑ a, ∑ j∈range t, debit a j := sum_le_sum (fun a _ => own a)
    _ = ∑ j∈range t, load x y w (walk j) := sum_comm
    _ ≤ ∑ _j∈range t, cap := sum_le_sum fun j _ => width _
    _ = t*cap := by rw [sum_const,card_range,smul_eq_mul]

theorem physical [Fintype A] {P : OneHead} {L : Language} {t : ℕ}
    (opposed : conflicts L x y)
    (base : correctAt P L x t) (others : ∀ a, ∃ r, correctAt P L (y a) r)
    (w : A → ℕ) {cap : ℕ} (width : ∀ p, load x y w p≤cap) :
    ∑ a, w a ≤ t*cap := by
  apply bound _ _ _ width (walk:=reads P x)
  intro a
  obtain ⟨j,⟨lo,_,h⟩,_⟩ := must opposed base others a
  exact ⟨j,lo,h⟩

end
end Elevator.Information
#print axioms Elevator.Information.intact
#print axioms Elevator.Information.must
#print axioms Elevator.Information.physical
