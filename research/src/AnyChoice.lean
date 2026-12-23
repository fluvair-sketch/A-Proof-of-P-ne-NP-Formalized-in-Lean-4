import FourthMiddle

/-! A private block has three selector tests but only two implications depending on the selector. Among the old pattern and its three Hamming neighbours, one pinned row can lose at most one choice. This includes a pin on a private auxiliary gate. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

abbrev Key := Bool × Bool × Bool
def key (a : TotalAssignment) : Key := (a 0,a 1,a 2)
def num (p : Key) := 4*p.1.toNat + 2*p.2.1.toNat + p.2.2.toNat
def readKey (n : ℕ) : Key :=
  (decide (n/4%2=1),decide (n/2%2=1),decide (n%2=1))
def head (p : Key) (i : ℕ) : Bool :=
  if i=0 then p.1 else if i=1 then p.2.1 else p.2.2
def choose (p : Key) (d : Fin 4) : Key :=
  (if d=0 then !p.1 else p.1,if d=1 then !p.2.1 else p.2.1,if d=2 then !p.2.2 else p.2.2)
def same2 (p q : Key) := p.1=q.1 ∧ p.2.1=q.2.1
def gate (p q : Key) (h t : Bool) :=
  (same2 p q → h=true) ∧ (h=true → p.2.2=q.2.2 → t=true)

theorem canonical : ∀ p : Key, readKey (num p)=p ∧ num p<8 := by decide
theorem legal_num : ∀ n : Fin 8, num (readKey n)=n := by decide
theorem old_front (a : TotalAssignment) (l : i<3) : head (key a) i=a i := by
  interval_cases i <;> rfl
theorem keep_front (p : Key) (d : Fin 4) (l : i<3) (h : d.val≠i) :
    head (choose p d) i=head p i := by
  interval_cases i <;> fin_cases d <;> first | rfl | exact (h rfl).elim

instance instSame (p q : Key) : Decidable (same2 p q) := by unfold same2;infer_instance
instance instGate (p q : Key) (h t : Bool) : Decidable (gate p q h t) := by
  unfold gate;infer_instance

/- If the first wire is low, avoid making its prefix match. If high,
    the only newly active test is the third bit. -/
set_option maxHeartbeats 4000000 in
theorem one_loss : ∀ (p q : Key) (h t : Bool), gate p q h t →
    ∃ i : Fin 4, ∀ d : Fin 4, d≠i →
      choose p d≠q ∧ gate (choose p d) q h t := by
  decide +kernel

def cell (q : Key) (j r : ℕ) := 3+32*j+4*num q+r
def home (i : ℕ) := readKey (((i-3)/4)%8)
def row (i : ℕ) := (i-3)/32
def part (i : ℕ) := (i-3)%4
theorem at_cell (q : Key) (j : ℕ) (l : i<4) :
    3≤cell q j i ∧ home (cell q j i)=q ∧ row (cell q j i)=j ∧ part (cell q j i)=i := by
  have u := (canonical q).2
  unfold cell home row part
  have v : (3+32*j+4*num q+i-3)/4%8=num q := by omega
  rw [v,(canonical q).1]
  exact ⟨by omega,rfl,by omega,by omega⟩
theorem as_cell (a : 3 ≤ i) : cell (home i) (row i) (part i)=i := by
  have q := legal_num ⟨(i-3)/4%8,by omega⟩
  change num (readKey ((i-3)/4%8))=(i-3)/4%8 at q
  unfold cell home row part
  rw [q];omega

end
end KnotRoundTrip.Next.AnyTicket
