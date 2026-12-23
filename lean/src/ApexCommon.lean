import ApexTickets

/-! One and the same finite ticket, computed before either sign,
for each of the 38 common positions. This covers each of the ten
externally affirmative addresses on both sides. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def shared (t h x y l : Bool) :=
  address h x y ∧ ¬(h=true ∧ l=true ∧ t=true)
def payload (s t h x y l : Bool) : TotalAssignment
  | 0 => x
  | 1 => y
  | 2 => t
  | 3 => h
  | 4 => l
  | 5 => t
  | 6 => !t
  | 7 => s
  | 8 => t
  | _+9 => !t

theorem valid (v : shared t h x y l) (s p q : Bool) (z : Bits) :
    safe p q z (payload s t h x y l) := by
  refine ⟨⟨v.1.1,v.1.2,?_,fun _ u => u,fun _ w => w⟩,?_⟩
  · intro i j
    change (!t)=true
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact fun k => v.2 ⟨i,j,k⟩
  have f (i : ℕ) (a : 6≤ i) : skip 3 (payload s t h x y l) i=(!t) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' a
    rfl
  cases t
  · apply Overall.Expand.one_tail (Overall.Expand.typed z) (le_max_left _ _) rfl
    exact fun i a => f i ((le_max_left _ _).trans a)
  apply Overall.Expand.zero_tail (Overall.Expand.typed z) (le_max_left _ _) rfl
  exact fun i a => f i ((le_max_left _ _).trans a)

def make (r : TotalAssignment) (z : Bits) :=
  Assignment.ofFn (size z) (join z (Overall.best z) r)
def send (s t h x y l : Bool) := make (payload s t h x y l)

theorem delivered (g : Overall.clean z) (e : shared t h x y l) (s p q : Bool) :
    labelled p q z s t h x y l (send s t h x y l z) := by
  let f := payload s t h x y l
  have r := valid e s p q z
  have v := combine (Overall.highest g) r
  constructor
  · rw [emit,Inside.Channel.truth (typed p q z),send,make,Assignment.ofFn_length,bound p q,
      ←CNF.evalTotal_get_internal,Filling.writes]
    exact ⟨le_rfl,(Chambers.full v).2⟩
  have n : 8+Overall.N z<size z := (room p q z).trans_eq (bound p q z).symm
  have a (i : ℕ) (k : i≤8) :
      Overall.Expand.inside z (Assignment.get (send s t h x y l z)) i=f i :=
    (Assignment.ofFn_get _ (lt_of_le_of_lt (Nat.add_le_add_right k _) n)).trans
      (Overall.Expand.joins _ _ _ _)
  exact ⟨a 7 (by decide),a 8 (by decide),a 3 (by decide),a 0 (by decide),a 1 (by decide),
    a 4 (by decide)⟩
theorem external_yes (g : Overall.clean z) (e : address h x y) (s p q l : Bool) :
    labelled p q z s false h x y l (send s false h x y l z) :=
  delivered g ⟨e,fun k => Bool.false_ne_true k.2.2⟩ s p q

end
end KnotRoundTrip.Next.Shore.Apex.Gate
