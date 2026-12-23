import SingleMode

/-! Marked witnesses of the same literal board, including a
uniform bit at one fixed position. The formula is never edited. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

def verified (z : Bits) (b s t h x y l : Bool) (w : Bits) :=
  ThreeSAT.Witness (emit z) w ∧ Assignment.get w (Overall.N z)=b ∧
    marks (data z (Assignment.get w)) s t h x y l
def target (z : Bits) (b : Bool) (w : Bits) :=
  verified z b true true true false false true w
def size (z : Bits) := Chambers.width (formula z)
def encode (z : Bits) (u : TotalAssignment) := Assignment.ofFn (size z) u
def issue (z : Bits) (b : Bool) (u : TotalAssignment) :=
  encode z (join z (Overall.best z) b u)
theorem writes (h : CNF.evalTotal u (formula z)=true) :
    ThreeSAT.Witness (emit z) (encode z u) := by
  rw [emit,Inside.Channel.truth (shape z),encode,Assignment.ofFn_length,←CNF.evalTotal_get_internal,
    size,Filling.writes]
  exact ⟨le_rfl,(Chambers.full h).2⟩

theorem good (g : CNF.evalTotal u (formula z)=true) (e : u (Overall.N z)=b)
    (q : marks (data z u) s t h x y l) :
    verified z b s t h x y l (encode z u) := by
  have a := top_width z
  have f (i : ℕ) (k : i≤8) :
      data z (Assignment.get (encode z u)) i=data z u i :=
    Assignment.ofFn_get _ (show i+1+Overall.N z<Chambers.width (formula z) by omega)
  refine ⟨writes g,(Assignment.ofFn_get _ (show Overall.N z<Chambers.width (formula z) by omega)).trans e,?_⟩
  rw [marks,f 7 (by decide),f 8 (by decide),f 3 (by decide),f 0 (by decide),
    f 1 (by decide),f 4 (by decide)]
  exact q

theorem all :
    observes z b s t h x y l ↔ ∃ w, verified z b s t h x y l w := by
  constructor
  · rintro ⟨u,g,e,k⟩
    exact ⟨_,good g e k⟩
  rintro ⟨w,g,e,k⟩
  exact ⟨Assignment.get w,(CNF.evalTotal_get_internal _ _).trans
    ((Inside.Channel.truth (shape z) w).mp g).2,e,k⟩

theorem present (g : Overall.clean z) :
    (∃ w, target z false w) ↔ Tandem.test z := by
  change (∃ w, verified z false true true true false false true w) ↔ _
  rw [←all,factor,Gate.highest g,Gate.point g];simp
theorem deliver (g : Overall.clean z) (k : safe z b v) (a : marks v s t h x y l) :
    verified z b s t h x y l (issue z b v) := by
  exact good (combine (Overall.highest g) k) (flag _ _ _ _)
    (by rw [later];exact a)

def high : TotalAssignment
  | 0 => false
  | 1 => false
  | 2 => true
  | 3 => true
  | 4 => true
  | 5 => false
  | 6 => true
  | 7 => true
  | 8 => true
  | _+9 => true

theorem high_ok (z : Bits) : safe z true high := by
  constructor
  · simp [enabled,high]
  apply Overall.Expand.one_tail (Overall.Expand.typed z) (le_max_left _ _) rfl
  intro i t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 6≤ i from (le_max_left _ _).trans t)
  rfl

theorem high_ticket (g : Overall.clean z) : target z true (issue z true high) :=
  deliver g (high_ok z) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single
