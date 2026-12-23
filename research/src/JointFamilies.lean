import JointLifts

/-! Instantiate the general record bound on the two actual questions.
The first family has exactly the same positive zero representative on
all four splices. In the second family, admission of zero itself can
distinguish the splices in polynomial time. -/
namespace KnotRoundTrip.Next.JointObservation
open Complexity BarrierRoundTrip
open scoped Classical
noncomputable section
def slow (n : ℕ) := Nat.log 2 n+1
def oneWeight (_ : ℕ) := 1

def sheet (s : Bool) (k : ℕ) : Case (Spot.problem s) where
  A := Dense.Table k
  finite := inferInstance
  N := Dense.boardSize k
  c := 2*(Dense.center k).encode.length
  h := Dense.bits k
  count := Dense.many k
  data := Dense.panel s k

def primary (s : Bool) : Schedule (Spot.problem s) slow where
  row := sheet s
  coefficient := 1146^2
  fits := by
    intro k p
    obtain ⟨_,_,_,lo,hi⟩ := Dense.scale p
    have h : Dense.bits k*(1*Dense.gapCount k)≤Dense.bits k*(2*(Dense.center k).encode.length) := by
      rw [Dense.space];exact Nat.mul_le_mul_left _ (by omega)
    have b := Dense.asymptotic lo hi h
    rw [one_mul] at b
    exact ⟨Nat.lt_two_pow_self.le.trans lo,Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _),
      b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))⟩

theorem primary_copy (s : Bool) : imitates (primary s) Dense.language :=
  fun _ u v => Dense.same s u v

def other (s : Bool) (k : ℕ) : Case ((Spot.problem s)ᶜ) where
  A := Dense.Vec k
  finite := inferInstance
  N := Columns.N k
  c := 28*k+2
  h := k
  count := by simp [Dense.Vec]
  data := Columns.instanceFor _ k (Columns.genuine s k)

def secondary (s : Bool) : Schedule ((Spot.problem s)ᶜ) oneWeight where
  row := other s
  coefficient := 96^2
  fits := by
    intro k p
    change k≤Columns.N k ∧ k≤k ∧ (Columns.N k)^2≤96^2*1*(k*(28*k+2))
    unfold Columns.N
    exact ⟨by omega,le_rfl,by nlinarith⟩

theorem secondary_copy (s : Bool) : imitates (secondary s) Spot.validZeroᶜ := by
  intro k i j
  exact not_congr ((Columns.control k i j).trans (Columns.genuine s k i j).symm)

theorem lifted (s : Bool) :
    PNP.Observation.HasCommonBoundary (light slow) (Spot.problem s) ∧
    PNP.Observation.HasCommonBoundary (light oneWeight) (Spot.problem s) ∧
    light slow ⊆ P ∧ light oneWeight ⊆ P ∧
    Dense.language∈P ∧ Dense.language∉light slow ∧
    Spot.validZero∈P ∧ Spot.validZeroᶜ∉light oneWeight ∧
    ¬PNP.Observation.HasCommonBoundary (observed (primary s) ∪ {Dense.language}) (Spot.problem s) ∧
    ¬PNP.Observation.HasCommonBoundary (observed (secondary s) ∪ {Spot.validZeroᶜ}) (Spot.problem s)ᶜ := by
  obtain ⟨a,b,_,r⟩ := sharp _ Dense.public_test (primary_copy s)
  obtain ⟨h,j,_,q⟩ := sharp _ (P_compl Spot.knowsZero) (secondary_copy s)
  obtain ⟨u,v,m,n,t⟩ := h
  rw [compl_compl] at n
  exact ⟨a,⟨v,u,n,m,fun x e => (t x e).symm⟩,poly _ (fun _ => Nat.succ_pos _),
    poly _ (fun _ => Nat.succ_pos _),Dense.public_test,b,Spot.knowsZero,j,r,q⟩

end
end KnotRoundTrip.Next.JointObservation
