import JSpace
import Mathlib.Tactic.FinCases

/-! The four local cup-cap matrices on the five binary tensor factors.
In order 00, 01, 10, 11 the middle block is [-u,1; 1,-v].
All the matrices used in the closing trace commute with K. -/
namespace KnotRoundTrip.Next.Jones.Five
open Matrix
noncomputable section
abbrev Site := Fin 4

def swap : Site → Basis → Basis
  | 0, (a,b,c,d,e) => (b,a,c,d,e)
  | 1, (a,b,c,d,e) => (a,c,b,d,e)
  | 2, (a,b,c,d,e) => (a,b,d,c,e)
  | 3, (a,b,c,d,e) => (a,b,c,e,d)

def l : Site → Basis → Bool
  | 0,x => x.1 | 1,x => x.2.1 | 2,x => x.2.2.1 | 3,x => x.2.2.2.1

def r (i : Site) (x : Basis) := l i (swap i x)
theorem symmetry (i : Site) (x : Basis) : swap i (swap i x)=x := by
  rcases x with ⟨a,b,c,d,e⟩;fin_cases i <;> rfl
theorem same (i : Site) (x : Basis) (h : l i x=r i x) : swap i x=x := by
  rcases x with ⟨a,b,c,d,e⟩
  fin_cases i <;> simp [l,r,swap] at * <;> simp [h]

namespace Ground
variable {R : Type} [CommRing R] (s : Ground R)

theorem pair_weight (i : Site) (x : Basis) : s.weight (swap i x)=s.weight x := by
  rcases x with ⟨a,b,c,d,e⟩
  fin_cases i <;> simp [weight,swap] <;> ac_rfl

def cup (i : Site) : M R := Matrix.of fun a b =>
  if l i a=r i a then 0 else
    (if b=a then s.entry (l i a) else 0)+(if b=swap i a then 1 else 0)

theorem cup_commutes (i : Site) : s.K*s.cup i=s.cup i*s.K := by
  ext a b
  rw [K,diagonal_mul,mul_diagonal,mul_comm (s.cup _ _ _)]
  by_cases h : b=a
  · rw [h]
  by_cases t : b=swap i a
  · rw [t,s.pair_weight]
  simp [cup,h,t]

def E (i : Site) : s.A := ⟨s.cup i,by
  intro g mem
  rw [Set.mem_singleton_iff] at mem
  rw [mem];exact s.cup_commutes _⟩

theorem row (i : Site) (a : Basis) (w : Basis → R) :
    (s.cup i *ᵥ w) a=if l i a=r i a then 0 else
      s.entry (l i a)*w a+w (swap i a) := by
  by_cases h : l i a=r i a
  · simp [mulVec,dotProduct,cup,h]
  simp [mulVec,dotProduct,cup,h,add_mul,ite_mul,Finset.sum_add_distrib]

theorem squared (i : Site) : s.E i*s.E i=(-(s.u+s.v)) • s.E i := by
  apply Subtype.ext
  change s.cup i*s.cup i=(-(s.u+s.v)) • s.cup i
  rw [ext_iff_mulVec]
  intro w
  funext x
  rw [←mulVec_mulVec,smul_mulVec,Pi.smul_apply,smul_eq_mul,row]
  by_cases eq : l i x=r i x
  · rw [ite_eq_left eq,row,ite_eq_left eq,mul_zero]
  have ne : l i (swap i x)≠r i (swap i x) := by unfold r at *;rwa [symmetry,ne_eq,eq_comm]
  rw [ite_eq_right eq,row,row,ite_eq_right eq,ite_eq_right ne,symmetry]
  change s.entry (l i x)*(s.entry (l i x)*w x+w (swap i x))+
      (s.entry (r i x)*w (swap i x)+w x)=_
  have uv := s.uv
  cases a : l i x <;> cases b : r i x
  · exact (eq (a.trans b.symm)).elim
  · simp only [entry,Bool.false_eq_true,ite_true,ite_false]
    linear_combination -(w x)*uv
  · simp only [entry,Bool.false_eq_true,ite_true,ite_false]
    linear_combination -(w x)*uv
  · exact (eq (a.trans b.symm)).elim

theorem specialized (i : Site) : s.point.at0 (s.E i)=wire (swap i)-1 := by
  apply AddMonoidHom.ext
  intro w
  funext x
  change (((s.cup i).map s.ε) *ᵥ w) x=w (swap i x)-w x
  by_cases h : l i x=r i x
  · simp [mulVec,dotProduct,cup,h,same _ _ h]
  have e (b : Bool) : s.ε (s.entry b)= -1 := by cases b <;> simp [entry,s.eu,s.ev]
  simp [mulVec,dotProduct,Matrix.map_apply,cup,h,map_add,apply_ite s.ε,
    e,add_mul,ite_mul,Finset.sum_add_distrib,sub_eq_add_neg,add_comm]
end Ground
end
end KnotRoundTrip.Next.Jones.Five
