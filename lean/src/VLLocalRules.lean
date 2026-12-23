import VLInventoryRatio
import CompleteWord

/-!
Only local data occur in the row system. At the boundary a witness
can extend the prefix by at most one bit. In the interior a live
parent has a live child. The box is closed under these two moves.
-/
namespace VerifierLift.Local
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open LivePairs (Query yes view)
open Inventory (domain positive member on defect missed wrong)
variable {k L : ℕ} {u v : Query}

abbrev Letter := List ℕ
def next (u : Query) (b : Bool) : Query := (u.1,u.2++[b])
def height (u : Query) := u.1.length-u.2.length
def boundary (u : Query) :=
  ThreeSAT.Witness u.1 u.2 ∨ ThreeSAT.Witness u.1 (u.2++[false]) ∨
    ThreeSAT.Witness u.1 (u.2++[true])
def usable (u : Query) := height u=0 → ¬boundary u

theorem last (z : height u=0) : boundary u ↔ yes u := by
  constructor
  · rintro (h|h|h)
    · exact ⟨_,h,List.prefix_rfl⟩
    · exact ⟨_,h,List.prefix_append _ _⟩
    · exact ⟨_,h,List.prefix_append _ _⟩
  · rintro ⟨w,h,t,rfl⟩
    have len := ThreeSAT.witness_length_le _ _ h
    rw [List.length_append] at len
    unfold height at z
    have small : t.length≤1 := by omega
    rcases t with _|⟨b,_|⟨c,t⟩⟩
    · rw [List.append_nil] at h
      exact Or.inl h
    · cases b
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · simp at small

theorem down (p : 0<height u) (b : Bool) : height (next u b)+1=height u := by
  simp only [height,next,List.length_append,List.length_cons,List.length_nil] at p ⊢
  omega

theorem inside (a : u∈domain L) (p : 0<height u) (b : Bool) :
    next u b∈domain L := by
  obtain ⟨s,t⟩ := member.mp a
  rw [member]
  simp only [next,List.length_append,List.length_cons,List.length_nil]
  unfold height at p
  omega

theorem parent (b : Bool) (p : yes (next u b)) : yes u := by
  obtain ⟨w,h,e⟩ := p
  exact ⟨w,h,(List.prefix_append u.2 [b]).trans e⟩

theorem split (p : 0<height u) (a : yes u) : yes (next u false) ∨ yes (next u true) :=
  SolverImage.children (x:=u.1) (p:=u.2) a (by unfold height at p;omega)

theorem local_no (no : ¬yes u) : usable u := fun z => mt (last z).mp no

def bright (k L : ℕ) (t : Letter) := ∃ w∈positive L, view k w=t
def shade (k L : ℕ) (t : Letter) : ℝ := if bright k L t then 1 else 0

theorem pure (ok : defect k L=0) (a : u∈domain L) :
    bright k L (view k u) ↔ yes u := by
  constructor
  · rintro ⟨v,b,e⟩
    by_contra no
    have h : 0<(missed k L).card := Finset.card_pos.mpr ⟨u,wrong.mpr ⟨a,no,v,b,e.symm⟩⟩
    exact not_lt_of_ge ok.le h
  · exact fun h => ⟨u,on.mpr ⟨a,h⟩,rfl⟩

def demand (k : ℕ) (u : Query) (x : Letter → ℝ) :=
  x (view k u) - if height u=0 then 0 else
    x (view k (next u false))+x (view k (next u true))

/-- The positive inequalities are read from the proposed witness w.
The nonpositive inequalities need no label or negative oracle. -/
def Fits (k L : ℕ) (x : Letter → ℝ) (e : ℝ) :=
  (∀ u∈domain L, ∀ w, Follow.Ext u w → 1≤x (view k u)+e) ∧
  (∀ u∈domain L, usable u → demand k u x≤e)

theorem upper (ok : defect k L=0) : Fits k L (shade k L) 0 := by
  refine ⟨fun u a w hit => ?_,fun u a use => ?_⟩
  · have z : yes u := ⟨w,hit⟩
    rw [shade,ite_eq_left ((pure ok a).mpr z),add_zero]
  · have nn (t : Letter) : 0≤shade k L t := by unfold shade;split <;> norm_num
    by_cases z : height u=0
    · have bad : ¬bright k L (view k u) := mt (pure ok a).mp (mt (last z).mpr (use z))
      rw [demand,ite_eq_left z,shade,ite_eq_right bad,sub_zero]
    have p : 0<height u := Nat.pos_of_ne_zero z
    rw [demand,ite_eq_right z,sub_nonpos]
    by_cases h : yes u
    · rw [shade,ite_eq_left ((pure ok a).mpr h)]
      rcases split p h with y|y
      · have eq : shade k L (view k (next u false))=1 :=
          ite_eq_left ((pure ok (inside a p _)).mpr y)
        rw [eq]
        exact le_add_of_nonneg_right (nn _)
      · have eq : shade k L (view k (next u true))=1 :=
          ite_eq_left ((pure ok (inside a p _)).mpr y)
        rw [eq]
        exact le_add_of_nonneg_left (nn _)
    · rw [shade,ite_eq_right (mt (pure ok a).mp h)]
      exact add_nonneg (nn _) (nn _)

end
end VerifierLift.Local
