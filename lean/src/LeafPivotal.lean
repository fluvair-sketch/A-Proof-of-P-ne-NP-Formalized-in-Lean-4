import LeafLine

/-! The exact decision at the cut ranges over all legal completions.
There is always an actual negative completion of a read prefix.
Positive completions are classified by two syntactic endings. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

theorem standardized {p : W} (e : col false z=p++ending d) :
    part z=p ∧ sign z=d := by
  have l : stride z=p.length := by
    rw [stride,N,e,List.length_append,show (ending d).length=6 from rfl];omega
  rw [part,sign,l,e,List.take_left,Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self]
  exact ⟨rfl,rfl⟩

theorem genuine (h : canonical z) (p : phase z) :
    col false z=part z++ending (sign z) := by
  have l : 6≤(col false z).length := h.2.2.2.1
  obtain ⟨v,d,r⟩ := yes_end l ((phase_here h).mp p)
  obtain ⟨t,a⟩ := standardized r
  rw [t,a,r]

def broken (p : W) (d : Bool) := p++[d,d,false,true,true,true]
theorem invalid (p : W) (d : Bool) : broken p d∉SAT.language := by
  intro h
  obtain ⟨u,b,t⟩ := yes_end (by simp [broken]) h
  have r := congrArg List.reverse t
  simp [broken,ending] at r

theorem witness_no (p : W) (d : Bool) :
    ∃ y, canonical y ∧ part y=p ∧ sign y=d ∧ ¬phase y := by
  let w := broken p d
  let y := Overall.fixed w
  have s : y∈Row.legal := ⟨_,hit w⟩
  have j : col false y=broken p d := (Overall.actual _ _).1
  have h : canonical y := (canonical_iff _).mpr ⟨s,by rw [N,j];simp [broken]⟩
  have b : stride y=p.length := by rw [stride,N,j];simp [broken]
  refine ⟨y,h,?_,?_,?_⟩
  · rw [part,b,j,broken,List.take_left]
  · rw [sign,b,j,broken,Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [phase_here h,j];exact invalid _ _

theorem affirmative (h : canonical z) :
    (∃ y, canonical y ∧ part y=part z ∧ sign y=sign z ∧ phase y) ↔
      flipWord z false∈SAT.language := by
  constructor
  · rintro ⟨y,g,f,t,u⟩
    have r := (phase_here g).mp u
    rw [genuine g u,f,t] at r
    rwa [flipWord,Bool.xor_false]
  intro v
  rw [flipWord,Bool.xor_false] at v
  have k := readback (part z) (sign z)
  exact ⟨_,valid (part z) (sign z),k.1,k.2,(actual_phase _ _).mpr v⟩

theorem following (M : TM k) (h : canonical z) :
    ambiguous (candidates M Row.legal z (stop z+1)) ↔ flipWord z false∈SAT.language := by
  obtain ⟨v,s,t,u,e⟩ := witness_no (part z) (sign z)
  rw [ambiguous,and_iff_left (show ∃ y∈candidates M Row.legal z (stop z+1), ¬phase y
    from ⟨v,(after M h).mpr ⟨⟨s,t⟩,u⟩,e⟩),←affirmative h]
  exact exists_congr fun a => by rw [after M h];tauto

theorem decisive (M : TM k) (h : canonical z) :
    pivotal M Row.legal z (stop z) ↔
    flipWord z true∈SAT.language ∧ flipWord z false∉SAT.language := by
  rw [pivotal,following M h]
  constructor
  · rintro ⟨⟨⟨y,q,v⟩,_⟩,n⟩
    have w := (before M h).mp q
    have t := (phase_here w.1).mp v
    rw [genuine w.1 v,w.2] at t
    have r : sign y≠sign z := by
      intro p
      exact n ((affirmative h).mp ⟨_,w.1,w.2,p,v⟩)
    have j : (sign z ^^ true)=sign y := by
      revert r;generalize sign y=a;generalize sign z=b;decide +revert
    exact ⟨by rw [flipWord,j];exact t,n⟩
  rintro ⟨t,e⟩
  obtain ⟨v,s,r,_,a⟩ := witness_no (part z) (sign z)
  let d := sign z ^^ true
  exact ⟨⟨⟨_,(before M h).mpr ⟨valid (part z) d,(readback _ _).1⟩,(actual_phase _ _).mpr t⟩,
    v,(before M h).mpr ⟨s,r⟩,a⟩,e⟩

theorem public_change (M : TM k) (p : W) (d : Bool) :
    pivotal M Row.legal (publicBoard p d) (place p.length) ↔
    p++ending (!d)∈SAT.language ∧ p++ending d∉SAT.language := by
  have s : stop (publicBoard p d)=place p.length := by
    rw [stop,stride,count_at,Nat.add_sub_cancel]
  obtain ⟨l,r⟩ := readback p d
  rw [←s,decisive M (valid _ _),flipWord,flipWord,l,r];cases d <;> rfl
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
