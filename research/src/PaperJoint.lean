import MiddleBlind

/-!
The source contains a formula-prefix query and a complete list of requests,
including its mode. At the public boundary we keep only behaviour. The
interface preserves the original left directions, feasible anchors, and
arbitrary future extensions of the request list with its current mode.
No length, address, choice or original suffix is appended to that boundary.
-/
namespace Elevator.Paper
open Complexity Complexity.SAT Middle
open scoped Classical
noncomputable section

abbrev Frame := State × State × Bool
def row (m : State) (d b : Bool) (s : Slot) :=
  ∃ r : Bool, allow m r=true ∧ (d=true → r=b) ∧ s≠lost r
def flexible (m : State) (d : Bool) := d=false ∧ m=both
def viable (m : State) (z : W) (b : Bool) :=
  allow m b=true ∧ ∀ i<size z, row m (mode z) b (taskAt z i)

def profile (m : State) (z : W) : Frame :=
  (m,(decide (viable m z false),decide (viable m z true)),decide (flexible m (mode z)))

def Left (z : W) (b : Bool) := ∃ x, cert (pairFst z) b x
def request (z : W) (b : Bool) (s : Slot) :=
  ∃ r : Bool, ∃ w, cert (pairFst z) r w ∧ (mode z=true → r=b) ∧ s≠lost r
def anchor (z : W) (b : Bool) (xs : List Slot) :=
  Left z b ∧ (∀ i<size z, request z b (taskAt z i)) ∧ ∀ s∈xs, request z b s

def initial (z : W) := possibilities (pairFst z)
def whole (z : W) := profile (initial z) z
def responds (p : Frame) (b : Bool) (xs : List Slot) :=
  allow p.2.1 b=true ∧ ∀ s∈xs, p.2.2=true ∨ s≠lost b

def Legal (p : Frame) :=
  (∀ b, allow p.2.1 b=true → allow p.1 b=true) ∧ (p.2.2=true → p.2.1=both)

theorem policy (m : State) (d b : Bool) (s : Slot) (ok : allow m b=true) :
    row m d b s ↔ flexible m d ∨ s≠lost b := by
  constructor
  · rintro ⟨r,x,y,t⟩
    by_cases eq : r=b
    · exact .inr (eq ▸ t)
    · have n : d=false := Bool.eq_false_iff.mpr (fun a => eq (y a))
      have q : m=both := by
        rcases m with ⟨u,v⟩
        cases r <;> cases b <;> cases u <;> cases v <;> first | rfl | contradiction
      exact .inl ⟨n,q⟩
  · rintro (⟨rfl,rfl⟩|g)
    · obtain ⟨r,t,h⟩ := free s
      exact ⟨r,t,fun e => (Bool.false_ne_true e).elim,h⟩
    · exact ⟨_,ok,fun _ => rfl,g⟩

theorem bits (m : State) (z : W) (b : Bool) :
    allow (profile m z).2.1 b=true ↔ viable m z b := by
  cases b <;> simp [profile,allow]

theorem third (m : State) (z : W) :
    (profile m z).2.2=true ↔ flexible m (mode z) := by simp [profile]

theorem legal (m : State) (z : W) : Legal (profile m z) := by
  refine ⟨fun b h => ((bits m z b).mp h).1,fun e => ?_⟩
  have h := (third m z).mp e
  have win (b : Bool) : allow (profile m z).2.1 b=true := by
    have a : allow m b=true := by rw [h.2];cases b <;> rfl
    exact (bits _ _ _).mpr ⟨a,fun i _ => (policy _ _ _ _ a).mpr (.inl h)⟩
  exact Prod.ext (win false) (win true)

theorem permission (z : W) (b : Bool) : allow (initial z) b=true ↔ Left z b :=
  on_branch _ _

theorem raw (z : W) (b : Bool) (s : Slot) :
    request z b s ↔ row (initial z) (mode z) b s := by
  simp only [request,row,permission,Left]
  constructor
  · rintro ⟨r,w,p,s,h⟩;exact ⟨r,⟨w,p⟩,s,h⟩
  · rintro ⟨r,⟨w,p⟩,s,h⟩;exact ⟨r,w,p,s,h⟩

theorem factor (m : State) (z : W) (b : Bool) (xs : List Slot) :
    responds (profile m z) b xs ↔ viable m z b ∧ ∀ s∈xs, row m (mode z) b s := by
  rw [responds,bits]
  apply and_congr_right
  intro h
  exact forall_congr' fun s => forall_congr' fun _ => by rw [policy _ _ _ _ h.1,third]

theorem all_contexts (z : W) (b : Bool) (xs : List Slot) :
    anchor z b xs ↔ responds (whole z) b xs := by
  rw [whole,factor]
  simp only [anchor,raw,viable,permission,and_assoc]

theorem original (z : W) : z∈Middle.original ↔ ∃ b, anchor z b [] := by
  change rawQuestion (pairFst z) (pairSnd z) ↔ _
  simp only [anchor,Left,request,mode,size,col,taskAt,rawQuestion,List.not_mem_nil,
    false_implies,implies_true,and_true]
  exact exists_congr fun _ => ⟨fun ⟨w,p,k⟩ => ⟨⟨w,p⟩,k⟩,fun ⟨⟨w,p⟩,k⟩ => ⟨w,p,k⟩⟩

theorem debit (z : W) :
    (whole z).2.2=true ↔ ∃ b, anchor z b [lost b] := by
  have e := (legal (initial z) z).2
  simp only [all_contexts,responds,List.mem_singleton,forall_eq,ne_eq,not_true_eq_false,or_false]
  exact ⟨fun h => ⟨false,by rw [whole,e h];rfl,h⟩,fun ⟨_,_,h⟩ => h⟩

def same (z w : W) :=
  (∀ b, Left z b ↔ Left w b) ∧
  ∀ b xs, anchor z b xs ↔ anchor w b xs

theorem exact_observations (z w : W) : whole z=whole w ↔ same z w := by
  constructor
  · intro e
    have eq : initial z=initial w := congrArg Prod.fst e
    exact ⟨fun b => by rw [←permission,←permission,eq],
      fun b xs => by rw [all_contexts,all_contexts,e]⟩
  · rintro ⟨a,h⟩
    have u (b) : allow (initial z) b=allow (initial w) b :=
      Bool.eq_iff_iff.mpr ((permission _ _).trans ((a b).trans (permission _ _).symm))
    have v (b) : allow (whole z).2.1 b=allow (whole w).2.1 b := by
      have s := h b []
      apply Bool.eq_iff_iff.mpr
      simpa only [all_contexts,responds,List.not_mem_nil,false_implies,implies_true,and_true] using s
    have f : (whole z).2.2=(whole w).2.2 :=
      Bool.eq_iff_iff.mpr ((debit _).trans ((exists_congr fun b => h b [lost b]).trans (debit _).symm))
    exact Prod.ext (Prod.ext (u false) (u true)) (Prod.ext (Prod.ext (v false) (v true)) f)

end
end Elevator.Paper
#print axioms Elevator.Paper.all_contexts
#print axioms Elevator.Paper.exact_observations
