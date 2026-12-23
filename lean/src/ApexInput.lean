import PickStation

/-! Literal 27-clause input of BarrierRoundTrip/examples/positive-both.cnf.
The original DIMACS numbers are shifted by one, and the variable
of largest index is retained. The designated corner is 10100000. -/
namespace KnotRoundTrip.Next.Shore.Apex
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {m s t h x y l : Bool} {a : TotalAssignment}

def original : CNF :=
  [ [.pos 0,.pos 0,.pos 0],
    [.pos 2,.pos 2,.pos 2],
    [.negVar 4,.negVar 4,.negVar 4],
    [.pos 6,.negVar 9,.negVar 9],
    [.pos 6,.negVar 17,.negVar 17],
    [.pos 6,.negVar 18,.negVar 18],
    [.pos 6,.negVar 16,.pos 19],
    [.pos 6,.pos 16,.negVar 19],
    [.pos 6,.negVar 12,.pos 16],
    [.pos 6,.negVar 13,.pos 16],
    [.pos 6,.negVar 14,.pos 16],
    [.pos 6,.negVar 15,.pos 16],
    [.pos 6,.negVar 12,.negVar 13],
    [.pos 6,.negVar 12,.negVar 14],
    [.pos 6,.negVar 20,.pos 8],
    [.pos 6,.negVar 20,.pos 10],
    [.pos 6,.pos 20,.pos 1877],
    [.negVar 1877,.negVar 8,.negVar 10],
    [.pos 6,.negVar 21,.pos 20],
    [.pos 6,.negVar 21,.pos 11],
    [.pos 6,.pos 21,.pos 1878],
    [.negVar 1878,.negVar 20,.negVar 11],
    [.pos 6,.negVar 21,.pos 16],
    [.pos 6,.negVar 21,.pos 1879],
    [.negVar 1879,.negVar 12,.negVar 15],
    [.pos 6,.pos 0,.negVar 0],
    [.pos 0,.negVar 0,.pos 20505] ]

def pinned (m s t h x y l : Bool) (a : TotalAssignment) :=
  a 0=true ∧ a 1=false ∧ a 2=true ∧ a 3=false ∧ a 4=false ∧ a 5=false ∧ a 6=false ∧ a 7=false ∧ a 8=m ∧ a 9=false ∧ a 10=s ∧ a 11=t ∧ a 12=h ∧ a 13=x ∧ a 14=y ∧ a 15=l

def occupied (m s t h x y l : Bool) :=
  ∃ a, pinned m s t h x y l a ∧ CNF.evalTotal a original=true

def face (m s t h x y l : Bool) :=
  (h=true → x=false) ∧ (h=true → y=false) ∧
    (h=true → l=true → m=true → s=true → t=true → False)

def ticket (m s t h x y l : Bool) : TotalAssignment
  | 0 => true
  | 1 => false
  | 2 => true
  | 3 => false
  | 4 => false
  | 5 => false
  | 6 => false
  | 7 => false
  | 8 => m
  | 9 => false
  | 10 => s
  | 11 => t
  | 12 => h
  | 13 => x
  | 14 => y
  | 15 => l
  | 16 => true
  | 17 => false
  | 18 => false
  | 19 => true
  | 20 => (m && s)
  | 21 => ((m && s) && t)
  | 1877 => (!(m && s))
  | 1878 => (!((m && s) && t))
  | 1879 => ((m && s) && t)
  | _ => false

theorem prefix_ok (m s t h x y l : Bool) :
    pinned m s t h x y l (ticket m s t h x y l) := by
  unfold pinned
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem extract (u : pinned m s t h x y l a) (p : CNF.evalTotal a original=true) :
    face m s t h x y l := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15⟩ := u
  simp only [original,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,Lit.pos,Lit.negVar,
    List.all_cons,List.all_nil,List.any_cons,List.any_nil,p0,p2,p4,p6,p8,p9,p10,p11,p12,p13,p14,p15,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.false_eq_true,or_false,false_or,
    true_or,or_true,and_true,true_and] at p
  unfold face
  grind (splits := 12)

theorem issue (u : face m s t h x y l) :
    CNF.evalTotal (ticket m s t h x y l) original=true := by
  simp only [original,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,Lit.pos,Lit.negVar,
    List.all_cons,List.all_nil,List.any_cons,List.any_nil,ticket,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.false_eq_true,or_false,false_or,
    true_or,or_true,and_true,true_and]
  unfold face at u
  cases m <;> cases s <;> cases t <;> simp_all <;> grind

theorem actual (m s t h x y l : Bool) :
    occupied m s t h x y l ↔ face m s t h x y l :=
  ⟨fun ⟨_,g,k⟩ => extract g k,fun a => ⟨_,prefix_ok _ _ _ _ _ _ _,issue a⟩⟩

end
end KnotRoundTrip.Next.Shore.Apex
