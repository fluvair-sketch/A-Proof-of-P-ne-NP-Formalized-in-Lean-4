import LiftMargin

/-!
An unbounded *native* four-ticket family. Three pairs of exact-
three clauses copy the balanced header to the next three bits.
The trailing equality-irrelevant bits make a long common margin.
The formula depends only on the size, never on the four layouts.
-/
namespace Elevator.Sample
open Complexity Complexity.SAT LivePairs LiveFork FixedTests
open BalancedBlock (pack)
open Ticket (stamp bits Triple Names Four FourAt base group entry)
open scoped Classical
noncomputable section

def M (n : ℕ) := 2^(n+4)
def L (n : ℕ) := 12+4*M n
def cap (n : ℕ) := List.replicate (4*M n) false
def p (n : ℕ) (w : World) := pack (bits (stamp w)) ++ cap n
def link (i j : ℕ) : CNF :=
  [[⟨false,i⟩,⟨true,j⟩,⟨true,j⟩],[⟨true,i⟩,⟨false,j⟩,⟨false,j⟩]]
def pad (n : ℕ) : CNF := [[⟨true,0⟩,⟨false,0⟩,⟨true,15*M n-239⟩]]
def form (n : ℕ) := link 1 (L n) ++ (link 5 (L n+1) ++ (link 9 (L n+2) ++ pad n))

theorem width (n : ℕ) (w : World) : (p n w).length=L n := by
  simp [p,cap,L,BalancedBlock.length,bits]

theorem lower (n : ℕ) : 16 ≤ M n :=
  (show 16=2^4 by rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem syntax_ok (n : ℕ) : (form n).Is3CNF := by
  intro c hc
  simp only [form,link,pad,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with (rfl|rfl)|(rfl|rfl)|(rfl|rfl)|rfl <;> rfl

theorem length (n : ℕ) : (form n).encode.length = 126*M n-8 := by
  have m := lower n
  simp only [form,CNF.encode_append,List.length_append,link,pad,CNF.length_encode,
    Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,L]
  omega

theorem scale (n : ℕ) : 2^(n+12)=256*M n := by
  rw [show n+12=8+(n+4) by omega,Nat.pow_add]
  rfl

theorem radius (n : ℕ) (w : World) :
    (pair (form n).encode (p n w)).length+2=2^(n+12) := by
  rw [pair_length,width,length,L,scale]
  have := lower n
  omega

theorem link_iff (x : W) (i j : ℕ) :
    CNF.eval x (link i j)=true ↔ Assignment.get x i=Assignment.get x j := by
  simp only [link,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,List.any_nil,Lit.eval]
  cases Assignment.get x i <;> cases Assignment.get x j <;> decide

theorem form_iff (n : ℕ) (x : W) :
    CNF.eval x (form n)=true ↔
      Assignment.get x 1=Assignment.get x (L n) ∧
      Assignment.get x 5=Assignment.get x (L n+1) ∧
      Assignment.get x 9=Assignment.get x (L n+2) := by
  have joint (a b : CNF) : CNF.eval x (a++b)=true ↔ CNF.eval x a=true ∧ CNF.eval x b=true := by
    rw [CNF.eval,List.all_append,Bool.and_eq_true];rfl
  have taut : CNF.eval x (pad n)=true := by
    simp only [pad,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,Lit.eval]
    cases Assignment.get x 0 <;> simp
  simp only [form,joint,link_iff,taut,and_true]

theorem header (s : Triple) (t : W) :
    Assignment.get (pack (bits s)++t) 1=s.1 ∧
    Assignment.get (pack (bits s)++t) 5=s.2.1 ∧
    Assignment.get (pack (bits s)++t) 9=s.2.2 := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> exact ⟨rfl,rfl,rfl⟩

theorem eqn (n : ℕ) (w : World) (s : Triple) (t : W) :
    CNF.eval ((p n w ++ bits s)++t) (form n)=true ↔ s=stamp w := by
  let x := (p n w ++ bits s)++t
  have a : x = pack (bits (stamp w)) ++ (cap n ++ (bits s ++ t)) := by
    simp only [x,p,List.append_assoc]
  have d : Assignment.get x 1=(stamp w).1 ∧
      Assignment.get x 5=(stamp w).2.1 ∧ Assignment.get x 9=(stamp w).2.2 := by
    rw [a]
    exact header _ _
  have next (i : ℕ) :
      Assignment.get x (L n+i)=Assignment.get (bits s++t) i := by
    rw [show x=p n w ++ (bits s ++ t) from List.append_assoc _ _ _,Assignment.get,
      List.getElem?_append_right (by rw [width];omega),width,Nat.add_sub_cancel_left]
    rfl
  have start : Assignment.get x (L n)=s.1 := next 0
  have one : Assignment.get x (L n+1)=s.2.1 := next 1
  have two : Assignment.get x (L n+2)=s.2.2 := next 2
  change CNF.eval x (form n)=true ↔ _
  rw [form_iff,d.1,d.2.1,d.2.2,start,one,two]
  exact ⟨fun ⟨e,f,g⟩ => Prod.ext e.symm (Prod.ext f.symm g.symm),fun e => by rw [e];simp⟩

theorem named (n : ℕ) (w : World) : Names (entry (form n) (p n) w) w := by
  have len : (p n w).length+3≤(form n).encode.length+1 := by
    rw [width,L,length]
    have := lower n
    omega
  refine ⟨len,fun s => ?_⟩
  constructor
  · rintro ⟨z,⟨⟨φ,e,_,sat⟩,_⟩,t,eq⟩
    have same : form n=φ := CNF.encode_injective e
    subst φ
    rw [← eq] at sat
    exact (eqn n w s t).mp sat
  · intro e
    have v := (eqn n w s []).mpr e
    rw [List.append_nil] at v
    refine ⟨p n w++bits s,⟨⟨form n,rfl,?_,v⟩,
      (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (syntax_ok n)⟩,List.prefix_rfl⟩
    rw [List.length_append]
    exact len

theorem physical (n : ℕ) (u v : World) :
    EqualReturn.Physical (entry (form n) (p n) u) (entry (form n) (p n) v) :=
  by
    let a := bits (stamp u)
    let b := bits (stamp v)
    have e : a.length=b.length := rfl
    refine Prod.ext rfl (Prod.ext (EqualCode.framed e [] (cap n)) (funext fun d => ?_))
    change EqualReturn.stats ((pack a++cap n)++[d])=EqualReturn.stats ((pack b++cap n)++[d])
    rw [List.append_assoc,List.append_assoc]
    exact EqualCode.framed e [] _

theorem example_two (n h N : ℕ) (hh : h≤4*M n) (size : N≤L n) :
    Four 2 h N (form n) (p n) := by
  refine ⟨syntax_ok n,by rw [width];exact size,fun w _ => named n w,
    fun u _ v _ => physical n u v,fun u _ v _ => ?_⟩
  have len : (pack (bits (stamp u))).length=(pack (bits (stamp v))).length := by
    rw [BalancedBlock.length,BalancedBlock.length];rfl
  have space : 4*(h+1)+4 ≤ 2^(n+12) := by rw [scale];have := lower n;omega
  exact Margin.cone _ _ _ _ (n+12) h len (radius n u) space
    (by rw [cap,List.length_replicate];exact hh)

theorem unbounded (h N : ℕ) :
    ∃ φ q, Four 2 h N φ q ∧ Ticket.Carries φ q := by
  let n := h+N
  have big : n+4<M n := Nat.lt_two_pow_self
  have good := example_two n h N (by unfold n at *;omega) (by unfold L;unfold n at *;omega)
  exact ⟨_,_,good,Ticket.carry good⟩

end
end Elevator.Sample
#print axioms Elevator.Sample.named
#print axioms Elevator.Sample.unbounded
