import LiftAfter

/-!
A concrete input aligned for the original formula, its K15
recompilation and the full first receipt at the SAME time.
The only differences are in a fixed 12-bit balanced header.
-/
namespace Elevator.ReturnSample
open Complexity Complexity.SAT LivePairs LiveFork FixedTests
open BalancedBlock (pack)
open Ticket (stamp bits Triple Names Four entry)
open scoped Classical
noncomputable section

def B (n : ℕ) := 2^(n+14)
def L (n : ℕ) := 16*B n+16
def pre (n : ℕ) := List.replicate (B n) false
def post (n : ℕ) := List.replicate (15*B n+4) false
def short (n : ℕ) (w : World) := pre n ++ pack (bits (stamp w))
def p (n : ℕ) (w : World) := short n w ++ post n
def pad (n : ℕ) : CNF := [[⟨true,0⟩,⟨false,0⟩,⟨true,54*B n-288⟩]]
def form (n : ℕ) := Sample.link (B n+1) (L n) ++
  (Sample.link (B n+5) (L n+1) ++ (Sample.link (B n+9) (L n+2) ++ pad n))
def query (n : ℕ) := entry (form n) (p n)

theorem lower (n : ℕ) : 16384 ≤ B n :=
  (show 16384=2^14 by rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem width (n : ℕ) (w : World) : (p n w).length=L n := by
  simp only [p,short,pre,post,L,List.length_append,BalancedBlock.length,bits,
    List.length_replicate,List.length_cons,List.length_nil]
  omega
theorem short_len (n : ℕ) (w : World) : (short n w).length=B n+12 := by
  simp only [short,pre,List.length_append,BalancedBlock.length,bits,
    List.length_replicate,List.length_cons,List.length_nil]

theorem syntax_ok (n : ℕ) : (form n).Is3CNF := by
  intro c hc
  simp only [form,Sample.link,pad,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with (rfl|rfl)|(rfl|rfl)|(rfl|rfl)|rfl <;> rfl

theorem length (n : ℕ) : (form n).encode.length = 504*B n-10 := by
  have m := lower n
  simp only [form,CNF.encode_append,List.length_append,Sample.link,pad,CNF.length_encode,
    Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,L]
  omega

theorem span (n : ℕ) : BarrierRoundTrip.Shores.span (form n).encode=1008*B n-14 := by
  rw [BarrierRoundTrip.Shores.span,length]
  have := lower n
  omega
theorem scale (n : ℕ) : 2^(n+24)=1024*B n := by
  rw [show n+24=10+(n+14) by omega,Nat.pow_add];rfl

theorem radius (n : ℕ) (w : World) :
    (pair (form n).encode (p n w)).length+2=2^(n+24) := by
  rw [pair_length,width,length,L,scale]
  have := lower n
  omega

theorem form_iff (n : ℕ) (x : W) :
    CNF.eval x (form n)=true ↔
      Assignment.get x (B n+1)=Assignment.get x (L n) ∧
      Assignment.get x (B n+5)=Assignment.get x (L n+1) ∧
      Assignment.get x (B n+9)=Assignment.get x (L n+2) := by
  have joint (a b : CNF) : CNF.eval x (a++b)=true ↔ CNF.eval x a=true ∧ CNF.eval x b=true := by
    rw [CNF.eval,List.all_append,Bool.and_eq_true];rfl
  have taut : CNF.eval x (pad n)=true := by
    simp only [pad,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,Lit.eval]
    cases Assignment.get x 0 <;> simp
  simp only [form,joint,Sample.link_iff,taut,and_true]

theorem shift (n : ℕ) (x : W) (i : ℕ) :
    Assignment.get (pre n++x) (B n+i)=Assignment.get x i := by
  have l : (pre n).length=B n := List.length_replicate
  rw [Assignment.get,List.getElem?_append_right (by omega),l,Nat.add_sub_cancel_left]
  rfl

theorem eqn (n : ℕ) (w : World) (s : Triple) (t : W) :
    CNF.eval ((p n w ++ bits s)++t) (form n)=true ↔ s=stamp w := by
  let x := (p n w ++ bits s)++t
  have a : x = pre n ++ (pack (bits (stamp w)) ++ (post n ++ (bits s ++ t))) := by
    simp only [x,p,short,List.append_assoc]
  have d : Assignment.get x (B n+1)=(stamp w).1 ∧
      Assignment.get x (B n+5)=(stamp w).2.1 ∧ Assignment.get x (B n+9)=(stamp w).2.2 := by
    rw [a,shift,shift,shift];exact Sample.header _ _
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
  exact ⟨fun ⟨e,f,g⟩ => Prod.ext e.symm (Prod.ext f.symm g.symm),fun h => by rw [h];simp⟩

theorem named (n : ℕ) (w : World) : Names (query n w) w := by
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

theorem framed (x l a b t : W) (e : a.length=b.length) :
    EqualReturn.Physical (x,l++pack a++t) (x,l++pack b++t) := by
  refine Prod.ext rfl (Prod.ext (EqualCode.framed e l t) (funext fun d => ?_))
  change EqualReturn.stats ((l++pack a++t)++[d])=EqualReturn.stats ((l++pack b++t)++[d])
  rw [List.append_assoc (l++pack a),List.append_assoc (l++pack b)]
  exact EqualCode.framed e _ _

theorem physical (n : ℕ) (u v : World) : EqualReturn.Physical (query n u) (query n v) :=
  framed (form n).encode (pre n) (bits (stamp u)) (bits (stamp v)) (post n) rfl

theorem four (n h N : ℕ) (hh : h≤B n) (size : N≤B n) :
    Four 2 h N (form n) (p n) := by
  refine ⟨syntax_ok n,by rw [width,L];omega,fun w _ => named n w,
    fun u _ v _ => physical n u v,fun u _ v _ => ?_⟩
  have space : 4*(h+1)+4 ≤ 2^(n+24) := by rw [scale];have := lower n;omega
  have len := (short_len n u).trans (short_len n v).symm
  exact Margin.cone _ _ _ _ (n+24) h len (radius n u) space
    (by rw [post,List.length_replicate];omega)

end
end Elevator.ReturnSample
#print axioms Elevator.ReturnSample.length
#print axioms Elevator.ReturnSample.named
#print axioms Elevator.ReturnSample.four
