import LiftOrder

/-!
One actual assignment prefix per layout, independent of the question.
The next three answer bits name the layout: first its orientation,
then a nonzero two-bit code for the meeting door. No auxiliary SAT
question is used to read the occupants of the other two doors.
-/
namespace Elevator.Ticket
open Complexity LivePairs LiveFork FixedTests SecondExchange BarrierRoundTrip
open scoped Classical
noncomputable section

abbrev Triple := Bool × Bool × Bool
def stamp (w : World) : Triple := (w.2,decide (w.1≠1),decide (w.1≠0))
def bits (s : Triple) : W := [s.1,s.2.1,s.2.2]
def zero : Spec := fun _ => false
def clip (u : W) := u.take (u.length-1)
def get (u : W) : Triple :=
  (bit (clip u),sealBit (clip u),u[u.length-1]?.getD false)
def seen (u : W) := record (clip u)
def data (z : W) (s : Triple) := frame zero z ++ bits s

theorem injective : Function.Injective stamp := by
  intro u v;exact (by decide : ∀ u v : World, stamp u=stamp v → u=v) u v
theorem positive : ∀ u : World, (false,false,false)≠stamp u := by decide

theorem decode (z : W) (s : Triple) :
    seen (data z s)=z ∧ get (data z s)=s := by
  let old := extension zero z s.1 s.2.1
  have a : data z s = old++[s.2.2] := by simp only [old,data,extension,bits,List.append_assoc];rfl
  have len : (data z s).length-1 = old.length := by rw [a];simp
  have e : clip (data z s) = old := by rw [clip,len,a,List.take_left]
  obtain ⟨p,q,r,_⟩ := front zero z s.1 s.2.1
  change record old=z at p
  change bit old=s.1 at q
  change sealBit old=s.2.1 at r
  rw [seen,get,e,p,q,r,len,a,List.getElem?_append_right le_rfl,Nat.sub_self]
  exact ⟨rfl,rfl⟩

def passes (u : W) := ∃ w : World, get u=stamp w ∧
    yes (source (seen u),slot (row w) (seen u))
def family : Language := {z | passes (pairSnd z)}

theorem meaning {z : W} {w : World} (p : promise z w) (s : Triple) :
    pair [] (data z s)∈family ↔ s=stamp w := by
  obtain ⟨a,c⟩ := decode z s
  simp only [family,Set.mem_ofPred_eq,pairSnd_pair,passes,a,c,p.2,row,Equiv.apply_eq_iff_eq]
  exact ⟨fun ⟨i,h,e⟩ => e ▸ h,fun eq => ⟨w,eq,rfl⟩⟩

theorem clip_fp : clip ∈ FP :=
  take_mem_FP id_mem_FP ((UnaryFn.length id_mem_FP).sub (UnaryFn.const 1))
theorem seen_fp : seen ∈ FP :=
  by
    have f := mem_FP_comp (drop_mem_FP (mem_FP_comp clip_fp unroll_fp) (UnaryFn.const 6)) pairFst_mem_FP
    exact f

theorem check (s : Triple) : FPPred (fun u => get u=s) := by
  have a : UnaryFn (fun u => span (clip u)) :=
    (UnaryFn.const 4).mul ((UnaryFn.length clip_fp).div (UnaryFn.const 4))
  have d := (UnaryFn.length id_mem_FP).sub (UnaryFn.const 1)
  have m := Board.eq_fp (getBit_mem_FP clip_fp a) (constFn_mem_FP [s.1])
  have n := Board.eq_fp (getBit_mem_FP clip_fp (a.add (UnaryFn.const 1))) (constFn_mem_FP [s.2.1])
  have l := Board.eq_fp (getBit_mem_FP id_mem_FP d) (constFn_mem_FP [s.2.2])
  apply (m.and (n.and l)).of_iff
  intro u
  rcases s with ⟨x,y,z⟩
  simp only [List.cons.injEq,and_true,get,bit,sealBit,Prod.mk.injEq,id_eq]

theorem member : family∈NP := by
  let u := fun z => pairSnd (pairFst z)
  let V : Language := {z | ∃ w : World, get (u z)=stamp w ∧
    Follow.Ext (source (seen (u z)),slot (row w) (seen (u z))) (pairSnd z)}
  have hu : u∈FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have g := mem_FP_comp hu seen_fp
  have st := mem_FP_comp g source_fp
  have v : V∈P := by
    apply FPPred.mem_P
    exact BarrierRoundTrip.Context.finite_any fun w =>
      ((check (stamp w)).comp hu).and (Board.ext_fp st
        (mem_FP_comp g (slot_fp (row w))) pairSnd_mem_FP)
  have formula := mem_FP_comp (mem_FP_comp pairSnd_mem_FP seen_fp) source_fp
  obtain ⟨p,lim⟩ := Cobham.output_length_poly_of_mem_FP formula
  have e : family=polyExistsLang (p+1) V := by
    ext t
    simp only [family,passes,Set.mem_ofPred_eq,mem_polyExistsLang,V,u,pairFst_pair,pairSnd_pair]
    constructor
    · rintro ⟨w,read,s,cert,pre⟩
      refine ⟨s,?_,w,read,cert,pre⟩
      rw [Polynomial.eval_add,Polynomial.eval_one]
      exact (SAT.ThreeSAT.witness_length_le _ _ cert).trans (Nat.succ_le_succ (lim t))
    · rintro ⟨s,_,w,read,cert,pre⟩
      exact ⟨w,read,s,cert,pre⟩
  rw [e];exact exists_bound _ v

end
end Elevator.Ticket
#print axioms Elevator.Ticket.positive
#print axioms Elevator.Ticket.meaning
#print axioms Elevator.Ticket.member
