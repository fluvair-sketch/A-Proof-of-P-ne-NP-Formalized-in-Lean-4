import LiftOne
import PlainReturn

/-!
One uniform reverse compilation for an entire CNF. Only the public
formula selects the new formula. The old prefix and the two candidate
bits form an address of fixed width. Neither the correct bit nor a
witness is used by the compiler. Slots 01 and 10 accept either direction.
-/
namespace Elevator.Reverse
open Complexity LivePairs LiveFork FixedTests BarrierRoundTrip
open Stars (vertex live)
open PNP.PrefixLanguage (Live)
open scoped Classical
noncomputable section

abbrev Slot := Bool × Bool
def lost (b : Bool) : Slot := (!b,!b)
def seats (a : Slot) := [a.1,a.2]
def port (q : Query) (a : Slot) :=
  seats a ++ pair q.2 (List.replicate (2*(q.1.length+1-q.2.length)) false)
def portOf (a : Slot) (z : W) := port (pairFst z,pairSnd z) a

theorem port_fp (a : Slot) : portOf a∈FP := by
  have width := (UnaryFn.const 2).mul
    (((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)).sub (UnaryFn.length pairSnd_mem_FP))
  exact Cobham.appendFn_mem_FP (constFn_mem_FP _) (mem_FP_pair pairSnd_mem_FP (width.replicate_mem_FP false))

theorem port_at (a : Slot) (q : Query) : portOf a (packed q)=port q a := by
  simp only [portOf,packed,pairFst_pair,pairSnd_pair]

theorem port_width {q : Query} {b : Bool} (f : Forced q b) (a : Slot) :
    (port q a).length=Shores.span q.1 := by
  obtain ⟨r,t,u⟩ := (f.2 b).mpr rfl
  have h : (q.2++[b]).length≤q.1.length+1 :=
    u.length_le.trans (SAT.ThreeSAT.witness_length_le _ _ t)
  simp only [List.length_append,List.length_cons,List.length_nil] at h
  simp only [port,seats,List.length_append,List.length_cons,List.length_nil,pair_length,
    List.length_replicate,Shores.span]
  omega

theorem owner (q : Query) (a : Slot) : pairFst ((port q a).drop 2)=q.2 := by
  change pairFst (pair q.2 _)=q.2
  exact pairFst_pair _ _

theorem disjoint {u v : Query} {a c : Slot} (e : port u a=port v c) :
    u.2=v.2 ∧ a=c := by
  have same := congrArg (fun p : W => pairFst (p.drop 2)) e
  have head := congrArg (List.take 2) e
  change pairFst ((port u a).drop 2)=pairFst ((port v c).drop 2) at same
  rw [owner,owner] at same
  change [a.1,a.2]=[c.1,c.2] at head
  simp only [List.cons.injEq,and_true] at head
  exact ⟨same,Prod.ext head.1 head.2⟩

def next (z : W) (i : Fin 2) :=
  pairFst ((pairSnd z).drop 2) ++ [(pairSnd z)[i.val]?.getD false]
def family : Language := {z | ∃ i : Fin 2, Live (pairFst z) (next z i)}

theorem family_np : family∈NP := by
  let V : Language := {v | ∃ i : Fin 2, Follow.Ext
    (pairFst (pairFst v),next (pairFst v) i) (pairSnd v)}
  have x := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have p := mem_FP_comp (drop_mem_FP a (UnaryFn.const 2)) pairFst_mem_FP
  have f (i : Fin 2) : (fun z => next (pairFst z) i) ∈ FP :=
    Cobham.appendFn_mem_FP p (getBit_mem_FP a (UnaryFn.const i.val))
  have ok : V∈P := by
    apply FPPred.mem_P
    exact BarrierRoundTrip.Context.finite_any fun i => Board.ext_fp x (f i) pairSnd_mem_FP
  have e : family=polyExistsLang (Polynomial.X+1) V := by
    ext z
    simp only [family,V,Set.mem_ofPred_eq,mem_polyExistsLang,pairFst_pair,pairSnd_pair]
    constructor
    · rintro ⟨i,r,t,u⟩
      refine ⟨r,?_,i,t,u⟩
      rw [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
      exact (SAT.ThreeSAT.witness_length_le _ _ t).trans (Nat.succ_le_succ (pairFst_length_le z))
    · rintro ⟨r,_,i,t,u⟩
      exact ⟨i,r,t,u⟩
  rw [e];exact exists_bound _ ok

theorem meaning {q : Query} {b : Bool} (f : Forced q b) (a : Slot) :
    pair q.1 (port q a)∈family ↔ a≠lost b := by
  let val := fun i : Fin 2 => if i=0 then a.1 else a.2
  have read (i : Fin 2) : (port q a)[i.val]?.getD false=val i := by
    rcases ((by decide : ∀ i : Fin 2, i=0 ∨ i=1) i) with rfl|rfl <;> rfl
  have ok (i : Fin 2) : Live q.1 (q.2++[val i]) ↔ val i=b := f.2 _
  simp only [family,Set.mem_ofPred_eq,next,pairFst_pair,pairSnd_pair,owner,read,ok]
  exact (by decide : ∀ t : Slot, ∀ d : Bool,
    (∃ i : Fin 2, (if i=0 then t.1 else t.2)=d) ↔ t≠lost d) a b

structure Compiler (G : W → W) : Prop where
  fp : G∈FP
  link (x) : Shores.linked (G x)
  width (x a) : vertex (G x) a ↔ a.length=Shores.span x
  rule (x a) : vertex (G x) a → (Stars.live (G x) a ↔ pair x a∈family)

theorem build : ∃ G, Compiler G := by
  obtain ⟨G,fp,all⟩ := Shores.free_family family_np Shores.span_fp
    (fun _ => by unfold Shores.span;omega) (fun _ => by unfold Shores.span;omega)
  exact ⟨G,fp,fun _ => (all _).1,fun _ => (all _).2.1,fun _ => (all _).2.2⟩

theorem vertex_at {G : W → W} (g : Compiler G) {q : Query} {b : Bool} (f : Forced q b) (a : Slot) :
    vertex (G q.1) (port q a) := (g.width _ _).mpr (port_width f a)

theorem reverse_iff {G : W → W} (g : Compiler G) {q : Query} {b : Bool} (f : Forced q b)
    (a : Slot) : Stars.live (G q.1) (port q a) ↔ a≠lost b :=
  (g.rule _ _ (vertex_at g f a)).trans (meaning f a)

end
end Elevator.Reverse
#print axioms Elevator.Reverse.port_fp
#print axioms Elevator.Reverse.disjoint
#print axioms Elevator.Reverse.family_np
#print axioms Elevator.Reverse.build
#print axioms Elevator.Reverse.reverse_iff
