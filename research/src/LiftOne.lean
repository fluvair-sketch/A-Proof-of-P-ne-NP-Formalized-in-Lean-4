import LiftTicket

namespace Elevator.Ticket
open Complexity LivePairs LiveFork FixedTests SecondExchange BarrierRoundTrip
open PNP.PrefixLanguage (Live)
open scoped Classical
noncomputable section

def Names (q : Query) (w : World) :=
  q.2.length+3≤q.1.length+1 ∧
    ∀ s : Triple, Live q.1 (q.2++bits s) ↔ s=stamp w

theorem unique {q : Query} {u v : World} (a : Names q u) (b : Names q v) : u=v :=
  injective ((b.2 _).mp ((a.2 _).mpr rfl))

theorem step {x p : W} (live : Live x p) (room : p.length<x.length+1) :
    ∃ b : Bool, Live x (p++[b]) := by
  rcases SolverImage.children live room with a|a
  · exact ⟨_,a⟩
  · exact ⟨_,a⟩

theorem phase {q : Query} {w : World} (a : Names q w) : Forced q w.2 := by
  obtain ⟨len,ok⟩ := a
  constructor
  · intro h
    have p := SolverImage.extend_false h (by omega)
    have r := SolverImage.extend_false p (by simp only [List.length_append,List.length_cons,List.length_nil];omega)
    have v := SolverImage.extend_false r (by simp only [List.length_append,List.length_cons,List.length_nil];omega)
    simp only [List.append_assoc,List.cons_append,List.nil_append] at v
    exact positive w ((ok (false,false,false)).mp ⟨_,v,List.prefix_rfl⟩)
  · intro d
    constructor
    · intro hit
      obtain ⟨e,p⟩ := step (x:=q.1) (p:=q.2++[d]) hit
        (by simp only [List.length_append,List.length_cons,List.length_nil];omega)
      obtain ⟨f,h⟩ := step p (by simp only [List.length_append,List.length_cons,List.length_nil];omega)
      simp only [List.append_assoc,List.cons_append,List.nil_append] at h
      exact congrArg Prod.fst ((ok (d,e,f)).mp h)
    · rintro rfl
      obtain ⟨p,t,s⟩ := (ok (stamp w)).mpr rfl
      have r : q.2++[w.2] <+: q.2++bits (stamp w) :=
        ⟨[(stamp w).2.1,(stamp w).2.2],List.append_assoc _ _ _⟩
      exact ⟨p,t,r.trans s⟩

def ticket (F : ℕ → SAT.CNF) (z : W) := query F z zero
def width (n : ℕ) := Elevator.width n+1
structure Compiler (F : ℕ → SAT.CNF) : Prop where
  fast : (fun z => packed (ticket F z))∈FP
  three (n) : (F n).Is3CNF
  gives {z w} : promise z w → Names (ticket F z) w

theorem build : ∃ F, Compiler F := by
  obtain ⟨N,q,dec⟩ := AddressNormal.machine member
  let G := fun n => AddressNormal.program N q [] (width n)
  let F := fun n => Static.formula (G n) (width n)
  have widthP : UnaryFn (fun z : W => width (pairFst z).length) :=
    ((UnaryFn.const 4).mul ((UnaryFn.const 6).add tape_fp)).add (UnaryFn.const 3)
  have fp : (fun z : W => (G (pairFst z).length).encode) ∈ FP :=
    TapeCuts.free_fp N q (constFn_mem_FP (pair [] [])) widthP
      (by intro;unfold width Elevator.width;omega)
  have fast : (fun z => packed (ticket F z))∈FP :=
    mem_FP_pair (Static.formula_fp fp widthP)
      (Cobham.appendFn_mem_FP (constFn_mem_FP _) (frame_fp zero))
  refine ⟨F,fast,fun _ => Static.three _ _,?_⟩
  intro z w h
  let n := (pairFst z).length
  have e : (frame zero z).length+3=width n := congrArg Nat.succ (size h.1 zero)
  constructor
  · change (Stars.stem (frame zero z)).length+3 ≤ (F n).encode.length+1
    rw [Stars.stem,List.length_append,PanelFormula.length_candidate,Nat.add_assoc,e]
    exact Static.long _ _
  · intro s
    let u := data z s
    have len : u.length=width n := by
      rw [show u=frame zero z++bits s from rfl,List.length_append];exact e
    have small : width n ≤ (G n).encode.length := TapeCuts.address_fits _ _ _ _
    have p : TapeCuts.possible (G n) u ↔ pair [] u ∈ family := by
      have a := AddressNormal.arithmetic (q:=q) dec [] u
      rw [len] at a
      exact a
    have on : Stars.live (Static.pack (G n) (width n)) u ↔ s=stamp w :=
      (Stars.support _ _ small u len).trans (p.trans (meaning h s))
    have v := (Stars.fixed_length (G n) (width n) u).mpr len
    simp only [Stars.live,Stars.edge,v,true_and] at on
    simp only [Static.pack,pairFst_pair] at on
    change Live (Static.formula (G n) (width n)).encode
      ((PanelFormula.candidate Pinned.switch ++ frame zero z)++bits s) ↔ _
    rw [List.append_assoc]
    exact on

end
end Elevator.Ticket
#print axioms Elevator.Ticket.unique
#print axioms Elevator.Ticket.phase
#print axioms Elevator.Ticket.build
