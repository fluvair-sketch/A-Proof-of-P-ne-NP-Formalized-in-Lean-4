import CarryCopy
import KnotBraid

/-! A genuine uniform reversible operation, on the high layer
of each marked presentation. Interchange two different tested
witnesses without moving the maximum. We explicitly guard the
operation on arbitrary public boards. -/
namespace KnotRoundTrip.Next.Coherence
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Spot (wire forget k15)
open Spot.Ordered (code)
open scoped Classical
noncomputable section
open Spot.Ordered (sample wires_fp high_all ticket)

def can (d : Bool) (z : W) :=
  valid d z (sample z 1) ∧ valid d z (sample z 2) ∧
    forget z (sample z 1)=forget z (sample z 2)

def exchange (a b w : W) := if w=a then b else if w=b then a else w
def flip (d : Bool) (p : W) :=
  let z := pairFst p
  if can d z then exchange (sample z 1) (sample z 2) (pairSnd p) else pairSnd p

theorem sample_fast (i : ℕ) (d : Bool) :
    FPPred (fun z => valid d z (sample z i)) := by
  have u : FPPred (fun z => z∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  refine (u.comp (mem_FP_pair (Spot.Ordered.quick d) (wires_fp i))).of_iff ?_
  intro z;exact mem_pairLang_pair _ _ _

theorem observation_fast (i : ℕ) : (fun z => forget z (sample z i))∈FP := by
  have t := mem_FP_comp (mem_FP_pair id_mem_FP (wires_fp i)) Spot.recover_fp
  exact mem_FP_of_eq t (fun z => by simp [Spot.recover])

theorem guard_fast (d : Bool) : FPPred (can d) :=
  (sample_fast 1 d).and ((sample_fast 2 d).and
    (Board.eq_fp (observation_fast 1) (observation_fast 2)))

theorem flip_fp (d : Bool) : flip d∈FP := by
  have u := mem_FP_comp pairFst_mem_FP (wires_fp 1)
  have v := mem_FP_comp pairFst_mem_FP (wires_fp 2)
  have test := (Board.eq_fp pairSnd_mem_FP u).ite_mem_FP v
    ((Board.eq_fp pairSnd_mem_FP v).ite_mem_FP u pairSnd_mem_FP)
  exact ((guard_fast d).comp pairFst_mem_FP).ite_mem_FP test pairSnd_mem_FP

theorem exchange_twice (a b : W) : Function.Involutive (exchange a b) := by
  intro w
  by_cases c : a=b
  · subst b;by_cases p : w=a <;> simp [exchange,p]
  by_cases u : w=a
  · subst w;simp [exchange,Ne.symm c]
  by_cases v : w=b
  · subst w;simp [exchange,Ne.symm c]
  simp [exchange,u,v]

theorem twice (d : Bool) (z : W) : Function.Involutive (run (flip d) z) := by
  intro w
  simp only [run,flip,pairFst_pair,pairSnd_pair]
  by_cases t : can d z
  · simp only [ite_eq_left t];exact exchange_twice _ _ _
  simp [t]

theorem acts (d : Bool) : endo d (flip d) := by
  refine ⟨flip_fp _,fun z w p => ?_⟩
  change valid d z (run (flip d) z w) ∧ sig z (run (flip d) z w)=sig z w
  by_cases u : can d z
  · have e : sig z (sample z 1)=sig z (sample z 2) :=
      Prod.ext u.2.2 ((high_all z 1).trans (high_all z 2).symm)
    simp only [run,flip,pairFst_pair,pairSnd_pair,ite_eq_left u,exchange]
    by_cases v : w=sample z 1
    · subst w;rw [ite_eq_left rfl];exact ⟨u.2.1,e.symm⟩
    rw [ite_eq_right v]
    by_cases h : w=sample z 2
    · subst w;rw [ite_eq_left rfl];exact ⟨u.1,e⟩
    rw [ite_eq_right h];exact ⟨p,rfl⟩
  simp only [run,flip,pairFst_pair,pairSnd_pair,ite_eq_right u];exact ⟨p,True.intro⟩

theorem on_set {w : W} (l : 8≤w.length) (d : Bool) :
    let z := Spot.Free.board w
    can d z ∧ run (flip d) z (sample z 1)=sample z 2 ∧
    run (flip d) z (sample z 2)=sample z 1 ∧ run (flip d) z ticket=ticket ∧
    sample z 1≠sample z 2 ∧ ∃ i, Spot.Ordered.occurs (Spot.Ordered.print d z) i ∧
      Assignment.get (sample z 1) i≠Assignment.get (sample z 2) i := by
  let z := Spot.Free.board w
  have v (i : ℕ) (p : i<w.length+1) : forget z (sample z (i+1))=[] := by
    have h : (sample z (i+1)).length≤Spot.cut z := by
      rw [sample,Spot.Ordered.length_single]
      exact (Spot.Ordered.used p).2.1
    rw [forget,List.drop_eq_nil_of_le h];rfl
  have a : can d z := ⟨Spot.Ordered.is_witness d (by omega),Spot.Ordered.is_witness d
    (by omega),(v 0 (by omega)).trans (v 1 (by omega)).symm⟩
  have ne (i j : ℕ) (e : i≠j) : sample z i≠sample z j := (Spot.Ordered.inject z).ne e
  have app (x : W) : run (flip d) z x=exchange (sample z 1) (sample z 2) x := by
    simp only [run,flip,pairFst_pair,pairSnd_pair,ite_eq_left a]
  obtain ⟨i,u,k⟩ := Spot.Ordered.actual (w:=w) (i:=1) (j:=2) (by omega) (by omega) (by decide)
  refine ⟨a,?_,?_,?_,ne _ _ (by decide),_,u d,k⟩
  · rw [app,exchange,ite_eq_left rfl]
  · rw [app,exchange,ite_eq_right (ne 2 1 (by decide)),ite_eq_left rfl]
  change run (flip d) z (sample z 0)=sample z 0
  rw [app,exchange,ite_eq_right (ne 0 1 (by decide)),ite_eq_right (ne 0 2 (by decide))]

end
end KnotRoundTrip.Next.Coherence
