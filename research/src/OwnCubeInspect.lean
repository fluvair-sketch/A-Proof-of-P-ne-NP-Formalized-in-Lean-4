import OwnNeedleMachinePrefix
import FeedbackList

/-! The list of tests is a physical input. For two real runs that
return different strings, a differing bit of the list has actually
been read on the first run. The list may contain duplicate rows. -/
namespace CoastlineQ.Own.Cube.Inspect
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open Needle
open scoped Classical
noncomputable section

variable {p x y c z : W} {k m n t : ℕ} {σ : Type} {M : TM k} {f : Cfg k M.Q}
  {A : W → W} {U : ℕ → ℕ} {L B : List W}

theorem flat (ok : widthOK p L) : L.flatten.length = L.length*Shore.width p := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have first := ok a (List.mem_cons_self ..)
    rw [List.flatten_cons,List.length_append,first,List.length_cons,Nat.succ_mul,
      ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)),Nat.add_comm]

def part (S : List W) := pair (List.replicate S.length true) S.flatten
def start (S : List W) := 2*S.length+2
def cellAt (p : W) (S : List W) (j : ℕ) := 2*p.length+3+start S+j*Shore.width p

theorem size (h : widthOK p L) :
    (pack p L).length=2*p.length+4+(Shore.width p+2)*L.length := by
  rw [pack,pair_length,pair_length,List.length_replicate,flat h]
  ring

theorem mark {P : Probe σ W} {i : ℕ} (m : i∈P.used c t) :
    ∃ s<t, P.ask (P.state c s)=i := by
  induction t with
  | zero => simp [Probe.used] at m
  | succ t ih =>
    have up (h : i∈P.used c t) : ∃ s<t+1, P.ask (P.state c s)=i := by
      obtain ⟨s,l,r⟩ := ih h
      exact ⟨s,l.trans (Nat.lt_succ_self _),r⟩
    rw [Probe.used] at m
    split at m
    · exact up m
    rcases Finset.mem_insert.mp m with rfl|u
    · exact ⟨t,Nat.lt_succ_self _,rfl⟩
    exact up u

theorem must (run : M.ComputesInTime A U) (diff : A (pair p x)≠A (pair p y))
    (reach : M.reachesIn t (M.initCfg (pair p x)) f) (endAt : M.halted f)
    (out : f.output.HasOutput (A (pair p x))) :
    ∃ i∈(sim M p).used x t, y[i]?≠x[i]? := by
  by_contra! eq
  have atX := at_halt M p reach endAt out
  have atY : (sim M p).answer y t=some (A (pair p x)) := by
    rw [Probe.answer,(sim M p).agree eq]; exact atX
  obtain ⟨g,u,_,r,h,o⟩ := run (pair p y)
  have yy := at_halt M p r h o
  exact diff (Option.some.inj (((sim M p).frozen atY (le_max_left t u)).symm.trans
    ((sim M p).frozen yy (le_max_right t u))))

theorem physical {i : ℕ} (pos : 0 < i) (m : i∈(sim M p).used x t)
    (reach : M.reachesIn t (M.initCfg (pair p x)) f) :
    ∃ s<t, ∃ v, M.reachesIn s (M.initCfg (pair p x)) v ∧ v.state≠M.qhalt ∧
      v.input.head = 2*p.length+3+i ∧ v.input.head≤s := by
  obtain ⟨s,h,r⟩ := mark m
  obtain ⟨v,a,tail⟩ := TM.reachesIn_prefix_internal reach h.le
  have speed' := speed M p x s
  rw [state_eq M p a] at r speed'
  change offset p v.input.head=i at r
  rw [offset,delimit_length] at r
  refine ⟨_,h,v,a,?_,by omega,speed'⟩
  intro halt
  have le := M.reachesIn_le_halt reach a halt
  omega

theorem inside {i : ℕ} (same : x.length=y.length)
    (diff : (c++y++z)[i]?≠(c++x++z)[i]?) :
    ∃ j<x.length, i=c.length+j ∧ y[j]?≠x[j]? := by
  rw [List.append_assoc,List.append_assoc] at diff
  by_cases before : i<c.length
  · rw [List.getElem?_append_left before,List.getElem?_append_left before] at diff
    contradiction
  rw [List.getElem?_append_right (le_of_not_gt before),
    List.getElem?_append_right (le_of_not_gt before)] at diff
  by_cases after : x.length ≤ i-c.length
  · rw [List.getElem?_append_right (same ▸ after : y.length ≤ i-c.length),
      List.getElem?_append_right after,←same] at diff
    contradiction
  have lt := lt_of_not_ge after
  rw [List.getElem?_append_left (lt.trans_eq same),List.getElem?_append_left lt] at diff
  exact ⟨_,lt,by omega,diff⟩

def front (n : ℕ) (L : List W) := delimit (List.replicate n true) ++ L.flatten

theorem split (L B : List W) (x : W) :
    part (L++x::B)=front (L.length+1+B.length) L++x++B.flatten := by
  simp only [part,pair,List.length_append,List.length_cons,List.flatten_append,
    List.flatten_cons,front,List.append_assoc,show L.length+(B.length+1)=L.length+1+B.length by omega]

theorem observe (run : M.ComputesInTime A U) (ok : widthOK p L) (same : x.length=y.length)
    (diff : Feedback.Native.print A p (L++x::B)≠Feedback.Native.print A p (L++y::B))
    (reach : M.reachesIn t (M.initCfg (pack p (L++x::B))) f) (endAt : M.halted f)
    (out : f.output.HasOutput (Feedback.Native.print A p (L++x::B))) :
    ∃ j<x.length, y[j]?≠x[j]? ∧ ∃ s<t, ∃ v, M.reachesIn s (M.initCfg (pack p (L++x::B))) v ∧
      v.state≠M.qhalt ∧ v.input.head=cellAt p (L++x::B) L.length+j ∧ v.input.head≤s := by
  obtain ⟨i,m,ne⟩ := must (x:=part (L++x::B)) (y:=part (L++y::B)) run diff reach endAt out
  rw [split,split] at ne
  obtain ⟨j,h,addr,neq⟩ := inside same ne
  rw [front,List.length_append,delimit_length,List.length_replicate,flat ok] at addr
  obtain ⟨s,l,v,a,b,head,slow⟩ := physical (by omega : 0 < i) m reach
  refine ⟨j,h,neq,s,l,v,a,b,?_,slow⟩
  rw [cellAt,start,List.length_append,List.length_cons]
  omega

end
end CoastlineQ.Own.Cube.Inspect
#print axioms CoastlineQ.Own.Cube.Inspect.observe
