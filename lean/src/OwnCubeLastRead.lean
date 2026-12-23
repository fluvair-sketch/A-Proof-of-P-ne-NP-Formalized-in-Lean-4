import OwnCubeFaceRead
import OwnCubeLock

/-! Put the variable row last, without changing the list algorithm
or its specification. The single bit of each actual negative edge
then lies beyond every fixed row. Both endpoints read it. -/
namespace CoastlineQ.Own.Cube.Inspect
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p x y z : W} {T : Finset W} {A R a d : W → W} {S : List W}
  {k t : ℕ} {M : TM k} {U : ℕ → ℕ}

def lastOffer (A : W → W) (p : W) (S : List W) (v : W) :=
  Feedback.Native.print A p (S++[v])

theorem lastStrong (h : PairFace p T x y S) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (fav : Prefers A) (audit : Crossing.contest R) :
    Orient.Strong p S (lastOffer A p S) (defend R p) := by
  intro v len
  have typed : widthOK p (S++[v]) := by
    intro u m
    rcases List.mem_append.mp m with old|new
    · exact h.typed u old
    exact (List.mem_singleton.mp new).symm ▸ len
  have swap : (S++[v]).toFinset=(v::S).toFinset := by
    ext w
    simp
  obtain ⟨q,f,u,r⟩ := respond valid no fav audit typed (by rw [swap];exact h.gap v)
  rw [swap] at r
  refine ⟨⟨q.1,fun j m => q.2 j ?_⟩,f,u,r⟩
  exact List.mem_toFinset.mp (swap.symm ▸ List.mem_toFinset.mpr m)

def entry (p : W) (S : List W) (i : ℕ) := 2*p.length+7+(Shore.width p+2)*S.length+i
def Visited (M : TM k) (A : W → W) (U : ℕ → ℕ) (p : W) (S : List W) (v : W) (i : ℕ) :=
  ∃ t≤U (pack p (S++[v])).length, ∃ f,
    M.reachesIn t (M.initCfg (pack p (S++[v]))) f ∧ M.halted f ∧
    f.output.HasOutput (lastOffer A p S v) ∧
    ∃ s<t, ∃ u, M.reachesIn s (M.initCfg (pack p (S++[v]))) u ∧ u.state≠M.qhalt ∧
      u.input.head=entry p S i ∧ u.input.head≤s

theorem price (s : Visited M A U p S z t) :
    entry p S t < U (pack p (S++[z])).length := by
  obtain ⟨_,cap,_,_,_,_,_,lt,_,_,_,same,slow⟩ := s
  omega

theorem touched (run : M.ComputesInTime A U) (typed : widthOK p S)
    {v w : Feedback.Bits (Fin (Shore.width p))} {i : Fin (Shore.width p)}
    (edge : Feedback.toggle v w i) (ne : lastOffer A p S (word v)≠lastOffer A p S (word w)) :
    Visited M A U p S (word v) i.val := by
  obtain ⟨f,t,cap,path,stop,out⟩ := run (pack p (S++[word v]))
  obtain ⟨j,h,neq,s,lt,u,r,live,head,slow⟩ := observe run typed ((nbits v).trans (nbits w).symm)
    ne path stop out
  have bound : j<Shore.width p := h.trans_eq (nbits v)
  have whereAt : (⟨j,bound⟩ : Fin (Shore.width p))=i := by
    by_contra away
    apply neq
    rw [List.getElem?_eq_getElem (bound.trans_eq (nbits w).symm),List.getElem?_eq_getElem h]
    simpa only [word,List.getElem_ofFn] using congrArg some (edge.2 _ away).symm
  have eq : j=i.val := congrArg Fin.val whereAt
  refine ⟨t,cap,f,path,stop,out,s,lt,u,r,live,?_,slow⟩
  rw [cellAt,start,List.length_append,List.length_singleton,eq] at head
  rw [head,entry]
  ring

theorem paid (run : M.ComputesInTime A U) (typed : widthOK p S)
    (u : Feedback.Native.Ring (Shore.width p) (lastOffer A p S) d) (i : Fin u.n) :
    Visited M A U p S (word (u.first i)) (u.steps i).1.val ∧
    Visited M A U p S (word (u.second i)) (u.steps i).1.val := by
  have ne : lastOffer A p S (word (u.first i))≠lastOffer A p S (word (u.second i)) :=
    fun e => u.distinct i (congrArg d e)
  have e := (u.change i).1
  exact ⟨touched run typed e ne,touched run typed
    ⟨Ne.symm e.1,fun _ m => (e.2 _ m).symm⟩ (Ne.symm ne)⟩

end
end CoastlineQ.Own.Cube.Inspect
#print axioms CoastlineQ.Own.Cube.Inspect.lastStrong
#print axioms CoastlineQ.Own.Cube.Inspect.paid
