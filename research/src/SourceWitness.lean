import SourcePair

/-! Why supplying an actual witness is different. A single uniform
test of the middle word and ONE additional source witness suffices on
its own trajectory. It need not work off that trajectory and the
source witness itself is not given by the original decision task. -/
namespace KnotRoundTrip.Next.Feasible.Reserve
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open scoped Classical
noncomputable section

def extraTest : Language :=
  {t | ThreeSAT.Witness (Spot.data (pairFst t)) (pairSnd t)}

theorem check : extraTest∈P :=
  FPPred.mem_P (witness_test (mem_FP_comp pairFst_mem_FP (Elevator.Middle.col_fp false))
    pairSnd_mem_FP)

variable {x w p : W}

theorem installed {φ : CNF} (e : x=φ.encode) (h : φ.Is3CNF) (p : W) :
    Spot.data (output x p)=(φ++extra x p).encode ∧ (φ++extra x p).Is3CNF := by
  refine ⟨?_,?_⟩
  · rw [Spot.data,output,NameSwap.entire,fix,pairFst_pair,pairSnd_pair,CNF.encode_append,e]
  intro c a
  rcases List.mem_append.mp a with r|r
  · exact h c r
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp r;rfl

theorem tests_bit (ok : ThreeSAT.Witness x w) (sub : p <+: w) (l : p.length<w.length) :
    select extraTest x w p=Assignment.get w p.length := by
  obtain ⟨φ,e,m,h⟩ := ok.1
  have v : φ.Is3CNF := (ThreeSAT.Syntax.encode_mem_language_iff _).mp (e ▸ ok.2)
  obtain ⟨u,r⟩ := installed e v (p++[true])
  apply Bool.eq_iff_iff.mpr
  rw [select,decide_eq_true_iff]
  change ThreeSAT.Witness (Spot.data (pairFst (pair (node x p) w)))
    (pairSnd (pair (node x p) w)) ↔ _
  rw [pairFst_pair,pairSnd_pair,node,u,Inside.Channel.truth r]
  have big : w.length≤(φ++extra x (p++[true])).encode.length+1 := by
    rw [CNF.encode_append,List.length_append]
    exact m.trans (by rw [e];omega)
  have lim : (p++[true]).length≤x.length+1 := by rw [List.length_append,List.length_singleton];omega
  rw [and_iff_right big,←CNF.evalTotal_get_internal,Pinned.eval_append,Bool.and_eq_true,
    and_iff_right (show CNF.evalTotal (Assignment.get w) φ=true from h),exactly lim]
  constructor
  · intro a
    have b := a p.length (by simp)
    rw [b,Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  intro t i bound
  rw [List.length_append,List.length_singleton] at bound
  by_cases less : i<p.length
  · obtain ⟨s,k⟩ := sub
    rw [←k,Assignment.get_append_left _ _ _ less,Assignment.get_append_left _ _ _ less]
  rw [show i=p.length by omega,t]
  rw [Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self];rfl

theorem advance (ok : ThreeSAT.Witness x w) (a : p <+: w) (no : ¬ThreeSAT.Witness x p) :
    (p++[select extraTest x w p]) <+: w := by
  obtain ⟨s,t⟩ := a
  rcases s with _|⟨b,v⟩
  · rw [List.append_nil] at t;exact (no (t.symm ▸ ok)).elim
  have l : p.length<w.length := by rw [←t];simp
  rw [tests_bit ok ⟨_,t⟩ l,←t,Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self]
  exact ⟨v,List.append_assoc _ _ _⟩

theorem finish (ok : ThreeSAT.Witness x w) (a : p <+: w)
    (n : ℕ) (bound : w.length≤p.length+n) :
    ThreeSAT.Witness x (pairSnd ((step extraTest)^[n] (state x w p))) := by
  induction n generalizing p with
  | zero =>
    obtain ⟨s,t⟩ := a
    have h := congrArg List.length t
    rw [List.length_append] at h
    have f : s=[] := List.eq_nil_of_length_eq_zero (by omega)
    rw [f,List.append_nil] at t
    rw [Function.iterate_zero_apply,state,pairSnd_pair,t];exact ok
  | succ n ih =>
    by_cases t : ThreeSAT.Witness x p
    · have e : step extraTest (state x w p)=state x w p := by rw [update,ite_eq_left t]
      rw [Function.iterate_fixed e,state,pairSnd_pair];exact t
    rw [Function.iterate_succ_apply,update,ite_eq_right t]
    exact ih (advance ok a t) (by rw [List.length_append,List.length_singleton];omega)

theorem known_witness (h : x∈ThreeSAT.language) :
    ∃ w, w.length≤x.length+1 ∧ ThreeSAT.Witness x w ∧ success extraTest x w := by
  obtain ⟨w,t⟩ := (ThreeSAT.mem_language_iff_witness _).mp h
  have l := ThreeSAT.witness_length_le _ _ t
  exact ⟨w,l,t,finish t (p:=[]) List.nil_prefix _ (by simpa using l)⟩

end
end KnotRoundTrip.Next.Feasible.Reserve
