import FiberRoute
import FiberSites

/-! Instantiating the route on the same public formula. Entry is the
K15 total; the middle is the open test of a specified address; return
is the exact action on the K15 filling. Neither the row flip nor the
address flip is defined by looking up the hidden truth value. -/
namespace BarrierRoundTrip.Thread
open Complexity
open Stars (W)
open Weave.OddCube (Corner)
open Weave.Cauchy (encode)
open scoped Classical
noncomputable section

theorem public_flip : flip ∈ FP := by
  have nonempty := FPPred.lt (UnaryFn.const 0) (UnaryFn.length id_mem_FP)
  have bit := Shores.side_fp id_mem_FP
  have head := bit.ite_mem_FP (constFn_mem_FP [false]) (constFn_mem_FP [true])
  have tail := drop_mem_FP id_mem_FP (UnaryFn.const 1)
  have map := nonempty.ite_mem_FP (Cobham.appendFn_mem_FP head tail) (constFn_mem_FP [])
  refine mem_FP_of_eq map ?_
  rintro (_|⟨b,p⟩)
  · rfl
  cases b <;> rfl

def entry (y a : W) :=
  decide (Stars.vertex y a ∧ Static.value (Static.base y) a = 1)
def opened (z : W) := decide (z ∈ Stars.emptyAt)
def returned (y a : W) := decide (Stars.vertex y a ∧
    encode (DoublePass.pass K15Code.f (Static.base y) (Static.main a) K15Code.f) =
    encode K15Code.f)

/-- This is the specific ordinary middle predicate. Its fast status
remains conditional; merely calling the midpoint "P" is not a proof. -/
theorem middle_iff : FPPred (fun z => opened z = true) ↔ P = NP := by
  have eq : {z : W | opened z = true} = Stars.emptyAt := by
    ext z; simp only [opened,Set.mem_ofPred_eq,decide_eq_true_eq]
  constructor
  · intro test
    have easy : {z : W | opened z = true} ∈ P := FPPred.mem_P test
    rw [eq] at easy
    exact Stars.one_address.2.compl.2.P_eq_NP_of_mem_P (P_compl easy)
  · intro same
    have easy : Stars.emptyAt ∈ P := by
      have low := P_compl (show Stars.emptyAtᶜ ∈ P from
        same.symm ▸ (mem_complClass.mp Stars.empty_conp))
      rwa [compl_compl] at low
    have read : FPPred (fun z => z ∈ Stars.emptyAt) := exists_decisionFn_of_mem_P easy
    exact read.of_iff fun _ => decide_eq_true_iff.symm

theorem entry_eq {y : W} (ok : Shores.linked y) (a : W) : entry y a = marked y a := by
  apply decide_eq_decide.mpr
  unfold Shores.hole
  exact and_congr_right fun valid => (ok _ valid).2.2.2

theorem middle_eq (y a : W) : opened (pair y a) = marked y a := by
  unfold opened marked
  apply decide_eq_decide.mpr
  simp only [Shores.hole,Stars.emptyAt,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

theorem return_eq {y : W} (ok : Shores.linked y) (a : W) : returned y a = marked y a := by
  apply decide_eq_decide.mpr
  unfold Shores.hole
  exact and_congr_right fun valid =>
    (Cut.detects (ok _ valid).2.2.1 SecondExchange.odd_k15 SecondExchange.odd_k15).1

def chain (y : W) (close : W → W) : Route W W W := ⟨pair y,pairSnd,close⟩
def checkpoints (y : W) : Route.Check W W W := ⟨entry y,opened,returned y⟩

theorem lap (y : W) (close : W → W) (a : W) :
    (chain y close).lap a = close a := by simp only [Route.lap,chain,pairSnd_pair]

theorem genuine {y : W} (h : Shores.linked y) (close : W → W) (a : W) :
    let r := chain y close
    let q := checkpoints y
    r.d1 q a = false ∧ r.d2 q a = false ∧
    r.joint q a = (marked y a ^^ marked y (close a)) := by
  simp only [Route.d1,Route.d2,Route.joint,chain,checkpoints,Route.lap,
    pairSnd_pair,entry_eq h,middle_eq,return_eq h,Bool.xor_self,and_self]

/-- Angular exchange acts over a fixed address. With the SAME y and
the SAME address the actual path closes without a broken port. -/
theorem corner_only {y : W} (h : Shores.linked y) (a : W) (i : Corner) :
    let r := chain y id
    let q := checkpoints y
    (Cut.mate i,a).2 = (i,a).2 ∧ r.d1 q a = false ∧ r.d2 q a = false ∧
      r.joint q a = false := by
  have t := genuine h id a
  exact ⟨rfl,t.1,t.2.1,by simpa using t.2.2⟩

theorem actual_twist {x y h : W} (ok : Built x y) (one : Shores.hole y h) (a : W) :
    let r := chain y flip
    let q := checkpoints y
    r.d1 q a = false ∧ r.d2 q a = false ∧
      (r.joint q a = true ↔ a=h ∨ a=flip h) := by
  obtain ⟨first,second,third⟩ := genuine ok.1 flip a
  refine ⟨first,second,?_⟩
  rw [third]
  have law := odd_support ok one (chain y flip) opened (returned y) (lap _ _) a
  rw [Route.telescope,lap] at law
  exact law

/-- For any prescribed middle and return marks the location may move,
but the net fault has the same two endpoints. -/
theorem relocate (y a : W) :
    let m := marked y
    let t := m ∘ flip
    let r := chain y flip
    let d := m a ^^ t a
    let triple := fun u v =>
      let q : Route.Check W W W := ⟨m,u,v⟩
      (r.d1 q a,r.d2 q a,r.joint q a)
    triple opened m = (false,false,d) ∧
    triple (t ∘ pairSnd) t = (d,false,false) ∧
    triple opened t = (false,d,false) ∧
    triple (t ∘ pairSnd) m = (d,d,d) := by
  simp only [Route.d1,Route.d2,Route.joint,Route.lap,chain,middle_eq,
    Function.comp_apply,pairSnd_pair]
  cases marked y a <;> cases marked y (flip a) <;> decide

theorem two_crossings (y a : W) (u v : W → Bool) :
    let r : Route W W W := ⟨flip,flip,id⟩
    r.net ⟨marked y,u,v⟩ a = false := by
  simp only [Route.telescope,Route.lap,id_eq,twice,Bool.xor_self]

end
end BarrierRoundTrip.Thread
#print axioms BarrierRoundTrip.Thread.middle_iff
#print axioms BarrierRoundTrip.Thread.genuine
#print axioms BarrierRoundTrip.Thread.corner_only
#print axioms BarrierRoundTrip.Thread.actual_twist
#print axioms BarrierRoundTrip.Thread.relocate
#print axioms BarrierRoundTrip.Thread.two_crossings
