import OwnCubeImplicit
import OwnCubeInspect

/-! On a compressed facet only three row words accompany the page.
At the first named defect every bit of the challenge must be read
on the same execution. None of those positions is beyond the end
of this input. This gives no upper bound on the halting time. -/
namespace CoastlineQ.Own.Cube.Implicit
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {p x y v : W} {F R B : W → W} {k t : ℕ} {M : TM k} {f : Cfg k M.Q} {U : ℕ → ℕ}

def Edit (x : W) (i : ℕ) := x.set i (!x[i]?.getD false)

theorem edited {i : ℕ} (hi : i<x.length) :
    (Edit x i).length=x.length ∧ Edit x i≠x ∧ ∀ j, (Edit x i)[j]?≠x[j]? → j=i := by
  refine ⟨by simp [Edit],?_,fun j ne => ?_⟩
  · intro e
    have atBit := congrArg (fun z : W => z[i]?) e
    simp only [Edit,List.getElem?_set,hi,ite_true,List.getElem?_eq_getElem hi,
      Option.getD_some,Option.some.injEq] at atBit
    cases q : x[i] <;> rw [q] at atBit <;> contradiction
  by_contra away
  apply ne
  simp [Edit,Ne.symm away]

theorem size (valid : p∈Shore.dom) (lx : x.length=Shore.width p)
    (ly : y.length=Shore.width p) (lv : v.length=Shore.width p) :
    (request p x y v).length=72*p.length+171 := by
  rw [request,pair_length,pair_length,pair_length,lx,ly,lv,Crossing.dim valid,
    Coast.Native.trialBitLength]
  omega

def location (p : W) (i : ℕ) := 2*p.length+7+4*Shore.width p+i

theorem address (valid : p∈Shore.dom) (lx : x.length=Shore.width p)
    (ly : y.length=Shore.width p) (i : Fin (Shore.width p)) (big : 12≤p.length) :
    location p i.val≤(request p x y x).length ∧ (request p x y x).length<p.length^3 := by
  rw [size valid lx ly lx]
  constructor
  · have h := i.isLt
    have w := Crossing.dim valid
    rw [Coast.Native.trialBitLength] at w
    unfold location
    omega
  have q := Nat.mul_le_mul_left p.length (Nat.pow_le_pow_left big 2)
  rw [pow_succ',Nat.pow_two] at *
  omega

theorem responds (right : ∀ p x y v, B (request p x y v)=chooseBy F p x y v)
    (h : F (pair p y)≠F (pair p x)) (diff : v≠x) :
    B (request p x y x)≠B (request p x y v) := by
  rw [right,right,chooseBy,chooseBy,ite_eq_left rfl,ite_eq_right diff]
  exact h

theorem separate (correct : ForEach F) (cx : ∃ c, Fault p c x) (cy : ∃ c, Fault p c y)
    (ne : x≠y) : F (pair p y)≠F (pair p x) := by
  have l := correct _ _ cx
  have r := correct _ _ cy
  intro same
  rw [same] at r
  exact ne ((r.2.2 _ l.2.1).mp ((l.2.2 _ l.2.1).mpr rfl))

theorem reads (run : M.ComputesInTime B U)
    (right : ∀ p x y v, B (request p x y v)=chooseBy F p x y v)
    (h : F (pair p y)≠F (pair p x))
    (lx : x.length=Shore.width p) (ly : y.length=Shore.width p)
    (reach : M.reachesIn t (M.initCfg (request p x y x)) f)
    (stop : M.halted f) (out : f.output.HasOutput (B (request p x y x))) :
    ∀ i : Fin (Shore.width p), ∃ s<t, ∃ u, M.reachesIn s (M.initCfg (request p x y x)) u ∧
      u.state≠M.qhalt ∧ u.input.head=location p i.val ∧ u.input.head≤s := by
  intro i
  obtain ⟨len,diff,only⟩ := edited (i.isLt.trans_eq lx.symm)
  have neq := responds right h diff
  obtain ⟨j,m,a⟩ := Inspect.must run neq reach stop out
  let front := delimit x++delimit y
  have e (r : W) : pair x (pair y r)=front++r++[] := by simp [front,pair]
  rw [e,e] at a
  obtain ⟨k,_,eq,ne⟩ := Inspect.inside len.symm a
  rw [only _ ne] at eq
  unfold front at eq
  rw [List.length_append,delimit_length,delimit_length,lx,ly] at eq
  obtain ⟨s,l,u,path,live,head,speed⟩ := Inspect.physical (by omega : 0<j) m reach
  exact ⟨s,l,u,path,live,by unfold location;omega,speed⟩

end
end CoastlineQ.Own.Cube.Implicit
#print axioms CoastlineQ.Own.Cube.Implicit.address
#print axioms CoastlineQ.Own.Cube.Implicit.reads
