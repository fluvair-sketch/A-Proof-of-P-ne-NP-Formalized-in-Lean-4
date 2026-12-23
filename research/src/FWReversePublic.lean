import FWReverseImage
import FWReversePrefix
import FWReverseExample

/-! Unconditional local counterexample. One public gate prices the native
    four-list experiment and ALL lifted tests on the same compiled reverse
    board at one. It is sound on all words. It is not claimed to be
    optimal on all words. -/
namespace FinalWeave.Reverse
open Complexity
open KnotRoundTrip.Next.Coast.Native (Bits)
open BarrierRoundTrip
open GateSelf OrthCore
open PNP.PrefixLanguage (Live)
open PNP.Transfer (Reader Correct)
open SelfRecognition (ask reserve Encodes)
open SolverImage (Back)
open Parity (liveRow rightBit signal cost event asField reversed single)
open scoped Classical
noncomputable section
variable {p r j z X : Bits} {A : List Bits} {g R S : Bits → Bits} {gate : Three.Gate}
    {k m : ℕ} {M : TM k} {U : ℕ → ℕ} {C : Prog m}

open KnotRoundTrip.Next Coast.Native
open Parity (query reject Window joint)
open Endgame (Ready)

def exactOn (S g : Bits → Bits) (gate : Three.Gate) (X : Bits) (C : Prog m) :=
  ∀ u : Addr m,
    (ReversePrefix.price S g gate X (ask u)=1 ∧
      (reject S gate (pair X (ask u))=false ↔ (label C).target u=1)) ∧
    (ReversePrefix.price S g gate X (reserve u)=1 ∧
      reject S gate (pair X (reserve u))=false)

def proper (R g : Bits → Bits) (gate : Three.Gate) (p : Bits)
    (A : List Bits) (r j z : Bits) :=
  (∀ x y, cost R g gate p A r j z x y=1) ∧
  (∀ x y, signal R gate p A r j z x y=(x && y)) ∧
  (∃ k d : ℕ, ∃ M : TM k, ∃ U : ℕ → ℕ,
    M.ComputesInTime (Parity.output R gate) U ∧ U =O (· ^ d) ∧
    event R g gate p A r j z M U)

theorem evaluate (built : ∀ x, Thread.Built x (g x))
    (red : ReversePrefix.Reduction S) (safe : ∀ x, Plain.sound x (g x) (gate x))
    (rev : Return C X)
    (prices : ∀ u : Addr m, ReversePrefix.price S g gate X (ask u)=1 ∧
      ReversePrefix.price S g gate X (reserve u)=1) : exactOn S g gate X C := by
  intro u
  obtain ⟨l,h⟩ := prices u
  exact ⟨⟨l,(ReversePrefix.price_one built red safe X (ask u) l).trans (rev.1 u).2⟩,
    h,(ReversePrefix.price_one built red safe X (reserve u) h).mpr (rev.1 u).1⟩

theorem original (built : ∀ x, Thread.Built x (g x)) (fp : R∈FP)
    (red : Parity.Reduction R) (ok : Ready g gate)
    (w : Window p A r j z) (block : ¬joint p A r j)
    (prices : ∀ x y, cost R g gate p A r j z x y=1) :
    proper R g gate p A r j z := by
  obtain ⟨k,d,M,U,run,time⟩ := Parity.public_output fp ok.1
  obtain ⟨fee,out,odd⟩ := Parity.table built red ok.2 w (fun x y => by rw [prices];decide)
  have act (x y) : signal R gate p A r j z x y=(x && y) := by
    rw [out,decide_eq_true block,Bool.and_true]
  refine ⟨fee,act,d,k,M,U,run,time,act,odd.mpr block,fee,?_,Parity.actual_reads run w act⟩
  intro x y u
  exact (Plain.zero_live (built u)).trans ((red _ _ (w.wide x y)).trans
    ((w.truth x y).trans (or_iff_left block)))

set_option maxHeartbeats 1100000 in
theorem together (built : ∀ x, Thread.Built x (g x)) (fp : R∈FP)
    (red : Parity.Reduction R) (lifted : ReversePrefix.Reduction S)
    (w : Window p A r j z) (block : ¬joint p A r j) (rev : Return C X) :
    ∃ gate, Ready g gate ∧ proper R g gate p A r j z ∧ exactOn S g gate X C := by
  let tests := (Finset.univ : Finset (Bool × Bool)).image
    (fun b => query R p A r j z b.1 b.2)
  let left := (Finset.univ : Finset (Addr m)).image (fun u => S (pair X (ask u)))
  let right := (Finset.univ : Finset (Addr m)).image (fun u => S (pair X (reserve u)))
  obtain ⟨d,ok,cheap⟩ := Endgame.with_extra built (tests ∪ (left ∪ right))
  refine ⟨d,ok,original built fp red ok w block (fun x y => ?_),
    evaluate built lifted ok.2 rev (fun u => ⟨?_,?_⟩)⟩
  · exact cheap _ (.inr (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
      ⟨(x,y),Finset.mem_univ _,rfl⟩))))
  · exact cheap _ (.inr (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
      (.inl (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩))))))
  exact cheap _ (.inr (Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
    (.inr (Finset.mem_image.mpr ⟨u,Finset.mem_univ _,rfl⟩))))))

/-- One pair of actual reverse tests on the very same compiled board.
    In the second test the selected right record is lost. Both old
    requests remain live, and their (identical) original refusal is 0. -/
def contrast (R S : Bits → Bits) (gate : Three.Gate) (X p : Bits)
    (A : List Bits) (r j z : Bits) :=
  let a := liveRow single.alpha 0
  let b := liveRow single.alpha 1
  (label single).target a=0 ∧ (label single).target b=1 ∧
  rightBit 0=rightBit 1 ∧
  signal R gate p A r j z false (rightBit 0)=false ∧
  signal R gate p A r j z false (rightBit 1)=false ∧
  reject S gate (pair X (ask a))=true ∧ reject S gate (pair X (ask b))=false ∧
  ∃ u v, Back X u (reserve a) ∧ Back X v (reserve b) ∧
    u∈SolverImage.image X 6 ∧ v∈SolverImage.image X 6 ∧
    u∈SolverImage.image X 5 ∧ v∉SolverImage.image X 5 ∧ u≠v

theorem different (rev : Return single X) (native : proper R g gate p A r j z)
    (check : exactOn S g gate X single) : contrast R S gate X p A r j z := by
  unfold contrast
  intro a b
  obtain ⟨_,_,_,_,_,_,zero,one⟩ := pair_values
  obtain ⟨_,_,back⟩ := actual_pair rev
  refine ⟨zero,one,rfl,(native.2.1 _ _).trans (Bool.false_and _),
    (native.2.1 _ _).trans (Bool.false_and _),?_,(check b).1.2.mpr one,back⟩
  exact Bool.eq_true_of_not_eq_false (fun f => zero_ne_one (zero.symm.trans ((check a).1.2.mp f)))

theorem counterexample :
    ∃ (p : Bits) (A : List Bits) (r j z X : Bits) (R S g : Bits → Bits) (gate : Three.Gate),
    p∈Shore.dom ∧ p∉Shore.Q ∧ Window p A r j z ∧ ¬joint p A r j ∧
    R∈FP ∧ Parity.Reduction R ∧ S∈FP ∧ ReversePrefix.Reduction S ∧
    g∈FP ∧ (∀ x, Thread.Built x (g x)) ∧ Ready g gate ∧
    proper R g gate p A r j z ∧ TraceTarget.Calculated single ∧ CausalPair.Ordered single ∧
    Return single X ∧ exactOn S g gate X single ∧
    reversed single (signal R gate p A r j z) ∧
    contrast R S gate X p A r j z ∧ ¬Transfer single (signal R gate p A r j z) := by
  obtain ⟨p,A,r,j,z,valid,no,w,dead⟩ := ReverseExample.sample
  obtain ⟨R,fr,red⟩ := Parity.reduce
  obtain ⟨S,fs,lifted⟩ := ReversePrefix.reduce
  obtain ⟨g,fg,built⟩ := Thread.build
  obtain ⟨X,rev⟩ := compiled one_trace
  obtain ⟨gate,legal,h,k⟩ := together built fr red lifted w dead rev
  have old := (ordinary h.2.1).2
  exact ⟨p,A,r,j,z,X,R,S,g,gate,valid,no,w,dead,fr,red,fs,lifted,fg,built,legal,
    h,one_trace,Parity.ordered,rev,k,old,different rev h k,incompatible h.2.1 old⟩

end
end FinalWeave.Reverse
#print axioms FinalWeave.Reverse.evaluate
#print axioms FinalWeave.Reverse.original
#print axioms FinalWeave.Reverse.together
#print axioms FinalWeave.Reverse.different
#print axioms FinalWeave.Reverse.counterexample
