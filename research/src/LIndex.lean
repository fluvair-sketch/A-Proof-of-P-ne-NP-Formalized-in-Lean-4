import LFox
import XUniversal

/-! A pointwise P predicate can be carried with just two knot types
on the simple family. Varying a fiber of inputs with a fixed program
description as prefix transfers the question "has any certificate?"
without bounding the length of the suffix. -/
namespace KnotRoundTrip.Next.JointLink.Index
open Complexity BarrierRoundTrip
open Stars (W)
open Plain (price sound discarded)
open Thread (Public Built)
open Register (Gate)
open Carrier (instanceOf rawSource)
open scoped Classical
noncomputable section

variable {g : W → W} {R : W → Prop} {x y : W} {d : W → Bool}

def one (R : W → Prop) (v : W) := if R v then ({[]} : Finset W) else ∅

theorem valid (h : FPPred R) : Ambiguity.Counter (one R) := by
  have p := (h.comp pairFst_mem_FP).and (Board.eq_fp pairSnd_mem_FP (constFn_mem_FP []))
  refine ⟨p.of_iff (fun z => ?_),0,?_⟩
  · by_cases e : R (pairFst z) <;> simp [one,e]
  intro z w v
  rw [one] at v
  split at v
  · rw [Finset.mem_singleton] at v
    rw [v];exact Nat.zero_le _
  contradiction

theorem tiny (R : W → Prop) : Carrier.sized (one R) 0 := by
  intro z w h
  by_cases p : R z
  · have e : w=[] := by simpa [one,p] using h
    rw [e];exact Nat.zero_le _
  simp [one,p] at h

theorem fixed (b : ∀ x, Built x (g x)) (h : FPPred R) :
    ∃ D : Gate, Public D ∧ (∀ x, sound x (g x) (D x)) ∧
      ∀ z, let x := instanceOf 0 z
           Thread.best x (Carrier.crown x) ∧
           SAT.ThreeSAT.Witness x [] ∧
           D x (Guard.start x)=false ∧
           price x (g x) (Carrier.base x)=1 ∧
           price x (g x) (D x)=(if R z then 3 else 1) ∧
           (discarded x (g x) (D x)).card=(if R z then 1 else 0) ∧
           linked Y x (g x) (D x)=(if R z then 16 else 0) ∧
           (series x (g x) (D x) 0=(if R z then chart 1 0 else chart 0 0)) ∧
           (∀ i, TwistWord.gain x (g x) D i≠0 ↔ R z) := by
  let D := Carrier.machine (one R) 0
  have f x : sound x (g x) (D x) := Carrier.safe_machine _ _ (b x)
  refine ⟨D,Carrier.public_machine (valid h) _,f,fun z => ?_⟩
  let x := instanceOf 0 z
  obtain ⟨off,ok,l,_⟩ := Carrier.amount b (tiny R) z Weave.OddCube.origin
  have size : price x (g x) (D x)=(if R z then 3 else 1) := by
    by_cases p : R z <;> simpa [one,p] using l
  have count : (discarded x (g x) (D x)).card=if R z then 1 else 0 := by
    rw [Plain.amount (b x)] at size
    by_cases v : R z <;> simp only [v,ite_true,ite_false] at size ⊢ <;> omega
  refine ⟨Carrier.highest _,Guard.empty _,off,ok,size,count,?_,?_,fun i => ?_⟩
  · have e := (connection (b x) (f x) Y).1
    change linked Y x (g x) (D x) = (((price x (g x) (D x):ℤ)-1)*(-2))^2 at e
    rw [e,size];split <;> decide
  · rw [series,count];split <;> rfl
  obtain ⟨_,_,_,_,_,_,_,u⟩ := Carrier.amount b (tiny R) z i
  rw [Ne,u]
  by_cases k : R z <;> simp [one,k]

theorem fibers (b : ∀ x, Built x (g x)) (h : FPPred R) :
    ∃ D : Gate, Public D ∧ (∀ x, sound x (g x) (D x)) ∧
      ∀ e, (∃ w, R (pair e w)) ↔
        ∃ w, let x := instanceOf 0 (pair e w)
             linked Y x (g x) (D x)≠0 := by
  obtain ⟨D,u,t,m⟩ := fixed b h
  refine ⟨D,u,t,fun e => exists_congr fun w => ?_⟩
  have a := (m (pair e w)).2.2.2.2.2.2.1
  dsimp only
  rw [a]
  by_cases v : R (pair e w) <;> simp [v]

end
end KnotRoundTrip.Next.JointLink.Index
