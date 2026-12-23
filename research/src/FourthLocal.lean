import FourthTail

/-! A verifier on an arbitrary printed word can enumerate the four bounded sets of changes. The statement that these sets suffice is a separate promise. We discharge it on the left branch without consulting the original formula. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Tail
open Scope (Request satisfied)
variable {r : Request}

def accepts (x : W) (r : Request) (w : W) :=
  ThreeSAT.Witness x w ∧ satisfied (Assignment.get w) r
def near (x : W) (r : Request) :=
  ∃ c d, nearby (accepts x r) 30 (Scope.save x (blank c d))
def inRange (x : W) (r : Request) :=
  r.1.1<x.length+1 ∧ r.2.1.1<x.length+1 ∧ r.2.2.1<x.length+1
def localEnough (x : W) :=
  x∈ThreeSAT.language ∧
  ∀ r, inRange x r → (near x r ↔ ∃ w, accepts x r w)
theorem seed (c d : Bool) : (fun z => Scope.save z (blank c d))∈FP :=
  by_digits (f:=fun _ => blank c d) ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1)) (blank_fp c d)
theorem testable {A : W → W} {q : W → Request} (s : A∈FP) (v : Easy q) :
    FPPred (fun z => near (A z) (q z)) := by
  have pred (f g : W → W) (p : f∈FP) (t : g∈FP) :
      FPPred (fun z => accepts (A (f z)) (q (f z)) (g z)) := by
    have a := mem_FP_comp p s
    exact (Scope.verify a t).and
      ((Scope.test_token t (plug v.1 p)).and
        ((Scope.test_token t (plug v.2.1 p)).and (Scope.test_token t (plug v.2.2 p))))
  have k (c d) : FPPred (fun z =>
      nearby (accepts (A z) (q z)) 30 (Scope.save (A z) (blank c d))) := by
    have h := mem_FP_comp s (seed c d)
    exact nearby_fp (Q:=fun z => accepts (A z) (q z)) h pred 30
  exact (((k false false).or (k false true)).or ((k true false).or (k true true))).of_iff
    (fun z => by simp only [near,Bool.exists_bool])
theorem semantics (x : W) (s : Bool) (a : TotalAssignment) :
    CNF.evalTotal a (Scope.source (output s (middle x)))=true ↔
      ok (Tandem.middle x) a ∧ pins a s true true false false true := by
  rw [output,Scope.decoded_input (typed _ _),matrix]
  have f : Scope.same (Scope.back (middle x)) (board (Tandem.middle x)) := reads x false
  rw [f a,actual]
theorem keep_pins (S : SetOfPins) (b : pins a false true true false false true) :
    pins (reduce z S a) false true true false false true :=
  ⟨(Fourth.start _ _ _ (by decide)).trans b.1,
    (Fourth.start _ _ _ (by decide)).trans b.2.1,
    (Fourth.start _ _ _ (by decide)).trans b.2.2.1,
    (Fourth.start _ _ _ (by decide)).trans b.2.2.2.1,
    (Fourth.start _ _ _ (by decide)).trans b.2.2.2.2.1,
    (Fourth.start _ _ _ (by decide)).trans b.2.2.2.2.2⟩
theorem local_left (x : W) : localEnough (output false (middle x)) := by
  let z := output false (middle x)
  let g := Tandem.middle x
  refine ⟨left _,fun r d => ⟨?_,?_⟩⟩
  · rintro ⟨_,_,h⟩; exact exists_entry h
  rintro ⟨v,h,t⟩
  let a := Assignment.get v
  obtain ⟨l,p⟩ := (semantics x false a).mp ((Scope.ticket _ _).mp h).2
  let S : SetOfPins := {r.1.1,r.2.1.1,r.2.2.1}
  let b := reduce g S a
  have m : ThreeSAT.Witness z (Scope.save z b) := by
    rw [Scope.passes]
    exact (semantics x false b).mpr
      ⟨legal l _ (fun k => Bool.false_ne_true (p.1.symm.trans k.1)),keep_pins _ p⟩
  have eq (i : ℕ) (k : i∈S) (u : i<z.length+1) :
      Assignment.get (Scope.save z b) i=Assignment.get v i :=
    (Scope.stored z b u).trans (keep (covered g k))
  have e : satisfied (Assignment.get (Scope.save z b)) r := by
    rw [satisfied,eq _ (by simp [S]) d.1,eq _ (by simp [S]) d.2.1,eq _ (by simp [S]) d.2.2]
    exact t
  refine ⟨a 0 && a 1,a 0 && a 1 && a 2,can (S:=region g S) (Scope.save z b) ⟨m,e⟩
    (by simp only [z,Scope.save,Assignment.ofFn_length]) (small _ Finset.card_le_three) ?_⟩
  intro i l v
  have a' : i<z.length+1 := by simpa only [Scope.save,Assignment.ofFn_length] using l
  rw [Scope.stored _ _ a',Scope.stored _ _ a']
  exact (show b i=idle a i from ite_eq_right v).symm

end Tail

end
end KnotRoundTrip.Next.Fourth
