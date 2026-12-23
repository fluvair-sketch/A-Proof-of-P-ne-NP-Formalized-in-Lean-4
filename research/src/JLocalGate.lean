import JUnion
import JPayment

/-! What is forced at the anomalous address? The SAME proposed
positive payload gives the nontrivial longitude on the first rail
and the identity on the second. Neither this statement nor the
signs of the polynomials depend on a running-time assumption. -/
namespace KnotRoundTrip.Next.Jones.Laurent.Gate
open Complexity BarrierRoundTrip Brunnian
open Thread (Built Public allowed ports)
open Plain (sound price)
open Stars (W edge)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section
variable {x y a w : W} {d : W → Bool}

def test (y a : W) (d : W → Bool) (i : Corner) (s : Bool) (w : W) :=
  difference (flags d y a i s w)

theorem read (y a : W) (d : W → Bool) (i : Corner) (s : Bool) (w : W) :
    (Coefficient (test y a d i s w) (-48) ↔ d a=true ∧ source y a i s w) ∧
    (test y a d i s w=0 ↔ groupWord (link d y a i s w)=1) :=
  ⟨(Laurent.exact _).2.1.trans (guards _ _ _ _ _ _),(Laurent.exact _).1⟩

theorem anomaly (b : Built x y) (q : sound x y d) (i : Corner) {u : W} (p : Shores.hole y u) :
    let v := Pinned.easy++u
    Plain.weight y u=1 ∧
      Coefficient (test y u d i false v) (-48) ∧ test y u d i false v≠0 ∧
      (∀ w, test y u d i true w=0) ∧
      ∀ v, groupWord (link d y u i true v)=1 := by
  obtain ⟨_,_,kill,k⟩ := pin b q i p
  have l := Plain.says_no b p d q
  have r := (read y u d i false (Pinned.easy++u)).1.mpr ⟨l,Plain.present b.1 p.1 _⟩
  exact ⟨k,r,nonzero r (by decide),fun w => (read _ _ _ _ _ _).2.mpr (kill _),kill⟩

theorem other (b : Built x y) (q : sound x y d) (i : Corner) (v : edge y a w)
    (stop : d a=true) :
    Plain.weight y a=0 ∧ Coefficient (test y a d i false (Pinned.easy++a)) (-48) ∧
      Coefficient (test y a d i true w) (-48) ∧ test y a d i true w≠0 ∧
      3≤price x y d ∧ Union.mark x y d i true≠0 := by
  have t := (read y a d i true w).1.mpr
    ⟨stop,(Plain.literal b.1 _ _ _ _).mpr ⟨rfl,v⟩⟩
  have m := allowed.mpr ((b.2.1 _).mp v.1)
  have live : Stars.live y a := ⟨w,v⟩
  obtain ⟨h,u,_⟩ := Thread.unique b
  have ne : a≠h := by intro e;exact u.2 (e ▸ live)
  have amount := (on_right i b q).mp ⟨a,m,w,(meaning _ _ _ _ _ _).1.mpr
    ⟨stop,(Plain.literal b.1 _ _ _ _).mpr ⟨rfl,v⟩⟩⟩
  exact ⟨by rw [Plain.numeric b u m,ite_eq_right ne],
    (read _ _ _ _ _ _).1.mpr ⟨stop,Plain.present b.1 v.1 i⟩,
    t,nonzero t (by decide),amount,(Union.threshold b q i).2.mpr amount⟩

theorem equality (b : Built x y) (q : sound x y d) (i : Corner) :
    (Union.mark x y d i true=0 ↔ Register.exactSecond x y d) ∧
    (Union.mark x y d i true=0 ↔ price x y d=1) ∧
    (∀ a∈ports x, d a=Thread.marked y a → ∀ w, test y a d i true w=0) := by
  have t := (Union.reset x y d i true).trans (all_empty i b q)
  refine ⟨t,t.trans ((Register.characterization _ _ _).trans
    ((Plain.tight b d).symm.trans (and_iff_right q))),?_⟩
  intro a _ yes w
  apply (read _ _ _ _ _ _).2.mpr
  by_contra on'
  obtain ⟨stop,valid⟩ := (meaning d y a i true w).1.mp on'
  have h : Shores.hole y a := of_decide_eq_true (yes.symm.trans stop)
  exact h.2 ⟨w,((Plain.literal b.1 _ _ _ _).mp valid).2⟩

end
end KnotRoundTrip.Next.Jones.Laurent.Gate
