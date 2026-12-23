import BGuard
import VPrice

/-! Count addresses once, separately for the two rails. There can be
many encodings of a witness at one address. No sum over those encodings
is being substituted for existential quantification. -/
namespace KnotRoundTrip.Next.Brunnian
open Complexity BarrierRoundTrip
open Weave.OddCube (Corner)
open Stars (W live edge)
open Thread (ports marks allowed Built)
open Plain (sound price discarded)
open scoped Classical
noncomputable section
variable {x y a : W} {d : W → Bool}

def detected (x y : W) (d : W → Bool) (i : Corner) (s : Bool) :=
  (ports x).filter fun a => ∃ w, active d y a i s w
def count (x y : W) (d : W → Bool) (i : Corner) (s : Bool) :=
  (detected x y d i s).card

theorem first (b : Built x y) (d : W → Bool) (i : Corner) :
    detected x y d i false=marks x d := by
  ext a
  rw [detected,marks,Finset.mem_filter,Finset.mem_filter]
  apply and_congr_right
  intro q
  exact ⟨fun ⟨_,h⟩ => ((meaning _ _ _ _ _ _).1.mp h).1,fun h =>
    ⟨_,(meaning _ _ _ _ _ _).1.mpr ⟨h,Plain.present b.1 ((b.2.1 _).mpr (allowed.mp q)) i⟩⟩⟩

theorem second (b : Built x y) (d : W → Bool) (i : Corner) :
    detected x y d i true=discarded x y d := by
  ext a
  rw [detected,discarded,Finset.mem_filter,Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨q,t⟩ := (meaning _ _ _ _ _ _).1.mp h
    exact ⟨q,w,((Plain.literal b.1 _ _ _ _).mp t).2⟩
  rintro ⟨q,w,h⟩
  exact ⟨w,(meaning _ _ _ _ _ _).1.mpr ⟨q,(Plain.literal b.1 _ _ _ _).mpr ⟨rfl,h⟩⟩⟩

theorem pin (b : Built x y) (s : sound x y d) (i : Corner)
    {h : W} (missing : Shores.hole y h) :
    detected x y d i false=insert h (detected x y d i true) ∧
    magnus 4 (link d y h i false (Pinned.easy++h))=1 ∧
    (∀ w, groupWord (link d y h i true w)=1) ∧ Plain.weight y h=1 := by
  have p := Plain.says_no b missing d s
  have mem := allowed.mpr ((b.2.1 _).mp missing.1)
  have first' : source y h i false (Pinned.easy++h) := Plain.present b.1 missing.1 i
  refine ⟨?_,(meaning _ _ _ _ _ _).2.1.trans (ite_eq_left ⟨p,first'⟩),?_,?_⟩
  · rw [first b,second b]
    ext a
    rw [marks,discarded,Finset.mem_filter,Finset.mem_insert,Finset.mem_filter]
    constructor
    · rintro ⟨q,u⟩
      by_cases l : live y a
      · exact .inr ⟨q,u,l⟩
      exact .inl ((Thread.singleton b missing a).mp ⟨(b.2.1 _).mpr (allowed.mp q),l⟩)
    rintro (rfl|⟨q,t,_⟩)
    · exact ⟨mem,p⟩
    exact ⟨q,t⟩
  · intro w
    by_contra on'
    obtain ⟨_,t⟩ := (meaning d y h i true w).1.mp on'
    exact missing.2 ⟨w,((Plain.literal b.1 _ _ _ _).mp t).2⟩
  rw [Plain.numeric b missing mem,ite_eq_left rfl]

theorem entries (b : Built x y) (s : sound x y d) (i : Corner) :
    count x y d i false=1+(discarded x y d).card ∧
    count x y d i true=(discarded x y d).card ∧
    count x y d i false=count x y d i true+∑ a∈ports x, Plain.weight y a ∧
    count x y d i false+count x y d i true=price x y d ∧
    (count x y d i false:ℤ)=Turn.outgoing x d ∧
    -(count x y d i true:ℤ)=Turn.incoming x y d := by
  have a := Cube.marked_count b s
  have p := Plain.amount b d
  obtain ⟨u,v,_⟩ := Turn.resolved b s
  rw [count,count,first b,second b,Plain.unit b]
  omega

theorem on_right (i : Corner) (b : Built x y) (s : sound x y d) :
    (∃ a∈ports x, ∃ w, active d y a i true w) ↔ 3≤price x y d := by
  have e := (entries b s i).2.1
  rw [count,detected] at e
  have pos : (∃ a∈ports x, ∃ w, active d y a i true w) ↔
      0<(discarded x y d).card := by
    rw [←e,Finset.card_pos]
    exact ⟨fun ⟨a,p,h⟩ => ⟨a,Finset.mem_filter.mpr ⟨p,h⟩⟩,fun ⟨a,h⟩ =>
      ⟨a,(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩⟩
  rw [pos,Plain.amount b];omega

theorem all_empty (i : Corner) (b : Built x y) (s : sound x y d) :
    (∀ a∈ports x, ∀ w, groupWord (link d y a i true w)=1) ↔
      Register.exactSecond x y d := by
  have neg := not_congr (on_right i b s)
  simp only [active,not_exists,not_and,not_not] at neg
  rw [neg,Register.characterization,← Plain.tight b,and_iff_right s,Plain.amount b]
  omega

end
end KnotRoundTrip.Next.Brunnian
