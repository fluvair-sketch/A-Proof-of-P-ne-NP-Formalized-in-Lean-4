import StopConclusion

/-! The vacancy is relative to a particular extension test. A positive
NP task on the SAME source and address: produce a candidate b >= a.
The parameter a is not required to itself be a candidate. At the
maximum h this task has one genuine positive witness, h itself. -/
namespace BarrierRoundTrip.Positive
open Complexity
open Thread (Built candidate best)
open Stars (W vertex edge)
open Shores (span repeated SAT3)
open scoped Classical
noncomputable section

/-- Clarify all four truth statements on the original formula. -/
theorem old {x y h : W} (b : Built x y) (u : Shores.hole y h) :
    (pairFst y ∈ SAT3) ∧
    (∀ i, Plain.firstRoute y h i (Pinned.easy++h)) ∧
    (∀ w, ¬edge y h w) ∧
    candidate x h ∧ ¬Boundary.further x h ∧
    (SAT.ThreeSAT.Witness x (Shores.payload h) ↔ x ∈ SAT3) := by
  have always := Plain.present b.1 u.1
  have full : SAT.ThreeSAT.Witness (pairFst y) (Pinned.easy++h) :=
    (always Weave.OddCube.origin).2.2.1
  have m := (Thread.missing b h).mp u
  exact ⟨(SAT.ThreeSAT.mem_language_iff_witness _).mpr ⟨_,full⟩,always,
    fun _ e => u.2 ⟨_,e⟩,m.1,((Boundary.boundary _ _).mpr m).2,(Thread.answer m).2⟩

def witness (x a b : W) := a.length=span x ∧ candidate x b ∧ a≤b
def yes (x a : W) := ∃ b, witness x a b
def task : Language := {z | yes (pairFst z) (pairSnd z)}

theorem accepts {x h : W} (top : best x h) (a : W) :
    yes x a ↔ a.length=span x ∧ a≤h := by
  exact ⟨fun ⟨_,l,c,e⟩ => ⟨l,e.trans (top.2 _ c)⟩,
    fun ⟨l,e⟩ => ⟨h,l,top.1,e⟩⟩

theorem terminal {x h : W} (top : best x h) :
    yes x h ∧ (∀ b, witness x h b ↔ b=h) ∧ ¬Boundary.further x h := by
  refine ⟨⟨h,top.1.1,top.1,le_rfl⟩,?_,((Boundary.boundary _ _).mpr top).2⟩
  exact fun b => ⟨fun p => le_antisymm (top.2 _ p.2.1) p.2.2,
    fun e => e.symm ▸ (show witness x h h from ⟨top.1.1,top.1,le_rfl⟩)⟩

/-- Both rule choices have the very same EXTERNAL witness relation.
Only for the internal choice (side=1, tag=1) is strictness available. -/
def admits (strict : Bool) (x a : W) (s t : Bool) (b : W) :=
  witness x a b ∧ ((strict && s && t)=true → a<b)
def active (strict : Bool) (x a : W) (s t : Bool) :=
  ∃ b, admits strict x a s t b

theorem external (strict : Bool) (x a : W) (s : Bool) (b : W) :
    (∃ t, admits strict x a s t b) ↔ witness x a b := by
  exact ⟨fun ⟨_,p,_⟩ => p,fun p => ⟨false,p,fun bad => by simp at bad⟩⟩

theorem same_question (strict : Bool) (x a : W) (s : Bool) :
    (∃ t, active strict x a s t) ↔ yes x a := by
  exact ⟨fun ⟨t,b,h⟩ => ⟨b,h.1⟩,
    fun ⟨b,h⟩ => ⟨false,b,h,fun bad => by simp at bad⟩⟩

theorem all_at_once {x h : W} (top : best x h)
    (strict : Bool) (a : W) (s t : Bool) :
    active strict x a s t ↔ admits strict x a s t h := by
  constructor
  · rintro ⟨b,⟨len,c,le⟩,lt⟩
    exact ⟨⟨len,top.1,le.trans (top.2 _ c)⟩,fun p => (lt p).trans_le (top.2 _ c)⟩
  · exact fun e => ⟨_,e⟩

theorem terminal_ports {x h : W} (top : best x h) (strict s t : Bool) :
    active strict x h s t ↔ (strict && s && t)=false := by
  rw [all_at_once top,admits]
  have w : witness x h h := ⟨top.1.1,top.1,le_rfl⟩
  simp [w]

theorem both_yes {x h : W} (top : best x h) :
    (∀ s, admits true x h s false h) ∧
    admits true x h false true h ∧
    (∀ b, ¬admits true x h true true b) ∧
    (∀ s, ∃ t, active true x h s t) ∧
    (∀ s t, admits false x h s t h) := by
  have w : witness x h h := ⟨top.1.1,top.1,le_rfl⟩
  refine ⟨fun s => ⟨w,by simp⟩,⟨w,by simp⟩,?_,
    fun s => (same_question _ _ _ _).mpr (terminal top).1,fun s t => ⟨w,by simp⟩⟩
  exact fun b p => not_lt_of_ge (top.2 b p.1.2.1) (p.2 rfl)

/-- A solver with one deterministic YES/NO bit for this task must say
YES on the exceptional input. No answer timing enters this fact. -/
theorem must_say_yes {x h : W} (top : best x h) (H : W → Bool)
    (correct : ∀ a, H a=true ↔ yes x a) : H h=true :=
  (correct h).mpr (terminal top).1

theorem source_yes {x y h : W} (b : Built x y) (u : Shores.hole y h) (sat : x ∈ SAT3) :
    SAT.ThreeSAT.Witness x (Shores.payload h) ∧ yes x h ∧
    (∀ s, admits true x h s false h) ∧ ∀ w, ¬edge y h w :=
  ⟨(old b u).2.2.2.2.2.mpr sat,(terminal ((Thread.missing b _).mp u)).1,
    (both_yes ((Thread.missing b _).mp u)).1,(old b u).2.2.1⟩

end
end BarrierRoundTrip.Positive
#print axioms BarrierRoundTrip.Positive.old
#print axioms BarrierRoundTrip.Positive.terminal
#print axioms BarrierRoundTrip.Positive.external
#print axioms BarrierRoundTrip.Positive.all_at_once
#print axioms BarrierRoundTrip.Positive.both_yes
#print axioms BarrierRoundTrip.Positive.must_say_yes
#print axioms BarrierRoundTrip.Positive.source_yes
