import LiftCut

/-!
The final test is made on a SINGLE public observation class.
Every wrong answer is selected once, before the history length
and ring length. The input word, the first door, the visible label
and the physical formula cannot be changed between the two tests.
-/
namespace Elevator
open Complexity LivePairs LiveFork FixedTests SecondExchange CheckedMenu
open BarrierRoundTrip
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

def full (k : ℕ) (Q : Family) (w : World) :=
  (EqualReturn.geometry (Q w orientation),strip k Q w)

def common (k : ℕ) (Q : Family) (w : World) :=
  blockOf (full k Q) (full k Q w)

def locked (Q : Family) (U : Set World) :=
  (∀ w∈U, ∀ b, survives (Q w b) (b (serial w))) ∧
  ∀ d : Door, ∃ v : Venue, v≠0 ∧
    let S := roster Q (after U d v) orientation
    (∀ j, HiddenPhase.dynamic S j) ∧
    (∀ n, 0<n → ¬RingBridge.commonRing S n)

def woven (k : ℕ) (Q : Family) := ∃ w, locked Q (common k Q w)

theorem face {k : ℕ} {Q : Family} {u v : World} (h : u∈common k Q v) :
    (Q u orientation).1=(Q v orientation).1 ∧
    (Q u orientation).2.length=(Q v orientation).2.length ∧
    (∀ b, EqualReturn.exposed k (Q u b)=EqualReturn.exposed k (Q v b)) := by
  change full k Q u=full k Q v at h
  have p := EqualReturn.lengths (q:=Q u orientation) (r:=Q v orientation) (congrArg Prod.fst h)
  exact ⟨p.1,p.2.1,congrFun (congrArg Prod.snd h)⟩

variable {j : ℕ} {Q : Family} (h : Scene j Q)
include h in
theorem lock_iff (U : Set World) : locked Q U ↔ containsArc U := by
  constructor
  · intro ok
    apply (time_twist h U 0 1 (by decide)).mpr
    intro d
    obtain ⟨v,ne,t,r⟩ := ok.2 d
    exact ⟨v,ne,t 0,r 1 (by decide)⟩
  · intro arcIn
    have no := (best U).mp ((arc_iff U).mpr arcIn)
    rw [second] at no
    push Not at no
    refine ⟨fun w _ b => protocols h w b,fun d => ?_⟩
    obtain ⟨v,ne,p⟩ := no d
    exact ⟨v,ne,fun i => (retry h U d v ne i 1 (by decide)).1.mp p,
      fun n hn => mt (retry h U d v ne 0 n hn).2.mpr p⟩

include h in
theorem four_iff (k : ℕ) : woven k Q ↔ ∃ w, flatAt (full k Q) w := by
  constructor
  · rintro ⟨v,c⟩
    obtain ⟨w,sub⟩ := (lock_iff h _).mp c
    have eq : full k Q w=full k Q v := ((in_arc _ _).mp sub).1
    apply Exists.intro w
    rw [constant_arc,eq]
    exact sub
  · rintro ⟨w,t⟩
    exact ⟨w,(lock_iff h _).mpr ⟨w,(constant_arc _ _).mp t⟩⟩

include h in
theorem weave_iff (k : ℕ) : woven k Q ↔ ¬adapt (full k Q) :=
  (four_iff h k).trans (strategy _).symm

theorem low_contrast (n k : ℕ) : woven k (Concrete.Q n) ↔ k≤2 := by
  have s := Concrete.scene n
  rw [four_iff s]
  constructor
  · rintro ⟨w,a,b,c⟩
    have f : flatAt (strip k (Concrete.Q n)) w :=
      ⟨congrArg Prod.snd a,congrArg Prod.snd b,congrArg Prod.snd c⟩
    have p := (strategy _).mpr ⟨_,f⟩
    rw [Concrete.threshold] at p
    omega
  · intro le
    have same : ∀ u v, full k (Concrete.Q n) u=full k (Concrete.Q n) v :=
      fun _ _ => Prod.ext (s.geometry _ _ _ _) (agree ((Concrete.sharp n k).mpr le) _ _)
    exact ⟨(0,false),same _ _,same _ _,same _ _⟩

variable {F : ℕ → SAT.CNF} {A : Selector} (r : Building F) (t : Weaves A)
include r in
theorem initial {x : W} (p : valid A x) : Scene 0 (posts F A x) := by
  refine ⟨?_,?_,?_⟩
  · intro w b
    rw [← selection b w]
    exact r.row (p _).1 (p _).2 _
  · intro u v b c
    exact physical F (enough (p _).1) (enough (p _).1)
      (by rw [wire,wire,pairFst_pair,pairFst_pair]) _ _
  · intro u v b
    rfl

/-- There is no time budget on the two hidden constructions.
The one unresolved universal parameter is public resolution. -/
def every (F : ℕ → SAT.CNF) (A : Selector) :=
  ∀ k, ∃ x, valid A x ∧ woven k (posts F A x)

def strong (F : ℕ → SAT.CNF) (A : Selector) :=
  ∀ k N, ∀ S : Finset Program, ∃ x : W, N≤x.length ∧ valid A x ∧
    yes (root x) ∧ miss S (root x) ∧ dark S (root x) (A (root x)) ∧
    woven k (posts F A x)

include r in
theorem separates (p : every F A) : P≠NP := by
  intro eq
  obtain ⟨c,hc,sound⟩ := colour_of_eq eq
  obtain ⟨k,read⟩ := absorb hc
  obtain ⟨x,v,wovenAt⟩ := p k
  obtain ⟨w,a,_,_⟩ := (four_iff (initial r v) k).mp wovenAt
  let H := posts F A x
  have e : view k (H w orientation) = view k (H (turn w) orientation) :=
    congrArg Prod.fst (congrFun (congrArg Prod.snd a) orientation)
  have m := read (packed (H w orientation)) (packed (H (turn w) orientation)) e
  have diff : w.2=(turn w).2 := (sound _ _ (live r v w)).symm.trans
    (m.trans (sound _ _ (live r v (turn w))))
  exact (by decide : ∀ b : Bool, b≠(!b)) w.2 diff

include r t in
theorem assemble (ne : P≠NP) : strong F A := by
  intro k N S
  let c : W → Bool := fun _ => false
  have q : quick c := fun i => FPPred.const (false=i)
  obtain ⟨g,trap⟩ := tension r t q k N S
  obtain ⟨x,y,no⟩ := failure ne g
  obtain ⟨le,p,b,d,_⟩ := trap x y no
  refine ⟨x,le,p.real,y,b,d,?_⟩
  have a : Scene k (posts F A x) := p.wrapped
  have same : ∀ u v, full k (posts F A x) u=full k (posts F A x) v :=
    fun _ _ => Prod.ext (a.geometry _ _ _ _) (agree a _ _)
  exact (four_iff a _).mpr ⟨(0,false),same _ _,same _ _,same _ _⟩

theorem forget {F : ℕ → SAT.CNF} {A : Selector} (s : strong F A) : every F A := by
  intro k
  obtain ⟨x,_,a,_,_,_,w⟩ := s k 0 ∅
  exact ⟨x,a,w⟩

include r t in
theorem endpoint : (every F A ↔ P≠NP) ∧ (strong F A ↔ P≠NP) ∧
    (Cutter F A ↔ P=NP) ∧ (TwoOn (supplied F) ↔ P=NP) ∧ (TwoOn id ↔ P=NP) :=
  ⟨⟨separates r,fun ne => forget (assemble r t ne)⟩,
    ⟨fun s => separates r (forget s),assemble r t⟩,cut_iff r t,packaged r,ride_iff⟩

theorem simultaneous : ∃ F A, Building F ∧ Weaves A ∧
    (every F A ↔ P≠NP) ∧ (strong F A ↔ P≠NP) ∧ (Cutter F A ↔ P=NP) ∧
    (TwoOn (supplied F) ↔ P=NP) ∧ (TwoOn id ↔ P=NP) := by
  obtain ⟨F,r⟩ := build
  obtain ⟨A,t⟩ := uniform (m:=5) (by decide)
  exact ⟨F,A,r,t,endpoint r t⟩

end
end Elevator
#print axioms Elevator.lock_iff
#print axioms Elevator.weave_iff
#print axioms Elevator.low_contrast
#print axioms Elevator.initial
#print axioms Elevator.separates
#print axioms Elevator.assemble
#print axioms Elevator.simultaneous
