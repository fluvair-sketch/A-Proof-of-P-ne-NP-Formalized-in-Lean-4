import OwnCubeMargin

/-! Every code with room for the paid extension has one row in
the chosen core whose rejection persists after all but at most
two payload coordinates are freed. A solo defect needs no fixed
coordinates. All claims use the original verification predicate. -/
namespace CoastlineQ.Own.Cube.Pinned
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Quant Migrate
open Saturation hiding W
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {k : ℕ} (A : TM k) {i j : ℕ} {r c : W} {C : RawCircuit} {T : Finset W}

def Stays (i : ℕ) (c r : W) :=
  ∀ j, 0<j → Same A i j → ¬demand (Shore.page A j) c r

def Near (i : ℕ) (c r : W) :=
  ∃ u v, ∀ j, 0<j → Same A i j → Matches A i j u v → ¬demand (Shore.page A j) c r

theorem two (i j : ℕ) (a : Addr)
    (same : Matches A i j ((Migrate.index A (a 0)).getD 0) ((Migrate.index A (a 1)).getD 0)) :
    ¬touches A i j a := by
  rintro ⟨t,u,e,h⟩
  have both : ∀ t, ¬changed A i j ((Migrate.index A (a t)).getD 0) := by
    intro k
    fin_cases k
    · exact same.1
    exact same.2
  have x := both t
  rw [e,Option.getD_some] at x
  exact x h

theorem direct (pos : 0 < i) (rel : Relevant A i r)
    (miss : ¬demand (Shore.page A i) C.encode r) :
    Stays A i C.encode r ∨
      ((∃ a, decode A i r=some (.initial a)) ∧ Near A i C.encode r) := by
  by_cases initRow : ∃ a, decode A i r=some (.initial a)
  · refine Or.inr ⟨initRow,?_⟩
    obtain ⟨a,dec⟩ := initRow
    refine ⟨(Migrate.index A (a 0)).getD 0,(Migrate.index A (a 1)).getD 0,fun j _ w agree ok => miss ?_⟩
    rw [demand_iff,On,init A w C dec (two A i j a agree)]
    exact (demand_iff A _ _ _).mp ok
  left
  intro j h w ok
  exact miss ((demand_iff A _ _ _).mpr
    ((transfer A pos h w rel (not_exists.mp initRow)).mpr ((demand_iff A _ _ _).mp ok)))

theorem localize (norm : Reset.marked A) (real : Shore.real A i) (pos : 0 < i)
    (big : 131072≤(Shore.page A i).length) (core : Core (Shore.page A i) T)
    (budget : c.length+fee A (Shore.page A i).length≤(Shore.page A i).length^3) :
    ∃ r∈T, ¬demand (Shore.page A i) c r ∧
      (Stays A i c r ∨ ((∃ a, decode A i r=some (.initial a)) ∧ Near A i c r)) := by
  obtain ⟨L,only⟩ := Head.real_test real big
  obtain ⟨z,⟨inside,label⟩,_⟩ := Head.unique (C:=L) only core
  by_cases read : demand (Shore.page A i) c z
  · obtain ⟨C,rfl⟩ := Head.typed label read
    obtain ⟨r,m,rel,miss⟩ := remaining A norm real big core budget
    exact ⟨r,m,miss,direct A pos rel miss⟩
  exact ⟨z,inside,read,Or.inl (fun _ _ same => mt (home_id A same label c).mpr read)⟩

theorem near (norm : Reset.marked A) (real : Shore.real A i) (pos : 0 < i)
    (big : 131072≤(Shore.page A i).length) (core : Core (Shore.page A i) T)
    (budget : c.length+fee A (Shore.page A i).length≤(Shore.page A i).length^3) :
    ∃ r∈T, Near A i c r := by
  obtain ⟨z,m,_,n⟩ := localize A norm real pos big core budget
  rcases n with all|⟨_,some⟩
  · exact ⟨z,m,0,0,fun _ h w _ => all _ h w⟩
  exact ⟨z,m,some⟩

theorem solo (norm : Reset.marked A) (real : Shore.real A i) (pos : 0 < i)
    (big : 131072≤(Shore.page A i).length) (single : Fault (Shore.page A i) c r)
    (budget : c.length+fee A (Shore.page A i).length≤(Shore.page A i).length^3) :
    Stays A i c r := by
  have v : Shore.page A i∈Shore.dom := NativeSafety.uniformCompactDomain_own A i
  obtain ⟨T,core⟩ := core_exists v (Shore.no real)
  obtain ⟨z,m,f,n⟩ := localize A norm real pos big core budget
  have eq := (single.2.2 z (core.typed _ m)).mp f
  subst z
  refine n.resolve_right ?_
  rintro ⟨⟨a,d⟩,_⟩
  have clk := (Aliases.clock_width v).trans (Shore.time_level A i).symm
  have label : Aliases.init (Shore.page A i) r := by
    rw [Aliases.init,clk]
    exact Aliases.encoded (machine A) d
  exact init_outside v (Shore.no real) label (member.mpr (compulsory single))

end
end CoastlineQ.Own.Cube.Pinned
#print axioms CoastlineQ.Own.Cube.Pinned.localize
#print axioms CoastlineQ.Own.Cube.Pinned.solo
