import OwnCubeFree
import OwnCubeHome

/-! Keep the literal code and the literal row unchanged across genuine
    equal-length pages. Removing the center costs exactly one page. -/
namespace CoastlineQ.Own.Cube.Quarter
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Feedback.Native
open Coast.Native (words words_iff)
open Saturation hiding W
open FinalWeave.Cube (Core)
open scoped Classical
noncomputable section

variable {k n : ℕ} {A : TM k} {x : Qualified A} {s c r : W} {V T : Finset W}

structure Refused (A : TM k) (p c r q : W) : Prop where
  actual : ∃ x : Qualified A, Shore.page A x.val=q
  same : p.length=q.length
  typed : r.length=Shore.width q
  fee : c.length≤q.length^3
  miss : ¬demand q c r
  raw : Shore.rawTest q c r≠[true]

structure Donors (A : TM k) (n : ℕ) (s c r : W) (V : Finset W) : Prop where
  sub : V⊆words n
  count : 2^(n-2)≤V.card
  center : s∈V
  each : ∀ v∈V, Refused A (Cylinder.code A s) c r (Cylinder.code A v)

theorem Donors.pages (h : Donors A n s c r V) :
    ∃ D : Finset W, 2^(n-2)≤D.card ∧ Cylinder.code A s∈D ∧
      ∀ q∈D, Refused A (Cylinder.code A s) c r q := by
  refine ⟨V.image (Cylinder.code A),?_,Finset.mem_image_of_mem _ h.center,?_⟩
  · rw [Finset.card_image_of_injective _ (Cylinder.injective A)]
    exact h.count
  intro q hq
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hq
  exact h.each v hv

theorem Donors.other_pages (h : Donors A n s c r V) :
    ∃ D : Finset W, 2^(n-2)-1≤D.card ∧ Cylinder.code A s∉D ∧
      ∀ q∈D, Refused A (Cylinder.code A s) c r q := by
  obtain ⟨D,cap,center,each⟩ := h.pages
  refine ⟨D.erase (Cylinder.code A s),?_,Finset.notMem_erase (Cylinder.code A s) D,
    fun q hq => each q (Finset.mem_erase.mp hq).2⟩
  have eq := Finset.card_erase_add_one center
  omega

def All (A : TM k) (n : ℕ) :=
  ∀ v∈words n, ∃ x : Qualified A, Shore.page A x.val=Cylinder.code A v

theorem ready (A : TM k) (speed : fast A) :
    ∃ N, ∀ n≥N, 131072≤n ∧ All A n := by
  obtain ⟨a,U,dec,time⟩ := speed
  obtain ⟨H,real⟩ := Shore.cofinal dec time
  refine ⟨max 131072 (H+(Cylinder.desc A).length).size,fun n big => ?_⟩
  obtain ⟨large,fit⟩ := max_le_iff.mp big
  refine ⟨large,fun v hv => ?_⟩
  have len := (words_iff n v).mp hv
  obtain ⟨d,lo,page⟩ := Cylinder.page A H v (fit.trans_eq len.symm)
  exact ⟨⟨d,(real d lo).1⟩,page⟩

/-- The unencoded case uses the core's own INIT representative.
    At this test a successful arbitrary string would be a circuit code. -/
theorem uncoded (big : 131072≤(Shore.page A x.val).length)
    (core : Core (Shore.page A x.val) T) (bad : ¬∃ C : RawCircuit, c=C.encode) :
    ∃ r∈T, Head.home A x.val r ∧
      ∀ j, Migrate.Same A x.val j → ¬demand (Shore.page A j) c r := by
  obtain ⟨D,only⟩ := Head.real_test x.property big
  obtain ⟨r,⟨inT,label⟩,_⟩ := Head.unique (C:=D) only core
  refine ⟨r,inT,label,fun j same ok => ?_⟩
  exact bad (Head.typed label ((Migrate.home_id A same label c).mpr ok))

/-- A uniform statement about all byte strings under the full cubic cap. -/
theorem refusal (big : 131072≤(Shore.page A x.val).length)
    (core : Core (Shore.page A x.val) T) (fee : c.length≤(Shore.page A x.val).length^3) :
    ∃ r∈T, ¬demand (Shore.page A x.val) c r ∧
      ((∀ j≤x.val, Migrate.Same A x.val j → ¬demand (Shore.page A j) c r) ∨
       (∀ j≥x.val, Migrate.Same A x.val j → ¬demand (Shore.page A j) c r) ∨
        ∃ u v, ∀ j, Migrate.Same A x.val j → Migrate.Matches A x.val j u v →
          ¬demand (Shore.page A j) c r) := by
  by_cases coded : ∃ C : RawCircuit, c=C.encode
  · obtain ⟨C,rfl⟩ := coded
    obtain ⟨r,hit,miss,wherever⟩ := Migrate.refusal A core fee
    have failAt (j : ℕ) : ¬Migrate.On A j C r → ¬demand (Shore.page A j) C.encode r :=
      mt (Migrate.demand_iff A j C r).mp
    refine ⟨r,hit,failAt _ miss,?_⟩
    rcases wherever with low|high|⟨u,v,pair⟩
    · exact .inl (fun j l same => failAt j (low j l same))
    · exact .inr (.inl (fun j l same => failAt j (high j l same)))
    exact .inr (.inr ⟨u,v,fun j same eq => failAt j (pair j same eq)⟩)
  obtain ⟨r,hit,_,every⟩ := uncoded (x:=x) big core coded
  exact ⟨r,hit,every _ rfl,.inl (fun j _ => every j)⟩

end
end CoastlineQ.Own.Cube.Quarter
#print axioms CoastlineQ.Own.Cube.Quarter.ready
#print axioms CoastlineQ.Own.Cube.Quarter.refusal
#print axioms CoastlineQ.Own.Cube.Quarter.Donors.other_pages
