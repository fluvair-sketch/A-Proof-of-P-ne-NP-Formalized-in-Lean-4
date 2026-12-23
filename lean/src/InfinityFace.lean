import DefectStream

/-! # Topological break at the face of infinite time

We use the complete joint profile on (query,witness). A point belongs
to a time face iff it is in every tail closure of the indicated bit.
The intersection of the two faces is exactly the whole legal fiber over
H. A cofinal raw menu sequence need not increase by inclusion.
-/
namespace InfinityFace
open CheckedMenu OneStream LivePairs OnePoint NoRepair WholeFiber TimeLimit Filter Topology
open scoped Classical
noncomputable section

def facet (M : Menus) (D : Set Query) (b : Bool) (z y : Point) :=
  ∀ n, (z,y) ∈ closure (chart '' {r : Row | r ∈ valid D ∧
    ∃ t ≥ n, (r.1 ∈ hit M t ↔ b=true)})

variable {M : Menus} {D : Set Query} {z y : Point}

theorem genuine {b : Bool} (h : facet M D b z y) : y ∈ fiber D z :=
  closure_mono (Set.image_mono (fun _ e => e.1)) (h 0)

theorem yes_face (c : cofinal M) : facet M D true z y ↔ y ∈ fiber D z := by
  refine ⟨genuine,fun sheet n => ?_⟩
  apply closure_mono _ sheet;apply Set.image_mono
  intro r validR
  obtain ⟨t,ge,ok⟩ := ((eventually_ge_atTop n).and (real c r.1)).exists
  exact ⟨validR,t,ge,iff_of_true (ok.mpr ⟨_,validR.2⟩) rfl⟩

theorem no_face (c : cofinal M) : facet M D false z y ↔ hard D z ∧ y ∈ fiber D z := by
  rw [← exact_fiber];constructor
  · intro face s
    obtain ⟨n,dominates⟩ := c s
    apply closure_mono _ (face n);apply Set.image_mono
    rintro r ⟨hr,t,late,b⟩
    have fails : miss (M t) r.1 := not_not.mp (mt b.mp Bool.false_ne_true)
    exact ⟨hr.1,fun x => (EightWitness.operational _ _ _ _).mpr ⟨dominates _ late _ fails,hr.2⟩⟩
  · intro p n
    apply closure_mono _ (p (M n));apply Set.image_mono
    intro r h
    obtain ⟨m,w⟩ := (EightWitness.operational _ _ _ _).mp (h.2 SelfClock.zero)
    exact ⟨⟨h.1,w⟩,n,le_rfl,iff_of_false (fun e => e m) Bool.false_ne_true⟩

/-- This compares the two different limits at the exact same legal lift. -/
theorem equals_stream {E : Events} (fair : Fair D M E) (z y : Point) :
    (facet M D false z y ∧ facet M D true z y) ↔ accum E z y := by
  rw [no_face fair.paid,yes_face fair.paid,all_at_once fair];exact and_iff_left_of_imp And.right

/-- A single actual row in each window will be a hit permanently late.
For *every* stage there also is a missed row in that identical window. -/
theorem coexist (c : cofinal M) (h : hard D z) (validY : y ∈ fiber D z)
    {W : Set (Point × Point)} (op : IsOpen W) (atZ : (z,y) ∈ W) :
    (∃ r ∈ valid D, chart r ∈ W ∧ ∀ᶠ t in atTop, r.1 ∈ hit M t) ∧
    ∀ t, ∃ r ∈ valid D, chart r ∈ W ∧ r.1 ∉ hit M t := by
  constructor
  · obtain ⟨_,inside,r,e,rfl⟩ := mem_closure_iff.mp validY _ op atZ
    exact ⟨r,e,inside,(real c r.1).mono fun _ eventual => eventual.mpr ⟨_,e.2⟩⟩
  · intro t
    obtain ⟨_,inside,r,e,rfl⟩ := mem_closure_iff.mp (all_lifts h validY (M t)) _ op atZ
    obtain ⟨m,w⟩ := (EightWitness.operational _ _ _ _).mp (e.2 SelfClock.zero)
    exact ⟨r,⟨e.1,w⟩,inside,fun ok => ok m⟩

/-- No local equicontinuity assumption has been inserted. -/
theorem contrast (c : cofinal M) (h : hard D z) (validY : y ∈ fiber D z)
    {W : Set (Point × Point)} (op : IsOpen W) (atZ : (z,y) ∈ W) :
    ∀ᶠ t in atTop, ∀ b : Bool, ∃ r ∈ valid D, chart r ∈ W ∧ (r.1 ∈ hit M t ↔ b=true) := by
  obtain ⟨⟨r,vr,here,late⟩,zero⟩ := coexist c h validY op atZ
  refine late.mono fun t ok b => ?_
  cases b with
  | false =>
    obtain ⟨s,vs,there,e⟩ := zero t
    exact ⟨s,vs,there,iff_of_false e Bool.false_ne_true⟩
  | true => exact ⟨r,vr,here,iff_of_true ok rfl⟩
end
end InfinityFace
