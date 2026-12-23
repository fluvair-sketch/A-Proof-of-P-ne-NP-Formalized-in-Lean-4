import SeamInsert

/-! The actual projected board admits every allowed state. Use
zero as the base point in the unrestricted whole-space comparison,
and the indicated point in the fiber comparison. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

variable {a : Data} {b : Bool}

theorem pin (v : valid G d y a) (m : y∈cube (Elevator.Middle.expand (board w))) :
    Flags.oldOK true (board w) (assemble G (board w) y a) := by
  let z := board w
  have h := (far G z).1
  have s : proj z (assemble G z y a)=y := base_eq m _ _
  apply Flags.follows w
  · have l (i : ℕ) (p : i≤1) : assemble G z y a i=insertAt G true z y a.1 i :=
      before (by omega)
    exact ⟨l 1 le_rfl,l 0 (by decide),fun p => (Bool.false_ne_true p.symm).elim⟩
  · rw [Flags.closed,s,assemble,before (by omega : 2<post G z),(Flags.front _ _ _ _ _).2.2]
    exact v.2.2.2.2
  · rwa [s]
  rw [assemble,before h];exact Flags.fixed_insert _ _ _ _ _

theorem lift (v : valid G d y a) (m : admissible w b y) :
    assemble G (board w) y a∈sector G d w b y := by
  have q := stamps v m.1
  exact ⟨(corner_data _ _ _ _).mpr ⟨q.1,q.2.1,pin v m.1,q.2.2,
    by rw [stored v.1];exact v.2.2.2.1⟩,fun _ => base_eq m.1 _ _⟩

theorem clear_read (G : Graph) (z : W) (p : Space) :
    readout G z (Flags.clear p)=readout G z p := by
  have e := (far G z).1
  rw [readout,readout,Flags.fields_same,Flags.off _ e.ne',
    Flags.off _ (by unfold endAt;omega : endAt G z≠3)]

theorem first (v : p∈sector G d w b y) (t : I) :
    Chambers.Geo.line p (Flags.clear p) t∈sector G d w b y := by
  have u := clean v
  obtain ⟨a,e⟩ := Chambers.Geo.along v.1.1 u.1.1 t
  exact ⟨Spot.convex_edge v.1 u.1 (j:=3) (fun _ r => (Flags.off _ r).symm) e a,
    fun l => (Flags.between_projection e (Flags.clear_image w p).symm).trans (v.2 l)⟩

theorem mapped (z : W) (p q : Space) (t : I) :
    proj z (Chambers.Geo.line p q t) =
      Chambers.Geo.line (proj z p) (proj z q) t := by
  funext i
  change _=Flags.blend t (proj z p i) (proj z q i)
  by_cases h : i<Spot.n z
  · simp only [proj,ite_eq_left h];rfl
  simp only [proj,ite_eq_right h,Flags.blend_fixed]

theorem hold (v : p∈sector G d w b y) (u : q∈sector G d w b y)
    (e : readout G (board w) p=readout G (board w) q)
    (p3 : p 3=0) (q3 : q 3=0) (t : I) :
    Chambers.Geo.line p q t∈sector G d w b y := by
  let z := board w
  let r := Chambers.Geo.line p q t
  obtain ⟨a,m⟩ := Chambers.Geo.along v.1.1 u.1.1 t
  have b1 := (corner_data _ _ _ _).mp v.1
  have b2 := (corner_data _ _ _ _).mp u.1
  have h := Flags.chosen b1.2.2.1
  have k := Flags.chosen b2.2.2.1
  have old : Flags.read G z r=Flags.read G z p :=
    Flags.between_reads m (congrArg Prod.fst e)
  have f : readout G z r=readout G z p :=
    Prod.ext old (Prod.ext (m _ (congrArg (fun a : Data => a.2.1) e))
      (m _ (congrArg (fun a : Data => a.2.2) e)))
  have eq : p 2=q 2 := (toggle G z p).symm.trans ((congrArg g e).trans (toggle _ _ _))
  have flags : Flags.pins true r :=
    ⟨(m _ (h.1.1.trans k.1.1.symm)).trans h.1.1,
      (m 0 ((show p 0=1 from h.1.2.1).trans (show (1:ℝ)=q 0 from k.1.2.1.symm))).trans h.1.2.1,
      fun d => (Bool.false_ne_true d.symm).elim⟩
  have zero : Flags.closed z r := by
    by_cases n : p 2=0
    · exact .inl ((m _ eq).trans n)
    have l := h.2.resolve_left n
    have j := k.2.resolve_left (fun a => n (eq.trans a))
    exact .inr ((Flags.between_projection m (l.trans j.symm)).trans l)
  have c : proj z r∈cube (Elevator.Middle.expand z) := by
    rw [show proj z r=_ from mapped z p q t]
    exact Subdivision.segment (base_ok v.1) (base_ok u.1) _
  refine ⟨(corner_data _ _ _ _).mpr ⟨a,fun i l =>
    (m _ ((b1.2.1 i l).trans (b2.2.1 i l).symm)).trans (b1.2.1 i l),
    Flags.follows w flags zero c ((m _ (p3.trans q3.symm)).trans p3),⟨?_,?_⟩,
    f.symm ▸ b1.2.2.2.2⟩,
    fun l => (Flags.between_projection m ((v.2 l).trans (u.2 l).symm)).trans (v.2 l)⟩
  · exact (m _ (b1.2.2.2.1.1.trans b2.2.2.2.1.1.symm)).trans b1.2.2.2.1.1
  exact old.symm ▸ b1.2.2.2.1.2

end
end KnotRoundTrip.Next.Seam
