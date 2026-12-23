import MeshFast

/-! For every public YES board the original single-variable
expansion is actually convex in the cubical realization. On the
marked subfamily the whole unpinned B space is contractible. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers.Geo (cube Space corner)
open Flags (Graph text formula top)
open scoped ContinuousMap
variable {G : Graph} {w z v : W}

open Chambers.Geo (line between)
open Elevator.Middle (expand)
open unitInterval
variable {p q s : Space} {a : TotalAssignment}

theorem inherit_bit (l : between p q s) (h : corner s a) (i : ℕ) :
    (∃ b, corner p b ∧ a i=b i) ∨ (∃ b, corner q b ∧ a i=b i) := by
  have pos (x : Space) (e : x i≠0) : ∃ b, corner x b ∧ true=b i :=
    ⟨_,Flags.corner_of x (fun _ => True),by simp [Flags.co,e]⟩
  have neg (x : Space) (e : x i≠1) : ∃ b, corner x b ∧ false=b i :=
    ⟨_,Flags.corner_of x (fun _ => False),by simp [Flags.co,e]⟩
  cases t : a i
  · by_cases e : p i=1
    · exact .inr (neg q fun v => Bool.false_ne_true (t.symm.trans ((h i).2
        ((l i (e.trans v.symm)).trans e))))
    exact .inl (neg p e)
  by_cases e : p i=0
  · exact .inr (pos q fun v => Bool.false_ne_true (((h i).1
      ((l i (e.trans v.symm)).trans e)).symm.trans t))
  exact .inl (pos p e)

theorem segment (u : p∈cube (expand z)) (v : q∈cube (expand z)) (t : I) :
    line p q t∈cube (expand z) := by
  obtain ⟨o,b⟩ := Chambers.Geo.along u.1 v.1 t
  refine ⟨o,fun a h => ⟨fun i k => ?_,?_⟩⟩
  · have m := Chambers.Geo.finite_support u i k
    exact (h i).1 ((b _ (m.trans (Chambers.Geo.finite_support v _ k).symm)).trans m)
  rw [CNF.evalTotal,List.all_eq_true]
  intro c r
  obtain ⟨j,g⟩ := Chambers.column z c r
  have works (x : Space) (l : x∈cube (expand z)) (d : ∃ w, corner x w ∧ a j=w j) :
      Clause.evalTotal a c=true := by
    obtain ⟨w,e,y⟩ := d
    have k := (l.2 _ e).2
    rw [CNF.evalTotal,List.all_eq_true] at k
    exact (Clause.evalTotal_eq_of_agree_internal c
      (fun t q => by rw [g t q];exact y)).trans (k _ r)
  exact (inherit_bit b h j).elim (works _ u) (works _ v)

theorem original_contract (t : Elevator.Middle.asks z) :
    ContractibleSpace ↥(cube (expand z)) := by
  obtain ⟨p,v,_⟩ := (Chambers.base_answer z).mpr t
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨p,v⟩,Flags.sweep (fun s => line s.2.val p s.1)
    (Flags.line_c (continuous_subtype_val.comp continuous_snd) continuous_const continuous_fst)
    (fun x => segment x.2.2 v _) (fun _ => _root_.Path.source _) (fun _ => _root_.Path.target _)⟩

theorem unpinned (G : Graph) (w : W) :
    ContractibleSpace ↥(cube (formula G true (board w))) := by
  let z := board w
  let X := ↥(cube (formula G true z))
  let j : X → Flags.Region G true w := fun x => ⟨x.1,x.2,fun h => (Bool.false_ne_true h.symm).elim⟩
  have a : Continuous j := continuous_subtype_val.subtype_mk _
  let F : C(X,X) := ⟨fun p => ⟨Flags.anchor (j p),
      (Flags.section_low G true (Flags.projection p.2)).1⟩,
    (Flags.put_c a continuous_const).subtype_mk _⟩
  obtain ⟨H,c,s,v,r⟩ := Flags.deformation G true w
  have left : (ContinuousMap.id X).Homotopic F :=
    Flags.sweep (fun x => H (x.1,j x.2))
      (c.comp (continuous_fst.prodMk (a.comp continuous_snd)))
      (fun x => (r _ _).1.1) (fun x => s _) (fun x => v _)
  let m : X := ⟨_,(Flags.section_low G true (Flags.zero_base w)).1⟩
  have b : Continuous (fun x : I×X => Spot.proj z x.2.val) :=
    (Spot.continuous_maps z).1.comp (continuous_subtype_val.comp continuous_snd)
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨m,left.trans (Flags.sweep
    (fun x => Flags.insertAt G true z (line (Spot.proj z x.2.val) 0 x.1) (Flags.base,0))
    (Flags.c_insert _ _ _ continuous_const (Flags.line_c b continuous_const continuous_fst))
    (fun x => (Flags.section_low G true (segment (Flags.projection x.2.2)
      (Flags.zero_base w) x.1)).1) ?_ ?_)⟩
  · intro x;rw [_root_.Path.source];rfl
  intro x;rw [_root_.Path.target];rfl

end
end KnotRoundTrip.Next.Subdivision
