import OrderClosed

/-! A solid box in the fixed, marked B presentation. The two extra
coordinates can be chosen among the variables actually used to
distinguish the ten measured tickets. No new variables, input,
certificate space, presentation, or polynomial-time assumption. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

abbrev Z (w : W) := Free.board w
def axis (w : W) (i : ℕ) :=
  3 < i ∧ (i < cut (Z w) ∨ i=spare (Z w))

def block (w : W) (p : Space) :=
  Chambers.Geo.unit p ∧ p 0=1 ∧ p 1=1 ∧ p 3=0 ∧
  ∀ i, cut (Z w) ≤ i → i≠spare (Z w) → p i=0

variable {w : W} {p : Space}
theorem room_spare (w : W) : spare (Z w)<width (print true (Z w)) := by
  rw [←capacity]; exact (space _).2

theorem axis0 (w : W) : axis w (site (Z w) 0) :=
  ⟨position _ _,.inl (used (w:=w) (i:=0) (by omega)).2.1⟩

theorem larger (w : W) : 3<cut (Z w) :=
  (position _ _).trans (used (w:=w) (i:=0) (by omega)).2.1

theorem listed_axes (h : 1≤w.length) :
    let z := Z w
    axis w (site z 0) ∧ axis w (site z 1) ∧ axis w (spare z) ∧
    site z 0≠site z 1 ∧ spare z≠site z 1 ∧
    occurs (print true z) 2 ∧ occurs (print true z) (site z 0) ∧
    occurs (print true z) (site z 1) := by
  let z := Z w
  have s := used (w:=w) (i:=1) (by omega)
  have t : site z 1 < cut z := s.2.1
  have n : site z 0≠site z 1 := by unfold site;omega
  have m : cut z ≤ spare z := Nat.le_add_right _ _
  refine ⟨axis0 _,⟨s.1,.inl t⟩,⟨(larger w).trans_le m,.inr rfl⟩,n,
    (t.trans_le m).ne',?_,(used (w:=w) (i:=0) (by omega)).2.2 _,s.2.2 _⟩
  refine ⟨[Lit.pos 2,Lit.negVar 2,Lit.negVar 2],List.mem_append_left _ ?_,
    List.mem_cons_self⟩
  simp [front]

theorem corner_ok {a : TotalAssignment} (b : block w p) (v : Chambers.Geo.corner p a) :
    Chambers.vertex (print true (Z w)) a := by
  let z := Z w
  have bound : spare z < width (print true z) := room_spare _
  have quiet (i) (h : cut z ≤ i) (e : i≠spare z) : a i=false :=
    (v i).1 (b.2.2.2.2 _ h e)
  have low (i) (h : i<n z) : a (i+cut z)=false :=
    quiet _ (Nat.le_add_left _ _) (by unfold spare;omega)
  have vis : project z a=zero := by
    funext i
    by_cases k : i<n z
    · rw [visible _ _ _ k];exact low i k
    simp [project,Chambers.trim,k,zero]
  have high : CNF.evalTotal (TapeCuts.skip 2 a) (NameSwap.pivot (data z))=true := by
    rw [show data z=Free.code w from Free.public_data _]
    exact Free.good _ ((v 3).1 b.2.2.2.1)
  have blank : CNF.evalTotal (TapeCuts.skip (cut z) a) (Elevator.Middle.expand z)=true := by
    refine Eq.trans ?_ (NameSwap.blank (Free.code w))
    apply CNF.evalTotal_eq_of_agree_internal
    intro c m e t
    have l := ((Clause.var_le_maxVar t).trans (CNF.clause_maxVar_le_maxVar m)).trans
      (CNF.maxVar_le_encode_length _)
    exact low _ (by unfold n width;omega)
  refine ⟨fun i h => ?_,?_⟩
  · have u : cut z≤spare z := Nat.le_add_right _ _
    exact quiet i (u.trans (bound.le.trans h)) (bound.trans_le h).ne'
  rw [eval,rest,Pinned.eval_append,Pinned.eval_append,Bool.and_eq_true,Bool.and_eq_true,
    test,TapeCuts.eval_shift,TapeCuts.eval_shift]
  exact ⟨⟨(v 1).2 b.2.2.1,(v 0).2 b.2.1⟩,⟨high,blank⟩,fun _ => vis⟩

theorem inside (b : block w p) : p∈after true (Z w) 0 := by
  refine ⟨⟨b.1,fun _ v => corner_ok b v⟩,?_⟩
  funext i
  rw [proj];split
  · exact b.2.2.2.2 _ (Nat.le_add_left _ _) (by unfold spare;omega)
  rfl

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
