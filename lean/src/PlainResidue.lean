import PlainWire

/-! What remains on the ordinary ring? The direct prefix still has an
actual witness at the unique address that lost the other lane. Measure
the two lanes separately, before erasing multiplicity with OR. -/
namespace BarrierRoundTrip.Plain
open Complexity LivePairs SecondExchange
open Stars (W vertex edge live)
open Thread (ports allowed Built)
open Weave.OddCube (Corner Filling Odd)
open scoped Classical
noncomputable section

def firstRoute (y a : W) (i : Corner) (w : W) :=
  vertex y a ∧ Cut.tag (Static.main a (e i) (e i))=false ∧
    Follow.Ext (cell (Static.base y) (Static.main a) (e i) (e i)) w

def spare (y a : W) := (∀ i, firstRoute y a i (Pinned.easy++a)) ∧
  (∀ i j w, ¬routed y a i j w)

theorem present {y a : W} (b : Shores.linked y) (v : vertex y a) (i : Corner) :
    firstRoute y a i (Pinned.easy++a) :=
  ⟨v,(b _ v).2.2.1.2.1 i,(b _ v).1.2.2 (e i)⟩

theorem spare_iff {y : W} (b : Shores.linked y) (a : W) :
    spare y a ↔ Shores.hole y a := by
  constructor
  · rintro ⟨cert,none⟩
    exact ⟨(cert Weave.OddCube.origin).1,fun ⟨w,e⟩ =>
      none Weave.OddCube.origin Weave.OddCube.origin w
        ((literal b _ _ _ _).mpr ⟨rfl,e⟩)⟩
  · rintro ⟨v,no⟩
    exact ⟨present b v,fun i j w q => no ⟨w,((literal b _ _ _ _).mp q).2⟩⟩

theorem exactly_one {x y : W} (b : Built x y) : ∃! a, spare y a := by
  simp_rw [spare_iff b.1]
  exact Thread.unique b

/-- A readout of the two already straightened routes. Neither route
uses a reflected endpoint. XOR here compares them; it does not redefine
the original existential transport. -/
def residue (y a : W) (r : Filling) : Filling :=
  if vertex y a then
    (fun i => same y a K15Code.f r i ^^ series y a K15Code.f r i)
  else Cut.blank

theorem spike {x y h : W} (b : Built x y) (u : Shores.hole y h) (a : W) (r : Filling) :
    residue y a r = if a=h then r else Cut.blank := by
  by_cases v : vertex y a
  · rw [residue,ite_eq_left v]
    obtain ⟨s,_,t⟩ := modes b.1 v odd_k15 r
    have e : ¬live y a ↔ a=h := (and_iff_right v).symm.trans (Thread.singleton b u a)
    by_cases hit : a=h
    · rw [ite_eq_left hit]
      funext i
      rw [s,t,ite_eq_right (e.mpr hit)]
      exact Bool.xor_false _
    · rw [ite_eq_right hit]
      funext i
      rw [s,t,ite_eq_left (not_not.mp (mt e.mp hit))]
      exact Bool.xor_self _
  · have ne : a ≠ h := fun e => v (e.symm ▸ u.1)
    rw [residue,ite_eq_right v,ite_eq_right ne]

theorem projection {x y : W} (b : Built x y) (a : W) (r : Filling) :
    residue y a (residue y a r) = residue y a r := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  rw [spike b u,spike b u]
  split <;> rfl

/-- The original K15 scalar itself, not an inserted indicator. -/
def weight (y a : W) : ℕ := (Static.value (Static.base y) a).toNat

theorem numeric {x y h : W} (b : Built x y) (u : Shores.hole y h)
    {a : W} (q : a ∈ ports x) :
    weight y a = if a=h then 1 else 0 := by
  have v := (b.2.1 _).mpr (allowed.mp q)
  have e := ((b.1 a v).2.2.2).trans ((and_iff_right v).symm.trans (Thread.singleton b u a))
  by_cases eq : a=h
  · rw [weight,e.mpr eq,ite_eq_left eq];rfl
  · rw [ite_eq_right eq,weight]
    have ne := mt e.mp eq
    have tracks := (b.1 _ v).2.2.1
    have l : live y a :=
      not_not.mp (mt ((b.1 _ v).2.2.2).mpr ne)
    let G := fun i j : Corner => decide (j=i ∨ j=Cut.mate i)
    have rows : truthRow (Static.base y) (Static.main a) = G := by
      funext i j
      exact decide_eq_decide.mpr ((tracks.1 i j).trans (by simp [l]))
    have twice (u v : Bool) : G (u,v,true) = G (u,v,false) := by
      funext ⟨c,d,t⟩
      apply decide_eq_decide.mpr
      cases u <;> cases v <;> cases c <;> cases d <;> cases t <;> decide
    unfold Static.value
    rw [rows]
    simp only [total,Weave.SharedFaces.all8,List.foldr_cons,List.foldr_nil,twice,
      ← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
    rfl

theorem unit {x y : W} (b : Built x y) :
    (∑ a ∈ ports x, weight y a) = 1 := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  have p := allowed.mpr ((b.2.1 _).mp u.1)
  calc
    _ = ∑ a ∈ ports x, if a=h then 1 else 0 :=
      Finset.sum_congr rfl fun _ q => numeric b u q
    _ = 1 := by simp [p]

end
end BarrierRoundTrip.Plain
#print axioms BarrierRoundTrip.Plain.exactly_one
#print axioms BarrierRoundTrip.Plain.spike
#print axioms BarrierRoundTrip.Plain.projection
#print axioms BarrierRoundTrip.Plain.unit
