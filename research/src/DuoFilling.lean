import DuoInput

/-! For the one-literal alternative first decrease Y to zero.
The remaining square, including its interior, then contracts.
All coordinates outside the active triple are accounted for. -/
namespace KnotRoundTrip.Next.Shore.Duo
open Complexity Complexity.SAT BarrierRoundTrip
open Chambers.Geo (Space cube unit corner line along)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {d e : Bool} {a : TotalAssignment} {s z : Bits} {p q : Space}

open Chambers.Geo (between finite_support)
abbrev filled := cube (form false)
def down (p : Space) : Space := fun i => if i=1 then 0 else p i
theorem down_c : Continuous down := by
  apply continuous_pi
  intro i
  by_cases h : i=1
  · simp only [down,ite_eq_left h];exact continuous_const
  simp only [down,ite_eq_right h];exact continuous_apply _
theorem bound (u : unit p) : unit (down p) := by
  intro i;unfold down;split
  · exact ⟨le_rfl,zero_le_one⟩
  exact u _
theorem square (u : unit p) (h : p 1=0)
    (l : ∀ i≥Chambers.width (form false),p i=0) : p∈filled := by
  refine ⟨u,fun a t => ⟨fun i k => (t i).1 (l i k),?_⟩⟩
  apply (truth _ _).mpr
  simp [clause,(t 1).1 h]
theorem push (u : p∈filled) (t : I) : line p (down p) t∈filled := by
  obtain ⟨v,m⟩ := along u.1 (bound u.1) t
  let q := line p (down p) t
  have e (i : ℕ) (h : i≠1) : q i=p i := m _ (by rw [down,ite_eq_right h])
  have l (i) (k : Chambers.width (form false)≤ i) : q i=0 := by
    have h : 41≤ i := k
    exact (e i (by omega)).trans (finite_support u i k)
  refine ⟨v,fun a c => ⟨fun i k => (c i).1 (l i k),?_⟩⟩
  apply (truth _ _).mpr
  change a 1=true → a 0=a 2
  intro s
  have start : p 1≠0 := fun k => Bool.false_ne_true
    (((c 1).1 ((m _ (by simp [down,k])).trans k)).symm.trans s)
  have d : corner p a := by
    intro i
    by_cases r : i=1
    · subst i
      exact ⟨fun z => (start z).elim,fun _ => s⟩
    rw [←e i r];exact c i
  have f : a 1=true → a 0=a 2 := (truth false a).mp (u.2 _ d).2
  exact f s
theorem base : (0:Space)∈filled := square (fun _ => ⟨le_rfl,zero_le_one⟩) rfl (fun _ _ => rfl)
theorem flat (u : p∈filled) (t : I) : line (down p) 0 t∈filled := by
  obtain ⟨v,g⟩ := along (bound u.1) base.1 t
  refine square v ((g 1 (by simp [down])).trans (by simp [down])) ?_
  intro i l
  have h : 41≤ i := l
  have z : down p i=0 := by rw [down,ite_eq_right (by omega)];exact finite_support u i l
  exact (g i z).trans z

theorem contracts : ContractibleSpace ↥filled := by
  let f := fun p : ↥filled => down p.val
  have a : Continuous (fun t : I×↥filled => t.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have l : Seam.travel filled Subtype.val f := by
    exact ⟨fun t => line t.2.val (f t.2) t.1,Flags.line_c a (down_c.comp a) continuous_fst,
      fun t => push t.2.2 t.1,fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩
  apply Seam.contracts (a:=⟨0,base⟩)
  exact l.trans ⟨fun t => line (f t.2) 0 t.1,
    Flags.line_c (down_c.comp a) continuous_const continuous_fst,fun t => flat t.2.2 t.1,
    fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩

end
end KnotRoundTrip.Next.Shore.Duo
