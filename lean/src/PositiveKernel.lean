import PositiveBalance

/-! Use the ORIGINAL K15 test on four named ports of a single
compiled 3-CNF. Its output bit is 1 at an absent INTERNAL tag.
The XOR of the four bits isolates a positive external address.
A comparison on the very same board with uniform tags returns 0. -/
namespace BarrierRoundTrip.Positive
open Complexity
open Thread (best ports allowed)
open Stars (W vertex live edge)
open Shores (span)
open scoped Classical
noncomputable section

def light (y a : W) (d s t : Bool) :=
  decide (Static.value (Static.base y) (port d s t a)=1)

def parity (y a : W) (d : Bool) :=
  (light y a d false false ^^ light y a d false true) ^^
  (light y a d true false ^^ light y a d true true)

variable {x y h a : W}

theorem lit (b : compiled x y) (p : a ∈ ports x) (d s t : Bool) :
    light y a d s t=true ↔ ¬live y (port d s t a) := by
  rw [light,decide_eq_true_iff];exact (b.1 _ (port_ok b p d s t)).2.2.2

theorem actual (b : compiled x y) (top : best x h) (p : a ∈ ports x) (d s t : Bool) :
    light y a d s t = (decide (h<a) || (decide (a=h) && (d && s && t))) := by
  apply Bool.eq_iff_iff.mpr
  rw [lit b p,formula b top p]
  rcases lt_trichotomy a h with lo|eq|hi
  · simp [lo.le,lo.ne,not_lt_of_ge lo.le]
  · subst a;simp [and_assoc]
  · simp [hi.not_ge,hi]

theorem kernel (b : compiled x y) (top : best x h) (p : a ∈ ports x) (d : Bool) :
    parity y a d=(d && decide (a=h)) := by
  simp only [parity,actual b top p]
  by_cases eq : a=h
  · subst a;cases d <;> simp
  · cases d <;> simp [eq]

theorem unpaired (b : compiled x y) (top : best x h) :
    (light y h true false false,light y h true false true,
      light y h true true false,light y h true true true) = (false,false,false,true) ∧
    parity y h true=true ∧ parity y h false=false ∧
    (∀ d s, ∃ t w, edge y (port d s t h) w) ∧
    ∀ s b, (∃ t, admits true x h s t b) ↔ (∃ t, admits false x h s t b) := by
  have p := allowed.mpr top.1.1
  refine ⟨?_,?_,?_,fun d s => ⟨false,(common_extension b top).1 d s⟩,
    fun s w => (external _ _ _ _ _).trans (external _ _ _ _ _).symm⟩
  · simp [actual b top p]
  · simp [kernel b top p]
  · simp [kernel b top p]

/-- All clock and existential results refer to the same h as in
the older construction. The two encoders can give different formulas.
Within the new comparison both modes use literally one formula y. -/
theorem boundary (b : compiled x y) (p : a ∈ ports x) :
    (parity y a true=true ↔ Boundary.globalChange x Boundary.all a) ∧
    (parity y a true=true → yes x a) ∧
    (parity y a false=false) := by
  obtain ⟨h,m,_⟩ := Thread.max_unique x
  rw [kernel b m p,kernel b m p,Boundary.after m]
  simp only [Bool.true_and,Bool.false_and,decide_eq_true_eq]
  exact ⟨trivial,fun e => e.symm ▸ (terminal m).1,trivial⟩

theorem old_signal {y₀ : W} (oldForm : Thread.Built x y₀) (b : compiled x y)
    (p : a ∈ ports x) :
    (parity y a true=true ↔ Static.value (Static.base y₀) a=1) ∧
    (parity y a true=true → ∃ w, edge y (port true false true a) w) := by
  obtain ⟨h,u,_⟩ := Thread.unique oldForm
  have top := (Thread.missing oldForm _).mp u
  have v := (oldForm.2.1 _).mpr (allowed.mp p)
  have q : parity y a true=true ↔ a=h := by
    rw [kernel b top p,Bool.true_and,decide_eq_true_iff]
  rw [q,(oldForm.1 _ v).2.2.2]
  exact ⟨(Thread.singleton oldForm u a).symm.trans (and_iff_right v),
    fun e => e.symm ▸ (show live y (port true false true h) from
      (formula b top (allowed.mpr top.1.1) _ _ _).mpr ⟨le_rfl,by simp⟩)⟩

def detected (g : W → W) : Language := {z |
    let x := pairFst z
    let a := pairSnd z
    a ∈ ports x ∧ parity (g x) a true=true}

theorem exact_language {g : W → W} (b : ∀ x, compiled x (g x)) :
    detected g = Boundary.peak := by
  ext z
  let x := pairFst z
  let a := pairSnd z
  change a ∈ ports x ∧ parity (g x) a true=true ↔ best x a
  constructor
  · rintro ⟨p,e⟩
    exact (Boundary.interchanges _ _).2.1.mp (((boundary (b x) p).1).mp e)
  · intro m
    have p := allowed.mpr m.1.1
    exact ⟨p,((boundary (b x) p).1).mpr ((Boundary.interchanges _ _).2.1.mpr m)⟩

theorem hard_to_mark {g : W → W} (b : ∀ x, compiled x (g x)) :
    coNPComplete (detected g) := by
  rw [exact_language b];exact Boundary.co_complete

end
end BarrierRoundTrip.Positive
#print axioms BarrierRoundTrip.Positive.kernel
#print axioms BarrierRoundTrip.Positive.unpaired
#print axioms BarrierRoundTrip.Positive.boundary
#print axioms BarrierRoundTrip.Positive.old_signal
#print axioms BarrierRoundTrip.Positive.hard_to_mark
