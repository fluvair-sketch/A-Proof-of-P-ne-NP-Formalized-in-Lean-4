import SensitivityMeasure

/-! Exact representatives and a retraction for all tickets.
The map keeps the unrelated positions. On the beta-zero layer
choose the component named by the raw X0 bit. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Finset
variable {S T : Finset ℕ}

def evenSet (n : ℕ) := (range (3*n)).image fun j => F n (2*j)
def fill (n : ℕ) (b : Bool) (a : TotalAssignment) (i : ℕ) :=
  if i=N n then false
  else if i=B n then true
  else if i∈dataSet n then b
  else if i∈firstSet n then (if i∈evenSet n then !b else b)
  else if i∈lastSet n then false else a i

theorem orderG (e : 0<n) (h : i≤2*n) : X n i<G n k := by
  have f := later e (j:=k) h
  rw [floc] at f;rw [gloc];omega

theorem old (e : 0<n) (q : i<X n 0) (f : i≠N n) (g : i≠B n) :
    fill n b a i=a i := by
  have u : i∉dataSet n := by
    intro v;obtain ⟨j,h,rfl⟩ := mem_image.mp v
    rw [xloc,xloc] at q;omega
  have v : i∉firstSet n := by
    intro v;obtain ⟨j,h,rfl⟩ := mem_image.mp v
    exact (later e (j:=j) (Nat.zero_le _)).not_gt q
  have w : i∉lastSet n := by
    intro v;obtain ⟨j,h,rfl⟩ := mem_image.mp v
    exact (orderG e (k:=j) (Nat.zero_le _)).not_gt q
  simp only [fill,ite_eq_right f,ite_eq_right g,ite_eq_right u,ite_eq_right v,ite_eq_right w]

theorem data (l : i≤2*n) : fill n b a (X n i)=b := by
  have k : X n i∈dataSet n := mem_image.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le l),rfl⟩
  rw [fill,ite_eq_right (by rw [xloc];omega),ite_eq_right (by rw [xloc,B];omega),ite_eq_left k]

theorem first_even (l : i<6*n) : F n i∈evenSet n ↔ i%2=0 := by
  constructor
  · intro v
    obtain ⟨j,h,e⟩ := mem_image.mp v
    rw [floc,floc] at e
    omega
  intro h
  exact mem_image.mpr ⟨i/2,mem_range.mpr (by omega),by rw [show 2*(i/2)=i by omega]⟩

theorem first (e : 0<n) (l : i<6*n) : fill n b a (F n i)=need b i := by
  have k : F n i∈firstSet n := mem_image.mpr ⟨i,mem_range.mpr l,rfl⟩
  have g : F n i∉dataSet n := by
    intro v
    obtain ⟨j,h,y⟩ := mem_image.mp v
    exact (later e (j:=i) (Nat.le_of_lt_succ (mem_range.mp h))).ne y
  rw [fill,ite_eq_right (by rw [floc];omega),ite_eq_right (by rw [floc,B,offset e];omega),
    ite_eq_right g,ite_eq_left k]
  by_cases h : i%2=0 <;> cases b <;> simp [first_even l,h,need,direction]

theorem second (e : 0<n) (l : i<6*n) : fill n b a (G n i)=false := by
  have k : G n i∈lastSet n := mem_image.mpr ⟨i,mem_range.mpr l,rfl⟩
  have g : G n i∉dataSet n := by
    intro v;obtain ⟨j,h,y⟩ := mem_image.mp v
    exact (orderG e (k:=i) (Nat.le_of_lt_succ (mem_range.mp h))).ne y
  have h : G n i∉firstSet n := by
    intro v;obtain ⟨j,_,y⟩ := mem_image.mp v
    rw [gloc,floc] at y;omega
  rw [fill,ite_eq_right (by rw [gloc];omega),ite_eq_right (by rw [gloc,B,offset e];omega),
    ite_eq_right g,ite_eq_right h,ite_eq_left k]

theorem lower (e : 0<n) (g : valid n true a) (b : Bool) :
    valid n false (fill n b a) := by
  have start := (Fibre.state.mp g).1
  have mark := g.2.2
  have e₁ : ∀ j≤8, j≠5 → Single.data (page n) (fill n b a) j=Single.data (page n) a j :=
    fun j l q => old e (i:=j+1+N n) (by rw [xloc];omega) (by omega) (by rw [B];omega)
  have u : uniform n (fill n b a) :=
    fun j l => (data l).trans (data (Nat.zero_le _)).symm
  have w : lowerWires n (fill n b a) := by
    intro i l
    rw [value,data (Nat.zero_le _)]
    exact ⟨first e l,fun _ => second e l⟩
  have d := (Fibre.state.mp g).2.2.1
  obtain ⟨_,_,q,r⟩ := d
  apply accepts u w
  refine ⟨Overall.transfer start (fun i l => old e (i:=i) ?_ ?_ ?_),
    ⟨?_,?_⟩,?_,?_,?_⟩
  · change i<N n at l;rw [xloc];omega
  · exact ne_of_lt l
  · change i<N n at l;rw [B];omega
  · change fill n b a (N n)=false
    rw [fill,ite_eq_left rfl]
  · rw [Gate.marks,e₁ 7 (by decide) (by decide),e₁ 8 (by decide) (by decide),
      e₁ 3 (by decide) (by decide),e₁ 0 (by decide) (by decide),
      e₁ 1 (by decide) (by decide),e₁ 4 (by decide) (by decide)]
    exact mark
  · exact (e₁ 2 (by decide) (by decide)).trans (q rfl)
  · change fill n b a (B n)=true
    rw [fill,ite_eq_right (by rw [B];omega),ite_eq_left rfl]
  exact (e₁ 6 (by decide) (by decide)).trans
    ((Fibre.state.mp g).2.2.1.2.1 rfl)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
