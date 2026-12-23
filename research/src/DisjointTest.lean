import DisjointWire

/-! Convert the real upper-lower check with beta=0 to independent
adjacent pairs; every clause of the chain occurs in one pair. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

def src (i : ℕ) := 2*(i/3)+i%3
def dst (i : ℕ) := 2*(i/3)+(i+1)%3
def third (i : ℕ) := 2*(i/3)+(i+2)%3
def forward (i : ℕ) := decide (src i<dst i)
theorem sites (l : i<3*n) :
    src i≤2*n ∧ dst i≤2*n ∧ third i≤2*n ∧ src i≠dst i := by
  unfold src dst third
  omega

theorem two_rows (l : i<3*n) :
    (input n)[2*i]?=some (clause true (src i) (dst i) (third i)) ∧
    (input n)[2*i+1]?=some (clause false (src i) (dst i) (third i)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [step]
    by_cases e : i<3*n
    · rw [List.getElem?_append_left (by rw [order];omega),
        List.getElem?_append_left (by rw [order];omega)]
      exact ih e
    rw [List.getElem?_append_right (by rw [order];omega),
      List.getElem?_append_right (by rw [order];omega),order,
      show 2*i-6*n=2*(i-3*n) by omega,show 2*i+1-6*n=2*(i-3*n)+1 by omega]
    rcases (show i=3*n ∨ i=3*n+1 ∨ i=3*n+2 by omega) with p|p|p
    · rw [show i-3*n=0 by omega]
      simp only [src,dst,third,show i/3=n by omega,show i%3=0 by omega,
        show (i+1)%3=1 by omega,show (i+2)%3=2 by omega]
      exact ⟨rfl,rfl⟩
    · rw [show i-3*n=1 by omega]
      simp only [src,dst,third,show i/3=n by omega,show i%3=1 by omega,
        show (i+1)%3=2 by omega,show (i+2)%3=0 by omega]
      exact ⟨rfl,rfl⟩
    · rw [show i-3*n=2 by omega]
      simp only [src,dst,third,show i/3=n by omega,show i%3=2 by omega,
        show (i+1)%3=0 by omega,show (i+2)%3=1 by omega]
      exact ⟨rfl,rfl⟩

open Overall.Expand (family)
def ready (a : TotalAssignment) (n : ℕ) (x y : Lit) :=
  (a (x.var+6)=x.sign ∨ a n=true) ∧
    (a n=false ∨ a (y.var+6)=y.sign ∨ a (n+1)=true)
theorem passes (h : φ.Is3CNF) (q : a 2=false)
    (p : ∀ (i : ℕ) (x y z : Lit), φ[i]?=some [x,y,z] → ready a (k+2*i) x y) :
    CNF.evalTotal a (CNF.to3Aux k (family φ)).1=true := by
  induction φ generalizing k with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨e,v⟩ := CNF.is3CNF_cons.mp h
    obtain ⟨x,y,w,rfl⟩ := List.length_eq_three.mp e
    rw [Overall.Expand.split]
    have f : ready a k x y := p 0 _ _ _ rfl
    refine ⟨.inr ?_,?_,.inr (.inr q),ih v ?_⟩
    · simpa only [Lit.evalTotal,Lit.mapVar,beq_iff_eq] using f.1
    · simpa only [Lit.evalTotal,Lit.mapVar,beq_iff_eq] using f.2
    intro i x y z g
    rw [show k+2+2*i=k+2*(i+1) by omega]
    exact p (i+1) _ _ _ g

def wires (n : ℕ) (a : TotalAssignment) (i : ℕ) : Quad :=
  (a (F n (2*i)),a (G n (2*i)),a (F n (2*i+1)),a (G n (2*i+1)))
def admissible (n : ℕ) (a : TotalAssignment) := ∀ i<3*n,
  legal (a (X n (src i))) (a (X n (dst i))) (wires n a i)=true

theorem rows (h : admissible n u) (k : i<3*n) :
    ready (Fibre.panel (page n) u) (Fibre.base (page n)+2*(2*i))
      ⟨true,src i⟩ ⟨false,dst i⟩ ∧
    ready (Fibre.panel (page n) u) (Fibre.base (page n)+2*(2*i+1))
      ⟨false,src i⟩ ⟨true,dst i⟩ := by
  have y := h i k
  simp only [legal,wires,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',or_assoc] at y
  exact ⟨⟨y.1.1.1,y.1.1.2⟩,y.1.2,y.2⟩
theorem off (h : admissible n u) (t : u (B n)=false) : Fibre.test (page n) u := by
  unfold Fibre.test Overall.Expand.core
  have e : Overall.Expand.challenge (page n)=input n := task n
  generalize q : Overall.Expand.start (Overall.Expand.challenge (page n))=s₀
  rw [e]
  apply passes (typed _) (show Fibre.panel (page n) u 2=false from t)
  intro j x y w g
  have r : j<6*n := by
    rw [←order]
    exact (List.getElem?_eq_some_iff.mp g).choose
  have k : j/2<3*n := by omega
  obtain ⟨a,b⟩ := two_rows k
  have f := rows h k
  rw [show s₀=Fibre.base (page n) from q.symm]
  rcases (show j=2*(j/2) ∨ j=2*(j/2)+1 by omega) with l|l
  · rw [l,a] at g
    simp only [clause,Option.some.injEq,List.cons.injEq] at g
    obtain ⟨rfl,rfl,rfl,_⟩ := g
    rw [l,show (2*(j/2))/2=j/2 by omega];exact f.1
  rw [l,b] at g
  simp only [clause,Option.some.injEq,List.cons.injEq] at g
  obtain ⟨rfl,rfl,rfl,_⟩ := g
  rw [l,show (2*(j/2)+1)/2=j/2 by omega];exact f.2

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
