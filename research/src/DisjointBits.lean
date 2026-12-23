import DisjointTest

/-! Materialize the abstract transfer on exactly the coordinates
used by the genuine checker. No outside clock or slack bit stores
the path number. Unmentioned coordinates are fixed. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

abbrev Data := ℕ → Bool
abbrev Table := ℕ → Quad
variable {a₀ a₁ : Data} {W Z : Table}
def lane (v : Quad) (j : ℕ) :=
  if j=0 then v.1 else if j=1 then v.2.1 else if j=2 then v.2.2.1 else v.2.2.2
def sourceState (n : ℕ) (b : Bool) : TotalAssignment :=
  Function.update (join (page n) (Overall.best (page n)) true Single.high) (B n) b
def state (n : ℕ) (b : Bool) (a : Data) (W : Table) : TotalAssignment :=
  fun i =>
    if X n 0 ≤ i ∧ i≤X n (2*n) then a (i-X n 0)
    else if F n 0 ≤ i ∧ i<F n 0+12*n then
      lane (W ((i-F n 0)/4)) ((i-F n 0)%4)
    else sourceState n b i

theorem hit (k : j≤2*n) :
    state n b a₀ W (X n j)=a₀ j := by
  rw [state,ite_eq_left (by rw [xloc,xloc,xloc];omega),
    show X n j-X n 0=j by rw [xloc,xloc];omega]
theorem wire (e : 0<n) (k : i<12*n) :
    state n b a₀ W (F n 0+i)=lane (W (i/4)) (i%4) := by
  have r := later e (i:=2*n) (j:=0) le_rfl
  rw [state,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
theorem word (e : 0<n) (k : i<3*n) :
    wires n (state n b a₀ W) i=W i := by
  have f : F n (2*i)=F n 0+4*i := by rw [floc,floc];omega
  have g : G n (2*i)=F n 0+(4*i+1) := by rw [gloc,floc];omega
  have l : F n (2*i+1)=F n 0+(4*i+2) := by rw [floc,floc];omega
  have r : G n (2*i+1)=F n 0+(4*i+3) := by rw [gloc,floc];omega
  rw [wires,f,g,l,r,wire e (by omega),wire e (by omega),wire e (by omega),wire e (by omega)]
  simp only [show 4*i/4=i by omega,show (4*i+1)/4=i by omega,
    show (4*i+2)/4=i by omega,show (4*i+3)/4=i by omega,
    show 4*i%4=0 by omega,show (4*i+1)%4=1 by omega,show (4*i+2)%4=2 by omega,
    show (4*i+3)%4=3 by omega];rfl

theorem old (e : 0<n) (k : i<X n 0) : state n b a₀ W i=sourceState n b i := by
  have := later e (i:=0) (j:=0) (Nat.zero_le _)
  rw [state,ite_eq_right (by omega),ite_eq_right (by omega)]
theorem ctl (e : 0<n) (b : Bool) (a : Data) (W : Table) :
    state n b a W (B n)=b := by
  rw [old e (by rw [B,xloc];omega),sourceState,Function.update_self]

def header (n : ℕ) (u : TotalAssignment) :=
  Overall.legal (page n) u ∧ Fibre.key {Fibre.peak with mode:=true} (page n) u ∧
    Single.data (page n) u 2=true ∧ Single.data (page n) u 6=true
theorem physical (e : 0<n) : header n (state n b a₀ W) := by
  have c (j) (l : j≤8) (v : j≠5) :
      Single.data (page n) (state n b a₀ W) j=Single.high j := by
    change state n b a₀ W (j+1+N n)=_
    rw [old e (by rw [xloc];omega),sourceState,Function.update_of_ne (by rw [B];omega)]
    exact Overall.Expand.joins _ _ _ (j+1)
  refine ⟨Overall.transfer (Overall.highest (clean n)) ?_,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i k
    change i<N n at k
    rw [old e (by rw [xloc];omega),sourceState,Function.update_of_ne (by rw [B];omega)]
    exact ite_eq_left k
  · change state n b a₀ W (N n)=true
    rw [old e (by rw [xloc];omega),sourceState,Function.update_of_ne (by rw [B];omega)]
    exact Single.flag _ _ _ _
  · exact c 7 (by decide) (by decide)
  · exact c 8 (by decide) (by decide)
  · exact c 3 (by decide) (by decide)
  · exact c 0 (by decide) (by decide)
  · exact c 1 (by decide) (by decide)
  · exact c 4 (by decide) (by decide)
  · exact c 2 (by decide) (by decide)
  exact c 6 (by decide) (by decide)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
