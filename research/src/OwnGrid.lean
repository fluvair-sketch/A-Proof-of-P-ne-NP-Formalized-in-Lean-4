import OwnExactTime
import OwnSplit
import OwnAdder

/-! Decode the high and low halves of the simulation clock
once. Precompute both diagonals t+h and t+(2^b-1-h). Their
equalities are then constant-size tests, even for long sweeps. -/
namespace CoastlineQ.Own.Plain
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Bus (Reading Has Calc More Grid Bank)
open Motion (Common)
open scoped Classical
noncomputable section

def diagonal (b t y : ℕ) := t+(2^b-1-y%2^b)

structure Shared (D : TMDesc) (w b p R : ℕ) (C : RawCircuit) : Prop where
  common : Common D w p R C
  clock : Grid (Bus.panel D w) C b (fun x => x.t)
  sum : Grid (Bus.panel D w) C b (fun x => x.t+x.m.workHead)
  diff : Grid (Bus.panel D w) C b (fun x => diagonal b x.t x.m.workHead)
  inp : Bank (Bus.panel D w) C R (Bus.inNo D w)
  work : Bank (Bus.panel D w) C R (Bus.workNo D w)
  out : Bank (Bus.panel D w) C R (Bus.outNo D w)
  addr : ∀ i, Bank (Bus.panel D w) C R (Bus.addrNo D w i)

variable {D : TMDesc} {w R b p n : ℕ} {C G : RawCircuit}

theorem retain (c : Common D w p R C) (e : More (Bus.panel D w) C G n) :
    Common D w p R G :=
  ⟨e.top,fun q => e.keep (c.control q),fun _ l => e.keep (c.residue _ l),
    fun i => e.keep (c.small i)⟩

theorem head_bank (t : C.TopologicallyWellFormed (width w)) (R : ℕ) :
    ∃ E, More (Bus.panel D w) C E (5*(2*R+2*w+3)) ∧
      Bank (Bus.panel D w) E R (Bus.inNo D w) ∧
      Bank (Bus.panel D w) E R (Bus.workNo D w) ∧
      Bank (Bus.panel D w) E R (Bus.outNo D w) ∧
      ∀ i, Bank (Bus.panel D w) E R (Bus.addrNo D w i) := by
  obtain ⟨I,i,u⟩ := Bus.buy t (Bus.inp (D:=D) t) R
  obtain ⟨J,j,v⟩ := Bus.buy i.top (Bus.work (D:=D) i.top) R
  obtain ⟨L,l,o⟩ := Bus.buy j.top (Bus.out (D:=D) j.top) R
  obtain ⟨A,a,r⟩ := Bus.buy l.top (Bus.number (D:=D) 0 l.top) R
  obtain ⟨B,d,s⟩ := Bus.buy a.top (Bus.number (D:=D) 1 a.top) R
  have x := a.trans d
  have y := l.trans x
  have z := j.trans y
  refine ⟨B,(i.trans z).le (by omega),u.keep z,v.keep y,o.keep x,?_⟩
  intro k
  fin_cases k
  · exact r.keep d
  exact s

theorem wires (t : C.TopologicallyWellFormed (width w)) (l : b≤w) :
    ∃ E, More (Bus.panel D w) C E (80*w+18*2^b+96) ∧
      Grid (Bus.panel D w) E b (fun x => x.t) ∧
      Grid (Bus.panel D w) E b (fun x => x.t+x.m.workHead) ∧
      Grid (Bus.panel D w) E b (fun x => diagonal b x.t x.m.workHead) := by
  obtain ⟨A,a,x⟩ := Bus.grid_small t (Bus.time (D:=D) t) l
  obtain ⟨B,d,k⟩ := Bus.plus a.top (Bus.time (D:=D) a.top) (Bus.work a.top)
  obtain ⟨E,e,y⟩ := Bus.grid_small d.top k (l.trans (Nat.le_succ _))
  obtain ⟨F,f,c⟩ := Bus.complement e.top (Bus.work (D:=D) e.top) l
  obtain ⟨G,g,q⟩ := Bus.plus f.top (Bus.time (D:=D) f.top) c
  obtain ⟨H,h,z⟩ := Bus.grid_small g.top q (l.trans (Nat.le_succ _))
  have last := f.trans (g.trans h)
  have rest := d.trans (e.trans last)
  exact ⟨H,(a.trans rest).le (by omega),x.keep rest,y.keep last,z⟩

theorem buy (fit : D.w<w) (pos : 0<p) (l : b≤w) (small : R<2^b) :
    ∃ C, Shared D w b p R C ∧ C.length≤Motion.startup D p*(w+1)+100*w+28*2^b+112 := by
  obtain ⟨A,c,h⟩ := Motion.bank fit pos R
  obtain ⟨E,e,x,y,z⟩ := wires (D:=D) c.top l
  obtain ⟨G,g,i,m,o,u⟩ := head_bank (D:=D) e.top R
  refine ⟨G,⟨retain c (e.trans g),x.keep g,y.keep g,z.keep g,i,m,o,u⟩,?_⟩
  have := (e.trans g).fee
  omega

def cap (b : ℕ) := 2^(b+b)+2^(b+1)
theorem lt_cap {x y : ℕ} (a : x<2^(b+b)) (u : y≤2^b) : x+y<cap b := by
  rw [cap,pow_succ 2 b];omega

theorem range (g : Shared D w b p R C) {lo hi : ℕ} (a : lo≤hi) (h : hi<2^(b+b)) :
    Calc (Bus.panel D w) C 6 (fun x => lo≤x.t ∧ x.t≤hi) := by
  have z := g.clock.le_two hi (h.trans_le (Nat.le_add_right _ _))
  cases lo with
  | zero =>
    apply z.adjust (by decide)
    simp
  | succ lo =>
    have q := g.clock.le_two lo ((Nat.lt_of_succ_le a).trans (h.trans_le (Nat.le_add_right _ _)))
    apply (q.neg.and z).adjust le_rfl
    intro x;omega

end
end CoastlineQ.Own.Plain
#print axioms CoastlineQ.Own.Plain.buy
#print axioms CoastlineQ.Own.Plain.wires
