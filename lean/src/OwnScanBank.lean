import OwnScans
import OwnFields
import OwnSum
import OwnResidue
import OwnShort
import OwnPeriod

/-! Common data for every interval. Full-width address tests,
absolute time residue, and decoding the finite control are paid
once per circuit. Other comparisons need only short fields. -/
namespace CoastlineQ.Own.Motion
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Bus
open scoped Classical
noncomputable section

structure Common (D : TMDesc) (w p R : ℕ) (C : RawCircuit) : Prop where
  top : C.TopologicallyWellFormed (width w)
  control : ∀ q : D.toTM.Q, Has (Bus.panel D w) C (fun x => x.m.state=q)
  residue : ∀ j<p, Has (Bus.panel D w) C (fun x => x.t%p=j)
  small : ∀ i, Has (Bus.panel D w) C (fun x => index (x.a i)≤R)

variable {D : TMDesc} {w b u p R : ℕ} {C : RawCircuit} {F : Model D.toTM}
def startup (D : TMDesc) (p : ℕ) := 2*2^D.w+20*(p+1)^2+24

theorem bank (fit : D.w<w) (pos : 0<p) (R : ℕ) :
    ∃ C, Common D w p R C ∧ C.length≤startup D p*(w+1) := by
  have top := Bus.initial (Bus.panel D w)
  obtain ⟨A,h,m⟩ := buy top (state top fit) (2^D.w)
  obtain ⟨E,k,d⟩ := residue h.top (time (D:=D) h.top) p pos
  have each (i : Fin 2) : Calc (Bus.panel D w) E (8*(w+1)) (fun x => index (x.a i)≤R) := by
    apply (below (number (D:=D) i k.top) (R+1)).adjust le_rfl
    exact fun x => Nat.lt_succ_iff
  obtain ⟨G,g,a⟩ := (each 0).make k.top
  obtain ⟨H,f,y⟩ := each 1 _ _ g
  have prev := g.trans f
  have all := k.trans prev
  have bill := (h.trans all).fee
  rw [List.length_nil] at bill
  refine ⟨H,⟨f.top,?_,fun i l => prev.keep (d i l),?_⟩,?_⟩
  · intro q
    apply (all.keep (m q.val (Nat.le_of_lt_succ q.isLt))).change
    exact fun x => Fin.ext_iff.symm
  · intro i
    fin_cases i
    · exact f.keep a
    exact y
  unfold startup
  rw [Nat.add_mul,Nat.add_mul]
  have big : 2*2^D.w≤2*2^D.w*(w+1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

def colors (D : TMDesc) := 3*(Anchor.states D).length+1

theorem color (g : Common D w p R C) (F : Model D.toTM) (q : D.toTM.Q) :
    Calc (Bus.panel D w) C (colors D) (fun x => F.color x.m.state=q) := by
  have table := Bus.all (P:=fun z (x : Reading D w) => x.m.state=z → F.color z=q)
    (Anchor.states D) (fun z _ => (g.control z).calc.imp (Bus.constant _ _ (F.color z=q)))
  apply table.adjust le_rfl
  intro x
  exact ⟨fun f => f x.m.state (by simp [Anchor.states]) rfl,fun f _ _ e => e ▸ f⟩

theorem low_ge {X : Type} {S : Inputs X} {v : X → ℕ} (f : Field S C w v)
    (l : b≤w) (a : ℕ) :
    Calc S C (8*(b+1)+1) (fun x => a≤v x%2^b) := by
  cases a with
  | zero =>
    apply (Bus.constant _ _ True).adjust (by omega)
    simp
  | succ a =>
    apply (low_le f l a).neg.adjust le_rfl
    intro x;omega

def shortTime (b : ℕ) (x : Reading D w) := x.t%2^b
def inside (b : ℕ) (lo hi : ℕ) (x : Reading D w) := lo≤shortTime b x ∧ shortTime b x≤hi

theorem span (g : Common D w p R C) (l : b≤w) (lo hi : ℕ) :
    Calc (Bus.panel D w) C (18*(b+1)) (inside b lo hi) := by
  have r := time (D:=D) g.top
  exact ((low_ge r l lo).and (low_le r l hi)).raise (by omega)

def phaseCost (D : TMDesc) (u p : ℕ) := (colors D+16)*(u+p+1)

def phaseMatch (F : Model D.toTM) (b u p s : ℕ) (q : D.toTM.Q) (x : Reading D w) :=
  (∀ i∈List.range u, shortTime b x=s+i → F.color x.m.state=F.predict^[i] q) ∧
  (s+u≤shortTime b x → ∀ i∈List.range p, x.t%p=i →
    F.color x.m.state=F.predict^[phase u p s i] q)

theorem predict (g : Common D w p R C) (l : b≤w) (F : Model D.toTM)
    (u s : ℕ) (q : D.toTM.Q) :
    Calc (Bus.panel D w) C (phaseCost D u p*(b+1)) (phaseMatch F b u p s q) := by
  have t := time (D:=D) g.top
  have pre := Bus.all (P:=fun i (x : Reading D w) =>
    shortTime b x=s+i → F.color x.m.state=F.predict^[i] q)
    (List.range u) (fun i _ => (low_eq t l (s+i)).imp (color g F _))
  have post := Bus.all (P:=fun i (x : Reading D w) =>
    x.t%p=i → F.color x.m.state=F.predict^[phase u p s i] q)
    (List.range p) (fun i h => (g.residue i (List.mem_range.mp h)).calc.imp (color g F _))
  apply (pre.and ((low_ge t l (s+u)).imp post)).raise
  rw [List.length_range,List.length_range]
  unfold phaseCost
  ring_nf
  omega

end
end CoastlineQ.Own.Motion
#print axioms CoastlineQ.Own.Motion.bank
#print axioms CoastlineQ.Own.Motion.predict
