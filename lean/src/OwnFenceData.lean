import OwnGridBill
import OwnWindows

/-! A monitored physical work address. The only ticket rejected
by the data part after activation is ONE at that *single* address.
The control tests additionally check a finite residue and the
causal bound on work-head position. -/
namespace CoastlineQ.Own.Fence
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Bus (Reading Calc Has Field)
open scoped Classical
noncomputable section

def policy {Q : Type} (ok : Q → ℕ → Prop) (b L d r t : ℕ) (m : Meta Q) (a : Addr) (v : Ink) :=
  m.workHead≤L+t ∧ (d≤t → ok m.state (m.workHead%b) ∧
    ∀ i, a i=Writable.work r → v i≠Γ.one)

variable {D : TMDesc} {C : RawCircuit} {w b L d r : ℕ}

theorem causal (_top : C.TopologicallyWellFormed (width w)) (L : ℕ) :
    Calc (Bus.panel D w) C (60*(w+1)) (fun x => x.m.workHead≤L+x.t) := by
  intro E _ f
  have t := Bus.time (D:=D) (w:=w) f.top
  obtain ⟨F,u,k⟩ := Bus.complement f.top t (l:=w) le_rfl
  obtain ⟨G,v,q⟩ := Bus.plus u.top (Bus.work (D:=D) (w:=w) u.top) k
  obtain ⟨H,l,x⟩ := (Bus.below q (L+2^w)).make v.top
  refine ⟨H,((u.trans v).trans l).le (by omega),?_⟩
  apply x.change
  intro z
  simp only [Bus.workNo,Bus.first,Nat.mod_eq_of_lt z.bound.1]
  have bound := z.bound.1
  omega

theorem one (top : C.TopologicallyWellFormed (width w)) (r : ℕ) (i : Fin 2) :
    Calc (Bus.panel D w) C (8*(w+1)+5)
      (fun x => x.a i=Writable.work r → x.v i≠Γ.one) := by
  have side := (Bus.side (D:=D) (w:=w) i top).calc.neg
  have pos := Bus.number (D:=D) (w:=w) i top
  have addr := side.and (Bus.low_eq pos le_rfl r)
  have v := (Bus.letter (D:=D) i top Γ.one).neg
  apply (addr.imp v).adjust (by omega)
  intro x
  rw [Nat.mod_eq_of_lt (pos.fit x)]
  simp only [Bus.addrNo]
  cases x.a i <;> simp [Bus.isOut,index]

def marks (D : TMDesc) (b : ℕ) := (3*(Anchor.states D).length+4)*b+1

theorem state (_top : C.TopologicallyWellFormed (width w))
    (control : Bus.Bank (Bus.panel D w) C (2^D.w) (Bus.idNo D w))
    (res : ∀ i<b, Has (Bus.panel D w) C (fun x => x.m.workHead%b=i))
    (pos : 0<b) (ok : D.toTM.Q → ℕ → Prop) :
    Calc (Bus.panel D w) C (marks D b) (fun x => ok x.m.state (x.m.workHead%b)) := by
  have eq (s : D.toTM.Q) : Has (Bus.panel D w) C (fun x => x.m.state=s) :=
    (control s.val (Nat.le_of_lt_succ s.isLt)).change (fun _ => Fin.ext_iff.symm)
  have atR (i : ℕ) :
      Calc (Bus.panel D w) C (3*(Anchor.states D).length+1) (fun x => ok x.m.state i) := by
    apply (Bus.all (P:=fun s (x : Reading D w) => x.m.state=s → ok s i) (Anchor.states D)
      (fun s _ => (eq s).calc.imp (Bus.constant _ _ _))).adjust le_rfl
    intro x
    exact ⟨fun q => q _ (by simp [Anchor.states]) rfl,fun q _ _ h => h ▸ q⟩
  apply (Bus.all (P:=fun i (x : Reading D w) => x.m.workHead%b=i → ok x.m.state i)
    (List.range b) (fun i h => (res i (List.mem_range.mp h)).calc.imp (atR i))).adjust
  · rw [List.length_range,marks]
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_right
    omega
  intro x
  exact ⟨fun q => q _ (List.mem_range.mpr (Nat.mod_lt _ pos)) rfl,fun q _ _ h => h ▸ q⟩

def fee (D : TMDesc) (b : ℕ) := 2*2^D.w+20*(b+1)^2+marks D b+140

theorem print (D : TMDesc) (ok : D.toTM.Q → ℕ → Prop) (b L d r : ℕ) (pos : 0<b)
    (fit : D.w<w) :
    ∃ G : RawCircuit, G.WellFormed (width w) ∧ G.length≤fee D b*(w+1) ∧
    ∀ t m a v, NativeFits w t m a →
      (invariantOfCode (k:=2) D w G t m a v=true ↔ policy ok b L d r t m a v) := by
  have nil := Bus.initial (Bus.panel D w)
  obtain ⟨C,u,q⟩ := Bus.buy nil (Bus.state nil fit) (2^D.w)
  obtain ⟨E,e,m⟩ := Bus.residue u.top (Bus.work (D:=D) (w:=w) u.top) b pos
  have ctrl := state e.top (q.keep e) m pos ok
  have data := (one (D:=D) (w:=w) e.top r 0).and (one (D:=D) (w:=w) e.top r 1)
  have time := (Bus.below (Bus.time (D:=D) (w:=w) e.top) d).neg
  have f := (causal (D:=D) (w:=w) e.top L).and (time.imp (ctrl.and data))
  obtain ⟨H,k,h⟩ := f.make e.top
  obtain ⟨G,v,l,test⟩ := Bus.output k.top h
  refine ⟨G,v,?_,?_⟩
  · have g := ((u.trans e).trans k).fee
    rw [List.length_nil] at g
    unfold fee
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
    have a : 2*2^D.w≤2*2^D.w*(w+1) := Nat.le_mul_of_pos_right _ (by omega)
    have z : marks D b≤marks D b*(w+1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  intro t m a v fits
  let x : Reading D w := ⟨t,m,a,v,fits⟩
  have r := test x
  change (G.eval? ((Bus.panel D w).bits x)).getD false=true ↔ _
  rw [r,Option.getD_some]
  refine (show ∀ {a : Prop} {d : Decidable a}, @decide a d=true ↔ a from
    fun {_ _} => decide_eq_true_iff).trans ?_
  simp only [x,Bus.first,policy,not_lt]
  refine and_congr Iff.rfl (imp_congr Iff.rfl (and_congr Iff.rfl ?_))
  constructor
  · intro pair i
    fin_cases i
    · exact pair.1
    exact pair.2
  exact fun h => ⟨h 0,h 1⟩

end
end CoastlineQ.Own.Fence
#print axioms CoastlineQ.Own.Fence.causal
#print axioms CoastlineQ.Own.Fence.print
