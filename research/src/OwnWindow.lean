import OwnCalendar
import OwnMeet

/-! Bounded-time protection on the original queries, accounting
for the initial heads. A smaller width is used only to prove a bound
on numbers reached by the finite trace. It does not change the data
format or any checker step. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native
open Quant Quant.Early
open scoped Classical
noncomputable section

variable {P : Packet} {B H T : ℕ} {U : Finset Writable}
    {ctrl : ℕ → Meta P.D.toTM.Q} {f : ℕ → Writable → Γ}

def base (D : TMDesc) (B H : ℕ) := max (2^D.w) (B+H)
def expense (D : TMDesc) (w B H : ℕ) := 30*base D B H+14*w+57*H+44

theorem small_size (a : ℕ) : 2^a.size-1≤2*a := by
  cases h : a.size with
  | zero => simp
  | succ k =>
    have u : 2^k≤a := Nat.lt_size.mp (by omega)
    rw [pow_succ];omega

theorem window (neg : Negative P.D P.w P.d P.cfg) (initial : metaAtMost B (viewMeta P.cfg))
    (room : B+H<2^P.w) :
    ∃ (U : Finset Writable) (ctrl : ℕ → Meta P.D.toTM.Q) (f : ℕ → Writable → Γ)
      (G : RawCircuit), Segment P H U ctrl f ∧ G.WellFormed (width P.w) ∧
      G.length≤expense P.D P.w B H ∧ Reads P H U ctrl f (inv P G) := by
  let b := (base P.D B H).size
  have bound : P.D.w<b := Nat.lt_size.mpr (le_max_left _ _)
  have fits : B+H<2^b := (le_max_right _ _).trans_lt (Nat.lt_size_self _)
  have low : b≤P.w := Nat.size_le.mpr
    (max_lt (Nat.pow_lt_pow_right (by decide) neg.stateFits) room)
  let Q : Packet := ⟨P.D,b,H,P.cfg,P.state⟩
  have shadow : Negative Q.D Q.w Q.d Q.cfg :=
    ⟨bound,⟨B,initial,fits⟩,neg.trace⟩
  obtain ⟨c,g,u,E,s,cal,i,v,o,heads,next,halt⟩ := Early.trace Q shadow H le_rfl
  obtain ⟨G,k,p,r⟩ := Bus.reader (D:=P.D) (w:=P.w) bound neg.stateFits s cal
  obtain ⟨_,_,wide⟩ := neg.space
  refine ⟨u,c,g,G,⟨widen s low,by omega,i,v,o,heads,next,halt⟩,k,?_,r⟩
  apply p.trans
  unfold gates expense b
  have := small_size (base P.D B H)
  omega

theorem clock {C : RawCircuit} (s : Segment P H U ctrl f) (w : C.WellFormed (width P.w)) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧ G.length≤C.length+3*P.w+4 ∧
      ∀ t≤P.d, ∀ m a v, inv P G t m a v=true ↔ t≤H ∧ inv P C t m a v=true := by
  let F := stopFormula P.w H .tru
  have shape : Groups.legal (width P.w) F := by
    intro i h
    simp only [F,stopFormula,BoolFormula.vars,Finset.mem_union,Finset.notMem_empty,or_false] at h
    have u := Words.shape h
    rw [Nat.length_toBits] at u
    unfold width;omega
  have cost : F.size≤3*P.w+3 := by
    have h := Words.cost false 0 (Nat.toBits P.w H)
    rw [Nat.length_toBits] at h
    unfold F stopFormula
    rw [BoolFormula.size,BoolFormula.size]
    omega
  obtain ⟨wf,size,read⟩ := Raw.render _ F (by unfold width;omega : 0<width P.w) shape
  obtain ⟨G,u,d,e⟩ := merge (P:=P) wf w
  refine ⟨G,u,by omega,fun t l m a v => ?_⟩
  rw [e,NativeJoin.meet,Bool.and_eq_true]
  refine and_congr ?_ Iff.rfl
  change Binary.observe _ (query P.D P.w t m a v)=true ↔ _
  rw [read _ (Native.fixed _ _ _)]
  simpa only [BoolFormula.eval,and_true,F] using
    cut_time (P:=P) H s.fit.fits .tru t (l.trans_lt s.time) m a v

theorem until_halt (neg : Negative P.D P.w P.d P.cfg) (initial : metaAtMost B (viewMeta P.cfg))
    (room : B+T<2^P.w) {c : Cfg 1 P.D.toTM.Q} (path : P.D.toTM.reachesIn T P.cfg c)
    (halt : P.D.toTM.halted c) :
    ∃ G : RawCircuit, G.WellFormed (width P.w) ∧
      G.length≤expense P.D P.w B T+3*P.w+4 ∧
      ∀ r∈rows P, clears P.D P.w P.d P.cfg P.state G r := by
  obtain ⟨U,c,f,C,s,w,g,a⟩ := window neg initial room
  obtain ⟨G,u,l,v⟩ := clock s w
  exact ⟨G,u,by omega,sealed s a (stop s path halt) v⟩

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.window
#print axioms CoastlineQ.Own.Bus.until_halt
