import OwnLineage

/-! Where a backward branch first meets the actual trace, there is
a precise obstruction on a *third* cell. The mismatching mandatory
read was allowed separately with both true old letters of the pair.
This does not identify the two deeper supporting subtrees. -/
namespace CoastlineQ.Own.Lineage
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant Backward
open scoped Classical
noncomputable section

variable {P : Packet} {S : Set Bits} {n : Node P} {a : Addr} {t h : ℕ} {r : Row P}

def Node.real (n : Node P) (t : ℕ) (a : Addr) :=
  ActualTraceInv P.D.toTM P.cfg t n.ctrl a n.values

def Row.cell (r : Row P) (a : Addr) (b : Bool) := extendAddr r.ctrl a (.inr b)
def Row.pair (r : Row P) (a : Addr) (b : Bool) (j : Fin 2) := Tickets.two (a j) (r.cell a b)
def Row.mixed (r : Row P) (b : Bool) (j : Fin 2) : Node P :=
  ⟨r.ctrl,Tickets.two (r.old (.inl j)) (r.old (.inr b))⟩

structure Conflict (P : Packet) (S : Set Bits) (t h : ℕ) (a : Addr)
    (r : Row P) (f : Cfg 1 P.D.toTM.Q) (b : Bool) : Prop where
  trace : P.D.toTM.reachesIn t P.cfg f
  header : r.ctrl=viewMeta f
  kept : Kept P S t h a r
  truePair : ∀ j, r.old (.inl j)=viewCell f (a j)
  third : ∀ j, a j≠r.cell a b
  mismatch : r.old (.inr b)≠viewCell f (r.cell a b)
  admitted : ∀ j, (r.mixed b j).key t (r.pair a b j)∈layer P S h
  unreal : ∀ j, ¬(r.mixed b j).real t (r.pair a b j)

theorem conflict (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    (e : Kept P S t h a r) (old : r.pre.real t a) (bad : ¬(r.post a).real (t+1) a) :
    ∃ f b, Conflict P S t h a r f b := by
  obtain ⟨B,start,room⟩ := space
  obtain ⟨f,hit,m,v⟩ := old
  change r.ctrl=viewMeta f at m
  change ∀ j, r.old (.inl j)=viewCell f (a j) at v
  obtain ⟨time,go,dist,cons⟩ := e.active
  have consistent := (consistentB_correct _ _).mp cons
  have exists_bad : ∃ b, r.old (.inr b)≠viewCell f (r.cell a b) := by
    by_contra! agrees
    have next : ActualTraceInv P.D.toTM P.cfg (t+1) (Staged.after P r.ctrl r.old) a
        (Staged.contents P r.ctrl a r.old) := by
      apply actualTraceAdvance (k:=2) P.D.toTM P.cfg P.d (by decide) t time r.ctrl a r.old go
        ((distinctB_correct _).mp dist) consistent
      intro g _ _
      refine ⟨f,hit,m,fun j => ?_⟩
      dsimp only
      cases g j with
      | inl i => exact v i
      | inr b => exact agrees b
    obtain ⟨y,p,ctrl,values⟩ := next
    obtain ⟨i,w,o⟩ := probeExactRadius p start
    apply bad
    refine ⟨y,p,?_,values⟩
    change Stop.project P.w (Staged.after P r.ctrl r.old)=viewMeta y
    have l : B+(t+1)<2^P.w := by omega
    rw [ctrl,Stop.project,Stop.clip,Stop.clip,Stop.clip,Nat.fromBits_toBits (i.trans_lt l),
      Nat.fromBits_toBits (w.trans_lt l),Nat.fromBits_toBits (o.trans_lt l)]
  obtain ⟨b,neq⟩ := exists_bad
  have fresh (j : Fin 2) : a j≠r.cell a b := by
    intro same
    exact neq ((consistent (.inl j) (.inr b) same).symm.trans
      ((v j).trans (congrArg (viewCell f) same)))
  refine ⟨f,b,(probeExact_iff _ _ _ _).mp hit,m,e,v,fresh,neq,?_,?_⟩
  · intro j
    have order : rowIndex (Sum.inl j : Tickets.Slot)<rowIndex (.inr b : Tickets.Slot) := by
      cases b
      · exact j.isLt
      exact j.isLt.trans (by decide : 2<3)
    exact (see P _ _ _ _ _).mp (Tickets.take e.support (.inl j) (.inr b) order (fresh j))
  rintro j ⟨u,seek,_,letters⟩
  obtain rfl := Option.some.inj (hit.symm.trans seek)
  exact neq (letters 1)

namespace Chain
variable (C : Chain P S t h a n)

/-- If a genuine node occurs, choose the least such age; all more
recent nodes are false. Otherwise the full selected window is false. -/
theorem fracture (space : ∃ B, metaAtMost B (viewMeta P.cfg) ∧ B+P.d<2^P.w)
    (bad : ¬n.real t a) :
    (∀ i≤min t h, ¬(C.node i).real (t-i) a) ∨
    ∃ i<min t h, (∀ j ≤ i, ¬(C.node j).real (t-j) a) ∧
      (C.node (i+1)).real (t-(i+1)) a ∧
      ∃ f b, Conflict P S (t-(i+1)) (h-(i+1)) a (C.log i) f b := by
  by_cases existsReal : ∃ j, j≤min t h ∧ (C.node j).real (t-j) a
  · let k := Nat.find existsReal
    have good : k≤min t h ∧ (C.node k).real (t-k) a := Nat.find_spec existsReal
    have pos : 0<k := by
      by_contra! us
      have zero : k=0 := by omega
      rw [zero,C.root,Nat.sub_zero] at good
      exact bad good.2
    obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [eq] at good
    have recent : ∀ j ≤ i, ¬(C.node j).real (t-j) a := fun j l y =>
      Nat.find_min existsReal (show j<k by omega) ⟨by omega,y⟩
    refine .inr ⟨i,good.1,recent,good.2,?_⟩
    obtain ⟨step,pre,post⟩ := C.edge i good.1
    apply conflict space step
    · rw [pre]
      exact good.2
    rw [post,(C.adjacent i good.1).1]
    exact recent i le_rfl
  exact .inl (fun i l y => existsReal ⟨i,l,y⟩)

end Chain
end
end CoastlineQ.Own.Lineage
#print axioms CoastlineQ.Own.Lineage.conflict
#print axioms CoastlineQ.Own.Lineage.Chain.fracture
