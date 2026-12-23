import ThirdWideLimit
import ThirdFiber

/-! What changes at the cut? Just before reading it, one common
verdict on all legal continuations exists exactly on a closed source.
Afterwards every anchor has a common verdict. No computational
efficiency of this mathematical verdict is asserted. -/
namespace Elevator.Third.Wide
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {n j : ℕ} {M : TM n} {f : CNF} {x : Bits}

def contest (U : Bits → Prop) (M : TM n) (x : Bits) (t : ℕ) :=
  ∃ y, Depth.opp U Circuit.closed x y ∧ samePast M x y t
def commonVote (M : TM n) (x : Bits) (t : ℕ) (b : Bool) :=
  ∀ y, anyAddress y → y.length=x.length → samePast M x y t →
    (b=true ↔ y∈Circuit.closed)

theorem vote (good : anyAddress x) :
    (∃ b, commonVote M x j b) ↔ ¬contest anyAddress M x j := by
  constructor
  · rintro ⟨b,h⟩ ⟨y,⟨v,l,d⟩,e⟩
    exact d ((h x good rfl (fun _ _ => rfl)).symm.trans (h y v l e))
  · intro h
    refine ⟨decide (x∈Circuit.closed),fun y v l e => decide_eq_true_iff.trans ?_⟩
    exact Classical.byContradiction fun d => h ⟨y,⟨v,l,d⟩,e⟩

theorem post (U : Bits → Prop) :
    contest U M x (j+1) ↔ Depth.net U Circuit.closed x M j :=
  exists_congr fun _ => and_congr Iff.rfl (intersection _ _ _ _).symm

theorem status (hit : arrival M (Tail.base f) (port f) j) :
    (contest anyAddress M (Tail.base f) j ↔ f.Satisfiable) ∧
    ¬contest anyAddress M (Tail.base f) (j+1) ∧
    (contest raw M (Tail.base f) (j+1) ↔ ¬f.Satisfiable) := by
  have l := (clock f).2.1
  have big := (clock f).2.2
  have gap := (Tail.size_gap f).1
  have atStart : contest anyAddress M (Tail.base f) j ↔
      port f-1<Depth.depth anyAddress Circuit.closed (Tail.base f) := by
    rw [←Depth.criterion,show port f-1+1=port f by omega]
    refine exists_congr fun y => and_congr Iff.rfl ?_
    rw [spatial,(old_cross _ _ hit).1]
  rw [post,post,Depth.at_gate _ _ _ _ hit,Depth.at_gate _ _ _ _ hit,atStart,raw_depth]
  by_cases sat : f.Satisfiable
  · rw [ite_eq_left sat,depth_of_sat sat (admitted (positive f).1)]
    exact ⟨iff_of_true (by omega) sat,lt_irrefl _,iff_of_false (lt_irrefl _) (not_not.mpr sat)⟩
  · have e := depth_of_not (U:=anyAddress) sat (fun _ p => p)
    rw [ite_eq_right sat]
    exact ⟨iff_of_false (by omega) sat,by omega,iff_of_true (by omega) sat⟩

theorem prediction (hit : arrival M (Tail.base f) (port f) j) :
    ((∃ b, commonVote M (Tail.base f) j b) ↔ ¬f.Satisfiable) ∧
    (∃ b, commonVote M (Tail.base f) (j+1) b) := by
  have v := admitted (original_legal f)
  exact ⟨(vote v).trans (not_congr (status hit).1), (vote v).mpr (status hit).2.1⟩

theorem sides (sat : f.Satisfiable) (hit : arrival M (Tail.base f) (port f) j) :
    (Depth.opp allAddresses Circuit.closed (Tail.base f) (Tail.earlierBoard f) ∧
      current M (Tail.base f) (Tail.earlierBoard f) j) ∧
    (Depth.opp allAddresses Circuit.closed (Tail.base f) (word f 5) ∧
      samePast M (Tail.base f) (word f 5) j) ∧
    ¬Depth.net raw Circuit.closed (Tail.base f) M j := by
  have high := (clock f).2.2
  refine ⟨⟨⟨before_legal sat,(Tail.before_rival sat).2⟩,?_⟩,
    ⟨⟨(positive f).1,other_length f,fun e => Tail.closed_no sat (e.mpr (positive f).2)⟩,
      (same_arrival hit (edge f).1).1⟩,?_⟩
  · rw [current,hit.1]
    cases e : port f with
    | zero => omega
    | succ i =>
      have out : ¬Screen.zone (Int.ofNat (i+1)) := by
        rw [show Int.ofNat (i+1)=(i:ℤ)+1 by rfl]
        unfold Screen.zone
        omega
      have same := not_not.mp (mt (Screen.coordinates f i).mp out)
      rw [Tail.base,Tail.earlierBoard,tape,tape,Tape.init_cells_succ,Tape.init_cells_succ,
        List.getElem?_map,List.getElem?_map,same]
  · exact fun e => (status hit).2.2.mp ((post raw).mpr e) sat

def event (M : TM n) (f : CNF) (j : ℕ) :=
  arrival M (Tail.base f) (port f) j ∧
  M.reachesIn j (M.initCfg (Tail.base f)) (run M (Tail.base f) j) ∧
  M.step (run M (Tail.base f) j)=some (run M (Tail.base f) (j+1)) ∧
  read M (Tail.base f) j=Γ.one

theorem actual (hit : arrival M (Tail.base f) (port f) j)
    (go : ¬M.halted (run M (Tail.base f) j)) : event M f j := by
  obtain ⟨r,s,_⟩ := on_time M _ _ go
  exact ⟨hit,r,s,by rw [read_at,hit.1];exact (edge f).2.1⟩

theorem mandatory (ok : History.Correct M Circuit.closed) (f : CNF) :
    ∃! j, event M f j := by
  have l := (clock f).2.1
  have witness : ∃ (y : Bits) (a b : Bool), agrees (Tail.base f) y (port f) ∧
      Verdict M (Tail.base f) a ∧ Verdict M y b ∧ a≠b := by
    by_cases sat : f.Satisfiable
    · exact ⟨word f 5,false,true,(edge f).1,
        Tail.outcome ok (iff_of_false (Tail.closed_no sat) Bool.false_ne_true),
        Tail.outcome ok (iff_of_true (positive f).2 rfl),by decide⟩
    · have yes : Tail.base f∈Circuit.closed := (Screen.language _ _).mpr fun v => sat v.2
      exact ⟨Domain.broken f,true,false,fun i lt => (Domain.malformed f).2.2.1 i (by omega),
        Tail.outcome ok (iff_of_true yes rfl),
        Tail.outcome ok (iff_of_false (Domain.malformed f).2.2.2.2 Bool.false_ne_true),by decide⟩
  obtain ⟨y,a,b,p,v,w,d⟩ := witness
  obtain ⟨j,hit,u⟩ := forced (Nat.zero_lt_of_lt (clock f).2.2) p v w d
  exact ⟨j,actual hit (needs_more (same_arrival hit p).1 v w d),fun _ h => u _ h.1⟩

theorem cacheEvent (M : TM n) (f : CNF) : event (Cache.machine M) f (port f) := by
  have l : port f≤(Tail.base f).length := by rw [(clock f).2.1];omega
  exact actual (Cache.first M _ l).1 (Cache.position M _ (l.trans (Nat.le_succ _))).2.2

theorem cost (ok : History.Correct M Circuit.closed) (f : CNF) {t : ℕ}
    (halt : M.halted (run M (Tail.base f) t)) : (Tail.base f).length-30≤t := by
  obtain ⟨j,⟨hit,_,s,_⟩,_⟩ := mandatory ok f
  have old := speed M (Tail.base f) j
  rw [hit.1] at old
  have l := (clock f).2.1
  by_contra! short
  rw [after _ _ (by omega : t≤j) halt,TM.step,ite_eq_left halt] at s
  contradiction

end
end Elevator.Third.Wide
#print axioms Elevator.Third.Wide.status
#print axioms Elevator.Third.Wide.prediction
#print axioms Elevator.Third.Wide.sides
#print axioms Elevator.Third.Wide.mandatory
#print axioms Elevator.Third.Wide.cost
