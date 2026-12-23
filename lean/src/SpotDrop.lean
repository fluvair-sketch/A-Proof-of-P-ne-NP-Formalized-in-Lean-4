import SpotExchange

/-! The first gate clause becomes true when the auxiliary switch
is lowered. Every other clause in the exact-3 conversion either has
this form or is unchanged. Thus the renamed switch can be lowered by
a single step without changing any original or projected coordinate. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (vertex)
open Guard (guarded prepend pin)
open NameSwap (pivot pivot_spec)
open TapeCuts (skip)
open scoped Classical
noncomputable section

def lower (a : TotalAssignment) := Function.update a 0 false
def mute (a : TotalAssignment) := Function.update a 2 false

theorem step {c : Clause} (h : c.length=3) {j : ℕ} (p : 0<j)
    {a : TotalAssignment} (u : CNF.evalTotal a ((prepend c).to3CNF j)=true) :
    CNF.evalTotal (lower a) ((prepend c).to3CNF j)=true := by
  rcases c with _|⟨d,_|⟨e,_|⟨f,t⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  have z : t=[] := by simpa using h
  subst t
  have o : lower a 0=false := by simp [lower]
  have q : lower a j=a j := Function.update_of_ne (ne_of_gt p) _ _
  have same (l : Lit) :
      Lit.evalTotal (lower a) (l.mapVar (·+1))=Lit.evalTotal a (l.mapVar (·+1)) :=
    Lit.evalTotal_eq_of_agree_internal _ (Function.update_of_ne (Nat.succ_ne_zero _) _ _)
  simp only [prepend,Clause.mapVar,List.map_cons,List.map_nil,Clause.to3CNF,
    CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
    pin,Lit.evalTotal_negVar_internal,Lit.evalTotal_pos_internal,o,q,same,Bool.not_false,
    Bool.true_or,Bool.true_and,Bool.and_true,Bool.or_false,Bool.and_eq_true] at u ⊢
  exact u.2

theorem all {φ : CNF} (shape : φ.Is3CNF) {j : ℕ} (p : 0<j)
    {a : TotalAssignment} (u : CNF.evalTotal a (CNF.to3Aux j (guarded φ)).1=true) :
    CNF.evalTotal (lower a) (CNF.to3Aux j (guarded φ)).1=true := by
  induction φ generalizing j with
  | nil =>
    simp only [guarded,List.map_nil,List.nil_append,List.append_nil,Guard.tail,CNF.to3Aux,
      Clause.to3CNF,CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,
      List.any_nil,pin,Lit.evalTotal_negVar_internal,show lower a 0=false by simp [lower]];rfl
  | cons c t ih =>
    obtain ⟨l,r⟩ := CNF.is3CNF_cons.mp shape
    change CNF.evalTotal a (CNF.to3Aux j (prepend c::guarded t)).1=true at u
    change CNF.evalTotal (lower a) (CNF.to3Aux j (prepend c::guarded t)).1=true
    rw [CNF.to3Aux] at u ⊢
    dsimp only at u ⊢
    rw [Pinned.eval_append,Bool.and_eq_true] at u ⊢
    exact ⟨step l p u.1,ih r (by omega) u.2⟩

theorem change_pivot (x : W) {a : TotalAssignment} (u : CNF.evalTotal a (pivot x)=true) :
    CNF.evalTotal (lower a) (pivot x)=true := by
  obtain ⟨φ,e,h⟩ := Lift.canonical x
  have m := CNF.encode_injective ((pivot_spec x).1.symm.trans (Guard.exact e))
  rw [m] at u ⊢
  exact all h (Nat.succ_pos _) u

theorem mute_ok {z : W} {a : TotalAssignment} (p : vertex (plain z) a) :
    vertex (plain z) (mute a) := by
  have u : 2<Chambers.width (plain z) := by
    have h := large true z
    have e : Chambers.width (form true z)=Chambers.width (plain z) :=
      congrArg (·+1) (unchanged true z)
    exact h.trans_eq e
  have m : mute a 2=false := by simp [mute]
  have f : skip 2 (mute a)=lower (skip 2 a) := by
    funext i;cases i <;> simp [mute,lower,skip]
  have g : skip (cut z) (mute a)=skip (cut z) a := by
    funext i
    simp only [skip,mute,Function.update_of_ne (show i+cut z≠2 by have := spacer z;omega)]
  refine ⟨fun i r => ?_,?_⟩
  · rw [mute,Function.update_of_ne (ne_of_gt (u.trans_le r)),p.1 i r]
  have h := p.2
  simp only [plain,rest,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift,
    front,test] at h ⊢
  rw [m,f,g]
  refine ⟨?_,⟨change_pivot _ h.2.1.1,h.2.1.2⟩,fun t => (Bool.false_ne_true t).elim⟩
  simpa [mute] using h.1

end
end KnotRoundTrip.Next.Spot
