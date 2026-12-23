import CrossingBypass

/-! The bounded prefix test has a precise constant time on every input, including the two final moves. On the fallback branch it runs the previous machine from the identical initial configuration. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

namespace Bypass
open Elevator.Third hiding Bits
open Elevator.Third.Walk (board empty turn jump travel travel_blank not_marker)
variable (M : TM j) (d : ℕ) (rule : Rule) (x : Bits)

theorem ready (live : 0<d) :
    (wrap M d rule).reachesIn (2*d+1) ((wrap M d rule).initCfg x)
      (place M d rule x (.inl (.inr (flag rule x d,true))) 1) := by
  have a := forward M d rule x d le_rfl
  have b := go M d rule x (.inl (⟨d,by omega⟩,flag rule x d)) d
    (b:=false) (q:=.inl (.inr (flag rule x d,false))) (by simp [plan]) (fun _ => live)
  have c := (wrap M d rule).reachesIn_trans a (.step b (rewind M d rule x _ (d-1)))
  rwa [show d+(d-1+1+1)=2*d+1 by omega] at c

def lift (cf : Cfg j M.Q) : Cfg j (wrap M d rule).Q :=
  ⟨.inr cf.state,cf.input,cf.work,cf.output⟩

theorem skip (live : 0<d) (negative : flag rule x d=true) :
    ∃ f, (wrap M d rule).reachesIn (2*d+2) ((wrap M d rule).initCfg x) f ∧
         (wrap M d rule).halted f ∧ f.output.cells 1=Γ.zero := by
  have r := ready M d rule x live
  rw [negative] at r
  let cf := place M d rule x (.inl (.inr (true,true))) 1
  let f := ((wrap M d rule).step cf).getD cf
  refine ⟨f,TM.reachesIn_snoc r ?_,?_,?_⟩
  · rfl
  · rfl
  rfl

theorem reset (live : 0<d) (yes : flag rule x d=false) :
    (wrap M d rule).reachesIn (2*d+2) ((wrap M d rule).initCfg x)
      (lift M d rule (M.initCfg x)) := by
  have r := ready M d rule x live
  rw [yes] at r
  exact TM.reachesIn_snoc r (go M d rule x _ 1 (q:=.inr M.qstart) (b:=false)
    rfl (by decide))

theorem simulate {c e : Cfg j M.Q} (p : M.reachesIn t c e) :
    (wrap M d rule).reachesIn t (lift M d rule c) (lift M d rule e) := by
  induction p with
  | zero => exact .zero
  | @step c f _ _ s _ ih =>
    have a := TM.state_ne_qhalt_of_step s
    have v : (lift M d rule c).state≠(wrap M d rule).qhalt := fun h => a (Sum.inr.inj h)
    refine .step ?_ ih
    rw [TM.step,ite_eq_right a] at s
    rw [TM.step,ite_eq_right v,←Option.some.inj s];rfl

theorem decides {L : Language} (live : 0<d) (ok : M.DecidesInTime L T)
    (sound : ∀ x, flag rule x d=true → x∉L) :
    (wrap M d rule).DecidesInTime L (fun n => 2*d+2+T n) := by
  intro x
  cases f : flag rule x d with
  | true =>
    obtain ⟨v,r,h,e⟩ := skip M d rule x live f
    exact ⟨v,_,Nat.le_add_right ..,r,h,fun a => (sound x f a).elim,fun _ => e⟩
  | false =>
    obtain ⟨v,t,b,r,h,e,z⟩ := ok x
    exact ⟨_,_,Nat.add_le_add_left b _,(wrap M d rule).reachesIn_trans
      (reset M d rule x live f) (simulate M d rule r),congrArg Sum.inr h,e,z⟩

theorem observed (n : ℕ) :
    flag rule x n=true ↔ ∀ i<n, rule i (tape x i)=true := by
  induction n with
  | zero => simp [flag]
  | succ n ih =>
    rw [flag,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨h,t⟩ i l
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ l) with y|rfl
      · exact h i y
      exact t
    exact fun h => ⟨fun i l => h i (by omega),h n (by omega)⟩
end Bypass

end
end KnotRoundTrip.Next.Crossing
