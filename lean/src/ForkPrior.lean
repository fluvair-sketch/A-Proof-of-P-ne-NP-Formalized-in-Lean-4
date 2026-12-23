import ForkKeys

/-! An isolated orientation cannot create a new transfer. Its
target pair would have to name the two heads. The old target
test then also forces the opposite order with the same letters. -/
namespace KnotRoundTrip.Next.Shore.Fork
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Verdict (pack rule)
open Pivot (targets olds)
open scoped Classical
noncomputable section
variable {k pad j t n : ℕ} {D : TM k} {P : Packet} {r c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
  {F : Verdict.Rule P.D.toTM} {u : Ink} {A : BoolInv 2 P.D.toTM.Q}
variable {R : Paint} {w o : Γ} {b : Bool} {i : Key}

theorem bound (l : NativeFits P.w t m (heads m)) (h : m.outHead=1) (b : Bool) :
    NativeFits P.w t m (targets m b) := by
  cases b
  · exact l
  refine ⟨l.1,l.2.1,l.2.2.1,l.2.2.2.1,?_⟩
  intro i
  fin_cases i
  · change 1≤2^P.w-1
    have g := l.2.2.2.1
    omega
  exact l.2.2.2.2 0

theorem has_slot (neg : Negative P.D P.w P.d P.cfg) (au : Cut.Author F)
    (read : renders P F R A) (h : site F m) (d : NativeFits P.w t m a)
    (u : A t m a (fun i => v (.inl i))=true) :
    ∃ i, a i=.out 1 := by
  rcases (read _ _ _ _ d).mp u with x|⟨_,b,w,o,rfl,_⟩
  · exact (site_not neg au h x.1).elim
  cases b
  · exact ⟨1,congrArg Writable.out h.2⟩
  exact ⟨0,rfl⟩

theorem barred (neg : Negative P.D P.w P.d P.cfg) (au : Cut.Author F)
    (read : renders P F R A) (l : compatible R)
    (d : decodeTrialBits P.w P.state r=some (.closure t m a v))
    (s : Staged.active P t m a v) (old : prior A t m a v=true) : ¬site F m := by
  intro h
  obtain ⟨x,y⟩ := Early.oldFits (P:=P) d
  have d₀ : A t m a (fun i => v (.inl i))=true :=
    prior_at old Sum.inl (fun _ _ z => z) ((distinctB_correct _).mp s.2.2.1)
  obtain ⟨i,q⟩ := has_slot (v:=v) neg au read h x d₀
  have e : v (.inl i)=v (.inr true) :=
    ((consistentB_correct _ _).mp s.2.2.2) _ _ (by simp only [extendAddr,q,h.2])
  have z := (CoastlineQ.Quant.Tickets.extract old q).1
  rw [e] at z
  refine l (mark t m v) ?_ ?_
  · exact (target (w:=v (.inr false)) (o:=v (.inr true)) neg au read h
      (bound y h.2 false)).mp (heads_available old)
  exact (target (w:=v (.inr false)) (o:=v (.inr true)) neg au read h
    (bound y h.2 true)).mp z

theorem true_parent (neg : Negative P.D P.w P.d P.cfg) (au : Cut.Author F)
    (read : renders P F R A) (l : compatible R)
    (d : decodeTrialBits P.w P.state r=some (.closure t m a v))
    (s : Staged.active P t m a v) (old : prior A t m a v=true) :
    Cut.follows P t m a v := by
  have bad := barred neg au read l d s old
  exact Cut.before d s (fun _ _ fit x => ((read _ _ _ _ fit).mp x).resolve_right
    (fun b => bad b.1)) old

end
end KnotRoundTrip.Next.Shore.Fork
