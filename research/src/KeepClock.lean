import BlendBoards
import PickSpace

/-! Fixed actual KEEP frame, strict pre-deadline time. All
fields after the time, including the read-order bit, are preserved. -/
namespace KnotRoundTrip.Next.Shore.Paired
open Complexity Complexity.SAT Complexity.TM
open Coast.Native (decodeTrialBits trialBitLength deadline N wires consistentB_correct)
open Pick (desc arity splice tag date later right timeWord testRow node instant)
open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {n w t i j m : ℕ} {x y z r s c : Bits} {φ ψ : CNF}
  {a : TotalAssignment} {b : Bool} {p q : Space}

set_option maxHeartbeats 800000 in
theorem stamp {Q : Type} {state : ℕ → Option Q} {h : Coast.Native.Meta Q}
    {u : Coast.Native.Addr} {v : CoastlineQ.NativeJoin.Old}
    (l : 2+w≤r.length) (a : x.length=w)
    (e : decodeTrialBits w state r=some (.closure t h u v)) :
    decodeTrialBits w state (splice w r x)=some (.closure (Nat.fromBits x) h u v) := by
  unfold decodeTrialBits at e ⊢
  simp only [Pick.size_splice l a]
  split at e
  · simp at e
  next ok =>
    rw [ite_eq_right ok]
    dsimp only at e ⊢
    simp (disch := omega) only [tag l,date l a,later l a,right l a]
    split at e
    all_goals try simp at e
    all_goals cases d : state (Coast.Native.readNatField r (2+w) w) <;>
      simp [d,Option.bind] at e ⊢
    exact ⟨e.2.1,e.2.2⟩

theorem inside (n : ℕ) (a : TotalAssignment) :
    instant n a<deadline (desc n) ↔ a 0=false := by
  have g : (timeWord n a).length=arity n := Assignment.ofFn_length _ _
  have h := Pick.room n
  have f : Assignment.get (timeWord n a) 0=a 0 := Assignment.ofFn_get a (by omega)
  rw [instant]
  cases k : timeWord n a with
  | nil => rw [k,List.length_nil] at g;omega
  | cons b x =>
    rw [k] at f g
    change b=a 0 at f
    rw [List.length_cons] at g
    have r : x.length=2*N (desc n)+2 := by unfold arity wires at g;omega
    have v := Nat.fromBits_lt_pow_length x
    rw [r] at v
    rw [←f,Nat.fromBits,r,deadline]
    cases b <;> simp [v]

theorem reprint (e : Blend.echo n 0 b s) (a : TotalAssignment) :
    Blend.echo n (instant n a) b (testRow n s a) := by
  have w : (timeWord n a).length=arity n := Assignment.ofFn_length _ _
  have l : 2+arity n≤s.length := by
    rw [e.1,show Shore.width (Pick.page n)=trialBitLength 2 (arity n) from shape _]
    unfold trialBitLength;omega
  exact ⟨(Pick.size_splice l w).trans e.1,stamp l w e.2⟩

theorem gates (e : Blend.echo n 0 b s) (a : TotalAssignment) :
    Blend.gate n (testRow n s a) t ↔ t=instant n a ∧ a 0=false := by
  have k := (reprint e a).2
  constructor
  · rintro ⟨q,y,v,d,g,_⟩
    have l := (Coast.Native.Trial.closure.inj (Option.some.inj (d.symm.trans k))).1
    exact ⟨l,(inside _ _).mp (l ▸ g.1)⟩
  rintro ⟨rfl,t⟩
  exact ⟨_,_,_,k,⟨(inside _ _).mpr t,fun p => (by decide : (2:ℕ)≠1) (congrArg Fin.val p),
    Pivot.distinct _ _,(consistentB_correct _ _).mpr fun _ _ _ => rfl⟩,rfl,Blend.types n b⟩

end
end KnotRoundTrip.Next.Shore.Paired
