import OwnFenceBuild
import OwnLongWalk

/-! A genuine local change of the high bit is unavoidable.
This layer is parametric in the finite author table. -/
namespace CoastlineQ.Own.Fence
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (x : Qualified A)

def TableValid :=
  ∀ x : Qualified A, Entry A x ∧ Law (packet A x) (Author.block j) (verdictAddr j)
    (Author.ok A) (Author.emits A)

theorem lower_delay (a : 147456≤Nat.sqrt (length A x))
    {t : ℕ} (l : Time.late A x t) : Enter.delay A x≤t := by
  have low := Nat.mul_le_mul_left (length A x) a
  have enough := Nat.sqrt_le_self (length A x)
  have delay := Enter.budget A x
  have e := l.1
  unfold Bus.horizon Size.width at e
  rw [Nat.mul_comm (length A x) 147456] at low
  omega

theorem height {e u v k f n : ℕ} (g : e≤u+640*(n+1)+k*(2*n+3+1)+2)
    (h : v≤e+f*(2*n+3+1)+1) :
    v≤u+(643+4*k+4*f)*(n+1) := by
  apply h.trans
  apply (Nat.add_le_add_right (Nat.add_le_add_right g _) _).trans
  ring_nf;omega

def After (G : RawCircuit) := ∀ t, Enter.delay A x≤t → t<(packet A x).d →
  Binary.observe G (Time.word A (length A x) t)=false

theorem price (table : TableValid A) :
    ∃ k N, ∀ x : Qualified A, N≤length A x → ∀ C,
      candidate (packet A x) C → ¬Issued A x C →
      ∃ G, candidate (packet A x) G ∧ G.length≤C.length+k*(length A x+1) ∧ After A x G := by
  obtain ⟨k,filter⟩ := cheap_filter A false
  let f := fee (machine A) (Author.block j)
  refine ⟨643+4*k+4*f,max (StartBand.threshold A) (Time.ready j A),
    fun x l C cand no => ?_⟩
  obtain ⟨big,wide⟩ := max_le_iff.mp l
  obtain ⟨e,law⟩ := table x
  obtain ⟨H,h,w,valid⟩ := filter x
  obtain ⟨E,a,cost,guards⟩ := StartBand.linear A x big
  obtain ⟨D,d,k,basis⟩ := install A x e cand a guards h valid
  have Dfee := k.trans (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left cost _) w) _)
  obtain ⟨G,g,p,u⟩ := build law basis d (Own.legal A x).1.fit (by unfold Author.block;omega)
    (by unfold Enter.delay;omega) (Size.initial A x) (Size.spare A x) no
  refine ⟨G,g,height Dfee p,fun t low high => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro hit
  have rule := u _ _ _ ink (Time.fits A x wide _ high) hit
  exact (rule.2 low).2 1 rfl rfl

theorem limit {n k g : ℕ} (high : (8192*(k+2))^2≤n) (input : 4096*g≤Size.width n) :
    2048*(g+k*(n+1)+n+1)≤Size.width n := by
  have pos : 0<n := lt_of_lt_of_le (by positivity) high
  have root := Nat.le_sqrt'.mpr high
  have cap : 4096*(k*(n+1)+n+1)≤Size.width n := by
    calc
      _ = 4096*((k+1)*(n+1)) := by ring
      _ ≤ 4096*((k+2)*(2*n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = n*(8192*(k+2)) := by ring
      _ ≤ n*Nat.sqrt n := Nat.mul_le_mul_left _ root
  omega

/-- No assumption P=NP, no externally printed label and no
stage-specific restrictions on the competing circuits. -/
theorem actual (norm : Reset.marked A) (table : TableValid A) :
    ∃ N, ∀ x : Qualified A, N≤length A x → ∀ C,
      candidate (packet A x) C → 4096*C.length≤Size.width (length A x) → Issued A x C := by
  obtain ⟨k,N,f⟩ := price A table
  obtain ⟨M,all⟩ := Time.together_late A norm
  refine ⟨max (max M N) (max ((8192*(k+2))^2) (147456^2)),fun x l C ok size => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨u,v⟩ := max_le_iff.mp a
  obtain ⟨s,h⟩ := max_le_iff.mp b
  by_contra bad
  obtain ⟨G,g,w,after⟩ := f x v C ok bad
  have q := limit s size
  have cheap : 32*tally G≤Size.width (length A x) :=
    (AllBack.charged (Size.clock A x) g.1).trans (by omega)
  have take : Time.small A x ({()} : Finset Unit) (fun _ => G) :=
    ⟨fun _ _ => g,by simpa using cheap⟩
  obtain ⟨t,late,_,force⟩ := all x u _ _ _ take
  exact Bool.false_ne_true ((after t (lower_delay A x (Nat.le_sqrt'.mpr h) late) late.2).symm.trans
    (force () (Finset.mem_singleton_self _)))

theorem for_lock (table : TableValid A) :
    ∃ k N, ∀ x : Qualified A, N≤length A x → ∀ τ B,
      Lock A x τ B → ∀ C, candidate (packet A x) C →
      (8192*(C.length+k*(length A x+1)+length A x+1))^2≤B → Issued A x C := by
  obtain ⟨k,N,f⟩ := price A table
  refine ⟨k,max N (147456^2),fun x l τ B lock C ok size => ?_⟩
  obtain ⟨u,v⟩ := max_le_iff.mp l
  by_contra no
  obtain ⟨G,g,w,stop⟩ := f x u C ok no
  have price := (AllBack.charge (Size.clock A x) g.1).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 8192 (Nat.add_le_add_right
      (Nat.add_le_add_right w _) _)) 2).trans size)
  have denied := stop τ (lower_delay A x (Nat.le_sqrt'.mpr v) lock.time) lock.time.2
  exact Bool.false_ne_true (denied.symm.trans (lock.pair G g price))

end
end CoastlineQ.Own.Fence
#print axioms CoastlineQ.Own.Fence.price
#print axioms CoastlineQ.Own.Fence.actual
#print axioms CoastlineQ.Own.Fence.for_lock
