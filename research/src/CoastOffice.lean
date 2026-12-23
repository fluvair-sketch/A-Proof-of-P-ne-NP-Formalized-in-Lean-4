import PacketCut
import ThirdWindow
import CirclesTrial

/-! Exact short-code search versus uniform original failure-row
search. This interface inherits the short packet length and does
not borrow any bits from the expanded computation or sheet. -/
namespace KnotRoundTrip.Next.Coast
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open CoastlineQ (Pass Target Original)
open scoped Classical
noncomputable section
variable {k n m : ℕ} {p c r x y z : W} {dom body bad : Language} {q : Polynomial ℕ} {width : W → ℕ}

def power : Polynomial ℕ := Polynomial.X^3

structure Contract (dom body : Language) (width : W → ℕ) (q : Polynomial ℕ) : Prop where
  cheap : body∈P
  bound : ∀ p, width p≤q.eval p.length
  domain : ∀ p c r, pair (pair p c) r∈body → p∈dom
  off : ∀ p c r, p∈dom → r.length≠width p → pair (pair p c) r∈body

def Good (body : Language) (width : W → ℕ) (p c : W) :=
  ∀ r : W, r.length=width p → pair (pair p c) r∈body
def Miss (body : Language) (width : W → ℕ) (p c r : W) :=
  r.length=width p ∧ pair (pair p c) r∉body
def Eligible (dom body : Language) (width : W → ℕ) (p c : W) :=
  p∈dom ∧ c.length≤p.length^3 ∧ Good body width p c
def Request (dom body : Language) (width : W → ℕ) : Language :=
  {p | Original dom width body p}

variable (h : Contract dom body width q)
include h
theorem packet (p c : W) : Pass bodyᶜ q p c ↔ p∈dom ∧ Good body width p c := by
  constructor
  · intro t
    have u (r : W) (l : r.length≤q.eval (pair p c).length) : pair (pair p c) r∈body :=
      not_not.mp (t r l)
    refine ⟨h.domain p c [] (u [] (Nat.zero_le _)),fun r w => u r ?_⟩
    rw [w]
    exact (h.bound p).trans (polynomial_eval_mono_nat q (by rw [pair_length];omega))
  rintro ⟨u,v⟩ r _
  refine not_not.mpr ?_
  by_cases s : r.length=width p
  · exact v r s
  exact h.off p c r u s

theorem original (p : W) : Original dom width body p ↔ Target bodyᶜ q p := by
  constructor
  · rintro ⟨u,c,l,w⟩
    exact ⟨c,l,(packet h _ _).mpr ⟨u,w⟩⟩
  rintro ⟨c,l,t⟩;obtain ⟨u,w⟩ := (packet h _ _).mp t;exact ⟨u,c,l,w⟩
theorem form : Request dom body width=polyExistsLang power (polyForallLang q body) := by
  ext p
  change Original dom width body p ↔ _
  rw [original h]
  simp only [Target,Pass,mem_polyExistsLang,mem_polyForallLang,power,Polynomial.eval_pow,
    Polynomial.eval_X,Set.mem_compl_iff,not_not]

theorem level : Request dom body width∈SigmaP 2 := by
  rw [form h];exact sigma_two _ _ h.cheap

theorem search (e : P=NP) :
    ∃ F∈FP, ∀ p, Original dom width body p ↔ Eligible dom body width p (F p) := by
  obtain ⟨F,f,t⟩ := ReturnSearch.sigma_selector e power q h.cheap
  rw [←form h] at t
  refine ⟨F,f,fun p => ?_⟩
  constructor
  · intro y
    obtain ⟨s,a⟩ := t p y
    rw [power,Polynomial.eval_pow,Polynomial.eval_X] at s
    have k : Pass bodyᶜ q p (F p) := fun r l => not_not.mpr (a r l)
    exact ⟨y.1,s,((packet h p _).mp k).2⟩
  exact fun y => ⟨y.1,_,y.2⟩

theorem audit (e : P=NP) :
    ∃ R∈FP, ∀ p∈dom, ∀ c, ¬Good body width p c ↔ Miss body width p c (R (pair p c)) := by
  obtain ⟨R,f,t⟩ := ReturnSearch.selector e q (P_compl h.cheap)
  refine ⟨R,f,fun p u c => ?_⟩
  constructor
  · intro n
    have y : pair p c∈polyExistsLang q bodyᶜ := by
      rw [mem_polyExistsLang]
      by_contra! l
      exact n (((packet h p c).mp (fun r k => l r k)).2)
    have m : pair (pair p c) (R (pair p c))∉body := (t _ y).2
    exact ⟨Classical.byContradiction (fun a => m (h.off p c _ u a)),m⟩
  exact fun a b => a.2 (b _ a.1)

theorem monitor (M : TM k) (f : Elevator.Third.Window.monitor M) :
    (∃ F∈FP, ∀ p, Original dom width body p ↔ Eligible dom body width p (F p)) ∧
    ∃ R∈FP, ∀ p∈dom, ∀ c, ¬Good body width p c ↔ Miss body width p c (R (pair p c)) :=
  ⟨search h ((Elevator.Third.Window.monitor_iff M).mp f),
    audit h ((Elevator.Third.Window.monitor_iff M).mp f)⟩
end
end KnotRoundTrip.Next.Coast
