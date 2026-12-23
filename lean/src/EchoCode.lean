import SelfClock

/-! # Two relative comparisons suffice to recover a complete lap

The permanent evidence bit and the four repair flags are part of the
observed endpoint. The past flags and the archive history are NOT free.
This is an exact endpoint decoding result for the five-bit controller;
it is not a general memory lower bound for SAT solvers. -/
namespace EchoCode
open SelfClock
abbrev Tag := Bool × Bool

def tag (s : State) : Tag := (s.1.1 ^^ s.1.2.2.1,s.1.1 ^^ s.2)
def finish (l : Bool) (s : State) := (advance l)^[120] s
def once (s : State) := (advance true)^[8] s

theorem reduced (l : Bool) (s : State) : finish l s = if l then once s else s := by
  obtain ⟨x,k⟩ := s
  cases l
  · simp only [finish,unchanged k false x (by simp),ordinary];rfl
  · have hit : (once (x,k)).2=true := by
      cases k
      · exact (triggered x).1
      · rw [once,unchanged true true x (by simp)]
    unfold finish
    rw [show 120=112+8 by rfl,Function.iterate_add_apply]
    exact stable_tail true _ hit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem detects_once : ∀ s : State, tag (once s) ≠ tag s ↔ s.2=false := by decide

theorem detects (l : Bool) (s : State) : tag (finish l s) ≠ tag s ↔ s.2=false ∧ l=true := by
  rw [reduced];cases l <;> simp [detects_once]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
theorem separates : ∀ x y : State, tag x=tag y → once x=once y → x=y := by decide

/-- Even the proposed success bit need not be known to recover the input. -/
theorem decode {x y : State} {a b : Bool} (same : tag x=tag y)
    (endpoints : finish a x = finish b y) : x=y := by
  have p : (x.2=false ∧ a=true) ↔ (y.2=false ∧ b=true) := by
    rw [← detects,← detects,endpoints,same]
  by_cases gain : x.2=false ∧ a=true
  · have q := p.mp gain
    rw [reduced,reduced,gain.2,q.2] at endpoints
    exact separates _ _ same endpoints
  · have none {s : State} {l : Bool} (h : ¬ (s.2=false ∧ l=true)) : finish l s=s := by
      obtain ⟨u,k⟩ := s
      rw [finish,unchanged k l u h,ordinary]
    rw [none gain,none (mt p.mpr gain)] at endpoints
    exact endpoints

/-- The four starts share precisely the same five-bit endpoint. -/
def collision : Tag → State
  | (false,false) => ((false,false,false,false),false)
  | (false,true) => ((true,false,false,false),true)
  | (true,false) => ((true,false,true,false),false)
  | (true,true) => ((true,true,false,false),false)

set_option maxRecDepth 10000 in
theorem agree (i : Tag) : finish true (collision i)=((true,false,false,false),true) := by
  rw [reduced];rcases i with ⟨a,b⟩;cases a <;> cases b <;> rfl

theorem distinct : Function.Injective collision := by
  intro i j same
  exact (by decide : ∀ a b, collision a=collision b → a=b) i j same

theorem minimal {M : Type} [Fintype M] (save : State → M)
    (ok : ∀ x y, save x=save y → finish true x=finish true y → x=y) : 4 ≤ Fintype.card M := by
  have inj : Function.Injective (fun i => save (collision i)) := fun i j same =>
    distinct (ok _ _ same ((agree i).trans (agree j).symm))
  simpa [Tag] using Fintype.card_le_of_injective _ inj
end EchoCode
