import PickUniform
import ForkSpell

/-! A second experiment on the same genuine parked packets.
State 2 is the stock decoder's sentinel. Its absent transition
runs the stock halt/readback rule, never the parked instruction. -/
namespace KnotRoundTrip.Next.Shore.Blend
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant (Packet)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Pick (desc page arity)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF} {C : RawCircuit}

def pack (n : ℕ) : Packet :=
  ⟨desc n,arity n,deadline (desc n),checkpoint (desc n),nativeTrialDecodeState (desc n)⟩
def lane : Writable → Bool | .work _ => false | .out _ => true
abbrev Policy := Bool → ℕ → Prop
def permits (Y : Policy) (t : ℕ) (s : ℕ) (a : Addr) :=
  s=0 ∨ s=2 ∧ lane (a 0)≠lane (a 1) ∧ Y (lane (a 0)) t
def models (n : ℕ) (Y : Policy) (C : RawCircuit) :=
  ∀ t (m : Meta (desc n).toTM.Q) a v, Pivot.bit (pack n) C t m a v=true ↔
    permits Y t m.state.val a

variable {Y : Policy} {q : Meta (desc n).toTM.Q} {a : Addr} {v : Old}

theorem no_rule (n : ℕ) (g a o : Γ) :
    (desc n).lookup 2 g a o=(desc n).defaultAct a o := by
  let f := fun e : DescEntry => e.q == 2 && e.si == g && e.sw == a && e.so == o
  have z : (desc n).entries.find? f=none := by
    rw [List.find?_eq_none]
    intro e p
    simp [f,(Pick.fields _ _ p).1]
  rw [TMDesc.lookup,show (desc n).entries.find? f=none from z]

theorem halt (n : ℕ) (g a o : Γ) (s : (desc n).toTM.Q) (e : s.val=2) :
    ((desc n).toTM.δ s g (fun _ => a) o).1.val=1 ∧
      ((desc n).toTM.δ s g (fun _ => a) o).2.2.1 = TMDesc.readback o := by
  change min ((desc n).lookup s.val g a o).q' _=1 ∧ ((desc n).lookup s.val g a o).wo=_
  rw [e,no_rule]
  exact ⟨rfl,rfl⟩

theorem goes (e : q.state.val=2) (v : Old) :
    (Staged.after (pack n) q v).state.val=1 :=
  (halt n _ (v (.inr false)) (v (.inr true)) _ e).1
theorem stays (e : q.state.val=0) (v : Old) :
    (Staged.after (pack n) q v).state.val=0 := by
  have z : q.state=(desc n).toTM.qstart := Fin.ext e
  change ((desc n).toTM.δ q.state ((pack n).cfg.input.cells q.inputHead)
    (fun _ => v (.inr false)) (v (.inr true))).1.val=0
  rw [z,Pick.state];rfl

theorem activePair (u : models n Y C) (e : q.state.val=2)
    (s : Staged.active (pack n) t q a v) (h : prior (Pivot.bit (pack n) C) t q a v=true) :
    Y false t ∧ Y true t := by
  have g : lane (a 0)≠lane (a 1) := by
    have y := prior_at h Sum.inl (fun _ _ z => z) ((distinctB_correct _).mp s.2.2.1)
    exact (((u t q a (fun i => v (.inl i))).mp y).resolve_left (by omega)).2.1
  have k : ∃ i, lane (a i)=true := by
    cases z : lane (a 0)
    · refine ⟨1,?_⟩;cases x : lane (a 1)
      · exact (g (z.trans x.symm)).elim
      rfl
    exact ⟨0,z⟩
  obtain ⟨i,f⟩ := k
  have ne : extendAddr q a (.inl i)≠extendAddr q a (.inr false) := by
    intro y
    have w : a i=.work q.workHead := y
    rw [w] at f;contradiction
  have b := CoastlineQ.Quant.Tickets.take h (.inl i) (.inr false) i.isLt ne
  have b₀ := ((u t q _ _).mp (heads_available h)).resolve_left (by omega)
  have b₁ := ((u t q _ _).mp b).resolve_left (by omega)
  have y : Y (lane (a i)) t := b₁.2.2
  rw [f] at y
  exact ⟨b₀.2.2,y⟩

end
end KnotRoundTrip.Next.Shore.Blend
