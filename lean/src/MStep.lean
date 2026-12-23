import MCell

/-! On any trace within the stated decision space the finite controller
executes *exactly one tick* per original TM step. No assumption on the
source clock and no placement of the queried answer into the input. -/
namespace KnotRoundTrip.Next.Multiple
open Complexity
open PNP.ClockBridge
open PNP.TriangleSimulation (symbolAt orbit)
noncomputable section
variable {n S L : ℕ} {M : TM n}

abbrev index (M : TM n) (S : ℕ) (c : Cfg n M.Q) : Fin (single M S).states :=
  Fintype.equivFin (Frame M S) (capture M S c)

structure Align (M : TM n) (S : ℕ) (c : Cfg n M.Q) (z : (single M S).Config) : Prop where
  control : z.control=index M S c
  pos : z.pos=(c.input.head : ℤ)
  symbols : ∀ i : ℕ, decode (z.label i)=c.input.cells i
  origin : c.input.cells 0=Γ.start

theorem initial (M : TM n) (S : ℕ) (x : List Bool) :
    Align M S (M.initCfg x) ((single M S).start x) :=
  ⟨rfl,rfl,original x,rfl⟩

theorem result (M : TM n) (S : ℕ) (p : Frame M S) :
    (single M S).result (Fintype.equivFin (Frame M S) p)=finish M p :=
  congrArg (finish M) ((Fintype.equivFin (Frame M S)).symm_apply_apply p)

theorem terminal {c : Cfg n M.Q} {z : (single M S).Config}
    (a : Align M S c z) (h : M.halted c) :
    (single M S).result z.control=some (decide (c.output.cells 1=Γ.zero)) := by
  rw [a.control,index,result,finish]
  have e : (capture M S c).1=M.qhalt := h
  rw [ite_eq_left e]
  change some (decide ((restore (pack S c.output)).cells 1=Γ.zero))=_
  simp [known c.output (show 1 < S+2 by omega)]

def instruction (M : TM n) (c : Cfg n M.Q) :=
  M.δ c.state c.input.read (fun i => (c.work i).read) c.output.read

theorem reads {c : Cfg n M.Q} (space : c.WithinDecisionSpace L S) :
    act M (capture M S c) c.input.read=instruction M c := by
  have t : (fun i => (restore (pack S (c.work i))).read)=(fun i => (c.work i).read) :=
    funext fun i => seen (Nat.le_succ_of_le (space.1.1 i))
  simp only [act,capture,t,seen space.2,instruction]

theorem movement {c : Complexity.Tape} {d : Dir3} (ok : c.head=0 → d=Dir3.right) :
    OneHead.move c.head d=((c.move d).head:ℤ) := by
  cases d with
  | left =>
    have p : c.head≠0 := fun z => by have := ok z;contradiction
    simp [OneHead.move,Complexity.Tape.move];omega
  | right => simp [OneHead.move,Complexity.Tape.move]
  | stay => rfl

theorem matches_step {c c' : Cfg n M.Q} {z : (single M S).Config}
    (a : Align M S c z) (space : c.WithinDecisionSpace L S)
    (step : M.step c=some c') : Align M S c' ((single M S).next z) := by
  have ne := TM.state_ne_qhalt_of_step step
  have cont : (single M S).result z.control=none := by
    rw [a.control,index,result,finish,ite_eq_right (show (capture M S c).1≠M.qhalt from ne)]
  have u : (single M S).action z=
      (Fintype.equivFin (Frame M S) (advance M (capture M S c) c.input.read),
      (0:Fin 1),(instruction M c).2.2.2.1) := by
    rw [OneHead.action,OneHead.tick,cont]
    dsimp only
    rw [a.control,a.pos]
    have here : act M (capture M S c) (c.input.cells c.input.head)=instruction M c := reads space
    simp only [single,index,Equiv.symm_apply_apply,a.symbols,here,Complexity.Tape.read]
  let r := instruction M c
  have zero : c.input.head=0 → r.2.2.2.1=Dir3.right := by
    intro e
    exact (M.δ_right_of_start c.state c.input.read (fun i => (c.work i).read) c.output.read).1
      (by rw [Complexity.Tape.read,e,a.origin])
  have e : c'=⟨r.1,c.input.move r.2.2.2.1,
      (fun i => (c.work i).writeAndMove (r.2.1 i) (r.2.2.2.2.1 i)),
      c.output.writeAndMove r.2.2.1 r.2.2.2.2.2⟩ := by
    rw [TM.step,ite_eq_right ne] at step
    exact (Option.some.inj step).symm
  rw [e]
  constructor
  · change ((single M S).action z).1=_
    rw [u,index]
    apply congrArg (Fintype.equivFin (Frame M S))
    have w : ∀ j, (c.work j).head ≤ S+1 := fun j => Nat.le_succ_of_le (space.1.1 j)
    simp only [advance,reads space]
    simp only [r,capture,writing space.2,writing (w _)]
  · change OneHead.move z.pos ((single M S).action z).2.2=_
    rw [u,a.pos]
    exact movement zero
  · intro i
    change decode (z.label i)=(c.input.move _).cells i
    rw [a.symbols,Complexity.Tape.move_cells]
  change (c.input.move _).cells 0=_
  rw [Complexity.Tape.move_cells,a.origin]

end
end KnotRoundTrip.Next.Multiple
