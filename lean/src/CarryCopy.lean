import PublicResult

/-! Every word passed to a program is formed from z and a current
certificate. Keep the literal variable-length projected word and
the full K15 input bit, not just satisfiability. Copies and paired
work contain two legal certificates with exactly the same reading. -/
namespace KnotRoundTrip.Next.Coherence
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Spot (wire forget k15)
open Spot.Ordered (code)
open scoped Classical
noncomputable section

abbrev Op := W → W
def run (f : Op) (z w : W) := f (pair z w)
def sig (z w : W) := (forget z w,wire w)
def valid (d : Bool) (z w : W) := ThreeSAT.Witness (code d z) w
def view (two : Bool) (z w : W) := sig z (if two then pairFst w else w)
def legal (d two : Bool) (z w : W) :=
  if two then valid d z (pairFst w) ∧ valid d z (pairSnd w) ∧
    sig z (pairFst w)=sig z (pairSnd w)
  else valid d z w
def allowed (d a b : Bool) (f : Op) :=
  f∈FP ∧ ∀ z w, legal d a z w → legal d b z (run f z w) ∧
    view b z (run f z w)=view a z w
def endo (d : Bool) := allowed d false false
def leaves (d : Bool) (f g h : Op) :=
  ∀ z w, valid d z w → run g z (run f z w)=run h z w
def fork (f g : Op) : Op := fun x => pair (f x) (g x)
def keepLeft : Op := pairFst ∘ pairSnd
def keepRight : Op := pairSnd ∘ pairSnd
def stay : Op := pairSnd
def stack (f g : Op) : Op := fun x => g (pair (pairFst x) (f x))

variable {d : Bool} {f g : Op}
theorem stay_ok (d : Bool) : endo d stay := by
  refine ⟨pairSnd_mem_FP,fun z w h => ?_⟩
  rw [run,stay,pairSnd_pair];exact ⟨h,rfl⟩

theorem tested (p : endo d f) {z w : W} (h : valid d z w) :
    valid d z (run f z w) ∧ forget z (run f z w)=forget z w ∧
    wire (run f z w)=wire w ∧ k15 (run f z w)=k15 w := by
  obtain ⟨a,t⟩ := p.2 z w h
  have v : sig z (run f z w)=sig z w := t
  have b : wire (run f z w)=wire w := congrArg Prod.snd v
  exact ⟨a,congrArg Prod.fst v,b,by funext u;rw [k15,k15,b]⟩

theorem paired (p : endo d f) (q : endo d g) : allowed d false true (fork f g) := by
  refine ⟨mem_FP_pair p.1 q.1,fun z w h => ?_⟩
  obtain ⟨u,a⟩ := p.2 z w h
  obtain ⟨v,b⟩ := q.2 z w h
  change legal d true z (pair (run f z w) (run g z w)) ∧ _
  change _ ∧ view true z (pair (run f z w) (run g z w))=_
  simp only [legal,ite_true,pairFst_pair,pairSnd_pair,view]
  exact ⟨⟨u,v,a.trans b.symm⟩,a⟩

theorem choose_left (d : Bool) : allowed d true false keepLeft := by
  refine ⟨mem_FP_comp pairSnd_mem_FP pairFst_mem_FP,fun z w h => ?_⟩
  rw [run,keepLeft,Function.comp_apply,pairSnd_pair]
  exact ⟨h.1,rfl⟩
theorem choose_right (d : Bool) : allowed d true false keepRight := by
  refine ⟨mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP,fun z w h => ?_⟩
  rw [run,keepRight,Function.comp_apply,pairSnd_pair]
  exact ⟨h.2.1,h.2.2.symm⟩
theorem select_left (d : Bool) (f g : Op) : leaves d (fork f g) keepLeft f := by
  intro z w _
  simp [run,keepLeft,fork]
theorem select_right (d : Bool) (f g : Op) : leaves d (fork f g) keepRight g := by
  intro z w _
  simp [run,keepRight,fork]

theorem exec (f g : Op) (z w : W) :
    run (stack f g) z w=run g z (run f z w) := by simp [stack,run]
theorem composed (p : endo d f) (q : endo d g) : endo d (stack f g) := by
  refine ⟨mem_FP_comp (mem_FP_pair pairFst_mem_FP p.1) q.1,fun z w h => ?_⟩
  rw [exec]
  have k := p.2 z w h
  have l := q.2 z _ k.1
  exact ⟨l.1,l.2.trans k.2⟩

end
end KnotRoundTrip.Next.Coherence
