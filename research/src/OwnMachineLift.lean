import OwnMachineVerdict

/-! Embedding a component preserves its transitions on every active
state.  A prefix can additionally have states outside the image.  To
use such a state we check the very next control state for every row. -/
namespace CoastlineQ.Own.Control
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section

variable {B M : TM 1}

structure Lift (B M : TM 1) where
  f : B.Q → M.Q
  inj : Function.Injective f
  halt : f B.qhalt=M.qhalt
  extra : M.Q → Prop
  apart : ∀ {x}, extra x → ∀ y, x≠f y
  row : ∀ q i w o, q≠B.qhalt →
    let d := B.δ q i (fun _ => w) o
    M.δ (f q) i (fun _ => w) o = (f d.1,d.2)

namespace Lift
variable (E : Lift B M) (Z : Zones B)

def push : Zones M where
  valid x := E.extra x ∨ ∃ q, E.f q=x ∧ Z.valid q
  marked x := ∃ q, E.f q=x ∧ Z.marked q
  hot x := ∃ q, E.f q=x ∧ Z.hot q
  yes := E.f Z.yes
  readHi := E.f Z.readHi
  readLo := E.f Z.readLo

theorem pull {P : B.Q → Prop} {q : B.Q} (h : ∃ r, E.f r=E.f q ∧ P r) : P q := by
  obtain ⟨r,e,v⟩ := h
  exact E.inj e ▸ v

theorem outside {x : M.Q} (h : E.extra x) : Entry (E.push Z) x := by
  refine ⟨Or.inl h,?_,?_,E.apart h _,?_⟩
  · rintro ⟨q,e,_⟩
    exact E.apart h q e.symm
  · rintro ⟨q,e,_⟩
    exact E.apart h q e.symm
  rw [←E.halt]
  exact E.apart h _

theorem inside {q : B.Q} (h : Entry Z q) : Entry (E.push Z) (E.f q) := by
  obtain ⟨a,b,c,d,e⟩ := h
  refine ⟨Or.inr ⟨q,rfl,a⟩,fun v => b (E.pull v),fun v => c (E.pull v),
    fun v => d (E.inj v),?_⟩
  rw [←E.halt]
  exact fun v => e (E.inj v)

theorem law (h : Law B Z)
    (quiet : ∀ q i w o, E.extra q → Entry (E.push Z) (M.δ q i (fun _ => w) o).1) :
    Law M (E.push Z) where
  liveHi := fun e => h.liveHi (E.inj (e.trans E.halt.symm))
  liveLo := fun e => h.liveLo (E.inj (e.trans E.halt.symm))
  distinct := fun e => h.distinct (E.inj e)
  positive := ⟨_,rfl,h.positive⟩
  quietHi := fun e => h.quietHi (E.pull e)
  quietLo := fun e => h.quietLo (E.pull e)
  step := by
    intro x i w o valid live
    rcases valid with left|⟨q,rfl,v⟩
    · obtain ⟨a,b,c,d,e⟩ := quiet x i w o left
      exact ⟨a,fun u => (b u).elim,fun u => (e u).elim,fun u => (c u).elim,
        fun u => (d u).elim,fun u => (E.apart left Z.readHi u).elim⟩
    have l : q≠B.qhalt := fun e => live ((congrArg E.f e).trans E.halt)
    obtain ⟨a,b,c,d,e,g⟩ := h.step q i w o v l
    dsimp only
    rw [E.row q i w o l,←E.halt]
    refine ⟨Or.inr ⟨_,rfl,a⟩,fun u => b (E.pull u),?_,?_,?_,fun u => g (E.inj u)⟩
    · intro u
      obtain ⟨m,y⟩ := c (E.inj u)
      exact ⟨⟨_,rfl,m⟩,fun t => congrArg E.f (y t)⟩
    · intro u
      rcases d (E.pull u) with z|⟨z,s⟩
      · exact .inl ⟨_,rfl,z⟩
      exact .inr ⟨congrArg E.f z,s⟩
    · intro u
      obtain ⟨z,s,t⟩ := e (E.inj u)
      exact ⟨congrArg E.f z,s,t⟩
end Lift

/-- Both prefix machines use the same inclusion of the right side.
Ordinary sequencing only idles at the boundary. -/
def ordinary (A B : TM 1) : Lift B (seqTM A B) where
  f := Sum.inr
  inj := fun _ _ => Sum.inr.inj
  halt := rfl
  extra x := ∃ q, x=Sum.inl q
  apart := by
    rintro _ ⟨q,rfl⟩ y
    exact Sum.inl_ne_inr
  row := by
    intro q i w o l
    simp only [seqTM,ite_eq_right l]

def fused (A B : TM 1) : Lift B (fusedSeqTM A B) where
  f := Sum.inr
  inj := fun _ _ => Sum.inr.inj
  halt := rfl
  extra x := ∃ q, x=Sum.inl q
  apart := by
    rintro _ ⟨q,rfl⟩ y
    exact Sum.inl_ne_inr
  row := by
    intro q i w o _
    rfl

variable (A : TM 1) {Z : Zones B}

/-- At the left boundary an ordinary splice either stays on the left
or enters the supplied initial state on the right. -/
theorem ordinary_after (b : Entry Z B.qstart) (q : A.Q) (i w o : Γ) :
    Entry ((ordinary A B).push Z) ((seqTM A B).δ (.inl q) i (fun _ => w) o).1 := by
  simp only [seqTM]
  split
  · exact (ordinary A B).inside Z b
  exact (ordinary A B).outside Z ⟨_,rfl⟩

theorem ordinary_law (h : Law B Z) (b : Entry Z B.qstart) :
    Law (seqTM A B) ((ordinary A B).push Z) := by
  apply (ordinary A B).law Z h
  rintro _ i w o ⟨q,rfl⟩
  exact ordinary_after A b q i w o

/-- Fusing issues a real right-hand transition.  For the compiler its
right component is itself an ordinary splice, so [ordinary_after]
applies to that exact first transition, whatever the input reads. -/
theorem fused_law (h : Law B Z)
    (b : ∀ i w o, Entry Z (B.δ B.qstart i (fun _ => w) o).1) :
    Law (fusedSeqTM A B) ((fused A B).push Z) := by
  apply (fused A B).law Z h
  rintro _ i w o ⟨q,rfl⟩
  simp only [fusedSeqTM]
  split
  · exact (fused A B).inside Z (b i w o)
  exact (fused A B).outside Z ⟨_,rfl⟩

end
end CoastlineQ.Own.Control
#print axioms CoastlineQ.Own.Control.ordinary_law
#print axioms CoastlineQ.Own.Control.fused_law
